/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ChernConnection
public import PaperLib.Geometry.Complex.LogarithmicWeight
public import PaperLib.RepresentationTheory.Symmetric.GriffithsCone
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.AlmostComplexType
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Assoc

import Mathlib.Tactic.Module
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Pointwise Complex $(p,p)$-Form Positivity and Bott–Chern Curvature Nonnegativity

Reusable Layer 3 infrastructure for pointwise complex $(p,q)$-forms, weak and strong positivity of
$(p,p)$-forms, the commutative graded $\mathbb{C}$-algebra of even-degree forms, Bott–Chern
nonnegativity of curvature matrices, Griffiths tensor positivity, and quotient curvature positivity.

## Main declarations

- `TauCeti.wedgeC`, `TauCeti.castFormC`, `TauCeti.constForm`, `TauCeti.conjForm`,
  `TauCeti.wedgeTwoProd`: pointwise complex alternating exterior algebra.
- `TauCeti.interleaveJ`, `TauCeti.IsWeaklyNonnegPPForm`, `TauCeti.strongPPAtom`,
  `TauCeti.IsStrongNonnegPPForm`, `TauCeti.GradedEvenForm`, `TauCeti.strongNonnegEvenSubsemiring`.
- `TauCeti.IsBottChernNonnegMatrix`,
  `TauCeti.IsBottChernNonnegMatrix.griffithsTensor_isStrongNonneg`,
  `TauCeti.IsBottChernNonnegMatrix.aeval_griffithsTensorPoly_mem`.
- `TauCeti.griffiths_nonneg_of_isBottChernNonnegMatrix`,
  `TauCeti.isGriffithsSemipositiveAt_of_isBottChernNonnegMatrix`,
  `TauCeti.isGriffithsSemipositiveOn_of_isBottChernNonnegMatrix`,
  `CovariantDerivative.IsHermitianCompatible.inner_I_smul_quotientCurvature_eq`,
  `CovariantDerivative.IsHermitianCompatible.re_inner_I_smul_quotientCurvature_ge`,
  `TauCeti.exists_nontrivial_bottChern_witnesses`.
-/

@[expose] public section
noncomputable section

open ContinuousAlternatingMap ContinuousLinearMap CovariantDerivative FiberBundle Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace Manifold Topology
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Pointwise Complex Alternating Forms and Conjugation -/

section ExteriorAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Complex scalar wedge product of continuous alternating `ℂ`-valued forms on `V`. -/
def wedgeC {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) (ψ : V [⋀^Fin l]→L[ℝ] ℂ) :
    V [⋀^Fin (k + l)]→L[ℝ] ℂ :=
  pairedWedge (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂ φ ψ
/-- Definitional formula for `TauCeti.wedgeC`. -/
theorem wedgeC_def {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) (ψ : V [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeC φ ψ = pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.mul ℝ ℂ).continuous₂ φ ψ := rfl
/-- On a real seminormed space, `wedgeC` agrees with `ContinuousAlternatingMap.wedgeMul`. -/
theorem wedgeC_eq_wedgeMul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}
    (φ : E [⋀^Fin k]→L[ℝ] ℂ) (ψ : E [⋀^Fin l]→L[ℝ] ℂ) : wedgeC φ ψ = wedgeMul φ ψ := by
  rw [wedgeC_def, wedgeMul_def]
@[simp, grind =] theorem wedgeC_apply_one_one (φ ψ : V [⋀^Fin 1]→L[ℝ] ℂ) (v w : V) :
    wedgeC φ ψ ![v, w] = φ ![v] * ψ ![w] - φ ![w] * ψ ![v] := by simp [wedgeC_def]
@[simp, grind =] theorem wedgeC_apply_zero_left {l : ℕ} (φ : V [⋀^Fin 0]→L[ℝ] ℂ)
    (ψ : V [⋀^Fin l]→L[ℝ] ℂ) (v : Fin (0 + l) → V) :
    wedgeC φ ψ v = φ 0 * ψ (v ∘ Fin.cast (Nat.zero_add l).symm) := by simp [wedgeC_def]
@[simp, grind =] theorem wedgeC_apply_zero_right {k : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ)
    (ψ : V [⋀^Fin 0]→L[ℝ] ℂ) (v : Fin k → V) : wedgeC φ ψ v = φ v * ψ 0 := by simp [wedgeC_def]
@[simp] theorem wedgeC_zero_left {k l : ℕ} (ψ : V [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeC (0 : V [⋀^Fin k]→L[ℝ] ℂ) ψ = 0 := pairedWedge_zero_left _ _ ψ
@[simp] theorem wedgeC_zero_right {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) :
    wedgeC φ (0 : V [⋀^Fin l]→L[ℝ] ℂ) = 0 := pairedWedge_zero_right _ _ φ
@[simp] theorem wedgeC_add_left {k l : ℕ} (φ φ' : V [⋀^Fin k]→L[ℝ] ℂ) (ψ : V [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeC (φ + φ') ψ = wedgeC φ ψ + wedgeC φ' ψ := pairedWedge_add_left _ _ φ φ' ψ
@[simp] theorem wedgeC_add_right {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) (ψ ψ' : V [⋀^Fin l]→L[ℝ] ℂ) :
    wedgeC φ (ψ + ψ') = wedgeC φ ψ + wedgeC φ ψ' := pairedWedge_add_right _ _ φ ψ ψ'
/-- Finite-sum distributivity of `wedgeC` in the left argument. -/
theorem wedgeC_sum_left {k l : ℕ} {ι : Type*} (s : Finset ι) (φ : ι → V [⋀^Fin k]→L[ℝ] ℂ)
    (ψ : V [⋀^Fin l]→L[ℝ] ℂ) : wedgeC (∑ i ∈ s, φ i) ψ = ∑ i ∈ s, wedgeC (φ i) ψ :=
  pairedWedge_sum_left _ _ s φ ψ
/-- Finite-sum distributivity of `wedgeC` in the right argument. -/
theorem wedgeC_sum_right {k l : ℕ} {ι : Type*} (s : Finset ι) (φ : V [⋀^Fin k]→L[ℝ] ℂ)
    (ψ : ι → V [⋀^Fin l]→L[ℝ] ℂ) : wedgeC φ (∑ i ∈ s, ψ i) = ∑ i ∈ s, wedgeC φ (ψ i) :=
  pairedWedge_sum_right _ _ s φ ψ
@[simp] theorem wedgeC_smul_left {k l : ℕ} (c : ℂ) (φ : V [⋀^Fin k]→L[ℝ] ℂ)
    (ψ : V [⋀^Fin l]→L[ℝ] ℂ) : wedgeC (c • φ) ψ = c • wedgeC φ ψ :=
  pairedWedge_smul_left_of_map_smul _ _ (fun a b ↦ by simp [mul_assoc]) φ ψ
@[simp] theorem wedgeC_smul_right {k l : ℕ} (c : ℂ) (φ : V [⋀^Fin k]→L[ℝ] ℂ)
    (ψ : V [⋀^Fin l]→L[ℝ] ℂ) : wedgeC φ (c • ψ) = c • wedgeC φ ψ :=
  pairedWedge_smul_right_of_map_smul _ _ (fun a b ↦ by simp; ring) φ ψ
@[simp] theorem wedgeC_real_smul_left {k l : ℕ} (c : ℝ) (φ : V [⋀^Fin k]→L[ℝ] ℂ)
    (ψ : V [⋀^Fin l]→L[ℝ] ℂ) : wedgeC (c • φ) ψ = c • wedgeC φ ψ := pairedWedge_smul_left _ _ c φ ψ
@[simp] theorem wedgeC_real_smul_right {k l : ℕ} (c : ℝ) (φ : V [⋀^Fin k]→L[ℝ] ℂ)
    (ψ : V [⋀^Fin l]→L[ℝ] ℂ) : wedgeC φ (c • ψ) = c • wedgeC φ ψ := pairedWedge_smul_right _ _ c φ ψ
/-- Graded commutativity of `wedgeC`. -/
theorem wedgeC_comm {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) (ψ : V [⋀^Fin l]→L[ℝ] ℂ)
    (v : Fin (k + l) → V) :
    wedgeC φ ψ v = (-1 : ℂ) ^ (k * l) * wedgeC ψ φ (v ∘ Fin.cast (Nat.add_comm l k)) := by
  simpa only [wedgeC_def, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one] using
    pairedWedge_comm (ContinuousLinearMap.mul ℝ ℂ).continuous₂ (fun a b : ℂ ↦ mul_comm a b) φ ψ v
/-- Associativity of `wedgeC`. -/
theorem wedgeC_assoc {k l m : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) (ψ : V [⋀^Fin l]→L[ℝ] ℂ)
    (χ : V [⋀^Fin m]→L[ℝ] ℂ) (v : Fin (k + l + m) → V) :
    wedgeC (wedgeC φ ψ) χ v = wedgeC φ (wedgeC ψ χ) (v ∘ Fin.cast (Nat.add_assoc k l m).symm) :=
  pairedWedge_assoc _ _ _ _ (ContinuousLinearMap.mul ℝ ℂ).continuous₂
    (ContinuousLinearMap.mul ℝ ℂ).continuous₂ (ContinuousLinearMap.mul ℝ ℂ).continuous₂
    (ContinuousLinearMap.mul ℝ ℂ).continuous₂ (fun a b c : ℂ ↦ mul_assoc a b c) φ ψ χ v
/-- Bidegrees add under `wedgeC`. -/
theorem isOfType_wedgeC {J : V →L[ℝ] V} {k l p q p' q' : ℕ} {φ : V [⋀^Fin k]→L[ℝ] ℂ}
    {ψ : V [⋀^Fin l]→L[ℝ] ℂ} (hφ : φ.IsOfType J p q) (hψ : ψ.IsOfType J p' q') :
    (wedgeC φ ψ).IsOfType J (p + p') (q + q') :=
  hφ.pairedWedge (fun c a b ↦ by simp [mul_assoc]) (fun c a b ↦ by simp; ring) hψ
/-- Reindex a continuous alternating `ℂ`-valued `k`-form across a degree equality `h : k = l`. -/
def castFormC {k l : ℕ} (h : k = l) (φ : V [⋀^Fin k]→L[ℝ] ℂ) : V [⋀^Fin l]→L[ℝ] ℂ where
  toAlternatingMap := φ.toAlternatingMap.domDomCongr (finCongr h)
  cont := φ.cont.comp (continuous_pi fun i ↦ continuous_apply (Fin.cast h i))
/-- Definitional formula for `TauCeti.castFormC`. -/
theorem castFormC_def {k l : ℕ} (h : k = l) (φ : V [⋀^Fin k]→L[ℝ] ℂ) :
    castFormC h φ =
      { toAlternatingMap := φ.toAlternatingMap.domDomCongr (finCongr h)
        cont := φ.cont.comp (continuous_pi fun i ↦ continuous_apply (Fin.cast h i)) } := rfl
@[simp, grind =] theorem castFormC_apply {k l : ℕ} (h : k = l) (φ : V [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin l → V) : castFormC h φ v = φ (v ∘ Fin.cast h) := rfl
@[simp] theorem castFormC_refl {k : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) : castFormC rfl φ = φ := by ext; rfl
@[simp] theorem castFormC_castFormC {k l m : ℕ} (h₁ : k = l) (h₂ : l = m) (φ : V [⋀^Fin k]→L[ℝ] ℂ) :
    castFormC h₂ (castFormC h₁ φ) = castFormC (h₁.trans h₂) φ := by subst h₁; subst h₂; rfl
@[simp] theorem castFormC_zero {k l : ℕ} (h : k = l) :
    castFormC h (0 : V [⋀^Fin k]→L[ℝ] ℂ) = 0 := by
  ext; rfl
@[simp] theorem castFormC_add {k l : ℕ} (h : k = l) (φ ψ : V [⋀^Fin k]→L[ℝ] ℂ) :
    castFormC h (φ + ψ) = castFormC h φ + castFormC h ψ := by ext; rfl
@[simp] theorem castFormC_smul {k l : ℕ} (h : k = l) (c : ℂ) (φ : V [⋀^Fin k]→L[ℝ] ℂ) :
    castFormC h (c • φ) = c • castFormC h φ := by ext; rfl
@[simp] theorem castFormC_real_smul {k l : ℕ} (h : k = l) (c : ℝ) (φ : V [⋀^Fin k]→L[ℝ] ℂ) :
    castFormC h (c • φ) = c • castFormC h φ := by ext; rfl
private theorem castFormC_sum {k l : ℕ} {ι : Type*} (h : k = l) (s : Finset ι)
    (φ : ι → V [⋀^Fin k]→L[ℝ] ℂ) : castFormC h (∑ i ∈ s, φ i) = ∑ i ∈ s, castFormC h (φ i) := by
  ext v; simp [castFormC_apply]
private theorem castFormC_wedgeC_left {k k' l : ℕ} (h : k = k') (φ : V [⋀^Fin k]→L[ℝ] ℂ)
    (ψ : V [⋀^Fin l]→L[ℝ] ℂ) : wedgeC (castFormC h φ) ψ = castFormC (by omega) (wedgeC φ ψ) := by
  subst h; simp
private theorem castFormC_wedgeC_right {k l l' : ℕ} (h : l = l') (φ : V [⋀^Fin k]→L[ℝ] ℂ)
    (ψ : V [⋀^Fin l]→L[ℝ] ℂ) : wedgeC φ (castFormC h ψ) = castFormC (by omega) (wedgeC φ ψ) := by
  subst h; simp
private theorem castFormC_wedgeC_assoc {k l m : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) (ψ : V [⋀^Fin l]→L[ℝ] ℂ)
    (χ : V [⋀^Fin m]→L[ℝ] ℂ) :
    castFormC (Nat.add_assoc k l m) (wedgeC (wedgeC φ ψ) χ) = wedgeC φ (wedgeC ψ χ) := by
  ext v; rw [castFormC_apply, wedgeC_assoc]; rfl
private theorem castFormC_wedgeC_comm {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) (ψ : V [⋀^Fin l]→L[ℝ] ℂ) :
    castFormC (Nat.add_comm k l) (wedgeC φ ψ) = (-1 : ℂ) ^ (k * l) • wedgeC ψ φ := by
  ext v; rw [castFormC_apply, wedgeC_comm]; simp [Function.comp_def]
@[simp] theorem isOfType_castFormC_iff {J : V →L[ℝ] V} {k l p q : ℕ} (h : k = l)
    (φ : V [⋀^Fin k]→L[ℝ] ℂ) : (castFormC h φ).IsOfType J p q ↔ φ.IsOfType J p q := by subst h; simp
private theorem castFormC_wedgeC_four_swap {k₁ k₂ k₃ k₄ m : ℕ} (φ₁ : V [⋀^Fin k₁]→L[ℝ] ℂ)
    (φ₂ : V [⋀^Fin k₂]→L[ℝ] ℂ) (φ₃ : V [⋀^Fin k₃]→L[ℝ] ℂ) (φ₄ : V [⋀^Fin k₄]→L[ℝ] ℂ)
    (h₁ : (k₁ + k₂) + (k₃ + k₄) = m) (h₂ : (k₁ + k₃) + (k₂ + k₄) = m) :
    castFormC h₁ (wedgeC (wedgeC φ₁ φ₂) (wedgeC φ₃ φ₄)) =
      (-1 : ℂ) ^ (k₂ * k₃) • castFormC h₂ (wedgeC (wedgeC φ₁ φ₃) (wedgeC φ₂ φ₄)) := by
  have ha {a b c : ℕ} (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ)
      (γ : V [⋀^Fin c]→L[ℝ] ℂ) :
      wedgeC (wedgeC α β) γ = castFormC (Nat.add_assoc a b c).symm (wedgeC α (wedgeC β γ)) := by
    rw [← castFormC_wedgeC_assoc, castFormC_castFormC, castFormC_refl]
  have hc : wedgeC φ₂ φ₃ =
      (-1 : ℂ) ^ (k₂ * k₃) • castFormC (Nat.add_comm k₃ k₂) (wedgeC φ₃ φ₂) := by
    have h := congrArg (castFormC (Nat.add_comm k₃ k₂)) (castFormC_wedgeC_comm φ₂ φ₃)
    rwa [castFormC_castFormC, castFormC_refl, castFormC_smul] at h
  rw [ha φ₁ φ₂ (wedgeC φ₃ φ₄), castFormC_castFormC, ← castFormC_wedgeC_assoc φ₂ φ₃ φ₄,
    castFormC_wedgeC_right, castFormC_castFormC, hc, wedgeC_smul_left, wedgeC_smul_right,
    castFormC_smul, castFormC_wedgeC_left, castFormC_wedgeC_right, castFormC_castFormC, ha φ₃ φ₂ φ₄,
    castFormC_wedgeC_right, castFormC_castFormC, ← castFormC_wedgeC_assoc φ₁ φ₃ _,
    castFormC_castFormC]
/-- Constant `0`-form with complex scalar value `c`. -/
def constForm (c : ℂ) : V [⋀^Fin 0]→L[ℝ] ℂ := ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c
/-- Definitional formula for `TauCeti.constForm`. -/
theorem constForm_def (c : ℂ) :
    constForm (V := V) c = ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c := rfl
@[simp, grind =] theorem constForm_apply (c : ℂ) (v : Fin 0 → V) : constForm (V := V) c v = c := rfl
@[simp] theorem constForm_smul (a b : ℂ) : constForm (V := V) (a * b) = a • constForm b := by
  ext; rfl
@[simp] theorem wedgeC_constForm_right {k : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) (c : ℂ) :
    wedgeC φ (constForm c) = c • φ := by
  ext v; rw [wedgeC_apply_zero_right, constForm_apply]; simp [mul_comm]
/-- Pointwise complex conjugation of a `ℂ`-valued continuous alternating `k`-form. -/
def conjForm {k : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) : V [⋀^Fin k]→L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap φ
/-- Definitional formula for `TauCeti.conjForm`. -/
theorem conjForm_def {k : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) :
    conjForm φ = Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap φ := rfl
@[simp, grind =] theorem conjForm_apply {k : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    conjForm φ v = star (φ v) := rfl
@[simp] theorem conjForm_conjForm {k : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) : conjForm (conjForm φ) = φ := by
  ext v; simp
@[simp] theorem conjForm_zero {k : ℕ} : conjForm (0 : V [⋀^Fin k]→L[ℝ] ℂ) = 0 := by ext v; simp
@[simp] theorem conjForm_add {k : ℕ} (φ η : V [⋀^Fin k]→L[ℝ] ℂ) :
    conjForm (φ + η) = conjForm φ + conjForm η := by ext v; simp
@[simp] theorem conjForm_neg {k : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) : conjForm (-φ) = -conjForm φ := by
  ext v; simp
@[simp] theorem conjForm_smul {k : ℕ} (c : ℂ) (φ : V [⋀^Fin k]→L[ℝ] ℂ) :
    conjForm (c • φ) = star c • conjForm φ := by ext v; simp
@[simp] theorem conjForm_real_smul {k : ℕ} (r : ℝ) (φ : V [⋀^Fin k]→L[ℝ] ℂ) :
    conjForm (r • φ) = r • conjForm φ := by ext v; simp [Complex.real_smul]
/-- Complex conjugation distributes over finite sums of forms. -/
theorem conjForm_sum {k : ℕ} {ι : Type*} (s : Finset ι) (φ : ι → V [⋀^Fin k]→L[ℝ] ℂ) :
    conjForm (∑ i ∈ s, φ i) = ∑ i ∈ s, conjForm (φ i) := by ext v; simp
/-- Complex conjugation distributes over the wedge product `wedgeC`. -/
@[simp] theorem conjForm_wedgeC {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) (ψ : V [⋀^Fin l]→L[ℝ] ℂ) :
    conjForm (wedgeC φ ψ) = wedgeC (conjForm φ) (conjForm ψ) :=
  compContinuousAlternatingMap_pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.mul ℝ ℂ).continuous₂ (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.mul ℝ ℂ).continuous₂ Complex.conjCLE.toContinuousLinearMap
    Complex.conjCLE.toContinuousLinearMap Complex.conjCLE.toContinuousLinearMap (by simp) φ ψ
/-- On a real seminormed space, `conjForm` distributes over `wedgeMul`. -/
theorem conjForm_wedgeMul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}
    (φ : E [⋀^Fin k]→L[ℝ] ℂ) (ψ : E [⋀^Fin l]→L[ℝ] ℂ) :
    conjForm (wedgeMul φ ψ) = wedgeMul (conjForm φ) (conjForm ψ) := by
  simp only [← wedgeC_eq_wedgeMul, conjForm_wedgeC]
/-- Complex conjugation exchanges bidegrees `(p, q)` and `(q, p)`. -/
theorem isOfType_conjForm {J : V →L[ℝ] V} {k p q : ℕ} {φ : V [⋀^Fin k]→L[ℝ] ℂ}
    (hφ : φ.IsOfType J p q) : (conjForm φ).IsOfType J q p :=
  hφ.compContinuousAlternatingMap_of_map_smul_conj (fun c x ↦ by simp)
@[simp] theorem isOfType_conjForm_iff {J : V →L[ℝ] V} {k p q : ℕ} {φ : V [⋀^Fin k]→L[ℝ] ℂ} :
    (conjForm φ).IsOfType J q p ↔ φ.IsOfType J p q :=
  ⟨fun h ↦ by simpa using isOfType_conjForm h, isOfType_conjForm⟩
private def wedgeOneProd : ∀ {i : ℕ}, (Fin i → V [⋀^Fin 1]→L[ℝ] ℂ) → V [⋀^Fin i]→L[ℝ] ℂ
  | 0, _ => constForm 1
  | _ + 1, α => wedgeC (wedgeOneProd (α ∘ Fin.castSucc)) (α (Fin.last _))
private theorem conjForm_wedgeOneProd : ∀ {i : ℕ} (α : Fin i → V [⋀^Fin 1]→L[ℝ] ℂ),
    conjForm (wedgeOneProd α) = wedgeOneProd (fun m ↦ conjForm (α m))
  | 0, _ => by ext v; simp [wedgeOneProd]
  | _ + 1, α => by
    simp only [wedgeOneProd, conjForm_wedgeC, conjForm_wedgeOneProd (α ∘ Fin.castSucc)]; rfl
private theorem isOfType_wedgeOneProd {J : V →L[ℝ] V} : ∀ {i : ℕ} {α : Fin i → V [⋀^Fin 1]→L[ℝ] ℂ},
    (∀ m, (α m).IsOfType J 1 0) → (wedgeOneProd α).IsOfType J i 0
  | 0, _, _ => isOfType_zero_zero _ _
  | _ + 1, _, hα => isOfType_wedgeC (isOfType_wedgeOneProd fun m ↦ hα m.castSucc) (hα _)
/-- Left-associated iterated wedge product of `i` complex `2`-forms (degree `2 * i`). -/
def wedgeTwoProd : ∀ {i : ℕ}, (Fin i → V [⋀^Fin 2]→L[ℝ] ℂ) → V [⋀^Fin (2 * i)]→L[ℝ] ℂ
  | 0, _ => constForm 1
  | i + 1, β => castFormC (by omega) (wedgeC (wedgeTwoProd (β ∘ Fin.castSucc)) (β (Fin.last i)))
@[simp] theorem wedgeTwoProd_zero (β : Fin 0 → V [⋀^Fin 2]→L[ℝ] ℂ) : wedgeTwoProd β = constForm 1 :=
  rfl
@[simp] theorem wedgeTwoProd_succ {i : ℕ} (β : Fin (i + 1) → V [⋀^Fin 2]→L[ℝ] ℂ) :
    wedgeTwoProd β =
      castFormC (by omega) (wedgeC (wedgeTwoProd (β ∘ Fin.castSucc)) (β (Fin.last i))) := rfl
private theorem wedgeTwoProd_smul_const : ∀ {i : ℕ} (c : ℂ) (β : Fin i → V [⋀^Fin 2]→L[ℝ] ℂ),
    wedgeTwoProd (fun m ↦ c • β m) = c ^ i • wedgeTwoProd β
  | 0, _, _ => by simp
  | i + 1, c, β => by
    rw [wedgeTwoProd_succ, wedgeTwoProd_succ]
    change castFormC _ (wedgeC (wedgeTwoProd (fun m : Fin i ↦ c • (β ∘ Fin.castSucc) m))
      (c • β (Fin.last i))) = _
    rw [wedgeTwoProd_smul_const c (β ∘ Fin.castSucc), wedgeC_smul_left, wedgeC_smul_right,
      castFormC_smul, castFormC_smul, smul_smul, ← pow_succ]
private theorem wedgeTwoProd_sum_univ {κ : Type*} [Fintype κ] :
    ∀ {i : ℕ} (β : Fin i → κ → V [⋀^Fin 2]→L[ℝ] ℂ),
      wedgeTwoProd (fun m ↦ ∑ u : κ, β m u) = ∑ u : (Fin i → κ), wedgeTwoProd (fun m ↦ β m (u m))
  | 0, _ => by simp
  | i + 1, β => by
    rw [wedgeTwoProd_succ]
    change castFormC _ (wedgeC (wedgeTwoProd (fun m : Fin i ↦ ∑ u : κ, β m.castSucc u))
      (∑ u : κ, β (Fin.last i) u)) = _
    rw [wedgeTwoProd_sum_univ (fun m u ↦ β m.castSucc u), wedgeC_sum_left]
    simp_rw [wedgeC_sum_right, castFormC_sum]; rw [← Finset.sum_product']
    let e : (Fin i → κ) × κ ≃ (Fin (i + 1) → κ) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun u ↦ (Fin.init u, u (Fin.last i))
        left_inv := fun ⟨a, b⟩ ↦ by ext m <;> simp [Fin.init]
        right_inv := fun u ↦ by ext m; exact Fin.lastCases (by simp) (by simp [Fin.init]) m }
    refine Fintype.sum_equiv e _ _ fun ⟨u_init, u_last⟩ ↦ ?_
    simp only [wedgeTwoProd_succ, e, Equiv.coe_fn_mk, Fin.snoc_last]
    congr 1; congr 1; congr 1; ext m v; simp [Fin.snoc_castSucc]
private theorem wedgeTwoProd_wedgeC_oneForm : ∀ {i : ℕ} (α β : Fin i → V [⋀^Fin 1]→L[ℝ] ℂ),
    wedgeTwoProd (fun m ↦ wedgeC (α m) (β m)) = (-1 : ℂ) ^ (i * (i - 1) / 2) •
      castFormC (two_mul i).symm (wedgeC (wedgeOneProd α) (wedgeOneProd β))
  | 0, _, _ => by simp [wedgeOneProd]
  | i + 1, α, β => by
    rw [wedgeTwoProd_succ]
    change castFormC _ (wedgeC (wedgeTwoProd (fun m ↦ wedgeC ((α ∘ Fin.castSucc) m)
      ((β ∘ Fin.castSucc) m))) (wedgeC (α (Fin.last i)) (β (Fin.last i)))) = _
    rw [wedgeTwoProd_wedgeC_oneForm (α ∘ Fin.castSucc) (β ∘ Fin.castSucc),
      wedgeC_smul_left, castFormC_smul, castFormC_wedgeC_left, castFormC_castFormC,
      castFormC_wedgeC_four_swap _ _ _ _ _ (two_mul (i + 1)).symm, smul_smul, ← pow_add]
    have hexp : i * (i - 1) / 2 + i * 1 = (i + 1) * i / 2 := by
      rcases i with _ | j; · simp
      rw [Nat.add_sub_cancel, mul_one, show (j + 1 + 1) * (j + 1) = (j + 1) * j + 2 * (j + 1) by
        ring, Nat.add_mul_div_left _ _ two_pos]
    rw [hexp, Nat.add_sub_cancel]; rfl
end ExteriorAlgebra

/-! ### Part 2: Weak and Strong Positivity of $(p,p)$-Forms -/

section PPFormPositivity
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Interleaved real `2p`-tuple `(v 0, J (v 0), v 1, J (v 1), ..., v (p - 1), J (v (p - 1)))`. -/
def interleaveJ (J : V →L[ℝ] V) {p : ℕ} (v : Fin p → V) : Fin (2 * p) → V :=
  fun m ↦ if m.1 % 2 = 0 then v ⟨m.1 / 2, by omega⟩ else J (v ⟨m.1 / 2, by omega⟩)
/-- Definitional formula for `TauCeti.interleaveJ`. -/
theorem interleaveJ_def (J : V →L[ℝ] V) {p : ℕ} (v : Fin p → V) : interleaveJ J v =
    fun m ↦ if m.1 % 2 = 0 then v ⟨m.1 / 2, by omega⟩ else J (v ⟨m.1 / 2, by omega⟩) := rfl
@[simp, grind =] theorem interleaveJ_apply (J : V →L[ℝ] V) {p : ℕ} (v : Fin p → V)
    (m : Fin (2 * p)) : interleaveJ J v m =
      if m.1 % 2 = 0 then v ⟨m.1 / 2, by omega⟩ else J (v ⟨m.1 / 2, by omega⟩) := rfl
@[simp] theorem interleaveJ_one (J : V →L[ℝ] V) (v : V) :
    interleaveJ J ![v] = ![v, J v] := by ext m; fin_cases m <;> simp
/-- Weak nonnegativity of a `(p, p)`-form `φ` for `J`: `φ` has type `(p, p)` and evaluates to a
nonnegative real number on every interleaved pair `(v 0, J (v 0), ..., v (p - 1), J (v (p - 1)))`.
-/
def IsWeaklyNonnegPPForm (J : V →L[ℝ] V) (p : ℕ) (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) : Prop :=
  φ.IsOfType J p p ∧ ∀ v : Fin p → V, (φ (interleaveJ J v)).im = 0 ∧ 0 ≤ (φ (interleaveJ J v)).re
/-- Definitional equality for `TauCeti.IsWeaklyNonnegPPForm`. -/
theorem isWeaklyNonnegPPForm_def (J : V →L[ℝ] V) (p : ℕ) (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :
    IsWeaklyNonnegPPForm J p φ = (φ.IsOfType J p p ∧ ∀ v : Fin p → V,
      (φ (interleaveJ J v)).im = 0 ∧ 0 ≤ (φ (interleaveJ J v)).re) := rfl
@[simp, grind =] theorem isWeaklyNonnegPPForm_iff (J : V →L[ℝ] V) (p : ℕ)
    (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) : IsWeaklyNonnegPPForm J p φ ↔ φ.IsOfType J p p ∧
      ∀ v : Fin p → V, (φ (interleaveJ J v)).im = 0 ∧ 0 ≤ (φ (interleaveJ J v)).re := Iff.rfl
/-- The zero `(p, p)`-form is weakly nonnegative. -/
theorem isWeaklyNonnegPPForm_zero (J : V →L[ℝ] V) (p : ℕ) :
    IsWeaklyNonnegPPForm J p (0 : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :=
  ⟨isOfType_zero_iff.mpr (two_mul p).symm, fun _ ↦ ⟨rfl, le_rfl⟩⟩
/-- Weak `(p, p)`-nonnegativity is closed under addition. -/
theorem IsWeaklyNonnegPPForm.add {J : V →L[ℝ] V} {p : ℕ} {φ η : V [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hφ : IsWeaklyNonnegPPForm J p φ) (hη : IsWeaklyNonnegPPForm J p η) :
    IsWeaklyNonnegPPForm J p (φ + η) :=
  ⟨hφ.1.add hη.1, fun v ↦
    ⟨by simp [(hφ.2 v).1, (hη.2 v).1], by simp [add_nonneg (hφ.2 v).2 (hη.2 v).2]⟩⟩
/-- Weak `(p, p)`-nonnegativity is closed under nonnegative real scaling. -/
theorem IsWeaklyNonnegPPForm.smul_nonneg {J : V →L[ℝ] V} {p : ℕ} {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hφ : IsWeaklyNonnegPPForm J p φ) {c : ℝ} (hc : 0 ≤ c) : IsWeaklyNonnegPPForm J p (c • φ) :=
  ⟨by rw [← Complex.coe_smul]; exact hφ.1.smul c,
    fun v ↦ ⟨by simp [(hφ.2 v).1], by simp [mul_nonneg hc (hφ.2 v).2]⟩⟩
/-- Weak `(p, p)`-nonnegativity is closed under finite sums. -/
theorem IsWeaklyNonnegPPForm.sum {J : V →L[ℝ] V} {p : ℕ} {ι : Type*} (s : Finset ι)
    {φ : ι → V [⋀^Fin (2 * p)]→L[ℝ] ℂ} (hφ : ∀ i ∈ s, IsWeaklyNonnegPPForm J p (φ i)) :
    IsWeaklyNonnegPPForm J p (∑ i ∈ s, φ i) :=
  Finset.sum_induction φ (IsWeaklyNonnegPPForm J p) (fun _ _ ↦ .add)
    (isWeaklyNonnegPPForm_zero J p) hφ
/-- Elementary strongly nonnegative `(p, p)`-form `i^(p^2) • (ψ ∧ conjForm ψ)`. -/
def strongPPAtom {p : ℕ} (ψ : V [⋀^Fin p]→L[ℝ] ℂ) : V [⋀^Fin (2 * p)]→L[ℝ] ℂ :=
  Complex.I ^ (p ^ 2) • castFormC (two_mul p).symm (wedgeC ψ (conjForm ψ))
/-- Definitional formula for `TauCeti.strongPPAtom`. -/
theorem strongPPAtom_def {p : ℕ} (ψ : V [⋀^Fin p]→L[ℝ] ℂ) :
    strongPPAtom ψ = Complex.I ^ (p ^ 2) • castFormC (two_mul p).symm (wedgeC ψ (conjForm ψ)) := rfl
@[simp] theorem strongPPAtom_zero (p : ℕ) : strongPPAtom (0 : V [⋀^Fin p]→L[ℝ] ℂ) = 0 := by
  simp [strongPPAtom_def]
/-- If `ψ` has type `(p, 0)`, then `strongPPAtom ψ` has type `(p, p)`. -/
theorem isOfType_strongPPAtom {J : V →L[ℝ] V} {p : ℕ} {ψ : V [⋀^Fin p]→L[ℝ] ℂ}
    (hψ : ψ.IsOfType J p 0) : (strongPPAtom ψ).IsOfType J p p := by
  rw [strongPPAtom_def]
  have h := (isOfType_castFormC_iff (two_mul p).symm (wedgeC ψ (conjForm ψ))).mpr
    (isOfType_wedgeC hψ (isOfType_conjForm hψ))
  rw [Nat.add_zero, Nat.zero_add] at h; exact h.smul _
private theorem wedgeC_strongPPAtom {p q : ℕ} (ψ : V [⋀^Fin p]→L[ℝ] ℂ) (η : V [⋀^Fin q]→L[ℝ] ℂ) :
    castFormC (by omega) (wedgeC (strongPPAtom ψ) (strongPPAtom η)) =
      strongPPAtom (wedgeC ψ η) := by
  simp only [strongPPAtom_def, wedgeC_smul_left, wedgeC_smul_right, castFormC_smul, smul_smul,
    conjForm_wedgeC]
  rw [castFormC_wedgeC_left, castFormC_wedgeC_right, castFormC_castFormC, castFormC_castFormC,
    castFormC_wedgeC_four_swap _ _ _ _ _ (two_mul (p + q)).symm, smul_smul]; congr 1
  rw [show (-1 : ℂ) ^ (p * q) = Complex.I ^ (2 * p * q) by
    rw [show (-1 : ℂ) = Complex.I ^ 2 from Complex.I_sq.symm, ← pow_mul]; congr 1; ring,
    ← pow_add, ← pow_add]; congr 1; ring
/-- Strong sum-of-squares nonnegativity of a `(p, p)`-form for `J`: a finite nonnegative real
linear combination of `i^(p^2) • (ψ ∧ conjForm ψ)` with `ψ` of type `(p, 0)`. -/
def IsStrongNonnegPPForm (J : V →L[ℝ] V) (p : ℕ) (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ) (ψ : Fin m → V [⋀^Fin p]→L[ℝ] ℂ),
    (∀ j, 0 ≤ c j) ∧ (∀ j, (ψ j).IsOfType J p 0) ∧ φ = ∑ j : Fin m, c j • strongPPAtom (ψ j)
/-- Definitional equality for `TauCeti.IsStrongNonnegPPForm`. -/
theorem isStrongNonnegPPForm_def (J : V →L[ℝ] V) (p : ℕ) (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :
    IsStrongNonnegPPForm J p φ = (∃ (m : ℕ) (c : Fin m → ℝ) (ψ : Fin m → V [⋀^Fin p]→L[ℝ] ℂ),
      (∀ j, 0 ≤ c j) ∧ (∀ j, (ψ j).IsOfType J p 0) ∧
      φ = ∑ j : Fin m, c j • strongPPAtom (ψ j)) := rfl
@[simp, grind =] theorem isStrongNonnegPPForm_iff (J : V →L[ℝ] V) (p : ℕ)
    (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :
    IsStrongNonnegPPForm J p φ ↔ ∃ (m : ℕ) (c : Fin m → ℝ) (ψ : Fin m → V [⋀^Fin p]→L[ℝ] ℂ),
      (∀ j, 0 ≤ c j) ∧ (∀ j, (ψ j).IsOfType J p 0) ∧
      φ = ∑ j : Fin m, c j • strongPPAtom (ψ j) := Iff.rfl
/-- The zero `(p, p)`-form is strongly nonnegative. -/
theorem isStrongNonnegPPForm_zero (J : V →L[ℝ] V) (p : ℕ) :
    IsStrongNonnegPPForm J p (0 : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, by simp⟩
/-- Every elementary atom `strongPPAtom ψ` with `ψ` of type `(p, 0)` is strongly nonnegative. -/
theorem isStrongNonnegPPForm_strongPPAtom {J : V →L[ℝ] V} {p : ℕ} {ψ : V [⋀^Fin p]→L[ℝ] ℂ}
    (hψ : ψ.IsOfType J p 0) : IsStrongNonnegPPForm J p (strongPPAtom ψ) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ ψ, fun _ ↦ zero_le_one, fun _ ↦ hψ, by simp⟩
/-- Every strongly nonnegative `(p, p)`-form has bidegree `(p, p)`. -/
theorem IsStrongNonnegPPForm.isOfType {J : V →L[ℝ] V} {p : ℕ} {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hφ : IsStrongNonnegPPForm J p φ) : φ.IsOfType J p p := by
  rcases hφ with ⟨m, c, ψ, -, hψ, rfl⟩
  refine Finset.sum_induction _ (fun α : V [⋀^Fin (2 * p)]→L[ℝ] ℂ ↦ α.IsOfType J p p)
    (fun _ _ ↦ ContinuousAlternatingMap.IsOfType.add)
    (isOfType_zero_iff.mpr (two_mul p).symm) fun j _ ↦ ?_
  rw [← Complex.coe_smul]; exact (isOfType_strongPPAtom (hψ j)).smul (c j)
/-- Strong `(p, p)`-nonnegativity is closed under nonnegative real scaling. -/
theorem IsStrongNonnegPPForm.smul_nonneg {J : V →L[ℝ] V} {p : ℕ} {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hφ : IsStrongNonnegPPForm J p φ) {r : ℝ} (hr : 0 ≤ r) : IsStrongNonnegPPForm J p (r • φ) := by
  rcases hφ with ⟨m, c, ψ, hc, hψ, rfl⟩
  refine ⟨m, fun j ↦ r * c j, ψ, fun j ↦ mul_nonneg hr (hc j), hψ, ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]
/-- Strong `(p, p)`-nonnegativity is closed under addition. -/
theorem IsStrongNonnegPPForm.add {J : V →L[ℝ] V} {p : ℕ} {φ η : V [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hφ : IsStrongNonnegPPForm J p φ) (hη : IsStrongNonnegPPForm J p η) :
    IsStrongNonnegPPForm J p (φ + η) := by
  rcases hφ with ⟨m₁, c₁, ψ₁, hc₁, hψ₁, rfl⟩; rcases hη with ⟨m₂, c₂, ψ₂, hc₂, hψ₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.addCases c₁ c₂, Fin.addCases ψ₁ ψ₂,
    fun j ↦ Fin.addCases (fun i ↦ by simpa using hc₁ i) (fun i ↦ by simpa using hc₂ i) j,
    fun j ↦ Fin.addCases (fun i ↦ by simpa using hψ₁ i) (fun i ↦ by simpa using hψ₂ i) j, ?_⟩
  rw [Fin.sum_univ_add]; simp [Fin.addCases_left, Fin.addCases_right]
/-- Strong `(p, p)`-nonnegativity is closed under finite sums. -/
theorem IsStrongNonnegPPForm.sum {J : V →L[ℝ] V} {p : ℕ} {ι : Type*} (s : Finset ι)
    {φ : ι → V [⋀^Fin (2 * p)]→L[ℝ] ℂ} (hφ : ∀ i ∈ s, IsStrongNonnegPPForm J p (φ i)) :
    IsStrongNonnegPPForm J p (∑ i ∈ s, φ i) :=
  Finset.sum_induction φ (IsStrongNonnegPPForm J p) (fun _ _ ↦ .add)
    (isStrongNonnegPPForm_zero J p) hφ
/-- Strong `(p, p)`-nonnegativity is closed under the wedge product. -/
theorem IsStrongNonnegPPForm.wedge {J : V →L[ℝ] V} {p q : ℕ} {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    {η : V [⋀^Fin (2 * q)]→L[ℝ] ℂ} (hφ : IsStrongNonnegPPForm J p φ)
    (hη : IsStrongNonnegPPForm J q η) :
    IsStrongNonnegPPForm J (p + q) (castFormC (by omega) (wedgeC φ η)) := by
  rcases hφ with ⟨m₁, c₁, ψ₁, hc₁, hψ₁, rfl⟩; rcases hη with ⟨m₂, c₂, ψ₂, hc₂, hψ₂, rfl⟩
  rw [wedgeC_sum_left]; simp_rw [wedgeC_sum_right, castFormC_sum]
  refine .sum Finset.univ fun i _ ↦ .sum Finset.univ fun j _ ↦ ?_
  rw [wedgeC_real_smul_left, wedgeC_real_smul_right, castFormC_real_smul, castFormC_real_smul,
    wedgeC_strongPPAtom]
  exact ((isStrongNonnegPPForm_strongPPAtom (isOfType_wedgeC (hψ₁ i) (hψ₂ j))).smul_nonneg
    (hc₂ j)).smul_nonneg (hc₁ i)

section StrongImpliesWeak
private theorem curryLeft_alternatingDerivation (J : V →L[ℝ] V) {p : ℕ}
    (ψ : V [⋀^Fin (p + 1)]→L[ℝ] ℂ) (u : V) :
    curryLeftTopological (J.alternatingDerivation ψ) u =
      J.alternatingDerivation (curryLeftTopological ψ u) + curryLeftTopological ψ (J u) := by
  ext w; simp only [curryLeftTopological_apply_apply, alternatingDerivation_apply,
    ContinuousAlternatingMap.add_apply, Fin.sum_univ_succ, Matrix.vecCons, Fin.update_cons_zero,
    Fin.cons_zero, Fin.cons_succ, ← Fin.cons_update]; exact add_comm _ _
private theorem curryLeft_apply_J_p_zero {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v) {p : ℕ}
    {ψ : V [⋀^Fin (p + 1)]→L[ℝ] ℂ} (hψ : ψ.IsOfType J (p + 1) 0) (u : V) :
    curryLeftTopological ψ (J u) = Complex.I • curryLeftTopological ψ u := by
  have hdu := curryLeft_alternatingDerivation J ψ u
  have hdJu := curryLeft_alternatingDerivation J ψ (J u)
  rw [hψ.alternatingDerivation_eq, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hdu hdJu
  have hsmul (c : ℂ) (v : V) : curryLeftTopological (c • ψ) v = c • curryLeftTopological ψ v := by
    ext w; simp [curryLeftTopological_apply_apply]
  rw [hsmul] at hdu hdJu; rw [hJ u, map_neg (curryLeftTopological ψ) u] at hdJu
  set η : V [⋀^Fin p]→L[ℝ] ℂ := curryLeftTopological ψ (J u) - Complex.I • curryLeftTopological ψ u
  have hdη : J.alternatingDerivation η = (((p : ℂ) + 2) * Complex.I) • η := by
    have h1 : J.alternatingDerivation (curryLeftTopological ψ u) =
        (((p : ℂ) + 1) * Complex.I) • curryLeftTopological ψ u - curryLeftTopological ψ (J u) :=
      eq_sub_of_add_eq hdu.symm
    have h2 : J.alternatingDerivation (curryLeftTopological ψ (J u)) =
        (((p : ℂ) + 1) * Complex.I) • curryLeftTopological ψ (J u) + curryLeftTopological ψ u := by
      linear_combination (norm := module) -hdJu
    simp only [η, map_sub, map_smul, h1, h2]; ext w
    simp only [ContinuousAlternatingMap.coe_sub, ContinuousAlternatingMap.coe_add,
      ContinuousAlternatingMap.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (curryLeftTopological ψ u w) * Complex.I_sq
  let g : Polynomial ℂ := ∏ pq ∈ Finset.antidiagonal p,
    (Polynomial.X - Polynomial.C (((pq.1 : ℂ) - pq.2) * Complex.I))
  have hg0 : Polynomial.aeval
      (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin p]→L[ℝ] ℂ)) g = 0 :=
    J.aeval_alternatingDerivation_eq_zero hJ fun a b hab ↦ by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_antidiagonal (a := (a, b)).mpr hab) (by simp)
  have hgeval : (Polynomial.aeval
      (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin p]→L[ℝ] ℂ)) g) η =
      g.eval (((p : ℂ) + 2) * Complex.I) • η := Module.End.aeval_apply_of_mem_apply_eq_smul hdη
  rw [hg0, LinearMap.zero_apply] at hgeval
  have hne : g.eval (((p : ℂ) + 2) * Complex.I) ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [show ((p : ℂ) + 2) * Complex.I - ((a : ℂ) - b) * Complex.I =
        (((p + 2 - (a - b) : ℤ) : ℂ) * Complex.I) by push_cast; ring]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
  exact sub_eq_zero.mp ((smul_eq_zero.mp hgeval.symm).resolve_left hne)
private theorem curryLeft_isOfType_p_zero {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v) {p : ℕ}
    {ψ : V [⋀^Fin (p + 1)]→L[ℝ] ℂ} (hψ : ψ.IsOfType J (p + 1) 0) (u : V) :
    (curryLeftTopological ψ u).IsOfType J p 0 := by
  refine isOfType_iff.mpr ⟨Nat.add_zero p, ?_⟩
  have hdu := curryLeft_alternatingDerivation J ψ u
  rw [hψ.alternatingDerivation_eq, curryLeft_apply_J_p_zero hJ hψ u] at hdu
  ext w; have hw := congrArg (fun f ↦ f w) hdu
  simp only [curryLeftTopological_apply_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, sub_zero] at hw ⊢; linear_combination -hw
private theorem curryLeft_conjForm {p : ℕ} (ψ : V [⋀^Fin (p + 1)]→L[ℝ] ℂ) (u : V) :
    curryLeftTopological (conjForm ψ) u = conjForm (curryLeftTopological ψ u) := by
  ext w; simp [curryLeftTopological_apply_apply, conjForm_apply]
private theorem curryLeft_curryLeft_J_p_zero {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v) {p : ℕ}
    {ψ : V [⋀^Fin (p + 2)]→L[ℝ] ℂ} (hψ : ψ.IsOfType J (p + 2) 0) (u : V) :
    curryLeftTopological (curryLeftTopological ψ u) (J u) = 0 := by
  rw [curryLeft_apply_J_p_zero hJ (curryLeft_isOfType_p_zero hJ hψ u),
    curryLeftTopological_curryLeftTopological, smul_zero]
private theorem interleaveJ_succ (J : V →L[ℝ] V) {p : ℕ} (v : Fin (p + 1) → V) :
    interleaveJ J v = Matrix.vecCons (v 0) (Matrix.vecCons (J (v 0)) (interleaveJ J (Fin.tail v))) ∘
      Fin.cast (by omega) := by
  ext ⟨n, hn⟩; rcases n with _ | (_ | n)
  · simp [interleaveJ_apply]
  · simp [interleaveJ_apply, Nat.mod_eq_of_lt (by omega : 1 < 2 * (p + 1))]
  · simp only [Function.comp_apply, Fin.cast_mk, Matrix.vecCons]
    rw [show (⟨n + 1 + 1, _⟩ : Fin (2 * p + 1 + 1)) = ((⟨n, by omega⟩ : Fin (2 * p)).succ).succ
      from Fin.ext (by simp), Fin.cons_succ, Fin.cons_succ]
    simp only [interleaveJ_apply, Fin.tail_def, Fin.val_succ,
      show (n + 1 + 1) % 2 = n % 2 by omega]; split_ifs
    · apply congrArg v; ext; simp; omega
    · apply congrArg (fun k ↦ J (v k)); ext; simp; omega
private theorem wedgeC_apply_vecCons {k l : ℕ} (φ : V [⋀^Fin (k + 1)]→L[ℝ] ℂ)
    (ψ : V [⋀^Fin (l + 1)]→L[ℝ] ℂ) (u : V) (w : Fin (k + 1 + l) → V) :
    wedgeC φ ψ (Matrix.vecCons u w ∘ Fin.cast (show (k + 1) + (l + 1) = k + 1 + l + 1 by omega)) =
      wedgeC (curryLeftTopological (n := k) φ u) ψ
        (w ∘ Fin.cast (show k + (l + 1) = k + 1 + l by omega)) +
      (-1 : ℝ) ^ (k + 1) • wedgeC φ (curryLeftTopological (n := l) ψ u) w := by
  have h1 : wedgeC φ ψ (Matrix.vecCons u w ∘
      Fin.cast (show (k + 1) + (l + 1) = k + 1 + l + 1 by omega)) =
      curryLeftTopological (n := k + 1 + l) (wedgeC (k := k + 1) (l := l + 1) φ ψ) u w := by
    rw [curryLeftTopological_apply_apply]; congr 1
  rw [h1, wedgeC_def, curryLeftTopological_pairedWedge (k := k) (l := l)]; rfl
/-- Exact evaluation formula for `strongPPAtom ψ` on an interleaved complex-pair tuple. -/
theorem strongPPAtom_apply_interleaveJ {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v) :
    ∀ {p : ℕ} {ψ : V [⋀^Fin p]→L[ℝ] ℂ}, ψ.IsOfType J p 0 → ∀ v : Fin p → V,
      strongPPAtom ψ (interleaveJ J v) = (((2 : ℝ) ^ p * ‖ψ v‖ ^ 2 : ℝ) : ℂ)
  | 0, ψ, _, v => by
    have h0 (w : Fin 0 → V) : w = 0 := Subsingleton.elim w 0
    rw [strongPPAtom_def, ContinuousAlternatingMap.smul_apply, castFormC_apply,
      wedgeC_apply_zero_right, conjForm_apply, h0 (interleaveJ J v ∘ _), h0 v]
    simp [Complex.mul_conj']
  | p + 1, ψ, hψ, v => by
    set u := v 0; set v' := Fin.tail v
    have hψu := curryLeft_isOfType_p_zero hJ hψ u
    have hψJu := curryLeft_apply_J_p_zero hJ hψ u
    have hcJu : curryLeftTopological (conjForm ψ) (J u) =
        (-Complex.I) • conjForm (curryLeftTopological ψ u) := by
      rw [curryLeft_conjForm, hψJu, conjForm_smul, Complex.star_def, Complex.conj_I]
    have hrec : wedgeC ψ (conjForm ψ) (interleaveJ J v ∘ Fin.cast (two_mul (p + 1)).symm) =
        (2 * (-1 : ℂ) ^ p * (-Complex.I)) *
          wedgeC (curryLeftTopological ψ u) (conjForm (curryLeftTopological ψ u))
            (interleaveJ J v' ∘ Fin.cast (two_mul p).symm) := by
      have harg : interleaveJ J v ∘ Fin.cast (two_mul (p + 1)).symm =
          Matrix.vecCons u (Matrix.vecCons (J u) (interleaveJ J v') ∘
            Fin.cast (show p + 1 + p = 2 * p + 1 by omega)) ∘
            Fin.cast (show (p + 1) + (p + 1) = p + 1 + p + 1 by omega) := by
        rw [interleaveJ_succ]; ext ⟨n, hn⟩; rcases n with _ | n <;> rfl
      rw [harg, wedgeC_apply_vecCons]; rcases p with _ | q
      · simp only [Nat.zero_add, pow_one, neg_one_smul, wedgeC_apply_zero_left,
          wedgeC_apply_zero_right]
        have h3 : (curryLeftTopological ψ u) 0 = ψ ![u] := by
          rw [curryLeftTopological_apply_apply]; congr 1; ext j; fin_cases j; rfl
        rw [show ((Matrix.vecCons (J u) (interleaveJ J v') ∘
              Fin.cast (show 0 + 1 + 0 = 2 * 0 + 1 by omega)) ∘
              Fin.cast (show 0 + (0 + 1) = 0 + 1 + 0 by omega)) ∘
              Fin.cast (Nat.zero_add 1).symm = ![J u] by ext j; fin_cases j; rfl,
          show Matrix.vecCons (J u) (interleaveJ J v') ∘
              Fin.cast (show 0 + 1 + 0 = 2 * 0 + 1 by omega) = ![J u] by ext j; fin_cases j; rfl,
          show interleaveJ J v' ∘ Fin.cast (two_mul 0).symm = 0 from funext fun i ↦ Fin.elim0 i,
          show (conjForm ψ) ![J u] = (-Complex.I) * star (ψ ![u]) by
            simpa [curryLeftTopological_apply_apply] using congrArg (fun f ↦ f ![]) hcJu,
          show ψ ![J u] = Complex.I * ψ ![u] by
            simpa [curryLeftTopological_apply_apply] using congrArg (fun f ↦ f ![]) hψJu,
          curryLeft_conjForm, conjForm_apply, h3]; ring
      · have h2q : q + 1 + (q + 1) = 2 * (q + 1) := by omega
        have h2q' : q + 1 + 1 + q = 2 * (q + 1) := by omega
        have hzero_c : curryLeftTopological (curryLeftTopological (conjForm ψ) u) (J u) = 0 := by
          rw [curryLeft_conjForm, curryLeft_conjForm, curryLeft_curryLeft_J_p_zero hJ hψ u,
            conjForm_zero]
        rw [show (Matrix.vecCons (J u) (interleaveJ J v') ∘
              Fin.cast (show q + 1 + 1 + (q + 1) = 2 * (q + 1) + 1 by omega)) ∘
              Fin.cast (show q + 1 + (q + 1 + 1) = q + 1 + 1 + (q + 1) by omega) =
              Matrix.vecCons (J u) (interleaveJ J v' ∘ Fin.cast h2q) ∘
                Fin.cast (show (q + 1) + (q + 1 + 1) = q + 1 + (q + 1) + 1 by omega) by
            ext ⟨n, hn⟩; rcases n with _ | n <;> rfl,
          show Matrix.vecCons (J u) (interleaveJ J v') ∘
              Fin.cast (show q + 1 + 1 + (q + 1) = 2 * (q + 1) + 1 by omega) =
              Matrix.vecCons (J u) (interleaveJ J v' ∘ Fin.cast h2q') ∘
                Fin.cast (show (q + 1 + 1) + (q + 1) = q + 1 + 1 + q + 1 by omega) by
            ext ⟨n, hn⟩; rcases n with _ | n <;> rfl,
          wedgeC_apply_vecCons, wedgeC_apply_vecCons,
          curryLeft_curryLeft_J_p_zero hJ hψ u, hzero_c, wedgeC_zero_left, wedgeC_zero_right]
        simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero, zero_add, add_zero,
          hcJu, hψJu, curryLeft_conjForm, wedgeC_smul_right, wedgeC_smul_left,
          ContinuousAlternatingMap.smul_apply, Complex.real_smul, Complex.ofReal_pow,
          Complex.ofReal_neg, Complex.ofReal_one, smul_eq_mul]
        rw [show (interleaveJ J v' ∘ Fin.cast h2q') ∘
              Fin.cast (show q + 1 + (q + 1) = q + 1 + 1 + q by omega) =
              interleaveJ J v' ∘ Fin.cast (two_mul (q + 1)).symm from rfl,
          show interleaveJ J v' ∘ Fin.cast h2q =
              interleaveJ J v' ∘ Fin.cast (two_mul (q + 1)).symm from rfl, pow_succ]; ring
    rw [strongPPAtom_def, ContinuousAlternatingMap.smul_apply, castFormC_apply, smul_eq_mul, hrec]
    have hcoeff : Complex.I ^ ((p + 1) ^ 2) * (2 * (-1 : ℂ) ^ p * (-Complex.I)) =
        2 * Complex.I ^ (p ^ 2) := by
      have h1 : Complex.I ^ ((p + 1) ^ 2) = Complex.I ^ (p ^ 2) * (-1 : ℂ) ^ p * Complex.I := by
        rw [show (p + 1) ^ 2 = p ^ 2 + 2 * p + 1 by ring, pow_add, pow_add, pow_one, pow_mul,
          Complex.I_sq]
      have h2 : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [h1]
      linear_combination -(2 * Complex.I ^ (p ^ 2)) * Complex.I_sq +
        (-2 * Complex.I ^ (p ^ 2) * Complex.I ^ 2) * h2
    rw [← mul_assoc, hcoeff, mul_assoc]
    have hih := strongPPAtom_apply_interleaveJ hJ hψu v'
    rw [strongPPAtom_def, ContinuousAlternatingMap.smul_apply, castFormC_apply, smul_eq_mul] at hih
    rw [hih, show curryLeftTopological ψ u v' = ψ v by
      rw [curryLeftTopological_apply_apply]; congr 1; exact Fin.cons_self_tail v]
    push_cast; rw [pow_succ']; ring
/-- **Strong implies weak positivity**: every strongly nonnegative `(p, p)`-form for an almost
complex structure `J` (`J² = -1`) is weakly nonnegative. -/
theorem IsStrongNonnegPPForm.isWeaklyNonnegPPForm {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v) {p : ℕ}
    {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ} (hφ : IsStrongNonnegPPForm J p φ) :
    IsWeaklyNonnegPPForm J p φ := by
  rcases hφ with ⟨m, c, ψ, hc, hψ, rfl⟩
  refine .sum Finset.univ fun j _ ↦ .smul_nonneg ⟨isOfType_strongPPAtom (hψ j), fun v ↦ ?_⟩ (hc j)
  rw [strongPPAtom_apply_interleaveJ hJ (hψ j) v, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by positivity⟩
end StrongImpliesWeak
end PPFormPositivity

/-! ### Part 3: The Commutative Graded `ℂ`-Algebra of Even-Degree Forms -/

section GradedEvenFormAlgebra
/-- The commutative graded `ℂ`-algebra of even-degree complex-valued continuous alternating forms
on `V`, with multiplication given by the wedge product `wedgeC`. -/
structure GradedEvenForm (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] where
  /-- The homogeneous component of degree `2 * p`. -/
  coeff : ∀ p : ℕ, V [⋀^Fin (2 * p)]→L[ℝ] ℂ

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

namespace GradedEvenForm
@[ext] theorem ext {f g : GradedEvenForm V} (h : ∀ p, f.coeff p = g.coeff p) : f = g := by
  cases f; cases g; congr; exact funext h
/-- Zero element of `GradedEvenForm V`. -/
instance : Zero (GradedEvenForm V) := ⟨⟨fun _ ↦ 0⟩⟩
/-- Inhabited instance on `GradedEvenForm V`. -/
instance : Inhabited (GradedEvenForm V) := ⟨0⟩
/-- Componentwise addition on `GradedEvenForm V`. -/
instance : Add (GradedEvenForm V) := ⟨fun f g ↦ ⟨fun p ↦ f.coeff p + g.coeff p⟩⟩
/-- Componentwise negation on `GradedEvenForm V`. -/
instance : Neg (GradedEvenForm V) := ⟨fun f ↦ ⟨fun p ↦ -f.coeff p⟩⟩
/-- Componentwise subtraction on `GradedEvenForm V`. -/
instance : Sub (GradedEvenForm V) := ⟨fun f g ↦ ⟨fun p ↦ f.coeff p - g.coeff p⟩⟩
/-- Componentwise complex scalar multiplication on `GradedEvenForm V`. -/
instance : SMul ℂ (GradedEvenForm V) := ⟨fun c f ↦ ⟨fun p ↦ c • f.coeff p⟩⟩
@[simp, grind =] theorem zero_coeff (p : ℕ) : (0 : GradedEvenForm V).coeff p = 0 := rfl
@[simp, grind =] theorem add_coeff (f g : GradedEvenForm V) (p : ℕ) :
    (f + g).coeff p = f.coeff p + g.coeff p := rfl
@[simp, grind =] theorem smul_coeff (c : ℂ) (f : GradedEvenForm V) (p : ℕ) :
    (c • f).coeff p = c • f.coeff p := rfl
/-- Additive commutative group structure on `GradedEvenForm V`. -/
instance : AddCommGroup (GradedEvenForm V) where
  add_assoc _ _ _ := by ext p : 1; exact add_assoc _ _ _
  zero_add _ := by ext p : 1; exact zero_add _
  add_zero _ := by ext p : 1; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext p : 1; exact neg_add_cancel _
  add_comm _ _ := by ext p : 1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext p : 1; exact sub_eq_add_neg _ _
/-- Complex module structure on `GradedEvenForm V`. -/
instance : Module ℂ (GradedEvenForm V) where
  one_smul _ := by ext p : 1; exact one_smul ℂ _
  mul_smul _ _ _ := by ext p : 1; exact mul_smul _ _ _
  smul_zero _ := by ext p : 1; exact smul_zero _
  smul_add _ _ _ := by ext p : 1; exact smul_add _ _ _
  add_smul _ _ _ := by ext p : 1; exact add_smul _ _ _
  zero_smul _ := by ext p : 1; exact zero_smul ℂ _
/-- Embed a homogeneous `2p`-form into `GradedEvenForm V` at degree `p`. -/
def single (p : ℕ) (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) : GradedEvenForm V where
  coeff q := if h : p = q then castFormC (by omega) φ else 0
/-- Definitional formula for `TauCeti.GradedEvenForm.single`. -/
theorem single_def (p : ℕ) (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) (q : ℕ) :
    (single p φ).coeff q = if h : p = q then castFormC (by omega) φ else 0 := rfl
@[simp, grind =] theorem single_coeff_self (p : ℕ) (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :
    (single p φ).coeff p = φ := by simp [single_def]
@[simp, grind =] theorem single_coeff_of_ne {p q : ℕ} (h : p ≠ q)
    (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) : (single p φ).coeff q = 0 := by simp [single_def, h]
@[simp] theorem single_zero (p : ℕ) : single p (0 : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) = 0 := by
  ext q : 1; by_cases h : p = q <;> simp [single_def, h]
@[simp] theorem single_add (p : ℕ) (φ ψ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :
    single p (φ + ψ) = single p φ + single p ψ := by
  ext q : 1; by_cases h : p = q <;> simp [single_def, h]
@[simp] theorem single_smul (p : ℕ) (c : ℂ) (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :
    single p (c • φ) = c • single p φ := by
  ext q : 1; by_cases h : p = q <;> simp [single_def, h]
/-- `GradedEvenForm.single` commutes with finite sums. -/
theorem single_sum {ι : Type*} (p : ℕ) (s : Finset ι) (φ : ι → V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :
    single p (∑ i ∈ s, φ i) = ∑ i ∈ s, single p (φ i) := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
/-- Multiplicative identity `1` in `GradedEvenForm V` (constant `0`-form `1`). -/
instance : One (GradedEvenForm V) := ⟨GradedEvenForm.single 0 (constForm 1)⟩
/-- Wedge Cauchy multiplication on `GradedEvenForm V`. -/
instance : Mul (GradedEvenForm V) where
  mul f g := ⟨fun n ↦ ∑ p ∈ Finset.range (n + 1),
    if h : p ≤ n then castFormC (by omega) (wedgeC (f.coeff p) (g.coeff (n - p))) else 0⟩
private theorem one_coeff_zero : (1 : GradedEvenForm V).coeff 0 = constForm 1 := by
  change (GradedEvenForm.single 0 (constForm 1)).coeff 0 = _; simp
private theorem one_coeff_succ (p : ℕ) : (1 : GradedEvenForm V).coeff (p + 1) = 0 := by
  change (GradedEvenForm.single 0 (constForm 1)).coeff (p + 1) = _; simp
/-- Cauchy-product formula for the degree-`n` component of `f * g` in `GradedEvenForm V`. -/
theorem mul_coeff (f g : GradedEvenForm V) (n : ℕ) : (f * g).coeff n = ∑ p ∈ Finset.range (n + 1),
    if h : p ≤ n then castFormC (by omega) (wedgeC (f.coeff p) (g.coeff (n - p))) else 0 := rfl
/-- Commutative ring structure on `GradedEvenForm V`. -/
instance : CommRing (GradedEvenForm V) where
  left_distrib a b c := by
    ext n : 1; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  right_distrib a b c := by
    ext n : 1; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  zero_mul a := by
    ext n : 1; rw [mul_coeff]; exact Finset.sum_eq_zero fun p _ ↦ by split_ifs <;> simp
  mul_zero a := by
    ext n : 1; rw [mul_coeff]; exact Finset.sum_eq_zero fun p _ ↦ by split_ifs <;> simp
  one_mul a := by
    ext n : 1; rw [mul_coeff, Finset.sum_eq_single 0]
    · simp only [Nat.zero_le, ↓reduceDIte, one_coeff_zero, Nat.sub_zero]
      ext v; rw [castFormC_apply, wedgeC_apply_zero_left, constForm_apply]; simp [Function.comp_def]
    · intro p _ hp
      have h1 : (1 : GradedEvenForm V).coeff p = 0 := by
        cases p with | zero => exact absurd rfl hp | succ k => exact one_coeff_succ k
      split_ifs <;> simp [h1]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h
  mul_one a := by
    ext n : 1; rw [mul_coeff, Finset.sum_eq_single n]
    · simp only [le_refl, ↓reduceDIte]
      have h0 : ∀ (k : ℕ) (hk : k = 0) (hc : 2 * n + 2 * k = 2 * n),
          castFormC hc (wedgeC (a.coeff n) ((1 : GradedEvenForm V).coeff k)) = a.coeff n := by
        intro k hk hc; subst hk
        rw [one_coeff_zero, wedgeC_constForm_right, one_smul, castFormC_refl]
      exact h0 (n - n) (Nat.sub_self n) _
    · intro p hp hpn
      have hgt : 0 < n - p := by rw [Finset.mem_range] at hp; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hgt.ne'
      have h1 : (1 : GradedEvenForm V).coeff (n - p) = 0 := by rw [hk]; exact one_coeff_succ k
      split_ifs <;> simp [h1]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
  mul_comm a b := by
    ext n : 1; rw [mul_coeff, mul_coeff]
    refine Finset.sum_nbij' (fun p ↦ n - p) (fun p ↦ n - p)
      (fun p hp ↦ by rw [Finset.mem_range] at hp ⊢; omega)
      (fun p hp ↦ by rw [Finset.mem_range] at hp ⊢; omega)
      (fun p hp ↦ by rw [Finset.mem_range] at hp; omega)
      (fun p hp ↦ by rw [Finset.mem_range] at hp; omega) fun p hp ↦ ?_
    have hle : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    simp only [hle, Nat.sub_le n p, ↓reduceDIte]
    ext v; rw [castFormC_apply, castFormC_apply, wedgeC_comm]
    rw [show (-1 : ℂ) ^ ((2 * p) * (2 * (n - p))) = 1 by
      rw [show 2 * p * (2 * (n - p)) = 2 * (2 * p * (n - p)) by ring, pow_mul, neg_one_sq, one_pow],
      one_mul]
    have harg : ∀ (k : ℕ) (hk : k = p) (w : Fin (2 * (n - p) + 2 * k) → V),
        wedgeC (b.coeff (n - p)) (a.coeff k) w =
          wedgeC (b.coeff (n - p)) (a.coeff p) (w ∘ Fin.cast (by omega)) := by
      intro k hk w; subst hk; rfl
    rw [harg (n - (n - p)) (Nat.sub_sub_self hle)]; rfl
  mul_assoc a b c := by
    ext n : 1
    have hL : ((a * b) * c).coeff n =
        ∑ s ∈ (Finset.range (n + 1)).sigma (fun p ↦ Finset.range (p + 1)),
          if h : s.2 ≤ s.1 ∧ s.1 ≤ n then castFormC (by omega)
            (wedgeC (wedgeC (a.coeff s.2) (b.coeff (s.1 - s.2))) (c.coeff (n - s.1))) else 0 := by
      rw [mul_coeff, Finset.sum_sigma]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      simp only [hpn, ↓reduceDIte, mul_coeff, wedgeC_sum_left, castFormC_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hq), and_self, ↓reduceDIte,
        castFormC_wedgeC_left, castFormC_castFormC]
    have hR : (a * (b * c)).coeff n =
        ∑ t ∈ (Finset.range (n + 1)).sigma (fun p ↦ Finset.range (n - p + 1)),
          if h : t.1 ≤ n ∧ t.2 ≤ n - t.1 then castFormC (by omega)
            (wedgeC (a.coeff t.1) (wedgeC (b.coeff t.2) (c.coeff (n - t.1 - t.2)))) else 0 := by
      rw [mul_coeff, Finset.sum_sigma]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      simp only [hpn, ↓reduceDIte, mul_coeff, wedgeC_sum_right, castFormC_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hq), and_self, ↓reduceDIte,
        castFormC_wedgeC_right, castFormC_castFormC]
    rw [hL, hR]
    refine Finset.sum_nbij' (fun s ↦ ⟨s.2, s.1 - s.2⟩) (fun t ↦ ⟨t.1 + t.2, t.1⟩)
      (fun ⟨p, q⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
      (fun ⟨p, q⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
      (fun ⟨p, q⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        exact Sigma.ext (by dsimp; omega) HEq.rfl)
      (fun ⟨p, q⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))) fun ⟨p, q⟩ h ↦ ?_
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [show q ≤ p ∧ p ≤ n by omega, show q ≤ n ∧ p - q ≤ n - q by omega,
      and_self, ↓reduceDIte]
    ext v; rw [castFormC_apply, castFormC_apply, wedgeC_assoc]
    have hterm : ∀ (k : ℕ) (hk : k = n - p) (w : Fin (2 * q + (2 * (p - q) + 2 * k)) → V),
        wedgeC (a.coeff q) (wedgeC (b.coeff (p - q)) (c.coeff k)) w =
        wedgeC (a.coeff q) (wedgeC (b.coeff (p - q)) (c.coeff (n - p)))
          (w ∘ Fin.cast (by omega)) := by intro k hk w; subst hk; rfl
    rw [hterm (n - q - (p - q)) (by omega)]; rfl
/-- Commutative `ℂ`-algebra structure on `GradedEvenForm V`. -/
instance : Algebra ℂ (GradedEvenForm V) :=
  Algebra.ofModule
    (fun c f g ↦ by ext n : 1; simp only [mul_coeff, smul_coeff, Finset.smul_sum]; exact
      Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp)
    (fun c f g ↦ by ext n : 1; simp only [mul_coeff, smul_coeff, Finset.smul_sum]; exact
      Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp)
@[simp] theorem algebraMap_eq (c : ℂ) :
    algebraMap ℂ (GradedEvenForm V) c = GradedEvenForm.single 0 (constForm c) := by
  rw [Algebra.algebraMap_eq_smul_one]
  change c • GradedEvenForm.single 0 (constForm 1) = GradedEvenForm.single 0 (constForm c)
  rw [← single_smul, ← constForm_smul, mul_one]
/-- Multiplication of homogeneous elements in `GradedEvenForm V` is the wedge product `wedgeC`. -/
theorem single_mul_single (p q : ℕ) (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ)
    (ψ : V [⋀^Fin (2 * q)]→L[ℝ] ℂ) : GradedEvenForm.single p φ * GradedEvenForm.single q ψ =
      GradedEvenForm.single (p + q) (castFormC (by omega) (wedgeC φ ψ)) := by
  ext n : 1; rw [mul_coeff]; by_cases hn : p + q = n
  · subst hn; rw [Finset.sum_eq_single p]
    · simp only [Nat.le_add_right, ↓reduceDIte, single_coeff_self]
      have h0 : ∀ (k : ℕ) (hk : k = q) (hc : 2 * p + 2 * k = 2 * (p + q)),
          castFormC hc (wedgeC φ ((single q ψ).coeff k)) = castFormC (by omega) (wedgeC φ ψ) := by
        intro k hk hc; subst hk; rw [single_coeff_self]
      exact h0 (p + q - p) (Nat.add_sub_cancel_left p q) _
    · intro k _ hkp; split_ifs <;> simp [single_coeff_of_ne (Ne.symm hkp)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [single_coeff_of_ne hn]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hk
    · by_cases hkp : p = k
      · subst hkp; rw [single_coeff_of_ne (show q ≠ n - p by omega)]; simp
      · rw [single_coeff_of_ne hkp]; simp
    · rfl
/-- Product of degree-`2` homogeneous elements in `GradedEvenForm V` equals `wedgeTwoProd`. -/
theorem prod_single_one : ∀ {i : ℕ} (β : Fin i → V [⋀^Fin 2]→L[ℝ] ℂ),
    (∏ m : Fin i, GradedEvenForm.single 1 (β m)) = GradedEvenForm.single i (wedgeTwoProd β)
  | 0, _ => rfl
  | i + 1, β => by
    rw [Fin.prod_univ_castSucc]
    change (∏ m : Fin i, GradedEvenForm.single 1 ((β ∘ Fin.castSucc) m)) *
      GradedEvenForm.single 1 (β (Fin.last i)) = _
    rw [prod_single_one (β ∘ Fin.castSucc), single_mul_single, wedgeTwoProd_succ]
end GradedEvenForm

/-- The subsemiring of `GradedEvenForm V` of elements with strongly nonnegative `(p, p)` parts. -/
def strongNonnegEvenSubsemiring (J : V →L[ℝ] V) : Subsemiring (GradedEvenForm V) where
  carrier := { f | ∀ p : ℕ, IsStrongNonnegPPForm J p (f.coeff p) }
  mul_mem' {f g} hf hg n := by
    rw [GradedEvenForm.mul_coeff]; refine IsStrongNonnegPPForm.sum _ fun p hp ↦ ?_
    have hle : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    simp only [hle, ↓reduceDIte]
    have hw := (hf p).wedge (hg (n - p))
    have h0 : ∀ (m : ℕ) (hm : p + (n - p) = m) (hc : 2 * p + 2 * (n - p) = 2 * m),
        IsStrongNonnegPPForm J m (castFormC hc (wedgeC (f.coeff p) (g.coeff (n - p)))) := by
      intro m hm hc; subst hm; simpa [castFormC_castFormC] using hw
    exact h0 n (Nat.add_sub_of_le hle) _
  one_mem'
    | 0 => by
      rw [GradedEvenForm.one_coeff_zero, show constForm (V := V) 1 = strongPPAtom (constForm 1) by
        ext v; simp [strongPPAtom_def]]
      exact isStrongNonnegPPForm_strongPPAtom (isOfType_zero_zero _ _)
    | k + 1 => by rw [GradedEvenForm.one_coeff_succ]; exact isStrongNonnegPPForm_zero J (k + 1)
  add_mem' {f g} hf hg p := (hf p).add (hg p)
  zero_mem' p := isStrongNonnegPPForm_zero J p
/-- Definitional formula for `TauCeti.strongNonnegEvenSubsemiring`. -/
theorem strongNonnegEvenSubsemiring_def (J : V →L[ℝ] V) :
    (strongNonnegEvenSubsemiring J : Set (GradedEvenForm V)) =
      { f | ∀ p : ℕ, IsStrongNonnegPPForm J p (f.coeff p) } := rfl
@[simp, grind =] theorem mem_strongNonnegEvenSubsemiring_iff (J : V →L[ℝ] V)
    (f : GradedEvenForm V) :
    f ∈ strongNonnegEvenSubsemiring J ↔ ∀ p : ℕ, IsStrongNonnegPPForm J p (f.coeff p) := Iff.rfl
/-- Homogeneous membership in `strongNonnegEvenSubsemiring J`. -/
theorem single_mem_strongNonnegEvenSubsemiring_iff (J : V →L[ℝ] V) (p : ℕ)
    (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :
    GradedEvenForm.single p φ ∈ strongNonnegEvenSubsemiring J ↔ IsStrongNonnegPPForm J p φ := by
  rw [mem_strongNonnegEvenSubsemiring_iff]; refine ⟨fun h ↦ by simpa using h p, fun h q ↦ ?_⟩
  by_cases hpq : p = q
  · subst hpq; simpa using h
  · rw [GradedEvenForm.single_coeff_of_ne hpq]; exact isStrongNonnegPPForm_zero J q
end GradedEvenFormAlgebra

/-! ### Part 4: Bott–Chern Nonnegativity of Curvature Matrices and Griffiths Tensor Evaluation -/

section BottChernMatrix
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- A matrix `Ω` of complex `2`-forms on `V` is *Bott–Chern nonnegative* (for `J`) if there exist
`k : ℕ` and an `r × k` matrix `A` of `(1, 0)`-forms with `Ω = A ∧ conjForm Aᵗ`. -/
def IsBottChernNonnegMatrix (J : V →L[ℝ] V) (r : ℕ)
    (Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)) : Prop :=
  ∃ (k : ℕ) (A : Matrix (Fin r) (Fin k) (V [⋀^Fin 1]→L[ℝ] ℂ)),
    (∀ a u, (A a u).IsOfType J 1 0) ∧ ∀ a b, Ω a b = ∑ u : Fin k, wedgeC (A a u) (conjForm (A b u))
/-- Definitional equality for `TauCeti.IsBottChernNonnegMatrix`. -/
theorem isBottChernNonnegMatrix_def (J : V →L[ℝ] V) (r : ℕ)
    (Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)) :
    IsBottChernNonnegMatrix J r Ω = (∃ (k : ℕ) (A : Matrix (Fin r) (Fin k) (V [⋀^Fin 1]→L[ℝ] ℂ)),
      (∀ a u, (A a u).IsOfType J 1 0) ∧
      ∀ a b, Ω a b = ∑ u : Fin k, wedgeC (A a u) (conjForm (A b u))) := rfl
@[simp, grind =] theorem isBottChernNonnegMatrix_iff (J : V →L[ℝ] V) (r : ℕ)
    (Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)) :
    IsBottChernNonnegMatrix J r Ω ↔ ∃ (k : ℕ) (A : Matrix (Fin r) (Fin k) (V [⋀^Fin 1]→L[ℝ] ℂ)),
      (∀ a u, (A a u).IsOfType J 1 0) ∧
      ∀ a b, Ω a b = ∑ u : Fin k, wedgeC (A a u) (conjForm (A b u)) := Iff.rfl
/-- Every entry of a Bott–Chern nonnegative matrix is a `(1, 1)`-form. -/
theorem IsBottChernNonnegMatrix.isOfType {J : V →L[ℝ] V} {r : ℕ}
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (hΩ : IsBottChernNonnegMatrix J r Ω) (a b : Fin r) : (Ω a b).IsOfType J 1 1 := by
  rcases hΩ with ⟨k, A, hA, hΩ⟩; rw [hΩ a b]
  exact Finset.sum_induction _ (fun φ : V [⋀^Fin 2]→L[ℝ] ℂ ↦ φ.IsOfType J 1 1)
    (fun _ _ ↦ ContinuousAlternatingMap.IsOfType.add)
    (isOfType_zero_iff.mpr rfl) fun u _ ↦ isOfType_wedgeC (hA a u) (isOfType_conjForm (hA b u))
/-- The zero curvature matrix is Bott–Chern nonnegative. -/
theorem isBottChernNonnegMatrix_zero (J : V →L[ℝ] V) (r : ℕ) :
    IsBottChernNonnegMatrix J r (0 : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)) :=
  ⟨0, fun _ u ↦ Fin.elim0 u, fun _ u ↦ Fin.elim0 u, fun _ _ ↦ by simp⟩
/-- Sum of two Bott–Chern nonnegative curvature matrices is Bott–Chern nonnegative. -/
theorem IsBottChernNonnegMatrix.add {J : V →L[ℝ] V} {r : ℕ}
    {Ω₁ Ω₂ : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (h₁ : IsBottChernNonnegMatrix J r Ω₁) (h₂ : IsBottChernNonnegMatrix J r Ω₂) :
    IsBottChernNonnegMatrix J r (Ω₁ + Ω₂) := by
  rcases h₁ with ⟨k₁, A₁, hA₁, hΩ₁⟩; rcases h₂ with ⟨k₂, A₂, hA₂, hΩ₂⟩
  refine ⟨k₁ + k₂, Matrix.of fun a u ↦ Fin.addCases (A₁ a) (A₂ a) u,
    fun a u ↦ Fin.addCases (fun i ↦ by simpa using hA₁ a i) (fun i ↦ by simpa using hA₂ a i) u,
    fun a b ↦ ?_⟩
  rw [Matrix.add_apply, hΩ₁ a b, hΩ₂ a b, Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]
/-- Any finite column index type `κ` yields a Bott–Chern nonnegative matrix. -/
theorem IsBottChernNonnegMatrix.of_fintype {J : V →L[ℝ] V} {r : ℕ} {κ : Type*} [Fintype κ]
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (A : Matrix (Fin r) κ (V [⋀^Fin 1]→L[ℝ] ℂ)) (hA : ∀ a u, (A a u).IsOfType J 1 0)
    (hΩ : ∀ a b, Ω a b = ∑ u : κ, wedgeC (A a u) (conjForm (A b u))) :
    IsBottChernNonnegMatrix J r Ω := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  refine ⟨Fintype.card κ, Matrix.of fun a u ↦ A a (e.symm u), fun a u ↦ hA a (e.symm u),
    fun a b ↦ ?_⟩
  rw [hΩ a b]; exact Fintype.sum_equiv e _ _ fun u ↦ by simp
/-- Equivalence of Bott–Chern nonnegativity with arbitrary finite column index types. -/
theorem isBottChernNonnegMatrix_iff_exists_fintype {J : V →L[ℝ] V} {r : ℕ}
    (Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)) :
    IsBottChernNonnegMatrix J r Ω ↔
      ∃ (κ : Type) (_ : Fintype κ) (A : Matrix (Fin r) κ (V [⋀^Fin 1]→L[ℝ] ℂ)),
        (∀ a u, (A a u).IsOfType J 1 0) ∧
        ∀ a b, Ω a b = ∑ u : κ, wedgeC (A a u) (conjForm (A b u)) :=
  ⟨fun ⟨k, A, hA, hΩ⟩ ↦ ⟨Fin k, inferInstance, A, hA, hΩ⟩,
    fun ⟨_, _, A, hA, hΩ⟩ ↦ .of_fintype A hA hΩ⟩
/-- Congruence invariance: if `Ω` is Bott–Chern nonnegative, then `P Ω Pᴴ` is Bott–Chern
nonnegative. -/
theorem IsBottChernNonnegMatrix.congruence {J : V →L[ℝ] V} {r r' : ℕ}
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (hΩ : IsBottChernNonnegMatrix J r Ω) (P : Matrix (Fin r') (Fin r) ℂ) :
    IsBottChernNonnegMatrix J r'
      (Matrix.of fun a b ↦ ∑ c : Fin r, ∑ d : Fin r, (P a c * star (P b d)) • Ω c d) := by
  rcases hΩ with ⟨k, A, hA, hΩ⟩
  refine ⟨k, Matrix.of fun a u ↦ ∑ c : Fin r, P a c • A c u, fun a u ↦ by
    dsimp only [Matrix.of_apply]
    exact Finset.sum_induction _ (fun φ : V [⋀^Fin 1]→L[ℝ] ℂ ↦ φ.IsOfType J 1 0)
      (fun _ _ ↦ ContinuousAlternatingMap.IsOfType.add)
      (isOfType_zero_iff.mpr rfl) fun c _ ↦ (hA c u).smul _, fun a b ↦ ?_⟩
  simp only [Matrix.of_apply, hΩ, conjForm_sum, conjForm_smul, wedgeC_sum_left, wedgeC_sum_right,
    wedgeC_smul_left, wedgeC_smul_right, smul_smul, Finset.smul_sum]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun d _ ↦
    Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm]
/-- Unitary frame invariance under `Uᴴ Ω U`. -/
theorem IsBottChernNonnegMatrix.conj_unitary {J : V →L[ℝ] V} {r : ℕ}
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (hΩ : IsBottChernNonnegMatrix J r Ω) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    IsBottChernNonnegMatrix J r (Matrix.of fun a b ↦ ∑ c : Fin r, ∑ d : Fin r,
      ((U : Matrix (Fin r) (Fin r) ℂ)ᴴ a c * (U : Matrix (Fin r) (Fin r) ℂ) d b) • Ω c d) := by
  simpa [Matrix.conjTranspose_apply] using hΩ.congruence (U : Matrix (Fin r) (Fin r) ℂ)ᴴ
/-- Unitary frame invariance under `U Ω Uᴴ`. -/
theorem IsBottChernNonnegMatrix.conj_unitary_symm {J : V →L[ℝ] V} {r : ℕ}
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (hΩ : IsBottChernNonnegMatrix J r Ω) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    IsBottChernNonnegMatrix J r (Matrix.of fun a b ↦ ∑ c : Fin r, ∑ d : Fin r,
      ((U : Matrix (Fin r) (Fin r) ℂ) a c * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ d b) • Ω c d) := by
  simpa [Matrix.conjTranspose_apply] using hΩ.congruence (U : Matrix (Fin r) (Fin r) ℂ)
/-- Principal submatrix restriction preserves Bott–Chern nonnegativity. -/
theorem IsBottChernNonnegMatrix.submatrix_restrict {J : V →L[ℝ] V} {r q : ℕ}
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (hΩ : IsBottChernNonnegMatrix J r Ω) (f : Fin q → Fin r) :
    IsBottChernNonnegMatrix J q (Ω.submatrix f f) := by
  rcases hΩ with ⟨k, A, hA, hΩ⟩
  exact ⟨k, Matrix.of fun a u ↦ A (f a) u, fun a u ↦ hA (f a) u, fun a b ↦ hΩ (f a) (f b)⟩
/-- Block-diagonal direct sum of Bott–Chern nonnegative curvature matrices is Bott–Chern
nonnegative. -/
theorem IsBottChernNonnegMatrix.fromBlocks_zero {J : V →L[ℝ] V} {r₁ r₂ : ℕ}
    {Ω₁ : Matrix (Fin r₁) (Fin r₁) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    {Ω₂ : Matrix (Fin r₂) (Fin r₂) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (h₁ : IsBottChernNonnegMatrix J r₁ Ω₁) (h₂ : IsBottChernNonnegMatrix J r₂ Ω₂) :
    IsBottChernNonnegMatrix J (r₁ + r₂)
      ((Matrix.fromBlocks Ω₁ 0 0 Ω₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) := by
  rcases h₁ with ⟨k₁, A₁, hA₁, hΩ₁⟩; rcases h₂ with ⟨k₂, A₂, hA₂, hΩ₂⟩
  let B : Matrix (Fin r₁ ⊕ Fin r₂) (Fin k₁ ⊕ Fin k₂) (V [⋀^Fin 1]→L[ℝ] ℂ) :=
    Matrix.fromBlocks A₁ 0 0 A₂
  refine .of_fintype (κ := Fin k₁ ⊕ Fin k₂)
    (Matrix.of fun a u ↦ B (finSumFinEquiv.symm a) u) (fun a u ↦ ?_) (fun a b ↦ ?_)
  · dsimp only [Matrix.of_apply, B]
    rcases ha : finSumFinEquiv.symm a with a₁ | a₂ <;> rcases u with u₁ | u₂
    · simpa [ha] using hA₁ a₁ u₁
    · simp [isOfType_zero_iff]
    · simp [isOfType_zero_iff]
    · simpa [ha] using hA₂ a₂ u₂
  · simp only [Matrix.of_apply, Matrix.submatrix_apply, Fintype.sum_sum_type]
    rcases ha : finSumFinEquiv.symm a with a₁ | a₂ <;>
      rcases hb : finSumFinEquiv.symm b with b₁ | b₂ <;> simp [B, hΩ₁, hΩ₂]

private theorem I_pow_mul_neg_one_pow_choose (i : ℕ) :
    Complex.I ^ i * (-1 : ℂ) ^ (i * (i - 1) / 2) = Complex.I ^ (i ^ 2) := by
  have hev : 2 ∣ i * (i - 1) := (Nat.even_mul_pred_self i).two_dvd
  rw [show (-1 : ℂ) ^ (i * (i - 1) / 2) = Complex.I ^ (2 * (i * (i - 1) / 2)) by
    rw [pow_mul, Complex.I_sq], ← pow_add, Nat.mul_div_cancel' hev]
  congr 1; rcases i with _ | j; · simp
  rw [Nat.add_sub_cancel]; ring
/-- **Griffiths tensor evaluation on Bott–Chern curvature (explicit `i`-fold wedge sum)**:
for any Hermitian positive semidefinite `S_i × S_i` family `p` and Bott–Chern nonnegative `Ω`,
evaluating the Griffiths tensor on `(i / (2π)) • Ω` produces a strongly nonnegative `(i, i)`-form.
-/
theorem IsBottChernNonnegMatrix.griffithsTensor_isStrongNonneg {J : V →L[ℝ] V} {r i : ℕ}
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)} (hΩ : IsBottChernNonnegMatrix J r Ω)
    (p : (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ)
    (hp : ∀ ρ, (p ρ).PosSemidef) :
    IsStrongNonnegPPForm J i
      (∑ ρ : (Fin i → Fin r), ∑ σ₁ : Equiv.Perm (Fin i), ∑ σ₂ : Equiv.Perm (Fin i), p ρ σ₁ σ₂ •
        wedgeTwoProd (fun m ↦ (Complex.I / (2 * Real.pi) : ℂ) • Ω (ρ (σ₁ m)) (ρ (σ₂ m)))) := by
  classical
  rcases hΩ with ⟨k, A, hA, hΩ⟩; refine IsStrongNonnegPPForm.sum Finset.univ fun ρ _ ↦ ?_
  have hM : (p ρ).PosSemidef := hp ρ
  let U : Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ :=
    (hM.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let d : Equiv.Perm (Fin i) → ℝ := hM.isHermitian.eigenvalues
  have hd : ∀ j, 0 ≤ d j := hM.eigenvalues_nonneg
  have hspec (σ₁ σ₂ : Equiv.Perm (Fin i)) :
      p ρ σ₁ σ₂ = ∑ j : Equiv.Perm (Fin i), (d j : ℂ) * U σ₁ j * star (U σ₂ j) := by
    have h := congrFun (congrFun hM.isHermitian.spectral_theorem σ₁) σ₂
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at h
    rw [h]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [U, d]; ring
  let c₀ : ℝ := ((2 * Real.pi) ^ i)⁻¹
  have hc₀ : 0 ≤ c₀ := by positivity
  let ψ : (Fin i → Fin k) → Equiv.Perm (Fin i) → V [⋀^Fin i]→L[ℝ] ℂ := fun u j ↦
    ∑ σ₁ : Equiv.Perm (Fin i), U σ₁ j • wedgeOneProd (fun m ↦ A (ρ (σ₁ m)) (u m))
  have hψ_type (u : Fin i → Fin k) (j : Equiv.Perm (Fin i)) : (ψ u j).IsOfType J i 0 :=
    Finset.sum_induction _ (fun φ : V [⋀^Fin i]→L[ℝ] ℂ ↦ φ.IsOfType J i 0)
      (fun _ _ ↦ ContinuousAlternatingMap.IsOfType.add)
      (isOfType_zero_iff.mpr (by omega)) fun σ₁ _ ↦
        (isOfType_wedgeOneProd fun m ↦ hA (ρ (σ₁ m)) (u m)).smul _
  have hdecomp :
      (∑ σ₁ : Equiv.Perm (Fin i), ∑ σ₂ : Equiv.Perm (Fin i), p ρ σ₁ σ₂ •
        wedgeTwoProd (fun m ↦ (Complex.I / (2 * Real.pi) : ℂ) • Ω (ρ (σ₁ m)) (ρ (σ₂ m)))) =
      ∑ u : (Fin i → Fin k), ∑ j : Equiv.Perm (Fin i), (c₀ * d j) • strongPPAtom (ψ u j) := by
    have hterm (σ₁ σ₂ : Equiv.Perm (Fin i)) :
        wedgeTwoProd (fun m ↦ (Complex.I / (2 * Real.pi) : ℂ) • Ω (ρ (σ₁ m)) (ρ (σ₂ m))) =
        ((c₀ : ℂ) * Complex.I ^ (i ^ 2)) • ∑ u : (Fin i → Fin k), castFormC (two_mul i).symm
          (wedgeC (wedgeOneProd (fun m ↦ A (ρ (σ₁ m)) (u m)))
            (conjForm (wedgeOneProd (fun m ↦ A (ρ (σ₂ m)) (u m))))) := by
      rw [wedgeTwoProd_smul_const]; simp_rw [hΩ]
      rw [wedgeTwoProd_sum_univ (fun m u ↦ wedgeC (A (ρ (σ₁ m)) u) (conjForm (A (ρ (σ₂ m)) u)))]
      simp_rw [wedgeTwoProd_wedgeC_oneForm, ← Finset.smul_sum, smul_smul, conjForm_wedgeOneProd]
      congr 1; rw [div_pow, div_eq_mul_inv, show Complex.I ^ i * ((2 * Real.pi : ℂ) ^ i)⁻¹ *
          (-1 : ℂ) ^ (i * (i - 1) / 2) =
          ((2 * Real.pi : ℂ) ^ i)⁻¹ * (Complex.I ^ i * (-1 : ℂ) ^ (i * (i - 1) / 2)) by ring,
        I_pow_mul_neg_one_pow_choose]; simp [c₀]
    simp_rw [hterm, hspec, Finset.sum_smul, smul_smul, Finset.smul_sum]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_comm).trans ?_; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.trans
      ((Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_comm).trans Finset.sum_comm)).trans ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [strongPPAtom_def, ψ, conjForm_sum, conjForm_smul, wedgeC_sum_left,
      wedgeC_sum_right, wedgeC_smul_left, wedgeC_smul_right, castFormC_sum, castFormC_smul,
      ← Complex.coe_smul, Complex.ofReal_mul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ by congr 1; ring
  rw [hdecomp]; exact .sum Finset.univ fun u _ ↦ .sum Finset.univ fun j _ ↦
    (isStrongNonnegPPForm_strongPPAtom (hψ_type u j)).smul_nonneg (mul_nonneg hc₀ (hd j))
/-- Evaluating `griffithsTensorPoly r i p` via `MvPolynomial.aeval` on `(i / (2π)) • Ω` in
`GradedEvenForm V` lands in degree `i` with the explicit `i`-fold wedge sum. -/
theorem aeval_griffithsTensorPoly_eq_single {r i : ℕ}
    (Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ))
    (p : (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ) :
    MvPolynomial.aeval (fun ab : Fin r × Fin r ↦
      GradedEvenForm.single 1 ((Complex.I / (2 * Real.pi) : ℂ) • Ω ab.1 ab.2))
      (griffithsTensorPoly r i p) = GradedEvenForm.single i
      (∑ ρ : (Fin i → Fin r), ∑ σ₁ : Equiv.Perm (Fin i), ∑ σ₂ : Equiv.Perm (Fin i), p ρ σ₁ σ₂ •
        wedgeTwoProd (fun m ↦ (Complex.I / (2 * Real.pi) : ℂ) • Ω (ρ (σ₁ m)) (ρ (σ₂ m)))) := by
  simp only [griffithsTensorPoly_def, _root_.map_sum, _root_.map_mul, MvPolynomial.aeval_C,
    _root_.map_prod, MvPolynomial.aeval_X, Algebra.smul_def, GradedEvenForm.prod_single_one,
    GradedEvenForm.single_sum, GradedEvenForm.single_smul]
/-- **Griffiths tensor evaluation in `GradedEvenForm V`**: for any Hermitian positive semidefinite
family `p` and Bott–Chern nonnegative `Ω`, `MvPolynomial.aeval` of `griffithsTensorPoly r i p` on
`(i / (2π)) • Ω` lies in `strongNonnegEvenSubsemiring J`. -/
theorem IsBottChernNonnegMatrix.aeval_griffithsTensorPoly_mem {J : V →L[ℝ] V} {r i : ℕ}
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)} (hΩ : IsBottChernNonnegMatrix J r Ω)
    (p : (Fin i → Fin r) → Matrix (Equiv.Perm (Fin i)) (Equiv.Perm (Fin i)) ℂ)
    (hp : ∀ ρ, (p ρ).PosSemidef) :
    MvPolynomial.aeval (fun ab : Fin r × Fin r ↦
      GradedEvenForm.single 1 ((Complex.I / (2 * Real.pi) : ℂ) • Ω ab.1 ab.2))
      (griffithsTensorPoly r i p) ∈ strongNonnegEvenSubsemiring J := by
  rw [aeval_griffithsTensorPoly_eq_single, single_mem_strongNonnegEvenSubsemiring_iff]
  exact hΩ.griffithsTensor_isStrongNonneg p hp
end BottChernMatrix

/-! ### Part 5: Bott–Chern Nonnegativity Implies Griffiths Semipositivity -/

section BottChernImpliesGriffiths
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Entrywise evaluation of `i * Ω a b ![v, J v]` for `Ω = A ∧ conjForm Aᵗ`. -/
theorem I_mul_apply_J_of_eq_sum_wedgeC {J : V →L[ℝ] V} {r k : ℕ}
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    {A : Matrix (Fin r) (Fin k) (V [⋀^Fin 1]→L[ℝ] ℂ)} (hA : ∀ a u, (A a u).IsOfType J 1 0)
    (hΩ : ∀ a b, Ω a b = ∑ u : Fin k, wedgeC (A a u) (conjForm (A b u))) (v : V) (a b : Fin r) :
    Complex.I * Ω a b ![v, J v] = 2 * ∑ u : Fin k, A a u ![v] * star (A b u ![v]) := by
  rw [hΩ a b, ContinuousAlternatingMap.sum_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h1 := (isOfType_one_zero_iff (A a u)).mp (hA a u) v
  have h2 := (isOfType_zero_one_iff (conjForm (A b u))).mp (isOfType_conjForm (hA b u)) v
  simp only [wedgeC_apply_one_one, h1, h2, conjForm_apply, smul_eq_mul, neg_mul]
  linear_combination -(2 * A a u ![v] * star (A b u ![v])) * Complex.I_sq
/-- Exact sum-of-squares identity for the Griffiths quadratic form of `Ω = A ∧ conjForm Aᵗ`. -/
theorem griffithsQuad_eq_sum_norm_sq {J : V →L[ℝ] V} {r k : ℕ}
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    {A : Matrix (Fin r) (Fin k) (V [⋀^Fin 1]→L[ℝ] ℂ)} (hA : ∀ a u, (A a u).IsOfType J 1 0)
    (hΩ : ∀ a b, Ω a b = ∑ u : Fin k, wedgeC (A a u) (conjForm (A b u)))
    (v : V) (ξ : Fin r → ℂ) :
    (∑ a : Fin r, ∑ b : Fin r, star (Complex.I * Ω a b ![v, J v] * ξ b) * ξ a) =
      (((2 : ℝ) * ∑ u : Fin k, ‖∑ a : Fin r, star (A a u ![v]) * ξ a‖ ^ 2 : ℝ) : ℂ) := by
  have h1 (a b : Fin r) : star (Complex.I * Ω a b ![v, J v] * ξ b) * ξ a =
      2 * ∑ u : Fin k, (star (A a u ![v]) * ξ a) * (A b u ![v] * star (ξ b)) := by
    rw [star_mul', I_mul_apply_J_of_eq_sum_wedgeC hA hΩ v a b, star_mul', star_ofNat,
      star_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [star_mul', star_star]; ring
  have hpull : (∑ a : Fin r, ∑ b : Fin r, star (Complex.I * Ω a b ![v, J v] * ξ b) * ξ a) =
      2 * ∑ a : Fin r, ∑ b : Fin r, ∑ u : Fin k,
        (star (A a u ![v]) * ξ a) * (A b u ![v] * star (ξ b)) := by
    simp_rw [h1]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
  have hcomm : (∑ a : Fin r, ∑ b : Fin r, ∑ u : Fin k,
        (star (A a u ![v]) * ξ a) * (A b u ![v] * star (ξ b))) =
      ∑ u : Fin k, ∑ b : Fin r, ∑ a : Fin r,
        (star (A a u ![v]) * ξ a) * (A b u ![v] * star (ξ b)) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hpull, hcomm]; push_cast; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmul : (∑ b : Fin r, ∑ a : Fin r, (star (A a u ![v]) * ξ a) * (A b u ![v] * star (ξ b))) =
      (∑ a : Fin r, star (A a u ![v]) * ξ a) * star (∑ b : Fin r, star (A b u ![v]) * ξ b) := by
    rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by rw [star_mul', star_star]
  rw [hmul, Complex.star_def, Complex.mul_conj']
/-- Pointwise Hermitian positive semidefiniteness of `i * Ω(v, J v)` for Bott–Chern nonnegative
`Ω`. -/
theorem IsBottChernNonnegMatrix.posSemidef_I_mul_apply_J {J : V →L[ℝ] V} {r : ℕ}
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)} (hΩ : IsBottChernNonnegMatrix J r Ω) (v : V) :
    (Matrix.of fun a b ↦ Complex.I * Ω a b ![v, J v]).PosSemidef := by
  rcases hΩ with ⟨k, A, hA, hΩ⟩
  let B : Matrix (Fin r) (Fin k) ℂ := Matrix.of fun a u ↦ A a u ![v]
  have heq : (Matrix.of fun a b ↦ Complex.I * Ω a b ![v, J v]) = (2 : ℂ) • (B * Bᴴ) := by
    ext a b; rw [Matrix.of_apply, I_mul_apply_J_of_eq_sum_wedgeC hA hΩ v a b, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul]; rfl
  rw [heq]; exact (Matrix.posSemidef_self_mul_conjTranspose B).smul (by norm_num : (0 : ℂ) ≤ 2)
/-- **Bott–Chern nonnegativity implies Griffiths semipositivity (matrix and fiber level)**. -/
theorem griffiths_nonneg_of_isBottChernNonnegMatrix {J : V →L[ℝ] V} {r : ℕ}
    {Ω : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (hΩ : IsBottChernNonnegMatrix J r Ω) (v : V) (ξ : Fin r → ℂ) :
    0 ≤ (∑ a : Fin r, ∑ b : Fin r, star (Complex.I * Ω a b ![v, J v] * ξ b) * ξ a).re := by
  rcases hΩ with ⟨k, A, hA, hΩ⟩; rw [griffithsQuad_eq_sum_norm_sq hA hΩ v ξ, Complex.ofReal_re]
  exact mul_nonneg two_pos.le (Finset.sum_nonneg fun u _ ↦ sq_nonneg _)
end BottChernImpliesGriffiths

section BundleBridge
open Bundle
open scoped ContDiff

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] (cov : CovariantDerivative 𝓘(ℝ, E) F V)
  [ContMDiffCovariantDerivative cov ∞]

private theorem curvatureTensor_complex_smul [FiniteDimensional ℝ E] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V] (hcov : cov.IsComplexConnection) (x : M)
    (u w : TangentSpace 𝓘(ℝ, E) x) (c : ℂ) (ξ : V x) :
    cov.curvatureTensor x u w (c • ξ) = c • cov.curvatureTensor x u w ξ := by
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ w
  obtain ⟨σ, hσ, hσx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) F ∞ ξ
  have hc (Z : Π y : M, TangentSpace 𝓘(ℝ, E) y) :
      (fun y ↦ cov (c • σ) y (Z y)) = c • fun y ↦ cov σ y (Z y) := funext fun y ↦ by
    simp only [Pi.smul_apply, hcov.complex_smul c (hσ.mdifferentiable (by simp) y),
      _root_.smul_apply]
  have hσc : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (c • σ)) :=
    (contMDiff_const (c := c)).smul_totalSpace hσ
  rw [← hYx, ← hXx, ← hσx, show c • σ x = (c • σ) x from rfl,
    cov.curvatureTensor_apply x hX hY hσc, cov.curvatureTensor_apply x hX hY hσ,
    curvatureOperator_apply, curvatureOperator_apply, hc Y, hc X,
    hcov.complex_smul c ((cov.contMDiff_apply hY hσ).mdifferentiable (by simp) x),
    hcov.complex_smul c ((cov.contMDiff_apply hX hσ).mdifferentiable (by simp) x),
    hcov.complex_smul c (hσ.mdifferentiable (by simp) x)]; simp only [_root_.smul_apply, smul_sub]

variable [FiniteDimensional ℂ E]

/-- **Bott–Chern nonnegativity implies `TauCeti.IsGriffithsSemipositiveAt`** for any smooth complex
connection represented at `x` in a unitary frame by a Bott–Chern nonnegative curvature matrix. -/
theorem isGriffithsSemipositiveAt_of_isBottChernNonnegMatrix [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V] (hcov : cov.IsComplexConnection) {x : M} {r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ (V x))
    (Ω : Matrix (Fin r) (Fin r) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℂ))
    (hΩ : IsBottChernNonnegMatrix
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) r Ω)
    (hrepr : have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      ∀ (u w : TangentSpace 𝓘(ℝ, E) x) (b : Fin r),
        cov.curvatureTensor x u w (e b) = ∑ a : Fin r, Ω a b ![u, w] • e a) :
    IsGriffithsSemipositiveAt cov x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  intro v ξ; rw [griffithsCurvatureForm_def]
  set Jx := (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x
  set c : Fin r → ℂ := fun b ↦ e.repr ξ b
  have hξ : ξ = ∑ b : Fin r, c b • e b := (e.sum_repr ξ).symm
  have hcurv : Complex.I • cov.curvatureTensor x v (Jx v) ξ =
      ∑ a : Fin r, (∑ b : Fin r, Complex.I * Ω a b ![v, Jx v] * c b) • e a := by
    conv_lhs => rw [hξ]
    rw [_root_.map_sum, Finset.smul_sum]
    have hstep (b : Fin r) : Complex.I • cov.curvatureTensor x v (Jx v) (c b • e b) =
        ∑ a : Fin r, (Complex.I * Ω a b ![v, Jx v] * c b) • e a := by
      rw [curvatureTensor_complex_smul cov hcov x v (Jx v) (c b) (e b), hrepr v (Jx v) b,
        Finset.smul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
    simp_rw [hstep]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_smul]
  have hinner : inner ℂ (Complex.I • cov.curvatureTensor x v (Jx v) ξ) ξ =
      ∑ a : Fin r, ∑ b : Fin r, star (Complex.I * Ω a b ![v, Jx v] * c b) * c a := by
    rw [hcurv]; conv_lhs => rhs; rw [hξ]
    rw [sum_inner]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 a]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_pow, mul_one,
        ← Complex.star_def, star_sum, Finset.sum_mul]
    · intro b _ hba
      rw [inner_smul_left, inner_smul_right, e.orthonormal.2 hba.symm, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  change 0 ≤ (inner ℂ (Complex.I • cov.curvatureTensor x v (Jx v) ξ) ξ).re
  rw [hinner]; exact griffiths_nonneg_of_isBottChernNonnegMatrix hΩ v c
/-- **Bott–Chern nonnegativity on `S` implies `TauCeti.IsGriffithsSemipositiveOn cov S`**. -/
theorem isGriffithsSemipositiveOn_of_isBottChernNonnegMatrix [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V] (hcov : cov.IsComplexConnection) {S : Set M} {r : ℕ}
    (hBC : have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      ∀ x ∈ S, ∃ (e : OrthonormalBasis (Fin r) ℂ (V x))
        (Ω : Matrix (Fin r) (Fin r) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℂ)),
        IsBottChernNonnegMatrix
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) r Ω ∧
        ∀ (u w : TangentSpace 𝓘(ℝ, E) x) (b : Fin r),
          cov.curvatureTensor x u w (e b) = ∑ a : Fin r, Ω a b ![u, w] • e a) :
    IsGriffithsSemipositiveOn cov S := fun x hx ↦ by
  obtain ⟨e, Ω, hΩ, hrepr⟩ := hBC x hx
  exact isGriffithsSemipositiveAt_of_isBottChernNonnegMatrix cov hcov e Ω hΩ hrepr
end BundleBridge

/-! ### Part 6: Quotient Curvature Increasing and Bott–Chern Nonnegativity -/

section QuotientCurvature
open Bundle
open scoped ContDiff

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {cov : CovariantDerivative I F V}

private theorem contMDiff_id_sub_proj {P : Π x : M, V x →L[ℂ] V x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ (fun y ↦
      TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y ((P y).restrictScalars ℝ))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y
      ((ContinuousLinearMap.id ℂ (V y) - P y).restrictScalars ℝ)) := by
  have hid : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (ContinuousLinearMap.id ℝ (V y))) := fun x ↦ by
    rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id,
      (contMDiffAt_const (c := ContinuousLinearMap.id ℝ F)).congr_of_eventuallyEq ?_⟩
    filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x)] with y hy
    ext v; simpa [ContinuousLinearMap.inCoordinates] using
      (trivializationAt F V x).continuousLinearMapAt_symmL (R := ℝ) hy v
  exact hid.sub_section hP

variable [IsManifold I ∞ M]

/-- If `im(P)` is `∇^{0,1}`-invariant, `complementSecondForm` has type `(0, 1)`. -/
theorem _root_.CovariantDerivative.IsHermitianCompatible.complementSecondForm_acs_eq_neg_I_smul
    (hcov : cov.IsHermitianCompatible) {P : Π x : M, V x →L[ℂ] V x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ (fun y ↦
      TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y ((P y).restrictScalars ℝ)))
    (hidem : ∀ x u, P x (P x u) = P x u)
    (hsymm : ∀ x (u w : V x), inner ℂ (P x u) w = inner ℂ u (P x w))
    (j : SmoothAlmostComplexStructure I M) {X : Π x : M, TangentSpace I x} {x : M}
    (hβhol : ∀ τ : Π y : M, V y, CMDiff ∞ (T% τ) →
      secondFundamentalForm P cov (fun y ↦ j y (X y)) τ x =
        Complex.I • secondFundamentalForm P cov X τ x)
    (hext : ∀ u : V x, ∃ η : Π y : M, V y, CMDiff ∞ (T% η) ∧ η x = u)
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) :
    complementSecondForm P cov (fun y ↦ j y (X y)) σ x =
      -Complex.I • complementSecondForm P cov X σ x := by
  set δ := complementSecondForm P cov (fun y ↦ j y (X y)) σ x +
    Complex.I • complementSecondForm P cov X σ x
  have hPδ : P x δ = δ := by simp only [δ, map_add, map_smul, complementSecondForm_apply, hidem]
  obtain ⟨τ, hτ, hτx⟩ := hext δ
  have h1 := hcov.inner_secondFundamentalForm_add_complementSecondForm hP hidem hsymm (X := X)
    hτ hσ x
  have h2 := hcov.inner_secondFundamentalForm_add_complementSecondForm hP hidem hsymm
    (X := fun y ↦ j y (X y)) hτ hσ x
  rw [hβhol τ hτ, inner_smul_left, Complex.conj_I] at h2
  have h0 : inner ℂ (P x (τ x)) δ = 0 := by
    simp only [δ, inner_add_right, inner_smul_right]; linear_combination h2 + Complex.I * h1
  rw [hτx, hPδ, inner_self_eq_zero (𝕜 := ℂ)] at h0; rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h0

variable [ContMDiffCovariantDerivative cov ∞]

/-- **Quotient curvature identity** for `Q = Id - P` along `(X, j X)` when `complementSecondForm`
has type `(0, 1)`. -/
theorem _root_.CovariantDerivative.IsHermitianCompatible.inner_I_smul_quotientCurvature_eq
    (hcov : cov.IsHermitianCompatible) {P : Π x : M, V x →L[ℂ] V x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ (fun y ↦
      TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y ((P y).restrictScalars ℝ)))
    (hidem : ∀ x u, P x (P x u) = P x u)
    (hsymm : ∀ x (u w : V x), inner ℂ (P x u) w = inner ℂ u (P x w))
    (j : SmoothAlmostComplexStructure I M) {X : Π x : M, TangentSpace I x}
    {σ : Π x : M, V x} (hX : CMDiff ∞ (T% X)) (hσ : CMDiff ∞ (T% σ))
    (hQσ : ∀ y, (ContinuousLinearMap.id ℂ (V y) - P y) (σ y) = σ y) {x : M}
    (hγanti : complementSecondForm P cov (fun y ↦ j y (X y)) σ x =
      -Complex.I • complementSecondForm P cov X σ x) :
    inner ℂ (Complex.I • subbundleCurvature (fun y ↦ ContinuousLinearMap.id ℂ (V y) - P y)
        cov X (fun y ↦ j y (X y)) σ x) (σ x) =
      inner ℂ (Complex.I • cov.curvatureOperator X (fun y ↦ j y (X y)) σ x) (σ x) +
      (2 : ℂ) * (‖complementSecondForm P cov X σ x‖ : ℂ) ^ 2 := by
  let Q : Π y : M, V y →L[ℂ] V y := fun y ↦ ContinuousLinearMap.id ℂ (V y) - P y
  have hQidem : ∀ y u, Q y (Q y u) = Q y u := fun y u ↦ by simp [Q, hidem]
  have hQsymm : ∀ y (u w : V y), inner ℂ (Q y u) w = inner ℂ u (Q y w) := fun y u w ↦ by
    simp [Q, inner_sub_left, inner_sub_right, hsymm]
  have hjX : CMDiff ∞ (T% (fun y ↦ j y (X y))) := j.contMDiff_apply (b := id) hX
  have hcurv := hcov.inner_subbundleCurvature_eq (contMDiff_id_sub_proj hP) hQidem hQsymm hX
    hjX hσ hQσ x
  have hsec (Z : Π y : M, TangentSpace I y) :
      secondFundamentalForm Q cov Z σ x = complementSecondForm P cov Z σ x := by
    simp [secondFundamentalForm_apply, complementSecondForm_apply, Q]
  rw [inner_smul_left, inner_smul_left, Complex.conj_I, hcurv, hsec, hsec, hγanti, neg_smul,
    inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, Complex.conj_I,
    inner_self_eq_norm_sq_to_K]
  linear_combination -(2 * (‖complementSecondForm P cov X σ x‖ : ℂ) ^ 2) * Complex.I_mul_I
/-- **Curvature increases in holomorphic quotient bundles**: real-part inequality. -/
theorem _root_.CovariantDerivative.IsHermitianCompatible.re_inner_I_smul_quotientCurvature_ge
    (hcov : cov.IsHermitianCompatible) {P : Π x : M, V x →L[ℂ] V x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ (fun y ↦
      TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y ((P y).restrictScalars ℝ)))
    (hidem : ∀ x u, P x (P x u) = P x u)
    (hsymm : ∀ x (u w : V x), inner ℂ (P x u) w = inner ℂ u (P x w))
    (j : SmoothAlmostComplexStructure I M) {X : Π x : M, TangentSpace I x}
    {σ : Π x : M, V x} (hX : CMDiff ∞ (T% X)) (hσ : CMDiff ∞ (T% σ))
    (hQσ : ∀ y, (ContinuousLinearMap.id ℂ (V y) - P y) (σ y) = σ y) {x : M}
    (hγanti : complementSecondForm P cov (fun y ↦ j y (X y)) σ x =
      -Complex.I • complementSecondForm P cov X σ x) :
    (inner ℂ (Complex.I • cov.curvatureOperator X (fun y ↦ j y (X y)) σ x) (σ x)).re ≤
      (inner ℂ (Complex.I • subbundleCurvature (fun y ↦ ContinuousLinearMap.id ℂ (V y) - P y)
        cov X (fun y ↦ j y (X y)) σ x) (σ x)).re := by
  have heq := congrArg Complex.re
    (hcov.inner_I_smul_quotientCurvature_eq hP hidem hsymm j hX hσ hQσ hγanti)
  have hre : ((2 : ℂ) * (‖complementSecondForm P cov X σ x‖ : ℂ) ^ 2).re =
      2 * ‖complementSecondForm P cov X σ x‖ ^ 2 := by norm_cast
  rw [Complex.add_re, hre] at heq; linarith [sq_nonneg ‖complementSecondForm P cov X σ x‖]
end QuotientCurvature

section QuotientMatrix
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- **Quotient Bott–Chern nonnegativity (matrix level)**: if `Ω_Q = Ω_EQ + B ∧ conjForm Bᵗ` where
`Ω_EQ` is Bott–Chern nonnegative and `B` has `(1, 0)`-form entries, then `Ω_Q` is Bott–Chern
nonnegative. -/
theorem IsBottChernNonnegMatrix.quotient_of_add_wedgeC {J : V →L[ℝ] V} {q l : ℕ}
    {Ω_EQ Ω_Q : Matrix (Fin q) (Fin q) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (hEQ : IsBottChernNonnegMatrix J q Ω_EQ) (B : Matrix (Fin q) (Fin l) (V [⋀^Fin 1]→L[ℝ] ℂ))
    (hB : ∀ a u, (B a u).IsOfType J 1 0)
    (hrel : ∀ a b, Ω_Q a b = Ω_EQ a b + ∑ u : Fin l, wedgeC (B a u) (conjForm (B b u))) :
    IsBottChernNonnegMatrix J q Ω_Q := by
  rw [Matrix.ext fun a b ↦ hrel a b]; exact hEQ.add ⟨l, B, hB, fun _ _ ↦ rfl⟩
/-- **Quotient of a flat or trivial bundle is Bott–Chern nonnegative**. -/
theorem IsBottChernNonnegMatrix.quotient_of_flat {J : V →L[ℝ] V} {q l : ℕ}
    {Ω_Q : Matrix (Fin q) (Fin q) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (B : Matrix (Fin q) (Fin l) (V [⋀^Fin 1]→L[ℝ] ℂ)) (hB : ∀ a u, (B a u).IsOfType J 1 0)
    (hrel : ∀ a b, Ω_Q a b = ∑ u : Fin l, wedgeC (B a u) (conjForm (B b u))) :
    IsBottChernNonnegMatrix J q Ω_Q := ⟨l, B, hB, hrel⟩
/-- **Quotient of an ambient Bott–Chern nonnegative bundle** via quotient block `f`. -/
theorem IsBottChernNonnegMatrix.quotient_of_ambient {J : V →L[ℝ] V} {r q l : ℕ}
    {Ω_E : Matrix (Fin r) (Fin r) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    {Ω_Q : Matrix (Fin q) (Fin q) (V [⋀^Fin 2]→L[ℝ] ℂ)}
    (hE : IsBottChernNonnegMatrix J r Ω_E) (f : Fin q → Fin r)
    (B : Matrix (Fin q) (Fin l) (V [⋀^Fin 1]→L[ℝ] ℂ)) (hB : ∀ a u, (B a u).IsOfType J 1 0)
    (hrel : ∀ a b, Ω_Q a b = Ω_E (f a) (f b) + ∑ u : Fin l, wedgeC (B a u) (conjForm (B b u))) :
    IsBottChernNonnegMatrix J q Ω_Q := (hE.submatrix_restrict f).quotient_of_add_wedgeC B hB hrel
end QuotientMatrix

/-! ### Part 7: Non-Vacuity and Sharpness Witnesses on `ℂ` -/

section Witnesses
/-- Canonical `(1, 0)`-form `dz` on `ℂ`, evaluating `![v]` to `v`. -/
def dzFormC : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℂ)
/-- Definitional formula for `TauCeti.dzFormC`. -/
theorem dzFormC_def : dzFormC = ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
    (ContinuousLinearMap.id ℝ ℂ) := rfl
@[simp, grind =] theorem dzFormC_apply (v : Fin 1 → ℂ) : dzFormC v = v 0 := rfl
/-- `dzFormC` has bidegree `(1, 0)` on `ℂ`. -/
theorem isOfType_dzFormC : dzFormC.IsOfType (Complex.I • ContinuousLinearMap.id ℝ ℂ) 1 0 :=
  (isOfType_one_zero_iff dzFormC).mpr fun _ ↦ rfl
/-- **Nontrivial positive and negative Bott–Chern witnesses on `ℂ`** (rank `1`). -/
theorem exists_nontrivial_bottChern_witnesses :
    let J : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
    let φ : ℂ [⋀^Fin 2]→L[ℝ] ℂ := wedgeC dzFormC (conjForm dzFormC)
    let Ωpos : Matrix (Fin 1) (Fin 1) (ℂ [⋀^Fin 2]→L[ℝ] ℂ) := Matrix.of fun _ _ ↦ φ
    let Ωneg : Matrix (Fin 1) (Fin 1) (ℂ [⋀^Fin 2]→L[ℝ] ℂ) := Matrix.of fun _ _ ↦ -φ
    Nontrivial ℂ ∧ IsBottChernNonnegMatrix J 1 Ωpos ∧
      IsStrongNonnegPPForm J 1 (Complex.I • φ) ∧ IsWeaklyNonnegPPForm J 1 (Complex.I • φ) ∧
      (∀ (v : ℂ) (ξ : Fin 1 → ℂ), v ≠ 0 → ξ ≠ 0 →
        0 < (∑ a : Fin 1, ∑ b : Fin 1, star (Complex.I * Ωpos a b ![v, J v] * ξ b) * ξ a).re) ∧
      ¬ IsBottChernNonnegMatrix J 1 Ωneg ∧
      ¬ IsWeaklyNonnegPPForm J 1 (Complex.I • (-φ)) ∧
      ¬ IsStrongNonnegPPForm J 1 (Complex.I • (-φ)) := by
  let J : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
  have hJ : ∀ v : ℂ, J (J v) = -v := fun v ↦ by
    simp only [J, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  let φ : ℂ [⋀^Fin 2]→L[ℝ] ℂ := wedgeC dzFormC (conjForm dzFormC)
  let Ωpos : Matrix (Fin 1) (Fin 1) (ℂ [⋀^Fin 2]→L[ℝ] ℂ) := Matrix.of fun _ _ ↦ φ
  let Ωneg : Matrix (Fin 1) (Fin 1) (ℂ [⋀^Fin 2]→L[ℝ] ℂ) := Matrix.of fun _ _ ↦ -φ
  have hφeval : φ ![1, J 1] = -2 * Complex.I := by
    simp only [φ, wedgeC_apply_one_one, dzFormC_apply, conjForm_apply, J, _root_.smul_apply,
      ContinuousLinearMap.id_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one, star_one,
      show star Complex.I = -Complex.I by simp]; ring
  have hBCpos : IsBottChernNonnegMatrix J 1 Ωpos :=
    ⟨1, Matrix.of fun _ _ ↦ dzFormC, fun _ _ ↦ isOfType_dzFormC, fun _ _ ↦ by simp [Ωpos, φ]⟩
  have hStrong : IsStrongNonnegPPForm J 1 (Complex.I • φ) := by
    simpa [strongPPAtom_def, φ] using isStrongNonnegPPForm_strongPPAtom isOfType_dzFormC
  have hWeak : IsWeaklyNonnegPPForm J 1 (Complex.I • φ) := hStrong.isWeaklyNonnegPPForm hJ
  have hstrict : ∀ (v : ℂ) (ξ : Fin 1 → ℂ), v ≠ 0 → ξ ≠ 0 →
      0 < (∑ a : Fin 1, ∑ b : Fin 1, star (Complex.I * Ωpos a b ![v, J v] * ξ b) * ξ a).re := by
    intro v ξ hv hξ; have hξ0 : ξ 0 ≠ 0 := fun h0 ↦ hξ (funext fun i ↦ by fin_cases i; exact h0)
    rw [griffithsQuad_eq_sum_norm_sq (k := 1) (A := Matrix.of fun _ _ ↦ dzFormC)
      (fun _ _ ↦ isOfType_dzFormC) (fun _ _ ↦ by simp [Ωpos, φ]) v ξ, Complex.ofReal_re]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      dzFormC_apply, Matrix.cons_val_zero, norm_mul, norm_star]
    exact mul_pos two_pos (sq_pos_of_pos (mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hξ0)))
  have hval : (Complex.I • (-φ)) (interleaveJ J ![1]) = -2 := by
    rw [interleaveJ_one, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply,
      hφeval, smul_eq_mul]; linear_combination 2 * Complex.I_sq
  have hNotWeak : ¬ IsWeaklyNonnegPPForm J 1 (Complex.I • (-φ)) := fun h ↦ by
    have hre := (h.2 ![1]).2; rw [hval] at hre; norm_num at hre
  have hNotBC : ¬ IsBottChernNonnegMatrix J 1 Ωneg := fun h ↦ by
    have h0 := griffiths_nonneg_of_isBottChernNonnegMatrix h (1 : ℂ) ![1]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Ωneg,
      Matrix.of_apply, Matrix.cons_val_zero, mul_one, ContinuousAlternatingMap.neg_apply,
      hφeval] at h0
    rw [show Complex.I * -(-2 * Complex.I) = (-2 : ℂ) by linear_combination 2 * Complex.I_sq] at h0
    norm_num at h0
  exact ⟨inferInstance, hBCpos, hStrong, hWeak, hstrict, hNotBC, hNotWeak,
    fun h ↦ hNotWeak (h.isWeaklyNonnegPPForm hJ)⟩
end Witnesses
end TauCeti
