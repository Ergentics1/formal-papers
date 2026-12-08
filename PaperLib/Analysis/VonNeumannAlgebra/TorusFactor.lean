/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VonNeumannAlgebra.FinitaryPerm
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Analysis.OperatorAlgebraClassification.CommutantInjectivity
import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.TracialExpectation
import PaperLib.Analysis.VonNeumannAlgebra.SemifiniteFactor
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.VonNeumannAlgebra.Density
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Complex
import TauCeti.Topology.Algebra.Group.UCB.Discrete

/-!
# The Injective Type $\mathrm{II}_1$ Noncommutative 2-Torus Factor

This module constructs the concrete Weyl representation of the noncommutative 2-torus von Neumann
algebra `torusVonNeumannAlgebra θ` acting on `TorusHilbert := lp (fun _ : ℤ × ℤ ↦ ℂ) 2`:
1. Left and right Weyl unitaries `torusLeftCLM θ g` and `torusRightCLM θ h` satisfying the twisted
   commutation relation $L_\theta(0, 1) L_\theta(1, 0) = e^{i\theta} L_\theta(1, 0) L_\theta(0, 1)$
   and mutual commutativity $[L_\theta(g), R_\theta(h)] = 0$.
2. The canonical vector state `torusVonNeumannTrace θ`, proved to be a normal faithful tracial
   state via weak-operator compactness.
3. Injectivity `isInjective_torusVonNeumannAlgebra θ` via an amenable mean on $\mathbb{Z}^2$
   averaging onto the commutant and commutant invariance of injectivity, proved under standard
   Lean axioms.
4. Factoriality `isFactor_torusVonNeumannAlgebra` and Type $\mathrm{II}_1$ factor structure
   `isTypeII1Factor_torusVonNeumannAlgebra` whenever $\theta / (2\pi)$ is irrational.

## Main declarations

* `VonNeumannAlgebra.TorusHilbert`, `VonNeumannAlgebra.torusDelta`,
  `VonNeumannAlgebra.torusLeftCLM`, `VonNeumannAlgebra.torusLeftCLM_mem_unitary`,
  `VonNeumannAlgebra.torusLeftCLM_comm_gen`.
* `VonNeumannAlgebra.torusVonNeumannAlgebra`, `VonNeumannAlgebra.torusVonNeumannAlgebra_def`,
  `VonNeumannAlgebra.torusLeftElem`, `VonNeumannAlgebra.coe_torusLeftElem`,
  `VonNeumannAlgebra.torusLeftElem_mem_unitary`, `VonNeumannAlgebra.torusLeftElem_comm_gen`,
  `VonNeumannAlgebra.torusVonNeumannTrace`, `VonNeumannAlgebra.isTracialState_torusVonNeumannTrace`,
  `VonNeumannAlgebra.isFaithful_torusVonNeumannTrace`.
* `VonNeumannAlgebra.isInjective_torusVonNeumannAlgebra`,
  `VonNeumannAlgebra.isFactor_torusVonNeumannAlgebra`,
  `VonNeumannAlgebra.isTypeII1Factor_torusVonNeumannAlgebra`.
-/

public section

open scoped BoundedContinuousFunction ComplexOrder ENNReal InnerProductSpace Topology
open Filter TauCeti

namespace VonNeumannAlgebra

section NoncommutativeTorusVNA

/-- Hilbert space $\ell^2(\mathbb{Z} \times \mathbb{Z}, \mathbb{C})$ carrying the Weyl
representation of the noncommutative 2-torus von Neumann algebra. -/
abbrev TorusHilbert : Type := lp (fun _ : ℤ × ℤ ↦ ℂ) 2

private lemma norm_exp_I_mul_real (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma torus_memℓp_phase (f : ℤ × ℤ → ℝ) (e : ℤ × ℤ ≃ ℤ × ℤ) (ξ : TorusHilbert) :
    Memℓp (fun x ↦ Complex.exp (Complex.I * (f x : ℂ)) * ξ (e x)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hnorm : ∀ x : ℤ × ℤ,
      ‖Complex.exp (Complex.I * (f x : ℂ)) * ξ (e x)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖ξ (e x)‖ ^ (2 : ℝ≥0∞).toReal := fun x ↦ by
    rw [norm_mul, norm_exp_I_mul_real, one_mul]
  simp_rw [hnorm]
  exact e.summable_iff.mpr ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))

private lemma lp_norm_eq_of_phase (f : ℤ × ℤ → ℝ) (e : ℤ × ℤ ≃ ℤ × ℤ) (ξ : TorusHilbert) :
    ‖(⟨fun x ↦ Complex.exp (Complex.I * (f x : ℂ)) * ξ (e x),
      torus_memℓp_phase f e ξ⟩ : TorusHilbert)‖ = ‖ξ‖ := by
  let η : TorusHilbert := ⟨fun x ↦ Complex.exp (Complex.I * (f x : ℂ)) * ξ (e x),
    torus_memℓp_phase f e ξ⟩
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsq : ‖η‖ ^ (2 : ℝ≥0∞).toReal = ‖ξ‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
    have hterm : ∀ x : ℤ × ℤ,
        ‖η x‖ ^ (2 : ℝ≥0∞).toReal = ‖ξ (e x)‖ ^ (2 : ℝ≥0∞).toReal := fun x ↦ by
      change ‖Complex.exp (Complex.I * (f x : ℂ)) * ξ (e x)‖ ^ (2 : ℝ≥0∞).toReal = _
      rw [norm_mul, norm_exp_I_mul_real, one_mul]
    simp_rw [hterm]
    exact e.tsum_eq (fun x ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)
  rw [h2] at hsq
  exact (sq_eq_sq₀ (norm_nonneg η) (norm_nonneg ξ)).mp (by simpa using hsq)

/-- Standard basis vector $\delta_p \in \ell^2(\mathbb{Z} \times \mathbb{Z})$. -/
noncomputable def torusDelta (p : ℤ × ℤ) : TorusHilbert :=
  lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 p 1

/-- Entrywise evaluation of the standard basis vector `torusDelta`. -/
@[simp] lemma torusDelta_apply (p x : ℤ × ℤ) :
    torusDelta p x = if x = p then 1 else 0 := by
  change (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 p 1 : ℤ × ℤ → ℂ) x = _
  rw [lp.single_apply, Pi.single_apply]

@[simp] private lemma inner_torusDelta_left (p : ℤ × ℤ) (ξ : TorusHilbert) :
    ⟪torusDelta p, ξ⟫_ℂ = ξ p := by
  change ⟪lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 p 1, ξ⟫_ℂ = ξ p
  rw [lp.inner_single_left]; simp

private noncomputable def torusLeftEquiv (θ : ℝ) (g : ℤ × ℤ) :
    TorusHilbert ≃ₗᵢ[ℂ] TorusHilbert where
  toFun ξ :=
    ⟨fun x ↦ Complex.exp (Complex.I * ((θ * ((g.2 * x.1 : ℤ) : ℝ) : ℝ) : ℂ)) * ξ (x - g),
      torus_memℓp_phase (fun x ↦ θ * ((g.2 * x.1 : ℤ) : ℝ)) (Equiv.subRight g) ξ⟩
  invFun ξ :=
    ⟨fun x ↦ Complex.exp (Complex.I * ((-(θ * ((g.2 * (x.1 + g.1) : ℤ) : ℝ)) : ℝ) : ℂ)) *
        ξ (x + g),
      torus_memℓp_phase (fun x ↦ -(θ * ((g.2 * (x.1 + g.1) : ℤ) : ℝ))) (Equiv.addRight g) ξ⟩
  map_add' _ _ := by ext x; simp [mul_add]; rfl
  map_smul' c _ := by ext x; simp; ring
  left_inv ξ := by
    ext x
    change Complex.exp (Complex.I * ((-(θ * ((g.2 * (x.1 + g.1) : ℤ) : ℝ)) : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((θ * ((g.2 * (x + g).1 : ℤ) : ℝ) : ℝ) : ℂ)) * ξ (x + g - g)) =
      ξ x
    rw [← mul_assoc, ← Complex.exp_add, add_sub_cancel_right]
    have h0 : Complex.I * ((-(θ * ((g.2 * (x.1 + g.1) : ℤ) : ℝ)) : ℝ) : ℂ) +
        Complex.I * ((θ * ((g.2 * (x.1 + g.1) : ℤ) : ℝ) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    change Complex.exp (Complex.I * ((-(θ * ((g.2 * (x.1 + g.1) : ℤ) : ℝ)) : ℝ) : ℂ) +
      Complex.I * ((θ * ((g.2 * (x.1 + g.1) : ℤ) : ℝ) : ℝ) : ℂ)) * ξ x = ξ x
    rw [h0, Complex.exp_zero, one_mul]
  right_inv ξ := by
    ext x
    change Complex.exp (Complex.I * ((θ * ((g.2 * x.1 : ℤ) : ℝ) : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((-(θ * ((g.2 * ((x - g).1 + g.1) : ℤ) : ℝ)) : ℝ) : ℂ)) *
        ξ (x - g + g)) = ξ x
    rw [← mul_assoc, ← Complex.exp_add, sub_add_cancel]
    have h0 : Complex.I * ((θ * ((g.2 * x.1 : ℤ) : ℝ) : ℝ) : ℂ) +
        Complex.I * ((-(θ * ((g.2 * (x.1 - g.1 + g.1) : ℤ) : ℝ)) : ℝ) : ℂ) = 0 := by
      rw [sub_add_cancel]; push_cast; ring
    change Complex.exp (Complex.I * ((θ * ((g.2 * x.1 : ℤ) : ℝ) : ℝ) : ℂ) +
      Complex.I * ((-(θ * ((g.2 * (x.1 - g.1 + g.1) : ℤ) : ℝ)) : ℝ) : ℂ)) * ξ x = ξ x
    rw [h0, Complex.exp_zero, one_mul]
  norm_map' ξ := lp_norm_eq_of_phase (fun x ↦ θ * ((g.2 * x.1 : ℤ) : ℝ)) (Equiv.subRight g) ξ

/-- Left Weyl unitary operator $L_\theta(g)$ on `TorusHilbert`. -/
noncomputable def torusLeftCLM (θ : ℝ) (g : ℤ × ℤ) : TorusHilbert →L[ℂ] TorusHilbert :=
  (torusLeftEquiv θ g).toLinearIsometry.toContinuousLinearMap

private lemma torusLeftCLM_coe (θ : ℝ) (g : ℤ × ℤ) (ξ : TorusHilbert) :
    torusLeftCLM θ g ξ = torusLeftEquiv θ g ξ := rfl

/-- Coordinate evaluation of the left Weyl operator `torusLeftCLM`. -/
lemma torusLeftCLM_apply (θ : ℝ) (g : ℤ × ℤ) (ξ : TorusHilbert) (x : ℤ × ℤ) :
    torusLeftCLM θ g ξ x =
      Complex.exp (Complex.I * (θ : ℂ) * ((g.2 * x.1 : ℤ) : ℂ)) * ξ (x - g) := by
  rw [torusLeftCLM_coe]
  change Complex.exp (Complex.I * ((θ * ((g.2 * x.1 : ℤ) : ℝ) : ℝ) : ℂ)) * ξ (x - g) = _
  congr 2; push_cast; ring

private lemma star_torusLeftCLM_eq_symm (θ : ℝ) (g : ℤ × ℤ) :
    star (torusLeftCLM θ g) = (torusLeftEquiv θ g).symm.toLinearIsometry.toContinuousLinearMap := by
  ext1 ξ; apply ext_inner_right ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h := (torusLeftEquiv θ g).inner_map_map ((torusLeftEquiv θ g).symm ξ) η
  rw [(torusLeftEquiv θ g).apply_symm_apply] at h
  exact h

/-- Every left Weyl operator `torusLeftCLM θ g` is unitary in $\mathcal{B}(\text{TorusHilbert})$. -/
theorem torusLeftCLM_mem_unitary (θ : ℝ) (g : ℤ × ℤ) :
    torusLeftCLM θ g ∈ unitary (TorusHilbert →L[ℂ] TorusHilbert) := by
  rw [Unitary.mem_iff, star_torusLeftCLM_eq_symm]
  exact ⟨by ext1 ξ; exact (torusLeftEquiv θ g).left_inv ξ,
    by ext1 ξ; exact (torusLeftEquiv θ g).right_inv ξ⟩

private lemma star_torusLeftCLM (θ : ℝ) (g : ℤ × ℤ) :
    star (torusLeftCLM θ g) =
      Complex.exp (-Complex.I * (θ : ℂ) * ((g.1 * g.2 : ℤ) : ℂ)) • torusLeftCLM θ (-g) := by
  rw [star_torusLeftCLM_eq_symm]
  ext ξ x
  have hL : ((torusLeftEquiv θ g).symm.toLinearIsometry.toContinuousLinearMap ξ) x =
      Complex.exp (Complex.I * ((-(θ * ((g.2 * (x.1 + g.1) : ℤ) : ℝ)) : ℝ) : ℂ)) *
        ξ (x + g) := rfl
  rw [hL, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, torusLeftCLM_apply,
    ← mul_assoc, ← Complex.exp_add, sub_neg_eq_add]
  congr 2; simp only [Prod.snd_neg]; push_cast; ring

private lemma torusLeftCLM_mul (θ : ℝ) (h g : ℤ × ℤ) :
    torusLeftCLM θ h * torusLeftCLM θ g =
      Complex.exp (-Complex.I * (θ : ℂ) * ((g.2 * h.1 : ℤ) : ℂ)) • torusLeftCLM θ (h + g) := by
  ext ξ x
  simp only [mul_apply_eq_comp, torusLeftCLM_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, sub_add_eq_sub_sub]
  congr 2; simp only [Prod.fst_sub, Prod.snd_add]; push_cast; ring

/-- Canonical Weyl commutation relation
$L_\theta(0, 1) L_\theta(1, 0) = e^{i\theta} L_\theta(1, 0) L_\theta(0, 1)$. -/
theorem torusLeftCLM_comm_gen (θ : ℝ) :
    torusLeftCLM θ (0, 1) * torusLeftCLM θ (1, 0) =
      Complex.exp (Complex.I * (θ : ℂ)) • (torusLeftCLM θ (1, 0) * torusLeftCLM θ (0, 1)) := by
  rw [torusLeftCLM_mul, torusLeftCLM_mul, smul_smul, ← Complex.exp_add]
  have hsum : ((0 : ℤ), (1 : ℤ)) + (1, 0) = (1, 0) + (0, 1) := by ext <;> simp
  rw [hsum]
  congr 2; push_cast; ring

private noncomputable def torusRightEquiv (θ : ℝ) (h : ℤ × ℤ) :
    TorusHilbert ≃ₗᵢ[ℂ] TorusHilbert where
  toFun ξ :=
    ⟨fun x ↦ Complex.exp (Complex.I * ((-(θ * ((h.1 * x.2 : ℤ) : ℝ)) : ℝ) : ℂ)) * ξ (x + h),
      torus_memℓp_phase (fun x ↦ -(θ * ((h.1 * x.2 : ℤ) : ℝ))) (Equiv.addRight h) ξ⟩
  invFun ξ :=
    ⟨fun x ↦ Complex.exp (Complex.I * ((θ * ((h.1 * (x.2 - h.2) : ℤ) : ℝ) : ℝ) : ℂ)) * ξ (x - h),
      torus_memℓp_phase (fun x ↦ θ * ((h.1 * (x.2 - h.2) : ℤ) : ℝ)) (Equiv.subRight h) ξ⟩
  map_add' _ _ := by ext x; simp [mul_add]; rfl
  map_smul' c _ := by ext x; simp; ring
  left_inv ξ := by
    ext x
    change Complex.exp (Complex.I * ((θ * ((h.1 * (x.2 - h.2) : ℤ) : ℝ) : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((-(θ * ((h.1 * (x - h).2 : ℤ) : ℝ)) : ℝ) : ℂ)) *
        ξ (x - h + h)) = ξ x
    rw [← mul_assoc, ← Complex.exp_add, sub_add_cancel]
    have h0 : Complex.I * ((θ * ((h.1 * (x.2 - h.2) : ℤ) : ℝ) : ℝ) : ℂ) +
        Complex.I * ((-(θ * ((h.1 * (x.2 - h.2) : ℤ) : ℝ)) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    change Complex.exp (Complex.I * ((θ * ((h.1 * (x.2 - h.2) : ℤ) : ℝ) : ℝ) : ℂ) +
      Complex.I * ((-(θ * ((h.1 * (x.2 - h.2) : ℤ) : ℝ)) : ℝ) : ℂ)) * ξ x = ξ x
    rw [h0, Complex.exp_zero, one_mul]
  right_inv ξ := by
    ext x
    change Complex.exp (Complex.I * ((-(θ * ((h.1 * x.2 : ℤ) : ℝ)) : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((θ * ((h.1 * ((x + h).2 - h.2) : ℤ) : ℝ) : ℝ) : ℂ)) *
        ξ (x + h - h)) = ξ x
    rw [← mul_assoc, ← Complex.exp_add, add_sub_cancel_right]
    have h0 : Complex.I * ((-(θ * ((h.1 * x.2 : ℤ) : ℝ)) : ℝ) : ℂ) +
        Complex.I * ((θ * ((h.1 * (x.2 + h.2 - h.2) : ℤ) : ℝ) : ℝ) : ℂ) = 0 := by
      rw [add_sub_cancel_right]; push_cast; ring
    change Complex.exp (Complex.I * ((-(θ * ((h.1 * x.2 : ℤ) : ℝ)) : ℝ) : ℂ) +
      Complex.I * ((θ * ((h.1 * (x.2 + h.2 - h.2) : ℤ) : ℝ) : ℝ) : ℂ)) * ξ x = ξ x
    rw [h0, Complex.exp_zero, one_mul]
  norm_map' ξ :=
    lp_norm_eq_of_phase (fun x ↦ -(θ * ((h.1 * x.2 : ℤ) : ℝ))) (Equiv.addRight h) ξ

private noncomputable def torusRightCLM (θ : ℝ) (h : ℤ × ℤ) : TorusHilbert →L[ℂ] TorusHilbert :=
  (torusRightEquiv θ h).toLinearIsometry.toContinuousLinearMap

private lemma torusRightCLM_coe (θ : ℝ) (h : ℤ × ℤ) (ξ : TorusHilbert) :
    torusRightCLM θ h ξ = torusRightEquiv θ h ξ := rfl

private lemma torusRightCLM_apply (θ : ℝ) (h : ℤ × ℤ) (ξ : TorusHilbert) (x : ℤ × ℤ) :
    torusRightCLM θ h ξ x =
      Complex.exp (-Complex.I * (θ : ℂ) * ((h.1 * x.2 : ℤ) : ℂ)) * ξ (x + h) := by
  rw [torusRightCLM_coe]
  change Complex.exp (Complex.I * ((-(θ * ((h.1 * x.2 : ℤ) : ℝ)) : ℝ) : ℂ)) * ξ (x + h) = _
  congr 2; push_cast; ring

private lemma commute_torusLeftCLM_torusRightCLM (θ : ℝ) (g h : ℤ × ℤ) :
    Commute (torusLeftCLM θ g) (torusRightCLM θ h) := by
  rw [commute_iff_eq]; ext ξ x
  simp only [mul_apply_eq_comp, torusLeftCLM_apply, torusRightCLM_apply]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, sub_add_eq_add_sub]
  congr 2; simp only [Prod.snd_sub, Prod.fst_add]; push_cast; ring

private lemma torusLeftCLM_torusDelta_zero (θ : ℝ) (g : ℤ × ℤ) :
    torusLeftCLM θ g (torusDelta (0, 0)) = torusRightCLM θ (-g) (torusDelta (0, 0)) := by
  ext x
  rw [torusLeftCLM_apply, torusRightCLM_apply, torusDelta_apply, torusDelta_apply]
  by_cases hx : x = g
  · subst hx
    simp only [sub_self, add_neg_cancel, Prod.zero_eq_mk, ↓reduceIte, mul_one, Prod.fst_neg]
    congr 1; push_cast; ring
  · have h1 : x - g ≠ (0, 0) := fun h ↦ hx (sub_eq_zero.mp h)
    have h2 : x + -g ≠ (0, 0) := fun h ↦ hx (sub_eq_zero.mp (by rwa [sub_eq_add_neg]))
    simp [h1, h2]

private lemma torusRightCLM_torusDelta_zero (θ : ℝ) (g : ℤ × ℤ) :
    torusRightCLM θ (-g) (torusDelta (0, 0)) =
      Complex.exp (Complex.I * (θ : ℂ) * ((g.1 * g.2 : ℤ) : ℂ)) • torusDelta g := by
  ext x
  rw [torusRightCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, torusDelta_apply,
    torusDelta_apply]
  by_cases hx : x = g
  · subst hx; simp [add_neg_cancel, Prod.zero_eq_mk, Prod.fst_neg, mul_comm]
  · have hne : x + -g ≠ (0, 0) := fun h ↦ hx (sub_eq_zero.mp (by rwa [sub_eq_add_neg]))
    simp [hx, hne]

private lemma star_torusLeftCLM_torusDelta_zero (θ : ℝ) (g : ℤ × ℤ) :
    star (torusLeftCLM θ g) (torusDelta (0, 0)) =
      Complex.exp (-Complex.I * (θ : ℂ) * ((g.1 * g.2 : ℤ) : ℂ)) •
        torusRightCLM θ g (torusDelta (0, 0)) := by
  rw [star_torusLeftCLM, smul_apply, torusLeftCLM_torusDelta_zero, neg_neg]

/-- The **noncommutative 2-torus von Neumann algebra** $L_\theta(\mathbb{Z}^2)''$ acting on
$\ell^2(\mathbb{Z} \times \mathbb{Z})$. -/
@[expose] noncomputable def torusVonNeumannAlgebra (θ : ℝ) : VonNeumannAlgebra TorusHilbert :=
  adjoin (Set.range (torusLeftCLM θ))

/-- Definitional unfolding of `VonNeumannAlgebra.torusVonNeumannAlgebra`. -/
theorem torusVonNeumannAlgebra_def (θ : ℝ) :
    torusVonNeumannAlgebra θ = adjoin (Set.range (torusLeftCLM θ)) := rfl

private lemma torusLeftCLM_mem_torusVonNeumannAlgebra (θ : ℝ) (g : ℤ × ℤ) :
    torusLeftCLM θ g ∈ torusVonNeumannAlgebra θ := subset_adjoin _ ⟨g, rfl⟩

/-- The left Weyl unitary `torusLeftCLM θ g` viewed as an element of `torusVonNeumannAlgebra θ`. -/
@[expose] noncomputable def torusLeftElem (θ : ℝ) (g : ℤ × ℤ) : torusVonNeumannAlgebra θ :=
  ⟨torusLeftCLM θ g, subset_adjoin _ ⟨g, rfl⟩⟩

/-- Underlying operator of `torusLeftElem θ g`. -/
@[simp] theorem coe_torusLeftElem (θ : ℝ) (g : ℤ × ℤ) :
    (torusLeftElem θ g : TorusHilbert →L[ℂ] TorusHilbert) = torusLeftCLM θ g := rfl

/-- Every left Weyl generator `torusLeftElem θ g` is unitary in `torusVonNeumannAlgebra θ`. -/
theorem torusLeftElem_mem_unitary (θ : ℝ) (g : ℤ × ℤ) :
    torusLeftElem θ g ∈ unitary (torusVonNeumannAlgebra θ) := by
  have h := torusLeftCLM_mem_unitary θ g
  rw [Unitary.mem_iff] at h ⊢
  exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩

/-- Canonical Weyl commutation relation in `torusVonNeumannAlgebra θ`:
$u_\theta(0, 1) u_\theta(1, 0) = e^{i\theta} u_\theta(1, 0) u_\theta(0, 1)$. -/
theorem torusLeftElem_comm_gen (θ : ℝ) :
    torusLeftElem θ (0, 1) * torusLeftElem θ (1, 0) =
      Complex.exp (Complex.I * (θ : ℂ)) • (torusLeftElem θ (1, 0) * torusLeftElem θ (0, 1)) :=
  Subtype.ext (torusLeftCLM_comm_gen θ)

private lemma torusRightCLM_mem_commutant_torusVonNeumannAlgebra (θ : ℝ) (h : ℤ × ℤ) :
    torusRightCLM θ h ∈ (torusVonNeumannAlgebra θ).commutant := by
  rw [torusVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_commutant_adjoin]
  rintro T (⟨g, rfl⟩ | hT)
  · exact (commute_torusLeftCLM_torusRightCLM θ g h).eq
  · obtain ⟨g, hh⟩ := Set.mem_star.mp hT
    have hT_eq : T = Complex.exp (-Complex.I * (θ : ℂ) * ((g.1 * g.2 : ℤ) : ℂ)) •
        torusLeftCLM θ (-g) := by
      rw [← star_torusLeftCLM, ← star_star T, hh]
    rw [hT_eq, smul_mul_assoc, mul_smul_comm, (commute_torusLeftCLM_torusRightCLM θ (-g) h).eq]

/-- The canonical tracial vector state
$\tau_\theta(x) = \langle \delta_{(0,0)}, x \delta_{(0,0)} \rangle$
on `torusVonNeumannAlgebra θ`. -/
noncomputable def torusVonNeumannTrace (θ : ℝ) : torusVonNeumannAlgebra θ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟪torusDelta (0, 0), x.1 (torusDelta (0, 0))⟫_ℂ
      map_add' := fun x y ↦ by
        change ⟪torusDelta (0, 0), (x.1 + y.1) (torusDelta (0, 0))⟫_ℂ = _
        rw [add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        change ⟪torusDelta (0, 0), (c • x.1) (torusDelta (0, 0))⟫_ℂ = c * _
        rw [smul_apply, inner_smul_right] }
    fun _ hx ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr hx)).inner_nonneg_right _

/-- Vector-state evaluation of `torusVonNeumannTrace`. -/
lemma torusVonNeumannTrace_apply (θ : ℝ) (x : torusVonNeumannAlgebra θ) :
    torusVonNeumannTrace θ x = ⟪torusDelta (0, 0), x.1 (torusDelta (0, 0))⟫_ℂ := by rfl

private lemma torusVonNeumannTrace_conj (θ : ℝ) (g : ℤ × ℤ) (x : torusVonNeumannAlgebra θ) :
    torusVonNeumannTrace θ (torusLeftElem θ g * x * star (torusLeftElem θ g)) =
      torusVonNeumannTrace θ x := by
  rw [torusVonNeumannTrace_apply, torusVonNeumannTrace_apply]
  have hcomm : x.1 (torusRightCLM θ g (torusDelta (0, 0))) =
      torusRightCLM θ g (x.1 (torusDelta (0, 0))) :=
    DFunLike.congr_fun
      (mem_commutant_iff.mp (torusRightCLM_mem_commutant_torusVonNeumannAlgebra θ g) x.1 x.2)
      (torusDelta (0, 0))
  let ζ : ℂ := Complex.exp (-Complex.I * (θ : ℂ) * ((g.1 * g.2 : ℤ) : ℂ))
  have hζ_norm : star ζ * ζ = 1 := by
    dsimp only [ζ]
    rw [show -Complex.I * (θ : ℂ) * ((g.1 * g.2 : ℤ) : ℂ) =
      Complex.I * ((-(θ * ((g.1 * g.2 : ℤ) : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      RCLike.star_def, Complex.conj_mul', norm_exp_I_mul_real]
    norm_num
  calc ⟪torusDelta (0, 0),
        (torusLeftCLM θ g * x.1 * star (torusLeftCLM θ g)) (torusDelta (0, 0))⟫_ℂ
      = ⟪star (torusLeftCLM θ g) (torusDelta (0, 0)),
          x.1 (star (torusLeftCLM θ g) (torusDelta (0, 0)))⟫_ℂ := by
        simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪ζ • torusRightCLM θ g (torusDelta (0, 0)),
          x.1 (ζ • torusRightCLM θ g (torusDelta (0, 0)))⟫_ℂ := by
        rw [star_torusLeftCLM_torusDelta_zero]
    _ = (star ζ * ζ) * ⟪torusRightCLM θ g (torusDelta (0, 0)),
          x.1 (torusRightCLM θ g (torusDelta (0, 0)))⟫_ℂ := by
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.star_def]; ring
    _ = ⟪torusRightCLM θ g (torusDelta (0, 0)),
          torusRightCLM θ g (x.1 (torusDelta (0, 0)))⟫_ℂ := by
        rw [hζ_norm, one_mul, hcomm]
    _ = ⟪torusDelta (0, 0), x.1 (torusDelta (0, 0))⟫_ℂ := by
        rw [torusRightCLM_coe, torusRightCLM_coe]
        exact (torusRightEquiv θ g).inner_map_map _ _

private lemma clm_eq_of_apply_torusDelta {T S : TorusHilbert →L[ℂ] TorusHilbert}
    (h : ∀ g : ℤ × ℤ, T (torusDelta g) = S (torusDelta g)) : T = S := by
  ext1 ξ
  have hT := (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) ξ).map T.toLinearMap T.continuous
  have hS := (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) ξ).map S.toLinearMap S.continuous
  refine (hT.congr_fun fun i ↦ ?_).unique hS
  have hsi : lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 i (ξ i) =
      ξ i • torusDelta i := by
    rw [torusDelta, ← lp.single_smul, smul_eq_mul, mul_one]
  change S (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 i (ξ i)) =
    T (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 i (ξ i))
  rw [hsi, map_smul, map_smul, h i]

private lemma eq_zero_of_apply_torusDelta_zero (θ : ℝ)
    {x : TorusHilbert →L[ℂ] TorusHilbert} (hx : x ∈ torusVonNeumannAlgebra θ)
    (h0 : x (torusDelta (0, 0)) = 0) : x = 0 := by
  refine clm_eq_of_apply_torusDelta fun g ↦ ?_
  have hg : torusDelta g = Complex.exp (-Complex.I * (θ : ℂ) * ((g.1 * g.2 : ℤ) : ℂ)) •
      torusRightCLM θ (-g) (torusDelta (0, 0)) := by
    rw [torusRightCLM_torusDelta_zero, smul_smul, ← Complex.exp_add]
    have h0' : -Complex.I * (θ : ℂ) * ((g.1 * g.2 : ℤ) : ℂ) +
        Complex.I * (θ : ℂ) * ((g.1 * g.2 : ℤ) : ℂ) = 0 := by ring
    rw [h0', Complex.exp_zero, one_smul]
  have hcomm := DFunLike.congr_fun
    (mem_commutant_iff.mp (torusRightCLM_mem_commutant_torusVonNeumannAlgebra θ (-g)) x hx)
    (torusDelta (0, 0))
  simp only [mul_apply_eq_comp] at hcomm
  rw [hg, map_smul, hcomm, h0, map_zero, smul_zero, zero_apply]

/-- `torusVonNeumannTrace θ` is a tracial state on `torusVonNeumannAlgebra θ`. -/
theorem isTracialState_torusVonNeumannTrace (θ : ℝ) :
    (torusVonNeumannTrace θ).IsTracialState := by
  rw [PositiveLinearMap.isTracialState_iff]
  refine ⟨?_, fun x y ↦ ?_⟩
  · rw [torusVonNeumannTrace_apply]; change ⟪torusDelta (0, 0), torusDelta (0, 0)⟫_ℂ = 1
    rw [inner_torusDelta_left, torusDelta_apply]; simp
  · let δ₀ := torusDelta (0, 0)
    let Tsub : StarSubalgebra ℂ (TorusHilbert →L[ℂ] TorusHilbert) :=
      { carrier := {a | a ∈ torusVonNeumannAlgebra θ ∧
          ∀ b : torusVonNeumannAlgebra θ, ⟪δ₀, (a * b.1) δ₀⟫_ℂ = ⟪δ₀, (b.1 * a) δ₀⟫_ℂ}
        mul_mem' := fun {a₁ a₂} ha₁ ha₂ ↦ ⟨mul_mem ha₁.1 ha₂.1, fun b ↦ by
          have h1 := ha₁.2 (⟨a₂, ha₂.1⟩ * b); have h2 := ha₂.2 (b * ⟨a₁, ha₁.1⟩)
          change ⟪δ₀, (a₁ * (a₂ * b.1)) δ₀⟫_ℂ = ⟪δ₀, ((a₂ * b.1) * a₁) δ₀⟫_ℂ at h1
          change ⟪δ₀, (a₂ * (b.1 * a₁)) δ₀⟫_ℂ = ⟪δ₀, ((b.1 * a₁) * a₂) δ₀⟫_ℂ at h2
          rw [mul_assoc, h1, mul_assoc, h2, mul_assoc]⟩
        one_mem' := ⟨one_mem _, fun _ ↦ by simp⟩
        add_mem' := fun {a₁ a₂} ha₁ ha₂ ↦ ⟨add_mem ha₁.1 ha₂.1, fun b ↦ by
          simp only [add_mul, mul_add, add_apply, inner_add_right, ha₁.2 b, ha₂.2 b]⟩
        zero_mem' := ⟨zero_mem _, fun _ ↦ by simp⟩
        algebraMap_mem' := fun c ↦ ⟨algebraMap_mem _ c, fun _ ↦ by
          simp [Algebra.algebraMap_eq_smul_one]⟩
        star_mem' := fun {a} ha ↦ ⟨star_mem ha.1, fun b ↦ by
          have h1 : ⟪δ₀, (star a * b.1) δ₀⟫_ℂ = (starRingEnd ℂ) ⟪δ₀, (star b.1 * a) δ₀⟫_ℂ := by
            rw [← inner_conj_symm]; congr 1
            rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.adjoint_inner_right]
          have h2 : ⟪δ₀, (b.1 * star a) δ₀⟫_ℂ = (starRingEnd ℂ) ⟪δ₀, (a * star b.1) δ₀⟫_ℂ := by
            rw [← inner_conj_symm]; congr 1
            rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right,
              ContinuousLinearMap.adjoint_inner_left]
          have hb := ha.2 (star b)
          change ⟪δ₀, (a * star b.1) δ₀⟫_ℂ = ⟪δ₀, (star b.1 * a) δ₀⟫_ℂ at hb
          rw [h1, h2, hb]⟩ }
    have hadj_le : StarAlgebra.adjoin ℂ (Set.range (torusLeftCLM θ)) ≤ Tsub :=
      StarAlgebra.adjoin_le fun _ ⟨g, hg⟩ ↦ hg ▸ ⟨torusLeftCLM_mem_torusVonNeumannAlgebra θ g,
        fun b ↦ by
          have hconj := torusVonNeumannTrace_conj θ g (b * torusLeftElem θ g)
          have hu_star : torusLeftElem θ g * (b * torusLeftElem θ g) *
              star (torusLeftElem θ g) = torusLeftElem θ g * b := Subtype.ext <| by
            change torusLeftCLM θ g * (b.1 * torusLeftCLM θ g) * star (torusLeftCLM θ g) =
              torusLeftCLM θ g * b.1
            rw [mul_assoc, mul_assoc, (Unitary.mem_iff.mp (torusLeftCLM_mem_unitary θ g)).2,
              mul_one]
          rw [hu_star, torusVonNeumannTrace_apply, torusVonNeumannTrace_apply] at hconj
          exact hconj⟩
    have hδ_norm : ‖δ₀‖ = 1 := by
      change ‖lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (0, 0) 1‖ = 1
      rw [lp.norm_single (by simp)]; simp
    apply eq_of_forall_dist_le; intro ε hε
    let δ : ℝ := ε / (2 * (‖y.1‖ + 1))
    obtain ⟨t, ht, happrox⟩ := exists_forall_norm_sub_apply_lt_of_mem_adjoin x.2
      (fun b : Bool ↦ if b then y.1 δ₀ else δ₀) (div_pos hε (by positivity) : 0 < δ)
    have ht_eq := (hadj_le ht).2 y
    have hdiff : torusVonNeumannTrace θ (x * y) - torusVonNeumannTrace θ (y * x) =
        ⟪δ₀, x.1 (y.1 δ₀) - t (y.1 δ₀)⟫_ℂ + ⟪y.1.adjoint δ₀, t δ₀ - x.1 δ₀⟫_ℂ := by
      rw [torusVonNeumannTrace_apply, torusVonNeumannTrace_apply]
      change ⟪δ₀, (x.1 * y.1) δ₀⟫_ℂ - ⟪δ₀, (y.1 * x.1) δ₀⟫_ℂ = _
      simp only [mul_apply_eq_comp] at ht_eq ⊢
      rw [inner_sub_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left, ht_eq]; ring
    rw [dist_eq_norm, hdiff]
    have hbound1 : ‖⟪δ₀, x.1 (y.1 δ₀) - t (y.1 δ₀)⟫_ℂ‖ ≤ δ :=
      (norm_inner_le_norm _ _).trans (by rw [hδ_norm, one_mul]; exact (happrox true).le)
    have hbound2 : ‖⟪y.1.adjoint δ₀, t δ₀ - x.1 δ₀⟫_ℂ‖ ≤ ‖y.1‖ * δ :=
      (norm_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right (y.1.adjoint.le_opNorm _) (norm_nonneg _)).trans <| by
          rw [LinearIsometryEquiv.norm_map, hδ_norm, mul_one, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (happrox false).le (norm_nonneg _)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ δ + ‖y.1‖ * δ := add_le_add hbound1 hbound2
      _ = (‖y.1‖ + 1) * δ := by ring
      _ = ε / 2 := by dsimp [δ]; field_simp [(by positivity : (‖y.1‖ + 1 : ℝ) ≠ 0)]
      _ ≤ ε := by linarith

/-- `torusVonNeumannTrace θ` is faithful on `torusVonNeumannAlgebra θ`. -/
theorem isFaithful_torusVonNeumannTrace (θ : ℝ) : (torusVonNeumannTrace θ).IsFaithful := by
  intro x hx; rw [torusVonNeumannTrace_apply] at hx
  have hinner : ⟪x.1 (torusDelta (0, 0)), x.1 (torusDelta (0, 0))⟫_ℂ = 0 := by
    change ⟪torusDelta (0, 0), (star x.1 * x.1) (torusDelta (0, 0))⟫_ℂ = 0 at hx
    simpa [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] using hx
  exact Subtype.ext (eq_zero_of_apply_torusDelta_zero θ x.2 (inner_self_eq_zero.mp hinner))

private lemma torusLeftCLM_conj_inner_norm_le (θ : ℝ)
    (T : TorusHilbert →L[ℂ] TorusHilbert) (ξ η : TorusHilbert) (g : ℤ × ℤ) :
    ‖⟪(torusLeftCLM θ g * T * star (torusLeftCLM θ g)) ξ, η⟫_ℂ‖ ≤ ‖T‖ * ‖ξ‖ * ‖η‖ := by
  have hnorm_l : ∀ h : ℤ × ℤ, ‖torusLeftCLM θ h‖ ≤ 1 := fun h ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [torusLeftCLM_coe, LinearIsometryEquiv.norm_map, one_mul]
  have hnorm_sl : ‖star (torusLeftCLM θ g)‖ ≤ 1 := by
    rw [star_torusLeftCLM_eq_symm]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      change ‖(torusLeftEquiv θ g).symm v‖ ≤ 1 * ‖v‖
      rw [LinearIsometryEquiv.norm_map, one_mul]
  calc ‖⟪(torusLeftCLM θ g * T * star (torusLeftCLM θ g)) ξ, η⟫_ℂ‖
      ≤ ‖(torusLeftCLM θ g * T * star (torusLeftCLM θ g)) ξ‖ * ‖η‖ := norm_inner_le_norm _ _
    _ ≤ ‖torusLeftCLM θ g * T * star (torusLeftCLM θ g)‖ * ‖ξ‖ * ‖η‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖torusLeftCLM θ g‖ * ‖T‖ * ‖star (torusLeftCLM θ g)‖) * ‖ξ‖ * ‖η‖ := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖T‖ * 1) * ‖ξ‖ * ‖η‖ := by gcongr; exact hnorm_l g
    _ = ‖T‖ * ‖ξ‖ * ‖η‖ := by ring

private noncomputable def torusConjCoeff (θ : ℝ)
    (T : TorusHilbert →L[ℂ] TorusHilbert) (ξ η : TorusHilbert) :
    ComplexUCB (Multiplicative (ℤ × ℤ)) :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun g ↦ ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
        star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, η⟫_ℂ)
      (‖T‖ * ‖ξ‖ * ‖η‖)
      (fun g ↦ torusLeftCLM_conj_inner_norm_le θ T ξ η (Multiplicative.toAdd g)),
    mem_complexUCB_iff.mpr fun ε hε ↦ by
      rw [nhds_discrete]
      exact eventually_pure.mpr fun x ↦ by simp [hε]⟩

private noncomputable def torusMeanCLM (θ : ℝ)
    (m : ComplexMean (Multiplicative (ℤ × ℤ)))
    (T : TorusHilbert →L[ℂ] TorusHilbert) : TorusHilbert →L[ℂ] TorusHilbert :=
  let B : TorusHilbert →L⋆[ℂ] TorusHilbert →L[ℂ] ℂ :=
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun ξ η ↦ m (torusConjCoeff θ T ξ η))
      (fun ξ₁ ξ₂ η ↦ by
        rw [show torusConjCoeff θ T (ξ₁ + ξ₂) η =
            torusConjCoeff θ T ξ₁ η + torusConjCoeff θ T ξ₂ η from
          ComplexUCB.ext fun g ↦ by
            change ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
                star (torusLeftCLM θ (Multiplicative.toAdd g))) (ξ₁ + ξ₂), η⟫_ℂ = _
            rw [map_add, inner_add_left]
            rfl, map_add])
      (fun c ξ η ↦ by
        rw [show torusConjCoeff θ T (c • ξ) η =
            (starRingEnd ℂ c) • torusConjCoeff θ T ξ η from
          ComplexUCB.ext fun g ↦ by
            change ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
                star (torusLeftCLM θ (Multiplicative.toAdd g))) (c • ξ), η⟫_ℂ = _
            rw [map_smul, inner_smul_left]
            rfl, map_smul])
      (fun ξ η₁ η₂ ↦ by
        rw [show torusConjCoeff θ T ξ (η₁ + η₂) =
            torusConjCoeff θ T ξ η₁ + torusConjCoeff θ T ξ η₂ from
          ComplexUCB.ext fun g ↦ by
            change ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
                star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, η₁ + η₂⟫_ℂ = _
            rw [inner_add_right]
            rfl, map_add])
      (fun c ξ η ↦ by
        rw [show torusConjCoeff θ T ξ (c • η) = c • torusConjCoeff θ T ξ η from
          ComplexUCB.ext fun g ↦ by
            change ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
                star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, c • η⟫_ℂ = _
            rw [inner_smul_right]
            rfl, map_smul]; rfl)).mkContinuous₂
      ‖T‖ fun ξ η ↦ (m.norm_apply_le _).trans (by
        change ‖(torusConjCoeff θ T ξ η : Multiplicative (ℤ × ℤ) →ᵇ ℂ)‖ ≤ ‖T‖ * ‖ξ‖ * ‖η‖
        rw [BoundedContinuousFunction.norm_le (by positivity)]
        exact fun g ↦ torusLeftCLM_conj_inner_norm_le θ T ξ η (Multiplicative.toAdd g))
  ((InnerProductSpace.toDual ℂ TorusHilbert).symm :
    StrongDual ℂ TorusHilbert →L⋆[ℂ] TorusHilbert).comp B

private lemma torusMeanCLM_inner (θ : ℝ)
    (m : ComplexMean (Multiplicative (ℤ × ℤ)))
    (T : TorusHilbert →L[ℂ] TorusHilbert) (ξ η : TorusHilbert) :
    ⟪torusMeanCLM θ m T ξ, η⟫_ℂ = m (torusConjCoeff θ T ξ η) := by
  dsimp only [torusMeanCLM]
  change ⟪(InnerProductSpace.toDual ℂ TorusHilbert).symm _, η⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply]; rfl

private lemma torusLeftCLM_conj_phase_cancel (θ : ℝ) (a b : ℤ × ℤ)
    (T : TorusHilbert →L[ℂ] TorusHilbert) :
    torusLeftCLM θ a * (torusLeftCLM θ b * T * star (torusLeftCLM θ b)) *
      star (torusLeftCLM θ a) =
      torusLeftCLM θ (a + b) * T * star (torusLeftCLM θ (a + b)) := by
  let c : ℂ := Complex.exp (-Complex.I * (θ : ℂ) * ((b.2 * a.1 : ℤ) : ℂ))
  have hc_norm : c * star c = 1 := by
    dsimp only [c]
    rw [show -Complex.I * (θ : ℂ) * ((b.2 * a.1 : ℤ) : ℂ) =
      Complex.I * ((-(θ * ((b.2 * a.1 : ℤ) : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_I_mul_real]
    norm_num
  have hmul : torusLeftCLM θ a * torusLeftCLM θ b = c • torusLeftCLM θ (a + b) :=
    torusLeftCLM_mul θ a b
  have hsmul : star (torusLeftCLM θ b) * star (torusLeftCLM θ a) =
      star c • star (torusLeftCLM θ (a + b)) := by
    rw [← star_mul, hmul, star_smul]
  calc torusLeftCLM θ a * (torusLeftCLM θ b * T * star (torusLeftCLM θ b)) *
        star (torusLeftCLM θ a)
      = (torusLeftCLM θ a * torusLeftCLM θ b) * T *
          (star (torusLeftCLM θ b) * star (torusLeftCLM θ a)) := by simp only [mul_assoc]
    _ = (c • torusLeftCLM θ (a + b)) * T * (star c • star (torusLeftCLM θ (a + b))) := by
        rw [hmul, hsmul]
    _ = (c * star c) • (torusLeftCLM θ (a + b) * T * star (torusLeftCLM θ (a + b))) := by
        rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = torusLeftCLM θ (a + b) * T * star (torusLeftCLM θ (a + b)) := by rw [hc_norm, one_smul]

private lemma torusMeanCLM_mem_commutant (θ : ℝ)
    {m : ComplexMean (Multiplicative (ℤ × ℤ))} (hm : m.IsLeftInvariant)
    (T : TorusHilbert →L[ℂ] TorusHilbert) :
    torusMeanCLM θ m T ∈ (torusVonNeumannAlgebra θ).commutant := by
  rw [torusVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_commutant_adjoin]
  have hmul_h : ∀ a : ℤ × ℤ,
      torusMeanCLM θ m T * torusLeftCLM θ a = torusLeftCLM θ a * torusMeanCLM θ m T := fun a ↦ by
    ext1 ξ; refine ext_inner_right ℂ fun η ↦ ?_
    change ⟪torusMeanCLM θ m T (torusLeftCLM θ a ξ), η⟫_ℂ =
      ⟪torusLeftCLM θ a (torusMeanCLM θ m T ξ), η⟫_ℂ
    have hradj : ⟪torusLeftCLM θ a (torusMeanCLM θ m T ξ), η⟫_ℂ =
        ⟪torusMeanCLM θ m T ξ, star (torusLeftCLM θ a) η⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    rw [hradj, torusMeanCLM_inner, torusMeanCLM_inner]
    let ha : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd a
    have hltr : ComplexUCB.leftTranslation ha
        (torusConjCoeff θ T ξ (star (torusLeftCLM θ a) η)) =
        torusConjCoeff θ T (torusLeftCLM θ a ξ) η := ComplexUCB.ext fun g ↦ by
      rw [ComplexUCB.leftTranslation_apply]
      change ⟪(torusLeftCLM θ (-a + Multiplicative.toAdd g) * T *
          star (torusLeftCLM θ (-a + Multiplicative.toAdd g))) ξ,
          star (torusLeftCLM θ a) η⟫_ℂ =
        ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
          star (torusLeftCLM θ (Multiplicative.toAdd g))) (torusLeftCLM θ a ξ), η⟫_ℂ
      have hconj := congrArg (· * torusLeftCLM θ a)
        (torusLeftCLM_conj_phase_cancel θ a (-a + Multiplicative.toAdd g) T)
      rw [mul_assoc, (Unitary.mem_iff.mp (torusLeftCLM_mem_unitary θ a)).1, mul_one,
        add_neg_cancel_left] at hconj
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        star_star, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hconj]
    rw [← hltr, hm.apply_leftTranslation]
  rintro s (⟨a, rfl⟩ | hs)
  · exact (hmul_h a).symm
  · obtain ⟨a, hh⟩ := Set.mem_star.mp hs
    rw [show s = star (torusLeftCLM θ a) by rw [← star_star s, hh]]
    have hL : star (torusLeftCLM θ a) * torusLeftCLM θ a = 1 :=
      (Unitary.mem_iff.mp (torusLeftCLM_mem_unitary θ a)).1
    have hR : torusLeftCLM θ a * star (torusLeftCLM θ a) = 1 :=
      (Unitary.mem_iff.mp (torusLeftCLM_mem_unitary θ a)).2
    calc star (torusLeftCLM θ a) * torusMeanCLM θ m T
        = (star (torusLeftCLM θ a) * torusMeanCLM θ m T) *
            (torusLeftCLM θ a * star (torusLeftCLM θ a)) := by rw [hR, mul_one]
      _ = star (torusLeftCLM θ a) * (torusMeanCLM θ m T * torusLeftCLM θ a) *
            star (torusLeftCLM θ a) := by simp only [mul_assoc]
      _ = star (torusLeftCLM θ a) * (torusLeftCLM θ a * torusMeanCLM θ m T) *
            star (torusLeftCLM θ a) := by rw [hmul_h a]
      _ = (star (torusLeftCLM θ a) * torusLeftCLM θ a) *
            (torusMeanCLM θ m T * star (torusLeftCLM θ a)) := by simp only [mul_assoc]
      _ = torusMeanCLM θ m T * star (torusLeftCLM θ a) := by rw [hL, one_mul]

private lemma torusMeanCLM_nonneg (θ : ℝ)
    (m : ComplexMean (Multiplicative (ℤ × ℤ)))
    {T : TorusHilbert →L[ℂ] TorusHilbert} (hT : 0 ≤ T) : 0 ≤ torusMeanCLM θ m T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro ξ; rw [torusMeanCLM_inner]
  have hT_pos := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT)
  let fR : Multiplicative (ℤ × ℤ) → ℝ := fun g ↦
    (⟪T (star (torusLeftCLM θ (Multiplicative.toAdd g)) ξ),
      star (torusLeftCLM θ (Multiplicative.toAdd g)) ξ⟫_ℂ).re
  have hfR_nn : ∀ g, 0 ≤ fR g := fun g ↦ (hT_pos _).2
  have hinner_eq : ∀ g,
      ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
        star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, ξ⟫_ℂ = (fR g : ℂ) := fun g ↦ by
    dsimp only [fR]
    rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    exact (hT_pos _).1.symm
  have hfR_bd : ∀ g, ‖fR g‖ ≤ ‖T‖ * ‖ξ‖ * ‖ξ‖ := fun g ↦ by
    have habs : |fR g| =
        |(⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
          star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, ξ⟫_ℂ).re| := by
      rw [hinner_eq g, Complex.ofReal_re]
    rw [Real.norm_eq_abs, habs]
    exact (Complex.abs_re_le_norm _).trans
      (torusLeftCLM_conj_inner_norm_le θ T ξ ξ (Multiplicative.toAdd g))
  let bR : Multiplicative (ℤ × ℤ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete fR (‖T‖ * ‖ξ‖ * ‖ξ‖) hfR_bd
  let uR : UCB (Multiplicative (ℤ × ℤ)) := (UCB.discreteAlgEquiv (Multiplicative (ℤ × ℤ))).symm bR
  have huR_nn : 0 ≤ uR := by
    rw [show (0 : UCB (Multiplicative (ℤ × ℤ))) =
      (UCB.discreteAlgEquiv (Multiplicative (ℤ × ℤ))).symm (0 : Multiplicative (ℤ × ℤ) →ᵇ ℝ) from
        (map_zero _).symm]
    exact (UCB.discreteAlgEquiv_symm_le_discreteAlgEquiv_symm_iff
      (f := (0 : Multiplicative (ℤ × ℤ) →ᵇ ℝ)) (h := bR)).mpr fun g ↦ hfR_nn g
  have hcoeff_eq : torusConjCoeff θ T ξ ξ = ComplexUCB.ofReal uR := ComplexUCB.ext fun g ↦ by
    rw [ComplexUCB.ofReal_apply,
      show (uR : Multiplicative (ℤ × ℤ) →ᵇ ℝ) = bR from UCB.coe_discreteAlgEquiv_symm bR]
    exact hinner_eq g
  rw [hcoeff_eq]
  have hm_nn := Complex.nonneg_iff.mp (m.map_nonneg huR_nn)
  exact ⟨Complex.ext rfl hm_nn.2, hm_nn.1⟩

private noncomputable def torusMeanExpectation (θ : ℝ)
    {m : ComplexMean (Multiplicative (ℤ × ℤ))} (hm : m.IsLeftInvariant) :
    (TorusHilbert →L[ℂ] TorusHilbert) →ₗ[ℂ] (torusVonNeumannAlgebra θ).commutant where
  toFun T := ⟨torusMeanCLM θ m T, torusMeanCLM_mem_commutant θ hm T⟩
  map_add' T S := Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦
      ext_inner_right ℂ fun η ↦ by
    change ⟪torusMeanCLM θ m (T + S) ξ, η⟫_ℂ = ⟪torusMeanCLM θ m T ξ + torusMeanCLM θ m S ξ, η⟫_ℂ
    rw [inner_add_left, torusMeanCLM_inner, torusMeanCLM_inner, torusMeanCLM_inner,
      show torusConjCoeff θ (T + S) ξ η =
          torusConjCoeff θ T ξ η + torusConjCoeff θ S ξ η from
        ComplexUCB.ext fun g ↦ by
          change ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * (T + S) *
              star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, η⟫_ℂ =
            ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
              star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, η⟫_ℂ +
            ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * S *
              star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, η⟫_ℂ
          rw [mul_add, add_mul, add_apply, inner_add_left], map_add]
  map_smul' c T := Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦
      ext_inner_right ℂ fun η ↦ by
    change ⟪torusMeanCLM θ m (c • T) ξ, η⟫_ℂ = ⟪c • torusMeanCLM θ m T ξ, η⟫_ℂ
    rw [inner_smul_left, torusMeanCLM_inner, torusMeanCLM_inner,
      show torusConjCoeff θ (c • T) ξ η =
          (starRingEnd ℂ c) • torusConjCoeff θ T ξ η from
        ComplexUCB.ext fun g ↦ by
          change ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * (c • T) *
              star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, η⟫_ℂ =
            (starRingEnd ℂ c) * ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
              star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, η⟫_ℂ
          rw [mul_smul_comm, smul_mul_assoc, smul_apply, inner_smul_left],
      map_smul, smul_eq_mul]

/-- The noncommutative 2-torus von Neumann algebra `torusVonNeumannAlgebra θ` is injective for
every $\theta \in \mathbb{R}$, proved under standard Lean axioms. -/
theorem isInjective_torusVonNeumannAlgebra (θ : ℝ) : (torusVonNeumannAlgebra θ).IsInjective := by
  have _ : TauCeti.Amenable (Multiplicative (ℤ × ℤ)) := inferInstance
  obtain ⟨m, hm⟩ :=
    TauCeti.amenable_iff_exists_complexMean.mp ‹TauCeti.Amenable (Multiplicative (ℤ × ℤ))›
  let E := torusMeanExpectation θ hm
  have hE_inj : (torusVonNeumannAlgebra θ).commutant.IsInjective := by
    refine isInjective_of_expectation E (fun _ hT ↦ torusMeanCLM_nonneg θ m hT) ?_
      (fun b T ↦ ?_) (fun T b ↦ ?_)
    · refine Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
      change ⟪torusMeanCLM θ m 1 ξ, η⟫_ℂ = ⟪ξ, η⟫_ℂ; rw [torusMeanCLM_inner]
      have hcoeff1 : torusConjCoeff θ 1 ξ η =
          ⟪ξ, η⟫_ℂ • (1 : ComplexUCB (Multiplicative (ℤ × ℤ))) := ComplexUCB.ext fun g ↦ by
        change ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * 1 *
            star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, η⟫_ℂ = ⟪ξ, η⟫_ℂ * 1
        rw [mul_one,
          show torusLeftCLM θ (Multiplicative.toAdd g) *
            star (torusLeftCLM θ (Multiplicative.toAdd g)) = 1 from
            (Unitary.mem_iff.mp (torusLeftCLM_mem_unitary θ _)).2]
        simp
      rw [hcoeff1, map_smul, m.map_one, smul_eq_mul, mul_one]
    · refine Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
      change ⟪torusMeanCLM θ m (b.1 * T) ξ, η⟫_ℂ = ⟪(b.1 * torusMeanCLM θ m T) ξ, η⟫_ℂ
      have hradj : ⟪(b.1 * torusMeanCLM θ m T) ξ, η⟫_ℂ = ⟪torusMeanCLM θ m T ξ, star b.1 η⟫_ℂ := by
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint]
      rw [hradj, torusMeanCLM_inner, torusMeanCLM_inner]
      exact congrArg m <| ComplexUCB.ext fun g ↦ by
        have hb_comm : torusLeftCLM θ (Multiplicative.toAdd g) * b.1 =
            b.1 * torusLeftCLM θ (Multiplicative.toAdd g) :=
          mem_commutant_iff.mp b.2 (torusLeftCLM θ (Multiplicative.toAdd g))
            (torusLeftCLM_mem_torusVonNeumannAlgebra θ _)
        change ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * (b.1 * T) *
            star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, η⟫_ℂ =
          ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
            star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, star b.1 η⟫_ℂ
        rw [← mul_assoc (torusLeftCLM θ (Multiplicative.toAdd g)) b.1 T, hb_comm, mul_assoc b.1,
          mul_assoc b.1, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint]
    · refine Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
      change ⟪torusMeanCLM θ m (T * b.1) ξ, η⟫_ℂ = ⟪torusMeanCLM θ m T (b.1 ξ), η⟫_ℂ
      rw [torusMeanCLM_inner, torusMeanCLM_inner]
      exact congrArg m <| ComplexUCB.ext fun g ↦ by
        have hb_comm : b.1 * star (torusLeftCLM θ (Multiplicative.toAdd g)) =
            star (torusLeftCLM θ (Multiplicative.toAdd g)) * b.1 := by
          have hb_c := mem_commutant_iff.mp b.2 (torusLeftCLM θ (Multiplicative.toAdd g))
            (torusLeftCLM_mem_torusVonNeumannAlgebra θ _)
          have hL : star (torusLeftCLM θ (Multiplicative.toAdd g)) *
              torusLeftCLM θ (Multiplicative.toAdd g) = 1 :=
            (Unitary.mem_iff.mp (torusLeftCLM_mem_unitary θ _)).1
          have hR : torusLeftCLM θ (Multiplicative.toAdd g) *
              star (torusLeftCLM θ (Multiplicative.toAdd g)) = 1 :=
            (Unitary.mem_iff.mp (torusLeftCLM_mem_unitary θ _)).2
          calc b.1 * star (torusLeftCLM θ (Multiplicative.toAdd g))
              = (star (torusLeftCLM θ (Multiplicative.toAdd g)) *
                  torusLeftCLM θ (Multiplicative.toAdd g)) *
                  b.1 * star (torusLeftCLM θ (Multiplicative.toAdd g)) := by rw [hL, one_mul]
            _ = star (torusLeftCLM θ (Multiplicative.toAdd g)) *
                  (torusLeftCLM θ (Multiplicative.toAdd g) * b.1) *
                  star (torusLeftCLM θ (Multiplicative.toAdd g)) := by simp only [mul_assoc]
            _ = star (torusLeftCLM θ (Multiplicative.toAdd g)) *
                  (b.1 * torusLeftCLM θ (Multiplicative.toAdd g)) *
                  star (torusLeftCLM θ (Multiplicative.toAdd g)) := by rw [hb_c]
            _ = (star (torusLeftCLM θ (Multiplicative.toAdd g)) * b.1) *
                  (torusLeftCLM θ (Multiplicative.toAdd g) *
                    star (torusLeftCLM θ (Multiplicative.toAdd g))) := by simp only [mul_assoc]
            _ = star (torusLeftCLM θ (Multiplicative.toAdd g)) * b.1 := by rw [hR, mul_one]
        change ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * (T * b.1) *
            star (torusLeftCLM θ (Multiplicative.toAdd g))) ξ, η⟫_ℂ =
          ⟪(torusLeftCLM θ (Multiplicative.toAdd g) * T *
            star (torusLeftCLM θ (Multiplicative.toAdd g))) (b.1 ξ), η⟫_ℂ
        rw [← mul_assoc (torusLeftCLM θ (Multiplicative.toAdd g)) T b.1,
          mul_assoc (torusLeftCLM θ (Multiplicative.toAdd g) * T) b.1, hb_comm,
          ← mul_assoc (torusLeftCLM θ (Multiplicative.toAdd g) * T), mul_apply_eq_comp]
  exact (connes_injective_commutant_iff_proof (torusVonNeumannAlgebra θ)).mpr hE_inj

/-- Whenever $\theta / (2\pi)$ is irrational, `torusVonNeumannAlgebra θ` is a factor. -/
theorem isFactor_torusVonNeumannAlgebra {θ : ℝ} (hθ : Irrational (θ / (2 * Real.pi))) :
    (torusVonNeumannAlgebra θ).IsFactor := by
  rw [isFactor_iff, eq_bot_iff]; intro z hz
  obtain ⟨hzL, hzC⟩ := mem_center_iff.mp hz
  let ξ : TorusHilbert := z (torusDelta (0, 0))
  have hrel : ∀ g : ℤ × ℤ, torusLeftCLM θ g ξ = torusRightCLM θ (-g) ξ := fun g ↦ by
    have hcommL := DFunLike.congr_fun
      (mem_commutant_iff.mp hzC (torusLeftCLM θ g)
        (torusLeftCLM_mem_torusVonNeumannAlgebra θ g))
      (torusDelta (0, 0))
    have hcommR := DFunLike.congr_fun
      (mem_commutant_iff.mp (torusRightCLM_mem_commutant_torusVonNeumannAlgebra θ (-g)) z hzL)
      (torusDelta (0, 0))
    simp only [mul_apply_eq_comp] at hcommL hcommR
    calc torusLeftCLM θ g ξ = z (torusLeftCLM θ g (torusDelta (0, 0))) := by
          dsimp [ξ]; rw [hcommL]
      _ = z (torusRightCLM θ (-g) (torusDelta (0, 0))) := by rw [torusLeftCLM_torusDelta_zero]
      _ = torusRightCLM θ (-g) ξ := by simpa [ξ] using hcommR
  have hzero : ∀ k : ℤ × ℤ, k ≠ (0, 0) → ξ k = 0 := fun k hk ↦ by
    have hphase_ne : ∀ m : ℤ, m ≠ 0 →
        Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) ≠ 1 := fun m hm hexp ↦ by
      rw [Complex.exp_eq_one_iff] at hexp
      obtain ⟨n, hn⟩ := hexp
      have hre : θ * (m : ℝ) = (n : ℝ) * (2 * Real.pi) := by
        have hn' : Complex.I * ((θ * (m : ℝ) : ℝ) : ℂ) =
            (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; linear_combination hn
        simpa using congrArg Complex.im hn'
      have hrat : ((n / m : ℚ) : ℝ) = θ / (2 * Real.pi) := by
        push_cast
        have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
        have h2pi : 2 * Real.pi ≠ 0 := by positivity
        field_simp
        linarith
      exact hθ ⟨n / m, hrat⟩
    by_cases hk1 : k.1 ≠ 0
    · have hpt := congrArg (fun v : TorusHilbert ↦ v (k + (0, 1))) (hrel (0, 1))
      rw [torusLeftCLM_apply, torusRightCLM_apply] at hpt
      have hsub : k + (0, 1) - (0, 1) = k := add_sub_cancel_right k (0, 1)
      have hadd : k + (0, 1) + -(0, 1) = k := add_neg_cancel_right k (0, 1)
      rw [hsub, hadd] at hpt
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at hpt
      have hpt' : Complex.exp (Complex.I * (θ : ℂ) * (k.1 : ℂ)) * ξ k = ξ k := by
        simpa using hpt
      have hfac : (Complex.exp (Complex.I * (θ : ℂ) * (k.1 : ℂ)) - 1) * ξ k = 0 := by
        rw [sub_mul, one_mul, hpt', sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (hphase_ne k.1 hk1))
    · have hk2 : k.2 ≠ 0 := fun h2 ↦ hk (Prod.ext (not_not.mp hk1) h2)
      have hpt := congrArg (fun v : TorusHilbert ↦ v (k + (1, 0))) (hrel (1, 0))
      rw [torusLeftCLM_apply, torusRightCLM_apply] at hpt
      have hsub : k + (1, 0) - (1, 0) = k := add_sub_cancel_right k (1, 0)
      have hadd : k + (1, 0) + -(1, 0) = k := add_neg_cancel_right k (1, 0)
      rw [hsub, hadd] at hpt
      simp only [Prod.fst_add, Prod.snd_add, add_zero, Prod.fst_neg] at hpt
      have hpt' : ξ k = Complex.exp (Complex.I * (θ : ℂ) * (k.2 : ℂ)) * ξ k := by
        simpa using hpt
      have hfac : (Complex.exp (Complex.I * (θ : ℂ) * (k.2 : ℂ)) - 1) * ξ k = 0 := by
        rw [sub_mul, one_mul, ← hpt', sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (hphase_ne k.2 hk2))
  have hvec : (z - algebraMap ℂ (TorusHilbert →L[ℂ] TorusHilbert) (ξ (0, 0)))
      (torusDelta (0, 0)) = 0 := by
    ext g
    simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lp.coeFn_zero,
      Pi.zero_apply, sub_eq_zero]
    change ξ g = ξ (0, 0) * torusDelta (0, 0) g
    rw [torusDelta_apply]
    by_cases hg : g = (0, 0)
    · subst hg; simp
    · simp [hg, hzero g hg]
  rw [mem_bot]
  exact ⟨ξ (0, 0), (sub_eq_zero.mp
    (eq_zero_of_apply_torusDelta_zero θ (sub_mem hzL (algebraMap_mem _ (ξ (0, 0)))) hvec)).symm⟩

private lemma isNormalFaithfulSemifiniteTrace_torusVonNeumannTrace (θ : ℝ) :
    IsNormalFaithfulSemifiniteTrace (torusVonNeumannAlgebra θ)
      (fun x ↦ ENNReal.ofReal (torusVonNeumannTrace θ x).re) := by
  let D : torusVonNeumannAlgebra θ → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (torusVonNeumannTrace θ x).re
  have hre_nn : ∀ {x : torusVonNeumannAlgebra θ}, 0 ≤ x →
      0 ≤ (torusVonNeumannTrace θ x).re := fun hx ↦
    (Complex.nonneg_iff.mp (map_nonneg (torusVonNeumannTrace θ) hx)).1
  rw [isNormalFaithfulSemifiniteTrace_iff]
  refine ⟨by simp, fun hx hy ↦ ?_, fun r {x} hx ↦ ?_, fun x ↦ ?_, fun {x} hx h0 ↦ ?_,
      fun S x hne hpos hdir hlub ↦ ?_, fun hx hne ↦ ⟨_, hx, le_rfl, hne, ENNReal.ofReal_lt_top⟩⟩
  · rw [map_add, Complex.add_re, ENNReal.ofReal_add (hre_nn hx) (hre_nn hy)]
  · rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · rw [(isTracialState_torusVonNeumannTrace θ).map_mul_comm (star x) x]
  · have hx_nonneg : (0 : TorusHilbert →L[ℂ] TorusHilbert) ≤ x.1 := Subtype.coe_le_coe.mpr hx
    have hm_x := Complex.nonneg_iff.mp (map_nonneg (torusVonNeumannTrace θ) hx)
    have hx_tr0 : torusVonNeumannTrace θ x = 0 :=
      Complex.ext (le_antisymm (ENNReal.ofReal_eq_zero.mp h0) hm_x.1) hm_x.2.symm
    obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx_nonneg
    have hy0 : y (torusDelta (0, 0)) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      have h1 : ⟪torusDelta (0, 0), x.1 (torusDelta (0, 0))⟫_ℂ = 0 := by
        simpa [torusVonNeumannTrace_apply] using hx_tr0
      rwa [hy, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right] at h1
    have hxδ : x.1 (torusDelta (0, 0)) = 0 := by
      rw [hy, mul_apply_eq_comp, hy0, map_zero]
    have htr0 : torusVonNeumannTrace θ (star x * x) = 0 := by
      rw [torusVonNeumannTrace_apply]
      change ⟪torusDelta (0, 0), (star x.1 * x.1) (torusDelta (0, 0))⟫_ℂ = 0
      rw [mul_apply_eq_comp, hxδ, map_zero, inner_zero_right]
    exact isFaithful_torusVonNeumannTrace θ x htr0
  · have hle_sup : ⨆ s : S, D s.1 ≤ D x := iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (by
      have hsub := hre_nn (sub_nonneg.mpr (hlub.1 s.2))
      rw [map_sub, Complex.sub_re] at hsub; linarith)
    refine le_antisymm ?_ hle_sup
    by_contra hlt; have hstrict : ⨆ s : S, D s.1 < D x := lt_of_not_ge hlt
    let ofCLM : (TorusHilbert →L[ℂ] TorusHilbert) → (TorusHilbert →WOT[ℂ] TorusHilbert) :=
      ContinuousLinearMapWOT.ofCLM
    let K_WOT : Set (TorusHilbert →WOT[ℂ] TorusHilbert) :=
      (ofCLM '' (torusVonNeumannAlgebra θ : Set (TorusHilbert →L[ℂ] TorusHilbert))) ∩
        (ofCLM '' Set.Icc (0 : TorusHilbert →L[ℂ] TorusHilbert) x.1)
    have hK_compact : IsCompact K_WOT :=
      (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall
          (0 : TorusHilbert →L[ℂ] TorusHilbert) ‖x‖).of_isClosed_subset
        ((torusVonNeumannAlgebra θ).isClosed_image_ofCLM.inter
          ContinuousLinearMapWOT.isClosed_image_ofCLM_Icc)
        (by
          rintro _ ⟨_, ⟨T, hT_mem, rfl⟩⟩; refine ⟨T, ?_, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have hx_nn : (0 : TorusHilbert →L[ℂ] TorusHilbert) ≤ x.1 :=
            Subtype.coe_le_coe.mpr ((hpos _ hne.some_mem).trans (hlub.1 hne.some_mem))
          exact (CStarAlgebra.norm_le_iff_le_algebraMap T (norm_nonneg x) hT_mem.1).mpr
            (hT_mem.2.trans (by
              simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
                hx_nn.isSelfAdjoint.le_algebraMap_norm_self)))
    let tails : S → Set (TorusHilbert →WOT[ℂ] TorusHilbert) := fun s ↦
      closure (ofCLM '' {T : TorusHilbert →L[ℂ] TorusHilbert | ∃ a ∈ S, a.1 = T ∧ s.1 ≤ a})
    have ht_fin : ∀ F : Finset S, (K_WOT ∩ ⋂ s ∈ F, tails s).Nonempty := fun F ↦ by
      have hbound : ∃ t ∈ S, ∀ s ∈ F, s.1 ≤ t := by
        classical
        induction F using Finset.induction_on with
        | empty => exact ⟨hne.some, hne.some_mem, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert a F' _ ih =>
            obtain ⟨t, htS, hFt⟩ := ih; obtain ⟨u, huS, hau, htu⟩ := hdir a.1 a.2 t htS
            exact ⟨u, huS, fun s hs ↦ (Finset.mem_insert.mp hs).elim (fun h ↦ h ▸ hau)
              fun hsF ↦ (hFt s hsF).trans htu⟩
      obtain ⟨t, htS, hFt⟩ := hbound
      exact ⟨ofCLM t.1, ⟨⟨t.1, t.2, rfl⟩, ⟨t.1, ⟨Subtype.coe_le_coe.mpr (hpos t htS),
          Subtype.coe_le_coe.mpr (hlub.1 htS)⟩, rfl⟩⟩,
        Set.mem_iInter₂.mpr fun s hs ↦ subset_closure ⟨t.1, ⟨t, htS, rfl, hFt s hs⟩, rfl⟩⟩
    have hnonempty : (K_WOT ∩ ⋂ s : S, tails s).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
      obtain ⟨F, hF⟩ := (isCompact_iff_finite_subfamily_closed.mp hK_compact) tails
        (fun _ ↦ isClosed_closure) hempty
      exact (ht_fin F).ne_empty (Set.disjoint_iff_inter_eq_empty.mp hF)
    obtain ⟨w, ⟨⟨y₀, hy₀_M, hy₀_w⟩, ⟨y₁, hy₁_icc, hy₁_w⟩⟩, hw_all⟩ := hnonempty
    let y : torusVonNeumannAlgebra θ := ⟨y₀, hy₀_M⟩
    have hy₀_eq : y₀ = y₁ := ContinuousLinearMapWOT.ofCLM_injective (hy₀_w.trans hy₁_w.symm)
    have hsy : ∀ s ∈ S, s ≤ y := fun s hs ↦ by
      have hsub : ofCLM '' {T : TorusHilbert →L[ℂ] TorusHilbert | ∃ a ∈ S, a.1 = T ∧ s ≤ a} ⊆
          ofCLM '' Set.Ici s.1 := by
        rintro _ ⟨T, ⟨a, _, rfl, hsa⟩, rfl⟩; exact ⟨a.1, Subtype.coe_le_coe.mpr hsa, rfl⟩
      obtain ⟨T, hT_ici, hT_eq⟩ :=
        (ContinuousLinearMapWOT.isClosed_image_ofCLM_Ici.closure_subset_iff.mpr hsub)
          (hy₀_w ▸ Set.mem_iInter.mp hw_all ⟨s, hs⟩)
      have hTy : T = y₀ := ContinuousLinearMapWOT.ofCLM_injective hT_eq
      exact Subtype.coe_le_coe.mp (show s.1 ≤ y₀ from hTy ▸ hT_ici)
    have hy_le_x : y ≤ x := Subtype.coe_le_coe.mp (show y₀ ≤ x.1 from hy₀_eq ▸ hy₁_icc.2)
    have hyx : y = x := le_antisymm hy_le_x (hlub.2 hsy)
    have hx_cl : ofCLM x.1 ∈ closure (ofCLM '' (Subtype.val '' S)) := by
      rw [← show y.1 = x.1 from congrArg Subtype.val hyx, hy₀_w]
      refine closure_mono ?_ (Set.mem_iInter.mp hw_all ⟨hne.some, hne.some_mem⟩)
      rintro _ ⟨T, ⟨a, haS, rfl, _⟩, rfl⟩; exact ⟨a.1, ⟨a, haS, rfl⟩, rfl⟩
    let φ : (TorusHilbert →WOT[ℂ] TorusHilbert) → ℝ≥0∞ := fun T ↦
      ENNReal.ofReal
        (⟪torusDelta (0, 0), ContinuousLinearMapWOT.toCLM T (torusDelta (0, 0))⟫_ℂ).re
    have hφ_cont : Continuous φ :=
      ENNReal.continuous_ofReal.comp <| Complex.continuous_re.comp <|
        ContinuousLinearMapWOT.continuous_inner_apply continuous_id
          (torusDelta (0, 0)) (torusDelta (0, 0))
    have hφ_le := (isClosed_Iic.preimage hφ_cont).closure_subset_iff.mpr
      (by rintro _ ⟨_, ⟨s, hsS, rfl⟩, rfl⟩; exact le_iSup (fun t : S ↦ D t.1) ⟨s, hsS⟩) hx_cl
    exact not_le_of_gt hstrict hφ_le

private lemma corner_lower_bound_of_isMinimalProjection_t
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {p : M} (hp : StarProjection.IsMinimalProjection p)
    {x : M} (hx : 0 ≤ x) (hxp : x = p * x * p) (hcomm_px : Commute p x)
    {c : ℝ} (hc_le : ∀ {t : ℝ}, 0 ≤ t → x ≤ (t : ℂ) • p → c ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ((c - ε : ℝ) : ℂ) • p ≤ x := by
  have hp_proj := hp.isStarProjection
  let q : M := spectralProjGt x hx (c - ε)
  have hq : IsStarProjection q := isStarProjection_spectralProjGt x hx (c - ε)
  have hcomm_pq : Commute p q :=
    (Commute.one_right p).sub_right (commute_spectralProjLe_of_commute hx hcomm_px (c - ε))
  have hpq_proj : IsStarProjection (p * q) :=
    ⟨by calc (p * q) * (p * q) = p * (q * p) * q := by simp only [mul_assoc]
        _ = p * (p * q) * q := by rw [hcomm_pq.eq]
        _ = (p * p) * (q * q) := by simp only [mul_assoc]
        _ = p * q := by rw [hp_proj.isIdempotentElem.eq, hq.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, star_mul, hp_proj.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
          hcomm_pq.eq]⟩
  have hpq_le : StarProjection.ProjLe (p * q) p := by
    rw [StarProjection.projLe_iff, mul_assoc, hcomm_pq.symm.eq, ← mul_assoc,
      hp_proj.isIdempotentElem.eq]
  have hpq_eq_p : p * q = p := by
    rcases hp.eq_zero_or_eq_of_projLe hpq_proj hpq_le with h0 | h1
    · exfalso
      have hple : p * spectralProjLe x hx (c - ε) = p := by
        have h1 : p * (1 - spectralProjLe x hx (c - ε)) = 0 := h0
        rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
      have hpl_comm := commute_spectralProjLe_of_commute hx hcomm_px (c - ε)
      have hx_le : x ≤ ((c - ε : ℝ) : ℂ) • p := by
        have h1 := hp_proj.isSelfAdjoint.conjugate_le_conjugate
          (spectralProjLe_mul_le x hx (c - ε))
        have hlhs : p * (spectralProjLe x hx (c - ε) * x * spectralProjLe x hx (c - ε)) * p =
            x := by
          calc _ = (p * spectralProjLe x hx (c - ε)) * x *
                    (spectralProjLe x hx (c - ε) * p) := by simp only [mul_assoc]
            _ = p * x * p := by rw [hpl_comm.symm.eq, hple]
            _ = x := hxp.symm
        have hrhs : p * (((c - ε : ℝ) : ℂ) • spectralProjLe x hx (c - ε)) * p =
            ((c - ε : ℝ) : ℂ) • p := by
          rw [mul_smul_comm, smul_mul_assoc, hple, hp_proj.isIdempotentElem.eq]
        have h1' : p * (spectralProjLe x hx (c - ε) * x * spectralProjLe x hx (c - ε)) * p ≤
            p * (((c - ε : ℝ) : ℂ) • spectralProjLe x hx (c - ε)) * p := by
          simpa [Complex.real_smul] using h1
        rwa [hlhs, hrhs] at h1'
      have hcm_lt : c - ε < 0 := by
        by_contra hnn
        have hle_c : c ≤ c - ε := hc_le (not_lt.mp hnn) hx_le
        linarith
      have hsm0 : ((c - ε : ℝ) : ℂ) • p = 0 := le_antisymm (by
        have hneg : ((c - ε : ℝ) : ℂ) • p = -((ε - c : ℝ) • p) := by
          have hcoe : ((c - ε : ℝ) : ℂ) = -(((ε - c : ℝ) : ℂ)) := by push_cast; ring
          rw [hcoe, neg_smul]
          exact congrArg Neg.neg (Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl))
        rw [hneg, neg_nonpos]
        exact smul_nonneg (by linarith) hp_proj.nonneg) (hx.trans hx_le)
      exact hp.ne_zero (smul_right_injective M (Complex.ofReal_ne_zero.mpr hcm_lt.ne)
        (hsm0.trans (smul_zero _).symm))
    · exact h1
  have h1 := hp_proj.isSelfAdjoint.conjugate_le_conjugate (le_spectralProjGt_mul x hx (c - ε))
  have hrhs : p * (q * x * q) * p = x := by
    calc _ = (p * q) * x * (q * p) := by simp only [mul_assoc]
      _ = p * x * p := by rw [hcomm_pq.symm.eq, hpq_eq_p]
      _ = x := hxp.symm
  have hlhs : p * (((c - ε : ℝ) : ℂ) • q) * p = ((c - ε : ℝ) : ℂ) • p := by
    rw [mul_smul_comm, hpq_eq_p, smul_mul_assoc, hp_proj.isIdempotentElem.eq]
  have h1' : p * (((c - ε : ℝ) : ℂ) • q) * p ≤ p * (q * x * q) * p := by
    simpa [Complex.real_smul] using h1
  rwa [hlhs, hrhs] at h1'

private lemma eq_real_smul_of_isMinimalProjection_nonneg_t
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {p : M} (hp : StarProjection.IsMinimalProjection p)
    {x : M} (hx : 0 ≤ x) (hxp : x = p * x * p) : ∃ c : ℝ, x = (c : ℂ) • p := by
  have hp_proj := hp.isStarProjection
  have hp_star_coe : star p.1 = p.1 := congrArg Subtype.val hp_proj.isSelfAdjoint.star_eq
  have hpx : p * x = x := by rw [hxp, ← mul_assoc, ← mul_assoc, hp_proj.isIdempotentElem.eq]
  have hxp' : x * p = x := by rw [hxp, mul_assoc, hp_proj.isIdempotentElem.eq]
  have hcomm_px : Commute p x := hpx.trans hxp'.symm
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x ≤ (t : ℂ) • p}
  have hS_ne : S.Nonempty := ⟨‖x‖, norm_nonneg x, by
    have hx_le : x ≤ ((‖x‖ : ℝ) : ℂ) • (1 : M) := by
      simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
        hx.isSelfAdjoint.le_algebraMap_norm_self
    simpa [← hxp, hp_proj.isIdempotentElem.eq] using
      hp_proj.isSelfAdjoint.conjugate_le_conjugate hx_le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  let c : ℝ := sInf S
  refine ⟨c, Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  have hdiff_sa : IsSelfAdjoint ((x - (c : ℂ) • p : M) : H →L[ℂ] H) :=
    (Subtype.coe_le_coe.mpr hx).isSelfAdjoint.sub (by
      rw [IsSelfAdjoint, SetLike.val_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
        hp_star_coe])
  have hinner0 : ∀ v : H, ⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ = 0 := fun v ↦ by
    have hre_abs : ∀ ε > 0, |(⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re| ≤ ε * ‖p.1 v‖ ^ 2 := by
      intro ε hε
      obtain ⟨t, htS, htc⟩ := Real.lt_sInf_add_pos hS_ne hε
      have hup : x ≤ ((c + ε : ℝ) : ℂ) • p := by
        have hsub : ((c + ε : ℝ) : ℂ) • p - (t : ℂ) • p = ((c + ε - t : ℝ) : ℂ) • p := by
          rw [← sub_smul]; congr 1; push_cast; ring
        exact htS.2.trans (sub_nonneg.mp (hsub ▸ by
          rw [show ((c + ε - t : ℝ) : ℂ) • p = (c + ε - t : ℝ) • p from
            Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)]
          exact smul_nonneg (by linarith) hp_proj.nonneg))
      have hlo : ((c - ε : ℝ) : ℂ) • p ≤ x :=
        corner_lower_bound_of_isMinimalProjection_t hp hx hxp hcomm_px
          (fun ht hxt ↦ csInf_le hS_bdd ⟨ht, hxt⟩) hε
      have hp_inner : (⟪p.1 v, v⟫_ℂ).re = ‖p.1 v‖ ^ 2 := by
        have h1 : ⟪p.1 v, v⟫_ℂ = ⟪p.1 v, p.1 v⟫_ℂ := by
          conv_lhs => rw [← congrArg (fun a : M ↦ a.1 v) hp_proj.isIdempotentElem.eq]
          change ⟪(p.1 * p.1) v, v⟫_ℂ = _
          rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, hp_star_coe]
        rw [h1]; simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (p.1 v)
      have hpos1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr (sub_nonneg.mpr hup))).2 v
      have hpos2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr (sub_nonneg.mpr hlo))).2 v
      have hsmul_re : ∀ r : ℝ, (⟪((r : ℂ) • p : M).1 v, v⟫_ℂ).re = r * ‖p.1 v‖ ^ 2 := fun r ↦ by
        simp only [SetLike.val_smul, smul_apply, inner_smul_left, Complex.conj_ofReal,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hp_inner]
      simp only [ContinuousLinearMap.reApplyInnerSelf, AddSubgroupClass.coe_sub, sub_apply,
        inner_sub_left, RCLike.re_to_complex, Complex.sub_re, hsmul_re] at hpos1 hpos2
      have hdiff_re : (⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re =
          (⟪x.1 v, v⟫_ℂ).re - c * ‖p.1 v‖ ^ 2 := by
        simp only [AddSubgroupClass.coe_sub, sub_apply, inner_sub_left, Complex.sub_re, hsmul_re]
      rw [hdiff_re, abs_le]; constructor <;> nlinarith
    have hre0 : (⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re = 0 := by
      by_contra hne
      have hpos : 0 < |(⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re| := abs_pos.mpr hne
      by_cases hpv : ‖p.1 v‖ = 0
      · have h := hre_abs 1 zero_lt_one; rw [hpv, zero_pow two_ne_zero, mul_zero] at h; linarith
      · have hvn : 0 < ‖p.1 v‖ ^ 2 := sq_pos_of_ne_zero hpv
        have h := hre_abs (|(⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re| / (2 * ‖p.1 v‖ ^ 2))
          (div_pos hpos (by positivity))
        rw [show |(⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re| / (2 * ‖p.1 v‖ ^ 2) * ‖p.1 v‖ ^ 2 =
          |(⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re| / 2 by field_simp [hvn.ne']] at h
        linarith
    have him0 : (⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).im = 0 := by
      have hsym : ⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ =
          starRingEnd ℂ ⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ := by
        rw [inner_conj_symm]
        exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hdiff_sa v v
      have him := congrArg Complex.im hsym; rw [Complex.conj_im] at him; linarith
    exact Complex.ext hre0 him0
  have hzero : (((x - (c : ℂ) • p : M) : H →L[ℂ] H) : H →ₗ[ℂ] H) = 0 :=
    (inner_map_self_eq_zero _).mp hinner0
  have hzero_ξ : ((x - (c : ℂ) • p : M) : H →L[ℂ] H) ξ = 0 := LinearMap.congr_fun hzero ξ
  simpa [sub_eq_zero] using hzero_ξ

private lemma eq_scalar_of_isMinimalProjection_corner_t
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {p : M} (hp : StarProjection.IsMinimalProjection p)
    (z : M) : ∃ c : ℂ, p * z * p = c • p := by
  have hp_proj := hp.isStarProjection
  let w := p * z * p
  let b₁ : M := (2⁻¹ : ℂ) • (w + star w)
  let b₂ : M := (-(2⁻¹ : ℂ) * Complex.I) • (w - star w)
  have hb₁ : IsSelfAdjoint b₁ := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; simp [b₁]
  have hb₂ : IsSelfAdjoint b₂ := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star,
      show star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I by simp,
      ← neg_sub w (star w), smul_neg, ← neg_smul]
    congr 1; ring
  have hw_p : p * w * p = w := by
    calc p * (p * z * p) * p = (p * p) * z * (p * p) := by simp only [mul_assoc]
      _ = w := by rw [hp_proj.isIdempotentElem.eq]
  have hstar_wp : p * star w * p = star w := by
    have h := congrArg star hw_p
    simpa [star_mul, hp_proj.isSelfAdjoint.star_eq, mul_assoc] using h
  have hsa_smul : ∀ {y : M} (hy : IsSelfAdjoint y) (hyp : y = p * y * p),
      ∃ r : ℝ, y = (r : ℂ) • p := fun {y} hy hyp ↦ by
    have hy_pos : 0 ≤ y + ((‖y‖ : ℝ) : ℂ) • p := by
      have h1 : -(((‖y‖ : ℝ) : ℂ) • (1 : M)) ≤ y := by
        have h := hy.neg.le_algebraMap_norm_self
        rw [norm_neg, Algebra.algebraMap_eq_smul_one] at h
        have h' : -y ≤ ((‖y‖ : ℝ) : ℂ) • (1 : M) := by simpa [Complex.real_smul] using h
        rw [← sub_nonneg, sub_neg_eq_add]
        have h2 := sub_nonneg.mpr h'
        rwa [sub_neg_eq_add, add_comm] at h2
      have hconj := hp_proj.isSelfAdjoint.conjugate_le_conjugate h1
      have hneg : p * (-(((‖y‖ : ℝ) : ℂ) • (1 : M))) * p = -(((‖y‖ : ℝ) : ℂ) • p) := by
        rw [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one, hp_proj.isIdempotentElem.eq]
      rw [hneg, ← hyp] at hconj
      have h2 := sub_nonneg.mpr hconj
      rwa [sub_neg_eq_add] at h2
    obtain ⟨c, hc⟩ := eq_real_smul_of_isMinimalProjection_nonneg_t hp hy_pos (by
      rw [mul_add, add_mul, ← hyp, mul_smul_comm, smul_mul_assoc,
        hp_proj.isIdempotentElem.eq, hp_proj.isIdempotentElem.eq])
    refine ⟨c - ‖y‖, ?_⟩
    have hy_eq : y = (c : ℂ) • p - ((‖y‖ : ℝ) : ℂ) • p := eq_sub_of_add_eq hc
    conv_lhs => rw [hy_eq]
    rw [← sub_smul, ← Complex.ofReal_sub]
  obtain ⟨r₁, hr₁⟩ := hsa_smul hb₁ (by
    dsimp [b₁]; rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hw_p, hstar_wp])
  obtain ⟨r₂, hr₂⟩ := hsa_smul hb₂ (by
    dsimp [b₂]; rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hw_p, hstar_wp])
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
  have hw_eq : w = b₁ + Complex.I • b₂ := by
    simp only [b₁, b₂, smul_smul, smul_add, smul_sub]
    rw [show Complex.I * (-2⁻¹ * Complex.I) = 2⁻¹ by
      calc _ = -2⁻¹ * (Complex.I * Complex.I) := by ring
        _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring]
    have hhalf : (2⁻¹ : ℂ) • w + (2⁻¹ : ℂ) • w = w := by rw [← add_smul]; norm_num
    calc w = ((2⁻¹ : ℂ) • w + (2⁻¹ : ℂ) • w) + ((2⁻¹ : ℂ) • star w - (2⁻¹ : ℂ) • star w) := by
          rw [hhalf, sub_self, add_zero]
      _ = _ := by abel
  rw [show p * z * p = w from rfl, hw_eq, hr₁, hr₂, smul_smul, add_smul]

private lemma not_finiteDimensional_torusVonNeumannAlgebra (θ : ℝ) :
    ¬ FiniteDimensional ℂ (torusVonNeumannAlgebra θ) := by
  intro hfin
  let ev : torusVonNeumannAlgebra θ →ₗ[ℂ] TorusHilbert :=
    { toFun := fun x ↦ x.1 (torusDelta (0, 0)), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : ev ∘ (fun n : ℤ ↦ torusLeftElem θ (n, 0)) =
      fun n : ℤ ↦ lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (n, 0) 1 := by
    funext n
    change torusLeftCLM θ (n, 0) (torusDelta (0, 0)) = _
    rw [torusLeftCLM_torusDelta_zero, torusRightCLM_torusDelta_zero]
    simp [torusDelta]
  have hinj : Function.Injective (fun n : ℤ ↦ (n, (0 : ℤ))) := fun a b h ↦ (Prod.mk.inj h).1
  have hli : LinearIndependent ℂ (fun n : ℤ ↦ torusLeftElem θ (n, 0)) :=
    LinearIndependent.of_comp ev (hcomp ▸
      (lp.linearIndependent_single_one (ι := ℤ × ℤ) (𝕜 := ℂ) (p := 2)).comp _ hinj)
  have : Finite ℤ := Cardinal.lt_aleph0_iff_finite.mp hli.lt_aleph0_of_finiteDimensional
  exact Int.infinite.not_finite this

/-- Whenever $\theta / (2\pi)$ is irrational, `torusVonNeumannAlgebra θ` with dimension function
$x \mapsto \mathrm{Re}\,\tau_\theta(x)$ is a concrete Type $\mathrm{II}_1$ factor. -/
theorem isTypeII1Factor_torusVonNeumannAlgebra {θ : ℝ} (hθ : Irrational (θ / (2 * Real.pi))) :
    StarProjection.IsTypeII1Factor (torusVonNeumannAlgebra θ)
      (fun x ↦ ENNReal.ofReal (torusVonNeumannTrace θ x).re) := by
  have : Nontrivial TorusHilbert :=
    ⟨⟨torusDelta (0, 0), 0, fun h ↦ one_ne_zero (α := ℂ) (by
      have h1 := congrArg (fun f : TorusHilbert ↦ f (0, 0)) h
      rw [torusDelta_apply, lp.coeFn_zero, Pi.zero_apply] at h1
      simp at h1)⟩⟩
  let D : torusVonNeumannAlgebra θ → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (torusVonNeumannTrace θ x).re
  have hfac : (torusVonNeumannAlgebra θ).IsFactor := isFactor_torusVonNeumannAlgebra hθ
  have hnfs : IsNormalFaithfulSemifiniteTrace (torusVonNeumannAlgebra θ) D :=
    isNormalFaithfulSemifiniteTrace_torusVonNeumannTrace θ
  have hsemi : IsSemifiniteFactor (torusVonNeumannAlgebra θ) D := ⟨hfac, hnfs⟩
  have hnotI : ¬ IsTypeIFactor (torusVonNeumannAlgebra θ) := by
    rintro ⟨_, p₀, hp₀⟩
    obtain ⟨n, _, f, hf_min, _, hf_sum⟩ :=
      exists_nat_mul_of_isTypeIFactor hsemi hp₀ ⟨mul_one 1, star_one _⟩
        (by simp [D, (isTracialState_torusVonNeumannTrace θ).map_one] : D 1 < ⊤)
    have heqv : ∀ i j : Fin n, StarProjection.MurrayVonNeumannEquiv (f i) (f j) := fun i j ↦
      (murrayVonNeumannEquiv_iff_trace_eq_of_lt_top hsemi (hf_min i).isStarProjection
        (hf_min j).isStarProjection (trace_lt_top_of_isMinimalProjection hnfs (hf_min i)).2).mpr
        (trace_eq_of_isMinimalProjection hsemi (hf_min i) (hf_min j))
    let w : Fin n → Fin n → torusVonNeumannAlgebra θ := fun i j ↦ (heqv i j).normalizedWitness
    have hw_span : Submodule.span ℂ (Set.range (fun p : Fin n × Fin n ↦ w p.1 p.2)) = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hx_sum : x = ∑ i : Fin n, ∑ j : Fin n, f i * x * f j := by
        calc x = (∑ i, f i) * x * (∑ j, f j) := by rw [hf_sum, one_mul, mul_one]
          _ = ∑ j, ∑ i, f i * x * f j := by simp only [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ i, ∑ j, f i * x * f j := Finset.sum_comm
      rw [hx_sum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      have hwj : w j i * star (w j i) = f i :=
        (heqv j i).normalizedWitness_mul_star_self (hf_min j).isStarProjection
          (hf_min i).isStarProjection
      have hwR : w j i * f j = w j i :=
        (heqv j i).normalizedWitness_mul_right (hf_min j).isStarProjection
      have hstar_fj : f j * star (w j i) = star (w j i) := by
        have h := congrArg star hwR
        simpa [star_mul, (hf_min j).isStarProjection.isSelfAdjoint.star_eq] using h
      have hcorner : f i * x * f j = w j i * (f j * (star (w j i) * x) * f j) := by
        calc f i * x * f j = (w j i * star (w j i)) * x * f j := by rw [hwj]
          _ = w j i * (star (w j i) * x * f j) := by simp only [mul_assoc]
          _ = w j i * ((f j * star (w j i)) * x * f j) := by rw [hstar_fj]
          _ = w j i * (f j * (star (w j i) * x) * f j) := by simp only [mul_assoc]
      obtain ⟨c, hc⟩ := eq_scalar_of_isMinimalProjection_corner_t (hf_min j) (star (w j i) * x)
      rw [hcorner, hc, mul_smul_comm, hwR]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(j, i), rfl⟩)
    have : FiniteDimensional ℂ (torusVonNeumannAlgebra θ) :=
      Module.Finite.of_fg_top (hw_span ▸ Submodule.fg_span (Set.finite_range _))
    exact not_finiteDimensional_torusVonNeumannAlgebra θ this
  refine ⟨isProjectionCentral_of_isFactor hfac,
    ((isTypeIIFactor_iff_not_isTypeIFactor hsemi).mpr hnotI).2.2.2,
    hnfs.isDimensionFunction (isProjectionCentral_of_isFactor hfac), ?_⟩
  ext r; simp only [StarProjection.mem_dimensionRange_iff, StarProjection.mem_typeII1Range_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp_nn : (0 : torusVonNeumannAlgebra θ) ≤ p := by
      rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero,
        show (p : _ →L[ℂ] _) = star p.1 * p.1 from
          (congrArg Subtype.val (by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] :
            star p * p = p)).symm]
      exact star_mul_self_nonneg p.1
    have h1p_nn : (0 : torusVonNeumannAlgebra θ) ≤ 1 - p := by
      rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero,
        show ((1 - p : torusVonNeumannAlgebra θ) : _ →L[ℂ] _) =
            star (1 - p).1 * (1 - p).1 by
          exact (congrArg Subtype.val
            (by rw [hp.one_sub.isSelfAdjoint.star_eq, hp.one_sub.isIdempotentElem.eq] :
              star (1 - p) * (1 - p) = 1 - p)).symm]
      exact star_mul_self_nonneg (1 - p).1
    calc D p ≤ D 1 := hnfs.mono hp_nn (sub_nonneg.mp h1p_nn)
      _ = 1 := by simp [D, (isTracialState_torusVonNeumannTrace θ).map_one]
  · intro hr
    by_cases hr1 : r = 1
    · subst hr1
      exact ⟨1, ⟨mul_one 1, star_one _⟩, by simp [(isTracialState_torusVonNeumannTrace θ).map_one]⟩
    · obtain ⟨q, hq, _, hDq⟩ := exists_projLe_of_le_of_isTypeIIFactor hsemi hnotI
        ⟨mul_one 1, star_one _⟩ (by
          simpa [D, (isTracialState_torusVonNeumannTrace θ).map_one] using hr)
        (lt_of_le_of_lt hr ENNReal.one_lt_top)
      exact ⟨q, hq, hDq⟩

end NoncommutativeTorusVNA

end VonNeumannAlgebra
