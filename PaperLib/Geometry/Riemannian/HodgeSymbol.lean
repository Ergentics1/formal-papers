/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
public import TauCeti.Analysis.Pseudodifferential.DifferentialSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency
public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm

import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Linear
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Principal Symbol and Fiber Algebra for the Hodge Laplacian

This module develops order-1 and order-2 differential classical symbols (including quantization and
commutators with scalar multipliers), the pointwise algebraic principal symbol identity for the
Hodge Laplacian on an oriented finite-dimensional real inner product space, and coordinate-fiber
complexification with an invertibility criterion for positive-definite operators.
-/

public section

noncomputable section

open MeasureTheory Filter Set Metric Module exteriorPower
open scoped ContDiff Topology Manifold RealInnerProductSpace SchwartzMap LineDeriv

namespace TauCeti

/-! ### Section 1: Differential classical symbols of order 1 and 2 -/

section DiffSymbols

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private theorem hasCompactSpatialSupport_finset_sum {ι : Type*} {m : ℝ} (s : Finset ι)
    {a : ι → Symbol n V W m} (ha : ∀ i ∈ s, (a i).HasCompactSpatialSupport) :
    (∑ i ∈ s, a i).HasCompactSpatialSupport := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Symbol.hasCompactSpatialSupport_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

private theorem contDiffOn_ofInner_term (v : CoordinateSpace n) :
    ContDiffOn ℝ ∞
      (fun p : CoordinateSpace n × CoordinateSpace n ↦
        ((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)
      {p | p.2 ≠ 0} := by
  have h1 : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ ((⟪p.2, v⟫ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_const)
  exact (h1.fun_smul (contDiff_const (c := ContinuousLinearMap.id ℂ V))).contDiffOn

private theorem contDiff_ofInner_rem (v : CoordinateSpace n) :
    ContDiff ℝ ∞
      (fun p : CoordinateSpace n × CoordinateSpace n ↦
        (1 - (default : FrequencyCutoff (CoordinateSpace n)) p.2) •
          (((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)) := by
  have h0 : ContDiff ℝ ∞
      (fun p : CoordinateSpace n × CoordinateSpace n ↦
        1 - (default : FrequencyCutoff (CoordinateSpace n)) p.2) :=
    (contDiff_const.sub (FrequencyCutoff.contDiff default)).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ ((⟪p.2, v⟫ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_const)
  exact h0.fun_smul (h1.fun_smul (contDiff_const (c := ContinuousLinearMap.id ℂ V)))

/-- The linear frequency symbol `(x, ξ) ↦ ⟪ξ, v⟫ • id_V` as an order-`1` classical symbol. -/
def ClassicalSymbol.ofInner (v : CoordinateSpace n) : ClassicalSymbol n V V 1 where
  toSymbol := Symbol.ofInner v
  term
    | 0 => (HomogeneousSymbol.mk' (m := 1)
        (fun p ↦ ((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)
        (contDiffOn_ofInner_term v)
        (fun _ _ _ t ht ↦ by
          simp only [real_inner_smul_left, Real.rpow_one, Complex.ofReal_mul, mul_smul]
          rfl)).castDegree (by simp)
    | _ + 1 => 0
  exists_remainder' := ⟨default, fun
    | 0 => ⟨Symbol.inclusion (by simp) (Symbol.ofInner v), fun _ ↦ by simp⟩
    | N + 1 => ⟨Symbol.ofBoundedFrequencySupport
        (fun p ↦ (1 - (default : FrequencyCutoff (CoordinateSpace n)) p.2) •
          (((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V))
        (contDiff_ofInner_rem v)
        2
        (fun x ξ hξ ↦ by
          rw [FrequencyCutoff.apply_eq_one_of_two_le_norm default hξ, sub_self, zero_smul]),
        fun ⟨x, ξ⟩ ↦ by
          rw [Symbol.coefficient_ofBoundedFrequencySupport, Finset.sum_range_succ']
          simp only [HomogeneousSymbol.coefficient_zero, Pi.zero_apply, smul_zero,
            Finset.sum_const_zero, zero_add, HomogeneousSymbol.coefficient_castDegree,
            Symbol.coefficient_ofInner]
          rcases eq_or_ne ξ 0 with rfl | hξ
          · simp
          · rw [HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ, sub_smul, one_smul]⟩⟩

@[simp]
theorem ClassicalSymbol.toSymbol_ofInner (v : CoordinateSpace n) :
    (ClassicalSymbol.ofInner (V := V) v).toSymbol = Symbol.ofInner v := (rfl)

@[simp]
theorem ClassicalSymbol.coefficient_principal_ofInner_of_ne_zero (v : CoordinateSpace n)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ClassicalSymbol.ofInner (V := V) v).principal.coefficient (x, ξ) =
      ((⟪ξ, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V := by
  rw [ClassicalSymbol.coefficient_principal, ClassicalSymbol.ofInner,
    HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ]

/-- The order-`1` classical symbol of the coordinate derivative `∂_{e_j}`, namely
`(x, ξ) ↦ (i ⟪ξ, e_j⟫) • id_V`. -/
def coordDerivSymbol (j : Fin n) : ClassicalSymbol n V V 1 :=
  Complex.I • ClassicalSymbol.ofInner (EuclideanSpace.single j (1 : ℝ))

@[simp]
theorem coefficient_coordDerivSymbol (j : Fin n) (p : CoordinateSpace n × CoordinateSpace n) :
    (coordDerivSymbol (V := V) j).toSymbol.coefficient p =
      (Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ)) •
        ContinuousLinearMap.id ℂ V := by
  rw [coordDerivSymbol, ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul, Pi.smul_apply,
    ClassicalSymbol.toSymbol_ofInner, Symbol.coefficient_ofInner, smul_smul]

@[simp]
theorem coefficient_principal_coordDerivSymbol_of_ne_zero (j : Fin n)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (coordDerivSymbol (V := V) j).principal.coefficient (x, ξ) =
      (Complex.I * (⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ)) •
        ContinuousLinearMap.id ℂ V := by
  rw [coordDerivSymbol, ClassicalSymbol.principal_smul, HomogeneousSymbol.coefficient_smul,
    Pi.smul_apply, ClassicalSymbol.coefficient_principal_ofInner_of_ne_zero _ x hξ, smul_smul]

/-- Order-`1` differential classical symbol `∑ i, B i x ∘ (i ξ_i) + C x`. -/
def diffOp1Symbol (B : Fin n → CoordinateSpace n → V →L[ℂ] W)
    (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (C : CoordinateSpace n → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C) :
    ClassicalSymbol n V W 1 :=
  (∑ i : Fin n, ClassicalSymbol.inclusion 0 (by norm_num)
      ((ClassicalSymbol.ofSpatial (B i) (hB i)).comp (coordDerivSymbol i))) +
    ClassicalSymbol.inclusion 1 (by norm_num) (ClassicalSymbol.ofSpatial C hC)

theorem coefficient_diffOp1Symbol (B : Fin n → CoordinateSpace n → V →L[ℂ] W)
    (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (C : CoordinateSpace n → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (diffOp1Symbol B hB C hC).toSymbol.coefficient p =
      (∑ i : Fin n, (Complex.I * (⟪p.2, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ)) • B i p.1) +
        C p.1 := by
  simp [diffOp1Symbol, ContinuousLinearMap.comp_id]

theorem hasCompactSpatialSupport_diffOp1Symbol
    (B : Fin n → CoordinateSpace n → V →L[ℂ] W) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (C : CoordinateSpace n → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C)
    (hBs : ∀ i, HasCompactSupport (B i)) (hCs : HasCompactSupport C) :
    (diffOp1Symbol B hB C hC).toSymbol.HasCompactSpatialSupport := by
  rw [diffOp1Symbol, ClassicalSymbol.toSymbol_add, ClassicalSymbol.toSymbol_sum]
  refine (hasCompactSpatialSupport_finset_sum Finset.univ fun i _ ↦ ?_).add ?_
  · rw [ClassicalSymbol.toSymbol_inclusion, ClassicalSymbol.toSymbol_comp,
      ClassicalSymbol.toSymbol_ofSpatial]
    exact (((Symbol.hasCompactSpatialSupport_ofSpatial_iff (hB i)).2 (hBs i)).comp_right _
      ).inclusion _
  · rw [ClassicalSymbol.toSymbol_inclusion, ClassicalSymbol.toSymbol_ofSpatial]
    exact ((Symbol.hasCompactSpatialSupport_ofSpatial_iff hC).2 hCs).inclusion _

/-- Order-`2` differential classical symbol
`∑ i j, A i j x ∘ (i ξ_i)(i ξ_j) + ∑ i, B i x ∘ (i ξ_i) + C x`. -/
def diffOp2Symbol (A : Fin n → Fin n → CoordinateSpace n → V →L[ℂ] W)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (B : Fin n → CoordinateSpace n → V →L[ℂ] W) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (C : CoordinateSpace n → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C) :
    ClassicalSymbol n V W 2 :=
  (∑ i : Fin n, ∑ j : Fin n, ClassicalSymbol.inclusion 0 (by norm_num)
      ((ClassicalSymbol.ofSpatial (A i j) (hA i j)).comp
        ((coordDerivSymbol i).comp (coordDerivSymbol j)))) +
    ClassicalSymbol.inclusion 1 (by norm_num) (diffOp1Symbol B hB C hC)

theorem coefficient_diffOp2Symbol (A : Fin n → Fin n → CoordinateSpace n → V →L[ℂ] W)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (B : Fin n → CoordinateSpace n → V →L[ℂ] W) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (C : CoordinateSpace n → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (diffOp2Symbol A hA B hB C hC).toSymbol.coefficient p =
      (∑ i : Fin n, ∑ j : Fin n,
          ((Complex.I * (⟪p.2, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ)) *
            (Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫ : ℂ))) • A i j p.1) +
        (∑ i : Fin n, (Complex.I * (⟪p.2, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ)) • B i p.1) +
        C p.1 := by
  simp only [diffOp2Symbol, ClassicalSymbol.toSymbol_add, Symbol.coefficient_add, Pi.add_apply,
    ClassicalSymbol.toSymbol_sum, Symbol.coefficient_sum, Finset.sum_apply,
    ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
    ClassicalSymbol.toSymbol_comp, Symbol.coefficient_comp,
    ClassicalSymbol.toSymbol_ofSpatial, Symbol.coefficient_ofSpatial,
    coefficient_coordDerivSymbol, coefficient_diffOp1Symbol,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul, add_assoc]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_comm])

theorem coefficient_principal_diffOp2Symbol_of_ne_zero
    (A : Fin n → Fin n → CoordinateSpace n → V →L[ℂ] W) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (B : Fin n → CoordinateSpace n → V →L[ℂ] W) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (C : CoordinateSpace n → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (diffOp2Symbol A hA B hB C hC).principal.coefficient (x, ξ) =
      ∑ i : Fin n, ∑ j : Fin n,
        (-(((⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ *
          ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ : ℝ) : ℂ))) • A i j x := by
  have h1 : (ClassicalSymbol.inclusion 1 (by norm_num : (1 : ℝ) = 2 - (1 : ℕ))
      (diffOp1Symbol B hB C hC)).principal = 0 :=
    ClassicalSymbol.principal_inclusion_succ (diffOp1Symbol B hB C hC) 0 (by norm_num)
  rw [diffOp2Symbol, ClassicalSymbol.principal_add, HomogeneousSymbol.coefficient_add, Pi.add_apply,
    h1, HomogeneousSymbol.coefficient_zero, Pi.zero_apply, add_zero,
    ClassicalSymbol.coefficient_principal, ClassicalSymbol.term_sum,
    HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ClassicalSymbol.term_sum, HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ClassicalSymbol.term_inclusion_zero, HomogeneousSymbol.coefficient_castDegree,
    ← ClassicalSymbol.coefficient_principal, ClassicalSymbol.principal_comp,
    HomogeneousSymbol.coefficient_comp,
    ClassicalSymbol.coefficient_principal_ofSpatial_of_ne_zero _ _ x hξ,
    ClassicalSymbol.principal_comp, HomogeneousSymbol.coefficient_comp,
    coefficient_principal_coordDerivSymbol_of_ne_zero _ x hξ,
    coefficient_principal_coordDerivSymbol_of_ne_zero _ x hξ]
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul]
  congr 1
  push_cast
  calc
    Complex.I * ↑⟪ξ, EuclideanSpace.single j 1⟫ * (Complex.I * ↑⟪ξ, EuclideanSpace.single i 1⟫)
      = Complex.I ^ 2 * (↑⟪ξ, EuclideanSpace.single i 1⟫ * ↑⟪ξ, EuclideanSpace.single j 1⟫) := by
          ring
    _ = -(↑⟪ξ, EuclideanSpace.single i 1⟫ * ↑⟪ξ, EuclideanSpace.single j 1⟫) := by
          rw [Complex.I_sq]; ring

theorem hasCompactSpatialSupport_diffOp2Symbol
    (A : Fin n → Fin n → CoordinateSpace n → V →L[ℂ] W) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (B : Fin n → CoordinateSpace n → V →L[ℂ] W) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (C : CoordinateSpace n → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C)
    (hAs : ∀ i j, HasCompactSupport (A i j))
    (hBs : ∀ i, HasCompactSupport (B i)) (hCs : HasCompactSupport C) :
    (diffOp2Symbol A hA B hB C hC).toSymbol.HasCompactSpatialSupport := by
  rw [diffOp2Symbol, ClassicalSymbol.toSymbol_add, ClassicalSymbol.toSymbol_sum]
  refine (hasCompactSpatialSupport_finset_sum Finset.univ fun i _ ↦ ?_).add ?_
  · rw [ClassicalSymbol.toSymbol_sum]
    refine hasCompactSpatialSupport_finset_sum Finset.univ fun j _ ↦ ?_
    rw [ClassicalSymbol.toSymbol_inclusion, ClassicalSymbol.toSymbol_comp,
      ClassicalSymbol.toSymbol_ofSpatial]
    exact (((Symbol.hasCompactSpatialSupport_ofSpatial_iff (hA i j)).2 (hAs i j)).comp_right _
      ).inclusion _
  · rw [ClassicalSymbol.toSymbol_inclusion]
    exact (hasCompactSpatialSupport_diffOp1Symbol B hB C hC hBs hCs).inclusion _

section QuantizeDiff

variable [CompleteSpace V] [CompleteSpace W]

theorem quantizeSchwartzValue_diffOp1Symbol
    (B : Fin n → CoordinateSpace n → V →L[ℂ] W) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (C : CoordinateSpace n → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (diffOp1Symbol B hB C hC).toSymbol.coefficient u x =
      (∑ i : Fin n, B i x (fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)))) + C x (u x) := by
  let ι := Option (Fin n)
  let k : ι → ℕ := fun o ↦ match o with | none => 0 | some _ => 1
  let v : ∀ o : ι, Fin (k o) → CoordinateSpace n := fun o ↦
    match o with
    | none => Fin.elim0
    | some i => ![EuclideanSpace.single i (1 : ℝ)]
  let coeff : ι → CoordinateSpace n → V →L[ℂ] W := fun o ↦
    match o with
    | none => C
    | some i => B i
  have hsym : (diffOp1Symbol B hB C hC).toSymbol.coefficient =
      differentialSymbol (Finset.univ : Finset ι) v coeff := by
    funext p
    rw [coefficient_diffOp1Symbol, differentialSymbol_def, Fintype.sum_option, add_comm]
    simp [v, coeff, k]
  rw [hsym, quantizeSchwartzValue_differentialSymbol_eq_sum_iteratedFDeriv,
    Fintype.sum_option, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [v, coeff, k, iteratedFDeriv_one_apply]

theorem quantizeSchwartzValue_diffOp2Symbol
    (A : Fin n → Fin n → CoordinateSpace n → V →L[ℂ] W) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (B : Fin n → CoordinateSpace n → V →L[ℂ] W) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (C : CoordinateSpace n → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (diffOp2Symbol A hA B hB C hC).toSymbol.coefficient u x =
      (∑ i : Fin n, ∑ j : Fin n,
          A i j x (iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])) +
        (∑ i : Fin n, B i x (fderiv ℝ u x (EuclideanSpace.single i 1))) + C x (u x) := by
  let ι := (Fin n × Fin n) ⊕ Option (Fin n)
  let k : ι → ℕ := fun o ↦
    match o with
    | Sum.inl _ => 2
    | Sum.inr none => 0
    | Sum.inr (some _) => 1
  let v : ∀ o : ι, Fin (k o) → CoordinateSpace n := fun o ↦
    match o with
    | Sum.inl p => ![EuclideanSpace.single p.1 (1 : ℝ), EuclideanSpace.single p.2 (1 : ℝ)]
    | Sum.inr none => Fin.elim0
    | Sum.inr (some i) => ![EuclideanSpace.single i (1 : ℝ)]
  let coeff : ι → CoordinateSpace n → V →L[ℂ] W := fun o ↦
    match o with
    | Sum.inl p => A p.1 p.2
    | Sum.inr none => C
    | Sum.inr (some i) => B i
  have hsym : (diffOp2Symbol A hA B hB C hC).toSymbol.coefficient =
      differentialSymbol (Finset.univ : Finset ι) v coeff := by
    funext p
    rw [coefficient_diffOp2Symbol, differentialSymbol_def, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_option, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [v, coeff, k, Fin.prod_univ_two]
    · rw [add_comm]
      simp [v, coeff, k]
  rw [hsym, quantizeSchwartzValue_differentialSymbol_eq_sum_iteratedFDeriv,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, add_assoc]
  congr 1
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [v, coeff, k, iteratedFDeriv_one_apply]

/-- Helper identifying `iteratedFDeriv ℝ 2 g x ![v, w]` with
`fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v`. -/
private theorem iteratedFDeriv_two_eq_fderiv_eval {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : CoordinateSpace n → F} (hg : ContDiff ℝ 2 g)
    (x v w : CoordinateSpace n) :
    iteratedFDeriv ℝ 2 g x ![v, w] = fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v := by
  rw [iteratedFDeriv_two_apply]
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hcomp : HasFDerivAt (fun y ↦ (ContinuousLinearMap.apply ℝ F w) (fderiv ℝ g y))
      ((ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x hfd.hasFDerivAt
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] using
    congrArg (fun L : CoordinateSpace n →L[ℝ] F ↦ L v) hcomp.fderiv.symm

/-- The second-derivative Leibniz rule for a real scalar function `η` times a vector-valued
function `u`. -/
private theorem iteratedFDeriv_two_smul_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {η : CoordinateSpace n → ℝ} {u : CoordinateSpace n → F}
    (hη : ContDiff ℝ 2 η) (hu : ContDiff ℝ 2 u) (x v w : CoordinateSpace n) :
    iteratedFDeriv ℝ 2 (fun y ↦ η y • u y) x ![v, w] =
      η x • iteratedFDeriv ℝ 2 u x ![v, w] +
        fderiv ℝ η x v • fderiv ℝ u x w +
        fderiv ℝ η x w • fderiv ℝ u x v +
        iteratedFDeriv ℝ 2 η x ![v, w] • u x := by
  have hηu : ContDiff ℝ 2 (fun y ↦ η y • u y) := hη.fun_smul hu
  have h1 : ∀ y, fderiv ℝ (fun z ↦ η z • u z) y w =
      η y • fderiv ℝ u y w + fderiv ℝ η y w • u y := fun y ↦ by
    rw [fderiv_fun_smul (hη.differentiable (by norm_num) y) (hu.differentiable (by norm_num) y)]
    simp [add_comm]
  have hfu : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y w) x :=
    ((ContinuousLinearMap.apply ℝ F w).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num) x
  have hfη : DifferentiableAt ℝ (fun y ↦ fderiv ℝ η y w) x :=
    ((ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp
      (hη.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num) x
  have hdη : DifferentiableAt ℝ η x := hη.differentiable (by norm_num) x
  have hdu : DifferentiableAt ℝ u x := hu.differentiable (by norm_num) x
  rw [iteratedFDeriv_two_eq_fderiv_eval hηu x v w, funext h1,
    fderiv_fun_add (hdη.fun_smul hfu) (hfη.fun_smul hdu), add_apply,
    fderiv_fun_smul hdη hfu, fderiv_fun_smul hfη hdu]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ← iteratedFDeriv_two_eq_fderiv_eval hu x v w, ← iteratedFDeriv_two_eq_fderiv_eval hη x v w]
  abel

omit [CompleteSpace V] [CompleteSpace W] in
private theorem contDiff_commB
    (A : Fin n → Fin n → CoordinateSpace n → V →L[ℂ] W) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (η : CoordinateSpace n → ℝ) (hη : ContDiff ℝ ∞ η) (j : Fin n) :
    ContDiff ℝ ∞ (fun x ↦ ∑ i : Fin n,
      (fderiv ℝ η x (EuclideanSpace.single i (1 : ℝ))) • (A i j x + A j i x)) := by
  refine ContDiff.sum fun i _ ↦ ?_
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
    (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
      (hη.fderiv_right (m := ∞) (by simp))).fun_smul ((hA i j).add (hA j i)))

omit [CompleteSpace V] [CompleteSpace W] in
private theorem contDiff_commC
    (A : Fin n → Fin n → CoordinateSpace n → V →L[ℂ] W) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (B : Fin n → CoordinateSpace n → V →L[ℂ] W) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (η : CoordinateSpace n → ℝ) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (fun x ↦
      (∑ i : Fin n, ∑ j : Fin n,
        (iteratedFDeriv ℝ 2 η x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) •
          A i j x) +
      (∑ i : Fin n, (fderiv ℝ η x (EuclideanSpace.single i (1 : ℝ))) • B i x)) := by
  have h1 : ContDiff ℝ ∞ (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      (iteratedFDeriv ℝ 2 η x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) •
        A i j x) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ by
      simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply] using
        (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ CoordinateSpace n) ℝ
            ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]).contDiff.comp
          (hη.iteratedFDeriv_right (i := 2) (m := ∞) (by simp))).fun_smul (hA i j))
  have h2 : ContDiff ℝ ∞ (fun x ↦
      ∑ i : Fin n, (fderiv ℝ η x (EuclideanSpace.single i (1 : ℝ))) • B i x) :=
    ContDiff.sum fun i _ ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
          (hη.fderiv_right (m := ∞) (by simp))).fun_smul (hB i))
  exact h1.add h2

/-- First-order commutator symbol `[diffOp2, η]` for a smooth real scalar multiplier `η`. -/
def commDiffOp2Symbol
    (A : Fin n → Fin n → CoordinateSpace n → V →L[ℂ] W) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (B : Fin n → CoordinateSpace n → V →L[ℂ] W) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (η : CoordinateSpace n → ℝ) (hη : ContDiff ℝ ∞ η) :
    ClassicalSymbol n V W 1 :=
  diffOp1Symbol
    (fun j x ↦ ∑ i : Fin n,
      (fderiv ℝ η x (EuclideanSpace.single i (1 : ℝ))) • (A i j x + A j i x))
    (contDiff_commB A hA η hη)
    (fun x ↦
      (∑ i : Fin n, ∑ j : Fin n,
        (iteratedFDeriv ℝ 2 η x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) •
          A i j x) +
      (∑ i : Fin n, (fderiv ℝ η x (EuclideanSpace.single i (1 : ℝ))) • B i x))
    (contDiff_commC A hA B hB η hη)

omit [CompleteSpace V] [CompleteSpace W] in
theorem hasCompactSpatialSupport_commDiffOp2Symbol
    (A : Fin n → Fin n → CoordinateSpace n → V →L[ℂ] W) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (B : Fin n → CoordinateSpace n → V →L[ℂ] W) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (η : CoordinateSpace n → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η) :
    (commDiffOp2Symbol A hA B hB η hη).toSymbol.HasCompactSpatialSupport := by
  have hfd_zero : ∀ x, x ∉ tsupport η → fderiv ℝ η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (tsupport_fderiv_subset ℝ h))
  have h2_zero : ∀ x, x ∉ tsupport η → iteratedFDeriv ℝ 2 η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (tsupport_iteratedFDeriv_subset 2 h))
  refine hasCompactSpatialSupport_diffOp1Symbol _ _ _ _ (fun j ↦ ?_) ?_
  · refine HasCompactSupport.of_support_subset_isCompact hηs.isCompact fun x hx ↦ ?_
    by_contra hxn
    exact hx (by simp [hfd_zero x hxn])
  · refine HasCompactSupport.of_support_subset_isCompact hηs.isCompact fun x hx ↦ ?_
    by_contra hxn
    exact hx (by simp [hfd_zero x hxn, h2_zero x hxn])

theorem quantizeSchwartzValue_diffOp2Symbol_smul_real
    (A : Fin n → Fin n → CoordinateSpace n → V →L[ℂ] W) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (B : Fin n → CoordinateSpace n → V →L[ℂ] W) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (C : CoordinateSpace n → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C)
    (η : 𝓢(CoordinateSpace n, ℝ)) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (diffOp2Symbol A hA B hB C hC).toSymbol.coefficient
        (SchwartzMap.smulLeftCLM V (η : CoordinateSpace n → ℝ) u) x =
      η x • quantizeSchwartzValue (diffOp2Symbol A hA B hB C hC).toSymbol.coefficient u x +
        quantizeSchwartzValue
          (commDiffOp2Symbol A hA B hB η (η.smooth ⊤)).toSymbol.coefficient u x := by
  have hsmul : ⇑(SchwartzMap.smulLeftCLM V (η : CoordinateSpace n → ℝ) u) =
      fun y ↦ η y • u y := by
    funext y
    exact SchwartzMap.smulLeftCLM_apply_apply (η.hasTemperateGrowth) u y
  rw [quantizeSchwartzValue_diffOp2Symbol, quantizeSchwartzValue_diffOp2Symbol,
    commDiffOp2Symbol, quantizeSchwartzValue_diffOp1Symbol]
  simp only [hsmul]
  have hη2 : ContDiff ℝ 2 (η : CoordinateSpace n → ℝ) := (η.smooth ⊤).of_le (by simp)
  have hu2 : ContDiff ℝ 2 (u : CoordinateSpace n → V) := (u.smooth ⊤).of_le (by simp)
  have hdη : DifferentiableAt ℝ (η : CoordinateSpace n → ℝ) x :=
    hη2.differentiable (by norm_num) x
  have hdu : DifferentiableAt ℝ (u : CoordinateSpace n → V) x :=
    hu2.differentiable (by norm_num) x
  have hterm2 :
      (∑ i : Fin n, ∑ j : Fin n,
          A i j x (iteratedFDeriv ℝ 2 (fun y ↦ η y • u y) x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])) =
      η x • (∑ i : Fin n, ∑ j : Fin n,
          A i j x (iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])) +
      (∑ j : Fin n, (∑ i : Fin n,
          fderiv ℝ η x (EuclideanSpace.single i 1) • (A i j x + A j i x))
            (fderiv ℝ u x (EuclideanSpace.single j 1))) +
      (∑ i : Fin n, ∑ j : Fin n,
          iteratedFDeriv ℝ 2 η x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] •
            A i j x) (u x) := by
    have hsplit : ∀ i j : Fin n,
        A i j x (iteratedFDeriv ℝ 2 (fun y ↦ η y • u y) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) =
        η x • A i j x (iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) +
        fderiv ℝ η x (EuclideanSpace.single i 1) •
          A i j x (fderiv ℝ u x (EuclideanSpace.single j 1)) +
        fderiv ℝ η x (EuclideanSpace.single j 1) •
          A i j x (fderiv ℝ u x (EuclideanSpace.single i 1)) +
        iteratedFDeriv ℝ 2 η x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] •
          A i j x (u x) := fun i j ↦ by
      rw [iteratedFDeriv_two_smul_real hη2 hu2, map_add, map_add, map_add,
        ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
        ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hfirst : (∑ i : Fin n, ∑ j : Fin n,
        η x • A i j x (iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])) =
        η x • (∑ i : Fin n, ∑ j : Fin n,
          A i j x (iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])) := by
      simp_rw [← Finset.smul_sum]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n,
          fderiv ℝ η x (EuclideanSpace.single i 1) •
            A i j x (fderiv ℝ u x (EuclideanSpace.single j 1))) +
        (∑ i : Fin n, ∑ j : Fin n,
          fderiv ℝ η x (EuclideanSpace.single j 1) •
            A i j x (fderiv ℝ u x (EuclideanSpace.single i 1))) =
        ∑ j : Fin n, (∑ i : Fin n,
          fderiv ℝ η x (EuclideanSpace.single i 1) • (A i j x + A j i x))
            (fderiv ℝ u x (EuclideanSpace.single j 1)) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j ↦ fderiv ℝ η x (EuclideanSpace.single i 1) •
          A i j x (fderiv ℝ u x (EuclideanSpace.single j 1))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [smul_add]
    rw [hfirst, add_assoc (η x • _), hswap]
    simp [sum_apply]
  have hterm1 :
      (∑ i : Fin n, B i x (fderiv ℝ (fun y ↦ η y • u y) x (EuclideanSpace.single i 1))) =
      η x • (∑ i : Fin n, B i x (fderiv ℝ u x (EuclideanSpace.single i 1))) +
      (∑ i : Fin n, fderiv ℝ η x (EuclideanSpace.single i 1) • B i x) (u x) := by
    have h1 : ∀ i : Fin n,
        B i x (fderiv ℝ (fun y ↦ η y • u y) x (EuclideanSpace.single i 1)) =
        η x • B i x (fderiv ℝ u x (EuclideanSpace.single i 1)) +
        fderiv ℝ η x (EuclideanSpace.single i 1) • B i x (u x) := fun i ↦ by
      rw [fderiv_fun_smul hdη hdu]
      simp [map_add, ContinuousLinearMap.map_smul_of_tower, add_comm]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.smul_sum, sum_apply, smul_apply]
  rw [hterm2, hterm1, ContinuousLinearMap.map_smul_of_tower]
  simp only [add_apply, smul_add]
  abel

end QuantizeDiff

end DiffSymbols

/-! ### Section 2: Pointwise algebraic principal symbol of the Hodge Laplacian -/

section PointwiseSymbol

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exterior multiplication of a `k`-form by a covector `a : V →L[ℝ] ℝ`, defined via
`ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight ψ)`. -/
def extMult (k : ℕ) (a : V →L[ℝ] ℝ) :
    (V [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] (V [⋀^Fin (k + 1)]→L[ℝ] ℝ) where
  toFun ψ := ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight ψ)
  map_add' ψ₁ ψ₂ := by
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext v
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

theorem extMult_apply (k : ℕ) (a : V →L[ℝ] ℝ) (ψ : V [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin (k + 1) → V) :
    extMult k a ψ v = ∑ i : Fin (k + 1), (-1 : ℝ) ^ i.val • (a (v i) • ψ (i.removeNth v)) := by
  simp [extMult, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

end PointwiseSymbol

section PointwiseSymbolInner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Under `alternatingFormEquiv`, `extMult k (innerSL ℝ u)` corresponds to `wedgeLeft u k`. -/
theorem extMult_alternatingFormEquiv (k : ℕ) (u : V) (x : ⋀[ℝ]^k V) :
    extMult k (innerSL ℝ u) (alternatingFormEquiv V k x) =
      alternatingFormEquiv V (k + 1) (ExteriorAlgebra.wedgeLeft u k x) := by
  ext v
  rw [extMult_apply, alternatingFormEquiv_apply, inner_wedgeLeft_eq_inner_koszulDifferential,
    koszulDifferential_ιMulti, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [innerSL_apply_apply, real_inner_smul_right, alternatingFormEquiv_apply,
    innerₗ_apply_apply, smul_eq_mul]
  ring

variable {m : ℕ} [Fact (Module.finrank ℝ V = m)] (o : Orientation ℝ V (Fin m))

/-- The pointwise principal symbol of the codifferential `d* = (-1)^(m(k+2)+1) ⋆ d ⋆` at a
covector `a : V →L[ℝ] ℝ`. -/
def codiffSymbol {k l : ℕ} (hkl : k + 1 + l = m) (a : V →L[ℝ] ℝ) :
    (V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →ₗ[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) :=
  let hm : Module.finrank ℝ V = m := Fact.out
  (-1 : ℝ) ^ (m * (k + 2) + 1) •
    ((o.formHodgeStar (show l + 1 + k = Module.finrank ℝ V by omega)).toLinearMap ∘ₗ
      extMult l a ∘ₗ
      (o.formHodgeStar (show k + 1 + l = Module.finrank ℝ V by omega)).toLinearMap)

theorem codiffSymbol_apply {k l : ℕ} (hkl : k + 1 + l = m) (a : V →L[ℝ] ℝ)
    (ψ : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    codiffSymbol o hkl a ψ =
      (-1 : ℝ) ^ (m * (k + 2) + 1) •
        o.formHodgeStar (show l + 1 + k = Module.finrank ℝ V by
          have : Module.finrank ℝ V = m := Fact.out; omega)
          (extMult l a
            (o.formHodgeStar (show k + 1 + l = Module.finrank ℝ V by
              have : Module.finrank ℝ V = m := Fact.out; omega) ψ)) :=
  (rfl)

theorem codiffSymbol_alternatingFormEquiv {k l : ℕ} (hkl : k + 1 + l = m) (u : V)
    (x : ⋀[ℝ]^(k + 1) V) :
    codiffSymbol o hkl (innerSL ℝ u) (alternatingFormEquiv V (k + 1) x) =
      -alternatingFormEquiv V k (koszulDifferential (innerₗ V u) k x) := by
  have hm : Module.finrank ℝ V = m := Fact.out
  have h1 : k + 1 + l = Module.finrank ℝ V := by omega
  have h2 : l + 1 + k = Module.finrank ℝ V := by omega
  have hsign : (-1 : ℝ) ^ (m * (k + 2) + 1) = -(-1 : ℝ) ^ (Module.finrank ℝ V * k) := by
    rw [hm, show m * (k + 2) + 1 = m * k + 2 * m + 1 by ring, pow_add, pow_add, pow_mul]
    norm_num
  simp only [codiffSymbol, hsign, neg_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Orientation.formHodgeStar_alternatingFormEquiv, extMult_alternatingFormEquiv,
    Orientation.koszulDifferential_eq_smul_hodgeStar_wedgeLeft_hodgeStar o u h1 h2 x, map_smul]

/-- The pointwise real principal symbol of the Hodge Laplacian at a covector `a : V →L[ℝ] ℝ`,
including the sign `-` from `i^2 = -1`. -/
def hodgeLaplacianSymbol :
    ∀ {k l : ℕ}, k + l = m → (V →L[ℝ] ℝ) → Module.End ℝ (V [⋀^Fin k]→L[ℝ] ℝ)
  | 0, 0, _, _ => 0
  | 0, l + 1, hkl, a => -(codiffSymbol o (show 0 + 1 + l = m by omega) a ∘ₗ extMult 0 a)
  | k + 1, 0, hkl, a => -(extMult k a ∘ₗ codiffSymbol o hkl a)
  | k + 1, l + 1, hkl, a =>
      -(codiffSymbol o (show k + 1 + 1 + l = m by omega) a ∘ₗ extMult (k + 1) a +
        extMult k a ∘ₗ codiffSymbol o hkl a)

theorem laplacianSymbol_zero_add_one {l : ℕ} (hkl : 0 + (l + 1) = m) (a : V →L[ℝ] ℝ) :
    hodgeLaplacianSymbol o hkl a =
      -(codiffSymbol o (show 0 + 1 + l = m by omega) a ∘ₗ extMult 0 a) :=
  (rfl)

theorem laplacianSymbol_add_one_zero {k : ℕ} (hkl : k + 1 + 0 = m) (a : V →L[ℝ] ℝ) :
    hodgeLaplacianSymbol o hkl a = -(extMult k a ∘ₗ codiffSymbol o hkl a) :=
  (rfl)

theorem laplacianSymbol_add_one_add_one {k l : ℕ} (hkl : k + 1 + (l + 1) = m) (a : V →L[ℝ] ℝ) :
    hodgeLaplacianSymbol o hkl a =
      -(codiffSymbol o (show k + 1 + 1 + l = m by omega) a ∘ₗ extMult (k + 1) a +
        extMult k a ∘ₗ codiffSymbol o (show k + 1 + (l + 1) = m by omega) a) :=
  (rfl)

/-- **Pointwise principal symbol of the Hodge Laplacian.** In positive dimension `m = k + l > 0`,
for any covector `a = ⟪u, ·⟫`, the principal symbol of `Δ` is `‖u‖² • id`. -/
theorem laplacianSymbol_eq_norm_sq_smul {k l : ℕ} (hkl : k + l = m) (hm : m ≠ 0) (u : V) :
    hodgeLaplacianSymbol o hkl (innerSL ℝ u) = (‖u‖ ^ 2 : ℝ) • LinearMap.id := by
  have hfin : Module.finrank ℝ V = m := Fact.out
  ext ψ
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective ψ
  have hu : innerₗ V u u = ‖u‖ ^ 2 := by
    simp [innerₗ_apply_apply]
  rcases k with _ | k <;> rcases l with _ | l
  · exact absurd (by omega : m = 0) hm
  · simp only [hodgeLaplacianSymbol, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, extMult_alternatingFormEquiv,
      codiffSymbol_alternatingFormEquiv, neg_neg]
    have hkos := LinearMap.congr_fun (koszulDifferential_comp_wedgeLeft_zero (innerₗ V u) u) x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, hu] at hkos
    rw [hkos, map_smul]
  · simp only [hodgeLaplacianSymbol, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, codiffSymbol_alternatingFormEquiv,
      map_neg, extMult_alternatingFormEquiv, neg_neg]
    have hkos := LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add (innerₗ V u) u k) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hu] at hkos
    have htop : ExteriorAlgebra.wedgeLeft u (k + 1) x = 0 :=
      exteriorPower.eq_zero_of_finrank_lt (k + 1 + 1) (by omega) _
    rw [htop, map_zero, add_zero] at hkos
    rw [hkos, map_smul]
  · simp only [hodgeLaplacianSymbol, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, extMult_alternatingFormEquiv,
      codiffSymbol_alternatingFormEquiv, map_neg, neg_add, neg_neg]
    have hkos := LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add (innerₗ V u) u k) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hu] at hkos
    rw [← map_add, add_comm (koszulDifferential (innerₗ V u) (k + 1) _), hkos, map_smul]

end PointwiseSymbolInner

/-! ### Section 3: Fiber coordinates, complexification, and positive-definite operators -/

section FiberCoords

/-- Increasing `k`-index subsets of `Fin m`, indexing the standard basis of `k`-forms in
dimension `m`. -/
abbrev FormIdx (m k : ℕ) := Set.powersetCard (Fin m) k

/-- Complex Hilbert fiber for coordinate `k`-forms in dimension `m`. -/
abbrev FormFiber (m k : ℕ) := EuclideanSpace ℂ (FormIdx m k)

/-- Linear homeomorphism `E ≃L[ℝ] CoordinateSpace m` induced by a basis `bE : Basis (Fin m) ℝ E`,
sending `bE j` to `EuclideanSpace.single j 1`. -/
def eCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (bE : Module.Basis (Fin m) ℝ E) : E ≃L[ℝ] CoordinateSpace m :=
  (bE.equivFun.trans (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

@[simp]
theorem eCoord_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (bE : Module.Basis (Fin m) ℝ E) (j : Fin m) :
    eCoord bE (bE j) = EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [eCoord, PiLp.single_apply, bE.repr_self, Finsupp.single_apply, eq_comm]

@[simp]
theorem eCoord_symm_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (bE : Module.Basis (Fin m) ℝ E) (j : Fin m) :
    (eCoord bE).symm (EuclideanSpace.single j (1 : ℝ)) = bE j := by
  rw [← eCoord_basis bE j, ContinuousLinearEquiv.symm_apply_apply]

theorem eCoord_apply_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (bE : Module.Basis (Fin m) ℝ E) (v : E) (j : Fin m) :
    ⟪eCoord bE v, EuclideanSpace.single j (1 : ℝ)⟫ = bE.coord j v := by
  simp [eCoord, EuclideanSpace.inner_single_right]

theorem eCoord_eq_sum_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (bE : Module.Basis (Fin m) ℝ E) (v : E) :
    eCoord bE v = ∑ i : Fin m, bE.coord i v • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [eCoord, Finset.sum_apply, Pi.single_apply, bE.coord_apply]

/-- Coordinate equivalence `(E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] (FormIdx m k → ℝ)` evaluating a `k`-form
on the increasing `k`-tuples of basis vectors `bE ∘ ofFinEmbEquiv.symm s`. -/
def formCoordEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (bE : Module.Basis (Fin m) ℝ E) (k : ℕ) :
    (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] (FormIdx m k → ℝ) :=
  let eB := EuclideanSpace.basisFun (Fin m) ℝ
  let pull : (E [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] (CoordinateSpace m [⋀^Fin k]→L[ℝ] ℝ) :=
    { toFun := fun α ↦ α.compContinuousLinearMap (eCoord bE).symm.toContinuousLinearMap
      invFun := fun β ↦ β.compContinuousLinearMap (eCoord bE).toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun α ↦ by ext v; simp
      right_inv := fun β ↦ by ext v; simp }
  let toFun : (CoordinateSpace m [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] (FormIdx m k → ℝ) :=
    ((alternatingFormEquiv (CoordinateSpace m) k).symm.trans
      (eB.exteriorPower k).repr.toLinearEquiv).trans
      (EuclideanSpace.equiv (FormIdx m k) ℝ).toLinearEquiv
  (pull.trans toFun).toContinuousLinearEquiv

@[simp]
theorem formCoordEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (bE : Module.Basis (Fin m) ℝ E) (k : ℕ)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) (s : FormIdx m k) :
    formCoordEquiv bE k α s = α (bE ∘ powersetCard.ofFinEmbEquiv.symm s) := by
  let eB := EuclideanSpace.basisFun (Fin m) ℝ
  have hs : eB.exteriorPower k s = ιMulti ℝ k (eB ∘ powersetCard.ofFinEmbEquiv.symm s) := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      basis_apply, ιMulti_family, OrthonormalBasis.coe_toBasis]
  change (eB.exteriorPower k).repr
    ((alternatingFormEquiv (CoordinateSpace m) k).symm
      (α.compContinuousLinearMap (eCoord bE).symm.toContinuousLinearMap)) s = _
  rw [OrthonormalBasis.repr_apply_apply, hs, real_inner_comm,
    inner_alternatingFormEquiv_symm_ιMulti]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe]
  congr 1
  funext i
  simp only [Function.comp_apply, eB, EuclideanSpace.basisFun_apply]
  exact eCoord_symm_single bE (powersetCard.ofFinEmbEquiv.symm s i)

/-- Real-to-complex embedding `(FormIdx m k → ℝ) →L[ℝ] FormFiber m k`. -/
def realToFiber (m k : ℕ) : (FormIdx m k → ℝ) →L[ℝ] FormFiber m k :=
  ((WithLp.linearEquiv 2 ℂ (FormIdx m k → ℂ)).symm.toLinearMap.restrictScalars ℝ ∘ₗ
    LinearMap.pi fun s ↦ Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj s).toContinuousLinearMap

@[simp]
theorem realToFiber_apply (m k : ℕ) (v : FormIdx m k → ℝ) (s : FormIdx m k) :
    realToFiber m k v s = (v s : ℂ) := (rfl)

/-- Real-part projection `FormFiber m k →L[ℝ] (FormIdx m k → ℝ)`. -/
def fiberRe (m k : ℕ) : FormFiber m k →L[ℝ] (FormIdx m k → ℝ) :=
  (LinearMap.pi fun s ↦
    Complex.reCLM.toLinearMap ∘ₗ
      (EuclideanSpace.proj s).toLinearMap.restrictScalars ℝ).toContinuousLinearMap

@[simp]
theorem fiberRe_apply (m k : ℕ) (z : FormFiber m k) (s : FormIdx m k) :
    fiberRe m k z s = (z s).re := (rfl)

/-- Imaginary-part projection `FormFiber m k →L[ℝ] (FormIdx m k → ℝ)`. -/
def fiberIm (m k : ℕ) : FormFiber m k →L[ℝ] (FormIdx m k → ℝ) :=
  (LinearMap.pi fun s ↦
    Complex.imCLM.toLinearMap ∘ₗ
      (EuclideanSpace.proj s).toLinearMap.restrictScalars ℝ).toContinuousLinearMap

@[simp]
theorem fiberIm_apply (m k : ℕ) (z : FormFiber m k) (s : FormIdx m k) :
    fiberIm m k z s = (z s).im := (rfl)

@[simp]
theorem fiberRe_realToFiber (m k : ℕ) (v : FormIdx m k → ℝ) :
    fiberRe m k (realToFiber m k v) = v := by
  ext s; simp

@[simp]
theorem fiberIm_realToFiber (m k : ℕ) (v : FormIdx m k → ℝ) :
    fiberIm m k (realToFiber m k v) = 0 := by
  ext s; simp

theorem fiber_eq_realToFiber_add (m k : ℕ) (z : FormFiber m k) :
    z = realToFiber m k (fiberRe m k z) + Complex.I • realToFiber m k (fiberIm m k z) := by
  ext s
  simp only [PiLp.add_apply, PiLp.smul_apply, realToFiber_apply, fiberRe_apply, fiberIm_apply,
    smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- Complexification of a real continuous linear map between coordinate form fibers, as a
continuous `ℝ`-linear map into complex continuous linear maps. -/
def complexifyCLM (m k l : ℕ) :
    ((FormIdx m k → ℝ) →L[ℝ] (FormIdx m l → ℝ)) →L[ℝ] (FormFiber m k →L[ℂ] FormFiber m l) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ LinearMap.toContinuousLinearMap
        { toFun := fun z ↦
            realToFiber m l (T (fiberRe m k z)) +
              Complex.I • realToFiber m l (T (fiberIm m k z))
          map_add' := fun z w ↦ by
            simp only [map_add, smul_add]
            abel
          map_smul' := fun c z ↦ by
            ext s
            have hre : fiberRe m k (c • z) = c.re • fiberRe m k z - c.im • fiberIm m k z := by
              ext t; simp [Complex.mul_re]
            have him : fiberIm m k (c • z) = c.im • fiberRe m k z + c.re • fiberIm m k z := by
              ext t; simp [Complex.mul_im, add_comm]
            rw [hre, him]
            simp only [map_sub, map_add, map_smul, smul_eq_mul, RingHom.id_apply, PiLp.add_apply,
              PiLp.smul_apply, realToFiber_apply]
            refine Complex.ext ?_ ?_
            · simp
            · simp; ring }
      map_add' := fun T₁ T₂ ↦ by
        ext z s
        simp only [add_apply, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply,
          realToFiber_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, smul_eq_mul, Complex.ofReal_add]
        ring
      map_smul' := fun r T ↦ by
        ext z s
        simp only [smul_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
          realToFiber_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, smul_eq_mul, RingHom.id_apply, Complex.ofReal_mul, Complex.real_smul]
        ring }

@[simp]
theorem complexifyCLM_apply (m k l : ℕ) (T : (FormIdx m k → ℝ) →L[ℝ] (FormIdx m l → ℝ))
    (z : FormFiber m k) :
    complexifyCLM m k l T z =
      realToFiber m l (T (fiberRe m k z)) + Complex.I • realToFiber m l (T (fiberIm m k z)) :=
  (rfl)

theorem complexifyCLM_realToFiber (m k l : ℕ) (T : (FormIdx m k → ℝ) →L[ℝ] (FormIdx m l → ℝ))
    (v : FormIdx m k → ℝ) :
    complexifyCLM m k l T (realToFiber m k v) = realToFiber m l (T v) := by
  simp

@[simp]
theorem complexifyCLM_id (m k : ℕ) :
    complexifyCLM m k k (ContinuousLinearMap.id ℝ _) =
      ContinuousLinearMap.id ℂ (FormFiber m k) := by
  ext z s
  simp only [complexifyCLM_apply, ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply,
    realToFiber_apply, fiberRe_apply, fiberIm_apply, smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

theorem complexifyCLM_comp {m k l p : ℕ}
    (T₁ : (FormIdx m l → ℝ) →L[ℝ] (FormIdx m p → ℝ))
    (T₂ : (FormIdx m k → ℝ) →L[ℝ] (FormIdx m l → ℝ)) :
    complexifyCLM m k p (T₁.comp T₂) = (complexifyCLM m l p T₁).comp (complexifyCLM m k l T₂) := by
  ext z s
  have hre : fiberRe m l (complexifyCLM m k l T₂ z) = T₂ (fiberRe m k z) := by
    ext t; simp
  have him : fiberIm m l (complexifyCLM m k l T₂ z) = T₂ (fiberIm m k z) := by
    ext t; simp
  rw [ContinuousLinearMap.comp_apply, complexifyCLM_apply, complexifyCLM_apply, hre, him]
  rfl

/-- Real part of the complex inner product against the complexification of a real operator
equals the sum of the real quadratic forms on the real and imaginary parts. -/
theorem re_inner_complexifyCLM_self {m k : ℕ}
    (T : (FormIdx m k → ℝ) →L[ℝ] (FormIdx m k → ℝ)) (z : FormFiber m k) :
    (inner ℂ z (complexifyCLM m k k T z)).re =
      (∑ s, fiberRe m k z s * T (fiberRe m k z) s) +
        (∑ s, fiberIm m k z s * T (fiberIm m k z) s) := by
  rw [PiLp.inner_apply, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [RCLike.inner_apply, complexifyCLM_apply, PiLp.add_apply, PiLp.smul_apply,
    realToFiber_apply, fiberRe_apply, fiberIm_apply, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- A complex continuous linear endomorphism of a finite-dimensional complex inner product space
with strictly positive real part of `⟪z, L z⟫` for `z ≠ 0` is invertible. -/
theorem isInvertible_of_re_inner_pos {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (L : F →L[ℂ] F)
    (hpos : ∀ z : F, z ≠ 0 → 0 < (inner ℂ z (L z)).re) : L.IsInvertible := by
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  rw [ContinuousLinearMap.isInvertible_iff_bijective]
  have hinj : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    have h := hpos z hne
    rw [show L z = 0 from hz, inner_zero_right, Complex.zero_re] at h
    exact lt_irrefl 0 h
  exact (LinearMap.injective_iff_surjective.1 hinj) |> fun hsurj ↦ ⟨hinj, hsurj⟩

end FiberCoords

end TauCeti
