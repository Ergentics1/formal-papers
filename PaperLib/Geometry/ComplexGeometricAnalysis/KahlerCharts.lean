/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCoords
public import PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes

import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.LinearAlgebra.Complex.Orientation

/-!
# Kähler Holomorphic Charts, Wedge-Power Ratios, and Monge–Ampère Ratios

Wedge-power determinant/trace/quadratic ratios for `I`-invariant two-forms, holomorphic chart
pullbacks `chartHerm`, the exact coordinate formula `chartHerm (i∂∂̄ φ) = 2 ∂_α ∂_{β̄} φ`, and the
global smooth positive Monge–Ampère volume ratio `mongeAmpereRatio hσ hτ = τ^n / σ^n`.

## Main declarations

* `TauCeti.wedgePow_eq_det_smul`, `TauCeti.pairedWedge_wedgePow_eq_trace_smul`,
  `TauCeti.pairedWedge_pairedWedge_wedgePow_eq_smul`: determinant, trace, and primitive quadratic
  wedge ratios of `I`-invariant real two-forms.
* `TauCeti.chartHerm`, `TauCeti.chartHerm_coordChange`, `TauCeti.chartHerm_realIDelDelBar`:
  Hermitian matrix of a smooth two-form in a preferred holomorphic chart, its holomorphic
  transformation law, and the exact coordinate formula for `realIDelDelBar`.
* `TauCeti.SmoothTwoForm.IsKahler.mongeAmpereRatio`,
  `TauCeti.SmoothTwoForm.IsKahler.mongeAmpereRatio_inChart`,
  `TauCeti.SmoothTwoForm.IsKahler.wedgePow_eq_mongeAmpereRatio_smul`: the smooth positive global
  Monge–Ampère volume ratio `τ^n / σ^n`.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter Matrix MeasureTheory Module Set Topology VectorField
open scoped ContDiff ComplexConjugate ComplexOrder Manifold Matrix RealInnerProductSpace
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Wedge-power determinant, trace, and quadratic ratios -/

section WedgePowerRatios

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The canonical real wedge of two real alternating forms. -/
abbrev realWedge {k l : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    E [⋀^Fin (k + l)]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ

theorem realWedge_apply {k l : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ)
    (v : Fin (k + l) → E) :
    realWedge φ ψ v =
      (↑k.factorial * ↑l.factorial : ℝ)⁻¹ •
        ∑ p : Equiv.Perm (Fin (k + l)), Equiv.Perm.sign p •
          ((ContinuousLinearMap.mul ℝ ℝ) (φ fun i ↦ v (p (Fin.castAdd l i))))
            (ψ fun j ↦ v (p (Fin.natAdd k j))) :=
  ContinuousAlternatingMap.pairedWedge_apply _ _ φ ψ v

private lemma stdFormOfBasis_wedgePow {n : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin n) ℂ E) (μ : Fin n → ℝ) :
    (stdFormOfBasis b μ).wedgePow n =
      (∏ i : Fin n, μ i) • (stdFormOfBasis b (fun _ ↦ 1)).wedgePow n := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  let br : Basis (Fin (2 * n)) ℝ E := b.complexToReal.reindex e
  let A_lin : E →ₗ[ℝ] E :=
    b.complexToReal.constr ℝ fun ik ↦
      if ik.2 = 0 then b.complexToReal (ik.1, 0) else μ ik.1 • b.complexToReal (ik.1, 1)
  let A : E →L[ℝ] E := A_lin.toContinuousLinearMap
  have hA0 (i : Fin n) : A (b i) = b i := by
    have h := b.complexToReal.constr_basis ℝ
      (fun ik : Fin n × Fin 2 ↦
        if ik.2 = 0 then b.complexToReal (ik.1, 0) else μ ik.1 • b.complexToReal (ik.1, 1))
      (i, 0)
    simpa [A, A_lin] using h
  have hA1 (i : Fin n) : A (Complex.I • b i) = μ i • (Complex.I • b i) := by
    have h := b.complexToReal.constr_basis ℝ
      (fun ik : Fin n × Fin 2 ↦
        if ik.2 = 0 then b.complexToReal (ik.1, 0) else μ ik.1 • b.complexToReal (ik.1, 1))
      (i, 1)
    simpa [A, A_lin] using h
  have hA_repr (u : E) (k : Fin n) :
      (b.repr (A u) k).re = (b.repr u k).re ∧ (b.repr (A u) k).im = μ k * (b.repr u k).im := by
    have hu : u = ∑ i : Fin n, ((b.repr u i).re • b i + (b.repr u i).im • (Complex.I • b i)) := by
      conv_lhs => rw [← b.sum_repr u]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.re_smul_add_im_smul (b.repr u i) (b i)]
    have hAu : A u = ∑ i : Fin n,
        ((b.repr u i).re • b i + (μ i * (b.repr u i).im) • (Complex.I • b i)) := by
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, map_smul, map_smul, hA0, hA1, smul_smul, mul_comm (b.repr u i).im]
    have hAu' : A u = ∑ i : Fin n,
        (((b.repr u i).re : ℂ) + (μ i * (b.repr u i).im : ℝ) * Complex.I) • b i := by
      rw [hAu]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm := Complex.re_smul_add_im_smul
        (((b.repr u i).re : ℂ) + (μ i * (b.repr u i).im : ℝ) * Complex.I) (b i)
      simpa using hterm
    have hrepr : b.repr (A u) k =
        ((b.repr u k).re : ℂ) + (μ k * (b.repr u k).im : ℝ) * Complex.I := by
      change b.coord k (A u) = _
      rw [hAu', map_sum]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hrepr]; simp
  have hpull : (stdFormOfBasis b (fun _ ↦ 1)).compContinuousLinearMap A = stdFormOfBasis b μ := by
    ext v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hcomp : A ∘ ![v 0, v 1] = ![A (v 0), A (v 1)] := by ext i; fin_cases i <;> rfl
    rw [hcomp, stdFormOfBasis_apply, stdFormOfBasis_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hA_repr (v 0) k).1, (hA_repr (v 0) k).2, (hA_repr (v 1) k).1, (hA_repr (v 1) k).2]
    ring
  have hmat : LinearMap.toMatrix b.complexToReal b.complexToReal A.toLinearMap =
      Matrix.diagonal fun ik : Fin n × Fin 2 ↦ if ik.2 = 0 then (1 : ℝ) else μ ik.1 := by
    ext ⟨i, r⟩ ⟨j, s⟩
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    fin_cases s
    · change b.complexToReal.repr (A (b.complexToReal (j, 0))) (i, r) = _
      have hAj : A (b.complexToReal (j, 0)) = b.complexToReal (j, 0) := by simpa using hA0 j
      rw [hAj, Basis.repr_self]
      by_cases hij : (i, r) = (j, (0 : Fin 2))
      · rw [hij]; simp
      · simp [hij]
    · change b.complexToReal.repr (A (b.complexToReal (j, 1))) (i, r) = _
      have hAj : A (b.complexToReal (j, 1)) = μ j • b.complexToReal (j, 1) := by simpa using hA1 j
      rw [hAj, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Basis.repr_self]
      by_cases hij : (i, r) = (j, (1 : Fin 2))
      · rw [hij]; simp
      · simp [hij]
  have hdet : A.toLinearMap.det = ∏ i : Fin n, μ i := by
    rw [← LinearMap.det_toMatrix b.complexToReal, hmat, Matrix.det_diagonal,
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Fin.prod_univ_two]
  ext v
  rw [ContinuousAlternatingMap.apply_eq_det_mul _ br v,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.apply_eq_det_mul _ br v, ← hpull,
    ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply_basis, hdet]
  ring

/-- Evaluation of `(stdFormOfBasis b 1)^n` on the canonical real basis `(b_i, I • b_i)` equals
`n!`. -/
theorem stdFormOfBasis_one_wedgePow_apply_finProdFinEquiv {n : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin n) ℂ E) :
    let B : Fin n × Fin 2 → E := fun ik ↦ if ik.2 = 0 then b ik.1 else Complex.I • b ik.1
    ((stdFormOfBasis b (fun _ ↦ 1)).wedgePow n)
        (fun k ↦ B (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) k))) =
      (n.factorial : ℝ) := by
  let B : Fin n × Fin 2 → E := fun ik ↦ if ik.2 = 0 then b ik.1 else Complex.I • b ik.1
  have h00 : ∀ i j : Fin n, stdFormOfBasis b (fun _ ↦ 1) ![B (i, 0), B (j, 0)] = 0 := by
    intro i j
    simp only [B, ↓reduceIte, stdFormOfBasis_apply, one_mul, Basis.repr_self]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]
  have h01 : ∀ i j : Fin n,
      stdFormOfBasis b (fun _ ↦ 1) ![B (i, 0), B (j, 1)] = if i = j then 1 else 0 := by
    intro i j
    have hB1 : B (j, 1) = Complex.I • b j := by simp [B]
    have hB0 : B (i, 0) = b i := by simp [B]
    rw [hB0, hB1, stdFormOfBasis_apply]
    simp only [one_mul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Basis.repr_self]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  exact ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv
    (stdFormOfBasis b (fun _ ↦ 1)) B h00 h01

private lemma stdFormOfBasis_one_wedgePow_ne_zero {n : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin n) ℂ E) :
    (stdFormOfBasis b (fun _ ↦ 1)).wedgePow n ≠ 0 := by
  have heval := stdFormOfBasis_one_wedgePow_apply_finProdFinEquiv b
  dsimp only at heval
  intro h0
  rw [h0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at heval
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) heval.symm

/-- **Monge–Ampère pointwise determinant ratio**: if `η₁` is `I`-invariant and tames `I` and `η₂` is
`I`-invariant on a finite-dimensional complex space `E` of complex dimension `n`, then
`η₂^n = Re(det(H₁⁻¹ H₂)) • η₁^n`. -/
theorem wedgePow_eq_det_smul {n : ℕ} [FiniteDimensional ℂ E] (b : Basis (Fin n) ℂ E)
    {η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h1_inv : ∀ u v, η₁ ![Complex.I • u, Complex.I • v] = η₁ ![u, v])
    (h1_tame : ∀ v, v ≠ 0 → 0 < η₁ ![v, Complex.I • v])
    (h2_inv : ∀ u v, η₂ ![Complex.I • u, Complex.I • v] = η₂ ![u, v]) :
    η₂.wedgePow n =
      (((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).det).re • η₁.wedgePow n := by
  have h1_pos : (hermMatrixOfForm b η₁).PosDef := hermMatrixOfForm_posDef b h1_inv h1_tame
  have h2_herm : (hermMatrixOfForm b η₂).IsHermitian := hermMatrixOfForm_isHermitian b h2_inv
  obtain ⟨P, μ, hP_unit, hP1, hP2⟩ := exists_simultaneous_diag h1_pos h2_herm
  let A_lin : E →ₗ[ℂ] E := Matrix.toLin b b P
  let A : E →L[ℂ] E := A_lin.toContinuousLinearMap
  have hA_mat : LinearMap.toMatrix b b A.toLinearMap = P := by
    simp [A, A_lin]
  have hA_pull1 : η₁.compContinuousLinearMap (A.restrictScalars ℝ) =
      stdFormOfBasis b (fun _ ↦ 1) := by
    refine eq_of_hermMatrixOfForm_eq b
      (fun u v ↦ by
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
          ContinuousLinearMap.coe_restrictScalars']
        have h1 : (fun i : Fin 2 ↦ A (![Complex.I • u, Complex.I • v] i)) =
            ![Complex.I • A u, Complex.I • A v] := by ext i; fin_cases i <;> simp
        have h2 : (fun i : Fin 2 ↦ A (![u, v] i)) = ![A u, A v] := by ext i; fin_cases i <;> rfl
        rw [h1, h2, h1_inv])
      (stdFormOfBasis_invariant b _) ?_
    rw [hermMatrixOfForm_compCLM b h1_inv A, hA_mat, hP1, hermMatrixOfForm_stdFormOfBasis]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hA_pull2 : η₂.compContinuousLinearMap (A.restrictScalars ℝ) = stdFormOfBasis b μ := by
    refine eq_of_hermMatrixOfForm_eq b
      (fun u v ↦ by
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
          ContinuousLinearMap.coe_restrictScalars']
        have h1 : (fun i : Fin 2 ↦ A (![Complex.I • u, Complex.I • v] i)) =
            ![Complex.I • A u, Complex.I • A v] := by ext i; fin_cases i <;> simp
        have h2 : (fun i : Fin 2 ↦ A (![u, v] i)) = ![A u, A v] := by ext i; fin_cases i <;> rfl
        rw [h1, h2, h2_inv])
      (stdFormOfBasis_invariant b _) ?_
    rw [hermMatrixOfForm_compCLM b h2_inv A, hA_mat, hP2, hermMatrixOfForm_stdFormOfBasis]
  let B_lin : E →ₗ[ℂ] E := Matrix.toLin b b P⁻¹
  let B : E →L[ℂ] E := B_lin.toContinuousLinearMap
  have hAB : (A.restrictScalars ℝ).comp (B.restrictScalars ℝ) = ContinuousLinearMap.id ℝ E := by
    ext v
    have hPP : P * P⁻¹ = 1 :=
      Matrix.mul_nonsing_inv P (Matrix.isUnit_iff_isUnit_det _ |>.mp hP_unit)
    change Matrix.toLin b b P (Matrix.toLin b b P⁻¹ v) = v
    rw [← LinearMap.comp_apply, ← Matrix.toLin_mul b b b, hPP, Matrix.toLin_one, LinearMap.id_apply]
  have hpow_pull : (η₂.wedgePow n).compContinuousLinearMap (A.restrictScalars ℝ) =
      (∏ i : Fin n, μ i) • (η₁.wedgePow n).compContinuousLinearMap (A.restrictScalars ℝ) := by
    rw [ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
      ContinuousAlternatingMap.wedgePow_compContinuousLinearMap, hA_pull1, hA_pull2]
    exact stdFormOfBasis_wedgePow b μ
  have hpow_eq : η₂.wedgePow n = (∏ i : Fin n, μ i) • η₁.wedgePow n := by
    have hcomp := congrArg (fun θ ↦ θ.compContinuousLinearMap (B.restrictScalars ℝ)) hpow_pull
    have hleft (θ : E [⋀^Fin (2 * n)]→L[ℝ] ℝ) :
        (θ.compContinuousLinearMap (A.restrictScalars ℝ)).compContinuousLinearMap
          (B.restrictScalars ℝ) = θ := by
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
      congr 1; funext i
      exact congrArg (fun L : E →L[ℝ] E ↦ L (v i)) hAB
    have hsmul (c : ℝ) (θ : E [⋀^Fin (2 * n)]→L[ℝ] ℝ) :
        (c • θ).compContinuousLinearMap (B.restrictScalars ℝ) =
          c • θ.compContinuousLinearMap (B.restrictScalars ℝ) := by ext v; rfl
    rw [hleft, hsmul, hleft] at hcomp
    exact hcomp
  have hdet_eq : (((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).det).re =
      ∏ i : Fin n, μ i := by
    have hdetP_ne : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit |>.ne_zero
    have hdet1 : (Pᵀ * hermMatrixOfForm b η₁ * P.map star).det = 1 := by rw [hP1, Matrix.det_one]
    have hdet2 : (Pᵀ * hermMatrixOfForm b η₂ * P.map star).det = ∏ i : Fin n, (μ i : ℂ) := by
      rw [hP2, Matrix.det_diagonal]
    have hdetPstar_ne : (P.map star).det ≠ 0 := by
      have h : (P.map star).det = star P.det := by
        simpa [Matrix.map_apply] using (RingHom.map_det (starRingEnd ℂ) P).symm
      rw [h]; exact star_ne_zero.mpr hdetP_ne
    have hdetH1_ne : (hermMatrixOfForm b η₁).det ≠ 0 := by
      intro h0
      simp [Matrix.det_mul, h0] at hdet1
    have hratio : ((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).det =
        ∏ i : Fin n, (μ i : ℂ) := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have h1' : P.det * (hermMatrixOfForm b η₁).det * (P.map star).det = 1 := by
        simpa [Matrix.det_mul, Matrix.det_transpose] using hdet1
      have h2' : P.det * (hermMatrixOfForm b η₂).det * (P.map star).det =
          ∏ i : Fin n, (μ i : ℂ) := by
        simpa [Matrix.det_mul, Matrix.det_transpose] using hdet2
      have hprod_ne : P.det * (P.map star).det ≠ 0 := mul_ne_zero hdetP_ne hdetPstar_ne
      apply mul_left_cancel₀ hprod_ne
      have h1'' : (P.det * (P.map star).det) * (hermMatrixOfForm b η₁).det = 1 := by
        linear_combination h1'
      have h2'' : (P.det * (P.map star).det) * (hermMatrixOfForm b η₂).det =
          ∏ i : Fin n, (μ i : ℂ) := by
        linear_combination h2'
      calc P.det * (P.map star).det * ((hermMatrixOfForm b η₁).det⁻¹ * (hermMatrixOfForm b η₂).det)
          = (P.det * (P.map star).det * (hermMatrixOfForm b η₂).det) *
              (hermMatrixOfForm b η₁).det⁻¹ := by ring
        _ = (∏ i : Fin n, (μ i : ℂ)) * (hermMatrixOfForm b η₁).det⁻¹ := by rw [h2'']
        _ = (∏ i : Fin n, (μ i : ℂ)) * (P.det * (P.map star).det) := by
              congr 1
              apply mul_right_cancel₀ hdetH1_ne
              rw [inv_mul_cancel₀ hdetH1_ne, h1'']
        _ = P.det * (P.map star).det * ∏ i : Fin n, (μ i : ℂ) := by ring
    rw [hratio, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hpow_eq, hdet_eq]

/-- The top wedge power of an `I`-invariant real two-form taming `I` is nonzero. -/
theorem wedgePow_ne_zero_of_tames {n : ℕ} [FiniteDimensional ℂ E] (b : Basis (Fin n) ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (htame : ∀ v, v ≠ 0 → 0 < η ![v, Complex.I • v]) :
    η.wedgePow n ≠ 0 := by
  have h := wedgePow_eq_det_smul b hinv htame (stdFormOfBasis_invariant b (fun _ ↦ 1))
  intro h0
  rw [h0, smul_zero] at h
  exact stdFormOfBasis_one_wedgePow_ne_zero b h

private lemma realWedge_two_right_comm {d : ℕ} (α : E [⋀^Fin d]→L[ℝ] ℝ)
    (η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ) :
    realWedge (realWedge α η₁) η₂ = realWedge (realWedge α η₂) η₁ := by
  ext v
  have hassoc := fun (a b : E [⋀^Fin 2]→L[ℝ] ℝ) ↦
    ContinuousAlternatingMap.pairedWedge_assoc
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (fun x y z ↦ by simp [mul_assoc]) α a b v
  rw [realWedge, realWedge, realWedge, realWedge, hassoc η₁ η₂, hassoc η₂ η₁]
  have hcomm : realWedge η₁ η₂ = realWedge η₂ η₁ := by
    ext u
    have hc := ContinuousAlternatingMap.pairedWedge_comm
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (fun x y ↦ by simp [mul_comm]) η₁ η₂ u
    have hcast : u ∘ Fin.cast (Nat.add_comm 2 2) = u := funext fun _ ↦ rfl
    rw [hcast] at hc
    simpa only [Nat.reduceMul, Even.neg_one_pow (by decide : Even 4), one_smul] using hc
  exact congrArg (fun θ ↦ realWedge α θ (v ∘ Fin.cast (Nat.add_assoc d 2 2).symm)) hcomm

private lemma hasDerivAt_realWedge {k l : ℕ}
    {Φ : ℝ → E [⋀^Fin k]→L[ℝ] ℝ} {Ψ : ℝ → E [⋀^Fin l]→L[ℝ] ℝ}
    {Φ' : E [⋀^Fin k]→L[ℝ] ℝ} {Ψ' : E [⋀^Fin l]→L[ℝ] ℝ} {t : ℝ}
    (hΦ : ∀ u, HasDerivAt (fun s ↦ Φ s u) (Φ' u) t)
    (hΨ : ∀ w, HasDerivAt (fun s ↦ Ψ s w) (Ψ' w) t)
    (v : Fin (k + l) → E) :
    HasDerivAt (fun s ↦ realWedge (Φ s) (Ψ s) v)
      (realWedge Φ' (Ψ t) v + realWedge (Φ t) Ψ' v) t := by
  have hrew (s : ℝ) : realWedge (Φ s) (Ψ s) v =
      (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) *
        ∑ σ : Equiv.Perm (Fin (k + l)), (Equiv.Perm.sign σ : ℝ) *
          (Φ s (fun i ↦ v (σ (Fin.castAdd l i))) * Ψ s (fun j ↦ v (σ (Fin.natAdd k j)))) := by
    rw [realWedge, ContinuousAlternatingMap.pairedWedge_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  have h1 : HasDerivAt (fun s ↦ realWedge (Φ s) (Ψ s) v)
      ((((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) *
        ∑ σ : Equiv.Perm (Fin (k + l)), (Equiv.Perm.sign σ : ℝ) *
          (Φ' (fun i ↦ v (σ (Fin.castAdd l i))) * Ψ t (fun j ↦ v (σ (Fin.natAdd k j))) +
            Φ t (fun i ↦ v (σ (Fin.castAdd l i))) * Ψ' (fun j ↦ v (σ (Fin.natAdd k j))))) t := by
    have hfun : (fun s ↦ realWedge (Φ s) (Ψ s) v) =
        fun s ↦ (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) *
          ∑ σ : Equiv.Perm (Fin (k + l)), (Equiv.Perm.sign σ : ℝ) *
            (Φ s (fun i ↦ v (σ (Fin.castAdd l i))) * Ψ s (fun j ↦ v (σ (Fin.natAdd k j)))) :=
      funext hrew
    rw [hfun]
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.const_mul _ ?_)
    exact (hΦ _).mul (hΨ _)
  refine h1.congr_deriv ?_
  rw [realWedge, realWedge, ContinuousAlternatingMap.pairedWedge_apply,
    ContinuousAlternatingMap.pairedWedge_apply, smul_eq_mul, smul_eq_mul, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, ContinuousLinearMap.mul_apply']
  ring

private lemma hasDerivAt_wedgePow_line (η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ (m : ℕ) (t : ℝ) (v : Fin (2 * (m + 1)) → E),
      HasDerivAt (fun s ↦ (η₁ + s • η₂).wedgePow (m + 1) v)
        (((m + 1 : ℕ) : ℝ) * realWedge ((η₁ + t • η₂).wedgePow m) η₂ v) t := by
  intro m
  induction m with
  | zero =>
    intro t v
    have hrew (s : ℝ) : (η₁ + s • η₂).wedgePow 1 v = η₁ v + s * η₂ v := by
      rw [ContinuousAlternatingMap.wedgePow_succ,
        ContinuousAlternatingMap.pairedWedge_apply_zero_left]
      simp only [ContinuousAlternatingMap.wedgePow_zero_apply, ContinuousLinearMap.mul_apply',
        one_mul, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      congr 1
    have hfun : (fun s ↦ (η₁ + s • η₂).wedgePow 1 v) = fun s ↦ η₁ v + s * η₂ v := funext hrew
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ η₁ v + s * η₂ v) (0 + 1 * η₂ v) t :=
      (hasDerivAt_const t (η₁ v)).fun_add ((hasDerivAt_id t).mul_const (η₂ v))
    refine hd.congr_deriv ?_
    rw [realWedge, ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    simp only [ContinuousAlternatingMap.wedgePow_zero_apply, ContinuousLinearMap.mul_apply',
      one_mul, Nat.cast_one, zero_add]
    congr 1
  | succ m ih =>
    intro t v
    have hstep : (fun s : ℝ ↦ (η₁ + s • η₂).wedgePow (m + 2) v) =
        fun s : ℝ ↦ realWedge ((η₁ + s • η₂).wedgePow (m + 1)) (η₁ + s • η₂) v :=
      funext fun s ↦ by rw [ContinuousAlternatingMap.wedgePow_succ]
    rw [hstep]
    have hη (w : Fin 2 → E) : HasDerivAt (fun s : ℝ ↦ (η₁ + s • η₂) w) (η₂ w) t := by
      have h : (fun s : ℝ ↦ (η₁ + s • η₂) w) = fun s ↦ η₁ w + s * η₂ w := funext fun s ↦ by simp
      rw [h]
      exact ((hasDerivAt_const t (η₁ w)).fun_add
        ((hasDerivAt_id t).mul_const (η₂ w))).congr_deriv (by ring)
    have hd := hasDerivAt_realWedge (Φ' := ((m + 1 : ℕ) : ℝ) •
        realWedge ((η₁ + t • η₂).wedgePow m) η₂) (Ψ' := η₂)
      (fun u ↦ by simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using ih t u)
      hη v
    refine hd.congr_deriv ?_
    have hcomm : realWedge (realWedge ((η₁ + t • η₂).wedgePow m) η₂) (η₁ + t • η₂) =
        realWedge ((η₁ + t • η₂).wedgePow (m + 1)) η₂ := by
      rw [ContinuousAlternatingMap.wedgePow_succ]
      exact realWedge_two_right_comm ((η₁ + t • η₂).wedgePow m) η₂ (η₁ + t • η₂)
    rw [realWedge, ContinuousAlternatingMap.pairedWedge_smul_left,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    change ((m + 1 : ℕ) : ℝ) * realWedge (realWedge ((η₁ + t • η₂).wedgePow m) η₂) (η₁ + t • η₂) v +
        realWedge ((η₁ + t • η₂).wedgePow (m + 1)) η₂ v = _
    rw [hcomm]; push_cast; ring

private lemma hasDerivAt_finset_prod_affine {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (μ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∏ i ∈ s, (1 + r * μ i))
      (∑ i ∈ s, μ i * ∏ j ∈ s.erase i, (1 + t * μ j)) t := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
    have hfun : (fun r : ℝ ↦ ∏ i ∈ insert a s, (1 + r * μ i)) =
        fun r ↦ (1 + r * μ a) * ∏ i ∈ s, (1 + r * μ i) :=
      funext fun r ↦ Finset.prod_insert ha
    rw [hfun]
    have ha' : HasDerivAt (fun r : ℝ ↦ 1 + r * μ a) (μ a) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add
        ((hasDerivAt_id t).mul_const (μ a))).congr_deriv (by ring)
    refine (ha'.mul ih).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

/-- Simultaneous congruence diagonalization together with the induced trace and polynomial
wedge-power line formulas for `(η₁ + s • η₂)^n`. -/
private lemma simultaneous_diag_line_and_trace {n : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin n) ℂ E) {η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h1_inv : ∀ u v, η₁ ![Complex.I • u, Complex.I • v] = η₁ ![u, v])
    (h1_tame : ∀ v, v ≠ 0 → 0 < η₁ ![v, Complex.I • v])
    (h2_inv : ∀ u v, η₂ ![Complex.I • u, Complex.I • v] = η₂ ![u, v]) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ),
      IsUnit P ∧ IsUnit (P.map star) ∧
      Pᵀ * hermMatrixOfForm b η₁ * P.map star = 1 ∧
      Pᵀ * hermMatrixOfForm b η₂ * P.map star = Matrix.diagonal (fun i ↦ (μ i : ℂ)) ∧
      (((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).trace).re = ∑ i, μ i ∧
      ∀ s : ℝ, (η₁ + s • η₂).wedgePow n = (∏ i : Fin n, (1 + s * μ i)) • η₁.wedgePow n := by
  have h1_pos : (hermMatrixOfForm b η₁).PosDef := hermMatrixOfForm_posDef b h1_inv h1_tame
  have h2_herm : (hermMatrixOfForm b η₂).IsHermitian := hermMatrixOfForm_isHermitian b h2_inv
  obtain ⟨P, μ, hP_unit, hP1, hP2⟩ := exists_simultaneous_diag h1_pos h2_herm
  have hP_det_ne : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit |>.ne_zero
  have hPT_unit : IsUnit Pᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hPstar_unit : IsUnit (P.map star) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have h : (P.map star).det = star P.det := by
      simpa [Matrix.map_apply] using (RingHom.map_det (starRingEnd ℂ) P).symm
    rw [h]; exact star_ne_zero.mpr hP_det_ne
  have hPT_inv_l : (Pᵀ)⁻¹ * Pᵀ = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPT_unit)
  have hPT_inv_r : Pᵀ * (Pᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPT_unit)
  have hPs_inv_l : (P.map star)⁻¹ * P.map star = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPstar_unit)
  have hPs_inv_r : P.map star * (P.map star)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPstar_unit)
  have hH1_right : hermMatrixOfForm b η₁ * (P.map star * Pᵀ) = 1 := by
    calc hermMatrixOfForm b η₁ * (P.map star * Pᵀ)
        = ((Pᵀ)⁻¹ * Pᵀ) * hermMatrixOfForm b η₁ * (P.map star * Pᵀ) := by
            rw [hPT_inv_l, Matrix.one_mul]
      _ = (Pᵀ)⁻¹ * (Pᵀ * hermMatrixOfForm b η₁ * P.map star) * Pᵀ := by simp [Matrix.mul_assoc]
      _ = (Pᵀ)⁻¹ * Pᵀ := by rw [hP1, Matrix.mul_one]
      _ = 1 := hPT_inv_l
  have hH1_left : (P.map star * Pᵀ) * hermMatrixOfForm b η₁ = 1 := by
    calc (P.map star * Pᵀ) * hermMatrixOfForm b η₁
        = (P.map star * Pᵀ) * hermMatrixOfForm b η₁ * (P.map star * (P.map star)⁻¹) := by
            rw [hPs_inv_r, Matrix.mul_one]
      _ = P.map star * (Pᵀ * hermMatrixOfForm b η₁ * P.map star) * (P.map star)⁻¹ := by
            simp [Matrix.mul_assoc]
      _ = P.map star * (P.map star)⁻¹ := by rw [hP1, Matrix.mul_one]
      _ = 1 := hPs_inv_r
  have hH1_inv : (hermMatrixOfForm b η₁)⁻¹ = P.map star * Pᵀ := Matrix.inv_eq_right_inv hH1_right
  have htr : (((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).trace).re = ∑ i, μ i := by
    have htrC : ((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).trace = ∑ i, (μ i : ℂ) := by
      rw [hH1_inv, Matrix.mul_assoc, Matrix.trace_mul_comm, hP2, Matrix.trace_diagonal]
    rw [htrC, ← Complex.ofReal_sum, Complex.ofReal_re]
  refine ⟨P, μ, hP_unit, hPstar_unit, hP1, hP2, htr, fun s ↦ ?_⟩
  have hsinv : ∀ u v, (η₁ + s • η₂) ![Complex.I • u, Complex.I • v] = (η₁ + s • η₂) ![u, v] :=
    fun u v ↦ by simp [h1_inv, h2_inv]
  rw [wedgePow_eq_det_smul b h1_inv h1_tame hsinv]
  congr 1
  have hH : hermMatrixOfForm b (η₁ + s • η₂) =
      hermMatrixOfForm b η₁ + (s : ℂ) • hermMatrixOfForm b η₂ := by simp
  have hprod : ((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b (η₁ + s • η₂)).det =
      ∏ i : Fin n, ((1 + s * μ i : ℝ) : ℂ) := by
    rw [hH, hH1_inv, Matrix.mul_add, Matrix.mul_smul, hH1_left]
    have hconj : (P.map star)⁻¹ *
        (1 + (s : ℂ) • (P.map star * Pᵀ * hermMatrixOfForm b η₂)) * P.map star =
        Matrix.diagonal fun i ↦ ((1 + s * μ i : ℝ) : ℂ) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hPs_inv_l, Matrix.mul_smul,
        Matrix.smul_mul]
      have hterm : (P.map star)⁻¹ * (P.map star * Pᵀ * hermMatrixOfForm b η₂) * P.map star =
          Matrix.diagonal fun i ↦ (μ i : ℂ) := by
        rw [← hP2]
        calc (P.map star)⁻¹ * (P.map star * Pᵀ * hermMatrixOfForm b η₂) * P.map star
            = ((P.map star)⁻¹ * P.map star) * (Pᵀ * hermMatrixOfForm b η₂ * P.map star) := by
                simp [Matrix.mul_assoc]
          _ = Pᵀ * hermMatrixOfForm b η₂ * P.map star := by rw [hPs_inv_l, Matrix.one_mul]
      rw [hterm]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hdet_conj := congrArg Matrix.det hconj
    rw [Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv'] at hdet_conj
    have hdet_ne : (P.map star).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp hPstar_unit |>.ne_zero
    have hcancel : (P.map star).det⁻¹ *
        (1 + (s : ℂ) • (P.map star * Pᵀ * hermMatrixOfForm b η₂)).det * (P.map star).det =
        (1 + (s : ℂ) • (P.map star * Pᵀ * hermMatrixOfForm b η₂)).det := by
      field_simp [hdet_ne]
    rw [← hcancel, hdet_conj]
  rw [hprod, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- **Pointwise Kähler trace formula**: in complex dimension `n = k + 1`,
`(k + 1) • (η₁^k ∧ η₂) = Re(tr(H₁⁻¹ H₂)) • η₁^{k+1}`. -/
theorem pairedWedge_wedgePow_eq_trace_smul {k : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin (k + 1)) ℂ E) {η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h1_inv : ∀ u v, η₁ ![Complex.I • u, Complex.I • v] = η₁ ![u, v])
    (h1_tame : ∀ v, v ≠ 0 → 0 < η₁ ![v, Complex.I • v])
    (h2_inv : ∀ u v, η₂ ![Complex.I • u, Complex.I • v] = η₂ ![u, v]) :
    ((k + 1 : ℕ) : ℝ) • realWedge (η₁.wedgePow k) η₂ =
      (((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).trace).re • η₁.wedgePow (k + 1) := by
  obtain ⟨_, μ, _, _, _, _, htr, hline⟩ :=
    simultaneous_diag_line_and_trace b h1_inv h1_tame h2_inv
  ext v
  have hd1 := hasDerivAt_wedgePow_line η₁ η₂ k 0 v
  simp only [zero_smul, add_zero] at hd1
  have hd2 : HasDerivAt (fun s : ℝ ↦ (η₁ + s • η₂).wedgePow (k + 1) v)
      ((∑ i : Fin (k + 1), μ i) * η₁.wedgePow (k + 1) v) 0 := by
    have hfun : (fun s : ℝ ↦ (η₁ + s • η₂).wedgePow (k + 1) v) =
        fun s ↦ (∏ i : Fin (k + 1), (1 + s * μ i)) * η₁.wedgePow (k + 1) v :=
      funext fun s ↦ by rw [hline s, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [hfun]
    simpa using (hasDerivAt_finset_prod_affine Finset.univ μ 0).mul_const (η₁.wedgePow (k + 1) v)
  have heq := hd1.unique hd2
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, htr]
  exact heq

/-- **Pointwise primitive Hodge-Riemann quadratic ratio**: in complex dimension `n = k + 2`,
if `η₁` is `I`-invariant and tames `I` and `η₂` is `I`-invariant, then there exists a real scalar
`c` such that `((k + 2) * (k + 1)) • ((η₁^k ∧ η₂) ∧ η₂) = c • η₁^{k+2}`; furthermore, whenever
`Re(tr(H₁⁻¹ H₂)) = 0`, we have `c ≤ 0` and `c = 0 ↔ η₂ = 0`. -/
theorem pairedWedge_pairedWedge_wedgePow_eq_smul {k : ℕ} [FiniteDimensional ℂ E]
    (b : Basis (Fin (k + 2)) ℂ E) {η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h1_inv : ∀ u v, η₁ ![Complex.I • u, Complex.I • v] = η₁ ![u, v])
    (h1_tame : ∀ v, v ≠ 0 → 0 < η₁ ![v, Complex.I • v])
    (h2_inv : ∀ u v, η₂ ![Complex.I • u, Complex.I • v] = η₂ ![u, v]) :
    ∃ c : ℝ,
      (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) • realWedge (realWedge (η₁.wedgePow k) η₂) η₂ =
        c • η₁.wedgePow (k + 2) ∧
      ((((hermMatrixOfForm b η₁)⁻¹ * hermMatrixOfForm b η₂).trace).re = 0 →
        c ≤ 0 ∧ (c = 0 ↔ η₂ = 0)) := by
  obtain ⟨P, μ, hP_unit, hPstar_unit, _, hP2, htr, hline⟩ :=
    simultaneous_diag_line_and_trace b h1_inv h1_tame h2_inv
  have hfirst (s : ℝ) (v : Fin (2 * (k + 2)) → E) :
      ((k + 2 : ℕ) : ℝ) * realWedge ((η₁ + s • η₂).wedgePow (k + 1)) η₂ v =
        (∑ i : Fin (k + 2), μ i * ∏ j ∈ Finset.univ.erase i, (1 + s * μ j)) *
          η₁.wedgePow (k + 2) v := by
    have hd1 := hasDerivAt_wedgePow_line η₁ η₂ (k + 1) s v
    have hd2 : HasDerivAt (fun r : ℝ ↦ (η₁ + r • η₂).wedgePow (k + 2) v)
        ((∑ i : Fin (k + 2), μ i * ∏ j ∈ Finset.univ.erase i, (1 + s * μ j)) *
          η₁.wedgePow (k + 2) v) s := by
      have hfun : (fun r : ℝ ↦ (η₁ + r • η₂).wedgePow (k + 2) v) =
          fun r ↦ (∏ i : Fin (k + 2), (1 + r * μ i)) * η₁.wedgePow (k + 2) v :=
        funext fun r ↦ by rw [hline r, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [hfun]
      exact (hasDerivAt_finset_prod_affine Finset.univ μ s).mul_const (η₁.wedgePow (k + 2) v)
    exact hd1.unique hd2
  refine ⟨∑ i : Fin (k + 2), μ i * ∑ j ∈ Finset.univ.erase i, μ j, ?_, ?_⟩
  · ext v
    have hdL : HasDerivAt
        (fun s : ℝ ↦ ((k + 2 : ℕ) : ℝ) * realWedge ((η₁ + s • η₂).wedgePow (k + 1)) η₂ v)
        (((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) *
          realWedge (realWedge (η₁.wedgePow k) η₂) η₂ v)) 0 := by
      have h0 := hasDerivAt_realWedge
        (Φ := fun s ↦ (η₁ + s • η₂).wedgePow (k + 1)) (Ψ := fun _ ↦ η₂)
        (Φ' := ((k + 1 : ℕ) : ℝ) • realWedge (η₁.wedgePow k) η₂) (Ψ' := 0) (t := 0)
        (fun u ↦ by
          simpa only [zero_smul, add_zero, ContinuousAlternatingMap.smul_apply, smul_eq_mul] using
            hasDerivAt_wedgePow_line η₁ η₂ k 0 u)
        (fun w ↦ hasDerivAt_const 0 (η₂ w)) v
      refine (h0.const_mul ((k + 2 : ℕ) : ℝ)).congr_deriv ?_
      simp only [realWedge, ContinuousAlternatingMap.pairedWedge_zero_right,
        ContinuousAlternatingMap.pairedWedge_smul_left, ContinuousAlternatingMap.coe_zero,
        Pi.zero_apply, add_zero, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hdR : HasDerivAt
        (fun s : ℝ ↦ ((k + 2 : ℕ) : ℝ) * realWedge ((η₁ + s • η₂).wedgePow (k + 1)) η₂ v)
        ((∑ i : Fin (k + 2), μ i * ∑ j ∈ Finset.univ.erase i, μ j) *
          η₁.wedgePow (k + 2) v) 0 := by
      have hfun : (fun s : ℝ ↦ ((k + 2 : ℕ) : ℝ) *
            realWedge ((η₁ + s • η₂).wedgePow (k + 1)) η₂ v) =
          fun s ↦ (∑ i : Fin (k + 2), μ i * ∏ j ∈ Finset.univ.erase i, (1 + s * μ j)) *
            η₁.wedgePow (k + 2) v := funext fun s ↦ hfirst s v
      rw [hfun]
      have hsum : HasDerivAt
          (fun s : ℝ ↦ ∑ i : Fin (k + 2), μ i * ∏ j ∈ Finset.univ.erase i, (1 + s * μ j))
          (∑ i : Fin (k + 2), μ i * ∑ j ∈ Finset.univ.erase i, μ j) 0 := by
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        simpa using (hasDerivAt_finset_prod_affine (Finset.univ.erase i) μ 0).const_mul (μ i)
      exact hsum.mul_const (η₁.wedgePow (k + 2) v)
    have heq := hdL.unique hdR
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    linarith
  · intro htr0
    rw [htr] at htr0
    have hsum_eq : ∑ i : Fin (k + 2), μ i * ∑ j ∈ Finset.univ.erase i, μ j =
        -(∑ i : Fin (k + 2), (μ i) ^ 2) := by
      have hterm (i : Fin (k + 2)) :
          μ i * ∑ j ∈ Finset.univ.erase i, μ j = -(μ i) ^ 2 := by
        have hadd := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i)
        rw [htr0] at hadd
        have hsub : ∑ j ∈ Finset.univ.erase i, μ j = -μ i := by linarith
        rw [hsub]; ring
      simp_rw [hterm, Finset.sum_neg_distrib]
    rw [hsum_eq]
    refine ⟨neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ sq_nonneg (μ i)), ?_⟩
    rw [neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (μ i))]
    constructor
    · intro hμ0
      have hdiag0 : Matrix.diagonal (fun i : Fin (k + 2) ↦ (μ i : ℂ)) = 0 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          have h0 : μ i = 0 := sq_eq_zero_iff.mp (hμ0 i (Finset.mem_univ i))
          simp [h0]
        · simp [hij]
      rw [hdiag0] at hP2
      have hH2_zero : hermMatrixOfForm b η₂ = 0 := by
        have hPinv : (Pᵀ)⁻¹ * Pᵀ = 1 :=
          Matrix.nonsing_inv_mul _ (by
            rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det P).mp hP_unit)
        have hPsinv : P.map star * (P.map star)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPstar_unit)
        calc hermMatrixOfForm b η₂
            = ((Pᵀ)⁻¹ * Pᵀ) * hermMatrixOfForm b η₂ * (P.map star * (P.map star)⁻¹) := by
                rw [hPinv, hPsinv, Matrix.one_mul, Matrix.mul_one]
          _ = (Pᵀ)⁻¹ * (Pᵀ * hermMatrixOfForm b η₂ * P.map star) * (P.map star)⁻¹ := by
                simp [Matrix.mul_assoc]
          _ = 0 := by rw [hP2, Matrix.mul_zero, Matrix.zero_mul]
      exact eq_of_hermMatrixOfForm_eq b h2_inv (fun _ _ ↦ by simp) (by
        rw [hH2_zero]; ext i j; simp [hermMatrixOfForm_apply])
    · intro hη0 i _
      have hH2_zero : hermMatrixOfForm b η₂ = 0 := by
        rw [hη0]; ext a c; simp [hermMatrixOfForm_apply]
      rw [hH2_zero, Matrix.mul_zero, Matrix.zero_mul] at hP2
      have hii := congrArg (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ ↦ M i i) hP2
      simp only [Matrix.zero_apply, Matrix.diagonal_apply_eq] at hii
      have hμi : μ i = 0 := by exact_mod_cast hii.symm
      simp [hμi]

end WedgePowerRatios

/-! ### Part 2: Holomorphic charts, `chartHerm`, and `i∂∂̄` -/

section HolomorphicCharts

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On a complex manifold, the inverse preferred chart `(extChartAt 𝓘(ℝ, E) x₀).symm` has
complex-linear differential at every point of its target. -/
theorem holoChart_mfderiv_symm_smul_I (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z (Complex.I • v) =
      SmoothAlmostComplexStructure.ofComplexManifold E M ((extChartAt 𝓘(ℝ, E) x₀).symm z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z v) := by
  have hzC : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target := hz
  have hmd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := (1 : ℕ∞)) x₀ z hzC).mdifferentiableWithinAt
      one_ne_zero |>.mdifferentiableAt ((isOpen_extChartAt_target x₀).mem_nhds hzC)
  have hp := (isPseudoholomorphicAt_ofComplexManifold_iff (E := E) (E' := E) (M := E)
    (N := M)).mpr hmd
  have h := hp.mfderiv_apply_commute v
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
  exact h

theorem tangentCoordChange_smul_I {x₀ y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source)
    (v : E) :
    tangentCoordChange 𝓘(ℝ, E) x₀ y y (Complex.I • v) =
      Complex.I • tangentCoordChange 𝓘(ℝ, E) x₀ y y v := by
  let T : E → E := extChartAt 𝓘(ℂ, E) y ∘ (extChartAt 𝓘(ℂ, E) x₀).symm
  let z : E := extChartAt 𝓘(ℂ, E) x₀ y
  have hT_cd : ContDiffWithinAt ℂ ∞ T (range 𝓘(ℂ, E)) z :=
    contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, E)) y x₀ (by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      refine ⟨(extChartAt 𝓘(ℂ, E) x₀).map_source hy, ?_⟩
      change (extChartAt 𝓘(ℂ, E) x₀).symm (extChartAt 𝓘(ℂ, E) x₀ y) ∈ (extChartAt 𝓘(ℂ, E) y).source
      rw [(extChartAt 𝓘(ℂ, E) x₀).left_inv hy]
      exact mem_extChartAt_source y)
  have hT_diff : DifferentiableAt ℂ T z := by
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hT_cd
    exact hT_cd.differentiableAt (by simp)
  have hfd : fderivWithin ℝ T (range 𝓘(ℝ, E)) z = (fderiv ℂ T z).restrictScalars ℝ := by
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    exact (hT_diff.hasFDerivAt.restrictScalars ℝ).fderiv
  change fderivWithin ℝ T (range 𝓘(ℝ, E)) z (Complex.I • v) =
    Complex.I • fderivWithin ℝ T (range 𝓘(ℝ, E)) z v
  rw [hfd]
  exact (fderiv ℂ T z).map_smul Complex.I v

private lemma eval_I_smul_of_invariant {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x : M) (u v : E) :
    (η.1 x) ![Complex.I • u, Complex.I • v] = (η.1 x) ![u, v] := by
  have h := SmoothTwoForm.invariant_iff.mp hinv x u v
  have hL : η.eval₂ x (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
      (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      (η.1 x) ![Complex.I • u, Complex.I • v] := by
    rw [SmoothBundleForm.eval₂_apply η x]
    congr 1; ext i; fin_cases i
    · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x u
    · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v
  exact hL.symm.trans (h.trans (SmoothBundleForm.eval₂_apply η x u v))

private lemma eval_I_smul_pos_of_tames {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (htame : η.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x : M) {v : E} (hv : v ≠ 0) :
    0 < (η.1 x) ![v, Complex.I • v] := by
  let v' : TangentSpace 𝓘(ℝ, E) x := v
  have h := SmoothTwoForm.tames_iff.mp htame x v' hv
  have hL : η.eval₂ x v' (SmoothAlmostComplexStructure.ofComplexManifold E M x v') =
      (η.1 x) ![v, Complex.I • v] := by
    rw [SmoothBundleForm.eval₂_apply η x]
    congr 1; ext i; fin_cases i
    · rfl
    · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v
  exact hL ▸ h

/-- The coordinate expression of a `J_M`-invariant smooth two-form is `I`-invariant throughout the
chart target. -/
theorem inChartAt_invariant {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (u v : E) :
    RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z ![Complex.I • u, Complex.I • v] =
      RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z ![u, v] := by
  let y := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
  have hz_eq : extChartAt 𝓘(ℝ, E) x₀ y = z := (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
  rw [← hz_eq, RoughForm.inChartAt_chart_apply _ x₀ hy, RoughForm.inChartAt_chart_apply _ x₀ hy]
  have h1 : (fun i : Fin 2 ↦ tangentCoordChange 𝓘(ℝ, E) x₀ y y (![Complex.I • u, Complex.I • v] i))
      = ![Complex.I • tangentCoordChange 𝓘(ℝ, E) x₀ y y u,
          Complex.I • tangentCoordChange 𝓘(ℝ, E) x₀ y y v] := by
    ext i; fin_cases i
    · exact tangentCoordChange_smul_I hy u
    · exact tangentCoordChange_smul_I hy v
  have h2 : (fun i : Fin 2 ↦ tangentCoordChange 𝓘(ℝ, E) x₀ y y (![u, v] i)) =
      ![tangentCoordChange 𝓘(ℝ, E) x₀ y y u, tangentCoordChange 𝓘(ℝ, E) x₀ y y v] := by
    ext i; fin_cases i <;> rfl
  rw [h1, h2]
  exact eval_I_smul_of_invariant hinv y _ _

/-- The coordinate expression of a smooth two-form taming `J_M` tames `I` throughout the chart
target. -/
theorem inChartAt_tames {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (htame : η.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) {v : E} (hv : v ≠ 0) :
    0 < RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z ![v, Complex.I • v] := by
  let y := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
  have hz_eq : extChartAt 𝓘(ℝ, E) x₀ y = z := (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
  rw [← hz_eq, RoughForm.inChartAt_chart_apply _ x₀ hy]
  have hpair : (fun i : Fin 2 ↦ tangentCoordChange 𝓘(ℝ, E) x₀ y y (![v, Complex.I • v] i)) =
      ![tangentCoordChange 𝓘(ℝ, E) x₀ y y v,
        Complex.I • tangentCoordChange 𝓘(ℝ, E) x₀ y y v] := by
    ext i; fin_cases i
    · rfl
    · exact tangentCoordChange_smul_I hy v
  rw [hpair]
  have hne : tangentCoordChange 𝓘(ℝ, E) x₀ y y v ≠ 0 := by
    intro h0
    apply hv
    have hinv := congrArg (tangentCoordChange 𝓘(ℝ, E) y x₀ y) h0
    rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩,
      tangentCoordChange_self hy, map_zero] at hinv
    exact hinv
  exact eval_I_smul_pos_of_tames htame y hne

/-- The Hermitian matrix `H_{α β}(z)` of a smooth real two-form `η` in the preferred chart at `x₀`
with respect to a complex basis `b` of `E`. -/
def chartHerm {ι : Type*} (b : Basis ι ℂ E) (η : SmoothTwoForm 𝓘(ℝ, E) M) (x₀ : M) (z : E) :
    Matrix ι ι ℂ :=
  hermMatrixOfForm b (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z)

theorem chartHerm_def {ι : Type*} (b : Basis ι ℂ E) (η : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (z : E) :
    chartHerm b η x₀ z = hermMatrixOfForm b (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z) := rfl

theorem chartHerm_self {ι : Type*} (b : Basis ι ℂ E) (η : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    chartHerm b η x (extChartAt 𝓘(ℝ, E) x x) = hermMatrixOfForm b (η.1 x) := by
  rw [chartHerm_def, RoughForm.inChartAt_extChartAt_self]

theorem chartHerm_apply {ι : Type*} (b : Basis ι ℂ E) (η : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (z : E) (α β : ι) :
    chartHerm b η x₀ z α β =
      (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z ![b α, Complex.I • b β] : ℂ) -
        Complex.I * (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z ![b α, b β] : ℂ) := rfl

@[simp]
theorem chartHerm_add {ι : Type*} (b : Basis ι ℂ E) (η₁ η₂ : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (z : E) :
    chartHerm b (η₁ + η₂) x₀ z = chartHerm b η₁ x₀ z + chartHerm b η₂ x₀ z := by
  change hermMatrixOfForm b (RoughForm.inChartAt (I := 𝓘(ℝ, E)) (η₁.1 + η₂.1) x₀ z) = _
  rw [RoughForm.inChartAt_add, Pi.add_apply, hermMatrixOfForm_add]
  rfl

@[simp]
theorem chartHerm_sub {ι : Type*} (b : Basis ι ℂ E) (η₁ η₂ : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (z : E) :
    chartHerm b (η₁ - η₂) x₀ z = chartHerm b η₁ x₀ z - chartHerm b η₂ x₀ z := by
  change hermMatrixOfForm b (RoughForm.inChartAt (I := 𝓘(ℝ, E)) (η₁.1 - η₂.1) x₀ z) = _
  rw [RoughForm.inChartAt_sub, Pi.sub_apply, hermMatrixOfForm_sub]
  rfl

@[simp]
theorem chartHerm_smul {ι : Type*} (b : Basis ι ℂ E) (c : ℝ) (η : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (z : E) :
    chartHerm b (c • η) x₀ z = (c : ℂ) • chartHerm b η x₀ z := by
  change hermMatrixOfForm b (RoughForm.inChartAt (I := 𝓘(ℝ, E)) (c • η.1) x₀ z) = _
  rw [RoughForm.inChartAt_smul, Pi.smul_apply, hermMatrixOfForm_smul]
  rfl

theorem chartHerm_isHermitian {ι : Type*} (b : Basis ι ℂ E) {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    (chartHerm b η x₀ z).IsHermitian :=
  hermMatrixOfForm_isHermitian b (inChartAt_invariant hinv x₀ hz)

theorem chartHerm_posDef [FiniteDimensional ℂ E] {ι : Type*} [Finite ι] (b : Basis ι ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    (chartHerm b σ x₀ z).PosDef :=
  hermMatrixOfForm_posDef b (inChartAt_invariant hσ.invariant x₀ hz)
    (fun _ hv ↦ inChartAt_tames hσ.tames x₀ hz hv)

/-- Each entry of `chartHerm b η x₀` is smooth on the chart target. -/
theorem contDiffOn_chartHerm_entry {ι : Type*} (b : Basis ι ℂ E) (η : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (α β : ι) :
    ContDiffOn ℝ ∞ (fun z ↦ chartHerm b η x₀ z α β) (extChartAt 𝓘(ℝ, E) x₀).target := by
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hform : ContDiffOn ℝ ∞ (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    have h := η.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
    rwa [(isOpen_extChartAt_target x₀).interior_eq] at h
  have hev (v : Fin 2 → E) :
      ContDiffOn ℝ ∞ (fun z ↦ (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z v : ℂ))
        (extChartAt 𝓘(ℝ, E) x₀).target := by
    let ev : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ v).comp
        (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (ev.contDiff.comp_contDiffOn hform)
  exact (hev ![b α, Complex.I • b β]).sub (contDiffOn_const.mul (hev ![b α, b β]))

/-- Holomorphic coordinate-change law for `chartHerm`: on a chart overlap,
`H^{(x₀)}(z) = Pᵀ H^{(x₁)}(T(z)) conj(P)` where `P` is the invertible complex Jacobian matrix of
the holomorphic transition map `T = extChartAt x₁ ∘ (extChartAt x₀).symm`. -/
theorem chartHerm_coordChange {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E)
    {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hx₁ : (extChartAt 𝓘(ℝ, E) x₀).symm z ∈ (extChartAt 𝓘(ℝ, E) x₁).source) :
    let J := fderiv ℂ (extChartAt 𝓘(ℂ, E) x₁ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z
    let P := LinearMap.toMatrix b b J.toLinearMap
    chartHerm b η x₀ z =
      Pᵀ * chartHerm b η x₁ (extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z)) *
        P.map star ∧ IsUnit P := by
  let T : E → E := extChartAt 𝓘(ℂ, E) x₁ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm
  let S : E → E := extChartAt 𝓘(ℂ, E) x₀ ∘ (extChartAt 𝓘(ℂ, E) x₁).symm
  let w : E := extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z)
  have hw : w ∈ (extChartAt 𝓘(ℝ, E) x₁).target := (extChartAt 𝓘(ℝ, E) x₁).map_source hx₁
  have hT_cd : ContDiffWithinAt ℂ ∞ T (range 𝓘(ℂ, E)) z :=
    contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, E)) x₁ x₀
      (by rw [PartialEquiv.trans_source, PartialEquiv.symm_source]; exact ⟨hz, hx₁⟩)
  have hT_diff : DifferentiableAt ℂ T z := by
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hT_cd
    exact hT_cd.differentiableAt (by simp)
  have hS_cd : ContDiffWithinAt ℂ ∞ S (range 𝓘(ℂ, E)) w :=
    contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, E)) x₀ x₁ (by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      refine ⟨hw, ?_⟩
      change (extChartAt 𝓘(ℝ, E) x₁).symm w ∈ (extChartAt 𝓘(ℝ, E) x₀).source
      rw [(extChartAt 𝓘(ℝ, E) x₁).left_inv hx₁]
      exact (extChartAt 𝓘(ℝ, E) x₀).map_target hz)
  have hS_diff : DifferentiableAt ℂ S w := by
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hS_cd
    exact hS_cd.differentiableAt (by simp)
  have hfd_eq : fderivWithin ℝ T (range 𝓘(ℝ, E)) z = (fderiv ℂ T z).restrictScalars ℝ := by
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    exact (hT_diff.hasFDerivAt.restrictScalars ℝ).fderiv
  have hST : S ∘ T =ᶠ[𝓝 z] id := by
    have hpre : (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' (extChartAt 𝓘(ℝ, E) x₁).source ∈ 𝓝 z :=
      (continuousAt_extChartAt_symm'' hz).preimage_mem_nhds (extChartAt_source_mem_nhds' hx₁)
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz, hpre] with ζ hζ hζ₁
    change extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₁).symm
      (extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm ζ))) = ζ
    rw [(extChartAt 𝓘(ℝ, E) x₁).left_inv hζ₁, (extChartAt 𝓘(ℝ, E) x₀).right_inv hζ]
  have hcomp_id : (fderiv ℂ S w).comp (fderiv ℂ T z) = ContinuousLinearMap.id ℂ E := by
    have h1 := hS_diff.hasFDerivAt.comp z hT_diff.hasFDerivAt
    have h2 : HasFDerivAt (S ∘ T) (ContinuousLinearMap.id ℂ E) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq hST
    exact h1.unique h2
  have hunit : IsUnit (LinearMap.toMatrix b b (fderiv ℂ T z).toLinearMap) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hmul : LinearMap.toMatrix b b (fderiv ℂ S w).toLinearMap *
        LinearMap.toMatrix b b (fderiv ℂ T z).toLinearMap = 1 := by
      rw [← LinearMap.toMatrix_comp b b b]
      have hcomp_lm :
          (fderiv ℂ S w).toLinearMap.comp (fderiv ℂ T z).toLinearMap = LinearMap.id := by
        ext v; exact congrArg (fun L : E →L[ℂ] E ↦ L v) hcomp_id
      rw [hcomp_lm, LinearMap.toMatrix_id]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)
  refine ⟨?_, hunit⟩
  rw [chartHerm, RoughForm.inChartAt_eq_compContinuousLinearMap (I := 𝓘(ℝ, E)) η.1 hz hx₁]
  change hermMatrixOfForm b
      ((RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₁ w).compContinuousLinearMap
        (fderivWithin ℝ T (range 𝓘(ℝ, E)) z)) = _
  rw [hfd_eq, hermMatrixOfForm_compCLM b (inChartAt_invariant hinv x₁ hw) (fderiv ℂ T z)]
  rfl

/-- **Exact holomorphic-chart identity for `i∂∂̄`**: for every smooth real function `φ`,
`chartHerm b (realIDelDelBar E φ) x₀ z α β = 2 ∂_α ∂_{β̄} (φ ∘ extChartAt.symm)(z)`. -/
theorem chartHerm_realIDelDelBar {ι : Type*} (b : Basis ι ℂ E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (α β : ι) :
    chartHerm b (realIDelDelBar E φ) x₀ z α β =
      2 * wirtingerDel b α (wirtingerDelBar b β
        (fun y ↦ ((φ ((extChartAt 𝓘(ℝ, E) x₀).symm y) : ℝ) : ℂ))) z := by
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let f : E → ℝ := fun y ↦ φ ((extChartAt 𝓘(ℝ, E) x₀).symm y)
  have hf_cd : ContDiffOn ℝ ∞ f (extChartAt 𝓘(ℝ, E) x₀).target := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀).symm y :=
      (contMDiffOn_extChartAt_symm x₀ y hy).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f y := (φ.contMDiff _).comp y h1
    exact (contMDiffAt_iff_contDiffAt.mp h2).contDiffWithinAt
  have hf_at : ContDiffAt ℝ 2 f z :=
    ((hf_cd z hz).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)).of_le (by simp)
  have hhalf_eq (w : E) :
      (fun y ↦ RoughForm.inChartAt (I := 𝓘(ℝ, E)) (realHalfDC E φ).1 x₀ y (fun _ ↦ w)) =ᶠ[𝓝 z]
        fun y ↦ -(2 : ℝ)⁻¹ * fderiv ℝ f y (Complex.I • w) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with y hy
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := (1 : ℕ∞)) x₀ y hy).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt one_ne_zero
    have hmd_φ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ ((extChartAt 𝓘(ℝ, E) x₀).symm y) :=
      (φ.contMDiff _).mdifferentiableAt (by simp)
    have hchain : mvfderiv 𝓘(ℝ, E) φ ((extChartAt 𝓘(ℝ, E) x₀).symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y (Complex.I • w)) =
        fderiv ℝ f y (Complex.I • w) := by
      have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ))
        (f := (extChartAt 𝓘(ℝ, E) x₀).symm) (g := φ) y hmd_φ hmd_symm
      rw [mfderiv_eq_fderiv] at h
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (Complex.I • w)) h.symm
    rw [RoughForm.inChartAt_apply]
    have hvec : (fun _ : Fin 1 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) y w) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y w] := by
      ext i; fin_cases i; simp [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
    rw [hvec, realHalfDC_apply, ← holoChart_mfderiv_symm_smul_I x₀ hy w, hchain]
  have hhalf_diff :
      DifferentiableAt ℝ (RoughForm.inChartAt (I := 𝓘(ℝ, E)) (realHalfDC E φ).1 x₀) z := by
    have h := (realHalfDC E φ).isSmoothForm.contDiffOn_inChartAt_interior_target x₀
    rw [(isOpen_extChartAt_target x₀).interior_eq] at h
    exact ((h z hz).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt
      (by simp)
  have hddbar (u v : E) :
      RoughForm.inChartAt (I := 𝓘(ℝ, E)) (realIDelDelBar E φ).1 x₀ z ![u, v] =
        (2 : ℝ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z v (Complex.I • u) -
          fderiv ℝ (fderiv ℝ f) z u (Complex.I • v)) := by
    have hz_int : z ∈ interior (extChartAt 𝓘(ℝ, E) x₀).target := by
      rwa [(isOpen_extChartAt_target x₀).interior_eq]
    rw [realIDelDelBar_def, mextDerivₗ_apply,
      ((realHalfDC E φ).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀ hz_int,
      extDeriv_apply_pair_of_differentiableAt hhalf_diff]
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hderiv_apply (w dir : E) :
        fderiv ℝ (fun y ↦ RoughForm.inChartAt (I := 𝓘(ℝ, E)) (realHalfDC E φ).1 x₀ y (fun _ ↦ w))
            z dir =
          -(2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) z dir (Complex.I • w) := by
      have h1 : HasFDerivAt (fun y ↦ -(2 : ℝ)⁻¹ * fderiv ℝ f y (Complex.I • w))
          ((-(2 : ℝ)⁻¹) • ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • w)).comp
            (fderiv ℝ (fderiv ℝ f) z))) z :=
        ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • w)).hasFDerivAt.comp z
          hdf.hasFDerivAt).const_mul _
      rw [(h1.congr_of_eventuallyEq (hhalf_eq w)).fderiv]
      simp
    rw [hderiv_apply v u, hderiv_apply u v]; ring
  have hsym := hf_at.isSymmSndFDerivAt (by norm_num)
  have h1 := hddbar (b α) (Complex.I • b β)
  have h2 := hddbar (b α) (b β)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h1
  rw [chartHerm_apply, h1, h2, two_mul_wirtingerDel_wirtingerDelBar_ofReal b α β hf_at,
    hsym (Complex.I • b β) (Complex.I • b α), hsym (b α) (b β), hsym (b β) (Complex.I • b α)]
  push_cast; ring

end HolomorphicCharts

/-! ### Part 3: Global Monge–Ampère volume ratio `τ^n / σ^n` -/

namespace SmoothTwoForm.IsKahler

section MongeAmpereRatio

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}

omit [FiniteDimensional ℂ E] in
private lemma contDiffOn_finset_prod_complex {ι : Type*} (s : Finset ι)
    {f : ι → E → ℂ} {t : Set E} (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) t) :
    ContDiffOn ℝ ∞ (fun z ↦ ∏ i ∈ s, f i z) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | @insert a s ha ih =>
    have hfun : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma det_inv_mul_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₂ : Matrix ι ι ℂ} (h1 : H₁.PosDef) (h2 : H₂.PosDef) :
    0 < ((H₁⁻¹ * H₂).det).re ∧ ((H₁⁻¹ * H₂).det).im = 0 := by
  have h1_det_pos : 0 < H₁.det.re ∧ H₁.det.im = 0 := by
    have h := h1.det_pos
    exact ⟨(Complex.pos_iff.mp h).1, (Complex.pos_iff.mp h).2.symm⟩
  have h2_det_pos : 0 < H₂.det.re ∧ H₂.det.im = 0 := by
    have h := h2.det_pos
    exact ⟨(Complex.pos_iff.mp h).1, (Complex.pos_iff.mp h).2.symm⟩
  have h1_eq : H₁.det = (H₁.det.re : ℂ) := Complex.ext rfl (by simp [h1_det_pos.2])
  have h2_eq : H₂.det = (H₂.det.re : ℂ) := Complex.ext rfl (by simp [h2_det_pos.2])
  have hdet : (H₁⁻¹ * H₂).det = ((H₁.det.re⁻¹ * H₂.det.re : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    conv_lhs => rw [h1_eq, h2_eq]
    push_cast; ring
  rw [hdet, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_pos (inv_pos.mpr h1_det_pos.1) h2_det_pos.1, rfl⟩

/-- The chart-independent smooth Monge–Ampère ratio `((H_σ⁻¹ H_τ).det).re` at `z` in chart `x₀`. -/
private lemma det_chartHerm_ratio_eq_of_coordChange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hx₁ : (extChartAt 𝓘(ℝ, E) x₀).symm z ∈ (extChartAt 𝓘(ℝ, E) x₁).source) :
    ((chartHerm b σ x₀ z)⁻¹ * chartHerm b τ x₀ z).det =
      ((chartHerm b σ x₁ (extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z)))⁻¹ *
        chartHerm b τ x₁ (extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z))).det := by
  obtain ⟨hσc, hP_unit⟩ := chartHerm_coordChange b hσ.invariant hz hx₁
  obtain ⟨hτc, _⟩ := chartHerm_coordChange b hτ.invariant hz hx₁
  set P := LinearMap.toMatrix b b
    (fderiv ℂ (extChartAt 𝓘(ℂ, E) x₁ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z).toLinearMap
  have hP_ne : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit |>.ne_zero
  have hPs_ne : (P.map star).det ≠ 0 := by
    have h : (P.map star).det = star P.det := by
      simpa [Matrix.map_apply] using (RingHom.map_det (starRingEnd ℂ) P).symm
    rw [h]; exact star_ne_zero.mpr hP_ne
  rw [hσc, hτc]
  simp only [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose]
  field_simp [hP_ne, hPs_ne]

/-- The smooth strictly positive **Monge–Ampère volume ratio** `τ^n / σ^n` of two Kähler forms on a
complex manifold `M`. -/
def mongeAmpereRatio (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  let b := Module.finBasis ℂ E
  ⟨fun x ↦ (((chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ *
      chartHerm b τ x (extChartAt 𝓘(ℝ, E) x x)).det).re, by
    intro x₀
    let g : E → ℝ := fun z ↦ (((chartHerm b σ x₀ z)⁻¹ * chartHerm b τ x₀ z).det).re
    have hg_cd : ContDiffOn ℝ ∞ g (extChartAt 𝓘(ℝ, E) x₀).target := by
      intro z hz
      have hdet_cd (η : SmoothTwoForm 𝓘(ℝ, E) M) :
          ContDiffOn ℝ ∞ (fun y ↦ (chartHerm b η x₀ y).det) (extChartAt 𝓘(ℝ, E) x₀).target := by
        have hrew : (fun y ↦ (chartHerm b η x₀ y).det) =
            fun y ↦ ∑ p : Equiv.Perm (Fin (finrank ℂ E)),
              (Equiv.Perm.sign p : ℂ) * ∏ i, chartHerm b η x₀ y (p i) i := by
          funext y; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun p _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
        rw [hrew]
        exact ContDiffOn.sum fun p _ ↦ contDiffOn_const.mul
          (contDiffOn_finset_prod_complex Finset.univ fun i _ ↦
            contDiffOn_chartHerm_entry b η x₀ (p i) i)
      have hpos : (chartHerm b σ x₀ z).det ≠ 0 :=
        ((chartHerm_posDef b hσ x₀ hz).det_pos).ne'
      have hratio_cd : ContDiffWithinAt ℝ ∞
          (fun y ↦ ((chartHerm b σ x₀ y).det)⁻¹ * (chartHerm b τ x₀ y).det)
          (extChartAt 𝓘(ℝ, E) x₀).target z :=
        ((hdet_cd σ z hz).inv hpos).mul (hdet_cd τ z hz)
      have hre : ContDiffWithinAt ℝ ∞
          (fun y ↦ (((chartHerm b σ x₀ y).det)⁻¹ * (chartHerm b τ x₀ y).det).re)
          (extChartAt 𝓘(ℝ, E) x₀).target z :=
        Complex.reCLM.contDiff.contDiffAt.comp_contDiffWithinAt z hratio_cd
      exact hre.congr (fun y _ ↦ by
        simp [g, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']) (by
        simp [g, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'])
    have hg_at : ContDiffAt ℝ ∞ g (extChartAt 𝓘(ℝ, E) x₀ x₀) :=
      (hg_cd _ (mem_extChartAt_target x₀)).contDiffAt (extChartAt_target_mem_nhds x₀)
    have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x ↦ g (extChartAt 𝓘(ℝ, E) x₀ x)) x₀ :=
      (contMDiffAt_iff_contDiffAt.mpr hg_at).comp x₀ (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)))
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
    have heq := det_chartHerm_ratio_eq_of_coordChange b hσ hτ
      ((extChartAt 𝓘(ℝ, E) x₀).map_source hx) (by
        rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hx]; exact mem_extChartAt_source x)
    rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hx] at heq
    exact (congrArg Complex.re heq).symm⟩

/-- In any complex basis `b` and any preferred chart `x₀`, `mongeAmpereRatio hσ hτ` is given by
`Re(det(H_σ⁻¹ H_τ))`. -/
theorem mongeAmpereRatio_inChart {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E)
    (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    mongeAmpereRatio hσ hτ ((extChartAt 𝓘(ℝ, E) x₀).symm z) =
      (((chartHerm b σ x₀ z)⁻¹ * chartHerm b τ x₀ z).det).re := by
  let b₀ := Module.finBasis ℂ E
  let x := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hchart := det_chartHerm_ratio_eq_of_coordChange b₀ hσ hτ hz
    (mem_extChartAt_source x)
  have hbasis : (((chartHerm b₀ σ x₀ z)⁻¹ * chartHerm b₀ τ x₀ z).det).re =
      (((chartHerm b σ x₀ z)⁻¹ * chartHerm b τ x₀ z).det).re := by
    let e : ι ≃ Fin (finrank ℂ E) :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b])
    let b' : Basis (Fin (finrank ℂ E)) ℂ E := b.reindex e
    let A : E →L[ℂ] E := (b₀.equiv b' (Equiv.refl _)).toLinearMap.toContinuousLinearMap
    let P := LinearMap.toMatrix b₀ b₀ A.toLinearMap
    have hP_unit : IsUnit P := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hmul : LinearMap.toMatrix b₀ b₀
          (b₀.equiv b' (Equiv.refl _)).symm.toLinearMap * P = 1 := by
        rw [← LinearMap.toMatrix_comp b₀ b₀ b₀]
        have hcomp : (b₀.equiv b' (Equiv.refl _)).symm.toLinearMap.comp A.toLinearMap =
            LinearMap.id := by ext v; simp [A]
        rw [hcomp, LinearMap.toMatrix_id]
      have h := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h)
    have hA_eq (η : SmoothTwoForm 𝓘(ℝ, E) M)
        (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
        chartHerm b' η x₀ z = Pᵀ * chartHerm b₀ η x₀ z * P.map star := by
      have hpull : hermMatrixOfForm b' (RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z) =
          hermMatrixOfForm b₀ ((RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z).compContinuousLinearMap
            (A.restrictScalars ℝ)) := by
        ext α β
        rw [hermMatrixOfForm_apply, hermMatrixOfForm_apply]
        have hAb (γ : Fin (finrank ℂ E)) : A (b₀ γ) = b' γ := by simp [A]
        have h1 : ((RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z).compContinuousLinearMap
              (A.restrictScalars ℝ)) ![b₀ α, Complex.I • b₀ β] =
            RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z ![b' α, Complex.I • b' β] := by
          simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
            ContinuousLinearMap.coe_restrictScalars']
          congr 1; ext i; fin_cases i
          · simp [hAb]
          · simp [map_smul, hAb]
        have h2 : ((RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z).compContinuousLinearMap
              (A.restrictScalars ℝ)) ![b₀ α, b₀ β] =
            RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z ![b' α, b' β] := by
          simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
            ContinuousLinearMap.coe_restrictScalars']
          congr 1; ext i; fin_cases i <;> simp [hAb]
        rw [h1, h2]
      rw [chartHerm, hpull,
        hermMatrixOfForm_compCLM b₀ (TauCeti.inChartAt_invariant hinv x₀ hz) A]
      rfl
    have hP_ne : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit |>.ne_zero
    have hPs_ne : (P.map star).det ≠ 0 := by
      have h : (P.map star).det = star P.det := by
        simpa [Matrix.map_apply] using (RingHom.map_det (starRingEnd ℂ) P).symm
      rw [h]; exact star_ne_zero.mpr hP_ne
    have hdet_b' : ((chartHerm b' σ x₀ z)⁻¹ * chartHerm b' τ x₀ z).det =
        ((chartHerm b₀ σ x₀ z)⁻¹ * chartHerm b₀ τ x₀ z).det := by
      rw [hA_eq σ hσ.invariant, hA_eq τ hτ.invariant]
      simp only [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose]
      field_simp [hP_ne, hPs_ne]
    have hdet_reindex : ((chartHerm b' σ x₀ z)⁻¹ * chartHerm b' τ x₀ z).det =
        ((chartHerm b σ x₀ z)⁻¹ * chartHerm b τ x₀ z).det := by
      have hre (η : SmoothTwoForm 𝓘(ℝ, E) M) :
          chartHerm b' η x₀ z = Matrix.reindex e e (chartHerm b η x₀ z) := by
        ext α β; simp [chartHerm_apply, b']
      rw [hre σ, hre τ, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
        Matrix.det_nonsing_inv, Matrix.det_reindex_self, Matrix.det_reindex_self]
    exact congrArg Complex.re (hdet_b'.symm.trans hdet_reindex)
  change (((chartHerm b₀ σ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ *
      chartHerm b₀ τ x (extChartAt 𝓘(ℝ, E) x x)).det).re = _
  rw [← congrArg Complex.re hchart, hbasis]

theorem mongeAmpereRatio_pos (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (x : M) :
    0 < mongeAmpereRatio hσ hτ x := by
  let b := Module.finBasis ℂ E
  exact (det_inv_mul_pos_of_posDef (chartHerm_posDef b hσ x (mem_extChartAt_target x))
    (chartHerm_posDef b hτ x (mem_extChartAt_target x))).1

/-- Pointwise top-form identity `τ^n(x) = mongeAmpereRatio hσ hτ x • σ^n(x)`. -/
theorem wedgePow_eq_mongeAmpereRatio_smul (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (x : M) :
    (τ.wedgePow (finrank ℂ E)).1 x =
      mongeAmpereRatio hσ hτ x • (σ.wedgePow (finrank ℂ E)).1 x := by
  let b := Module.finBasis ℂ E
  rw [SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply]
  have h := wedgePow_eq_det_smul b (eval_I_smul_of_invariant hσ.invariant x)
    (fun v hv ↦ eval_I_smul_pos_of_tames hσ.tames x hv)
    (eval_I_smul_of_invariant hτ.invariant x)
  have hch (η : SmoothTwoForm 𝓘(ℝ, E) M) :
      chartHerm b η x (extChartAt 𝓘(ℝ, E) x x) = hermMatrixOfForm b (η.1 x) := by
    rw [chartHerm, RoughForm.inChartAt_extChartAt_self]
  change (τ.1 x).wedgePow (finrank ℂ E) =
    (((chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ *
      chartHerm b τ x (extChartAt 𝓘(ℝ, E) x x)).det).re • (σ.1 x).wedgePow (finrank ℂ E)
  rw [hch σ, hch τ]
  exact h

theorem mongeAmpereRatio_self (hσ : σ.IsKahlerForm E) :
    mongeAmpereRatio hσ hσ = ContMDiffMap.const 1 := by
  ext x
  let b := Module.finBasis ℂ E
  change (((chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ *
      chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x)).det).re = 1
  have hdet_ne : (chartHerm b σ x (extChartAt 𝓘(ℝ, E) x x)).det ≠ 0 :=
    ((chartHerm_posDef b hσ x (mem_extChartAt_target x)).det_pos).ne'
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.det_one, Complex.one_re]

end MongeAmpereRatio

end SmoothTwoForm.IsKahler

end TauCeti
