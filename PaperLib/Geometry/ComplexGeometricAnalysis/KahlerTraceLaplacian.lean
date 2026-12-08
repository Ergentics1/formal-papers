/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.YauZeroOrder

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coordinate Formulas and Normal-Coordinate Laplacians for `kahlerTrace`

This module establishes the local coordinate formula, biholomorphic invariance, positivity,
exact simultaneous-normal-coordinate Laplacian identity, and Yau's Cauchy–Schwarz lower bound
for `Δ_{g̃} (log tr_g g̃)` on a Kähler manifold.

## Main declarations

* `TauCeti.kahlerTrace_eq_trace_inv_hermMat_mul`: local complex coordinate formula
  `((kahlerTrace hσ α z : ℝ) : ℂ) = ((hermMat σ z)⁻¹ * hermMat α z).trace`.
* `TauCeti.kahlerTrace_mpullback_holo`: invariance of `kahlerTrace` under local biholomorphisms.
* `TauCeti.kahlerTrace_pos_of_isKahler`: positivity of `kahlerTrace hσ τ x` for Kähler forms.
* `TauCeti.kahlerTrace_self_eq_finrank`: `kahlerTrace hσ σ x = n`.
* `TauCeti.inv_hermMat_eq_diagonal_of_eq_diagonal`: inverse of a diagonal `hermMat`.
* `TauCeti.laplaceBeltrami_kahlerTrace_at_normal`: exact identity for `Δ_{τ₂} Q₂(0)` in
  simultaneous Kähler normal coordinates.
* `TauCeti.laplaceBeltrami_log_kahlerTrace_ge_at_normal`: Yau's Cauchy–Schwarz lower bound for
  `Δ_{τ₂} (log Q₂)(0)`.
-/

public section
noncomputable section

open Bundle Manifold Metric Filter Set Topology TopologicalSpace
open scoped ComplexOrder ContDiff RealInnerProductSpace Matrix BigOperators
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Coordinate and invariance formulas for `kahlerTrace` -/

section KahlerTraceCoordinates

private lemma ofComplexManifold_constVF {n : ℕ} {U : Opens (Fin n → ℂ)}
    (z : U) (v : Fin n → ℂ) :
    ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U).toEndomorphism z)
      (constVF v z) = constVF (Complex.I • v) z :=
  SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin n → ℂ) (M := U) z v

/-- In holomorphic coordinates `U ⊆ ℂⁿ`, `kahlerTrace hσ α z` equals the complex matrix trace
`((hermMat σ z)⁻¹ * hermMat α z).trace` (which is real since both factors are Hermitian). -/
theorem kahlerTrace_eq_trace_inv_hermMat_mul {n : ℕ} {U : Opens (Fin n → ℂ)}
    {σ α : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U} (hσ : σ.IsKahlerForm (Fin n → ℂ))
    (hα : α.Invariant (.ofComplexManifold (Fin n → ℂ) U)) (z : U) :
    ((kahlerTrace hσ α z : ℝ) : ℂ) = ((hermMat σ z)⁻¹ * hermMat α z).trace := by
  let _ := kahlerRiemannianBundle hσ
  have hH : (hermMat σ z).IsHermitian := hermMat_isHermitian hσ.invariant z
  have hpos : (hermMat σ z).PosDef := hermMat_posDef hσ z
  let lam := hH.eigenvalues
  have hlam_pos (j : Fin n) : 0 < lam j := hpos.eigenvalues_pos j
  let vCoord (j : Fin n) : Fin n → ℂ :=
    ((Real.sqrt (lam j))⁻¹ : ℝ) • (hH.eigenvectorBasis j : Fin n → ℂ)
  let vVec (j : Fin n) : TangentSpace 𝓘(ℝ, Fin n → ℂ) z := constVF (vCoord j) z
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :=
    kahlerTangentInnerProductSpace hσ z
  have : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :=
    kahlerTangent_finiteDimensional hσ z
  have hv_ortho : Orthonormal ℂ vVec := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [AlmostComplexStructure.complexInnerProductSpace_inner,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    change ((hσ.toContMDiffRiemannianMetric.inner z (vVec j) (vVec k) : ℂ) +
      Complex.I * (hσ.toContMDiffRiemannianMetric.inner z
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z (vVec j)) (vVec k) : ℂ)) = _
    rw [hσ.toContMDiffRiemannianMetric_inner, hσ.toContMDiffRiemannianMetric_inner,
      SmoothTwoForm.invariant_iff.mp hσ.invariant z (vVec j) (vVec k)]
    have hdot := dotProduct_star_hermMat_mulVec hσ.invariant z (vCoord j) (vCoord k)
    have hdot' :
        (σ.eval₂ z (vVec j)
            (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z (vVec k)) : ℂ) +
          Complex.I * (σ.eval₂ z (vVec j) (vVec k) : ℂ) =
        star (vCoord j) ⬝ᵥ (hermMat σ z *ᵥ vCoord k) := by
      dsimp only [vVec]
      rw [ofComplexManifold_constVF, constVF_apply, constVF_apply, constVF_apply, hdot]
    rw [hdot']
    simp only [vCoord, Complex.real_smul, star_smul, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, hH.mulVec_eigenvectorBasis k, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct,
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, mul_one, star_trivial, lam]
      have hsq : (Real.sqrt (hH.eigenvalues j) : ℂ) * (Real.sqrt (hH.eigenvalues j) : ℂ) =
          (hH.eigenvalues j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_pos j).le]
      have hne : (Real.sqrt (hH.eigenvalues j) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hlam_pos j)).ne'
      rw [← hsq]
      simp only [Complex.ofReal_inv]
      field_simp [hne]
    · simp [hjk]
  let e : OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hv_ortho (by
      have hfin : Module.finrank ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) = n := by
        have h1 : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
        have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) = 2 * n := by
          change Module.finrank ℝ (Fin n → ℂ) = 2 * n
          rw [_root_.finrank_real_of_complex, h1]
        have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :=
          AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
        have hmul : 2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) = 2 * n := by
          rw [← h2]; simpa [Complex.finrank_real_complex] using
            Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z)
        omega
      have hli := hv_ortho.linearIndependent
      have htop : Submodule.span ℂ (Set.range vVec) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hfin])
      rw [htop, Submodule.top_orthogonal_eq_bot])
  let b := realOrthonormalBasisOfUnitary hσ (Module.finrank_fin_fun ℂ) z e
  have hbJ (j : Fin n) :
      b (j, 1) = SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z (b (j, 0)) := by
    rw [realOrthonormalBasisOfUnitary_zero, realOrthonormalBasisOfUnitary_one]
  rw [kahlerTrace_eq_sum_unitary hσ hα z b hbJ, Complex.ofReal_sum]
  have he_val (j : Fin n) : b (j, 0) = vVec j := by
    rw [realOrthonormalBasisOfUnitary_zero]
    exact congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hv_ortho _) j
  have hterm (j : Fin n) :
      (α.eval₂ z (b (j, 0)) (b (j, 1)) : ℂ) = star (vCoord j) ⬝ᵥ (hermMat α z *ᵥ vCoord j) := by
    have h0 : α.eval₂ z (vCoord j) (vCoord j) = 0 := SmoothBundleForm.eval₂_self _ z _
    have hdot := dotProduct_star_hermMat_mulVec hα z (vCoord j) (vCoord j)
    rw [hbJ j, he_val j]
    dsimp only [vVec]
    rw [ofComplexManifold_constVF, constVF_apply, constVF_apply]
    simpa [h0] using hdot.symm
  simp_rw [hterm]
  have hinv_eq : (hermMat σ z)⁻¹ =
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun j ↦ ((lam j)⁻¹ : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hmul : (hermMat σ z) *
        ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun j ↦ ((lam j)⁻¹ : ℂ)) *
          star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
      conv_lhs => enter [1]; rw [hspec]
      simp only [Matrix.mul_assoc,
        ← Matrix.mul_assoc (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)),
        Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, Matrix.one_mul]
      rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have hdiag1 : Matrix.diagonal (fun j : Fin n ↦ (RCLike.ofReal ∘ lam) j * ((lam j)⁻¹ : ℂ)) =
          (1 : Matrix (Fin n) (Fin n) ℂ) := by
        rw [← Matrix.diagonal_one]
        congr 1; funext j
        simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hlam_pos j).ne')
      rw [hdiag1, Matrix.one_mul, Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2]
    exact Matrix.inv_eq_right_inv hmul
  rw [hinv_eq, Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : ((Real.sqrt (lam j) : ℂ)⁻¹) * ((Real.sqrt (lam j) : ℂ)⁻¹) = ((lam j : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_pos j).le]
  have hstar : star ((Real.sqrt (lam j) : ℂ)⁻¹) = (Real.sqrt (lam j) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [vCoord, dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, Complex.real_smul,
    star_mul', Complex.ofReal_inv, hstar, Matrix.star_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  linear_combination
    (star ((hH.eigenvectorBasis j : Fin n → ℂ) a) *
      hermMat α z a c * (hH.eigenvectorBasis j : Fin n → ℂ) c) * hsq

/-- Pulling back a Kähler form `σ` and a `J`-invariant `2`-form `α` along a local biholomorphism
preserves `kahlerTrace`. -/
theorem kahlerTrace_mpullback_holo {E M E' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {σ α : SmoothTwoForm 𝓘(ℝ, E') N} (hσ : σ.IsKahlerForm E')
    (hα : α.Invariant (.ofComplexManifold E' N))
    {Ψ : M → N} (hΨ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ Ψ) (x : M) :
    kahlerTrace (hσ.mpullback_of_isLocalDiffeomorph hΨ)
      (SmoothForm.mpullback Ψ (hΨ.restrictScalars ℝ).contMDiff α) x =
      kahlerTrace hσ α (Ψ x) := by
  let hσM := hσ.mpullback_of_isLocalDiffeomorph hΨ
  have hΨR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ Ψ := hΨ.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hΨ.contMDiff.mdifferentiable (by simp))
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := kahlerRiemannianBundle hσM
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, E') y) := kahlerRiemannianBundle hσ
  obtain ⟨A, hA⟩ := hΨR.isInvertible_mfderiv (by simp) x
  let eIso : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E') (Ψ x) :=
    LinearEquiv.isometryOfInner A.toLinearEquiv fun u v ↦ by
      have hAu : A u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') Ψ x u := by rw [← hA]; rfl
      have hAv : A v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') Ψ x v := by rw [← hA]; rfl
      change hσ.toContMDiffRiemannianMetric.inner (Ψ x) (A u) (A v) =
        hσM.toContMDiffRiemannianMetric.inner x u v
      rw [hAu, hAv, hσ.toContMDiffRiemannianMetric_inner, hσM.toContMDiffRiemannianMetric_inner,
        SmoothForm.eval₂_mpullback, (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute]
  have heIso_apply (u : TangentSpace 𝓘(ℝ, E) x) :
      eIso u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') Ψ x u := by
    change A u = _; rw [← hA]; rfl
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσM x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσM x
  have hdim_eq : Module.finrank ℂ E = Module.finrank ℂ E' := by
    have hR : Module.finrank ℝ E = Module.finrank ℝ E' := eIso.toLinearEquiv.finrank_eq
    have hE := _root_.finrank_real_of_complex (E := E)
    have hE' := _root_.finrank_real_of_complex (E := E')
    omega
  let eU : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)).reindex (finCongr (by
      have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
        AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
      have hmul : 2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) =
          Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
        simpa [Complex.finrank_real_complex] using
          Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)
      have hE : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * Module.finrank ℂ E := by
        change Module.finrank ℝ E = _
        rw [_root_.finrank_real_of_complex]
      omega))
  let b := realOrthonormalBasisOfUnitary hσM rfl x eU
  let b' := b.map eIso
  have hbJ (i : Fin (Module.finrank ℂ E)) :
      b (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0)) := by
    rw [realOrthonormalBasisOfUnitary_zero, realOrthonormalBasisOfUnitary_one]
  have hb'J (i : Fin (Module.finrank ℂ E)) :
      b' (i, 1) = SmoothAlmostComplexStructure.ofComplexManifold E' N (Ψ x) (b' (i, 0)) := by
    rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hbJ i, heIso_apply, heIso_apply,
      (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute]
  have hαM_inv : SmoothTwoForm.Invariant (SmoothForm.mpullback Ψ hΨR.contMDiff α)
      (.ofComplexManifold E M) := SmoothTwoForm.invariant_iff.mpr fun y u v ↦ by
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
      (isPseudoholomorphic_iff.mp hJ y).mfderiv_apply_commute,
      (isPseudoholomorphic_iff.mp hJ y).mfderiv_apply_commute]
    exact SmoothTwoForm.invariant_iff.mp hα (Ψ y) _ _
  have hsum_left := kahlerTrace_eq_sum_unitary hσM hαM_inv x b hbJ
  have hsum_right := kahlerTrace_eq_sum_unitary hσ hα (Ψ x) (b'.reindex (Equiv.prodCongr
    (finCongr hdim_eq) (Equiv.refl (Fin 2)))) (fun i ↦ by
      simpa using hb'J ((finCongr hdim_eq).symm i))
  rw [hsum_left, hsum_right]
  refine Fintype.sum_equiv (finCongr hdim_eq) _ _ fun i ↦ ?_
  simp only [OrthonormalBasis.reindex_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
  rw [SmoothForm.eval₂_mpullback, OrthonormalBasis.map_apply, OrthonormalBasis.map_apply,
    heIso_apply, heIso_apply]

/-- Positivity of `kahlerTrace hσ τ x` for Kähler forms on a manifold of dimension `n ≥ 1`. -/
theorem kahlerTrace_pos_of_isKahler {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn_pos : 1 ≤ n) (hn : Module.finrank ℂ E = n)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (x : M) :
    0 < kahlerTrace hσ τ x := by
  let _ := kahlerRiemannianBundle hσ
  obtain ⟨b', -, hb'J, -, -, -⟩ := exists_unitaryBasis_isDiag hσ hn hτ.invariant x
  rw [kahlerTrace_eq_sum_unitary hσ hτ.invariant x b' hb'J]
  have hpos_j (j : Fin n) : 0 < τ.eval₂ x (b' (j, 0)) (b' (j, 1)) := by
    rw [hb'J j]
    exact SmoothTwoForm.tames_iff.mp hτ.tames x (b' (j, 0)) (b'.orthonormal.ne_zero (j, 0))
  exact Finset.sum_pos (fun j _ ↦ hpos_j j) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩

/-- `kahlerTrace hσ σ x = n` on a complex `n`-manifold. -/
theorem kahlerTrace_self_eq_finrank {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x : M) :
    kahlerTrace hσ σ x = (n : ℝ) := by
  let _ := kahlerRiemannianBundle hσ
  obtain ⟨b', -, hb'J, hσ_diag, -, -⟩ := exists_unitaryBasis_isDiag hσ hn hσ.invariant x
  rw [kahlerTrace_eq_sum_unitary hσ hσ.invariant x b' hb'J]
  have h1 (j : Fin n) : σ.eval₂ x (b' (j, 0)) (b' (j, 1)) = 1 := by
    simpa [SmoothBundleForm.eval₂_apply] using hσ_diag.2.2 j j
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Inverse of a Hermitian coordinate matrix when it is diagonal with positive real entries. -/
theorem inv_hermMat_eq_diagonal_of_eq_diagonal {n : ℕ} {W : Opens (Fin n → ℂ)} {w₀ : W}
    {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W} {μ : Fin n → ℝ} (hμ_pos : ∀ j, 0 < μ j)
    (hη0 : hermMat η w₀ = Matrix.diagonal (fun j ↦ (μ j : ℂ))) :
    (hermMat η w₀)⁻¹ = Matrix.diagonal (fun j ↦ ((μ j)⁻¹ : ℂ)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [hη0, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hμ_pos j).ne')

end KahlerTraceCoordinates

/-! ### Part 2: Exact Laplacian of `tr_σ τ` and `log (tr_σ τ)` in normal coordinates -/

section NormalCoordTraceLaplacian

/-- Collapse a double sum weighted by a real positive diagonal matrix into a diagonal real sum. -/
private lemma re_sum_diagonal_mul {n : ℕ} (μ : Fin n → ℝ) (M : Fin n → Fin n → ℂ) :
    (∑ a : Fin n, ∑ b : Fin n, Matrix.diagonal (fun j ↦ ((μ j)⁻¹ : ℂ)) b a * M b a).re =
      ∑ p : Fin n, (μ p)⁻¹ * (M p p).re := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Complex.re_sum]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, apply_ite Complex.re, Complex.zero_re,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show ((μ p)⁻¹ : ℂ) = (((μ p)⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]

/-- Derivative of `(H w)⁻¹` at normal coordinates `0` vanishes when `∂H(0) = 0`. -/
private lemma wirtDel_inv_hermMat_eq_zero {n : ℕ} {W : Opens (Fin n → ℂ)} {w₀ : W}
    (hw₀ : w₀.1 = 0) {σ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ))
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (a b c : Fin n) :
    wirtDel (fun w ↦ (extZero (hermMat σ₂) w)⁻¹ a b) 0 c = 0 := by
  have hcd (i j : Fin n) : DifferentiableAt ℝ (fun w ↦ extZero (hermMat σ₂) w i j) 0 := by
    rw [← hw₀]; exact (contDiffAt_extZero_hermMat_entry σ₂ w₀ i j).differentiableAt (by simp)
  have hdet : IsUnit (extZero (hermMat σ₂) 0).det := by
    rw [← hw₀, extZero_of_mem _ w₀.2]
    exact isUnit_iff_ne_zero.mpr (hermMat_posDef hσ₂ w₀).det_pos.ne'
  rw [wirtDel_matrix_inv_entry hcd hdet a b c]
  simp [hdelH]

/-- Antiholomorphic derivative of `(H w)⁻¹` at normal coordinates `0` vanishes when `∂̄H(0) = 0`. -/
private lemma wirtDelBar_inv_hermMat_eq_zero {n : ℕ} {W : Opens (Fin n → ℂ)} {w₀ : W}
    (hw₀ : w₀.1 = 0) {σ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ))
    (hdelBarH : ∀ a b c, wirtDelBar (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (a b c : Fin n) :
    wirtDelBar (fun w ↦ (extZero (hermMat σ₂) w)⁻¹ a b) 0 c = 0 := by
  have hcd (i j : Fin n) : DifferentiableAt ℝ (fun w ↦ extZero (hermMat σ₂) w i j) 0 := by
    rw [← hw₀]; exact (contDiffAt_extZero_hermMat_entry σ₂ w₀ i j).differentiableAt (by simp)
  have hdet : IsUnit (extZero (hermMat σ₂) 0).det := by
    rw [← hw₀, extZero_of_mem _ w₀.2]
    exact isUnit_iff_ne_zero.mpr (hermMat_posDef hσ₂ w₀).det_pos.ne'
  rw [wirtDelBar_matrix_inv_entry hcd hdet a b c]
  simp [hdelBarH]

/-- Second derivative `∂̄_q ∂_p (H⁻¹)_{a b}(0) = -∂̄_q ∂_p H_{a b}(0)` at normal coordinates `0`. -/
private lemma wirtDelBar_wirtDel_inv_hermMat_at_normal {n : ℕ} {W : Opens (Fin n → ℂ)} {w₀ : W}
    (hw₀ : w₀.1 = 0) {σ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ))
    (hH0 : hermMat σ₂ w₀ = 1)
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (a b p q : Fin n) :
    wirtDelBar (fun w ↦ wirtDel (fun u ↦ (extZero (hermMat σ₂) u)⁻¹ a b) w p) 0 q =
      -wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u a b) w p) 0 q := by
  let H : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := extZero (hermMat σ₂)
  have h0W : (0 : Fin n → ℂ) ∈ W := hw₀ ▸ w₀.2
  have hH_cd (i j : Fin n) : ContDiffAt ℝ ∞ (fun w ↦ H w i j) 0 := by
    rw [← hw₀]; exact contDiffAt_extZero_hermMat_entry σ₂ w₀ i j
  have hH_0 : H 0 = 1 := by rw [← hw₀]; simp only [H, extZero_of_mem _ w₀.2, hH0]
  have hHinv_0 : (H 0)⁻¹ = 1 := by rw [hH_0]; exact Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hdet0 : (H 0).det ≠ 0 := by rw [hH_0, Matrix.det_one]; exact one_ne_zero
  have hHinv_cd (i j : Fin n) : ContDiffAt ℝ ∞ (fun w ↦ (H w)⁻¹ i j) 0 :=
    contDiffAt_matrix_inv_entry hH_cd hdet0 i j
  have hdel_ev : (fun w ↦ wirtDel (fun u ↦ (H u)⁻¹ a b) w p) =ᶠ[𝓝 0]
      fun w ↦ -∑ r : Fin n, ∑ s : Fin n,
        (H w)⁻¹ a r * wirtDel (fun u ↦ H u r s) w p * (H w)⁻¹ s b := by
    filter_upwards [W.isOpen.mem_nhds h0W] with w hw
    have hcdw (i j : Fin n) : DifferentiableAt ℝ (fun u ↦ H u i j) w :=
      (contDiffAt_extZero_hermMat_entry σ₂ ⟨w, hw⟩ i j).differentiableAt (by simp)
    have hdetw : IsUnit (H w).det := by
      simp only [H, extZero_of_mem _ hw]
      exact isUnit_iff_ne_zero.mpr (hermMat_posDef hσ₂ ⟨w, hw⟩).det_pos.ne'
    exact wirtDel_matrix_inv_entry hcdw hdetw a b p
  have hd_inv (i j : Fin n) : DifferentiableAt ℝ (fun w ↦ (H w)⁻¹ i j) 0 :=
    (hHinv_cd i j).differentiableAt (by simp)
  have hd_delH (r s : Fin n) : DifferentiableAt ℝ (fun w ↦ wirtDel (fun u ↦ H u r s) w p) 0 :=
    (contDiffAt_wirtDel (k := 1) ((hH_cd r s).of_le (by simp)) p).differentiableAt (by simp)
  have hd_term (r s : Fin n) : DifferentiableAt ℝ
      (fun w ↦ (H w)⁻¹ a r * wirtDel (fun u ↦ H u r s) w p * (H w)⁻¹ s b) 0 :=
    ((hd_inv a r).fun_mul (hd_delH r s)).fun_mul (hd_inv s b)
  rw [wirtDelBar_congr_of_eventuallyEq hdel_ev q, wirtDelBar_neg q,
    wirtDelBar_sum Finset.univ (fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦ hd_term r s) q]
  congr 1
  have hinner (r : Fin n) :
      wirtDelBar (fun w ↦ ∑ s : Fin n,
          (H w)⁻¹ a r * wirtDel (fun u ↦ H u r s) w p * (H w)⁻¹ s b) 0 q =
        (if a = r then (1 : ℂ) else 0) *
          wirtDelBar (fun w ↦ wirtDel (fun u ↦ H u r b) w p) 0 q := by
    rw [wirtDelBar_sum Finset.univ (fun s _ ↦ hd_term r s) q]
    have hts (s : Fin n) :
        wirtDelBar (fun w ↦ (H w)⁻¹ a r * wirtDel (fun u ↦ H u r s) w p * (H w)⁻¹ s b) 0 q =
          (if a = r then (1 : ℂ) else 0) *
            wirtDelBar (fun w ↦ wirtDel (fun u ↦ H u r s) w p) 0 q *
            (if s = b then (1 : ℂ) else 0) := by
      rw [wirtDelBar_mul ((hd_inv a r).fun_mul (hd_delH r s)) (hd_inv s b) q,
        wirtDelBar_mul (hd_inv a r) (hd_delH r s) q]
      simp only [H, hdelH r s p, hHinv_0, Matrix.one_apply, mul_zero, zero_mul, zero_add, add_zero]
    simp_rw [hts]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

/-- First and second Wirtinger derivatives of `Q₂ = kahlerTrace hσ₂ τ₂` at normal coords `0`. -/
private lemma wirtDel_and_wirtDelBar_kahlerTrace_at_normal {n : ℕ} {W : Opens (Fin n → ℂ)} {w₀ : W}
    (hw₀ : w₀.1 = 0) {σ₂ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    {lam : Fin n → ℝ}
    (hH0 : hermMat σ₂ w₀ = 1)
    (hHt0 : hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)))
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (hdelBarH : ∀ a b c, wirtDelBar (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0) :
    let Q₂ : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (kahlerTrace hσ₂ τ₂)
    (∀ p : Fin n, wirtDel (fun w ↦ (Q₂ w : ℂ)) 0 p =
      ∑ a : Fin n, wirtDel (fun w ↦ extZero (hermMat τ₂) w a a) 0 p) ∧
    (∀ p q : Fin n,
      wirtDelBar (fun w ↦ wirtDel (fun u ↦ (Q₂ u : ℂ)) w p) 0 q =
        ∑ a : Fin n,
          (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat τ₂) u a a) w p) 0 q -
            (lam a : ℂ) *
              wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u a a) w p) 0 q)) := by
  let H : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := extZero (hermMat σ₂)
  let Ht : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := extZero (hermMat τ₂)
  let Q₂ : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (kahlerTrace hσ₂ τ₂)
  have h0W : (0 : Fin n → ℂ) ∈ W := hw₀ ▸ w₀.2
  have hH_cd (i j : Fin n) : ContDiffAt ℝ ∞ (fun w ↦ H w i j) 0 := by
    rw [← hw₀]; exact contDiffAt_extZero_hermMat_entry σ₂ w₀ i j
  have hHt_cd (i j : Fin n) : ContDiffAt ℝ ∞ (fun w ↦ Ht w i j) 0 := by
    rw [← hw₀]; exact contDiffAt_extZero_hermMat_entry τ₂ w₀ i j
  have hH_0 : H 0 = 1 := by rw [← hw₀]; simp only [H, extZero_of_mem _ w₀.2, hH0]
  have hHinv_0 : (H 0)⁻¹ = 1 := by rw [hH_0]; exact Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hHt_0 : Ht 0 = Matrix.diagonal (fun j ↦ (lam j : ℂ)) := by
    rw [← hw₀]; simp only [Ht, extZero_of_mem _ w₀.2, hHt0]
  have hdet0 : (H 0).det ≠ 0 := by rw [hH_0, Matrix.det_one]; exact one_ne_zero
  have hHinv_cd (i j : Fin n) : ContDiffAt ℝ ∞ (fun w ↦ (H w)⁻¹ i j) 0 :=
    contDiffAt_matrix_inv_entry hH_cd hdet0 i j
  have hQ_ev : (fun w ↦ (Q₂ w : ℂ)) =ᶠ[𝓝 0]
      fun w ↦ ∑ a : Fin n, ∑ b : Fin n, (H w)⁻¹ a b * Ht w b a := by
    filter_upwards [W.isOpen.mem_nhds h0W] with w hw
    simp only [Q₂, H, Ht, extZero_of_mem _ hw]
    rw [kahlerTrace_eq_trace_inv_hermMat_mul hσ₂ hτ₂.invariant ⟨w, hw⟩]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hdel_Q (p : Fin n) :
      wirtDel (fun w ↦ (Q₂ w : ℂ)) 0 p = ∑ a : Fin n, wirtDel (fun w ↦ Ht w a a) 0 p := by
    have hd_inv (i j : Fin n) : DifferentiableAt ℝ (fun w ↦ (H w)⁻¹ i j) 0 :=
      (hHinv_cd i j).differentiableAt (by simp)
    have hd_Ht (i j : Fin n) : DifferentiableAt ℝ (fun w ↦ Ht w i j) 0 :=
      (hHt_cd i j).differentiableAt (by simp)
    rw [wirtDel_congr_of_eventuallyEq hQ_ev p,
      wirtDel_sum Finset.univ
        (fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ (hd_inv a b).fun_mul (hd_Ht b a)) p]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [wirtDel_sum Finset.univ (fun b _ ↦ (hd_inv a b).fun_mul (hd_Ht b a)) p]
    have hterm (b : Fin n) :
        wirtDel (fun w ↦ (H w)⁻¹ a b * Ht w b a) 0 p =
          (if a = b then (1 : ℂ) else 0) * wirtDel (fun w ↦ Ht w b a) 0 p := by
      rw [wirtDel_mul (hd_inv a b) (hd_Ht b a) p,
        wirtDel_inv_hermMat_eq_zero hw₀ hσ₂ hdelH a b p, hHinv_0, Matrix.one_apply,
        zero_mul, zero_add]
    simp_rw [hterm]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine ⟨hdel_Q, fun p q ↦ ?_⟩
  have hdel_Q_ev : (fun w ↦ wirtDel (fun u ↦ (Q₂ u : ℂ)) w p) =ᶠ[𝓝 0]
      fun w ↦ ∑ a : Fin n, ∑ b : Fin n,
        (wirtDel (fun u ↦ (H u)⁻¹ a b) w p * Ht w b a +
          (H w)⁻¹ a b * wirtDel (fun u ↦ Ht u b a) w p) := by
    filter_upwards [W.isOpen.mem_nhds h0W, hQ_ev.eventually_nhds] with w hw hQw
    have hcd_Hw (i j : Fin n) : ContDiffAt ℝ ∞ (fun u ↦ H u i j) w :=
      contDiffAt_extZero_hermMat_entry σ₂ ⟨w, hw⟩ i j
    have hdetw : (H w).det ≠ 0 := by
      simp only [H, extZero_of_mem _ hw]; exact (hermMat_posDef hσ₂ ⟨w, hw⟩).det_pos.ne'
    have hd_invw (i j : Fin n) : DifferentiableAt ℝ (fun u ↦ (H u)⁻¹ i j) w :=
      (contDiffAt_matrix_inv_entry hcd_Hw hdetw i j).differentiableAt (by simp)
    have hd_Htw (i j : Fin n) : DifferentiableAt ℝ (fun u ↦ Ht u i j) w :=
      (contDiffAt_extZero_hermMat_entry τ₂ ⟨w, hw⟩ i j).differentiableAt (by simp)
    rw [wirtDel_congr_of_eventuallyEq hQw p,
      wirtDel_sum Finset.univ
        (fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ (hd_invw a b).fun_mul (hd_Htw b a)) p]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [wirtDel_sum Finset.univ (fun b _ ↦ (hd_invw a b).fun_mul (hd_Htw b a)) p]
    exact Finset.sum_congr rfl fun b _ ↦ wirtDel_mul (hd_invw a b) (hd_Htw b a) p
  have hd_inv (i j : Fin n) : DifferentiableAt ℝ (fun w ↦ (H w)⁻¹ i j) 0 :=
    (hHinv_cd i j).differentiableAt (by simp)
  have hd_del_inv (i j : Fin n) :
      DifferentiableAt ℝ (fun w ↦ wirtDel (fun u ↦ (H u)⁻¹ i j) w p) 0 :=
    (contDiffAt_wirtDel (k := 1) ((hHinv_cd i j).of_le (by simp)) p).differentiableAt (by simp)
  have hd_Ht (i j : Fin n) : DifferentiableAt ℝ (fun w ↦ Ht w i j) 0 :=
    (hHt_cd i j).differentiableAt (by simp)
  have hd_del_Ht (i j : Fin n) :
      DifferentiableAt ℝ (fun w ↦ wirtDel (fun u ↦ Ht u i j) w p) 0 :=
    (contDiffAt_wirtDel (k := 1) ((hHt_cd i j).of_le (by simp)) p).differentiableAt (by simp)
  have hd_ab (a b : Fin n) : DifferentiableAt ℝ
      (fun w ↦ wirtDel (fun u ↦ (H u)⁻¹ a b) w p * Ht w b a +
        (H w)⁻¹ a b * wirtDel (fun u ↦ Ht u b a) w p) 0 :=
    ((hd_del_inv a b).fun_mul (hd_Ht b a)).fun_add ((hd_inv a b).fun_mul (hd_del_Ht b a))
  rw [wirtDelBar_congr_of_eventuallyEq hdel_Q_ev q,
    wirtDelBar_sum Finset.univ (fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ hd_ab a b) q]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [wirtDelBar_sum Finset.univ (fun b _ ↦ hd_ab a b) q]
  have hterm (b : Fin n) :
      wirtDelBar (fun w ↦ wirtDel (fun u ↦ (H u)⁻¹ a b) w p * Ht w b a +
          (H w)⁻¹ a b * wirtDel (fun u ↦ Ht u b a) w p) 0 q =
        (if a = b then (1 : ℂ) else 0) *
          (wirtDelBar (fun w ↦ wirtDel (fun u ↦ Ht u b a) w p) 0 q -
            (lam a : ℂ) * wirtDelBar (fun w ↦ wirtDel (fun u ↦ H u a b) w p) 0 q) := by
    rw [wirtDelBar_add ((hd_del_inv a b).fun_mul (hd_Ht b a))
        ((hd_inv a b).fun_mul (hd_del_Ht b a)) q,
      wirtDelBar_mul (hd_del_inv a b) (hd_Ht b a) q,
      wirtDelBar_mul (hd_inv a b) (hd_del_Ht b a) q,
      wirtDel_inv_hermMat_eq_zero hw₀ hσ₂ hdelH a b p,
      wirtDelBar_inv_hermMat_eq_zero hw₀ hσ₂ hdelBarH a b q,
      wirtDelBar_wirtDel_inv_hermMat_at_normal hw₀ hσ₂ hH0 hdelH a b p q,
      hHinv_0, hHt_0, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp; ring
    · simp [hab, Ne.symm hab]
  simp_rw [hterm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

/-- Diagonal second derivative of `log (det (hermMat η)).re` at a point `w₀` (`w₀.1 = 0`) where
`hermMat η w₀ = diag(μ)`. -/
private lemma wirtDelBar_wirtDel_logDet_at_diag {n : ℕ} {W : Opens (Fin n → ℂ)} {w₀ : W}
    (hw₀ : w₀.1 = 0) {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hη : η.IsKahlerForm (Fin n → ℂ)) {μ : Fin n → ℝ} (hμ_pos : ∀ j, 0 < μ j)
    (hη0 : hermMat η w₀ = Matrix.diagonal (fun j ↦ (μ j : ℂ))) (p : Fin n) :
    let g : (Fin n → ℂ) → ℝ := fun w ↦ (extZero (hermMat η) w).det.re
    (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (Real.log (g u) : ℂ)) w p) 0 p).re =
      (∑ r : Fin n, (μ r)⁻¹ *
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat η) u r r) w p) 0 p).re) -
      ∑ r : Fin n, ∑ s : Fin n,
        (μ r)⁻¹ * (μ s)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat η) u r s) 0 p‖ ^ 2 := by
  dsimp only
  let A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := extZero (hermMat η)
  let g : (Fin n → ℂ) → ℝ := fun w ↦ (A w).det.re
  have h0W : (0 : Fin n → ℂ) ∈ W := hw₀ ▸ w₀.2
  have hA_cd (i j : Fin n) : ContDiffAt ℝ ∞ (fun w ↦ A w i j) 0 := by
    rw [← hw₀]; exact contDiffAt_extZero_hermMat_entry η w₀ i j
  have hA0 : A 0 = Matrix.diagonal (fun j ↦ (μ j : ℂ)) := by
    rw [← hw₀]; simp only [A, extZero_of_mem _ w₀.2, hη0]
  have hA0_inv : (A 0)⁻¹ = Matrix.diagonal (fun j ↦ ((μ j)⁻¹ : ℂ)) := by
    rw [← hw₀]
    simpa only [A, extZero_of_mem _ w₀.2] using
      inv_hermMat_eq_diagonal_of_eq_diagonal hμ_pos hη0
  have hdet0 : (A 0).det ≠ 0 := by
    rw [hA0, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr (hμ_pos j).ne'
  have hAinv_cd (i j : Fin n) : ContDiffAt ℝ ∞ (fun w ↦ (A w)⁻¹ i j) 0 :=
    contDiffAt_matrix_inv_entry hA_cd hdet0 i j
  have hdel_log_ev : (fun w ↦ wirtDel (fun u ↦ (Real.log (g u) : ℂ)) w p) =ᶠ[𝓝 0]
      fun w ↦ ∑ r : Fin n, ∑ s : Fin n, (A w)⁻¹ s r * wirtDel (fun u ↦ A u r s) w p := by
    filter_upwards [W.isOpen.mem_nhds h0W] with w hw
    have hposw : (hermMat η ⟨w, hw⟩).PosDef := hermMat_posDef hη ⟨w, hw⟩
    have hg_eq : (fun u ↦ (g u : ℂ)) =ᶠ[𝓝 w] fun u ↦ (A u).det := by
      filter_upwards [W.isOpen.mem_nhds hw] with u hu
      have hp := hermMat_posDef hη ⟨u, hu⟩
      have him : (hermMat η ⟨u, hu⟩).det.im = 0 := (RCLike.pos_iff.mp hp.det_pos).2
      apply Complex.ext
      · simp [g, A, extZero_of_mem _ hu]
      · simp [g, A, extZero_of_mem _ hu, him]
    have hA_diffw : DifferentiableAt ℝ A w :=
      differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
        (contDiffAt_extZero_hermMat_entry η ⟨w, hw⟩ i j).differentiableAt (by simp)
    have hdet_diffw : DifferentiableAt ℝ (fun u ↦ (A u).det) w := by
      have hfun : (fun u ↦ (A u).det) =
          fun u ↦ ∑ σp : Equiv.Perm (Fin n), (Equiv.Perm.sign σp : ℂ) * ∏ i, A u (σp i) i := by
        funext u; exact Matrix.det_apply' (A u)
      rw [hfun]
      refine DifferentiableAt.fun_sum fun σp _ ↦ ?_
      have hprod : DifferentiableAt ℝ (fun u ↦ ∏ i : Fin n, A u (σp i) i) w :=
        (contDiffAt_prod fun i _ ↦
          contDiffAt_extZero_hermMat_entry η ⟨w, hw⟩ (σp i) i).differentiableAt (by simp)
      exact hprod.const_mul _
    have hg_diffw : DifferentiableAt ℝ g w := by
      have : g = fun u ↦ Complex.reCLM ((A u).det) := rfl
      rw [this]; exact Complex.reCLM.differentiableAt.comp w hdet_diffw
    have hg_posw : 0 < g w := by
      simp only [g, A, extZero_of_mem _ hw]; exact (RCLike.pos_iff.mp hposw.det_pos).1
    have hdet_new : (A w).det ≠ 0 := by
      simp only [A, extZero_of_mem _ hw]; exact hposw.det_pos.ne'
    have hgw_eq : (g w : ℂ) = (A w).det := hg_eq.self_of_nhds
    rw [wirtDel_ofReal_log hg_diffw hg_posw p, wirtDel_congr_of_eventuallyEq hg_eq p,
      wirtDel_det_eq_det_mul_trace hA_diffw hdet_new p, hgw_eq, ← mul_assoc,
      inv_mul_cancel₀ hdet_new, one_mul, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  have hd_inv (i j : Fin n) : DifferentiableAt ℝ (fun w ↦ (A w)⁻¹ i j) 0 :=
    (hAinv_cd i j).differentiableAt (by simp)
  have hd_delA (i j : Fin n) : DifferentiableAt ℝ (fun w ↦ wirtDel (fun u ↦ A u i j) w p) 0 :=
    (contDiffAt_wirtDel (k := 1) ((hA_cd i j).of_le (by simp)) p).differentiableAt (by simp)
  have hdelBar_eval :
      wirtDelBar (fun w ↦ wirtDel (fun u ↦ (Real.log (g u) : ℂ)) w p) 0 p =
        (∑ r : Fin n, ((μ r)⁻¹ : ℂ) *
          wirtDelBar (fun w ↦ wirtDel (fun u ↦ A u r r) w p) 0 p) -
        ∑ r : Fin n, ∑ s : Fin n,
          ((μ r)⁻¹ : ℂ) * ((μ s)⁻¹ : ℂ) *
            (wirtDelBar (fun u ↦ A u s r) 0 p * wirtDel (fun u ↦ A u r s) 0 p) := by
    rw [wirtDelBar_congr_of_eventuallyEq hdel_log_ev p,
      wirtDelBar_sum Finset.univ
        (fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦ (hd_inv s r).fun_mul (hd_delA r s)) p]
    have hinner (r : Fin n) :
        wirtDelBar (fun w ↦ ∑ s : Fin n, (A w)⁻¹ s r * wirtDel (fun u ↦ A u r s) w p) 0 p =
          ((μ r)⁻¹ : ℂ) * wirtDelBar (fun w ↦ wirtDel (fun u ↦ A u r r) w p) 0 p -
          ∑ s : Fin n, ((μ r)⁻¹ : ℂ) * ((μ s)⁻¹ : ℂ) *
            (wirtDelBar (fun u ↦ A u s r) 0 p * wirtDel (fun u ↦ A u r s) 0 p) := by
      rw [wirtDelBar_sum Finset.univ (fun s _ ↦ (hd_inv s r).fun_mul (hd_delA r s)) p]
      have hterm (s : Fin n) :
          wirtDelBar (fun w ↦ (A w)⁻¹ s r * wirtDel (fun u ↦ A u r s) w p) 0 p =
            (if s = r then ((μ r)⁻¹ : ℂ) else 0) *
              wirtDelBar (fun w ↦ wirtDel (fun u ↦ A u r s) w p) 0 p -
            ((μ r)⁻¹ : ℂ) * ((μ s)⁻¹ : ℂ) *
              (wirtDelBar (fun u ↦ A u s r) 0 p * wirtDel (fun u ↦ A u r s) 0 p) := by
        rw [wirtDelBar_mul (hd_inv s r) (hd_delA r s) p,
          wirtDelBar_matrix_inv_entry (fun i j ↦ (hA_cd i j).differentiableAt (by simp))
            (isUnit_iff_ne_zero.mpr hdet0) s r p, hA0_inv]
        simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hsr : s = r
        · subst hsr; simp; ring
        · simp [hsr]; ring
      simp_rw [hterm]
      simp only [Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, Finset.sum_sub_distrib]
  change (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (Real.log (g u) : ℂ)) w p) 0 p).re = _
  rw [hdelBar_eval, Complex.sub_re, Complex.re_sum, Complex.re_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ by
      rw [show ((μ r)⁻¹ : ℂ) = (((μ r)⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsym : (fun u ↦ A u s r) =ᶠ[𝓝 0] fun u ↦ star (A u r s) := by
      filter_upwards [W.isOpen.mem_nhds h0W] with u hu
      simp only [A, extZero_of_mem _ hu]
      exact (Matrix.IsHermitian.apply (hermMat_isHermitian hη.invariant ⟨u, hu⟩) s r).symm
    rw [wirtDelBar_congr_of_eventuallyEq hsym p,
      wirtDelBar_conj ((hA_cd r s).differentiableAt (by simp)) p,
      RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      show ((μ r)⁻¹ : ℂ) * ((μ s)⁻¹ : ℂ) = (((μ r)⁻¹ * (μ s)⁻¹ : ℝ) : ℂ) by simp,
      Complex.re_ofReal_mul, Complex.ofReal_re]

/-- Diagonal second derivative of `F₂` in simultaneous normal coordinates from the Monge–Ampère
determinant identity `det H̃ = e^{F₂} det H`. -/
private lemma wirtDelBar_wirtDel_F_at_normal {n : ℕ} {W : Opens (Fin n → ℂ)} {w₀ : W}
    (hw₀ : w₀.1 = 0) {σ₂ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    {lam : Fin n → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hH0 : hermMat σ₂ w₀ = 1)
    (hHt0 : hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)))
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    {F₂ : (Fin n → ℂ) → ℝ}
    (hMA_W : ∀ w : W, (hermMat τ₂ w).det.re = Real.exp (F₂ w.1) * (hermMat σ₂ w).det.re)
    (p : Fin n) :
    (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p).re =
      (∑ r : Fin n, (lam r)⁻¹ *
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat τ₂) u r r) w p) 0 p).re) -
      (∑ r : Fin n, ∑ s : Fin n,
        (lam r)⁻¹ * (lam s)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2) -
      ∑ r : Fin n,
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re := by
  let gτ : (Fin n → ℂ) → ℝ := fun w ↦ (extZero (hermMat τ₂) w).det.re
  let gσ : (Fin n → ℂ) → ℝ := fun w ↦ (extZero (hermMat σ₂) w).det.re
  have h0W : (0 : Fin n → ℂ) ∈ W := hw₀ ▸ w₀.2
  have hcd_det (η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W) (hη : η.IsKahlerForm (Fin n → ℂ)) :
      ContDiffAt ℝ 2 (fun u ↦ (Real.log (extZero (hermMat η) u).det.re : ℂ)) 0 := by
    have hdet_cd : ContDiffAt ℝ ∞ (fun u ↦ (extZero (hermMat η) u).det) 0 := by
      have hfun : (fun u ↦ (extZero (hermMat η) u).det) =
          fun u ↦ ∑ σp : Equiv.Perm (Fin n),
            (Equiv.Perm.sign σp : ℂ) * ∏ i, extZero (hermMat η) u (σp i) i := by
        funext u; exact Matrix.det_apply' _
      rw [hfun]
      exact ContDiffAt.sum fun σp _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ by
        rw [← hw₀]; exact contDiffAt_extZero_hermMat_entry η w₀ (σp i) i)
    have hre_cd : ContDiffAt ℝ ∞ (fun u ↦ (extZero (hermMat η) u).det.re) 0 :=
      Complex.reCLM.contDiff.contDiffAt.comp 0 hdet_cd
    have hpos0 : (extZero (hermMat η) 0).det.re ≠ 0 := by
      rw [← hw₀, extZero_of_mem _ w₀.2]
      exact (RCLike.pos_iff.mp (hermMat_posDef hη w₀).det_pos).1.ne'
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp 0
      (hre_cd.log hpos0))).of_le (by simp)
  have hF_ev : (fun u ↦ (F₂ u : ℂ)) =ᶠ[𝓝 0]
      fun u ↦ (Real.log (gτ u) : ℂ) - (Real.log (gσ u) : ℂ) := by
    filter_upwards [W.isOpen.mem_nhds h0W] with u hu
    have hMAu := hMA_W ⟨u, hu⟩
    have hσ_pos : 0 < gσ u := by
      simp only [gσ, extZero_of_mem _ hu]
      exact (RCLike.pos_iff.mp (hermMat_posDef hσ₂ ⟨u, hu⟩).det_pos).1
    have hlog : Real.log (gτ u) = F₂ u + Real.log (gσ u) := by
      simp only [gτ, gσ, extZero_of_mem _ hu, hMAu]
      rw [Real.log_mul (Real.exp_pos _).ne'
        (by simpa [gσ, extZero_of_mem _ hu] using hσ_pos.ne'), Real.log_exp]
    rw [← Complex.ofReal_sub, hlog]; simp
  have hcd_τ := hcd_det τ₂ hτ₂
  have hcd_σ := hcd_det σ₂ hσ₂
  have hdel_ev : (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) =ᶠ[𝓝 0]
      fun w ↦ wirtDel (fun u ↦ (Real.log (gτ u) : ℂ)) w p -
        wirtDel (fun u ↦ (Real.log (gσ u) : ℂ)) w p := by
    filter_upwards [hF_ev.eventually_nhds,
      hcd_τ.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hcd_σ.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with w hFw hτw hσw
    rw [wirtDel_congr_of_eventuallyEq hFw p,
      wirtDel_sub (hτw.differentiableAt (by simp)) (hσw.differentiableAt (by simp)) p]
  rw [wirtDelBar_congr_of_eventuallyEq hdel_ev p,
    wirtDelBar_sub ((contDiffAt_wirtDel (k := 1) hcd_τ p).differentiableAt (by simp))
      ((contDiffAt_wirtDel (k := 1) hcd_σ p).differentiableAt (by simp)) p,
    Complex.sub_re]
  have hlogτ := wirtDelBar_wirtDel_logDet_at_diag hw₀ hτ₂ hlam_pos hHt0 p
  have hlogσ := wirtDelBar_wirtDel_logDet_at_diag hw₀ hσ₂ (fun _ ↦ zero_lt_one)
    (by simpa [Matrix.diagonal_one] using hH0) p
  simp only [inv_one, one_mul, hdelH, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, Finset.sum_const_zero, sub_zero] at hlogσ
  rw [hlogτ, hlogσ]

/-- **Exact Laplacian identity for `Q₂ = kahlerTrace hσ₂ τ₂` in simultaneous normal coords.** -/
theorem laplaceBeltrami_kahlerTrace_at_normal {n : ℕ} {W : Opens (Fin n → ℂ)} {w₀ : W}
    (hw₀ : w₀.1 = 0) {σ₂ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    {lam : Fin n → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hH0 : hermMat σ₂ w₀ = 1)
    (hHt0 : hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)))
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (hdelBarH : ∀ a b c, wirtDelBar (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    {F₂ : (Fin n → ℂ) → ℝ}
    (hMA_W : ∀ w : W, (hermMat τ₂ w).det.re = Real.exp (F₂ w.1) * (hermMat σ₂ w).det.re) :
    let _ := kahlerRiemannianBundle hτ₂
    let _ := kahlerSmoothRiemannianBundle hτ₂
    let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    let Q₂ : C^∞⟮𝓘(ℝ, Fin n → ℂ), W; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨kahlerTrace hσ₂ τ₂, contMDiff_kahlerTrace hσ₂ τ₂⟩
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ) Q₂ w₀ =
      4 * (∑ p : Fin n, (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p).re) +
      4 * (∑ p : Fin n, ∑ r : Fin n,
        (1 - lam r * (lam p)⁻¹) *
          (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re) +
      4 * (∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (lam r)⁻¹ * (lam s)⁻¹ *
          ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2) := by
  let _ := kahlerRiemannianBundle hτ₂
  let _ := kahlerSmoothRiemannianBundle hτ₂
  let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let Q₂ : C^∞⟮𝓘(ℝ, Fin n → ℂ), W; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨kahlerTrace hσ₂ τ₂, contMDiff_kahlerTrace hσ₂ τ₂⟩
  dsimp only
  have hQ₂_coe : (Q₂ : W → ℝ) = kahlerTrace hσ₂ τ₂ := rfl
  rw [laplaceBeltrami_eq_four_mul_sum_inv_hermMat hτ₂ Q₂ w₀,
    inv_hermMat_eq_diagonal_of_eq_diagonal hlam_pos hHt0, hw₀, hQ₂_coe,
    re_sum_diagonal_mul lam]
  have hQ_dd := (wirtDel_and_wirtDelBar_kahlerTrace_at_normal hw₀ hσ₂ hτ₂ hH0 hHt0 hdelH hdelBarH).2
  have hstep1 :
      ∑ p : Fin n, (lam p)⁻¹ *
        (wirtDelBar (fun w ↦ wirtDel
          (fun u ↦ (extZero (F := ℝ) (kahlerTrace hσ₂ τ₂) u : ℂ)) w p) 0 p).re =
      (∑ p : Fin n, ∑ r : Fin n, (lam r)⁻¹ *
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat τ₂) u r r) w p) 0 p).re) -
      ∑ p : Fin n, ∑ r : Fin n, lam r * (lam p)⁻¹ *
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re := by
    have h1 (p : Fin n) :
        (lam p)⁻¹ *
          (wirtDelBar (fun w ↦ wirtDel
            (fun u ↦ (extZero (F := ℝ) (kahlerTrace hσ₂ τ₂) u : ℂ)) w p) 0 p).re =
        (∑ r : Fin n, (lam p)⁻¹ *
          (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat τ₂) u r r) w p) 0 p).re) -
        ∑ r : Fin n, lam r * (lam p)⁻¹ *
          (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re := by
      rw [hQ_dd p p, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Complex.sub_re, Complex.re_ofReal_mul]; ring
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hcomm := wirtDelBar_wirtDel_hermMat_comm hτ₂ w₀ p p r r
    rw [hw₀] at hcomm
    rw [hcomm]
  have hsumF : ∑ p : Fin n, (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p).re =
      (∑ p : Fin n, ∑ r : Fin n, (lam r)⁻¹ *
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat τ₂) u r r) w p) 0 p).re) -
      (∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (lam r)⁻¹ * (lam s)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2) -
      ∑ p : Fin n, ∑ r : Fin n,
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re := by
    simp_rw [wirtDelBar_wirtDel_F_at_normal hw₀ hσ₂ hτ₂ hlam_pos hH0 hHt0 hdelH hMA_W,
      Finset.sum_sub_distrib]
  have hcurv :
      ∑ p : Fin n, ∑ r : Fin n,
        (1 - lam r * (lam p)⁻¹) *
          (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re =
      (∑ p : Fin n, ∑ r : Fin n,
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re) -
      ∑ p : Fin n, ∑ r : Fin n, lam r * (lam p)⁻¹ *
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [hstep1]; linarith

/-- **Yau's Cauchy–Schwarz lower bound for `Δ_{τ₂} (log Q₂)(0)`** in simultaneous normal
coordinates. -/
theorem laplaceBeltrami_log_kahlerTrace_ge_at_normal {n : ℕ} (hn_pos : 1 ≤ n)
    {W : Opens (Fin n → ℂ)} {w₀ : W} (hw₀ : w₀.1 = 0)
    {σ₂ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    {lam : Fin n → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hH0 : hermMat σ₂ w₀ = 1)
    (hHt0 : hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)))
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (hdelBarH : ∀ a b c, wirtDelBar (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    {F₂ : (Fin n → ℂ) → ℝ}
    (hMA_W : ∀ w : W, (hermMat τ₂ w).det.re = Real.exp (F₂ w.1) * (hermMat σ₂ w).det.re) :
    let _ := kahlerRiemannianBundle hτ₂
    let _ := kahlerSmoothRiemannianBundle hτ₂
    let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    let logQ₂ : C^∞⟮𝓘(ℝ, Fin n → ℂ), W; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun w ↦ Real.log (kahlerTrace hσ₂ τ₂ w), fun w ↦
        (Real.contDiffAt_log.mpr (kahlerTrace_pos_of_isKahler hn_pos (Module.finrank_fin_fun ℂ)
          hσ₂ hτ₂ w).ne').contMDiffAt.comp w (contMDiff_kahlerTrace hσ₂ τ₂ w)⟩
    (kahlerTrace hσ₂ τ₂ w₀)⁻¹ *
      (4 * (∑ p : Fin n, (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p).re) +
       4 * (∑ p : Fin n, ∑ r : Fin n,
         (1 - lam r * (lam p)⁻¹) *
           (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re)) ≤
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ) logQ₂ w₀ := by
  let _ := kahlerRiemannianBundle hτ₂
  let _ := kahlerSmoothRiemannianBundle hτ₂
  let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let Q₂_sm : C^∞⟮𝓘(ℝ, Fin n → ℂ), W; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨kahlerTrace hσ₂ τ₂, contMDiff_kahlerTrace hσ₂ τ₂⟩
  let logQ₂ : C^∞⟮𝓘(ℝ, Fin n → ℂ), W; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun w ↦ Real.log (kahlerTrace hσ₂ τ₂ w), fun w ↦
      (Real.contDiffAt_log.mpr (kahlerTrace_pos_of_isKahler hn_pos (Module.finrank_fin_fun ℂ)
        hσ₂ hτ₂ w).ne').contMDiffAt.comp w (contMDiff_kahlerTrace hσ₂ τ₂ w)⟩
  dsimp only
  let q : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (Q₂_sm : W → ℝ)
  have h0W : (0 : Fin n → ℂ) ∈ W := hw₀ ▸ w₀.2
  have hQ0_pos : 0 < kahlerTrace hσ₂ τ₂ w₀ :=
    kahlerTrace_pos_of_isKahler hn_pos (Module.finrank_fin_fun ℂ) hσ₂ hτ₂ w₀
  have hq0_eq : q 0 = kahlerTrace hσ₂ τ₂ w₀ := by rw [← hw₀]; exact extZero_of_mem _ w₀.2
  have hQ0_sum : kahlerTrace hσ₂ τ₂ w₀ = ∑ a : Fin n, lam a := by
    have hc := kahlerTrace_eq_trace_inv_hermMat_mul hσ₂ hτ₂.invariant w₀
    have h1inv : (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [hH0, h1inv, Matrix.one_mul, hHt0, Matrix.trace_diagonal] at hc
    have hre := congrArg Complex.re hc
    simpa [Complex.re_sum] using hre
  have hlap_log :
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ) logQ₂ w₀ =
        (kahlerTrace hσ₂ τ₂ w₀)⁻¹ *
          TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ) Q₂_sm w₀ -
        4 * ((kahlerTrace hσ₂ τ₂ w₀) ^ 2)⁻¹ *
          ∑ p : Fin n, (lam p)⁻¹ * ‖wirtDel (fun u ↦ (q u : ℂ)) 0 p‖ ^ 2 := by
    rw [laplaceBeltrami_eq_four_mul_sum_inv_hermMat hτ₂ logQ₂ w₀,
      laplaceBeltrami_eq_four_mul_sum_inv_hermMat hτ₂ Q₂_sm w₀,
      inv_hermMat_eq_diagonal_of_eq_diagonal hlam_pos hHt0, hw₀,
      re_sum_diagonal_mul lam, re_sum_diagonal_mul lam]
    have hq_cd : ContDiffAt ℝ ∞ q 0 := by
      rw [← hw₀]; exact contDiffAt_extZero_of_contMDiffAt (k := ∞) (Q₂_sm.contMDiff w₀)
    have hqC_cd : ContDiffAt ℝ 2 (fun u ↦ (q u : ℂ)) 0 :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hq_cd).of_le (by simp)
    have hterm (p : Fin n) :
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (extZero (F := ℝ) (logQ₂ : W → ℝ) u : ℂ)) w p)
          0 p).re =
        (kahlerTrace hσ₂ τ₂ w₀)⁻¹ *
          (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (q u : ℂ)) w p) 0 p).re -
        ((kahlerTrace hσ₂ τ₂ w₀) ^ 2)⁻¹ * ‖wirtDel (fun u ↦ (q u : ℂ)) 0 p‖ ^ 2 := by
      have hlog_ev : (fun u ↦ (extZero (F := ℝ) (logQ₂ : W → ℝ) u : ℂ)) =ᶠ[𝓝 0]
          fun u ↦ (Real.log (q u) : ℂ) := by
        filter_upwards [W.isOpen.mem_nhds h0W] with u hu
        simp only [logQ₂, q, Q₂_sm, extZero_of_mem _ hu]
        rfl
      have hdel_ev :
          (fun w ↦ wirtDel (fun u ↦ (extZero (F := ℝ) (logQ₂ : W → ℝ) u : ℂ)) w p) =ᶠ[𝓝 0]
            fun w ↦ ((q w : ℂ)⁻¹) * wirtDel (fun u ↦ (q u : ℂ)) w p := by
        filter_upwards [hlog_ev.eventually_nhds, W.isOpen.mem_nhds h0W] with w hw1 hw2
        rw [wirtDel_congr_of_eventuallyEq hw1 p]
        have hqd : DifferentiableAt ℝ q w :=
          (contDiffAt_extZero_of_contMDiffAt (k := ∞) (Q₂_sm.contMDiff ⟨w, hw2⟩)).differentiableAt
            (by simp)
        have hqp : 0 < q w := by
          simp only [q, Q₂_sm, extZero_of_mem _ hw2]
          exact kahlerTrace_pos_of_isKahler hn_pos (Module.finrank_fin_fun ℂ) hσ₂ hτ₂ ⟨w, hw2⟩
        exact wirtDel_ofReal_log hqd hqp p
      have hq0_ne : (q 0 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by rw [hq0_eq]; exact hQ0_pos.ne')
      have hq_inv_diff : DifferentiableAt ℝ (fun w ↦ (q w : ℂ)⁻¹) 0 :=
        (hqC_cd.differentiableAt (by simp)).inv hq0_ne
      have hdelq_diff : DifferentiableAt ℝ (fun w ↦ wirtDel (fun u ↦ (q u : ℂ)) w p) 0 :=
        (contDiffAt_wirtDel (k := 1) hqC_cd p).differentiableAt (by simp)
      rw [wirtDelBar_congr_of_eventuallyEq hdel_ev p,
        wirtDelBar_mul hq_inv_diff hdelq_diff p]
      have hinv_bar : wirtDelBar (fun w ↦ (q w : ℂ)⁻¹) 0 p =
          -((q 0 : ℂ) ^ 2)⁻¹ * wirtDelBar (fun w ↦ (q w : ℂ)) 0 p := by
        have hinv_fd : HasFDerivAt (Inv.inv : ℂ → ℂ)
            (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
              (-((q 0 : ℂ) ^ 2)⁻¹)).restrictScalars ℝ)) (q 0 : ℂ) :=
          (hasDerivAt_inv hq0_ne).hasFDerivAt.restrictScalars ℝ
        have h1 := HasFDerivAt.comp (f := fun u ↦ (q u : ℂ)) (g := Inv.inv)
          (0 : Fin n → ℂ) hinv_fd (hqC_cd.differentiableAt (by simp)).hasFDerivAt
        change wirtDelBar (Inv.inv ∘ fun w ↦ (q w : ℂ)) 0 p = _
        rw [wirtDelBar_def, h1.fderiv, wirtDelBar_def]
        simp
        ring
      rw [hinv_bar, ← star_wirtDel_ofReal (hq_cd.differentiableAt (by simp)) p,
        mul_assoc, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hq0_eq,
        ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
        Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
      ring
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
    have hs1 : ∀ p : Fin n, (lam p)⁻¹ * ((kahlerTrace hσ₂ τ₂ w₀)⁻¹ *
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (q u : ℂ)) w p) 0 p).re) =
        (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * ((lam p)⁻¹ *
          (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (q u : ℂ)) w p) 0 p).re) := fun p ↦ by ring
    have hs2 : ∀ p : Fin n, (lam p)⁻¹ * (((kahlerTrace hσ₂ τ₂ w₀) ^ 2)⁻¹ *
        ‖wirtDel (fun u ↦ (q u : ℂ)) 0 p‖ ^ 2) =
        ((kahlerTrace hσ₂ τ₂ w₀) ^ 2)⁻¹ * ((lam p)⁻¹ *
          ‖wirtDel (fun u ↦ (q u : ℂ)) 0 p‖ ^ 2) := fun p ↦ by ring
    simp_rw [hs1, hs2, ← Finset.mul_sum]
    ring
  have hCS :
      ((kahlerTrace hσ₂ τ₂ w₀) ^ 2)⁻¹ *
        (∑ p : Fin n, (lam p)⁻¹ * ‖wirtDel (fun u ↦ (q u : ℂ)) 0 p‖ ^ 2) ≤
      (kahlerTrace hσ₂ τ₂ w₀)⁻¹ *
        ∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (lam r)⁻¹ * (lam s)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2 := by
    have hdelQ := (wirtDel_and_wirtDelBar_kahlerTrace_at_normal hw₀ hσ₂ hτ₂ hH0 hHt0 hdelH
      hdelBarH).1
    have hq_fun : q = extZero (F := ℝ) (kahlerTrace hσ₂ τ₂) := rfl
    have hbound_p (p : Fin n) :
        ‖wirtDel (fun u ↦ (q u : ℂ)) 0 p‖ ^ 2 ≤
          kahlerTrace hσ₂ τ₂ w₀ *
            ∑ a : Fin n, (lam a)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u a a) 0 p‖ ^ 2 := by
      have h1 : ‖wirtDel (fun u ↦ (q u : ℂ)) 0 p‖ ≤
          ∑ a : Fin n, Real.sqrt (lam a) *
            ((Real.sqrt (lam a))⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u a a) 0 p‖) := by
        rw [hq_fun, hdelQ p]
        calc ‖∑ a : Fin n, wirtDel (fun u ↦ extZero (hermMat τ₂) u a a) 0 p‖
            ≤ ∑ a : Fin n, ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u a a) 0 p‖ :=
              norm_sum_le _ _
          _ = ∑ a : Fin n, Real.sqrt (lam a) *
                ((Real.sqrt (lam a))⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u a a) 0 p‖) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos a)).ne', one_mul]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (fun a : Fin n ↦ Real.sqrt (lam a))
        (fun a : Fin n ↦ (Real.sqrt (lam a))⁻¹ *
          ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u a a) 0 p‖)
      have hsq1 : ∑ a : Fin n, Real.sqrt (lam a) ^ 2 = kahlerTrace hσ₂ τ₂ w₀ := by
        rw [hQ0_sum]; exact Finset.sum_congr rfl fun a _ ↦ Real.sq_sqrt (hlam_pos a).le
      have hsq2 : ∑ a : Fin n,
          ((Real.sqrt (lam a))⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u a a) 0 p‖) ^ 2 =
          ∑ a : Fin n, (lam a)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u a a) 0 p‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mul_pow, inv_pow, Real.sq_sqrt (hlam_pos a).le]
      rw [hsq1, hsq2] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hsum_le :
        ∑ p : Fin n, (lam p)⁻¹ * ‖wirtDel (fun u ↦ (q u : ℂ)) 0 p‖ ^ 2 ≤
          kahlerTrace hσ₂ τ₂ w₀ *
            ∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n,
              (lam r)⁻¹ * (lam s)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2 := by
      calc ∑ p : Fin n, (lam p)⁻¹ * ‖wirtDel (fun u ↦ (q u : ℂ)) 0 p‖ ^ 2
          ≤ ∑ p : Fin n, (lam p)⁻¹ * (kahlerTrace hσ₂ τ₂ w₀ *
              ∑ a : Fin n, (lam a)⁻¹ *
                ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u a a) 0 p‖ ^ 2) :=
            Finset.sum_le_sum fun p _ ↦
              mul_le_mul_of_nonneg_left (hbound_p p) (inv_nonneg.mpr (hlam_pos p).le)
        _ = kahlerTrace hσ₂ τ₂ w₀ *
              ∑ a : Fin n, ∑ p : Fin n, (lam a)⁻¹ * (lam p)⁻¹ *
                ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u a p) 0 a‖ ^ 2 := by
            have hl : ∀ p : Fin n, (lam p)⁻¹ * (kahlerTrace hσ₂ τ₂ w₀ *
                ∑ a : Fin n, (lam a)⁻¹ *
                  ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u a a) 0 p‖ ^ 2) =
                ∑ a : Fin n, kahlerTrace hσ₂ τ₂ w₀ * ((lam a)⁻¹ * (lam p)⁻¹ *
                  ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u a p) 0 a‖ ^ 2) := fun p ↦ by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hc := wirtDel_hermMat_comm hτ₂ w₀ a a p
              rw [hw₀] at hc; rw [hc]; ring
            simp_rw [hl]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
        _ ≤ kahlerTrace hσ₂ τ₂ w₀ *
              ∑ a : Fin n, ∑ r : Fin n, ∑ s : Fin n,
                (lam r)⁻¹ * (lam s)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 a‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) hQ0_pos.le
            exact Finset.single_le_sum
              (f := fun r : Fin n ↦ ∑ s : Fin n,
                (lam r)⁻¹ * (lam s)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 a‖ ^ 2)
              (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ by
                have := hlam_pos r; have := hlam_pos s; positivity)
              (Finset.mem_univ a)
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (inv_nonneg.mpr (sq_nonneg (kahlerTrace hσ₂ τ₂ w₀)))
    have hsimp : ((kahlerTrace hσ₂ τ₂ w₀) ^ 2)⁻¹ * (kahlerTrace hσ₂ τ₂ w₀ *
        ∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (lam r)⁻¹ * (lam s)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2) =
        (kahlerTrace hσ₂ τ₂ w₀)⁻¹ *
          ∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n,
            (lam r)⁻¹ * (lam s)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2 := by
      have hne : kahlerTrace hσ₂ τ₂ w₀ ≠ 0 := hQ0_pos.ne'
      field_simp [hne]
    linarith
  rw [hlap_log, laplaceBeltrami_kahlerTrace_at_normal hw₀ hσ₂ hτ₂ hlam_pos hH0 hHt0 hdelH hdelBarH
    hMA_W]
  linarith

end NormalCoordTraceLaplacian

end TauCeti

end
