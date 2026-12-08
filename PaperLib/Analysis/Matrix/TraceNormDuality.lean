module

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.Optimization.Conic.HermitianSemidefinite

import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Trace-Norm Hölder Inequality and Semidefinite Variational Duality

This module establishes the trace-norm versus operator-norm Schatten–Hölder inequality and the
semidefinite variational characterizations of the trace norm (and half trace norm) for finite
matrices over `RCLike` scalar fields `𝕜` (`ℝ` or `ℂ`).

## Main declarations

* **Spectral positive/negative part and trace-norm identities**:
  `Matrix.IsHermitian.posSemidefPart_add_neg_eq_cfc_abs`,
  `Matrix.IsHermitian.trace_cfc_abs_eq_traceNorm`,
  `Matrix.IsHermitian.re_trace_posSemidefPart_add_neg`.
* **Schatten–Hölder trace inequality**:
  `Matrix.norm_trace_mul_le_opNorm_mul_traceNorm`,
  `Matrix.norm_trace_mul_le_opNorm_mul_traceNorm_right`,
  `Matrix.re_trace_mul_le_opNorm_mul_traceNorm`,
  `Matrix.hermTraceInner_le_opNorm_mul_traceNorm`.
* **Primal and dual semidefinite variational bounds and attainment**:
  `Matrix.half_traceNorm_add_re_trace_le_of_posSemidef`,
  `Matrix.IsHermitian.re_trace_posSemidefPart_eq_half_traceNorm_add_re_trace`,
  `Matrix.IsHermitian.re_trace_mul_le_half_traceNorm_add_re_trace`,
  `Matrix.IsHermitian.exists_effect_re_trace_mul_eq_half_traceNorm_add_re_trace`,
  `Matrix.IsHermitian.sInf_re_trace_posSemidef_sub_eq`,
  `Matrix.IsHermitian.sSup_re_trace_mul_effect_eq`,
  `Matrix.IsHermitian.exists_posSemidef_sub_posSemidef_trace_eq`,
  `Matrix.IsHermitian.sInf_re_trace_eq_half_traceNorm_of_trace_zero`,
  `Matrix.IsHermitian.sSup_re_trace_mul_eq_half_traceNorm_of_trace_zero`,
  `Matrix.IsHermitian.exists_posSemidef_sub_posSemidef_eq`,
  `Matrix.IsHermitian.sInf_sum_re_trace_eq_traceNorm`.
* **Concrete `Fin 2` witness**:
  `Matrix.pauliZ_traceNorm_duality_witness_fin_two`.
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Spectral Positive/Negative Decomposition and Trace-Norm Identities -/

section SpectralTraceNorm

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- The sum of the positive and negative spectral parts of a Hermitian matrix `A` equals its
C⋆-algebraic modulus `CFC.abs A`. -/
theorem IsHermitian.posSemidefPart_add_neg_eq_cfc_abs [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) :
    hA.posSemidefPart + hA.neg.posSemidefPart = CFC.abs A := by
  rw [hA.posSemidefPart_eq_posPart, hA.posSemidefPart_neg_eq_negPart]
  exact CFC.posPart_add_negPart A hA.isSelfAdjoint

/-- For any Hermitian matrix `A`, the spectral modulus `hA.cfc abs` equals `CFC.abs A` and has
trace `(A.kyFanTraceNorm : 𝕜)`. -/
theorem IsHermitian.trace_cfc_abs_eq_traceNorm [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) :
    (hA.cfc (abs : ℝ → ℝ)).trace = (A.kyFanTraceNorm : 𝕜) ∧
      CFC.abs A = hA.cfc (abs : ℝ → ℝ) := by
  have hsq : Aᴴ * A = cfc (fun t : ℝ ↦ t ^ 2) A := by
    rw [hA.eq, ← sq, cfc_pow_id A 2 hA.isSelfAdjoint]
  have habs : CFC.abs A = cfc (abs : ℝ → ℝ) A := by
    rw [CFC.abs, star_eq_conjTranspose,
      CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self A).nonneg,
      cfcₙ_eq_cfc, hsq, ← cfc_comp Real.sqrt (fun t : ℝ ↦ t ^ 2) A]
    exact cfc_congr fun t _ ↦ Real.sqrt_sq_eq_abs t
  rw [hA.cfc_eq] at habs
  refine ⟨?_, habs⟩
  rw [← hA.cfc_eq, hA.trace_cfc, hA.kyFanTraceNorm_eq_sum_abs_eigenvalues, RCLike.ofReal_sum]

/-- For a Hermitian matrix `A`, the real trace of its positive and negative spectral parts sums to
its trace norm: `RCLike.re hA.posSemidefPart.trace + RCLike.re hA.neg.posSemidefPart.trace =
A.kyFanTraceNorm`. -/
theorem IsHermitian.re_trace_posSemidefPart_add_neg [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) :
    RCLike.re hA.posSemidefPart.trace + RCLike.re hA.neg.posSemidefPart.trace =
      A.kyFanTraceNorm := by
  have hsum :
      RCLike.re hA.posSemidefPart.trace + RCLike.re hA.neg.posSemidefPart.trace =
        RCLike.re (CFC.abs A).trace := by
    rw [← map_add, ← trace_add, hA.posSemidefPart_add_neg_eq_cfc_abs]
  rw [hsum, hA.trace_cfc_abs_eq_traceNorm.2, hA.trace_cfc_abs_eq_traceNorm.1, RCLike.ofReal_re]

end SpectralTraceNorm

/-! ### 2. Schatten–Hölder Trace-Norm Inequality -/

section SchattenHolder

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **Schatten–Hölder trace inequality** (left operator-norm factor): for any square matrices
`O, A : Matrix ι ι 𝕜`, `‖(O * A).trace‖ ≤ ‖Matrix.toEuclideanCLM O‖ * A.kyFanTraceNorm`. -/
theorem norm_trace_mul_le_opNorm_mul_traceNorm (O A : Matrix ι ι 𝕜) :
    ‖(O * A).trace‖ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) O‖ * A.kyFanTraceNorm := by
  have hcomp : toEuclideanLin (O * A) =
      (toEuclideanCLM (n := ι) (𝕜 := 𝕜) O : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) ∘ₗ
        toEuclideanLin A := by
    ext x i
    change ((O * A) *ᵥ x.ofLp) i = (O *ᵥ (A *ᵥ x.ofLp)) i
    rw [mulVec_mulVec]
  have hbound : ∀ y : EuclideanSpace 𝕜 ι,
      ‖(toEuclideanCLM (n := ι) (𝕜 := 𝕜) O : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) y‖ ≤
        ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) O‖ * ‖y‖ :=
    fun y ↦ (toEuclideanCLM (n := ι) (𝕜 := 𝕜) O).le_opNorm y
  have hsch := TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_left (p := 1)
    (toEuclideanCLM (n := ι) (𝕜 := 𝕜) O : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι)
    (toEuclideanLin A) hbound
  rw [← hcomp, TauCeti.UnitarilyInvariantSeminorm.schatten_one, ← traceNorm_eq_nuclear,
    ← traceNorm_eq_nuclear] at hsch
  exact (norm_trace_le_traceNorm (O * A)).trans hsch

/-- **Schatten–Hölder trace inequality** (right operator-norm factor):
`‖(A * O).trace‖ ≤ ‖Matrix.toEuclideanCLM O‖ * A.kyFanTraceNorm`. -/
theorem norm_trace_mul_le_opNorm_mul_traceNorm_right (A O : Matrix ι ι 𝕜) :
    ‖(A * O).trace‖ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) O‖ * A.kyFanTraceNorm := by
  rw [trace_mul_comm]
  exact norm_trace_mul_le_opNorm_mul_traceNorm O A

/-- Real-part **Schatten–Hölder trace inequality**:
`RCLike.re (O * A).trace ≤ ‖Matrix.toEuclideanCLM O‖ * A.kyFanTraceNorm`. -/
theorem re_trace_mul_le_opNorm_mul_traceNorm (O A : Matrix ι ι 𝕜) :
    RCLike.re (O * A).trace ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) O‖ * A.kyFanTraceNorm :=
  (RCLike.re_le_norm _).trans (norm_trace_mul_le_opNorm_mul_traceNorm O A)

/-- Complex Frobenius trace-pairing form of the **Schatten–Hölder trace inequality**:
`|hermTraceInner O A| ≤ ‖Matrix.toEuclideanCLM O‖ * A.kyFanTraceNorm`. -/
theorem hermTraceInner_le_opNorm_mul_traceNorm (O A : Matrix ι ι ℂ) :
    |hermTraceInner O A| ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) O‖ * A.kyFanTraceNorm := by
  rw [hermTraceInner_def, ← RCLike.re_eq_complex_re]
  refine abs_le.mpr ⟨?_, re_trace_mul_le_opNorm_mul_traceNorm O A⟩
  have h := re_trace_mul_le_opNorm_mul_traceNorm (-O) A
  simp only [neg_mul, trace_neg, map_neg, norm_neg] at h
  linarith

end SchattenHolder

/-! ### 3. Primal and Dual Semidefinite Variational Trace-Norm Theorems -/

section VariationalSDP

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

private lemma re_trace_mul_nonneg_of_posSemidef {P Q : Matrix ι ι 𝕜}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ RCLike.re (P * Q).trace := by
  classical
  have hp : (CFC.sqrt P * Q * (CFC.sqrt P)ᴴ).PosSemidef := by
    have hsP : (CFC.sqrt P).IsHermitian :=
      (LE.le.posSemidef (CFC.sqrt_nonneg P)).isHermitian
    have hsQ : (CFC.sqrt Q).IsHermitian :=
      (LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian
    have hsq : CFC.sqrt P * Q * (CFC.sqrt P)ᴴ =
        (CFC.sqrt P * CFC.sqrt Q) * (CFC.sqrt P * CFC.sqrt Q)ᴴ := by
      rw [conjTranspose_mul, hsQ.eq, hsP.eq, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CFC.sqrt Q) (CFC.sqrt Q) (CFC.sqrt P),
        CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
    rw [hsq]
    exact posSemidef_self_mul_conjTranspose _
  have htr : (P * Q).trace = (CFC.sqrt P * Q * (CFC.sqrt P)ᴴ).trace := by
    have hsP : (CFC.sqrt P).IsHermitian :=
      (LE.le.posSemidef (CFC.sqrt_nonneg P)).isHermitian
    rw [trace_mul_cycle, hsP.eq, CFC.sqrt_mul_sqrt_self P hP.nonneg]
  rw [htr]
  exact (RCLike.nonneg_iff.mp hp.trace_nonneg).1

/-- Spectral lower bound on any positive semidefinite majorant of a matrix: if `S.PosSemidef`
and `(S - A).PosSemidef`, then `(A.kyFanTraceNorm + RCLike.re A.trace) / 2 ≤ RCLike.re S.trace`. -/
theorem half_traceNorm_add_re_trace_le_of_posSemidef {A S : Matrix ι ι 𝕜}
    (hS : S.PosSemidef) (hSA : (S - A).PosSemidef) :
    (A.kyFanTraceNorm + RCLike.re A.trace) / 2 ≤ RCLike.re S.trace := by
  have h1 : A.kyFanTraceNorm ≤ RCLike.re S.trace + RCLike.re (S - A).trace := by
    have hsplit : A = S - (S - A) := (sub_sub_cancel S A).symm
    have htri : A.kyFanTraceNorm ≤ S.kyFanTraceNorm + (-(S - A)).kyFanTraceNorm := by
      calc A.kyFanTraceNorm = (S + -(S - A)).kyFanTraceNorm := by
            rw [← sub_eq_add_neg, ← hsplit]
        _ ≤ S.kyFanTraceNorm + (-(S - A)).kyFanTraceNorm := kyFanTraceNorm_add_le S (-(S - A))
    rw [kyFanTraceNorm_neg, hS.traceNorm_eq_re_trace, hSA.traceNorm_eq_re_trace] at htri
    exact htri
  have hsub : RCLike.re (S - A).trace = RCLike.re S.trace - RCLike.re A.trace := by
    rw [trace_sub, map_sub]
  linarith

/-- For a Hermitian matrix `A`, the spectral positive part attains `(A.kyFanTraceNorm + RCLike.re
A.trace) / 2`: `RCLike.re hA.posSemidefPart.trace = (A.kyFanTraceNorm + RCLike.re A.trace) / 2`. -/
theorem IsHermitian.re_trace_posSemidefPart_eq_half_traceNorm_add_re_trace [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    RCLike.re hA.posSemidefPart.trace = (A.kyFanTraceNorm + RCLike.re A.trace) / 2 := by
  have hsum := hA.re_trace_posSemidefPart_add_neg
  have hdiff :
      RCLike.re hA.posSemidefPart.trace - RCLike.re hA.neg.posSemidefPart.trace =
        RCLike.re A.trace := by
    rw [← map_sub, ← trace_sub, hA.posSemidefPart_sub_neg]
  linarith

/-- Dual effect upper bound: for any Hermitian matrix `A` and any matrix `R` with `R.PosSemidef`
and `(1 - R).PosSemidef`, `RCLike.re (R * A).trace ≤ (A.kyFanTraceNorm + RCLike.re A.trace) / 2`. -/
theorem IsHermitian.re_trace_mul_le_half_traceNorm_add_re_trace [DecidableEq ι]
    {A R : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hR : R.PosSemidef) (h1R : (1 - R).PosSemidef) :
    RCLike.re (R * A).trace ≤ (A.kyFanTraceNorm + RCLike.re A.trace) / 2 := by
  have hneg : 0 ≤ RCLike.re (R * hA.neg.posSemidefPart).trace :=
    re_trace_mul_nonneg_of_posSemidef hR hA.neg.posSemidef_posSemidefPart
  have hpos : 0 ≤ RCLike.re ((1 - R) * hA.posSemidefPart).trace :=
    re_trace_mul_nonneg_of_posSemidef h1R hA.posSemidef_posSemidefPart
  have hdecomp : R * A = R * hA.posSemidefPart - R * hA.neg.posSemidefPart := by
    conv_lhs => rw [← hA.posSemidefPart_sub_neg]
    rw [mul_sub]
  rw [sub_mul, one_mul, trace_sub, map_sub, sub_nonneg] at hpos
  rw [hdecomp, trace_sub, map_sub]
  linarith [hA.re_trace_posSemidefPart_eq_half_traceNorm_add_re_trace]

/-- Dual spectral projector attainment: for any Hermitian matrix `A`, there exists a matrix `R`
satisfying `R.PosSemidef` and `(1 - R).PosSemidef` with
`RCLike.re (R * A).trace = (A.kyFanTraceNorm + RCLike.re A.trace) / 2`. -/
theorem IsHermitian.exists_effect_re_trace_mul_eq_half_traceNorm_add_re_trace [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    ∃ R : Matrix ι ι 𝕜, R.PosSemidef ∧ (1 - R).PosSemidef ∧
      RCLike.re (R * A).trace = (A.kyFanTraceNorm + RCLike.re A.trace) / 2 := by
  let d : ι → ℝ := fun i ↦ if 0 ≤ hA.eigenvalues i then 1 else 0
  let D : Matrix ι ι 𝕜 := diagonal (RCLike.ofReal ∘ d)
  let R : Matrix ι ι 𝕜 := Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary D
  have hD : D.PosSemidef := PosSemidef.diagonal fun i ↦ by
    dsimp [d]
    split_ifs <;> simp
  have h1D : (1 - D).PosSemidef := by
    have hdiag : 1 - D =
        diagonal fun i ↦ ((if 0 ≤ hA.eigenvalues i then (0 : ℝ) else 1 : ℝ) : 𝕜) := by
      ext i j
      simp only [D, diagonal_apply, d]
      by_cases hij : i = j <;> split_ifs <;> simp_all
    rw [hdiag]
    exact PosSemidef.diagonal fun i ↦ by split_ifs <;> simp
  have hR : R.PosSemidef := by
    simpa [R, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hD.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix ι ι 𝕜)
  have h1R : (1 - R).PosSemidef := by
    have hsub : 1 - R = Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary (1 - D) := by
      simp only [R, map_sub, map_one]
    rw [hsub]
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      h1D.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix ι ι 𝕜)
  have hmul : R * A = Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
      (D * diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := by
    conv_lhs => rw [hA.spectral_theorem, ← map_mul]
  have htr : (R * A).trace = ∑ i, ((max (hA.eigenvalues i) 0 : ℝ) : 𝕜) := by
    rw [hmul, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    have hdiag_mul : D * diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
        diagonal fun i ↦ ((max (hA.eigenvalues i) 0 : ℝ) : 𝕜) := by
      rw [diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i ↦ ?_)
      simp only [Function.comp_apply, d]
      split_ifs with hnonneg
      · simp [max_eq_left hnonneg]
      · simp [max_eq_right (not_le.mp hnonneg).le]
    rw [hdiag_mul, trace_diagonal]
  have heq_posPart : RCLike.re hA.posSemidefPart.trace = ∑ i, max (hA.eigenvalues i) 0 := by
    rw [hA.posSemidefPart_eq_conjStarAlgAut, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, trace_diagonal, map_sum]
    simp
  refine ⟨R, hR, h1R, ?_⟩
  rw [htr, map_sum]
  simpa [RCLike.ofReal_re, ← heq_posPart] using
    hA.re_trace_posSemidefPart_eq_half_traceNorm_add_re_trace

/-- **Primal SDP attainment** for any Hermitian matrix `A`: there exists `S.PosSemidef` with
`(S - A).PosSemidef` attaining `RCLike.re S.trace = (A.kyFanTraceNorm + RCLike.re A.trace) / 2`. -/
theorem IsHermitian.exists_posSemidef_sub_posSemidef_trace_eq {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) :
    ∃ S : Matrix ι ι 𝕜, S.PosSemidef ∧ (S - A).PosSemidef ∧
      RCLike.re S.trace = (A.kyFanTraceNorm + RCLike.re A.trace) / 2 := by
  classical
  exact ⟨hA.posSemidefPart, hA.posSemidef_posSemidefPart,
    hA.posSemidefPart_sub_self ▸ hA.neg.posSemidef_posSemidefPart,
    hA.re_trace_posSemidefPart_eq_half_traceNorm_add_re_trace⟩

/-- **Primal SDP characterization** of `(A.kyFanTraceNorm + RCLike.re A.trace) / 2` for any
Hermitian matrix `A`. -/
theorem IsHermitian.sInf_re_trace_posSemidef_sub_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    sInf { r : ℝ | ∃ S : Matrix ι ι 𝕜, S.PosSemidef ∧ (S - A).PosSemidef ∧
        r = RCLike.re S.trace } = (A.kyFanTraceNorm + RCLike.re A.trace) / 2 := by
  obtain ⟨S₀, hS₀, hSA₀, htr₀⟩ := hA.exists_posSemidef_sub_posSemidef_trace_eq
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨(A.kyFanTraceNorm + RCLike.re A.trace) / 2, ?_⟩ ⟨S₀, hS₀, hSA₀, htr₀.symm⟩
    rintro _ ⟨S, hS, hSA, rfl⟩
    exact half_traceNorm_add_re_trace_le_of_posSemidef hS hSA
  · refine le_csInf ⟨RCLike.re S₀.trace, S₀, hS₀, hSA₀, rfl⟩ ?_
    rintro _ ⟨S, hS, hSA, rfl⟩
    exact half_traceNorm_add_re_trace_le_of_posSemidef hS hSA

/-- **Dual SDP characterization** of `(A.kyFanTraceNorm + RCLike.re A.trace) / 2` for any Hermitian
matrix `A`. -/
theorem IsHermitian.sSup_re_trace_mul_effect_eq [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) :
    sSup { r : ℝ | ∃ R : Matrix ι ι 𝕜, R.PosSemidef ∧ (1 - R).PosSemidef ∧
        r = RCLike.re (R * A).trace } = (A.kyFanTraceNorm + RCLike.re A.trace) / 2 := by
  obtain ⟨R₀, hR₀, h1R₀, htr₀⟩ := hA.exists_effect_re_trace_mul_eq_half_traceNorm_add_re_trace
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨RCLike.re (R₀ * A).trace, R₀, hR₀, h1R₀, rfl⟩ ?_
    rintro _ ⟨R, hR, h1R, rfl⟩
    exact hA.re_trace_mul_le_half_traceNorm_add_re_trace hR h1R
  · refine le_csSup ⟨(A.kyFanTraceNorm + RCLike.re A.trace) / 2, ?_⟩ ⟨R₀, hR₀, h1R₀, htr₀.symm⟩
    rintro _ ⟨R, hR, h1R, rfl⟩
    exact hA.re_trace_mul_le_half_traceNorm_add_re_trace hR h1R

/-- **Traceless primal SDP characterization** of the half trace norm: when `A.IsHermitian` and
`A.trace = 0`, `sInf { r : ℝ | ∃ S, S.PosSemidef ∧ (S - A).PosSemidef ∧ r = RCLike.re S.trace } =
A.kyFanTraceNorm / 2`. -/
theorem IsHermitian.sInf_re_trace_eq_half_traceNorm_of_trace_zero {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (htr : A.trace = 0) :
    sInf { r : ℝ | ∃ S : Matrix ι ι 𝕜, S.PosSemidef ∧ (S - A).PosSemidef ∧
        r = RCLike.re S.trace } = A.kyFanTraceNorm / 2 := by
  rw [hA.sInf_re_trace_posSemidef_sub_eq, htr, map_zero, add_zero]

/-- **Traceless dual SDP characterization** of the half trace norm: when `A.IsHermitian` and
`A.trace = 0`, `sSup { r : ℝ | ∃ R, R.PosSemidef ∧ (1 - R).PosSemidef ∧ r = RCLike.re
(R * A).trace } = A.kyFanTraceNorm / 2`. -/
theorem IsHermitian.sSup_re_trace_mul_eq_half_traceNorm_of_trace_zero [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (htr : A.trace = 0) :
    sSup { r : ℝ | ∃ R : Matrix ι ι 𝕜, R.PosSemidef ∧ (1 - R).PosSemidef ∧
        r = RCLike.re (R * A).trace } = A.kyFanTraceNorm / 2 := by
  rw [hA.sSup_re_trace_mul_effect_eq, htr, map_zero, add_zero]

/-- **Symmetric Jordan trace-norm attainment**: every Hermitian matrix `A` admits positive
semidefinite matrices `X, Y` with `X - Y = A` and `RCLike.re X.trace + RCLike.re Y.trace =
A.kyFanTraceNorm`. -/
theorem IsHermitian.exists_posSemidef_sub_posSemidef_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    ∃ X Y : Matrix ι ι 𝕜, X.PosSemidef ∧ Y.PosSemidef ∧ X - Y = A ∧
      RCLike.re X.trace + RCLike.re Y.trace = A.kyFanTraceNorm := by
  classical
  exact ⟨hA.posSemidefPart, hA.neg.posSemidefPart, hA.posSemidef_posSemidefPart,
    hA.neg.posSemidef_posSemidefPart, hA.posSemidefPart_sub_neg,
    hA.re_trace_posSemidefPart_add_neg⟩

/-- **Symmetric SDP characterization of the trace norm** of a Hermitian matrix `A`:
`A.kyFanTraceNorm = inf { RCLike.re X.trace + RCLike.re Y.trace | X ⪰ 0, Y ⪰ 0, X - Y = A }`. -/
theorem IsHermitian.sInf_sum_re_trace_eq_traceNorm {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    sInf { r : ℝ | ∃ X Y : Matrix ι ι 𝕜, X.PosSemidef ∧ Y.PosSemidef ∧ X - Y = A ∧
        r = RCLike.re X.trace + RCLike.re Y.trace } = A.kyFanTraceNorm := by
  obtain ⟨X₀, Y₀, hX₀, hY₀, hsub₀, hsum₀⟩ := hA.exists_posSemidef_sub_posSemidef_eq
  have hle : ∀ r ∈ { r : ℝ | ∃ X Y : Matrix ι ι 𝕜, X.PosSemidef ∧ Y.PosSemidef ∧ X - Y = A ∧
      r = RCLike.re X.trace + RCLike.re Y.trace }, A.kyFanTraceNorm ≤ r := by
    rintro _ ⟨X, Y, hX, hY, rfl, rfl⟩
    calc (X - Y).kyFanTraceNorm = (X + -Y).kyFanTraceNorm := by rw [sub_eq_add_neg]
      _ ≤ X.kyFanTraceNorm + (-Y).kyFanTraceNorm := kyFanTraceNorm_add_le X (-Y)
      _ = RCLike.re X.trace + RCLike.re Y.trace := by
          rw [kyFanTraceNorm_neg, hX.traceNorm_eq_re_trace, hY.traceNorm_eq_re_trace]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨A.kyFanTraceNorm, hle⟩ ⟨X₀, Y₀, hX₀, hY₀, hsub₀, hsum₀.symm⟩
  · exact le_csInf ⟨RCLike.re X₀.trace + RCLike.re Y₀.trace, X₀, Y₀, hX₀, hY₀, hsub₀, rfl⟩ hle

end VariationalSDP

/-! ### 4. Concrete `[Nontrivial]` `Fin 2` Witness -/

section Witness

/-- Concrete `[Nontrivial]` `Fin 2` witness on the Pauli `Z` matrix `Z = diag(1, -1)` over `ℂ`:
`Z` is Hermitian and traceless with `Z.kyFanTraceNorm = 2`, half trace norm `1`, primal attainment
by `S = diag(1, 0)`, and dual effect attainment by `R = diag(1, 0)` with `‖toEuclideanCLM Z‖ = 1`
strictly saturating the Hölder bound on `S - R` vs `Z`. -/
theorem pauliZ_traceNorm_duality_witness_fin_two :
    let Z : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
    let S : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
    let R : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
    Z.IsHermitian ∧ Z.trace = 0 ∧ Z.kyFanTraceNorm = 2 ∧ Z.kyFanTraceNorm / 2 = 1 ∧
      S.PosSemidef ∧ (S - Z).PosSemidef ∧ RCLike.re S.trace = 1 ∧
      R.PosSemidef ∧ (1 - R).PosSemidef ∧ RCLike.re (R * Z).trace = 1 ∧
      ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Z‖ = 1 ∧
      RCLike.re (Z * Z).trace = ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Z‖ * Z.kyFanTraceNorm := by
  let Z : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  let S : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
  let R : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
  have hZ_herm : Z.IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun i ↦ ?_)
    fin_cases i <;> simp
  have hZ_tr : Z.trace = 0 := by
    simp [Z, trace_diagonal, Fin.sum_univ_two]
  have hZ_tn : Z.kyFanTraceNorm = 2 := by
    rw [traceNorm_diagonal, Fin.sum_univ_two]
    norm_num
  have hS_psd : S.PosSemidef := PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> simp
  have hSZ_psd : (S - Z).PosSemidef := by
    have hdiag : S - Z = diagonal ![0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S, Z]
    rw [hdiag]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have h1R_psd : (1 - R).PosSemidef := by
    have hdiag : 1 - R = diagonal ![0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [R]
    rw [hdiag]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hRZ_tr : RCLike.re (R * Z).trace = 1 := by
    have hmul : R * Z = diagonal ![1, 0] := by
      rw [diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hmul, trace_diagonal, Fin.sum_univ_two]
    simp
  have hZ_norm : ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Z‖ = 1 := by
    rw [l2_opNorm_toEuclideanCLM, l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![1, -1] : Fin 2 → ℂ) 0
  have hZZ_tr : RCLike.re (Z * Z).trace = 2 := by
    have hmul : Z * Z = 1 := by
      rw [diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hmul, trace_one, Fintype.card_fin]
    norm_num
  refine ⟨hZ_herm, hZ_tr, hZ_tn, by norm_num [hZ_tn], hS_psd, hSZ_psd, ?_, hS_psd, h1R_psd,
    hRZ_tr, hZ_norm, ?_⟩
  · simp [trace_diagonal, Fin.sum_univ_two]
  · rw [hZZ_tr, hZ_norm, hZ_tn, one_mul]

end Witness

end Matrix
