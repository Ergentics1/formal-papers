module

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.InformationTheory.QuantumChannel.Channel
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.InformationTheory.QuantumEntropy.Multipartite
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Data.EReal.Operations
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Quantum Relative Entropy Convexity, Data Processing, and Subadditivity Equality

For finite-dimensional matrix algebras over `[RCLike 𝕜]`, this module establishes isometric and
Kronecker-product invariance of Umegaki relative entropy `Matrix.relativeEntropy`, positive
homogeneity and Lieb–Lindblad–Uhlmann joint convexity via the Effros–Kiefer integral perspective,
monotonicity under bipartite partial traces via signed-permutation unitary twirling, the quantum
data processing inequality for Kraus maps, `Matrix.IsCPTP`, and `QuantumInformation.QuantumChannel`,
and the relative-entropy representation and product-state equality characterization of von Neumann
entropy subadditivity, together with a strict channel-contraction witness.

## Main declarations

- `Matrix.ker_mulVecLin_conj_le_iff_of_conjTranspose_mul_self`,
  `Matrix.relativeEntropy_conj_isometry`.
- `Matrix.PosSemidef.vonNeumannEntropy_kronecker`,
  `Matrix.IsDensityMatrix.vonNeumannEntropy_kronecker`,
  `Matrix.PosSemidef.relativeEntropy_kronecker_right_of_isDensityMatrix`,
  `Matrix.PosSemidef.relativeEntropy_kronecker_left_of_isDensityMatrix`.
- `Matrix.IsHermitian.relativeEntropy_smul`, `Matrix.PosSemidef.relativeEntropy_add_le`,
  `Matrix.PosSemidef.relativeEntropy_smul_add_smul_le`, `Matrix.PosSemidef.relativeEntropy_sum_le`,
  `Matrix.PosSemidef.relativeEntropy_sum_smul_le`.
- `Matrix.PosSemidef.relativeEntropy_sum_kraus_le`, `Matrix.IsCPTP.relativeEntropy_le`,
  `QuantumInformation.QuantumChannel.relativeEntropy_ofMatrix_le`,
  `QuantumInformation.QuantumChannel.relativeEntropy_le`.
- `Matrix.PosSemidef.ker_kronecker_partialTrace_le`,
  `Matrix.PosSemidef.relativeEntropy_partialTrace_kronecker`,
  `Matrix.IsDensityMatrix.relativeEntropy_partialTrace_kronecker`,
  `Matrix.IsDensityMatrix.vonNeumannEntropy_eq_partialTraceRight_add_partialTraceLeft_iff`,
  `QuantumInformation.exists_quantumChannel_replace_relativeEntropy_lt`.
-/

public section
noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Matrix
/-! ### Section 1: Isometric Embedding and Permutation Invariance of Relative Entropy -/
section IsometryInvariance

private lemma mulVec_eq_zero_of_conjTranspose_mul_self {𝕜 m n : Type*} [Semiring 𝕜] [StarRing 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) {v : m → 𝕜}
    (hv : W *ᵥ v = 0) : v = 0 := by
  rw [← one_mulVec v, ← hW, ← mulVec_mulVec, hv, mulVec_zero]

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) preserves and reflects kernel inclusion of
`mulVecLin` for arbitrary square matrices `ρ` and `σ`. -/
theorem ker_mulVecLin_conj_le_iff_of_conjTranspose_mul_self {𝕜 m n : Type*} [CommSemiring 𝕜]
    [StarRing 𝕜] [Fintype m] [DecidableEq m] [Fintype n] {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    (ρ σ : Matrix m m 𝕜) :
    LinearMap.ker (W * σ * Wᴴ).mulVecLin ≤ LinearMap.ker (W * ρ * Wᴴ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  refine ⟨fun h v hv ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    have hw : Wᴴ *ᵥ (W *ᵥ v) = v := by rw [mulVec_mulVec, hW, one_mulVec]
    have hx : W *ᵥ v ∈ LinearMap.ker (W * σ * Wᴴ).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        hw, hv, mulVec_zero]
    have hρx := h hx
    rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      hw] at hρx
    exact mulVec_eq_zero_of_conjTranspose_mul_self hW hρx
  · rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec] at hx ⊢
    have hx' : Wᴴ *ᵥ x ∈ LinearMap.ker σ.mulVecLin :=
      LinearMap.mem_ker.mpr (mulVec_eq_zero_of_conjTranspose_mul_self hW hx)
    have h0 : ρ *ᵥ (Wᴴ *ᵥ x) = 0 := by simpa using LinearMap.mem_ker.mp (h hx')
    rw [h0, mulVec_zero]

/-- Umegaki relative entropy is invariant under isometric conjugation `X ↦ W * X * Wᴴ`
(`Wᴴ * W = 1`) for all matrices `ρ` and `σ`. -/
theorem relativeEntropy_conj_isometry {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    (ρ σ : Matrix m m 𝕜) :
    (W * ρ * Wᴴ).relativeEntropy (W * σ * Wᴴ) = ρ.relativeEntropy σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hkerW := (ker_mulVecLin_conj_le_iff_of_conjTranspose_mul_self hW ρ σ).mpr hker
    rw [relativeEntropy_of_ker_le hkerW, relativeEntropy_of_ker_le hker,
      cfc_conj_of_conjTranspose_mul_self hW Real.log_zero ρ,
      cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ]
    have hmul : W * ρ * Wᴴ * (W * cfc Real.log ρ * Wᴴ - W * cfc Real.log σ * Wᴴ) =
        W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      calc W * ρ * Wᴴ * (W * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ)
          = W * ρ * (Wᴴ * W) * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ := by
              simp only [Matrix.mul_assoc]
        _ = W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by
              rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, trace_conj_of_conjTranspose_mul_self hW]
  · rw [relativeEntropy_of_not_ker_le
        (mt (ker_mulVecLin_conj_le_iff_of_conjTranspose_mul_self hW ρ σ).mp hker),
      relativeEntropy_of_not_ker_le hker]

private lemma permIsometry_conjTranspose_mul_self {𝕜 m n : Type*} [Semiring 𝕜] [StarRing 𝕜]
    [DecidableEq m] [Fintype n] (e : n ≃ m) :
    let W : Matrix n m 𝕜 := (1 : Matrix m m 𝕜).submatrix e id; Wᴴ * W = 1 := by
  ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
    Matrix.one_apply]
  rw [Fintype.sum_eq_single (e.symm i)]; · simp
  · intro k hk; simp [show e k ≠ i from fun h ↦ hk (e.injective (by simpa using h))]

private lemma submatrix_equiv_eq_permIsometry_conj {𝕜 m n : Type*} [Semiring 𝕜] [StarRing 𝕜]
    [Fintype m] [DecidableEq m] (e : n ≃ m) (X : Matrix m m 𝕜) :
    X.submatrix e e = let W : Matrix n m 𝕜 := (1 : Matrix m m 𝕜).submatrix e id; W * X * Wᴴ := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply]

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves Umegaki relative
entropy. -/
private theorem relativeEntropy_submatrix_equiv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (e : n ≃ m) (ρ σ : Matrix m m 𝕜) :
    (ρ.submatrix e e).relativeEntropy (σ.submatrix e e) = ρ.relativeEntropy σ := by
  rw [submatrix_equiv_eq_permIsometry_conj e ρ, submatrix_equiv_eq_permIsometry_conj e σ]
  exact relativeEntropy_conj_isometry (permIsometry_conjTranspose_mul_self e) ρ σ
end IsometryInvariance

/-! ### Section 2: Kronecker Tensor Identities for Von Neumann and Relative Entropy -/
section KroneckerEntropy

private lemma IsHermitian.trace_eq_ofReal_re {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) : A.trace = (RCLike.re A.trace : 𝕜) := by
  classical
  have h1 := hA.trace_cfc id
  rw [show cfc id A = A from cfc_id' ℝ A hA.isSelfAdjoint] at h1; rw [h1, map_sum]; simp

private lemma IsHermitian.trace_mul_cfc_eq_ofReal_re {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {A : Matrix m m 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f A).trace = (RCLike.re (A * cfc f A).trace : 𝕜) := by
  rw [hA.mul_cfc, hA.trace_cfc, map_sum]; simp

private lemma kronecker_conj {𝕜 m₁ m₂ n₁ n₂ : Type*} [CommSemiring 𝕜] [StarRing 𝕜] [Fintype m₂]
    [Fintype n₂] (U : Matrix m₁ m₂ 𝕜) (V : Matrix n₁ n₂ 𝕜) (A : Matrix m₂ m₂ 𝕜)
    (B : Matrix n₂ n₂ 𝕜) : (U ⊗ₖ V) * (A ⊗ₖ B) * (U ⊗ₖ V)ᴴ = (U * A * Uᴴ) ⊗ₖ (V * B * Vᴴ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

private lemma kronecker_isometry {𝕜 m₁ m₂ n₁ n₂ : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    [Fintype m₁] [DecidableEq m₂] [Fintype n₁] [DecidableEq n₂] {U : Matrix m₁ m₂ 𝕜}
    {V : Matrix n₁ n₂ 𝕜} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

section DecidableKronecker
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma PosDef.vonNeumannEntropy_kronecker_aux {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) : (A ⊗ₖ B).vonNeumannEntropy =
      RCLike.re B.trace * A.vonNeumannEntropy + RCLike.re A.trace * B.vonNeumannEntropy := by
  rw [(hA.kronecker hB).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hA.cfc_log_kronecker hB, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one,
    trace_add, trace_kronecker, trace_kronecker, hA.1.trace_mul_cfc_eq_ofReal_re,
    hB.1.trace_mul_cfc_eq_ofReal_re, hA.1.trace_eq_ofReal_re, hB.1.trace_eq_ofReal_re,
    ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_add, RCLike.ofReal_re,
    RCLike.ofReal_re, RCLike.ofReal_re, hA.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hB.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]; ring

/-- For positive semidefinite matrices `A` and `B`,
`S(A ⊗ₖ B) = (re Tr B) * S(A) + (re Tr A) * S(B)`. -/
theorem PosSemidef.vonNeumannEntropy_kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).vonNeumannEntropy =
      RCLike.re B.trace * A.vonNeumannEntropy + RCLike.re A.trace * B.vonNeumannEntropy := by
  have hWA := conjTranspose_mul_supportIsometry hA
  have hWB := conjTranspose_mul_supportIsometry hB
  have hconj : (supportIsometry hA ⊗ₖ supportIsometry hB) *
      (supportState hA ⊗ₖ supportState hB) * (supportIsometry hA ⊗ₖ supportIsometry hB)ᴴ =
      A ⊗ₖ B := by
    rw [kronecker_conj, supportIsometry_conj_supportState hA, supportIsometry_conj_supportState hB]
  have hent := vonNeumannEntropy_conj_of_conjTranspose_mul_self (kronecker_isometry hWA hWB)
    (supportState hA ⊗ₖ supportState hB)
  have hentA : (supportState hA).vonNeumannEntropy = A.vonNeumannEntropy := by
    simpa only [supportIsometry_conj_supportState hA] using
      (vonNeumannEntropy_conj_of_conjTranspose_mul_self hWA (supportState hA)).symm
  have hentB : (supportState hB).vonNeumannEntropy = B.vonNeumannEntropy := by
    simpa only [supportIsometry_conj_supportState hB] using
      (vonNeumannEntropy_conj_of_conjTranspose_mul_self hWB (supportState hB)).symm
  rwa [hconj, (posDef_supportState hA).vonNeumannEntropy_kronecker_aux (posDef_supportState hB),
    trace_supportState hA, trace_supportState hB, hentA, hentB] at hent

/-- Von Neumann entropy is additive under Kronecker products of density matrices:
`S(A ⊗ₖ B) = S(A) + S(B)`. -/
theorem IsDensityMatrix.vonNeumannEntropy_kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) :
    (A ⊗ₖ B).vonNeumannEntropy = A.vonNeumannEntropy + B.vonNeumannEntropy := by
  rw [hA.posSemidef.vonNeumannEntropy_kronecker hB.posSemidef, hA.re_trace, hB.re_trace, one_mul,
    one_mul]

private lemma supportIsometry_conj_of_ker_le {ρ σ : Matrix m m 𝕜} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    supportIsometry hσ * ((supportIsometry hσ)ᴴ * ρ * supportIsometry hσ) *
      (supportIsometry hσ)ᴴ = ρ := by
  let U := supportIsometry hσ; let Q : Matrix m m 𝕜 := 1 - U * Uᴴ
  have hQ_herm := (posSemidef_one_sub_supportIsometry_mul_conjTranspose hσ).isHermitian
  have hσQ : σ * Q = 0 := by
    have h0 : (Q * σ)ᴴ = 0 := by
      dsimp [Q]; rw [one_sub_supportIsometry_mul_conjTranspose_mul hσ, conjTranspose_zero]
    rwa [conjTranspose_mul, hσ.1.eq, hQ_herm.eq] at h0
  have hρQ : ρ * Q = 0 := by
    ext i j; have hcol : (fun k ↦ Q k j) ∈ LinearMap.ker σ.mulVecLin := by
      rw [LinearMap.mem_ker]; ext k
      simpa [mulVec, dotProduct, Matrix.mul_apply] using congrArg (fun M ↦ M k j) hσQ
    simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun (LinearMap.mem_ker.mp (hker hcol)) i
  have hQρ : Q * ρ = 0 := by
    have h0 := congrArg conjTranspose hρQ
    rwa [conjTranspose_mul, hρ.1.eq, hQ_herm.eq, conjTranspose_zero] at h0
  have hPρ : U * Uᴴ * ρ = ρ := (sub_eq_zero.mp (by simpa [Q, sub_mul] using hQρ)).symm
  have hρP : ρ * (U * Uᴴ) = ρ := (sub_eq_zero.mp (by simpa [Q, mul_sub] using hρQ)).symm
  calc U * (Uᴴ * ρ * U) * Uᴴ = (U * Uᴴ * ρ) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hPρ, hρP]

/-- Tensoring on the right with a density matrix `τ` leaves Umegaki relative entropy invariant:
`D(ρ ⊗ₖ τ ‖ σ ⊗ₖ τ) = D(ρ ‖ σ)` for positive semidefinite `ρ` and `σ`. -/
theorem PosSemidef.relativeEntropy_kronecker_right_of_isDensityMatrix {ρ σ : Matrix m m 𝕜}
    {τ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hτ : τ.IsDensityMatrix) :
    (ρ ⊗ₖ τ).relativeEntropy (σ ⊗ₖ τ) = ρ.relativeEntropy σ := by
  let τ₀ := supportState hτ.posSemidef
  have h1m : (1 : Matrix m m 𝕜)ᴴ * (1 : Matrix m m 𝕜) = 1 := by rw [conjTranspose_one, mul_one]
  have hWτ := kronecker_isometry h1m (conjTranspose_mul_supportIsometry hτ.posSemidef)
  have hconjτ (M : Matrix m m 𝕜) :
      ((1 : Matrix m m 𝕜) ⊗ₖ supportIsometry hτ.posSemidef) * (M ⊗ₖ τ₀) *
        ((1 : Matrix m m 𝕜) ⊗ₖ supportIsometry hτ.posSemidef)ᴴ = M ⊗ₖ τ := by
    rw [kronecker_conj, one_mul, conjTranspose_one, mul_one,
      supportIsometry_conj_supportState hτ.posSemidef]
  have hτ₀_pd : τ₀.PosDef := posDef_supportState hτ.posSemidef
  have hτ₀_dm : τ₀.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hτ₀_pd.posSemidef, (trace_supportState hτ.posSemidef).trans hτ.trace⟩
  have hrelWτ : (ρ ⊗ₖ τ).relativeEntropy (σ ⊗ₖ τ) = (ρ ⊗ₖ τ₀).relativeEntropy (σ ⊗ₖ τ₀) := by
    simpa only [hconjτ ρ, hconjτ σ] using
      relativeEntropy_conj_isometry hWτ (ρ ⊗ₖ τ₀) (σ ⊗ₖ τ₀)
  rw [hrelWτ]
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · let Uσ := supportIsometry hσ; let σ₀ := supportState hσ; let ρ₀ := Uσᴴ * ρ * Uσ
    let oneτ : Matrix (SupportIdx hτ.posSemidef) (SupportIdx hτ.posSemidef) 𝕜 := 1
    have hUσ : Uσᴴ * Uσ = 1 := conjTranspose_mul_supportIsometry hσ
    have h1τ : oneτᴴ * oneτ = 1 := by dsimp [oneτ]; rw [conjTranspose_one, mul_one]
    have hρ_conj : Uσ * ρ₀ * Uσᴴ = ρ := supportIsometry_conj_of_ker_le hρ hσ hker
    have hσ_conj : Uσ * σ₀ * Uσᴴ = σ := supportIsometry_conj_supportState hσ
    have hρ₀ : ρ₀.PosSemidef := hρ.conjTranspose_mul_mul_same Uσ
    have hσ₀ : σ₀.PosDef := posDef_supportState hσ
    have hrel1 : (ρ ⊗ₖ τ₀).relativeEntropy (σ ⊗ₖ τ₀) = (ρ₀ ⊗ₖ τ₀).relativeEntropy (σ₀ ⊗ₖ τ₀) := by
      have hc1 : (Uσ ⊗ₖ oneτ) * (ρ₀ ⊗ₖ τ₀) * (Uσ ⊗ₖ oneτ)ᴴ = ρ ⊗ₖ τ₀ := by
        dsimp [oneτ]; rw [kronecker_conj, hρ_conj, one_mul, conjTranspose_one, mul_one]
      have hc2 : (Uσ ⊗ₖ oneτ) * (σ₀ ⊗ₖ τ₀) * (Uσ ⊗ₖ oneτ)ᴴ = σ ⊗ₖ τ₀ := by
        dsimp [oneτ]; rw [kronecker_conj, hσ_conj, one_mul, conjTranspose_one, mul_one]
      simpa only [hc1, hc2] using relativeEntropy_conj_isometry
        (kronecker_isometry hUσ h1τ) (ρ₀ ⊗ₖ τ₀) (σ₀ ⊗ₖ τ₀)
    have hrel2 : ρ.relativeEntropy σ = ρ₀.relativeEntropy σ₀ := by
      simpa only [hρ_conj, hσ_conj] using relativeEntropy_conj_isometry hUσ ρ₀ σ₀
    have hker₀ : LinearMap.ker σ₀.mulVecLin ≤ LinearMap.ker ρ₀.mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hσ₀.mulVec_injective]; exact bot_le
    have hker₀τ : LinearMap.ker (σ₀ ⊗ₖ τ₀).mulVecLin ≤ LinearMap.ker (ρ₀ ⊗ₖ τ₀).mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr (hσ₀.kronecker hτ₀_pd).mulVec_injective]; exact bot_le
    rw [hrel1, hrel2,
      (hρ₀.kronecker hτ₀_pd.posSemidef).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
        hker₀τ, hρ₀.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₀,
      hρ₀.vonNeumannEntropy_kronecker hτ₀_dm.posSemidef, hτ₀_dm.re_trace, one_mul,
      hσ₀.cfc_log_kronecker hτ₀_pd, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one,
      mul_one, trace_add, trace_kronecker, trace_kronecker, hτ₀_dm.trace, mul_one,
      hρ₀.isHermitian.trace_eq_ofReal_re, hτ₀_pd.1.trace_mul_cfc_eq_ofReal_re, ← RCLike.ofReal_mul,
      map_add, RCLike.ofReal_re, RCLike.ofReal_re,
      hτ₀_pd.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]; congr 1; ring
  · have hnot : ¬LinearMap.ker (σ ⊗ₖ τ₀).mulVecLin ≤ LinearMap.ker (ρ ⊗ₖ τ₀).mulVecLin := by
      intro hle; apply hker; intro v hv; rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
      obtain ⟨k₀⟩ := hτ₀_dm.nonempty
      let e₀ : SupportIdx hτ.posSemidef → 𝕜 := Pi.single k₀ (1 : 𝕜)
      have he₀_ne : e₀ ≠ 0 := fun h ↦
        (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [e₀] using congrFun h k₀)
      have hτe_ne : τ₀ *ᵥ e₀ ≠ 0 := fun h0 ↦ he₀_ne (hτ₀_pd.mulVec_injective (by simpa using h0))
      obtain ⟨k₁, hk₁⟩ := Function.ne_iff.mp hτe_ne
      have hw_ker : (fun p : m × SupportIdx hτ.posSemidef ↦ v p.1 * e₀ p.2) ∈
          LinearMap.ker (σ ⊗ₖ τ₀).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply,
          PaperLib.LinearAlgebra.Matrix.kronecker_mulVec_mul]
        ext p; simp [hv]
      have hρw := LinearMap.mem_ker.mp (hle hw_ker)
      rw [mulVecLin_apply, PaperLib.LinearAlgebra.Matrix.kronecker_mulVec_mul] at hρw
      ext i; exact (mul_eq_zero.mp (congrFun hρw (i, k₁))).resolve_right hk₁
    rw [relativeEntropy_of_not_ker_le hnot, relativeEntropy_of_not_ker_le hker]

/-- Tensoring on the left with a density matrix `τ` leaves Umegaki relative entropy invariant:
`D(τ ⊗ₖ ρ ‖ τ ⊗ₖ σ) = D(ρ ‖ σ)` for positive semidefinite `ρ` and `σ`. -/
theorem PosSemidef.relativeEntropy_kronecker_left_of_isDensityMatrix {τ : Matrix m m 𝕜}
    {ρ σ : Matrix n n 𝕜} (hτ : τ.IsDensityMatrix) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (τ ⊗ₖ ρ).relativeEntropy (τ ⊗ₖ σ) = ρ.relativeEntropy σ := by
  rw [← submatrix_prodComm_kronecker ρ τ, ← submatrix_prodComm_kronecker σ τ,
    relativeEntropy_submatrix_equiv, hρ.relativeEntropy_kronecker_right_of_isDensityMatrix hσ hτ]

end DecidableKronecker
end KroneckerEntropy

/-! ### Section 3: Positive Homogeneity and Joint Convexity of Umegaki Relative Entropy -/
section JointConvexity

private lemma scalar_kl_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log a - a * Real.log b - a + b =
      ∫ s in (0 : ℝ)..1, (1 - s) * ((a - b) ^ 2 / (s * a + (1 - s) * b)) := by
  let F : ℝ → ℝ := fun s ↦ a * Real.log (s * a + (1 - s) * b) - (a - b) * s
  let f' : ℝ → ℝ := fun s ↦ (1 - s) * ((a - b) ^ 2 / (s * a + (1 - s) * b))
  have hden_pos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < s * a + (1 - s) * b := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    rcases hs.1.eq_or_lt with rfl | _; · simpa using hb
    nlinarith [hs.2]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f' s) s := fun s hs ↦ by
    have hne := (hden_pos s hs).ne'
    have hu : HasDerivAt (fun t : ℝ ↦ t * a + (1 - t) * b) (1 * a + (0 - 1) * b) s :=
      ((hasDerivAt_id s).mul_const a).add
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const b)
    rw [show (1 : ℝ) * a + (0 - 1) * b = a - b by ring] at hu
    refine (((hu.log hne).const_mul a).sub ((hasDerivAt_id s).const_mul (a - b))).congr_deriv ?_
    apply mul_right_cancel₀ hne
    calc (a * ((a - b) / (s * a + (1 - s) * b)) - (a - b) * 1) * (s * a + (1 - s) * b)
        = a * ((a - b) / (s * a + (1 - s) * b) * (s * a + (1 - s) * b)) -
            (a - b) * (s * a + (1 - s) * b) := by ring
      _ = (1 - s) * ((a - b) ^ 2 / (s * a + (1 - s) * b) * (s * a + (1 - s) * b)) := by
            rw [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]; ring
      _ = f' s * (s * a + (1 - s) * b) := by dsimp only [f']; ring
  have hcont : ContinuousOn f' (Set.uIcc (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).mul <| ContinuousOn.div continuousOn_const
      ((continuousOn_id.mul continuousOn_const).add
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))
      fun s hs ↦ (hden_pos s hs).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; dsimp [F]
  rw [show (1 : ℝ) * a + (1 - 1) * b = a by ring, show (0 : ℝ) * a + (1 - 0) * b = b by ring]; ring

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun x ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (t : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ t, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ t, f i a) l (𝓝 (∑ i ∈ t, g i)) := by
  classical induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section KieferNoDecidable
variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

private def kieferOp (A B : Matrix m m 𝕜) (s : ℝ) (Z : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  s • (A * Z) + (1 - s) • (Z * B)

private lemma kiefer_inner_symm {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (s : ℝ) (X Y : Matrix m m 𝕜) :
    RCLike.re (Xᴴ * kieferOp A B s Y).trace = RCLike.re (Yᴴ * kieferOp A B s X).trace := by
  dsimp only [kieferOp]
  rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, trace_add,
    trace_add, trace_smul, trace_smul, trace_smul, trace_smul, map_add, map_add,
    RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul,
    RCLike.re_ofReal_mul]
  have h1 : RCLike.re (Xᴴ * (A * Y)).trace = RCLike.re (Yᴴ * (A * X)).trace := by
    have hconj : (Yᴴ * (A * X))ᴴ = Xᴴ * (A * Y) := by simp [conjTranspose_mul, hA.eq, mul_assoc]
    rw [← hconj, trace_conjTranspose, RCLike.star_def, RCLike.conj_re]
  have h2 : RCLike.re (Xᴴ * (Y * B)).trace = RCLike.re (Yᴴ * (X * B)).trace := by
    have hconj : (Yᴴ * (X * B))ᴴ = B * Xᴴ * Y := by simp [conjTranspose_mul, hB.eq, mul_assoc]
    rw [← Matrix.mul_assoc Xᴴ Y B, trace_mul_cycle, ← hconj, trace_conjTranspose, RCLike.star_def,
      RCLike.conj_re]
  rw [h1, h2]

private lemma kiefer_inner_nonneg {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (Z : Matrix m m 𝕜) :
    0 ≤ RCLike.re (Zᴴ * kieferOp A B s Z).trace := by
  dsimp only [kieferOp]
  rw [mul_add, mul_smul_comm, mul_smul_comm, trace_add, trace_smul, trace_smul, map_add,
    RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
    RCLike.re_ofReal_mul, ← Matrix.mul_assoc Zᴴ A Z, trace_mul_comm Zᴴ (Z * B)]
  exact add_nonneg
    (mul_nonneg hs0 (RCLike.nonneg_iff.mp (hA.conjTranspose_mul_mul_same Z).trace_nonneg |>.1))
    (mul_nonneg (sub_nonneg.mpr hs1)
      (RCLike.nonneg_iff.mp (hB.mul_mul_conjTranspose_same Z).trace_nonneg |>.1))

private lemma PosSemidef.ker_add_le_ker_add {A₁ A₂ B₁ B₂ : Matrix m m 𝕜} (hB₁ : B₁.PosSemidef)
    (hB₂ : B₂.PosSemidef) (h₁ : LinearMap.ker B₁.mulVecLin ≤ LinearMap.ker A₁.mulVecLin)
    (h₂ : LinearMap.ker B₂.mulVecLin ≤ LinearMap.ker A₂.mulVecLin) :
    LinearMap.ker (B₁ + B₂).mulVecLin ≤ LinearMap.ker (A₁ + A₂).mulVecLin := by
  intro v hv; rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  have hv1 : v ∈ LinearMap.ker B₁.mulVecLin := LinearMap.mem_ker.mpr <|
    PosSemidef.mulVec_eq_zero_of_posSemidef_sub hB₁ (B := B₁ + B₂) (by simpa using hB₂) hv
  have hv2 : v ∈ LinearMap.ker B₂.mulVecLin := LinearMap.mem_ker.mpr <|
    PosSemidef.mulVec_eq_zero_of_posSemidef_sub hB₂ (B := B₁ + B₂) (by simpa using hB₁) hv
  have hA1v : A₁ *ᵥ v = 0 := by simpa using LinearMap.mem_ker.mp (h₁ hv1)
  have hA2v : A₂ *ᵥ v = 0 := by simpa using LinearMap.mem_ker.mp (h₂ hv2)
  rw [add_mulVec, hA1v, hA2v, add_zero]

end KieferNoDecidable

section KieferDecidable
variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private abbrev eigOverlap {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i j : m) : ℝ := ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2

private lemma IsHermitian.re_trace_eq_sum_eigenvalues_inner {A B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re A.trace = ∑ i, ∑ j, hA.eigenvalues i * eigOverlap hA hB i j := by
  simpa only [cfc_const_one ℝ B hB.isSelfAdjoint, mul_one, cfc_id' ℝ A hA.isSelfAdjoint] using
    IsHermitian.re_trace_cfc_mul_cfc hA hB (fun x ↦ x) (fun _ ↦ 1)

/-- Positive homogeneity of Umegaki relative entropy for Hermitian matrices: for `0 ≤ c`,
`D(c • A ‖ c • B) = c * D(A ‖ B)`. -/
theorem IsHermitian.relativeEntropy_smul {A B : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).relativeEntropy (c • B) = (c : EReal) * A.relativeEntropy B := by
  rcases hc.eq_or_lt with rfl | hc_pos; · simp
  have hker_eq (M : Matrix m m 𝕜) : LinearMap.ker (c • M).mulVecLin = LinearMap.ker M.mulVecLin :=
    by ext v; simp only [LinearMap.mem_ker, mulVecLin_apply, smul_mulVec,
      smul_eq_zero_iff_right hc_pos.ne']
  by_cases hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
  · have hker_c : LinearMap.ker (c • B).mulVecLin ≤ LinearMap.ker (c • A).mulVecLin := by
      rwa [hker_eq, hker_eq]
    rw [(hA.smul (IsSelfAdjoint.all c)).relativeEntropy_eq_neg_vonNeumannEntropy_sub hker_c,
      hA.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, ← EReal.coe_mul,
      EReal.coe_eq_coe_iff, hA.vonNeumannEntropy_smul c]
    have hA_smul : c • A = cfc (fun x : ℝ ↦ c * x) A := by
      simpa only [cfc_id' ℝ A hA.isSelfAdjoint] using
        (cfc_const_mul c (fun x : ℝ ↦ x) A continuousOn_id).symm
    have hlog_smul : cfc Real.log (c • B) = cfc (fun y : ℝ ↦ Real.log (c * y)) B := by
      symm; simpa [smul_eq_mul] using cfc_comp_smul c Real.log B
        ((B.finite_real_spectrum.image (c • ·)).continuousOn Real.log) hB.isSelfAdjoint
    have hAB : RCLike.re (A * cfc Real.log B).trace =
        ∑ i, ∑ j, hA.eigenvalues i * Real.log (hB.eigenvalues j) * eigOverlap hA hB i j := by
      simpa only [cfc_id' ℝ A hA.isSelfAdjoint] using
        IsHermitian.re_trace_cfc_mul_cfc hA hB (fun x ↦ x) Real.log
    have hcAB : RCLike.re ((c • A) * cfc Real.log (c • B)).trace =
        c * Real.log c * RCLike.re A.trace + c * RCLike.re (A * cfc Real.log B).trace := by
      conv_lhs => rw [hA_smul, hlog_smul]
      rw [IsHermitian.re_trace_cfc_mul_cfc hA hB, hA.re_trace_eq_sum_eigenvalues_inner hB, hAB,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : ⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜 = 0
      · simp [eigOverlap, hij]
      · by_cases hbj : hB.eigenvalues j = 0
        · simp [hA.eigenvalues_eq_zero_of_inner_ne_zero hB hker hij hbj, hbj]
        · rw [Real.log_mul hc_pos.ne' hbj]; ring
    rw [hcAB, Real.negMulLog]; ring
  · have hker_c : ¬LinearMap.ker (c • B).mulVecLin ≤ LinearMap.ker (c • A).mulVecLin := by
      rwa [hker_eq, hker_eq]
    rw [relativeEntropy_of_not_ker_le hker_c, relativeEntropy_of_not_ker_le hker,
      EReal.coe_mul_top_of_pos hc_pos]

private lemma IsHermitian.mul_eigenvectorUnitary {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    A * (hA.eigenvectorUnitary : Matrix m m 𝕜) =
      (hA.eigenvectorUnitary : Matrix m m 𝕜) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
  refine (congrArg (· * (hA.eigenvectorUnitary : Matrix m m 𝕜)) hA.spectral_theorem).trans ?_
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Unitary.coe_star_mul_self, mul_one]

private lemma IsHermitian.star_eigenvectorUnitary_mul {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix m m 𝕜)ᴴ * A =
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (hA.eigenvectorUnitary : Matrix m m 𝕜)ᴴ := by
  refine (congrArg ((hA.eigenvectorUnitary : Matrix m m 𝕜)ᴴ * ·) hA.spectral_theorem).trans ?_
  rw [Unitary.conjStarAlgAut_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  change (star (hA.eigenvectorUnitary : Matrix m m 𝕜) * (hA.eigenvectorUnitary : Matrix m m 𝕜)) *
    diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (hA.eigenvectorUnitary : Matrix m m 𝕜)ᴴ = _
  rw [Unitary.coe_star_mul_self, one_mul]

private def kieferWitness {A B : Matrix m m 𝕜} (hA : A.PosDef) (hB : B.PosDef) (s : ℝ) :
    Matrix m m 𝕜 :=
  let U : Matrix m m 𝕜 := ↑hA.1.eigenvectorUnitary; let V : Matrix m m 𝕜 := ↑hB.1.eigenvectorUnitary
  U * Matrix.of (fun i j ↦
    (((s * hA.1.eigenvalues i + (1 - s) * hB.1.eigenvalues j)⁻¹ : ℝ) : 𝕜) *
      (Uᴴ * (A - B) * V) i j) * Vᴴ

private lemma kieferOp_kieferWitness {A B : Matrix m m 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    kieferOp A B s (kieferWitness hA hB s) = A - B := by
  let U : Matrix m m 𝕜 := ↑hA.1.eigenvectorUnitary; let V : Matrix m m 𝕜 := ↑hB.1.eigenvectorUnitary
  let M : Matrix m m 𝕜 := Matrix.of fun i j ↦
    (((s * hA.1.eigenvalues i + (1 - s) * hB.1.eigenvalues j)⁻¹ : ℝ) : 𝕜) * (Uᴴ * (A - B) * V) i j
  have hAW : A * (U * M * Vᴴ) = U * (diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * M) * Vᴴ := by
    calc A * (U * M * Vᴴ) = (A * U) * M * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * M) * Vᴴ := by
            dsimp only [U]; rw [hA.1.mul_eigenvectorUnitary]; simp only [Matrix.mul_assoc]
  have hWB : (U * M * Vᴴ) * B = U * (M * diagonal (RCLike.ofReal ∘ hB.1.eigenvalues)) * Vᴴ := by
    calc (U * M * Vᴴ) * B = U * M * (Vᴴ * B) := by simp only [Matrix.mul_assoc]
      _ = U * (M * diagonal (RCLike.ofReal ∘ hB.1.eigenvalues)) * Vᴴ := by
            dsimp only [V]; rw [hB.1.star_eigenvectorUnitary_mul]; simp only [Matrix.mul_assoc]
  have hmid : s • (diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * M) +
      (1 - s) • (M * diagonal (RCLike.ofReal ∘ hB.1.eigenvalues)) = Uᴴ * (A - B) * V := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal,
      Function.comp_apply, M, of_apply, RCLike.real_smul_eq_coe_mul]
    set d : ℝ := s * hA.1.eigenvalues i + (1 - s) * hB.1.eigenvalues j
    have hd_pos : 0 < d := by
      have ha := hA.eigenvalues_pos i; have hb := hB.eigenvalues_pos j
      rcases hs0.eq_or_lt with rfl | _; · simpa [d] using hb
      · dsimp [d]; nlinarith
    calc (s : 𝕜) * ((hA.1.eigenvalues i : 𝕜) * ((d⁻¹ : ℝ) * (Uᴴ * (A - B) * V) i j)) +
          ((1 - s : ℝ) : 𝕜) * (((d⁻¹ : ℝ) * (Uᴴ * (A - B) * V) i j) * (hB.1.eigenvalues j : 𝕜))
        = ((d : 𝕜) * (d : 𝕜)⁻¹) * (Uᴴ * (A - B) * V) i j := by dsimp [d]; push_cast; ring
      _ = (Uᴴ * (A - B) * V) i j := by
            rw [mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hd_pos.ne'), one_mul]
  change s • (A * (U * M * Vᴴ)) + (1 - s) • ((U * M * Vᴴ) * B) = A - B; rw [hAW, hWB]
  calc s • (U * (diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * M) * Vᴴ) +
        (1 - s) • (U * (M * diagonal (RCLike.ofReal ∘ hB.1.eigenvalues)) * Vᴴ)
      = U * (s • (diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * M) +
          (1 - s) • (M * diagonal (RCLike.ofReal ∘ hB.1.eigenvalues))) * Vᴴ := by
            rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    _ = (U * Uᴴ) * (A - B) * (V * Vᴴ) := by rw [hmid]; simp only [Matrix.mul_assoc]
    _ = A - B := by
          have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
          have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
          rw [hUU, one_mul, hVV, mul_one]

private lemma kieferWitness_quadForm_eq_sum {A B : Matrix m m 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (s : ℝ) : RCLike.re ((kieferWitness hA hB s)ᴴ * (A - B)).trace =
      ∑ i : m, ∑ j : m, ((hA.1.eigenvalues i - hB.1.eigenvalues j) ^ 2 /
        (s * hA.1.eigenvalues i + (1 - s) * hB.1.eigenvalues j)) * eigOverlap hA.1 hB.1 i j := by
  let U : Matrix m m 𝕜 := ↑hA.1.eigenvectorUnitary; let V : Matrix m m 𝕜 := ↑hB.1.eigenvectorUnitary
  let C : Matrix m m 𝕜 := Uᴴ * (A - B) * V
  let M : Matrix m m 𝕜 := Matrix.of fun i j ↦
    (((s * hA.1.eigenvalues i + (1 - s) * hB.1.eigenvalues j)⁻¹ : ℝ) : 𝕜) * C i j
  have hC_eq : C = diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * (Uᴴ * V) -
      (Uᴴ * V) * diagonal (RCLike.ofReal ∘ hB.1.eigenvalues) := by
    dsimp only [C, U, V]
    rw [mul_sub, sub_mul, hA.1.star_eigenvectorUnitary_mul, Matrix.mul_assoc _ B _,
      hB.1.mul_eigenvectorUnitary]; simp only [Matrix.mul_assoc]
  have hC_entry (i j : m) :
      ‖C i j‖ ^ 2 = (hA.1.eigenvalues i - hB.1.eigenvalues j) ^ 2 * eigOverlap hA.1 hB.1 i j := by
    have hUV : (Uᴴ * V) i j = ⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜 :=
      hA.1.star_eigenvectorUnitary_mul_eigenvectorUnitary_apply hB.1 i j
    have hij : C i j = ((hA.1.eigenvalues i - hB.1.eigenvalues j : ℝ) : 𝕜) *
        ⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜 := by
      simp only [hC_eq, Matrix.sub_apply, diagonal_mul, mul_diagonal, Function.comp_apply, hUV]
      push_cast; ring
    rw [hij, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
  have htr : ((U * M * Vᴴ)ᴴ * (A - B)).trace = (Mᴴ * C).trace := by
    calc ((U * M * Vᴴ)ᴴ * (A - B)).trace = (V * ((Mᴴ * Uᴴ) * (A - B))).trace := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Mᴴ * C).trace := by rw [trace_mul_comm V]; simp only [Matrix.mul_assoc, C]
  change RCLike.re ((U * M * Vᴴ)ᴴ * (A - B)).trace = _
  rw [htr, trace]; simp only [diag_apply, Matrix.mul_apply, map_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [conjTranspose_apply, M, of_apply]
  set d : ℝ := (s * hA.1.eigenvalues i + (1 - s) * hB.1.eigenvalues j)⁻¹; set z : 𝕜 := C i j
  have hprod : star ((d : 𝕜) * z) * z = ((d * ‖z‖ ^ 2 : ℝ) : 𝕜) := by
    rw [star_mul', RCLike.star_def, RCLike.conj_ofReal, mul_assoc, RCLike.conj_mul]; push_cast; rfl
  rw [hprod, RCLike.ofReal_re, hC_entry i j]; dsimp [d]; rw [div_eq_inv_mul]; ring

private lemma kieferTerm_intervalIntegrable {A B : Matrix m m 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (i j : m) : IntervalIntegrable
      (fun s : ℝ ↦ (1 - s) * (((hA.1.eigenvalues i - hB.1.eigenvalues j) ^ 2 /
        (s * hA.1.eigenvalues i + (1 - s) * hB.1.eigenvalues j)) * eigOverlap hA.1 hB.1 i j))
      MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable <|
    (continuousOn_const.sub continuousOn_id).mul ((ContinuousOn.div continuousOn_const
      ((continuousOn_id.mul continuousOn_const).add
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)) ?_).mul
      continuousOn_const)
  intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
  have ha := hA.eigenvalues_pos i; have hb := hB.eigenvalues_pos j
  rcases hs.1.eq_or_lt with rfl | _; · simpa using hb.ne'
  exact (by nlinarith [hs.2] : 0 < s * hA.1.eigenvalues i + (1 - s) * hB.1.eigenvalues j).ne'

private lemma kieferQuad_intervalIntegrable {A B : Matrix m m 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    IntervalIntegrable
      (fun s : ℝ ↦ (1 - s) * RCLike.re ((kieferWitness hA hB s)ᴴ * (A - B)).trace)
      MeasureTheory.volume 0 1 := by
  rw [show (fun s : ℝ ↦ (1 - s) * RCLike.re ((kieferWitness hA hB s)ᴴ * (A - B)).trace) =
      fun s : ℝ ↦ ∑ i : m, ∑ j : m, (1 - s) * (((hA.1.eigenvalues i - hB.1.eigenvalues j) ^ 2 /
        (s * hA.1.eigenvalues i + (1 - s) * hB.1.eigenvalues j)) * eigOverlap hA.1 hB.1 i j) by
      ext s; simp [kieferWitness_quadForm_eq_sum hA hB s, Finset.mul_sum]]
  exact intervalIntegrable_finset_sum Finset.univ fun i _ ↦
    intervalIntegrable_finset_sum Finset.univ fun j _ ↦ kieferTerm_intervalIntegrable hA hB i j

private lemma PosDef.re_trace_kl_eq_integral {A B : Matrix m m 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace - RCLike.re (A - B).trace =
      ∫ s in (0 : ℝ)..1, (1 - s) * RCLike.re ((kieferWitness hA hB s)ᴴ * (A - B)).trace := by
  have hD : A * (cfc Real.log A - cfc Real.log B) =
      cfc (fun x ↦ x * Real.log x) A * cfc (fun _ : ℝ ↦ (1 : ℝ)) B -
        cfc (fun x : ℝ ↦ x) A * cfc Real.log B := by
    rw [mul_sub, hA.1.mul_cfc, cfc_const_one ℝ B hB.1.isSelfAdjoint, mul_one,
      cfc_id' ℝ A hA.1.isSelfAdjoint]
  have hBtr : RCLike.re B.trace = ∑ i, ∑ j, hB.1.eigenvalues j * eigOverlap hA.1 hB.1 i j := by
    simpa only [cfc_const_one ℝ A hA.1.isSelfAdjoint, one_mul, cfc_id' ℝ B hB.1.isSelfAdjoint] using
      IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1 (fun _ ↦ 1) (fun x ↦ x)
  rw [hD, trace_sub, trace_sub, map_sub, map_sub,
    IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1, IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1,
    hA.1.re_trace_eq_sum_eigenvalues_inner hB.1, hBtr]
  have hsum_eq :
      (∑ i, ∑ j, hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i) * 1 * eigOverlap hA.1 hB.1 i j -
        ∑ i, ∑ j, hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j) * eigOverlap hA.1 hB.1 i j) -
      (∑ i, ∑ j, hA.1.eigenvalues i * eigOverlap hA.1 hB.1 i j -
        ∑ i, ∑ j, hB.1.eigenvalues j * eigOverlap hA.1 hB.1 i j) =
      ∑ i, ∑ j, (hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i) -
        hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j) - hA.1.eigenvalues i +
        hB.1.eigenvalues j) * eigOverlap hA.1 hB.1 i j := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : (∫ s in (0 : ℝ)..1, (1 - s) * RCLike.re ((kieferWitness hA hB s)ᴴ * (A - B)).trace) =
      ∫ s in (0 : ℝ)..1, ∑ i : m, ∑ j : m, (1 - s) *
        (((hA.1.eigenvalues i - hB.1.eigenvalues j) ^ 2 /
          (s * hA.1.eigenvalues i + (1 - s) * hB.1.eigenvalues j)) * eigOverlap hA.1 hB.1 i j) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      simp [kieferWitness_quadForm_eq_sum hA hB s, Finset.mul_sum]
  rw [hsum_eq, hrhs, intervalIntegral_finset_sum Finset.univ fun i _ ↦
    intervalIntegrable_finset_sum Finset.univ fun j _ ↦ kieferTerm_intervalIntegrable hA hB i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦ kieferTerm_intervalIntegrable hA hB i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scalar_kl_eq_integral (hA.eigenvalues_pos i) (hB.eigenvalues_pos j),
    ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

private lemma kieferWitness_quadForm_add_le {A₁ A₂ B₁ B₂ : Matrix m m 𝕜} (hA₁ : A₁.PosDef)
    (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    RCLike.re ((kieferWitness (hA₁.add hA₂) (hB₁.add hB₂) s)ᴴ * ((A₁ + A₂) - (B₁ + B₂))).trace ≤
      RCLike.re ((kieferWitness hA₁ hB₁ s)ᴴ * (A₁ - B₁)).trace +
        RCLike.re ((kieferWitness hA₂ hB₂ s)ᴴ * (A₂ - B₂)).trace := by
  set W := kieferWitness (hA₁.add hA₂) (hB₁.add hB₂) s
  set W₁ := kieferWitness hA₁ hB₁ s; set W₂ := kieferWitness hA₂ hB₂ s
  have hKW := kieferOp_kieferWitness (hA₁.add hA₂) (hB₁.add hB₂) hs0 hs1
  have hKW₁ := kieferOp_kieferWitness hA₁ hB₁ hs0 hs1
  have hKW₂ := kieferOp_kieferWitness hA₂ hB₂ hs0 hs1
  have hK_split : kieferOp (A₁ + A₂) (B₁ + B₂) s W = kieferOp A₁ B₁ s W + kieferOp A₂ B₂ s W := by
    dsimp only [kieferOp]; rw [add_mul, mul_add, smul_add, smul_add]; abel
  have hquad (A B : Matrix m m 𝕜) (hA : A.PosSemidef) (hB : B.PosSemidef) (Wr : Matrix m m 𝕜) :
      0 ≤ RCLike.re (Wrᴴ * kieferOp A B s Wr).trace -
          2 * RCLike.re (Wᴴ * kieferOp A B s Wr).trace +
          RCLike.re (Wᴴ * kieferOp A B s W).trace := by
    have hpos := kiefer_inner_nonneg hA hB hs0 hs1 (Wr - W)
    have hsym := kiefer_inner_symm hA.isHermitian hB.isHermitian s Wr W
    have hexp : (Wr - W)ᴴ * kieferOp A B s (Wr - W) =
        Wrᴴ * kieferOp A B s Wr - Wrᴴ * kieferOp A B s W -
          Wᴴ * kieferOp A B s Wr + Wᴴ * kieferOp A B s W := by
      have hsub : kieferOp A B s (Wr - W) = kieferOp A B s Wr - kieferOp A B s W := by
        dsimp only [kieferOp]; rw [mul_sub, sub_mul, smul_sub, smul_sub]; abel
      rw [conjTranspose_sub, hsub, sub_mul, mul_sub, mul_sub]; abel
    rw [hexp, trace_add, trace_sub, trace_sub, map_add, map_sub, map_sub, hsym] at hpos; linarith
  have h1 := hquad A₁ B₁ hA₁.posSemidef hB₁.posSemidef W₁
  have h2 := hquad A₂ B₂ hA₂.posSemidef hB₂.posSemidef W₂
  have hsum : RCLike.re (Wᴴ * kieferOp A₁ B₁ s W).trace +
      RCLike.re (Wᴴ * kieferOp A₂ B₂ s W).trace =
      RCLike.re (Wᴴ * ((A₁ + A₂) - (B₁ + B₂))).trace := by
    rw [← map_add, ← trace_add, ← mul_add, ← hK_split, hKW]
  have hcross : RCLike.re (Wᴴ * (A₁ - B₁)).trace + RCLike.re (Wᴴ * (A₂ - B₂)).trace =
      RCLike.re (Wᴴ * ((A₁ + A₂) - (B₁ + B₂))).trace := by
    rw [← map_add, ← trace_add, ← mul_add, add_sub_add_comm]
  rw [hKW₁] at h1; rw [hKW₂] at h2; linarith

private lemma PosDef.re_trace_relativeEntropy_add_le {A₁ A₂ B₁ B₂ : Matrix m m 𝕜}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    RCLike.re ((A₁ + A₂) * (cfc Real.log (A₁ + A₂) - cfc Real.log (B₁ + B₂))).trace ≤
      RCLike.re (A₁ * (cfc Real.log A₁ - cfc Real.log B₁)).trace +
        RCLike.re (A₂ * (cfc Real.log A₂ - cfc Real.log B₂)).trace := by
  have hmono :
      (∫ s in (0 : ℝ)..1, (1 - s) * RCLike.re
          ((kieferWitness (hA₁.add hA₂) (hB₁.add hB₂) s)ᴴ * ((A₁ + A₂) - (B₁ + B₂))).trace) ≤
        (∫ s in (0 : ℝ)..1, (1 - s) * RCLike.re ((kieferWitness hA₁ hB₁ s)ᴴ * (A₁ - B₁)).trace) +
          ∫ s in (0 : ℝ)..1, (1 - s) * RCLike.re ((kieferWitness hA₂ hB₂ s)ᴴ * (A₂ - B₂)).trace :=
    by rw [← intervalIntegral.integral_add (kieferQuad_intervalIntegrable hA₁ hB₁)
         (kieferQuad_intervalIntegrable hA₂ hB₂)]
       refine intervalIntegral.integral_mono_on zero_le_one
         (kieferQuad_intervalIntegrable (hA₁.add hA₂) (hB₁.add hB₂))
         ((kieferQuad_intervalIntegrable hA₁ hB₁).add (kieferQuad_intervalIntegrable hA₂ hB₂))
         fun s hs ↦ ?_
       rw [← mul_add]; exact mul_le_mul_of_nonneg_left
         (kieferWitness_quadForm_add_le hA₁ hA₂ hB₁ hB₂ hs.1 hs.2) (sub_nonneg.mpr hs.2)
  rw [← (hA₁.add hA₂).re_trace_kl_eq_integral (hB₁.add hB₂),
    ← hA₁.re_trace_kl_eq_integral hB₁, ← hA₂.re_trace_kl_eq_integral hB₂] at hmono
  have htr_eq : RCLike.re ((A₁ + A₂) - (B₁ + B₂)).trace =
      RCLike.re (A₁ - B₁).trace + RCLike.re (A₂ - B₂).trace := by
    rw [← map_add, ← trace_add, add_sub_add_comm]
  linarith

private lemma cfc_shift_smul_one {M : Matrix m m 𝕜} (hM : M.IsHermitian) (ε : ℝ) (f : ℝ → ℝ) :
    cfc f (M + ε • (1 : Matrix m m 𝕜)) = cfc (fun x : ℝ ↦ f (x + ε)) M := by
  have hshift : M + ε • (1 : Matrix m m 𝕜) = cfc (fun x : ℝ ↦ x + ε) M := by
    have h1 := cfc_add_const ε (fun x : ℝ ↦ x) M continuousOn_id hM.isSelfAdjoint
    rw [cfc_id' ℝ M hM.isSelfAdjoint, Algebra.algebraMap_eq_smul_one] at h1; exact h1.symm
  conv_lhs => rw [hshift]
  exact (cfc_comp' f (fun x : ℝ ↦ x + ε) M
    ((M.finite_real_spectrum.image (fun x : ℝ ↦ x + ε)).continuousOn f)
    (continuousOn_id.add continuousOn_const) hM.isSelfAdjoint).symm

private lemma PosSemidef.tendsto_re_trace_kl_add_smul_one {A B : Matrix m m 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    Tendsto (fun ε : ℝ ↦ RCLike.re ((A + ε • (1 : Matrix m m 𝕜)) *
        (cfc Real.log (A + ε • (1 : Matrix m m 𝕜)) -
          cfc Real.log (B + ε • (1 : Matrix m m 𝕜)))).trace)
      (𝓝[>] 0) (𝓝 (RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace)) := by
  have hexpr_eps (ε : ℝ) :
      RCLike.re ((A + ε • (1 : Matrix m m 𝕜)) * (cfc Real.log (A + ε • (1 : Matrix m m 𝕜)) -
          cfc Real.log (B + ε • (1 : Matrix m m 𝕜)))).trace =
        ∑ i : m, ∑ j : m, (((hA.1.eigenvalues i + ε) * Real.log (hA.1.eigenvalues i + ε) -
            (hA.1.eigenvalues i + ε) * Real.log (hB.1.eigenvalues j + ε)) *
          eigOverlap hA.1 hB.1 i j) := by
    have hAε_herm := hA.1.add (isHermitian_one.smul (IsSelfAdjoint.all ε))
    have hA_shift : A + ε • (1 : Matrix m m 𝕜) = cfc (fun x : ℝ ↦ x + ε) A := by
      have h1 := cfc_shift_smul_one hA.1 ε (fun x ↦ x)
      rwa [cfc_id' ℝ _ hAε_herm.isSelfAdjoint] at h1
    have hprodA : (A + ε • (1 : Matrix m m 𝕜)) * cfc Real.log (A + ε • (1 : Matrix m m 𝕜)) =
        cfc (fun x : ℝ ↦ (x + ε) * Real.log (x + ε)) A * cfc (fun _ : ℝ ↦ (1 : ℝ)) B := by
      rw [cfc_const_one ℝ B hB.1.isSelfAdjoint, mul_one, hAε_herm.mul_cfc,
        cfc_shift_smul_one hA.1 ε (fun u ↦ u * Real.log u)]
    have hprodB : (A + ε • (1 : Matrix m m 𝕜)) * cfc Real.log (B + ε • (1 : Matrix m m 𝕜)) =
        cfc (fun x : ℝ ↦ x + ε) A * cfc (fun y : ℝ ↦ Real.log (y + ε)) B := by
      rw [hA_shift, cfc_shift_smul_one hB.1 ε Real.log]
    rw [mul_sub, trace_sub, map_sub, hprodA, hprodB,
      IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1, IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace = _ from
    by simpa only [zero_smul, add_zero] using hexpr_eps 0]; simp_rw [hexpr_eps]
  refine tendsto_sum_finset Finset.univ fun i _ ↦ tendsto_sum_finset Finset.univ fun j _ ↦ ?_
  by_cases hij : ⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜 = 0
  · simp [eigOverlap, hij]
  · refine Tendsto.mul_const _ (Tendsto.sub ?_ ?_)
    · have hc : Continuous fun ε : ℝ ↦
          (hA.1.eigenvalues i + ε) * Real.log (hA.1.eigenvalues i + ε) :=
        Real.continuous_mul_log.comp (continuous_const.add continuous_id)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · by_cases hbj : hB.1.eigenvalues j = 0
      · simp only [hA.1.eigenvalues_eq_zero_of_inner_ne_zero hB.1 hker hij hbj, hbj, zero_add,
          zero_mul]
        simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      · have hc1 : Continuous fun ε : ℝ ↦ hA.1.eigenvalues i + ε :=
          continuous_const.add continuous_id
        have hc2 : ContinuousAt (fun ε : ℝ ↦ Real.log (hB.1.eigenvalues j + ε)) 0 :=
          (Real.continuousAt_log (by simpa using hbj)).comp
            (continuous_const.add continuous_id).continuousAt
        exact (by simpa using (hc1.tendsto 0).mono_left nhdsWithin_le_nhds :
          Tendsto _ _ (𝓝 (hA.1.eigenvalues i))).mul
          (by simpa using hc2.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Subadditivity of Umegaki relative entropy** on the positive semidefinite cone:
`D(A₁ + A₂ ‖ B₁ + B₂) ≤ D(A₁ ‖ B₁) + D(A₂ ‖ B₂)`. -/
theorem PosSemidef.relativeEntropy_add_le {A₁ A₂ B₁ B₂ : Matrix m m 𝕜} (hA₁ : A₁.PosSemidef)
    (hA₂ : A₂.PosSemidef) (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef) :
    (A₁ + A₂).relativeEntropy (B₁ + B₂) ≤ A₁.relativeEntropy B₁ + A₂.relativeEntropy B₂ := by
  have hne_bot₁ : A₁.relativeEntropy B₁ ≠ ⊥ := fun hbot ↦
    EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ hA₁.re_trace_sub_trace_le_relativeEntropy hB₁))
  have hne_bot₂ : A₂.relativeEntropy B₂ ≠ ⊥ := fun hbot ↦
    EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ hA₂.re_trace_sub_trace_le_relativeEntropy hB₂))
  by_cases hker₁ : LinearMap.ker B₁.mulVecLin ≤ LinearMap.ker A₁.mulVecLin
  · by_cases hker₂ : LinearMap.ker B₂.mulVecLin ≤ LinearMap.ker A₂.mulVecLin
    · have hker := PosSemidef.ker_add_le_ker_add hB₁ hB₂ hker₁ hker₂
      rw [relativeEntropy_of_ker_le hker, relativeEntropy_of_ker_le hker₁,
        relativeEntropy_of_ker_le hker₂, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hc2 : Continuous fun ε : ℝ ↦ 2 * ε := continuous_const.mul continuous_id
      have hmul2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (hc2.tendsto 0).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_iff.mpr <|
            Eventually.of_forall fun ε (hε : 0 < ε) ↦ Set.mem_Ioi.mpr (by linarith)⟩
      refine le_of_tendsto_of_tendsto
        (((hA₁.add hA₂).tendsto_re_trace_kl_add_smul_one (hB₁.add hB₂) hker).comp hmul2)
        ((hA₁.tendsto_re_trace_kl_add_smul_one hB₁ hker₁).add
          (hA₂.tendsto_re_trace_kl_add_smul_one hB₂ hker₂))
        (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun ε (hε : 0 < ε) ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [show (A₁ + A₂) + (2 * ε) • (1 : Matrix m m 𝕜) = (A₁ + ε • 1) + (A₂ + ε • 1) by
            rw [two_mul, add_smul]; abel,
          show (B₁ + B₂) + (2 * ε) • (1 : Matrix m m 𝕜) = (B₁ + ε • 1) + (B₂ + ε • 1) by
            rw [two_mul, add_smul]; abel]
      exact ((PosDef.one.smul hε).posSemidef_add hA₁).re_trace_relativeEntropy_add_le
        ((PosDef.one.smul hε).posSemidef_add hA₂) ((PosDef.one.smul hε).posSemidef_add hB₁)
        ((PosDef.one.smul hε).posSemidef_add hB₂)
    · rw [relativeEntropy_of_not_ker_le hker₂, EReal.add_top_of_ne_bot hne_bot₁]; exact le_top
  · rw [relativeEntropy_of_not_ker_le hker₁, EReal.top_add_of_ne_bot hne_bot₂]; exact le_top

/-- **Joint conic/convex inequality for Umegaki relative entropy**: for positive semidefinite
`A₁, A₂, B₁, B₂` and nonnegative weights `t₁, t₂ ≥ 0`,
`D(t₁ • A₁ + t₂ • A₂ ‖ t₁ • B₁ + t₂ • B₂) ≤ t₁ * D(A₁ ‖ B₁) + t₂ * D(A₂ ‖ B₂)`. -/
theorem PosSemidef.relativeEntropy_smul_add_smul_le {A₁ A₂ B₁ B₂ : Matrix m m 𝕜}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    (t₁ • A₁ + t₂ • A₂).relativeEntropy (t₁ • B₁ + t₂ • B₂) ≤
      (t₁ : EReal) * A₁.relativeEntropy B₁ + (t₂ : EReal) * A₂.relativeEntropy B₂ := by
  calc (t₁ • A₁ + t₂ • A₂).relativeEntropy (t₁ • B₁ + t₂ • B₂)
      ≤ (t₁ • A₁).relativeEntropy (t₁ • B₁) + (t₂ • A₂).relativeEntropy (t₂ • B₂) :=
          (hA₁.smul ht₁).relativeEntropy_add_le (hA₂.smul ht₂) (hB₁.smul ht₁) (hB₂.smul ht₂)
    _ = (t₁ : EReal) * A₁.relativeEntropy B₁ + (t₂ : EReal) * A₂.relativeEntropy B₂ := by
          rw [hA₁.1.relativeEntropy_smul hB₁.1 ht₁, hA₂.1.relativeEntropy_smul hB₂.1 ht₂]

/-- Finite-sum subadditivity of Umegaki relative entropy on positive semidefinite families:
`D(∑ i ∈ s, A i ‖ ∑ i ∈ s, B i) ≤ ∑ i ∈ s, D(A i ‖ B i)`. -/
theorem PosSemidef.relativeEntropy_sum_le {ι : Type*} (s : Finset ι) {A B : ι → Matrix m m 𝕜}
    (hA : ∀ i ∈ s, (A i).PosSemidef) (hB : ∀ i ∈ s, (B i).PosSemidef) :
    (∑ i ∈ s, A i).relativeEntropy (∑ i ∈ s, B i) ≤ ∑ i ∈ s, (A i).relativeEntropy (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((hA i (Finset.mem_insert_self i s)).relativeEntropy_add_le
      (posSemidef_sum s fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))
      (hB i (Finset.mem_insert_self i s))
      (posSemidef_sum s fun j hj ↦ hB j (Finset.mem_insert_of_mem hj))).trans <|
      add_le_add le_rfl (ih (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hB j (Finset.mem_insert_of_mem hj)))

/-- **Lieb–Lindblad–Uhlmann joint convexity / positive-combination bound** for finite families of
positive semidefinite matrices and nonnegative weights `p i ≥ 0`:
`D(∑ i ∈ s, p i • A i ‖ ∑ i ∈ s, p i • B i) ≤ ∑ i ∈ s, p i * D(A i ‖ B i)`. -/
theorem PosSemidef.relativeEntropy_sum_smul_le {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    {A B : ι → Matrix m m 𝕜} (hp : ∀ i ∈ s, 0 ≤ p i) (hA : ∀ i ∈ s, (A i).PosSemidef)
    (hB : ∀ i ∈ s, (B i).PosSemidef) :
    (∑ i ∈ s, p i • A i).relativeEntropy (∑ i ∈ s, p i • B i) ≤
      ∑ i ∈ s, (p i : EReal) * (A i).relativeEntropy (B i) :=
  (PosSemidef.relativeEntropy_sum_le s (fun i hi ↦ (hA i hi).smul (hp i hi))
    (fun i hi ↦ (hB i hi).smul (hp i hi))).trans_eq <|
    Finset.sum_congr rfl fun i hi ↦ (hA i hi).1.relativeEntropy_smul (hB i hi).1 (hp i hi)

end KieferDecidable
end JointConvexity

/-! ### Section 4: Partial-Trace Monotonicity and Quantum Data Processing Inequality -/

section DataProcessing

private def boolSign {𝕜 : Type*} [Ring 𝕜] (b : Bool) : 𝕜 := if b then 1 else -1

private lemma star_boolSign {𝕜 : Type*} [Ring 𝕜] [StarRing 𝕜] (b : Bool) :
    star (boolSign (𝕜 := 𝕜) b) = boolSign b := by cases b <;> simp [boolSign]

private lemma boolSign_mul_self {𝕜 : Type*} [Ring 𝕜] (b : Bool) :
    boolSign (𝕜 := 𝕜) b * boolSign b = 1 := by cases b <;> simp [boolSign]

private lemma boolSign_not {𝕜 : Type*} [Ring 𝕜] (b : Bool) :
    boolSign (𝕜 := 𝕜) (!b) = -boolSign b := by cases b <;> simp [boolSign]

private def signedPermMatrix (𝕜 : Type*) {n : Type*} [Ring 𝕜] [DecidableEq n]
    (g : Equiv.Perm n × (n → Bool)) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ if g.1 j = i then boolSign (g.2 j) else 0

private lemma conjTranspose_mul_signedPermMatrix {𝕜 n : Type*} [Ring 𝕜] [StarRing 𝕜]
    [Fintype n] [DecidableEq n] (g : Equiv.Perm n × (n → Bool)) :
    (signedPermMatrix 𝕜 g)ᴴ * signedPermMatrix 𝕜 g = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, conjTranspose_apply, signedPermMatrix, of_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single (g.1 j₁)]
  · by_cases h : j₁ = j₂; · subst h; simp [star_boolSign, boolSign_mul_self]
    · simp [h, g.1.injective.ne (Ne.symm h)]
  · intro i hi; simp [Ne.symm hi]

private lemma one_kronecker_signedPermMatrix_conj_apply {𝕜 m n : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (g : Equiv.Perm n × (n → Bool))
    (X : Matrix (m × n) (m × n) 𝕜) (i₁ i₂ : m) (k₁ k₂ : n) :
    (((1 : Matrix m m 𝕜) ⊗ₖ signedPermMatrix 𝕜 g) * X *
        ((1 : Matrix m m 𝕜) ⊗ₖ signedPermMatrix 𝕜 g)ᴴ) (i₁, k₁) (i₂, k₂) =
      boolSign (g.2 (g.1.symm k₁)) * X (i₁, g.1.symm k₁) (i₂, g.1.symm k₂) *
        boolSign (g.2 (g.1.symm k₂)) := by
  have hL (p : m × n) : (((1 : Matrix m m 𝕜) ⊗ₖ signedPermMatrix 𝕜 g) * X) (i₁, k₁) p =
      boolSign (g.2 (g.1.symm k₁)) * X (i₁, g.1.symm k₁) p := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (i₁, g.1.symm k₁)]; · simp [signedPermMatrix]
    · rintro ⟨j, l⟩ hne
      simp only [kroneckerMap_apply, Matrix.one_apply, signedPermMatrix, of_apply]
      by_cases hj : i₁ = j
      · subst hj; simp [show g.1 l ≠ k₁ from fun h ↦ hne (Prod.ext rfl (by simp [← h]))]
      · simp [hj]
  rw [Matrix.mul_apply]
  simp_rw [hL, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, signedPermMatrix,
    of_apply]
  rw [Fintype.sum_eq_single (i₂, g.1.symm k₂)]; · simp [star_boolSign, mul_assoc]
  · rintro ⟨j, l⟩ hne; by_cases hj : i₂ = j
    · subst hj; simp [show g.1 l ≠ k₂ from fun h ↦ hne (Prod.ext rfl (by simp [← h]))]
    · simp [hj]

private lemma sum_boolSign_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (a b : n) :
    (∑ ε : n → Bool, boolSign (𝕜 := 𝕜) (ε a) * boolSign (ε b)) =
      if a = b then (Fintype.card (n → Bool) : 𝕜) else 0 := by
  by_cases hab : a = b; · subst hab; simp [boolSign_mul_self]
  simp only [hab, ite_false]
  let flip : (n → Bool) ≃ (n → Bool) :=
    { toFun := fun ε ↦ Function.update ε a (!ε a)
      invFun := fun ε ↦ Function.update ε a (!ε a)
      left_inv := fun ε ↦ by ext x; by_cases hx : x = a <;> simp [hx]
      right_inv := fun ε ↦ by ext x; by_cases hx : x = a <;> simp [hx] }
  let S : 𝕜 := ∑ ε : n → Bool, boolSign (𝕜 := 𝕜) (ε a) * boolSign (ε b)
  have hflip : S = -S := by
    dsimp only [S]; conv_lhs => rw [← Equiv.sum_comp flip]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
    dsimp only [flip, Equiv.coe_fn_mk]
    rw [Function.update_self, Function.update_of_ne (Ne.symm hab), boolSign_not, neg_mul]
  have h2S : (2 : 𝕜) * S = 0 := by rw [two_mul]; nth_rw 1 [hflip]; exact neg_add_cancel S
  exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero

private lemma signedPerm_twirl_eq_partialTraceRight_kronecker {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
    (X : Matrix (m × n) (m × n) 𝕜) :
    ∑ g : Equiv.Perm n × (n → Bool), (Fintype.card (Equiv.Perm n × (n → Bool)) : ℝ)⁻¹ •
        (((1 : Matrix m m 𝕜) ⊗ₖ signedPermMatrix 𝕜 g) * X *
          ((1 : Matrix m m 𝕜) ⊗ₖ signedPermMatrix 𝕜 g)ᴴ) =
      X.partialTraceRight ⊗ₖ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)) := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; rw [← Finset.smul_sum, Matrix.smul_apply, Matrix.sum_apply]
  simp only [one_kronecker_signedPermMatrix_conj_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul]
  have hbool (π : Equiv.Perm n) :
      (∑ ε : n → Bool, boolSign (𝕜 := 𝕜) (ε (π.symm k₁)) * X (i₁, π.symm k₁) (i₂, π.symm k₂) *
          boolSign (ε (π.symm k₂))) = X (i₁, π.symm k₁) (i₂, π.symm k₂) *
            if k₁ = k₂ then (Fintype.card (n → Bool) : 𝕜) else 0 := by
    rw [if_congr π.symm.injective.eq_iff.symm rfl rfl,
      ← sum_boolSign_mul (π.symm k₁) (π.symm k₂), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hbool]
  by_cases hk : k₁ = k₂
  · subst hk; simp only [ite_true, ← Finset.sum_mul, mul_one]
    let f : n → 𝕜 := fun k ↦ ∑ π : Equiv.Perm n, X (i₁, π.symm k) (i₂, π.symm k)
    have hf_const (k : n) : f k = f k₁ := by
      let e : Equiv.Perm n ≃ Equiv.Perm n :=
        { toFun := fun π ↦ π.trans (Equiv.swap k₁ k), invFun := fun π ↦ π.trans (Equiv.swap k₁ k)
          left_inv := fun π ↦ by ext x; simp, right_inv := fun π ↦ by ext x; simp }
      dsimp only [f]; rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun π _ ↦ by simp [e]
    have hsum_f : (Fintype.card n : 𝕜) * f k₁ =
        (Fintype.card (Equiv.Perm n) : 𝕜) * X.partialTraceRight i₁ i₂ := by
      have h1 : ∑ k : n, f k = (Fintype.card n : 𝕜) * f k₁ := by simp [hf_const]
      have h2 : ∑ k : n, f k = (Fintype.card (Equiv.Perm n) : 𝕜) * X.partialTraceRight i₁ i₂ := by
        dsimp only [f]; rw [Finset.sum_comm]
        have hinner (π : Equiv.Perm n) :
            (∑ k : n, X (i₁, π.symm k) (i₂, π.symm k)) = X.partialTraceRight i₁ i₂ := by
          rw [partialTraceRight_apply]; exact Equiv.sum_comp π.symm (fun a ↦ X (i₁, a) (i₂, a))
        simp [hinner]
      exact h1.symm.trans h2
    have hn_ne : (Fintype.card n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hperm_ne : (Fintype.card (Equiv.Perm n) : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hbool_ne : (Fintype.card (n → Bool) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hf_val : f k₁ =
        (Fintype.card (Equiv.Perm n) : 𝕜) * X.partialTraceRight i₁ i₂ / (Fintype.card n : 𝕜) := by
      rw [eq_div_iff hn_ne]; linear_combination hsum_f
    change (((Fintype.card (Equiv.Perm n × (n → Bool)) : ℝ)⁻¹ : ℝ) : 𝕜) *
        (f k₁ * (Fintype.card (n → Bool) : 𝕜)) =
      X.partialTraceRight i₁ i₂ * (((Fintype.card n : ℝ)⁻¹ : ℝ) : 𝕜)
    rw [hf_val, Fintype.card_prod]; push_cast; field_simp [hn_ne, hperm_ne, hbool_ne]
  · simp [hk]

private lemma EReal.coe_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]

private lemma sum_inv_card_mul_relativeEntropy {𝕜 p G : Type*} [RCLike 𝕜] [Fintype p]
    [DecidableEq p] [Fintype G] [Nonempty G] (ρ σ : Matrix p p 𝕜) :
    (∑ _ : G, (((Fintype.card G : ℝ)⁻¹ : ℝ) : EReal) * ρ.relativeEntropy σ) =
      ρ.relativeEntropy σ := by
  have hc_pos : 0 < (Fintype.card G : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hc_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [relativeEntropy_of_ker_le hker]; simp_rw [← EReal.coe_mul]
    rw [EReal.coe_finset_sum_aux, EReal.coe_eq_coe_iff, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  · obtain ⟨g₀⟩ := ‹Nonempty G›
    rw [relativeEntropy_of_not_ker_le hker, EReal.coe_mul_top_of_pos hc_pos]
    exact le_antisymm le_top <|
      Finset.single_le_sum (f := fun _ : G ↦ (⊤ : EReal)) (fun _ _ ↦ le_top) (Finset.mem_univ g₀)

/-- **Monotonicity of Umegaki relative entropy under `partialTraceRight`**:
`D(Tr_R ρ ‖ Tr_R σ) ≤ D(ρ ‖ σ)` for positive semidefinite bipartite matrices `ρ, σ`. -/
private theorem PosSemidef.relativeEntropy_partialTraceRight_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ρ σ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ρ.partialTraceRight.relativeEntropy σ.partialTraceRight ≤ ρ.relativeEntropy σ := by
  by_cases hn : Nonempty n
  · let G := Equiv.Perm n × (n → Bool)
    have hτ : ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)).IsDensityMatrix :=
      isDensityMatrix_inv_card_smul_one
    let V : G → Matrix (m × n) (m × n) 𝕜 := fun g ↦ (1 : Matrix m m 𝕜) ⊗ₖ signedPermMatrix 𝕜 g
    have h1m : (1 : Matrix m m 𝕜)ᴴ * (1 : Matrix m m 𝕜) = 1 := by rw [conjTranspose_one, mul_one]
    have hV (g : G) : (V g)ᴴ * V g = 1 :=
      kronecker_isometry h1m (conjTranspose_mul_signedPermMatrix g)
    rw [← hρ.partialTraceRight.relativeEntropy_kronecker_right_of_isDensityMatrix
          hσ.partialTraceRight hτ,
      ← signedPerm_twirl_eq_partialTraceRight_kronecker ρ,
      ← signedPerm_twirl_eq_partialTraceRight_kronecker σ]
    calc (∑ g : G, (Fintype.card G : ℝ)⁻¹ • (V g * ρ * (V g)ᴴ)).relativeEntropy
            (∑ g : G, (Fintype.card G : ℝ)⁻¹ • (V g * σ * (V g)ᴴ))
        ≤ ∑ g : G, (((Fintype.card G : ℝ)⁻¹ : ℝ) : EReal) *
            (V g * ρ * (V g)ᴴ).relativeEntropy (V g * σ * (V g)ᴴ) :=
            PosSemidef.relativeEntropy_sum_smul_le Finset.univ (fun _ _ ↦ by positivity)
              (fun g _ ↦ hρ.mul_mul_conjTranspose_same (V g))
              (fun g _ ↦ hσ.mul_mul_conjTranspose_same (V g))
      _ = ∑ _ : G, (((Fintype.card G : ℝ)⁻¹ : ℝ) : EReal) * ρ.relativeEntropy σ :=
            Finset.sum_congr rfl fun g _ ↦ by
              rw [relativeEntropy_conj_isometry (hV g)]
      _ = ρ.relativeEntropy σ := sum_inv_card_mul_relativeEntropy ρ σ
  · rw [not_nonempty_iff] at hn
    have hρ0 : ρ = 0 := by ext ⟨_, k⟩ _; exact hn.elim k
    have hσ0 : σ = 0 := by ext ⟨_, k⟩ _; exact hn.elim k
    subst hρ0; subst hσ0; simp

/-- **Monotonicity of Umegaki relative entropy under `partialTraceLeft`**:
`D(Tr_L ρ ‖ Tr_L σ) ≤ D(ρ ‖ σ)` for positive semidefinite bipartite matrices `ρ, σ`. -/
private theorem PosSemidef.relativeEntropy_partialTraceLeft_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ρ σ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ρ.partialTraceLeft.relativeEntropy σ.partialTraceLeft ≤ ρ.relativeEntropy σ := by
  have hpt (Y : Matrix (m × n) (m × n) 𝕜) :
      (Y.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m)).partialTraceRight =
        Y.partialTraceLeft := by ext i j; simp [partialTraceRight_apply, partialTraceLeft_apply]
  have hρ_sub : (ρ.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m)).PosSemidef := by
    rw [submatrix_equiv_eq_permIsometry_conj]; exact hρ.mul_mul_conjTranspose_same _
  have hσ_sub : (σ.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m)).PosSemidef := by
    rw [submatrix_equiv_eq_permIsometry_conj]; exact hσ.mul_mul_conjTranspose_same _
  rw [← hpt ρ, ← hpt σ, ← relativeEntropy_submatrix_equiv (Equiv.prodComm n m) ρ σ]
  exact hρ_sub.relativeEntropy_partialTraceRight_le hσ_sub

/-- **Lindblad–Uhlmann Quantum Data Processing Inequality (Kraus form)**: for any trace-preserving
family of rectangular Kraus matrices `K : ι → Matrix k m 𝕜` (`∑ s, (K s)ᴴ * K s = 1`) and positive
semidefinite `ρ, σ : Matrix m m 𝕜`,
`D(∑ s, K s * ρ * (K s)ᴴ ‖ ∑ s, K s * σ * (K s)ᴴ) ≤ D(ρ ‖ σ)`. -/
theorem PosSemidef.relativeEntropy_sum_kraus_le {𝕜 m k ι : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype ι] {K : ι → Matrix k m 𝕜}
    (hK : ∑ s : ι, (K s)ᴴ * K s = 1) {ρ σ : Matrix m m 𝕜} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    (∑ s : ι, K s * ρ * (K s)ᴴ).relativeEntropy (∑ s : ι, K s * σ * (K s)ᴴ) ≤
      ρ.relativeEntropy σ := by
  classical
  let V : Matrix (k × ι) m 𝕜 := Matrix.of fun p j ↦ K p.2 p.1 j
  have hV : Vᴴ * V = 1 := by
    ext j₁ j₂; simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa [Matrix.sum_apply, Matrix.mul_apply] using congrArg (fun M : Matrix m m 𝕜 ↦ M j₁ j₂) hK
  have hpt (X : Matrix m m 𝕜) : (V * X * Vᴴ).partialTraceRight = ∑ s : ι, K s * X * (K s)ᴴ := by
    ext i₁ i₂; simp only [partialTraceRight_apply, Matrix.sum_apply, Matrix.mul_apply,
      conjTranspose_apply, V, of_apply]
  rw [← hpt ρ, ← hpt σ, ← relativeEntropy_conj_isometry hV ρ σ]
  exact (hρ.mul_mul_conjTranspose_same V).relativeEntropy_partialTraceRight_le
    (hσ.mul_mul_conjTranspose_same V)

private lemma kraus_sum_eq_one_of_trace {m k ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [Fintype ι] {L : ι → Matrix k m ℂ}
    (htr : ∀ X : Matrix m m ℂ, (∑ s : ι, L s * X * (L s)ᴴ).trace = X.trace) :
    ∑ s : ι, (L s)ᴴ * L s = 1 := by
  ext i j; have h := htr (Matrix.single j i (1 : ℂ)); rw [Matrix.trace_sum] at h
  have hlhs : (∑ s : ι, (L s * Matrix.single j i (1 : ℂ) * (L s)ᴴ).trace) =
      (∑ s : ι, (L s)ᴴ * L s) i j := by
    rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.trace_mul_comm (L s * Matrix.single j i (1 : ℂ)) (L s)ᴴ, ← Matrix.mul_assoc]
    let M : Matrix m m ℂ := (L s)ᴴ * L s; change (M * Matrix.single j i (1 : ℂ)).trace = M i j
    rw [Matrix.trace, Fintype.sum_eq_single i]
    · simp only [diag_apply, Matrix.mul_apply]; rw [Fintype.sum_eq_single j]; · simp
      · intro b hbj; simp [Ne.symm hbj]
    · intro a hai; simp [Matrix.mul_apply, Ne.symm hai]
  have hrhs : (Matrix.single j i (1 : ℂ)).trace = (1 : Matrix m m ℂ) i j := by
    by_cases hij : i = j <;> simp [Matrix.trace, Matrix.one_apply, hij, eq_comm]
  exact hlhs.symm.trans (h.trans hrhs)

/-- **Lindblad–Uhlmann Quantum Data Processing Inequality (`Matrix.IsCPTP`)**: every CPTP matrix
superoperator `Φ ∈ End_ℂ(M_m(ℂ))` contracts Umegaki relative entropy on positive semidefinite
matrices: `D(Φ ρ ‖ Φ σ) ≤ D(ρ ‖ σ)`. -/
theorem IsCPTP.relativeEntropy_le {m : Type*} [Fintype m] [DecidableEq m]
    {Φ : Module.End ℂ (Matrix m m ℂ)} (hΦ : IsCPTP Φ) {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) : (Φ ρ).relativeEntropy (Φ σ) ≤ ρ.relativeEntropy σ := by
  obtain ⟨hcp, htp⟩ := (isCPTP_def Φ).mp hΦ; rw [isTracePreserving_def] at htp
  obtain ⟨L, hL⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hcp; rw [hL ρ, hL σ]
  exact hρ.relativeEntropy_sum_kraus_le
    (kraus_sum_eq_one_of_trace fun X ↦ by rw [← hL X, htp X]) hσ

end DataProcessing

/-! ### Section 5: Bipartite Subadditivity Relative-Entropy Identity and Equality -/

section SubadditivityEquality

private lemma posSemidef_mul_eq_zero_of_trace_mul_eq_zero {𝕜 p : Type*} [RCLike 𝕜] [Fintype p]
    {A B : Matrix p p 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) :
    A * B = 0 := by
  classical
  let S := CFC.sqrt A; let T := CFC.sqrt B
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hT : T * T = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hTh : T.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hM0 : S * T = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp <| by
    rw [conjTranspose_mul, hTh.eq, hSh.eq, ← Matrix.mul_assoc, Matrix.mul_assoc S T T,
      trace_mul_cycle, hS, hT, htr]
  rw [← hS, ← hT, Matrix.mul_assoc, ← Matrix.mul_assoc S T T, hM0, Matrix.zero_mul, Matrix.mul_zero]

private lemma PosSemidef.mul_supportProj_left_right {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.PosSemidef) :
    ρ * ((supportIsometry hρ.partialTraceRight * (supportIsometry hρ.partialTraceRight)ᴴ) ⊗ₖ
        (1 : Matrix n n 𝕜)) = ρ ∧
      ρ * ((1 : Matrix m m 𝕜) ⊗ₖ
        (supportIsometry hρ.partialTraceLeft * (supportIsometry hρ.partialTraceLeft)ᴴ)) = ρ := by
  let PA := supportIsometry hρ.partialTraceRight * (supportIsometry hρ.partialTraceRight)ᴴ
  let PB := supportIsometry hρ.partialTraceLeft * (supportIsometry hρ.partialTraceLeft)ᴴ
  have hQA := posSemidef_one_sub_supportIsometry_mul_conjTranspose hρ.partialTraceRight
  have hQB := posSemidef_one_sub_supportIsometry_mul_conjTranspose hρ.partialTraceLeft
  have h0A : ρ * ((1 - PA) ⊗ₖ (1 : Matrix n n 𝕜)) = 0 :=
    posSemidef_mul_eq_zero_of_trace_mul_eq_zero hρ (hQA.kronecker PosSemidef.one) <| by
      rw [← trace_partialTraceRight, partialTraceRight_mul_kronecker_one, trace_mul_comm,
        one_sub_supportIsometry_mul_conjTranspose_mul hρ.partialTraceRight, trace_zero]
  have h0B : ρ * ((1 : Matrix m m 𝕜) ⊗ₖ (1 - PB)) = 0 :=
    posSemidef_mul_eq_zero_of_trace_mul_eq_zero hρ (PosSemidef.one.kronecker hQB) <| by
      rw [← trace_partialTraceLeft, partialTraceLeft_mul_one_kronecker, trace_mul_comm,
        one_sub_supportIsometry_mul_conjTranspose_mul hρ.partialTraceLeft, trace_zero]
  have hkA : (1 - PA) ⊗ₖ (1 : Matrix n n 𝕜) = 1 - PA ⊗ₖ 1 := by
    ext ⟨i, k⟩ ⟨j, l⟩; rcases eq_or_ne k l with rfl | hkl
    · rcases eq_or_ne i j with rfl | hij; · simp
      simp [hij]
    · simp [hkl]
  have hkB : (1 : Matrix m m 𝕜) ⊗ₖ (1 - PB) = 1 - 1 ⊗ₖ PB := by
    ext ⟨i, k⟩ ⟨j, l⟩; rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne k l with rfl | hkl; · simp
      simp [hkl]
    · simp [hij]
  rw [hkA, mul_sub, mul_one, sub_eq_zero] at h0A; rw [hkB, mul_sub, mul_one, sub_eq_zero] at h0B
  exact ⟨h0A.symm, h0B.symm⟩

private lemma PosSemidef.supportIsometry_partialTrace_conj {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.PosSemidef) :
    (supportIsometry hρ.partialTraceRight ⊗ₖ supportIsometry hρ.partialTraceLeft) *
      ((supportIsometry hρ.partialTraceRight ⊗ₖ supportIsometry hρ.partialTraceLeft)ᴴ * ρ *
        (supportIsometry hρ.partialTraceRight ⊗ₖ supportIsometry hρ.partialTraceLeft)) *
      (supportIsometry hρ.partialTraceRight ⊗ₖ supportIsometry hρ.partialTraceLeft)ᴴ = ρ := by
  let UA := supportIsometry hρ.partialTraceRight; let UB := supportIsometry hρ.partialTraceLeft
  obtain ⟨hρPA, hρPB⟩ := hρ.mul_supportProj_left_right
  have hρP : ρ * ((UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ) = ρ := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
    calc ρ * ((UA * UAᴴ) ⊗ₖ (UB * UBᴴ))
        = (ρ * ((UA * UAᴴ) ⊗ₖ 1)) * (1 ⊗ₖ (UB * UBᴴ)) := by
            rw [Matrix.mul_assoc, ← mul_kronecker_mul, mul_one, one_mul]
      _ = ρ := by rw [hρPA, hρPB]
  have hPρ : (UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ * ρ = ρ := by
    have hc : (ρ * ((UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ))ᴴ = ρᴴ := by rw [hρP]
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hρ.1.eq, Matrix.mul_assoc] using hc
  calc (UA ⊗ₖ UB) * ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)) * (UA ⊗ₖ UB)ᴴ
      = ((UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ * ρ) * ((UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hPρ, hρP]

/-- **Bipartite marginal support inclusion**: for every positive semidefinite bipartite matrix `ρ`,
`ker(ρ_A ⊗ₖ ρ_B) ≤ ker(ρ)`. -/
theorem PosSemidef.ker_kronecker_partialTrace_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.PosSemidef) :
    LinearMap.ker (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft).mulVecLin ≤
      LinearMap.ker ρ.mulVecLin := by
  classical
  let UA := supportIsometry hρ.partialTraceRight; let UB := supportIsometry hρ.partialTraceLeft
  let SA := supportState hρ.partialTraceRight; let SB := supportState hρ.partialTraceLeft
  have hW : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB) = 1 := kronecker_isometry
    (conjTranspose_mul_supportIsometry hρ.partialTraceRight)
    (conjTranspose_mul_supportIsometry hρ.partialTraceLeft)
  have hprod : (UA ⊗ₖ UB) * (SA ⊗ₖ SB) * (UA ⊗ₖ UB)ᴴ = ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft :=
    by rw [kronecker_conj, supportIsometry_conj_supportState hρ.partialTraceRight,
      supportIsometry_conj_supportState hρ.partialTraceLeft]
  have hpd := (posDef_supportState hρ.partialTraceRight).kronecker
    (posDef_supportState hρ.partialTraceLeft)
  have hker := (ker_mulVecLin_conj_le_iff_of_conjTranspose_mul_self hW
    ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)) (SA ⊗ₖ SB)).mpr <| by
      rw [LinearMap.ker_eq_bot.mpr hpd.mulVec_injective]; exact bot_le
  rwa [hρ.supportIsometry_partialTrace_conj, hprod] at hker

private lemma trace_compr_mul_kronecker_one {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {U : Matrix m p 𝕜} {V : Matrix n q 𝕜} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    {ρ : Matrix (m × n) (m × n) 𝕜} {ρ₀ : Matrix (p × q) (p × q) 𝕜}
    (hρ : (U ⊗ₖ V) * ρ₀ * (U ⊗ₖ V)ᴴ = ρ) (hPB : ρ * ((1 : Matrix m m 𝕜) ⊗ₖ (V * Vᴴ)) = ρ)
    (L : Matrix p p 𝕜) :
    (ρ₀ * (L ⊗ₖ (1 : Matrix q q 𝕜))).trace = (ρ.partialTraceRight * (U * L * Uᴴ)).trace := by
  classical
  have hW := kronecker_isometry hU hV
  have hk : (U ⊗ₖ V) * (L ⊗ₖ (1 : Matrix q q 𝕜)) * (U ⊗ₖ V)ᴴ =
      ((1 : Matrix m m 𝕜) ⊗ₖ (V * Vᴴ)) * ((U * L * Uᴴ) ⊗ₖ (1 : Matrix n n 𝕜)) := by
    rw [kronecker_conj, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hM : (U ⊗ₖ V) * (ρ₀ * (L ⊗ₖ (1 : Matrix q q 𝕜))) * (U ⊗ₖ V)ᴴ =
      ρ * ((U * L * Uᴴ) ⊗ₖ (1 : Matrix n n 𝕜)) := by
    calc (U ⊗ₖ V) * (ρ₀ * (L ⊗ₖ (1 : Matrix q q 𝕜))) * (U ⊗ₖ V)ᴴ
        = (U ⊗ₖ V) * ρ₀ * ((U ⊗ₖ V)ᴴ * (U ⊗ₖ V)) * (L ⊗ₖ (1 : Matrix q q 𝕜)) * (U ⊗ₖ V)ᴴ := by
            rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((U ⊗ₖ V) * ρ₀ * (U ⊗ₖ V)ᴴ) * ((U ⊗ₖ V) * (L ⊗ₖ (1 : Matrix q q 𝕜)) * (U ⊗ₖ V)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = ρ * ((U * L * Uᴴ) ⊗ₖ (1 : Matrix n n 𝕜)) := by rw [hρ, hk, ← Matrix.mul_assoc, hPB]
  rw [← trace_conj_of_conjTranspose_mul_self hW, hM, ← trace_partialTraceRight,
    partialTraceRight_mul_kronecker_one]

private lemma trace_compr_mul_one_kronecker {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {U : Matrix m p 𝕜} {V : Matrix n q 𝕜} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    {ρ : Matrix (m × n) (m × n) 𝕜} {ρ₀ : Matrix (p × q) (p × q) 𝕜}
    (hρ : (U ⊗ₖ V) * ρ₀ * (U ⊗ₖ V)ᴴ = ρ) (hPA : ρ * ((U * Uᴴ) ⊗ₖ (1 : Matrix n n 𝕜)) = ρ)
    (L : Matrix q q 𝕜) :
    (ρ₀ * ((1 : Matrix p p 𝕜) ⊗ₖ L)).trace = (ρ.partialTraceLeft * (V * L * Vᴴ)).trace := by
  classical
  have hW := kronecker_isometry hU hV
  have hk : (U ⊗ₖ V) * ((1 : Matrix p p 𝕜) ⊗ₖ L) * (U ⊗ₖ V)ᴴ =
      ((U * Uᴴ) ⊗ₖ (1 : Matrix n n 𝕜)) * ((1 : Matrix m m 𝕜) ⊗ₖ (V * L * Vᴴ)) := by
    rw [kronecker_conj, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have hM : (U ⊗ₖ V) * (ρ₀ * ((1 : Matrix p p 𝕜) ⊗ₖ L)) * (U ⊗ₖ V)ᴴ =
      ρ * ((1 : Matrix m m 𝕜) ⊗ₖ (V * L * Vᴴ)) := by
    calc (U ⊗ₖ V) * (ρ₀ * ((1 : Matrix p p 𝕜) ⊗ₖ L)) * (U ⊗ₖ V)ᴴ
        = (U ⊗ₖ V) * ρ₀ * ((U ⊗ₖ V)ᴴ * (U ⊗ₖ V)) * ((1 : Matrix p p 𝕜) ⊗ₖ L) * (U ⊗ₖ V)ᴴ := by
            rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((U ⊗ₖ V) * ρ₀ * (U ⊗ₖ V)ᴴ) * ((U ⊗ₖ V) * ((1 : Matrix p p 𝕜) ⊗ₖ L) * (U ⊗ₖ V)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = ρ * ((1 : Matrix m m 𝕜) ⊗ₖ (V * L * Vᴴ)) := by rw [hρ, hk, ← Matrix.mul_assoc, hPA]
  rw [← trace_conj_of_conjTranspose_mul_self hW, hM, ← trace_partialTraceLeft,
    partialTraceLeft_mul_one_kronecker]
section DecidableSubadditivity
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Umegaki relative-entropy representation of bipartite entropy subadditivity** for positive
semidefinite `ρ`:
`D(ρ ‖ ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) = S(ρ_A) + S(ρ_B) - S(ρ)`. -/
theorem PosSemidef.relativeEntropy_partialTrace_kronecker {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.PosSemidef) :
    ρ.relativeEntropy (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) =
      ((ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
        ρ.vonNeumannEntropy : ℝ) : EReal) := by
  let UA := supportIsometry hρ.partialTraceRight; let UB := supportIsometry hρ.partialTraceLeft
  let SA := supportState hρ.partialTraceRight; let SB := supportState hρ.partialTraceLeft
  have hUA : UAᴴ * UA = 1 := conjTranspose_mul_supportIsometry hρ.partialTraceRight
  have hUB : UBᴴ * UB = 1 := conjTranspose_mul_supportIsometry hρ.partialTraceLeft
  have hW := kronecker_isometry hUA hUB; obtain ⟨hρPA, hρPB⟩ := hρ.mul_supportProj_left_right
  have hρ_conj : (UA ⊗ₖ UB) * ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)) * (UA ⊗ₖ UB)ᴴ = ρ :=
    hρ.supportIsometry_partialTrace_conj
  let ρ₀ := (UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)
  have hprod_conj : (UA ⊗ₖ UB) * (SA ⊗ₖ SB) * (UA ⊗ₖ UB)ᴴ =
      ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft := by
    rw [kronecker_conj, supportIsometry_conj_supportState hρ.partialTraceRight,
      supportIsometry_conj_supportState hρ.partialTraceLeft]
  have hSA_pd := posDef_supportState hρ.partialTraceRight
  have hSB_pd := posDef_supportState hρ.partialTraceLeft
  have hρ₀ : ρ₀.PosSemidef := hρ.conjTranspose_mul_mul_same _
  have hlogA : UA * cfc Real.log SA * UAᴴ = cfc Real.log ρ.partialTraceRight := by
    have h := (cfc_conj_of_conjTranspose_mul_self hUA Real.log_zero SA).symm
    dsimp only [UA, SA] at h; rwa [supportIsometry_conj_supportState hρ.partialTraceRight] at h
  have hlogB : UB * cfc Real.log SB * UBᴴ = cfc Real.log ρ.partialTraceLeft := by
    have h := (cfc_conj_of_conjTranspose_mul_self hUB Real.log_zero SB).symm
    dsimp only [UB, SB] at h; rwa [supportIsometry_conj_supportState hρ.partialTraceLeft] at h
  have htrA := trace_compr_mul_kronecker_one hUA hUB hρ_conj hρPB (cfc Real.log SA)
  have htrB := trace_compr_mul_one_kronecker hUA hUB hρ_conj hρPA (cfc Real.log SB)
  rw [hlogA] at htrA; rw [hlogB] at htrB
  have hker₀ : LinearMap.ker (SA ⊗ₖ SB).mulVecLin ≤ LinearMap.ker ρ₀.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr (hSA_pd.kronecker hSB_pd).mulVec_injective]; exact bot_le
  have hrelW := relativeEntropy_conj_isometry hW ρ₀ (SA ⊗ₖ SB)
  have hentW := (vonNeumannEntropy_conj_of_conjTranspose_mul_self hW ρ₀).symm
  rw [hρ_conj, hprod_conj] at hrelW; rw [hρ_conj] at hentW
  rw [hrelW, hρ₀.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₀,
    hSA_pd.cfc_log_kronecker hSB_pd, mul_add, trace_add, htrA, htrB, map_add, hentW,
    ← neg_eq_iff_eq_neg.mpr
      hρ.partialTraceRight.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    ← neg_eq_iff_eq_neg.mpr
      hρ.partialTraceLeft.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
  congr 1; ring

/-- For any bipartite density matrix `ρ`,
`D(ρ ‖ ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) = S(ρ_A) + S(ρ_B) - S(ρ)`. -/
theorem IsDensityMatrix.relativeEntropy_partialTrace_kronecker {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.relativeEntropy (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) =
      ((ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
        ρ.vonNeumannEntropy : ℝ) : EReal) :=
  hρ.posSemidef.relativeEntropy_partialTrace_kronecker

/-- **Equality characterization of von Neumann entropy subadditivity**: for a bipartite density
matrix `ρ`, `S(ρ) = S(ρ_A) + S(ρ_B)` if and only if `ρ = ρ_A ⊗ₖ ρ_B` is a product state. -/
theorem IsDensityMatrix.vonNeumannEntropy_eq_partialTraceRight_add_partialTraceLeft_iff
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy =
      ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy ↔
      ρ = ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft := by
  have htr : ρ.trace = (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft).trace := by
    rw [trace_kronecker, trace_partialTraceRight, trace_partialTraceLeft, hρ.trace, one_mul]
  have hsub :
      ρ.vonNeumannEntropy =
        ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy ↔
        ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
          ρ.vonNeumannEntropy = 0 := by
    constructor <;> intro h <;> linarith
  rw [hsub, ← EReal.coe_eq_zero, ← hρ.relativeEntropy_partialTrace_kronecker]
  exact hρ.posSemidef.relativeEntropy_eq_zero_iff
    (hρ.posSemidef.partialTraceRight.kronecker hρ.posSemidef.partialTraceLeft) htr

end DecidableSubadditivity
end SubadditivityEquality

end Matrix

namespace QuantumInformation
open scoped CStarAlgebra
section ChannelDataProcessing

/-- **Lindblad–Uhlmann Quantum Data Processing Inequality (`QuantumChannel` on `Matrix`)**: every
quantum channel `Φ : QuantumChannel m k` contracts Umegaki relative entropy on positive
semidefinite matrices `ρ, σ : Matrix m m ℂ`. -/
theorem QuantumChannel.relativeEntropy_ofMatrix_le {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (Φ : QuantumChannel m k) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix ρ))).relativeEntropy
        (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix σ))) ≤ ρ.relativeEntropy σ := by
  obtain ⟨K, hK⟩ := Φ.toCP.exists_schrodingerKraus
  let L : (m × k) → Matrix k m ℂ := fun s ↦ CStarMatrix.ofMatrix.symm (K s)
  have happly (X : Matrix m m ℂ) : CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X)) =
      ∑ s : m × k, L s * X * (L s)ᴴ := by
    have hX := congrArg CStarMatrix.ofMatrix.symm (hK (CStarMatrix.ofMatrix X))
    rw [QuantumChannel.toCP_apply] at hX; rw [hX]; ext i j
    simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply,
      CStarMatrix.mul_apply, Matrix.mul_apply, CStarMatrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply, L]
  have hnorm : ∑ s : m × k, (L s)ᴴ * L s = 1 := Matrix.kraus_sum_eq_one_of_trace fun X ↦ by
    rw [← happly X, ← CStarMatrix.trace_def, Φ.trace_map, CStarMatrix.trace_ofMatrix]
  rw [happly ρ, happly σ]; exact hρ.relativeEntropy_sum_kraus_le hnorm hσ

/-- **Lindblad–Uhlmann Quantum Data Processing Inequality (`QuantumChannel`)**: every quantum
channel `Φ : QuantumChannel m k` contracts Umegaki relative entropy on positive elements
`0 ≤ ρ, σ` of `CStarMatrix m m ℂ`. -/
theorem QuantumChannel.relativeEntropy_le {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] (Φ : QuantumChannel m k) {ρ σ : CStarMatrix m m ℂ} (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) : (CStarMatrix.ofMatrix.symm (Φ ρ)).relativeEntropy
      (CStarMatrix.ofMatrix.symm (Φ σ)) ≤
      (CStarMatrix.ofMatrix.symm ρ).relativeEntropy (CStarMatrix.ofMatrix.symm σ) := by
  simpa only [Equiv.apply_symm_apply] using Φ.relativeEntropy_ofMatrix_le
    (CStarMatrix.nonneg_iff_posSemidef.mp hρ) (CStarMatrix.nonneg_iff_posSemidef.mp hσ)

/-- Strict data-processing contraction witness on `Fin 2`: a state-replacement channel
`QuantumChannel.replace` strictly contracts `D(Φ ρ ‖ Φ σ) < D(ρ ‖ σ)` on distinct qubit density
matrices. -/
theorem exists_quantumChannel_replace_relativeEntropy_lt :
    ∃ (Φ : QuantumChannel (Fin 2) (Fin 2)) (ρ σ : CStarMatrix (Fin 2) (Fin 2) ℂ),
      CStarMatrix.IsDensityMatrix ρ ∧ CStarMatrix.IsDensityMatrix σ ∧
        (CStarMatrix.ofMatrix.symm (Φ ρ)).relativeEntropy (CStarMatrix.ofMatrix.symm (Φ σ)) <
          (CStarMatrix.ofMatrix.symm ρ).relativeEntropy (CStarMatrix.ofMatrix.symm σ) := by
  let ρ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 0 0
  let σ : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
  have hρ : CStarMatrix.IsDensityMatrix ρ := CStarMatrix.isDensityMatrix_pure_stdBasis 0
  have hσ : CStarMatrix.IsDensityMatrix σ := CStarMatrix.isDensityMatrix_inv_card_smul_one
  let Φ : QuantumChannel (Fin 2) (Fin 2) := QuantumChannel.replace ρ hρ
  refine ⟨Φ, ρ, σ, hρ, hσ, ?_⟩
  rw [show Φ ρ = ρ by simp [Φ, hρ.trace_eq_one], show Φ σ = ρ by simp [Φ, hσ.trace_eq_one],
    Matrix.relativeEntropy_self]
  have hρ_dm := (CStarMatrix.isDensityMatrix_def ρ).mp hρ
  have hσ_dm := (CStarMatrix.isDensityMatrix_def σ).mp hσ
  have hne : CStarMatrix.ofMatrix.symm ρ ≠ CStarMatrix.ofMatrix.symm σ := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [ρ, σ, CStarMatrix.stdBasis_def] at h00
  exact lt_of_le_of_ne (hρ_dm.relativeEntropy_nonneg hσ_dm)
    (Ne.symm ((hρ_dm.relativeEntropy_eq_zero_iff hσ_dm).not.mpr hne))

end ChannelDataProcessing
end QuantumInformation
