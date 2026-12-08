module

public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Matrix.Block

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Uhlmann Fidelity, Bures Distance, Watrous SDP, Joint Concavity, and Channel Monotonicity

Foundational theory of Uhlmann fidelity and Bures distance for finite-dimensional positive
semidefinite matrices and quantum states over any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), together
with monotonicity (data-processing inequality) under finite-dimensional quantum channels on
`CStarMatrix`:

1. **Definitions and trace-norm equivalence**: `Matrix.rootUhlmannFidelity`
   (`F_root(ρ, σ) = Re Tr √(√ρ σ √ρ)`), `Matrix.uhlmannFidelity` (`F(ρ, σ) = F_root(ρ, σ)²`),
   `Matrix.buresDistSq` (`d_B(ρ, σ)² = 2 - 2 F_root(ρ, σ)`), and `Matrix.buresDist`
   (`d_B(ρ, σ) = √(d_B(ρ, σ)²)`), together with the polar-positivization identity
   `F_root(ρ, σ) = ‖√ρ √σ‖₁`, symmetry, nonnegativity, nonnegative scaling, isometric invariance,
   diagonal Bhattacharyya formula, and pure-state formulas.
2. **Watrous block-matrix SDP characterization**: purely algebraic / spectral proof (without
   regularization limits) that for positive semidefinite `ρ, σ : Matrix n n 𝕜`,
   `F_root(ρ, σ) = max { Re Tr X : [[ρ, X], [Xᴴ, σ]] ≥ 0 }`, along with the sharper trace-modulus
   bound `‖Tr X‖ ≤ F_root(ρ, σ)` and the trace Cauchy–Schwarz and density-matrix fidelity bounds
   and equality characterizations (`F_root(ρ, σ) = 1 ↔ ρ = σ`, `d_B(ρ, σ) = 0 ↔ ρ = σ`).
3. **Joint concavity**: finite weighted superadditivity / joint concavity of `rootUhlmannFidelity`
   on the positive semidefinite cone (`Matrix.sum_smul_rootUhlmannFidelity_le`,
   `Matrix.PosSemidef.add_smul_rootUhlmannFidelity_le`, `Matrix.concaveOn_rootUhlmannFidelity`).
4. **Data-processing inequality (monotonicity under CPTP channels)**: Kraus-channel monotonicity on
   `Matrix n n 𝕜` (`Matrix.PosSemidef.rootUhlmannFidelity_le_sum_kraus`) and full monotonicity of
   root/squared Uhlmann fidelity and Bures distance contraction under any
   `QuantumInformation.QuantumChannel` (`QuantumChannel.rootUhlmannFidelity_le`,
   `QuantumChannel.uhlmannFidelity_le`, `QuantumChannel.buresDistSq_le`,
   `QuantumChannel.buresDist_le`).
5. **Sharpness and non-vacuity witnesses**: an explicit `Fin 3` diagonal density-matrix
   counterexample showing squared Uhlmann fidelity is not jointly concave
   (`Matrix.exists_uhlmannFidelity_not_jointlyConcave_fin_three`), and a `Fin 2` witness of strict
   fidelity increase and Bures contraction under a state-replacement channel
   (`QuantumInformation.exists_quantumChannel_strict_fidelity_increase_fin_two`).

## Main declarations

- `Matrix.rootUhlmannFidelity`, `Matrix.uhlmannFidelity`, `Matrix.buresDistSq`, `Matrix.buresDist`.
- `Matrix.PosSemidef.rootUhlmannFidelity_eq_traceNorm_sqrt_mul_sqrt`,
  `Matrix.PosSemidef.rootUhlmannFidelity_symm`, `Matrix.PosSemidef.uhlmannFidelity_symm`,
  `Matrix.PosSemidef.rootUhlmannFidelity_self`, `Matrix.PosSemidef.rootUhlmannFidelity_smul`,
  `Matrix.PosSemidef.rootUhlmannFidelity_conj_of_conjTranspose_mul_self`,
  `Matrix.rootUhlmannFidelity_diagonal`, `Matrix.PosSemidef.rootUhlmannFidelity_pure_left`,
  `Matrix.PosSemidef.uhlmannFidelity_pure_left`, `Matrix.rootUhlmannFidelity_pure_pure`,
  `Matrix.uhlmannFidelity_pure_pure`.
- `Matrix.PosSemidef.exists_posSemidef_fromBlocks_re_trace_eq_rootUhlmannFidelity`,
  `Matrix.PosSemidef.norm_trace_le_rootUhlmannFidelity_of_posSemidef_fromBlocks`,
  `Matrix.PosSemidef.re_trace_le_rootUhlmannFidelity_of_posSemidef_fromBlocks`,
  `Matrix.PosSemidef.isGreatest_rootUhlmannFidelity_fromBlocks`.
- `Matrix.PosSemidef.rootUhlmannFidelity_le_sqrt_re_trace_mul`,
  `Matrix.buresDistSq_le_two`, `Matrix.IsDensityMatrix.rootUhlmannFidelity_le_one`,
  `Matrix.IsDensityMatrix.uhlmannFidelity_le_one`,
  `Matrix.IsDensityMatrix.buresDistSq_nonneg`,
  `Matrix.IsDensityMatrix.rootUhlmannFidelity_eq_one_iff`,
  `Matrix.IsDensityMatrix.buresDist_eq_zero_iff`.
- `Matrix.sum_smul_rootUhlmannFidelity_le`,
  `Matrix.PosSemidef.add_smul_rootUhlmannFidelity_le`,
  `Matrix.concaveOn_rootUhlmannFidelity`,
  `Matrix.PosSemidef.rootUhlmannFidelity_le_sum_kraus`.
- `QuantumInformation.QuantumChannel.rootUhlmannFidelity_le`,
  `QuantumInformation.QuantumChannel.uhlmannFidelity_le`,
  `QuantumInformation.QuantumChannel.buresDistSq_le`,
  `QuantumInformation.QuantumChannel.buresDist_le`.
- `Matrix.exists_uhlmannFidelity_not_jointlyConcave_fin_three`,
  `QuantumInformation.exists_quantumChannel_strict_fidelity_increase_fin_two`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

local instance instNonUnitalCFCMatrixFidelity {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n 𝕜) IsSelfAdjoint := by
  classical
  infer_instance

/-! ### 1. Definitions and Basic Properties -/

section Defs

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

/-- The **root Uhlmann fidelity** `F_root(ρ, σ) = Re Tr √(√ρ σ √ρ)` of two square matrices
`ρ, σ : Matrix n n 𝕜`. For positive semidefinite matrices, this equals the trace norm
`‖√ρ √σ‖₁`. -/
def rootUhlmannFidelity (ρ σ : Matrix n n 𝕜) : ℝ :=
  RCLike.re (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace

/-- Definitional unfolding of `Matrix.rootUhlmannFidelity`. -/
theorem rootUhlmannFidelity_def (ρ σ : Matrix n n 𝕜) :
    rootUhlmannFidelity ρ σ = RCLike.re (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace := rfl

/-- The **(squared) Uhlmann fidelity** `F(ρ, σ) = (F_root(ρ, σ))²` of two square matrices. -/
def uhlmannFidelity (ρ σ : Matrix n n 𝕜) : ℝ :=
  (rootUhlmannFidelity ρ σ) ^ 2

/-- Definitional unfolding of `Matrix.uhlmannFidelity`. -/
theorem uhlmannFidelity_def (ρ σ : Matrix n n 𝕜) :
    uhlmannFidelity ρ σ = (rootUhlmannFidelity ρ σ) ^ 2 := rfl

/-- The **squared Bures distance** `d_B(ρ, σ)² = 2 - 2 F_root(ρ, σ)` for square matrices
(representing the squared Bures metric on density matrices). -/
def buresDistSq (ρ σ : Matrix n n 𝕜) : ℝ :=
  2 - 2 * rootUhlmannFidelity ρ σ

/-- Definitional unfolding of `Matrix.buresDistSq`. -/
theorem buresDistSq_def (ρ σ : Matrix n n 𝕜) :
    buresDistSq ρ σ = 2 - 2 * rootUhlmannFidelity ρ σ := rfl

/-- The **Bures distance** `d_B(ρ, σ) = √(2 - 2 F_root(ρ, σ))` for square matrices. -/
def buresDist (ρ σ : Matrix n n 𝕜) : ℝ :=
  Real.sqrt (buresDistSq ρ σ)

/-- Definitional unfolding of `Matrix.buresDist`. -/
theorem buresDist_def (ρ σ : Matrix n n 𝕜) :
    buresDist ρ σ = Real.sqrt (buresDistSq ρ σ) := rfl

/-- The root Uhlmann fidelity is always nonnegative. -/
theorem rootUhlmannFidelity_nonneg (ρ σ : Matrix n n 𝕜) :
    0 ≤ rootUhlmannFidelity ρ σ := by
  rw [rootUhlmannFidelity_def]
  have hpsd : (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  rw [← hpsd.traceNorm_eq_re_trace]
  exact kyFanTraceNorm_nonneg _

/-- The squared Uhlmann fidelity is always nonnegative. -/
theorem uhlmannFidelity_nonneg (ρ σ : Matrix n n 𝕜) :
    0 ≤ uhlmannFidelity ρ σ :=
  sq_nonneg _

/-- The squared Bures distance is always bounded above by `2`. -/
theorem buresDistSq_le_two (ρ σ : Matrix n n 𝕜) :
    buresDistSq ρ σ ≤ 2 := by
  rw [buresDistSq_def]
  linarith [rootUhlmannFidelity_nonneg ρ σ]

/-- The Bures distance is always nonnegative. -/
theorem buresDist_nonneg (ρ σ : Matrix n n 𝕜) :
    0 ≤ buresDist ρ σ :=
  Real.sqrt_nonneg _

/-- The root Uhlmann fidelity with `0` on the left vanishes. -/
@[simp, grind =]
theorem rootUhlmannFidelity_zero_left (σ : Matrix n n 𝕜) :
    rootUhlmannFidelity (0 : Matrix n n 𝕜) σ = 0 := by
  rw [rootUhlmannFidelity_def]
  simp

/-- The root Uhlmann fidelity with `0` on the right vanishes. -/
@[simp, grind =]
theorem rootUhlmannFidelity_zero_right (ρ : Matrix n n 𝕜) :
    rootUhlmannFidelity ρ (0 : Matrix n n 𝕜) = 0 := by
  rw [rootUhlmannFidelity_def]
  simp

/-- The squared Uhlmann fidelity with `0` on the left vanishes. -/
@[simp, grind =]
theorem uhlmannFidelity_zero_left (σ : Matrix n n 𝕜) :
    uhlmannFidelity (0 : Matrix n n 𝕜) σ = 0 := by
  simp [uhlmannFidelity_def]

/-- The squared Uhlmann fidelity with `0` on the right vanishes. -/
@[simp, grind =]
theorem uhlmannFidelity_zero_right (ρ : Matrix n n 𝕜) :
    uhlmannFidelity ρ (0 : Matrix n n 𝕜) = 0 := by
  simp [uhlmannFidelity_def]

end Defs

/-! ### 2. Trace-Norm Characterization, Symmetry, Scaling, and Isometric Invariance -/

section TraceNormIdentity

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

private lemma posSemidef_sqrt (A : Matrix n n 𝕜) :
    (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

private lemma conjTranspose_sqrt (A : Matrix n n 𝕜) :
    (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (posSemidef_sqrt A).isHermitian.eq

private lemma conjTranspose_real_smul {m₁ m₂ : Type*} (r : ℝ) (M : Matrix m₁ m₂ 𝕜) :
    (r • M)ᴴ = r • Mᴴ := by
  ext i j
  simp [conjTranspose_apply, RCLike.real_smul_eq_coe_mul, RCLike.star_def]

/-- **Trace-norm characterization of root Uhlmann fidelity**: for any `ρ : Matrix n n 𝕜` and
positive semidefinite `σ : Matrix n n 𝕜`,
`rootUhlmannFidelity ρ σ = (CFC.sqrt ρ * CFC.sqrt σ).kyFanTraceNorm`. -/
theorem PosSemidef.rootUhlmannFidelity_eq_traceNorm_sqrt_mul_sqrt
    {ρ σ : Matrix n n 𝕜} (hσ : σ.PosSemidef) :
    rootUhlmannFidelity ρ σ = (CFC.sqrt ρ * CFC.sqrt σ).kyFanTraceNorm := by
  classical
  set A : Matrix n n 𝕜 := CFC.sqrt ρ
  set B : Matrix n n 𝕜 := CFC.sqrt σ
  have hAh : Aᴴ = A := conjTranspose_sqrt ρ
  have hBh : Bᴴ = B := conjTranspose_sqrt σ
  have hB2 : B * B = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  obtain ⟨U, hU, hS⟩ := exists_unitary_mul_posSemidef (B * A)
  set S : Matrix n n 𝕜 := U * (B * A)
  have hSsq : S * S = A * σ * A := by
    calc S * S = Sᴴ * S := by rw [hS.isHermitian.eq]
      _ = (Aᴴ * Bᴴ * Uᴴ) * (U * (B * A)) := by
          simp only [S, conjTranspose_mul, Matrix.mul_assoc]
      _ = A * B * (Uᴴ * U) * B * A := by
          rw [hAh, hBh]
          simp only [Matrix.mul_assoc]
      _ = A * (B * B) * A := by
          rw [show Uᴴ * U = 1 from Unitary.star_mul_self_of_mem hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = A * σ * A := by rw [hB2]
  have hAσA : (A * σ * A).PosSemidef := by
    simpa only [hAh] using hσ.mul_mul_conjTranspose_same A
  have hsqrt : CFC.sqrt (A * σ * A) = S :=
    (CFC.sqrt_eq_iff (A * σ * A) S hAσA.nonneg hS.nonneg).mpr hSsq
  rw [rootUhlmannFidelity_def, show CFC.sqrt ρ * σ * CFC.sqrt ρ = A * σ * A from rfl, hsqrt,
    ← hS.traceNorm_eq_re_trace]
  calc S.kyFanTraceNorm = (B * A).kyFanTraceNorm := traceNorm_unitary_mul ⟨U, hU⟩ (B * A)
    _ = (B * A)ᴴ.kyFanTraceNorm := (kyFanTraceNorm_conjTranspose (B * A)).symm
    _ = (A * B).kyFanTraceNorm := by rw [conjTranspose_mul, hAh, hBh]

/-- Symmetry of the root Uhlmann fidelity on positive semidefinite matrices. -/
theorem PosSemidef.rootUhlmannFidelity_symm {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootUhlmannFidelity ρ σ = rootUhlmannFidelity σ ρ := by
  rw [hσ.rootUhlmannFidelity_eq_traceNorm_sqrt_mul_sqrt,
    hρ.rootUhlmannFidelity_eq_traceNorm_sqrt_mul_sqrt, ← kyFanTraceNorm_conjTranspose,
    conjTranspose_mul, conjTranspose_sqrt, conjTranspose_sqrt]

/-- Symmetry of the squared Uhlmann fidelity on positive semidefinite matrices. -/
theorem PosSemidef.uhlmannFidelity_symm {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannFidelity ρ σ = uhlmannFidelity σ ρ := by
  rw [uhlmannFidelity_def, uhlmannFidelity_def, hρ.rootUhlmannFidelity_symm hσ]

/-- Symmetry of the squared Bures distance on positive semidefinite matrices. -/
theorem PosSemidef.buresDistSq_symm {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    buresDistSq ρ σ = buresDistSq σ ρ := by
  rw [buresDistSq_def, buresDistSq_def, hρ.rootUhlmannFidelity_symm hσ]

/-- Symmetry of the Bures distance on positive semidefinite matrices. -/
theorem PosSemidef.buresDist_symm {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    buresDist ρ σ = buresDist σ ρ := by
  rw [buresDist_def, buresDist_def, hρ.buresDistSq_symm hσ]

/-- For a positive semidefinite matrix `ρ`, `rootUhlmannFidelity ρ ρ = RCLike.re ρ.trace`. -/
theorem PosSemidef.rootUhlmannFidelity_self {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    rootUhlmannFidelity ρ ρ = RCLike.re ρ.trace := by
  rw [hρ.rootUhlmannFidelity_eq_traceNorm_sqrt_mul_sqrt, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg,
    hρ.traceNorm_eq_re_trace]

/-- For a positive semidefinite matrix `ρ`, `uhlmannFidelity ρ ρ = (RCLike.re ρ.trace)²`. -/
theorem PosSemidef.uhlmannFidelity_self {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    uhlmannFidelity ρ ρ = (RCLike.re ρ.trace) ^ 2 := by
  rw [uhlmannFidelity_def, hρ.rootUhlmannFidelity_self]

/-- Nonnegative real scaling of the root Uhlmann fidelity:
`F_root(a • ρ, b • σ) = √(a * b) * F_root(ρ, σ)` for `a, b ≥ 0` and positive semidefinite `ρ, σ`. -/
theorem PosSemidef.rootUhlmannFidelity_smul {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rootUhlmannFidelity (a • ρ) (b • σ) = Real.sqrt (a * b) * rootUhlmannFidelity ρ σ := by
  have hsqrt_smul {c : ℝ} (hc : 0 ≤ c) {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
      CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A := by
    refine (CFC.sqrt_eq_iff (c • A) (Real.sqrt c • CFC.sqrt A) (hA.smul hc).nonneg
      ((posSemidef_sqrt A).smul (Real.sqrt_nonneg c)).nonneg).mpr ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc,
      CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hcoe_smul (r : ℝ) (M : Matrix n n 𝕜) : r • M = (r : 𝕜) • M := by
    ext i j; simp [RCLike.real_smul_eq_coe_mul]
  rw [(hσ.smul hb).rootUhlmannFidelity_eq_traceNorm_sqrt_mul_sqrt,
    hσ.rootUhlmannFidelity_eq_traceNorm_sqrt_mul_sqrt,
    hsqrt_smul ha hρ, hsqrt_smul hb hσ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Real.sqrt_mul ha b, hcoe_smul, kyFanTraceNorm_smul,
    RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg (a * b))]

/-- Isometric invariance of the root Uhlmann fidelity: for any isometry `W : Matrix k n 𝕜`
(`Wᴴ * W = 1`) and positive semidefinite `ρ, σ`,
`rootUhlmannFidelity (W * ρ * Wᴴ) (W * σ * Wᴴ) = rootUhlmannFidelity ρ σ`. -/
theorem PosSemidef.rootUhlmannFidelity_conj_of_conjTranspose_mul_self
    {k : Type*} [Fintype k] [DecidableEq n] {W : Matrix k n 𝕜} (hW : Wᴴ * W = 1)
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootUhlmannFidelity (W * ρ * Wᴴ) (W * σ * Wᴴ) = rootUhlmannFidelity ρ σ := by
  classical
  have hρW : (W * ρ * Wᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same W
  have hsqrtρ : CFC.sqrt (W * ρ * Wᴴ) = W * CFC.sqrt ρ * Wᴴ := by
    rw [cfc_sqrt_eq_cfc_real_sqrt hρW, cfc_conj_of_conjTranspose_mul_self hW Real.sqrt_zero ρ,
      ← cfc_sqrt_eq_cfc_real_sqrt hρ]
  have hmid : CFC.sqrt (W * ρ * Wᴴ) * (W * σ * Wᴴ) * CFC.sqrt (W * ρ * Wᴴ) =
      W * (CFC.sqrt ρ * σ * CFC.sqrt ρ) * Wᴴ := by
    rw [hsqrtρ]
    calc W * CFC.sqrt ρ * Wᴴ * (W * σ * Wᴴ) * (W * CFC.sqrt ρ * Wᴴ)
        = W * CFC.sqrt ρ * (Wᴴ * W) * σ * (Wᴴ * W) * CFC.sqrt ρ * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (CFC.sqrt ρ * σ * CFC.sqrt ρ) * Wᴴ := by
          rw [hW, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have hinner : (CFC.sqrt ρ * σ * CFC.sqrt ρ).PosSemidef := by
    simpa only [conjTranspose_sqrt ρ] using hσ.mul_mul_conjTranspose_same (CFC.sqrt ρ)
  rw [rootUhlmannFidelity_def, rootUhlmannFidelity_def, hmid,
    cfc_sqrt_eq_cfc_real_sqrt (hinner.mul_mul_conjTranspose_same W),
    cfc_conj_of_conjTranspose_mul_self hW Real.sqrt_zero _,
    ← cfc_sqrt_eq_cfc_real_sqrt hinner, trace_conj_of_conjTranspose_mul_self hW]

end TraceNormIdentity

/-! ### 3. Diagonal (Bhattacharyya) and Pure-State Formulas -/

section DiagonalAndPure

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

/-- **Diagonal (classical Bhattacharyya) fidelity formula**: for nonnegative real diagonals `p, q`,
`rootUhlmannFidelity (diagonal p) (diagonal q) = ∑ i, √(p i * q i)`. -/
theorem rootUhlmannFidelity_diagonal [DecidableEq n] {p q : n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    rootUhlmannFidelity (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) =
      ∑ i, Real.sqrt (p i * q i) := by
  have hdq : (diagonal fun i ↦ (q i : 𝕜)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (hq i)
  have hsqrt_diag {r : n → ℝ} (hr : ∀ i, 0 ≤ r i) :
      CFC.sqrt (diagonal fun i ↦ (r i : 𝕜)) = diagonal fun i ↦ (Real.sqrt (r i) : 𝕜) := by
    have hdr : (diagonal fun i ↦ (r i : 𝕜)).PosSemidef :=
      PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (hr i)
    have hds : (diagonal fun i ↦ (Real.sqrt (r i) : 𝕜)).PosSemidef :=
      PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg (r i))
    refine (CFC.sqrt_eq_iff _ _ hdr.nonneg hds.nonneg).mpr ?_
    rw [diagonal_mul_diagonal]
    congr 1; ext i
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hr i)]
  rw [hdq.rootUhlmannFidelity_eq_traceNorm_sqrt_mul_sqrt, hsqrt_diag hp, hsqrt_diag hq,
    diagonal_mul_diagonal, traceNorm_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← RCLike.ofReal_mul, RCLike.norm_ofReal, ← Real.sqrt_mul (hp i) (q i),
    abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma vecMulVec_self_star_mul_vecMulVec_self_star (v : n → 𝕜) :
    vecMulVec v (star v) * vecMulVec v (star v) = (star v ⬝ᵥ v) • vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, dotProduct,
    Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_self_star_mul_mul_vecMulVec_self_star (v : n → 𝕜) (σ : Matrix n n 𝕜) :
    vecMulVec v (star v) * σ * vecMulVec v (star v) =
      (star v ⬝ᵥ σ *ᵥ v) • vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, dotProduct,
    mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma dotProduct_star_self_eq_ofReal_re (v : n → 𝕜) :
    star v ⬝ᵥ v = ((RCLike.re (star v ⬝ᵥ v) : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma re_dotProduct_star_self_nonneg (v : n → 𝕜) :
    0 ≤ RCLike.re (star v ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact sq_nonneg _

/-- **Pure-state root fidelity formula (left)**: for any vector `v : n → 𝕜` and positive
semidefinite `σ`, `rootUhlmannFidelity (vecMulVec v (star v)) σ = √(Re (vᴴ σ v))`. -/
theorem PosSemidef.rootUhlmannFidelity_pure_left {σ : Matrix n n 𝕜} (hσ : σ.PosSemidef)
    (v : n → 𝕜) :
    rootUhlmannFidelity (vecMulVec v (star v)) σ = Real.sqrt (RCLike.re (star v ⬝ᵥ σ *ᵥ v)) := by
  set P : Matrix n n 𝕜 := vecMulVec v (star v)
  have hP : P.PosSemidef := posSemidef_vecMulVec_self_star v
  set c : ℝ := RCLike.re (star v ⬝ᵥ v)
  have hc_nn : 0 ≤ c := re_dotProduct_star_self_nonneg v
  rcases hc_nn.eq_or_lt with hc0 | hc_pos
  · have hv0 : v = 0 := by
      ext i
      have hsum : ∑ k : n, ‖v k‖ ^ 2 = 0 := by
        rw [hc0]
        simp only [c, dotProduct, Pi.star_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖v k‖).mp hsum i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    subst hv0
    simp [P]
  · have hcoe_smul (t : ℝ) (M : Matrix n n 𝕜) : (t : 𝕜) • M = t • M := by
      ext i j; simp [RCLike.real_smul_eq_coe_mul]
    have hP2 : P * P = c • P := by
      rw [vecMulVec_self_star_mul_vecMulVec_self_star, dotProduct_star_self_eq_ofReal_re, hcoe_smul]
    have hsqrtP : CFC.sqrt P = (Real.sqrt c)⁻¹ • P := by
      refine (CFC.sqrt_eq_iff P ((Real.sqrt c)⁻¹ • P) hP.nonneg
        (hP.smul (inv_nonneg.mpr (Real.sqrt_nonneg c))).nonneg).mpr ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, hP2, smul_smul, smul_smul, ← mul_inv,
        Real.mul_self_sqrt hc_nn, inv_mul_cancel₀ hc_pos.ne', one_smul]
    have hq_nn : 0 ≤ star v ⬝ᵥ σ *ᵥ v := hσ.dotProduct_mulVec_nonneg v
    set r : ℝ := RCLike.re (star v ⬝ᵥ σ *ᵥ v)
    have hr_nn : 0 ≤ r := (RCLike.nonneg_iff.mp hq_nn).1
    have hq_eq : star v ⬝ᵥ σ *ᵥ v = (r : 𝕜) := by
      have him := (RCLike.nonneg_iff.mp hq_nn).2
      exact RCLike.ext (by simp [r]) (by simp [him])
    have hmid : CFC.sqrt P * σ * CFC.sqrt P = (c⁻¹ * r) • P := by
      rw [hsqrtP, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        vecMulVec_self_star_mul_mul_vecMulVec_self_star, hq_eq, hcoe_smul,
        smul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hc_nn]
    have hsqrt_mid : CFC.sqrt (CFC.sqrt P * σ * CFC.sqrt P) = (c⁻¹ * Real.sqrt r) • P := by
      rw [hmid]
      refine (CFC.sqrt_eq_iff _ _ (hP.smul (mul_nonneg (inv_nonneg.mpr hc_nn) hr_nn)).nonneg
        (hP.smul (mul_nonneg (inv_nonneg.mpr hc_nn) (Real.sqrt_nonneg r))).nonneg).mpr ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, hP2, smul_smul, smul_smul]
      congr 1
      calc (c⁻¹ * Real.sqrt r) * (c⁻¹ * Real.sqrt r) * c
          = (c⁻¹ * c) * c⁻¹ * (Real.sqrt r * Real.sqrt r) := by ring
        _ = 1 * c⁻¹ * r := by rw [inv_mul_cancel₀ hc_pos.ne', Real.mul_self_sqrt hr_nn]
        _ = c⁻¹ * r := by ring
    have htrP : RCLike.re P.trace = c := by
      simp only [P, c, Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct,
        Pi.star_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
    rw [rootUhlmannFidelity_def, hsqrt_mid, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, htrP, mul_comm c⁻¹ (Real.sqrt r), mul_assoc,
      inv_mul_cancel₀ hc_pos.ne', mul_one]

/-- **Pure-state squared fidelity formula (left)**: for any vector `v : n → 𝕜` and positive
semidefinite `σ`, `uhlmannFidelity (vecMulVec v (star v)) σ = Re (vᴴ σ v)`. -/
theorem PosSemidef.uhlmannFidelity_pure_left {σ : Matrix n n 𝕜} (hσ : σ.PosSemidef)
    (v : n → 𝕜) :
    uhlmannFidelity (vecMulVec v (star v)) σ = RCLike.re (star v ⬝ᵥ σ *ᵥ v) := by
  rw [uhlmannFidelity_def, hσ.rootUhlmannFidelity_pure_left v,
    Real.sq_sqrt (RCLike.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg v)).1]

/-- **Pure-state root fidelity formula (right)**: for positive semidefinite `ρ` and any `v : n → 𝕜`,
`rootUhlmannFidelity ρ (vecMulVec v (star v)) = √(Re (vᴴ ρ v))`. -/
theorem PosSemidef.rootUhlmannFidelity_pure_right {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (v : n → 𝕜) :
    rootUhlmannFidelity ρ (vecMulVec v (star v)) = Real.sqrt (RCLike.re (star v ⬝ᵥ ρ *ᵥ v)) := by
  rw [hρ.rootUhlmannFidelity_symm (posSemidef_vecMulVec_self_star v),
    hρ.rootUhlmannFidelity_pure_left v]

/-- **Pure-state squared fidelity formula (right)**: for positive semidefinite `ρ` and `v : n → 𝕜`,
`uhlmannFidelity ρ (vecMulVec v (star v)) = Re (vᴴ ρ v)`. -/
theorem PosSemidef.uhlmannFidelity_pure_right {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (v : n → 𝕜) :
    uhlmannFidelity ρ (vecMulVec v (star v)) = RCLike.re (star v ⬝ᵥ ρ *ᵥ v) := by
  rw [uhlmannFidelity_def, hρ.rootUhlmannFidelity_pure_right v,
    Real.sq_sqrt (RCLike.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg v)).1]

private lemma re_dotProduct_vecMulVec_self_star (v w : n → 𝕜) :
    RCLike.re (star v ⬝ᵥ vecMulVec w (star w) *ᵥ v) = ‖∑ i, star (v i) * w i‖ ^ 2 := by
  have hfac : star v ⬝ᵥ vecMulVec w (star w) *ᵥ v =
      (∑ i, star (v i) * w i) * star (∑ i, star (v i) * w i) := by
    simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfac, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- **Pure-state overlap formula for root Uhlmann fidelity**:
`rootUhlmannFidelity (vecMulVec v (star v)) (vecMulVec w (star w)) = ‖∑ i, star (v i) * w i‖`. -/
theorem rootUhlmannFidelity_pure_pure (v w : n → 𝕜) :
    rootUhlmannFidelity (vecMulVec v (star v)) (vecMulVec w (star w)) =
      ‖∑ i, star (v i) * w i‖ := by
  rw [(posSemidef_vecMulVec_self_star w).rootUhlmannFidelity_pure_left v,
    re_dotProduct_vecMulVec_self_star, Real.sqrt_sq (norm_nonneg _)]

/-- **Pure-state overlap formula for squared Uhlmann fidelity**:
`uhlmannFidelity (vecMulVec v (star v)) (vecMulVec w (star w)) = ‖∑ i, star (v i) * w i‖²`. -/
theorem uhlmannFidelity_pure_pure (v w : n → 𝕜) :
    uhlmannFidelity (vecMulVec v (star v)) (vecMulVec w (star w)) =
      ‖∑ i, star (v i) * w i‖ ^ 2 := by
  rw [uhlmannFidelity_def, rootUhlmannFidelity_pure_pure]

end DiagonalAndPure

/-! ### 4. Watrous Block-Matrix SDP Characterization -/

section WatrousSDP

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

/-- **Watrous SDP achievability**: for positive semidefinite `ρ, σ : Matrix n n 𝕜`, there exists
`X : Matrix n n 𝕜` such that `[[ρ, X], [Xᴴ, σ]]` is positive semidefinite and
`RCLike.re X.trace = rootUhlmannFidelity ρ σ`. -/
theorem PosSemidef.exists_posSemidef_fromBlocks_re_trace_eq_rootUhlmannFidelity
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∃ X : Matrix n n 𝕜, (fromBlocks ρ X Xᴴ σ).PosSemidef ∧
      RCLike.re X.trace = rootUhlmannFidelity ρ σ := by
  classical
  set A : Matrix n n 𝕜 := CFC.sqrt ρ
  set B : Matrix n n 𝕜 := CFC.sqrt σ
  have hAh : Aᴴ = A := conjTranspose_sqrt ρ
  have hBh : Bᴴ = B := conjTranspose_sqrt σ
  have hA2 : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hB2 : B * B = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  obtain ⟨U, hU, hS⟩ := exists_unitary_mul_posSemidef (B * A)
  let X : Matrix n n 𝕜 := A * U * B
  refine ⟨X, ?_, ?_⟩
  · let M : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks A 0 (B * Uᴴ) 0
    have hMM : M * Mᴴ = fromBlocks ρ X Xᴴ σ := by
      have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
      simp only [M, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_mul,
        conjTranspose_conjTranspose, hAh, hBh, fromBlocks_multiply, Matrix.mul_zero, add_zero]
      rw [fromBlocks_inj]
      refine ⟨hA2, ?_, ?_, ?_⟩
      · simp only [X, Matrix.mul_assoc]
      · simp only [X, conjTranspose_mul, hAh, hBh, Matrix.mul_assoc]
      · calc B * Uᴴ * (U * B) = B * (Uᴴ * U) * B := by simp only [Matrix.mul_assoc]
          _ = σ := by rw [hUU, Matrix.mul_one, hB2]
    rw [← hMM]
    exact posSemidef_self_mul_conjTranspose M
  · have htr : X.trace = (U * (B * A)).trace := by
      calc (A * U * B).trace = (B * A * U).trace := by rw [trace_mul_cycle]
        _ = (U * (B * A)).trace := trace_mul_comm (B * A) U
    rw [htr, ← hS.traceNorm_eq_re_trace, traceNorm_unitary_mul ⟨U, hU⟩ (B * A),
      ← kyFanTraceNorm_conjTranspose (B * A), conjTranspose_mul, hAh, hBh,
      hσ.rootUhlmannFidelity_eq_traceNorm_sqrt_mul_sqrt]

private lemma norm_toEuclideanLin_le_of_posSemidef_one_sub [DecidableEq n]
    {V : Matrix n n 𝕜} (hV : (1 - Vᴴ * V).PosSemidef) (v : EuclideanSpace 𝕜 n) :
    ‖V.toEuclideanLin v‖ ≤ ‖v‖ := by
  have hq : 0 ≤ RCLike.re (star v.ofLp ⬝ᵥ (1 - Vᴴ * V) *ᵥ v.ofLp) :=
    (RCLike.nonneg_iff.mp (hV.dotProduct_mulVec_nonneg v.ofLp)).1
  have hre_sq (x : EuclideanSpace 𝕜 n) : RCLike.re (star x.ofLp ⬝ᵥ x.ofLp) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hexp : star v.ofLp ⬝ᵥ (1 - Vᴴ * V) *ᵥ v.ofLp =
      star v.ofLp ⬝ᵥ v.ofLp - star (V *ᵥ v.ofLp) ⬝ᵥ (V *ᵥ v.ofLp) := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
      ← star_mulVec]
  rw [hexp, map_sub, hre_sq v,
    show RCLike.re (star (V *ᵥ v.ofLp) ⬝ᵥ (V *ᵥ v.ofLp)) = ‖V.toEuclideanLin v‖ ^ 2 from
      hre_sq (V.toEuclideanLin v)] at hq
  nlinarith [norm_nonneg (V.toEuclideanLin v), norm_nonneg v]

private lemma norm_trace_mul_le_traceNorm_of_posSemidef_one_sub [DecidableEq n]
    {W : Matrix n n 𝕜} (hW : (1 - Wᴴ * W).PosSemidef) (M : Matrix n n 𝕜) :
    ‖(W * M).trace‖ ≤ M.kyFanTraceNorm := by
  obtain ⟨U, hU, hS⟩ := exists_unitary_mul_posSemidef M
  set S : Matrix n n 𝕜 := U * M
  set V : Matrix n n 𝕜 := W * Uᴴ
  have hVM : V * S = W * M := by
    calc V * S = W * (Uᴴ * U) * M := by simp only [V, S, Matrix.mul_assoc]
      _ = W * M := by rw [show Uᴴ * U = 1 from Unitary.star_mul_self_of_mem hU, Matrix.mul_one]
  have hV : (1 - Vᴴ * V).PosSemidef := by
    have heq : U * (1 - Wᴴ * W) * Uᴴ = 1 - Vᴴ * V := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        show U * Uᴴ = 1 from Unitary.mul_star_self_of_mem hU]
      simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← heq]
    exact hW.mul_mul_conjTranspose_same U
  let e : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n) := hS.isHermitian.eigenvectorBasis
  have htr : (V * S).trace =
      ∑ i, (hS.isHermitian.eigenvalues i : 𝕜) * ⟪e i, V.toEuclideanLin (e i)⟫_𝕜 := by
    have htrLin :
        (V * S).trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) (V * S).toEuclideanLin := by
      rw [toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]
    rw [htrLin, LinearMap.trace_eq_sum_inner _ e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    change ⟪e i, V.toEuclideanLin (S.toEuclideanLin (e i))⟫_𝕜 = _
    rw [hS.isHermitian.toEuclideanLin_eigenvectorBasis i, map_smul, inner_smul_right]
  rw [← hVM, htr]
  calc ‖∑ i, (hS.isHermitian.eigenvalues i : 𝕜) * ⟪e i, V.toEuclideanLin (e i)⟫_𝕜‖
      ≤ ∑ i, ‖(hS.isHermitian.eigenvalues i : 𝕜) * ⟪e i, V.toEuclideanLin (e i)⟫_𝕜‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i, hS.isHermitian.eigenvalues i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlam : 0 ≤ hS.isHermitian.eigenvalues i := hS.eigenvalues_nonneg i
        have hei : ‖e i‖ = 1 := e.orthonormal.1 i
        have hcs : ‖⟪e i, V.toEuclideanLin (e i)⟫_𝕜‖ ≤ 1 := by
          calc ‖⟪e i, V.toEuclideanLin (e i)⟫_𝕜‖
              ≤ ‖e i‖ * ‖V.toEuclideanLin (e i)‖ := norm_inner_le_norm _ _
            _ ≤ 1 * 1 := mul_le_mul hei.le
                ((norm_toEuclideanLin_le_of_posSemidef_one_sub hV (e i)).trans hei.le)
                (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hlam]
        exact mul_le_of_le_one_right hlam hcs
    _ = RCLike.re S.trace := by
        rw [hS.isHermitian.trace_eq_sum_eigenvalues, map_sum]
        simp only [RCLike.ofReal_re]
    _ = S.kyFanTraceNorm := hS.traceNorm_eq_re_trace.symm
    _ = M.kyFanTraceNorm := traceNorm_unitary_mul ⟨U, hU⟩ M

private lemma hermitianPseudoInverse_sqrt_mul_self [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) :
    (CFC.sqrt A).hermitianPseudoInverse * (CFC.sqrt A).hermitianPseudoInverse =
      A.hermitianPseudoInverse := by
  set R : Matrix n n 𝕜 := CFC.sqrt A
  set P : Matrix n n 𝕜 := R.hermitianPseudoInverse
  have hRh : R.IsHermitian := (posSemidef_sqrt A).isHermitian
  have hR2 : R * R = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hcomm : R * P = P * R := (commute_hermitianPseudoInverse R).eq
  have h1 : R * P * R = R := mul_hermitianPseudoInverse_mul hRh
  have h2 : P * R * P = P := hermitianPseudoInverse_mul_self_mul R
  refine eq_hermitianPseudoInverse_of_penrose hA.isHermitian ?_ ?_ ?_ ?_
  · calc A * (P * P) * A = (R * R) * (P * P) * (R * R) := by rw [hR2]
      _ = (R * (R * P) * P) * (R * R) := by simp only [Matrix.mul_assoc]
      _ = (R * (P * R) * P) * (R * R) := by rw [hcomm]
      _ = (R * P * R) * (P * R * R) := by simp only [Matrix.mul_assoc]
      _ = R * (P * R * R) := by rw [h1]
      _ = (R * P * R) * R := by simp only [Matrix.mul_assoc]
      _ = R * R := by rw [h1]
      _ = A := hR2
  · calc (P * P) * A * (P * P) = (P * P) * (R * R) * (P * P) := by rw [hR2]
      _ = P * (P * R) * (R * P) * P := by simp only [Matrix.mul_assoc]
      _ = P * (R * P) * (P * R) * P := by rw [hcomm]
      _ = (P * R * P) * (P * R * P) := by simp only [Matrix.mul_assoc]
      _ = P * P := by rw [h2]
  · have hAP : A * (P * P) = R.hermitianRangeProj := by
      calc A * (P * P) = R * (R * P) * P := by rw [← hR2]; simp only [Matrix.mul_assoc]
        _ = R * (P * R) * P := by rw [hcomm]
        _ = (R * P * R) * P := by simp only [Matrix.mul_assoc]
        _ = R * P := by rw [h1]
        _ = R.hermitianRangeProj := (hermitianRangeProj_def R).symm
    rw [hAP]
    exact isHermitian_hermitianRangeProj R
  · have hPA : (P * P) * A = R.hermitianRangeProj := by
      calc (P * P) * A = P * (P * R) * R := by rw [← hR2]; simp only [Matrix.mul_assoc]
        _ = P * (R * P) * R := by rw [hcomm]
        _ = (P * R * P) * R := by simp only [Matrix.mul_assoc]
        _ = P * R := by rw [h2]
        _ = R * P := hcomm.symm
        _ = R.hermitianRangeProj := (hermitianRangeProj_def R).symm
    rw [hPA]
    exact isHermitian_hermitianRangeProj R

/-- **Watrous SDP trace-modulus upper bound**: if `[[ρ, X], [Xᴴ, σ]]` is positive semidefinite,
then `‖X.trace‖ ≤ rootUhlmannFidelity ρ σ`. -/
theorem PosSemidef.norm_trace_le_rootUhlmannFidelity_of_posSemidef_fromBlocks
    {ρ σ X : Matrix n n 𝕜} (h : (fromBlocks ρ X Xᴴ σ).PosSemidef) :
    ‖X.trace‖ ≤ rootUhlmannFidelity ρ σ := by
  classical
  have hρ : ρ.PosSemidef := by
    convert h.submatrix Sum.inl using 1; ext i j; simp
  have hσ : σ.PosSemidef := by
    convert h.submatrix Sum.inr using 1; ext i j; simp
  obtain ⟨_, hρX, hSchur⟩ := posSemidef_fromBlocks_iff_hermitianRangeProj₁₁.mp h
  obtain ⟨_, hXker, _⟩ := posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂.mp h
  have hXσ : X * σ.hermitianRangeProj = X := mul_hermitianRangeProj_eq_self_iff.mpr hXker
  set A : Matrix n n 𝕜 := CFC.sqrt ρ
  set B : Matrix n n 𝕜 := CFC.sqrt σ
  set Ai : Matrix n n 𝕜 := A.hermitianPseudoInverse
  set Bi : Matrix n n 𝕜 := B.hermitianPseudoInverse
  let W : Matrix n n 𝕜 := Ai * X * Bi
  have hAWB : A * W * B = X := by
    calc A * W * B = (A * Ai) * X * (Bi * B) := by simp only [W, Matrix.mul_assoc]
      _ = A.hermitianRangeProj * X * B.hermitianRangeProj := by
          rw [hermitianRangeProj_def, hermitianRangeProj_def,
            (commute_hermitianPseudoInverse B).eq]
      _ = ρ.hermitianRangeProj * X * σ.hermitianRangeProj := by
          rw [hermitianRangeProj_cfc_sqrt hρ, hermitianRangeProj_cfc_sqrt hσ]
      _ = X := by rw [hρX, hXσ]
  have hcontr : (1 - Wᴴ * W).PosSemidef := by
    set Q : Matrix n n 𝕜 := B.hermitianRangeProj
    have hQh : Qᴴ = Q := (isHermitian_hermitianRangeProj B).eq
    have hQ2 : Q * Q = Q := hermitianRangeProj_mul_self B
    have h1Q : (1 - Q).PosSemidef := by
      have heq : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
        simp only [conjTranspose_sub, conjTranspose_one, hQh, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hQ2]
        abel
      rw [← heq]
      exact posSemidef_conjTranspose_mul_self (1 - Q)
    have hBσB : Bi * σ * Bi = Q := by
      calc Bi * σ * Bi = (Bi * B) * (B * Bi) := by
            rw [← CFC.sqrt_mul_sqrt_self σ hσ.nonneg]; simp only [B, Matrix.mul_assoc]
        _ = Q * Q := by
            dsimp only [Q, Bi]
            rw [hermitianRangeProj_def, (commute_hermitianPseudoInverse B).eq]
        _ = Q := hQ2
    have hWW : Wᴴ * W = Bi * (Xᴴ * ρ.hermitianPseudoInverse * X) * Bi := by
      have hAih : Aiᴴ = Ai := (isHermitian_hermitianPseudoInverse A).eq
      have hBih : Biᴴ = Bi := (isHermitian_hermitianPseudoInverse B).eq
      calc Wᴴ * W = Bi * Xᴴ * (Ai * Ai) * X * Bi := by
            simp only [W, conjTranspose_mul, hAih, hBih, Matrix.mul_assoc]
        _ = Bi * (Xᴴ * ρ.hermitianPseudoInverse * X) * Bi := by
            rw [hermitianPseudoInverse_sqrt_mul_self hρ]; simp only [Matrix.mul_assoc]
    have hQsub : (Q - Wᴴ * W).PosSemidef := by
      have heq : Bi * (σ - Xᴴ * ρ.hermitianPseudoInverse * X) * Biᴴ = Q - Wᴴ * W := by
        rw [(isHermitian_hermitianPseudoInverse B).eq, Matrix.mul_sub, Matrix.sub_mul, hBσB, hWW]
      rw [← heq]
      exact hSchur.mul_mul_conjTranspose_same Bi
    rw [show (1 : Matrix n n 𝕜) - Wᴴ * W = (1 - Q) + (Q - Wᴴ * W) by abel]
    exact h1Q.add hQsub
  have htr : X.trace = (W * (B * A)).trace := by
    rw [← hAWB, trace_mul_cycle, trace_mul_comm]
  rw [htr, hσ.rootUhlmannFidelity_eq_traceNorm_sqrt_mul_sqrt,
    ← kyFanTraceNorm_conjTranspose (A * B), conjTranspose_mul,
    conjTranspose_sqrt, conjTranspose_sqrt]
  exact norm_trace_mul_le_traceNorm_of_posSemidef_one_sub hcontr (B * A)

/-- **Watrous SDP upper bound**: if `[[ρ, X], [Xᴴ, σ]]` is positive semidefinite, then
`RCLike.re X.trace ≤ rootUhlmannFidelity ρ σ`. -/
theorem PosSemidef.re_trace_le_rootUhlmannFidelity_of_posSemidef_fromBlocks
    {ρ σ X : Matrix n n 𝕜} (h : (fromBlocks ρ X Xᴴ σ).PosSemidef) :
    RCLike.re X.trace ≤ rootUhlmannFidelity ρ σ :=
  (RCLike.re_le_norm X.trace).trans h.norm_trace_le_rootUhlmannFidelity_of_posSemidef_fromBlocks

/-- **Watrous SDP variational characterization**: for positive semidefinite `ρ, σ : Matrix n n 𝕜`,
`rootUhlmannFidelity ρ σ` is the maximum of `RCLike.re X.trace` over all `X` satisfying
`(fromBlocks ρ X Xᴴ σ).PosSemidef`. -/
theorem PosSemidef.isGreatest_rootUhlmannFidelity_fromBlocks {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    IsGreatest {t : ℝ | ∃ X : Matrix n n 𝕜, (fromBlocks ρ X Xᴴ σ).PosSemidef ∧
      t = RCLike.re X.trace} (rootUhlmannFidelity ρ σ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hB, hX⟩ := hρ.exists_posSemidef_fromBlocks_re_trace_eq_rootUhlmannFidelity hσ
    exact ⟨X, hB, hX.symm⟩
  · rintro t ⟨X, hB, rfl⟩
    exact hB.re_trace_le_rootUhlmannFidelity_of_posSemidef_fromBlocks

end WatrousSDP

/-! ### 5. Trace Bounds, Density-Matrix Bounds, and Equality Characterization -/

section BoundsAndDensity

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

private lemma two_mul_re_trace_le_of_posSemidef_fromBlocks {ρ σ X : Matrix n n 𝕜}
    (h : (fromBlocks ρ X Xᴴ σ).PosSemidef) (a b : ℝ) :
    2 * a * b * RCLike.re X.trace ≤ a ^ 2 * RCLike.re ρ.trace + b ^ 2 * RCLike.re σ.trace := by
  classical
  let C : Matrix n (n ⊕ n) 𝕜 := fromCols (a • (1 : Matrix n n 𝕜)) (-(b • (1 : Matrix n n 𝕜)))
  have hM : (C * fromBlocks ρ X Xᴴ σ * Cᴴ).PosSemidef := h.mul_mul_conjTranspose_same C
  have hM_eq : C * fromBlocks ρ X Xᴴ σ * Cᴴ =
      (a ^ 2) • ρ + (b ^ 2) • σ - (a * b) • X - (a * b) • Xᴴ := by
    have ha_star : (a • (1 : Matrix n n 𝕜))ᴴ = a • 1 := by
      rw [conjTranspose_real_smul, conjTranspose_one]
    have hb_star : (b • (1 : Matrix n n 𝕜))ᴴ = b • 1 := by
      rw [conjTranspose_real_smul, conjTranspose_one]
    simp only [C, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_neg,
      ha_star, hb_star, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_neg, smul_smul, pow_two]
    rw [mul_comm b a]
    abel
  have htr_nn : 0 ≤ RCLike.re (C * fromBlocks ρ X Xᴴ σ * Cᴴ).trace := by
    rw [← hM.traceNorm_eq_re_trace]
    exact kyFanTraceNorm_nonneg _
  rw [hM_eq] at htr_nn
  simp only [trace_sub, trace_add, trace_smul, trace_conjTranspose, map_sub, map_add,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, RCLike.star_def, RCLike.conj_re] at htr_nn
  linarith

/-- Arithmetic-mean trace upper bound on root Uhlmann fidelity:
`rootUhlmannFidelity ρ σ ≤ (RCLike.re ρ.trace + RCLike.re σ.trace) / 2`. -/
theorem PosSemidef.rootUhlmannFidelity_le_half_add_re_trace {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootUhlmannFidelity ρ σ ≤ (RCLike.re ρ.trace + RCLike.re σ.trace) / 2 := by
  obtain ⟨X, hB, hX⟩ := hρ.exists_posSemidef_fromBlocks_re_trace_eq_rootUhlmannFidelity hσ
  have hle := two_mul_re_trace_le_of_posSemidef_fromBlocks hB 1 1
  linarith

/-- **Cauchy–Schwarz trace upper bound on root Uhlmann fidelity**: for positive semidefinite
`ρ, σ`, `rootUhlmannFidelity ρ σ ≤ √(RCLike.re ρ.trace * RCLike.re σ.trace)`. -/
theorem PosSemidef.rootUhlmannFidelity_le_sqrt_re_trace_mul {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootUhlmannFidelity ρ σ ≤ Real.sqrt (RCLike.re ρ.trace * RCLike.re σ.trace) := by
  have htrρ_nn : 0 ≤ RCLike.re ρ.trace := by
    rw [← hρ.traceNorm_eq_re_trace]; exact kyFanTraceNorm_nonneg _
  have htrσ_nn : 0 ≤ RCLike.re σ.trace := by
    rw [← hσ.traceNorm_eq_re_trace]; exact kyFanTraceNorm_nonneg _
  rcases htrρ_nn.eq_or_lt with hρ0 | hρ_pos
  · have h0 : ρ = 0 := hρ.re_trace_eq_zero_iff.mp hρ0.symm
    subst h0; simp
  · rcases htrσ_nn.eq_or_lt with hσ0 | hσ_pos
    · have h0 : σ = 0 := hσ.re_trace_eq_zero_iff.mp hσ0.symm
      subst h0; simp
    · obtain ⟨X, hB, hX⟩ := hρ.exists_posSemidef_fromBlocks_re_trace_eq_rootUhlmannFidelity hσ
      set a : ℝ := Real.sqrt (RCLike.re σ.trace)
      set b : ℝ := Real.sqrt (RCLike.re ρ.trace)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hσ_pos
      have hb_pos : 0 < b := Real.sqrt_pos.mpr hρ_pos
      have hle := two_mul_re_trace_le_of_posSemidef_fromBlocks hB a b
      rw [hX, Real.sq_sqrt htrσ_nn, Real.sq_sqrt htrρ_nn] at hle
      have hprod : a * b = Real.sqrt (RCLike.re ρ.trace * RCLike.re σ.trace) := by
        rw [← Real.sqrt_mul htrσ_nn, mul_comm]
      have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
      have hsq : (a * b) ^ 2 = RCLike.re σ.trace * RCLike.re ρ.trace := by
        rw [mul_pow, Real.sq_sqrt htrσ_nn, Real.sq_sqrt htrρ_nn]
      rw [← hprod]
      nlinarith

/-- For any density matrix `ρ`, `rootUhlmannFidelity ρ ρ = 1`. -/
theorem IsDensityMatrix.rootUhlmannFidelity_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    rootUhlmannFidelity ρ ρ = 1 := by
  rw [hρ.posSemidef.rootUhlmannFidelity_self, hρ.re_trace]

/-- For any density matrix `ρ`, `uhlmannFidelity ρ ρ = 1`. -/
theorem IsDensityMatrix.uhlmannFidelity_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    uhlmannFidelity ρ ρ = 1 := by
  rw [uhlmannFidelity_def, hρ.rootUhlmannFidelity_self, one_pow]

/-- For any density matrices `ρ, σ`, `rootUhlmannFidelity ρ σ ≤ 1`. -/
theorem IsDensityMatrix.rootUhlmannFidelity_le_one {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    rootUhlmannFidelity ρ σ ≤ 1 := by
  have h := hρ.posSemidef.rootUhlmannFidelity_le_half_add_re_trace hσ.posSemidef
  rw [hρ.re_trace, hσ.re_trace] at h
  linarith

/-- For any density matrices `ρ, σ`, `uhlmannFidelity ρ σ ≤ 1`. -/
theorem IsDensityMatrix.uhlmannFidelity_le_one {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    uhlmannFidelity ρ σ ≤ 1 := by
  rw [uhlmannFidelity_def]
  have h1 := hρ.rootUhlmannFidelity_le_one hσ
  have h0 := rootUhlmannFidelity_nonneg ρ σ
  nlinarith

/-- For any density matrices `ρ, σ`, the squared Bures distance is nonnegative. -/
theorem IsDensityMatrix.buresDistSq_nonneg {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    0 ≤ buresDistSq ρ σ := by
  rw [buresDistSq_def]
  linarith [hρ.rootUhlmannFidelity_le_one hσ]

/-- For density matrices `ρ, σ`, `(buresDist ρ σ)² = buresDistSq ρ σ`. -/
theorem IsDensityMatrix.sq_buresDist {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (buresDist ρ σ) ^ 2 = buresDistSq ρ σ :=
  Real.sq_sqrt (hρ.buresDistSq_nonneg hσ)

/-- For any density matrix `ρ`, `buresDistSq ρ ρ = 0`. -/
theorem IsDensityMatrix.buresDistSq_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    buresDistSq ρ ρ = 0 := by
  rw [buresDistSq_def, hρ.rootUhlmannFidelity_self]; ring

/-- For any density matrix `ρ`, `buresDist ρ ρ = 0`. -/
theorem IsDensityMatrix.buresDist_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    buresDist ρ ρ = 0 := by
  rw [buresDist_def, hρ.buresDistSq_self, Real.sqrt_zero]

/-- **Fidelity equality characterization for density matrices**: for density matrices `ρ, σ`,
`rootUhlmannFidelity ρ σ = 1 ↔ ρ = σ`. -/
theorem IsDensityMatrix.rootUhlmannFidelity_eq_one_iff {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    rootUhlmannFidelity ρ σ = 1 ↔ ρ = σ := by
  classical
  refine ⟨fun h1 ↦ ?_, fun h ↦ h ▸ hρ.rootUhlmannFidelity_self⟩
  obtain ⟨X, hB, hX⟩ :=
    hρ.posSemidef.exists_posSemidef_fromBlocks_re_trace_eq_rootUhlmannFidelity hσ.posSemidef
  let B : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks ρ X Xᴴ σ
  let C : Matrix n (n ⊕ n) 𝕜 := fromCols (1 : Matrix n n 𝕜) (-(1 : Matrix n n 𝕜))
  have hM : (C * B * Cᴴ).PosSemidef := hB.mul_mul_conjTranspose_same C
  have hM_eq : C * B * Cᴴ = ρ + σ - X - Xᴴ := by
    simp only [C, B, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_neg,
      conjTranspose_one, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg]
    abel
  have htr0 : RCLike.re (C * B * Cᴴ).trace = 0 := by
    rw [hM_eq]
    simp only [trace_sub, trace_add, trace_conjTranspose, map_sub, map_add,
      RCLike.star_def, RCLike.conj_re, hρ.re_trace, hσ.re_trace, hX, h1]
    ring
  have hM0 : C * B * Cᴴ = 0 := hM.re_trace_eq_zero_iff.mp htr0
  set R : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := CFC.sqrt B
  have hRC_sq : (R * Cᴴ)ᴴ * (R * Cᴴ) = 0 := by
    calc (R * Cᴴ)ᴴ * (R * Cᴴ) = C * (Rᴴ * R) * Cᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = C * B * Cᴴ := by rw [conjTranspose_sqrt B, CFC.sqrt_mul_sqrt_self B hB.nonneg]
      _ = 0 := hM0
  have hRC0 : R * Cᴴ = 0 := by
    ext i j
    have hdiag : RCLike.re (((R * Cᴴ)ᴴ * (R * Cᴴ)) j j) = 0 := by rw [hRC_sq]; simp
    simp only [Matrix.mul_apply, conjTranspose_apply, map_sum] at hdiag
    have hsum : ∑ k : n ⊕ n, ‖(R * Cᴴ) k j‖ ^ 2 = 0 := by
      rw [← hdiag]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖(R * Cᴴ) k j‖).mp hsum i
      (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hBC0 : B * Cᴴ = 0 := by
    calc B * Cᴴ = R * (R * Cᴴ) := by
          rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self B hB.nonneg]
      _ = 0 := by rw [hRC0, Matrix.mul_zero]
  have hρX : ρ = X := by
    ext i j
    have hij := congrArg (fun M : Matrix (n ⊕ n) n 𝕜 ↦ M (Sum.inl i) j) hBC0
    simp only [B, C, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_neg,
      conjTranspose_one, fromBlocks_mul_fromRows, fromRows_apply_inl, Matrix.mul_one,
      Matrix.mul_neg, Matrix.zero_apply, Matrix.add_apply, Matrix.neg_apply] at hij
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hij)
  have hXσ : Xᴴ = σ := by
    ext i j
    have hij := congrArg (fun M : Matrix (n ⊕ n) n 𝕜 ↦ M (Sum.inr i) j) hBC0
    simp only [B, C, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_neg,
      conjTranspose_one, fromBlocks_mul_fromRows, fromRows_apply_inr, Matrix.mul_one,
      Matrix.mul_neg, Matrix.zero_apply, Matrix.add_apply, Matrix.neg_apply] at hij
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hij)
  rw [← hXσ, ← hρX, hρ.isHermitian.eq]

/-- For density matrices `ρ, σ`, `uhlmannFidelity ρ σ = 1 ↔ ρ = σ`. -/
theorem IsDensityMatrix.uhlmannFidelity_eq_one_iff {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    uhlmannFidelity ρ σ = 1 ↔ ρ = σ := by
  rw [uhlmannFidelity_def, ← hρ.rootUhlmannFidelity_eq_one_iff hσ]
  have h0 := rootUhlmannFidelity_nonneg ρ σ
  constructor
  · intro hsq
    nlinarith
  · intro h1; rw [h1, one_pow]

/-- For density matrices `ρ, σ`, `buresDistSq ρ σ = 0 ↔ ρ = σ`. -/
theorem IsDensityMatrix.buresDistSq_eq_zero_iff {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    buresDistSq ρ σ = 0 ↔ ρ = σ := by
  rw [buresDistSq_def, ← hρ.rootUhlmannFidelity_eq_one_iff hσ]
  constructor <;> intro h <;> linarith

/-- For density matrices `ρ, σ`, `buresDist ρ σ = 0 ↔ ρ = σ`. -/
theorem IsDensityMatrix.buresDist_eq_zero_iff {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    buresDist ρ σ = 0 ↔ ρ = σ := by
  rw [buresDist_def, Real.sqrt_eq_zero (hρ.buresDistSq_nonneg hσ), hρ.buresDistSq_eq_zero_iff hσ]

end BoundsAndDensity

/-! ### 6. Joint Concavity and Kraus-Channel Monotonicity -/

section JointConcavityAndKraus

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

private lemma fromBlocks_real_smul {m₁ m₂ : Type*} (c : ℝ)
    (A : Matrix m₁ m₁ 𝕜) (B : Matrix m₁ m₂ 𝕜) (C : Matrix m₂ m₁ 𝕜) (D : Matrix m₂ m₂ 𝕜) :
    c • fromBlocks A B C D = fromBlocks (c • A) (c • B) (c • C) (c • D) := by
  ext (i | i) (j | j) <;> simp

private lemma fromBlocks_sum {ι m₁ m₂ : Type*} (s : Finset ι)
    (A : ι → Matrix m₁ m₁ 𝕜) (B : ι → Matrix m₁ m₂ 𝕜)
    (C : ι → Matrix m₂ m₁ 𝕜) (D : ι → Matrix m₂ m₂ 𝕜) :
    ∑ i ∈ s, fromBlocks (A i) (B i) (C i) (D i) =
      fromBlocks (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, C i) (∑ i ∈ s, D i) := by
  ext (a | a) (b | b) <;> simp [Matrix.sum_apply]

/-- **Joint concavity / superadditivity of root Uhlmann fidelity**: for finite nonnegative weights
`w : ι → ℝ` and positive semidefinite families `ρ, σ : ι → Matrix n n 𝕜`,
`∑ i ∈ s, w i * F_root(ρ i, σ i) ≤ F_root(∑ i ∈ s, w i • ρ i, ∑ i ∈ s, w i • σ i)`. -/
theorem sum_smul_rootUhlmannFidelity_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {ρ σ : ι → Matrix n n 𝕜}
    (hρ : ∀ i ∈ s, (ρ i).PosSemidef) (hσ : ∀ i ∈ s, (σ i).PosSemidef) :
    ∑ i ∈ s, w i * rootUhlmannFidelity (ρ i) (σ i) ≤
      rootUhlmannFidelity (∑ i ∈ s, w i • ρ i) (∑ i ∈ s, w i • σ i) := by
  classical
  have hex : ∀ i : ι, ∃ X : Matrix n n 𝕜,
      i ∈ s → (fromBlocks (ρ i) X Xᴴ (σ i)).PosSemidef ∧
        RCLike.re X.trace = rootUhlmannFidelity (ρ i) (σ i) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨X, hB, hX⟩ :=
        (hρ i hi).exists_posSemidef_fromBlocks_re_trace_eq_rootUhlmannFidelity (hσ i hi)
      exact ⟨X, fun _ ↦ ⟨hB, hX⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose X hX using hex
  have hBsum : (∑ i ∈ s, w i • fromBlocks (ρ i) (X i) (X i)ᴴ (σ i)).PosSemidef :=
    posSemidef_sum s fun i hi ↦ (hX i hi).1.smul (hw i hi)
  have hBeq : ∑ i ∈ s, w i • fromBlocks (ρ i) (X i) (X i)ᴴ (σ i) =
      fromBlocks (∑ i ∈ s, w i • ρ i) (∑ i ∈ s, w i • X i)
        (∑ i ∈ s, w i • X i)ᴴ (∑ i ∈ s, w i • σ i) := by
    have hconj : (∑ i ∈ s, w i • X i)ᴴ = ∑ i ∈ s, w i • (X i)ᴴ := by
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ conjTranspose_real_smul (w i) (X i)
    simp_rw [fromBlocks_real_smul, fromBlocks_sum, hconj]
  rw [hBeq] at hBsum
  have hle := hBsum.re_trace_le_rootUhlmannFidelity_of_posSemidef_fromBlocks
  have htr : RCLike.re (∑ i ∈ s, w i • X i).trace =
      ∑ i ∈ s, w i * rootUhlmannFidelity (ρ i) (σ i) := by
    simp only [trace_sum, trace_smul, map_sum, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(hX i hi).2]
  rwa [htr] at hle

/-- Binary joint concavity of root Uhlmann fidelity for nonnegative weights `a, b`. -/
theorem PosSemidef.add_smul_rootUhlmannFidelity_le {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * rootUhlmannFidelity ρ₁ σ₁ + b * rootUhlmannFidelity ρ₂ σ₂ ≤
      rootUhlmannFidelity (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) := by
  have h := sum_smul_rootUhlmannFidelity_le (Finset.univ : Finset (Fin 2)) ![a, b]
    (fun i _ ↦ by fin_cases i <;> assumption)
    (ρ := ![ρ₁, ρ₂]) (σ := ![σ₁, σ₂])
    (fun i _ ↦ by fin_cases i <;> assumption)
    (fun i _ ↦ by fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using h

/-- Superadditivity of root Uhlmann fidelity on pairs of positive semidefinite matrices. -/
theorem PosSemidef.add_rootUhlmannFidelity_le {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef) :
    rootUhlmannFidelity ρ₁ σ₁ + rootUhlmannFidelity ρ₂ σ₂ ≤
      rootUhlmannFidelity (ρ₁ + ρ₂) (σ₁ + σ₂) := by
  simpa only [one_mul, one_smul] using
    hρ₁.add_smul_rootUhlmannFidelity_le hρ₂ hσ₁ hσ₂ zero_le_one zero_le_one

/-- Joint concavity of `rootUhlmannFidelity` on the product positive semidefinite cone as a
Mathlib `ConcaveOn` statement. -/
theorem concaveOn_rootUhlmannFidelity :
    ConcaveOn ℝ {p : Matrix n n 𝕜 × Matrix n n 𝕜 | p.1.PosSemidef ∧ p.2.PosSemidef}
      (fun p ↦ rootUhlmannFidelity p.1 p.2) := by
  refine ⟨?_, fun p hp q hq a b ha hb _ ↦ ?_⟩
  · intro p hp q hq a b ha hb _
    exact ⟨(hp.1.smul ha).add (hq.1.smul hb), (hp.2.smul ha).add (hq.2.smul hb)⟩
  · exact hp.1.add_smul_rootUhlmannFidelity_le hq.1 hp.2 hq.2 ha hb

/-- **Kraus-channel data-processing inequality (monotonicity of root Uhlmann fidelity)**: for any
trace-preserving family of Kraus operators `K : ι → Matrix k n 𝕜` satisfying
`∑ s, (K s)ᴴ * K s = 1` and any positive semidefinite `ρ, σ : Matrix n n 𝕜`,
`rootUhlmannFidelity ρ σ ≤ rootUhlmannFidelity (∑ s, K s * ρ * (K s)ᴴ) (∑ s, K s * σ * (K s)ᴴ)`.
-/
theorem PosSemidef.rootUhlmannFidelity_le_sum_kraus {ι k : Type*} [Fintype ι] [Fintype k]
    [DecidableEq n] (K : ι → Matrix k n 𝕜) (hK : ∑ s, (K s)ᴴ * K s = 1)
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootUhlmannFidelity ρ σ ≤
      rootUhlmannFidelity (∑ s, K s * ρ * (K s)ᴴ) (∑ s, K s * σ * (K s)ᴴ) := by
  obtain ⟨X, hB, hX⟩ := hρ.exists_posSemidef_fromBlocks_re_trace_eq_rootUhlmannFidelity hσ
  let L : ι → Matrix (k ⊕ k) (n ⊕ n) 𝕜 := fun s ↦ fromBlocks (K s) 0 0 (K s)
  have hsum_psd : (∑ s : ι, L s * fromBlocks ρ X Xᴴ σ * (L s)ᴴ).PosSemidef :=
    posSemidef_sum Finset.univ fun s _ ↦ hB.mul_mul_conjTranspose_same (L s)
  have hblock_term (s : ι) :
      L s * fromBlocks ρ X Xᴴ σ * (L s)ᴴ =
        fromBlocks (K s * ρ * (K s)ᴴ) (K s * X * (K s)ᴴ)
          (K s * X * (K s)ᴴ)ᴴ (K s * σ * (K s)ᴴ) := by
    simp only [L, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hsum_eq : ∑ s : ι, L s * fromBlocks ρ X Xᴴ σ * (L s)ᴴ =
      fromBlocks (∑ s, K s * ρ * (K s)ᴴ) (∑ s, K s * X * (K s)ᴴ)
        (∑ s, K s * X * (K s)ᴴ)ᴴ (∑ s, K s * σ * (K s)ᴴ) := by
    simp_rw [hblock_term, fromBlocks_sum, conjTranspose_sum]
  rw [hsum_eq] at hsum_psd
  have hle := hsum_psd.re_trace_le_rootUhlmannFidelity_of_posSemidef_fromBlocks
  have htr : (∑ s : ι, K s * X * (K s)ᴴ).trace = X.trace := by
    calc (∑ s : ι, K s * X * (K s)ᴴ).trace
        = ∑ s : ι, ((K s)ᴴ * K s * X).trace := by
          rw [trace_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by rw [trace_mul_cycle]
      _ = ((∑ s : ι, (K s)ᴴ * K s) * X).trace := by rw [← trace_sum, Finset.sum_mul]
      _ = X.trace := by rw [hK, Matrix.one_mul]
  rwa [htr, hX] at hle

end JointConcavityAndKraus

/-! ### 7. Sharpness Witness: Non-Concavity of Squared Uhlmann Fidelity -/

section SharpnessWitness

/-- **Sharpness witness on `Fin 3`**: squared Uhlmann fidelity is not jointly concave, even on
commuting diagonal density matrices. Specifically, for `ρ₁ = σ₁ = diag(1, 0, 0)`,
`ρ₂ = diag(0, 1, 0)`, and `σ₂ = diag(0, 0, 1)`, the equal mixture gives
`uhlmannFidelity ((1/2)•ρ₁ + (1/2)•ρ₂) ((1/2)•σ₁ + (1/2)•σ₂) = 1/4 < 1/2`. -/
theorem exists_uhlmannFidelity_not_jointlyConcave_fin_three {𝕜 : Type*} [RCLike 𝕜] :
    ∃ ρ₁ ρ₂ σ₁ σ₂ : Matrix (Fin 3) (Fin 3) 𝕜,
      ρ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧ σ₁.IsDensityMatrix ∧ σ₂.IsDensityMatrix ∧
        uhlmannFidelity ((1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂)
            ((1 / 2 : ℝ) • σ₁ + (1 / 2 : ℝ) • σ₂) <
          (1 / 2 : ℝ) * uhlmannFidelity ρ₁ σ₁ + (1 / 2 : ℝ) * uhlmannFidelity ρ₂ σ₂ := by
  let p₁ : Fin 3 → ℝ := ![1, 0, 0]
  let p₂ : Fin 3 → ℝ := ![0, 1, 0]
  let q₂ : Fin 3 → ℝ := ![0, 0, 1]
  let ρ₁ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal fun i ↦ (p₁ i : 𝕜)
  let ρ₂ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal fun i ↦ (p₂ i : 𝕜)
  let σ₂ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal fun i ↦ (q₂ i : 𝕜)
  have hp₁ : ∀ i, 0 ≤ p₁ i := fun i ↦ by fin_cases i <;> norm_num [p₁]
  have hp₂ : ∀ i, 0 ≤ p₂ i := fun i ↦ by fin_cases i <;> norm_num [p₂]
  have hq₂ : ∀ i, 0 ≤ q₂ i := fun i ↦ by fin_cases i <;> norm_num [q₂]
  have hdiag_dm (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
      (diagonal fun i ↦ (p i : 𝕜)).IsDensityMatrix := by
    rw [isDensityMatrix_iff]
    refine ⟨PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (hp i), ?_⟩
    rw [trace_diagonal, ← RCLike.ofReal_sum, hsum, RCLike.ofReal_one]
  have hρ₁ : ρ₁.IsDensityMatrix := hdiag_dm p₁ hp₁ (by simp [p₁, Fin.sum_univ_three])
  have hρ₂ : ρ₂.IsDensityMatrix := hdiag_dm p₂ hp₂ (by simp [p₂, Fin.sum_univ_three])
  have hσ₂ : σ₂.IsDensityMatrix := hdiag_dm q₂ hq₂ (by simp [q₂, Fin.sum_univ_three])
  refine ⟨ρ₁, ρ₂, ρ₁, σ₂, hρ₁, hρ₂, hρ₁, hσ₂, ?_⟩
  have hF₁ : uhlmannFidelity ρ₁ ρ₁ = 1 := hρ₁.uhlmannFidelity_self
  have hF₂ : uhlmannFidelity ρ₂ σ₂ = 0 := by
    rw [uhlmannFidelity_def, rootUhlmannFidelity_diagonal hp₂ hq₂]
    simp [p₂, q₂, Fin.sum_univ_three]
  have hmixρ : (1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂ =
      diagonal fun i ↦ (((1 / 2 : ℝ) * p₁ i + (1 / 2 : ℝ) * p₂ i : ℝ) : 𝕜) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [ρ₁, ρ₂, RCLike.real_smul_eq_coe_mul]
    · simp [ρ₁, ρ₂, hij]
  have hmixσ : (1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • σ₂ =
      diagonal fun i ↦ (((1 / 2 : ℝ) * p₁ i + (1 / 2 : ℝ) * q₂ i : ℝ) : 𝕜) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [ρ₁, σ₂, RCLike.real_smul_eq_coe_mul]
    · simp [ρ₁, σ₂, hij]
  have hmρ_nn : ∀ i, 0 ≤ (1 / 2 : ℝ) * p₁ i + (1 / 2 : ℝ) * p₂ i := fun i ↦ by
    fin_cases i <;> norm_num [p₁, p₂]
  have hmσ_nn : ∀ i, 0 ≤ (1 / 2 : ℝ) * p₁ i + (1 / 2 : ℝ) * q₂ i := fun i ↦ by
    fin_cases i <;> norm_num [p₁, q₂]
  rw [hmixρ, hmixσ, uhlmannFidelity_def, rootUhlmannFidelity_diagonal hmρ_nn hmσ_nn, hF₁, hF₂]
  simp only [Fin.sum_univ_three, p₁, p₂, q₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.sqrt_mul_self (by norm_num)]
  norm_num [hsq]

end SharpnessWitness

end Matrix

/-! ### 8. Data-Processing Inequality for Quantum Channels (`CStarMatrix`) -/

namespace QuantumInformation

section ChannelMonotonicity

open scoped CStarAlgebra Matrix

variable {n k : Type*} [Fintype n] [Fintype k]

/-- **Data-processing inequality for root Uhlmann fidelity**: every finite-dimensional quantum
channel `Φ : QuantumChannel n k` is non-decreasing on root Uhlmann fidelity of positive matrices
`0 ≤ ρ`, `0 ≤ σ` in `CStarMatrix n n ℂ`. -/
theorem QuantumChannel.rootUhlmannFidelity_le (Φ : QuantumChannel n k)
    {ρ σ : CStarMatrix n n ℂ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    Matrix.rootUhlmannFidelity (CStarMatrix.ofMatrix.symm ρ) (CStarMatrix.ofMatrix.symm σ) ≤
      Matrix.rootUhlmannFidelity (CStarMatrix.ofMatrix.symm (Φ ρ))
        (CStarMatrix.ofMatrix.symm (Φ σ)) := by
  classical
  have hρM : (CStarMatrix.ofMatrix.symm ρ).PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp hρ
  have hσM : (CStarMatrix.ofMatrix.symm σ).PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp hσ
  obtain ⟨K, hK⟩ := Φ.toCP.exists_schrodingerKraus
  have hΦ_eq : Φ.toCP = CStarMatrix.schrodingerKrausMap K :=
    CompletelyPositiveMap.ext fun X ↦ by simpa using hK X
  have hK_tp : ∑ s, (K s).conjTranspose * K s = 1 := by
    have htp := Φ.isTracePreserving
    rw [hΦ_eq] at htp
    exact (isTracePreserving_schrodingerKrausMap_iff K).mp htp
  let KM : (n × k) → Matrix k n ℂ := fun s ↦ CStarMatrix.ofMatrix.symm (K s)
  have hKM_tp : ∑ s, (KM s)ᴴ * KM s = 1 := by
    ext i j
    have hij := congrArg (fun M : CStarMatrix n n ℂ ↦ M i j) hK_tp
    simpa [KM, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
      CStarMatrix.one_apply] using hij
  have hmap (X : CStarMatrix n n ℂ) :
      CStarMatrix.ofMatrix.symm (Φ X) =
        ∑ s, KM s * CStarMatrix.ofMatrix.symm X * (KM s)ᴴ := by
    ext i j
    have hX := hK X
    change Φ X = ∑ s, K s * X * (K s).conjTranspose at hX
    have hij := congrArg (fun M : CStarMatrix k k ℂ ↦ M i j) hX
    simpa [KM, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply] using hij
  rw [hmap ρ, hmap σ]
  exact hρM.rootUhlmannFidelity_le_sum_kraus KM hKM_tp hσM

/-- **Data-processing inequality for squared Uhlmann fidelity**: every quantum channel
`Φ : QuantumChannel n k` is non-decreasing on `Matrix.uhlmannFidelity`. -/
theorem QuantumChannel.uhlmannFidelity_le (Φ : QuantumChannel n k)
    {ρ σ : CStarMatrix n n ℂ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    Matrix.uhlmannFidelity (CStarMatrix.ofMatrix.symm ρ) (CStarMatrix.ofMatrix.symm σ) ≤
      Matrix.uhlmannFidelity (CStarMatrix.ofMatrix.symm (Φ ρ))
        (CStarMatrix.ofMatrix.symm (Φ σ)) := by
  rw [Matrix.uhlmannFidelity_def, Matrix.uhlmannFidelity_def]
  have hle := Φ.rootUhlmannFidelity_le hρ hσ
  have h0 := Matrix.rootUhlmannFidelity_nonneg (CStarMatrix.ofMatrix.symm ρ)
    (CStarMatrix.ofMatrix.symm σ)
  nlinarith

/-- **Squared Bures distance contraction under quantum channels**: for every quantum channel
`Φ : QuantumChannel n k` and positive `ρ, σ : CStarMatrix n n ℂ`,
`buresDistSq (Φ ρ) (Φ σ) ≤ buresDistSq ρ σ`. -/
theorem QuantumChannel.buresDistSq_le (Φ : QuantumChannel n k)
    {ρ σ : CStarMatrix n n ℂ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    Matrix.buresDistSq (CStarMatrix.ofMatrix.symm (Φ ρ)) (CStarMatrix.ofMatrix.symm (Φ σ)) ≤
      Matrix.buresDistSq (CStarMatrix.ofMatrix.symm ρ) (CStarMatrix.ofMatrix.symm σ) := by
  rw [Matrix.buresDistSq_def, Matrix.buresDistSq_def]
  linarith [Φ.rootUhlmannFidelity_le hρ hσ]

/-- **Bures distance contraction under quantum channels**: for every quantum channel
`Φ : QuantumChannel n k` and positive `ρ, σ : CStarMatrix n n ℂ`,
`buresDist (Φ ρ) (Φ σ) ≤ buresDist ρ σ`. -/
theorem QuantumChannel.buresDist_le (Φ : QuantumChannel n k)
    {ρ σ : CStarMatrix n n ℂ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    Matrix.buresDist (CStarMatrix.ofMatrix.symm (Φ ρ)) (CStarMatrix.ofMatrix.symm (Φ σ)) ≤
      Matrix.buresDist (CStarMatrix.ofMatrix.symm ρ) (CStarMatrix.ofMatrix.symm σ) := by
  rw [Matrix.buresDist_def, Matrix.buresDist_def]
  exact Real.sqrt_le_sqrt (Φ.buresDistSq_le hρ hσ)

/-- **Non-vacuity witness on `Fin 2`**: a state-replacement qubit channel strictly increases
fidelity (`0 < 1`) and strictly contracts Bures distance (`0 < √2`) on orthogonal pure basis
states `|0⟩⟨0|` and `|1⟩⟨1|`. -/
theorem exists_quantumChannel_strict_fidelity_increase_fin_two :
    ∃ (Φ : QuantumChannel (Fin 2) (Fin 2)) (ρ σ : CStarMatrix (Fin 2) (Fin 2) ℂ),
      CStarMatrix.IsDensityMatrix ρ ∧ CStarMatrix.IsDensityMatrix σ ∧
        Matrix.rootUhlmannFidelity (CStarMatrix.ofMatrix.symm ρ) (CStarMatrix.ofMatrix.symm σ) <
          Matrix.rootUhlmannFidelity (CStarMatrix.ofMatrix.symm (Φ ρ))
            (CStarMatrix.ofMatrix.symm (Φ σ)) ∧
        Matrix.buresDist (CStarMatrix.ofMatrix.symm (Φ ρ)) (CStarMatrix.ofMatrix.symm (Φ σ)) <
          Matrix.buresDist (CStarMatrix.ofMatrix.symm ρ) (CStarMatrix.ofMatrix.symm σ) := by
  let ρ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 0 0
  let σ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 1 1
  have hρ : CStarMatrix.IsDensityMatrix ρ := CStarMatrix.isDensityMatrix_pure_stdBasis 0
  have hσ : CStarMatrix.IsDensityMatrix σ := CStarMatrix.isDensityMatrix_pure_stdBasis 1
  let Φ : QuantumChannel (Fin 2) (Fin 2) := QuantumChannel.replace ρ hρ
  let p : Fin 2 → ℝ := ![1, 0]
  let q : Fin 2 → ℝ := ![0, 1]
  have hp : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq : ∀ i, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hρM : CStarMatrix.ofMatrix.symm ρ = Matrix.diagonal fun i ↦ (p i : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, p, CStarMatrix.stdBasis_def]
  have hσM : CStarMatrix.ofMatrix.symm σ = Matrix.diagonal fun i ↦ (q i : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ, q, CStarMatrix.stdBasis_def]
  have hΦρ : Φ ρ = ρ := by simp [Φ, hρ.trace_eq_one]
  have hΦσ : Φ σ = ρ := by simp [Φ, hσ.trace_eq_one]
  have h0 : Matrix.rootUhlmannFidelity (CStarMatrix.ofMatrix.symm ρ)
      (CStarMatrix.ofMatrix.symm σ) = 0 := by
    rw [hρM, hσM]
    simpa [p, q, Fin.sum_univ_two] using Matrix.rootUhlmannFidelity_diagonal (𝕜 := ℂ) hp hq
  refine ⟨Φ, ρ, σ, hρ, hσ, ?_, ?_⟩
  · have h1 : Matrix.rootUhlmannFidelity (CStarMatrix.ofMatrix.symm (Φ ρ))
        (CStarMatrix.ofMatrix.symm (Φ σ)) = 1 := by
      rw [hΦρ, hΦσ]
      exact Matrix.IsDensityMatrix.rootUhlmannFidelity_self hρ
    linarith
  · rw [hΦρ, hΦσ, Matrix.IsDensityMatrix.buresDist_self hρ, Matrix.buresDist_def,
      Matrix.buresDistSq_def, h0]
    norm_num

end ChannelMonotonicity

end QuantumInformation
