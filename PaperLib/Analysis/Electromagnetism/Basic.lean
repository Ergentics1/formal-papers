module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Three-Dimensional Electromagnetic Vector Calculus and Time-Harmonic Maxwell Equations

This module develops real and complex three-dimensional vector algebra, cofactor cross-product
identities, classical Fr\'echet-derivative curl/divergence/gradient calculus, transverse plane
waves, regular electromagnetic media, weak curls and the $H(\mathrm{curl}; \Omega)$ space,
tangential boundary traces, and classical time-harmonic Maxwell equations (for real dissipative and
complex material tensors), together with explicit positive and negative witnesses.

## Main declarations

* Carriers and geometry: `Electromagnetism.Vec3R`, `Electromagnetism.Vec3C`,
  `Electromagnetism.Mat3R`, `Electromagnetism.Mat3C`, `Electromagnetism.stdBasisR`,
  `Electromagnetism.realToComplexVec`, `Electromagnetism.realToComplexMat`,
  `Electromagnetism.normSqR`, `Electromagnetism.euclidNormR`, `Electromagnetism.unitRadialNormal`,
  `Electromagnetism.quadFormR`, `Electromagnetism.hermitianDot`,
  `Electromagnetism.complexVecNormSq`, `Electromagnetism.norm_hermitianDot_le`.
* Algebraic cofactor identities (over any `[CommRing R]`):
  `Electromagnetism.mulVec_crossProduct_transpose_mulVec`,
  `Electromagnetism.transpose_mulVec_crossProduct_mulVec`,
  `Electromagnetism.mulVec_crossProduct_of_mul_eq_one`,
  `Electromagnetism.crossProduct_transpose_mulVec_of_mul_eq_one`,
  `Electromagnetism.crossProduct_self_crossProduct_of_unit_of_ortho`.
* Complex 3D differential calculus: `Electromagnetism.partialDerivC`, `Electromagnetism.grad3DC`,
  `Electromagnetism.curl3DC`, `Electromagnetism.div3DC`, `Electromagnetism.curlCurl3DC`,
  `Electromagnetism.curl3DC_smul_field`, `Electromagnetism.curl3DC_grad3DC`,
  `Electromagnetism.div3DC_curl3DC`.
* Plane waves: `Electromagnetism.planeWavePhase`, `Electromagnetism.planeWaveField`,
  `Electromagnetism.planeWaveMagneticField`, `Electromagnetism.curl3DC_planeWaveField`,
  `Electromagnetism.curl3DC_planeWaveMagneticField`,
  `Electromagnetism.satisfiesFreeSpaceMaxwell_planeWave`.
* Media, weak curl, $H(\mathrm{curl})$, and Maxwell equations: `Electromagnetism.IsRegularEMMedium`,
  `Electromagnetism.relPermittivity`, `Electromagnetism.HasWeakCurl`, `Electromagnetism.MemHCurl`,
  `Electromagnetism.tangentialTrace`, `Electromagnetism.SatisfiesComplexMaxwellEquations`,
  `Electromagnetism.SatisfiesMaxwellEquations`, `Electromagnetism.SatisfiesFreeSpaceMaxwell`,
  and positive/negative witnesses for every predicate.
-/

@[expose] public section

namespace Electromagnetism

open Matrix MeasureTheory
open scoped Matrix Topology Filter

/-! ### Carriers, Standard Basis, and Real-to-Complex Embeddings -/

section CarriersAndGeometry

/-- Three-dimensional real coordinate vector space $\mathbb{R}^3$. -/
abbrev Vec3R : Type := Fin 3 → ℝ

/-- Three-dimensional complex coordinate vector space $\mathbb{C}^3$. -/
abbrev Vec3C : Type := Fin 3 → ℂ

/-- Space of $3 \times 3$ real matrices $\mathbb{R}^{3 \times 3}$. -/
abbrev Mat3R : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- Space of $3 \times 3$ complex matrices $\mathbb{C}^{3 \times 3}$. -/
abbrev Mat3C : Type := Matrix (Fin 3) (Fin 3) ℂ

/-- The $i$-th standard basis vector $e_i \in \mathbb{R}^3$. -/
def stdBasisR (i : Fin 3) : Vec3R := Pi.single i 1
lemma stdBasisR_def (i : Fin 3) : stdBasisR i = Pi.single i 1 := rfl
@[simp, grind =] lemma stdBasisR_apply (i j : Fin 3) : stdBasisR i j = if j = i then 1 else 0 := by
  simp [stdBasisR, Pi.single_apply]

/-- Coordinatewise embedding $\mathbb{R}^3 \hookrightarrow \mathbb{C}^3$. -/
def realToComplexVec (v : Vec3R) : Vec3C := fun i ↦ (v i : ℂ)
lemma realToComplexVec_def (v : Vec3R) : realToComplexVec v = fun i ↦ (v i : ℂ) := rfl
@[simp, grind =] lemma realToComplexVec_apply (v : Vec3R) (i : Fin 3) :
    realToComplexVec v i = (v i : ℂ) := rfl
@[simp] lemma realToComplexVec_zero : realToComplexVec 0 = 0 := by ext i; simp
lemma realToComplexVec_add (u v : Vec3R) :
    realToComplexVec (u + v) = realToComplexVec u + realToComplexVec v := by ext i; simp
lemma realToComplexVec_sub (u v : Vec3R) :
    realToComplexVec (u - v) = realToComplexVec u - realToComplexVec v := by ext i; simp
lemma realToComplexVec_neg (v : Vec3R) : realToComplexVec (-v) = -realToComplexVec v := by
  ext i; simp
lemma realToComplexVec_smul (c : ℝ) (v : Vec3R) :
    realToComplexVec (c • v) = (c : ℂ) • realToComplexVec v := by ext i; simp

/-- Compatibility of `realToComplexVec` with the three-dimensional cross product. -/
theorem realToComplexVec_crossProduct (u v : Vec3R) :
    realToComplexVec (u ⨯₃ v) = realToComplexVec u ⨯₃ realToComplexVec v := by
  ext i; fin_cases i <;> simp [cross_apply]

/-- Compatibility of `realToComplexVec` with the dot product. -/
theorem realToComplexVec_dotProduct (u v : Vec3R) :
    realToComplexVec u ⬝ᵥ realToComplexVec v = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Entrywise embedding $\mathbb{R}^{3 \times 3} \hookrightarrow \mathbb{C}^{3 \times 3}$. -/
def realToComplexMat (A : Mat3R) : Mat3C := Matrix.of fun i j ↦ (A i j : ℂ)
lemma realToComplexMat_def (A : Mat3R) : realToComplexMat A = Matrix.of fun i j ↦ (A i j : ℂ) := rfl
@[simp, grind =] lemma realToComplexMat_apply (A : Mat3R) (i j : Fin 3) :
    realToComplexMat A i j = (A i j : ℂ) := rfl
@[simp] lemma realToComplexMat_zero : realToComplexMat 0 = 0 := by ext i j; simp
@[simp] lemma realToComplexMat_one : realToComplexMat 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma realToComplexMat_add (A B : Mat3R) :
    realToComplexMat (A + B) = realToComplexMat A + realToComplexMat B := by ext i j; simp
lemma realToComplexMat_sub (A B : Mat3R) :
    realToComplexMat (A - B) = realToComplexMat A - realToComplexMat B := by ext i j; simp
lemma realToComplexMat_neg (A : Mat3R) : realToComplexMat (-A) = -realToComplexMat A := by
  ext i j; simp

/-- Multiplicativity of `realToComplexMat`. -/
theorem realToComplexMat_mul (A B : Mat3R) :
    realToComplexMat (A * B) = realToComplexMat A * realToComplexMat B := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Compatibility of `realToComplexMat` with matrix transposition. -/
theorem realToComplexMat_transpose (A : Mat3R) : realToComplexMat Aᵀ = (realToComplexMat A)ᵀ := by
  ext i j; simp

/-- Compatibility of `realToComplexMat` with real scalar multiplication. -/
theorem realToComplexMat_smul (c : ℝ) (A : Mat3R) :
    realToComplexMat (c • A) = (c : ℂ) • realToComplexMat A := by ext i j; simp

/-- Compatibility of `realToComplexMat` with matrix-vector multiplication. -/
theorem realToComplexMat_mulVec (A : Mat3R) (v : Vec3R) :
    realToComplexMat A *ᵥ realToComplexVec v = realToComplexVec (A *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Compatibility of `realToComplexMat` with the determinant. -/
theorem realToComplexMat_det (A : Mat3R) : (realToComplexMat A).det = (A.det : ℂ) := by
  simp [Matrix.det_fin_three]

/-- Squared Euclidean norm $\|x\|_2^2 = x \cdot x$ on $\mathbb{R}^3$. -/
def normSqR (x : Vec3R) : ℝ := x ⬝ᵥ x
lemma normSqR_def (x : Vec3R) : normSqR x = x ⬝ᵥ x := rfl
@[grind =] lemma normSqR_apply (x : Vec3R) : normSqR x = x ⬝ᵥ x := rfl
@[simp] lemma normSqR_zero : normSqR 0 = 0 := by simp [normSqR]
@[simp] lemma normSqR_neg (x : Vec3R) : normSqR (-x) = normSqR x := by simp [normSqR]

/-- Explicit coordinate sum formula $\|x\|_2^2 = x_0^2 + x_1^2 + x_2^2$. -/
theorem normSqR_eq_sum_sq (x : Vec3R) : normSqR x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [normSqR, dotProduct, Fin.sum_univ_three, sq]
@[simp] lemma normSqR_smul (c : ℝ) (x : Vec3R) : normSqR (c • x) = c ^ 2 * normSqR x := by
  simp only [normSqR_eq_sum_sq, Pi.smul_apply, smul_eq_mul]; ring

/-- Non-negativity of `normSqR`. -/
theorem normSqR_nonneg (x : Vec3R) : 0 ≤ normSqR x := by rw [normSqR_eq_sum_sq]; positivity

/-- Vanishing characterization of `normSqR`. -/
@[simp] theorem normSqR_eq_zero_iff (x : Vec3R) : normSqR x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact normSqR_zero⟩
  rw [normSqR_eq_sum_sq] at h
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- Positivity of `normSqR` for nonzero vectors. -/
theorem normSqR_pos {x : Vec3R} (hx : x ≠ 0) : 0 < normSqR x :=
  lt_of_le_of_ne (normSqR_nonneg x) (Ne.symm (mt (normSqR_eq_zero_iff x).mp hx))

/-- Euclidean norm $\|x\|_2 = \sqrt{x \cdot x}$ on $\mathbb{R}^3$. -/
noncomputable def euclidNormR (x : Vec3R) : ℝ := Real.sqrt (normSqR x)
lemma euclidNormR_def (x : Vec3R) : euclidNormR x = Real.sqrt (normSqR x) := rfl
@[grind =] lemma euclidNormR_apply (x : Vec3R) : euclidNormR x = Real.sqrt (normSqR x) := rfl
@[simp] lemma euclidNormR_zero : euclidNormR 0 = 0 := by simp [euclidNormR]
@[simp] lemma euclidNormR_neg (x : Vec3R) : euclidNormR (-x) = euclidNormR x := by
  simp [euclidNormR]

/-- Non-negativity of `euclidNormR`. -/
theorem euclidNormR_nonneg (x : Vec3R) : 0 ≤ euclidNormR x := Real.sqrt_nonneg _

/-- Squaring `euclidNormR` recovers `normSqR`. -/
@[simp] theorem euclidNormR_sq (x : Vec3R) : euclidNormR x ^ 2 = normSqR x :=
  Real.sq_sqrt (normSqR_nonneg x)

/-- Vanishing characterization of `euclidNormR`. -/
@[simp] theorem euclidNormR_eq_zero_iff (x : Vec3R) : euclidNormR x = 0 ↔ x = 0 := by
  rw [euclidNormR, Real.sqrt_eq_zero (normSqR_nonneg x), normSqR_eq_zero_iff]

/-- Positivity of `euclidNormR` for nonzero vectors. -/
theorem euclidNormR_pos {x : Vec3R} (hx : x ≠ 0) : 0 < euclidNormR x :=
  Real.sqrt_pos.mpr (normSqR_pos hx)

/-- Positive Euclidean norm implies non-vanishing of the vector. -/
theorem ne_zero_of_euclidNormR_pos {x : Vec3R} (hx : 0 < euclidNormR x) : x ≠ 0 := by
  intro h0; rw [h0, euclidNormR_zero] at hx; exact lt_irrefl 0 hx

/-- Positive homogeneity $\|c x\|_2 = |c| \|x\|_2$ of `euclidNormR`. -/
theorem euclidNormR_smul (c : ℝ) (x : Vec3R) : euclidNormR (c • x) = |c| * euclidNormR x := by
  rw [euclidNormR, normSqR_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclidNormR]

/-- Homogeneity of `euclidNormR` for nonnegative scalars. -/
theorem euclidNormR_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : Vec3R) :
    euclidNormR (c • x) = c * euclidNormR x := by rw [euclidNormR_smul, abs_of_nonneg hc]

/-- Real Cauchy--Schwarz inequality $|x \cdot y| \le \|x\|_2 \|y\|_2$ on $\mathbb{R}^3$. -/
theorem abs_dotProduct_le_euclidNormR (x y : Vec3R) :
    |x ⬝ᵥ y| ≤ euclidNormR x * euclidNormR y := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (euclidNormR_nonneg x) (euclidNormR_nonneg y)),
    sq_abs, mul_pow, euclidNormR_sq, euclidNormR_sq, normSqR_eq_sum_sq, normSqR_eq_sum_sq]
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1),
    sq_nonneg (x 2 * y 0 - x 0 * y 2)]

/-- Unit radial normal $\hat{x} = x / \|x\|_2 \in \mathbb{R}^3$ (with $\hat{0} = 0$). -/
noncomputable def unitRadialNormal (x : Vec3R) : Vec3R := (euclidNormR x)⁻¹ • x
lemma unitRadialNormal_def (x : Vec3R) : unitRadialNormal x = (euclidNormR x)⁻¹ • x := rfl
@[grind =] lemma unitRadialNormal_apply (x : Vec3R) :
    unitRadialNormal x = (euclidNormR x)⁻¹ • x := rfl
@[simp] lemma unitRadialNormal_zero : unitRadialNormal 0 = 0 := by simp [unitRadialNormal]

/-- Scaling the unit radial vector by $\|x\|_2$ recovers $x$ unconditionally. -/
@[simp] theorem euclidNormR_smul_unitRadialNormal (x : Vec3R) :
    euclidNormR x • unitRadialNormal x = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [unitRadialNormal, smul_smul, mul_inv_cancel₀ (euclidNormR_pos hx).ne', one_smul]

/-- For every nonzero $x \in \mathbb{R}^3$, $\|\hat{x}\|_2^2 = 1$. -/
theorem normSqR_unitRadialNormal {x : Vec3R} (hx : x ≠ 0) : normSqR (unitRadialNormal x) = 1 := by
  have hr : euclidNormR x ≠ 0 := (euclidNormR_pos hx).ne'
  rw [unitRadialNormal, normSqR_smul, ← euclidNormR_sq x]; field_simp [hr]

/-- For every nonzero $x \in \mathbb{R}^3$, $\|\hat{x}\|_2 = 1$. -/
theorem euclidNormR_unitRadialNormal {x : Vec3R} (hx : x ≠ 0) :
    euclidNormR (unitRadialNormal x) = 1 := by
  rw [euclidNormR, normSqR_unitRadialNormal hx, Real.sqrt_one]

/-- Positive scaling invariance $\widehat{c x} = \hat{x}$ for $c > 0$. -/
theorem unitRadialNormal_smul_pos {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    unitRadialNormal (c • x) = unitRadialNormal x := by
  rw [unitRadialNormal, euclidNormR_smul_nonneg hc.le, mul_inv, smul_smul, unitRadialNormal]
  congr 1; field_simp [hc.ne']

/-- Real quadratic form $\xi^T A \xi = \xi \cdot (A \xi)$ on $\mathbb{R}^3$. -/
def quadFormR (A : Mat3R) (ξ : Vec3R) : ℝ := ξ ⬝ᵥ (A *ᵥ ξ)
lemma quadFormR_def (A : Mat3R) (ξ : Vec3R) : quadFormR A ξ = ξ ⬝ᵥ (A *ᵥ ξ) := rfl
@[grind =] lemma quadFormR_apply (A : Mat3R) (ξ : Vec3R) : quadFormR A ξ = ξ ⬝ᵥ (A *ᵥ ξ) := rfl
@[simp] lemma quadFormR_zero (ξ : Vec3R) : quadFormR 0 ξ = 0 := by simp [quadFormR]
@[simp] lemma quadFormR_zero_vec (A : Mat3R) : quadFormR A 0 = 0 := by simp [quadFormR]
@[simp] lemma quadFormR_one (ξ : Vec3R) : quadFormR 1 ξ = normSqR ξ := by simp [quadFormR, normSqR]
@[simp] lemma quadFormR_smul (c : ℝ) (A : Mat3R) (ξ : Vec3R) :
    quadFormR (c • A) ξ = c * quadFormR A ξ := by
  simp [quadFormR, Matrix.smul_mulVec, dotProduct_smul]
lemma quadFormR_add (A B : Mat3R) (ξ : Vec3R) :
    quadFormR (A + B) ξ = quadFormR A ξ + quadFormR B ξ := by
  simp [quadFormR, Matrix.add_mulVec, dotProduct_add]
lemma quadFormR_sub (A B : Mat3R) (ξ : Vec3R) :
    quadFormR (A - B) ξ = quadFormR A ξ - quadFormR B ξ := by
  simp [quadFormR, Matrix.sub_mulVec, dotProduct_sub]

/-- Sesquilinear Hermitian inner product $\langle u, v \rangle = \sum_{i=0}^2 \overline{u_i} v_i$
on $\mathbb{C}^3$. -/
def hermitianDot (u v : Vec3C) : ℂ := ∑ i : Fin 3, star (u i) * v i
lemma hermitianDot_def (u v : Vec3C) : hermitianDot u v = ∑ i : Fin 3, star (u i) * v i := rfl
@[grind =] lemma hermitianDot_apply (u v : Vec3C) :
    hermitianDot u v = ∑ i : Fin 3, star (u i) * v i := rfl
@[simp] lemma hermitianDot_zero_left (v : Vec3C) : hermitianDot 0 v = 0 := by simp [hermitianDot]
@[simp] lemma hermitianDot_zero_right (u : Vec3C) : hermitianDot u 0 = 0 := by simp [hermitianDot]
lemma hermitianDot_add_left (u₁ u₂ v : Vec3C) :
    hermitianDot (u₁ + u₂) v = hermitianDot u₁ v + hermitianDot u₂ v := by
  simp [hermitianDot, add_mul, Finset.sum_add_distrib]
lemma hermitianDot_add_right (u v₁ v₂ : Vec3C) :
    hermitianDot u (v₁ + v₂) = hermitianDot u v₁ + hermitianDot u v₂ := by
  simp [hermitianDot, mul_add, Finset.sum_add_distrib]
lemma hermitianDot_smul_left (c : ℂ) (u v : Vec3C) :
    hermitianDot (c • u) v = star c * hermitianDot u v := by
  simp [hermitianDot, Finset.mul_sum, mul_assoc]
lemma hermitianDot_smul_right (c : ℂ) (u v : Vec3C) :
    hermitianDot u (c • v) = c * hermitianDot u v := by
  simp [hermitianDot, Finset.mul_sum, mul_left_comm]

/-- Conjugate symmetry $\overline{\langle u, v \rangle} = \langle v, u \rangle$. -/
theorem hermitianDot_conj_symm (u v : Vec3C) : star (hermitianDot u v) = hermitianDot v u := by
  simp [hermitianDot, mul_comm]

/-- Squared Euclidean $\ell^2$ norm $\sum_{i=0}^2 |u_i|^2$ on $\mathbb{C}^3$. -/
noncomputable def complexVecNormSq (u : Vec3C) : ℝ := ∑ i : Fin 3, ‖u i‖ ^ 2
lemma complexVecNormSq_def (u : Vec3C) : complexVecNormSq u = ∑ i : Fin 3, ‖u i‖ ^ 2 := rfl
@[grind =] lemma complexVecNormSq_apply (u : Vec3C) :
    complexVecNormSq u = ∑ i : Fin 3, ‖u i‖ ^ 2 := rfl
@[simp] lemma complexVecNormSq_zero : complexVecNormSq 0 = 0 := by simp [complexVecNormSq]
@[simp] lemma complexVecNormSq_smul (c : ℂ) (u : Vec3C) :
    complexVecNormSq (c • u) = ‖c‖ ^ 2 * complexVecNormSq u := by
  simp [complexVecNormSq, mul_pow, Finset.mul_sum]

/-- Non-negativity of `complexVecNormSq`. -/
theorem complexVecNormSq_nonneg (u : Vec3C) : 0 ≤ complexVecNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vanishing characterization of `complexVecNormSq`. -/
@[simp] theorem complexVecNormSq_eq_zero_iff (u : Vec3C) : complexVecNormSq u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact complexVecNormSq_zero⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖u i‖).mp h
  ext i; exact norm_eq_zero.mp (by nlinarith [hterm i (Finset.mem_univ i), norm_nonneg (u i)])

/-- Diagonal evaluation $\langle u, u \rangle = \|u\|_2^2$ of `hermitianDot`. -/
theorem hermitianDot_self (u : Vec3C) : hermitianDot u u = (complexVecNormSq u : ℂ) := by
  simp only [hermitianDot, complexVecNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.star_def, mul_comm, Complex.mul_conj']

/-- Complex Cauchy--Schwarz inequality $|\langle u, v \rangle| \le \|u\|_2 \|v\|_2$. -/
theorem norm_hermitianDot_le (u v : Vec3C) :
    ‖hermitianDot u v‖ ≤ Real.sqrt (complexVecNormSq u) * Real.sqrt (complexVecNormSq v) := by
  have htri : ‖hermitianDot u v‖ ≤ ∑ i : Fin 3, ‖u i‖ * ‖v i‖ := (norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_star])
  refine htri.trans ?_; rw [← Real.sqrt_mul (complexVecNormSq_nonneg u)]
  exact Real.le_sqrt_of_sq_le
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖))

end CarriersAndGeometry

/-! ### Algebraic Cofactor Cross-Product Identities -/

section CofactorIdentities

variable {R : Type*} [CommRing R]

/-- Cofactor identity over any commutative ring:
$M ((M^T u) \times (M^T v)) = (\det M)(u \times v)$. -/
theorem mulVec_crossProduct_transpose_mulVec (M : Matrix (Fin 3) (Fin 3) R) (u v : Fin 3 → R) :
    M *ᵥ ((Mᵀ *ᵥ u) ⨯₃ (Mᵀ *ᵥ v)) = M.det • (u ⨯₃ v) := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.transpose_apply,
    Matrix.det_fin_three, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Transposed cofactor identity over any commutative ring:
$M^T ((M u) \times (M v)) = (\det M)(u \times v)$. -/
theorem transpose_mulVec_crossProduct_mulVec (M : Matrix (Fin 3) (Fin 3) R)
    (u v : Fin 3 → R) :
    Mᵀ *ᵥ ((M *ᵥ u) ⨯₃ (M *ᵥ v)) = M.det • (u ⨯₃ v) := by
  simpa [Matrix.det_transpose] using mulVec_crossProduct_transpose_mulVec Mᵀ u v

/-- Inverse-pair cofactor identity over any commutative ring: if $M_{\mathrm{inv}} M = I$, then
$M (u \times v) = (\det M)((M_{\mathrm{inv}}^T u) \times (M_{\mathrm{inv}}^T v))$. -/
theorem mulVec_crossProduct_of_mul_eq_one {M M_inv : Matrix (Fin 3) (Fin 3) R}
    (h : M_inv * M = 1) (u v : Fin 3 → R) :
    M *ᵥ (u ⨯₃ v) = M.det • ((M_invᵀ *ᵥ u) ⨯₃ (M_invᵀ *ᵥ v)) := by
  have hT : Mᵀ * M_invᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  have h1 := mulVec_crossProduct_transpose_mulVec M (M_invᵀ *ᵥ u) (M_invᵀ *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1

/-- Contravariant cross-product transformation under $M_{\mathrm{inv}} M = I$:
$(M_{\mathrm{inv}}^T u) \times (M_{\mathrm{inv}}^T v) = (\det M_{\mathrm{inv}}) M (u \times v)$. -/
theorem crossProduct_transpose_mulVec_of_mul_eq_one {M M_inv : Matrix (Fin 3) (Fin 3) R}
    (h : M_inv * M = 1) (u v : Fin 3 → R) :
    (M_invᵀ *ᵥ u) ⨯₃ (M_invᵀ *ᵥ v) = M_inv.det • (M *ᵥ (u ⨯₃ v)) := by
  have hdet : M_inv.det * M.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  rw [mulVec_crossProduct_of_mul_eq_one h u v, smul_smul, hdet, one_smul]

/-- Double cross product of a unit vector with an orthogonal vector:
$\nu \cdot \nu = 1$ and $\nu \cdot u = 0$ imply $\nu \times (\nu \times u) = -u$. -/
theorem crossProduct_self_crossProduct_of_unit_of_ortho {ν u : Fin 3 → R}
    (hν : ν ⬝ᵥ ν = 1) (hortho : ν ⬝ᵥ u = 0) :
    ν ⨯₃ (ν ⨯₃ u) = -u := by
  rw [cross_cross_eq_smul_sub_smul', hortho, zero_smul, zero_sub, hν, one_smul]

end CofactorIdentities

/-! ### Complex Three-Dimensional Differential Calculus -/

section DifferentialCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate partial derivative $\partial_i f(x) = Df(x)(e_i)$ via `fderiv ℝ`. -/
noncomputable def partialDerivC (i : Fin 3) (f : Vec3R → E) (x : Vec3R) : E :=
  fderiv ℝ f x (stdBasisR i)
lemma partialDerivC_def (i : Fin 3) (f : Vec3R → E) (x : Vec3R) :
    partialDerivC i f x = fderiv ℝ f x (stdBasisR i) := rfl
@[grind =] lemma partialDerivC_apply (i : Fin 3) (f : Vec3R → E) (x : Vec3R) :
    partialDerivC i f x = fderiv ℝ f x (stdBasisR i) := rfl
@[simp] lemma partialDerivC_zero (i : Fin 3) (x : Vec3R) :
    partialDerivC i (0 : Vec3R → E) x = 0 := by simp [partialDerivC]
@[simp] lemma partialDerivC_const (i : Fin 3) (c : E) (x : Vec3R) :
    partialDerivC i (fun _ ↦ c) x = 0 := by simp [partialDerivC]
lemma partialDerivC_add {f g : Vec3R → E} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivC i (fun y ↦ f y + g y) x = partialDerivC i f x + partialDerivC i g x := by
  change fderiv ℝ (f + g) x (stdBasisR i) = _; rw [fderiv_add hf hg]; rfl
lemma partialDerivC_sub {f g : Vec3R → E} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivC i (fun y ↦ f y - g y) x = partialDerivC i f x - partialDerivC i g x := by
  change fderiv ℝ (f - g) x (stdBasisR i) = _; rw [fderiv_sub hf hg]; rfl
lemma partialDerivC_neg (f : Vec3R → E) (x : Vec3R) (i : Fin 3) :
    partialDerivC i (fun y ↦ -f y) x = -partialDerivC i f x := by
  change fderiv ℝ (-f) x (stdBasisR i) = _; rw [fderiv_neg]; rfl
lemma partialDerivC_smul_real (c : ℝ) (f : Vec3R → E) (x : Vec3R) (i : Fin 3) :
    partialDerivC i (fun y ↦ c • f y) x = c • partialDerivC i f x := by
  change fderiv ℝ (c • f) x (stdBasisR i) = _; rw [fderiv_const_smul_field]; rfl
lemma partialDerivC_smul_complex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : ℂ) {f : Vec3R → F} {x : Vec3R} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDerivC i (fun y ↦ c • f y) x = c • partialDerivC i f x := by
  let L : F →L[ℝ] F := (c • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
  have hcomp : HasFDerivAt (fun y ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  have hfun : (fun y ↦ c • f y) = fun y ↦ L (f y) := rfl
  rw [partialDerivC, hfun, hcomp.fderiv]; rfl

/-- Product rule for `partialDerivC` on complex-valued scalar fields. -/
theorem partialDerivC_smul_field {φ u : Vec3R → ℂ} {x : Vec3R}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    partialDerivC i (fun y ↦ φ y * u y) x =
      partialDerivC i φ x * u x + φ x * partialDerivC i u x := by
  have hmul : HasFDerivAt (fun y ↦ φ y * u y)
      (φ x • fderiv ℝ u x + u x • fderiv ℝ φ x) x := hφ.hasFDerivAt.mul hu.hasFDerivAt
  rw [partialDerivC, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDerivC]; ring

/-- Local agreement of `partialDerivC` on functions equal on a neighborhood. -/
theorem partialDerivC_congr_nhds {f g : Vec3R → E} {x : Vec3R}
    (hfg : f =ᶠ[nhds x] g) (i : Fin 3) :
    partialDerivC i f x = partialDerivC i g x := by rw [partialDerivC, hfg.fderiv_eq, partialDerivC]

/-- Coordinate projection commutes with `partialDerivC` for differentiable `Vec3C` fields. -/
theorem partialDerivC_pi_apply {u : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    partialDerivC i (fun y ↦ u y j) x = partialDerivC i u x j := by
  have hproj : HasFDerivAt (fun y ↦ u y j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).comp (fderiv ℝ u x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).hasFDerivAt.comp x
      hu.hasFDerivAt
  rw [partialDerivC, hproj.fderiv]; rfl

/-- Schwarz symmetry $\partial_i \partial_j f(x) = \partial_j \partial_i f(x)$ for $C^2$ maps. -/
theorem partialDerivC_comm {f : Vec3R → E} {x : Vec3R} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    partialDerivC i (partialDerivC j f) x = partialDerivC j (partialDerivC i f) x := by
  have hdf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hev : ∀ k l : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasisR k)) x (stdBasisR l) =
      fderiv ℝ (fderiv ℝ f) x (stdBasisR l) (stdBasisR k) := fun k l ↦ by
    have h : HasFDerivAt (fun y ↦ fderiv ℝ f y (stdBasisR k)) _ x :=
      (ContinuousLinearMap.apply ℝ E (stdBasisR k)).hasFDerivAt.comp x hdf.hasFDerivAt
    rw [h.fderiv]; rfl
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasisR j)) x (stdBasisR i) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasisR i)) x (stdBasisR j)
  rw [hev j i, hev i j]
  exact hf.isSymmSndFDerivAt (by norm_num) (stdBasisR i) (stdBasisR j)

/-- Classical complex gradient $\nabla \varphi(x) = (\partial_0 \varphi(x), \partial_1 \varphi(x),
\partial_2 \varphi(x))$. -/
noncomputable def grad3DC (φ : Vec3R → ℂ) (x : Vec3R) : Vec3C := fun i ↦ partialDerivC i φ x
lemma grad3DC_def (φ : Vec3R → ℂ) (x : Vec3R) : grad3DC φ x = fun i ↦ partialDerivC i φ x := rfl
@[simp, grind =] lemma grad3DC_apply (φ : Vec3R → ℂ) (x : Vec3R) (i : Fin 3) :
    grad3DC φ x i = partialDerivC i φ x := rfl
@[simp] lemma grad3DC_zero (x : Vec3R) : grad3DC 0 x = 0 := by ext i; simp
@[simp] lemma grad3DC_const (c : ℂ) (x : Vec3R) : grad3DC (fun _ ↦ c) x = 0 := by ext i; simp
lemma grad3DC_add {φ ψ : Vec3R → ℂ} {x : Vec3R}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    grad3DC (fun y ↦ φ y + ψ y) x = grad3DC φ x + grad3DC ψ x := by
  ext i; exact partialDerivC_add hφ hψ i
lemma grad3DC_smul (c : ℂ) {φ : Vec3R → ℂ} {x : Vec3R} (hφ : DifferentiableAt ℝ φ x) :
    grad3DC (fun y ↦ c * φ y) x = c • grad3DC φ x := by
  ext i; exact partialDerivC_smul_complex c hφ i

/-- Classical three-dimensional curl $\nabla \times u$ of a complex vector field. -/
noncomputable def curl3DC (u : Vec3R → Vec3C) (x : Vec3R) : Vec3C :=
  ![partialDerivC 1 (fun y ↦ u y 2) x - partialDerivC 2 (fun y ↦ u y 1) x,
    partialDerivC 2 (fun y ↦ u y 0) x - partialDerivC 0 (fun y ↦ u y 2) x,
    partialDerivC 0 (fun y ↦ u y 1) x - partialDerivC 1 (fun y ↦ u y 0) x]
lemma curl3DC_def (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC u x =
      ![partialDerivC 1 (fun y ↦ u y 2) x - partialDerivC 2 (fun y ↦ u y 1) x,
        partialDerivC 2 (fun y ↦ u y 0) x - partialDerivC 0 (fun y ↦ u y 2) x,
        partialDerivC 0 (fun y ↦ u y 1) x - partialDerivC 1 (fun y ↦ u y 0) x] := rfl
@[simp, grind =] lemma curl3DC_apply_zero (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC u x 0 = partialDerivC 1 (fun y ↦ u y 2) x - partialDerivC 2 (fun y ↦ u y 1) x := rfl
@[simp, grind =] lemma curl3DC_apply_one (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC u x 1 = partialDerivC 2 (fun y ↦ u y 0) x - partialDerivC 0 (fun y ↦ u y 2) x := rfl
@[simp, grind =] lemma curl3DC_apply_two (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC u x 2 = partialDerivC 0 (fun y ↦ u y 1) x - partialDerivC 1 (fun y ↦ u y 0) x := rfl
@[simp] lemma curl3DC_zero (x : Vec3R) : curl3DC 0 x = 0 := by ext i; fin_cases i <;> simp
@[simp] lemma curl3DC_const (c : Vec3C) (x : Vec3R) : curl3DC (fun _ ↦ c) x = 0 := by
  ext i; fin_cases i <;> simp
private lemma differentiableAt_vec3C_apply {u : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ u y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt.comp x hu

/-- Complex scalar homogeneity of `curl3DC`. -/
theorem curl3DC_smul (c : ℂ) {u : Vec3R → Vec3C} {x : Vec3R} (hu : DifferentiableAt ℝ u x) :
    curl3DC (fun y ↦ c • u y) x = c • curl3DC u x := by
  have hsmul : ∀ i j : Fin 3,
      partialDerivC i (fun y ↦ c * u y j) x = c * partialDerivC i (fun y ↦ u y j) x :=
    fun i j ↦ partialDerivC_smul_complex c (differentiableAt_vec3C_apply hu j) i
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl3DC_apply_zero,
    curl3DC_apply_one, curl3DC_apply_two, Pi.smul_apply, smul_eq_mul, hsmul] <;> ring

/-- Additivity of `curl3DC`. -/
theorem curl3DC_add {u v : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    curl3DC (fun y ↦ u y + v y) x = curl3DC u x + curl3DC v x := by
  have hu' := differentiableAt_vec3C_apply hu; have hv' := differentiableAt_vec3C_apply hv
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl3DC_apply_zero,
    curl3DC_apply_one, curl3DC_apply_two, Pi.add_apply, partialDerivC_add (hu' _) (hv' _)] <;> ring

/-- Subtractivity of `curl3DC`. -/
theorem curl3DC_sub {u v : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    curl3DC (fun y ↦ u y - v y) x = curl3DC u x - curl3DC v x := by
  have hu' := differentiableAt_vec3C_apply hu; have hv' := differentiableAt_vec3C_apply hv
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl3DC_apply_zero,
    curl3DC_apply_one, curl3DC_apply_two, Pi.sub_apply, partialDerivC_sub (hu' _) (hv' _)] <;> ring

/-- Negation equivariance of `curl3DC`. -/
theorem curl3DC_neg (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC (fun y ↦ -u y) x = -curl3DC u x := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl3DC_apply_zero,
    curl3DC_apply_one, curl3DC_apply_two, Pi.neg_apply, partialDerivC_neg] <;> ring

/-- Local agreement of `curl3DC` on vector fields equal on a neighborhood. -/
theorem curl3DC_congr_nhds {u v : Vec3R → Vec3C} {x : Vec3R} (huv : u =ᶠ[nhds x] v) :
    curl3DC u x = curl3DC v x := by
  have hcomp : ∀ j : Fin 3, (fun y ↦ u y j) =ᶠ[nhds x] (fun y ↦ v y j) := fun j ↦
    huv.mono fun y hy ↦ congr_fun hy j
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl3DC_apply_zero,
    curl3DC_apply_one, curl3DC_apply_two, partialDerivC_congr_nhds (hcomp _)]

/-- Leibniz rule: $\nabla \times (\varphi u) = (\nabla \varphi) \times u + \varphi (\nabla \times
u)$. -/
theorem curl3DC_smul_field {φ : Vec3R → ℂ} {u : Vec3R → Vec3C} {x : Vec3R}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    curl3DC (fun y ↦ φ y • u y) x = grad3DC φ x ⨯₃ u x + φ x • curl3DC u x := by
  have hu' := differentiableAt_vec3C_apply hu
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl3DC_apply_zero,
    curl3DC_apply_one, curl3DC_apply_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, grad3DC_apply, partialDerivC_smul_field hφ (hu' _)] <;> ring

/-- Coordinate expansion $\nabla \times u = \sum_{m=0}^2 (\nabla u_m) \times e_m$. -/
theorem curl3DC_eq_sum_grad3DC_cross_stdBasis (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC u x = ∑ m : Fin 3, grad3DC (fun y ↦ u y m) x ⨯₃ realToComplexVec (stdBasisR m) := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_three, cross_apply, grad3DC_apply, stdBasisR_apply]

/-- The curl of a $C^2$ gradient vanishes: $\nabla \times (\nabla \varphi) = 0$. -/
theorem curl3DC_grad3DC {φ : Vec3R → ℂ} {x : Vec3R} (hφ : ContDiffAt ℝ 2 φ x) :
    curl3DC (grad3DC φ) x = 0 := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl3DC_apply_zero,
    curl3DC_apply_one, curl3DC_apply_two, grad3DC_apply, Pi.zero_apply, sub_eq_zero]
  · exact partialDerivC_comm hφ 1 2
  · exact partialDerivC_comm hφ 2 0
  · exact partialDerivC_comm hφ 0 1

/-- Classical three-dimensional divergence $\nabla \cdot u = \sum_{i=0}^2 \partial_i u_i$. -/
noncomputable def div3DC (u : Vec3R → Vec3C) (x : Vec3R) : ℂ :=
  ∑ i : Fin 3, partialDerivC i (fun y ↦ u y i) x
lemma div3DC_def (u : Vec3R → Vec3C) (x : Vec3R) :
    div3DC u x = ∑ i : Fin 3, partialDerivC i (fun y ↦ u y i) x := rfl
@[grind =] lemma div3DC_apply (u : Vec3R → Vec3C) (x : Vec3R) :
    div3DC u x = ∑ i : Fin 3, partialDerivC i (fun y ↦ u y i) x := rfl
@[simp] lemma div3DC_zero (x : Vec3R) : div3DC 0 x = 0 := by simp [div3DC]
@[simp] lemma div3DC_const (c : Vec3C) (x : Vec3R) : div3DC (fun _ ↦ c) x = 0 := by simp [div3DC]
lemma div3DC_add {u v : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    div3DC (fun y ↦ u y + v y) x = div3DC u x + div3DC v x := by
  simp only [div3DC, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDerivC_add (differentiableAt_vec3C_apply hu i) (differentiableAt_vec3C_apply hv i) i
lemma div3DC_smul (c : ℂ) {u : Vec3R → Vec3C} {x : Vec3R} (hu : DifferentiableAt ℝ u x) :
    div3DC (fun y ↦ c • u y) x = c * div3DC u x := by
  simp only [div3DC, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDerivC_smul_complex c (differentiableAt_vec3C_apply hu i) i

/-- The divergence of the curl of a $C^2$ vector field vanishes: $\nabla \cdot (\nabla \times u)
= 0$. -/
theorem div3DC_curl3DC {u : Vec3R → Vec3C} {x : Vec3R} (hu : ContDiffAt ℝ 2 u x) :
    div3DC (curl3DC u) x = 0 := by
  have hcomp : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y j) x := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.contDiffAt.comp x hu
  have hd : ∀ i j : Fin 3, DifferentiableAt ℝ (partialDerivC i (fun y ↦ u y j)) x := fun i j ↦
    (ContinuousLinearMap.apply ℝ ℂ (stdBasisR i)).differentiableAt.comp x
      (((hcomp j).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  rw [div3DC, Fin.sum_univ_three]
  simp only [curl3DC_apply_zero, curl3DC_apply_one, curl3DC_apply_two,
    partialDerivC_sub (hd _ _) (hd _ _)]
  rw [partialDerivC_comm (hcomp 2) 0 1, partialDerivC_comm (hcomp 1) 0 2,
    partialDerivC_comm (hcomp 0) 1 2]
  ring

/-- Double curl operator $\nabla \times (\nabla \times u)$ on $\mathbb{C}^3$-valued fields. -/
noncomputable def curlCurl3DC (u : Vec3R → Vec3C) (x : Vec3R) : Vec3C := curl3DC (curl3DC u) x
lemma curlCurl3DC_def (u : Vec3R → Vec3C) (x : Vec3R) :
    curlCurl3DC u x = curl3DC (curl3DC u) x := rfl
@[grind =] lemma curlCurl3DC_apply (u : Vec3R → Vec3C) (x : Vec3R) :
    curlCurl3DC u x = curl3DC (curl3DC u) x := rfl
@[simp] lemma curlCurl3DC_zero (x : Vec3R) : curlCurl3DC 0 x = 0 := by
  simp [curlCurl3DC, funext curl3DC_zero]
@[simp] lemma curlCurl3DC_const (c : Vec3C) (x : Vec3R) : curlCurl3DC (fun _ ↦ c) x = 0 := by
  simp [curlCurl3DC, funext (curl3DC_const c)]

end DifferentialCalculus

/-! ### Electromagnetic Plane Waves -/

section PlaneWaves

/-- Scalar plane-wave phase $e^{i \omega (d \cdot x)}$. -/
noncomputable def planeWavePhase (ω : ℝ) (d x : Vec3R) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) * ((d ⬝ᵥ x : ℝ) : ℂ))
lemma planeWavePhase_def (ω : ℝ) (d x : Vec3R) :
    planeWavePhase ω d x = Complex.exp (Complex.I * (ω : ℂ) * ((d ⬝ᵥ x : ℝ) : ℂ)) := rfl
@[grind =] lemma planeWavePhase_apply (ω : ℝ) (d x : Vec3R) :
    planeWavePhase ω d x = Complex.exp (Complex.I * (ω : ℂ) * ((d ⬝ᵥ x : ℝ) : ℂ)) := rfl
@[simp] lemma planeWavePhase_zero (ω : ℝ) (d : Vec3R) : planeWavePhase ω d 0 = 1 := by
  simp [planeWavePhase]
private lemma hasFDerivAt_planeWaveExponent (ω : ℝ) (d x : Vec3R) :
    HasFDerivAt (fun y : Vec3R ↦ Complex.I * (ω : ℂ) * ((d ⬝ᵥ y : ℝ) : ℂ))
      (∑ j : Fin 3, (Complex.I * (ω : ℂ) * (d j : ℂ)) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)))
      x := by
  have hfun : (fun y : Vec3R ↦ Complex.I * (ω : ℂ) * ((d ⬝ᵥ y : ℝ) : ℂ)) =
      fun y ↦ ∑ j : Fin 3, (Complex.I * (ω : ℂ) * (d j : ℂ)) * (y j : ℂ) := by
    ext y; simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun]
  simpa using HasFDerivAt.fun_sum fun (j : Fin 3) (_ : j ∈ Finset.univ) ↦
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt).const_smul
      (Complex.I * (ω : ℂ) * (d j : ℂ))

/-- Differentiability of `planeWavePhase ω d` at every point $x \in \mathbb{R}^3$. -/
theorem differentiableAt_planeWavePhase (ω : ℝ) (d x : Vec3R) :
    DifferentiableAt ℝ (planeWavePhase ω d) x :=
  ((Complex.hasDerivAt_exp _).comp_hasFDerivAt x
    (hasFDerivAt_planeWaveExponent ω d x)).differentiableAt

/-- Gradient of a plane-wave phase: $\nabla (e^{i \omega d \cdot x}) = i \omega e^{i \omega d \cdot
x} d$. -/
theorem grad3DC_planeWavePhase (ω : ℝ) (d x : Vec3R) :
    grad3DC (planeWavePhase ω d) x =
      (Complex.I * (ω : ℂ) * planeWavePhase ω d x) • realToComplexVec d := by
  have hfd : HasFDerivAt (planeWavePhase ω d) _ x :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt x (hasFDerivAt_planeWaveExponent ω d x)
  ext i; rw [grad3DC_apply, partialDerivC, hfd.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, stdBasisR_apply, smul_eq_mul,
    Pi.smul_apply, realToComplexVec_apply]
  have hsum : (∑ j : Fin 3,
      Complex.I * (ω : ℂ) * (d j : ℂ) * (((if j = i then (1 : ℝ) else 0) : ℝ) : ℂ)) =
      Complex.I * (ω : ℂ) * (d i : ℂ) := by fin_cases i <;> simp [Fin.sum_univ_three]
  rw [hsum, planeWavePhase]; ring

/-- Complex electric plane wave $E(x) = e^{i \omega d \cdot x} P$. -/
noncomputable def planeWaveField (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) : Vec3C :=
  planeWavePhase ω d x • P
lemma planeWaveField_def (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    planeWaveField ω d P x = planeWavePhase ω d x • P := rfl
@[grind =] lemma planeWaveField_apply (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    planeWaveField ω d P x = planeWavePhase ω d x • P := rfl

/-- Associated magnetic plane wave $H(x) = e^{i \omega d \cdot x} (d \times P)$. -/
noncomputable def planeWaveMagneticField (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) : Vec3C :=
  planeWavePhase ω d x • (realToComplexVec d ⨯₃ P)
lemma planeWaveMagneticField_def (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    planeWaveMagneticField ω d P x = planeWavePhase ω d x • (realToComplexVec d ⨯₃ P) := rfl
@[grind =] lemma planeWaveMagneticField_apply (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    planeWaveMagneticField ω d P x = planeWavePhase ω d x • (realToComplexVec d ⨯₃ P) := rfl

/-- Differentiability of `planeWaveField ω d P` at every point $x \in \mathbb{R}^3$. -/
theorem differentiableAt_planeWaveField (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    DifferentiableAt ℝ (planeWaveField ω d P) x :=
  (differentiableAt_planeWavePhase ω d x).smul (differentiableAt_const P)

/-- Differentiability of `planeWaveMagneticField ω d P` at every point $x \in \mathbb{R}^3$. -/
theorem differentiableAt_planeWaveMagneticField (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    DifferentiableAt ℝ (planeWaveMagneticField ω d P) x :=
  (differentiableAt_planeWavePhase ω d x).smul (differentiableAt_const (realToComplexVec d ⨯₃ P))

/-- Curl of the electric plane wave: $\nabla \times E = i \omega H$. -/
theorem curl3DC_planeWaveField (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    curl3DC (planeWaveField ω d P) x =
      (Complex.I * (ω : ℂ)) • planeWaveMagneticField ω d P x := by
  have h := curl3DC_smul_field (differentiableAt_planeWavePhase ω d x)
    (differentiableAt_const (c := P))
  rw [curl3DC_const, smul_zero, add_zero, grad3DC_planeWavePhase] at h
  have heq : planeWaveField ω d P = fun y ↦ planeWavePhase ω d y • P := rfl
  rw [heq, h, LinearMap.map_smul, LinearMap.smul_apply, planeWaveMagneticField, smul_smul]

/-- Curl of the magnetic plane wave for $\|d\|_2 = 1$ and $d \cdot P = 0$:
$\nabla \times H = -i \omega E$. -/
theorem curl3DC_planeWaveMagneticField {ω : ℝ} {d : Vec3R} {P : Vec3C}
    (hd : normSqR d = 1) (hP : realToComplexVec d ⬝ᵥ P = 0) (x : Vec3R) :
    curl3DC (planeWaveMagneticField ω d P) x =
      (-Complex.I * (ω : ℂ)) • planeWaveField ω d P x := by
  have hdC : realToComplexVec d ⬝ᵥ realToComplexVec d = 1 := by
    rw [realToComplexVec_dotProduct, ← normSqR_def, hd, Complex.ofReal_one]
  have h := curl3DC_smul_field (differentiableAt_planeWavePhase ω d x)
    (differentiableAt_const (c := realToComplexVec d ⨯₃ P))
  rw [curl3DC_const, smul_zero, add_zero, grad3DC_planeWavePhase] at h
  have heq : planeWaveMagneticField ω d P =
      fun y ↦ planeWavePhase ω d y • (realToComplexVec d ⨯₃ P) := rfl
  rw [heq, h, LinearMap.map_smul, LinearMap.smul_apply,
    crossProduct_self_crossProduct_of_unit_of_ortho hdC hP, smul_neg, planeWaveField, smul_smul]
  ext i; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

end PlaneWaves

/-! ### Regular Electromagnetic Media, $H(\mathrm{curl})$, and Time-Harmonic Maxwell Equations -/

section MaxwellEquations

/-- Uniform ellipticity and boundedness of real electromagnetic material tensors
$(\varepsilon, \mu, \sigma)$ on $\Omega \subseteq \mathbb{R}^3$ with constants $c_m, c_M > 0$. -/
def IsRegularEMMedium (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (c_m c_M : ℝ) : Prop :=
  0 < c_m ∧ 0 < c_M ∧
    ∀ x ∈ Ω, ∀ ξ : Vec3R,
      c_m * normSqR ξ ≤ quadFormR (ε x) ξ ∧ quadFormR (ε x) ξ ≤ c_M * normSqR ξ ∧
      c_m * normSqR ξ ≤ quadFormR (μ x) ξ ∧ quadFormR (μ x) ξ ≤ c_M * normSqR ξ ∧
      0 ≤ quadFormR (σ x) ξ ∧ quadFormR (σ x) ξ ≤ c_M * normSqR ξ
lemma isRegularEMMedium_def (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (c_m c_M : ℝ) :
    IsRegularEMMedium Ω ε μ σ c_m c_M ↔
      0 < c_m ∧ 0 < c_M ∧
        ∀ x ∈ Ω, ∀ ξ : Vec3R,
          c_m * normSqR ξ ≤ quadFormR (ε x) ξ ∧ quadFormR (ε x) ξ ≤ c_M * normSqR ξ ∧
          c_m * normSqR ξ ≤ quadFormR (μ x) ξ ∧ quadFormR (μ x) ξ ≤ c_M * normSqR ξ ∧
          0 ≤ quadFormR (σ x) ξ ∧ quadFormR (σ x) ξ ≤ c_M * normSqR ξ := Iff.rfl
@[simp, grind =] lemma isRegularEMMedium_iff {Ω : Set Vec3R} {ε μ σ : Vec3R → Mat3R}
    {c_m c_M : ℝ} :
    IsRegularEMMedium Ω ε μ σ c_m c_M ↔
      0 < c_m ∧ 0 < c_M ∧
        ∀ x ∈ Ω, ∀ ξ : Vec3R,
          c_m * normSqR ξ ≤ quadFormR (ε x) ξ ∧ quadFormR (ε x) ξ ≤ c_M * normSqR ξ ∧
          c_m * normSqR ξ ≤ quadFormR (μ x) ξ ∧ quadFormR (μ x) ξ ≤ c_M * normSqR ξ ∧
          0 ≤ quadFormR (σ x) ξ ∧ quadFormR (σ x) ξ ≤ c_M * normSqR ξ := Iff.rfl

/-- Free space $(\varepsilon, \mu, \sigma) = (I, I, 0)$ is a regular electromagnetic medium on any
domain $\Omega \subseteq \mathbb{R}^3$ with constants $c_m = c_M = 1$. -/
theorem isRegularEMMedium_freeSpace (Ω : Set Vec3R) :
    IsRegularEMMedium Ω (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 1 :=
  ⟨one_pos, one_pos, fun _ _ ξ ↦ by simp [normSqR_nonneg ξ]⟩

/-- Non-vacuity witness for `IsRegularEMMedium`. -/
theorem exists_isRegularEMMedium :
    ∃ (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (c_m c_M : ℝ),
      Ω.Nonempty ∧ IsRegularEMMedium Ω ε μ σ c_m c_M :=
  ⟨Set.univ, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, 1, 1, Set.univ_nonempty,
    isRegularEMMedium_freeSpace Set.univ⟩

/-- Non-tautology witness for `IsRegularEMMedium`. -/
theorem exists_not_isRegularEMMedium :
    ∃ (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (c_m c_M : ℝ),
      Ω.Nonempty ∧ ¬ IsRegularEMMedium Ω ε μ σ c_m c_M := by
  refine ⟨Set.univ, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, 1, 1, Set.univ_nonempty, ?_⟩
  rintro ⟨_, _, hbd⟩
  have h := (hbd 0 (Set.mem_univ 0) (stdBasisR 0)).1
  have hnorm : normSqR (stdBasisR 0) = 1 := by simp [normSqR_eq_sum_sq]
  rw [hnorm, mul_one, quadFormR_zero] at h
  linarith

/-- Complex relative permittivity $\varepsilon_r(x) = \varepsilon(x) + \frac{i}{\omega}
\sigma(x)$. -/
noncomputable def relPermittivity (ε σ : Vec3R → Mat3R) (ω : ℝ) (x : Vec3R) : Mat3C :=
  realToComplexMat (ε x) + (Complex.I / (ω : ℂ)) • realToComplexMat (σ x)
lemma relPermittivity_def (ε σ : Vec3R → Mat3R) (ω : ℝ) (x : Vec3R) :
    relPermittivity ε σ ω x =
      realToComplexMat (ε x) + (Complex.I / (ω : ℂ)) • realToComplexMat (σ x) := rfl
@[grind =] lemma relPermittivity_apply (ε σ : Vec3R → Mat3R) (ω : ℝ) (x : Vec3R) :
    relPermittivity ε σ ω x =
      realToComplexMat (ε x) + (Complex.I / (ω : ℂ)) • realToComplexMat (σ x) := rfl
@[simp] lemma relPermittivity_zero_conductivity (ε : Vec3R → Mat3R) (ω : ℝ) (x : Vec3R) :
    relPermittivity ε (fun _ ↦ 0) ω x = realToComplexMat (ε x) := by simp [relPermittivity]

/-- Cancellation of frequency denominator for $\omega \ne 0$:
$-i\omega \varepsilon_r(x) = -i\omega \varepsilon(x) + \sigma(x)$. -/
theorem neg_I_mul_omega_smul_relPermittivity (ε σ : Vec3R → Mat3R) {ω : ℝ} (hω : ω ≠ 0)
    (x : Vec3R) :
    (-Complex.I * (ω : ℂ)) • relPermittivity ε σ ω x =
      (-Complex.I * (ω : ℂ)) • realToComplexMat (ε x) + realToComplexMat (σ x) := by
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [relPermittivity, smul_add, smul_smul]
  have hcoeff : (-Complex.I * (ω : ℂ)) * (Complex.I / (ω : ℂ)) = 1 := by
    field_simp [hωC]; simp [Complex.I_sq]
  rw [hcoeff, one_smul]

/-- Weak (distributional) curl on $\Omega \subseteq \mathbb{R}^3$: for every smooth compactly
supported test field $\varphi \in C_c^\infty(\Omega; \mathbb{C}^3)$,
$\int_\Omega u(x) \cdot (\nabla \times \varphi)(x)\,dx = \int_\Omega v(x) \cdot \varphi(x)\,dx$. -/
def HasWeakCurl (Ω : Set Vec3R) (u v : Vec3R → Vec3C) : Prop :=
  ∀ φ : Vec3R → Vec3C, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, u x ⬝ᵥ curl3DC φ x = ∫ x in Ω, v x ⬝ᵥ φ x
@[simp, grind =] lemma hasWeakCurl_iff {Ω : Set Vec3R} {u v : Vec3R → Vec3C} :
    HasWeakCurl Ω u v ↔
      ∀ φ : Vec3R → Vec3C, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, u x ⬝ᵥ curl3DC φ x = ∫ x in Ω, v x ⬝ᵥ φ x := Iff.rfl

/-- Almost-everywhere congruence invariance of `HasWeakCurl`. -/
theorem hasWeakCurl_congr_ae {Ω : Set Vec3R} {u₁ u₂ v₁ v₂ : Vec3R → Vec3C}
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hv : v₁ =ᵐ[volume.restrict Ω] v₂) :
    HasWeakCurl Ω u₁ v₁ ↔ HasWeakCurl Ω u₂ v₂ := by
  refine forall_congr' fun φ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  have h1 : (fun x ↦ u₁ x ⬝ᵥ curl3DC φ x) =ᵐ[volume.restrict Ω] fun x ↦ u₂ x ⬝ᵥ curl3DC φ x :=
    hu.mono fun x hx ↦ by dsimp only; rw [hx]
  have h2 : (fun x ↦ v₁ x ⬝ᵥ φ x) =ᵐ[volume.restrict Ω] fun x ↦ v₂ x ⬝ᵥ φ x :=
    hv.mono fun x hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae h1, integral_congr_ae h2]

/-- The zero field has weak curl zero on every set $\Omega$. -/
theorem hasWeakCurl_zero (Ω : Set Vec3R) : HasWeakCurl Ω 0 0 := fun _ _ _ _ ↦ by simp
private lemma hasCompactSupport_of_vanish {β γ : Type*} [Zero β] [Zero γ] {f : Vec3R → γ}
    {g : Vec3R → β} (hf : HasCompactSupport f) (h : ∀ x ∉ tsupport f, g x = 0) :
    HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact hf fun x hx ↦ by by_contra hnot; exact hx (h x hnot)
private lemma setIntegral_eq_integral_of_tsupport_subset {Ω K : Set Vec3R} {f : Vec3R → ℂ}
    (hK : IsClosed K) (hKΩ : K ⊆ Ω) (hf : ∀ x ∉ K, f x = 0) : ∫ x in Ω, f x = ∫ x : Vec3R, f x := by
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hf (μ := volume.restrict Ω)).symm,
    Measure.restrict_restrict hK.measurableSet, Set.inter_eq_left.mpr hKΩ,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf]
private lemma partialDerivC_eq_zero_of_notMem_tsupport {f : Vec3R → ℂ} {x : Vec3R}
    (hx : x ∉ tsupport f) (i : Fin 3) : partialDerivC i f x = 0 := by
  have h0 : f =ᶠ[nhds x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [partialDerivC_congr_nhds h0 i, partialDerivC_zero]
private lemma curl3DC_eq_zero_of_notMem_tsupport {φ : Vec3R → Vec3C} {x : Vec3R}
    (hx : x ∉ tsupport φ) : curl3DC φ x = 0 := by
  have h0 : φ =ᶠ[nhds x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [curl3DC_congr_nhds h0, curl3DC_zero]
private lemma integrable_mul_of_tsupport {f g : Vec3R → ℂ} (hg : Continuous g)
    (hsupp : HasCompactSupport g) (hf : ∀ x ∈ tsupport g, ContinuousAt f x) :
    Integrable (fun x ↦ f x * g x) := by
  have hcont : Continuous (fun x ↦ f x * g x) := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x ∈ tsupport g
    · exact (hf x hx).mul hg.continuousAt
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  exact hcont.integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish hsupp fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
private lemma integral_partialDerivC_eq_zero {f : Vec3R → ℂ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (i : Fin 3) : ∫ x : Vec3R, partialDerivC i f x = 0 := by
  have hcont_df : Continuous (partialDerivC i f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint_df : Integrable (partialDerivC i f) := hcont_df.integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish hsupp fun x hx ↦ partialDerivC_eq_zero_of_notMem_tsupport hx i)
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : Vec3R)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm
  have hcomp : ∫ x : Vec3R, partialDerivC i f x =
      ∫ p : ℝ × (Fin 2 → ℝ), partialDerivC i f (e p) := by
    simpa [e, Function.comp_def] using (hmp.integral_comp' (g := partialDerivC i f)).symm
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ partialDerivC i f (e p)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_df
  rw [hcomp, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  let γ : ℝ → Vec3R := fun t ↦ i.insertNth (α := fun _ : Fin 3 ↦ ℝ) t y
  have hγ : ∀ t : ℝ, γ t = γ 0 + t • stdBasisR i := fun t ↦ by
    ext j; by_cases hj : j = i
    · subst hj; simp [γ]
    · rcases Fin.exists_succAbove_eq hj with ⟨k, rfl⟩; simp [γ, Fin.succAbove_ne]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (γ s)) (partialDerivC i f (γ t)) t := fun t ↦
    (hf.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (by
      simpa [one_smul, ← hγ] using ((hasDerivAt_id t).smul_const (stdBasisR i)).const_add (γ 0))
  let M := max R 0
  have hvan : ∀ t ∉ Set.Icc (-M) M, f (γ t) = 0 ∧ partialDerivC i f (γ t) = 0 := fun t ht ↦ by
    have hnot : γ t ∉ tsupport f := fun hmem ↦ by
      have h1 : ‖γ t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have h2 : |t| ≤ ‖γ t‖ := by simpa [Real.norm_eq_abs, γ] using norm_le_pi_norm (γ t) i
      exact ht ⟨by linarith [(abs_le.mp (h2.trans h1)).1, le_max_left R 0],
        by linarith [(abs_le.mp (h2.trans h1)).2, le_max_left R 0]⟩
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, partialDerivC_eq_zero_of_notMem_tsupport hnot i⟩
  have hbot : Filter.Tendsto (fun t : ℝ ↦ f (γ t)) Filter.atBot (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [Filter.eventually_lt_atBot (-M)] with t ht
      exact (hvan t fun h ↦ not_le_of_gt ht h.1).1.symm
  have htop : Filter.Tendsto (fun t : ℝ ↦ f (γ t)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [Filter.eventually_gt_atTop M] with t ht
      exact (hvan t fun h ↦ not_le_of_gt ht h.2).1.symm
  have hcont_γ : Continuous γ := by
    rw [show γ = fun t ↦ γ 0 + t • stdBasisR i from funext hγ]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hint_slice : Integrable (fun t : ℝ ↦ partialDerivC i f (γ t)) :=
    (hcont_df.comp hcont_γ).integrable_of_hasCompactSupport <|
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht ↦ by
        by_contra hnot; exact ht (hvan t hnot).2
  simpa [e, γ] using MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint_slice hbot htop
private lemma integral_mul_partialDerivC_eq_neg {Ω : Set Vec3R} {u φ : Vec3R → ℂ}
    (hu : ∀ x ∈ tsupport φ, ContDiffAt ℝ 1 u x) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) (i : Fin 3) :
    IntegrableOn (fun x ↦ u x * partialDerivC i φ x) Ω ∧
      IntegrableOn (fun x ↦ partialDerivC i u x * φ x) Ω ∧
      ∫ x in Ω, u x * partialDerivC i φ x = - ∫ x in Ω, partialDerivC i u x * φ x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have h0_nhds : ∀ {x : Vec3R}, x ∉ tsupport φ → (fun y ↦ u y * φ y) =ᶠ[nhds x] 0 := fun hx ↦ by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  have hprod_cd : ContDiff ℝ 1 (fun x ↦ u x * φ x) := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · exact (hu x hx).mul hφ1.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (h0_nhds hx)
  have hzero := integral_partialDerivC_eq_zero hprod_cd
    (hasCompactSupport_of_vanish hsupp fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]) i
  have hrule : ∀ x : Vec3R, partialDerivC i (fun y ↦ u y * φ y) x =
      partialDerivC i u x * φ x + u x * partialDerivC i φ x := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · exact partialDerivC_smul_field ((hu x hx).differentiableAt one_ne_zero)
        (hφ1.differentiable one_ne_zero x) i
    · rw [partialDerivC_congr_nhds (h0_nhds hx) i, partialDerivC_zero,
        image_eq_zero_of_notMem_tsupport hx, partialDerivC_eq_zero_of_notMem_tsupport hx i]; ring
  have hpd_sub : tsupport (partialDerivC i φ) ⊆ tsupport φ := closure_minimal
    (fun x hx ↦ by by_contra hnot; exact hx (partialDerivC_eq_zero_of_notMem_tsupport hnot i))
    (isClosed_tsupport φ)
  have hint1 : Integrable (fun x ↦ partialDerivC i u x * φ x) :=
    integrable_mul_of_tsupport hφ1.continuous hsupp fun x hx ↦
      ((hu x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hint2 : Integrable (fun x ↦ u x * partialDerivC i φ x) :=
    integrable_mul_of_tsupport ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hasCompactSupport_of_vanish hsupp fun x hx ↦ partialDerivC_eq_zero_of_notMem_tsupport hx i)
      fun x hx ↦ (hu x (hpd_sub hx)).continuousAt
  refine ⟨hint2.integrableOn, hint1.integrableOn, ?_⟩
  simp_rw [hrule] at hzero; rw [integral_add hint1 hint2] at hzero
  rw [setIntegral_eq_integral_of_tsupport_subset (isClosed_tsupport φ) hsub fun x hx ↦ by
      simp [partialDerivC_eq_zero_of_notMem_tsupport hx i],
    setIntegral_eq_integral_of_tsupport_subset (isClosed_tsupport φ) hsub fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]]
  exact eq_neg_of_add_eq_zero_right hzero
private lemma hasWeakCurl_of_contDiffAt_tsupport {Ω : Set Vec3R} {u : Vec3R → Vec3C}
    (hu : ∀ φ : Vec3R → Vec3C, HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ x ∈ tsupport φ, ContDiffAt ℝ 1 u x) : HasWeakCurl Ω u (curl3DC u) := by
  intro φ hφ hsupp hsub
  let proj : Fin 3 → Vec3C →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ)
  have htsub : ∀ k : Fin 3, tsupport (fun y ↦ φ y k) ⊆ tsupport φ := fun k ↦
    closure_minimal (fun x hx ↦ subset_tsupport φ fun h0 ↦ hx (by simp [h0])) (isClosed_tsupport φ)
  have hstep : ∀ i j k : Fin 3,
      IntegrableOn (fun x ↦ u x j * partialDerivC i (fun y ↦ φ y k) x) Ω ∧
        IntegrableOn (fun x ↦ partialDerivC i (fun y ↦ u y j) x * φ x k) Ω ∧
        ∫ x in Ω, u x j * partialDerivC i (fun y ↦ φ y k) x =
          - ∫ x in Ω, partialDerivC i (fun y ↦ u y j) x * φ x k := fun i j k ↦
    integral_mul_partialDerivC_eq_neg
      (fun x hx ↦ (proj j).contDiff.contDiffAt.comp x (hu φ hsupp hsub x (htsub k hx)))
      ((proj k).contDiff.comp hφ)
      (hasCompactSupport_of_vanish hsupp fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
      ((htsub k).trans hsub) i
  have hadd6 : ∀ {a b c d e f : Vec3R → ℂ},
      IntegrableOn a Ω → IntegrableOn b Ω → IntegrableOn c Ω →
      IntegrableOn d Ω → IntegrableOn e Ω → IntegrableOn f Ω →
      ∫ x in Ω, ((a x - b x) + (c x - d x) + (e x - f x)) =
        ((∫ x in Ω, a x) - (∫ x in Ω, b x)) + ((∫ x in Ω, c x) - (∫ x in Ω, d x)) +
          ((∫ x in Ω, e x) - (∫ x in Ω, f x)) := fun {a b c d e f} ha hb hc hd he hf ↦ by
    have h1 : IntegrableOn (fun x ↦ a x - b x) Ω := ha.sub hb
    have h2 : IntegrableOn (fun x ↦ c x - d x) Ω := hc.sub hd
    have h12 : IntegrableOn (fun x ↦ (a x - b x) + (c x - d x)) Ω := h1.add h2
    have h3 : IntegrableOn (fun x ↦ e x - f x) Ω := he.sub hf
    rw [integral_add h12 h3, integral_add h1 h2, integral_sub ha hb, integral_sub hc hd,
      integral_sub he hf]
  have hL : ∫ x in Ω, u x ⬝ᵥ curl3DC φ x = ∫ x in Ω,
      ((u x 0 * partialDerivC 1 (fun y ↦ φ y 2) x - u x 0 * partialDerivC 2 (fun y ↦ φ y 1) x) +
      (u x 1 * partialDerivC 2 (fun y ↦ φ y 0) x - u x 1 * partialDerivC 0 (fun y ↦ φ y 2) x) +
      (u x 2 * partialDerivC 0 (fun y ↦ φ y 1) x - u x 2 * partialDerivC 1 (fun y ↦ φ y 0) x)) := by
    congr 1; ext x; simp only [dotProduct, Fin.sum_univ_three, curl3DC_apply_zero,
      curl3DC_apply_one, curl3DC_apply_two]; ring
  have hR : ∫ x in Ω, curl3DC u x ⬝ᵥ φ x = ∫ x in Ω,
      ((partialDerivC 1 (fun y ↦ u y 2) x * φ x 0 - partialDerivC 2 (fun y ↦ u y 1) x * φ x 0) +
      (partialDerivC 2 (fun y ↦ u y 0) x * φ x 1 - partialDerivC 0 (fun y ↦ u y 2) x * φ x 1) +
      (partialDerivC 0 (fun y ↦ u y 1) x * φ x 2 - partialDerivC 1 (fun y ↦ u y 0) x * φ x 2)) := by
    congr 1; ext x; simp only [dotProduct, Fin.sum_univ_three, curl3DC_apply_zero,
      curl3DC_apply_one, curl3DC_apply_two]; ring
  rw [hL, hR,
    hadd6 (hstep 1 0 2).1 (hstep 2 0 1).1 (hstep 2 1 0).1 (hstep 0 1 2).1 (hstep 0 2 1).1
      (hstep 1 2 0).1,
    hadd6 (hstep 1 2 0).2.1 (hstep 2 1 0).2.1 (hstep 2 0 1).2.1 (hstep 0 2 1).2.1 (hstep 0 1 2).2.1
      (hstep 1 0 2).2.1,
    (hstep 1 0 2).2.2, (hstep 2 0 1).2.2, (hstep 2 1 0).2.2, (hstep 0 1 2).2.2,
    (hstep 0 2 1).2.2, (hstep 1 2 0).2.2]; ring

/-- Every globally $C^1$ field has its classical curl as its weak curl on any $\Omega$. -/
theorem hasWeakCurl_of_contDiff (Ω : Set Vec3R) {u : Vec3R → Vec3C} (hu : ContDiff ℝ 1 u) :
    HasWeakCurl Ω u (curl3DC u) := hasWeakCurl_of_contDiffAt_tsupport fun _ _ _ _ _ ↦ hu.contDiffAt

/-- On an open set $\Omega$, every $C^1(\Omega)$ field has its classical curl as its weak curl. -/
theorem hasWeakCurl_of_contDiffOn {Ω : Set Vec3R} (hΩ : IsOpen Ω) {u : Vec3R → Vec3C}
    (hu : ContDiffOn ℝ 1 u Ω) : HasWeakCurl Ω u (curl3DC u) :=
  hasWeakCurl_of_contDiffAt_tsupport fun _ _ hsub _ hx ↦ hu.contDiffAt (hΩ.mem_nhds (hsub hx))

/-- Every constant vector field has weak curl zero on every set $\Omega \subseteq \mathbb{R}^3$. -/
theorem hasWeakCurl_const (Ω : Set Vec3R) (c : Vec3C) : HasWeakCurl Ω (fun _ ↦ c) 0 := by
  have h := hasWeakCurl_of_contDiff Ω (contDiff_const (c := c))
  rwa [show curl3DC (fun _ ↦ c) = 0 from funext (curl3DC_const c)] at h

/-- Complex scalar homogeneity of `HasWeakCurl`. -/
theorem hasWeakCurl_smul {Ω : Set Vec3R} (c : ℂ) {u v : Vec3R → Vec3C}
    (h : HasWeakCurl Ω u v) : HasWeakCurl Ω (fun x ↦ c • u x) (fun x ↦ c • v x) :=
  fun φ hφ hs hsub ↦ by simp_rw [smul_dotProduct, smul_eq_mul, integral_const_mul, h φ hφ hs hsub]
private lemma integrableOn_dotProduct_of_memLp_of_continuous_hasCompactSupport
    {Ω : Set Vec3R} {u ψ : Vec3R → Vec3C} (hu : MemLp u 2 (volume.restrict Ω))
    (hcont : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    IntegrableOn (fun x ↦ u x ⬝ᵥ ψ x) Ω := by
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hsupp
  have hfin : IsFiniteMeasure ((volume.restrict Ω).restrict (tsupport ψ)) := ⟨by
    simpa using (Measure.restrict_apply_le Ω (tsupport ψ)).trans_lt hsupp.measure_lt_top⟩
  have hbound : ∀ x : Vec3R, ‖u x ⬝ᵥ ψ x‖ ≤ 3 * M * ‖u x‖ := fun x ↦ by
    calc ‖u x ⬝ᵥ ψ x‖ ≤ ∑ i : Fin 3, ‖u x i‖ * ‖ψ x i‖ := by
          simpa [dotProduct, norm_mul] using norm_sum_le Finset.univ fun i ↦ u x i * ψ x i
      _ ≤ ∑ _i : Fin 3, ‖u x‖ * M := Finset.sum_le_sum fun i _ ↦
          mul_le_mul (norm_le_pi_norm (u x) i) ((norm_le_pi_norm (ψ x) i).trans (hM x))
            (norm_nonneg _) (norm_nonneg _)
      _ = 3 * M * ‖u x‖ := by simp; ring
  have haesm : AEStronglyMeasurable (fun x ↦ u x ⬝ᵥ ψ x) (volume.restrict Ω) := by
    simpa [dotProduct] using Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((continuous_apply i).comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
        ((continuous_apply i).comp hcont).aestronglyMeasurable
  rw [IntegrableOn, ← integrableOn_iff_integrable_of_support_subset (s := tsupport ψ)]
  · exact (((hu.restrict (tsupport ψ)).integrable one_le_two).norm.const_mul (3 * M)).mono'
      haesm.restrict (Filter.Eventually.of_forall hbound)
  · intro x hx; by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])

/-- Membership in $H(\mathrm{curl}; \Omega) = \{u \in L^2(\Omega)^3 : \nabla \times u \in
L^2(\Omega)^3\}$, where $\nabla \times u$ is the weak (distributional) curl on $\Omega$. -/
def MemHCurl (Ω : Set Vec3R) (u : Vec3R → Vec3C) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
    ∃ v : Vec3R → Vec3C, MemLp v 2 (volume.restrict Ω) ∧ HasWeakCurl Ω u v
lemma memHCurl_def (Ω : Set Vec3R) (u : Vec3R → Vec3C) :
    MemHCurl Ω u ↔ MemLp u 2 (volume.restrict Ω) ∧
      ∃ v : Vec3R → Vec3C, MemLp v 2 (volume.restrict Ω) ∧ HasWeakCurl Ω u v := Iff.rfl
@[simp, grind =] lemma memHCurl_iff {Ω : Set Vec3R} {u : Vec3R → Vec3C} :
    MemHCurl Ω u ↔ MemLp u 2 (volume.restrict Ω) ∧
      ∃ v : Vec3R → Vec3C, MemLp v 2 (volume.restrict Ω) ∧ HasWeakCurl Ω u v := Iff.rfl

/-- Almost-everywhere congruence invariance of `MemHCurl`. -/
theorem memHCurl_congr_ae {Ω : Set Vec3R} {u₁ u₂ : Vec3R → Vec3C}
    (h : u₁ =ᵐ[volume.restrict Ω] u₂) : MemHCurl Ω u₁ ↔ MemHCurl Ω u₂ :=
  and_congr (memLp_congr_ae h)
    (exists_congr fun _ ↦ and_congr Iff.rfl (hasWeakCurl_congr_ae h Filter.EventuallyEq.rfl))

/-- The zero field belongs to $H(\mathrm{curl}; \Omega)$ on every set $\Omega$. -/
theorem memHCurl_zero (Ω : Set Vec3R) : MemHCurl Ω 0 :=
  ⟨MemLp.zero, 0, MemLp.zero, hasWeakCurl_zero Ω⟩

/-- Every constant field belongs to $H(\mathrm{curl}; \Omega)$ on any finite-measure domain. -/
theorem memHCurl_const {Ω : Set Vec3R} [IsFiniteMeasure (volume.restrict Ω)] (c : Vec3C) :
    MemHCurl Ω (fun _ ↦ c) := ⟨memLp_const c, 0, MemLp.zero, hasWeakCurl_const Ω c⟩

/-- Closure of $H(\mathrm{curl}; \Omega)$ under addition. -/
theorem memHCurl_add {Ω : Set Vec3R} {u₁ u₂ : Vec3R → Vec3C}
    (h₁ : MemHCurl Ω u₁) (h₂ : MemHCurl Ω u₂) : MemHCurl Ω (fun x ↦ u₁ x + u₂ x) := by
  rcases h₁ with ⟨hu₁, v₁, hv₁, hwc₁⟩; rcases h₂ with ⟨hu₂, v₂, hv₂, hwc₂⟩
  refine ⟨hu₁.add hu₂, fun x ↦ v₁ x + v₂ x, hv₁.add hv₂, fun φ hφ hsupp hsub ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hcont_curl : Continuous (curl3DC φ) := by
    have hpc : ∀ j k : Fin 3, Continuous (partialDerivC j (fun y ↦ φ y k)) := fun j k ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k).contDiff.comp
        hφ1).continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine continuous_pi fun i ↦ ?_; fin_cases i
    · exact (hpc 1 2).sub (hpc 2 1)
    · exact (hpc 2 0).sub (hpc 0 2)
    · exact (hpc 0 1).sub (hpc 1 0)
  have hsc : HasCompactSupport (curl3DC φ) :=
    hasCompactSupport_of_vanish hsupp fun x hx ↦ curl3DC_eq_zero_of_notMem_tsupport hx
  have hi := @integrableOn_dotProduct_of_memLp_of_continuous_hasCompactSupport Ω
  simp_rw [add_dotProduct]
  rw [integral_add (hi hu₁ hcont_curl hsc) (hi hu₂ hcont_curl hsc),
    integral_add (hi hv₁ hφ1.continuous hsupp) (hi hv₂ hφ1.continuous hsupp),
    hwc₁ φ hφ hsupp hsub, hwc₂ φ hφ hsupp hsub]

/-- Closure of $H(\mathrm{curl}; \Omega)$ under complex scalar multiplication. -/
theorem memHCurl_smul {Ω : Set Vec3R} (c : ℂ) {u : Vec3R → Vec3C} (hu : MemHCurl Ω u) :
    MemHCurl Ω (fun x ↦ c • u x) := by
  rcases hu with ⟨hLp, v, hv, hwc⟩
  exact ⟨hLp.const_smul c, fun x ↦ c • v x, hv.const_smul c, hasWeakCurl_smul c hwc⟩

/-- Every $C^1(\Omega)$ field on an open set $\Omega$ with $u, \nabla \times u \in L^2(\Omega)^3$
belongs to $H(\mathrm{curl}; \Omega)$. -/
theorem memHCurl_of_contDiffOn {Ω : Set Vec3R} (hΩ : IsOpen Ω) {u : Vec3R → Vec3C}
    (hu : ContDiffOn ℝ 1 u Ω) (hLp : MemLp u 2 (volume.restrict Ω))
    (hcurlLp : MemLp (curl3DC u) 2 (volume.restrict Ω)) : MemHCurl Ω u :=
  ⟨hLp, curl3DC u, hcurlLp, hasWeakCurl_of_contDiffOn hΩ hu⟩

/-- Non-vacuity witness for `MemHCurl` on $(0, 1)^3$ with a non-a.e.-zero field. -/
theorem exists_memHCurl_not_ae_zero :
    ∃ (Ω : Set Vec3R) (u : Vec3R → Vec3C),
      0 < volume Ω ∧ ¬ (u =ᵐ[volume.restrict Ω] 0) ∧ MemHCurl Ω u := by
  let Ω : Set Vec3R := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1
  let u : Vec3R → Vec3C := fun _ ↦ realToComplexVec (stdBasisR 0)
  have hvol : volume Ω = 1 := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) Ω = 1
    rw [Measure.pi_pi]; simp [Real.volume_Ioo]
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol]⟩
  refine ⟨Ω, u, by simp [hvol], fun hae ↦ ?_, memHCurl_const _⟩
  have hneBot : (ae (volume.restrict Ω)).NeBot := ae_neBot.mpr fun h0 ↦ by
    have := congr_arg (fun μ : Measure Vec3R ↦ μ Set.univ) h0; simp [hvol] at this
  rcases hae.exists with ⟨x, hx⟩; have h0 := congr_fun hx 0; simp [u] at h0

/-- Non-tautology witness for `MemHCurl`: a nonzero constant field fails to lie in
$H(\mathrm{curl}; \mathbb{R}^3)$. -/
theorem exists_not_memHCurl : ∃ (Ω : Set Vec3R) (u : Vec3R → Vec3C), ¬ MemHCurl Ω u := by
  let c : Vec3C := realToComplexVec (stdBasisR 0)
  have hc : c ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp [c] at this
  refine ⟨Set.univ, fun _ ↦ c, fun ⟨hLp, _⟩ ↦ ?_⟩
  have hlt := hLp.eLpNorm_lt_top
  have huniv_top : (volume (Set.univ : Set Vec3R)) = ⊤ := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ : Set Vec3R) = ⊤
    rw [show (Set.univ : Set Vec3R) = Set.univ.pi fun _ : Fin 3 ↦ Set.univ by ext; simp,
      Measure.pi_pi]; simp
  have huniv_ne : (volume : Measure Vec3R) ≠ 0 := fun h0 ↦
    ENNReal.top_ne_zero (huniv_top ▸ congr_arg (fun μ : Measure Vec3R ↦ μ Set.univ) h0)
  rw [Measure.restrict_univ, eLpNorm_const c (by norm_num) huniv_ne, huniv_top,
    ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by simp [hc])] at hlt
  exact lt_irrefl ⊤ hlt

/-- A step function with a tangential jump across $\{x_0 = 0\}$ lies in $L^2((-1,1)^3)^3$
but fails to belong to $H(\mathrm{curl}; (-1,1)^3)$. -/
theorem not_memHCurl_tangential_jump :
    let Ω : Set Vec3R := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (-1 : ℝ) 1
    let u : Vec3R → Vec3C := fun x ↦ if 0 < x 0 then realToComplexVec (stdBasisR 1) else 0
    MemLp u 2 (volume.restrict Ω) ∧ ¬ MemHCurl Ω u := by
  intro Ω u
  have hvolΩ : volume Ω = 8 := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) Ω = 8
    rw [Measure.pi_pi]; simp [Real.volume_Ioo]; norm_num
  have hfinΩ : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvolΩ]⟩
  have hu_Lp : MemLp u 2 (volume.restrict Ω) := MemLp.of_bound
    (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0))
      measurable_const measurable_const).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : 0 < x 0
      · simp only [u, hx, ↓reduceIte]; rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i <;> simp
      · simp [u, hx])
  refine ⟨hu_Lp, fun ⟨_, v, hv, hwc⟩ ↦ ?_⟩
  let η : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hη_int_pos : 0 < ∫ t : ℝ, η t := by
    have hle : (1 / 2 : ℝ) ≤ ∫ t : ℝ, η t := calc
      (1 / 2 : ℝ) = ∫ _t in Metric.closedBall (0 : ℝ) (1 / 4), (1 : ℝ) := by simp; norm_num
      _ = ∫ t in Metric.closedBall (0 : ℝ) (1 / 4), η t := setIntegral_congr_fun
          measurableSet_closedBall fun t ht ↦ (η.one_of_mem_closedBall ht).symm
      _ ≤ ∫ t : ℝ, η t := setIntegral_le_integral
          (η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport)
          (Filter.Eventually.of_forall fun t ↦ η.nonneg' t)
    linarith
  let Cη : ℝ := (∫ t : ℝ, η t) ^ 2; have hCη_pos : 0 < Cη := sq_pos_of_pos hη_int_pos
  have hv_sq : Integrable (fun x ↦ ‖v x‖ ^ 2) (volume.restrict Ω) := hv.norm.integrable_sq
  let M : ℝ := ∫ x in Ω, ‖v x‖ ^ 2; have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  let δ : ℝ := Cη / (2 * (M + 1)); have hδ_pos : 0 < δ := div_pos hCη_pos (by linarith)
  let ε : ℝ := min (1 / 4) (δ * Cη / 4); have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let χ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  let ψ : Vec3R → ℝ := fun x ↦ χ (x 0) * η (x 1) * η (x 2)
  let φ : Vec3R → Vec3C := fun x ↦ ![(0 : ℂ), 0, (ψ x : ℂ)]
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    ((χ.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)).mul
      (η.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1))).mul
      (η.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2))
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact Complex.ofRealCLM.contDiff.comp hψ_cd
  let K : Set Vec3R := Set.univ.pi ![Metric.closedBall (0 : ℝ) ε,
    Metric.closedBall (0 : ℝ) (1 / 2), Metric.closedBall (0 : ℝ) (1 / 2)]
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_closedBall _ _
  have hK_sub : K ⊆ Ω := fun x hx i _ ↦ by
    have hi := hx i (Set.mem_univ i)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le, Set.mem_Ioo] at hi ⊢ <;>
      exact ⟨by linarith, by linarith⟩
  have hφ_zero : ∀ x ∉ K, φ x = 0 := fun x hx ↦ by
    have hψ0 : ψ x = 0 := by
      simp only [K, Set.mem_univ_pi, not_forall] at hx; rcases hx with ⟨i, hi⟩
      fin_cases i
      · dsimp at hi; rw [← χ.tsupport_eq] at hi; simp [ψ, image_eq_zero_of_notMem_tsupport hi]
      · dsimp at hi; rw [← η.tsupport_eq] at hi; simp [ψ, image_eq_zero_of_notMem_tsupport hi]
      · dsimp at hi; rw [← η.tsupport_eq] at hi; simp [ψ, image_eq_zero_of_notMem_tsupport hi]
    ext i; fin_cases i <;> simp [φ, hψ0]
  have hφ_supp : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact hK_compact
    fun x hx ↦ by by_contra hnot; exact hx (hφ_zero x hnot)
  have hφ_tsupp : tsupport φ ⊆ K :=
    closure_minimal (fun x hx ↦ by by_contra hnot; exact hx (hφ_zero x hnot)) hK_compact.isClosed
  have heq := hwc φ hφ_cd hφ_supp (hφ_tsupp.trans hK_sub)
  have hL_eval : ∫ x in Ω, u x ⬝ᵥ curl3DC φ x = (Cη : ℂ) := by
    have hpt : ∀ x : Vec3R, u x ⬝ᵥ curl3DC φ x =
        if 0 < x 0 then -((deriv (fun t : ℝ ↦ χ t) (x 0) * η (x 1) * η (x 2) : ℝ) : ℂ) else 0 := by
      intro x; by_cases hx : 0 < x 0
      · simp only [u, hx, ↓reduceIte, dotProduct, Fin.sum_univ_three, realToComplexVec_apply,
          stdBasisR_apply, Fin.reduceEq, Complex.ofReal_zero, Complex.ofReal_one,
          zero_mul, one_mul, zero_add, add_zero, curl3DC_apply_one]
        have hline : HasDerivAt (fun s : ℝ ↦ x + s • stdBasisR 0) (stdBasisR 0) 0 := by
          simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasisR 0)).const_add x
        have hφ2 : DifferentiableAt ℝ (fun y ↦ φ y 2) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).differentiableAt.comp x
            (hφ_cd.differentiable (by simp) x)
        have hfd : HasFDerivAt (fun y ↦ φ y 2) (fderiv ℝ (fun y ↦ φ y 2) x)
            (x + (0 : ℝ) • stdBasisR 0) := by simpa using hφ2.hasFDerivAt
        have hd_comp : HasDerivAt (fun s : ℝ ↦ φ (x + s • stdBasisR 0) 2)
            (partialDerivC 0 (fun y ↦ φ y 2) x) 0 := by
          simpa [Function.comp_def, partialDerivC] using hfd.comp_hasDerivAt 0 hline
        have h1 : HasDerivAt (fun s : ℝ ↦ χ (x 0 + s)) (deriv (fun t : ℝ ↦ χ t) (x 0)) 0 := by
          have hχd : HasDerivAt (fun t : ℝ ↦ χ t) (deriv (fun t : ℝ ↦ χ t) (x 0)) (x 0 + 0) := by
            simpa using ((χ.contDiff (n := 1)).differentiable one_ne_zero (x 0)).hasDerivAt
          simpa [Function.comp_def] using hχd.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
        have hd_dir : HasDerivAt (fun s : ℝ ↦ φ (x + s • stdBasisR 0) 2)
            ((deriv (fun t : ℝ ↦ χ t) (x 0) * η (x 1) * η (x 2) : ℝ) : ℂ) 0 := by
          rw [show (fun s : ℝ ↦ φ (x + s • stdBasisR 0) 2) =
              fun s : ℝ ↦ ((χ (x 0 + s) * (η (x 1) * η (x 2)) : ℝ) : ℂ) by
            ext s; simp [φ, ψ, mul_assoc]]
          simpa [Function.comp_def, mul_assoc] using
            Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (h1.mul_const (η (x 1) * η (x 2)))
        rw [show partialDerivC 2 (fun y ↦ φ y 0) x = 0 by simp [φ, partialDerivC_const],
          hd_comp.unique hd_dir, zero_sub]
      · simp [u, hx]
    rw [setIntegral_eq_integral_of_tsupport_subset hK_compact.isClosed hK_sub fun x hx ↦ by
      rw [curl3DC_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ_tsupp h)), dotProduct_zero]]
    let g0 : ℝ → ℝ := fun t ↦ if 0 < t then -deriv (fun s : ℝ ↦ χ s) t else 0
    rw [show (fun x : Vec3R ↦ u x ⬝ᵥ curl3DC φ x) =
        fun x : Vec3R ↦ ((g0 (x 0) * η (x 1) * η (x 2) : ℝ) : ℂ) by
      ext x; rw [hpt x]; by_cases hx : 0 < x 0 <;> simp [g0, hx], integral_complex_ofReal]
    congr 1
    have hfub : ∫ x : Vec3R, g0 (x 0) * η (x 1) * η (x 2) =
        (∫ t : ℝ, g0 t) * (∫ t : ℝ, η t) * (∫ t : ℝ, η t) := by
      simpa [Fin.prod_univ_three, mul_assoc] using
        MeasureTheory.integral_fin_nat_prod_volume_eq_prod (n := 3) (E := fun _ ↦ ℝ)
          ![g0, fun t ↦ η t, fun t ↦ η t]
    have hg0_int : ∫ t : ℝ, g0 t = 1 := by
      rw [show g0 = Set.indicator (Set.Ioi (0 : ℝ)) (fun t ↦ -deriv (fun s : ℝ ↦ χ s) t) by
        ext t; by_cases ht : 0 < t <;> simp [g0, Set.indicator, ht],
        integral_indicator measurableSet_Ioi, integral_neg]
      have htop_χ : Filter.Tendsto (fun t : ℝ ↦ χ t) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.congr' <| by
          filter_upwards [Filter.eventually_gt_atTop ε] with t ht
          have hnot : t ∉ tsupport (fun s : ℝ ↦ χ s) := by
            rw [χ.tsupport_eq]; simp only [Metric.mem_closedBall, dist_zero_right,
              Real.norm_eq_abs, χ, not_le]; rw [abs_of_pos (by linarith)]; exact ht
          exact (image_eq_zero_of_notMem_tsupport hnot).symm
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
        χ.continuous.continuousWithinAt
        (fun t _ ↦ ((χ.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt)
        (((χ.contDiff (n := 1)).continuous_deriv le_rfl).integrable_of_hasCompactSupport
          χ.hasCompactSupport.deriv).integrableOn htop_χ
      rw [hftc, χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]; ring
    rw [hfub, hg0_int, one_mul]; exact (sq _).symm
  have hR_bound : ‖∫ x in Ω, v x ⬝ᵥ φ x‖ < Cη := by
    have hnorm_le : ∀ x : Vec3R, ‖v x ⬝ᵥ φ x‖ ≤
        Set.indicator K (fun y ↦ (δ / 2) * ‖v y‖ ^ 2 + 1 / (2 * δ)) x := fun x ↦ by
      by_cases hx : x ∈ K
      · simp only [Set.indicator_of_mem hx]
        have hψ_le : |ψ x| ≤ 1 := by
          have h0 := χ.nonneg' (x 0); have h1 := η.nonneg' (x 1); have h2 := η.nonneg' (x 2)
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg h0 h1) h2)]
          nlinarith [χ.le_one (x := x 0), η.le_one (x := x 1), η.le_one (x := x 2),
            mul_nonneg h0 h1]
        have hle1 : ‖v x ⬝ᵥ φ x‖ ≤ ‖v x‖ := by
          rw [show v x ⬝ᵥ φ x = v x 2 * (ψ x : ℂ) by simp [φ, dotProduct, Fin.sum_univ_three],
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (norm_le_pi_norm (v x) 2) hψ_le (abs_nonneg _) (norm_nonneg _)).trans
            (by rw [mul_one])
        have hdiv : 0 ≤ (δ * ‖v x‖ - 1) ^ 2 / (2 * δ) := div_nonneg (sq_nonneg _) (by positivity)
        have hid : (δ / 2) * ‖v x‖ ^ 2 + 1 / (2 * δ) - ‖v x‖ =
            (δ * ‖v x‖ - 1) ^ 2 / (2 * δ) := by field_simp [hδ_pos.ne']; ring
        linarith
      · simp [hx, hφ_zero x hx]
    have hvolK : (volume K).toReal = 2 * ε := by
      have hK_eq : volume K = ENNReal.ofReal (2 * ε) := by
        change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) K = ENNReal.ofReal (2 * ε)
        rw [Measure.pi_pi]; simp [Fin.prod_univ_three, Real.volume_closedBall]
      rw [hK_eq, ENNReal.toReal_ofReal (by positivity)]
    have hKm := hK_compact.isClosed.measurableSet
    calc ‖∫ x in Ω, v x ⬝ᵥ φ x‖ ≤ ∫ x in Ω, ‖v x ⬝ᵥ φ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ω, Set.indicator K (fun y ↦ (δ / 2) * ‖v y‖ ^ 2 + 1 / (2 * δ)) x :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((hv_sq.const_mul (δ / 2)).add (integrable_const _)).indicator hKm)
            (Filter.Eventually.of_forall hnorm_le)
      _ = ∫ x in K, ((δ / 2) * ‖v x‖ ^ 2 + 1 / (2 * δ)) := by
          rw [integral_indicator hKm, Measure.restrict_restrict hKm, Set.inter_eq_left.mpr hK_sub]
      _ = (δ / 2) * (∫ x in K, ‖v x‖ ^ 2) + (1 / (2 * δ)) * (volume K).toReal := by
          rw [integral_add ((IntegrableOn.mono_set hv_sq hK_sub).const_mul (δ / 2))
              (integrableOn_const (hs := hK_compact.measure_lt_top.ne)),
            integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]; ring
      _ ≤ (δ / 2) * M + (1 / (2 * δ)) * (2 * ε) := by
          have hle_M := setIntegral_mono_set hv_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall hK_sub)
          rw [hvolK]; linarith [mul_le_mul_of_nonneg_left hle_M (by positivity : 0 ≤ δ / 2)]
      _ < Cη := by
          have hpos : (0 : ℝ) < M + 1 := by linarith
          have heq1 : (δ / 2) * M = (Cη / 4) * (M / (M + 1)) := by
            dsimp only [δ]; field_simp [hpos.ne']; ring
          have h1 : (δ / 2) * M < Cη / 2 := by
            nlinarith [(div_lt_one hpos).mpr (by linarith : M < M + 1)]
          have h2 : (1 / (2 * δ)) * (2 * ε) ≤ Cη / 4 := by
            rw [show (1 / (2 * δ)) * (2 * ε) = ε / δ by field_simp [hδ_pos.ne'],
              div_le_iff₀ hδ_pos]; linarith [min_le_right (1 / 4) (δ * Cη / 4)]
          linarith
  rw [hL_eval] at heq
  rw [← heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCη_pos] at hR_bound
  exact lt_irrefl Cη hR_bound

/-- Tangential trace $(\nu \times E)(x) = \nu(x) \times E(x)$. -/
def tangentialTrace (ν : Vec3R → Vec3R) (E : Vec3R → Vec3C) (x : Vec3R) : Vec3C :=
  realToComplexVec (ν x) ⨯₃ E x
lemma tangentialTrace_def (ν : Vec3R → Vec3R) (E : Vec3R → Vec3C) (x : Vec3R) :
    tangentialTrace ν E x = realToComplexVec (ν x) ⨯₃ E x := rfl
@[simp, grind =] lemma tangentialTrace_apply (ν : Vec3R → Vec3R) (E : Vec3R → Vec3C) (x : Vec3R) :
    tangentialTrace ν E x = realToComplexVec (ν x) ⨯₃ E x := rfl
lemma tangentialTrace_zero (ν : Vec3R → Vec3R) (x : Vec3R) : tangentialTrace ν 0 x = 0 := by
  simp [tangentialTrace]
lemma tangentialTrace_add (ν : Vec3R → Vec3R) (E₁ E₂ : Vec3R → Vec3C) (x : Vec3R) :
    tangentialTrace ν (fun y ↦ E₁ y + E₂ y) x =
      tangentialTrace ν E₁ x + tangentialTrace ν E₂ x := by simp [tangentialTrace, map_add]
lemma tangentialTrace_smul (ν : Vec3R → Vec3R) (c : ℂ) (E : Vec3R → Vec3C) (x : Vec3R) :
    tangentialTrace ν (fun y ↦ c • E y) x = c • tangentialTrace ν E x := by
  simp [tangentialTrace, map_smul]

/-- Pointwise normal orthogonality $(\nu(x) \times E(x)) \cdot \nu(x) = 0$. -/
theorem dotProduct_tangentialTrace_normal_eq_zero (ν : Vec3R → Vec3R) (E : Vec3R → Vec3C)
    (x : Vec3R) : tangentialTrace ν E x ⬝ᵥ realToComplexVec (ν x) = 0 := by
  rw [tangentialTrace, dotProduct_comm, dot_self_cross]

/-- Left-handed normal orthogonality $\nu(x) \cdot (\nu(x) \times E(x)) = 0$. -/
theorem dotProduct_normal_tangentialTrace_eq_zero (ν : Vec3R → Vec3R) (E : Vec3R → Vec3C)
    (x : Vec3R) : realToComplexVec (ν x) ⬝ᵥ tangentialTrace ν E x = 0 := by
  rw [tangentialTrace, dot_self_cross]

/-- Classical time-harmonic Maxwell equations for general complex material tensors
$\varepsilon, \mu : \mathbb{R}^3 \to \mathbb{C}^{3 \times 3}$ on $\Omega \subseteq \mathbb{R}^3$:
at every $x \in \Omega$, $E$ and $H$ are Fr\'echet differentiable and satisfy
$\nabla \times E = i \omega \mu H$ and $\nabla \times H = -i \omega \varepsilon E + J$. -/
def SatisfiesComplexMaxwellEquations (Ω : Set Vec3R) (ε μ : Vec3R → Mat3C)
    (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ H x ∧
    curl3DC E x = (Complex.I * (ω : ℂ)) • (μ x *ᵥ H x) ∧
    curl3DC H x = (-Complex.I * (ω : ℂ)) • (ε x *ᵥ E x) + J x
lemma satisfiesComplexMaxwellEquations_def (Ω : Set Vec3R) (ε μ : Vec3R → Mat3C)
    (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C) :
    SatisfiesComplexMaxwellEquations Ω ε μ J ω E H ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ H x ∧
        curl3DC E x = (Complex.I * (ω : ℂ)) • (μ x *ᵥ H x) ∧
        curl3DC H x = (-Complex.I * (ω : ℂ)) • (ε x *ᵥ E x) + J x := Iff.rfl
@[simp, grind =] lemma satisfiesComplexMaxwellEquations_iff {Ω : Set Vec3R} {ε μ : Vec3R → Mat3C}
    {J : Vec3R → Vec3C} {ω : ℝ} {E H : Vec3R → Vec3C} :
    SatisfiesComplexMaxwellEquations Ω ε μ J ω E H ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ H x ∧
        curl3DC E x = (Complex.I * (ω : ℂ)) • (μ x *ᵥ H x) ∧
        curl3DC H x = (-Complex.I * (ω : ℂ)) • (ε x *ᵥ E x) + J x := Iff.rfl

/-- Classical time-harmonic Maxwell equations for real permittivity $\varepsilon$, permeability
$\mu$, and conductivity $\sigma$ on $\Omega \subseteq \mathbb{R}^3$. -/
def SatisfiesMaxwellEquations (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R)
    (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C) : Prop :=
  SatisfiesComplexMaxwellEquations Ω (relPermittivity ε σ ω) (fun x ↦ realToComplexMat (μ x))
    J ω E H
lemma satisfiesMaxwellEquations_def (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R)
    (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C) :
    SatisfiesMaxwellEquations Ω ε μ σ J ω E H ↔
      SatisfiesComplexMaxwellEquations Ω (relPermittivity ε σ ω)
        (fun x ↦ realToComplexMat (μ x)) J ω E H := Iff.rfl
@[simp, grind =] lemma satisfiesMaxwellEquations_iff {Ω : Set Vec3R} {ε μ σ : Vec3R → Mat3R}
    {J : Vec3R → Vec3C} {ω : ℝ} {E H : Vec3R → Vec3C} :
    SatisfiesMaxwellEquations Ω ε μ σ J ω E H ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ H x ∧
        curl3DC E x = (Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H x) ∧
        curl3DC H x = (-Complex.I * (ω : ℂ)) • (relPermittivity ε σ ω x *ᵥ E x) + J x := Iff.rfl

/-- Classical free-space time-harmonic Maxwell equations $\nabla \times E = i \omega H$,
$\nabla \times H = -i \omega E$ on $\Omega \subseteq \mathbb{R}^3$. -/
def SatisfiesFreeSpaceMaxwell (Ω : Set Vec3R) (ω : ℝ) (E H : Vec3R → Vec3C) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ H x ∧
    curl3DC E x = (Complex.I * (ω : ℂ)) • H x ∧ curl3DC H x = (-Complex.I * (ω : ℂ)) • E x
lemma satisfiesFreeSpaceMaxwell_def (Ω : Set Vec3R) (ω : ℝ) (E H : Vec3R → Vec3C) :
    SatisfiesFreeSpaceMaxwell Ω ω E H ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ H x ∧
        curl3DC E x = (Complex.I * (ω : ℂ)) • H x ∧
        curl3DC H x = (-Complex.I * (ω : ℂ)) • E x := Iff.rfl
@[simp, grind =] lemma satisfiesFreeSpaceMaxwell_iff {Ω : Set Vec3R} {ω : ℝ}
    {E H : Vec3R → Vec3C} :
    SatisfiesFreeSpaceMaxwell Ω ω E H ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ H x ∧
        curl3DC E x = (Complex.I * (ω : ℂ)) • H x ∧
        curl3DC H x = (-Complex.I * (ω : ℂ)) • E x := Iff.rfl

/-- Equivalence between `SatisfiesMaxwellEquations` for $(I, I, 0, 0)$ and
`SatisfiesFreeSpaceMaxwell`. -/
theorem satisfiesMaxwellEquations_freeSpace_iff {Ω : Set Vec3R} {ω : ℝ} {E H : Vec3R → Vec3C} :
    SatisfiesMaxwellEquations Ω (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0 ω E H ↔
      SatisfiesFreeSpaceMaxwell Ω ω E H := by
  simp [satisfiesMaxwellEquations_iff, satisfiesFreeSpaceMaxwell_iff]

/-- Every transverse plane wave with $\|d\|_2 = 1$ and $d \cdot P = 0$ solves the free-space
time-harmonic Maxwell equations on any domain $\Omega$. -/
theorem satisfiesFreeSpaceMaxwell_planeWave (Ω : Set Vec3R) {ω : ℝ} {d : Vec3R} {P : Vec3C}
    (hd : normSqR d = 1) (hP : realToComplexVec d ⬝ᵥ P = 0) :
    SatisfiesFreeSpaceMaxwell Ω ω (planeWaveField ω d P) (planeWaveMagneticField ω d P) :=
  fun x _ ↦ ⟨differentiableAt_planeWaveField ω d P x,
    differentiableAt_planeWaveMagneticField ω d P x,
    curl3DC_planeWaveField ω d P x, curl3DC_planeWaveMagneticField hd hP x⟩

/-- Non-vacuity witness for `SatisfiesFreeSpaceMaxwell` with nonzero frequency and fields. -/
theorem exists_satisfiesFreeSpaceMaxwell :
    ∃ (Ω : Set Vec3R) (ω : ℝ) (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ω ≠ 0 ∧ E ≠ 0 ∧ H ≠ 0 ∧ SatisfiesFreeSpaceMaxwell Ω ω E H := by
  let d : Vec3R := stdBasisR 0; let P : Vec3C := realToComplexVec (stdBasisR 1)
  have hd : normSqR d = 1 := by simp [d, normSqR_eq_sum_sq]
  have hP : realToComplexVec d ⬝ᵥ P = 0 := by simp [d, P, dotProduct, Fin.sum_univ_three]
  refine ⟨Set.univ, 1, planeWaveField 1 d P, planeWaveMagneticField 1 d P,
    Set.univ_nonempty, one_ne_zero, ?_, ?_, satisfiesFreeSpaceMaxwell_planeWave Set.univ hd hP⟩
  · intro hE; have h1 := congr_fun (congr_fun hE 0) 1; simp [planeWaveField, P] at h1
  · intro hH; have h2 := congr_fun (congr_fun hH 0) 2
    simp [planeWaveMagneticField, d, P, cross_apply] at h2

/-- Non-tautology witness for `SatisfiesFreeSpaceMaxwell`. -/
theorem exists_not_satisfiesFreeSpaceMaxwell :
    ∃ (Ω : Set Vec3R) (ω : ℝ) (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ¬ SatisfiesFreeSpaceMaxwell Ω ω E H := by
  let c : Vec3C := realToComplexVec (stdBasisR 0)
  refine ⟨Set.univ, 1, fun _ ↦ c, fun _ ↦ c, Set.univ_nonempty, fun h ↦ ?_⟩
  have h0 := (h 0 (Set.mem_univ 0)).2.2.1; rw [curl3DC_const] at h0
  have hc0 := congr_fun h0 0; simp [c] at hc0; exact Complex.I_ne_zero hc0.symm

/-- A discontinuous half-space wave truncated across $\{x_0 = 0\}$ fails
`SatisfiesFreeSpaceMaxwell` on $\mathbb{R}^3$. -/
theorem not_satisfiesFreeSpaceMaxwell_jump_wave :
    let E : Vec3R → Vec3C := fun x ↦ if 0 < x 0 then ![0, (Real.sin (x 0) : ℂ), 0] else 0
    let H : Vec3R → Vec3C := fun x ↦
      if 0 < x 0 then ![0, 0, -Complex.I * (Real.cos (x 0) : ℂ)] else 0
    ¬ SatisfiesFreeSpaceMaxwell Set.univ 1 E H := by
  intro E H hMax
  have hH_cont : ContinuousAt (fun x ↦ H x 2) (0 : Vec3R) :=
    ((continuous_apply (2 : Fin 3)).continuousAt).comp (hMax 0 (Set.mem_univ 0)).2.1.continuousAt
  have hline_cont : ContinuousAt (fun t : ℝ ↦ H (t • stdBasisR 0) 2) 0 :=
    ContinuousAt.comp (g := fun x ↦ H x 2) (f := fun t : ℝ ↦ t • stdBasisR 0)
      (by simpa using hH_cont) (continuous_id.smul continuous_const).continuousAt
  have htend0 : Filter.Tendsto (fun t : ℝ ↦ H (t • stdBasisR 0) 2) (𝓝[>] 0) (𝓝 0) := by
    have hval : H ((0 : ℝ) • stdBasisR 0) 2 = 0 := by simp [H]
    exact hval ▸ hline_cont.continuousWithinAt
  have htendI : Filter.Tendsto (fun t : ℝ ↦ H (t • stdBasisR 0) 2) (𝓝[>] 0) (𝓝 (-Complex.I)) := by
    have hev : (fun t : ℝ ↦ H (t • stdBasisR 0) 2) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ -Complex.I * (Real.cos t : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [H, ht]
    simpa [Real.cos_zero] using (continuous_const.mul
      (Complex.continuous_ofReal.comp Real.continuous_cos)).continuousWithinAt.congr' hev.symm
  exact Complex.I_ne_zero (neg_eq_zero.mp (tendsto_nhds_unique htend0 htendI).symm)

/-- Non-vacuity witness for `SatisfiesMaxwellEquations`. -/
theorem exists_satisfiesMaxwellEquations :
    ∃ (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ω ≠ 0 ∧ E ≠ 0 ∧ H ≠ 0 ∧ SatisfiesMaxwellEquations Ω ε μ σ J ω E H := by
  rcases exists_satisfiesFreeSpaceMaxwell with ⟨Ω, ω, E, H, hΩ, hω, hE, hH, hFree⟩
  exact ⟨Ω, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, 0, ω, E, H, hΩ, hω, hE, hH,
    satisfiesMaxwellEquations_freeSpace_iff.mpr hFree⟩

/-- Non-tautology witness for `SatisfiesMaxwellEquations`. -/
theorem exists_not_satisfiesMaxwellEquations :
    ∃ (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ¬ SatisfiesMaxwellEquations Ω ε μ σ J ω E H := by
  rcases exists_not_satisfiesFreeSpaceMaxwell with ⟨Ω, ω, E, H, hΩ, hnot⟩
  exact ⟨Ω, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, 0, ω, E, H, hΩ,
    fun h ↦ hnot (satisfiesMaxwellEquations_freeSpace_iff.mp h)⟩

/-- Non-vacuity witness for `SatisfiesComplexMaxwellEquations`. -/
theorem exists_satisfiesComplexMaxwellEquations :
    ∃ (Ω : Set Vec3R) (ε μ : Vec3R → Mat3C) (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ω ≠ 0 ∧ E ≠ 0 ∧ H ≠ 0 ∧ SatisfiesComplexMaxwellEquations Ω ε μ J ω E H := by
  rcases exists_satisfiesMaxwellEquations with ⟨Ω, ε, μ, σ, J, ω, E, H, hΩ, hω, hE, hH, hMax⟩
  exact ⟨Ω, relPermittivity ε σ ω, fun x ↦ realToComplexMat (μ x), J, ω, E, H, hΩ, hω, hE, hH,
    hMax⟩

/-- Non-tautology witness for `SatisfiesComplexMaxwellEquations`. -/
theorem exists_not_satisfiesComplexMaxwellEquations :
    ∃ (Ω : Set Vec3R) (ε μ : Vec3R → Mat3C) (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ¬ SatisfiesComplexMaxwellEquations Ω ε μ J ω E H := by
  rcases exists_not_satisfiesMaxwellEquations with ⟨Ω, ε, μ, σ, J, ω, E, H, hΩ, hnot⟩
  exact ⟨Ω, relPermittivity ε σ ω, fun x ↦ realToComplexMat (μ x), J, ω, E, H, hΩ, hnot⟩

end MaxwellEquations

end Electromagnetism
