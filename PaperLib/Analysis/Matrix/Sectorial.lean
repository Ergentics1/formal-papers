module

public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hermitian Cartesian Decomposition, Sectorial Matrices, and Arlinskii-Popov Angles

For a complex square matrix $X \in M_{n \times n}(\mathbb{C})$, this module develops the Hermitian
Cartesian decomposition $X = \mathrm{Re}(X) + i\,\mathrm{Im}(X)$, strict imaginary dissipativity and
accretive-dissipative matrices, closed-cone right sectoriality $W(X) \subseteq \mathcal{S}_\alpha$
and rotational sectoriality for $\alpha \in [0, \pi / 2)$, the $2 \times 2$ block positivity
characterization and secant/tangent norm bounds for sectorial matrices, and the Arlinskii-Popov
sectorial angles in terms of $\rho(\mathrm{Re}(X)^{-1}\mathrm{Im}(X))$ and
$\rho(\mathrm{Im}(X)^{-1}\mathrm{Re}(X))$.

## Main declarations

- `Matrix.cartesianRe`, `Matrix.cartesianIm`, `Matrix.IsStrictlyDissipativeIm`,
  `Matrix.IsAccretiveDissipative`: Hermitian real/imaginary parts, uniqueness, quadratic-form and
  numerical-radius projections, and accretive/dissipative positivity equivalences.
- `Complex.rightClosedSector`, `Matrix.IsSectorialIn`, `Matrix.IsRotSectorial`: closed right cones,
  sectorial and rotationally sectorial matrices, unitary/unimodular invariance, and the $\pi / 4$
  characterization and boundary sharpness of accretive-dissipative matrices.
- `Matrix.l2_opNorm_le_of_posSemidef_fromBlocks`, `Matrix.IsSectorialIn.posSemidef_fromBlocks_sec`,
  `Matrix.IsSectorialIn.l2_opNorm_le_sec_mul_cartesianRe`,
  `Matrix.IsSectorialIn.numericalRadius_cartesianIm_le_tan_mul_cartesianRe`: block positivity and
  induced operator-norm and numerical-radius bounds.
- `Matrix.matSpectralRadius`, `Matrix.accretiveSectorialAngle`, `Matrix.dissipativeSectorialAngle`,
  `Matrix.PosDef.matSpectralRadius_cartesianRe_inv_mul_cartesianIm`,
  `Matrix.PosDef.isSectorialIn_accretiveSectorialAngle`,
  `Matrix.IsSectorialIn.accretiveSectorialAngle_le`,
  `Matrix.PosDef.isLeast_accretiveSectorialAngle`,
  `Matrix.PosDef.isRotSectorial_accretiveSectorialAngle`,
  `Matrix.IsStrictlyDissipativeIm.isSectorialIn_neg_I_smul`,
  `Matrix.IsStrictlyDissipativeIm.dissipativeSectorialAngle_le_of_isSectorialIn_neg_I_smul`,
  `Matrix.IsStrictlyDissipativeIm.isLeast_dissipativeSectorialAngle`,
  `Matrix.IsStrictlyDissipativeIm.isRotSectorial_dissipativeSectorialAngle`: matrix spectral radius
  and Arlinskii-Popov accretive and dissipative sectorial angles and their unrotated minimality.

## Source correspondence

Corresponds to `\label{sec:an-matrix-sectorial}`:

- `\label{def:an-matrix-cartesian-decomp}`: `Matrix.cartesianRe`, `Matrix.cartesianIm`,
  `Matrix.IsStrictlyDissipativeIm`, `Matrix.IsAccretiveDissipative`.
- `\label{prop:an-matrix-cartesian-basic}`: `Matrix.cartesianRe_add`, `Matrix.cartesianIm_add`,
  `Matrix.cartesianRe_neg`, `Matrix.cartesianIm_neg`, `Matrix.cartesianRe_neg_I_smul`,
  `Matrix.cartesianIm_neg_I_smul`, `Matrix.isHermitian_cartesianRe`,
  `Matrix.isHermitian_cartesianIm`, `Matrix.cartesianRe_add_I_smul_cartesianIm`,
  `Matrix.eq_cartesianRe_and_eq_cartesianIm_of_isHermitian`,
  `Matrix.inner_toEuclideanLin_cartesianRe`, `Matrix.inner_toEuclideanLin_cartesianIm`,
  `Matrix.re_diag_cartesianRe`, `Matrix.re_smul_diag_cartesianRe_le_norm`,
  `Matrix.numericalRadius_cartesianRe_le`, `Matrix.numericalRadius_cartesianIm_le`,
  `Matrix.posSemidef_cartesianRe_iff_isAccretive`,
  `Matrix.posDef_cartesianRe_iff_isStrictlyAccretive`,
  `Matrix.isStrictlyDissipativeIm_iff_isStrictlyAccretive_neg_I_smul`.
- `\label{def:an-matrix-sectorial}`: `Complex.rightClosedSector`, `Matrix.IsSectorialIn`,
  `Matrix.IsRotSectorial`.
- `\label{prop:an-matrix-sectorial-basic}`: `Complex.rightClosedSector_mono`,
  `Matrix.IsSectorialIn.mono`, `Matrix.IsSectorialIn.posDef_cartesianRe`,
  `Matrix.IsSectorialIn.isRotSectorial`, `Matrix.IsRotSectorial.mono`,
  `Matrix.isRotSectorial_smul_of_norm_eq_one`, `Matrix.isSectorialIn_conjTranspose_mul_mul_unitary`,
  `Matrix.isRotSectorial_conjTranspose_mul_mul_unitary`.
- `\label{thm:an-matrix-accretive-dissipative-pi-div-four}`:
  `Matrix.IsAccretiveDissipative.isSectorialIn_exp_neg_pi_div_four`,
  `Matrix.IsAccretiveDissipative.isRotSectorial_pi_div_four`,
  `Matrix.isAccretiveDissipative_iff_forall_mem_numericalRange_exp_neg_pi_div_four`,
  `Matrix.exists_isAccretiveDissipative_fin_two`,
  `Matrix.isSectorialIn_one_fin_two_and_not_isAccretiveDissipative`.
- `\label{lem:an-matrix-opnorm-fromblocks}`: `Matrix.l2_opNorm_le_of_posSemidef_fromBlocks`.
- `\label{thm:an-matrix-sectorial-block-sec}`: `Matrix.IsSectorialIn.posSemidef_fromBlocks_sec`,
  `Matrix.IsSectorialIn.l2_opNorm_le_sec_mul_cartesianRe`,
  `Matrix.IsSectorialIn.numericalRadius_cartesianIm_le_tan_mul_cartesianRe`.
- `\label{def:an-matrix-sectorial-angles}`: `Matrix.matSpectralRadius`,
  `Matrix.accretiveSectorialAngle`, `Matrix.dissipativeSectorialAngle`.
- `\label{prop:an-matrix-mat-spectral-radius}`: `Matrix.spectralRadius_lt_top`,
  `Matrix.matSpectralRadius_nonneg`, `Matrix.ofReal_matSpectralRadius`,
  `Matrix.norm_le_matSpectralRadius_of_mem_spectrum`,
  `Matrix.norm_le_matSpectralRadius_of_mulVec_eq_smul`,
  `Matrix.isHermitian_matSpectralRadius_eq_l2_opNorm`, `Matrix.accretiveSectorialAngle_mem_Ico`,
  `Matrix.dissipativeSectorialAngle_mem_Ico`, `Matrix.tan_accretiveSectorialAngle`,
  `Matrix.tan_dissipativeSectorialAngle`, `Matrix.cos_inv_accretiveSectorialAngle`,
  `Matrix.cos_inv_dissipativeSectorialAngle`, `Matrix.accretiveSectorialAngle_neg_I_smul`.
- `\label{thm:an-matrix-arlinskii-popov}`:
  `Matrix.PosDef.matSpectralRadius_cartesianRe_inv_mul_cartesianIm`,
  `Matrix.PosDef.isSectorialIn_accretiveSectorialAngle`,
  `Matrix.IsSectorialIn.accretiveSectorialAngle_le`,
  `Matrix.PosDef.isLeast_accretiveSectorialAngle`,
  `Matrix.PosDef.isRotSectorial_accretiveSectorialAngle`,
  `Matrix.IsStrictlyDissipativeIm.isSectorialIn_neg_I_smul`,
  `Matrix.IsStrictlyDissipativeIm.dissipativeSectorialAngle_le_of_isSectorialIn_neg_I_smul`,
  `Matrix.IsStrictlyDissipativeIm.isLeast_dissipativeSectorialAngle`,
  `Matrix.IsStrictlyDissipativeIm.isRotSectorial_dissipativeSectorialAngle`.
-/

public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder ENNReal NNReal

namespace Matrix

/-! ### Hermitian Cartesian Decomposition and Dissipative Predicates -/

section CartesianAlgebraic

variable {n : Type*}

/-- The Hermitian real part `(1 / 2 : ℂ) • (X + Xᴴ)` of a complex square matrix `X`. -/
def cartesianRe (X : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℂ) • (X + Xᴴ)

/-- Definitional expansion of `Matrix.cartesianRe`. -/
theorem cartesianRe_def (X : Matrix n n ℂ) : X.cartesianRe = (1 / 2 : ℂ) • (X + Xᴴ) := by rfl

/-- The Hermitian imaginary part `(-Complex.I / 2) • (X - Xᴴ)` of a complex square matrix `X`. -/
def cartesianIm (X : Matrix n n ℂ) : Matrix n n ℂ := (-Complex.I / 2) • (X - Xᴴ)

/-- Definitional expansion of `Matrix.cartesianIm`. -/
theorem cartesianIm_def (X : Matrix n n ℂ) : X.cartesianIm = (-Complex.I / 2) • (X - Xᴴ) := by rfl

@[simp, grind =] theorem cartesianRe_apply (X : Matrix n n ℂ) (i j : n) :
    X.cartesianRe i j = (1 / 2 : ℂ) * (X i j + star (X j i)) := by simp [cartesianRe]

@[simp, grind =] theorem cartesianIm_apply (X : Matrix n n ℂ) (i j : n) :
    X.cartesianIm i j = (-Complex.I / 2) * (X i j - star (X j i)) := by simp [cartesianIm]

@[simp] theorem cartesianRe_zero : (0 : Matrix n n ℂ).cartesianRe = 0 := by ext; simp

@[simp] theorem cartesianIm_zero : (0 : Matrix n n ℂ).cartesianIm = 0 := by ext; simp

/-- `Matrix.cartesianRe` is additive in `X` and `Y`. -/
theorem cartesianRe_add (X Y : Matrix n n ℂ) :
    (X + Y).cartesianRe = X.cartesianRe + Y.cartesianRe := by
  rw [cartesianRe_def, cartesianRe_def, cartesianRe_def, conjTranspose_add, add_add_add_comm,
    smul_add]

/-- `Matrix.cartesianIm` is additive in `X` and `Y`. -/
theorem cartesianIm_add (X Y : Matrix n n ℂ) :
    (X + Y).cartesianIm = X.cartesianIm + Y.cartesianIm := by
  rw [cartesianIm_def, cartesianIm_def, cartesianIm_def, conjTranspose_add, add_sub_add_comm,
    smul_add]

/-- `Matrix.cartesianRe` commutes with negation. -/
theorem cartesianRe_neg (X : Matrix n n ℂ) : (-X).cartesianRe = -X.cartesianRe := by
  rw [cartesianRe_def, cartesianRe_def, conjTranspose_neg, ← neg_add, smul_neg]

/-- `Matrix.cartesianIm` commutes with negation. -/
theorem cartesianIm_neg (X : Matrix n n ℂ) : (-X).cartesianIm = -X.cartesianIm := by
  ext; apply Complex.ext <;> simp <;> ring

/-- Multiplying `X` by `-Complex.I` sends the Hermitian real part to `X.cartesianIm`. -/
theorem cartesianRe_neg_I_smul (X : Matrix n n ℂ) :
    (-Complex.I • X).cartesianRe = X.cartesianIm := by ext; apply Complex.ext <;> simp <;> ring

/-- Multiplying `X` by `-Complex.I` sends the Hermitian imaginary part to `-X.cartesianRe`. -/
theorem cartesianIm_neg_I_smul (X : Matrix n n ℂ) :
    (-Complex.I • X).cartesianIm = -X.cartesianRe := by ext; apply Complex.ext <;> simp <;> ring

@[simp] theorem cartesianRe_conjTranspose (X : Matrix n n ℂ) : Xᴴ.cartesianRe = X.cartesianRe := by
  rw [cartesianRe_def, cartesianRe_def, conjTranspose_conjTranspose, add_comm]

@[simp] theorem cartesianIm_conjTranspose (X : Matrix n n ℂ) : Xᴴ.cartesianIm = -X.cartesianIm := by
  ext; apply Complex.ext <;> simp <;> ring

/-- For every complex square matrix `X`, `X.cartesianRe` is Hermitian. -/
theorem isHermitian_cartesianRe (X : Matrix n n ℂ) : X.cartesianRe.IsHermitian := by
  ext; apply Complex.ext <;> simp <;> ring

/-- For every complex square matrix `X`, `X.cartesianIm` is Hermitian. -/
theorem isHermitian_cartesianIm (X : Matrix n n ℂ) : X.cartesianIm.IsHermitian := by
  ext; apply Complex.ext <;> simp <;> ring

/-- Cartesian reconstruction identity: `X.cartesianRe + Complex.I • X.cartesianIm = X`. -/
theorem cartesianRe_add_I_smul_cartesianIm (X : Matrix n n ℂ) :
    X.cartesianRe + Complex.I • X.cartesianIm = X := by ext; apply Complex.ext <;> simp <;> ring

/-- Uniqueness of the Hermitian Cartesian decomposition: if `H` and `K` are Hermitian and
`H + Complex.I • K = X`, then `H = X.cartesianRe` and `K = X.cartesianIm`. -/
theorem eq_cartesianRe_and_eq_cartesianIm_of_isHermitian {X H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (h : H + Complex.I • K = X) :
    H = X.cartesianRe ∧ K = X.cartesianIm := by
  subst h
  have hconj : (H + Complex.I • K)ᴴ = H - Complex.I • K := by
    rw [conjTranspose_add, conjTranspose_smul, hH.eq, hK.eq, Complex.star_def, Complex.conj_I,
      neg_smul, ← sub_eq_add_neg]
  refine ⟨by rw [cartesianRe_def, hconj]; ext; apply Complex.ext <;> simp <;> ring,
    by rw [cartesianIm_def, hconj]; ext; apply Complex.ext <;> simp <;> ring⟩

/-- On the diagonal, the real part of `X.cartesianRe j j` equals `(X j j).re`. -/
theorem re_diag_cartesianRe (X : Matrix n n ℂ) (j : n) :
    (X.cartesianRe j j).re = (X j j).re := by simp; ring

/-- For any unimodular scalar `z` (`‖z‖ = 1`), `((z • X).cartesianRe j j).re ≤ ‖X j j‖`. -/
theorem re_smul_diag_cartesianRe_le_norm {z : ℂ} (hz : ‖z‖ = 1) (X : Matrix n n ℂ) (j : n) :
    ((z • X).cartesianRe j j).re ≤ ‖X j j‖ := by
  rw [re_diag_cartesianRe, Matrix.smul_apply, smul_eq_mul]
  exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul]))

/-- A complex square matrix `X` is strictly dissipative in its imaginary part if `X.cartesianIm`
is positive definite. -/
def IsStrictlyDissipativeIm (X : Matrix n n ℂ) : Prop := X.cartesianIm.PosDef

/-- Definitional expansion of `Matrix.IsStrictlyDissipativeIm`. -/
theorem isStrictlyDissipativeIm_def (X : Matrix n n ℂ) :
    X.IsStrictlyDissipativeIm = X.cartesianIm.PosDef := by rfl

@[simp, grind =] theorem isStrictlyDissipativeIm_iff {X : Matrix n n ℂ} :
    X.IsStrictlyDissipativeIm ↔ X.cartesianIm.PosDef := by rfl

/-- A complex square matrix `X` is accretive-dissipative if both `X.cartesianRe` and
`X.cartesianIm` are positive definite. -/
def IsAccretiveDissipative (X : Matrix n n ℂ) : Prop :=
  X.cartesianRe.PosDef ∧ X.cartesianIm.PosDef

/-- Definitional expansion of `Matrix.IsAccretiveDissipative`. -/
theorem isAccretiveDissipative_def (X : Matrix n n ℂ) :
    X.IsAccretiveDissipative = (X.cartesianRe.PosDef ∧ X.cartesianIm.PosDef) := by rfl

@[simp, grind =] theorem isAccretiveDissipative_iff {X : Matrix n n ℂ} :
    X.IsAccretiveDissipative ↔ X.cartesianRe.PosDef ∧ X.cartesianIm.PosDef := by rfl

end CartesianAlgebraic

section CartesianOne

variable {n : Type*} [DecidableEq n]

@[simp] theorem cartesianRe_one : (1 : Matrix n n ℂ).cartesianRe = 1 := by
  ext i j; obtain rfl | hij := eq_or_ne i j
  · simp; norm_num
  · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]

@[simp] theorem cartesianIm_one : (1 : Matrix n n ℂ).cartesianIm = 0 := by
  ext i j; obtain rfl | hij := eq_or_ne i j
  · simp
  · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]

end CartesianOne

section CartesianFintype

variable {n : Type*} [Fintype n]

private lemma inner_self_complex (u : EuclideanSpace ℂ n) :
    ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl

end CartesianFintype

section CartesianEuclidean

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_conjTranspose_self_complex (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, Aᴴ.toEuclideanLin x⟫_ℂ = star ⟪x, A.toEuclideanLin x⟫_ℂ := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, RCLike.star_def,
    inner_conj_symm]

/-- Quadratic-form real-part projection: `⟪x, X.cartesianRe x⟫_ℂ = ((⟪x, X x⟫_ℂ).re : ℂ)`. -/
theorem inner_toEuclideanLin_cartesianRe (X : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, X.cartesianRe.toEuclideanLin x⟫_ℂ = ((⟪x, X.toEuclideanLin x⟫_ℂ).re : ℂ) := by
  have hadj := inner_conjTranspose_self_complex X x; set z : ℂ := ⟪x, X.toEuclideanLin x⟫_ℂ
  rw [cartesianRe_def, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    inner_smul_right, inner_add_right, hadj, Complex.star_def]
  apply Complex.ext <;> simp <;> ring

/-- Quadratic-form imaginary-part projection: `⟪x, X.cartesianIm x⟫_ℂ = ((⟪x, X x⟫_ℂ).im : ℂ)`. -/
theorem inner_toEuclideanLin_cartesianIm (X : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, X.cartesianIm.toEuclideanLin x⟫_ℂ = ((⟪x, X.toEuclideanLin x⟫_ℂ).im : ℂ) := by
  have hadj := inner_conjTranspose_self_complex X x; set z : ℂ := ⟪x, X.toEuclideanLin x⟫_ℂ
  rw [cartesianIm_def, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    inner_smul_right, inner_sub_right, hadj, Complex.star_def]
  apply Complex.ext <;> simp <;> ring

/-- The numerical radius of `X.cartesianRe` is bounded by the numerical radius of `X`. -/
theorem numericalRadius_cartesianRe_le (X : Matrix n n ℂ) :
    X.cartesianRe.numericalRadius ≤ X.numericalRadius :=
  (numericalRadius_le_iff X.numericalRadius_nonneg).mpr fun _ hz ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    rw [inner_toEuclideanLin_cartesianRe, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      (norm_le_numericalRadius_of_mem (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩))

/-- The numerical radius of `X.cartesianIm` is bounded by the numerical radius of `X`. -/
theorem numericalRadius_cartesianIm_le (X : Matrix n n ℂ) :
    X.cartesianIm.numericalRadius ≤ X.numericalRadius :=
  (numericalRadius_le_iff X.numericalRadius_nonneg).mpr fun _ hz ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    rw [inner_toEuclideanLin_cartesianIm, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans
      (norm_le_numericalRadius_of_mem (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩))

/-- `X.cartesianRe` is positive semidefinite if and only if `X` is accretive. -/
theorem posSemidef_cartesianRe_iff_isAccretive {X : Matrix n n ℂ} :
    X.cartesianRe.PosSemidef ↔ X.IsAccretive := by
  have hsmul : X.cartesianRe = (1 / 2 : ℝ) • (X + Xᴴ) := by rw [cartesianRe_def]; ext; simp; ring
  rw [hsmul, isAccretive_iff_posSemidef_add_conjTranspose]
  exact ⟨fun h ↦ by simpa [smul_smul] using h.smul (zero_le_two : (0 : ℝ) ≤ 2),
    fun h ↦ h.smul (by positivity : (0 : ℝ) ≤ 1 / 2)⟩

/-- `X.cartesianRe` is positive definite if and only if `X` is strictly accretive. -/
theorem posDef_cartesianRe_iff_isStrictlyAccretive {X : Matrix n n ℂ} :
    X.cartesianRe.PosDef ↔ X.IsStrictlyAccretive := by
  have hsmul : X.cartesianRe = (1 / 2 : ℝ) • (X + Xᴴ) := by rw [cartesianRe_def]; ext; simp; ring
  rw [hsmul, isStrictlyAccretive_iff_posDef_add_conjTranspose]
  exact ⟨fun h ↦ by simpa [smul_smul] using h.smul (zero_lt_two : (0 : ℝ) < 2),
    fun h ↦ h.smul (by positivity : (0 : ℝ) < 1 / 2)⟩

/-- `X` is strictly dissipative in its imaginary part iff `-Complex.I • X` is strictly accretive. -/
theorem isStrictlyDissipativeIm_iff_isStrictlyAccretive_neg_I_smul {X : Matrix n n ℂ} :
    X.IsStrictlyDissipativeIm ↔ (-Complex.I • X).IsStrictlyAccretive := by
  rw [isStrictlyDissipativeIm_iff, ← cartesianRe_neg_I_smul,
    posDef_cartesianRe_iff_isStrictlyAccretive]

end CartesianEuclidean

end Matrix

/-! ### Closed-Cone Right Sector and Sectorial / Rotationally Sectorial Matrices -/

namespace Complex

/-- The closed-cone right sector `{z : ℂ | 0 < z.re ∧ |z.im| ≤ Real.tan α * z.re}` of half-angle
`α` in the open right half-plane. -/
def rightClosedSector (α : ℝ) : Set ℂ := {z : ℂ | 0 < z.re ∧ |z.im| ≤ Real.tan α * z.re}

/-- Definitional expansion of `Complex.rightClosedSector`. -/
theorem rightClosedSector_def (α : ℝ) :
    rightClosedSector α = {z : ℂ | 0 < z.re ∧ |z.im| ≤ Real.tan α * z.re} := by rfl

@[simp, grind =] theorem mem_rightClosedSector_iff {α : ℝ} {z : ℂ} :
    z ∈ rightClosedSector α ↔ 0 < z.re ∧ |z.im| ≤ Real.tan α * z.re := by rfl

/-- Monotonicity of `Complex.rightClosedSector` on `[0, Real.pi / 2)`. -/
theorem rightClosedSector_mono {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂)
    (hα₂ : α₂ < Real.pi / 2) : rightClosedSector α₁ ⊆ rightClosedSector α₂ := fun _ hz ↦ by
  rw [mem_rightClosedSector_iff] at hz ⊢
  have htan : Real.tan α₁ ≤ Real.tan α₂ :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hα₁₂.trans_lt hα₂⟩
      ⟨by linarith [Real.pi_pos], hα₂⟩ hα₁₂
  exact ⟨hz.1, hz.2.trans (mul_le_mul_of_nonneg_right htan hz.1.le)⟩

end Complex

namespace Matrix

section SectorialCones

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex square matrix `X` is sectorial of half-angle `α` if its numerical range lies in
`Complex.rightClosedSector α`. -/
def IsSectorialIn (α : ℝ) (X : Matrix n n ℂ) : Prop :=
  X.numericalRange ⊆ Complex.rightClosedSector α

/-- Definitional expansion of `Matrix.IsSectorialIn`. -/
theorem isSectorialIn_def (α : ℝ) (X : Matrix n n ℂ) :
    X.IsSectorialIn α = (X.numericalRange ⊆ Complex.rightClosedSector α) := by rfl

@[simp, grind =] theorem isSectorialIn_iff {α : ℝ} {X : Matrix n n ℂ} :
    X.IsSectorialIn α ↔ X.numericalRange ⊆ Complex.rightClosedSector α := by rfl

/-- Monotonicity of `Matrix.IsSectorialIn` in the sectorial angle on `[0, Real.pi / 2)`. -/
theorem IsSectorialIn.mono {α₁ α₂ : ℝ} {X : Matrix n n ℂ} (hX : X.IsSectorialIn α₁)
    (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < Real.pi / 2) : X.IsSectorialIn α₂ :=
  hX.trans (Complex.rightClosedSector_mono hα₁ hα₁₂ hα₂)

private lemma unit_scale_inner (X : Matrix n n ℂ) {x : EuclideanSpace ℂ n} (hx : x ≠ 0) :
    ‖(‖x‖ : ℂ)⁻¹ • x‖ = 1 ∧ ⟪x, X.toEuclideanLin x⟫_ℂ =
      ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪(‖x‖ : ℂ)⁻¹ • x, X.toEuclideanLin ((‖x‖ : ℂ)⁻¹ • x)⟫_ℂ := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖(‖x‖ : ℂ)⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm,
      inv_mul_cancel₀ hnorm.ne']
  refine ⟨hu, ?_⟩
  conv_lhs => rw [(smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hnorm.ne') x).symm]
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← sq]

/-- Every sectorial matrix `X` has positive-definite Hermitian real part `X.cartesianRe`. -/
theorem IsSectorialIn.posDef_cartesianRe {α : ℝ} {X : Matrix n n ℂ} (hX : X.IsSectorialIn α) :
    X.cartesianRe.PosDef := by
  rw [posDef_cartesianRe_iff_isStrictlyAccretive, isStrictlyAccretive_iff]; intro x hx
  obtain ⟨hu, hscale⟩ := unit_scale_inner X hx
  have hmem := hX (mem_numericalRange_iff.mpr ⟨_, hu, rfl⟩)
  change 0 < (⟪x, X.toEuclideanLin x⟫_ℂ).re; rw [hscale, Complex.re_ofReal_mul]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) hmem.1

/-- Unitary similarity preserves `Matrix.IsSectorialIn`. -/
theorem isSectorialIn_conjTranspose_mul_mul_unitary {α : ℝ} {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {X : Matrix n n ℂ} :
    (Uᴴ * X * U).IsSectorialIn α ↔ X.IsSectorialIn α := by
  rw [isSectorialIn_iff, isSectorialIn_iff, numericalRange_conjTranspose_mul_mul_unitary hU X]

/-- A complex square matrix `X` is rotationally sectorial of half-angle `α` if `z • X` is sectorial
of half-angle `α` for some unimodular scalar `z ∈ ℂ` (`‖z‖ = 1`). -/
def IsRotSectorial (α : ℝ) (X : Matrix n n ℂ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ (z • X).IsSectorialIn α

/-- Definitional expansion of `Matrix.IsRotSectorial`. -/
theorem isRotSectorial_def (α : ℝ) (X : Matrix n n ℂ) :
    X.IsRotSectorial α = ∃ z : ℂ, ‖z‖ = 1 ∧ (z • X).IsSectorialIn α := by rfl

@[simp, grind =] theorem isRotSectorial_iff {α : ℝ} {X : Matrix n n ℂ} :
    X.IsRotSectorial α ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ (z • X).IsSectorialIn α := by rfl

/-- Every matrix sectorial in `Complex.rightClosedSector α` is rotationally sectorial of angle `α`.
-/
theorem IsSectorialIn.isRotSectorial {α : ℝ} {X : Matrix n n ℂ} (hX : X.IsSectorialIn α) :
    X.IsRotSectorial α := ⟨1, norm_one, by simpa using hX⟩

/-- Monotonicity of `Matrix.IsRotSectorial` in the sectorial angle on `[0, Real.pi / 2)`. -/
theorem IsRotSectorial.mono {α₁ α₂ : ℝ} {X : Matrix n n ℂ} (hX : X.IsRotSectorial α₁)
    (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < Real.pi / 2) : X.IsRotSectorial α₂ := by
  rcases hX with ⟨z, hz, hsec⟩; exact ⟨z, hz, hsec.mono hα₁ hα₁₂ hα₂⟩

/-- Unimodular scalar multiplication preserves `Matrix.IsRotSectorial`. -/
theorem isRotSectorial_smul_of_norm_eq_one {α : ℝ} {w : ℂ} (hw : ‖w‖ = 1) {X : Matrix n n ℂ} :
    (w • X).IsRotSectorial α ↔ X.IsRotSectorial α := by
  refine ⟨fun ⟨z, hz, hsec⟩ ↦ ⟨z * w, by rw [norm_mul, hz, hw, mul_one], by rwa [← smul_smul]⟩,
    fun ⟨z, hz, hsec⟩ ↦ ?_⟩
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  exact ⟨z * w⁻¹, by rw [norm_mul, norm_inv, hz, hw, inv_one, mul_one],
    by rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hw0, mul_one]⟩

/-- Unitary similarity preserves `Matrix.IsRotSectorial`. -/
theorem isRotSectorial_conjTranspose_mul_mul_unitary {α : ℝ} {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {X : Matrix n n ℂ} :
    (Uᴴ * X * U).IsRotSectorial α ↔ X.IsRotSectorial α := by
  have hmul (z : ℂ) : z • (Uᴴ * X * U) = Uᴴ * (z • X) * U := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨fun ⟨z, hz, hsec⟩ ↦ ⟨z, hz, (isSectorialIn_conjTranspose_mul_mul_unitary hU).mp
    (hmul z ▸ hsec)⟩, fun ⟨z, hz, hsec⟩ ↦ ⟨z, hz, hmul z ▸
      (isSectorialIn_conjTranspose_mul_mul_unitary hU).mpr hsec⟩⟩

private lemma exp_neg_pi_div_four_eq : Complex.exp (-Real.pi * Complex.I / 4) =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show -Real.pi * Complex.I / 4 = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

private lemma norm_exp_neg_pi_div_four : ‖Complex.exp (-Real.pi * Complex.I / 4)‖ = 1 := by
  rw [show -Real.pi * Complex.I / 4 = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma re_im_exp_neg_pi_div_four_mul (w : ℂ) :
    (Complex.exp (-Real.pi * Complex.I / 4) * w).re = (Real.sqrt 2 / 2) * (w.re + w.im) ∧
      (Complex.exp (-Real.pi * Complex.I / 4) * w).im = (Real.sqrt 2 / 2) * (w.im - w.re) := by
  rw [exp_neg_pi_div_four_eq]; constructor <;> simp <;> ring

/-- Sharp interior characterization of accretive-dissipative matrices: `X` is accretive-dissipative
if and only if every `z` in the numerical range of `Complex.exp (-Real.pi * Complex.I / 4) • X`
satisfies `0 < z.re` and `|z.im| < z.re`. -/
theorem isAccretiveDissipative_iff_forall_mem_numericalRange_exp_neg_pi_div_four
    {X : Matrix n n ℂ} :
    X.IsAccretiveDissipative ↔
      ∀ z ∈ (Complex.exp (-Real.pi * Complex.I / 4) • X).numericalRange,
        0 < z.re ∧ |z.im| < z.re := by
  have hs : 0 < Real.sqrt 2 / 2 := by positivity
  rw [isAccretiveDissipative_iff, posDef_cartesianRe_iff_isStrictlyAccretive,
    ← isStrictlyDissipativeIm_iff, isStrictlyDissipativeIm_iff_isStrictlyAccretive_neg_I_smul,
    isStrictlyAccretive_iff, isStrictlyAccretive_iff]
  have him_re (x : EuclideanSpace ℂ n) :
      RCLike.re ⟪x, (-Complex.I • X).toEuclideanLin x⟫_ℂ = (⟪x, X.toEuclideanLin x⟫_ℂ).im := by
    rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    change (-Complex.I * ⟪x, X.toEuclideanLin x⟫_ℂ).re = _; simp
  have hback (h : ∀ z ∈ (Complex.exp (-Real.pi * Complex.I / 4) • X).numericalRange,
      0 < z.re ∧ |z.im| < z.re) {x : EuclideanSpace ℂ n} (hx : x ≠ 0) :
      0 < (⟪x, X.toEuclideanLin x⟫_ℂ).re ∧ 0 < (⟪x, X.toEuclideanLin x⟫_ℂ).im := by
    obtain ⟨hu, hscale⟩ := unit_scale_inner X hx
    set w : ℂ := ⟪(‖x‖ : ℂ)⁻¹ • x, X.toEuclideanLin ((‖x‖ : ℂ)⁻¹ • x)⟫_ℂ
    have hmem : Complex.exp (-Real.pi * Complex.I / 4) * w ∈
        (Complex.exp (-Real.pi * Complex.I / 4) • X).numericalRange := by
      rw [numericalRange_smul]; exact ⟨w, mem_numericalRange_iff.mpr ⟨_, hu, rfl⟩, rfl⟩
    obtain ⟨hre, him⟩ := re_im_exp_neg_pi_div_four_mul w
    have hlt := (h _ hmem).2; rw [hre, him, abs_mul, abs_of_pos hs] at hlt
    have habs := abs_lt.mp (lt_of_mul_lt_mul_left hlt hs.le)
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [hscale, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨mul_pos hpos (by linarith [habs.2]), mul_pos hpos (by linarith [habs.1])⟩
  refine ⟨fun ⟨hRe, hIm⟩ z hz ↦ ?_,
    fun h ↦ ⟨fun x hx ↦ (hback h hx).1, fun x hx ↦ him_re x ▸ (hback h hx).2⟩⟩
  rw [numericalRange_smul] at hz; obtain ⟨_, hw, rfl⟩ := hz
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hw
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hw_re : 0 < (⟪x, X.toEuclideanLin x⟫_ℂ).re := hRe x hx0
  have hw_im : 0 < (⟪x, X.toEuclideanLin x⟫_ℂ).im := by simpa only [him_re] using hIm x hx0
  obtain ⟨hre, him⟩ := re_im_exp_neg_pi_div_four_mul ⟪x, X.toEuclideanLin x⟫_ℂ
  rw [hre, him, abs_mul, abs_of_pos hs]
  exact ⟨mul_pos hs (by linarith),
    mul_lt_mul_of_pos_left (abs_lt.mpr ⟨by linarith, by linarith⟩) hs⟩

/-- Rotating an accretive-dissipative matrix `X` by `Complex.exp (-Real.pi * Complex.I / 4)` yields
a matrix sectorial in `Complex.rightClosedSector (Real.pi / 4)`. -/
theorem IsAccretiveDissipative.isSectorialIn_exp_neg_pi_div_four {X : Matrix n n ℂ}
    (hX : X.IsAccretiveDissipative) :
    (Complex.exp (-Real.pi * Complex.I / 4) • X).IsSectorialIn (Real.pi / 4) := fun z hz ↦ by
  obtain ⟨hre, him⟩ :=
    isAccretiveDissipative_iff_forall_mem_numericalRange_exp_neg_pi_div_four.mp hX z hz
  rw [Complex.mem_rightClosedSector_iff, Real.tan_pi_div_four, one_mul]; exact ⟨hre, him.le⟩

/-- Every accretive-dissipative matrix is rotationally sectorial of half-angle `Real.pi / 4`. -/
theorem IsAccretiveDissipative.isRotSectorial_pi_div_four {X : Matrix n n ℂ}
    (hX : X.IsAccretiveDissipative) : X.IsRotSectorial (Real.pi / 4) :=
  ⟨Complex.exp (-Real.pi * Complex.I / 4), norm_exp_neg_pi_div_four,
    hX.isSectorialIn_exp_neg_pi_div_four⟩

/-- Positive non-vacuity witness on `Fin 2`: there exists a non-scalar `2 × 2` complex matrix
satisfying `Matrix.IsAccretiveDissipative`. -/
theorem exists_isAccretiveDissipative_fin_two :
    ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.IsAccretiveDissipative ∧ ∀ c : ℂ, X ≠ c • 1 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2]
  let K : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 1]
  have hH_pd : H.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hK_pd : K.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  obtain ⟨hRe, hIm⟩ := eq_cartesianRe_and_eq_cartesianIm_of_isHermitian hH_pd.1 hK_pd.1 rfl
  refine ⟨H + Complex.I • K, ⟨hRe ▸ hH_pd, hIm ▸ hK_pd⟩, fun c hc ↦ ?_⟩
  have h00 := congrFun (congrFun hc 0) 0; have h11 := congrFun (congrFun hc 1) 1
  simp only [H, K, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
  have hre := congrArg Complex.re (h00.trans h11.symm); norm_num at hre

/-- Boundary sharpness witness on `Fin 2`: `Complex.exp (-Real.pi * Complex.I / 4) • 1` is
sectorial of half-angle `Real.pi / 4`, whereas `1 : Matrix (Fin 2) (Fin 2) ℂ` is not
accretive-dissipative because its imaginary part vanishes. -/
theorem isSectorialIn_one_fin_two_and_not_isAccretiveDissipative :
    (Complex.exp (-Real.pi * Complex.I / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsSectorialIn
      (Real.pi / 4) ∧ ¬ (1 : Matrix (Fin 2) (Fin 2) ℂ).IsAccretiveDissipative := by
  refine ⟨fun z hz ↦ ?_, fun hAD ↦ ?_⟩
  · rw [numericalRange_smul] at hz; obtain ⟨_, hw, rfl⟩ := hz
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hw
    have hxx : ⟪x, (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin x⟫_ℂ = 1 := by
      rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_self_complex, hx, one_pow]
      push_cast; rfl
    dsimp only; rw [hxx, mul_one, exp_neg_pi_div_four_eq, Complex.mem_rightClosedSector_iff,
      Real.tan_pi_div_four, one_mul]
    have hs : 0 < Real.sqrt 2 / 2 := by positivity
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
      add_zero, zero_sub, abs_neg, abs_of_pos hs]
    exact ⟨hs, le_rfl⟩
  · have hK : (0 : Matrix (Fin 2) (Fin 2) ℂ).PosDef := by simpa using hAD.2
    have hdiag := hK.diag_pos (i := (0 : Fin 2)); simp at hdiag

end SectorialCones

/-! ### Block Positivity, Block Operator-Norm Lemma, and Sectorial Bounds -/

section SectorialBlockBounds

open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_toEuclideanLin_eq_dotProduct_complex (A : Matrix n n ℂ)
    (x y : EuclideanSpace ℂ n) : ⟪x, A.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma re_inner_le_l2_opNorm_mul_sq (A : Matrix n n ℂ) (u : EuclideanSpace ℂ n) :
    (⟪u, A.toEuclideanLin u⟫_ℂ).re ≤ ‖A‖ * ‖u‖ ^ 2 := by
  have h1 : (⟪u, A.toEuclideanLin u⟫_ℂ).re ≤ ‖u‖ * ‖A.toEuclideanLin u‖ :=
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_inner_le_norm _ _)
  have h2 : ‖A.toEuclideanLin u‖ ≤ ‖A‖ * ‖u‖ := by
    simpa only [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
      (toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm u
  calc (⟪u, A.toEuclideanLin u⟫_ℂ).re ≤ ‖u‖ * (‖A‖ * ‖u‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg u))
    _ = ‖A‖ * ‖u‖ ^ 2 := by ring

private lemma sqrt_cartesianRe_props {X : Matrix n n ℂ} (hX : X.cartesianRe.PosDef) :
    (CFC.sqrt X.cartesianRe).IsHermitian ∧
      CFC.sqrt X.cartesianRe * CFC.sqrt X.cartesianRe = X.cartesianRe ∧
      IsUnit (CFC.sqrt X.cartesianRe) ∧
      ((CFC.sqrt X.cartesianRe)⁻¹ * X.cartesianIm * (CFC.sqrt X.cartesianRe)⁻¹).IsHermitian ∧
      (CFC.sqrt X.cartesianRe)ᴴ *
        ((CFC.sqrt X.cartesianRe)⁻¹ * X.cartesianIm * (CFC.sqrt X.cartesianRe)⁻¹) *
        CFC.sqrt X.cartesianRe = X.cartesianIm := by
  let S : Matrix n n ℂ := CFC.sqrt X.cartesianRe
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hS_sq : S * S = X.cartesianRe := CFC.sqrt_mul_sqrt_self X.cartesianRe hX.posSemidef.nonneg
  have hS_unit : IsUnit S := hX.isStrictlyPositive.isUnit_cfcSqrt X.cartesianRe
  let _ : Invertible S := hS_unit.invertible
  have hSinv_herm : S⁻¹.IsHermitian := by rw [IsHermitian, conjTranspose_nonsing_inv, hS_herm.eq]
  refine ⟨hS_herm, hS_sq, hS_unit, by
    simpa only [hSinv_herm.eq] using
      isHermitian_conjTranspose_mul_mul S⁻¹ X.isHermitian_cartesianIm, ?_⟩
  rw [hS_herm.eq]; calc S * (S⁻¹ * X.cartesianIm * S⁻¹) * S
      = (S * S⁻¹) * X.cartesianIm * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
    _ = X.cartesianIm := by
      rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.one_mul,
        Matrix.mul_one]

private lemma quad_sqrt_cartesianRe {X : Matrix n n ℂ} (hX : X.cartesianRe.PosDef)
    (x : EuclideanSpace ℂ n) :
    ‖(CFC.sqrt X.cartesianRe).toEuclideanLin x‖ ^ 2 = (⟪x, X.toEuclideanLin x⟫_ℂ).re ∧
      ((⟪x, X.toEuclideanLin x⟫_ℂ).im : ℂ) =
        ⟪(CFC.sqrt X.cartesianRe).toEuclideanLin x,
          ((CFC.sqrt X.cartesianRe)⁻¹ * X.cartesianIm * (CFC.sqrt X.cartesianRe)⁻¹).toEuclideanLin
            ((CFC.sqrt X.cartesianRe).toEuclideanLin x)⟫_ℂ := by
  have hprops := sqrt_cartesianRe_props hX
  set S : Matrix n n ℂ := CFC.sqrt X.cartesianRe
  set B : Matrix n n ℂ := S⁻¹ * X.cartesianIm * S⁻¹
  obtain ⟨hS_herm, hS_sq, _, _, hSBS⟩ := hprops
  have hid : Sᴴ * (1 : Matrix n n ℂ) * S = X.cartesianRe := by
    rw [hS_herm.eq, Matrix.mul_one, hS_sq]
  have h1 : ⟪S.toEuclideanLin x, S.toEuclideanLin x⟫_ℂ = ((⟪x, X.toEuclideanLin x⟫_ℂ).re : ℂ) := by
    calc ⟪S.toEuclideanLin x, S.toEuclideanLin x⟫_ℂ
        = ⟪S.toEuclideanLin x, (1 : Matrix n n ℂ).toEuclideanLin (S.toEuclideanLin x)⟫_ℂ := by
          simp [toEuclideanLin]
      _ = ⟪x, X.cartesianRe.toEuclideanLin x⟫_ℂ := by
          rw [S.inner_toEuclideanLin_toEuclideanLin 1 x, hid]
      _ = ((⟪x, X.toEuclideanLin x⟫_ℂ).re : ℂ) := X.inner_toEuclideanLin_cartesianRe x
  rw [inner_self_complex] at h1
  exact ⟨Complex.ofReal_injective h1, by
    rw [← X.inner_toEuclideanLin_cartesianIm x, ← hSBS,
      ← S.inner_toEuclideanLin_toEuclideanLin B x]⟩

private lemma l2_opNorm_sqrt_cartesianRe_inv_mul_cartesianIm_le_tan {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : α < Real.pi / 2) {T : Matrix n n ℂ} (hH_pd : T.cartesianRe.PosDef)
    (hT : T.IsSectorialIn α) :
    ‖(CFC.sqrt T.cartesianRe)⁻¹ * T.cartesianIm * (CFC.sqrt T.cartesianRe)⁻¹‖ ≤ Real.tan α := by
  have htan_nn : 0 ≤ Real.tan α := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₀ hα.le
  set S : Matrix n n ℂ := CFC.sqrt T.cartesianRe
  set A : Matrix n n ℂ := S⁻¹ * T.cartesianIm * S⁻¹
  obtain ⟨_, _, hS_unit, hA_herm, _⟩ := sqrt_cartesianRe_props hH_pd
  let _ : Invertible S := hS_unit.invertible
  rw [← hA_herm.numericalRadius_eq_l2_opNorm]
  refine (numericalRadius_le_iff htan_nn).mpr fun w hw ↦ ?_
  obtain ⟨y, hy, rfl⟩ := mem_numericalRange_iff.mp hw
  let x : EuclideanSpace ℂ n := S⁻¹.toEuclideanLin y
  have hSx : S.toEuclideanLin x = y := by
    simpa only [x, toEuclideanLin, toLpLin_mul_same, toLpLin_one, LinearMap.comp_apply,
      LinearMap.id_apply] using
      congrArg (fun M : Matrix n n ℂ ↦ M.toEuclideanLin y) (Matrix.mul_inv_of_invertible S)
  have hx0 : x ≠ 0 := fun hx_zero ↦ by rw [hx_zero, map_zero] at hSx; simp [← hSx] at hy
  obtain ⟨hq_re, hq_im⟩ := quad_sqrt_cartesianRe hH_pd x; rw [hSx] at hq_re hq_im
  have hre1 : (⟪x, T.toEuclideanLin x⟫_ℂ).re = 1 := by rw [← hq_re, hy, one_pow]
  obtain ⟨hu, hscale⟩ := unit_scale_inner T hx0
  set z : ℂ := ⟪(‖x‖ : ℂ)⁻¹ • x, T.toEuclideanLin ((‖x‖ : ℂ)⁻¹ • x)⟫_ℂ
  have hz : z ∈ Complex.rightClosedSector α := hT (mem_numericalRange_iff.mpr ⟨_, hu, rfl⟩)
  have hz_re : ‖x‖ ^ 2 * z.re = 1 := by rwa [hscale, Complex.re_ofReal_mul] at hre1
  rw [← hq_im, show (⟪x, T.toEuclideanLin x⟫_ℂ).im = ‖x‖ ^ 2 * z.im by
    rw [hscale, Complex.im_ofReal_mul], Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  calc ‖x‖ ^ 2 * |z.im| ≤ ‖x‖ ^ 2 * (Real.tan α * z.re) :=
        mul_le_mul_of_nonneg_left hz.2 (sq_nonneg _)
    _ = Real.tan α := by rw [← mul_assoc, mul_comm (‖x‖ ^ 2), mul_assoc, hz_re, mul_one]

/-- If the `2 × 2` block matrix `Matrix.fromBlocks P Z Zᴴ P` is positive semidefinite, then
`‖Z‖ ≤ ‖P‖` in the Euclidean `ℓ²` operator norm (without requiring `P` to be invertible). -/
theorem l2_opNorm_le_of_posSemidef_fromBlocks {P Z : Matrix n n ℂ}
    (h : (Matrix.fromBlocks P Z Zᴴ P).PosSemidef) : ‖Z‖ ≤ ‖P‖ := by
  rw [l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun y ↦ ?_
  change ‖Z.toEuclideanLin y‖ ≤ ‖P‖ * ‖y‖; set x : EuclideanSpace ℂ n := Z.toEuclideanLin y
  rcases eq_or_ne x 0 with hx0 | hx0
  · simp [hx0, mul_nonneg (norm_nonneg P) (norm_nonneg y)]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun hy ↦ hx0 (by simp [x, hy])
    let c : ℝ := ‖y‖ / ‖x‖; let v : EuclideanSpace ℂ n := (c : ℂ) • x
    have hv_norm : ‖v‖ = ‖y‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hy_pos hx_pos),
        div_mul_cancel₀ _ hx_pos.ne']
    have hvZy : ⟪v, Z.toEuclideanLin y⟫_ℂ = ((‖y‖ * ‖x‖ : ℝ) : ℂ) := by
      change ⟪(c : ℂ) • x, x⟫_ℂ = _
      rw [inner_smul_left, Complex.conj_ofReal, inner_self_complex, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by dsimp only [c]; field_simp [hx_pos.ne'])
    have hyZhv : ⟪y, Zᴴ.toEuclideanLin v⟫_ℂ = ((‖y‖ * ‖x‖ : ℝ) : ℂ) := by
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        ← inner_conj_symm, hvZy, Complex.conj_ofReal]
    have htest := h.dotProduct_mulVec_nonneg (Sum.elim (-v.ofLp) y.ofLp)
    have helim (u₁ u₂ w₁ w₂ : n → ℂ) :
        star (Sum.elim u₁ u₂) ⬝ᵥ Sum.elim w₁ w₂ = star u₁ ⬝ᵥ w₁ + star u₂ ⬝ᵥ w₂ := by
      simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, helim, dotProduct_add,
      dotProduct_add, star_neg, neg_dotProduct, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg,
      Matrix.mulVec_neg, dotProduct_neg, neg_neg,
      ← inner_toEuclideanLin_eq_dotProduct_complex P v v,
      ← inner_toEuclideanLin_eq_dotProduct_complex Z v y,
      ← inner_toEuclideanLin_eq_dotProduct_complex Zᴴ y v,
      ← inner_toEuclideanLin_eq_dotProduct_complex P y y, hvZy, hyZhv] at htest
    have hre : 0 ≤ (⟪v, P.toEuclideanLin v⟫_ℂ).re - (‖y‖ * ‖x‖) +
        (-(‖y‖ * ‖x‖) + (⟪y, P.toEuclideanLin y⟫_ℂ).re) := by
      simpa [sub_eq_add_neg] using (RCLike.nonneg_iff.mp htest).1
    have hvP : (⟪v, P.toEuclideanLin v⟫_ℂ).re ≤ ‖P‖ * ‖y‖ ^ 2 := by
      simpa only [hv_norm] using re_inner_le_l2_opNorm_mul_sq P v
    have hyP := re_inner_le_l2_opNorm_mul_sq P y; nlinarith

/-- Block positivity characterization for sectorial matrices: if `0 ≤ α < Real.pi / 2` and `T` is
sectorial of half-angle `α`, then the `2 × 2` block matrix with diagonal blocks
`((Real.cos α)⁻¹ : ℝ) • T.cartesianRe` and off-diagonal blocks `T`, `Tᴴ` is positive semidefinite.
-/
theorem IsSectorialIn.posSemidef_fromBlocks_sec {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {T : Matrix n n ℂ} (hT : T.IsSectorialIn α) :
    (Matrix.fromBlocks (((Real.cos α)⁻¹ : ℝ) • T.cartesianRe) T
      Tᴴ (((Real.cos α)⁻¹ : ℝ) • T.cartesianRe)).PosSemidef := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have hH_pd : T.cartesianRe.PosDef := hT.posDef_cartesianRe
  let P : Matrix n n ℂ := ((Real.cos α)⁻¹ : ℝ) • T.cartesianRe
  have hP_pd : P.PosDef := hH_pd.smul (inv_pos.mpr hcos)
  let _ : Invertible P := hP_pd.isUnit.invertible; rw [hP_pd.fromBlocks₁₁ T P]
  have hprops := sqrt_cartesianRe_props hH_pd
  set S : Matrix n n ℂ := CFC.sqrt T.cartesianRe
  set A : Matrix n n ℂ := S⁻¹ * T.cartesianIm * S⁻¹
  obtain ⟨hS_herm, hS_sq, hS_unit, hA_herm, hSAS⟩ := hprops
  let _ : Invertible S := hS_unit.invertible
  have hT_eq : T = S * (1 + Complex.I • A) * S := by
    calc T = T.cartesianRe + Complex.I • T.cartesianIm := T.cartesianRe_add_I_smul_cartesianIm.symm
      _ = S * 1 * S + Complex.I • (S * A * S) := by rw [Matrix.mul_one, hS_sq, ← hSAS, hS_herm.eq]
      _ = S * (1 + Complex.I • A) * S := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hTh_eq : Tᴴ = S * (1 - Complex.I • A) * S := by
    rw [hT_eq, conjTranspose_mul, conjTranspose_mul, hS_herm.eq, conjTranspose_add,
      conjTranspose_one, conjTranspose_smul, hA_herm.eq, Complex.star_def, Complex.conj_I,
      neg_smul, ← sub_eq_add_neg, Matrix.mul_assoc]
  have hPinv : P⁻¹ = (Real.cos α : ℝ) • (S⁻¹ * S⁻¹) := inv_eq_right_inv (by
    calc (((Real.cos α)⁻¹ : ℝ) • T.cartesianRe) * ((Real.cos α : ℝ) • (S⁻¹ * S⁻¹))
        = ((Real.cos α)⁻¹ * Real.cos α) • (S * (S * S⁻¹) * S⁻¹) := by
          rw [← hS_sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [inv_mul_cancel₀ hcos.ne', one_smul, Matrix.mul_inv_of_invertible, Matrix.mul_one,
            Matrix.mul_inv_of_invertible])
  have hquad_prod : (1 - Complex.I • A) * (1 + Complex.I • A) = 1 + A * A := by
    have hI2 : Complex.I • (Complex.I • (A * A)) = -(A * A) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hI2]; abel
  have hschur : P - Tᴴ * P⁻¹ * T =
      Sᴴ * ((Real.cos α : ℝ) • ((Real.tan α ^ 2 : ℝ) • (1 : Matrix n n ℂ) - A * A)) * S := by
    have htrig : (Real.cos α)⁻¹ - Real.cos α = Real.cos α * Real.tan α ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      have hsc := Real.sin_sq_add_cos_sq α; field_simp [hcos.ne']; linarith
    have hprod : Tᴴ * P⁻¹ * T = (Real.cos α : ℝ) • (S * (1 + A * A) * S) := by
      rw [hTh_eq, hPinv, hT_eq]; simp only [Matrix.mul_smul, Matrix.smul_mul]; congr 1
      calc S * (1 - Complex.I • A) * S * (S⁻¹ * S⁻¹) * (S * (1 + Complex.I • A) * S)
          = S * ((1 - Complex.I • A) * ((S * S⁻¹) * (S⁻¹ * S)) * (1 + Complex.I • A)) * S := by
            simp only [Matrix.mul_assoc]
        _ = S * (1 + A * A) * S := by
            rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.mul_one,
              Matrix.mul_one, hquad_prod]
    rw [hprod, hS_herm.eq]
    calc ((Real.cos α)⁻¹ : ℝ) • T.cartesianRe - (Real.cos α : ℝ) • (S * (1 + A * A) * S)
        = S * (((Real.cos α)⁻¹ : ℝ) • (1 : Matrix n n ℂ) - (Real.cos α : ℝ) • (1 + A * A)) * S := by
          rw [← hS_sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      _ = S * ((Real.cos α : ℝ) • ((Real.tan α ^ 2 : ℝ) • (1 : Matrix n n ℂ) - A * A)) * S := by
          congr 2; rw [smul_add, sub_add_eq_sub_sub, ← sub_smul, htrig, smul_sub, smul_smul]
  have hAnorm : ‖A‖ ≤ Real.tan α :=
    l2_opNorm_sqrt_cartesianRe_inv_mul_cartesianIm_le_tan hα₀ hα hH_pd hT
  let t : ℝ := Real.tan α
  have hsmul1 : (t ^ 2 : ℝ) • (1 : Matrix n n ℂ) = ((t ^ 2 : ℝ) : ℂ) • 1 := by ext; simp
  have hmid_psd : ((t ^ 2 : ℝ) • (1 : Matrix n n ℂ) - A * A).PosSemidef := by
    have hmid_herm : ((t ^ 2 : ℝ) • (1 : Matrix n n ℂ) - A * A).IsHermitian := by
      rw [IsHermitian, hsmul1, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        conjTranspose_mul, hA_herm.eq, Complex.star_def, Complex.conj_ofReal]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hmid_herm fun v ↦ ?_
    let y : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hAy_le : ‖A.toEuclideanLin y‖ ≤ t * ‖y‖ :=
      ((toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm y).trans
        (by simpa only [l2_opNorm_toEuclideanCLM] using
          mul_le_mul_of_nonneg_right hAnorm (norm_nonneg y))
    have hsq_le : ‖A.toEuclideanLin y‖ ^ 2 ≤ t ^ 2 * ‖y‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hAy_le 2
    have hdot1 : star v ⬝ᵥ ((t ^ 2 : ℝ) • (1 : Matrix n n ℂ)) *ᵥ v =
        ((t ^ 2 * ‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_toEuclideanLin_eq_dotProduct_complex _ y y, hsmul1, map_smul, toEuclideanLin,
        toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, inner_self_complex,
        ← Complex.ofReal_mul]
    have hdot2 : star v ⬝ᵥ (A * A) *ᵥ v = ((‖A.toEuclideanLin y‖ ^ 2 : ℝ) : ℂ) := by
      have hAA : A * A = Aᴴ * 1 * A := by rw [hA_herm.eq, Matrix.mul_one]
      rw [← inner_toEuclideanLin_eq_dotProduct_complex _ y y, hAA,
        ← A.inner_toEuclideanLin_toEuclideanLin 1 y, toEuclideanLin, toLpLin_one,
        LinearMap.id_apply, inner_self_complex]
    rw [Matrix.sub_mulVec, dotProduct_sub, hdot1, hdot2, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr hsq_le)
  rw [hschur]; exact (hmid_psd.smul hcos.le).conjTranspose_mul_mul_same S

/-- Secant operator-norm bound for sectorial matrices: if `0 ≤ α < Real.pi / 2` and `X` is
sectorial of half-angle `α`, then `‖X‖ ≤ (Real.cos α)⁻¹ * ‖X.cartesianRe‖`. -/
theorem IsSectorialIn.l2_opNorm_le_sec_mul_cartesianRe {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : α < Real.pi / 2) {X : Matrix n n ℂ} (hX : X.IsSectorialIn α) :
    ‖X‖ ≤ (Real.cos α)⁻¹ * ‖X.cartesianRe‖ := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have hle := l2_opNorm_le_of_posSemidef_fromBlocks (hX.posSemidef_fromBlocks_sec hα₀ hα)
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcos)] at hle

/-- Tangent numerical-radius bound for sectorial matrices: if `0 ≤ α < Real.pi / 2` and `X` is
sectorial of half-angle `α`, then
`X.cartesianIm.numericalRadius ≤ Real.tan α * X.cartesianRe.numericalRadius`. -/
theorem IsSectorialIn.numericalRadius_cartesianIm_le_tan_mul_cartesianRe {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : α < Real.pi / 2) {X : Matrix n n ℂ} (hX : X.IsSectorialIn α) :
    X.cartesianIm.numericalRadius ≤ Real.tan α * X.cartesianRe.numericalRadius := by
  have htan : 0 ≤ Real.tan α := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₀ hα.le
  refine (numericalRadius_le_iff (mul_nonneg htan X.cartesianRe.numericalRadius_nonneg)).mpr
    fun w hw ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hw
  have hz := hX (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)
  have hRe_le : (⟪x, X.toEuclideanLin x⟫_ℂ).re ≤ X.cartesianRe.numericalRadius := by
    have hnorm := norm_le_numericalRadius_of_mem
      (mem_numericalRange_iff.mpr ⟨x, hx, X.inner_toEuclideanLin_cartesianRe x⟩)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz.1] at hnorm
  rw [X.inner_toEuclideanLin_cartesianIm x, Complex.norm_real, Real.norm_eq_abs]
  exact hz.2.trans (mul_le_mul_of_nonneg_left hRe_le htan)

end SectorialBlockBounds

/-! ### Matrix Spectral Radius and the Arlinskii-Popov Sectorial Angle -/

section MatSpectralRadiusDecidable

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_le_toReal_spectralRadius {M : Matrix n n ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) (htop : spectralRadius ℂ M < ⊤) :
    ‖μ‖ ≤ (spectralRadius ℂ M).toReal := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
    rw [spectralRadius_eq_of_unital]; exact le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
  simpa only [ENNReal.coe_toReal, coe_nnNorm] using ENNReal.toReal_mono htop.ne hle

end MatSpectralRadiusDecidable

section MatSpectralRadiusBasic

variable {n : Type*} [Fintype n]

/-- The real-valued spectral radius `(spectralRadius ℂ M).toReal` of a complex square matrix `M`. -/
def matSpectralRadius (M : Matrix n n ℂ) : ℝ := (spectralRadius ℂ M).toReal

/-- Definitional expansion of `Matrix.matSpectralRadius`. -/
theorem matSpectralRadius_def (M : Matrix n n ℂ) :
    M.matSpectralRadius = (spectralRadius ℂ M).toReal := by rfl

/-- For every finite-dimensional complex matrix `M`, `spectralRadius ℂ M < ⊤`. -/
theorem spectralRadius_lt_top (M : Matrix n n ℂ) : spectralRadius ℂ M < ⊤ := by
  classical
  have hbound : spectralRadius ℂ M ≤ ((‖M‖₊ * ‖(1 : Matrix n n ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    exact iSup₂_le fun k hk ↦ by exact_mod_cast spectrum.norm_le_norm_mul_of_mem hk
  exact hbound.trans_lt ENNReal.coe_lt_top

/-- The real-valued matrix spectral radius `M.matSpectralRadius` is nonnegative. -/
theorem matSpectralRadius_nonneg (M : Matrix n n ℂ) : 0 ≤ M.matSpectralRadius :=
  ENNReal.toReal_nonneg

@[simp, grind =] theorem ofReal_matSpectralRadius (M : Matrix n n ℂ) :
    ENNReal.ofReal M.matSpectralRadius = spectralRadius ℂ M :=
  ENNReal.ofReal_toReal (spectralRadius_lt_top M).ne

@[simp] theorem matSpectralRadius_zero : (0 : Matrix n n ℂ).matSpectralRadius = 0 := by
  simp [matSpectralRadius]

@[simp] theorem matSpectralRadius_neg (M : Matrix n n ℂ) :
    (-M).matSpectralRadius = M.matSpectralRadius := by
  classical
  have hspec : spectralRadius ℂ (-M) = spectralRadius ℂ M := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, ← spectrum.neg_eq]
    exact le_antisymm (iSup₂_le fun k hk ↦ le_iSup₂_of_le (-k) (Set.mem_neg.mp hk) (by simp))
      (iSup₂_le fun k hk ↦ le_iSup₂_of_le (-k) (Set.neg_mem_neg.mpr hk) (by simp))
  simp [matSpectralRadius, hspec]

/-- Every eigenvalue `μ` of `M` (`M *ᵥ v = μ • v` with `v ≠ 0`) satisfies
`‖μ‖ ≤ M.matSpectralRadius`. -/
theorem norm_le_matSpectralRadius_of_mulVec_eq_smul {M : Matrix n n ℂ} {v : n → ℂ} {μ : ℂ}
    (hMv : M *ᵥ v = μ • v) (hv : v ≠ 0) : ‖μ‖ ≤ M.matSpectralRadius := by
  classical
  refine norm_le_toReal_spectralRadius (fun hU ↦ hv ?_) (spectralRadius_lt_top M)
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] at hU
  refine mulVec_injective_of_isUnit hU ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, hMv, sub_self, mulVec_zero]

end MatSpectralRadiusBasic

section ArlinskiiPopov

open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every spectral value `μ ∈ spectrum ℂ M` satisfies `‖μ‖ ≤ M.matSpectralRadius`. -/
theorem norm_le_matSpectralRadius_of_mem_spectrum {M : Matrix n n ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) : ‖μ‖ ≤ M.matSpectralRadius :=
  norm_le_toReal_spectralRadius hμ (spectralRadius_lt_top M)

/-- For a Hermitian complex matrix `M`, the spectral radius equals the Euclidean operator norm:
`M.matSpectralRadius = ‖M‖`. -/
theorem isHermitian_matSpectralRadius_eq_l2_opNorm {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    M.matSpectralRadius = ‖M‖ := by
  have hsa : IsSelfAdjoint M := isHermitian_iff_isSelfAdjoint.mp hM
  rw [matSpectralRadius_def, hsa.spectralRadius_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]

/-- The Arlinskii-Popov accretive sectorial angle
`Real.arctan (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius` of a complex matrix `X`. -/
def accretiveSectorialAngle (X : Matrix n n ℂ) : ℝ :=
  Real.arctan (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius

/-- Definitional expansion of `Matrix.accretiveSectorialAngle`. -/
theorem accretiveSectorialAngle_def (X : Matrix n n ℂ) :
    X.accretiveSectorialAngle =
      Real.arctan (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius := by rfl

/-- The Arlinskii-Popov dissipative sectorial angle
`Real.arctan (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius` of a complex matrix `X`. -/
def dissipativeSectorialAngle (X : Matrix n n ℂ) : ℝ :=
  Real.arctan (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius

/-- Definitional expansion of `Matrix.dissipativeSectorialAngle`. -/
theorem dissipativeSectorialAngle_def (X : Matrix n n ℂ) :
    X.dissipativeSectorialAngle =
      Real.arctan (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius := by rfl

/-- `X.accretiveSectorialAngle` always lies in `[0, Real.pi / 2)`. -/
theorem accretiveSectorialAngle_mem_Ico (X : Matrix n n ℂ) :
    X.accretiveSectorialAngle ∈ Set.Ico 0 (Real.pi / 2) :=
  ⟨Real.arctan_nonneg.mpr (matSpectralRadius_nonneg _), Real.arctan_lt_pi_div_two _⟩

/-- `X.dissipativeSectorialAngle` always lies in `[0, Real.pi / 2)`. -/
theorem dissipativeSectorialAngle_mem_Ico (X : Matrix n n ℂ) :
    X.dissipativeSectorialAngle ∈ Set.Ico 0 (Real.pi / 2) :=
  ⟨Real.arctan_nonneg.mpr (matSpectralRadius_nonneg _), Real.arctan_lt_pi_div_two _⟩

@[simp] theorem tan_accretiveSectorialAngle (X : Matrix n n ℂ) :
    Real.tan X.accretiveSectorialAngle = (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius :=
  Real.tan_arctan _

@[simp] theorem tan_dissipativeSectorialAngle (X : Matrix n n ℂ) :
    Real.tan X.dissipativeSectorialAngle = (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius :=
  Real.tan_arctan _

/-- Secant identity for `Matrix.accretiveSectorialAngle`. -/
theorem cos_inv_accretiveSectorialAngle (X : Matrix n n ℂ) :
    (Real.cos X.accretiveSectorialAngle)⁻¹ =
      Real.sqrt (1 + (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius ^ 2) := by
  rw [accretiveSectorialAngle_def, Real.cos_arctan, one_div, inv_inv]

/-- Secant identity for `Matrix.dissipativeSectorialAngle`. -/
theorem cos_inv_dissipativeSectorialAngle (X : Matrix n n ℂ) :
    (Real.cos X.dissipativeSectorialAngle)⁻¹ =
      Real.sqrt (1 + (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius ^ 2) := by
  rw [dissipativeSectorialAngle_def, Real.cos_arctan, one_div, inv_inv]

/-- Rotating `X` by `-Complex.I` exchanges the accretive and dissipative sectorial angles. -/
theorem accretiveSectorialAngle_neg_I_smul (X : Matrix n n ℂ) :
    (-Complex.I • X).accretiveSectorialAngle = X.dissipativeSectorialAngle := by
  rw [accretiveSectorialAngle_def, dissipativeSectorialAngle_def, cartesianRe_neg_I_smul,
    cartesianIm_neg_I_smul, Matrix.mul_neg, matSpectralRadius_neg]

/-- When `X.cartesianRe` is positive definite, the spectral radius of
`X.cartesianRe⁻¹ * X.cartesianIm` coincides with the Euclidean operator norm of the Hermitian
sandwich `(CFC.sqrt X.cartesianRe)⁻¹ * X.cartesianIm * (CFC.sqrt X.cartesianRe)⁻¹`. -/
theorem PosDef.matSpectralRadius_cartesianRe_inv_mul_cartesianIm {X : Matrix n n ℂ}
    (hX : X.cartesianRe.PosDef) :
    (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius =
      ‖(CFC.sqrt X.cartesianRe)⁻¹ * X.cartesianIm * (CFC.sqrt X.cartesianRe)⁻¹‖ := by
  have hprops := sqrt_cartesianRe_props hX
  set S : Matrix n n ℂ := CFC.sqrt X.cartesianRe
  set B : Matrix n n ℂ := S⁻¹ * X.cartesianIm * S⁻¹
  obtain ⟨_, hS_sq, hS_unit, hB_herm, _⟩ := hprops
  let _ : Invertible S := hS_unit.invertible; let u : (Matrix n n ℂ)ˣ := hS_unit.unit
  have hu_inv : (↑u⁻¹ : Matrix n n ℂ) = S⁻¹ :=
    (inv_eq_right_inv (u.mul_inv : S * (↑u⁻¹ : Matrix n n ℂ) = 1)).symm
  have hH_inv : X.cartesianRe⁻¹ = S⁻¹ * S⁻¹ := inv_eq_right_inv (by
    calc X.cartesianRe * (S⁻¹ * S⁻¹) = S * (S * S⁻¹) * S⁻¹ := by
          rw [← hS_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible])
  have hconj :
      X.cartesianRe⁻¹ * X.cartesianIm = (↑u⁻¹ : Matrix n n ℂ) * B * (u : Matrix n n ℂ) := by
    rw [show (u : Matrix n n ℂ) = S from rfl, hu_inv, hH_inv]
    calc (S⁻¹ * S⁻¹) * X.cartesianIm = S⁻¹ * (S⁻¹ * X.cartesianIm) * (S⁻¹ * S) := by
          rw [Matrix.inv_mul_of_invertible, Matrix.mul_one, Matrix.mul_assoc]
      _ = S⁻¹ * B * S := by simp only [B, Matrix.mul_assoc]
  have hspec : spectralRadius ℂ (X.cartesianRe⁻¹ * X.cartesianIm) = spectralRadius ℂ B := by
    rw [hconj, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum.units_conjugate']
  calc (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius
      = B.matSpectralRadius := by simp only [matSpectralRadius_def, hspec]
    _ = ‖B‖ := isHermitian_matSpectralRadius_eq_l2_opNorm hB_herm

/-- Arlinskii-Popov accretive sectoriality theorem: if `X.cartesianRe` is positive definite, then
`X` is sectorial of half-angle `X.accretiveSectorialAngle`. -/
theorem PosDef.isSectorialIn_accretiveSectorialAngle {X : Matrix n n ℂ}
    (hX : X.cartesianRe.PosDef) : X.IsSectorialIn X.accretiveSectorialAngle := by
  intro z hz; obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hre_pos : 0 < (⟪x, X.toEuclideanLin x⟫_ℂ).re :=
    isStrictlyAccretive_iff.mp (posDef_cartesianRe_iff_isStrictlyAccretive.mp hX) x hx0
  rw [Complex.mem_rightClosedSector_iff, tan_accretiveSectorialAngle,
    hX.matSpectralRadius_cartesianRe_inv_mul_cartesianIm]
  obtain ⟨hy_sq, him_eq⟩ := quad_sqrt_cartesianRe hX x
  set y : EuclideanSpace ℂ n := (CFC.sqrt X.cartesianRe).toEuclideanLin x
  set B : Matrix n n ℂ := (CFC.sqrt X.cartesianRe)⁻¹ * X.cartesianIm * (CFC.sqrt X.cartesianRe)⁻¹
  have hBy : ‖B.toEuclideanLin y‖ ≤ ‖B‖ * ‖y‖ := by
    simpa only [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
      (toEuclideanCLM (n := n) (𝕜 := ℂ) B).le_opNorm y
  refine ⟨hre_pos, ?_⟩
  calc |(⟪x, X.toEuclideanLin x⟫_ℂ).im|
      = ‖⟪y, B.toEuclideanLin y⟫_ℂ‖ := by rw [← Real.norm_eq_abs, ← Complex.norm_real, him_eq]
    _ ≤ ‖y‖ * ‖B.toEuclideanLin y‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖B‖ * ‖y‖) := mul_le_mul_of_nonneg_left hBy (norm_nonneg y)
    _ = ‖B‖ * (⟪x, X.toEuclideanLin x⟫_ℂ).re := by rw [← hy_sq]; ring

private lemma accretiveSectorialAngle_le_of_posDef {α : ℝ} {X : Matrix n n ℂ}
    (hH_pd : X.cartesianRe.PosDef) (hX : X.IsSectorialIn α) (hα₀ : 0 ≤ α)
    (hα : α < Real.pi / 2) : X.accretiveSectorialAngle ≤ α := by
  have hle : (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius ≤ Real.tan α := by
    rw [hH_pd.matSpectralRadius_cartesianRe_inv_mul_cartesianIm]
    exact l2_opNorm_sqrt_cartesianRe_inv_mul_cartesianIm_le_tan hα₀ hα hH_pd hX
  calc X.accretiveSectorialAngle
      = Real.arctan (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius := rfl
    _ ≤ Real.arctan (Real.tan α) := Real.arctan_mono hle
    _ = α := Real.arctan_tan (by linarith [Real.pi_pos]) hα

/-- Unrotated minimality of `Matrix.accretiveSectorialAngle`: if `X` is sectorial of half-angle
`α ∈ [0, Real.pi / 2)`, then `X.accretiveSectorialAngle ≤ α`. -/
theorem IsSectorialIn.accretiveSectorialAngle_le {α : ℝ} {X : Matrix n n ℂ}
    (hX : X.IsSectorialIn α) (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) :
    X.accretiveSectorialAngle ≤ α :=
  accretiveSectorialAngle_le_of_posDef hX.posDef_cartesianRe hX hα₀ hα

/-- `X.accretiveSectorialAngle` is the least half-angle in `[0, Real.pi / 2)` for which `X` is
sectorial in `Complex.rightClosedSector α`. -/
theorem PosDef.isLeast_accretiveSectorialAngle {X : Matrix n n ℂ} (hX : X.cartesianRe.PosDef) :
    IsLeast {α ∈ Set.Ico 0 (Real.pi / 2) | X.IsSectorialIn α} X.accretiveSectorialAngle :=
  ⟨⟨X.accretiveSectorialAngle_mem_Ico, hX.isSectorialIn_accretiveSectorialAngle⟩,
    fun _ ⟨hα, hsec⟩ ↦ hsec.accretiveSectorialAngle_le hα.1 hα.2⟩

/-- Every complex matrix with positive-definite `cartesianRe` is rotationally sectorial of
half-angle `X.accretiveSectorialAngle`. -/
theorem PosDef.isRotSectorial_accretiveSectorialAngle {X : Matrix n n ℂ}
    (hX : X.cartesianRe.PosDef) : X.IsRotSectorial X.accretiveSectorialAngle :=
  hX.isSectorialIn_accretiveSectorialAngle.isRotSectorial

/-- If `X` has strictly positive-definite imaginary part (`X.IsStrictlyDissipativeIm`), then
`-Complex.I • X` is sectorial of half-angle `X.dissipativeSectorialAngle`. -/
theorem IsStrictlyDissipativeIm.isSectorialIn_neg_I_smul {X : Matrix n n ℂ}
    (hX : X.IsStrictlyDissipativeIm) :
    (-Complex.I • X).IsSectorialIn X.dissipativeSectorialAngle := by
  rw [← accretiveSectorialAngle_neg_I_smul]
  exact PosDef.isSectorialIn_accretiveSectorialAngle (by rwa [cartesianRe_neg_I_smul])

/-- Unrotated minimality of `Matrix.dissipativeSectorialAngle`: if `X` is strictly dissipative in
its imaginary part and `-Complex.I • X` is sectorial of half-angle `α ∈ [0, Real.pi / 2)`, then
`X.dissipativeSectorialAngle ≤ α`. -/
theorem IsStrictlyDissipativeIm.dissipativeSectorialAngle_le_of_isSectorialIn_neg_I_smul
    {α : ℝ} {X : Matrix n n ℂ} (hX : X.IsStrictlyDissipativeIm)
    (hsec : (-Complex.I • X).IsSectorialIn α) (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) :
    X.dissipativeSectorialAngle ≤ α := by
  rw [← accretiveSectorialAngle_neg_I_smul]
  exact accretiveSectorialAngle_le_of_posDef (by rwa [cartesianRe_neg_I_smul]) hsec hα₀ hα

/-- `X.dissipativeSectorialAngle` is the least half-angle in `[0, Real.pi / 2)` for which
`-Complex.I • X` is sectorial in `Complex.rightClosedSector α`. -/
theorem IsStrictlyDissipativeIm.isLeast_dissipativeSectorialAngle {X : Matrix n n ℂ}
    (hX : X.IsStrictlyDissipativeIm) :
    IsLeast {α ∈ Set.Ico 0 (Real.pi / 2) | (-Complex.I • X).IsSectorialIn α}
      X.dissipativeSectorialAngle :=
  ⟨⟨X.dissipativeSectorialAngle_mem_Ico, hX.isSectorialIn_neg_I_smul⟩,
    fun _ ⟨hα, hsec⟩ ↦
      hX.dissipativeSectorialAngle_le_of_isSectorialIn_neg_I_smul hsec hα.1 hα.2⟩

/-- If `X` has strictly positive-definite imaginary part (`X.IsStrictlyDissipativeIm`), then `X`
is rotationally sectorial of half-angle `X.dissipativeSectorialAngle`. -/
theorem IsStrictlyDissipativeIm.isRotSectorial_dissipativeSectorialAngle {X : Matrix n n ℂ}
    (hX : X.IsStrictlyDissipativeIm) : X.IsRotSectorial X.dissipativeSectorialAngle :=
  ⟨-Complex.I, by simp, hX.isSectorialIn_neg_I_smul⟩

end ArlinskiiPopov

end Matrix
