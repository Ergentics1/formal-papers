/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.NumericalRange
public import CslibFrontier.Foundations.Analysis.ODE.LinearFlow
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import PaperLib.Analysis.Matrix.RealSchur
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Dissipative Real Matrices, Matrix Exponentials, and Damped-Oscillator Blocks

Finite-dimensional dissipative matrix theory over `ℝ`, bridging
`PaperLib.Analysis.Matrix.{ContinuumStrain,NumericalRange,RealSchur}` and
`TauCeti.Analysis.Semigroups`:

- `Real.softplus`: positivity, `x < softplus x`, monotonicity, convexity, `1`-Lipschitz,
  exact range `(0, ∞)`, and limits at `±∞`.
- `Matrix.IsDissipative`: equivalences with `(-A).IsAccretive`,
  `(-A.infinitesimalStrain).PosSemidef`, symmetric-plus-skew decomposition, and
  `TauCeti.Semigroups.IsDissipative`; closed convex cone structure; Lyapunov energy derivative;
  Lumer–Phillips contraction characterization; and operator/Frobenius exponential bounds.
- Sharp Duhamel perturbation estimates (`TauCeti.exp_add_sub_exp_eq_integral`), Taylor remainders,
  and Euler comparison bounds (general and dissipative).
- $2 \times 2$ damped-oscillator blocks, planar rotations, modal block-diagonal matrices
  (`modalDampedMatrix`, `softplusModalDampedMatrix`), exact exponentials, exact `Finset.sup'`
  operator norms, strict contraction under `Real.softplus`, and growth dichotomy.
- Non-normal Hurwitz transient-growth witness `hurwitzTransientGrowthFinTwo` and `Fin 2` witnesses.

## Main declarations

- `Real.softplus`, `softplus_pos`, `lt_softplus`, `strictMono_softplus`, `lipschitzWith_softplus`,
  `convexOn_softplus`, `range_softplus`, `tendsto_softplus_atBot`, `tendsto_softplus_atTop`.
- `Matrix.toEuclideanCLM_exp_smul`, `Matrix.exp_smul_pow_eq`.
- `Matrix.IsDissipative`, equivalences, cone theorems, `hasDerivAt_norm_sq_exp_smul`,
  Lumer–Phillips characterizations, and exponential norm bounds.
- Duhamel, Taylor remainder, and Euler comparison bounds (`norm_toEuclideanCLM_exp_smul_sub_*`).
- `Matrix.dampedOscillatorBlock`, `Matrix.planarRot`, `Matrix.modalDampedMatrix`,
  `Matrix.softplusModalDampedMatrix`, exact exponentials, norms, and dichotomy theorems.
- `Matrix.hurwitzTransientGrowthFinTwo` and `exists_*_fin_two` separation witnesses.
-/

public section

noncomputable section

open Filter NormedSpace Set
open scoped InnerProductSpace Matrix Topology

/-! ### Softplus Activation Function -/

namespace Real

/-- The smooth positive softplus function `Real.softplus x = Real.log (1 + Real.exp x)`. -/
def softplus (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

theorem softplus_def (x : ℝ) : softplus x = Real.log (1 + Real.exp x) := by rfl

@[simp, grind =] theorem softplus_zero : softplus 0 = Real.log 2 := by
  rw [softplus_def, Real.exp_zero]; norm_num

theorem softplus_pos (x : ℝ) : 0 < softplus x := Real.log_pos (by linarith [Real.exp_pos x])

theorem softplus_nonneg (x : ℝ) : 0 ≤ softplus x := (softplus_pos x).le

@[simp, grind =] theorem exp_softplus (x : ℝ) : Real.exp (softplus x) = 1 + Real.exp x :=
  Real.exp_log (by positivity)

theorem lt_softplus (x : ℝ) : x < softplus x := by
  rw [softplus_def]
  have h := Real.log_lt_log (Real.exp_pos x) (by linarith : Real.exp x < 1 + Real.exp x)
  rwa [Real.log_exp] at h

/-- Derivative of `Real.softplus`: `d/dx softplus(x) = exp(x) / (1 + exp(x))`. -/
theorem hasDerivAt_softplus (x : ℝ) : HasDerivAt softplus (Real.exp x / (1 + Real.exp x)) x := by
  rw [show softplus = fun y ↦ Real.log (1 + Real.exp y) from funext softplus_def]
  exact ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)

theorem differentiable_softplus : Differentiable ℝ softplus :=
  fun x ↦ (hasDerivAt_softplus x).differentiableAt

theorem continuous_softplus : Continuous softplus := differentiable_softplus.continuous

@[simp] theorem deriv_softplus (x : ℝ) : deriv softplus x = Real.exp x / (1 + Real.exp x) :=
  (hasDerivAt_softplus x).deriv

theorem strictMono_softplus : StrictMono softplus := fun _ _ hab ↦
  Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr hab])

/-- `Real.softplus` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_softplus : LipschitzWith 1 softplus := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_softplus fun x ↦ ?_
  have hpos : 0 < 1 + Real.exp x := by positivity
  rw [deriv_softplus, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_of_nonneg (div_nonneg (Real.exp_pos x).le hpos.le)]
  exact (div_le_one hpos).mpr (by linarith)

theorem abs_softplus_sub_le (x y : ℝ) : |softplus x - softplus y| ≤ |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_softplus.dist_le_mul x y

/-- `Real.softplus` is convex on `ℝ`. -/
theorem convexOn_softplus : ConvexOn ℝ Set.univ softplus := by
  refine MonotoneOn.convexOn_of_deriv convex_univ continuous_softplus.continuousOn
    differentiable_softplus.differentiableOn fun a _ b _ hab ↦ ?_
  simp only [deriv_softplus]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.exp_le_exp.mpr hab]

/-- The range of `Real.softplus` is the open positive half-line `(0, ∞)`. -/
@[simp] theorem range_softplus : Set.range softplus = Set.Ioi (0 : ℝ) := by
  ext y; refine ⟨fun ⟨_, hx⟩ ↦ hx ▸ softplus_pos _, fun hy ↦ ?_⟩
  have hgt : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
  exact ⟨Real.log (Real.exp y - 1), by
    rw [softplus_def, Real.exp_log (by linarith), add_sub_cancel, Real.log_exp]⟩

theorem tendsto_softplus_atBot : Tendsto softplus atBot (nhds 0) := by
  rw [show softplus = Real.log ∘ fun x ↦ 1 + Real.exp x from funext softplus_def]
  have h1 : Tendsto (fun x ↦ 1 + Real.exp x) atBot (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add Real.tendsto_exp_atBot
  simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1

theorem tendsto_softplus_atTop : Tendsto softplus atTop atTop :=
  tendsto_atTop_mono (fun x ↦ (lt_softplus x).le) tendsto_id

end Real

/-! ### Matrix Exponential Bridge to `EuclideanSpace` Operators -/

namespace Matrix

section ExponentialBridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem toEuclideanCLM_exp_smul (t : ℝ) (A : Matrix ι ι ℝ) :
    toEuclideanCLM (𝕜 := ℝ) (exp (t • A)) = exp (t • toEuclideanCLM (𝕜 := ℝ) A) := by
  rw [toEuclideanCLM_exp, map_smul]

theorem exp_smul_pow_eq (A : Matrix ι ι ℝ) (t : ℝ) (m : ℕ) :
    exp (t • A) ^ m = exp (((m : ℝ) * t) • A) := by
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

private lemma exp_real_smul_one_matrix (c : ℝ) :
    exp (c • (1 : Matrix ι ι ℝ)) = Real.exp c • (1 : Matrix ι ι ℝ) :=
  (toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective <| show toEuclideanCLM (n := ι) (𝕜 := ℝ) _ =
      toEuclideanCLM (n := ι) (𝕜 := ℝ) _ by
    rw [toEuclideanCLM_exp_smul, map_one, NormedSpace.exp_real_smul_one, map_smul, map_one]

end ExponentialBridge

/-! ### Dissipative Real Matrices, Equivalences, Cone Structure, and Lumer–Phillips -/

section Dissipative
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A` is *dissipative* if `⟪x, A x⟫_ℝ ≤ 0` for all `x`. -/
def IsDissipative (A : Matrix ι ι ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ ι, ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ ≤ 0

theorem isDissipative_def (A : Matrix ι ι ℝ) :
    A.IsDissipative = (∀ x : EuclideanSpace ℝ ι, ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ ≤ 0) := by rfl

@[simp, grind =] theorem isDissipative_iff {A : Matrix ι ι ℝ} :
    A.IsDissipative ↔ ∀ x : EuclideanSpace ℝ ι, ⟪x, A.toEuclideanLin x⟫_ℝ ≤ 0 := by rfl

/-- Characterization of `Matrix.IsDissipative` via `dotProduct` on `ι → ℝ`. -/
theorem isDissipative_iff_dotProduct {A : Matrix ι ι ℝ} :
    A.IsDissipative ↔ ∀ v : ι → ℝ, v ⬝ᵥ A *ᵥ v ≤ 0 := by
  rw [isDissipative_def]
  exact ⟨fun h v ↦ by simpa only [inner_toEuclideanCLM] using h (WithLp.toLp 2 v),
    fun h x ↦ by rw [inner_toEuclideanCLM]; exact h x.ofLp⟩

/-- Dissipativity of `A` is equivalent to accretivity of `-A`. -/
theorem isDissipative_iff_neg_isAccretive {A : Matrix ι ι ℝ} :
    A.IsDissipative ↔ (-A).IsAccretive := by
  rw [isDissipative_iff, isAccretive_iff]
  exact forall_congr' fun x ↦ by
    simp only [map_neg, LinearMap.neg_apply, inner_neg_right, RCLike.re_to_real, neg_nonneg]

theorem isAccretive_iff_neg_isDissipative {A : Matrix ι ι ℝ} :
    A.IsAccretive ↔ (-A).IsDissipative := by rw [isDissipative_iff_neg_isAccretive, neg_neg]

/-- `A` is dissipative if and only if `-A.infinitesimalStrain` is positive semidefinite. -/
theorem isDissipative_iff_neg_infinitesimalStrain_posSemidef {A : Matrix ι ι ℝ} :
    A.IsDissipative ↔ (-A.infinitesimalStrain).PosSemidef := by
  rw [isDissipative_iff_neg_isAccretive, isAccretive_iff_posSemidef_add_conjTranspose]
  have heq : (1 / 2 : ℝ) • (-A + (-A)ᴴ) = -A.infinitesimalStrain := by
    rw [infinitesimalStrain_def, conjTranspose_eq_transpose_of_trivial, transpose_neg, ← smul_neg]
    congr 1; abel
  exact ⟨fun h ↦ heq ▸ h.smul (by positivity),
    fun h ↦ by simpa [← heq, smul_smul] using h.smul (zero_le_two : (0 : ℝ) ≤ 2)⟩

/-- `A` is dissipative iff `A = S + W` with `S` symmetric, `(-S).PosSemidef`, and `Wᵀ = -W`. -/
theorem isDissipative_iff_exists_negPosSemidef_add_skew {A : Matrix ι ι ℝ} :
    A.IsDissipative ↔
      ∃ S W : Matrix ι ι ℝ, S.IsSymm ∧ (-S).PosSemidef ∧ Wᵀ = -W ∧ A = S + W := by
  refine ⟨fun hA ↦ ⟨A.infinitesimalStrain, A.infinitesimalRotation, isSymm_infinitesimalStrain A,
      isDissipative_iff_neg_infinitesimalStrain_posSemidef.mp hA, transpose_infinitesimalRotation A,
      (infinitesimalStrain_add_infinitesimalRotation A).symm⟩, fun ⟨S, W, hS, hSpsd, hW, hAW⟩ ↦ ?_⟩
  have h1 : S = A.infinitesimalStrain := congrArg Prod.fst <|
    (existsUnique_symm_skew_decomp A).unique (y₁ := (S, W))
      (y₂ := (A.infinitesimalStrain, A.infinitesimalRotation)) ⟨hS, hW, hAW.symm⟩
      ⟨isSymm_infinitesimalStrain A, transpose_infinitesimalRotation A,
        infinitesimalStrain_add_infinitesimalRotation A⟩
  exact isDissipative_iff_neg_infinitesimalStrain_posSemidef.mpr (h1 ▸ hSpsd)

/-- Bridge to `TauCeti.Semigroups.IsDissipative` on the total operator `toEuclideanCLM A`. -/
theorem isDissipative_iff_semigroup_isDissipative {A : Matrix ι ι ℝ} :
    A.IsDissipative ↔
      TauCeti.Semigroups.IsDissipative
        ((toEuclideanCLM (𝕜 := ℝ) A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toPMap ⊤) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos, isDissipative_def]
  let T := (toEuclideanCLM (𝕜 := ℝ) A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toPMap ⊤
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx : T x = toEuclideanCLM (𝕜 := ℝ) A (x : EuclideanSpace ℝ ι) :=
      LinearMap.toPMap_apply _ _ x
    rw [show _ = T x from rfl, hx, real_inner_comm]; exact h x
  · have hx := h ⟨x, trivial⟩
    have ha : T ⟨x, trivial⟩ = toEuclideanCLM (𝕜 := ℝ) A x :=
      LinearMap.toPMap_apply _ _ ⟨x, trivial⟩
    rwa [show _ = T ⟨x, trivial⟩ from rfl, ha, real_inner_comm] at hx

theorem isDissipative_zero : (0 : Matrix ι ι ℝ).IsDissipative := fun _ ↦ by simp

theorem isDissipative_of_transpose_eq_neg {W : Matrix ι ι ℝ} (hW : Wᵀ = -W) : W.IsDissipative := by
  rw [isDissipative_iff_neg_infinitesimalStrain_posSemidef,
    infinitesimalStrain_eq_zero_of_transpose_eq_neg hW, neg_zero]; exact PosSemidef.zero

theorem isDissipative_transpose_iff {A : Matrix ι ι ℝ} : Aᵀ.IsDissipative ↔ A.IsDissipative := by
  simp only [isDissipative_iff_neg_infinitesimalStrain_posSemidef, infinitesimalStrain_transpose]

theorem isDissipative_add_iff_of_transpose_eq_neg {A W : Matrix ι ι ℝ} (hW : Wᵀ = -W) :
    (A + W).IsDissipative ↔ A.IsDissipative := by
  simp only [isDissipative_iff_neg_infinitesimalStrain_posSemidef, infinitesimalStrain_add,
    infinitesimalStrain_eq_zero_of_transpose_eq_neg hW, add_zero]

theorem IsDissipative.add {A B : Matrix ι ι ℝ} (hA : A.IsDissipative) (hB : B.IsDissipative) :
    (A + B).IsDissipative := fun x ↦ by
  rw [map_add]; change ⟪x, toEuclideanCLM (𝕜 := ℝ) A x + toEuclideanCLM (𝕜 := ℝ) B x⟫_ℝ ≤ 0
  rw [inner_add_right]; exact add_nonpos (hA x) (hB x)

theorem IsDissipative.smul {A : Matrix ι ι ℝ} (hA : A.IsDissipative) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).IsDissipative := fun x ↦ by
  rw [map_smul]; change ⟪x, c • toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ ≤ 0
  rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos hc (hA x)

/-- The set of dissipative real square matrices is a closed convex cone. -/
theorem convex_setOf_isDissipative : Convex ℝ {A : Matrix ι ι ℝ | A.IsDissipative} :=
  fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb)

theorem isClosed_setOf_isDissipative : IsClosed {A : Matrix ι ι ℝ | A.IsDissipative} := by
  rw [show {A : Matrix ι ι ℝ | A.IsDissipative} =
    ⋂ x : EuclideanSpace ℝ ι, {A : Matrix ι ι ℝ | ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ ≤ 0} by
      ext A; simp]
  exact isClosed_iInter fun x ↦ isClosed_le (continuous_const.inner
    ((Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℝ)).clm_apply continuous_const))
    continuous_const

/-- Time derivative of the quadratic Lyapunov energy `t ↦ ‖exp (t • A) v‖ ^ 2`. -/
theorem hasDerivAt_norm_sq_exp_smul (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖(exp (s • A)).toEuclideanLin v‖ ^ 2)
      (2 * ⟪(exp (t • A)).toEuclideanLin v,
        A.toEuclideanLin ((exp (t • A)).toEuclideanLin v)⟫_ℝ) t := by
  let L := toEuclideanCLM (𝕜 := ℝ) A
  have hu : ∀ s : ℝ, (exp (s • A)).toEuclideanLin v = exp (s • L) v := fun s ↦ by
    change toEuclideanCLM (𝕜 := ℝ) (exp (s • A)) v = _; rw [toEuclideanCLM_exp_smul]
  have hd : HasDerivAt (fun s : ℝ ↦ exp (s • L) v) (L (exp (t • L) v)) t := by
    have h1 := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t v)
    rw [ContinuousLinearMap.mul_def] at h1; simpa [ContinuousLinearMap.comp_apply] using h1
  rw [show (fun s : ℝ ↦ ‖(exp (s • A)).toEuclideanLin v‖ ^ 2) =
      fun s : ℝ ↦ ⟪exp (s • L) v, exp (s • L) v⟫_ℝ from
    funext fun s ↦ by rw [← real_inner_self_eq_norm_sq, hu s], hu t]
  refine (hd.inner ℝ hd).congr_deriv ?_
  change _ = 2 * ⟪exp (t • L) v, L (exp (t • L) v)⟫_ℝ; rw [real_inner_comm (L _)]; ring

/-- Lumer–Phillips contraction characterization (vector form). -/
theorem isDissipative_iff_forall_nonneg_norm_exp_apply_le {A : Matrix ι ι ℝ} :
    A.IsDissipative ↔
      ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ ι, ‖(exp (t • A)).toEuclideanLin v‖ ≤ ‖v‖ := by
  rw [isDissipative_iff]; refine ⟨fun hA t ht v ↦ ?_, fun h v ↦ ?_⟩
  · have hle := antitone_of_deriv_nonpos
      (fun s ↦ (hasDerivAt_norm_sq_exp_smul A v s).differentiableAt)
      (fun s ↦ by rw [(hasDerivAt_norm_sq_exp_smul A v s).deriv]; exact
        mul_nonpos_of_nonneg_of_nonpos zero_le_two (hA _)) ht
    have hE0 : ‖(exp ((0 : ℝ) • A)).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp [toEuclideanLin, toLpLin_one]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hE0 ▸ hle)
  · have hsimp : (exp ((0 : ℝ) • A)).toEuclideanLin v = v := by simp [toEuclideanLin, toLpLin_one]
    have hd0 : HasDerivAt (fun s : ℝ ↦ ‖(exp (s • A)).toEuclideanLin v‖ ^ 2)
        (2 * ⟪v, A.toEuclideanLin v⟫_ℝ) 0 := by
      simpa only [hsimp] using hasDerivAt_norm_sq_exp_smul A v 0
    have hnonpos : 2 * ⟪v, A.toEuclideanLin v⟫_ℝ ≤ 0 := le_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ hy ↦ ne_of_gt hy)) <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field, sub_zero, hsimp]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) (h t (le_of_lt ht) v) 2)) (le_of_lt ht)
    linarith

theorem IsDissipative.norm_exp_smul_toEuclideanLin_le {A : Matrix ι ι ℝ} (hA : A.IsDissipative)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ ι) : ‖(exp (t • A)).toEuclideanLin v‖ ≤ ‖v‖ :=
  isDissipative_iff_forall_nonneg_norm_exp_apply_le.mp hA t ht v

/-- Lumer–Phillips contraction characterization (operator-norm form). -/
theorem isDissipative_iff_forall_nonneg_norm_exp_le_one {A : Matrix ι ι ℝ} :
    A.IsDissipative ↔ ∀ t : ℝ, 0 ≤ t → ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • A))‖ ≤ 1 := by
  rw [isDissipative_iff_forall_nonneg_norm_exp_apply_le]
  exact ⟨fun h t ht ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      by rw [one_mul]; exact h t ht v,
    fun h t ht v ↦ ((toEuclideanCLM (𝕜 := ℝ) (exp (t • A))).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (h t ht))⟩

theorem IsDissipative.norm_toEuclideanCLM_exp_smul_le_one {A : Matrix ι ι ℝ} (hA : A.IsDissipative)
    {t : ℝ} (ht : 0 ≤ t) : ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • A))‖ ≤ 1 :=
  isDissipative_iff_forall_nonneg_norm_exp_le_one.mp hA t ht

open scoped Matrix.Norms.L2Operator in
theorem isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one {A : Matrix ι ι ℝ} :
    A.IsDissipative ↔ ∀ t : ℝ, 0 ≤ t → ‖exp (t • A)‖ ≤ 1 := by
  simp only [← l2_opNorm_toEuclideanCLM, isDissipative_iff_forall_nonneg_norm_exp_le_one]

/-- General operator-norm exponential bound for `0 ≤ t`. -/
theorem norm_toEuclideanCLM_exp_smul_le (A : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • A))‖ ≤ Real.exp (t * ‖toEuclideanCLM (𝕜 := ℝ) A‖) := by
  rw [toEuclideanCLM_exp_smul, mul_comm]
  simpa only [Real.norm_of_nonneg ht] using
    TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le (toEuclideanCLM (𝕜 := ℝ) A) t

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm exponential bound for `0 ≤ t`: `‖exp (t • A)‖₂ ≤ exp (t ‖A‖_F)`. -/
theorem norm_toEuclideanCLM_exp_smul_le_frobenius (A : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • A))‖ ≤ Real.exp (t * ‖A‖) :=
  (norm_toEuclideanCLM_exp_smul_le A ht).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (l2_opNorm_toEuclideanCLM_le_frobenius_norm A) ht))

end Dissipative

/-! ### Duhamel Perturbation Estimates and Taylor Remainders -/

section TaylorHelpers
variable {ι : Type*} [Fintype ι]

private lemma norm_exp_smul_sub_one_le_of_bound (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    {M u : ℝ} (hu : 0 ≤ u) (hbound : ∀ s ∈ Set.Icc (0 : ℝ) u, ‖exp (s • L)‖ ≤ M) :
    ‖exp (u • L) - 1‖ ≤ u * ‖L‖ * M := by
  let : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := .restrictScalars ℚ ℝ _
  have hint : IntervalIntegrable (fun s : ℝ ↦ exp (s • L) * L) MeasureTheory.volume 0 u :=
    ((differentiable_exp_smul_const ℝ L).continuous.mul continuous_const).intervalIntegrable 0 u
  rw [show exp (u • L) - 1 = ∫ s in (0 : ℝ)..u, exp (s • L) * L by
    simpa only [zero_smul, exp_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_exp_smul_const L s) hint).symm]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖L‖) fun s hs ↦ ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg hu]; ring)
  rw [Set.uIoc_of_le hu] at hs
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hbound s ⟨hs.1.le, hs.2⟩) (norm_nonneg L))

private lemma norm_exp_smul_sub_one_sub_smul_le_of_bound
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) {M t : ℝ} (ht : 0 ≤ t)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖exp (s • L)‖ ≤ M) :
    ‖exp (t • L) - 1 - t • L‖ ≤ (t ^ 2 / 2) * ‖L‖ ^ 2 * M := by
  let : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := .restrictScalars ℚ ℝ _
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ exp (u • L) - 1 - u • L) ((exp (s • L) - 1) * L) s := fun s _ ↦
    (((hasDerivAt_exp_smul_const L s).sub (hasDerivAt_const s (1 : _))).sub
      ((hasDerivAt_id s).smul_const L)).congr_deriv (by simp [sub_mul])
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ (exp (s • L) - 1) * L) MeasureTheory.volume 0 t :=
    (((differentiable_exp_smul_const ℝ L).continuous.sub continuous_const).mul
      continuous_const).intervalIntegrable 0 t
  rw [show exp (t • L) - 1 - t • L = ∫ s in (0 : ℝ)..t, (exp (s • L) - 1) * L by
    simpa only [zero_smul, exp_zero, sub_self, sub_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1).symm]
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ s * (‖L‖ ^ 2 * M)) MeasureTheory.volume 0 t :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 t
  have hle : ‖∫ s in (0 : ℝ)..t, (exp (s • L) - 1) * L‖ ≤ ∫ s in (0 : ℝ)..t, s * (‖L‖ ^ 2 * M) :=
    intervalIntegral.norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall fun s hs ↦
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_exp_smul_sub_one_le_of_bound L hs.1.le fun r hr ↦ hbound r ⟨hr.1, hr.2.trans hs.2⟩)
        (norm_nonneg L))).trans_eq (by ring)) hint2
  refine hle.trans_eq ?_
  rw [intervalIntegral.integral_mul_const, integral_id, zero_pow two_ne_zero, sub_zero]; ring

end TaylorHelpers

section PerturbationAndTaylor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_toEuclideanCLM_exp_smul_sub_le_of_growth {A B : Matrix ι ι ℝ} {ω₁ ω₂ : ℝ}
    (hA : ∀ s : ℝ, 0 ≤ s → ‖exp (s • toEuclideanCLM (𝕜 := ℝ) A)‖ ≤ Real.exp (s * ω₁))
    (hB : ∀ s : ℝ, 0 ≤ s → ‖exp (s • toEuclideanCLM (𝕜 := ℝ) B)‖ ≤ Real.exp (s * ω₂))
    {t : ℝ} (ht : 0 ≤ t) : ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • B) - exp (t • A))‖ ≤
      t * ‖toEuclideanCLM (𝕜 := ℝ) (B - A)‖ * Real.exp (t * max ω₁ ω₂) := by
  let LA := toEuclideanCLM (𝕜 := ℝ) A; let LB := toEuclideanCLM (𝕜 := ℝ) B; set ω := max ω₁ ω₂
  rw [map_sub, toEuclideanCLM_exp_smul, toEuclideanCLM_exp_smul]
  have hd := TauCeti.exp_add_sub_exp_eq_integral (t • LA) (t • (LB - LA))
  rw [show t • LA + t • (LB - LA) = t • LB by module] at hd; rw [hd]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := t * ‖LB - LA‖ * Real.exp (t * ω)) fun s hs ↦ ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg zero_le_one, mul_one, map_sub])
  rw [Set.uIoc_of_le zero_le_one] at hs
  have h1s : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs.2) ht
  have hs0 : 0 ≤ s * t := mul_nonneg hs.1.le ht
  have hL1 : ‖exp (((1 - s) * t) • LB)‖ ≤ Real.exp (((1 - s) * t) * ω) :=
    (hB _ h1s).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right ω₁ ω₂) h1s))
  have hL2 : ‖exp ((s * t) • LA)‖ ≤ Real.exp ((s * t) * ω) :=
    (hA _ hs0).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left ω₁ ω₂) hs0))
  simp only [smul_smul]
  calc ‖exp (((1 - s) * t) • LB) * (t • (LB - LA)) * exp ((s * t) • LA)‖
      ≤ (‖exp (((1 - s) * t) • LB)‖ * ‖t • (LB - LA)‖) * ‖exp ((s * t) • LA)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (Real.exp (((1 - s) * t) * ω) * (t * ‖LB - LA‖)) * Real.exp ((s * t) * ω) := by
        rw [norm_smul, Real.norm_of_nonneg ht]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hL1 (by positivity)) hL2
          (norm_nonneg _) (by positivity)
    _ = t * ‖LB - LA‖ * (Real.exp (((1 - s) * t) * ω) * Real.exp ((s * t) * ω)) := by ring
    _ = t * ‖LB - LA‖ * Real.exp (t * ω) := by rw [← Real.exp_add]; congr 2; ring

/-- **Exact two-sided dissipative Duhamel bound** (`0 ≤ t`). -/
theorem norm_toEuclideanCLM_exp_smul_sub_le_of_isDissipative {A B : Matrix ι ι ℝ}
    (hA : A.IsDissipative) (hB : B.IsDissipative) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • B) - exp (t • A))‖ ≤
      t * ‖toEuclideanCLM (𝕜 := ℝ) (B - A)‖ := by
  have h := norm_toEuclideanCLM_exp_smul_sub_le_of_growth (A := A) (B := B) (ω₁ := 0) (ω₂ := 0)
    (fun s hs ↦ by rw [mul_zero, Real.exp_zero, ← toEuclideanCLM_exp_smul s A]; exact
      hA.norm_toEuclideanCLM_exp_smul_le_one hs)
    (fun s hs ↦ by rw [mul_zero, Real.exp_zero, ← toEuclideanCLM_exp_smul s B]; exact
      hB.norm_toEuclideanCLM_exp_smul_le_one hs) ht
  rwa [max_self, mul_zero, Real.exp_zero, mul_one] at h

/-- **One-sided dissipative Duhamel bound** (`0 ≤ t`). -/
theorem norm_toEuclideanCLM_exp_smul_sub_le_of_right_isDissipative (A : Matrix ι ι ℝ)
    {B : Matrix ι ι ℝ} (hB : B.IsDissipative) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • B) - exp (t • A))‖ ≤
      t * ‖toEuclideanCLM (𝕜 := ℝ) (B - A)‖ * Real.exp (t * ‖toEuclideanCLM (𝕜 := ℝ) A‖) := by
  have h := norm_toEuclideanCLM_exp_smul_sub_le_of_growth (A := A) (B := B)
    (ω₁ := ‖toEuclideanCLM (𝕜 := ℝ) A‖) (ω₂ := 0)
    (fun s hs ↦ by rw [← toEuclideanCLM_exp_smul s A]; exact norm_toEuclideanCLM_exp_smul_le A hs)
    (fun s hs ↦ by rw [mul_zero, Real.exp_zero, ← toEuclideanCLM_exp_smul s B]; exact
      hB.norm_toEuclideanCLM_exp_smul_le_one hs) ht
  rwa [max_eq_left (norm_nonneg _)] at h

/-- **General Duhamel perturbation bound** (`0 ≤ t`). -/
theorem norm_toEuclideanCLM_exp_smul_sub_le (A B : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • B) - exp (t • A))‖ ≤
      t * ‖toEuclideanCLM (𝕜 := ℝ) (B - A)‖ *
        Real.exp (t * max ‖toEuclideanCLM (𝕜 := ℝ) A‖ ‖toEuclideanCLM (𝕜 := ℝ) B‖) :=
  norm_toEuclideanCLM_exp_smul_sub_le_of_growth (A := A) (B := B)
    (ω₁ := ‖toEuclideanCLM (𝕜 := ℝ) A‖) (ω₂ := ‖toEuclideanCLM (𝕜 := ℝ) B‖)
    (fun s hs ↦ by rw [← toEuclideanCLM_exp_smul s A]; exact norm_toEuclideanCLM_exp_smul_le A hs)
    (fun s hs ↦ by rw [← toEuclideanCLM_exp_smul s B]; exact
      norm_toEuclideanCLM_exp_smul_le B hs) ht

/-- First-order Taylor remainder for the matrix exponential (`0 ≤ t`). -/
theorem norm_toEuclideanCLM_exp_smul_sub_one_le (A : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (exp (t • A) - 1)‖ ≤
      t * ‖toEuclideanCLM (𝕜 := ℝ) A‖ * Real.exp (t * ‖toEuclideanCLM (𝕜 := ℝ) A‖) := by
  have h := norm_toEuclideanCLM_exp_smul_sub_le_of_right_isDissipative A isDissipative_zero ht
  rwa [smul_zero, exp_zero, zero_sub, map_neg, norm_neg,
    show (1 : Matrix ι ι ℝ) - exp (t • A) = -(exp (t • A) - 1) by abel, map_neg, norm_neg] at h

/-- Second-order Taylor remainder for the matrix exponential (`0 ≤ t`). -/
theorem norm_toEuclideanCLM_exp_smul_sub_one_sub_smul_le (A : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (exp (t • A) - 1 - t • A)‖ ≤
      (t ^ 2 / 2) * ‖toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 *
        Real.exp (t * ‖toEuclideanCLM (𝕜 := ℝ) A‖) := by
  rw [map_sub, map_sub, map_one, map_smul, toEuclideanCLM_exp_smul]
  refine norm_exp_smul_sub_one_sub_smul_le_of_bound (toEuclideanCLM (𝕜 := ℝ) A) ht fun s hs ↦ ?_
  rw [← toEuclideanCLM_exp_smul s A]; exact (norm_toEuclideanCLM_exp_smul_le A hs.1).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)))

/-- Sharp dissipative second-order Taylor remainder (`0 ≤ t`). -/
theorem norm_toEuclideanCLM_exp_smul_sub_one_sub_smul_le_of_isDissipative {A : Matrix ι ι ℝ}
    (hA : A.IsDissipative) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (exp (t • A) - 1 - t • A)‖ ≤
      (t ^ 2 / 2) * ‖toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 := by
  rw [map_sub, map_sub, map_one, map_smul, toEuclideanCLM_exp_smul]
  have h := norm_exp_smul_sub_one_sub_smul_le_of_bound (toEuclideanCLM (𝕜 := ℝ) A) (M := 1) ht
    fun s hs ↦ by
      rw [← toEuclideanCLM_exp_smul s A]; exact hA.norm_toEuclideanCLM_exp_smul_le_one hs.1
  rwa [mul_one] at h

private lemma norm_toEuclideanCLM_euler_sub_le (A B : Matrix ι ι ℝ) (t : ℝ) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (exp (t • B) - exp (t • A) - t • (B - A))‖ ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (exp (t • B) - 1 - t • B)‖ +
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (exp (t • A) - 1 - t • A)‖ := by
  rw [show exp (t • B) - exp (t • A) - t • (B - A) =
    (exp (t • B) - 1 - t • B) - (exp (t • A) - 1 - t • A) by rw [smul_sub]; abel, map_sub]
  exact norm_sub_le _ _

/-- First-order Euler comparison bound for arbitrary real square matrices (`0 ≤ t`). -/
theorem norm_toEuclideanCLM_exp_smul_sub_sub_smul_le (A B : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (exp (t • B) - exp (t • A) - t • (B - A))‖ ≤
      (t ^ 2 / 2) *
        (‖toEuclideanCLM (𝕜 := ℝ) B‖ ^ 2 * Real.exp (t * ‖toEuclideanCLM (𝕜 := ℝ) B‖) +
          ‖toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * Real.exp (t * ‖toEuclideanCLM (𝕜 := ℝ) A‖)) := by
  linarith [norm_toEuclideanCLM_euler_sub_le A B t,
    norm_toEuclideanCLM_exp_smul_sub_one_sub_smul_le B ht,
    norm_toEuclideanCLM_exp_smul_sub_one_sub_smul_le A ht]

/-- Sharp dissipative Euler comparison bound when both `A` and `B` are dissipative (`0 ≤ t`). -/
theorem norm_toEuclideanCLM_exp_smul_sub_sub_smul_le_of_isDissipative {A B : Matrix ι ι ℝ}
    (hA : A.IsDissipative) (hB : B.IsDissipative) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (exp (t • B) - exp (t • A) - t • (B - A))‖ ≤
      (t ^ 2 / 2) * (‖toEuclideanCLM (𝕜 := ℝ) B‖ ^ 2 + ‖toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2) := by
  linarith [norm_toEuclideanCLM_euler_sub_le A B t,
    norm_toEuclideanCLM_exp_smul_sub_one_sub_smul_le_of_isDissipative hB ht,
    norm_toEuclideanCLM_exp_smul_sub_one_sub_smul_le_of_isDissipative hA ht]

end PerturbationAndTaylor

/-! ### `2 × 2` Damped-Oscillator Blocks and Planar Rotations -/

section DampedOscillatorBlock

/-- The $2 \times 2$ damped-oscillator block `[[-γ, ω], [-ω, -γ]]`. -/
def dampedOscillatorBlock (γ ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => -γ | 0, 1 => ω | 1, 0 => -ω | 1, 1 => -γ

theorem dampedOscillatorBlock_def (γ ω : ℝ) : dampedOscillatorBlock γ ω =
    Matrix.of fun | 0, 0 => -γ | 0, 1 => ω | 1, 0 => -ω | 1, 1 => -γ := by rfl

@[simp, grind =] theorem dampedOscillatorBlock_zero_zero (γ ω : ℝ) :
    dampedOscillatorBlock γ ω 0 0 = -γ := by rfl

@[simp, grind =] theorem dampedOscillatorBlock_zero_one (γ ω : ℝ) :
    dampedOscillatorBlock γ ω 0 1 = ω := by rfl

@[simp, grind =] theorem dampedOscillatorBlock_one_zero (γ ω : ℝ) :
    dampedOscillatorBlock γ ω 1 0 = -ω := by rfl

@[simp, grind =] theorem dampedOscillatorBlock_one_one (γ ω : ℝ) :
    dampedOscillatorBlock γ ω 1 1 = -γ := by rfl

@[simp] theorem infinitesimalStrain_dampedOscillatorBlock (γ ω : ℝ) :
    (dampedOscillatorBlock γ ω).infinitesimalStrain = (-γ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [infinitesimalStrain_apply] <;> ring

@[simp] theorem infinitesimalRotation_dampedOscillatorBlock (γ ω : ℝ) :
    (dampedOscillatorBlock γ ω).infinitesimalRotation = dampedOscillatorBlock 0 ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [infinitesimalRotation_apply] <;> ring

/-- Quadratic form of `dampedOscillatorBlock γ ω` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_dampedOscillatorBlock_toEuclideanLin (γ ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (dampedOscillatorBlock γ ω).toEuclideanLin x⟫_ℝ = -γ * ‖x‖ ^ 2 := by
  change ⟪x, toEuclideanCLM (𝕜 := ℝ) (dampedOscillatorBlock γ ω) x⟫_ℝ = _
  rw [inner_toEuclideanCLM, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, dampedOscillatorBlock_zero_zero,
    dampedOscillatorBlock_zero_one, dampedOscillatorBlock_one_zero,
    dampedOscillatorBlock_one_one, Real.norm_eq_abs, sq_abs]; ring

theorem isDissipative_dampedOscillatorBlock_iff (γ ω : ℝ) :
    (dampedOscillatorBlock γ ω).IsDissipative ↔ 0 ≤ γ := by
  rw [isDissipative_iff]; refine ⟨fun h ↦ ?_, fun hγ x ↦ ?_⟩
  · have h0 := h (EuclideanSpace.single 0 1)
    rw [inner_dampedOscillatorBlock_toEuclideanLin,
      show ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 by simp, one_pow, mul_one,
      neg_nonpos] at h0; exact h0
  · rw [inner_dampedOscillatorBlock_toEuclideanLin]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (sq_nonneg _)

/-- The $2 \times 2$ planar rotation matrix `[[cos θ, sin θ], [-sin θ, cos θ]]`. -/
def planarRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => Real.cos θ | 0, 1 => Real.sin θ | 1, 0 => -Real.sin θ | 1, 1 => Real.cos θ

theorem planarRot_def (θ : ℝ) : planarRot θ = Matrix.of fun
    | 0, 0 => Real.cos θ | 0, 1 => Real.sin θ | 1, 0 => -Real.sin θ | 1, 1 => Real.cos θ := by rfl

@[simp, grind =] theorem planarRot_zero_zero (θ : ℝ) : planarRot θ 0 0 = Real.cos θ := by rfl

@[simp, grind =] theorem planarRot_zero_one (θ : ℝ) : planarRot θ 0 1 = Real.sin θ := by rfl

@[simp, grind =] theorem planarRot_one_zero (θ : ℝ) : planarRot θ 1 0 = -Real.sin θ := by rfl

@[simp, grind =] theorem planarRot_one_one (θ : ℝ) : planarRot θ 1 1 = Real.cos θ := by rfl

@[simp] theorem planarRot_zero : planarRot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem planarRot_transpose (θ : ℝ) : (planarRot θ)ᵀ = planarRot (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem planarRot_mul_planarRot (θ₁ θ₂ : ℝ) :
    planarRot θ₁ * planarRot θ₂ = planarRot (θ₁ + θ₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem planarRot_mem_orthogonalGroup (θ : ℝ) :
    planarRot θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff, planarRot_transpose, planarRot_mul_planarRot, add_neg_cancel,
    planarRot_zero]

/-- `Matrix.planarRot θ` preserves Euclidean norms on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_planarRot_toEuclideanLin (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(planarRot θ).toEuclideanLin x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    planarRot_zero_zero, planarRot_zero_one, planarRot_one_zero, planarRot_one_one]
  nlinarith [Real.cos_sq_add_sin_sq θ]

@[simp] theorem norm_toEuclideanCLM_planarRot (θ : ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (planarRot θ)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact (norm_planarRot_toEuclideanLin θ x).le) ?_
  have h := (toEuclideanCLM (𝕜 := ℝ) (planarRot θ)).le_opNorm (EuclideanSpace.single 0 1)
  have h1 : ‖(planarRot θ).toEuclideanLin (EuclideanSpace.single 0 1)‖ = 1 := by
    rw [norm_planarRot_toEuclideanLin]; simp
  simpa [h1] using h

/-- Exact exponential of a scaled $2 \times 2$ damped-oscillator block. -/
theorem exp_smul_dampedOscillatorBlock (γ ω t : ℝ) :
    exp (t • dampedOscillatorBlock γ ω) = Real.exp (-γ * t) • planarRot (ω * t) := by
  have hsplit : t • dampedOscillatorBlock γ ω =
      (-γ * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + rotGen2 (-(ω * t)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    exp_real_smul_one_matrix, Matrix.smul_mul, Matrix.one_mul]
  congr 1; rw [exp_rotGen2]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem norm_exp_smul_dampedOscillatorBlock_toEuclideanLin (γ ω t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(exp (t • dampedOscillatorBlock γ ω)).toEuclideanLin x‖ = Real.exp (-γ * t) * ‖x‖ := by
  rw [exp_smul_dampedOscillatorBlock, map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_planarRot_toEuclideanLin]

theorem norm_toEuclideanCLM_exp_smul_dampedOscillatorBlock (γ ω t : ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • dampedOscillatorBlock γ ω))‖ = Real.exp (-γ * t) := by
  rw [exp_smul_dampedOscillatorBlock, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_toEuclideanCLM_planarRot, mul_one]

end DampedOscillatorBlock

/-! ### Modal Block-Diagonal Damped-Oscillator Matrices -/

section ModalDampedMatrix
variable {κ : Type*} [DecidableEq κ]

/-- Block-diagonal real matrix on `κ × Fin 2` with blocks `dampedOscillatorBlock (γ i) (ω i)`. -/
def modalDampedMatrix (γ ω : κ → ℝ) : Matrix (κ × Fin 2) (κ × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then dampedOscillatorBlock (γ p.1) (ω p.1) p.2 q.2 else 0

theorem modalDampedMatrix_def (γ ω : κ → ℝ) : modalDampedMatrix γ ω = Matrix.of fun p q ↦
    if p.1 = q.1 then dampedOscillatorBlock (γ p.1) (ω p.1) p.2 q.2 else 0 := by rfl

@[simp, grind =] theorem modalDampedMatrix_apply (γ ω : κ → ℝ) (p q : κ × Fin 2) :
    modalDampedMatrix γ ω p q =
      if p.1 = q.1 then dampedOscillatorBlock (γ p.1) (ω p.1) p.2 q.2 else 0 := by rfl

/-- Softplus-parameterized modal damped-oscillator matrix (`γ i = Real.softplus (u i) > 0`). -/
def softplusModalDampedMatrix (u ω : κ → ℝ) : Matrix (κ × Fin 2) (κ × Fin 2) ℝ :=
  modalDampedMatrix (fun i ↦ Real.softplus (u i)) ω

theorem softplusModalDampedMatrix_def (u ω : κ → ℝ) :
    softplusModalDampedMatrix u ω = modalDampedMatrix (fun i ↦ Real.softplus (u i)) ω := by rfl

@[simp, grind =] theorem softplusModalDampedMatrix_apply (u ω : κ → ℝ) (p q : κ × Fin 2) :
    softplusModalDampedMatrix u ω p q =
      if p.1 = q.1 then dampedOscillatorBlock (Real.softplus (u p.1)) (ω p.1) p.2 q.2
      else 0 := by rfl

variable [Fintype κ]

/-- Exact exponential of a scaled modal block-diagonal damped-oscillator matrix. -/
theorem exp_smul_modalDampedMatrix (γ ω : κ → ℝ) (t : ℝ) :
    exp (t • modalDampedMatrix γ ω) = Matrix.of fun p q ↦
      if p.1 = q.1 then (Real.exp (-γ p.1 * t) • planarRot (ω p.1 * t)) p.2 q.2 else 0 := by
  have hpow : ∀ k : ℕ, (t • modalDampedMatrix γ ω) ^ k = Matrix.of fun p q ↦
      if p.1 = q.1 then ((t • dampedOscillatorBlock (γ p.1) (ω p.1)) ^ k) p.2 q.2 else 0 := by
    intro k; induction k with
    | zero => ext ⟨i, r⟩ ⟨j, s⟩; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, ih]; ext ⟨i, r⟩ ⟨j, s⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, of_apply, Matrix.smul_apply,
        modalDampedMatrix_apply]
      by_cases hij : i = j
      · subst hij; rw [Finset.sum_eq_single i]
        · simp [Matrix.mul_apply, pow_succ]
        · intro x _ hxi; simp [hxi.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hix : i = x
        · subst hix; simp [hij]
        · simp [hix]
  ext ⟨i, r⟩ ⟨j, s⟩; by_cases hij : i = j
  · subst hij; simp only [of_apply, ↓reduceIte]; rw [← exp_smul_dampedOscillatorBlock]
    exact exp_apply_eq_of_forall_pow_apply_eq _ _ (i, r) (i, s) r s fun k ↦ by simp [hpow k]
  · simp only [of_apply, hij, ↓reduceIte]
    refine (exp_series_hasSum_exp_apply (t • modalDampedMatrix γ ω) (i, r) (j, s)).unique ?_
    rw [show (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((t • modalDampedMatrix γ ω) ^ k) (i, r) (j, s)) =
      fun _ ↦ 0 from funext fun k ↦ by simp [hpow k, hij]]
    exact hasSum_zero

theorem exp_smul_modalDampedMatrix_pow (γ ω : κ → ℝ) (t : ℝ) (m : ℕ) :
    exp (t • modalDampedMatrix γ ω) ^ m = exp (((m : ℝ) * t) • modalDampedMatrix γ ω) :=
  exp_smul_pow_eq (modalDampedMatrix γ ω) t m

/-- Quadratic form of `modalDampedMatrix γ ω` decoupled across the `2 × 2` blocks. -/
theorem inner_modalDampedMatrix_toEuclideanLin (γ ω : κ → ℝ)
    (x : EuclideanSpace ℝ (κ × Fin 2)) :
    ⟪x, (modalDampedMatrix γ ω).toEuclideanLin x⟫_ℝ =
      ∑ i : κ, -γ i * (x (i, 0) ^ 2 + x (i, 1) ^ 2) := by
  change ⟪x, toEuclideanCLM (𝕜 := ℝ) (modalDampedMatrix γ ω) x⟫_ℝ = _
  rw [inner_toEuclideanCLM]; simp only [dotProduct, mulVec, Fintype.sum_prod_type,
    modalDampedMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, dampedOscillatorBlock_zero_zero, dampedOscillatorBlock_zero_one,
    dampedOscillatorBlock_one_zero, dampedOscillatorBlock_one_one]; ring

theorem isDissipative_modalDampedMatrix_iff (γ ω : κ → ℝ) :
    (modalDampedMatrix γ ω).IsDissipative ↔ ∀ i : κ, 0 ≤ γ i := by
  rw [isDissipative_iff]; refine ⟨fun h i ↦ ?_, fun hγ x ↦ ?_⟩
  · have hi := h (EuclideanSpace.single (i, (0 : Fin 2)) 1)
    rw [inner_modalDampedMatrix_toEuclideanLin, Finset.sum_eq_single i] at hi
    · simpa [EuclideanSpace.single] using hi
    · intro j _ hji; simp [EuclideanSpace.single, hji]
    · intro hni; exact absurd (Finset.mem_univ i) hni
  · rw [inner_modalDampedMatrix_toEuclideanLin]
    exact Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ i)) (by positivity)

theorem isDissipative_softplusModalDampedMatrix (u ω : κ → ℝ) :
    (softplusModalDampedMatrix u ω).IsDissipative :=
  (isDissipative_modalDampedMatrix_iff _ _).mpr fun i ↦ Real.softplus_nonneg (u i)

/-- `-softplusModalDampedMatrix u ω` is strictly accretive for all unconstrained `u, ω`. -/
theorem isStrictlyAccretive_neg_softplusModalDampedMatrix (u ω : κ → ℝ) :
    (-softplusModalDampedMatrix u ω).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff]; intro x hx
  simp only [map_neg, LinearMap.neg_apply, inner_neg_right, RCLike.re_to_real,
    softplusModalDampedMatrix_def, inner_modalDampedMatrix_toEuclideanLin, ← Finset.sum_neg_distrib]
  have hpos : 0 < ∑ i : κ, (x (i, 0) ^ 2 + x (i, 1) ^ 2) := by
    have hn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at hn
    exact hn.trans_eq (Finset.sum_congr rfl fun i _ ↦ by simp [Fin.sum_univ_two])
  obtain ⟨i₀, hi₀⟩ : ∃ i : κ, 0 < x (i, 0) ^ 2 + x (i, 1) ^ 2 := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦
      le_antisymm (hall i) (by positivity)]
  exact Finset.sum_pos' (fun i _ ↦ by
      rw [neg_mul, neg_neg]; exact mul_nonneg (Real.softplus_nonneg _) (by positivity))
    ⟨i₀, Finset.mem_univ i₀, by rw [neg_mul, neg_neg]; exact mul_pos (Real.softplus_pos _) hi₀⟩

/-- Exact squared Euclidean norm of `exp (t • modalDampedMatrix γ ω) x`, decomposed by mode. -/
theorem norm_sq_exp_smul_modalDampedMatrix_toEuclideanLin (γ ω : κ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (κ × Fin 2)) :
    ‖(exp (t • modalDampedMatrix γ ω)).toEuclideanLin x‖ ^ 2 =
      ∑ i : κ, Real.exp (-γ i * t) ^ 2 * (x (i, 0) ^ 2 + x (i, 1) ^ 2) := by
  rw [exp_smul_modalDampedMatrix, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.sum_univ_two, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, of_apply,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Matrix.smul_apply, smul_eq_mul, planarRot_zero_zero, planarRot_zero_one, planarRot_one_zero,
    planarRot_one_one, Real.norm_eq_abs, sq_abs]
  nlinarith [Real.cos_sq_add_sin_sq (ω i * t)]

theorem norm_exp_smul_modalDampedMatrix_single (γ ω : κ → ℝ) (t : ℝ) (i : κ) (r : Fin 2) :
    ‖(exp (t • modalDampedMatrix γ ω)).toEuclideanLin (EuclideanSpace.single (i, r) 1)‖ =
      Real.exp (-γ i * t) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp ?_
  rw [norm_sq_exp_smul_modalDampedMatrix_toEuclideanLin, Finset.sum_eq_single i]
  · fin_cases r <;> simp [EuclideanSpace.single]
  · intro j _ hji; simp [EuclideanSpace.single, hji]
  · intro hni; exact absurd (Finset.mem_univ i) hni

/-- Exact Euclidean operator norm of `exp (t • modalDampedMatrix γ ω)` for nonempty `κ`. -/
theorem norm_toEuclideanCLM_exp_smul_modalDampedMatrix [Nonempty κ] (γ ω : κ → ℝ) (t : ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • modalDampedMatrix γ ω))‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i : κ ↦ Real.exp (-γ i * t)) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i : κ ↦ Real.exp (-γ i * t))
  have hM : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty κ›
    exact (Real.exp_pos _).le.trans
      (Finset.le_sup' (f := fun i : κ ↦ Real.exp (-γ i * t)) (Finset.mem_univ i₀))
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp ?_)
    (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · change ‖(exp (t • modalDampedMatrix γ ω)).toEuclideanLin x‖ ^ 2 ≤ _
    rw [norm_sq_exp_smul_modalDampedMatrix_toEuclideanLin, mul_pow, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show (∑ r : Fin 2, ‖x (i, r)‖ ^ 2) = x (i, 0) ^ 2 + x (i, 1) ^ 2 by simp [Fin.sum_univ_two]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Finset.le_sup' (f := fun j : κ ↦ Real.exp (-γ j * t)) (Finset.mem_univ i)) 2) (by positivity)
  · have h := (toEuclideanCLM (𝕜 := ℝ) (exp (t • modalDampedMatrix γ ω))).le_opNorm
      (EuclideanSpace.single (i, 0) 1)
    change ‖(exp (t • modalDampedMatrix γ ω)).toEuclideanLin _‖ ≤ _ at h
    rw [norm_exp_smul_modalDampedMatrix_single] at h; simpa using h

/-- Strict contraction of `softplusModalDampedMatrix u ω` for every `t > 0` and nonempty `κ`. -/
theorem norm_toEuclideanCLM_exp_smul_softplusModalDampedMatrix_lt_one [Nonempty κ]
    (u ω : κ → ℝ) {t : ℝ} (ht : 0 < t) :
    ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • softplusModalDampedMatrix u ω))‖ < 1 := by
  rw [softplusModalDampedMatrix_def, norm_toEuclideanCLM_exp_smul_modalDampedMatrix,
    Finset.sup'_lt_iff]
  exact fun i _ ↦ Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.softplus_pos (u i))) ht)

/-- **Growth dichotomy for modal damped-oscillator matrices** (`0 < t`, nonempty `κ`). -/
theorem one_lt_norm_toEuclideanCLM_exp_smul_modalDampedMatrix_iff [Nonempty κ]
    (γ ω : κ → ℝ) {t : ℝ} (ht : 0 < t) :
    1 < ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • modalDampedMatrix γ ω))‖ ↔ ∃ i : κ, γ i < 0 := by
  rw [norm_toEuclideanCLM_exp_smul_modalDampedMatrix, Finset.lt_sup'_iff]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, by nlinarith [Real.one_lt_exp_iff.mp hi]⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, Real.one_lt_exp_iff.mpr (mul_pos (neg_pos.mpr hi) ht)⟩⟩

theorem exp_pow_le_norm_toEuclideanCLM_exp_smul_modalDampedMatrix_pow (γ ω : κ → ℝ)
    (t : ℝ) (i₀ : κ) (m : ℕ) :
    Real.exp (-γ i₀ * t) ^ m ≤ ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • modalDampedMatrix γ ω) ^ m)‖ := by
  have : Nonempty κ := ⟨i₀⟩
  rw [exp_smul_modalDampedMatrix_pow, norm_toEuclideanCLM_exp_smul_modalDampedMatrix,
    ← Real.exp_nat_mul, show (m : ℝ) * (-γ i₀ * t) = -γ i₀ * ((m : ℝ) * t) by ring]
  exact Finset.le_sup' (f := fun i : κ ↦ Real.exp (-γ i * ((m : ℝ) * t))) (Finset.mem_univ i₀)

/-- Unstable mode divergence: if `0 < t` and `γ i₀ < 0`, powers diverge exponentially. -/
theorem tendsto_norm_toEuclideanCLM_exp_smul_modalDampedMatrix_pow_atTop (γ ω : κ → ℝ)
    {t : ℝ} (ht : 0 < t) {i₀ : κ} (hγ : γ i₀ < 0) :
    Tendsto (fun m : ℕ ↦ ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • modalDampedMatrix γ ω) ^ m)‖)
      atTop atTop :=
  tendsto_atTop_mono
    (fun m ↦ exp_pow_le_norm_toEuclideanCLM_exp_smul_modalDampedMatrix_pow γ ω t i₀ m)
    (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr (mul_pos (neg_pos.mpr hγ) ht)))

end ModalDampedMatrix

/-! ### Non-Normal Hurwitz Transient-Growth Witness on `Fin 2` -/

section HurwitzTransientGrowth

/-- Non-normal Hurwitz-stable $2 \times 2$ matrix `[[-1, 4], [0, -1]]`: non-dissipative, exhibits
transient amplification `‖exp ((1/2) • A)‖₂ > 1`, yet its powers decay to `0`. -/
def hurwitzTransientGrowthFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => -1 | 0, 1 => 4 | 1, 0 => 0 | 1, 1 => -1

theorem hurwitzTransientGrowthFinTwo_def : hurwitzTransientGrowthFinTwo =
    Matrix.of fun | 0, 0 => -1 | 0, 1 => 4 | 1, 0 => 0 | 1, 1 => -1 := by rfl

@[simp, grind =] theorem hurwitzTransientGrowthFinTwo_zero_zero :
    hurwitzTransientGrowthFinTwo 0 0 = -1 := by rfl

@[simp, grind =] theorem hurwitzTransientGrowthFinTwo_zero_one :
    hurwitzTransientGrowthFinTwo 0 1 = 4 := by rfl

@[simp, grind =] theorem hurwitzTransientGrowthFinTwo_one_zero :
    hurwitzTransientGrowthFinTwo 1 0 = 0 := by rfl

@[simp, grind =] theorem hurwitzTransientGrowthFinTwo_one_one :
    hurwitzTransientGrowthFinTwo 1 1 = -1 := by rfl

private lemma exp_smul_nilpotentShiftFinTwo (c : ℝ) :
    exp (c • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)) =
      1 + c • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ) := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
  have hsq : N ^ 2 = 0 := by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  open scoped Matrix.Norms.Operator in rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only; rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    simp only [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, smul_pow, hsq, smul_zero, zero_mul, smul_zero]]
  simp [Finset.sum_range_succ, Nat.factorial]

/-- Explicit matrix exponential of `t • hurwitzTransientGrowthFinTwo`. -/
theorem exp_smul_hurwitzTransientGrowthFinTwo (t : ℝ) :
    exp (t • hurwitzTransientGrowthFinTwo) = Real.exp (-t) • Matrix.of (fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 1 | 0, 1 => 4 * t | 1, 0 => 0 | 1, 1 => 1) := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
  have hsplit : t • hurwitzTransientGrowthFinTwo =
      (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (4 * t) • N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N]; ring
  rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    exp_real_smul_one_matrix, exp_smul_nilpotentShiftFinTwo, Matrix.smul_mul, Matrix.one_mul]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `hurwitzTransientGrowthFinTwo` is not dissipative. -/
theorem not_isDissipative_hurwitzTransientGrowthFinTwo :
    ¬ hurwitzTransientGrowthFinTwo.IsDissipative := by
  rw [isDissipative_iff_dotProduct]; intro h; have h1 := h (fun _ ↦ (1 : ℝ))
  simp only [dotProduct, mulVec, Fin.sum_univ_two, hurwitzTransientGrowthFinTwo_zero_zero,
    hurwitzTransientGrowthFinTwo_zero_one, hurwitzTransientGrowthFinTwo_one_zero,
    hurwitzTransientGrowthFinTwo_one_one] at h1; norm_num at h1

/-- Transient amplification witness at `t = 1 / 2`: `1 < ‖exp ((1 / 2) • A)‖₂`. -/
theorem one_lt_norm_toEuclideanCLM_exp_half_hurwitzTransientGrowthFinTwo :
    1 < ‖toEuclideanCLM (𝕜 := ℝ) (exp ((1 / 2 : ℝ) • hurwitzTransientGrowthFinTwo))‖ := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hnorm_sq : ‖(exp ((1 / 2 : ℝ) • hurwitzTransientGrowthFinTwo)).toEuclideanLin e₁‖ ^ 2 =
      5 * Real.exp (-1) := by
    rw [exp_smul_hurwitzTransientGrowthFinTwo, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, e₁, EuclideanSpace.single,
      PiLp.ofLp_single, Pi.single_apply, Real.norm_eq_abs, sq_abs, show (0 : Fin 2) ≠ 1 by decide,
      ↓reduceIte, mul_zero, zero_add, mul_one, Matrix.smul_apply, smul_eq_mul, of_apply]
    have hsq : Real.exp (-(1 / 2 : ℝ)) ^ 2 = Real.exp (-1) := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [hsq]
  have hgt : 1 < 5 * Real.exp (-1) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos 1)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hv : 1 < ‖(exp ((1 / 2 : ℝ) • hurwitzTransientGrowthFinTwo)).toEuclideanLin e₁‖ := by
    nlinarith [norm_nonneg ((exp ((1 / 2 : ℝ) • hurwitzTransientGrowthFinTwo)).toEuclideanLin e₁)]
  have hle := (toEuclideanCLM (𝕜 := ℝ)
    (exp ((1 / 2 : ℝ) • hurwitzTransientGrowthFinTwo))).le_opNorm e₁
  rw [show ‖e₁‖ = 1 by simp [e₁], mul_one] at hle; exact hv.trans_le hle

/-- Asymptotic decay despite transient growth: for every `t > 0`, powers converge to `0`. -/
theorem tendsto_norm_toEuclideanCLM_exp_pow_hurwitzTransientGrowthFinTwo {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ ↦ ‖toEuclideanCLM (𝕜 := ℝ)
      (exp (t • hurwitzTransientGrowthFinTwo) ^ m)‖) atTop (nhds 0) := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
  have hN_le : ‖toEuclideanCLM (𝕜 := ℝ) N‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp ?_
      change ‖N.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, N]; nlinarith [sq_nonneg (x 0)]
  have hbound : ∀ m : ℕ, ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • hurwitzTransientGrowthFinTwo) ^ m)‖ ≤
      Real.exp (-((m : ℝ) * t)) * (1 + 4 * ((m : ℝ) * t)) := fun m ↦ by
    rw [exp_smul_pow_eq]
    have hsplit : exp (((m : ℝ) * t) • hurwitzTransientGrowthFinTwo) =
        Real.exp (-((m : ℝ) * t)) • (1 + (4 * ((m : ℝ) * t)) • N) := by
      rw [exp_smul_hurwitzTransientGrowthFinTwo]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [N]
    rw [hsplit, map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, map_add, map_one,
      map_smul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      ContinuousLinearMap.norm_id_le ?_)) (Real.exp_pos _).le
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hN_le
  have htend_u : Tendsto (fun u : ℝ ↦ Real.exp (-u) * (1 + 4 * u)) atTop (nhds 0) := by
    rw [show (fun u : ℝ ↦ Real.exp (-u) * (1 + 4 * u)) =
      fun u : ℝ ↦ Real.exp (-u) + 4 * (u * Real.exp (-u)) by ext u; ring]
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).add
      ((by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
        Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (nhds 0)).const_mul 4)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (htend_u.comp (Filter.Tendsto.atTop_mul_const ht tendsto_natCast_atTop_atTop))

theorem tendsto_norm_toEuclideanCLM_exp_half_pow_hurwitzTransientGrowthFinTwo :
    Tendsto (fun m : ℕ ↦ ‖toEuclideanCLM (𝕜 := ℝ)
      (exp ((1 / 2 : ℝ) • hurwitzTransientGrowthFinTwo) ^ m)‖) atTop (nhds 0) :=
  tendsto_norm_toEuclideanCLM_exp_pow_hurwitzTransientGrowthFinTwo (by norm_num)

end HurwitzTransientGrowth

/-! ### Non-Vacuity and Separation Witnesses on `Fin 2` -/

section Witnesses

/-- Strictly dissipative and contractive witness on `Fin 2`: `dampedOscillatorBlock 1 1`. -/
theorem exists_strictlyDissipative_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsDissipative ∧ (-A).IsStrictlyAccretive ∧
      ∀ t : ℝ, 0 < t → ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • A))‖ < 1 := by
  refine ⟨dampedOscillatorBlock 1 1, (isDissipative_dampedOscillatorBlock_iff 1 1).mpr zero_le_one,
    ?_, fun t ht ↦ by rw [norm_toEuclideanCLM_exp_smul_dampedOscillatorBlock]; exact
      Real.exp_lt_one_iff.mpr (by linarith)⟩
  rw [isStrictlyAccretive_iff]; intro x hx
  simp only [map_neg, LinearMap.neg_apply, inner_neg_right, RCLike.re_to_real,
    inner_dampedOscillatorBlock_toEuclideanLin]
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hx)]

/-- Boundary skew-isometry witness on `Fin 2`: `dampedOscillatorBlock 0 1`. -/
theorem exists_skewIsometry_dissipative_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A ≠ 0 ∧ A.IsDissipative ∧ ¬ (-A).IsStrictlyAccretive ∧
      ∀ t : ℝ, ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • A))‖ = 1 := by
  refine ⟨dampedOscillatorBlock 0 1, fun h0 ↦ by simpa using congrFun (congrFun h0 0) 1,
    (isDissipative_dampedOscillatorBlock_iff 0 1).mpr le_rfl, ?_,
    fun t ↦ by rw [norm_toEuclideanCLM_exp_smul_dampedOscillatorBlock]; simp⟩
  rw [isStrictlyAccretive_iff]; intro hs
  have hx := hs (EuclideanSpace.single 0 1) (fun h0 ↦ by
    have hn : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
    simp [h0] at hn)
  simp only [map_neg, LinearMap.neg_apply, inner_neg_right, RCLike.re_to_real,
    inner_dampedOscillatorBlock_toEuclideanLin, neg_zero, zero_mul, lt_self_iff_false] at hx

/-- Non-tautology witness on `Fin 2`: `dampedOscillatorBlock (-1) 0`. -/
theorem exists_not_isDissipative_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, ¬ A.IsDissipative ∧
      ∀ t : ℝ, 0 < t → 1 < ‖toEuclideanCLM (𝕜 := ℝ) (exp (t • A))‖ :=
  ⟨dampedOscillatorBlock (-1) 0, by rw [isDissipative_dampedOscillatorBlock_iff]; norm_num,
    fun t ht ↦ by rw [norm_toEuclideanCLM_exp_smul_dampedOscillatorBlock]; exact
      Real.one_lt_exp_iff.mpr (by linarith)⟩

end Witnesses

end Matrix
