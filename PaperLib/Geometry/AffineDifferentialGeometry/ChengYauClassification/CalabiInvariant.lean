module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.DirectionalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Calabi's Third-Derivative Scalar Invariant and Affine Invariance

This file defines Calabi's affine-invariant third-derivative quantity
`S_u(x) = ∑ u^{ip} u^{jq} u^{kr} u_{ijk} u_{pqr}` for smooth strictly convex functions on
`EuclideanSpace ℝ (Fin n)`, establishes its smoothness (`contDiffAt_calabiS`), proves its
exact invariance under invertible affine coordinate changes (`calabiS_comp_affine`), and bounds
`‖iteratedFDeriv ℝ 3 u x‖` by `Λ * √Λ * √(calabiS u x)` (`norm_iteratedFDeriv_three_le_of_calabiS`).

## Main declarations

- `TauCeti.stdBasis`: standard orthonormal basis `EuclideanSpace.basisFun (Fin n) ℝ`.
- `PaperLib.ChengYauClassification.calabiS`: Calabi's scalar third-derivative invariant `S_u(x)`.
- `TauCeti.calabiS_comp_affine`: affine invariance of `calabiS`.
- `TauCeti.norm_iteratedFDeriv_three_le_of_calabiS`: pointwise `‖D³ u(x)‖` bound from `calabiS`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace TauCeti

/-- The standard orthonormal basis of `EuclideanSpace ℝ (Fin n)`. -/
abbrev stdBasis (n : ℕ) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  EuclideanSpace.basisFun (Fin n) ℝ

end TauCeti

namespace PaperLib.ChengYauClassification

section CalabiDef

open TauCeti

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Calabi's third-derivative scalar invariant
`S_u(x) = ∑ u^{ip}(x) u^{jq}(x) u^{kr}(x) u_{ijk}(x) u_{pqr}(x)` computed in `stdBasis n`. -/
def calabiS (u : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
    (hessMat (stdBasis n) u x)⁻¹ i p *
    (hessMat (stdBasis n) u x)⁻¹ j q *
    (hessMat (stdBasis n) u x)⁻¹ k r *
    dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) u)) x *
    dirDeriv (stdBasis n p) (dirDeriv (stdBasis n q) (dirDeriv (stdBasis n r) u)) x

end CalabiDef

end PaperLib.ChengYauClassification

namespace TauCeti

open PaperLib.ChengYauClassification

section CalabiQuantity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

@[simp]
lemma calabiS_def (u : E → ℝ) (x : E) :
    calabiS u x =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
        (hessMat (stdBasis n) u x)⁻¹ i p *
        (hessMat (stdBasis n) u x)⁻¹ j q *
        (hessMat (stdBasis n) u x)⁻¹ k r *
        dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) u)) x *
        dirDeriv (stdBasis n p) (dirDeriv (stdBasis n q) (dirDeriv (stdBasis n r) u)) x := rfl

lemma calabiS_at_id {u : E → ℝ} {x : E} (hid : hessMat (stdBasis n) u x = 1) :
    calabiS u x =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) u)) x) ^ 2 := by
  have hinv : (hessMat (stdBasis n) u x)⁻¹ = 1 := by
    rw [hid]; exact Matrix.inv_eq_right_inv (by simp)
  rw [calabiS_def, hinv]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp [sq]
      · intro r _ hrk; simp [Ne.symm hrk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro q _ hqj; simp [Ne.symm hqj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro p _ hpi; simp [Ne.symm hpi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma contDiffAt_calabiS {u : E → ℝ} {x : E} {r : ℕ∞ω}
    (hu : ContDiffAt ℝ (r + 3) u x) (hdet : (fderiv ℝ (∇ u) x).det ≠ 0) :
    ContDiffAt ℝ r (calabiS u) x := by
  have hu2 : ContDiffAt ℝ (r + 2) u x := hu.of_le (add_le_add_right (by norm_num) r)
  have hinv : ∀ a c : Fin n, ContDiffAt ℝ r (fun y ↦ (hessMat (stdBasis n) u y)⁻¹ a c) x :=
    fun a c ↦ contDiffAt_hessMat_inv_entry (stdBasis n) hu2 hdet a c
  have hu3 : ∀ a b c : Fin n, ContDiffAt ℝ r
      (dirDeriv (stdBasis n a) (dirDeriv (stdBasis n b) (dirDeriv (stdBasis n c) u))) x :=
    fun a b c ↦ contDiffAt_dirDeriv (contDiffAt_dirDeriv (contDiffAt_dirDeriv
      (hu.of_le (by
        have h3 : (1 : ℕ∞ω) + 1 + 1 = 3 := by norm_num
        rw [add_assoc, add_assoc, ← add_assoc (1 : ℕ∞ω), h3]))))
  unfold calabiS
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
    ContDiffAt.sum fun p _ ↦ ContDiffAt.sum fun q _ ↦ ContDiffAt.sum fun s _ ↦ ?_
  exact ((((hinv i p).mul (hinv j q)).mul (hinv k s)).mul (hu3 i j k)).mul (hu3 p q s)

lemma dirDeriv_smul_vec (c : ℝ) (v : E) (f : E → ℝ) (x : E) :
    dirDeriv (c • v) f x = c * dirDeriv v f x := by
  simp [dirDeriv_apply]

lemma dirDeriv_sum_vec {ι : Type*} (s : Finset ι) (v : ι → E) (f : E → ℝ) (x : E) :
    dirDeriv (∑ i ∈ s, v i) f x = ∑ i ∈ s, dirDeriv (v i) f x := by
  simp [dirDeriv_apply]

lemma dirDeriv_comp_affine {u : E → ℝ} (x₀ : E) (A : E →L[ℝ] E) {y : E}
    (hu : DifferentiableAt ℝ u (x₀ + A y)) (v : E) :
    dirDeriv v (fun z ↦ u (x₀ + A z)) y = dirDeriv (A v) u (x₀ + A y) := by
  have hφ : HasFDerivAt (fun z ↦ x₀ + A z) A y := A.hasFDerivAt.const_add x₀
  have hcomp := (hu.hasFDerivAt.comp y hφ).fderiv
  simpa [dirDeriv_apply, Function.comp_def] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hcomp

lemma dirDeriv_dirDeriv_comp_affine {u : E → ℝ} (x₀ : E) (A : E →L[ℝ] E) {y : E}
    (hu : ContDiffAt ℝ 2 u (x₀ + A y)) (v w : E) :
    dirDeriv v (dirDeriv w (fun z ↦ u (x₀ + A z))) y =
      dirDeriv (A v) (dirDeriv (A w) u) (x₀ + A y) := by
  have hφ_cont : ContinuousAt (fun z ↦ x₀ + A z) y :=
    continuousAt_const.add A.continuous.continuousAt
  have hev : dirDeriv w (fun z ↦ u (x₀ + A z)) =ᶠ[𝓝 y]
      fun z ↦ dirDeriv (A w) u (x₀ + A z) :=
    (hφ_cont.eventually (hu.eventually (by simp))).mono fun z hz ↦
      dirDeriv_comp_affine x₀ A (hz.differentiableAt (by norm_num)) w
  rw [dirDeriv_congr_of_eventuallyEq hev]
  exact dirDeriv_comp_affine x₀ A
    ((contDiffAt_dirDeriv (r := 1) (hu.of_le (by norm_num))).differentiableAt one_ne_zero) v

lemma dirDeriv_three_comp_affine {u : E → ℝ} (x₀ : E) (A : E →L[ℝ] E) {y : E}
    (hu : ContDiffAt ℝ 3 u (x₀ + A y)) (v₁ v₂ v₃ : E) :
    dirDeriv v₁ (dirDeriv v₂ (dirDeriv v₃ (fun z ↦ u (x₀ + A z)))) y =
      dirDeriv (A v₁) (dirDeriv (A v₂) (dirDeriv (A v₃) u)) (x₀ + A y) := by
  have hφ_cont : ContinuousAt (fun z ↦ x₀ + A z) y :=
    continuousAt_const.add A.continuous.continuousAt
  have hev : dirDeriv v₂ (dirDeriv v₃ (fun z ↦ u (x₀ + A z))) =ᶠ[𝓝 y]
      fun z ↦ dirDeriv (A v₂) (dirDeriv (A v₃) u) (x₀ + A z) :=
    (hφ_cont.eventually (hu.eventually (by simp))).mono fun z hz ↦
      dirDeriv_dirDeriv_comp_affine x₀ A (hz.of_le (by norm_num)) v₂ v₃
  rw [dirDeriv_congr_of_eventuallyEq hev]
  exact dirDeriv_comp_affine x₀ A
    ((contDiffAt_dirDeriv (r := 1) (contDiffAt_dirDeriv (r := 2)
      (hu.of_le (by norm_num)))).differentiableAt one_ne_zero) v₁

lemma coordMatrix_apply_stdBasis (A : E →L[ℝ] E) (j : Fin n) :
    A (stdBasis n j) = ∑ p : Fin n, coordMatrix A p j • stdBasis n p := by
  have h := ((stdBasis n).sum_repr' (A (stdBasis n j))).symm
  rw [h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  rw [coordMatrix_apply_eq]
  simp [stdBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

lemma hessMat_stdBasis_eq_coordMatrix {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    hessMat (stdBasis n) u x = coordMatrix (fderiv ℝ (∇ u) x) := by
  ext i j
  rw [hessMat_apply, dirDeriv_dirDeriv_eq_inner_hessian hu, coordMatrix_apply_eq]
  have hsym := dirDeriv_comm (v := stdBasis n i) (w := stdBasis n j) hu
  rw [dirDeriv_dirDeriv_eq_inner_hessian hu, dirDeriv_dirDeriv_eq_inner_hessian hu] at hsym
  rw [hsym, real_inner_comm]
  simp [stdBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

lemma hessMat_comp_affine {u : E → ℝ} (x₀ : E) (A : E →L[ℝ] E) {y : E}
    (hu : ContDiffAt ℝ 2 u (x₀ + A y)) :
    hessMat (stdBasis n) (fun z ↦ u (x₀ + A z)) y =
      (coordMatrix A)ᵀ * hessMat (stdBasis n) u (x₀ + A y) * coordMatrix A := by
  ext i j
  rw [hessMat_apply, dirDeriv_dirDeriv_comp_affine x₀ A hu,
    coordMatrix_apply_stdBasis A i, coordMatrix_apply_stdBasis A j]
  have h2 : ∀ v : E, dirDeriv v (dirDeriv (∑ q : Fin n, coordMatrix A q j • stdBasis n q) u)
        (x₀ + A y) =
      ∑ q : Fin n, coordMatrix A q j * dirDeriv v (dirDeriv (stdBasis n q) u) (x₀ + A y) := by
    intro v
    have hev : dirDeriv (∑ q : Fin n, coordMatrix A q j • stdBasis n q) u =
        fun z ↦ ∑ q : Fin n, coordMatrix A q j * dirDeriv (stdBasis n q) u z := by
      funext z
      rw [dirDeriv_sum_vec]
      exact Finset.sum_congr rfl fun q _ ↦ dirDeriv_smul_vec _ _ _ _
    rw [hev, dirDeriv_sum Finset.univ
      (F := fun q z ↦ coordMatrix A q j * dirDeriv (stdBasis n q) u z)
      fun q _ ↦ (differentiableAt_const _).fun_mul
        ((contDiffAt_dirDeriv (r := 1) (hu.of_le (by norm_num))).differentiableAt one_ne_zero)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact dirDeriv_const_mul _
      ((contDiffAt_dirDeriv (r := 1) (hu.of_le (by norm_num))).differentiableAt one_ne_zero)
  rw [h2]
  simp_rw [dirDeriv_sum_vec, dirDeriv_smul_vec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul, hessMat_apply]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    rw [dirDeriv_comm (v := stdBasis n q) (w := stdBasis n p) hu]; ring

lemma hessMat_comp_posDefInvSqrt {u : E → ℝ} {x₀ : E} (hu : ContDiffAt ℝ 2 u x₀)
    (hSym : (fderiv ℝ (∇ u) x₀).toLinearMap.IsSymmetric)
    (hPos : ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ) :
    hessMat (stdBasis n) (fun z ↦ u (x₀ + posDefInvSqrt (fderiv ℝ (∇ u) x₀) z)) 0 = 1 := by
  let H := fderiv ℝ (∇ u) x₀
  let A := posDefInvSqrt H
  have hA_sym : (coordMatrix A)ᵀ = coordMatrix A := by
    have hH := (coordMatrix_isHermitian_iff A).mpr (isSymmetric_posDefInvSqrt hSym hPos)
    ext i j
    simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congrFun (congrFun hH i) j
  have h0 : x₀ + A 0 = x₀ := by simp
  have hu' : ContDiffAt ℝ 2 u (x₀ + A 0) := by rwa [h0]
  rw [hessMat_comp_affine x₀ A hu', h0, hessMat_stdBasis_eq_coordMatrix hu, hA_sym]
  have hcomp := congrArg coordMatrix (posDefInvSqrt_comp_self_comp_posDefInvSqrt hSym hPos)
  simpa only [coordMatrix_comp, coordMatrix_id, Matrix.mul_assoc] using hcomp

private lemma multilinear_map_update_sum {ι : Type*}
    (m : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ)
    (k : Fin 3) (v : Fin 3 → E) (s : Finset ι) (f : ι → E) :
    m (Function.update v k (∑ i ∈ s, f i)) = ∑ i ∈ s, m (Function.update v k (f i)) := by
  classical
  refine Finset.induction_on s ?_ fun a s ha ih ↦ ?_
  · rw [Finset.sum_empty, Finset.sum_empty]
    exact m.map_update_zero v k
  · rw [Finset.sum_insert ha, m.map_update_add, ih, Finset.sum_insert ha]

private lemma multilinear_expand_fin3 (m : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ)
    (v₁ v₂ v₃ : E) :
    m ![v₁, v₂, v₃] =
      ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
        ⟪stdBasis n p, v₁⟫_ℝ * ⟪stdBasis n q, v₂⟫_ℝ * ⟪stdBasis n r, v₃⟫_ℝ *
          m ![stdBasis n p, stdBasis n q, stdBasis n r] := by
  have h1 : ∀ (a b c : E),
      m ![∑ p : Fin n, ⟪stdBasis n p, a⟫_ℝ • stdBasis n p, b, c] =
      ∑ p : Fin n, ⟪stdBasis n p, a⟫_ℝ * m ![stdBasis n p, b, c] := fun a b c ↦ by
    have hu : Function.update ![0, b, c] 0 (∑ p : Fin n, ⟪stdBasis n p, a⟫_ℝ • stdBasis n p) =
        ![∑ p : Fin n, ⟪stdBasis n p, a⟫_ℝ • stdBasis n p, b, c] := by
      ext s; fin_cases s <;> rfl
    rw [← hu, multilinear_map_update_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [m.map_update_smul, smul_eq_mul]
    congr 2; ext s; fin_cases s <;> rfl
  have h2 : ∀ (a b c : E),
      m ![a, ∑ q : Fin n, ⟪stdBasis n q, b⟫_ℝ • stdBasis n q, c] =
      ∑ q : Fin n, ⟪stdBasis n q, b⟫_ℝ * m ![a, stdBasis n q, c] := fun a b c ↦ by
    have hu : Function.update ![a, 0, c] 1 (∑ q : Fin n, ⟪stdBasis n q, b⟫_ℝ • stdBasis n q) =
        ![a, ∑ q : Fin n, ⟪stdBasis n q, b⟫_ℝ • stdBasis n q, c] := by
      ext s; fin_cases s <;> rfl
    rw [← hu, multilinear_map_update_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [m.map_update_smul, smul_eq_mul]
    congr 2; ext s; fin_cases s <;> rfl
  have h3 : ∀ (a b c : E),
      m ![a, b, ∑ r : Fin n, ⟪stdBasis n r, c⟫_ℝ • stdBasis n r] =
      ∑ r : Fin n, ⟪stdBasis n r, c⟫_ℝ * m ![a, b, stdBasis n r] := fun a b c ↦ by
    have hu : Function.update ![a, b, 0] 2 (∑ r : Fin n, ⟪stdBasis n r, c⟫_ℝ • stdBasis n r) =
        ![a, b, ∑ r : Fin n, ⟪stdBasis n r, c⟫_ℝ • stdBasis n r] := by
      ext s; fin_cases s <;> rfl
    rw [← hu, multilinear_map_update_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [m.map_update_smul, smul_eq_mul]
    congr 2; ext s; fin_cases s <;> rfl
  have hr1 : ∑ p : Fin n, ⟪stdBasis n p, v₁⟫_ℝ • stdBasis n p = v₁ := (stdBasis n).sum_repr' v₁
  have hr2 : ∑ q : Fin n, ⟪stdBasis n q, v₂⟫_ℝ • stdBasis n q = v₂ := (stdBasis n).sum_repr' v₂
  have hr3 : ∑ r : Fin n, ⟪stdBasis n r, v₃⟫_ℝ • stdBasis n r = v₃ := (stdBasis n).sum_repr' v₃
  calc m ![v₁, v₂, v₃]
      = m ![∑ p : Fin n, ⟪stdBasis n p, v₁⟫_ℝ • stdBasis n p, v₂, v₃] := by rw [hr1]
    _ = ∑ p : Fin n, ⟪stdBasis n p, v₁⟫_ℝ * m ![stdBasis n p, v₂, v₃] := h1 v₁ v₂ v₃
    _ = ∑ p : Fin n, ⟪stdBasis n p, v₁⟫_ℝ *
          m ![stdBasis n p, ∑ q : Fin n, ⟪stdBasis n q, v₂⟫_ℝ • stdBasis n q, v₃] :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hr2]
    _ = ∑ p : Fin n, ∑ q : Fin n,
          ⟪stdBasis n p, v₁⟫_ℝ * (⟪stdBasis n q, v₂⟫_ℝ * m ![stdBasis n p, stdBasis n q, v₃]) :=
        Finset.sum_congr rfl fun p _ ↦ by rw [h2, Finset.mul_sum]
    _ = ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
          ⟪stdBasis n p, v₁⟫_ℝ * ⟪stdBasis n q, v₂⟫_ℝ * ⟪stdBasis n r, v₃⟫_ℝ *
            m ![stdBasis n p, stdBasis n q, stdBasis n r] := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        have hq : m ![stdBasis n p, stdBasis n q, v₃] =
            ∑ r : Fin n, ⟪stdBasis n r, v₃⟫_ℝ *
              m ![stdBasis n p, stdBasis n q, stdBasis n r] := by
          conv_lhs => rw [← hr3]
          exact h3 (stdBasis n p) (stdBasis n q) v₃
        rw [hq, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring

lemma dirDeriv_three_comp_affine_stdBasis {u : E → ℝ} (x₀ : E) (A : E →L[ℝ] E) {y : E}
    (hu : ContDiffAt ℝ 3 u (x₀ + A y)) (i j k : Fin n) :
    dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
        (dirDeriv (stdBasis n k) (fun z ↦ u (x₀ + A z)))) y =
      ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
        coordMatrix A p i * coordMatrix A q j * coordMatrix A r k *
          dirDeriv (stdBasis n p) (dirDeriv (stdBasis n q)
            (dirDeriv (stdBasis n r) u)) (x₀ + A y) := by
  rw [dirDeriv_three_comp_affine x₀ A hu,
    dirDeriv_three_eq_iteratedFDeriv_three hu,
    multilinear_expand_fin3]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun r _ ↦ ?_
  have hc : ∀ s t : Fin n, ⟪stdBasis n s, A (stdBasis n t)⟫_ℝ = coordMatrix A s t := fun s t ↦ by
    rw [coordMatrix_apply_eq]
    simp [stdBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [hc p i, hc q j, hc r k, dirDeriv_three_eq_iteratedFDeriv_three hu]

private lemma sum_bilinear_step {n : ℕ} (M g Hinv : Fin n → Fin n → ℝ) (U V : Fin n → ℝ)
    (hcontract : ∀ a a', ∑ i : Fin n, ∑ p : Fin n, M a i * g i p * M a' p = Hinv a a') :
    ∑ i : Fin n, ∑ p : Fin n, g i p * (∑ a : Fin n, M a i * U a) * (∑ a' : Fin n, M a' p * V a') =
      ∑ a : Fin n, ∑ a' : Fin n, Hinv a a' * U a * V a' := by
  have h1 : ∀ i p : Fin n,
      g i p * (∑ a, M a i * U a) * (∑ a', M a' p * V a') =
      ∑ a, ∑ a', (M a i * g i p * M a' p) * U a * V a' := fun i p ↦ by
    rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [h1]
  calc ∑ i, ∑ p, ∑ a, ∑ a', (M a i * g i p * M a' p) * U a * V a'
      = ∑ i, ∑ a, ∑ p, ∑ a', _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ p, ∑ a', _ := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ a', ∑ p, _ :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ i, ∑ p, _ := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ a', (∑ i, ∑ p, M a i * g i p * M a' p) * U a * V a' :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ by
          simp_rw [Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ by rw [hcontract]

/-- Affine invariance of Calabi's scalar `S_u`: for any invertible linear map `A : E →L[ℝ] E`,
`calabiS (fun z ↦ u (x₀ + A z)) y = calabiS u (x₀ + A y)`. -/
lemma calabiS_comp_affine {u : E → ℝ} (x₀ : E) (A : E →L[ℝ] E) {y : E}
    (hA : (coordMatrix A).det ≠ 0) (hu : ContDiffAt ℝ 3 u (x₀ + A y))
    (hdet : (fderiv ℝ (∇ u) (x₀ + A y)).det ≠ 0) :
    calabiS (fun z ↦ u (x₀ + A z)) y = calabiS u (x₀ + A y) := by
  set M : Matrix (Fin n) (Fin n) ℝ := coordMatrix A
  set H : Matrix (Fin n) (Fin n) ℝ := hessMat (stdBasis n) u (x₀ + A y)
  have hH_det : H.det ≠ 0 := by rwa [hessMat_det_eq (stdBasis n) (hu.of_le (by norm_num))]
  have hMt_det : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hinv_tilde :
      (hessMat (stdBasis n) (fun z ↦ u (x₀ + A z)) y)⁻¹ = M⁻¹ * H⁻¹ * Mᵀ⁻¹ := by
    rw [hessMat_comp_affine x₀ A (hu.of_le (by norm_num))]
    exact Matrix.inv_eq_right_inv (by
      have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hA)
      have h2 : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH_det)
      have h3 : Mᵀ * Mᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Mᵀ (isUnit_iff_ne_zero.mpr hMt_det)
      calc (Mᵀ * H * M) * (M⁻¹ * H⁻¹ * Mᵀ⁻¹)
          = Mᵀ * H * (M * M⁻¹) * H⁻¹ * Mᵀ⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Mᵀ * (H * H⁻¹) * Mᵀ⁻¹ := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Mᵀ * Mᵀ⁻¹ := by rw [h2, Matrix.mul_one]
        _ = 1 := h3)
  let Gmat : Matrix (Fin n) (Fin n) ℝ := M⁻¹ * H⁻¹ * Mᵀ⁻¹
  let g : Fin n → Fin n → ℝ := fun i p ↦ Gmat i p
  let hinv : Fin n → Fin n → ℝ := fun a b ↦ H⁻¹ a b
  have hcontract : ∀ a b : Fin n,
      ∑ i : Fin n, ∑ p : Fin n, M a i * g i p * M b p = hinv a b := fun a b ↦ by
    have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hA)
    have h3 : Mᵀ⁻¹ * Mᵀ = 1 := Matrix.nonsing_inv_mul Mᵀ (isUnit_iff_ne_zero.mpr hMt_det)
    have hmat : M * Gmat * Mᵀ = H⁻¹ := by
      dsimp only [Gmat]
      calc M * (M⁻¹ * H⁻¹ * Mᵀ⁻¹) * Mᵀ
          = (M * M⁻¹) * H⁻¹ * (Mᵀ⁻¹ * Mᵀ) := by simp only [Matrix.mul_assoc]
        _ = H⁻¹ := by rw [h1, h3, Matrix.one_mul, Matrix.mul_one]
    have hstep := congrFun (congrFun hmat a) b
    dsimp only [hinv]
    rw [← hstep]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, g]
    rw [Finset.sum_comm]
  let T : Fin n → Fin n → Fin n → ℝ := fun a b c ↦
    dirDeriv (stdBasis n a) (dirDeriv (stdBasis n b) (dirDeriv (stdBasis n c) u)) (x₀ + A y)
  let T1 : Fin n → Fin n → Fin n → ℝ := fun a j k ↦
    ∑ b, ∑ c, M b j * M c k * T a b c
  let T2 : Fin n → Fin n → Fin n → ℝ := fun a b k ↦
    ∑ c, M c k * T a b c
  have hTtilde : ∀ i j k : Fin n,
      dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
          (dirDeriv (stdBasis n k) (fun z ↦ u (x₀ + A z)))) y =
        ∑ a : Fin n, M a i * T1 a j k := fun i j k ↦ by
    rw [dirDeriv_three_comp_affine_stdBasis x₀ A hu i j k]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [T1, T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hT1 : ∀ a j k : Fin n, T1 a j k = ∑ b : Fin n, M b j * T2 a b k := fun a j k ↦ by
    dsimp only [T1, T2]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [calabiS_def, hinv_tilde]
  change (∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
    g i p * g j q * g k r *
      dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
        (dirDeriv (stdBasis n k) (fun z ↦ u (x₀ + A z)))) y *
      dirDeriv (stdBasis n p) (dirDeriv (stdBasis n q)
        (dirDeriv (stdBasis n r) (fun z ↦ u (x₀ + A z)))) y) =
    ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c', hinv a a' * hinv b b' * hinv c c' * T a b c * T a' b' c'
  simp_rw [hTtilde]
  -- Step 1: contract (i, p) -> (a, a')
  have hstep1 :
      (∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        g i p * g j q * g k r * (∑ a, M a i * T1 a j k) * (∑ a', M a' p * T1 a' q r)) =
      ∑ a, ∑ a', ∑ j, ∑ k, ∑ q, ∑ r,
        hinv a a' * (g j q * g k r * T1 a j k * T1 a' q r) := by
    have hreord :
        (∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
          g i p * g j q * g k r * (∑ a, M a i * T1 a j k) * (∑ a', M a' p * T1 a' q r)) =
        ∑ j, ∑ k, ∑ q, ∑ r,
          g j q * g k r *
            (∑ i, ∑ p, g i p * (∑ a, M a i * T1 a j k) * (∑ a', M a' p * T1 a' q r)) := by
      calc ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
              g i p * g j q * g k r * (∑ a, M a i * T1 a j k) * (∑ a', M a' p * T1 a' q r)
          = ∑ j, ∑ i, ∑ k, ∑ p, ∑ q, ∑ r, _ := Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, ∑ p, ∑ q, ∑ r, _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, ∑ q, ∑ p, ∑ r, _ :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ q, ∑ i, ∑ p, ∑ r, _ :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ q, ∑ i, ∑ r, ∑ p, _ :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ q, ∑ r, ∑ i, ∑ p, _ :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hreord]
    simp_rw [sum_bilinear_step (M := fun a i ↦ M a i) (Hinv := hinv) g _ _ hcontract]
    have hfac : ∀ j k q r : Fin n,
        g j q * g k r * (∑ a, ∑ a', hinv a a' * T1 a j k * T1 a' q r) =
        ∑ a, ∑ a', hinv a a' * (g j q * g k r * T1 a j k * T1 a' q r) := fun j k q r ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ ↦ by ring
    simp_rw [hfac]
    calc ∑ j, ∑ k, ∑ q, ∑ r, ∑ a, ∑ a', hinv a a' * (g j q * g k r * T1 a j k * T1 a' q r)
        = ∑ j, ∑ k, ∑ q, ∑ a, ∑ r, ∑ a', _ :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ a, ∑ q, ∑ r, ∑ a', _ :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ k, ∑ q, ∑ r, ∑ a', _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ j, ∑ k, ∑ q, ∑ r, ∑ a', _ := Finset.sum_comm
      _ = ∑ a, ∑ j, ∑ k, ∑ q, ∑ a', ∑ r, _ :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ j, ∑ k, ∑ a', ∑ q, ∑ r, _ :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ j, ∑ a', ∑ k, ∑ q, ∑ r, _ :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ a', ∑ j, ∑ k, ∑ q, ∑ r, _ := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  -- Step 2: contract (j, q) -> (b, b') inside each (a, a')
  have hstep2 : ∀ a a' : Fin n,
      (∑ j, ∑ k, ∑ q, ∑ r, g j q * g k r * T1 a j k * T1 a' q r) =
      ∑ b, ∑ b', ∑ k, ∑ r, hinv b b' * (g k r * T2 a b k * T2 a' b' r) := fun a a' ↦ by
    simp_rw [hT1]
    have hreord :
        (∑ j, ∑ k, ∑ q, ∑ r,
          g j q * g k r * (∑ b, M b j * T2 a b k) * (∑ b', M b' q * T2 a' b' r)) =
        ∑ k, ∑ r, g k r *
          (∑ j, ∑ q, g j q * (∑ b, M b j * T2 a b k) * (∑ b', M b' q * T2 a' b' r)) := by
      calc ∑ j, ∑ k, ∑ q, ∑ r,
              g j q * g k r * (∑ b, M b j * T2 a b k) * (∑ b', M b' q * T2 a' b' r)
          = ∑ k, ∑ j, ∑ q, ∑ r, _ := Finset.sum_comm
        _ = ∑ k, ∑ j, ∑ r, ∑ q, _ :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ k, ∑ r, ∑ j, ∑ q, _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hreord]
    simp_rw [sum_bilinear_step (M := fun b j ↦ M b j) (Hinv := hinv) g _ _ hcontract]
    have hfac : ∀ k r : Fin n,
        g k r * (∑ b, ∑ b', hinv b b' * T2 a b k * T2 a' b' r) =
        ∑ b, ∑ b', hinv b b' * (g k r * T2 a b k * T2 a' b' r) := fun k r ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ ↦ by ring
    simp_rw [hfac]
    calc ∑ k, ∑ r, ∑ b, ∑ b', hinv b b' * (g k r * T2 a b k * T2 a' b' r)
        = ∑ k, ∑ b, ∑ r, ∑ b', _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ b, ∑ k, ∑ r, ∑ b', _ := Finset.sum_comm
      _ = ∑ b, ∑ k, ∑ b', ∑ r, _ :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ b, ∑ b', ∑ k, ∑ r, _ := Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
  -- Step 3: contract (k, r) -> (c, c') inside each (a, a', b, b')
  have hstep3 : ∀ a a' b b' : Fin n,
      (∑ k, ∑ r, g k r * T2 a b k * T2 a' b' r) =
      ∑ c, ∑ c', hinv c c' * T a b c * T a' b' c' := fun a a' b b' ↦
    sum_bilinear_step (M := fun c k ↦ M c k) (Hinv := hinv) g _ _ hcontract
  rw [hstep1]
  have hcomb :
      (∑ a, ∑ a', ∑ j, ∑ k, ∑ q, ∑ r, hinv a a' * (g j q * g k r * T1 a j k * T1 a' q r)) =
      ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c',
        hinv a a' * hinv b b' * hinv c c' * T a b c * T a' b' c' := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
    simp_rw [← Finset.mul_sum, hstep2 a a']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    simp_rw [← Finset.mul_sum, hstep3 a a' b b']
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ ↦ by ring
  rw [hcomb]
  calc ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c',
          hinv a a' * hinv b b' * hinv c c' * T a b c * T a' b' c'
      = ∑ a, ∑ b, ∑ a', ∑ b', ∑ c, ∑ c', _ := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ a', ∑ c, ∑ b', ∑ c', _ :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun a' _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c', _ :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm

end CalabiQuantity

end TauCeti

namespace PaperLib.ChengYauClassification

section CalabiNonneg

open TauCeti

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

lemma calabiS_nonneg {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 3 u x)
    (hSym : (fderiv ℝ (∇ u) x).toLinearMap.IsSymmetric)
    (hPos : ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ) :
    0 ≤ calabiS u x := by
  let H := fderiv ℝ (∇ u) x
  let A := posDefInvSqrt H
  have hA_det : (coordMatrix A).det ≠ 0 :=
    ((coordMatrix_posDef_iff A).mpr ⟨isSymmetric_posDefInvSqrt hSym hPos,
      posDef_posDefInvSqrt hSym hPos⟩).det_pos.ne'
  have hH_det : H.det ≠ 0 := by
    rw [det_toLinearMap_eq_coordMatrix_det]
    exact ((coordMatrix_posDef_iff H).mpr ⟨hSym, hPos⟩).det_pos.ne'
  have h0 : x + A 0 = x := by simp
  have hS : calabiS u x = calabiS (fun z ↦ u (x + A z)) 0 := by
    have h1 := calabiS_comp_affine x A (y := 0) hA_det (by rwa [h0]) (by rwa [h0])
    simpa [h0] using h1.symm
  rw [hS, calabiS_at_id (hessMat_comp_posDefInvSqrt (hu.of_le (by norm_num)) hSym hPos)]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end CalabiNonneg

end PaperLib.ChengYauClassification

namespace TauCeti

open PaperLib.ChengYauClassification

section CalabiQuantity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Pointwise control of `‖iteratedFDeriv ℝ 3 u x‖` by `Λ * √Λ * √(calabiS u x)` under a
Hessian upper bound `⟪D² u(x) v, v⟫ ≤ Λ ‖v‖^2`. -/
lemma norm_iteratedFDeriv_three_le_of_calabiS {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 3 u x)
    (hSym : (fderiv ℝ (∇ u) x).toLinearMap.IsSymmetric)
    (hPos : ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hUp : ∀ v : E, ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ≤ Λ * ‖v‖ ^ 2) :
    ‖iteratedFDeriv ℝ 3 u x‖ ≤ Λ * Real.sqrt Λ * Real.sqrt (calabiS u x) := by
  let H := fderiv ℝ (∇ u) x
  let A := posDefInvSqrt H
  have hA_sym := isSymmetric_posDefInvSqrt hSym hPos
  have hA_pos := posDef_posDefInvSqrt hSym hPos
  have hA_det : (coordMatrix A).det ≠ 0 :=
    ((coordMatrix_posDef_iff A).mpr ⟨hA_sym, hA_pos⟩).det_pos.ne'
  have hH_det : H.det ≠ 0 := by
    rw [det_toLinearMap_eq_coordMatrix_det]
    exact ((coordMatrix_posDef_iff H).mpr ⟨hSym, hPos⟩).det_pos.ne'
  have h0 : x + A 0 = x := by simp
  have hcomp : A ∘L H ∘L A = ContinuousLinearMap.id ℝ E :=
    posDefInvSqrt_comp_self_comp_posDefInvSqrt hSym hPos
  have hcomm : H ∘L A = A ∘L H := by
    have hU : IsUnit A := isUnit_of_forall_inner_pos hA_pos
    have hL : H ∘L A = Ring.inverse A := by
      have hinvL : Ring.inverse A ∘L A = ContinuousLinearMap.id ℝ E :=
        Ring.inverse_mul_cancel A hU
      calc H ∘L A
          = ContinuousLinearMap.id ℝ E ∘L (H ∘L A) := (ContinuousLinearMap.id_comp _).symm
        _ = (Ring.inverse A ∘L A) ∘L (H ∘L A) := by rw [hinvL]
        _ = Ring.inverse A ∘L (A ∘L H ∘L A) := ContinuousLinearMap.comp_assoc _ _ _
        _ = Ring.inverse A := by rw [hcomp, ContinuousLinearMap.comp_id]
    have hR : A ∘L H = Ring.inverse A := by
      have hinvR : A ∘L Ring.inverse A = ContinuousLinearMap.id ℝ E :=
        Ring.mul_inverse_cancel A hU
      calc A ∘L H
          = (A ∘L H) ∘L ContinuousLinearMap.id ℝ E := (ContinuousLinearMap.comp_id _).symm
        _ = (A ∘L H) ∘L (A ∘L Ring.inverse A) := by rw [hinvR]
        _ = (A ∘L H ∘L A) ∘L Ring.inverse A := by simp only [ContinuousLinearMap.comp_assoc]
        _ = Ring.inverse A := by rw [hcomp, ContinuousLinearMap.id_comp]
    exact hL.trans hR.symm
  have hnorm_HA : ∀ v : E, ‖(H ∘L A) v‖ ^ 2 ≤ Λ * ‖v‖ ^ 2 := fun v ↦ by
    have h1 : ‖(H ∘L A) v‖ ^ 2 = ⟪H v, v⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      have hs := hA_sym (H v) (H (A v))
      change ⟪A (H v), H (A v)⟫_ℝ = ⟪H v, A (H (A v))⟫_ℝ at hs
      have hlv : (H ∘L A) v = A (H v) := congrArg (fun L : E →L[ℝ] E ↦ L v) hcomm
      have hrv : A (H (A v)) = v := congrArg (fun L : E →L[ℝ] E ↦ L v) hcomp
      calc ⟪(H ∘L A) v, (H ∘L A) v⟫_ℝ
          = ⟪A (H v), H (A v)⟫_ℝ := congrArg₂ (inner ℝ) hlv rfl
        _ = ⟪H v, A (H (A v))⟫_ℝ := hs
        _ = ⟪H v, v⟫_ℝ := by rw [hrv]
    rw [h1]; exact hUp v
  let utilde : E → ℝ := fun z ↦ u (x + A z)
  have hcd_tilde : ContDiffAt ℝ 3 utilde 0 := by
    have hu' : ContDiffAt ℝ 3 u (x + A 0) := by rwa [h0]
    exact hu'.comp (0 : E) (contDiffAt_const.add A.contDiff.contDiffAt)
  have hS_eq : calabiS u x = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (dirDeriv (stdBasis n i)
        (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) utilde)) 0) ^ 2 := by
    have h1 := calabiS_comp_affine x A (y := 0) hA_det (by rwa [h0]) (by rwa [h0])
    have h2 : calabiS utilde 0 = calabiS u x := by simpa [h0, utilde] using h1
    rw [← h2, calabiS_at_id (hessMat_comp_posDefInvSqrt (hu.of_le (by norm_num)) hSym hPos)]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  have heval : iteratedFDeriv ℝ 3 u x m =
      iteratedFDeriv ℝ 3 utilde 0 ![(H ∘L A) (m 0), (H ∘L A) (m 1), (H ∘L A) (m 2)] := by
    have hm : m = ![m 0, m 1, m 2] := by ext i; fin_cases i <;> rfl
    have hA_inv : ∀ v : E, A ((H ∘L A) v) = v := fun v ↦
      congrArg (fun L : E →L[ℝ] E ↦ L v) hcomp
    conv_lhs => rw [hm]
    rw [← dirDeriv_three_eq_iteratedFDeriv_three hu,
      ← dirDeriv_three_eq_iteratedFDeriv_three hcd_tilde]
    have h1 := dirDeriv_three_comp_affine x A (y := 0) (by rwa [h0])
      ((H ∘L A) (m 0)) ((H ∘L A) (m 1)) ((H ∘L A) (m 2))
    simpa only [h0, hA_inv] using h1.symm
  rw [heval, multilinear_expand_fin3, Real.norm_eq_abs]
  set w0 := (H ∘L A) (m 0)
  set w1 := (H ∘L A) (m 1)
  set w2 := (H ∘L A) (m 2)
  let c3 : (Fin n × Fin n × Fin n) → ℝ := fun p ↦
    ⟪stdBasis n p.1, w0⟫_ℝ * ⟪stdBasis n p.2.1, w1⟫_ℝ * ⟪stdBasis n p.2.2, w2⟫_ℝ
  let t3 : (Fin n × Fin n × Fin n) → ℝ := fun p ↦
    iteratedFDeriv ℝ 3 utilde 0 ![stdBasis n p.1, stdBasis n p.2.1, stdBasis n p.2.2]
  have hsum_eq :
      (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
        ⟪stdBasis n p, w0⟫_ℝ * ⟪stdBasis n q, w1⟫_ℝ * ⟪stdBasis n r, w2⟫_ℝ *
          iteratedFDeriv ℝ 3 utilde 0 ![stdBasis n p, stdBasis n q, stdBasis n r]) =
      ∑ idx : Fin n × Fin n × Fin n, c3 idx * t3 idx := by
    simp_rw [Fintype.sum_prod_type, c3, t3]
  have hc3_sq : ∑ idx : Fin n × Fin n × Fin n, (c3 idx) ^ 2 = ‖w0‖ ^ 2 * ‖w1‖ ^ 2 * ‖w2‖ ^ 2 := by
    have hnorm : ∀ w : E, ∑ i : Fin n, ⟪stdBasis n i, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := fun w ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using (stdBasis n).sum_sq_norm_inner_right w
    simp_rw [Fintype.sum_prod_type, c3, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hnorm]
    simp_rw [← Finset.mul_sum, hnorm, ← Finset.sum_mul, hnorm]
  have ht3_sq : ∑ idx : Fin n × Fin n × Fin n, (t3 idx) ^ 2 = calabiS u x := by
    rw [hS_eq]
    simp_rw [Fintype.sum_prod_type, t3, dirDeriv_three_eq_iteratedFDeriv_three hcd_tilde]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n × Fin n)) c3 t3
  rw [← hsum_eq, hc3_sq, ht3_sq] at hcs
  have hprod_le : ‖w0‖ ^ 2 * ‖w1‖ ^ 2 * ‖w2‖ ^ 2 ≤
      Λ ^ 3 * (‖m 0‖ ^ 2 * ‖m 1‖ ^ 2 * ‖m 2‖ ^ 2) := by
    have h0' := hnorm_HA (m 0)
    have h1' := hnorm_HA (m 1)
    have h2' := hnorm_HA (m 2)
    have h01 : ‖w0‖ ^ 2 * ‖w1‖ ^ 2 ≤ (Λ * ‖m 0‖ ^ 2) * (Λ * ‖m 1‖ ^ 2) :=
      mul_le_mul h0' h1' (sq_nonneg _) (by positivity)
    have h012 : ‖w0‖ ^ 2 * ‖w1‖ ^ 2 * ‖w2‖ ^ 2 ≤
        ((Λ * ‖m 0‖ ^ 2) * (Λ * ‖m 1‖ ^ 2)) * (Λ * ‖m 2‖ ^ 2) :=
      mul_le_mul h01 h2' (sq_nonneg _) (by positivity)
    linarith [show ((Λ * ‖m 0‖ ^ 2) * (Λ * ‖m 1‖ ^ 2)) * (Λ * ‖m 2‖ ^ 2) =
      Λ ^ 3 * (‖m 0‖ ^ 2 * ‖m 1‖ ^ 2 * ‖m 2‖ ^ 2) by ring]
  have hS_nn : 0 ≤ calabiS u x := calabiS_nonneg hu hSym hPos
  have hsq_le : (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
      ⟪stdBasis n p, w0⟫_ℝ * ⟪stdBasis n q, w1⟫_ℝ * ⟪stdBasis n r, w2⟫_ℝ *
        iteratedFDeriv ℝ 3 utilde 0 ![stdBasis n p, stdBasis n q, stdBasis n r]) ^ 2 ≤
      (Λ * Real.sqrt Λ * Real.sqrt (calabiS u x) * ∏ i : Fin 3, ‖m i‖) ^ 2 := by
    have h1 := hcs.trans (mul_le_mul_of_nonneg_right hprod_le hS_nn)
    have hrhs : (Λ * Real.sqrt Λ * Real.sqrt (calabiS u x) * ∏ i : Fin 3, ‖m i‖) ^ 2 =
        Λ ^ 3 * (‖m 0‖ ^ 2 * ‖m 1‖ ^ 2 * ‖m 2‖ ^ 2) * calabiS u x := by
      rw [Fin.prod_univ_three]
      calc (Λ * Real.sqrt Λ * Real.sqrt (calabiS u x) * (‖m 0‖ * ‖m 1‖ * ‖m 2‖)) ^ 2
          = Λ ^ 2 * (Real.sqrt Λ) ^ 2 * (Real.sqrt (calabiS u x)) ^ 2 *
              (‖m 0‖ ^ 2 * ‖m 1‖ ^ 2 * ‖m 2‖ ^ 2) := by ring
        _ = Λ ^ 2 * Λ * calabiS u x * (‖m 0‖ ^ 2 * ‖m 1‖ ^ 2 * ‖m 2‖ ^ 2) := by
            rw [Real.sq_sqrt hΛ, Real.sq_sqrt hS_nn]
        _ = Λ ^ 3 * (‖m 0‖ ^ 2 * ‖m 1‖ ^ 2 * ‖m 2‖ ^ 2) * calabiS u x := by ring
    linarith
  have hnn : 0 ≤ Λ * Real.sqrt Λ * Real.sqrt (calabiS u x) * ∏ i : Fin 3, ‖m i‖ :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have habs := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg hnn] at habs

end CalabiQuantity

end TauCeti
