/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerLaplacian
public import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauWirt
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Holomorphic Normal Coordinates and Kähler Laplacian Helpers

This file provides quadratic holomorphic normal coordinate maps `holoNormalMap` and their
pulled-back Hermitian matrices `normalPullHerm`, second-order Wirtinger identities at the origin,
and Kähler Laplace–Beltrami regularity, linearity, and maximum-principle helpers used in the
Aubin–Yau `C²` estimate.

## Main declarations

- `TauCeti.SmoothTwoForm.IsKahler.holoNormalMap`, `holoNormalJac`, `normalPullHerm`:
  quadratic holomorphic coordinate change flattening first derivatives of a Kähler metric at `z₀`.
- `TauCeti.SmoothTwoForm.IsKahler.wirtingerDelBar_wirtingerDel_normalPullHerm_ref_zero`:
  exact second Wirtinger derivative `∂_{\bar k} ∂_k G̃_{i j}(0)` in holomorphic normal coordinates.
- `TauCeti.SmoothTwoForm.IsKahler.cauchy_schwarz_aubinYau`:
  weighted Cauchy–Schwarz inequality cancelling the gradient term in `Δ_{g_τ} log S`.
- `TauCeti.SmoothTwoForm.IsKahler.kahlerLaplacian_contMDiff`,
  `kahlerLaplacian_nonpos_of_isLocalMax`, `kahlerLaplacian_sub_const_mul`:
  smoothness, local maximum principle, and linearity for `hσ.kahlerLaplacian`.
-/

public section
noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Module Set Topology TauCeti.Manifold
open scoped ContDiff ComplexOrder Matrix TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsKahler

/-! ### Part 1: Basic Matrix & Cauchy–Schwarz Helpers -/

section MatrixHelpers

lemma pi_single_one_ne_zero {ι : Type*} [DecidableEq ι] (i : ι) :
    (Pi.single i (1 : ℂ) : ι → ℂ) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h i)

lemma posDef_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : IsUnit A.det :=
  isUnit_iff_ne_zero.2 fun h0 ↦ hA.det_pos.ne' (by simp [h0])

lemma isHermitian_det_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : A.det.im = 0 := by
  have h : star A.det = A.det := by
    rw [← Matrix.det_conjTranspose, hA.eq]
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma posDef_det_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : 0 < A.det.re :=
  (Complex.lt_def.mp hA.det_pos).1

lemma sum_herm_inv_mul_im_zero {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∑ i : ι, ∑ j : ι, A j i * B i j).im = 0 := by
  have hst : star (∑ i : ι, ∑ j : ι, A j i * B i j) = ∑ i : ι, ∑ j : ι, A j i * B i j := by
    rw [star_sum]
    calc ∑ i : ι, star (∑ j : ι, A j i * B i j)
        = ∑ i : ι, ∑ j : ι, A i j * B j i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_mul']
          have h1 : star (A j i) = A i j := by
            simpa [Matrix.conjTranspose_apply] using
              congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hA.eq
          have h2 : star (B i j) = B j i := by
            simpa [Matrix.conjTranspose_apply] using
              congrArg (fun M : Matrix ι ι ℂ ↦ M j i) hB.eq
          rw [h1, h2, mul_comm]
      _ = ∑ j : ι, ∑ i : ι, A i j * B j i := Finset.sum_comm
  have hconj := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im] at hconj
  linarith

lemma cauchy_schwarz_aubinYau {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i) (v : ι → ι → ℂ) :
    ∑ k : ι, (μ k)⁻¹ * ‖∑ i : ι, v i k‖ ^ 2 ≤
      (∑ i : ι, μ i) * ∑ k : ι, ∑ i : ι, (μ k * μ i)⁻¹ * ‖v i k‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcs : (∑ i : ι, ‖v i k‖) ^ 2 ≤ (∑ i : ι, μ i) * ∑ i : ι, (μ i)⁻¹ * ‖v i k‖ ^ 2 := by
    have hrew : ∑ i : ι, ‖v i k‖ = ∑ i : ι, Real.sqrt (μ i) * (‖v i k‖ / Real.sqrt (μ i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.2 (hμ i)).ne'
      field_simp [hs]
    rw [hrew]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : ι ↦ Real.sqrt (μ i)) (fun i : ι ↦ ‖v i k‖ / Real.sqrt (μ i))
    have h1 : ∑ i : ι, Real.sqrt (μ i) ^ 2 = ∑ i : ι, μ i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hμ i).le
    have h2 : ∑ i : ι, (‖v i k‖ / Real.sqrt (μ i)) ^ 2 = ∑ i : ι, (μ i)⁻¹ * ‖v i k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (hμ i).le, div_eq_inv_mul]
    rwa [h1, h2] at hsq
  have hnorm : ‖∑ i : ι, v i k‖ ^ 2 ≤ (∑ i : ι, ‖v i k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  calc (μ k)⁻¹ * ‖∑ i : ι, v i k‖ ^ 2
      ≤ (μ k)⁻¹ * ((∑ i : ι, μ i) * ∑ i : ι, (μ i)⁻¹ * ‖v i k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hnorm.trans hcs) (inv_nonneg.2 (hμ k).le)
    _ = (∑ i : ι, μ i) * ∑ i : ι, (μ k * μ i)⁻¹ * ‖v i k‖ ^ 2 := by
        rw [← mul_assoc, mul_comm (μ k)⁻¹, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_inv]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma contDiffAt_matrix_det_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : E → Matrix ι ι ℂ} {z : E} {n : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffAt ℝ n (fun w ↦ A w i j) z) :
    ContDiffAt ℝ n (fun w ↦ (A w).det) z := by
  have heq : (fun w ↦ (A w).det) =
      fun w ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ a : ι, A w (σ a) a := by
    funext w; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hprod (σ : Equiv.Perm ι) (s : Finset ι) :
      ContDiffAt ℝ n (fun w ↦ ∏ a ∈ s, A w (σ a) a) z := by
    induction s using Finset.cons_induction with
    | empty => simpa using contDiffAt_const
    | cons a t ha ih =>
      have hst : (fun w ↦ ∏ x ∈ Finset.cons a t ha, A w (σ x) x) =
          fun w ↦ A w (σ a) a * ∏ x ∈ t, A w (σ x) x := funext fun w ↦ Finset.prod_cons ha
      rw [hst]; exact (hA (σ a) a).mul ih
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (hprod σ Finset.univ)

lemma contDiffAt_matrix_inv_entry_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : E → Matrix ι ι ℂ} {z : E} {n : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffAt ℝ n (fun w ↦ A w i j) z)
    (hdet : (A z).det ≠ 0) (i j : ι) :
    ContDiffAt ℝ n (fun w ↦ (A w)⁻¹ i j) z := by
  have hadj : ContDiffAt ℝ n (fun w ↦ (A w).adjugate i j) z := by
    have heq : (fun w ↦ (A w).adjugate i j) =
        fun w ↦ ((A w).updateRow j (Pi.single i (1 : ℂ))).det := by
      funext w; exact Matrix.adjugate_apply (A w) i j
    rw [heq]
    refine contDiffAt_matrix_det_at fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr
      have hrow : (fun w ↦ (A w).updateRow r (Pi.single i (1 : ℂ)) r c) =
          fun _ ↦ (Pi.single i (1 : ℂ) : ι → ℂ) c :=
        funext fun w ↦ by simp [Matrix.updateRow_self]
      rw [hrow]; exact contDiffAt_const
    · have hrow : (fun w ↦ (A w).updateRow j (Pi.single i (1 : ℂ)) r c) = fun w ↦ A w r c :=
        funext fun w ↦ by simp [Matrix.updateRow_ne hr]
      rw [hrow]; exact hA r c
  have hinv_det : ContDiffAt ℝ n (fun w ↦ ((A w).det)⁻¹) z :=
    (contDiffAt_matrix_det_at hA).inv hdet
  have heq : (fun w ↦ (A w)⁻¹ i j) = fun w ↦ ((A w).det)⁻¹ * (A w).adjugate i j := by
    funext w; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]; congr 1
    simp [Ring.inverse_eq_inv']
  rw [heq]
  exact hinv_det.mul hadj

end MatrixHelpers

/-! ### Part 2: Holomorphic Normal Coordinates & Second-Order Identities -/

section HolomorphicNormalCoords

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Quadratic holomorphic normal coordinate map
`Φ(w) = z₀ + w - (1/2) ∑_{p,q,r} c_{p q r} w_p w_q b'_r`. -/
def holoNormalMap {ι : Type*} [Fintype ι] (b' : Basis ι ℂ E) (z₀ : E)
    (c : ι → ι → ι → ℂ) (w : E) : E :=
  z₀ + w - (2 : ℂ)⁻¹ • ∑ p : ι, ∑ q : ι, ∑ r : ι,
    (c p q r * b'.repr w p * b'.repr w q) • b' r

/-- Jacobian matrix `J(w)_{r α} = δ_{r α} - ∑_p c_{p α r} w_p` of `holoNormalMap`. -/
def holoNormalJac {ι : Type*} [Fintype ι] [DecidableEq ι] (b' : Basis ι ℂ E)
    (c : ι → ι → ι → ℂ) (w : E) : Matrix ι ι ℂ :=
  Matrix.of fun r α ↦ (1 : Matrix ι ι ℂ) r α - ∑ p : ι, c p α r * b'.repr w p

/-- Pulled-back Hermitian matrix `G̃(w) = J(w)ᵀ H(Φ(w)) conj(J(w))` under `holoNormalMap`. -/
@[expose] def normalPullHerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Basis ι ℂ E) (z₀ : E) (c : ι → ι → ι → ℂ) (H : E → Matrix ι ι ℂ) (w : E) :
    Matrix ι ι ℂ :=
  (holoNormalJac b' c w)ᵀ * H (holoNormalMap b' z₀ c w) * (holoNormalJac b' c w).map star

@[simp]
lemma holoNormalMap_zero {ι : Type*} [Fintype ι] (b' : Basis ι ℂ E) (z₀ : E)
    (c : ι → ι → ι → ℂ) : holoNormalMap b' z₀ c 0 = z₀ := by
  simp [holoNormalMap]

@[simp]
lemma holoNormalJac_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (b' : Basis ι ℂ E)
    (c : ι → ι → ι → ℂ) : holoNormalJac b' c 0 = 1 := by
  ext r α; simp [holoNormalJac]

lemma normalPullHerm_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Basis ι ℂ E) (z₀ : E) (c : ι → ι → ι → ℂ) (H : E → Matrix ι ι ℂ) (w : E) :
    normalPullHerm b' z₀ c H w =
      (holoNormalJac b' c w)ᵀ * H (holoNormalMap b' z₀ c w) * (holoNormalJac b' c w).map star := by
  rfl

@[simp]
lemma normalPullHerm_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Basis ι ℂ E) (z₀ : E) (c : ι → ι → ι → ℂ) (H : E → Matrix ι ι ℂ) :
    normalPullHerm b' z₀ c H 0 = H z₀ := by
  simp [normalPullHerm, holoNormalJac_zero, holoNormalMap_zero]

lemma normalPullHerm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Basis ι ℂ E) (z₀ : E) (c : ι → ι → ι → ℂ) (H : E → Matrix ι ι ℂ)
    (w : E) (i j : ι) :
    normalPullHerm b' z₀ c H w i j =
      ∑ r : ι, ∑ s : ι, holoNormalJac b' c w r i * H (holoNormalMap b' z₀ c w) r s *
        star (holoNormalJac b' c w s j) := by
  simp only [normalPullHerm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

variable [FiniteDimensional ℂ E]

lemma contDiff_holoNormalMap {ι : Type*} [Fintype ι] (b' : Basis ι ℂ E) (z₀ : E)
    (c : ι → ι → ι → ℂ) : ContDiff ℝ ∞ (holoNormalMap b' z₀ c) := by
  have hcoord (p : ι) : ContDiff ℝ ∞ (fun w : E ↦ b'.repr w p) :=
    ((b'.coord p).toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hsum : ContDiff ℝ ∞ (fun w : E ↦ ∑ p : ι, ∑ q : ι, ∑ r : ι,
      (c p q r * b'.repr w p * b'.repr w q) • b' r) :=
    ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦ ContDiff.sum fun r _ ↦
      ((contDiff_const.mul (hcoord p)).mul (hcoord q)).smul contDiff_const
  exact (contDiff_const.add contDiff_id).sub (hsum.const_smul (2 : ℂ)⁻¹)

lemma contDiff_holoNormalJac_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Basis ι ℂ E) (c : ι → ι → ι → ℂ) (r α : ι) :
    ContDiff ℝ ∞ (fun w : E ↦ holoNormalJac b' c w r α) := by
  have hcoord (p : ι) : ContDiff ℝ ∞ (fun w : E ↦ b'.repr w p) :=
    ((b'.coord p).toContinuousLinearMap.restrictScalars ℝ).contDiff
  exact contDiff_const.sub (ContDiff.sum fun p _ ↦ contDiff_const.mul (hcoord p))

lemma hasFDerivAt_holoNormalMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Basis ι ℂ E) (z₀ : E) {c : ι → ι → ι → ℂ}
    (hc_symm : ∀ p q r, c p q r = c q p r) (w : E) :
    ∃ D : E →L[ℂ] E, HasFDerivAt (holoNormalMap b' z₀ c) D w ∧
      ∀ r α, b'.repr (D (b' α)) r = holoNormalJac b' c w r α := by
  let Lcoord (p : ι) : E →L[ℂ] ℂ := (b'.coord p).toContinuousLinearMap
  have hL (p : ι) (v : E) : Lcoord p v = b'.repr v p := rfl
  let Q (p q r : ι) : E →L[ℂ] E :=
    ((c p q r * Lcoord p w) • Lcoord q + (c p q r * Lcoord q w) • Lcoord p).smulRight (b' r)
  have hQ (p q r : ι) : HasFDerivAt
      (fun y : E ↦ (c p q r * b'.repr y p * b'.repr y q) • b' r) (Q p q r) w := by
    have hp : HasFDerivAt (fun y : E ↦ Lcoord p y) (Lcoord p) w := (Lcoord p).hasFDerivAt
    have hq : HasFDerivAt (fun y : E ↦ Lcoord q y) (Lcoord q) w := (Lcoord q).hasFDerivAt
    have hmul : HasFDerivAt (fun y : E ↦ c p q r * Lcoord p y * Lcoord q y)
        ((c p q r * Lcoord p w) • Lcoord q + (c p q r * Lcoord q w) • Lcoord p) w := by
      have h1 := (hp.const_mul (c p q r)).mul hq
      convert h1 using 1
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    exact hmul.smul_const (b' r)
  let D : E →L[ℂ] E :=
    ContinuousLinearMap.id ℂ E - (2 : ℂ)⁻¹ • ∑ p : ι, ∑ q : ι, ∑ r : ι, Q p q r
  refine ⟨D, ?_, fun r α ↦ ?_⟩
  · have hsum : HasFDerivAt
        (fun y : E ↦ ∑ p : ι, ∑ q : ι, ∑ r : ι, (c p q r * b'.repr y p * b'.repr y q) • b' r)
        (∑ p : ι, ∑ q : ι, ∑ r : ι, Q p q r) w :=
      HasFDerivAt.fun_sum fun p _ ↦ HasFDerivAt.fun_sum fun q _ ↦
        HasFDerivAt.fun_sum fun r _ ↦ hQ p q r
    have hlin : HasFDerivAt (fun y : E ↦ z₀ + y) (ContinuousLinearMap.id ℂ E) w := by
      have h0 : HasFDerivAt (fun y : E ↦ z₀ + id y) (0 + ContinuousLinearMap.id ℂ E) w :=
        (hasFDerivAt_const z₀ w).fun_add (hasFDerivAt_id w)
      simpa only [zero_add, id_eq] using h0
    exact hlin.fun_sub (hsum.const_smul (2 : ℂ)⁻¹)
  · have hsum_eval : (∑ p : ι, ∑ q : ι, ∑ s : ι, Q p q s) (b' α) =
        ∑ s : ι, (2 * ∑ p : ι, c p α s * b'.repr w p) • b' s := by
      simp only [FunLike.coe_sum, Finset.sum_apply, Q,
        ContinuousLinearMap.smulRight_apply, add_apply,
        smul_apply, smul_eq_mul, hL, Basis.repr_self, Finsupp.single_apply]
      have h1 (p q s : ι) :
          (c p q s * b'.repr w p * (if α = q then 1 else 0) +
            c p q s * b'.repr w q * (if α = p then 1 else 0)) • b' s =
          (c p q s * b'.repr w p * (if α = q then 1 else 0)) • b' s +
            (c p q s * b'.repr w q * (if α = p then 1 else 0)) • b' s := add_smul _ _ _
      simp_rw [h1, Finset.sum_add_distrib]
      have hA : ∑ p : ι, ∑ q : ι, ∑ s : ι,
            (c p q s * b'.repr w p * (if α = q then 1 else 0)) • b' s =
          ∑ s : ι, (∑ p : ι, c p α s * b'.repr w p) • b' s := by
        rw [Finset.sum_comm]
        have hswap : ∑ q : ι, ∑ p : ι, ∑ s : ι,
              (c p q s * b'.repr w p * (if α = q then 1 else 0)) • b' s =
            ∑ p : ι, ∑ s : ι, (c p α s * b'.repr w p) • b' s := by
          rw [Finset.sum_eq_single α]
          · simp
          · intro q _ hq; simp [hq.symm]
          · intro h; exact (h (Finset.mem_univ α)).elim
        rw [hswap, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_smul.symm
      have hB : ∑ p : ι, ∑ q : ι, ∑ s : ι,
            (c p q s * b'.repr w q * (if α = p then 1 else 0)) • b' s =
          ∑ s : ι, (∑ q : ι, c q α s * b'.repr w q) • b' s := by
        rw [Finset.sum_eq_single α]
        · simp only [↓reduceIte, mul_one]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_smul]
          congr 1
          exact Finset.sum_congr rfl fun q _ ↦ by rw [hc_symm α q s]
        · intro p _ hp; simp [hp.symm]
        · intro h; exact (h (Finset.mem_univ α)).elim
      rw [hA, hB, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [← add_smul, two_mul]
    change (b'.coord r) (D (b' α)) = holoNormalJac b' c w r α
    simp only [D, sub_apply, ContinuousLinearMap.id_apply, smul_apply, hsum_eval, map_sub, map_smul,
      map_sum, Basis.coord_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply,
      holoNormalJac, Matrix.of_apply, Matrix.one_apply]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdelta : (if α = r then (1 : ℂ) else 0) = if r = α then 1 else 0 := by
      by_cases h : r = α <;> simp [h, eq_comm]
    rw [hdelta]
    ring

lemma wirtingerDel_holoNormalJac {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Basis ι ℂ E) (c : ι → ι → ι → ℂ) (γ r α : ι) (w : E) :
    wirtingerDel b' γ (fun y ↦ holoNormalJac b' c y r α) w = -c γ α r := by
  let L : E →L[ℂ] ℂ := ∑ p : ι, c p α r • (b'.coord p).toContinuousLinearMap
  have heq : (fun y ↦ holoNormalJac b' c y r α) = fun y ↦ (1 : Matrix ι ι ℂ) r α - L y := by
    ext y; simp [holoNormalJac, L]
  have hL : DifferentiableAt ℝ (fun y ↦ L y) w := (L.restrictScalars ℝ).differentiableAt
  rw [heq, wirtingerDel_sub b' γ (differentiableAt_const _) hL,
    wirtingerDel_const, wirtingerDel_clm_complex]
  simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    zero_sub]

lemma wirtingerDelBar_holoNormalJac {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Basis ι ℂ E) (c : ι → ι → ι → ℂ) (γ r α : ι) (w : E) :
    wirtingerDelBar b' γ (fun y ↦ holoNormalJac b' c y r α) w = 0 := by
  let L : E →L[ℂ] ℂ := ∑ p : ι, c p α r • (b'.coord p).toContinuousLinearMap
  have heq : (fun y ↦ holoNormalJac b' c y r α) = fun y ↦ (1 : Matrix ι ι ℂ) r α - L y := by
    ext y; simp [holoNormalJac, L]
  have hL : DifferentiableAt ℝ (fun y ↦ L y) w := (L.restrictScalars ℝ).differentiableAt
  rw [heq, wirtingerDelBar_sub b' γ (differentiableAt_const _) hL, wirtingerDelBar_const,
    wirtingerDelBar_clm_complex, sub_zero]

lemma wirtingerDel_star_holoNormalJac {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Basis ι ℂ E) (c : ι → ι → ι → ℂ) (γ s β : ι) (w : E) :
    wirtingerDel b' γ (fun y ↦ star (holoNormalJac b' c y s β)) w = 0 := by
  have hd : DifferentiableAt ℝ (fun y ↦ holoNormalJac b' c y s β) w :=
    (contDiff_holoNormalJac_entry b' c s β).differentiable (by simp) w
  have h := star_wirtingerDelBar b' γ hd
  rw [wirtingerDelBar_holoNormalJac] at h
  simpa using h.symm

lemma wirtingerDelBar_star_holoNormalJac {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Basis ι ℂ E) (c : ι → ι → ι → ℂ) (γ s β : ι) (w : E) :
    wirtingerDelBar b' γ (fun y ↦ star (holoNormalJac b' c y s β)) w = -star (c γ β s) := by
  have hd : DifferentiableAt ℝ (fun y ↦ holoNormalJac b' c y s β) w :=
    (contDiff_holoNormalJac_entry b' c s β).differentiable (by simp) w
  have h := star_wirtingerDel b' γ hd
  rw [wirtingerDel_holoNormalJac, star_neg] at h
  exact h.symm

/-- Second-order holomorphic chain rule for `holoNormalMap`: for any `C²` function `f` near `Φ w`,
`∂_α ∂_{\bar β} (f ∘ Φ)(w) = ∑_{r, s} J(w)_{r α} conj(J(w)_{s β}) (∂_r ∂_{\bar s} f)(Φ w)`. -/
lemma wirtingerDel_wirtingerDelBar_comp_holoNormal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b' : Basis ι ℂ E) (z₀ : E) {c : ι → ι → ι → ℂ}
    (hc_symm : ∀ p q r, c p q r = c q p r) {f : E → ℂ} {w : E}
    (hf : ContDiffAt ℝ 2 f (holoNormalMap b' z₀ c w)) (α β : ι) :
    wirtingerDel b' α (wirtingerDelBar b' β (f ∘ holoNormalMap b' z₀ c)) w =
      ∑ r : ι, ∑ s : ι, holoNormalJac b' c w r α * star (holoNormalJac b' c w s β) *
        wirtingerDel b' r (wirtingerDelBar b' s f) (holoNormalMap b' z₀ c w) := by
  let Φ := holoNormalMap b' z₀ c
  let J := holoNormalJac b' c
  have hΦ_cont : ContinuousAt Φ w := (contDiff_holoNormalMap b' z₀ c).continuous.continuousAt
  have hev : wirtingerDelBar b' β (f ∘ Φ) =ᶠ[𝓝 w]
      fun y ↦ ∑ s : ι, star (J y s β) * wirtingerDelBar b' s f (Φ y) := by
    filter_upwards [hΦ_cont.eventually (hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞))]
      with y hy
    obtain ⟨Dy, hDy, hDy_mat⟩ := hasFDerivAt_holoNormalMap b' z₀ hc_symm y
    rw [wirtingerDelBar_comp_holo b' β hDy (hy.differentiableAt (by simp))]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hDy_mat s β]
  rw [wirtingerDel_congr_of_eventuallyEq b' α hev]
  have hd_J (s : ι) : DifferentiableAt ℝ (fun y ↦ star (J y s β)) w :=
    Complex.conjCLE.differentiableAt.comp w
      ((contDiff_holoNormalJac_entry b' c s β).differentiable (by simp) w)
  have hd_fbar (s : ι) : DifferentiableAt ℝ (wirtingerDelBar b' s f) (Φ w) :=
    (contDiffAt_wirtingerDelBar b' s (n := 1) (by norm_num) hf).differentiableAt one_ne_zero
  obtain ⟨Dw, hDw, hDw_mat⟩ := hasFDerivAt_holoNormalMap b' z₀ hc_symm w
  have hd_comp (s : ι) : DifferentiableAt ℝ (fun y ↦ wirtingerDelBar b' s f (Φ y)) w :=
    (hd_fbar s).comp w (hDw.restrictScalars ℝ).differentiableAt
  rw [wirtingerDel_sum b' α _ fun s _ ↦ (hd_J s).fun_mul (hd_comp s)]
  calc ∑ s : ι, wirtingerDel b' α (fun y ↦ star (J y s β) * wirtingerDelBar b' s f (Φ y)) w
      = ∑ s : ι, star (J w s β) *
          ∑ r : ι, J w r α * wirtingerDel b' r (wirtingerDelBar b' s f) (Φ w) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [wirtingerDel_mul b' α (hd_J s) (hd_comp s),
          wirtingerDel_star_holoNormalJac b' c α s β w, zero_mul, zero_add]
        congr 1
        change wirtingerDel b' α (wirtingerDelBar b' s f ∘ Φ) w = _
        rw [wirtingerDel_comp_holo b' α hDw (hd_fbar s)]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hDw_mat r α]
    _ = ∑ s : ι, ∑ r : ι, J w r α * star (J w s β) *
          wirtingerDel b' r (wirtingerDelBar b' s f) (Φ w) := by
        refine Finset.sum_congr rfl fun s _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = _ := Finset.sum_comm

lemma wirtingerDel_normalPullHerm_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Basis ι ℂ E) (z₀ : E) {c : ι → ι → ι → ℂ}
    (hc_symm : ∀ p q r, c p q r = c q p r) {H : E → Matrix ι ι ℂ}
    (hH : ∀ r s, DifferentiableAt ℝ (fun y ↦ H y r s) z₀) (γ i j : ι) :
    wirtingerDel b' γ (fun w ↦ normalPullHerm b' z₀ c H w i j) 0 =
      -(∑ r : ι, c γ i r * H z₀ r j) + wirtingerDel b' γ (fun y ↦ H y i j) z₀ := by
  let Φ := holoNormalMap b' z₀ c
  let J := holoNormalJac b' c
  obtain ⟨D0, hD0, hD0_mat⟩ := hasFDerivAt_holoNormalMap b' z₀ hc_symm 0
  have hΦ0 : Φ 0 = z₀ := holoNormalMap_zero b' z₀ c
  have hJ0 (r α : ι) : J 0 r α = (1 : Matrix ι ι ℂ) r α := by
    dsimp only [J]; rw [holoNormalJac_zero]
  have hd_J (r α : ι) : DifferentiableAt ℝ (fun w ↦ J w r α) 0 :=
    (contDiff_holoNormalJac_entry b' c r α).differentiable (by simp) 0
  have hd_Js (s β : ι) : DifferentiableAt ℝ (fun w ↦ star (J w s β)) 0 :=
    Complex.conjCLE.differentiableAt.comp 0 (hd_J s β)
  have hd_H (r s : ι) : DifferentiableAt ℝ (fun w ↦ H (Φ w) r s) 0 := by
    change DifferentiableAt ℝ ((fun y ↦ H y r s) ∘ Φ) 0
    exact (hΦ0.symm ▸ hH r s).comp 0 (hD0.restrictScalars ℝ).differentiableAt
  have heq : (fun w ↦ normalPullHerm b' z₀ c H w i j) =
      fun w ↦ ∑ r : ι, ∑ s : ι, (J w r i * H (Φ w) r s) * star (J w s j) :=
    funext fun w ↦ normalPullHerm_apply b' z₀ c H w i j
  rw [heq, wirtingerDel_sum b' γ _ fun r _ ↦
    DifferentiableAt.fun_sum fun s _ ↦ ((hd_J r i).fun_mul (hd_H r s)).fun_mul (hd_Js s j)]
  have hterm (r : ι) :
      wirtingerDel b' γ (fun w ↦ ∑ s : ι, (J w r i * H (Φ w) r s) * star (J w s j)) 0 =
        -c γ i r * H z₀ r j +
          (1 : Matrix ι ι ℂ) r i * wirtingerDel b' γ (fun y ↦ H y r j) z₀ := by
    rw [wirtingerDel_sum b' γ _ fun s _ ↦ ((hd_J r i).fun_mul (hd_H r s)).fun_mul (hd_Js s j)]
    have hinner (s : ι) :
        wirtingerDel b' γ (fun w ↦ (J w r i * H (Φ w) r s) * star (J w s j)) 0 =
          (-c γ i r * H z₀ r s +
            (1 : Matrix ι ι ℂ) r i * wirtingerDel b' γ (fun y ↦ H y r s) z₀) *
              (1 : Matrix ι ι ℂ) s j := by
      rw [wirtingerDel_mul b' γ ((hd_J r i).fun_mul (hd_H r s)) (hd_Js s j),
        wirtingerDel_star_holoNormalJac b' c γ s j 0, mul_zero, add_zero,
        wirtingerDel_mul b' γ (hd_J r i) (hd_H r s),
        wirtingerDel_holoNormalJac b' c γ r i 0, hJ0 r i, hJ0 s j, hΦ0]
      have hcomp : wirtingerDel b' γ (fun w ↦ H (Φ w) r s) 0 =
          wirtingerDel b' γ (fun y ↦ H y r s) z₀ := by
        have hH' : DifferentiableAt ℝ (fun y ↦ H y r s) (holoNormalMap b' z₀ c 0) := by
          rw [holoNormalMap_zero]; exact hH r s
        change wirtingerDel b' γ ((fun y ↦ H y r s) ∘ holoNormalMap b' z₀ c) 0 = _
        rw [wirtingerDel_comp_holo b' γ hD0 hH', holoNormalMap_zero]
        simp only [hD0_mat, holoNormalJac_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hcomp]
      have hst : star ((1 : Matrix ι ι ℂ) s j) = (1 : Matrix ι ι ℂ) s j := by
        by_cases h : s = j <;> simp [Matrix.one_apply, h]
      rw [hst]
    simp_rw [hinner]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact formula for the second Wirtinger derivative `∂_{\bar k} ∂_k G̃_{i j}(0)` of the
pulled-back reference Kähler metric `G̃` in holomorphic normal coordinates (where `G(z₀) = I`
and `c_{p q r} = ∂_p G_{q r}(z₀)`):
`∂_{\bar k} ∂_k G̃_{i j}(0) = ∂_{\bar k} ∂_k G_{i j}(z₀) - ∑_r c_{k i r} conj(c_{k j r})`. -/
lemma wirtingerDelBar_wirtingerDel_normalPullHerm_ref_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b' : Basis ι ℂ E) (z₀ : E) {G : E → Matrix ι ι ℂ}
    (hG_cd : ∀ r s, ContDiffAt ℝ 2 (fun y ↦ G y r s) z₀)
    (hG0 : G z₀ = 1)
    (hG_herm : ∀ᶠ y in 𝓝 z₀, (G y).IsHermitian)
    (hG_symm : ∀ p q r,
      wirtingerDel b' p (fun y ↦ G y q r) z₀ = wirtingerDel b' q (fun y ↦ G y p r) z₀)
    (k i j : ι) :
    let c : ι → ι → ι → ℂ := fun p q r ↦ wirtingerDel b' p (fun y ↦ G y q r) z₀
    wirtingerDelBar b' k (wirtingerDel b' k (fun w ↦ normalPullHerm b' z₀ c G w i j)) 0 =
      wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ G y i j)) z₀ -
        ∑ r : ι, c k i r * star (c k j r) := by
  intro c
  let Φ := holoNormalMap b' z₀ c
  let J := holoNormalJac b' c
  have hΦ0 : Φ 0 = z₀ := holoNormalMap_zero b' z₀ c
  have hΦ_cont : ContinuousAt Φ 0 := (contDiff_holoNormalMap b' z₀ c).continuous.continuousAt
  have hJ0 (r α : ι) : J 0 r α = (1 : Matrix ι ι ℂ) r α := by
    dsimp only [J]; rw [holoNormalJac_zero]
  have hG_ev : ∀ᶠ w in 𝓝 (0 : E), ∀ r s, ContDiffAt ℝ 2 (fun y ↦ G y r s) (Φ w) := by
    refine Filter.eventually_all.2 fun r ↦ Filter.eventually_all.2 fun s ↦ ?_
    exact hΦ_cont.eventually ((hΦ0.symm ▸ hG_cd r s).eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞))
  have hdel_ev : wirtingerDel b' k (fun w ↦ normalPullHerm b' z₀ c G w i j) =ᶠ[𝓝 (0 : E)]
      fun w ↦ ∑ r : ι, ∑ s : ι,
        ((-c k i r) * G (Φ w) r s +
          J w r i * ∑ a : ι, J w a k * wirtingerDel b' a (fun y ↦ G y r s) (Φ w)) *
          star (J w s j) := by
    filter_upwards [hG_ev] with w hw
    obtain ⟨Dw, hDw, hDw_mat⟩ := hasFDerivAt_holoNormalMap b' z₀ hG_symm w
    have hd_J (r α : ι) : DifferentiableAt ℝ (fun y ↦ J y r α) w :=
      (contDiff_holoNormalJac_entry b' c r α).differentiable (by simp) w
    have hd_Js (s β : ι) : DifferentiableAt ℝ (fun y ↦ star (J y s β)) w :=
      Complex.conjCLE.differentiableAt.comp w (hd_J s β)
    have hd_G (r s : ι) : DifferentiableAt ℝ (fun y ↦ G (Φ y) r s) w := by
      change DifferentiableAt ℝ ((fun y ↦ G y r s) ∘ Φ) w
      exact ((hw r s).differentiableAt (by simp)).comp w (hDw.restrictScalars ℝ).differentiableAt
    have heq : (fun y ↦ normalPullHerm b' z₀ c G y i j) =
        fun y ↦ ∑ r : ι, ∑ s : ι, (J y r i * G (Φ y) r s) * star (J y s j) :=
      funext fun y ↦ normalPullHerm_apply b' z₀ c G y i j
    rw [heq, wirtingerDel_sum b' k _ fun r _ ↦
      DifferentiableAt.fun_sum fun s _ ↦ ((hd_J r i).fun_mul (hd_G r s)).fun_mul (hd_Js s j)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [wirtingerDel_sum b' k _ fun s _ ↦ ((hd_J r i).fun_mul (hd_G r s)).fun_mul (hd_Js s j)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [wirtingerDel_mul b' k ((hd_J r i).fun_mul (hd_G r s)) (hd_Js s j),
      wirtingerDel_star_holoNormalJac b' c k s j w, mul_zero, add_zero,
      wirtingerDel_mul b' k (hd_J r i) (hd_G r s),
      wirtingerDel_holoNormalJac b' c k r i w]
    have hcomp_w : wirtingerDel b' k (fun y ↦ G (Φ y) r s) w =
        ∑ a : ι, J w a k * wirtingerDel b' a (fun y ↦ G y r s) (Φ w) := by
      change wirtingerDel b' k ((fun y ↦ G y r s) ∘ holoNormalMap b' z₀ c) w = _
      rw [wirtingerDel_comp_holo b' k hDw ((hw r s).differentiableAt (by simp))]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hDw_mat a k]
    rw [hcomp_w]
  rw [wirtingerDelBar_congr_of_eventuallyEq b' k hdel_ev]
  obtain ⟨D0, hD0, hD0_mat⟩ := hasFDerivAt_holoNormalMap b' z₀ hG_symm 0
  have hd_J (r α : ι) : DifferentiableAt ℝ (fun w ↦ J w r α) 0 :=
    (contDiff_holoNormalJac_entry b' c r α).differentiable (by simp) 0
  have hd_Js (s β : ι) : DifferentiableAt ℝ (fun w ↦ star (J w s β)) 0 :=
    Complex.conjCLE.differentiableAt.comp 0 (hd_J s β)
  have hd_G (r s : ι) : DifferentiableAt ℝ (fun w ↦ G (Φ w) r s) 0 := by
    change DifferentiableAt ℝ ((fun y ↦ G y r s) ∘ Φ) 0
    exact (hΦ0.symm ▸ (hG_cd r s).differentiableAt (by simp)).comp 0
      (hD0.restrictScalars ℝ).differentiableAt
  have hd_delG (a r s : ι) : DifferentiableAt ℝ (wirtingerDel b' a (fun y ↦ G y r s)) z₀ :=
    (contDiffAt_wirtingerDel b' a (n := 1) (by norm_num) (hG_cd r s)).differentiableAt one_ne_zero
  have hd_delG_comp (a r s : ι) :
      DifferentiableAt ℝ (fun w ↦ wirtingerDel b' a (fun y ↦ G y r s) (Φ w)) 0 := by
    change DifferentiableAt ℝ (wirtingerDel b' a (fun y ↦ G y r s) ∘ Φ) 0
    exact (hΦ0.symm ▸ hd_delG a r s).comp 0 (hD0.restrictScalars ℝ).differentiableAt
  have hd_term (r s : ι) : DifferentiableAt ℝ
      (fun w ↦ ((-c k i r) * G (Φ w) r s +
        J w r i * ∑ a : ι, J w a k * wirtingerDel b' a (fun y ↦ G y r s) (Φ w)) *
        star (J w s j)) 0 :=
    (((hd_G r s).const_mul _).fun_add
      ((hd_J r i).fun_mul (DifferentiableAt.fun_sum fun a _ ↦
        (hd_J a k).fun_mul (hd_delG_comp a r s)))).fun_mul (hd_Js s j)
  have hdelBar_G (r s : ι) : wirtingerDelBar b' k (fun y ↦ G y r s) z₀ = star (c k s r) := by
    have hh : (fun y ↦ G y r s) =ᶠ[𝓝 z₀] fun y ↦ star (G y s r) := by
      filter_upwards [hG_herm] with y hy
      have h := congrArg (fun A : Matrix ι ι ℂ ↦ A r s) hy.eq
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [wirtingerDelBar_congr_of_eventuallyEq b' k hh,
      ← star_wirtingerDel b' k ((hG_cd s r).differentiableAt (by simp))]
  rw [wirtingerDelBar_sum b' k _ fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦ hd_term r s]
  have heval_rs (r s : ι) :
      wirtingerDelBar b' k (fun w ↦ ((-c k i r) * G (Φ w) r s +
        J w r i * ∑ a : ι, J w a k * wirtingerDel b' a (fun y ↦ G y r s) (Φ w)) *
        star (J w s j)) 0 =
      ((-c k i r) * star (c k s r) +
        (1 : Matrix ι ι ℂ) r i *
          wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ G y r s)) z₀) *
          (1 : Matrix ι ι ℂ) s j +
      ((-c k i r) * (1 : Matrix ι ι ℂ) r s + (1 : Matrix ι ι ℂ) r i * c k r s) *
        (-star (c k j s)) := by
    have hA_diff : DifferentiableAt ℝ (fun w ↦ (-c k i r) * G (Φ w) r s +
        J w r i * ∑ a : ι, J w a k * wirtingerDel b' a (fun y ↦ G y r s) (Φ w)) 0 :=
      ((hd_G r s).const_mul _).fun_add
        ((hd_J r i).fun_mul (DifferentiableAt.fun_sum fun a _ ↦
          (hd_J a k).fun_mul (hd_delG_comp a r s)))
    rw [wirtingerDelBar_mul b' k hA_diff (hd_Js s j),
      wirtingerDelBar_star_holoNormalJac b' c k s j 0,
      wirtingerDelBar_add b' k ((hd_G r s).const_mul _)
        ((hd_J r i).fun_mul (DifferentiableAt.fun_sum fun a _ ↦
          (hd_J a k).fun_mul (hd_delG_comp a r s))),
      wirtingerDelBar_const_mul b' k _ (hd_G r s),
      wirtingerDelBar_mul b' k (hd_J r i)
        (DifferentiableAt.fun_sum fun a _ ↦ (hd_J a k).fun_mul (hd_delG_comp a r s)),
      wirtingerDelBar_holoNormalJac b' c k r i 0, zero_mul, zero_add,
      wirtingerDelBar_sum b' k _ fun a _ ↦ (hd_J a k).fun_mul (hd_delG_comp a r s)]
    have hcomp1 : wirtingerDelBar b' k (fun w ↦ G (Φ w) r s) 0 = star (c k s r) := by
      have hG' : DifferentiableAt ℝ (fun y ↦ G y r s) (holoNormalMap b' z₀ c 0) := by
        rw [holoNormalMap_zero]; exact (hG_cd r s).differentiableAt (by simp)
      change wirtingerDelBar b' k ((fun y ↦ G y r s) ∘ holoNormalMap b' z₀ c) 0 = _
      rw [wirtingerDelBar_comp_holo b' k hD0 hG', holoNormalMap_zero]
      simp only [hD0_mat, holoNormalJac_zero, Matrix.one_apply]
      have hst (t : ι) : star (if t = k then (1 : ℂ) else 0) = if t = k then 1 else 0 := by
        by_cases h : t = k <;> simp [h]
      simp only [hst, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hdelBar_G r s
    have hcomp2 (a : ι) :
        wirtingerDelBar b' k (fun w ↦ J w a k * wirtingerDel b' a (fun y ↦ G y r s) (Φ w)) 0 =
          (1 : Matrix ι ι ℂ) a k *
            wirtingerDelBar b' k (wirtingerDel b' a (fun y ↦ G y r s)) z₀ := by
      rw [wirtingerDelBar_mul b' k (hd_J a k) (hd_delG_comp a r s),
        wirtingerDelBar_holoNormalJac b' c k a k 0, zero_mul, zero_add, hJ0 a k]
      congr 1
      have hd' : DifferentiableAt ℝ (wirtingerDel b' a (fun y ↦ G y r s))
          (holoNormalMap b' z₀ c 0) := by
        rw [holoNormalMap_zero]; exact hd_delG a r s
      change wirtingerDelBar b' k (wirtingerDel b' a (fun y ↦ G y r s) ∘ holoNormalMap b' z₀ c) 0
        = _
      rw [wirtingerDelBar_comp_holo b' k hD0 hd', holoNormalMap_zero]
      simp only [hD0_mat, holoNormalJac_zero, Matrix.one_apply]
      have hst (t : ι) : star (if t = k then (1 : ℂ) else 0) = if t = k then 1 else 0 := by
        by_cases h : t = k <;> simp [h]
      simp only [hst, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hcomp1, hcomp2, hJ0, hΦ0, hG0]
    have hst : star ((1 : Matrix ι ι ℂ) s j) = (1 : Matrix ι ι ℂ) s j := by
      by_cases h : s = j <;> simp [Matrix.one_apply, h]
    rw [hst]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rfl
  have hsum_r (r : ι) :
      wirtingerDelBar b' k (fun w ↦ ∑ s : ι, ((-c k i r) * G (Φ w) r s +
        J w r i * ∑ a : ι, J w a k * wirtingerDel b' a (fun y ↦ G y r s) (Φ w)) *
        star (J w s j)) 0 =
      (-c k i r) * star (c k j r) +
        (1 : Matrix ι ι ℂ) r i *
          wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ G y r j)) z₀ +
      c k i r * star (c k j r) -
        (1 : Matrix ι ι ℂ) r i * ∑ s : ι, c k r s * star (c k j s) := by
    rw [wirtingerDelBar_sum b' k _ fun s _ ↦ hd_term r s]
    simp_rw [heval_rs r, Finset.sum_add_distrib]
    have hpart1 : ∑ s : ι, ((-c k i r) * star (c k s r) + (1 : Matrix ι ι ℂ) r i *
          wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ G y r s)) z₀) *
          (1 : Matrix ι ι ℂ) s j =
        (-c k i r) * star (c k j r) + (1 : Matrix ι ι ℂ) r i *
          wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ G y r j)) z₀ := by
      simp [Matrix.one_apply]
    have hpart2 : ∑ s : ι, ((-c k i r) * (1 : Matrix ι ι ℂ) r s +
          (1 : Matrix ι ι ℂ) r i * c k r s) * (-star (c k j s)) =
        c k i r * star (c k j r) - (1 : Matrix ι ι ℂ) r i * ∑ s : ι, c k r s * star (c k j s) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h2a : ∑ s : ι, (-c k i r) * (1 : Matrix ι ι ℂ) r s * (-star (c k j s)) =
          c k i r * star (c k j r) := by
        simp [Matrix.one_apply]
      have h2b : ∑ s : ι, (1 : Matrix ι ι ℂ) r i * c k r s * (-star (c k j s)) =
          -((1 : Matrix ι ι ℂ) r i * ∑ s : ι, c k r s * star (c k j s)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [h2a, h2b, sub_eq_add_neg]
    rw [hpart1, hpart2]; ring
  simp_rw [hsum_r]
  have hcancel (r : ι) :
      (-c k i r) * star (c k j r) +
        (1 : Matrix ι ι ℂ) r i * wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ G y r j)) z₀ +
        c k i r * star (c k j r) -
        (1 : Matrix ι ι ℂ) r i * ∑ s : ι, c k r s * star (c k j s) =
      (1 : Matrix ι ι ℂ) r i * wirtingerDelBar b' k (wirtingerDel b' k (fun y ↦ G y r j)) z₀ -
        (1 : Matrix ι ι ℂ) r i * ∑ s : ι, c k r s * star (c k j s) := by ring
  simp_rw [hcancel]
  simp only [Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end HolomorphicNormalCoords

/-! ### Part 3: Kähler Laplacian Regularity, Maximum Principle, and Linearity -/

section LaplacianHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

lemma kahlerLaplacian_contMDiff {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (hσ.kahlerLaplacian u) := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (laplaceBeltrami 𝓘(ℝ, E) u) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
      (u.contMDiff.of_le (by simp))
  have heq : hσ.kahlerLaplacian u = laplaceBeltrami 𝓘(ℝ, E) u :=
    funext fun x ↦ hσ.kahlerLaplacian_eq_laplaceBeltrami u x
  rw [heq]
  exact h1

lemma kahlerLaplacian_nonpos_of_isLocalMax {τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : τ.IsKahlerForm E) {u : M → ℝ} {x : M} (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x)
    (hmax : IsLocalMax u x) : hτ.kahlerLaplacian u x ≤ 0 := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g := hτ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [hτ.kahlerLaplacian_eq_laplaceBeltrami u x]
  exact laplaceBeltrami_nonpos_of_isLocalMax hu hmax

lemma kahlerLaplacian_sub_const_mul {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {u v : M → ℝ} {x : M} (A : ℝ)
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) (hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 v x) :
    hτ.kahlerLaplacian (fun y ↦ u y - A * v y) x =
      hτ.kahlerLaplacian u x - A * hτ.kahlerLaplacian v x := by
  let b₀ := Module.finBasis ℂ E
  have hsub : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ u y - A * v y) x :=
    hu.sub (contMDiffAt_const.mul hv)
  have h1 := kahlerLaplacian_inChart b₀ hτ x (mem_extChartAt_source x) hsub
  have h2 := kahlerLaplacian_inChart b₀ hτ x (mem_extChartAt_source x) hu
  have h3 := kahlerLaplacian_inChart b₀ hτ x (mem_extChartAt_source x) hv
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x x) :=
    (isOpen_extChartAt_target x).mem_nhds
      ((extChartAt 𝓘(ℝ, E) x).map_source (mem_extChartAt_source x))
  have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x).symm
      (extChartAt 𝓘(ℝ, E) x x) :=
    (contMDiffOn_extChartAt_symm (n := (2 : ℕ∞)) x).contMDiffAt hz_nhds
  have huc : ContDiffAt ℝ 2 (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x).symm w) : ℂ))
      (extChartAt 𝓘(ℝ, E) x x) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (extChartAt 𝓘(ℝ, E) x x)
      (contMDiffAt_iff_contDiffAt.mp ((by rwa [(extChartAt 𝓘(ℝ, E) x).left_inv
        (mem_extChartAt_source x)] :
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x))).comp
        _ hsymm))
  have hvc : ContDiffAt ℝ 2 (fun w ↦ (v ((extChartAt 𝓘(ℝ, E) x).symm w) : ℂ))
      (extChartAt 𝓘(ℝ, E) x x) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (extChartAt 𝓘(ℝ, E) x x)
      (contMDiffAt_iff_contDiffAt.mp ((by rwa [(extChartAt 𝓘(ℝ, E) x).left_inv
        (mem_extChartAt_source x)] :
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 v ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x))).comp
        _ hsymm))
  have hpt (α β : Fin (Module.finrank ℂ E)) :
      wirtingerDel b₀ α (wirtingerDelBar b₀ β
          (fun w ↦ ((u ((extChartAt 𝓘(ℝ, E) x).symm w) -
            A * v ((extChartAt 𝓘(ℝ, E) x).symm w) : ℝ) : ℂ)))
        (extChartAt 𝓘(ℝ, E) x x) =
      wirtingerDel b₀ α (wirtingerDelBar b₀ β
          (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x).symm w) : ℂ)))
        (extChartAt 𝓘(ℝ, E) x x) -
        (A : ℂ) * wirtingerDel b₀ α (wirtingerDelBar b₀ β
          (fun w ↦ (v ((extChartAt 𝓘(ℝ, E) x).symm w) : ℂ)))
        (extChartAt 𝓘(ℝ, E) x x) := by
    have hev : wirtingerDelBar b₀ β (fun w ↦ ((u ((extChartAt 𝓘(ℝ, E) x).symm w) -
          A * v ((extChartAt 𝓘(ℝ, E) x).symm w) : ℝ) : ℂ)) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
        fun w ↦ wirtingerDelBar b₀ β (fun y ↦ (u ((extChartAt 𝓘(ℝ, E) x).symm y) : ℂ)) w -
          (A : ℂ) * wirtingerDelBar b₀ β (fun y ↦ (v ((extChartAt 𝓘(ℝ, E) x).symm y) : ℂ)) w := by
      filter_upwards [huc.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞),
        hvc.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with w huw hvw
      have hfn : (fun y ↦ ((u ((extChartAt 𝓘(ℝ, E) x).symm y) -
            A * v ((extChartAt 𝓘(ℝ, E) x).symm y) : ℝ) : ℂ)) =
          fun y ↦ (u ((extChartAt 𝓘(ℝ, E) x).symm y) : ℂ) -
            (A : ℂ) * (v ((extChartAt 𝓘(ℝ, E) x).symm y) : ℂ) := funext fun y ↦ by
        push_cast; rfl
      rw [hfn, wirtingerDelBar_sub b₀ β (huw.differentiableAt (by simp))
        ((hvw.differentiableAt (by simp)).const_mul _),
        wirtingerDelBar_const_mul b₀ β _ (hvw.differentiableAt (by simp))]
    rw [wirtingerDel_congr_of_eventuallyEq b₀ α hev,
      wirtingerDel_sub b₀ α
        ((contDiffAt_wirtingerDelBar b₀ β (n := 1) (by norm_num) huc).differentiableAt one_ne_zero)
        (((contDiffAt_wirtingerDelBar b₀ β (n := 1) (by norm_num) hvc).differentiableAt
          one_ne_zero).const_mul _),
      wirtingerDel_const_mul b₀ α _
        ((contDiffAt_wirtingerDelBar b₀ β (n := 1) (by norm_num) hvc).differentiableAt
          one_ne_zero)]
  have hsum : ∑ α : Fin (Module.finrank ℂ E), ∑ β : Fin (Module.finrank ℂ E),
        ((chartHerm b₀ τ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ β α *
          wirtingerDel b₀ α (wirtingerDelBar b₀ β
            (fun w ↦ (((fun y ↦ u y - A * v y) ∘ (extChartAt 𝓘(ℝ, E) x).symm) w : ℂ)))
            (extChartAt 𝓘(ℝ, E) x x)).re =
      (∑ α : Fin (Module.finrank ℂ E), ∑ β : Fin (Module.finrank ℂ E),
        ((chartHerm b₀ τ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ β α *
          wirtingerDel b₀ α (wirtingerDelBar b₀ β
            (fun w ↦ ((u ∘ (extChartAt 𝓘(ℝ, E) x).symm) w : ℂ)))
            (extChartAt 𝓘(ℝ, E) x x)).re) -
      A * ∑ α : Fin (Module.finrank ℂ E), ∑ β : Fin (Module.finrank ℂ E),
        ((chartHerm b₀ τ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ β α *
          wirtingerDel b₀ α (wirtingerDelBar b₀ β
            (fun w ↦ ((v ∘ (extChartAt 𝓘(ℝ, E) x).symm) w : ℂ)))
            (extChartAt 𝓘(ℝ, E) x x)).re := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change ((chartHerm b₀ τ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ β α *
        wirtingerDel b₀ α (wirtingerDelBar b₀ β
          (fun w ↦ ((u ((extChartAt 𝓘(ℝ, E) x).symm w) -
            A * v ((extChartAt 𝓘(ℝ, E) x).symm w) : ℝ) : ℂ)))
          (extChartAt 𝓘(ℝ, E) x x)).re = _
    rw [hpt α β, mul_sub, Complex.sub_re]
    congr 1
    have hmul : (chartHerm b₀ τ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ β α *
        ((A : ℂ) * wirtingerDel b₀ α (wirtingerDelBar b₀ β
          (fun w ↦ (v ((extChartAt 𝓘(ℝ, E) x).symm w) : ℂ))) (extChartAt 𝓘(ℝ, E) x x)) =
        (A : ℂ) * ((chartHerm b₀ τ x (extChartAt 𝓘(ℝ, E) x x))⁻¹ β α *
          wirtingerDel b₀ α (wirtingerDelBar b₀ β
            (fun w ↦ (v ((extChartAt 𝓘(ℝ, E) x).symm w) : ℂ))) (extChartAt 𝓘(ℝ, E) x x)) := by
      ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  rw [hsum]; ring

end LaplacianHelpers

end TauCeti.SmoothTwoForm.IsKahler
