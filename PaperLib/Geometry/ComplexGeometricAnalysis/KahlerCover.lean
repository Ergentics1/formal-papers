/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCurvature
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Holomorphic Cover Bounds and Kähler Coordinate Identities

This file develops the holomorphic coordinate geometry needed for Yau's `C⁰`, `C²`, and `C³`
a priori estimates on compact Kähler manifolds:

1. **Wirtinger calculus identities and derivative bounds**: Schwarz commutativity for `∂∂` and
   `∂̄∂̄`, complex conjugation rules, inverse matrix Wirtinger derivatives, `∂̄ log` and `∂̄ det`,
   and inductive `iteratedFDeriv` bounds `‖D^k (∂_a f)‖ ≤ ‖D^{k+1} f‖`.
2. **Holomorphic pullback of `hermMat` and Kähler symmetries**:
   `H_{Φ^* α}(w) = (J_Φ(w))ᴴ H_α(Φ(w)) J_Φ(w)`, `∂_c H_{ab} = ∂_b H_{ac}`,
   `∂_{c̄} H_{ab} = ∂_{ā} H_{cb}`, and `∂_{d̄} ∂_c H_{ab} = ∂_{ā} ∂_b H_{dc}`.
3. **Finite holomorphic ball covers**: every compact `n`-dimensional complex manifold admits a
   finite cover by injective holomorphic charts defined on `closedBall 0 2` whose open unit balls
   cover `M`, giving uniform ellipticity and `C³` bounds for the background Kähler metric and
   for any smooth function.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Manifold Topology ContDiff Matrix BigOperators
open scoped Matrix.Norms.Elementwise TauCeti.ComplexManifold
open Manifold Set TopologicalSpace Filter Metric

namespace TauCeti

/-! ### Part 1: Wirtinger calculus identities and derivative bounds -/

section WirtingerIdentities

variable {n : ℕ}

private lemma norm_stdReVec_le (a : Fin n) : ‖stdReVec a‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  by_cases h : k = a <;> simp [stdReVec_apply, h]

private lemma norm_stdImVec_le (a : Fin n) : ‖stdImVec a‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  by_cases h : k = a <;> simp [stdImVec_apply, h]

/-- Negation rule for `wirtDel`. -/
theorem wirtDel_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} (a : Fin n) :
    wirtDel (fun w ↦ -f w) z a = -wirtDel f z a := by
  have h : fderiv ℝ (fun w ↦ -f w) z = -(fderiv ℝ f z) := fderiv_fun_neg
  simp only [wirtDel_def, h, neg_apply, smul_neg]
  module

/-- Negation rule for `wirtDelBar`. -/
theorem wirtDelBar_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} (a : Fin n) :
    wirtDelBar (fun w ↦ -f w) z a = -wirtDelBar f z a := by
  have h : fderiv ℝ (fun w ↦ -f w) z = -(fderiv ℝ f z) := fderiv_fun_neg
  simp only [wirtDelBar_def, h, neg_apply, smul_neg]
  module

/-- Subtraction rule for `wirtDel`. -/
theorem wirtDel_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : (Fin n → ℂ) → F} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin n) :
    wirtDel (fun w ↦ f w - g w) z a = wirtDel f z a - wirtDel g z a := by
  simp_rw [sub_eq_add_neg]
  rw [wirtDel_add hf hg.fun_neg, wirtDel_neg]

/-- Subtraction rule for `wirtDelBar`. -/
theorem wirtDelBar_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : (Fin n → ℂ) → F} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin n) :
    wirtDelBar (fun w ↦ f w - g w) z a = wirtDelBar f z a - wirtDelBar g z a := by
  simp_rw [sub_eq_add_neg]
  rw [wirtDelBar_add hf hg.fun_neg, wirtDelBar_neg]

/-- Complex conjugation intertwines `wirtDel` and `wirtDelBar`. -/
theorem wirtDel_conj {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (a : Fin n) :
    wirtDel (fun w ↦ star (f w)) z a = star (wirtDelBar f z a) := by
  have hfd : fderiv ℝ (fun w ↦ star (f w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [wirtDel_def, wirtDelBar_def, hfd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, smul_eq_mul, star_add, star_mul', Complex.star_def,
    Complex.conj_I, map_inv₀, map_ofNat]
  ring

/-- Complex conjugation intertwines `wirtDelBar` and `wirtDel`. -/
theorem wirtDelBar_conj {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (a : Fin n) :
    wirtDelBar (fun w ↦ star (f w)) z a = star (wirtDel f z a) := by
  have h := congrArg star (wirtDel_conj (f := fun w ↦ star (f w))
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z hf) a)
  simpa [star_star] using h.symm

/-- Real-valued functions satisfy `star (∂_a φ) = ∂_{ā} φ`. -/
theorem star_wirtDel_ofReal {φ : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (a : Fin n) :
    star (wirtDel (fun w ↦ (φ w : ℂ)) z a) = wirtDelBar (fun w ↦ (φ w : ℂ)) z a := by
  have hc : DifferentiableAt ℝ (fun w ↦ (φ w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hφ
  rw [← wirtDelBar_conj hc a]
  congr 1; funext w; exact Complex.conj_ofReal _

/-- Symmetry of mixed holomorphic derivatives: `∂_a ∂_b f = ∂_b ∂_a f`. -/
theorem wirtDel_wirtDel_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f z) (a b : Fin n) :
    wirtDel (fun w ↦ wirtDel f w b) z a = wirtDel (fun w ↦ wirtDel f w a) z b := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd_eval (v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ fderiv ℝ f w v) z =
        (ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) z) :=
    ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp z hfd_diff.hasFDerivAt).fderiv
  have hdiff_eval (v : Fin n → ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w v) z :=
    (ContinuousLinearMap.apply ℝ F v).differentiableAt.comp z hfd_diff
  have hdiff_sm (c : ℂ) (v : Fin n → ℂ) :
      DifferentiableAt ℝ (fun w ↦ c • fderiv ℝ f w v) z :=
    ((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ).differentiableAt.comp z (hdiff_eval v)
  have hexpand (p q : Fin n) :
      wirtDel (fun w ↦ wirtDel f w q) z p =
        (4⁻¹ : ℂ) • (fderiv ℝ (fderiv ℝ f) z (stdReVec p) (stdReVec q) -
            fderiv ℝ (fderiv ℝ f) z (stdImVec p) (stdImVec q)) -
          ((4⁻¹ : ℂ) * Complex.I) • (fderiv ℝ (fderiv ℝ f) z (stdReVec p) (stdImVec q) +
            fderiv ℝ (fderiv ℝ f) z (stdImVec p) (stdReVec q)) := by
    have hfun : (fun w ↦ wirtDel f w q) = fun w ↦
        (2⁻¹ : ℂ) • fderiv ℝ f w (stdReVec q) +
          (-(2⁻¹ : ℂ) * Complex.I) • fderiv ℝ f w (stdImVec q) := by
      funext w; rw [wirtDel_def]; module
    rw [hfun, wirtDel_add (hdiff_sm _ _) (hdiff_sm _ _),
      wirtDel_const_smul _ (hdiff_eval _), wirtDel_const_smul _ (hdiff_eval _),
      wirtDel_def, wirtDel_def, hfd_eval, hfd_eval]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_sub,
      smul_add, smul_smul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : (2⁻¹ : ℂ) * (2⁻¹ : ℂ) = (4⁻¹ : ℂ) := by norm_num
    have h2 : (-(2⁻¹ : ℂ) * Complex.I) * ((2⁻¹ : ℂ) * Complex.I) = (4⁻¹ : ℂ) := by
      calc (-(2⁻¹ : ℂ) * Complex.I) * ((2⁻¹ : ℂ) * Complex.I)
          = -((2⁻¹ : ℂ) * (2⁻¹ : ℂ)) * (Complex.I * Complex.I) := by ring
        _ = -(4⁻¹ : ℂ) * (-1) := by rw [h1, hI2]
        _ = (4⁻¹ : ℂ) := by ring
    have h3 : (2⁻¹ : ℂ) * ((2⁻¹ : ℂ) * Complex.I) = (4⁻¹ : ℂ) * Complex.I := by
      rw [← mul_assoc, h1]
    have h4 : (-(2⁻¹ : ℂ) * Complex.I) * (2⁻¹ : ℂ) = -((4⁻¹ : ℂ) * Complex.I) := by
      calc (-(2⁻¹ : ℂ) * Complex.I) * (2⁻¹ : ℂ)
          = -((2⁻¹ : ℂ) * (2⁻¹ : ℂ)) * Complex.I := by ring
        _ = -((4⁻¹ : ℂ) * Complex.I) := by rw [h1]; ring
    rw [h1, h2, h3, h4]
    module
  rw [hexpand a b, hexpand b a,
    hsymm.eq (stdReVec a) (stdReVec b),
    hsymm.eq (stdImVec a) (stdImVec b),
    hsymm.eq (stdReVec a) (stdImVec b),
    hsymm.eq (stdImVec a) (stdReVec b),
    add_comm (fderiv ℝ (fderiv ℝ f) z (stdImVec b) (stdReVec a))]

/-- Symmetry of mixed antiholomorphic derivatives: `∂_{ā} ∂_{b̄} f = ∂_{b̄} ∂_{ā} f`. -/
theorem wirtDelBar_wirtDelBar_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f z) (a b : Fin n) :
    wirtDelBar (fun w ↦ wirtDelBar f w b) z a = wirtDelBar (fun w ↦ wirtDelBar f w a) z b := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd_eval (v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ fderiv ℝ f w v) z =
        (ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) z) :=
    ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp z hfd_diff.hasFDerivAt).fderiv
  have hdiff_eval (v : Fin n → ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w v) z :=
    (ContinuousLinearMap.apply ℝ F v).differentiableAt.comp z hfd_diff
  have hdiff_sm (c : ℂ) (v : Fin n → ℂ) :
      DifferentiableAt ℝ (fun w ↦ c • fderiv ℝ f w v) z :=
    ((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ).differentiableAt.comp z (hdiff_eval v)
  have hexpand (p q : Fin n) :
      wirtDelBar (fun w ↦ wirtDelBar f w q) z p =
        (4⁻¹ : ℂ) • (fderiv ℝ (fderiv ℝ f) z (stdReVec p) (stdReVec q) -
            fderiv ℝ (fderiv ℝ f) z (stdImVec p) (stdImVec q)) +
          ((4⁻¹ : ℂ) * Complex.I) • (fderiv ℝ (fderiv ℝ f) z (stdReVec p) (stdImVec q) +
            fderiv ℝ (fderiv ℝ f) z (stdImVec p) (stdReVec q)) := by
    have hfun : (fun w ↦ wirtDelBar f w q) = fun w ↦
        (2⁻¹ : ℂ) • fderiv ℝ f w (stdReVec q) +
          ((2⁻¹ : ℂ) * Complex.I) • fderiv ℝ f w (stdImVec q) := by
      funext w; rw [wirtDelBar_def]; module
    rw [hfun, wirtDelBar_add (hdiff_sm _ _) (hdiff_sm _ _),
      wirtDelBar_const_smul _ (hdiff_eval _), wirtDelBar_const_smul _ (hdiff_eval _),
      wirtDelBar_def, wirtDelBar_def, hfd_eval, hfd_eval]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_add,
      smul_smul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : (2⁻¹ : ℂ) * (2⁻¹ : ℂ) = (4⁻¹ : ℂ) := by norm_num
    have h2 : ((2⁻¹ : ℂ) * Complex.I) * ((2⁻¹ : ℂ) * Complex.I) = -(4⁻¹ : ℂ) := by
      calc ((2⁻¹ : ℂ) * Complex.I) * ((2⁻¹ : ℂ) * Complex.I)
          = ((2⁻¹ : ℂ) * (2⁻¹ : ℂ)) * (Complex.I * Complex.I) := by ring
        _ = (4⁻¹ : ℂ) * (-1) := by rw [h1, hI2]
        _ = -(4⁻¹ : ℂ) := by ring
    have h3 : (2⁻¹ : ℂ) * ((2⁻¹ : ℂ) * Complex.I) = (4⁻¹ : ℂ) * Complex.I := by
      rw [← mul_assoc, h1]
    have h4 : ((2⁻¹ : ℂ) * Complex.I) * (2⁻¹ : ℂ) = (4⁻¹ : ℂ) * Complex.I := by
      rw [mul_comm, h3]
    rw [h1, h2, h3, h4]
    module
  rw [hexpand a b, hexpand b a,
    hsymm.eq (stdReVec a) (stdReVec b),
    hsymm.eq (stdImVec a) (stdImVec b),
    hsymm.eq (stdReVec a) (stdImVec b),
    hsymm.eq (stdImVec a) (stdReVec b),
    add_comm (fderiv ℝ (fderiv ℝ f) z (stdImVec b) (stdReVec a))]

/-- Antiholomorphic derivative of a real logarithm. -/
theorem wirtDelBar_ofReal_log {g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hg : DifferentiableAt ℝ g z) (hpos : 0 < g z) (a : Fin n) :
    wirtDelBar (fun w ↦ (Real.log (g w) : ℂ)) z a =
      ((g z : ℂ)⁻¹) * wirtDelBar (fun w ↦ (g w : ℂ)) z a := by
  have hlog_diff : DifferentiableAt ℝ (fun w ↦ Real.log (g w)) z := hg.log hpos.ne'
  rw [← star_wirtDel_ofReal hlog_diff a, ← star_wirtDel_ofReal hg a,
    wirtDel_ofReal_log hg hpos a, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    DifferentiableAt ℝ (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hfun : (fun w ↦ ∏ i ∈ insert a t, f i w) = fun w ↦ f a w * ∏ i ∈ t, f i w := by
      funext w; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_matrix_det {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ} (hA : ∀ i j, DifferentiableAt ℝ (fun w ↦ A w i j) z) :
    DifferentiableAt ℝ (fun w ↦ (A w).det) z := by
  have hfun : (fun w ↦ (A w).det) =
      fun w ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i, A w (σ i) i := by
    funext w; exact Matrix.det_apply' (A w)
  rw [hfun]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_finset_prod Finset.univ fun i _ ↦ hA (σ i) i).const_mul _

private lemma differentiableAt_matrix_inv_entry {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ} (hA : ∀ i j, DifferentiableAt ℝ (fun w ↦ A w i j) z)
    (hdet : (A z).det ≠ 0) (i j : Fin n) :
    DifferentiableAt ℝ (fun w ↦ (A w)⁻¹ i j) z := by
  have hadj_d : DifferentiableAt ℝ (fun w ↦ (A w).adjugate i j) z := by
    have hfun : (fun w ↦ (A w).adjugate i j) = fun w ↦
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          ∏ k, (if σ k = j then (if k = i then (1 : ℂ) else 0) else A w (σ k) k) := by
      funext w
      rw [Matrix.adjugate_apply, Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
      simp [Matrix.updateRow_apply, Pi.single_apply]
    rw [hfun]
    exact DifferentiableAt.fun_sum fun σ _ ↦
      (differentiableAt_finset_prod Finset.univ fun k _ ↦ by
        split_ifs
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact hA (σ k) k).const_mul _
  have hinv_eq : (fun w ↦ (A w)⁻¹ i j) = fun w ↦ (A w).det⁻¹ * (A w).adjugate i j := by
    funext w; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact ((differentiableAt_matrix_det hA).inv hdet).mul hadj_d

/-- Antiholomorphic Jacobi determinant derivative formula. -/
theorem wirtDelBar_det_eq_det_mul_trace {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ} (hA : ∀ i j, DifferentiableAt ℝ (fun w ↦ A w i j) z)
    (hdet : IsUnit (A z).det) (a : Fin n) :
    wirtDelBar (fun w ↦ (A w).det) z a =
      (A z).det * ∑ p : Fin n, ∑ q : Fin n,
        (A z)⁻¹ q p * wirtDelBar (fun w ↦ A w p q) z a := by
  let B : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun w ↦ Matrix.of fun i j ↦ star (A w i j)
  have hB : ∀ i j, DifferentiableAt ℝ (fun w ↦ B w i j) z := fun i j ↦
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z (hA i j)
  have hB_mat : DifferentiableAt ℝ B z :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ hB i j
  have hBdet : ∀ w, (B w).det = star (A w).det := fun w ↦ by
    change ((starRingEnd ℂ).mapMatrix (A w)).det = starRingEnd ℂ (A w).det
    exact (RingHom.map_det (starRingEnd ℂ) (A w)).symm
  have hBunit : IsUnit (B z).det := by
    rw [hBdet z]; exact hdet.map (starRingEnd ℂ)
  have hBinv : (B z)⁻¹ = (starRingEnd ℂ).mapMatrix (A z)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    change ((starRingEnd ℂ).mapMatrix (A z)) * ((starRingEnd ℂ).mapMatrix (A z)⁻¹) = 1
    rw [← map_mul (starRingEnd ℂ).mapMatrix, Matrix.mul_nonsing_inv _ hdet,
      map_one (starRingEnd ℂ).mapMatrix]
  have hdiff_det : DifferentiableAt ℝ (fun w ↦ (A w).det) z := differentiableAt_matrix_det hA
  have hw := congrArg star (wirtDel_det_eq_det_mul_trace hB_mat hBunit.ne_zero a)
  have hBdet_eq : (fun w ↦ (B w).det) = fun w ↦ star (A w).det := funext hBdet
  rw [hBdet_eq, wirtDel_conj hdiff_det a, star_star, hBdet z, star_mul', star_star] at hw
  rw [hw]
  congr 1
  change star (∑ q : Fin n, ∑ p : Fin n,
      (B z)⁻¹ q p * wirtDel (fun w ↦ B w p q) z a) = _
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hBp : (fun w ↦ B w q p) = fun w ↦ star (A w q p) := rfl
  rw [star_mul', hBp, wirtDel_conj (hA q p) a, hBinv]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.star_def, starRingEnd_self_apply]

/-- Smoothness of entries of the matrix inverse where `det A z ≠ 0`. -/
theorem contDiffAt_matrix_inv_entry {N : ℕ∞} {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ} (hA : ∀ i j, ContDiffAt ℝ N (fun w ↦ A w i j) z)
    (hdet : (A z).det ≠ 0) (a b : Fin n) :
    ContDiffAt ℝ N (fun w ↦ (A w)⁻¹ a b) z := by
  have hdet_cd : ContDiffAt ℝ N (fun w ↦ (A w).det) z := by
    have hfun : (fun w ↦ (A w).det) =
        fun w ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i, A w (σ i) i := by
      funext w; exact Matrix.det_apply' (A w)
    rw [hfun]
    exact ContDiffAt.sum fun σ _ ↦
      contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hA (σ i) i)
  have hadj_cd : ContDiffAt ℝ N (fun w ↦ (A w).adjugate a b) z := by
    have hfun : (fun w ↦ (A w).adjugate a b) = fun w ↦
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          ∏ i, (if σ i = b then (if i = a then (1 : ℂ) else 0) else A w (σ i) i) := by
      funext w
      rw [Matrix.adjugate_apply, Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
      simp [Matrix.updateRow_apply, Pi.single_apply]
    rw [hfun]
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ by
      split_ifs
      · exact contDiffAt_const
      · exact contDiffAt_const
      · exact hA (σ i) i)
  have hinv_eq : (fun w ↦ (A w)⁻¹ a b) = fun w ↦ (A w).det⁻¹ * (A w).adjugate a b := by
    funext w
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hdet_cd.inv hdet).mul hadj_cd

/-- Holomorphic derivative of a matrix inverse: `∂_c (A⁻¹)_{a b} = - (A⁻¹ (∂_c A) A⁻¹)_{a b}`. -/
theorem wirtDel_matrix_inv_entry {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun w ↦ A w i j) z) (hdet : IsUnit (A z).det)
    (a b c : Fin n) :
    wirtDel (fun w ↦ (A w)⁻¹ a b) z c =
      -∑ p : Fin n, ∑ q : Fin n,
        (A z)⁻¹ a p * wirtDel (fun w ↦ A w p q) z c * (A z)⁻¹ q b := by
  have hdet_ne : (A z).det ≠ 0 := hdet.ne_zero
  have hdet_cont : ContinuousAt (fun w ↦ (A w).det) z :=
    (differentiableAt_matrix_det hA).continuousAt
  have hinv_diff (i j : Fin n) : DifferentiableAt ℝ (fun w ↦ (A w)⁻¹ i j) z :=
    differentiableAt_matrix_inv_entry hA hdet_ne i j
  have hprod_ev (p : Fin n) :
      (fun w ↦ ∑ q : Fin n, A w p q * (A w)⁻¹ q b) =ᶠ[nhds z]
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) p b := by
    filter_upwards [hdet_cont.eventually_ne hdet_ne] with w hw
    have hm := congrFun (congrFun (Matrix.mul_nonsing_inv (A w) (isUnit_iff_ne_zero.mpr hw)) p) b
    simpa [Matrix.mul_apply] using hm
  have hzero (p : Fin n) :
      ∑ q : Fin n, (wirtDel (fun w ↦ A w p q) z c * (A z)⁻¹ q b +
        A z p q * wirtDel (fun w ↦ (A w)⁻¹ q b) z c) = 0 := by
    have h1 := wirtDel_congr_of_eventuallyEq (hprod_ev p) c
    rw [wirtDel_const, wirtDel_sum Finset.univ (f := fun q w ↦ A w p q * (A w)⁻¹ q b)
      (fun q _ ↦ (hA p q).mul (hinv_diff q b))] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun q _ ↦ (wirtDel_mul (hA p q) (hinv_diff q b) c).symm
  have hsum_zero : ∑ p : Fin n, (A z)⁻¹ a p *
      ∑ q : Fin n, (wirtDel (fun w ↦ A w p q) z c * (A z)⁻¹ q b +
        A z p q * wirtDel (fun w ↦ (A w)⁻¹ q b) z c) = 0 := by
    simp [hzero]
  have hsplit : ∑ p : Fin n, (A z)⁻¹ a p *
      ∑ q : Fin n, (wirtDel (fun w ↦ A w p q) z c * (A z)⁻¹ q b +
        A z p q * wirtDel (fun w ↦ (A w)⁻¹ q b) z c) =
      (∑ p : Fin n, ∑ q : Fin n, (A z)⁻¹ a p * wirtDel (fun w ↦ A w p q) z c * (A z)⁻¹ q b) +
        wirtDel (fun w ↦ (A w)⁻¹ a b) z c := by
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    · rw [Finset.sum_comm]
      have hid (q : Fin n) : ∑ p : Fin n, (A z)⁻¹ a p * A z p q = if a = q then 1 else 0 := by
        have hm := congrFun (congrFun (Matrix.nonsing_inv_mul (A z) hdet) a) q
        simpa [Matrix.mul_apply, Matrix.one_apply] using hm
      calc ∑ q : Fin n, ∑ p : Fin n, (A z)⁻¹ a p * (A z p q * wirtDel (fun w ↦ (A w)⁻¹ q b) z c)
          = ∑ q : Fin n, (∑ p : Fin n, (A z)⁻¹ a p * A z p q) *
              wirtDel (fun w ↦ (A w)⁻¹ q b) z c := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ q : Fin n, (if a = q then (1 : ℂ) else 0) * wirtDel (fun w ↦ (A w)⁻¹ q b) z c := by
            refine Finset.sum_congr rfl fun q _ ↦ by rw [hid q]
        _ = wirtDel (fun w ↦ (A w)⁻¹ a b) z c := by simp
  linear_combination hsum_zero - hsplit

/-- Antiholomorphic derivative of a matrix inverse. -/
theorem wirtDelBar_matrix_inv_entry {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun w ↦ A w i j) z) (hdet : IsUnit (A z).det)
    (a b c : Fin n) :
    wirtDelBar (fun w ↦ (A w)⁻¹ a b) z c =
      -∑ p : Fin n, ∑ q : Fin n,
        (A z)⁻¹ a p * wirtDelBar (fun w ↦ A w p q) z c * (A z)⁻¹ q b := by
  let B : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun w ↦ Matrix.of fun i j ↦ star (A w i j)
  have hB : ∀ i j, DifferentiableAt ℝ (fun w ↦ B w i j) z := fun i j ↦
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z (hA i j)
  have hBdet : ∀ w, (B w).det = star (A w).det := fun w ↦ by
    change ((starRingEnd ℂ).mapMatrix (A w)).det = starRingEnd ℂ (A w).det
    exact (RingHom.map_det (starRingEnd ℂ) (A w)).symm
  have hBunit : IsUnit (B z).det := by rw [hBdet z]; exact hdet.map (starRingEnd ℂ)
  have hBinv : ∀ w, (B w)⁻¹ = (starRingEnd ℂ).mapMatrix (A w)⁻¹ := fun w ↦ by
    by_cases hw : IsUnit (A w).det
    · refine Matrix.inv_eq_right_inv ?_
      change ((starRingEnd ℂ).mapMatrix (A w)) * ((starRingEnd ℂ).mapMatrix (A w)⁻¹) = 1
      rw [← map_mul (starRingEnd ℂ).mapMatrix, Matrix.mul_nonsing_inv _ hw,
        map_one (starRingEnd ℂ).mapMatrix]
    · have h0 : (A w).det = 0 := by simpa [isUnit_iff_ne_zero] using hw
      have h0B : (B w).det = 0 := by rw [hBdet w, h0, star_zero]
      rw [Matrix.inv_def, Matrix.inv_def, h0, h0B, Ring.inverse_zero, zero_smul, zero_smul]
      ext i j; simp
  have hinv_diff : DifferentiableAt ℝ (fun w ↦ (A w)⁻¹ a b) z :=
    differentiableAt_matrix_inv_entry hA hdet.ne_zero a b
  have hw := congrArg star (wirtDel_matrix_inv_entry hB hBunit a b c)
  have hBinv_ab : (fun w ↦ (B w)⁻¹ a b) = fun w ↦ star ((A w)⁻¹ a b) := by
    funext w; rw [hBinv w]; simp [RingHom.mapMatrix_apply]
  rw [hBinv_ab, wirtDel_conj hinv_diff c, star_star, star_neg, star_sum] at hw
  rw [hw]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hBp : (fun w ↦ B w p q) = fun w ↦ star (A w p q) := rfl
  rw [star_mul', star_mul', hBp, wirtDel_conj (hA p q) c, star_star, hBinv z]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.star_def, starRingEnd_self_apply]

/-- Inductive `iteratedFDeriv` bound for `wirtDel`: `‖D^k (∂_a f)‖ ≤ ‖D^{k+1} f‖`. -/
theorem norm_iteratedFDeriv_wirtDel_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} {k : ℕ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f z) (a : Fin n) :
    ‖iteratedFDeriv ℝ k (fun w ↦ wirtDel f w a) z‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
  have hfd : ContDiffAt ℝ (k : ℕ) (fderiv ℝ f) z := hf.fderiv_right (by norm_cast)
  let L₁ : F →L[ℝ] F := ((2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
  let L₂ : F →L[ℝ] F :=
    ((-(2⁻¹ : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
  have hL₁ : ‖L₁‖ ≤ (2 : ℝ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖(2⁻¹ : ℂ) • v‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
  have hL₂ : ‖L₂‖ ≤ (2 : ℝ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖(-(2⁻¹ : ℂ) * Complex.I) • v‖ ≤ _
    rw [norm_smul, norm_mul, norm_neg, norm_inv, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hev : (fun w ↦ wirtDel f w a) =
      (L₁ ∘ fun w ↦ fderiv ℝ f w (stdReVec a)) + (L₂ ∘ fun w ↦ fderiv ℝ f w (stdImVec a)) := by
    funext w
    simp only [Pi.add_apply, Function.comp_apply, wirtDel_def, L₁, L₂,
      ContinuousLinearMap.coe_restrictScalars', smul_apply, ContinuousLinearMap.id_apply]
    module
  have hcd1 : ContDiffAt ℝ (k : ℕ) (fun w ↦ fderiv ℝ f w (stdReVec a)) z :=
    (ContinuousLinearMap.apply ℝ F (stdReVec a)).contDiff.contDiffAt.comp z hfd
  have hcd2 : ContDiffAt ℝ (k : ℕ) (fun w ↦ fderiv ℝ f w (stdImVec a)) z :=
    (ContinuousLinearMap.apply ℝ F (stdImVec a)).contDiff.contDiffAt.comp z hfd
  rw [hev, iteratedFDeriv_add_apply (L₁.contDiff.contDiffAt.comp z hcd1)
    (L₂.contDiff.contDiffAt.comp z hcd2)]
  have hb1 : ‖iteratedFDeriv ℝ k (L₁ ∘ fun w ↦ fderiv ℝ f w (stdReVec a)) z‖ ≤
      (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
    calc ‖iteratedFDeriv ℝ k (L₁ ∘ fun w ↦ fderiv ℝ f w (stdReVec a)) z‖
        ≤ ‖L₁‖ * ‖iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w (stdReVec a)) z‖ :=
          L₁.norm_iteratedFDeriv_comp_left hcd1 le_rfl
      _ ≤ (2 : ℝ)⁻¹ * (‖stdReVec a‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖) := by
          gcongr
          exact norm_iteratedFDeriv_clm_apply_const hfd le_rfl
      _ ≤ (2 : ℝ)⁻¹ * (1 * ‖iteratedFDeriv ℝ (k + 1) f z‖) := by
          rw [norm_iteratedFDeriv_fderiv]
          gcongr
          exact norm_stdReVec_le a
      _ = (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (k + 1) f z‖ := by ring
  have hb2 : ‖iteratedFDeriv ℝ k (L₂ ∘ fun w ↦ fderiv ℝ f w (stdImVec a)) z‖ ≤
      (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
    calc ‖iteratedFDeriv ℝ k (L₂ ∘ fun w ↦ fderiv ℝ f w (stdImVec a)) z‖
        ≤ ‖L₂‖ * ‖iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w (stdImVec a)) z‖ :=
          L₂.norm_iteratedFDeriv_comp_left hcd2 le_rfl
      _ ≤ (2 : ℝ)⁻¹ * (‖stdImVec a‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖) := by
          gcongr
          exact norm_iteratedFDeriv_clm_apply_const hfd le_rfl
      _ ≤ (2 : ℝ)⁻¹ * (1 * ‖iteratedFDeriv ℝ (k + 1) f z‖) := by
          rw [norm_iteratedFDeriv_fderiv]
          gcongr
          exact norm_stdImVec_le a
      _ = (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (k + 1) f z‖ := by ring
  linarith [norm_add_le
    (iteratedFDeriv ℝ k (L₁ ∘ fun w ↦ fderiv ℝ f w (stdReVec a)) z)
    (iteratedFDeriv ℝ k (L₂ ∘ fun w ↦ fderiv ℝ f w (stdImVec a)) z)]

/-- Inductive `iteratedFDeriv` bound for `wirtDelBar`: `‖D^k (∂_{ā} f)‖ ≤ ‖D^{k+1} f‖`. -/
theorem norm_iteratedFDeriv_wirtDelBar_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} {k : ℕ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f z) (a : Fin n) :
    ‖iteratedFDeriv ℝ k (fun w ↦ wirtDelBar f w a) z‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
  have hfd : ContDiffAt ℝ (k : ℕ) (fderiv ℝ f) z := hf.fderiv_right (by norm_cast)
  let L₁ : F →L[ℝ] F := ((2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
  let L₂ : F →L[ℝ] F :=
    (((2⁻¹ : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
  have hL₁ : ‖L₁‖ ≤ (2 : ℝ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖(2⁻¹ : ℂ) • v‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
  have hL₂ : ‖L₂‖ ≤ (2 : ℝ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖((2⁻¹ : ℂ) * Complex.I) • v‖ ≤ _
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hev : (fun w ↦ wirtDelBar f w a) =
      (L₁ ∘ fun w ↦ fderiv ℝ f w (stdReVec a)) + (L₂ ∘ fun w ↦ fderiv ℝ f w (stdImVec a)) := by
    funext w
    simp only [Pi.add_apply, Function.comp_apply, wirtDelBar_def, L₁, L₂,
      ContinuousLinearMap.coe_restrictScalars', smul_apply, ContinuousLinearMap.id_apply]
    module
  have hcd1 : ContDiffAt ℝ (k : ℕ) (fun w ↦ fderiv ℝ f w (stdReVec a)) z :=
    (ContinuousLinearMap.apply ℝ F (stdReVec a)).contDiff.contDiffAt.comp z hfd
  have hcd2 : ContDiffAt ℝ (k : ℕ) (fun w ↦ fderiv ℝ f w (stdImVec a)) z :=
    (ContinuousLinearMap.apply ℝ F (stdImVec a)).contDiff.contDiffAt.comp z hfd
  rw [hev, iteratedFDeriv_add_apply (L₁.contDiff.contDiffAt.comp z hcd1)
    (L₂.contDiff.contDiffAt.comp z hcd2)]
  have hb1 : ‖iteratedFDeriv ℝ k (L₁ ∘ fun w ↦ fderiv ℝ f w (stdReVec a)) z‖ ≤
      (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
    calc ‖iteratedFDeriv ℝ k (L₁ ∘ fun w ↦ fderiv ℝ f w (stdReVec a)) z‖
        ≤ ‖L₁‖ * ‖iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w (stdReVec a)) z‖ :=
          L₁.norm_iteratedFDeriv_comp_left hcd1 le_rfl
      _ ≤ (2 : ℝ)⁻¹ * (‖stdReVec a‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖) := by
          gcongr
          exact norm_iteratedFDeriv_clm_apply_const hfd le_rfl
      _ ≤ (2 : ℝ)⁻¹ * (1 * ‖iteratedFDeriv ℝ (k + 1) f z‖) := by
          rw [norm_iteratedFDeriv_fderiv]
          gcongr
          exact norm_stdReVec_le a
      _ = (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (k + 1) f z‖ := by ring
  have hb2 : ‖iteratedFDeriv ℝ k (L₂ ∘ fun w ↦ fderiv ℝ f w (stdImVec a)) z‖ ≤
      (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
    calc ‖iteratedFDeriv ℝ k (L₂ ∘ fun w ↦ fderiv ℝ f w (stdImVec a)) z‖
        ≤ ‖L₂‖ * ‖iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w (stdImVec a)) z‖ :=
          L₂.norm_iteratedFDeriv_comp_left hcd2 le_rfl
      _ ≤ (2 : ℝ)⁻¹ * (‖stdImVec a‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖) := by
          gcongr
          exact norm_iteratedFDeriv_clm_apply_const hfd le_rfl
      _ ≤ (2 : ℝ)⁻¹ * (1 * ‖iteratedFDeriv ℝ (k + 1) f z‖) := by
          rw [norm_iteratedFDeriv_fderiv]
          gcongr
          exact norm_stdImVec_le a
      _ = (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (k + 1) f z‖ := by ring
  linarith [norm_add_le
    (iteratedFDeriv ℝ k (L₁ ∘ fun w ↦ fderiv ℝ f w (stdReVec a)) z)
    (iteratedFDeriv ℝ k (L₂ ∘ fun w ↦ fderiv ℝ f w (stdImVec a)) z)]

/-- Order-1 bound `‖∂_a f(z)‖ ≤ ‖D¹ f(z)‖`. -/
theorem norm_wirtDel_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} (hf : ContDiffAt ℝ 1 f z) (a : Fin n) :
    ‖wirtDel f z a‖ ≤ ‖iteratedFDeriv ℝ 1 f z‖ := by
  simpa [norm_iteratedFDeriv_zero] using norm_iteratedFDeriv_wirtDel_le (k := 0) hf a

/-- Order-1 bound `‖∂_{ā} f(z)‖ ≤ ‖D¹ f(z)‖`. -/
theorem norm_wirtDelBar_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} (hf : ContDiffAt ℝ 1 f z) (a : Fin n) :
    ‖wirtDelBar f z a‖ ≤ ‖iteratedFDeriv ℝ 1 f z‖ := by
  simpa [norm_iteratedFDeriv_zero] using norm_iteratedFDeriv_wirtDelBar_le (k := 0) hf a

end WirtingerIdentities

/-! ### Part 2: Holomorphic pullbacks of `hermMat` and Kähler symmetries -/

section HolomorphicPullbackAndSymmetry

variable {n : ℕ}

/-- Complex Jacobian matrix of a map `Φ : V → U` between opens in `Fin n → ℂ`. -/
def holoJac {V U : Opens (Fin n → ℂ)} (Φ : V → U) (w : V) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    fderiv ℝ (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))) w.1 (stdReVec j) i

@[simp] theorem holoJac_apply {V U : Opens (Fin n → ℂ)} (Φ : V → U) (w : V) (i j : Fin n) :
    holoJac Φ w i j =
      fderiv ℝ (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))) w.1 (stdReVec j) i :=
  rfl

/-- Pullback of `hermMat` under a holomorphic map `Φ : V → U`:
`H_{Φ^* α}(w) = (J_Φ(w))ᴴ * H_α(Φ(w)) * J_Φ(w)`. -/
theorem hermMat_mpullback_holo {V U : Opens (Fin n → ℂ)} {Φ : V → U}
    (hΦ : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ)
    {α : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hα : α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U)) (w : V) :
    hermMat (SmoothForm.mpullback Φ (by simpa using hΦ.restrictScalars ℝ) α) w =
      (holoJac Φ w)ᴴ * hermMat α (Φ w) * holoJac Φ w := by
  have hΦR : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ Φ := by
    simpa using hΦ.restrictScalars ℝ
  let β : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) V := SmoothForm.mpullback Φ hΦR α
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hΦ.mdifferentiable (by simp))
  have hpull_inv :
      β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) V) := by
    rw [SmoothTwoForm.invariant_iff]
    intro y u v
    change (SmoothForm.mpullback Φ hΦR α).eval₂ y _ _ = (SmoothForm.mpullback Φ hΦR α).eval₂ y _ _
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
      (isPseudoholomorphic_iff.mp hJ y).mfderiv_apply_commute,
      (isPseudoholomorphic_iff.mp hJ y).mfderiv_apply_commute]
    exact SmoothTwoForm.invariant_iff.mp hα (Φ y) _ _
  have hΦ_val : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (fun y : V ↦ (Φ y : Fin n → ℂ)) :=
    (contMDiff_subtype_val (U := U)).comp hΦR
  let DΦ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) Φ w
  have hmf_eq (v : Fin n → ℂ) :
      DΦ v = fderiv ℝ (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))) w.1 v := by
    have h1 := mvfderiv_eq_fderiv_extZero (f := fun y : V ↦ (Φ y : Fin n → ℂ))
      ((hΦ_val w).mdifferentiableAt (by simp)) v
    have hcomp := mfderiv_comp w
      ((contMDiff_subtype_val (U := U) (n := ∞) (Φ w)).mdifferentiableAt (by simp))
      ((hΦR w).mdifferentiableAt (by simp))
    rw [TauCeti.Manifold.mfderiv_subtype_val] at hcomp
    have hcomp_v := congrArg (fun L ↦ L v) hcomp
    have hts := TauCeti.Manifold.tangentSpaceOpenEquiv_apply
      (E := Fin n → ℂ) (I := 𝓘(ℝ, Fin n → ℂ)) (Φ w) (DΦ v)
    change (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ)) w) v =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (E := Fin n → ℂ) (I := 𝓘(ℝ, Fin n → ℂ))
        (Φ w)) (DΦ v) at hcomp_v
    rw [hts] at hcomp_v
    rw [← h1]
    exact hcomp_v.symm
  have hI_comm (u : Fin n → ℂ) : DΦ (Complex.I • u) = Complex.I • DΦ u := by
    have hc := (isPseudoholomorphic_iff.mp hJ w).mfderiv_apply_commute u
    have hV := SmoothAlmostComplexStructure.ofComplexManifold_apply
      (E := Fin n → ℂ) (M := V) w u
    have hU := SmoothAlmostComplexStructure.ofComplexManifold_apply
      (E := Fin n → ℂ) (M := U) (Φ w) (DΦ u)
    dsimp only at hV hU
    change DΦ (((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) V).toEndomorphism w)
        u) =
      ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U).toEndomorphism (Φ w))
        (DΦ u) at hc
    rw [hV, hU] at hc
    exact hc
  have hmf_mulVec (v : Fin n → ℂ) : DΦ v = holoJac Φ w *ᵥ v := by
    have hC : ∀ c : ℂ, ∀ u : Fin n → ℂ, DΦ (c • u) = c • DΦ u := fun c u ↦ by
      have hsplit : c • u = c.re • u + c.im • (Complex.I • u) := by
        ext k; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
        linear_combination u k * (Complex.re_add_im c).symm
      rw [hsplit, map_add, map_smul, map_smul, hI_comm u]
      ext k; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (DΦ u k) * Complex.re_add_im c
    have hv_sum : v = ∑ j : Fin n, v j • stdReVec j := by
      ext k; simp [Finset.sum_apply, stdReVec_apply]
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    ext i
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, holoJac_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hC (v j) (stdReVec j), Pi.smul_apply, smul_eq_mul, hmf_eq (stdReVec j), mul_comm]
  ext a b
  have h1 := dotProduct_star_hermMat_mulVec hpull_inv w (stdReVec a) (stdReVec b)
  have h1L : star (stdReVec a) ⬝ᵥ (hermMat β w *ᵥ stdReVec b) = hermMat β w a b := by
    rw [dotProduct_star_stdReVec]; simp [Matrix.mulVec, dotProduct, stdReVec_apply]
  rw [h1L] at h1
  change hermMat β w a b = _
  rw [h1]
  have hev1 : β.eval₂ w (stdReVec a) (Complex.I • stdReVec b) =
      α.eval₂ (Φ w) (DΦ (stdReVec a)) (DΦ (Complex.I • stdReVec b)) :=
    SmoothForm.eval₂_mpullback Φ hΦR α w _ _
  have hev2 : β.eval₂ w (stdReVec a) (stdReVec b) =
      α.eval₂ (Φ w) (DΦ (stdReVec a)) (DΦ (stdReVec b)) :=
    SmoothForm.eval₂_mpullback Φ hΦR α w _ _
  rw [hev1, hev2, hI_comm (stdReVec b), hmf_mulVec (stdReVec a), hmf_mulVec (stdReVec b),
    ← dotProduct_star_hermMat_mulVec hα (Φ w) (holoJac Φ w *ᵥ stdReVec a)
      (holoJac Φ w *ᵥ stdReVec b)]
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, stdReVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Smoothness of a single entry `(a, b)` of `extZero (hermMat α)` at every point of `U`. -/
theorem contDiffAt_extZero_hermMat_entry {U : Opens (Fin n → ℂ)}
    (α : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (z : U) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun w ↦ extZero (hermMat α) w a b) z.1 := by
  have hab : ContDiffAt ℝ ∞ (extZero (fun y : U ↦ hermMat α y a b)) z.1 :=
    contDiffAt_extZero_of_contMDiffAt (contMDiff_hermMat_entry α a b z)
  refine hab.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds z.2] with w hw
  simp [extZero_of_mem _ hw]

/-- **Kähler symmetry of `∂ H`**: `∂_c H_{a b} = ∂_b H_{a c}` for every Kähler form `σ`. -/
theorem wirtDel_hermMat_comm {U : Opens (Fin n → ℂ)} {σ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (z : U) (a b c : Fin n) :
    wirtDel (fun w ↦ extZero (hermMat σ) w a b) z.1 c =
      wirtDel (fun w ↦ extZero (hermMat σ) w a c) z.1 b := by
  have hunit : IsUnit (hermMat σ z).det := isUnit_iff_ne_zero.mpr (hermMat_posDef hσ z).det_pos.ne'
  have hmul (p q : Fin n) :
      (hermMat σ z *ᵥ kahlerChristoffel hσ p q z) a =
        wirtDel (fun w ↦ extZero (hermMat σ) w a q) z.1 p := by
    rw [kahlerChristoffel_eq_inv_hermMat_mul_wirtDel hσ p q z,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [← hmul c b, ← hmul b c, kahlerChristoffel_comm hσ c b z]

/-- **Kähler symmetry of `∂̄ H`**: `∂_{c̄} H_{a b} = ∂_{ā} H_{c b}`. -/
theorem wirtDelBar_hermMat_comm {U : Opens (Fin n → ℂ)} {σ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (z : U) (a b c : Fin n) :
    wirtDelBar (fun w ↦ extZero (hermMat σ) w a b) z.1 c =
      wirtDelBar (fun w ↦ extZero (hermMat σ) w c b) z.1 a := by
  have hsym (p q : Fin n) :
      (fun w ↦ extZero (hermMat σ) w p q) =ᶠ[nhds z.1]
        fun w ↦ star (extZero (hermMat σ) w q p) := by
    filter_upwards [U.isOpen.mem_nhds z.2] with w hw
    rw [extZero_of_mem _ hw]
    exact (Matrix.IsHermitian.apply (hermMat_isHermitian hσ.invariant ⟨w, hw⟩) p q).symm
  have hd (p q : Fin n) : DifferentiableAt ℝ (fun w ↦ extZero (hermMat σ) w p q) z.1 :=
    (contDiffAt_extZero_hermMat_entry σ z p q).differentiableAt (by simp)
  rw [wirtDelBar_congr_of_eventuallyEq (hsym a b) c, wirtDelBar_conj (hd b a) c,
    wirtDel_hermMat_comm hσ z b a c, ← wirtDelBar_conj (hd b c) a,
    ← wirtDelBar_congr_of_eventuallyEq (hsym c b) a]

/-- **Kähler 4-index symmetry of `∂̄ ∂ H`**: `∂_{d̄} ∂_c H_{a b} = ∂_{ā} ∂_b H_{d c}`. -/
theorem wirtDelBar_wirtDel_hermMat_comm {U : Opens (Fin n → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U} (hσ : σ.IsKahlerForm (Fin n → ℂ))
    (z : U) (a b c d : Fin n) :
    wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ) u a b) w c) z.1 d =
      wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ) u d c) w b) z.1 a := by
  have h1 : (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ) u a b) w c) =ᶠ[nhds z.1]
      fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ) u a c) w b := by
    filter_upwards [U.isOpen.mem_nhds z.2] with w hw
    exact wirtDel_hermMat_comm hσ ⟨w, hw⟩ a b c
  have h2 : (fun w ↦ wirtDelBar (fun u ↦ extZero (hermMat σ) u a c) w d) =ᶠ[nhds z.1]
      fun w ↦ wirtDelBar (fun u ↦ extZero (hermMat σ) u d c) w a := by
    filter_upwards [U.isOpen.mem_nhds z.2] with w hw
    exact wirtDelBar_hermMat_comm hσ ⟨w, hw⟩ a c d
  have hcd (p q : Fin n) : ContDiffAt ℝ 2 (fun u ↦ extZero (hermMat σ) u p q) z.1 :=
    (contDiffAt_extZero_hermMat_entry σ z p q).of_le (by simp)
  rw [wirtDelBar_congr_of_eventuallyEq h1 d,
    wirtDelBar_wirtDel_comm (hcd a c) d b,
    wirtDel_congr_of_eventuallyEq h2 b,
    ← wirtDelBar_wirtDel_comm (hcd d c) a b]

end HolomorphicPullbackAndSymmetry

/-! ### Part 3: Finite holomorphic ball cover and uniform background bounds -/

/-- A finite cover of a complex `n`-manifold by injective holomorphic charts defined on
open neighborhoods of `closedBall 0 2 ⊆ Fin n → ℂ` whose unit balls cover `M`. -/
structure HolomorphicCover (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] (n : ℕ) where
  /-- Number of charts in the cover. -/
  count : ℕ
  /-- Base point of each chart. -/
  basePt : Fin count → M
  /-- Rescaling radius of each chart. -/
  radius : Fin count → ℝ
  /-- Every rescaling radius is positive. -/
  radius_pos : ∀ i, 0 < radius i
  /-- Fixed complex linear equivalence `Fin n → ℂ ≃L[ℂ] E`. -/
  linEquiv : (Fin n → ℂ) ≃L[ℂ] E
  /-- Open coordinate domain in `Fin n → ℂ`. -/
  dom : Fin count → Opens (Fin n → ℂ)
  /-- Each domain maps into the chart target at `basePt i`. -/
  maps_to_target : ∀ i (z : dom i),
    linEquiv (radius i • z.1) + chartAt E (basePt i) (basePt i) ∈ (chartAt E (basePt i)).target
  /-- The closed ball of radius `2` sits inside every domain. -/
  closedBall_subset : ∀ i, Metric.closedBall (0 : Fin n → ℂ) 2 ⊆ (dom i : Set (Fin n → ℂ))
  /-- Open unit balls cover `M`. -/
  cover : ∀ x : M, ∃ (i : Fin count) (z : dom i),
    ‖(z : Fin n → ℂ)‖ < 1 ∧
      (chartAt E (basePt i)).symm (linEquiv (radius i • z.1) + chartAt E (basePt i) (basePt i)) = x

section HolomorphicCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The `i`-th holomorphic coordinate parametrization `dom i → M` of a `HolomorphicCover`. -/
def HolomorphicCover.chart {n : ℕ} (cov : HolomorphicCover E M n) (i : Fin cov.count) :
    cov.dom i → M :=
  fun z ↦ (chartAt E (cov.basePt i)).symm
    (cov.linEquiv (cov.radius i • z.1) + chartAt E (cov.basePt i) (cov.basePt i))

@[simp] theorem HolomorphicCover.chart_apply {n : ℕ} (cov : HolomorphicCover E M n)
    (i : Fin cov.count) (z : cov.dom i) :
    cov.chart i z = (chartAt E (cov.basePt i)).symm
      (cov.linEquiv (cov.radius i • z.1) + chartAt E (cov.basePt i) (cov.basePt i)) :=
  rfl

@[simp] theorem HolomorphicCover.zero_mem_dom {n : ℕ} (cov : HolomorphicCover E M n)
    (i : Fin cov.count) : (0 : Fin n → ℂ) ∈ cov.dom i :=
  cov.closedBall_subset i (by simp)

theorem HolomorphicCover.mem_dom_of_norm_le_two {n : ℕ} (cov : HolomorphicCover E M n)
    (i : Fin cov.count) {z : Fin n → ℂ} (hz : ‖z‖ ≤ 2) : z ∈ cov.dom i :=
  cov.closedBall_subset i (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)

/-- Each chart of a `HolomorphicCover` is injective. -/
theorem HolomorphicCover.chart_injective {n : ℕ} (cov : HolomorphicCover E M n)
    (i : Fin cov.count) : Function.Injective (cov.chart i) := by
  intro z₁ z₂ h
  have h1 := congrArg (chartAt E (cov.basePt i)) h
  simp only [HolomorphicCover.chart] at h1
  rw [(chartAt E (cov.basePt i)).right_inv (cov.maps_to_target i z₁),
    (chartAt E (cov.basePt i)).right_inv (cov.maps_to_target i z₂)] at h1
  have h2 := cov.linEquiv.injective (add_right_cancel h1)
  exact Subtype.ext (smul_right_injective (Fin n → ℂ) (cov.radius_pos i).ne' h2)

/-- Each chart of a `HolomorphicCover` is a smooth holomorphic local diffeomorphism. -/
theorem HolomorphicCover.chart_isLocalDiffeomorph {n : ℕ} (cov : HolomorphicCover E M n)
    (i : Fin cov.count) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ (cov.chart i) := by
  classical
  let e₀ := chartAt E (cov.basePt i)
  let r : ℂ := (cov.radius i : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (cov.radius_pos i).ne'
  let T : (Fin n → ℂ) ≃ₜ E :=
    { toFun := fun w ↦ cov.linEquiv (r • w) + e₀ (cov.basePt i)
      invFun := fun y ↦ r⁻¹ • cov.linEquiv.symm (y - e₀ (cov.basePt i))
      left_inv := fun w ↦ by
        simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply,
          smul_smul, inv_mul_cancel₀ hr, one_smul]
      right_inv := fun y ↦ by
        simp only [smul_smul, mul_inv_cancel₀ hr, one_smul,
          ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hT_eq (w : Fin n → ℂ) : T w = cov.linEquiv (cov.radius i • w) + e₀ (cov.basePt i) := by
    simp [T, r]
  have hT_smooth : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ T := by
    have hc : ContDiff ℂ ∞ (fun w : Fin n → ℂ ↦ cov.linEquiv (r • w) + e₀ (cov.basePt i)) :=
      ((cov.linEquiv.contDiff (n := ∞)).comp
        (contDiff_const (c := r) |>.smul (contDiff_id (𝕜 := ℂ)))).add contDiff_const
    exact hc.contMDiff
  have hTinv_smooth : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ T.symm := by
    have hc : ContDiff ℂ ∞ (fun y : E ↦ r⁻¹ • cov.linEquiv.symm (y - e₀ (cov.basePt i))) :=
      (contDiff_const (c := r⁻¹)).smul
        ((cov.linEquiv.symm.contDiff (n := ∞)).comp ((contDiff_id (𝕜 := ℂ)).sub contDiff_const))
    exact hc.contMDiff
  have hchart_eq (w : cov.dom i) : cov.chart i w = e₀.symm (T w.1) := by
    simp only [HolomorphicCover.chart, e₀, hT_eq]
  have hchart_smooth : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ (cov.chart i) := fun z ↦ by
    have hz : T z.1 ∈ e₀.target := by rw [hT_eq]; exact cov.maps_to_target i z
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e₀.symm (T z.1) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := cov.basePt i) (T z.1) hz).contMDiffAt
        (e₀.open_target.mem_nhds hz)
    have h2 : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ (fun w : cov.dom i ↦ T w.1) z :=
      (hT_smooth z.1).comp z (contMDiff_subtype_val (U := cov.dom i) z)
    exact (h1.comp z h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ hchart_eq w)
  let S : Set M := e₀.source ∩ e₀ ⁻¹' (T '' (cov.dom i : Set (Fin n → ℂ)))
  have hS_open : IsOpen S :=
    e₀.continuousOn.isOpen_inter_preimage e₀.open_source (T.isOpenMap _ (cov.dom i).isOpen)
  let z0 : cov.dom i := ⟨0, cov.zero_mem_dom i⟩
  let invF : M → cov.dom i := fun y ↦
    if hy : y ∈ S then ⟨T.symm (e₀ y), by
      obtain ⟨_, w, hw, hTw⟩ := hy
      change T.symm (e₀ y) ∈ (cov.dom i : Set (Fin n → ℂ))
      rw [← hTw, T.symm_apply_apply]; exact hw⟩
    else z0
  let Φ : PartialDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) (cov.dom i) M ∞ :=
    { toFun := cov.chart i
      invFun := invF
      source := Set.univ
      target := S
      map_source' := fun z _ ↦ by
        have hz : T z.1 ∈ e₀.target := by rw [hT_eq]; exact cov.maps_to_target i z
        rw [hchart_eq z]
        refine ⟨e₀.map_target hz, ?_⟩
        change e₀ (e₀.symm (T z.1)) ∈ T '' (cov.dom i : Set (Fin n → ℂ))
        rw [e₀.right_inv hz]
        exact ⟨z.1, z.2, rfl⟩
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun z _ ↦ by
        have hz : T z.1 ∈ e₀.target := by rw [hT_eq]; exact cov.maps_to_target i z
        have hmem : cov.chart i z ∈ S := by
          rw [hchart_eq z]
          refine ⟨e₀.map_target hz, ?_⟩
          change e₀ (e₀.symm (T z.1)) ∈ T '' (cov.dom i : Set (Fin n → ℂ))
          rw [e₀.right_inv hz]
          exact ⟨z.1, z.2, rfl⟩
        simp only [invF, hmem, ↓reduceDIte]
        apply Subtype.ext
        dsimp only
        rw [hchart_eq z, e₀.right_inv hz, T.symm_apply_apply]
      right_inv' := fun y hy ↦ by
        simp only [invF, hy, ↓reduceDIte]
        rw [hchart_eq, T.apply_symm_apply]
        exact e₀.left_inv hy.1
      open_source := isOpen_univ
      open_target := hS_open
      contMDiffOn_toFun := hchart_smooth.contMDiffOn
      contMDiffOn_invFun := fun y hy ↦ by
        have hchart : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e₀ y :=
          (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := cov.basePt i) y hy.1).contMDiffAt
            (e₀.open_source.mem_nhds hy.1)
        have hval : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (fun w ↦ T.symm (e₀ w)) y :=
          (hTinv_smooth (e₀ y)).comp y hchart
        refine ((TauCeti.ContMDiffAt.subtypeVal_comp_iff (cov.dom i) _ y).mp ?_).contMDiffWithinAt
        refine hval.congr_of_eventuallyEq ?_
        filter_upwards [hS_open.mem_nhds hy] with w hw
        simp only [Function.comp_apply, invF, hw, ↓reduceDIte] }
  exact fun z ↦ Φ.isLocalDiffeomorphAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ (mem_univ z)

/-- Pullback of a smooth 2-form to the `i`-th chart of a `HolomorphicCover`. -/
def HolomorphicCover.pullbackForm {n : ℕ} (cov : HolomorphicCover E M n)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (i : Fin cov.count) :
    SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (cov.dom i) :=
  SmoothForm.mpullback (cov.chart i)
    (by simpa using (cov.chart_isLocalDiffeomorph i).contMDiff.restrictScalars ℝ) α

/-- Pulling back a Kähler form to any chart of a `HolomorphicCover` yields a Kähler form. -/
theorem HolomorphicCover.pullbackForm_isKahler [FiniteDimensional ℂ E]
    {n : ℕ} (cov : HolomorphicCover E M n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (i : Fin cov.count) :
    (cov.pullbackForm σ i).IsKahlerForm (Fin n → ℂ) :=
  hσ.mpullback_of_isLocalDiffeomorph (cov.chart_isLocalDiffeomorph i)

/-- Every compact complex manifold of complex dimension `n` admits a finite `HolomorphicCover`. -/
theorem exists_holomorphicCover [FiniteDimensional ℂ E] [CompactSpace M] {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    Nonempty (HolomorphicCover E M n) := by
  classical
  let b : Module.Basis (Fin n) ℂ E := (Module.finBasis ℂ E).reindex (finCongr hn)
  let L : (Fin n → ℂ) ≃L[ℂ] E := b.equivFun.symm.toContinuousLinearEquiv
  -- At each `p : M`, pick `r p > 0` so `closedBall 0 (2 * r p)` maps into `(chartAt E p).target`.
  have hrad (p : M) : ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ Metric.closedBall (0 : Fin n → ℂ) 2,
        L (r • z) + chartAt E p p ∈ (chartAt E p).target := by
    let g : (Fin n → ℂ) → E := fun w ↦ L w + chartAt E p p
    have hg_cont : Continuous g := L.continuous.add continuous_const
    have h0 : g 0 ∈ (chartAt E p).target := by
      simp [g, (chartAt E p).map_source (mem_chart_source E p)]
    have hopen : IsOpen (g ⁻¹' (chartAt E p).target) := (chartAt E p).open_target.preimage hg_cont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    refine ⟨ε / 3, by positivity, fun z hz ↦ ?_⟩
    have hnorm : ‖(ε / 3) • z‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hz2 : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      nlinarith
    exact hball (by simpa [Metric.mem_ball, dist_zero_right] using hnorm)
  choose rad hrad_pos hrad_mem using hrad
  let domOf (p : M) : Opens (Fin n → ℂ) :=
    ⟨(fun z : Fin n → ℂ ↦ L (rad p • z) + chartAt E p p) ⁻¹' (chartAt E p).target,
      (chartAt E p).open_target.preimage (by fun_prop)⟩
  let openBallImg (p : M) : Set M :=
    (chartAt E p).source ∩ (chartAt E p) ⁻¹'
      ((fun z : Fin n → ℂ ↦ L (rad p • z) + chartAt E p p) '' Metric.ball (0 : Fin n → ℂ) 1)
  have hImg_open (p : M) : IsOpen (openBallImg p) := by
    let r : ℂ := (rad p : ℂ)
    have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (hrad_pos p).ne'
    let T : (Fin n → ℂ) ≃ₜ E :=
      { toFun := fun w ↦ L (r • w) + chartAt E p p
        invFun := fun y ↦ r⁻¹ • L.symm (y - chartAt E p p)
        left_inv := fun w ↦ by
          simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply,
            smul_smul, inv_mul_cancel₀ hr, one_smul]
        right_inv := fun y ↦ by
          simp only [smul_smul, mul_inv_cancel₀ hr, one_smul,
            ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hTeq : (fun z : Fin n → ℂ ↦ L (rad p • z) + chartAt E p p) = T := by
      funext z; simp [T, r]
    have hset : openBallImg p =
        (chartAt E p).source ∩ (chartAt E p) ⁻¹' (T '' Metric.ball 0 1) := by
      dsimp only [openBallImg]; rw [hTeq]
    rw [hset]
    exact (chartAt E p).continuousOn.isOpen_inter_preimage (chartAt E p).open_source
      (T.isOpenMap _ Metric.isOpen_ball)
  have hp_mem (p : M) : p ∈ openBallImg p := by
    refine ⟨mem_chart_source E p, 0, by simp, ?_⟩
    simp
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover openBallImg hImg_open
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hp_mem x⟩)
  let eFin : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨{
    count := s.card
    basePt := fun i ↦ (eFin i).1
    radius := fun i ↦ rad (eFin i).1
    radius_pos := fun i ↦ hrad_pos (eFin i).1
    linEquiv := L
    dom := fun i ↦ domOf (eFin i).1
    maps_to_target := fun i z ↦ z.2
    closedBall_subset := fun i z hz ↦ hrad_mem (eFin i).1 z hz
    cover := fun x ↦ by
      have hx := hs (mem_univ x)
      simp only [mem_iUnion] at hx
      obtain ⟨p, hp_s, hx_src, z, hz_ball, hz_eq⟩ := hx
      let i : Fin s.card := eFin.symm ⟨p, hp_s⟩
      have hi : (eFin i).1 = p := by simp [i]
      have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
      have hz_dom : z ∈ domOf p := hrad_mem p z (by
        simpa [Metric.mem_closedBall, dist_zero_right] using (hz_norm.le.trans (by norm_num)))
      refine ⟨i, ⟨z, by simpa [hi] using hz_dom⟩, hz_norm, ?_⟩
      simp only [hi, hz_eq, (chartAt E p).left_inv hx_src]
  }⟩

/-- Uniform Hermitian ellipticity and `C³` derivative bounds for a Kähler metric `σ` over
`closedBall 0 (3/2)` in every chart of a `HolomorphicCover`. -/
theorem HolomorphicCover.exists_metric_bounds [FiniteDimensional ℂ E]
    {n : ℕ} (cov : HolomorphicCover E M n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    ∃ c₀ C₀ C_H : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 1 ≤ C_H ∧
      ∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
        (∀ v : Fin n → ℂ,
          c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ∧
          (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ≤ C₀ * (star v ⬝ᵥ v).re) ∧
        (∀ k ≤ 3, ∀ a b : Fin n,
          ‖iteratedFDeriv ℝ k (fun w ↦ extZero (hermMat (cov.pullbackForm σ i)) w a b) z.1‖ ≤
            C_H) := by
  classical
  -- First obtain `c₀, C₀` on the compact set `closedBall 0 (3/2) × sphere 0 1` in each chart.
  have hK_ball : IsCompact (Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2)) :=
    isCompact_closedBall _ _
  have hK_sub (i : Fin cov.count) :
      Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2) ⊆ (cov.dom i : Set (Fin n → ℂ)) :=
    fun w hw ↦ cov.mem_dom_of_norm_le_two i (by
      have h32 : ‖w‖ ≤ (3 : ℝ) / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      linarith)
  -- For each chart `i`, get uniform bounds `(c_i, C_i, M_i)`.
  have hchart (i : Fin cov.count) :
      ∃ ci Ci Mi : ℝ, 0 < ci ∧ 0 < Ci ∧ 1 ≤ Mi ∧
        ∀ (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
          (∀ v : Fin n → ℂ,
            ci * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ∧
            (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ≤ Ci * (star v ⬝ᵥ v).re) ∧
          (∀ k ≤ 3, ∀ a b : Fin n,
            ‖iteratedFDeriv ℝ k (fun w ↦ extZero (hermMat (cov.pullbackForm σ i)) w a b) z.1‖ ≤
              Mi) := by
    let σi := cov.pullbackForm σ i
    have hσi : σi.IsKahlerForm (Fin n → ℂ) := cov.pullbackForm_isKahler hσ i
    -- Derivative bound `Mi` from continuity of `iteratedFDeriv ℝ k` on `closedBall 0 (3/2)`.
    have hder (k : ℕ) (a b : Fin n) :
        ∃ B : ℝ, ∀ w ∈ Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2),
          ‖iteratedFDeriv ℝ k (fun u ↦ extZero (hermMat σi) u a b) w‖ ≤ B := by
      have hcont : ContinuousOn
          (fun w ↦ ‖iteratedFDeriv ℝ k (fun u ↦ extZero (hermMat σi) u a b) w‖)
          (Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2)) := fun w hw ↦ by
        have hcd : ContDiffAt ℝ (k : ℕ) (fun u ↦ extZero (hermMat σi) u a b) w :=
          (contDiffAt_extZero_hermMat_entry σi ⟨w, hK_sub i hw⟩ a b).of_le (by simp)
        exact (hcd.continuousAt_iteratedFDeriv le_rfl).norm.continuousWithinAt
      obtain ⟨B, hB⟩ := hK_ball.exists_bound_of_continuousOn hcont
      exact ⟨B, fun w hw ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hB w hw⟩
    choose Bder hBder using hder
    let Mi : ℝ := max 1 (∑ k ∈ Finset.range 4, ∑ a : Fin n, ∑ b : Fin n, max 0 (Bder k a b))
    have hMi_ge : ∀ k ≤ 3, ∀ a b : Fin n, ∀ w ∈ Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2),
        ‖iteratedFDeriv ℝ k (fun u ↦ extZero (hermMat σi) u a b) w‖ ≤ Mi := fun k hk a b w hw ↦ by
      have hmem : k ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
      have h1 : Bder k a b ≤ max 0 (Bder k a b) := le_max_right _ _
      have h2 : max 0 (Bder k a b) ≤ ∑ b' : Fin n, max 0 (Bder k a b') :=
        Finset.single_le_sum (f := fun b' ↦ max 0 (Bder k a b'))
          (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ b)
      have h3 : ∑ b' : Fin n, max 0 (Bder k a b') ≤
          ∑ a' : Fin n, ∑ b' : Fin n, max 0 (Bder k a' b') :=
        Finset.single_le_sum (f := fun a' ↦ ∑ b' : Fin n, max 0 (Bder k a' b'))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (Finset.mem_univ a)
      have h4 : ∑ a' : Fin n, ∑ b' : Fin n, max 0 (Bder k a' b') ≤
          ∑ k' ∈ Finset.range 4, ∑ a' : Fin n, ∑ b' : Fin n, max 0 (Bder k' a' b') :=
        Finset.single_le_sum (f := fun k' ↦ ∑ a' : Fin n, ∑ b' : Fin n, max 0 (Bder k' a' b'))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) hmem
      exact (hBder k a b w hw).trans (h1.trans (h2.trans (h3.trans (h4.trans (le_max_right _ _)))))
    -- Ellipticity bounds `ci, Ci` on `closedBall 0 (3/2) × {v | (star v ⬝ᵥ v).re = 1}`.
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨1, 1, Mi, zero_lt_one, zero_lt_one, le_max_left _ _, fun z hz ↦ ⟨fun v ↦ ?_,
        fun k hk a b ↦ Fin.elim0 a⟩⟩
      simp
    · have hne_n : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      let S1 : Set (Fin n → ℂ) := {v | (star v ⬝ᵥ v).re = 1}
      have hS1_closed : IsClosed S1 := isClosed_eq (by
        have hdot : (fun v : Fin n → ℂ ↦ (star v ⬝ᵥ v).re) =
            fun v ↦ (∑ j : Fin n, star (v j) * v j).re := funext fun _ ↦ rfl
        rw [hdot]; fun_prop) continuous_const
      have hS1_sub : S1 ⊆ Metric.closedBall (0 : Fin n → ℂ) 1 := fun v hv ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        have hsq : ‖v j‖ ^ 2 ≤ (star v ⬝ᵥ v).re := by
          have hre : (star v ⬝ᵥ v).re = ∑ k : Fin n, ‖v k‖ ^ 2 := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [hre]
          exact Finset.single_le_sum (f := fun k ↦ ‖v k‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        have hv1 : ‖v j‖ ^ 2 ≤ 1 := hsq.trans (le_of_eq hv)
        nlinarith [norm_nonneg (v j)]
      have hS1_compact : IsCompact S1 :=
        (isCompact_closedBall 0 1).of_isClosed_subset hS1_closed hS1_sub
      have hS1_ne : S1.Nonempty := by
        obtain ⟨j0⟩ := hne_n
        refine ⟨stdReVec j0, ?_⟩
        simp [S1, dotProduct_star_stdReVec]
      let K := Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2) ×ˢ S1
      have hK_compact : IsCompact K := hK_ball.prod hS1_compact
      have hK_ne : K.Nonempty :=
        ⟨(0, hS1_ne.some), by norm_num [Metric.mem_closedBall], hS1_ne.some_mem⟩
      let Q : (Fin n → ℂ) × (Fin n → ℂ) → ℝ :=
        fun p ↦ (star p.2 ⬝ᵥ (extZero (hermMat σi) p.1 *ᵥ p.2)).re
      have hQ_cont : ContinuousOn Q K := by
        have hH_cont (a b : Fin n) :
            ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ extZero (hermMat σi) p.1 a b) K :=
          fun p hp ↦ by
            have hc : ContinuousAt (fun w : Fin n → ℂ ↦ extZero (hermMat σi) w a b) p.1 :=
              (contDiffAt_extZero_hermMat_entry σi ⟨p.1, hK_sub i hp.1⟩ a b).continuousAt
            exact (hc.comp continuousAt_fst).continuousWithinAt
        refine Complex.continuous_re.comp_continuousOn ?_
        have hQ_eq : (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
            star p.2 ⬝ᵥ (extZero (hermMat σi) p.1 *ᵥ p.2)) =
            fun p ↦ ∑ a : Fin n, star (p.2 a) *
              ∑ b : Fin n, extZero (hermMat σi) p.1 a b * p.2 b := by
          funext p; simp [dotProduct, Matrix.mulVec]
        rw [hQ_eq]
        fun_prop (disch := exact hH_cont _ _)
      obtain ⟨pmin, hpmin_K, hpmin⟩ := hK_compact.exists_isMinOn hK_ne hQ_cont
      obtain ⟨pmax, hpmax_K, hpmax⟩ := hK_compact.exists_isMaxOn hK_ne hQ_cont
      have hQ_pos (p : (Fin n → ℂ) × (Fin n → ℂ)) (hp : p ∈ K) : 0 < Q p := by
        have hv_ne : p.2 ≠ 0 := by
          intro h0; have hv1 : (star p.2 ⬝ᵥ p.2).re = 1 := hp.2; simp [h0] at hv1
        have hpd := (hermMat_posDef hσi ⟨p.1, hK_sub i hp.1⟩).dotProduct_mulVec_pos hv_ne
        have hQeq : Q p = (star p.2 ⬝ᵥ (hermMat σi ⟨p.1, hK_sub i hp.1⟩ *ᵥ p.2)).re := by
          simp [Q, extZero_of_mem _ (hK_sub i hp.1)]
        rw [hQeq]
        exact (RCLike.pos_iff.mp hpd).1
      refine ⟨Q pmin, Q pmax, Mi, hQ_pos pmin hpmin_K, hQ_pos pmax hpmax_K, le_max_left _ _,
        fun z hz ↦ ⟨fun v ↦ ?_, fun k hk a b ↦ hMi_ge k hk a b z.1 (by
          simpa [Metric.mem_closedBall, dist_zero_right] using hz)⟩⟩
      have hv_re : (star v ⬝ᵥ v).re = ∑ k : Fin n, ‖v k‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      by_cases hv0 : v = 0
      · subst hv0; simp
      · have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
          rw [hv_re]
          obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv0
          exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
            (Finset.single_le_sum (f := fun k ↦ ‖v k‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
        let r : ℝ := Real.sqrt (star v ⬝ᵥ v).re
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
        let u : Fin n → ℂ := (r⁻¹ : ℝ) • v
        have hu_mem : u ∈ S1 := by
          change (star u ⬝ᵥ u).re = 1
          simp only [u, star_smul, star_trivial, dotProduct_smul, smul_dotProduct,
            Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
          rw [← mul_inv, Real.mul_self_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
        have hzp : (z.1, u) ∈ K :=
          ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz, hu_mem⟩
        have hmin_le : Q pmin ≤ Q (z.1, u) := hpmin hzp
        have hle_max : Q (z.1, u) ≤ Q pmax := hpmax hzp
        have hscale : (star v ⬝ᵥ (hermMat σi z *ᵥ v)).re = (star v ⬝ᵥ v).re * Q (z.1, u) := by
          have hv_eq : v = r • u := by
            simp only [u, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
          conv_lhs => rw [hv_eq]
          simp only [Q, extZero_of_mem _ z.2, star_smul, star_trivial, Matrix.mulVec_smul,
            dotProduct_smul, smul_dotProduct, Complex.real_smul, ← mul_assoc,
            ← Complex.ofReal_mul, Complex.re_ofReal_mul]
          rw [Real.mul_self_sqrt hnorm_pos.le]
        rw [hscale]
        exact ⟨mul_le_mul_of_nonneg_left hmin_le hnorm_pos.le |> fun h ↦ by linarith,
          mul_le_mul_of_nonneg_left hle_max hnorm_pos.le |> fun h ↦ by linarith⟩
  choose ci Ci Mi hci_pos hCi_pos hMi_ge1 hbound using hchart
  by_cases hc0 : cov.count = 0
  · refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, le_rfl, fun i ↦ Fin.elim0 (hc0 ▸ i)⟩
  · have hne : (Finset.univ : Finset (Fin cov.count)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hc0⟩, Finset.mem_univ _⟩
    let c₀ := Finset.univ.inf' hne ci
    let C₀ := Finset.univ.sup' hne Ci
    let C_H := Finset.univ.sup' hne Mi
    refine ⟨c₀, C₀, C_H,
      (Finset.lt_inf'_iff hne).mpr (fun i _ ↦ hci_pos i),
      (hCi_pos ⟨0, Nat.pos_of_ne_zero hc0⟩).trans_le (Finset.le_sup' Ci (Finset.mem_univ _)),
      (hMi_ge1 ⟨0, Nat.pos_of_ne_zero hc0⟩).trans (Finset.le_sup' Mi (Finset.mem_univ _)),
      fun i z hz ↦ ?_⟩
    obtain ⟨hell, hder⟩ := hbound i z hz
    refine ⟨fun v ↦ ?_, fun k hk a b ↦
      (hder k hk a b).trans (Finset.le_sup' Mi (Finset.mem_univ i))⟩
    have hv_nn : 0 ≤ (star v ⬝ᵥ v).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
    exact ⟨(mul_le_mul_of_nonneg_right (Finset.inf'_le ci (Finset.mem_univ i)) hv_nn).trans
        (hell v).1,
      (hell v).2.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' Ci (Finset.mem_univ i)) hv_nn)⟩

/-- Uniform `C³` derivative bound for any smooth function `f : M → ℝ` over `closedBall 0 (3/2)`
in every chart of a `HolomorphicCover`. -/
theorem HolomorphicCover.exists_fun_c3_bound {n : ℕ} (cov : HolomorphicCover E M n)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (extZero (F := ℝ) (fun y : cov.dom i ↦ f (cov.chart i y))) z.1‖ ≤
        C_f := by
  classical
  have hK_ball : IsCompact (Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2)) :=
    isCompact_closedBall _ _
  have hK_sub (i : Fin cov.count) :
      Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2) ⊆ (cov.dom i : Set (Fin n → ℂ)) :=
    fun w hw ↦ cov.mem_dom_of_norm_le_two i (by
      have h32 : ‖w‖ ≤ (3 : ℝ) / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      linarith)
  have hbound (i : Fin cov.count) (k : ℕ) :
      ∃ B : ℝ, ∀ w ∈ Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2),
        ‖iteratedFDeriv ℝ k (extZero (F := ℝ) (fun y : cov.dom i ↦ f (cov.chart i y))) w‖ ≤ B := by
    have hmd : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ (fun y : cov.dom i ↦ f (cov.chart i y)) :=
      f.contMDiff.comp (by simpa using (cov.chart_isLocalDiffeomorph i).contMDiff.restrictScalars ℝ)
    have hcont : ContinuousOn
        (fun w ↦ ‖iteratedFDeriv ℝ k (extZero (F := ℝ) (fun y : cov.dom i ↦ f (cov.chart i y))) w‖)
        (Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2)) := fun w hw ↦ by
      have hcd : ContDiffAt ℝ (k : ℕ)
          (extZero (F := ℝ) (fun y : cov.dom i ↦ f (cov.chart i y))) w :=
        (contDiffAt_extZero_of_contMDiffAt (k := ∞) (hmd ⟨w, hK_sub i hw⟩)).of_le (by simp)
      exact (hcd.continuousAt_iteratedFDeriv le_rfl).norm.continuousWithinAt
    obtain ⟨B, hB⟩ := hK_ball.exists_bound_of_continuousOn hcont
    exact ⟨B, fun w hw ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hB w hw⟩
  choose B hB using hbound
  let C_f : ℝ := ∑ i : Fin cov.count, ∑ k ∈ Finset.range 4, max 0 (B i k)
  refine ⟨C_f, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _,
    fun i z hz k hk ↦ ?_⟩
  have h1 := hB i k z.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  have h2 : B i k ≤ max 0 (B i k) := le_max_right _ _
  have h3 : max 0 (B i k) ≤ ∑ k' ∈ Finset.range 4, max 0 (B i k') :=
    Finset.single_le_sum (f := fun k' ↦ max 0 (B i k'))
      (fun _ _ ↦ le_max_left _ _) (Finset.mem_range.mpr (by omega))
  have h4 : ∑ k' ∈ Finset.range 4, max 0 (B i k') ≤ C_f :=
    Finset.single_le_sum (f := fun i' ↦ ∑ k' ∈ Finset.range 4, max 0 (B i' k'))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (Finset.mem_univ i)
  exact h1.trans (h2.trans (h3.trans h4))

end HolomorphicCover


end TauCeti

end
