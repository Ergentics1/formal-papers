/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeCharts

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Local Yau Laplacian Estimate in Normal Coordinates on `Fin n → ℂ`

Local differential-calculus ingredients and Yau's local `C²` Laplacian differential inequality
on `Fin n → ℂ` for the complex Monge–Ampère equation in normal coordinates.

## Main results

- `dirLap_comm`: local 4th-derivative Clairaut commutation of 2D coordinate Laplacians `dirLap`.
- `leviMatrix_kahler_symmetry`: Kähler symmetry of the derivatives of `leviMatrix` for `C³`
  real functions.
- `yau_gradient_cancellation`: exact Yau gradient-term cancellation inequality for Hermitian
  derivative matrices satisfying Kähler symmetry.
- `local_yau_trace_bound`: local Yau trace bound at `0` assuming normal-coordinate conditions
  `G 0 = 1`, `DG 0 = 0`, `M 0 = diagonal μ`, `M = G + 2 L_u`, and a local maximum of
  `log Re tr(G⁻¹ M) - A u` at `0`.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix Metric Set TauCeti
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixOrder
  RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

/-! ### Section 1: Directional Derivatives, 2D Laplacians, and Local Commutation -/

section LocalCalculus

variable {n : ℕ}

/-- Real coordinate basis vector `e_i` on `Fin n → ℂ`. -/
def eReal (i : Fin n) : Fin n → ℂ := Pi.single i (1 : ℂ)

/-- Imaginary coordinate basis vector `I • e_i` on `Fin n → ℂ`. -/
def eImag (i : Fin n) : Fin n → ℂ := Pi.single i Complex.I

@[simp]
theorem smul_eReal_I (i : Fin n) : Complex.I • eReal i = eImag i := by
  ext j
  by_cases h : j = i
  · subst h; simp [eReal, eImag]
  · simp [eReal, eImag, h]

theorem eReal_def (i : Fin n) : eReal i = Pi.single i (1 : ℂ) := by rfl

theorem eImag_def (i : Fin n) : eImag i = Pi.single i Complex.I := by rfl

@[simp]
theorem mulVec_eReal (P : Matrix (Fin n) (Fin n) ℂ) (j r : Fin n) :
    (P *ᵥ eReal j) r = P r j := by
  simp [eReal, Matrix.mulVec, dotProduct, Pi.single_apply]

@[simp]
theorem mulVec_eImag (P : Matrix (Fin n) (Fin n) ℂ) (j r : Fin n) :
    (P *ᵥ eImag j) r = P r j * Complex.I := by
  simp [eImag, Matrix.mulVec, dotProduct, Pi.single_apply]

@[simp]
theorem dotProduct_star_eReal_self_re (i : Fin n) :
    (star (eReal i) ⬝ᵥ eReal i).re = 1 := by
  have h : star (eReal i) ⬝ᵥ eReal i = 1 := by
    simp [eReal, dotProduct, Pi.single_apply]
  rw [h, Complex.one_re]

@[simp]
theorem dotProduct_star_eReal_mulVec_eReal_re (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (star (eReal i) ⬝ᵥ (A *ᵥ eReal i)).re = (A i i).re := by
  have h : star (eReal i) ⬝ᵥ (A *ᵥ eReal i) = A i i := by
    simp [dotProduct, eReal, Pi.single_apply]
  rw [h]

@[simp]
theorem norm_eReal (i : Fin n) : ‖eReal i‖ = 1 := by
  simp [eReal, Pi.norm_single]

@[simp]
theorem norm_eImag (i : Fin n) : ‖eImag i‖ = 1 := by
  simp [eImag, Pi.norm_single]

/-- Directional Fréchet derivative of `f` at `w` in direction `v`. -/
def dirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Fin n → ℂ) (f : (Fin n → ℂ) → F) (w : Fin n → ℂ) : F :=
  fderiv ℝ f w v

theorem dirDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Fin n → ℂ) (f : (Fin n → ℂ) → F) (w : Fin n → ℂ) :
    dirDeriv v f w = fderiv ℝ f w v := by rfl

@[simp]
theorem dirDeriv_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Fin n → ℂ) (c : F) (w : Fin n → ℂ) :
    dirDeriv v (fun _ ↦ c) w = 0 := by
  simp [dirDeriv]

/-- Two-dimensional complex coordinate Laplacian `∂_{x_i}² f + ∂_{y_i}² f` at `w`. -/
def dirLap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (f : (Fin n → ℂ) → F) (w : Fin n → ℂ) : F :=
  fderiv ℝ (fderiv ℝ f) w (eReal i) (eReal i) + fderiv ℝ (fderiv ℝ f) w (eImag i) (eImag i)

theorem dirLap_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (f : (Fin n → ℂ) → F) (w : Fin n → ℂ) :
    dirLap i f w =
      fderiv ℝ (fderiv ℝ f) w (eReal i) (eReal i) +
        fderiv ℝ (fderiv ℝ f) w (eImag i) (eImag i) := by
  rfl

@[simp]
theorem dirLap_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (c : F) (w : Fin n → ℂ) :
    dirLap i (fun _ ↦ c) w = 0 := by
  simp [dirLap]

theorem contDiffAt_dirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ (m + 1) f w)
    (v : Fin n → ℂ) : ContDiffAt ℝ m (dirDeriv v f) w := by
  have h1 : ContDiffAt ℝ m (fderiv ℝ f) w :=
    hf.fderiv_right (by exact_mod_cast le_rfl)
  exact (ContinuousLinearMap.apply ℝ F v).contDiff.contDiffAt.comp w h1

theorem dirDeriv_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hfg : f =ᶠ[𝓝 w] g) (v : Fin n → ℂ) :
    dirDeriv v f =ᶠ[𝓝 w] dirDeriv v g :=
  hfg.fderiv.mono fun _ hz ↦ congrArg (fun L : (Fin n → ℂ) →L[ℝ] F ↦ L v) hz

theorem dirDeriv_congr_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hfg : f =ᶠ[𝓝 w] g) (v : Fin n → ℂ) :
    dirDeriv v f w = dirDeriv v g w :=
  (dirDeriv_eventuallyEq hfg v).self_of_nhds

theorem dirLap_congr_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hfg : f =ᶠ[𝓝 w] g) (i : Fin n) :
    dirLap i f w = dirLap i g w := by
  have h2 := (hfg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simp only [dirLap, h2]

theorem dirDeriv_dirDeriv_eq_fderiv_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f w) (u v : Fin n → ℂ) :
    dirDeriv u (dirDeriv v f) w = fderiv ℝ (fderiv ℝ f) w u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp := ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp w hd.hasFDerivAt).fderiv
  have hval := congrArg (fun L : (Fin n → ℂ) →L[ℝ] F ↦ L u) hcomp
  change fderiv ℝ (fun x ↦ fderiv ℝ f x v) w u = _
  simpa [Function.comp_def] using hval

theorem dirDeriv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f w) (u v : Fin n → ℂ) :
    dirDeriv u (dirDeriv v f) w = dirDeriv v (dirDeriv u f) w := by
  rw [dirDeriv_dirDeriv_eq_fderiv_fderiv hf, dirDeriv_dirDeriv_eq_fderiv_fderiv hf]
  exact hf.isSymmSndFDerivAt (by norm_num) u v

theorem dirDeriv_comm_eventually {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f w) (u v : Fin n → ℂ) :
    dirDeriv u (dirDeriv v f) =ᶠ[𝓝 w] dirDeriv v (dirDeriv u f) :=
  (hf.eventually (by norm_num)).mono fun _ hz ↦ dirDeriv_comm hz u v

theorem dirDeriv_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin n → ℂ) → F} {w : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) (v : Fin n → ℂ) :
    dirDeriv v (fun z ↦ f z + g z) w = dirDeriv v f w + dirDeriv v g w := by
  change fderiv ℝ (f + g) w v = _
  rw [fderiv_add hf hg]
  rfl

theorem dirDeriv_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin n → ℂ) → F} {w : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) (v : Fin n → ℂ) :
    dirDeriv v (fun z ↦ f z - g z) w = dirDeriv v f w - dirDeriv v g w := by
  change fderiv ℝ (f - g) w v = _
  rw [fderiv_sub hf hg]
  rfl

theorem dirDeriv_const_mul {f : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (c : ℝ) (hf : DifferentiableAt ℝ f w) (v : Fin n → ℂ) :
    dirDeriv v (fun z ↦ c * f z) w = c * dirDeriv v f w := by
  simp [dirDeriv, (hf.hasFDerivAt.const_mul c).fderiv]

theorem dirDeriv_re {f : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f w) (v : Fin n → ℂ) :
    dirDeriv v (fun z ↦ (f z).re) w = (dirDeriv v f w).re := by
  have hc := (Complex.reCLM.hasFDerivAt.comp w hf.hasFDerivAt).fderiv
  simpa [dirDeriv, Function.comp_def] using congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℝ ↦ L v) hc

theorem dirDeriv_im {f : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f w) (v : Fin n → ℂ) :
    dirDeriv v (fun z ↦ (f z).im) w = (dirDeriv v f w).im := by
  have hc := (Complex.imCLM.hasFDerivAt.comp w hf.hasFDerivAt).fderiv
  simpa [dirDeriv, Function.comp_def] using congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℝ ↦ L v) hc

theorem dirDeriv_conj {f : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f w) (v : Fin n → ℂ) :
    dirDeriv v (fun z ↦ starRingEnd ℂ (f z)) w = starRingEnd ℂ (dirDeriv v f w) := by
  have hc := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w hf.hasFDerivAt).fderiv
  simpa [dirDeriv, Function.comp_def] using congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L v) hc

theorem dirLap_eq_dirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f w) (i : Fin n) :
    dirLap i f w =
      dirDeriv (eReal i) (dirDeriv (eReal i) f) w +
        dirDeriv (eImag i) (dirDeriv (eImag i) f) w := by
  simp only [dirLap, dirDeriv_dirDeriv_eq_fderiv_fderiv hf]

theorem dirLap_eventuallyEq_dirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f w) (i : Fin n) :
    dirLap i f =ᶠ[𝓝 w] fun z ↦
      dirDeriv (eReal i) (dirDeriv (eReal i) f) z +
        dirDeriv (eImag i) (dirDeriv (eImag i) f) z :=
  (hf.eventually (by norm_num)).mono fun _ hz ↦ dirLap_eq_dirDeriv hz i

theorem contDiffAt_dirLap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ (m + 2) f w)
    (i : Fin n) : ContDiffAt ℝ m (dirLap i f) w := by
  have h2 : ContDiffAt ℝ 2 f w := hf.of_le (by exact_mod_cast Nat.le_add_left 2 m)
  have hev := dirLap_eventuallyEq_dirDeriv h2 i
  have hsum : ContDiffAt ℝ m (fun z ↦
      dirDeriv (eReal i) (dirDeriv (eReal i) f) z +
        dirDeriv (eImag i) (dirDeriv (eImag i) f) z) w :=
    (contDiffAt_dirDeriv (contDiffAt_dirDeriv hf _) _).add
      (contDiffAt_dirDeriv (contDiffAt_dirDeriv hf _) _)
  exact hsum.congr_of_eventuallyEq hev

theorem dirLap_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin n → ℂ) → F} {w : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) (i : Fin n) :
    dirLap i (fun z ↦ f z + g z) w = dirLap i f w + dirLap i g w := by
  have hfg : ContDiffAt ℝ 2 (fun z ↦ f z + g z) w := hf.add hg
  rw [dirLap_eq_dirDeriv hfg, dirLap_eq_dirDeriv hf, dirLap_eq_dirDeriv hg]
  have h1 (v : Fin n → ℂ) : dirDeriv v (fun z ↦ f z + g z) =ᶠ[𝓝 w]
      fun z ↦ dirDeriv v f z + dirDeriv v g z := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hfz hgz
    exact dirDeriv_add (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num)) v
  have h2 (v : Fin n → ℂ) : dirDeriv v (dirDeriv v (fun z ↦ f z + g z)) w =
      dirDeriv v (dirDeriv v f) w + dirDeriv v (dirDeriv v g) w := by
    rw [dirDeriv_congr_of_eventuallyEq (h1 v)]
    exact dirDeriv_add
      ((contDiffAt_dirDeriv (m := 1) hf v).differentiableAt (by norm_num))
      ((contDiffAt_dirDeriv (m := 1) hg v).differentiableAt (by norm_num)) v
  rw [h2 (eReal i), h2 (eImag i)]
  abel

theorem dirLap_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin n → ℂ) → F} {w : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) (i : Fin n) :
    dirLap i (fun z ↦ f z - g z) w = dirLap i f w - dirLap i g w := by
  have hfg : ContDiffAt ℝ 2 (fun z ↦ f z - g z) w := hf.sub hg
  rw [dirLap_eq_dirDeriv hfg, dirLap_eq_dirDeriv hf, dirLap_eq_dirDeriv hg]
  have h1 (v : Fin n → ℂ) : dirDeriv v (fun z ↦ f z - g z) =ᶠ[𝓝 w]
      fun z ↦ dirDeriv v f z - dirDeriv v g z := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hfz hgz
    exact dirDeriv_sub (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num)) v
  have h2 (v : Fin n → ℂ) : dirDeriv v (dirDeriv v (fun z ↦ f z - g z)) w =
      dirDeriv v (dirDeriv v f) w - dirDeriv v (dirDeriv v g) w := by
    rw [dirDeriv_congr_of_eventuallyEq (h1 v)]
    exact dirDeriv_sub
      ((contDiffAt_dirDeriv (m := 1) hf v).differentiableAt (by norm_num))
      ((contDiffAt_dirDeriv (m := 1) hg v).differentiableAt (by norm_num)) v
  rw [h2 (eReal i), h2 (eImag i)]
  abel

theorem dirLap_const_mul {f : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (c : ℝ) (hf : ContDiffAt ℝ 2 f w) (i : Fin n) :
    dirLap i (fun z ↦ c * f z) w = c * dirLap i f w := by
  have hcf : ContDiffAt ℝ 2 (fun z ↦ c * f z) w := contDiffAt_const.mul hf
  rw [dirLap_eq_dirDeriv hcf, dirLap_eq_dirDeriv hf]
  have h1 (v : Fin n → ℂ) : dirDeriv v (fun z ↦ c * f z) =ᶠ[𝓝 w] fun z ↦ c * dirDeriv v f z :=
    (hf.eventually (by norm_num)).mono fun z hfz ↦
      dirDeriv_const_mul c (hfz.differentiableAt (by norm_num)) v
  have h2 (v : Fin n → ℂ) : dirDeriv v (dirDeriv v (fun z ↦ c * f z)) w =
      c * dirDeriv v (dirDeriv v f) w := by
    rw [dirDeriv_congr_of_eventuallyEq (h1 v)]
    exact dirDeriv_const_mul c
      ((contDiffAt_dirDeriv (m := 1) hf v).differentiableAt (by norm_num)) v
  rw [h2 (eReal i), h2 (eImag i)]
  ring

theorem dirLap_re {f : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f w) (i : Fin n) :
    dirLap i (fun z ↦ (f z).re) w = (dirLap i f w).re := by
  have hre : ContDiffAt ℝ 2 (fun z ↦ (f z).re) w := Complex.reCLM.contDiff.contDiffAt.comp w hf
  rw [dirLap_eq_dirDeriv hre, dirLap_eq_dirDeriv hf, Complex.add_re]
  have h1 (v : Fin n → ℂ) : dirDeriv v (fun z ↦ (f z).re) =ᶠ[𝓝 w]
      fun z ↦ (dirDeriv v f z).re :=
    (hf.eventually (by norm_num)).mono fun z hfz ↦
      dirDeriv_re (hfz.differentiableAt (by norm_num)) v
  have h2 (v : Fin n → ℂ) : dirDeriv v (dirDeriv v (fun z ↦ (f z).re)) w =
      (dirDeriv v (dirDeriv v f) w).re := by
    rw [dirDeriv_congr_of_eventuallyEq (h1 v)]
    exact dirDeriv_re ((contDiffAt_dirDeriv (m := 1) hf v).differentiableAt (by norm_num)) v
  rw [h2 (eReal i), h2 (eImag i)]

/-- Local 3rd-derivative commutation on `Fin n → ℂ`. -/
theorem dirDeriv_comm3_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 3 f w) (a b c : Fin n → ℂ) :
    dirDeriv a (dirDeriv b (dirDeriv c f)) w = dirDeriv b (dirDeriv a (dirDeriv c f)) w :=
  dirDeriv_comm (contDiffAt_dirDeriv (m := 2) hf c) a b

theorem dirDeriv_comm3_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 3 f w) (a b c : Fin n → ℂ) :
    dirDeriv a (dirDeriv b (dirDeriv c f)) w = dirDeriv a (dirDeriv c (dirDeriv b f)) w :=
  dirDeriv_congr_of_eventuallyEq (dirDeriv_comm_eventually (hf.of_le (by norm_num)) b c) a

/-- Local 4th-derivative commutation `D_u² D_v² f = D_v² D_u² f`. -/
private theorem dirDeriv_sq_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 4 f w) (u v : Fin n → ℂ) :
    dirDeriv u (dirDeriv u (dirDeriv v (dirDeriv v f))) w =
      dirDeriv v (dirDeriv v (dirDeriv u (dirDeriv u f))) w := by
  have hfv : ContDiffAt ℝ 3 (dirDeriv v f) w := contDiffAt_dirDeriv (m := 3) hf v
  have hfu : ContDiffAt ℝ 3 (dirDeriv u f) w := contDiffAt_dirDeriv (m := 3) hf u
  have h1 : dirDeriv u (dirDeriv u (dirDeriv v (dirDeriv v f))) w =
      dirDeriv u (dirDeriv v (dirDeriv u (dirDeriv v f))) w :=
    dirDeriv_congr_of_eventuallyEq (dirDeriv_comm_eventually (hfv.of_le (by norm_num)) u v) u
  have h2 : dirDeriv u (dirDeriv v (dirDeriv u (dirDeriv v f))) w =
      dirDeriv v (dirDeriv u (dirDeriv u (dirDeriv v f))) w :=
    dirDeriv_comm (contDiffAt_dirDeriv (m := 2) hfv u) u v
  have h3 : dirDeriv v (dirDeriv u (dirDeriv u (dirDeriv v f))) w =
      dirDeriv v (dirDeriv u (dirDeriv v (dirDeriv u f))) w :=
    dirDeriv_congr_of_eventuallyEq
      (dirDeriv_eventuallyEq (dirDeriv_comm_eventually (hf.of_le (by norm_num)) u v) u) v
  have h4 : dirDeriv v (dirDeriv u (dirDeriv v (dirDeriv u f))) w =
      dirDeriv v (dirDeriv v (dirDeriv u (dirDeriv u f))) w :=
    dirDeriv_congr_of_eventuallyEq (dirDeriv_comm_eventually (hfu.of_le (by norm_num)) u v) v
  rw [h1, h2, h3, h4]

/-- **Local Clairaut commutation of 2D Laplacians**: for `ContDiffAt ℝ 4 f w`,
`dirLap i (dirLap a f) w = dirLap a (dirLap i f) w`. -/
theorem dirLap_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 4 f w) (i a : Fin n) :
    dirLap i (dirLap a f) w = dirLap a (dirLap i f) w := by
  have h2 : ContDiffAt ℝ 2 f w := hf.of_le (by norm_num)
  have hcc (v : Fin n → ℂ) : ContDiffAt ℝ 2 (dirDeriv v (dirDeriv v f)) w :=
    contDiffAt_dirDeriv (m := 2) (contDiffAt_dirDeriv (m := 3) hf v) v
  rw [dirLap_congr_of_eventuallyEq (dirLap_eventuallyEq_dirDeriv h2 a) i,
    dirLap_congr_of_eventuallyEq (dirLap_eventuallyEq_dirDeriv h2 i) a,
    dirLap_add (hcc (eReal a)) (hcc (eImag a)) i,
    dirLap_add (hcc (eReal i)) (hcc (eImag i)) a,
    dirLap_eq_dirDeriv (hcc (eReal a)) i, dirLap_eq_dirDeriv (hcc (eImag a)) i,
    dirLap_eq_dirDeriv (hcc (eReal i)) a, dirLap_eq_dirDeriv (hcc (eImag i)) a,
    dirDeriv_sq_comm hf (eReal i) (eReal a), dirDeriv_sq_comm hf (eImag i) (eReal a),
    dirDeriv_sq_comm hf (eReal i) (eImag a), dirDeriv_sq_comm hf (eImag i) (eImag a)]
  abel

/-- First directional derivative as a 1D derivative along `t ↦ w + t • v`. -/
theorem dirDeriv_eq_deriv_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : DifferentiableAt ℝ f w) (v : Fin n → ℂ) :
    dirDeriv v f w = deriv (fun t : ℝ ↦ f (w + t • v)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hf0 : DifferentiableAt ℝ f (w + (0 : ℝ) • v) := by simpa using hf
  have hcomp := hf0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  simpa [dirDeriv, Function.comp_def] using hcomp.deriv.symm

/-- Second directional derivative as a 1D second derivative along `t ↦ w + t • v`. -/
theorem fderiv_fderiv_eq_deriv_deriv_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f w) (v : Fin n → ℂ) :
    fderiv ℝ (fderiv ℝ f) w v v = deriv (deriv (fun t : ℝ ↦ f (w + t • v))) 0 := by
  have hcont : ContinuousAt (fun t : ℝ ↦ w + t • v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have h0 : w + (0 : ℝ) • v = w := by simp
  have hev_diff : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ f (w + t • v) := by
    have h1 : ∀ᶠ z in 𝓝 w, DifferentiableAt ℝ f z :=
      (hf.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
    exact hcont.tendsto (h0 ▸ h1)
  have hderiv_ev : deriv (fun t : ℝ ↦ f (w + t • v)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ fderiv ℝ f (w + t • v) v := by
    filter_upwards [hev_diff] with t ht
    have hline : HasDerivAt (fun s : ℝ ↦ w + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add w
    exact (ht.hasFDerivAt.comp_hasDerivAt t hline).deriv
  rw [hderiv_ev.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd0 : DifferentiableAt ℝ (fderiv ℝ f) (w + (0 : ℝ) • v) := by simpa using hd
  have hline : HasDerivAt (fun t : ℝ ↦ w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hcomp :=
    ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp (w + (0 : ℝ) • v)
      hd0.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
  simpa [Function.comp_def] using hcomp.deriv.symm

theorem dirLap_eq_deriv_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f w) (i : Fin n) :
    dirLap i f w =
      deriv (deriv (fun t : ℝ ↦ f (w + t • eReal i))) 0 +
        deriv (deriv (fun t : ℝ ↦ f (w + t • eImag i))) 0 := by
  rw [dirLap, fderiv_fderiv_eq_deriv_deriv_line hf, fderiv_fderiv_eq_deriv_deriv_line hf]

theorem dirLap_eq_four_leviMatrix_re {u : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (i : Fin n) :
    dirLap i u w = 4 * (leviMatrix (Pi.basisFun ℂ (Fin n)) u w i i).re := by
  rw [leviMatrix_apply, Pi.basisFun_apply, re_leviForm_apply]
  change dirLap i u w =
    4 * ((fderiv ℝ (fderiv ℝ u) w (eReal i) (eReal i) +
      fderiv ℝ (fderiv ℝ u) w (Complex.I • eReal i) (Complex.I • eReal i)) / 4)
  rw [smul_eReal_I, dirLap]
  ring

theorem dirLap_nonpos_of_isLocalMax {u : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hu : ContDiffAt ℝ 2 u w) (hmax : IsLocalMax u w) (i : Fin n) :
    dirLap i u w ≤ 0 := by
  have hd : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ u y :=
    (hu.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  exact add_nonpos (fderiv_fderiv_self_nonpos_of_isLocalMax hd hmax (eReal i))
    (fderiv_fderiv_self_nonpos_of_isLocalMax hd hmax (eImag i))

/-- Second derivative of `Real.log ∘ g` at `0`. -/
private theorem second_deriv_log_comp {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) (hpos : 0 < g 0) :
    deriv (deriv (fun t ↦ Real.log (g t))) 0 =
      (g 0)⁻¹ * deriv (deriv g) 0 - (g 0)⁻¹ ^ 2 * (deriv g 0) ^ 2 := by
  have hev_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t := hg.continuousAt.eventually (Ioi_mem_nhds hpos)
  have hev_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t :=
    (hg.eventually (by norm_num)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)
  have h1 : deriv (fun t ↦ Real.log (g t)) =ᶠ[𝓝 0] fun t ↦ deriv g t / g t := by
    filter_upwards [hev_pos, hev_diff] with t htp htd
    exact (HasDerivAt.log htd.hasDerivAt htp.ne').deriv
  rw [h1.deriv_eq]
  have hd0 : HasDerivAt g (deriv g 0) 0 := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hd1 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  change deriv (deriv g / g) 0 = _
  rw [(hd1.div hd0 hpos.ne').deriv]
  field_simp [hpos.ne']

theorem dirLap_log_comp {H : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hH : ContDiffAt ℝ 2 H w) (hpos : 0 < H w) (i : Fin n) :
    dirLap i (fun z ↦ Real.log (H z)) w =
      (H w)⁻¹ * dirLap i H w -
        (H w)⁻¹ ^ 2 * ((dirDeriv (eReal i) H w) ^ 2 + (dirDeriv (eImag i) H w) ^ 2) := by
  have hlog : ContDiffAt ℝ 2 (fun z ↦ Real.log (H z)) w := hH.log hpos.ne'
  rw [dirLap_eq_deriv_deriv hlog, dirLap_eq_deriv_deriv hH,
    dirDeriv_eq_deriv_line (hH.differentiableAt (by norm_num)),
    dirDeriv_eq_deriv_line (hH.differentiableAt (by norm_num))]
  have hline (v : Fin n → ℂ) : ContDiffAt ℝ 2 (fun t : ℝ ↦ H (w + t • v)) 0 := by
    have ha : ContDiffAt ℝ 2 (fun t : ℝ ↦ w + t • v) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have hH0 : ContDiffAt ℝ 2 H (w + (0 : ℝ) • v) := by simpa using hH
    exact hH0.comp (0 : ℝ) ha
  have hr := second_deriv_log_comp (hline (eReal i)) (by simpa using hpos)
  have hi := second_deriv_log_comp (hline (eImag i)) (by simpa using hpos)
  simp only [zero_smul, add_zero] at hr hi
  rw [hr, hi]
  ring

/-- Kähler symmetry of `leviMatrix` for any `C³` real function `u`:
`∂_{z_i} (L_u)_{k j} = ∂_{z_j} (L_u)_{k i}`. -/
theorem leviMatrix_kahler_symmetry {u : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hu : ContDiffAt ℝ 3 u w) (k i j : Fin n) :
    dirDeriv (eReal i) (fun z ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u z k j) w -
        Complex.I * dirDeriv (eImag i) (fun z ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u z k j) w =
      dirDeriv (eReal j) (fun z ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u z k i) w -
        Complex.I * dirDeriv (eImag j) (fun z ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u z k i) w := by
  have h2 : ContDiffAt ℝ 2 u w := hu.of_le (by norm_num)
  have hre_ev (a b : Fin n) : (fun z ↦ (leviMatrix (Pi.basisFun ℂ (Fin n)) u z a b).re) =ᶠ[𝓝 w]
      fun z ↦ (4 : ℝ)⁻¹ * (dirDeriv (eReal a) (dirDeriv (eReal b) u) z +
        dirDeriv (eImag a) (dirDeriv (eImag b) u) z) := by
    filter_upwards [h2.eventually (by norm_num)] with z hz
    simp only [leviMatrix_apply, Pi.basisFun_apply, re_leviForm_apply]
    change (fderiv ℝ (fderiv ℝ u) z (eReal a) (eReal b) +
        fderiv ℝ (fderiv ℝ u) z (Complex.I • eReal a) (Complex.I • eReal b)) / 4 = _
    rw [smul_eReal_I, smul_eReal_I, dirDeriv_dirDeriv_eq_fderiv_fderiv hz,
      dirDeriv_dirDeriv_eq_fderiv_fderiv hz]
    ring
  have him_ev (a b : Fin n) : (fun z ↦ (leviMatrix (Pi.basisFun ℂ (Fin n)) u z a b).im) =ᶠ[𝓝 w]
      fun z ↦ (4 : ℝ)⁻¹ * (dirDeriv (eImag a) (dirDeriv (eReal b) u) z -
        dirDeriv (eReal a) (dirDeriv (eImag b) u) z) := by
    filter_upwards [h2.eventually (by norm_num)] with z hz
    simp only [leviMatrix_apply, Pi.basisFun_apply, im_leviForm_apply]
    change (fderiv ℝ (fderiv ℝ u) z (Complex.I • eReal a) (eReal b) -
        fderiv ℝ (fderiv ℝ u) z (eReal a) (Complex.I • eReal b)) / 4 = _
    rw [smul_eReal_I, smul_eReal_I, dirDeriv_dirDeriv_eq_fderiv_fderiv hz,
      dirDeriv_dirDeriv_eq_fderiv_fderiv hz]
    ring
  have hd2 (v₁ v₂ : Fin n → ℂ) : DifferentiableAt ℝ (dirDeriv v₁ (dirDeriv v₂ u)) w :=
    (contDiffAt_dirDeriv (m := 1) (contDiffAt_dirDeriv (m := 2) hu v₂) v₁).differentiableAt
      (by norm_num)
  have hLdiff (a b : Fin n) :
      DifferentiableAt ℝ (fun z ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u z a b) w := by
    have hreD : DifferentiableAt ℝ (fun z ↦ (leviMatrix (Pi.basisFun ℂ (Fin n)) u z a b).re) w :=
      (((hd2 _ _).add (hd2 _ _)).const_mul _).congr_of_eventuallyEq (hre_ev a b)
    have himD : DifferentiableAt ℝ (fun z ↦ (leviMatrix (Pi.basisFun ℂ (Fin n)) u z a b).im) w :=
      (((hd2 _ _).sub (hd2 _ _)).const_mul _).congr_of_eventuallyEq (him_ev a b)
    have hcomb : (fun z ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u z a b) =
        fun z ↦ Complex.ofRealCLM ((leviMatrix (Pi.basisFun ℂ (Fin n)) u z a b).re) +
          Complex.I • Complex.ofRealCLM ((leviMatrix (Pi.basisFun ℂ (Fin n)) u z a b).im) := by
      funext z; apply Complex.ext <;> simp
    rw [hcomb]
    exact (Complex.ofRealCLM.differentiableAt.comp w hreD).add
      ((Complex.ofRealCLM.differentiableAt.comp w himD).const_smul Complex.I)
  have hdRe (v : Fin n → ℂ) (a b : Fin n) :
      (dirDeriv v (fun z ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u z a b) w).re =
        (4 : ℝ)⁻¹ * (dirDeriv v (dirDeriv (eReal a) (dirDeriv (eReal b) u)) w +
          dirDeriv v (dirDeriv (eImag a) (dirDeriv (eImag b) u)) w) := by
    have hsum : DifferentiableAt ℝ
        (fun z ↦ dirDeriv (eReal a) (dirDeriv (eReal b) u) z +
          dirDeriv (eImag a) (dirDeriv (eImag b) u) z) w :=
      (hd2 _ _).add (hd2 _ _)
    rw [← dirDeriv_re (hLdiff a b), dirDeriv_congr_of_eventuallyEq (hre_ev a b),
      dirDeriv_const_mul _ hsum, dirDeriv_add (hd2 _ _) (hd2 _ _)]
  have hdIm (v : Fin n → ℂ) (a b : Fin n) :
      (dirDeriv v (fun z ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u z a b) w).im =
        (4 : ℝ)⁻¹ * (dirDeriv v (dirDeriv (eImag a) (dirDeriv (eReal b) u)) w -
          dirDeriv v (dirDeriv (eReal a) (dirDeriv (eImag b) u)) w) := by
    have hsub : DifferentiableAt ℝ
        (fun z ↦ dirDeriv (eImag a) (dirDeriv (eReal b) u) z -
          dirDeriv (eReal a) (dirDeriv (eImag b) u) z) w :=
      (hd2 _ _).sub (hd2 _ _)
    rw [← dirDeriv_im (hLdiff a b), dirDeriv_congr_of_eventuallyEq (him_ev a b),
      dirDeriv_const_mul _ hsub, dirDeriv_sub (hd2 _ _) (hd2 _ _)]
  have hsym3 (a b c : Fin n → ℂ) :
      dirDeriv a (dirDeriv b (dirDeriv c u)) w = dirDeriv c (dirDeriv b (dirDeriv a u)) w := by
    rw [dirDeriv_comm3_right hu a b c, dirDeriv_comm3_left hu a c b,
      dirDeriv_comm3_right hu c a b]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, sub_neg_eq_add, hdRe, hdIm]
    rw [hsym3 (eReal i) (eReal k) (eReal j), hsym3 (eReal i) (eImag k) (eImag j),
      hsym3 (eImag i) (eImag k) (eReal j), hsym3 (eImag i) (eReal k) (eImag j)]
    ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, hdRe, hdIm]
    rw [hsym3 (eReal i) (eImag k) (eReal j), hsym3 (eReal i) (eReal k) (eImag j),
      hsym3 (eImag i) (eReal k) (eReal j), hsym3 (eImag i) (eImag k) (eImag j)]
    ring

end LocalCalculus

/-! ### Section 2: Local Yau Differential Inequality at `0` in Normal Coordinates -/

section LocalYau

variable {n : ℕ}

/-- First and second derivatives of `t ↦ Re tr(G(t)⁻¹ M(t))` at `0` when `G(0) = 1`, `G'(0) = 0`,
and `M(0) = diagonal μ`. -/
theorem deriv_and_second_deriv_trace_inv_mul_at_one
    {G M : ℝ → Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ}
    (hG0 : G 0 = 1) (hG'0 : ∀ i j, deriv (fun t ↦ G t i j) 0 = 0)
    (hM0 : M 0 = Matrix.diagonal (fun i ↦ (μ i : ℂ)))
    (hGunit : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (G t))
    (hG : ∀ i j, ContDiffAt ℝ 2 (fun t ↦ G t i j) 0)
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun t ↦ M t i j) 0) :
    deriv (fun t ↦ (((G t)⁻¹ * M t).trace).re) 0 =
        ∑ a : Fin n, (deriv (fun t ↦ M t a a) 0).re ∧
      deriv (deriv (fun t ↦ (((G t)⁻¹ * M t).trace).re)) 0 =
        ∑ a : Fin n, ((deriv (deriv (fun t ↦ M t a a)) 0).re -
          μ a * (deriv (deriv (fun t ↦ G t a a)) 0).re) := by
  have hG1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, DifferentiableAt ℝ (fun s ↦ G s i j) t :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      ((hG i j).eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hM1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      ((hM i j).eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hinv_d : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j,
      HasDerivAt (fun s ↦ (G s)⁻¹ i j)
        ((-(G t)⁻¹ * Matrix.of (fun r s ↦ deriv (fun u ↦ G u r s) t) * (G t)⁻¹) i j) t := by
    filter_upwards [hGunit, hG1] with t htu htd
    exact hasDerivAt_matrix_inv htu fun r s ↦ (htd r s).hasDerivAt
  have hGinv0 : (G 0)⁻¹ = 1 := by
    rw [hG0]
    exact Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hGinv_d0 (i j : Fin n) : HasDerivAt (fun s ↦ (G s)⁻¹ i j) 0 0 := by
    have h := hinv_d.self_of_nhds i j
    have hz : (-(G 0)⁻¹ * Matrix.of (fun r s ↦ deriv (fun u ↦ G u r s) 0) * (G 0)⁻¹) i j = 0 := by
      simp [Matrix.mul_apply, hG'0]
    rwa [hz] at h
  have hGinv_dd0 (i j : Fin n) :
      HasDerivAt (fun t ↦ deriv (fun s ↦ (G s)⁻¹ i j) t)
        (-(deriv (deriv (fun s ↦ G s i j)) 0)) 0 := by
    have hev : (fun t ↦ deriv (fun s ↦ (G s)⁻¹ i j) t) =ᶠ[𝓝 0]
        fun t ↦ ∑ k : Fin n, ∑ l : Fin n,
          (-(G t)⁻¹ i l) * deriv (fun u ↦ G u l k) t * (G t)⁻¹ k j := by
      filter_upwards [hinv_d] with t ht
      rw [(ht i j).deriv]
      simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply, Finset.sum_mul]
    have hsum : HasDerivAt
        (fun t ↦ ∑ k : Fin n, ∑ l : Fin n,
          (-(G t)⁻¹ i l) * deriv (fun u ↦ G u l k) t * (G t)⁻¹ k j)
        (∑ k : Fin n, ∑ l : Fin n,
          ((-(1 : Matrix (Fin n) (Fin n) ℂ) i l) * deriv (deriv (fun u ↦ G u l k)) 0 *
            (1 : Matrix (Fin n) (Fin n) ℂ) k j)) 0 := by
      refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
      have hd1 : HasDerivAt (fun t ↦ -(G t)⁻¹ i l) 0 0 := by
        have hneg : HasDerivAt (fun t ↦ -(G t)⁻¹ i l) (-0) 0 := (hGinv_d0 i l).neg
        rwa [neg_zero] at hneg
      have hd2 : HasDerivAt (fun t ↦ deriv (fun u ↦ G u l k) t)
          (deriv (deriv (fun u ↦ G u l k)) 0) 0 :=
        (((hG l k).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
      have hd3 : HasDerivAt (fun t ↦ (G t)⁻¹ k j) 0 0 := hGinv_d0 k j
      have hmul := (hd1.mul hd2).mul hd3
      convert hmul using 1
      simp only [hGinv0, hG'0, mul_zero, add_zero, zero_add]
    have hval : (∑ k : Fin n, ∑ l : Fin n,
          ((-(1 : Matrix (Fin n) (Fin n) ℂ) i l) * deriv (deriv (fun u ↦ G u l k)) 0 *
            (1 : Matrix (Fin n) (Fin n) ℂ) k j)) =
        -(deriv (deriv (fun s ↦ G s i j)) 0) := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli
          simp [Matrix.one_apply_ne (Ne.symm hli)]
        · simp
      · intro k _ hkj
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [Matrix.one_apply_ne hkj]
      · simp
    rw [hval] at hsum
    exact hsum.congr_of_eventuallyEq hev
  have htr_fn : (fun t ↦ (((G t)⁻¹ * M t).trace).re) =
      fun t ↦ ∑ a : Fin n, ∑ k : Fin n, ((G t)⁻¹ a k * M t k a).re := by
    funext t
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  have hd_tr_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s ↦ (((G s)⁻¹ * M s).trace).re)
        (∑ a : Fin n, ∑ k : Fin n,
          (deriv (fun u ↦ (G u)⁻¹ a k) t * M t k a +
            (G t)⁻¹ a k * deriv (fun u ↦ M u k a) t).re) t := by
    filter_upwards [hinv_d, hM1] with t hGi hMd
    rw [htr_fn]
    refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
    have hg1 : HasDerivAt (fun s ↦ (G s)⁻¹ a k) (deriv (fun u ↦ (G u)⁻¹ a k) t) t := by
      have h := hGi a k
      rwa [h.deriv]
    have hprod := hg1.fun_mul (hMd k a).hasDerivAt
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
  have hfirst : deriv (fun t ↦ (((G t)⁻¹ * M t).trace).re) 0 =
      ∑ a : Fin n, (deriv (fun t ↦ M t a a) 0).re := by
    rw [hd_tr_ev.self_of_nhds.deriv]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hG0' (k : Fin n) : deriv (fun u ↦ (G u)⁻¹ a k) 0 = 0 := (hGinv_d0 a k).deriv
    rw [Finset.sum_eq_single a]
    · simp [hG0', hGinv0]
    · intro k _ hka
      simp [hG0', hGinv0, Matrix.one_apply_ne (Ne.symm hka)]
    · simp
  have hsecond : deriv (deriv (fun t ↦ (((G t)⁻¹ * M t).trace).re)) 0 =
      ∑ a : Fin n, ((deriv (deriv (fun t ↦ M t a a)) 0).re -
        μ a * (deriv (deriv (fun t ↦ G t a a)) 0).re) := by
    have hev : deriv (fun s ↦ (((G s)⁻¹ * M s).trace).re) =ᶠ[𝓝 0]
        fun t ↦ ∑ a : Fin n, ∑ k : Fin n,
          (deriv (fun u ↦ (G u)⁻¹ a k) t * M t k a +
            (G t)⁻¹ a k * deriv (fun u ↦ M u k a) t).re :=
      hd_tr_ev.mono fun _ ht ↦ ht.deriv
    rw [hev.deriv_eq]
    have hsum : HasDerivAt
        (fun t ↦ ∑ a : Fin n, ∑ k : Fin n,
          (deriv (fun u ↦ (G u)⁻¹ a k) t * M t k a +
            (G t)⁻¹ a k * deriv (fun u ↦ M u k a) t).re)
        (∑ a : Fin n, ∑ k : Fin n,
          ((-(deriv (deriv (fun s ↦ G s a k)) 0)) * M 0 k a +
            (1 : Matrix (Fin n) (Fin n) ℂ) a k * deriv (deriv (fun s ↦ M s k a)) 0).re) 0 := by
      refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
      have hdM0 : HasDerivAt (fun s ↦ M s k a) (deriv (fun s ↦ M s k a) 0) 0 :=
        ((hM k a).differentiableAt (by norm_num)).hasDerivAt
      have hdM1 : HasDerivAt (fun t ↦ deriv (fun s ↦ M s k a) t)
          (deriv (deriv (fun s ↦ M s k a)) 0) 0 :=
        (((hM k a).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
      have h1 := ((hGinv_dd0 a k).mul hdM0).add ((hGinv_d0 a k).mul hdM1)
      have h2 : HasDerivAt
          (fun t ↦ deriv (fun u ↦ (G u)⁻¹ a k) t * M t k a +
            (G t)⁻¹ a k * deriv (fun u ↦ M u k a) t)
          (-(deriv (deriv (fun s ↦ G s a k)) 0) * M 0 k a +
            (1 : Matrix (Fin n) (Fin n) ℂ) a k * deriv (deriv (fun s ↦ M s k a)) 0) 0 := by
        convert h1 using 1
        rw [(hGinv_d0 a k).deriv, hGinv0]
        ring
      simpa only [Function.comp_def, Complex.reCLM_apply] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    rw [hsum.deriv]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp only [hM0, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, one_mul, Complex.add_re,
        neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      ring
    · intro k _ hka
      simp [hM0, Matrix.diagonal_apply_ne _ hka, Matrix.one_apply_ne (Ne.symm hka)]
    · simp
  exact ⟨hfirst, hsecond⟩

/-- Directional Laplacian of `log (det M).re` at `0` when `M 0 = diagonal μ`. -/
theorem dirLap_log_det_at_diag {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ}
    (hμ : ∀ i, 0 < μ i) (hM0 : M 0 = Matrix.diagonal (fun i ↦ (μ i : ℂ)))
    (hpos : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (M w).PosDef)
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun w ↦ M w i j) 0) (a : Fin n) :
    dirLap a (fun w ↦ Real.log (M w).det.re) 0 =
      ∑ i : Fin n, (μ i)⁻¹ * dirLap a (fun w ↦ (M w i i).re) 0 -
        ∑ j : Fin n, ∑ k : Fin n, (μ j)⁻¹ * (μ k)⁻¹ *
          (‖dirDeriv (eReal a) (fun w ↦ M w j k) 0‖ ^ 2 +
            ‖dirDeriv (eImag a) (fun w ↦ M w j k) 0‖ ^ 2) := by
  have hlog : ContDiffAt ℝ 2 (fun w ↦ Real.log (M w).det.re) 0 := by
    have hmat : ContDiffAt ℝ 2 (fun w i j ↦ M w i j) 0 :=
      contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hM i j
    have hdet : ContDiffAt ℝ 2 (fun w ↦ (M w).det.re) 0 := by
      have h1 := ((contDiff_det (n := n)).of_le (by simp)).contDiffAt.comp 0 hmat
      have h2 := Complex.reCLM.contDiff.contDiffAt.comp 0 h1
      exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        change (Matrix.of (fun i j ↦ M w i j)).det.re = (M w).det.re
        congr 2)
    exact hdet.log (det_re_pos_of_posDef hpos.self_of_nhds).ne'
  have hline_ev (v : Fin n → ℂ) :
      deriv (deriv (fun t : ℝ ↦ Real.log (M (t • v)).det.re)) 0 =
        ∑ i : Fin n, (μ i)⁻¹ * deriv (deriv (fun t : ℝ ↦ (M (t • v) i i).re)) 0 -
          ∑ j : Fin n, ∑ k : Fin n, (μ j)⁻¹ * (μ k)⁻¹ *
            ‖dirDeriv v (fun w ↦ M w j k) 0‖ ^ 2 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t • v) 0 := continuousAt_id.smul continuousAt_const
    have hpos_t : ∀ᶠ t : ℝ in 𝓝 0, (M (t • v)).PosDef := by
      have h0 : (0 : ℝ) • v = 0 := zero_smul ℝ v
      exact hcont.tendsto (h0 ▸ hpos)
    have hM_t (i j : Fin n) : ContDiffAt ℝ 2 (fun t : ℝ ↦ M (t • v) i j) 0 := by
      have ha : ContDiffAt ℝ 2 (fun t : ℝ ↦ t • v) 0 := contDiffAt_id.smul contDiffAt_const
      have hM0_at : ContDiffAt ℝ 2 (fun w ↦ M w i j) ((0 : ℝ) • v) := by simpa using hM i j
      exact hM0_at.comp (0 : ℝ) ha
    rw [second_deriv_log_det_re hpos_t hM_t]
    have hM0_inv : (M ((0 : ℝ) • v))⁻¹ = Matrix.diagonal (fun i ↦ ((μ i)⁻¹ : ℂ)) := by
      rw [zero_smul, hM0]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hμ i).ne')
    have hd_eq (j k : Fin n) :
        deriv (fun t : ℝ ↦ M (t • v) j k) 0 = dirDeriv v (fun w ↦ M w j k) 0 := by
      simpa using (dirDeriv_eq_deriv_line ((hM j k).differentiableAt (by norm_num)) v).symm
    have hdd_re (i : Fin n) :
        (deriv (deriv (fun t : ℝ ↦ M (t • v) i i)) 0).re =
          deriv (deriv (fun t : ℝ ↦ (M (t • v) i i).re)) 0 := by
      have h1 : deriv (fun t : ℝ ↦ (M (t • v) i i).re) =ᶠ[𝓝 0]
          fun t ↦ (deriv (fun s : ℝ ↦ M (s • v) i i) t).re :=
        ((hM_t i i).eventually (by norm_num)).mono fun t ht ↦
          (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
            (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
      rw [h1.deriv_eq]
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        (((hM_t i i).derivWithin (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).hasDerivAt).deriv.symm
    have htr1 :
        (((M ((0 : ℝ) • v))⁻¹ *
            Matrix.of (fun i j ↦ deriv (deriv (fun t : ℝ ↦ M (t • v) i j)) 0)).trace).re =
          ∑ i : Fin n, (μ i)⁻¹ * deriv (deriv (fun t : ℝ ↦ (M (t • v) i i).re)) 0 := by
      rw [hM0_inv, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag, Matrix.diagonal_mul, Matrix.of_apply]
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, hdd_re]
    have htr2 :
        (((M ((0 : ℝ) • v))⁻¹ * Matrix.of (fun i j ↦ deriv (fun t : ℝ ↦ M (t • v) i j) 0) *
            (M ((0 : ℝ) • v))⁻¹ *
            Matrix.of (fun i j ↦ deriv (fun t : ℝ ↦ M (t • v) i j) 0)).trace).re =
          ∑ j : Fin n, ∑ k : Fin n, (μ j)⁻¹ * (μ k)⁻¹ *
            ‖dirDeriv v (fun w ↦ M w j k) 0‖ ^ 2 := by
      rw [hM0_inv, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hherm : dirDeriv v (fun w ↦ M w k j) 0 =
          starRingEnd ℂ (dirDeriv v (fun w ↦ M w j k) 0) := by
        have hev : (fun w ↦ M w k j) =ᶠ[𝓝 0] fun w ↦ starRingEnd ℂ (M w j k) :=
          hpos.mono fun w hw ↦ by
            have h := congrFun (congrFun hw.isHermitian.eq k) j
            simpa [conjTranspose_apply, RCLike.star_def] using h.symm
        rw [dirDeriv_congr_of_eventuallyEq hev,
          dirDeriv_conj ((hM j k).differentiableAt (by norm_num))]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single j]
        · simp only [Matrix.diagonal_apply_eq, hd_eq, hherm]
          have hmul :
              ((μ j)⁻¹ : ℂ) * dirDeriv v (fun w ↦ M w j k) 0 * ((μ k)⁻¹ : ℂ) *
                  starRingEnd ℂ (dirDeriv v (fun w ↦ M w j k) 0) =
                (((μ j)⁻¹ * (μ k)⁻¹ * ‖dirDeriv v (fun w ↦ M w j k) 0‖ ^ 2 : ℝ) : ℂ) := by
            have h1 :
                ((μ j)⁻¹ : ℂ) * dirDeriv v (fun w ↦ M w j k) 0 * ((μ k)⁻¹ : ℂ) *
                    starRingEnd ℂ (dirDeriv v (fun w ↦ M w j k) 0) =
                  ((μ j)⁻¹ : ℂ) * ((μ k)⁻¹ : ℂ) *
                    (dirDeriv v (fun w ↦ M w j k) 0 *
                      starRingEnd ℂ (dirDeriv v (fun w ↦ M w j k) 0)) := by ring
            rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; ring
          simpa only [Complex.ofReal_inv, Complex.ofReal_re] using congrArg Complex.re hmul
        · intro l _ hlj
          simp [Matrix.diagonal_apply_ne _ (Ne.symm hlj)]
        · simp
      · intro l _ hlk
        simp [Matrix.diagonal_apply_ne _ hlk]
      · simp
    rw [htr1, htr2]
  rw [dirLap_eq_deriv_deriv hlog]
  simp only [zero_add]
  rw [hline_ev (eReal a), hline_ev (eImag a)]
  have hre_lap (i : Fin n) :
      dirLap a (fun w ↦ (M w i i).re) 0 =
        deriv (deriv (fun t : ℝ ↦ (M (t • eReal a) i i).re)) 0 +
          deriv (deriv (fun t : ℝ ↦ (M (t • eImag a) i i).re)) 0 := by
    have hre : ContDiffAt ℝ 2 (fun w ↦ (M w i i).re) 0 :=
      Complex.reCLM.contDiff.contDiffAt.comp 0 (hM i i)
    simpa [zero_add] using dirLap_eq_deriv_deriv hre a
  simp_rw [hre_lap, mul_add, Finset.sum_add_distrib]
  ring

/-- **Exact Yau gradient cancellation**: for positive `μ` and Hermitian derivatives `X a, Y a`
satisfying Kähler symmetry `X i a a - I * Y i a a = X a a i - I * Y a a i`,
`(∑ a, μ a)⁻¹ ∑ i, (μ i)⁻¹ ((∑ a, Re(X i a a))² + (∑ a, Re(Y i a a))²) ≤`
`∑ a, ∑ j, ∑ k, (μ j)⁻¹ (μ k)⁻¹ (‖X a j k‖² + ‖Y a j k‖²)`. -/
theorem yau_gradient_cancellation {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    {X Y : Fin n → Matrix (Fin n) (Fin n) ℂ}
    (hXherm : ∀ a, (X a).IsHermitian) (hYherm : ∀ a, (Y a).IsHermitian)
    (hK : ∀ i a, X i a a - Complex.I * Y i a a = X a a i - Complex.I * Y a a i) :
    (∑ a : Fin n, μ a)⁻¹ *
        ∑ i : Fin n, (μ i)⁻¹ *
          ((∑ a : Fin n, (X i a a).re) ^ 2 + (∑ a : Fin n, (Y i a a).re) ^ 2) ≤
      ∑ a : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (μ j)⁻¹ * (μ k)⁻¹ * (‖X a j k‖ ^ 2 + ‖Y a j k‖ ^ 2) := by
  let p (i a : Fin n) : ℂ := X i a a - Complex.I * Y i a a
  have hdiag_im (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z.IsHermitian) (a : Fin n) :
      (Z a a).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hZ.eq a) a)
    simp [conjTranspose_apply, RCLike.star_def] at h
    linarith
  have hp_re (i a : Fin n) : (p i a).re = (X i a a).re := by
    simp [p, hdiag_im (Y i) (hYherm i) a]
  have hp_im (i a : Fin n) : (p i a).im = -(Y i a a).re := by
    simp [p, hdiag_im (X i) (hXherm i) a]
  have hnorm_sum (i : Fin n) :
      (∑ a : Fin n, (X i a a).re) ^ 2 + (∑ a : Fin n, (Y i a a).re) ^ 2 =
        ‖∑ a : Fin n, p i a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp_rw [hp_re, hp_im, Finset.sum_neg_distrib]
    ring
  have hCS (i : Fin n) :
      ‖∑ a : Fin n, p i a‖ ^ 2 ≤
        (∑ a : Fin n, μ a) * ∑ a : Fin n, (μ a)⁻¹ * ‖p i a‖ ^ 2 := by
    have h1 : ‖∑ a : Fin n, p i a‖ ≤
        ∑ a : Fin n, Real.sqrt (μ a) * (‖p i a‖ / Real.sqrt (μ a)) := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_))
      have hs : Real.sqrt (μ a) ≠ 0 := (Real.sqrt_pos.mpr (hμ a)).ne'
      field_simp [hs]
    have h2 : ‖∑ a : Fin n, p i a‖ ^ 2 ≤
        (∑ a : Fin n, Real.sqrt (μ a) * (‖p i a‖ / Real.sqrt (μ a))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a : Fin n ↦ Real.sqrt (μ a)) (fun a : Fin n ↦ ‖p i a‖ / Real.sqrt (μ a))
    have hsq1 : ∑ a : Fin n, (Real.sqrt (μ a)) ^ 2 = ∑ a : Fin n, μ a :=
      Finset.sum_congr rfl fun a _ ↦ Real.sq_sqrt (hμ a).le
    have hsq2 : ∑ a : Fin n, (‖p i a‖ / Real.sqrt (μ a)) ^ 2 =
        ∑ a : Fin n, (μ a)⁻¹ * ‖p i a‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (hμ a).le, div_eq_inv_mul]
    rw [hsq1, hsq2] at h3
    exact h2.trans h3
  have hstep1 :
      (∑ a : Fin n, μ a)⁻¹ *
          ∑ i : Fin n, (μ i)⁻¹ *
            ((∑ a : Fin n, (X i a a).re) ^ 2 + (∑ a : Fin n, (Y i a a).re) ^ 2) ≤
        ∑ a : Fin n, ∑ i : Fin n, (μ i)⁻¹ * (μ a)⁻¹ * ‖p i a‖ ^ 2 := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    have hSpos : 0 < ∑ a : Fin n, μ a :=
      Finset.sum_pos (fun a _ ↦ hμ a) ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
    have hsum_le :
        ∑ i : Fin n, (μ i)⁻¹ *
            ((∑ a : Fin n, (X i a a).re) ^ 2 + (∑ a : Fin n, (Y i a a).re) ^ 2) ≤
          (∑ a : Fin n, μ a) * ∑ a : Fin n, ∑ i : Fin n, (μ i)⁻¹ * (μ a)⁻¹ * ‖p i a‖ ^ 2 := by
      calc ∑ i : Fin n, (μ i)⁻¹ *
              ((∑ a : Fin n, (X i a a).re) ^ 2 + (∑ a : Fin n, (Y i a a).re) ^ 2)
          = ∑ i : Fin n, (μ i)⁻¹ * ‖∑ a : Fin n, p i a‖ ^ 2 := by
            simp_rw [hnorm_sum]
        _ ≤ ∑ i : Fin n, (μ i)⁻¹ *
              ((∑ a : Fin n, μ a) * ∑ a : Fin n, (μ a)⁻¹ * ‖p i a‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hCS i) (inv_nonneg.mpr (hμ i).le)
        _ = (∑ a : Fin n, μ a) * ∑ i : Fin n, ∑ a : Fin n, (μ i)⁻¹ * (μ a)⁻¹ * ‖p i a‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mul_assoc, mul_comm (μ i)⁻¹, mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = (∑ a : Fin n, μ a) * ∑ a : Fin n, ∑ i : Fin n, (μ i)⁻¹ * (μ a)⁻¹ * ‖p i a‖ ^ 2 := by
            rw [Finset.sum_comm]
    calc (∑ a : Fin n, μ a)⁻¹ *
            ∑ i : Fin n, (μ i)⁻¹ *
              ((∑ a : Fin n, (X i a a).re) ^ 2 + (∑ a : Fin n, (Y i a a).re) ^ 2)
        ≤ (∑ a : Fin n, μ a)⁻¹ *
            ((∑ a : Fin n, μ a) * ∑ a : Fin n, ∑ i : Fin n, (μ i)⁻¹ * (μ a)⁻¹ * ‖p i a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hSpos.le)
      _ = ∑ a : Fin n, ∑ i : Fin n, (μ i)⁻¹ * (μ a)⁻¹ * ‖p i a‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]
  refine hstep1.trans (Finset.sum_le_sum fun a _ ↦ ?_)
  let f (j k : Fin n) : ℝ := (μ j)⁻¹ * (μ k)⁻¹ * (‖X a j k‖ ^ 2 + ‖Y a j k‖ ^ 2)
  have hf_nn (j k : Fin n) : 0 ≤ f j k :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (hμ j).le) (inv_nonneg.mpr (hμ k).le))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hdiag_eq : (μ a)⁻¹ * (μ a)⁻¹ * ‖p a a‖ ^ 2 = f a a := by
    have hnorm_p : ‖p a a‖ ^ 2 = ‖X a a a‖ ^ 2 + ‖Y a a a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, hp_re, hp_im,
        hdiag_im (X a) (hXherm a) a, hdiag_im (Y a) (hYherm a) a]
      ring
    simp [f, hnorm_p]
  have hoff_le (i : Fin n) : (μ i)⁻¹ * (μ a)⁻¹ * ‖p i a‖ ^ 2 ≤ f a i + f i a := by
    have hsym_norm (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z.IsHermitian) :
        ‖Z i a‖ = ‖Z a i‖ := by
      have h := congrFun (congrFun hZ.eq i) a
      simp only [conjTranspose_apply, RCLike.star_def] at h
      rw [← h, Complex.norm_conj]
    have hfa_eq : f i a = f a i := by
      simp only [f, hsym_norm (X a) (hXherm a), hsym_norm (Y a) (hYherm a)]
      ring
    have hpar : ‖p i a‖ ^ 2 ≤ 2 * (‖X a a i‖ ^ 2 + ‖Y a a i‖ ^ 2) := by
      have hpi : p i a = X a a i - Complex.I * Y a a i := hK i a
      rw [hpi]
      have hpl := parallelogram_law_with_norm ℝ (X a a i) (Complex.I * Y a a i)
      have hI : ‖Complex.I * Y a a i‖ = ‖Y a a i‖ := by simp
      rw [hI] at hpl
      have hnn : 0 ≤ ‖X a a i + Complex.I * Y a a i‖ ^ 2 := sq_nonneg _
      nlinarith
    rw [hfa_eq]
    have hmul := mul_le_mul_of_nonneg_left hpar
      (mul_nonneg (inv_nonneg.mpr (hμ i).le) (inv_nonneg.mpr (hμ a).le))
    dsimp only [f]
    linarith
  have hsplit_lhs :
      ∑ i : Fin n, (μ i)⁻¹ * (μ a)⁻¹ * ‖p i a‖ ^ 2 =
        (μ a)⁻¹ * (μ a)⁻¹ * ‖p a a‖ ^ 2 +
          ∑ i ∈ Finset.univ.erase a, (μ i)⁻¹ * (μ a)⁻¹ * ‖p i a‖ ^ 2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)).symm
  have hsplit_rhs :
      f a a + ∑ i ∈ Finset.univ.erase a, (f a i + f i a) ≤
        ∑ j : Fin n, ∑ k : Fin n, f j k := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ∑ k : Fin n, f j k) (Finset.mem_univ a),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ f a k) (Finset.mem_univ a)]
    have hrest : ∑ i ∈ Finset.univ.erase a, f i a ≤
        ∑ j ∈ Finset.univ.erase a, ∑ k : Fin n, f j k :=
      Finset.sum_le_sum fun j _ ↦
        Finset.single_le_sum (fun k _ ↦ hf_nn j k) (Finset.mem_univ a)
    rw [Finset.sum_add_distrib]
    linarith
  calc ∑ i : Fin n, (μ i)⁻¹ * (μ a)⁻¹ * ‖p i a‖ ^ 2
      = f a a + ∑ i ∈ Finset.univ.erase a, (μ i)⁻¹ * (μ a)⁻¹ * ‖p i a‖ ^ 2 := by
        rw [hsplit_lhs, hdiag_eq]
    _ ≤ f a a + ∑ i ∈ Finset.univ.erase a, (f a i + f i a) :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hoff_le i)
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, f j k := hsplit_rhs

/-- **Local Yau differential inequality at `0` in normal coordinates**:
if `G 0 = 1`, `DG 0 = 0`, `M 0 = diagonal μ`, `M = G + 2 L_u`, `log det M - log det G = lam u + f`
near `0`, and `Q = log Re tr(G⁻¹ M) - A u` has a local max at `0`, with `A = K_G/2 + K_G/c₀ + 1`,
then `2 ∑ (μ i)⁻¹ ≤ 2 A n + (n K_G + 2 lam) / c₀ + C_F / (n c₀)`. -/
theorem local_yau_trace_bound (hn1 : 1 ≤ n)
    {G M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {u f : (Fin n → ℂ) → ℝ}
    {μ : Fin n → ℝ} {lam K_G C_F c₀ A : ℝ}
    (hlam : 0 < lam) (hKG : 0 ≤ K_G) (hc0 : 0 < c₀) (hμ : ∀ i, 0 < μ i)
    (hG_cd : ∀ i j, ContDiffAt ℝ 2 (fun w ↦ G w i j) 0)
    (hM_cd : ∀ i j, ContDiffAt ℝ 2 (fun w ↦ M w i j) 0)
    (hu_cd : ContDiffAt ℝ 4 u 0) (hf_cd : ContDiffAt ℝ 2 f 0)
    (hG_pos : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (G w).PosDef)
    (hM_pos : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (M w).PosDef)
    (hG0 : G 0 = 1) (hDG0 : ∀ i j v, dirDeriv v (fun w ↦ G w i j) 0 = 0)
    (hM0 : M 0 = Matrix.diagonal (fun i ↦ (μ i : ℂ)))
    (hpert : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      M w = G w + (2 : ℂ) • leviMatrix (Pi.basisFun ℂ (Fin n)) u w)
    (hMA : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      Real.log (M w).det.re - Real.log (G w).det.re = lam * u w + f w)
    (hmax : IsLocalMax (fun w ↦ Real.log (((G w)⁻¹ * M w).trace).re - A * u w) 0)
    (hH0_ge : (n : ℝ) * c₀ ≤ ∑ i : Fin n, μ i)
    (hG2 : ∀ i a, |dirLap i (fun w ↦ (G w a a).re) 0| ≤ K_G)
    (hf2 : |∑ a : Fin n, dirLap a f 0| ≤ C_F)
    (hA : A = K_G / 2 + K_G / c₀ + 1) :
    2 * ∑ i : Fin n, (μ i)⁻¹ ≤
      2 * A * (n : ℝ) + ((n : ℝ) * K_G + 2 * lam) / c₀ + C_F / ((n : ℝ) * c₀) := by
  let H : (Fin n → ℂ) → ℝ := fun w ↦ (((G w)⁻¹ * M w).trace).re
  let S : ℝ := ∑ i : Fin n, (μ i)⁻¹
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hμ i).le
  have hGinv0 : (G 0)⁻¹ = 1 := by
    rw [hG0]
    exact Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hH0_eq : H 0 = ∑ i : Fin n, μ i := by
    dsimp only [H]
    rw [hGinv0, Matrix.one_mul, hM0, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hH0_pos : 0 < H 0 := by rw [hH0_eq]; exact lt_of_lt_of_le (mul_pos hn_pos hc0) hH0_ge
  have hGinv_cd (i j : Fin n) : ContDiffAt ℝ 2 (fun w ↦ (G w)⁻¹ i j) 0 := by
    have hmat : ContDiffAt ℝ 2 (fun w a b ↦ G w a b) 0 :=
      contDiffAt_pi.mpr fun a ↦ contDiffAt_pi.mpr fun b ↦ hG_cd a b
    have hdet : ContDiffAt ℝ 2 (fun w ↦ (G w).det) 0 := by
      have h1 := ((contDiff_det (n := n)).of_le (by simp)).contDiffAt.comp 0 hmat
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        change (Matrix.of (fun a b ↦ G w a b)).det = (G w).det; congr 1)
    have hdet_ne : (G 0).det ≠ 0 := by simp [hG0]
    have hadj : ContDiffAt ℝ 2 (fun w ↦ (G w).adjugate i j) 0 := by
      have hupd : ContDiffAt ℝ 2 (fun w a b ↦ ((G w).updateRow j (Pi.single i 1)) a b) 0 := by
        refine contDiffAt_pi.mpr fun a ↦ contDiffAt_pi.mpr fun b ↦ ?_
        by_cases h : a = j
        · subst h; simp only [Matrix.updateRow_self]; exact contDiffAt_const
        · simp only [Matrix.updateRow_ne h]; exact hG_cd a b
      have h1 := ((contDiff_det (n := n)).of_le (by simp)).contDiffAt.comp 0 hupd
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        symm
        change (Matrix.of (fun a b ↦ ((G w).updateRow j (Pi.single i 1)) a b)).det =
          (G w).adjugate i j
        rw [Matrix.adjugate_apply]; congr 1)
    have heq : (fun w ↦ (G w)⁻¹ i j) = fun w ↦ (G w).det⁻¹ * (G w).adjugate i j := by
      funext w; simp [Matrix.inv_def]
    rw [heq]
    exact (hdet.inv hdet_ne).mul hadj
  have hH_cd : ContDiffAt ℝ 2 H 0 := by
    have hfn : H = fun w ↦ ∑ a : Fin n, ∑ k : Fin n, ((G w)⁻¹ a k * M w k a).re := by
      funext w; simp only [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    rw [hfn]
    refine ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun k _ ↦ ?_
    exact Complex.reCLM.contDiff.contDiffAt.comp 0 ((hGinv_cd a k).mul (hM_cd k a))
  have hQ_cd : ContDiffAt ℝ 2 (fun w ↦ Real.log (H w) - A * u w) 0 :=
    (hH_cd.log hH0_pos.ne').sub (contDiffAt_const.mul (hu_cd.of_le (by norm_num)))
  have hQ_le : ∑ i : Fin n, (μ i)⁻¹ * dirLap i (fun w ↦ Real.log (H w) - A * u w) 0 ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hμ i).le)
        (dirLap_nonpos_of_isLocalMax hQ_cd hmax i)
  have hline_H (v : Fin n → ℂ) :
      dirDeriv v H 0 = ∑ a : Fin n, (dirDeriv v (fun w ↦ M w a a) 0).re ∧
        fderiv ℝ (fderiv ℝ H) 0 v v =
          ∑ a : Fin n, (fderiv ℝ (fderiv ℝ (fun w ↦ (M w a a).re)) 0 v v -
            μ a * fderiv ℝ (fderiv ℝ (fun w ↦ (G w a a).re)) 0 v v) := by
    have ha : ContDiffAt ℝ 2 (fun t : ℝ ↦ t • v) 0 := contDiffAt_id.smul contDiffAt_const
    have hcont : ContinuousAt (fun t : ℝ ↦ t • v) 0 := ha.continuousAt
    have hGt (i j : Fin n) : ContDiffAt ℝ 2 (fun t : ℝ ↦ G (t • v) i j) 0 := by
      have hG0_at : ContDiffAt ℝ 2 (fun w ↦ G w i j) ((0 : ℝ) • v) := by simpa using hG_cd i j
      exact hG0_at.comp (0 : ℝ) ha
    have hMt (i j : Fin n) : ContDiffAt ℝ 2 (fun t : ℝ ↦ M (t • v) i j) 0 := by
      have hM0_at : ContDiffAt ℝ 2 (fun w ↦ M w i j) ((0 : ℝ) • v) := by simpa using hM_cd i j
      exact hM0_at.comp (0 : ℝ) ha
    have hGunit : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (G (t • v)) := by
      have h0 : (0 : ℝ) • v = 0 := zero_smul ℝ v
      have ht : ∀ᶠ t : ℝ in 𝓝 0, (G (t • v)).PosDef := hcont.tendsto (h0 ▸ hG_pos)
      exact ht.mono fun _ h ↦ h.isUnit
    have hG'0 (i j : Fin n) : deriv (fun t : ℝ ↦ G (t • v) i j) 0 = 0 := by
      have h1 := dirDeriv_eq_deriv_line ((hG_cd i j).differentiableAt (by norm_num)) v
      simpa [hDG0 i j v] using h1.symm
    obtain ⟨hd1, hd2⟩ := deriv_and_second_deriv_trace_inv_mul_at_one
      (G := fun t ↦ G (t • v)) (M := fun t ↦ M (t • v)) (μ := μ)
      (by simpa using hG0) hG'0 (by simpa using hM0) hGunit hGt hMt
    have hd_re (F : (Fin n → ℂ) → ℂ) (hF : ContDiffAt ℝ 2 F 0) :
        (deriv (deriv (fun t : ℝ ↦ F (t • v))) 0).re =
          fderiv ℝ (fderiv ℝ (fun w ↦ (F w).re)) 0 v v := by
      have hFt : ContDiffAt ℝ 2 (fun t : ℝ ↦ F (t • v)) 0 := by
        have hF0_at : ContDiffAt ℝ 2 F ((0 : ℝ) • v) := by simpa using hF
        exact hF0_at.comp (0 : ℝ) ha
      have hre : ContDiffAt ℝ 2 (fun w ↦ (F w).re) 0 :=
        Complex.reCLM.contDiff.contDiffAt.comp 0 hF
      rw [fderiv_fderiv_eq_deriv_deriv_line hre]
      simp only [zero_add]
      have h1 : deriv (fun t : ℝ ↦ (F (t • v)).re) =ᶠ[𝓝 0]
          fun t ↦ (deriv (fun s : ℝ ↦ F (s • v)) t).re :=
        (hFt.eventually (by norm_num)).mono fun t ht ↦
          (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
            (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
      rw [h1.deriv_eq]
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        ((hFt.derivWithin (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).hasDerivAt).deriv.symm
    refine ⟨?_, ?_⟩
    · rw [dirDeriv_eq_deriv_line (hH_cd.differentiableAt (by norm_num))]
      simpa only [zero_add] using hd1.trans (Finset.sum_congr rfl fun a _ ↦ by
        rw [dirDeriv_eq_deriv_line ((hM_cd a a).differentiableAt (by norm_num))]; simp)
    · rw [fderiv_fderiv_eq_deriv_deriv_line hH_cd]
      simpa only [zero_add] using hd2.trans (Finset.sum_congr rfl fun a _ ↦ by
        rw [hd_re _ (hM_cd a a), hd_re _ (hG_cd a a)])
  have hdirLap_H (i : Fin n) :
      dirLap i H 0 =
        ∑ a : Fin n, dirLap a (fun w ↦ (M w i i).re) 0 +
          ∑ a : Fin n, (1 - μ a) * dirLap i (fun w ↦ (G w a a).re) 0 -
          ∑ a : Fin n, dirLap a (fun w ↦ (G w i i).re) 0 := by
    have hraw : dirLap i H 0 =
        ∑ a : Fin n, (dirLap i (fun w ↦ (M w a a).re) 0 -
          μ a * dirLap i (fun w ↦ (G w a a).re) 0) := by
      simp only [dirLap, (hline_H (eReal i)).2, (hline_H (eImag i)).2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hswap (a : Fin n) :
        dirLap i (fun w ↦ (M w a a).re) 0 =
          dirLap a (fun w ↦ (M w i i).re) 0 + dirLap i (fun w ↦ (G w a a).re) 0 -
            dirLap a (fun w ↦ (G w i i).re) 0 := by
      have hMeq (k : Fin n) : (fun w ↦ (M w k k).re) =ᶠ[𝓝 0]
          fun w ↦ (G w k k).re + (2 : ℝ)⁻¹ * dirLap k u w := by
        filter_upwards [hpert] with w hw
        have hkk := congrArg Complex.re (congrFun (congrFun hw k) k)
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re,
          Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hkk
        rw [hkk, dirLap_eq_four_leviMatrix_re k]
        ring
      have hG_re (k : Fin n) : ContDiffAt ℝ 2 (fun w ↦ (G w k k).re) 0 :=
        Complex.reCLM.contDiff.contDiffAt.comp 0 (hG_cd k k)
      have hu_lap (k : Fin n) : ContDiffAt ℝ 2 (dirLap k u) 0 := contDiffAt_dirLap hu_cd k
      rw [dirLap_congr_of_eventuallyEq (hMeq a) i,
        dirLap_add (hG_re a) (contDiffAt_const.mul (hu_lap a)) i,
        dirLap_const_mul _ (hu_lap a) i, dirLap_comm hu_cd i a,
        dirLap_congr_of_eventuallyEq (hMeq i) a,
        dirLap_add (hG_re i) (contDiffAt_const.mul (hu_lap i)) a,
        dirLap_const_mul _ (hu_lap i) a]
      ring
    rw [hraw]
    simp_rw [hswap, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_mul, one_mul,
      Finset.sum_sub_distrib]
    ring
  have hu_lap0 (i : Fin n) : dirLap i u 0 = 2 * (μ i - 1) := by
    have h0 := congrArg Complex.re (congrFun (congrFun hpert.self_of_nhds i) i)
    simp only [hM0, hG0, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_re, Complex.add_re, Complex.one_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h0
    rw [dirLap_eq_four_leviMatrix_re i]
    linarith
  let X (a : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun j k ↦ dirDeriv (eReal a) (fun w ↦ M w j k) 0
  let Y (a : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun j k ↦ dirDeriv (eImag a) (fun w ↦ M w j k) 0
  let T : ℝ := ∑ a : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    (μ j)⁻¹ * (μ k)⁻¹ * (‖X a j k‖ ^ 2 + ‖Y a j k‖ ^ 2)
  have hlogdet_M (a : Fin n) :
      ∑ i : Fin n, (μ i)⁻¹ * dirLap a (fun w ↦ (M w i i).re) 0 =
        (∑ j : Fin n, ∑ k : Fin n, (μ j)⁻¹ * (μ k)⁻¹ * (‖X a j k‖ ^ 2 + ‖Y a j k‖ ^ 2)) +
          ∑ i : Fin n, dirLap a (fun w ↦ (G w i i).re) 0 +
          lam * dirLap a u 0 + dirLap a f 0 := by
    have hMlog := dirLap_log_det_at_diag hμ hM0 hM_pos hM_cd a
    have hGlog := dirLap_log_det_at_diag (μ := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
      (by ext i j; by_cases h : i = j <;> simp [hG0, h]) hG_pos hG_cd a
    simp only [inv_one, one_mul, hDG0, norm_zero, sq, mul_zero, add_zero, Finset.sum_const_zero,
      sub_zero] at hGlog
    have hlogM_cd : ContDiffAt ℝ 2 (fun w ↦ Real.log (M w).det.re) 0 := by
      have hmat : ContDiffAt ℝ 2 (fun w i j ↦ M w i j) 0 :=
        contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hM_cd i j
      have hdet : ContDiffAt ℝ 2 (fun w ↦ (M w).det.re) 0 :=
        (Complex.reCLM.contDiff.contDiffAt.comp 0
          (((contDiff_det (n := n)).of_le (by simp)).contDiffAt.comp 0 hmat)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun w ↦ by
              change (Matrix.of (fun i j ↦ M w i j)).det.re = (M w).det.re; congr 2)
      exact hdet.log (det_re_pos_of_posDef hM_pos.self_of_nhds).ne'
    have hlogG_cd : ContDiffAt ℝ 2 (fun w ↦ Real.log (G w).det.re) 0 := by
      have hmat : ContDiffAt ℝ 2 (fun w i j ↦ G w i j) 0 :=
        contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hG_cd i j
      have hdet : ContDiffAt ℝ 2 (fun w ↦ (G w).det.re) 0 :=
        (Complex.reCLM.contDiff.contDiffAt.comp 0
          (((contDiff_det (n := n)).of_le (by simp)).contDiffAt.comp 0 hmat)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun w ↦ by
              change (Matrix.of (fun i j ↦ G w i j)).det.re = (G w).det.re; congr 2)
      exact hdet.log (det_re_pos_of_posDef hG_pos.self_of_nhds).ne'
    have hMA_lap : dirLap a (fun w ↦ Real.log (M w).det.re) 0 -
        dirLap a (fun w ↦ Real.log (G w).det.re) 0 = lam * dirLap a u 0 + dirLap a f 0 := by
      rw [← dirLap_sub hlogM_cd hlogG_cd a, dirLap_congr_of_eventuallyEq hMA a,
        dirLap_add (contDiffAt_const.mul (hu_cd.of_le (by norm_num))) hf_cd a,
        dirLap_const_mul lam (hu_cd.of_le (by norm_num)) a]
    dsimp only [X, Y, Matrix.of_apply]
    linarith
  have hgrad_cancel :
      (H 0)⁻¹ * ∑ i : Fin n, (μ i)⁻¹ *
          ((dirDeriv (eReal i) H 0) ^ 2 + (dirDeriv (eImag i) H 0) ^ 2) ≤ T := by
    have hXherm (a : Fin n) : (X a).IsHermitian := by
      ext j k
      simp only [conjTranspose_apply, X, Matrix.of_apply, RCLike.star_def]
      have hev : (fun w ↦ M w j k) =ᶠ[𝓝 0] fun w ↦ starRingEnd ℂ (M w k j) :=
        hM_pos.mono fun w hw ↦ by
          have h := congrFun (congrFun hw.isHermitian.eq j) k
          simpa [conjTranspose_apply, RCLike.star_def] using h.symm
      rw [dirDeriv_congr_of_eventuallyEq hev,
        dirDeriv_conj ((hM_cd k j).differentiableAt (by norm_num))]
    have hYherm (a : Fin n) : (Y a).IsHermitian := by
      ext j k
      simp only [conjTranspose_apply, Y, Matrix.of_apply, RCLike.star_def]
      have hev : (fun w ↦ M w j k) =ᶠ[𝓝 0] fun w ↦ starRingEnd ℂ (M w k j) :=
        hM_pos.mono fun w hw ↦ by
          have h := congrFun (congrFun hw.isHermitian.eq j) k
          simpa [conjTranspose_apply, RCLike.star_def] using h.symm
      rw [dirDeriv_congr_of_eventuallyEq hev,
        dirDeriv_conj ((hM_cd k j).differentiableAt (by norm_num))]
    have hK (i a : Fin n) : X i a a - Complex.I * Y i a a = X a a i - Complex.I * Y a a i := by
      have hM_der (v : Fin n → ℂ) (r s : Fin n) :
          dirDeriv v (fun w ↦ M w r s) 0 =
            2 * dirDeriv v (fun w ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u w r s) 0 := by
        have hev : (fun w ↦ M w r s) =ᶠ[𝓝 0]
            fun w ↦ G w r s + (2 : ℂ) * leviMatrix (Pi.basisFun ℂ (Fin n)) u w r s :=
          hpert.mono fun w hw ↦ by
            have h := congrFun (congrFun hw r) s
            simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h
        have hL_diff : DifferentiableAt ℝ
            (fun w ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u w r s) 0 := by
          have hev2 : (fun w ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u w r s) =ᶠ[𝓝 0]
              fun w ↦ (2 : ℂ)⁻¹ * (M w r s - G w r s) :=
            hev.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw]; ring
          exact ((((hM_cd r s).differentiableAt (by norm_num)).sub
            ((hG_cd r s).differentiableAt (by norm_num))).const_mul _).congr_of_eventuallyEq hev2
        rw [dirDeriv_congr_of_eventuallyEq hev,
          dirDeriv_add ((hG_cd r s).differentiableAt (by norm_num)) (hL_diff.const_mul (2 : ℂ)),
          hDG0 r s v, zero_add]
        have hcm := (hL_diff.hasFDerivAt.const_mul (2 : ℂ)).fderiv
        simpa [dirDeriv] using congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L v) hcm
      dsimp only [X, Y, Matrix.of_apply]
      rw [hM_der (eReal i) a a, hM_der (eImag i) a a, hM_der (eReal a) a i, hM_der (eImag a) a i]
      have hsym := leviMatrix_kahler_symmetry (hu_cd.of_le (by norm_num)) a i a
      linear_combination (2 : ℂ) * hsym
    have hgc := yau_gradient_cancellation hμ hXherm hYherm hK
    rw [hH0_eq]
    refine le_trans (le_of_eq ?_) hgc
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hline_H (eReal i)).1, (hline_H (eImag i)).1]
    rfl
  have hQ_expand :
      ∑ i : Fin n, (μ i)⁻¹ * dirLap i (fun w ↦ Real.log (H w) - A * u w) 0 =
        (H 0)⁻¹ * (T - (H 0)⁻¹ * ∑ i : Fin n, (μ i)⁻¹ *
            ((dirDeriv (eReal i) H 0) ^ 2 + (dirDeriv (eImag i) H 0) ^ 2)) +
        (H 0)⁻¹ * (∑ a : Fin n, ∑ i : Fin n, dirLap a (fun w ↦ (G w i i).re) 0) +
        (H 0)⁻¹ * (∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap i (fun w ↦ (G w a a).re) 0) -
        (H 0)⁻¹ * (∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, μ a * dirLap i (fun w ↦ (G w a a).re) 0) -
        (H 0)⁻¹ * (∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap a (fun w ↦ (G w i i).re) 0) +
        (H 0)⁻¹ * (2 * lam * (H 0 - (n : ℝ))) +
        (H 0)⁻¹ * (∑ a : Fin n, dirLap a f 0) +
        2 * A * S - 2 * A * (n : ℝ) := by
    have hlogH : ContDiffAt ℝ 2 (fun w ↦ Real.log (H w)) 0 := hH_cd.log hH0_pos.ne'
    have hAu : ContDiffAt ℝ 2 (fun w ↦ A * u w) 0 :=
      contDiffAt_const.mul (hu_cd.of_le (by norm_num))
    have hterm (i : Fin n) :
        (μ i)⁻¹ * dirLap i (fun w ↦ Real.log (H w) - A * u w) 0 =
          (H 0)⁻¹ * ((μ i)⁻¹ * dirLap i H 0) -
            (H 0)⁻¹ * ((H 0)⁻¹ * ((μ i)⁻¹ *
              ((dirDeriv (eReal i) H 0) ^ 2 + (dirDeriv (eImag i) H 0) ^ 2))) -
            2 * A + 2 * A * (μ i)⁻¹ := by
      rw [dirLap_sub hlogH hAu i, dirLap_log_comp hH_cd hH0_pos i,
        dirLap_const_mul A (hu_cd.of_le (by norm_num)) i, hu_lap0 i]
      have hμi : (μ i)⁻¹ * μ i = 1 := inv_mul_cancel₀ (hμ i).ne'
      calc (μ i)⁻¹ * ((H 0)⁻¹ * dirLap i H 0 -
              (H 0)⁻¹ ^ 2 * ((dirDeriv (eReal i) H 0) ^ 2 + (dirDeriv (eImag i) H 0) ^ 2) -
              A * (2 * (μ i - 1)))
          = (H 0)⁻¹ * ((μ i)⁻¹ * dirLap i H 0) -
              (H 0)⁻¹ * ((H 0)⁻¹ * ((μ i)⁻¹ *
                ((dirDeriv (eReal i) H 0) ^ 2 + (dirDeriv (eImag i) H 0) ^ 2))) -
              2 * A * ((μ i)⁻¹ * μ i) + 2 * A * (μ i)⁻¹ := by ring
        _ = _ := by rw [hμi, mul_one]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_H :
        ∑ i : Fin n, (μ i)⁻¹ * dirLap i H 0 =
          T + (∑ a : Fin n, ∑ i : Fin n, dirLap a (fun w ↦ (G w i i).re) 0) +
          2 * lam * (H 0 - (n : ℝ)) + (∑ a : Fin n, dirLap a f 0) +
          (∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap i (fun w ↦ (G w a a).re) 0) -
          (∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, μ a * dirLap i (fun w ↦ (G w a a).re) 0) -
          (∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap a (fun w ↦ (G w i i).re) 0) := by
      simp_rw [hdirLap_H, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hfirst_sum :
          ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap a (fun w ↦ (M w i i).re) 0 =
            T + (∑ a : Fin n, ∑ i : Fin n, dirLap a (fun w ↦ (G w i i).re) 0) +
              2 * lam * (H 0 - (n : ℝ)) + ∑ a : Fin n, dirLap a f 0 := by
        have hcomm :
            ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap a (fun w ↦ (M w i i).re) 0 =
              ∑ a : Fin n, ∑ i : Fin n, (μ i)⁻¹ * dirLap a (fun w ↦ (M w i i).re) 0 := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        rw [hcomm]
        simp_rw [hlogdet_M, Finset.sum_add_distrib, hu_lap0, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← hH0_eq]
        dsimp only [T]
        ring
      have hmid :
          ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, (1 - μ a) * dirLap i (fun w ↦ (G w a a).re) 0 =
            (∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap i (fun w ↦ (G w a a).re) 0) -
              (∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, μ a * dirLap i (fun w ↦ (G w a a).re) 0) := by
        simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
      rw [hfirst_sum, hmid]
      ring
    rw [hsum_H]
    dsimp only [S]
    ring
  have hinv_H : (H 0)⁻¹ ≤ ((n : ℝ) * c₀)⁻¹ := by
    rw [hH0_eq]
    exact inv_anti₀ (mul_pos hn_pos hc0) hH0_ge
  have hb1 : -((n : ℝ) * K_G / c₀) ≤
      (H 0)⁻¹ * ∑ a : Fin n, ∑ i : Fin n, dirLap a (fun w ↦ (G w i i).re) 0 := by
    have hsum : -((n : ℝ) * (n : ℝ) * K_G) ≤
        ∑ a : Fin n, ∑ i : Fin n, dirLap a (fun w ↦ (G w i i).re) 0 := by
      have h1 : ∑ a : Fin n, ∑ i : Fin n, (-K_G) ≤
          ∑ a : Fin n, ∑ i : Fin n, dirLap a (fun w ↦ (G w i i).re) 0 :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun i _ ↦ (abs_le.mp (hG2 a i)).1
      simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using h1
    have h2 : -((n : ℝ) * (n : ℝ) * K_G) * (H 0)⁻¹ ≥
        -((n : ℝ) * (n : ℝ) * K_G) * ((n : ℝ) * c₀)⁻¹ := by
      nlinarith [mul_nonneg (mul_nonneg hn_pos.le hn_pos.le) hKG]
    have h3 : (H 0)⁻¹ * (-((n : ℝ) * (n : ℝ) * K_G)) ≤
        (H 0)⁻¹ * ∑ a : Fin n, ∑ i : Fin n, dirLap a (fun w ↦ (G w i i).re) 0 :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hH0_pos.le)
    have h4 : -((n : ℝ) * K_G / c₀) = -((n : ℝ) * (n : ℝ) * K_G) * ((n : ℝ) * c₀)⁻¹ := by
      field_simp [hn_pos.ne', hc0.ne']
    linarith
  have hb2 : -(K_G / c₀ * S) ≤
      (H 0)⁻¹ * ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap i (fun w ↦ (G w a a).re) 0 := by
    have hsum : -((n : ℝ) * K_G * S) ≤
        ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap i (fun w ↦ (G w a a).re) 0 := by
      have h1 : ∑ i : Fin n, (μ i)⁻¹ * ((n : ℝ) * (-K_G)) ≤
          ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap i (fun w ↦ (G w a a).re) 0 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Finset.sum_const, nsmul_eq_mul] using
            Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ (abs_le.mp (hG2 i a)).1)
          (inv_nonneg.mpr (hμ i).le)
      rw [← Finset.sum_mul] at h1
      dsimp only [S]; linarith
    have h2 : (H 0)⁻¹ * (-((n : ℝ) * K_G * S)) ≥ ((n : ℝ) * c₀)⁻¹ * (-((n : ℝ) * K_G * S)) := by
      nlinarith [mul_nonneg (mul_nonneg hn_pos.le hKG) hS_nn]
    have h3 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hH0_pos.le)
    have h4 : -(K_G / c₀ * S) = ((n : ℝ) * c₀)⁻¹ * (-((n : ℝ) * K_G * S)) := by
      field_simp [hn_pos.ne', hc0.ne']
    linarith
  have hb3 : -(K_G * S) ≤
      -((H 0)⁻¹ * ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, μ a * dirLap i (fun w ↦ (G w a a).re) 0) := by
    have hsum : ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, μ a * dirLap i (fun w ↦ (G w a a).re) 0 ≤
        S * (H 0 * K_G) := by
      have h1 : ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, μ a * dirLap i (fun w ↦ (G w a a).re) 0 ≤
          ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, μ a * K_G :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (abs_le.mp (hG2 i a)).2 (hμ a).le)
          (inv_nonneg.mpr (hμ i).le)
      have h2 : ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, μ a * K_G = S * (H 0 * K_G) := by
        simp_rw [← Finset.sum_mul, ← hH0_eq]
        rfl
      rwa [h2] at h1
    have h2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hH0_pos.le)
    have h3 : (H 0)⁻¹ * (S * (H 0 * K_G)) = K_G * S := by field_simp [hH0_pos.ne']
    linarith
  have hb4 : -(K_G / c₀ * S) ≤
      -((H 0)⁻¹ * ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap a (fun w ↦ (G w i i).re) 0) := by
    have hsum : ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap a (fun w ↦ (G w i i).re) 0 ≤
        (n : ℝ) * K_G * S := by
      have h1 : ∑ i : Fin n, (μ i)⁻¹ * ∑ a : Fin n, dirLap a (fun w ↦ (G w i i).re) 0 ≤
          ∑ i : Fin n, (μ i)⁻¹ * ((n : ℝ) * K_G) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Finset.sum_const, nsmul_eq_mul] using
            Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ (abs_le.mp (hG2 a i)).2)
          (inv_nonneg.mpr (hμ i).le)
      rw [← Finset.sum_mul] at h1
      dsimp only [S]; linarith
    have h2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hH0_pos.le)
    have h3 : (H 0)⁻¹ * ((n : ℝ) * K_G * S) ≤ ((n : ℝ) * c₀)⁻¹ * ((n : ℝ) * K_G * S) :=
      mul_le_mul_of_nonneg_right hinv_H (mul_nonneg (mul_nonneg hn_pos.le hKG) hS_nn)
    have h4 : K_G / c₀ * S = ((n : ℝ) * c₀)⁻¹ * ((n : ℝ) * K_G * S) := by
      field_simp [hn_pos.ne', hc0.ne']
    linarith
  have hb5 : -(2 * lam / c₀) ≤ (H 0)⁻¹ * (2 * lam * (H 0 - (n : ℝ))) := by
    have h1 : (H 0)⁻¹ * (2 * lam * (H 0 - (n : ℝ))) = 2 * lam - 2 * lam * (n : ℝ) * (H 0)⁻¹ := by
      field_simp [hH0_pos.ne']
    have h2 : 2 * lam * (n : ℝ) * (H 0)⁻¹ ≤ 2 * lam * (n : ℝ) * ((n : ℝ) * c₀)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_H (by positivity)
    have h3 : 2 * lam * (n : ℝ) * ((n : ℝ) * c₀)⁻¹ = 2 * lam / c₀ := by
      field_simp [hn_pos.ne', hc0.ne']
    linarith
  have hb6 : -(C_F / ((n : ℝ) * c₀)) ≤ (H 0)⁻¹ * ∑ a : Fin n, dirLap a f 0 := by
    have hCF_nn : 0 ≤ C_F := le_trans (abs_nonneg _) hf2
    have h1 : -C_F ≤ ∑ a : Fin n, dirLap a f 0 := (abs_le.mp hf2).1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hH0_pos.le)
    have h3 : (H 0)⁻¹ * (-C_F) ≥ ((n : ℝ) * c₀)⁻¹ * (-C_F) := by nlinarith
    have h4 : -(C_F / ((n : ℝ) * c₀)) = ((n : ℝ) * c₀)⁻¹ * (-C_F) := by ring
    linarith
  have hgrad_nn : 0 ≤ (H 0)⁻¹ * (T - (H 0)⁻¹ * ∑ i : Fin n, (μ i)⁻¹ *
      ((dirDeriv (eReal i) H 0) ^ 2 + (dirDeriv (eImag i) H 0) ^ 2)) :=
    mul_nonneg (inv_nonneg.mpr hH0_pos.le) (sub_nonneg.mpr hgrad_cancel)
  have hcomb :
      2 * A * S - K_G * S - 2 * (K_G / c₀ * S) - 2 * A * (n : ℝ) -
        ((n : ℝ) * K_G / c₀ + 2 * lam / c₀) - C_F / ((n : ℝ) * c₀) ≤ 0 := by
    linarith [hQ_le, hQ_expand, hgrad_nn, hb1, hb2, hb3, hb4, hb5, hb6]
  have hcoeff : 2 * A * S - K_G * S - 2 * (K_G / c₀ * S) = 2 * S := by rw [hA]; ring
  have hfrac : (n : ℝ) * K_G / c₀ + 2 * lam / c₀ = ((n : ℝ) * K_G + 2 * lam) / c₀ := by ring
  dsimp only [S] at hcoeff hcomb ⊢
  linarith

end LocalYau

end TauCeti.MongeAmpere

end
