/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerLaplacian
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejIntegrability
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure

import PaperLib.Geometry.Complex.KahlerPotential
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejNormal
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow

/-!
# Yau's $C^2$ Laplacian Estimate for Complex Monge–Ampère Equations

This file formalizes Yau's 1978 a priori second-order (Laplacian / metric equivalence) estimate
for smooth solutions of the complex Monge–Ampère equation on a compact Kähler manifold `(M, σ)`.

## Main declarations

- `PaperLib.Geometry.ComplexGeometricAnalysis.exists_c2_metric_bounds_of_maRatio_eq_exp`:
  uniform positive constants `c₀, C₀ > 0`, depending only on `(M, σ, M_osc, M_F, M_lap)`, such
  that every pair of smooth functions `(f, φ)` with `σ + i∂∂̄ φ` Kähler solving
  `maRatio hσ (σ + i∂∂̄ φ) hn = exp f` under `osc φ ≤ M_osc`, `sup |f| ≤ M_F`, and
  `inf Δ_σ f ≥ -M_lap` satisfies
  `c₀ * σ(v, J v) ≤ (σ + i∂∂̄ φ)(v, J v) ≤ C₀ * σ(v, J v)` everywhere on `TM`.
- `PaperLib.Geometry.ComplexGeometricAnalysis.exists_c2_metric_bounds_of_maRatio_exp`:
  continuity-path specialization for `maRatio hσ (σ + i∂∂̄ φ) hn = exp(t F + c)` with `t ∈ [0, 1]`,
  `osc φ ≤ M_osc`, and `|c| ≤ M_F`.
-/

noncomputable section

open Complex Filter Matrix Metric Set Topology TauCeti TauCeti.YauCalc
open scoped ComplexConjugate ComplexOrder ContDiff Manifold TauCeti.ComplexManifold

namespace PaperLib.Geometry.ComplexGeometricAnalysis

/-! ### Part 1: Hermitian matrix of a `J`-invariant `2`-form and Kähler closedness symmetry -/

section HermitianFormAlgebra

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma quad_mulVec (Q A : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    star (Q *ᵥ v) ⬝ᵥ (A *ᵥ (Q *ᵥ w)) = star v ⬝ᵥ ((Qᴴ * A * Q) *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Evaluation of a continuous alternating `2`-form on a fixed pair of vectors as a continuous
`ℝ`-linear functional. -/
private def evalAlt2 (v : Fin 2 → E) : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ α v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ i : Fin 2, ‖v i‖)
    fun α ↦ by rw [mul_comm]; exact α.le_opNorm v

/-- Hermitian matrix of a real alternating `2`-form `α` on `E` in a complex frame
`e : (Fin n → ℂ) ≃L[ℂ] E`: `H i j = (1/2) (α(e_i, I e_j) + I α(e_i, e_j))`. -/
private def hermMatOfForm (e : (Fin n → ℂ) ≃L[ℂ] E) (α : E [⋀^Fin 2]→L[ℝ] ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ (2 : ℂ)⁻¹ *
    ((α ![e (eVec i), Complex.I • e (eVec j)] : ℂ) + Complex.I * (α ![e (eVec i), e (eVec j)] : ℂ))

private lemma form_swap (α : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : E) : α ![b, a] = -α ![a, b] := by
  have h := α.toAlternatingMap.map_perm ![a, b] (Equiv.swap (0 : Fin 2) 1)
  have hsw : ![a, b] ∘ (Equiv.swap (0 : Fin 2) 1) = ![b, a] := by ext i; fin_cases i <;> rfl
  have hsgn : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := Equiv.Perm.sign_swap (by decide)
  rw [hsw, hsgn] at h
  simpa using h

private lemma form_neg_right (α : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : E) : α ![a, -b] = -α ![a, b] := by
  have h := α.map_update_smul ![a, b] 1 (-1 : ℝ) b
  have h1 : Function.update ![a, b] 1 ((-1 : ℝ) • b) = ![a, -b] := by ext i; fin_cases i <;> simp
  have h2 : Function.update ![a, b] 1 b = ![a, b] := by ext i; fin_cases i <;> rfl
  rw [h1, h2] at h; simpa using h

private lemma form_I_left_eq_neg {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w]) (v w : E) :
    α ![Complex.I • v, w] = -α ![v, Complex.I • w] := by
  have h1 := hinv v (Complex.I • w)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, form_neg_right] at h1
  linarith

private lemma form_I_symm {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w]) (v w : E) :
    α ![v, Complex.I • w] = α ![w, Complex.I • v] := by
  have h1 := form_swap α v (Complex.I • w)
  rw [form_I_left_eq_neg hinv] at h1
  linarith

private lemma hermMatOfForm_isHermitian (e : (Fin n → ℂ) ≃L[ℂ] E) {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w]) :
    (hermMatOfForm e α).IsHermitian := by
  ext i j
  have h1 := form_swap α (e (eVec i)) (e (eVec j))
  have h2 := form_I_symm hinv (e (eVec j)) (e (eVec i))
  simp only [Matrix.conjTranspose_apply, hermMatOfForm, star_mul', star_add, star_inv₀,
    star_ofNat, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  rw [h1, h2, Complex.ofReal_neg]
  ring

/-- Sesquilinear evaluation identity:
`2 * (star u ⬝ᵥ (hermMatOfForm e α *ᵥ v)) = α(e u, I e v) + I α(e u, e v)`. -/
private lemma hermMatOfForm_eval (e : (Fin n → ℂ) ≃L[ℂ] E) {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w]) (u v : Fin n → ℂ) :
    2 * (star u ⬝ᵥ (hermMatOfForm e α *ᵥ v)) =
      (α ![e u, Complex.I • e v] : ℂ) + Complex.I * (α ![e u, e v] : ℂ) := by
  have hexp (z : Fin n → ℂ) :
      e z = ∑ i : Fin n, ((z i).re • e (eVec i) + (z i).im • (Complex.I • e (eVec i))) := by
    have hz : z = ∑ i : Fin n, ((z i).re • eVec i + (z i).im • (Complex.I • eVec i)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, eVec_def, Pi.single_apply,
        smul_eq_mul, Complex.real_smul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
      simp [Complex.re_add_im]
    conv_lhs => rw [hz]
    rw [map_sum]
    have hsm (r : ℝ) (x : Fin n → ℂ) : e (r • x) = r • e x :=
      map_smul (e.toContinuousLinearMap.restrictScalars ℝ) r x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, hsm, hsm, map_smul]
  have hbilinR (a : E) (z : Fin n → ℂ) :
      (α ![a, e z] : ℂ) = ∑ j : Fin n, (((z j).re : ℂ) * (α ![a, e (eVec j)] : ℂ) +
        ((z j).im : ℂ) * (α ![a, Complex.I • e (eVec j)] : ℂ)) := by
    let ψ : E →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ α ![a, y]
        map_add' := fun x y ↦ by
          have := α.map_update_add ![a, 0] 1 x y
          have h1 : ∀ w : E, Function.update ![a, 0] 1 w = ![a, w] := fun w ↦ by
            ext r; fin_cases r <;> rfl
          simpa [h1] using this
        map_smul' := fun r x ↦ by
          have := α.map_update_smul ![a, 0] 1 r x
          have h1 : ∀ w : E, Function.update ![a, 0] 1 w = ![a, w] := fun w ↦ by
            ext k; fin_cases k <;> rfl
          simpa [h1] using this }
    change (ψ (e z) : ℂ) = _
    rw [hexp z, map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_mul]
    rfl
  have hbilin (b : E) :
      (α ![e u, b] : ℂ) = ∑ i : Fin n, (((u i).re : ℂ) * (α ![e (eVec i), b] : ℂ) +
        ((u i).im : ℂ) * (α ![Complex.I • e (eVec i), b] : ℂ)) := by
    rw [form_swap α b (e u), Complex.ofReal_neg, hbilinR b u, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [form_swap α b (e (eVec i)), form_swap α b (Complex.I • e (eVec i))]
    simp only [Complex.ofReal_neg]; ring
  have hIe : Complex.I • e v = e (Complex.I • v) := (map_smul e Complex.I v).symm
  rw [hIe, hbilin (e (Complex.I • v)), hbilin (e v), Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbilinR (e (eVec i)) (Complex.I • v), hbilinR (Complex.I • e (eVec i)) (Complex.I • v),
    hbilinR (e (eVec i)) v, hbilinR (Complex.I • e (eVec i)) v]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hui : star (u i) = ((u i).re : ℂ) - ((u i).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hvj : v j = ((v j).re : ℂ) + ((v j).im : ℂ) * Complex.I := (Complex.re_add_im (v j)).symm
  have hIv_re : ((Complex.I • v) j).re = -(v j).im := by simp
  have hIv_im : ((Complex.I • v) j).im = (v j).re := by simp
  have h1 := form_I_left_eq_neg hinv (e (eVec i)) (e (eVec j))
  have h2 := hinv (e (eVec i)) (e (eVec j))
  rw [hIv_re, hIv_im, h1, h2]
  conv_lhs => rw [hermMatOfForm, hui, hvj]
  simp only [Complex.ofReal_neg]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

private lemma hermMatOfForm_posDef (e : (Fin n → ℂ) ≃L[ℂ] E) {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w])
    (htame : ∀ x : E, x ≠ 0 → 0 < α ![x, Complex.I • x]) :
    (hermMatOfForm e α).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hermMatOfForm_isHermitian e hinv, fun v hv ↦ ?_⟩
  have h1 := hermMatOfForm_eval e hinv v v
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, Complex.add_re, Complex.I_re, Complex.I_im,
    Complex.mul_im, one_mul, add_zero] at hre him
  have hev : e v ≠ 0 := fun h0 ↦ hv (e.injective (h0.trans (map_zero e).symm))
  have hpos : 0 < α ![e v, Complex.I • e v] := htame (e v) hev
  have hdiag0 : α ![e v, e v] = 0 := by
    have := form_swap α (e v) (e v); linarith
  rw [hdiag0] at him
  simp only [Complex.ofReal_im, Complex.ofReal_zero, mul_zero, add_zero] at him
  rw [Complex.pos_iff]
  exact ⟨by linarith, by linarith⟩

private lemma hermMatOfForm_comp_complexLinear (e : (Fin n → ℂ) ≃L[ℂ] E) {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w]) (L : E →L[ℂ] E) :
    let C : Matrix (Fin n) (Fin n) ℂ := fun p q ↦ e.symm (L (e (eVec q))) p
    hermMatOfForm e (α.compContinuousLinearMap (L.restrictScalars ℝ)) =
      Cᴴ * hermMatOfForm e α * C := by
  intro C
  have hL (v : Fin n → ℂ) : L (e v) = e (C *ᵥ v) := by
    have hv : v = ∑ q : Fin n, v q • eVec q := by
      ext k; simp [Finset.sum_apply, eVec_def, Pi.single_apply]
    have hCv : C *ᵥ v = ∑ q : Fin n, v q • e.symm (L (e (eVec q))) := by
      ext p; simp [Matrix.mulVec, dotProduct, C, mul_comm]
    rw [hCv, map_sum]
    conv_lhs => rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, map_smul, map_smul, e.apply_symm_apply]
  ext i j
  have h2 := hermMatOfForm_eval e hinv (C *ᵥ eVec i) (C *ᵥ eVec j)
  have hmat : star (C *ᵥ eVec i) ⬝ᵥ (hermMatOfForm e α *ᵥ (C *ᵥ eVec j)) =
      (Cᴴ * hermMatOfForm e α * C) i j := by
    rw [quad_mulVec]
    simp [dotProduct, Matrix.mulVec, eVec_def, Pi.single_apply]
  rw [hmat, ← hL (eVec i), ← hL (eVec j)] at h2
  have hL_I : L (Complex.I • e (eVec j)) = Complex.I • L (e (eVec j)) := map_smul L _ _
  have hpair1 : ((L.restrictScalars ℝ) ∘ ![e (eVec i), Complex.I • e (eVec j)]) =
      ![L (e (eVec i)), Complex.I • L (e (eVec j))] := by
    ext k; fin_cases k
    · rfl
    · exact hL_I
  have hpair2 : ((L.restrictScalars ℝ) ∘ ![e (eVec i), e (eVec j)]) =
      ![L (e (eVec i)), L (e (eVec j))] := by
    ext k; fin_cases k <;> rfl
  have h3 : hermMatOfForm e (α.compContinuousLinearMap (L.restrictScalars ℝ)) i j =
      (2 : ℂ)⁻¹ * (2 * (Cᴴ * hermMatOfForm e α * C) i j) := by
    rw [h2]; simp only [hermMatOfForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      hpair1, hpair2]
  rw [h3]; ring

/-- **Kähler closedness symmetry** (`dα = 0 ⇒ ∂_k g_{i j} = ∂_j g_{i k}`):
if `α : E → E [⋀^Fin 2]→L[ℝ] ℝ` is `I`-invariant near `e z`, differentiable at `e z`, and
satisfies `extDeriv α (e z) = 0`, then `g y := hermMatOfForm e (α (e y))` satisfies the
third-order Kähler symmetry at `z`. -/
private lemma wDel_hermMatOfForm_symm (e : (Fin n → ℂ) ≃L[ℂ] E)
    {α : E → E [⋀^Fin 2]→L[ℝ] ℝ} {z : Fin n → ℂ}
    (hdiff : DifferentiableAt ℝ α (e z))
    (hinv : ∀ᶠ y in 𝓝 (e z), ∀ v w : E, α y ![Complex.I • v, Complex.I • w] = α y ![v, w])
    (hclosed : extDeriv α (e z) = 0) (k i j : Fin n) :
    wDel k (fun y ↦ hermMatOfForm e (α (e y)) i j) z =
      wDel j (fun y ↦ hermMatOfForm e (α (e y)) i k) z := by
  let D (u a b : E) : ℝ := fderiv ℝ α (e z) u ![a, b]
  have hD_eval (a b : E) (v : Fin n → ℂ) :
      fderiv ℝ (fun y : Fin n → ℂ ↦ (α (e y) ![a, b] : ℂ)) z v = (D (e v) a b : ℂ) := by
    have h1 : HasFDerivAt (fun x : E ↦ α x ![a, b])
        ((evalAlt2 ![a, b]).comp (fderiv ℝ α (e z))) (e z) :=
      (evalAlt2 ![a, b]).hasFDerivAt.comp (e z) hdiff.hasFDerivAt
    have h1' : HasFDerivAt (fun x : E ↦ (α x ![a, b] : ℂ))
        (Complex.ofRealCLM.comp ((evalAlt2 ![a, b]).comp (fderiv ℝ α (e z)))) (e z) :=
      Complex.ofRealCLM.hasFDerivAt.comp (e z) h1
    have h2 : HasFDerivAt (fun y : Fin n → ℂ ↦ (α (e y) ![a, b] : ℂ))
        ((Complex.ofRealCLM.comp ((evalAlt2 ![a, b]).comp (fderiv ℝ α (e z)))).comp
          (e.toContinuousLinearMap.restrictScalars ℝ)) z :=
      h1'.comp z (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    have h3 := congrArg (fun T : (Fin n → ℂ) →L[ℝ] ℂ ↦ T v) h2.fderiv
    simpa [D, evalAlt2] using h3
  have hd_eq (a b c : E) : D a b c - D b a c + D c a b = 0 := by
    have h0 := congrArg (fun η : E [⋀^Fin 3]→L[ℝ] ℝ ↦ η ![a, b, c]) hclosed
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three] at h0
    have h0' : (0 : Fin 3).removeNth ![a, b, c] = ![b, c] := by ext r; fin_cases r <;> rfl
    have h1' : (1 : Fin 3).removeNth ![a, b, c] = ![a, c] := by ext r; fin_cases r <;> rfl
    have h2' : (2 : Fin 3).removeNth ![a, b, c] = ![a, b] := by ext r; fin_cases r <;> rfl
    simpa [D, h0', h1', h2', sub_eq_add_neg] using h0
  have hD_swap (u a b : E) : D u b a = -D u a b := form_swap (fderiv ℝ α (e z) u) a b
  have hD_inv (u a b : E) : D u (Complex.I • a) (Complex.I • b) = D u a b := by
    have heq : (fun x : E ↦ α x ![Complex.I • a, Complex.I • b]) =ᶠ[𝓝 (e z)]
        fun x ↦ α x ![a, b] := hinv.mono fun x hx ↦ hx a b
    have h1 : fderiv ℝ (fun x : E ↦ α x ![Complex.I • a, Complex.I • b]) (e z) u =
        D u (Complex.I • a) (Complex.I • b) := by
      have hc : HasFDerivAt (fun x : E ↦ α x ![Complex.I • a, Complex.I • b])
          ((evalAlt2 ![Complex.I • a, Complex.I • b]).comp (fderiv ℝ α (e z))) (e z) :=
        (evalAlt2 ![Complex.I • a, Complex.I • b]).hasFDerivAt.comp (e z) hdiff.hasFDerivAt
      simpa [D, evalAlt2] using congrArg (fun T : E →L[ℝ] ℝ ↦ T u) hc.fderiv
    have h2 : fderiv ℝ (fun x : E ↦ α x ![a, b]) (e z) u = D u a b := by
      have hc : HasFDerivAt (fun x : E ↦ α x ![a, b])
          ((evalAlt2 ![a, b]).comp (fderiv ℝ α (e z))) (e z) :=
        (evalAlt2 ![a, b]).hasFDerivAt.comp (e z) hdiff.hasFDerivAt
      simpa [D, evalAlt2] using congrArg (fun T : E →L[ℝ] ℝ ↦ T u) hc.fderiv
    rw [← h1, ← h2, heq.fderiv_eq]
  have hD_I_left (u a b : E) : D u (Complex.I • a) b = -D u a (Complex.I • b) :=
    form_I_left_eq_neg (hD_inv u) a b
  have hD_I_symm (u a b : E) : D u a (Complex.I • b) = D u b (Complex.I • a) :=
    form_I_symm (hD_inv u) a b
  have hwDel_entry (r a b : Fin n) :
      wDel r (fun y ↦ hermMatOfForm e (α (e y)) a b) z =
        (4 : ℂ)⁻¹ * (((D (e (eVec r)) (e (eVec a)) (Complex.I • e (eVec b)) +
            D (Complex.I • e (eVec r)) (e (eVec a)) (e (eVec b)) : ℝ) : ℂ) +
          Complex.I * ((D (e (eVec r)) (e (eVec a)) (e (eVec b)) -
            D (Complex.I • e (eVec r)) (e (eVec a)) (Complex.I • e (eVec b)) : ℝ) : ℂ)) := by
    have hf1 (v : Fin n → ℂ) :
        fderiv ℝ (fun y ↦ hermMatOfForm e (α (e y)) a b) z v =
          (2 : ℂ)⁻¹ * ((D (e v) (e (eVec a)) (Complex.I • e (eVec b)) : ℂ) +
            Complex.I * (D (e v) (e (eVec a)) (e (eVec b)) : ℂ)) := by
      have ha1 : DifferentiableAt ℝ
          (fun y : Fin n → ℂ ↦ (α (e y) ![e (eVec a), Complex.I • e (eVec b)] : ℂ)) z :=
        ((Complex.ofRealCLM.differentiableAt.comp (e z)
          ((evalAlt2 ![e (eVec a), Complex.I • e (eVec b)]).differentiableAt.comp (e z) hdiff)).comp
          z (e.toContinuousLinearMap.restrictScalars ℝ).differentiableAt)
      have ha2 : DifferentiableAt ℝ
          (fun y : Fin n → ℂ ↦ (α (e y) ![e (eVec a), e (eVec b)] : ℂ)) z :=
        ((Complex.ofRealCLM.differentiableAt.comp (e z)
          ((evalAlt2 ![e (eVec a), e (eVec b)]).differentiableAt.comp (e z) hdiff)).comp
          z (e.toContinuousLinearMap.restrictScalars ℝ).differentiableAt)
      have hc := ((ha1.hasFDerivAt.add (ha2.hasFDerivAt.const_mul Complex.I)).const_mul
        (2 : ℂ)⁻¹).fderiv
      have h3 := congrArg (fun T : (Fin n → ℂ) →L[ℝ] ℂ ↦ T v) hc
      simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, hD_eval] at h3
      exact h3
    rw [wDel_def, hf1, hf1, map_smul e Complex.I (eVec r)]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [hwDel_entry k i j, hwDel_entry j i k]
  set u := e (eVec i); set v := e (eVec j); set w := e (eVec k)
  have h1 := hd_eq w v (Complex.I • u)
  have h2 := hd_eq (Complex.I • w) (Complex.I • v) (Complex.I • u)
  rw [hD_inv (Complex.I • w) v u, hD_inv (Complex.I • v) w u, hD_inv (Complex.I • u) w v] at h2
  have h3 := hd_eq w v u
  have h4 := hd_eq (Complex.I • w) (Complex.I • v) u
  rw [hD_I_left (Complex.I • w) v u, hD_I_left (Complex.I • v) w u, hD_inv u w v] at h4
  have hre : D w u (Complex.I • v) + D (Complex.I • w) u v =
      D v u (Complex.I • w) + D (Complex.I • v) u w := by
    rw [hD_I_symm w u v, hD_I_symm v u w, hD_swap (Complex.I • w) v u,
      hD_swap (Complex.I • v) w u]
    linarith
  have him : D w u v - D (Complex.I • w) u (Complex.I • v) =
      D v u w - D (Complex.I • v) u (Complex.I • w) := by
    rw [hD_swap w v u, hD_swap v w u, hD_I_symm (Complex.I • w) u v,
      hD_I_symm (Complex.I • v) u w]
    linarith
  rw [hre, him]

end HermitianFormAlgebra

/-! ### Part 2: Manifold chart bridge, `maRatio` determinant, and global `kahlerTrace` -/

section ManifoldBridge

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Coordinate Hermitian matrix of a smooth `2`-form `α` in the preferred chart at `x₀` via frame
`e : (Fin n → ℂ) ≃L[ℂ] E`. -/
private def chartHermMat {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) (α : SmoothTwoForm 𝓘(ℝ, E) M)
    (x₀ : M) (y : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  hermMatOfForm e (RoughForm.inChartAt α.1 x₀ (e y))

/-- Intrinsic global trace `tr_σ τ = Re tr(H_σ⁻¹ H_τ)` on `M`. -/
private def kahlerTrace {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    (σ τ : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) : ℝ :=
  ((hermMatOfForm e (σ.1 x))⁻¹ * hermMatOfForm e (τ.1 x)).trace.re

omit [FiniteDimensional ℂ E] in
private lemma invariant_eval_at {α : SmoothTwoForm 𝓘(ℝ, E) M}
    (hα : α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (x : M) :
    ∀ v w : E, α.1 x ![Complex.I • v, Complex.I • w] = α.1 x ![v, w] := fun v w ↦ by
  let vT : TangentSpace 𝓘(ℝ, E) x := v
  let wT : TangentSpace 𝓘(ℝ, E) x := w
  let IvT : TangentSpace 𝓘(ℝ, E) x := Complex.I • v
  let IwT : TangentSpace 𝓘(ℝ, E) x := Complex.I • w
  have h := SmoothTwoForm.invariant_iff.mp hα x vT wT
  have hJv : SmoothAlmostComplexStructure.ofComplexManifold E M x vT = IvT :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x vT
  have hJw : SmoothAlmostComplexStructure.ofComplexManifold E M x wT = IwT :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x wT
  rw [hJv, hJw, SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply] at h
  exact h

private lemma isKahler_inv_at {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x : M) :
    ∀ v w : E, σ.1 x ![Complex.I • v, Complex.I • w] = σ.1 x ![v, w] :=
  invariant_eval_at hσ.invariant x

private lemma isKahler_posDef_at {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x : M) :
    (hermMatOfForm e (σ.1 x)).PosDef :=
  hermMatOfForm_posDef e (isKahler_inv_at hσ x) fun v hv ↦ by
    let vT : TangentSpace 𝓘(ℝ, E) x := v
    let IvT : TangentSpace 𝓘(ℝ, E) x := Complex.I • v
    have h := SmoothTwoForm.tames_iff.mp hσ.tames x vT hv
    have hJv : SmoothAlmostComplexStructure.ofComplexManifold E M x vT = IvT :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x vT
    rw [hJv, SmoothBundleForm.eval₂_apply] at h
    exact h

omit [FiniteDimensional ℂ E] in
private lemma det_ne_zero_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    A.det ≠ 0 := by
  obtain ⟨Q, _, _, hQA, _⟩ := exists_simultaneous_diag_posDef hA hA
  have h1 := congrArg Matrix.det hQA
  simp only [Matrix.det_mul, Matrix.det_one] at h1
  exact fun h0 ↦ one_ne_zero (by rw [← h1, h0, mul_zero, zero_mul])

omit [FiniteDimensional ℂ E] in
private lemma kahlerTrace_eq_sum_of_sim_diag {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} {x : M} {Q : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℝ}
    (hQA : Qᴴ * hermMatOfForm e (σ.1 x) * Q = 1)
    (hQB : Qᴴ * hermMatOfForm e (τ.1 x) * Q = Matrix.diagonal fun k ↦ (lam k : ℂ)) :
    kahlerTrace e σ τ x = ∑ k : Fin n, lam k := by
  have hQ_det : Q.det ≠ 0 := by
    have h1 := congrArg Matrix.det hQA; simp only [Matrix.det_mul, Matrix.det_one] at h1
    exact fun h0 ↦ one_ne_zero (by rw [← h1, h0, mul_zero])
  have hQHu : IsUnit Qᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hQ_det)
  have hginv : (hermMatOfForm e (σ.1 x))⁻¹ = Q * Qᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : Qᴴ * (hermMatOfForm e (σ.1 x) * (Q * Qᴴ)) = Qᴴ := by
      calc Qᴴ * (hermMatOfForm e (σ.1 x) * (Q * Qᴴ))
          = (Qᴴ * hermMatOfForm e (σ.1 x) * Q) * Qᴴ := by simp [Matrix.mul_assoc]
        _ = Qᴴ := by rw [hQA, Matrix.one_mul]
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQHu] using
      congrArg (fun X ↦ (Qᴴ)⁻¹ * X) h1
  rw [kahlerTrace, hginv, Matrix.mul_assoc, Matrix.trace_mul_comm Q, hQB]
  simp [Matrix.trace, Matrix.diag]

omit [FiniteDimensional ℂ E] in
private lemma contDiffAt_comp_chartSymm {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) {y : Fin n → ℂ}
    (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) (m : ℕ) :
    ContDiffAt ℝ m (fun z ↦ f ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y := by
  have hsm : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
      (extChartAt 𝓘(ℂ, E) x₀).target :=
    contMDiffOn_iff_contDiffOn.mp (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hm : (m : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact (((hsm (e y) hy).contDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hy)).of_le hm).comp y
    ((e.toContinuousLinearMap.contDiff.restrict_scalars ℝ).contDiffAt.of_le hm)

omit [FiniteDimensional ℂ E] in
private lemma inChartAt_inv_of_inv (x₀ : M) {w : E} (hw : w ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    {α : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : ∀ v₁ v₂ : E, α.1 ((extChartAt 𝓘(ℝ, E) x₀).symm w) ![Complex.I • v₁, Complex.I • v₂] =
      α.1 ((extChartAt 𝓘(ℝ, E) x₀).symm w) ![v₁, v₂]) (a b : E) :
    RoughForm.inChartAt α.1 x₀ w ![Complex.I • a, Complex.I • b] =
      RoughForm.inChartAt α.1 x₀ w ![a, b] := by
  rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply]
  let L : E →L[ℝ] E :=
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) w
  have hsmul (u : E) : L (Complex.I • u) = Complex.I • L u :=
    mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hw Complex.I u
  have hp1 : (fun i : Fin 2 ↦ L (![Complex.I • a, Complex.I • b] i)) =
      ![Complex.I • L a, Complex.I • L b] := by
    ext k; fin_cases k <;> exact hsmul _
  have hp2 : (fun i : Fin 2 ↦ L (![a, b] i)) = ![L a, L b] := by
    ext k; fin_cases k <;> rfl
  change α.1 ((extChartAt 𝓘(ℝ, E) x₀).symm w)
      (fun i : Fin 2 ↦ L (![Complex.I • a, Complex.I • b] i)) =
    α.1 ((extChartAt 𝓘(ℝ, E) x₀).symm w) (fun i : Fin 2 ↦ L (![a, b] i))
  rw [hp1, hp2]; exact hinv (L a) (L b)

/-- For any two Kähler forms `σ, τ` at `x`, `det H_τ(x) = maRatio hσ τ hn x * det H_σ(x)`. -/
private lemma det_hermMatOfForm_eq_maRatio_mul {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    (hn : Module.finrank ℂ E = n) (x : M) :
    (hermMatOfForm e (τ.1 x)).det =
      (SmoothTwoForm.IsKahler.maRatio hσ τ hn x : ℂ) * (hermMatOfForm e (σ.1 x)).det := by
  obtain ⟨Q, lam, hlam, hQA, hQB⟩ :=
    exists_simultaneous_diag_posDef (isKahler_posDef_at e hσ x) (isKahler_posDef_at e hτ x)
  have hQ_det : Q.det ≠ 0 := by
    have h1 := congrArg Matrix.det hQA; simp only [Matrix.det_mul, Matrix.det_one] at h1
    exact fun h0 ↦ one_ne_zero (by rw [← h1, h0, mul_zero])
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_det
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k ↦ ((Real.sqrt (lam k) : ℝ) : ℂ)
  let M_T : Matrix (Fin n) (Fin n) ℂ := Q * D * Q⁻¹
  let T_C : E →L[ℂ] E :=
    e.toContinuousLinearMap.comp ((M_T.mulVecLin.toContinuousLinearMap).comp
      e.symm.toContinuousLinearMap)
  let σx : E [⋀^Fin 2]→L[ℝ] ℝ := σ.1 x
  let τx : E [⋀^Fin 2]→L[ℝ] ℝ := τ.1 x
  have hT_pull : τx = σx.compContinuousLinearMap (T_C.restrictScalars ℝ) := by
    have hmat_eq : hermMatOfForm e (σx.compContinuousLinearMap (T_C.restrictScalars ℝ)) =
        hermMatOfForm e τx := by
      have hC := hermMatOfForm_comp_complexLinear e (α := σx) (isKahler_inv_at hσ x) T_C
      have hC_eq : (fun p q ↦ e.symm (T_C (e (eVec q))) p) = M_T := by
        ext p q; simp [T_C, eVec_def]
      dsimp only at hC; rw [hC_eq] at hC; rw [hC]
      have hDQ : Dᴴ * D = Matrix.diagonal (fun k ↦ (lam k : ℂ)) := by
        ext i j; by_cases hij : i = j
        · subst hij; rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
          simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (hlam i).le]
        · rw [Matrix.mul_apply, Matrix.diagonal_apply_ne _ hij]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hki : k = i <;> by_cases hkj : k = j <;>
            simp [D, Matrix.conjTranspose_apply, hki, hkj, hij, Ne.symm hij]
      have hQinvH : (Q⁻¹)ᴴ * Qᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hQ_unit, Matrix.conjTranspose_one]
      have h1 : M_Tᴴ * hermMatOfForm e σx * M_T =
          (Q⁻¹)ᴴ * (Dᴴ * (Qᴴ * hermMatOfForm e σx * Q) * D) * Q⁻¹ := by
        simp only [M_T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1, hQA, Matrix.mul_one, hDQ, ← hQB]
      calc (Q⁻¹)ᴴ * (Qᴴ * hermMatOfForm e τx * Q) * Q⁻¹
          = ((Q⁻¹)ᴴ * Qᴴ) * hermMatOfForm e τx * (Q * Q⁻¹) := by simp [Matrix.mul_assoc]
        _ = hermMatOfForm e τx := by
            rw [hQinvH, Matrix.mul_nonsing_inv _ hQ_unit, Matrix.one_mul, Matrix.mul_one]
    ext v
    have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv]
    have hinv_T : ∀ a b : E,
        σx.compContinuousLinearMap (T_C.restrictScalars ℝ) ![Complex.I • a, Complex.I • b] =
          σx.compContinuousLinearMap (T_C.restrictScalars ℝ) ![a, b] := fun a b ↦ by
      have hp1 : ((T_C.restrictScalars ℝ) ∘ ![Complex.I • a, Complex.I • b]) =
          ![Complex.I • T_C a, Complex.I • T_C b] := by
        ext k; fin_cases k <;> exact map_smul T_C _ _
      have hp2 : ((T_C.restrictScalars ℝ) ∘ ![a, b]) = ![T_C a, T_C b] := by
        ext k; fin_cases k <;> rfl
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, hp1, hp2]
      exact isKahler_inv_at hσ x (T_C a) (T_C b)
    have h1 := hermMatOfForm_eval e (α := τx) (isKahler_inv_at hτ x) (e.symm (v 0)) (e.symm (v 1))
    have h2 := hermMatOfForm_eval e hinv_T (e.symm (v 0)) (e.symm (v 1))
    rw [hmat_eq, e.apply_symm_apply, e.apply_symm_apply] at h2
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    have him := congrArg Complex.im (h1.symm.trans h2)
    simpa using him
  have hwedge : (τ.wedgePow n).1 x =
      ((T_C.restrictScalars ℝ).toLinearMap.det) • (σ.wedgePow n).1 x := by
    have hw : (τx.wedgePow n) =
        (σx.wedgePow n).compContinuousLinearMap (T_C.restrictScalars ℝ) := by
      rw [hT_pull, ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap]
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have hnR : Module.finrank ℝ E = 2 * n :=
      (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
    let b : Module.Basis (Fin (2 * n)) ℝ E := (Module.finBasis ℝ E).reindex (finCongr hnR)
    let ωσ : E [⋀^Fin (2 * n)]→L[ℝ] ℝ := σx.wedgePow n
    have hsm := ωσ.toAlternatingMap.eq_smul_basis_det b
    ext w
    have hw' := congrArg (fun η : E [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ η w) hw
    have hτw : ((τ.wedgePow n).1 x) w = (τx.wedgePow n) w := by
      simp only [SmoothForm.wedgePow_apply]; rfl
    have hσw : ((σ.wedgePow n).1 x) w = ωσ w := by
      simp only [SmoothForm.wedgePow_apply]; rfl
    rw [hτw, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hσw, hw']
    change ωσ.toAlternatingMap ((T_C.restrictScalars ℝ) ∘ w) =
      (T_C.restrictScalars ℝ).toLinearMap.det * ωσ.toAlternatingMap w
    rw [congrArg (fun f : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ f ((T_C.restrictScalars ℝ) ∘ w)) hsm,
      congrArg (fun f : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ f w) hsm]
    have hdet : b.det ((T_C.restrictScalars ℝ) ∘ w) =
        (T_C.restrictScalars ℝ).toLinearMap.det * b.det w := by
      change b.det ((T_C.restrictScalars ℝ).toLinearMap ∘ w) = _; exact b.det_comp _ _
    change ωσ.toAlternatingMap b * b.det ((T_C.restrictScalars ℝ) ∘ w) =
      (T_C.restrictScalars ℝ).toLinearMap.det * (ωσ.toAlternatingMap b * b.det w)
    rw [hdet]; ring
  have hdet_T : (T_C.restrictScalars ℝ).toLinearMap.det = ∏ k : Fin n, lam k := by
    have hT_det : T_C.toLinearMap.det = ∏ k : Fin n, ((Real.sqrt (lam k) : ℝ) : ℂ) := by
      have hconj : T_C.toLinearMap =
          e.toLinearEquiv.toLinearMap ∘ₗ M_T.mulVecLin ∘ₗ e.toLinearEquiv.symm.toLinearMap := by
        ext v; rfl
      rw [hconj, LinearMap.det_conj M_T.mulVecLin e.toLinearEquiv]
      change LinearMap.det (Matrix.toLin' M_T) = _
      rw [LinearMap.det_toLin', Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
        mul_comm (Q.det * D.det), ← mul_assoc, Ring.inverse_mul_cancel _ hQ_unit, one_mul,
        Matrix.det_diagonal]
    change (T_C.toLinearMap.restrictScalars ℝ).det = _
    rw [LinearMap.det_restrictScalars_eq_normSq, hT_det, map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hlam k).le]
  have hma_eq : SmoothTwoForm.IsKahler.maRatio hσ τ hn x = ∏ k : Fin n, lam k := by
    classical
    let f : M → ℝ := fun y ↦
      if y = x then ∏ k : Fin n, lam k else SmoothTwoForm.IsKahler.maRatio hσ τ hn y
    have hf : ∀ y, (τ.wedgePow n).1 y = f y • (σ.wedgePow n).1 y := fun y ↦ by
      by_cases hy : y = x
      · subst hy; simp only [f, ↓reduceIte, ← hdet_T]; exact hwedge
      · simp only [f, hy, ↓reduceIte]
        exact SmoothTwoForm.IsKahler.wedgePow_eq_maRatio_smul hσ τ hn y
    simpa [f] using SmoothTwoForm.IsKahler.maRatio_eq_of_wedgePow_eq hσ hn hf x
  have hdet_ratio : (Qᴴ * hermMatOfForm e (τ.1 x) * Q).det =
      (∏ k : Fin n, (lam k : ℂ)) * (Qᴴ * hermMatOfForm e (σ.1 x) * Q).det := by
    rw [hQA, hQB, Matrix.det_diagonal, Matrix.det_one, mul_one]
  simp only [Matrix.det_mul] at hdet_ratio
  have hQHQ_ne : Qᴴ.det * Q.det ≠ 0 :=
    mul_ne_zero (by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hQ_det) hQ_det
  rw [hma_eq, show ((∏ k : Fin n, lam k : ℝ) : ℂ) = ∏ k : Fin n, (lam k : ℂ) by push_cast; rfl]
  exact mul_left_cancel₀ hQHQ_ne (by linear_combination hdet_ratio)

omit [FiniteDimensional ℂ E] in
/-- Chart-to-intrinsic bridge: `RoughForm.inChartAt α.1 x₀ w` equals pullback by the complex-linear
differential `L_C` of `(extChartAt 𝓘(ℂ, E) x₀).symm`, and `chartHermMat` conjugates by an
invertible matrix `C` simultaneously for all `J`-invariant `2`-forms `α`. -/
private lemma chartHermMat_eq_conj_hermMatOfForm {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    (x₀ : M) {y : Fin n → ℂ} (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    ∃ C : Matrix (Fin n) (Fin n) ℂ, C.det ≠ 0 ∧
      ∀ α : SmoothTwoForm 𝓘(ℝ, E) M,
        (∀ v w : E, α.1 ((extChartAt 𝓘(ℂ, E) x₀).symm (e y)) ![Complex.I • v, Complex.I • w] =
          α.1 ((extChartAt 𝓘(ℂ, E) x₀).symm (e y)) ![v, w]) →
        chartHermMat e α x₀ y =
          Cᴴ * hermMatOfForm e (α.1 ((extChartAt 𝓘(ℂ, E) x₀).symm (e y))) * C := by
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := isOpen_extChartAt_target x₀
  have hx : (extChartAt 𝓘(ℝ, E) x₀).symm (e y) ∈ (extChartAt 𝓘(ℝ, E) x₀).source :=
    (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  let L_R : E →L[ℝ] E :=
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (e y)
  let L_C : E →L[ℂ] E :=
    { toLinearMap :=
        { toFun := L_R
          map_add' := L_R.map_add
          map_smul' := fun c v ↦
            mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hy c v }
      cont := L_R.continuous }
  have hL_inj : Function.Injective L_C := by
    let L_inv : E →L[ℝ] E :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm (e y))
    have hsm_symm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (e y) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀ (e y) hy).contMDiffAt
        (hopen.mem_nhds hy)).mdifferentiableAt (by simp)
    have hx' : (extChartAt 𝓘(ℝ, E) x₀).symm (e y) ∈ (chartAt E x₀).source := by
      simpa [extChartAt_source] using hx
    have hsm_fwd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
        ((extChartAt 𝓘(ℝ, E) x₀).symm (e y)) :=
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀) _ hx').contMDiffAt
        ((chartAt E x₀).open_source.mem_nhds hx')).mdifferentiableAt (by simp)
    have hleft : (fun z ↦ (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm z)) =ᶠ[𝓝 (e y)]
        id := Filter.Eventually.mono (hopen.mem_nhds hy) fun z hz ↦
          (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
    have hcomp : L_inv.comp L_R = ContinuousLinearMap.id ℝ E := by
      have hL_eq : L_R = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (e y) := by
        dsimp only [L_R]; rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
      have hderiv_id : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
          (fun z ↦ (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm z)) (e y)
          (ContinuousLinearMap.id ℝ E) :=
        (hasMFDerivAt_id (I := 𝓘(ℝ, E)) (e y)).congr_of_eventuallyEq hleft
      have hderiv_comp : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
          (fun z ↦ (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm z)) (e y)
          (L_inv.comp L_R) := by
        rw [hL_eq]; exact hsm_fwd.hasMFDerivAt.comp (e y) hsm_symm.hasMFDerivAt
      exact hderiv_comp.mfderiv.symm.trans hderiv_id.mfderiv
    intro a b hab
    have h1 := congrArg L_inv hab
    have ha := congrArg (fun T : E →L[ℝ] E ↦ T a) hcomp
    have hb := congrArg (fun T : E →L[ℝ] E ↦ T b) hcomp
    simpa [L_C] using ha.symm.trans (h1.trans hb)
  let C : Matrix (Fin n) (Fin n) ℂ := fun p q ↦ e.symm (L_C (e (eVec q))) p
  have hC_det : C.det ≠ 0 := by
    have hmat (v : Fin n → ℂ) : C *ᵥ v = e.symm (L_C (e v)) := by
      have hv : v = ∑ q : Fin n, v q • eVec q := by
        ext k; simp [Finset.sum_apply, eVec_def, Pi.single_apply]
      ext p; conv_rhs => rw [hv, map_sum, map_sum, map_sum]
      simp [C, Matrix.mulVec, dotProduct, mul_comm]
    have hinj : Function.Injective (Matrix.toLin' C) := by
      intro u v huv
      have h1 : e.symm (L_C (e u)) = e.symm (L_C (e v)) := by
        rw [← hmat u, ← hmat v]; exact huv
      exact e.injective (hL_inj (e.symm.injective h1))
    have hbij : Function.Bijective (Matrix.toLin' C) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eC := LinearEquiv.ofBijective (Matrix.toLin' C) hbij
    have h1 : (eC.symm.toLinearMap ∘ₗ Matrix.toLin' C).det = 1 := by
      have : eC.symm.toLinearMap ∘ₗ Matrix.toLin' C = LinearMap.id :=
        LinearMap.ext fun v ↦ eC.symm_apply_apply v
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, LinearMap.det_toLin'] at h1
    exact fun h0 ↦ one_ne_zero (by rw [← h1, h0, mul_zero])
  refine ⟨C, hC_det, fun α hinv ↦ ?_⟩
  let αx : E [⋀^Fin 2]→L[ℝ] ℝ := α.1 ((extChartAt 𝓘(ℂ, E) x₀).symm (e y))
  have hchart_eq : RoughForm.inChartAt α.1 x₀ (e y) =
      αx.compContinuousLinearMap (L_C.restrictScalars ℝ) := by
    ext v; rw [RoughForm.inChartAt_apply]; rfl
  rw [chartHermMat, hchart_eq]
  exact hermMatOfForm_comp_complexLinear e (α := αx) hinv L_C

omit [FiniteDimensional ℂ E] in
/-- In any holomorphic chart, `chartHermMat e (realIDelDelBar E φ) x₀ y` equals the Levi matrix
whenever `realIDelDelBar E φ` is `J`-invariant at the image point. -/
private lemma chartHermMat_realIDelDelBar {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) {y : Fin n → ℂ}
    (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target)
    (hinv : ∀ v w : E,
      (realIDelDelBar E φ).1 ((extChartAt 𝓘(ℂ, E) x₀).symm (e y)) ![Complex.I • v, Complex.I • w] =
        (realIDelDelBar E φ).1 ((extChartAt 𝓘(ℂ, E) x₀).symm (e y)) ![v, w]) :
    chartHermMat e (realIDelDelBar E φ) x₀ y =
      leviMat (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y := by
  have hopen : IsOpen (extChartAt 𝓘(ℂ, E) x₀).target := isOpen_extChartAt_target x₀
  have hψ_c2 : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (e y) := by
    have hsm : ContDiffOn ℝ ∞ (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
        (extChartAt 𝓘(ℂ, E) x₀).target :=
      contMDiffOn_iff_contDiffOn.mp (φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
    exact ((hsm (e y) hy).contDiffAt (hopen.mem_nhds hy)).of_le (by simp)
  have hψe_c2 : ContDiffAt ℝ 2 (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y :=
    contDiffAt_comp_chartSymm e φ x₀ hy 2
  obtain ⟨C, _, hC⟩ := chartHermMat_eq_conj_hermMatOfForm e x₀ hy
  have hchart_herm : (chartHermMat e (realIDelDelBar E φ) x₀ y).IsHermitian := by
    rw [hC (realIDelDelBar E φ) hinv]
    have hH := (hermMatOfForm_isHermitian e hinv).eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
  refine eq_of_hermitian_quad_re_eq hchart_herm (isHermitian_leviMat hψe_c2) fun v ↦ ?_
  have hchart_inv : ∀ a b : E,
      RoughForm.inChartAt (realIDelDelBar E φ).1 x₀ (e y) ![Complex.I • a, Complex.I • b] =
        RoughForm.inChartAt (realIDelDelBar E φ).1 x₀ (e y) ![a, b] :=
    inChartAt_inv_of_inv x₀ hy hinv
  have h1 := congrArg Complex.re (hermMatOfForm_eval e hchart_inv v v)
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.add_re,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, add_zero] at h1
  have h2 := inChartAt_realIDelDelBar_apply_I_smul φ x₀ hy (e v)
  have h3 : leviForm (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y v v =
      leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (e y) (e v) (e v) := by
    have hc := leviForm_comp_apply (f := φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
      (g := e.toContinuousLinearMap) hψ_c2
      (e.toContinuousLinearMap.contDiff.contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞)) v v
    rw [ContinuousLinearMap.fderiv] at hc
    exact hc
  have h4 : (star v ⬝ᵥ (leviMat (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y *ᵥ v)).re =
      (leviForm (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y v v).re := by
    have hv : v = ∑ i : Fin n, v i • eVec i := by
      ext k; simp [Finset.sum_apply, eVec_def, Pi.single_apply]
    have hL : leviForm (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y v v =
        star v ⬝ᵥ (leviMat (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y *ᵥ v) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_sum, LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      simp only [Complex.star_def, leviMat_def]; ring
    rw [hL]
  dsimp only [chartHermMat]
  rw [h4, h3]; linarith

omit [FiniteDimensional ℂ E] in
private lemma realIDelDelBar_inv_at (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    ∀ v w : E, (realIDelDelBar E f).1 x ![Complex.I • v, Complex.I • w] =
      (realIDelDelBar E f).1 x ![v, w] :=
  invariant_eval_at (invariant_realIDelDelBar f) x

private lemma chartHermMat_posDef {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα : α.IsKahlerForm E) (x₀ : M) {y : Fin n → ℂ}
    (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) : (chartHermMat e α x₀ y).PosDef := by
  obtain ⟨C, hC_det, hC⟩ := chartHermMat_eq_conj_hermMatOfForm e x₀ hy
  have hpos := isKahler_posDef_at e hα ((extChartAt 𝓘(ℂ, E) x₀).symm (e y))
  rw [hC α (isKahler_inv_at hα _), Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hpos.1.eq, Matrix.mul_assoc], fun v hv ↦ ?_⟩
  rw [← quad_mulVec]
  exact hpos.dotProduct_mulVec_pos fun h0 ↦ hv (by
    have h1 := congrArg (C⁻¹ *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC_det),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1)

/-- `kahlerTrace e σ τ` agrees with the chart trace on the chart target for `J`-invariant `τ`. -/
private lemma kahlerTrace_eq_chart_of_inv {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hτ : ∀ x : M, ∀ v w : E, τ.1 x ![Complex.I • v, Complex.I • w] = τ.1 x ![v, w])
    (x₀ : M) {y : Fin n → ℂ} (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    kahlerTrace e σ τ ((extChartAt 𝓘(ℂ, E) x₀).symm (e y)) =
      ((chartHermMat e σ x₀ y)⁻¹ * chartHermMat e τ x₀ y).trace.re := by
  obtain ⟨C, hC_det, hC⟩ := chartHermMat_eq_conj_hermMatOfForm e x₀ hy
  let x := (extChartAt 𝓘(ℂ, E) x₀).symm (e y)
  rw [hC σ (isKahler_inv_at hσ x), hC τ (hτ x), kahlerTrace]
  exact (congrArg Complex.re
    (trace_conj_inv_mul hC_det (det_ne_zero_of_posDef (isKahler_posDef_at e hσ x)))).symm

private lemma kahlerTrace_eq_chart {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    (x₀ : M) {y : Fin n → ℂ} (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    kahlerTrace e σ τ ((extChartAt 𝓘(ℂ, E) x₀).symm (e y)) =
      ((chartHermMat e σ x₀ y)⁻¹ * chartHermMat e τ x₀ y).trace.re :=
  kahlerTrace_eq_chart_of_inv e hσ (isKahler_inv_at hτ) x₀ hy

omit [FiniteDimensional ℂ E] in
/-- Smoothness of `chartHermMat e α x₀` entries on the preimage of the chart target. -/
private lemma contDiffAt_chartHermMat_entry {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (x₀ : M) {y : Fin n → ℂ}
    (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun z ↦ chartHermMat e α x₀ z i j) y := by
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := isOpen_extChartAt_target x₀
  have hsm : ContDiffOn ℝ ∞ (RoughForm.inChartAt α.1 x₀) (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa only [hopen.interior_eq] using α.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
  have hcomp : ContDiffAt ℝ ∞ (fun z ↦ RoughForm.inChartAt α.1 x₀ (e z)) y :=
    ((hsm (e y) hy).contDiffAt (hopen.mem_nhds hy)).comp y
      (e.toContinuousLinearMap.contDiff.restrict_scalars ℝ).contDiffAt
  have h1 : ContDiffAt ℝ ∞
      (fun z ↦ (RoughForm.inChartAt α.1 x₀ (e z) ![e (eVec i), Complex.I • e (eVec j)] : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y
      ((evalAlt2 ![e (eVec i), Complex.I • e (eVec j)]).contDiff.contDiffAt.comp y hcomp)
  have h2 : ContDiffAt ℝ ∞
      (fun z ↦ (RoughForm.inChartAt α.1 x₀ (e z) ![e (eVec i), e (eVec j)] : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y
      ((evalAlt2 ![e (eVec i), e (eVec j)]).contDiff.contDiffAt.comp y hcomp)
  exact contDiffAt_const.mul (h1.add (contDiffAt_const.mul h2))

private lemma continuous_kahlerTrace {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hτ : ∀ x : M, ∀ v w : E, τ.1 x ![Complex.I • v, Complex.I • w] = τ.1 x ![v, w]) :
    Continuous (kahlerTrace e σ τ) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  let φ_ch : M → Fin n → ℂ := fun x ↦ e.symm (extChartAt 𝓘(ℂ, E) x₀ x)
  have hφ_cont : ContinuousAt φ_ch x₀ :=
    e.symm.continuous.continuousAt.comp (continuousAt_extChartAt x₀)
  have hy0 : e (φ_ch x₀) ∈ (extChartAt 𝓘(ℂ, E) x₀).target := by simp [φ_ch]
  have hσ_c2 (i j : Fin n) : ContDiffAt ℝ 2 (fun z ↦ chartHermMat e σ x₀ z i j) (φ_ch x₀) :=
    (contDiffAt_chartHermMat_entry e σ x₀ hy0 i j).of_le (by simp)
  have hτ_c2 (i j : Fin n) : ContDiffAt ℝ 2 (fun z ↦ chartHermMat e τ x₀ z i j) (φ_ch x₀) :=
    (contDiffAt_chartHermMat_entry e τ x₀ hy0 i j).of_le (by simp)
  obtain ⟨C, hC_det, hC⟩ := chartHermMat_eq_conj_hermMatOfForm e x₀ hy0
  have hdet_ne : (chartHermMat e σ x₀ (φ_ch x₀)).det ≠ 0 := by
    have hx0 : (extChartAt 𝓘(ℂ, E) x₀).symm (e (φ_ch x₀)) = x₀ := by simp [φ_ch]
    rw [hC σ (by rw [hx0]; exact isKahler_inv_at hσ x₀), hx0, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_conjTranspose]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hC_det)
      (det_ne_zero_of_posDef (isKahler_posDef_at e hσ x₀))) hC_det
  have hinv_c2 := contDiffAt_matrix_inv_entry hσ_c2 hdet_ne
  have htr_cont : ContinuousAt
      (fun z ↦ ((chartHermMat e σ x₀ z)⁻¹ * chartHermMat e τ x₀ z).trace.re) (φ_ch x₀) := by
    have heq_tr : (fun z ↦ ((chartHermMat e σ x₀ z)⁻¹ * chartHermMat e τ x₀ z).trace.re) =
        fun z ↦ (∑ a : Fin n, ∑ b : Fin n,
          (chartHermMat e σ x₀ z)⁻¹ a b * chartHermMat e τ x₀ z b a).re := by
      funext z; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [heq_tr]
    exact Complex.reCLM.continuous.continuousAt.comp
      (ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦
        (hinv_c2 a b).mul (hτ_c2 b a)).continuousAt
  have heq : kahlerTrace e σ τ =ᶠ[𝓝 x₀]
      fun x ↦ ((chartHermMat e σ x₀ (φ_ch x))⁻¹ * chartHermMat e τ x₀ (φ_ch x)).trace.re := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℂ, E)) x₀).mem_nhds
      (mem_extChartAt_source (I := 𝓘(ℂ, E)) x₀)] with x hx
    have hy : e (φ_ch x) ∈ (extChartAt 𝓘(ℂ, E) x₀).target := by
      simpa [φ_ch] using (extChartAt 𝓘(ℂ, E) x₀).map_source hx
    have hx' : (extChartAt 𝓘(ℂ, E) x₀).symm (e (φ_ch x)) = x := by
      simpa [φ_ch] using (extChartAt 𝓘(ℂ, E) x₀).left_inv hx
    have h1 := kahlerTrace_eq_chart_of_inv e hσ hτ x₀ hy
    rwa [hx'] at h1
  exact (htr_cont.comp hφ_cont).congr heq.symm

/-- `kahlerTrace e σ τ` is continuous on `M` and strictly positive when `0 < n`. -/
private lemma continuous_and_pos_kahlerTrace {n : ℕ} (hn0 : 0 < n) (e : (Fin n → ℂ) ≃L[ℂ] E)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) :
    Continuous (kahlerTrace e σ τ) ∧ ∀ x : M, 0 < kahlerTrace e σ τ x :=
  ⟨continuous_kahlerTrace e hσ (isKahler_inv_at hτ), fun x ↦ by
    obtain ⟨Q, lam, hlam, hQA, hQB⟩ :=
      exists_simultaneous_diag_posDef (isKahler_posDef_at e hσ x) (isKahler_posDef_at e hτ x)
    rw [kahlerTrace_eq_sum_of_sim_diag e hQA hQB]
    exact Finset.sum_pos (fun i _ ↦ hlam i) ⟨⟨0, hn0⟩, Finset.mem_univ _⟩⟩

omit [FiniteDimensional ℂ E] in
private lemma chartHerm_eq_two_smul_transpose {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (x₀ : M) {y : Fin n → ℂ}
    (hy : b.equivFun.symm.toContinuousLinearEquiv y ∈ (extChartAt 𝓘(ℂ, E) x₀).target)
    (hinv : ∀ v w : E,
      α.1 ((extChartAt 𝓘(ℂ, E) x₀).symm (b.equivFun.symm.toContinuousLinearEquiv y))
          ![Complex.I • v, Complex.I • w] =
        α.1 ((extChartAt 𝓘(ℂ, E) x₀).symm (b.equivFun.symm.toContinuousLinearEquiv y)) ![v, w]) :
    let e : (Fin n → ℂ) ≃L[ℂ] E := b.equivFun.symm.toContinuousLinearEquiv
    chartHerm b α x₀ (e y) = (2 : ℂ) • (chartHermMat e α x₀ y)ᵀ := by
  intro e
  have he_eVec (i : Fin n) : e (eVec i) = b i := by
    have h1 : b.equivFun (b i) = eVec i := by ext j; simp [Pi.single_apply, eq_comm]
    rw [← h1]; exact b.equivFun.symm_apply_apply (b i)
  have hchart_inv := inChartAt_inv_of_inv x₀ hy hinv
  ext i j
  simp only [chartHerm_apply, Matrix.smul_apply, Matrix.transpose_apply, chartHermMat,
    hermMatOfForm, smul_eq_mul, he_eVec]
  rw [form_I_symm hchart_inv (b j) (b i), form_swap _ (b i) (b j), Complex.ofReal_neg]
  ring

private lemma kahlerLaplacian_eq_two_mul_chart_trace {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) {y : Fin n → ℂ}
    (hy : b.equivFun.symm.toContinuousLinearEquiv y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    let e : (Fin n → ℂ) ≃L[ℂ] E := b.equivFun.symm.toContinuousLinearEquiv
    hσ.kahlerLaplacian f ((extChartAt 𝓘(ℂ, E) x₀).symm (e y)) =
      2 * ((chartHermMat e σ x₀ y)⁻¹ *
        chartHermMat e (realIDelDelBar E f) x₀ y).trace.re := by
  intro e
  let x := (extChartAt 𝓘(ℂ, E) x₀).symm (e y)
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  have hxy : extChartAt 𝓘(ℝ, E) x₀ x = e y := (extChartAt 𝓘(ℝ, E) x₀).right_inv hy
  have hlap := hσ.kahlerLaplacian_eq_two_mul_trace b f x₀ hx
  dsimp only at hlap; rw [hxy] at hlap
  rw [hlap, chartHerm_eq_two_smul_transpose b σ x₀ hy (isKahler_inv_at hσ x),
    chartHerm_eq_two_smul_transpose b (realIDelDelBar E f) x₀ hy (realIDelDelBar_inv_at f x)]
  obtain ⟨C, hC_det, hC⟩ := chartHermMat_eq_conj_hermMatOfForm e x₀ hy
  have hA_det : (chartHermMat e σ x₀ y).det ≠ 0 := by
    rw [hC σ (isKahler_inv_at hσ x), Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hC_det)
      (det_ne_zero_of_posDef (isKahler_posDef_at e hσ x))) hC_det
  have hinv_eq : ((2 : ℂ) • (chartHermMat e σ x₀ y)ᵀ)⁻¹ =
      (2 : ℂ)⁻¹ • ((chartHermMat e σ x₀ y)⁻¹)ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul,
      ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA_det),
      Matrix.transpose_one]
  rw [hinv_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ (two_ne_zero' ℂ),
    one_smul, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

private lemma kahlerLaplacian_eq_two_mul_chart_levi_trace {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) {y : Fin n → ℂ}
    (hy : b.equivFun.symm.toContinuousLinearEquiv y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    let e : (Fin n → ℂ) ≃L[ℂ] E := b.equivFun.symm.toContinuousLinearEquiv
    hσ.kahlerLaplacian f ((extChartAt 𝓘(ℂ, E) x₀).symm (e y)) =
      2 * ((chartHermMat e σ x₀ y)⁻¹ *
        leviMat (fun z ↦ f ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y).trace.re := by
  intro e
  rw [kahlerLaplacian_eq_two_mul_chart_trace b hσ f x₀ hy,
    chartHermMat_realIDelDelBar e f x₀ hy (realIDelDelBar_inv_at f _)]

private lemma continuous_kahlerLaplacian {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    Continuous (hσ.kahlerLaplacian F) := by
  let e : (Fin n → ℂ) ≃L[ℂ] E := b.equivFun.symm.toContinuousLinearEquiv
  have heq : hσ.kahlerLaplacian F = fun x ↦ 2 * kahlerTrace e σ (realIDelDelBar E F) x := by
    funext x
    have hy : e (e.symm (extChartAt 𝓘(ℂ, E) x x)) ∈ (extChartAt 𝓘(ℂ, E) x).target := by simp
    have hx' : (extChartAt 𝓘(ℂ, E) x).symm (e (e.symm (extChartAt 𝓘(ℂ, E) x x))) = x := by simp
    have h1 := kahlerLaplacian_eq_two_mul_chart_trace b hσ F x hy
    have h2 := kahlerTrace_eq_chart_of_inv e hσ (realIDelDelBar_inv_at F) x hy
    dsimp only at h1; rw [hx'] at h1 h2
    exact h1.trans (congrArg (2 * ·) h2.symm)
  rw [heq]
  exact continuous_const.mul (continuous_kahlerTrace e hσ (realIDelDelBar_inv_at F))

private lemma kahlerLaplacian_smul_add_const {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (t c : ℝ) (x : M) :
    hσ.kahlerLaplacian (⇑(t • F + (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯))) x =
      t * hσ.kahlerLaplacian F x := by
  let fc : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ContMDiffMap.const c
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
  change hσ.kahlerLaplacian (⇑(t • F + fc)) x = _
  rw [hσ.kahlerLaplacian_eq_two_mul_trace b (t • F + fc) x hx,
    hσ.kahlerLaplacian_eq_two_mul_trace b F x hx]
  have hdd : realIDelDelBar E (t • F + fc) = t • realIDelDelBar E F := by
    rw [map_add, map_smul, realIDelDelBar_const, add_zero]
  have hch : chartHerm b (t • realIDelDelBar E F) x (extChartAt 𝓘(ℝ, E) x x) =
      (t : ℂ) • chartHerm b (realIDelDelBar E F) x (extChartAt 𝓘(ℝ, E) x x) := by
    ext i j
    simp only [chartHerm_apply, Matrix.smul_apply, smul_eq_mul, RoughForm.inChartAt_apply]
    change (((t • (realIDelDelBar E F).1 _) _) : ℂ) -
        Complex.I * (((t • (realIDelDelBar E F).1 _) _) : ℂ) = _
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hdd, hch, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

end ManifoldBridge

/-! ### Part 5: Yau's Global $C^2$ Laplacian Estimate on Compact Kähler Manifolds -/

public section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Yau's 1978 $C^2$ Laplacian / Metric Equivalence Estimate** for complex Monge–Ampère
equations on a compact Kähler manifold `(M, σ)`:

Given a smooth background Kähler form `σ` and real bounds `M_osc`, `M_F`, and `M_lap`, there exist
uniform positive constants `c₀, C₀ > 0` (depending only on `(M, σ, M_osc, M_F, M_lap)`) such that
every pair of smooth functions `f, φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` with
`σ + realIDelDelBar E φ` Kähler solving
`hσ.maRatio (σ + realIDelDelBar E φ) hn x = Real.exp (f x)` under the oscillation bound
`|φ x - φ y| ≤ M_osc`, supremum bound `|f x| ≤ M_F`, and Laplacian lower bound
`-M_lap ≤ hσ.kahlerLaplacian f x` enjoys the uniform metric equivalence
`c₀ * σ(v, J v) ≤ (σ + realIDelDelBar E φ)(v, J v) ≤ C₀ * σ(v, J v)` on the entire tangent
bundle `TM`. -/
theorem exists_c2_metric_bounds_of_maRatio_eq_exp [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    (M_osc M_F M_lap : ℝ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      ∀ (f φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        (σ + realIDelDelBar E φ).IsKahlerForm E →
        (∀ x, hσ.maRatio (σ + realIDelDelBar E φ) hn x = Real.exp (f x)) →
        (∀ x y, |φ x - φ y| ≤ M_osc) →
        (∀ x, |f x| ≤ M_F) →
        (∀ x, -M_lap ≤ hσ.kahlerLaplacian f x) →
        ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x,
          c₀ * (σ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v]) ≤
            (σ + realIDelDelBar E φ).1 x
              ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v] ∧
          (σ + realIDelDelBar E φ).1 x
              ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v] ≤
            C₀ * (σ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v]) := by
  by_cases hM_empty : IsEmpty M
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ _ _ _ _ _ x ↦ hM_empty.elim x⟩
  rw [not_isEmpty_iff] at hM_empty
  by_cases hn0 : n = 0
  · subst hn0
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun _ φ _ _ _ _ _ x v ↦ ?_⟩
    have hv : v = 0 := @Subsingleton.elim _ hsub v 0
    subst hv
    have h0 (α : SmoothTwoForm 𝓘(ℝ, E) M) :
        α.1 x ![0, SmoothAlmostComplexStructure.ofComplexManifold E M x 0] = 0 := by
      simpa using (α.1 x).map_coord_zero (0 : Fin 2)
        (m := ![0, SmoothAlmostComplexStructure.ofComplexManifold E M x 0]) rfl
    rw [h0, h0, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  -- Fix a global complex basis `b` and linear equivalence `e : (Fin n → ℂ) ≃L[ℂ] E`.
  let b : Module.Basis (Fin n) ℂ E := (Module.finBasis ℂ E).reindex (finCongr hn)
  let e : (Fin n → ℂ) ≃L[ℂ] E := b.equivFun.symm.toContinuousLinearEquiv
  -- Step 1: Construct a local compact-ball neighborhood around each `x₀ : M` with uniform bounds
  -- `(c_low, M₁, M₂)` for the background metric `σ`.
  have hlocal (x₀ : M) : ∃ (U : Set M) (r c_low M₁ M₂ : ℝ),
      x₀ ∈ U ∧ IsOpen U ∧ 0 < r ∧ 0 < c_low ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      U = (extChartAt 𝓘(ℂ, E) x₀).source ∩
        (extChartAt 𝓘(ℂ, E) x₀) ⁻¹' (e '' ball (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) r) ∧
      e '' closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) r ⊆ (extChartAt 𝓘(ℂ, E) x₀).target ∧
      (∀ z ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) r,
        (∀ v : Fin n → ℂ, c_low * ∑ j : Fin n, ‖v j‖ ^ 2 ≤
          (star v ⬝ᵥ (chartHermMat e σ x₀ z *ᵥ v)).re) ∧
        (∀ i j : Fin n, ‖fderiv ℝ (fun y ↦ chartHermMat e σ x₀ y i j) z‖ ≤ M₁) ∧
        (∀ i j : Fin n, ‖fderiv ℝ (fderiv ℝ (fun y ↦ chartHermMat e σ x₀ y i j)) z‖ ≤ M₂)) := by
    let z₀ : Fin n → ℂ := e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)
    have hz₀_mem : z₀ ∈ e ⁻¹' (extChartAt 𝓘(ℂ, E) x₀).target := by simp [z₀]
    have hpre_open : IsOpen (e ⁻¹' (extChartAt 𝓘(ℂ, E) x₀).target) :=
      (isOpen_extChartAt_target x₀).preimage e.continuous
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open z₀ hz₀_mem
    let r : ℝ := ε / 2
    have hr_pos : 0 < r := half_pos hε_pos
    have hcb_sub : closedBall z₀ r ⊆ e ⁻¹' (extChartAt 𝓘(ℂ, E) x₀).target :=
      (closedBall_subset_ball (show r < ε by dsimp [r]; linarith)).trans hball
    have hcb_comp : IsCompact (closedBall z₀ r) := isCompact_closedBall z₀ r
    have hcb_ne : (closedBall z₀ r).Nonempty := ⟨z₀, Metric.mem_closedBall_self hr_pos.le⟩
    -- Lower bound `c_low > 0` on compact `closedBall z₀ r × unitSphere`.
    let S_unit : Set (Fin n → ℂ) := {v | ∑ j : Fin n, ‖v j‖ ^ 2 = 1}
    have hS_comp : IsCompact S_unit := by
      have hclosed : IsClosed S_unit :=
        isClosed_eq (by fun_prop) continuous_const
      have hsub : S_unit ⊆ closedBall (0 : Fin n → ℂ) 1 := fun v hv ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        have hsq : ‖v j‖ ^ 2 ≤ 1 := by
          rw [← hv]; exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ j)
        nlinarith [norm_nonneg (v j)]
      exact (isCompact_closedBall (0 : Fin n → ℂ) 1).of_isClosed_subset hclosed hsub
    have hS_ne : S_unit.Nonempty := by
      refine ⟨eVec ⟨0, hn_pos⟩, ?_⟩
      simp [S_unit, eVec_def, Pi.single_apply, apply_ite]
    let qFun : (Fin n → ℂ) × (Fin n → ℂ) → ℝ :=
      fun p ↦ (star p.2 ⬝ᵥ (chartHermMat e σ x₀ p.1 *ᵥ p.2)).re
    have hq_cont : ContinuousOn qFun (closedBall z₀ r ×ˢ S_unit) := by
      intro p hp
      have hent (i j : Fin n) :
          ContinuousAt (fun q : (Fin n → ℂ) × (Fin n → ℂ) ↦ chartHermMat e σ x₀ q.1 i j) p :=
        (contDiffAt_chartHermMat_entry e σ x₀ (hcb_sub hp.1) i j).continuousAt.comp
          continuous_fst.continuousAt
      have hq_at : ContinuousAt qFun p := by
        dsimp only [qFun, dotProduct, Matrix.mulVec, Pi.star_apply]
        fun_prop
      exact hq_at.continuousWithinAt
    obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
      (hcb_comp.prod hS_comp).exists_isMinOn (hcb_ne.prod hS_ne) hq_cont
    have hc_pos : 0 < qFun p_min := by
      have hv_ne : p_min.2 ≠ 0 := fun h0 ↦ by have := hp_min_mem.2; simp [S_unit, h0] at this
      exact (Complex.pos_iff.mp
        ((chartHermMat_posDef e hσ x₀ (hcb_sub hp_min_mem.1)).dotProduct_mulVec_pos hv_ne)).1
    -- Uniform upper bounds `M₁, M₂` on compact `closedBall z₀ r`.
    have hM1_ex (i j : Fin n) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ closedBall z₀ r,
        ‖fderiv ℝ (fun y ↦ chartHermMat e σ x₀ y i j) z‖ ≤ B := by
      have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ (fun y ↦ chartHermMat e σ x₀ y i j) z‖)
          (closedBall z₀ r) := fun z hz ↦
        (((contDiffAt_chartHermMat_entry e σ x₀ (hcb_sub hz) i j).of_le
          (WithTop.coe_le_coe.mpr le_top : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞)).fderiv_right
          (m := 1) (by norm_num)).continuousAt.norm.continuousWithinAt
      obtain ⟨z_max, _, hz_max⟩ := hcb_comp.exists_isMaxOn hcb_ne hcont
      exact ⟨‖fderiv ℝ (fun y ↦ chartHermMat e σ x₀ y i j) z_max‖, norm_nonneg _,
        fun z hz ↦ hz_max hz⟩
    have hM2_ex (i j : Fin n) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ closedBall z₀ r,
        ‖fderiv ℝ (fderiv ℝ (fun y ↦ chartHermMat e σ x₀ y i j)) z‖ ≤ B := by
      have hcont : ContinuousOn
          (fun z ↦ ‖fderiv ℝ (fderiv ℝ (fun y ↦ chartHermMat e σ x₀ y i j)) z‖)
          (closedBall z₀ r) := fun z hz ↦
        ((((contDiffAt_chartHermMat_entry e σ x₀ (hcb_sub hz) i j).of_le
          (WithTop.coe_le_coe.mpr le_top : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)).fderiv_right
          (m := 2) (by norm_num)).fderiv_right (m := 1)
            (by norm_num)).continuousAt.norm.continuousWithinAt
      obtain ⟨z_max, _, hz_max⟩ := hcb_comp.exists_isMaxOn hcb_ne hcont
      exact ⟨‖fderiv ℝ (fderiv ℝ (fun y ↦ chartHermMat e σ x₀ y i j)) z_max‖,
        norm_nonneg (fderiv ℝ (fderiv ℝ (fun y ↦ chartHermMat e σ x₀ y i j)) z_max),
        fun z hz ↦ hz_max hz⟩
    choose B1 hB1_nn hB1 using hM1_ex
    choose B2 hB2_nn hB2 using hM2_ex
    let M₁ : ℝ := ∑ i : Fin n, ∑ j : Fin n, B1 i j
    let M₂ : ℝ := ∑ i : Fin n, ∑ j : Fin n, B2 i j
    let U : Set M := (extChartAt 𝓘(ℂ, E) x₀).source ∩
      (extChartAt 𝓘(ℂ, E) x₀) ⁻¹' (e '' ball z₀ r)
    have hU_open : IsOpen U := by
      have hball_open : IsOpen (e '' ball z₀ r) := e.toHomeomorph.isOpenMap _ Metric.isOpen_ball
      exact (continuousOn_extChartAt x₀).isOpen_inter_preimage
        (isOpen_extChartAt_source x₀) hball_open
    have hx₀_U : x₀ ∈ U :=
      ⟨mem_extChartAt_source x₀, ⟨z₀, Metric.mem_ball_self hr_pos, by simp [z₀]⟩⟩
    refine ⟨U, r, qFun p_min, M₁, M₂, hx₀_U, hU_open, hr_pos, hc_pos,
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB1_nn i j,
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB2_nn i j, rfl,
      fun y hy ↦ by rcases hy with ⟨z, hz, rfl⟩; exact hcb_sub hz, fun z hz ↦ ?_⟩
    refine ⟨fun v ↦ ?_, fun i j ↦ (hB1 i j z hz).trans ?_, fun i j ↦ (hB2 i j z hz).trans ?_⟩
    · by_cases hv : v = 0
      · subst hv; simp
      · have hnorm_pos : 0 < ∑ j : Fin n, ‖v j‖ ^ 2 := by
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
          exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
            (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ j))
        let s : ℝ := Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm_pos
        let w : Fin n → ℂ := ((s⁻¹ : ℝ) : ℂ) • v
        have hw_mem : w ∈ S_unit := by
          dsimp only [S_unit, w]
          have h1 : ∑ j : Fin n, ‖((s⁻¹ : ℝ) : ℂ) * v j‖ ^ 2 =
              (s ^ 2)⁻¹ * ∑ j : Fin n, ‖v j‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
              mul_pow, inv_pow]
          simpa [s, Real.sq_sqrt hnorm_pos.le, hnorm_pos.ne'] using h1
        have hmin : qFun p_min ≤ qFun (z, w) := hp_min ⟨hz, hw_mem⟩
        have hscale : qFun (z, w) = (s ^ 2)⁻¹ * (star v ⬝ᵥ (chartHermMat e σ x₀ z *ᵥ v)).re := by
          have hmul : star w ⬝ᵥ (chartHermMat e σ x₀ z *ᵥ w) =
              (((s ^ 2)⁻¹ : ℝ) : ℂ) * (star v ⬝ᵥ (chartHermMat e σ x₀ z *ᵥ v)) := by
            dsimp only [w]
            rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
            simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
            push_cast; ring
          dsimp only [qFun]; rw [hmul, Complex.re_ofReal_mul]
        rw [hscale, show s ^ 2 = ∑ j : Fin n, ‖v j‖ ^ 2 from Real.sq_sqrt hnorm_pos.le] at hmin
        have h2 := mul_le_mul_of_nonneg_right hmin hnorm_pos.le
        rwa [mul_right_comm, inv_mul_cancel₀ hnorm_pos.ne', one_mul] at h2
    · exact (Finset.single_le_sum (fun b _ ↦ hB1_nn i b) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hB1_nn a b)
          (Finset.mem_univ i))
    · exact (Finset.single_le_sum (fun b _ ↦ hB2_nn i b) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hB2_nn a b)
          (Finset.mem_univ i))
  -- Step 2: Extract a finite cover of compact `M` and define the uniform global constants.
  choose U r c_loc M1_loc M2_loc hxU hU_open hr_pos hc_loc hM1_loc hM2_loc
    hU_eq hcb_sub hbounds using hlocal
  obtain ⟨I, hI_cover⟩ := isCompact_univ.elim_nhds_subcover U fun x _ ↦ (hU_open x).mem_nhds (hxU x)
  have hI_ne : I.Nonempty := by
    obtain ⟨x₀⟩ := hM_empty
    obtain ⟨a, ha, _⟩ := Set.mem_iUnion₂.mp (hI_cover.2 (Set.mem_univ x₀))
    exact ⟨a, ha⟩
  let c_low : ℝ := I.inf' hI_ne c_loc
  have hc_low_pos : 0 < c_low := (Finset.lt_inf'_iff hI_ne).mpr fun a _ ↦ hc_loc a
  let M₁ : ℝ := I.sup' hI_ne M1_loc
  let M₂ : ℝ := I.sup' hI_ne M2_loc
  have hM₁_nn : 0 ≤ M₁ := (hM1_loc hI_ne.choose).trans (Finset.le_sup' M1_loc hI_ne.choose_spec)
  have hM₂_nn : 0 ≤ M₂ := (hM2_loc hI_ne.choose).trans (Finset.le_sup' M2_loc hI_ne.choose_spec)
  let M_F0 : ℝ := max 0 M_F
  let M_osc0 : ℝ := max 0 M_osc
  let B_f : ℝ := max 0 M_lap / 2
  let M_Q : ℝ := Real.sqrt ((n : ℝ) / c_low)
  let B_g : ℝ := (n : ℝ) ^ 2 * M_Q ^ 4 * M₂ + (n : ℝ) * ((n : ℝ) ^ 2 * M_Q ^ 3 * M₁) ^ 2
  let A : ℝ := B_g + 1
  let K₀ : ℝ := A * (n : ℝ)
  let C_alg : ℝ := B_f + (n : ℝ) ^ 2 * B_g
  let S_max : ℝ := max 1 ((n : ℝ) * Real.exp M_F0 * (K₀ + C_alg) ^ (n - 1))
  let C₀ : ℝ := S_max * Real.exp (A * M_osc0)
  let c₀ : ℝ := Real.exp (-M_F0) / (max 1 C₀) ^ (n - 1)
  have hB_g_nn : 0 ≤ B_g := by positivity
  have hB_f_nn : 0 ≤ B_f := by positivity
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hS_max_pos : 0 < S_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₀_pos : 0 < C₀ := mul_pos hS_max_pos (Real.exp_pos _)
  have hc₀_pos : 0 < c₀ :=
    div_pos (Real.exp_pos _) (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)
  refine ⟨c₀, C₀, hc₀_pos, hC₀_pos, fun f φ hτ hma hosc hf_le hlap_ge ↦ ?_⟩
  -- Step 3: Global maximum principle for `H(x) = log(kahlerTrace e σ τ x) - A * φ x` on `M`.
  let τ : SmoothTwoForm 𝓘(ℝ, E) M := σ + realIDelDelBar E φ
  have ⟨htr_cont, htr_pos⟩ := continuous_and_pos_kahlerTrace hn_pos e hσ hτ
  let H_M : M → ℝ := fun x ↦ Real.log (kahlerTrace e σ τ x) - A * φ x
  have hH_cont : Continuous H_M :=
    (htr_cont.log fun x ↦ (htr_pos x).ne').sub (continuous_const.mul φ.contMDiff.continuous)
  obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hH_cont.continuousOn
  obtain ⟨x_α, hx_α_I, hx_max_U⟩ := Set.mem_iUnion₂.mp (hI_cover.2 (Set.mem_univ x_max))
  -- Step 4: Pull back to the holomorphic chart at `x_α` and apply `yau_normal_coords_ineq_trace`.
  have hx_max_src : x_max ∈ (extChartAt 𝓘(ℂ, E) x_α).source := by
    rw [hU_eq x_α] at hx_max_U; exact hx_max_U.1
  let z_max : Fin n → ℂ := e.symm (extChartAt 𝓘(ℂ, E) x_α x_max)
  have hz_max_ball : z_max ∈ ball (e.symm (extChartAt 𝓘(ℂ, E) x_α x_α)) (r x_α) := by
    rw [hU_eq x_α] at hx_max_U
    obtain ⟨w, hw, hwe⟩ := hx_max_U.2
    have : z_max = w := by dsimp only [z_max]; rw [← hwe, e.symm_apply_apply]
    rwa [this]
  have hz_max_cb : z_max ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x_α x_α)) (r x_α) :=
    Metric.ball_subset_closedBall hz_max_ball
  have hez_tgt : e z_max ∈ (extChartAt 𝓘(ℂ, E) x_α).target :=
    hcb_sub x_α ⟨z_max, hz_max_cb, rfl⟩
  have hsymm_zmax : (extChartAt 𝓘(ℂ, E) x_α).symm (e z_max) = x_max := by
    simpa [z_max] using (extChartAt 𝓘(ℂ, E) x_α).left_inv hx_max_src
  let g_ch : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := chartHermMat e σ x_α
  let ψ_ch : (Fin n → ℂ) → ℝ := fun y ↦ φ ((extChartAt 𝓘(ℂ, E) x_α).symm (e y))
  let f_ch : (Fin n → ℂ) → ℝ := fun y ↦ f ((extChartAt 𝓘(ℂ, E) x_α).symm (e y))
  have hopen_tgt : IsOpen (extChartAt 𝓘(ℝ, E) x_α).target := isOpen_extChartAt_target x_α
  have hnhds_tgt : ∀ᶠ y in 𝓝 z_max, e y ∈ (extChartAt 𝓘(ℂ, E) x_α).target :=
    e.continuous.continuousAt.eventually (hopen_tgt.mem_nhds hez_tgt)
  have hg_c2 (i j : Fin n) : ContDiffAt ℝ 2 (fun y ↦ g_ch y i j) z_max :=
    (contDiffAt_chartHermMat_entry e σ x_α hez_tgt i j).of_le (by simp)
  have hg_herm : ∀ᶠ y in 𝓝 z_max, (g_ch y).IsHermitian :=
    hnhds_tgt.mono fun y hy ↦ (chartHermMat_posDef e hσ x_α hy).1
  have hg_symm : ∀ᶠ y in 𝓝 z_max, ∀ k i j,
      wDel k (fun z ↦ g_ch z i j) y = wDel j (fun z ↦ g_ch z i k) y := by
    let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
    have hsm : ContDiffOn ℝ ∞ (RoughForm.inChartAt σ.1 x_α) (extChartAt 𝓘(ℝ, E) x_α).target := by
      simpa only [hopen_tgt.interior_eq] using
        σ.isSmoothForm.contDiffOn_inChartAt_interior_target x_α
    filter_upwards [hnhds_tgt] with y hy
    intro k i j
    have hdiff : DifferentiableAt ℝ (RoughForm.inChartAt σ.1 x_α) (e y) :=
      ((hsm (e y) hy).contDiffAt (hopen_tgt.mem_nhds hy)).differentiableAt (by simp)
    have hclosed : extDeriv (RoughForm.inChartAt σ.1 x_α) (e y) = 0 :=
      hσ.isClosed.extDeriv_inChartAt_eq_zero x_α (by rwa [hopen_tgt.interior_eq])
    have hchart_inv : ∀ᶠ w in 𝓝 (e y), ∀ v₁ v₂ : E,
        RoughForm.inChartAt σ.1 x_α w ![Complex.I • v₁, Complex.I • v₂] =
          RoughForm.inChartAt σ.1 x_α w ![v₁, v₂] :=
      Filter.Eventually.mono (hopen_tgt.mem_nhds hy) fun w hw a b ↦
        inChartAt_inv_of_inv x_α hw (isKahler_inv_at hσ _) a b
    exact wDel_hermMatOfForm_symm e hdiff hchart_inv hclosed k i j
  have hψ_c4 : ContDiffAt ℝ 4 ψ_ch z_max := contDiffAt_comp_chartSymm e φ x_α hez_tgt 4
  have hf_c2 : ContDiffAt ℝ 2 f_ch z_max := contDiffAt_comp_chartSymm e f x_α hez_tgt 2
  have hg'_eq_ev : ∀ᶠ y in 𝓝 z_max, g_ch y + leviMat ψ_ch y = chartHermMat e τ x_α y := by
    filter_upwards [hnhds_tgt] with y hy
    rw [← chartHermMat_realIDelDelBar e φ x_α hy (realIDelDelBar_inv_at φ _)]
    ext i j
    have hadd (u w : E) : RoughForm.inChartAt τ.1 x_α (e y) ![u, w] =
        RoughForm.inChartAt σ.1 x_α (e y) ![u, w] +
          RoughForm.inChartAt (realIDelDelBar E φ).1 x_α (e y) ![u, w] := by
      simp [τ, RoughForm.inChartAt_apply]
    simp only [Matrix.add_apply, g_ch, chartHermMat, hermMatOfForm, hadd, Complex.ofReal_add]
    ring
  have hg_pos : (g_ch z_max).PosDef := chartHermMat_posDef e hσ x_α hez_tgt
  have hg'_pos : (g_ch z_max + leviMat ψ_ch z_max).PosDef :=
    hg'_eq_ev.self_of_nhds ▸ chartHermMat_posDef e hτ x_α hez_tgt
  have hma_ch : ∀ᶠ y in 𝓝 z_max,
      (g_ch y + leviMat ψ_ch y).det = (Real.exp (f_ch y) : ℂ) * (g_ch y).det := by
    filter_upwards [hnhds_tgt, hg'_eq_ev] with y hy hgy
    rw [hgy]
    obtain ⟨C, _, hC⟩ := chartHermMat_eq_conj_hermMatOfForm e x_α hy
    rw [hC τ (isKahler_inv_at hτ _), show g_ch y = chartHermMat e σ x_α y from rfl,
      hC σ (isKahler_inv_at hσ _)]
    have hdet := det_hermMatOfForm_eq_maRatio_mul e hσ hτ hn ((extChartAt 𝓘(ℂ, E) x_α).symm (e y))
    rw [hma] at hdet
    simp only [Matrix.det_mul, τ, hdet, f_ch]; ring
  have hmax_ch : IsLocalMax
      (fun y ↦ Real.log (((g_ch y)⁻¹ * (g_ch y + leviMat ψ_ch y)).trace.re) - A * ψ_ch y)
        z_max := by
    filter_upwards [hnhds_tgt, hg'_eq_ev] with y hy hgy
    change Real.log (((g_ch y)⁻¹ * (g_ch y + leviMat ψ_ch y)).trace.re) - A * ψ_ch y ≤
      Real.log (((g_ch z_max)⁻¹ * (g_ch z_max + leviMat ψ_ch z_max)).trace.re) - A * ψ_ch z_max
    rw [hgy, hg'_eq_ev.self_of_nhds,
      show g_ch y = chartHermMat e σ x_α y from rfl,
      show g_ch z_max = chartHermMat e σ x_α z_max from rfl,
      ← kahlerTrace_eq_chart e hσ hτ x_α hy, ← kahlerTrace_eq_chart e hσ hτ x_α hez_tgt,
      hsymm_zmax]
    have hm := hx_max (Set.mem_univ ((extChartAt 𝓘(ℂ, E) x_α).symm (e y)))
    dsimp only [H_M, τ, ψ_ch] at hm ⊢
    rw [hsymm_zmax]; exact hm
  have hloc := hbounds x_α z_max hz_max_cb
  have hlow_g : ∀ v : Fin n → ℂ,
      c_low * ∑ j : Fin n, ‖v j‖ ^ 2 ≤ (star v ⬝ᵥ (g_ch z_max *ᵥ v)).re :=
    fun v ↦ (mul_le_mul_of_nonneg_right (Finset.inf'_le c_loc hx_α_I)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hloc.1 v)
  have hb1 (i j : Fin n) : ‖fderiv ℝ (fun y ↦ g_ch y i j) z_max‖ ≤ M₁ :=
    (hloc.2.1 i j).trans (Finset.le_sup' M1_loc hx_α_I)
  have hb2 (i j : Fin n) : ‖fderiv ℝ (fderiv ℝ (fun y ↦ g_ch y i j)) z_max‖ ≤ M₂ :=
    (hloc.2.2 i j).trans (Finset.le_sup' M2_loc hx_α_I)
  obtain ⟨lam, hlam, htr_eq, hprod_eq, hineq⟩ :=
    yau_normal_coords_ineq_trace hn_pos hg_c2 hg_herm hg_symm hψ_c4 hf_c2 hg_pos hg'_pos hma_ch
      hc_low_pos hM₁_nn hM₂_nn hlow_g hb1 hb2 hmax_ch
  -- Step 5: Deduce global upper bound `kahlerTrace e σ τ x ≤ C₀` and pointwise metric equivalence.
  have htr_xmax_le : kahlerTrace e σ τ x_max ≤ S_max := by
    have htr_eq' : kahlerTrace e σ τ x_max = ∑ i : Fin n, lam i := by
      rw [← hsymm_zmax, kahlerTrace_eq_chart e hσ hτ x_α hez_tgt, ← hg'_eq_ev.self_of_nhds]
      exact htr_eq
    have hf_le' : f_ch z_max ≤ M_F0 := by
      dsimp only [f_ch, M_F0]
      rw [hsymm_zmax]
      exact ((le_abs_self (f x_max)).trans (hf_le x_max)).trans (le_max_right _ _)
    have htr_f_ge : -B_f ≤ ((g_ch z_max)⁻¹ * leviMat f_ch z_max).trace.re := by
      have hlap_eq := kahlerLaplacian_eq_two_mul_chart_levi_trace b hσ f x_α hez_tgt
      dsimp only at hlap_eq
      rw [hsymm_zmax] at hlap_eq
      have h1 : -M_lap ≤ hσ.kahlerLaplacian f x_max := hlap_ge x_max
      have h2 : M_lap ≤ max 0 M_lap := le_max_right _ _
      dsimp only [B_f, g_ch, f_ch]; linarith
    have hinv_le : ∑ i : Fin n, (lam i)⁻¹ ≤ K₀ + C_alg / ∑ i : Fin n, lam i := by
      have hAB : A - B_g = 1 := by dsimp only [A]; ring
      rw [hAB, one_mul] at hineq
      have hS_pos : 0 < ∑ i : Fin n, lam i :=
        Finset.sum_pos (fun i _ ↦ hlam i) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      have hdiv_le : (-B_f - (n : ℝ) ^ 2 * B_g) / ∑ i : Fin n, lam i ≤
          (((g_ch z_max)⁻¹ * leviMat f_ch z_max).trace.re - (n : ℝ) ^ 2 * B_g) /
            ∑ i : Fin n, lam i :=
        div_le_div_of_nonneg_right (by linarith) hS_pos.le
      have hdiv : (-B_f - (n : ℝ) ^ 2 * B_g) / ∑ i : Fin n, lam i =
          -(C_alg / ∑ i : Fin n, lam i) := by
        dsimp only [C_alg]; rw [← neg_div]; ring
      dsimp only [K₀]; linarith
    rw [htr_eq']
    have hC_alg_nn : 0 ≤ C_alg := add_nonneg hB_f_nn (mul_nonneg (sq_nonneg _) hB_g_nn)
    have hbd := sum_le_of_prod_eq_of_inv_sum_le hlam
      (mul_nonneg hA_pos.le (Nat.cast_nonneg n)) hC_alg_nn hprod_eq hinv_le
    refine hbd.trans (max_le_max_left 1 ?_)
    have hbase : 0 ≤ (K₀ + C_alg) ^ (n - 1) := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hf_le') (Nat.cast_nonneg n)) hbase
  have htr_global (x : M) : kahlerTrace e σ τ x ≤ C₀ := by
    have hH_le : H_M x ≤ H_M x_max := hx_max (Set.mem_univ x)
    have hosc_x : φ x - φ x_max ≤ M_osc0 :=
      ((le_abs_self _).trans (hosc x x_max)).trans (le_max_right _ _)
    have hlog_le : Real.log (kahlerTrace e σ τ x) ≤ Real.log C₀ := by
      rw [Real.log_mul hS_max_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hlog_max : Real.log (kahlerTrace e σ τ x_max) ≤ Real.log S_max :=
        Real.log_le_log (htr_pos x_max) htr_xmax_le
      dsimp only [H_M] at hH_le
      nlinarith [hA_pos]
    exact (Real.log_le_log_iff (htr_pos x) hC₀_pos).mp hlog_le
  intro x v
  obtain ⟨Q, lam_x, hlam_x, hQA_x, hQB_x⟩ :=
    exists_simultaneous_diag_posDef (isKahler_posDef_at e hσ x) (isKahler_posDef_at e hτ x)
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr (by
    have h1 := congrArg Matrix.det hQA_x; simp only [Matrix.det_mul, Matrix.det_one] at h1
    exact fun h0 ↦ one_ne_zero (by rw [← h1, h0, mul_zero]))
  have htr_x : ∑ k : Fin n, lam_x k ≤ C₀ :=
    (kahlerTrace_eq_sum_of_sim_diag e hQA_x hQB_x).symm ▸ htr_global x
  have hprod_x : Real.exp (-M_F0) ≤ ∏ k : Fin n, lam_x k := by
    have hdet := det_hermMatOfForm_eq_maRatio_mul e hσ hτ hn x
    rw [hma x] at hdet
    have h1 : (Qᴴ * hermMatOfForm e (τ.1 x) * Q).det =
        (Real.exp (f x) : ℂ) * (Qᴴ * hermMatOfForm e (σ.1 x) * Q).det := by
      simp only [Matrix.det_mul, τ, hdet]; ring
    rw [hQA_x, hQB_x, Matrix.det_diagonal, Matrix.det_one, mul_one] at h1
    have h2 := congrArg Complex.re h1
    rw [show (∏ k : Fin n, (lam_x k : ℂ)) = ((∏ k : Fin n, lam_x k : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, Complex.ofReal_re] at h2
    rw [h2]
    refine Real.exp_le_exp.mpr ?_
    have h1' : -M_F ≤ f x := (abs_le.mp (hf_le x)).1
    dsimp only [M_F0]; linarith [le_max_right (0 : ℝ) M_F]
  have hlam_upper (k : Fin n) : lam_x k ≤ C₀ :=
    (Finset.single_le_sum (fun j _ ↦ (hlam_x j).le) (Finset.mem_univ k)).trans htr_x
  have hlam_lower (k : Fin n) : c₀ ≤ lam_x k := by
    have hrest : ∏ j ∈ Finset.univ.erase k, lam_x j ≤ (max 1 C₀) ^ (n - 1) := by
      calc ∏ j ∈ Finset.univ.erase k, lam_x j
          ≤ ∏ _j ∈ Finset.univ.erase k, max 1 C₀ :=
            Finset.prod_le_prod₀ (fun j _ ↦ (hlam_x j).le) fun j _ ↦
              (hlam_upper j).trans (le_max_right _ _)
        _ = (max 1 C₀) ^ (n - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_univ, Fintype.card_fin]
    have hsplit : ∏ j : Fin n, lam_x j = lam_x k * ∏ j ∈ Finset.univ.erase k, lam_x j :=
      (Finset.mul_prod_erase Finset.univ lam_x (Finset.mem_univ k)).symm
    have hpow_pos : 0 < (max 1 C₀) ^ (n - 1) :=
      pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    dsimp only [c₀]; rw [div_le_iff₀ hpow_pos]
    calc Real.exp (-M_F0) ≤ lam_x k * ∏ j ∈ Finset.univ.erase k, lam_x j := hsplit ▸ hprod_x
      _ ≤ lam_x k * (max 1 C₀) ^ (n - 1) := mul_le_mul_of_nonneg_left hrest (hlam_x k).le
  let vE : E := v
  let w : Fin n → ℂ := Q⁻¹ *ᵥ e.symm vE
  have hv_eq : e (Q *ᵥ w) = vE := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQu, Matrix.one_mulVec, e.apply_symm_apply]
  have hJv : (SmoothAlmostComplexStructure.ofComplexManifold E M x v : E) = Complex.I • vE :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v
  let σx : E [⋀^Fin 2]→L[ℝ] ℝ := σ.1 x
  let τx : E [⋀^Fin 2]→L[ℝ] ℝ := τ.1 x
  have hσ_v : σ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v] =
      2 * ∑ k : Fin n, ‖w k‖ ^ 2 := by
    change σx ![vE, (SmoothAlmostComplexStructure.ofComplexManifold E M x v : E)] = _
    rw [hJv, ← hv_eq]
    have h1 := congrArg Complex.re
      (hermMatOfForm_eval e (α := σx) (isKahler_inv_at hσ x) (Q *ᵥ w) (Q *ᵥ w))
    rw [quad_mulVec, hQA_x, Matrix.one_mulVec] at h1
    have h2 : (2 * (star w ⬝ᵥ w)).re = 2 * ∑ k : Fin n, ‖w k‖ ^ 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul, dotProduct, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have h3 : ((σx ![e (Q *ᵥ w), Complex.I • e (Q *ᵥ w)] : ℂ) +
        Complex.I * (σx ![e (Q *ᵥ w), e (Q *ᵥ w)] : ℂ)).re =
        σx ![e (Q *ᵥ w), Complex.I • e (Q *ᵥ w)] := by
      simp
    rw [h2, h3] at h1; exact h1.symm
  have hτ_v : τ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v] =
      2 * ∑ k : Fin n, lam_x k * ‖w k‖ ^ 2 := by
    change τx ![vE, (SmoothAlmostComplexStructure.ofComplexManifold E M x v : E)] = _
    rw [hJv, ← hv_eq]
    have h1 := congrArg Complex.re
      (hermMatOfForm_eval e (α := τx) (isKahler_inv_at hτ x) (Q *ᵥ w) (Q *ᵥ w))
    have hq : star (Q *ᵥ w) ⬝ᵥ (hermMatOfForm e τx *ᵥ (Q *ᵥ w)) =
        ∑ k : Fin n, ((lam_x k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      rw [quad_mulVec, hQB_x]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_mul,
        Complex.ofReal_pow]
    rw [hq] at h1
    have h2 : (2 * ∑ k : Fin n, ((lam_x k * ‖w k‖ ^ 2 : ℝ) : ℂ)).re =
        2 * ∑ k : Fin n, lam_x k * ‖w k‖ ^ 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul, Complex.re_sum]
      simp only [Complex.ofReal_re]
    have h3 : ((τx ![e (Q *ᵥ w), Complex.I • e (Q *ᵥ w)] : ℂ) +
        Complex.I * (τx ![e (Q *ᵥ w), e (Q *ᵥ w)] : ℂ)).re =
        τx ![e (Q *ᵥ w), Complex.I • e (Q *ᵥ w)] := by
      simp
    rw [h2, h3] at h1; exact h1.symm
  rw [hσ_v, show (σ + realIDelDelBar E φ).1 x ![v, _] = τ.1 x ![v, _] from rfl, hτ_v]
  constructor
  · calc c₀ * (2 * ∑ k : Fin n, ‖w k‖ ^ 2)
        = 2 * ∑ k : Fin n, c₀ * ‖w k‖ ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ 2 * ∑ k : Fin n, lam_x k * ‖w k‖ ^ 2 := by
          gcongr with k; exact hlam_lower k
  · calc 2 * ∑ k : Fin n, lam_x k * ‖w k‖ ^ 2
        ≤ 2 * ∑ k : Fin n, C₀ * ‖w k‖ ^ 2 := by
          gcongr with k; exact hlam_upper k
      _ = C₀ * (2 * ∑ k : Fin n, ‖w k‖ ^ 2) := by rw [← Finset.mul_sum]; ring

/-- **Continuity-path specialization of Yau's $C^2$ Laplacian / Metric Equivalence Estimate**:
given a smooth background Kähler form `σ`, a smooth right-hand side `F`, and bounds `M_osc, M_F`,
there exist uniform positive constants `c₀, C₀ > 0` (depending only on `M, σ, F, M_osc, M_F`) such
that every smooth Kähler potential `φ` solving
`hσ.maRatio (σ + realIDelDelBar E φ) hn x = Real.exp (t * F x + c)` for `t ∈ [0, 1]`,
`|φ x - φ y| ≤ M_osc`, and `|c| ≤ M_F` enjoys the uniform metric equivalence
`c₀ * σ(v, J v) ≤ (σ + realIDelDelBar E φ)(v, J v) ≤ C₀ * σ(v, J v)` everywhere on `TM`. -/
theorem exists_c2_metric_bounds_of_maRatio_exp [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (M_osc M_F : ℝ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      ∀ (t : ℝ) (c : ℝ) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        0 ≤ t → t ≤ 1 →
        (σ + realIDelDelBar E φ).IsKahlerForm E →
        (∀ x, hσ.maRatio (σ + realIDelDelBar E φ) hn x = Real.exp (t * F x + c)) →
        (∀ x y, |φ x - φ y| ≤ M_osc) →
        |c| ≤ M_F →
        ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x,
          c₀ * (σ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v]) ≤
            (σ + realIDelDelBar E φ).1 x
              ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v] ∧
          (σ + realIDelDelBar E φ).1 x
              ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v] ≤
            C₀ * (σ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v]) := by
  by_cases hM_empty : IsEmpty M
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ _ _ _ _ _ _ _ x ↦ hM_empty.elim x⟩
  rw [not_isEmpty_iff] at hM_empty
  let b : Module.Basis (Fin n) ℂ E := (Module.finBasis ℂ E).reindex (finCongr hn)
  obtain ⟨xF_max, _, hxF_max⟩ := isCompact_univ.exists_isMaxOn (f := fun x : M ↦ |F x|)
    Set.univ_nonempty F.contMDiff.continuous.abs.continuousOn
  obtain ⟨xL_max, _, hxL_max⟩ := isCompact_univ.exists_isMaxOn
    (f := fun x : M ↦ |hσ.kahlerLaplacian F x|) Set.univ_nonempty
    (continuous_kahlerLaplacian b hσ F).abs.continuousOn
  let M_F_eff : ℝ := |F xF_max| + max 0 M_F
  let M_lap : ℝ := |hσ.kahlerLaplacian F xL_max|
  obtain ⟨c₀, C₀, hc₀_pos, hC₀_pos, hbounds⟩ :=
    exists_c2_metric_bounds_of_maRatio_eq_exp hσ hn M_osc M_F_eff M_lap
  refine ⟨c₀, C₀, hc₀_pos, hC₀_pos, fun t c φ ht0 ht1 hτ hma hosc hc_le ↦ ?_⟩
  let fc : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ContMDiffMap.const c
  refine hbounds (t • F + fc) φ hτ hma hosc (fun x ↦ ?_) (fun x ↦ ?_)
  · have hFx : |F x| ≤ |F xF_max| := hxF_max (Set.mem_univ x)
    have h1 : |t * F x + c| ≤ |t * F x| + |c| := abs_add_le _ _
    have h2 : |t * F x| ≤ |F xF_max| := by
      rw [abs_mul, abs_of_nonneg ht0]
      calc t * |F x| ≤ 1 * |F x| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
        _ = |F x| := one_mul _
        _ ≤ |F xF_max| := hFx
    have h3 : |c| ≤ max 0 M_F := hc_le.trans (le_max_right _ _)
    change |t * F x + c| ≤ M_F_eff
    dsimp only [M_F_eff]; linarith
  · rw [kahlerLaplacian_smul_add_const b hσ F t c x]
    have hLx : |hσ.kahlerLaplacian F x| ≤ M_lap := hxL_max (Set.mem_univ x)
    have hL_ge : -M_lap ≤ hσ.kahlerLaplacian F x := (abs_le.mp hLx).1
    have hM_nn : 0 ≤ M_lap := abs_nonneg _
    calc -M_lap = 1 * (-M_lap) := (one_mul _).symm
      _ ≤ t * (-M_lap) := by nlinarith
      _ ≤ t * hσ.kahlerLaplacian F x := mul_le_mul_of_nonneg_left hL_ge ht0

end

end PaperLib.Geometry.ComplexGeometricAnalysis
