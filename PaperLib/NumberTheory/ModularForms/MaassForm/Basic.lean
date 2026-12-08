module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ModularForms.Cusps

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Hyperbolic Laplacian, Maass Forms, and Maass Cusp Forms

Layer 3 definitions and basic theory of the hyperbolic Laplacian
`Δ_hyp = -y² (∂_x² + ∂_y²)`, `Γ`-invariance, polynomial growth, rapid decay, and vanishing
constant Fourier term at `i∞` and at all cusps of `Γ ≤ GL(2, ℝ)`, together with Maass forms
`IsMaassForm` and Maass cusp forms `IsMaassCuspForm` on the upper half-plane `ℍ`.

## Main declarations

- `ModularForm.IsC2OnUpperHalfPlane`, `ModularForm.IsSmoothOnUpperHalfPlane`,
  `ModularForm.hyperbolicLaplacian`, `ModularForm.hyperbolicLaplacian_affine`,
  `ModularForm.hyperbolicLaplacian_im_cpow`
- `ModularForm.IsGroupInvariant`, `ModularForm.HasPolynomialGrowthAtInfty`,
  `ModularForm.HasRapidDecayAtInfty`, `ModularForm.HasZeroConstantTermOfPeriod`,
  `ModularForm.HasZeroConstantTermAtInfty`, `ModularForm.HasPolynomialGrowthAtCusps`,
  `ModularForm.HasRapidDecayAtCusps`, `ModularForm.HasZeroConstantTermAtCusps`,
  `ModularForm.IsMaassForm`, `ModularForm.IsMaassCuspForm`
-/

public section

open Complex Filter MeasureTheory Matrix Matrix.SpecialLinearGroup
open scoped ContDiff MatrixGroups Topology UpperHalfPlane

namespace ModularForm

/-! ### Regularity and the Hyperbolic Laplacian on `ℍ` -/

/-- A function `f : ℍ → ℂ` is `C²` on `ℍ` if `f ∘ UpperHalfPlane.ofComplex` is real `C²` on
`{w : ℂ | 0 < w.im}`. -/
def IsC2OnUpperHalfPlane (f : ℍ → ℂ) : Prop :=
  ContDiffOn ℝ 2 (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}

/-- A function `f : ℍ → ℂ` is smooth (`C^∞`) on `ℍ` if `f ∘ UpperHalfPlane.ofComplex` is real
`C^∞` on `{w : ℂ | 0 < w.im}`. -/
def IsSmoothOnUpperHalfPlane (f : ℍ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}

theorem isC2OnUpperHalfPlane_iff (f : ℍ → ℂ) :
    IsC2OnUpperHalfPlane f ↔ ContDiffOn ℝ 2 (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
  Iff.rfl

theorem isSmoothOnUpperHalfPlane_iff (f : ℍ → ℂ) :
    IsSmoothOnUpperHalfPlane f ↔
      ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} := Iff.rfl

theorem IsSmoothOnUpperHalfPlane.isC2 {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    IsC2OnUpperHalfPlane f := hf.of_le (by simp)

/-- The hyperbolic Laplacian `-y² (∂_x² + ∂_y²)` acting on `f : ℍ → ℂ` at `z ∈ ℍ`. -/
noncomputable def hyperbolicLaplacian (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  -((z.im : ℂ) ^ 2) *
    (deriv (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I))) z.re +
      deriv (deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I))) z.im)

theorem hyperbolicLaplacian_def (f : ℍ → ℂ) (z : ℍ) :
    hyperbolicLaplacian f z =
      -((z.im : ℂ) ^ 2) *
        (deriv (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)))
            z.re +
          deriv (deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I)))
            z.im) := by rfl

private lemma contDiffAt_xSlice {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (z : ℍ) (x : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((t : ℂ) + (z.im : ℂ) * I)) x :=
  (hf.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp [z.im_pos]))).comp x
    ((Complex.ofRealCLM.contDiff.contDiffAt).add contDiffAt_const)

private lemma contDiffAt_ySlice {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (z : ℍ) {y : ℝ}
    (hy : 0 < y) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (t : ℂ) * I)) y :=
  (hf.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp [hy]))).comp y
    (contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt).mul contDiffAt_const))

private lemma deriv_deriv_add_c2 {g h : ℝ → ℂ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t)
    (hh : ContDiffAt ℝ 2 h t) :
    deriv (deriv (fun s ↦ g s + h s)) t = deriv (deriv g) t + deriv (deriv h) t := by
  have hEv : deriv (fun s ↦ g s + h s) =ᶠ[𝓝 t] fun s ↦ deriv g s + deriv h s := by
    filter_upwards [(hg.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num),
      (hh.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)] with _ h1 h2
    exact deriv_add h1 h2
  rw [hEv.deriv_eq]
  exact deriv_add ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma deriv_deriv_cmul_c2 (c : ℂ) {g : ℝ → ℂ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) :
    deriv (deriv (fun s ↦ c * g s)) t = c * deriv (deriv g) t := by
  have hEv : deriv (fun s ↦ c * g s) =ᶠ[𝓝 t] fun s ↦ c * deriv g s := by
    filter_upwards [(hg.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)]
      with _ h1
    exact deriv_const_mul c h1
  rw [hEv.deriv_eq]
  exact deriv_const_mul c ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)

@[simp]
theorem hyperbolicLaplacian_const (c : ℂ) (z : ℍ) : hyperbolicLaplacian (fun _ ↦ c) z = 0 := by
  simp [hyperbolicLaplacian_def]

@[simp]
theorem hyperbolicLaplacian_zero (z : ℍ) : hyperbolicLaplacian 0 z = 0 :=
  hyperbolicLaplacian_const 0 z

theorem hyperbolicLaplacian_add {f g : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f)
    (hg : IsC2OnUpperHalfPlane g) (z : ℍ) :
    hyperbolicLaplacian (f + g) z = hyperbolicLaplacian f z + hyperbolicLaplacian g z := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, hyperbolicLaplacian_def]
  have hx := deriv_deriv_add_c2 (contDiffAt_xSlice hf z z.re) (contDiffAt_xSlice hg z z.re)
  have hy := deriv_deriv_add_c2 (contDiffAt_ySlice hf z z.im_pos) (contDiffAt_ySlice hg z z.im_pos)
  have hxf : (fun x : ℝ ↦ ((f + g) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)) =
      fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I) +
        (g ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I) := rfl
  have hyf : (fun y : ℝ ↦ ((f + g) ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I) +
        (g ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I) := rfl
  rw [hxf, hyf, hx, hy]; ring

theorem hyperbolicLaplacian_smul (c : ℂ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (z : ℍ) :
    hyperbolicLaplacian (c • f) z = c * hyperbolicLaplacian f z := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def]
  have hx := deriv_deriv_cmul_c2 c (contDiffAt_xSlice hf z z.re)
  have hy := deriv_deriv_cmul_c2 c (contDiffAt_ySlice hf z z.im_pos)
  have hxf : (fun x : ℝ ↦ ((c • f) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)) =
      fun x : ℝ ↦ c * (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I) := rfl
  have hyf : (fun y : ℝ ↦ ((c • f) ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ ↦ c * (f ∘ UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I) := rfl
  rw [hxf, hyf, hx, hy]; ring

/-- Positivity of the imaginary part of an affine image `a * z + b` (`a > 0`, `b ∈ ℝ`). -/
theorem im_affine_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (z : ℍ) :
    0 < ((a : ℂ) * (z : ℂ) + (b : ℂ)).im := by
  rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul]
  exact mul_pos ha z.im_pos

private lemma deriv_deriv_comp_affine {g : ℝ → ℂ} {a b t : ℝ} (hg : ContDiffAt ℝ 2 g (a * t + b)) :
    deriv (deriv (fun s : ℝ ↦ g (a * s + b))) t = (a : ℂ) ^ 2 * deriv (deriv g) (a * t + b) := by
  have haff : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ a * u + b) a r := fun r ↦ by
    simpa using ((hasDerivAt_id r).const_mul a).add_const b
  have hEv : deriv (fun s : ℝ ↦ g (a * s + b)) =ᶠ[𝓝 t] fun s ↦ (a : ℂ) * deriv g (a * s + b) := by
    have hcont : Continuous (fun s : ℝ ↦ a * s + b) := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      ((hg.eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt (by norm_num))] with s hs
    have hs' : DifferentiableAt ℝ g (a * s + b) := hs
    change deriv (g ∘ fun r : ℝ ↦ a * r + b) s = _
    simpa [Complex.real_smul] using (hs'.hasDerivAt.scomp s (haff s)).deriv
  rw [hEv.deriv_eq]
  have hd : DifferentiableAt ℝ (deriv g) (a * t + b) :=
    (hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc : HasDerivAt (fun s : ℝ ↦ (a : ℂ) * (deriv g ∘ fun r : ℝ ↦ a * r + b) s)
      ((a : ℂ) * (a • deriv (deriv g) (a * t + b))) t :=
    (hd.hasDerivAt.scomp t (haff t)).const_mul (a : ℂ)
  change deriv (fun s : ℝ ↦ (a : ℂ) * (deriv g ∘ fun r : ℝ ↦ a * r + b) s) t = _
  rw [hc.deriv, Complex.real_smul]; ring

/-- Affine invariance of `hyperbolicLaplacian` for `C²` functions and `a > 0, b ∈ ℝ`. -/
theorem hyperbolicLaplacian_affine {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) {a : ℝ} (ha : 0 < a)
    (b : ℝ) (z : ℍ) :
    hyperbolicLaplacian (fun w : ℍ ↦ f ⟨(a : ℂ) * (w : ℂ) + (b : ℂ), im_affine_pos ha b w⟩) z =
      hyperbolicLaplacian f ⟨(a : ℂ) * (z : ℂ) + (b : ℂ), im_affine_pos ha b z⟩ := by
  set z' : ℍ := ⟨(a : ℂ) * (z : ℂ) + (b : ℂ), im_affine_pos ha b z⟩
  have hz'_re : z'.re = a * z.re + b := by simp [z', Complex.mul_re]
  have hz'_im : z'.im = a * z.im := by simp [z', Complex.mul_im]
  have hx_eq :
      (fun x : ℝ ↦ ((fun w : ℍ ↦ f ⟨(a : ℂ) * (w : ℂ) + (b : ℂ), im_affine_pos ha b w⟩) ∘
          UpperHalfPlane.ofComplex) ((x : ℂ) + (z.im : ℂ) * I)) =
        fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) (((a * x + b : ℝ) : ℂ) + (z'.im : ℂ) * I) := by
    ext x
    have h1 : 0 < ((x : ℂ) + (z.im : ℂ) * I).im := by simp [z.im_pos]
    have h2 : 0 < (((a * x + b : ℝ) : ℂ) + (z'.im : ℂ) * I).im := by simp [z'.im_pos]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos h1,
      UpperHalfPlane.ofComplex_apply_of_im_pos h2]
    congr 1; apply UpperHalfPlane.ext
    change (a : ℂ) * ((x : ℂ) + (z.im : ℂ) * I) + (b : ℂ) = ((a * x + b : ℝ) : ℂ) + (z'.im : ℂ) * I
    rw [hz'_im]; push_cast; ring
  have hy_ev :
      (fun y : ℝ ↦ ((fun w : ℍ ↦ f ⟨(a : ℂ) * (w : ℂ) + (b : ℂ), im_affine_pos ha b w⟩) ∘
          UpperHalfPlane.ofComplex) ((z.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 z.im]
        fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z'.re : ℂ) + ((a * y + 0 : ℝ) : ℂ) * I) := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    have h1 : 0 < ((z.re : ℂ) + (y : ℂ) * I).im := by simp [show 0 < y from hy]
    have h2 : 0 < ((z'.re : ℂ) + ((a * y + 0 : ℝ) : ℂ) * I).im := by
      simp [mul_pos ha (show 0 < y from hy)]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos h1,
      UpperHalfPlane.ofComplex_apply_of_im_pos h2]
    congr 1; apply UpperHalfPlane.ext
    change (a : ℂ) * ((z.re : ℂ) + (y : ℂ) * I) + (b : ℂ) = (z'.re : ℂ) + ((a * y + 0 : ℝ) : ℂ) * I
    rw [hz'_re]; push_cast; ring
  have hgy : ContDiffAt ℝ 2
      (fun t : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((z'.re : ℂ) + (t : ℂ) * I)) (a * z.im + 0) := by
    rw [add_zero]; exact contDiffAt_ySlice hf z' (mul_pos ha z.im_pos)
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, hx_eq, hy_ev.deriv.deriv_eq,
    deriv_deriv_comp_affine (contDiffAt_xSlice hf z' (a * z.re + b)),
    deriv_deriv_comp_affine hgy, hz'_re, hz'_im, add_zero]
  push_cast; ring

/-- The power function `z ↦ y ^ s` is an eigenfunction of `hyperbolicLaplacian` with eigenvalue
`s * (1 - s)`. -/
theorem hyperbolicLaplacian_im_cpow (s : ℂ) (z : ℍ) :
    hyperbolicLaplacian (fun w ↦ (w.im : ℂ) ^ s) z = s * (1 - s) * (z.im : ℂ) ^ s := by
  have hx_eq :
      (fun x : ℝ ↦ ((fun w : ℍ ↦ (w.im : ℂ) ^ s) ∘ UpperHalfPlane.ofComplex)
          ((x : ℂ) + (z.im : ℂ) * I)) = fun _ : ℝ ↦ (z.im : ℂ) ^ s := by
    ext x; simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((x : ℂ) + (z.im : ℂ) * I).im by simp [z.im_pos])]
  have hy_ev :
      (fun y : ℝ ↦ ((fun w : ℍ ↦ (w.im : ℂ) ^ s) ∘ UpperHalfPlane.ofComplex)
          ((z.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 z.im] fun y : ℝ ↦ (y : ℂ) ^ s := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((z.re : ℂ) + (y : ℂ) * I).im by simp [show 0 < y from hy])]
  have hy_d1 : deriv (fun y : ℝ ↦ (y : ℂ) ^ s) =ᶠ[𝓝 z.im] fun y : ℝ ↦ s * (y : ℂ) ^ (s - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    by_cases hs : s = 0
    · subst hs; simp
    · exact (hasDerivAt_ofReal_cpow_const (show 0 < y from hy).ne' hs).deriv
  have hy_d2 :
      deriv (deriv (fun y : ℝ ↦ (y : ℂ) ^ s)) z.im = s * (s - 1) * (z.im : ℂ) ^ (s - 2) := by
    rw [hy_d1.deriv_eq]
    by_cases hs1 : s - 1 = 0
    · have hs : s = 1 := sub_eq_zero.mp hs1; subst hs; simp
    · rw [((hasDerivAt_ofReal_cpow_const z.im_pos.ne' hs1).const_mul s).deriv,
        show s - 1 - 1 = s - 2 by ring]; ring
  rw [hyperbolicLaplacian_def, hx_eq, hy_ev.deriv.deriv_eq, hy_d2, deriv_const', deriv_const,
    zero_add]
  have hpow : (z.im : ℂ) ^ 2 * (z.im : ℂ) ^ (s - 2) = (z.im : ℂ) ^ s := by
    rw [show ((z.im : ℂ) ^ 2) = (z.im : ℂ) ^ (2 : ℂ) by norm_cast,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr z.im_pos.ne')]; congr 1; ring
  calc -((z.im : ℂ) ^ 2) * (s * (s - 1) * (z.im : ℂ) ^ (s - 2))
      = s * (1 - s) * ((z.im : ℂ) ^ 2 * (z.im : ℂ) ^ (s - 2)) := by ring
    _ = s * (1 - s) * (z.im : ℂ) ^ s := by rw [hpow]

/-! ### Maass Forms and Maass Cusp Forms -/

/-- A function `f : ℍ → ℂ` is `Γ`-invariant if `f (g • z) = f z` for all `g ∈ Γ` and `z ∈ ℍ`. -/
def IsGroupInvariant (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) : Prop :=
  ∀ g ∈ Γ, ∀ z : ℍ, f (g • z) = f z

/-- Polynomial growth at `i∞`: `‖f z‖ ≤ C * z.im ^ N` for `z.im ≥ Y`. -/
def HasPolynomialGrowthAtInfty (f : ℍ → ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ) (Y : ℝ), 0 ≤ C ∧ 0 < Y ∧ ∀ z : ℍ, Y ≤ z.im → ‖f z‖ ≤ C * z.im ^ N

/-- Rapid decay at `i∞`: for every `N : ℕ`, `‖f z‖ * z.im ^ N` is bounded for `z.im ≥ Y`. -/
def HasRapidDecayAtInfty (f : ℍ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ (C : ℝ) (Y : ℝ), 0 ≤ C ∧ 0 < Y ∧ ∀ z : ℍ, Y ≤ z.im → ‖f z‖ * z.im ^ N ≤ C

/-- Vanishing constant Fourier term of period `h` at `i∞` (with explicit interval-integrability
guard): for every `y > 0`, `x ↦ f(x + i y)` is integrable on `[0, h]` and has integral `0`. -/
def HasZeroConstantTermOfPeriod (h : ℝ) (f : ℍ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y →
    IntervalIntegrable
      (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) volume 0 h ∧
    ∫ x in (0 : ℝ)..h, (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) = 0

/-- Vanishing constant Fourier term of period `1` at `i∞` (appropriate for `1`-periodic functions
at `i∞`, with explicit interval-integrability guard). For general period `h`, use
`HasZeroConstantTermOfPeriod h`; for all cusps of a subgroup `Γ`, use
`HasZeroConstantTermAtCusps Γ`. -/
def HasZeroConstantTermAtInfty (f : ℍ → ℂ) : Prop :=
  HasZeroConstantTermOfPeriod 1 f

/-- Polynomial growth at every cusp of `Γ`: for every cusp `c` of `Γ` and every `g ∈ GL(2, ℝ)`
with `g • ∞ = c`, the pullback `z ↦ f (g • z)` has polynomial growth at `i∞`. -/
def HasPolynomialGrowthAtCusps (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) : Prop :=
  ∀ {c : OnePoint ℝ}, IsCusp c Γ →
    ∀ g : GL (Fin 2) ℝ, g • (OnePoint.infty : OnePoint ℝ) = c →
      HasPolynomialGrowthAtInfty (fun z : ℍ ↦ f (g • z))

/-- Rapid decay at every cusp of `Γ`: for every cusp `c` of `Γ` and every `g ∈ GL(2, ℝ)`
with `g • ∞ = c`, the pullback `z ↦ f (g • z)` has rapid decay at `i∞`. -/
def HasRapidDecayAtCusps (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) : Prop :=
  ∀ {c : OnePoint ℝ}, IsCusp c Γ →
    ∀ g : GL (Fin 2) ℝ, g • (OnePoint.infty : OnePoint ℝ) = c →
      HasRapidDecayAtInfty (fun z : ℍ ↦ f (g • z))

/-- Vanishing constant Fourier term at every cusp of `Γ`: for every cusp `c` of `Γ`, every
`g ∈ GL(2, ℝ)` with `g • ∞ = c`, and every parabolic element `p ∈ Γ` fixing `c`, the pullback
`z ↦ f (g • z)` has vanishing constant Fourier term over the horizontal translation period
`(g⁻¹ * p * g) 0 1 / (g⁻¹ * p * g) 1 1` induced by `p`. -/
def HasZeroConstantTermAtCusps (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) : Prop :=
  ∀ {c : OnePoint ℝ}, IsCusp c Γ →
    ∀ g : GL (Fin 2) ℝ, g • (OnePoint.infty : OnePoint ℝ) = c →
      ∀ p ∈ Γ, p.IsParabolic → p • c = c →
        HasZeroConstantTermOfPeriod ((g⁻¹ * p * g) 0 1 / (g⁻¹ * p * g) 1 1)
          (fun z : ℍ ↦ f (g • z))

/-- A Maass form on `Γ ≤ GL(2, ℝ)` with Laplace eigenvalue `lam : ℂ`: smooth, `Γ`-invariant,
eigenfunction of `Δ_hyp` with eigenvalue `lam`, and of polynomial growth at every cusp of `Γ`. -/
def IsMaassForm (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) (f : ℍ → ℂ) : Prop :=
  IsSmoothOnUpperHalfPlane f ∧ IsGroupInvariant Γ f ∧
    (∀ z : ℍ, hyperbolicLaplacian f z = lam * f z) ∧ HasPolynomialGrowthAtCusps Γ f

/-- A Maass cusp form on `Γ ≤ GL(2, ℝ)` with Laplace eigenvalue `lam : ℂ`: a Maass form with
rapid decay and vanishing constant Fourier term at every cusp of `Γ`. -/
def IsMaassCuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) (f : ℍ → ℂ) : Prop :=
  IsMaassForm Γ lam f ∧ HasRapidDecayAtCusps Γ f ∧ HasZeroConstantTermAtCusps Γ f

theorem isGroupInvariant_def (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) :
    IsGroupInvariant Γ f ↔ ∀ g ∈ Γ, ∀ z : ℍ, f (g • z) = f z := Iff.rfl

theorem hasPolynomialGrowthAtInfty_def (f : ℍ → ℂ) :
    HasPolynomialGrowthAtInfty f ↔
      ∃ (C : ℝ) (N : ℕ) (Y : ℝ), 0 ≤ C ∧ 0 < Y ∧ ∀ z : ℍ, Y ≤ z.im → ‖f z‖ ≤ C * z.im ^ N :=
  Iff.rfl

theorem hasRapidDecayAtInfty_def (f : ℍ → ℂ) :
    HasRapidDecayAtInfty f ↔
      ∀ N : ℕ, ∃ (C : ℝ) (Y : ℝ), 0 ≤ C ∧ 0 < Y ∧ ∀ z : ℍ, Y ≤ z.im → ‖f z‖ * z.im ^ N ≤ C :=
  Iff.rfl

theorem hasZeroConstantTermOfPeriod_def (h : ℝ) (f : ℍ → ℂ) :
    HasZeroConstantTermOfPeriod h f ↔ ∀ y : ℝ, 0 < y →
      IntervalIntegrable
        (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) volume 0 h ∧
      ∫ x in (0 : ℝ)..h, (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) = 0 := Iff.rfl

theorem hasZeroConstantTermAtInfty_def (f : ℍ → ℂ) :
    HasZeroConstantTermAtInfty f ↔ ∀ y : ℝ, 0 < y →
      IntervalIntegrable
        (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) = 0 := Iff.rfl

theorem hasPolynomialGrowthAtCusps_def (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) :
    HasPolynomialGrowthAtCusps Γ f ↔
      ∀ {c : OnePoint ℝ}, IsCusp c Γ →
        ∀ g : GL (Fin 2) ℝ, g • (OnePoint.infty : OnePoint ℝ) = c →
          HasPolynomialGrowthAtInfty (fun z : ℍ ↦ f (g • z)) := Iff.rfl

theorem hasRapidDecayAtCusps_def (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) :
    HasRapidDecayAtCusps Γ f ↔
      ∀ {c : OnePoint ℝ}, IsCusp c Γ →
        ∀ g : GL (Fin 2) ℝ, g • (OnePoint.infty : OnePoint ℝ) = c →
          HasRapidDecayAtInfty (fun z : ℍ ↦ f (g • z)) := Iff.rfl

theorem hasZeroConstantTermAtCusps_def (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) :
    HasZeroConstantTermAtCusps Γ f ↔
      ∀ {c : OnePoint ℝ}, IsCusp c Γ →
        ∀ g : GL (Fin 2) ℝ, g • (OnePoint.infty : OnePoint ℝ) = c →
          ∀ p ∈ Γ, p.IsParabolic → p • c = c →
            HasZeroConstantTermOfPeriod ((g⁻¹ * p * g) 0 1 / (g⁻¹ * p * g) 1 1)
              (fun z : ℍ ↦ f (g • z)) := Iff.rfl

theorem isMaassForm_def (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) (f : ℍ → ℂ) :
    IsMaassForm Γ lam f ↔ IsSmoothOnUpperHalfPlane f ∧ IsGroupInvariant Γ f ∧
      (∀ z : ℍ, hyperbolicLaplacian f z = lam * f z) ∧ HasPolynomialGrowthAtCusps Γ f := Iff.rfl

theorem isMaassCuspForm_def (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) (f : ℍ → ℂ) :
    IsMaassCuspForm Γ lam f ↔
      IsMaassForm Γ lam f ∧ HasRapidDecayAtCusps Γ f ∧ HasZeroConstantTermAtCusps Γ f := Iff.rfl

/-! ### Growth, Decay, and Constant-Term Coordinate Invariance -/

theorem HasRapidDecayAtInfty.hasPolynomialGrowthAtInfty {f : ℍ → ℂ}
    (hf : HasRapidDecayAtInfty f) : HasPolynomialGrowthAtInfty f := by
  obtain ⟨C, Y, hC, hY, hle⟩ := hf 0
  exact ⟨C, 0, Y, hC, hY, fun z hz ↦ by simpa using hle z hz⟩

theorem HasRapidDecayAtInfty.isZeroAtImInfty {f : ℍ → ℂ} (hf : HasRapidDecayAtInfty f) :
    UpperHalfPlane.IsZeroAtImInfty f := by
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε; obtain ⟨C, Y, _, _, hle⟩ := hf 1
  refine ⟨max Y (C / ε), fun z hz ↦ ?_⟩
  have h1 : ‖f z‖ * z.im ≤ C := by simpa using hle z ((le_max_left _ _).trans hz)
  have h2 : C ≤ z.im * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hz)
  exact (mul_le_mul_iff_left₀ z.im_pos).mp (h1.trans (by linarith))

private lemma im_smul_of_lowerLeft_zero (u : GL (Fin 2) ℝ) (hu : u 1 0 = 0) (z : ℍ) :
    (u • z).im = |u 0 0 / u 1 1| * z.im := by
  have hd : u 1 1 ≠ 0 := u.d_ne_zero_of_c_eq_zero hu
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  have hden : UpperHalfPlane.denom u z = (u 1 1 : ℂ) := by simp [UpperHalfPlane.denom, hu]
  have hdet : u.det.val = u 0 0 * u 1 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hu]; ring
  rw [hden, Complex.normSq_ofReal, hdet, abs_mul, abs_div]
  have hsq : u 1 1 * u 1 1 = |u 1 1| * |u 1 1| := by rw [← sq, ← sq, sq_abs]
  rw [hsq]
  field_simp [abs_ne_zero.mpr hd]

private lemma re_smul_of_lowerLeft_zero (u : GL (Fin 2) ℝ) (hu : u 1 0 = 0) (z : ℍ) :
    (u • z).re = (u 0 0 / u 1 1) * z.re + (u 0 1 / u 1 1) := by
  have hd : u 1 1 ≠ 0 := u.d_ne_zero_of_c_eq_zero hu
  have hσ_re : ∀ w : ℂ, (UpperHalfPlane.σ u w).re = w.re := fun w ↦ by
    unfold UpperHalfPlane.σ; split_ifs <;> simp
  have hval : ((u • z : ℍ) : ℂ) =
      UpperHalfPlane.σ u (UpperHalfPlane.num u z / UpperHalfPlane.denom u z) :=
    UpperHalfPlane.coe_smul u z
  have hdiv : UpperHalfPlane.num u z / UpperHalfPlane.denom u z =
      ((u 0 0 / u 1 1 : ℝ) : ℂ) * (z : ℂ) + ((u 0 1 / u 1 1 : ℝ) : ℂ) := by
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hu, Complex.ofReal_zero, zero_mul,
      zero_add]
    have hdC : (u 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    push_cast; field_simp [hdC]
  change ((u • z : ℍ) : ℂ).re = _
  rw [hval, hσ_re, hdiv, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rfl

private lemma parabolic_smul_eq_vadd {q : GL (Fin 2) ℝ} (hq10 : q 1 0 = 0) (hpar : q.IsParabolic)
    (z : ℍ) : q • z = (q 0 1 / q 1 1) +ᵥ z := by
  have ⟨hq00, _⟩ := (Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular hq10).mp hpar
  have hd : q 1 1 ≠ 0 := q.d_ne_zero_of_c_eq_zero hq10
  have hdet : 0 < q.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hq10, hq00]
    nlinarith [sq_pos_of_ne_zero hd]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet, UpperHalfPlane.num, UpperHalfPlane.denom,
    UpperHalfPlane.coe_vadd, hq10, hq00]
  have hdC : (q 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  simp only [Complex.ofReal_zero, zero_mul, zero_add]
  push_cast; field_simp [hdC]; ring

private lemma parabolic_period_ne_zero {q : GL (Fin 2) ℝ} (hq10 : q 1 0 = 0)
    (hpar : q.IsParabolic) : q 0 1 / q 1 1 ≠ 0 := by
  have ⟨_, hq01⟩ := (Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular hq10).mp hpar
  exact div_ne_zero hq01 (q.d_ne_zero_of_c_eq_zero hq10)

private lemma parabolic_conj_period_of_lowerLeft_zero {u q : GL (Fin 2) ℝ} (hu : u 1 0 = 0)
    (hq10 : q 1 0 = 0) (hpar : q.IsParabolic) :
    (u⁻¹ * q * u) 0 1 / (u⁻¹ * q * u) 1 1 = (u 1 1 / u 0 0) * (q 0 1 / q 1 1) := by
  have ⟨hq00, _⟩ := (Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular hq10).mp hpar
  have ha : u 0 0 ≠ 0 := u.a_ne_zero_of_c_eq_zero hu
  have hd : u 1 1 ≠ 0 := u.d_ne_zero_of_c_eq_zero hu
  have hqd : q 1 1 ≠ 0 := q.d_ne_zero_of_c_eq_zero hq10
  set q' := u⁻¹ * q * u
  have hmul : (u : Matrix (Fin 2) (Fin 2) ℝ) * (q' : Matrix (Fin 2) (Fin 2) ℝ) =
      (q : Matrix (Fin 2) (Fin 2) ℝ) * (u : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h : u * q' = q * u := by simp [q', mul_assoc]
    exact_mod_cast congrArg Units.val h
  have h10 : q' 1 0 = 0 := by
    have h := congrFun (congrFun hmul 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hu, hq10, zero_mul, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hd
  have h11 : q' 1 1 = q 1 1 := by
    have h := congrFun (congrFun hmul 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hu, hq10, zero_mul, zero_add] at h
    exact mul_left_cancel₀ hd (h.trans (mul_comm _ _))
  have h01 : u 0 0 * q' 0 1 = q 0 1 * u 1 1 := by
    have h := congrFun (congrFun hmul 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h11, hq00] at h
    linarith
  rw [h11]
  field_simp [ha, hqd]
  linarith

/-- Polynomial growth at `i∞` is preserved under pullback by any upper-triangular `u ∈ GL(2, ℝ)`. -/
theorem HasPolynomialGrowthAtInfty.comp_smul_of_lowerLeft_zero {f : ℍ → ℂ}
    (hf : HasPolynomialGrowthAtInfty f) {u : GL (Fin 2) ℝ} (hu : u 1 0 = 0) :
    HasPolynomialGrowthAtInfty (fun z : ℍ ↦ f (u • z)) := by
  obtain ⟨C, N, Y, hC, hY, hle⟩ := hf
  set r : ℝ := |u 0 0 / u 1 1|
  have hr : 0 < r := abs_pos.mpr (div_ne_zero (u.a_ne_zero_of_c_eq_zero hu)
    (u.d_ne_zero_of_c_eq_zero hu))
  refine ⟨C * r ^ N, N, Y / r, by positivity, div_pos hY hr, fun z hz ↦ ?_⟩
  have him : (u • z).im = r * z.im := im_smul_of_lowerLeft_zero u hu z
  have hYle : Y ≤ (u • z).im := by rw [him]; exact (div_le_iff₀ hr).mp hz |>.trans_eq (mul_comm _ _)
  calc ‖f (u • z)‖ ≤ C * (u • z).im ^ N := hle (u • z) hYle
    _ = C * r ^ N * z.im ^ N := by rw [him, mul_pow]; ring

/-- Rapid decay at `i∞` is preserved under pullback by any upper-triangular `u ∈ GL(2, ℝ)`. -/
theorem HasRapidDecayAtInfty.comp_smul_of_lowerLeft_zero {f : ℍ → ℂ}
    (hf : HasRapidDecayAtInfty f) {u : GL (Fin 2) ℝ} (hu : u 1 0 = 0) :
    HasRapidDecayAtInfty (fun z : ℍ ↦ f (u • z)) := by
  set r : ℝ := |u 0 0 / u 1 1|
  have hr : 0 < r := abs_pos.mpr (div_ne_zero (u.a_ne_zero_of_c_eq_zero hu)
    (u.d_ne_zero_of_c_eq_zero hu))
  intro N
  obtain ⟨C, Y, hC, hY, hle⟩ := hf N
  refine ⟨C / r ^ N, Y / r, by positivity, div_pos hY hr, fun z hz ↦ ?_⟩
  have him : (u • z).im = r * z.im := im_smul_of_lowerLeft_zero u hu z
  have hYle : Y ≤ (u • z).im := by rw [him]; exact (div_le_iff₀ hr).mp hz |>.trans_eq (mul_comm _ _)
  have h1 : ‖f (u • z)‖ * (r * z.im) ^ N ≤ C := him ▸ hle (u • z) hYle
  rw [le_div_iff₀ (pow_pos hr N)]
  calc ‖f (u • z)‖ * z.im ^ N * r ^ N = ‖f (u • z)‖ * (r * z.im) ^ N := by rw [mul_pow]; ring
    _ ≤ C := h1

/-- Vanishing constant term of period `t` transforms cleanly under pullback by any upper-triangular
`u ∈ GL(2, ℝ)`. -/
theorem HasZeroConstantTermOfPeriod.comp_smul_of_lowerLeft_zero {t : ℝ} (ht : t ≠ 0) {f : ℍ → ℂ}
    (hper : ∀ z : ℍ, f (t +ᵥ z) = f z) (hf : HasZeroConstantTermOfPeriod t f) {u : GL (Fin 2) ℝ}
    (hu : u 1 0 = 0) :
    HasZeroConstantTermOfPeriod ((u 1 1 / u 0 0) * t) (fun z : ℍ ↦ f (u • z)) := by
  have ha : u 0 0 ≠ 0 := u.a_ne_zero_of_c_eq_zero hu
  have hd : u 1 1 ≠ 0 := u.d_ne_zero_of_c_eq_zero hu
  set s : ℝ := u 0 0 / u 1 1
  set b : ℝ := u 0 1 / u 1 1
  have hs : s ≠ 0 := div_ne_zero ha hd
  have hr : 0 < |s| := abs_pos.mpr hs
  intro y hy
  set y' : ℝ := |s| * y
  have hy' : 0 < y' := mul_pos hr hy
  set g : ℝ → ℂ := fun v ↦ (f ∘ UpperHalfPlane.ofComplex) ((v : ℂ) + (y' : ℂ) * I)
  have hg_per : Function.Periodic g t := fun v ↦ by
    dsimp only [g, Function.comp_apply]
    have h1 : 0 < (((v + t : ℝ) : ℂ) + (y' : ℂ) * I).im := by simp [hy']
    have h2 : 0 < ((v : ℂ) + (y' : ℂ) * I).im := by simp [hy']
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos h1, UpperHalfPlane.ofComplex_apply_of_im_pos h2]
    have hshift : (⟨((v + t : ℝ) : ℂ) + (y' : ℂ) * I, h1⟩ : ℍ) =
        t +ᵥ ⟨(v : ℂ) + (y' : ℂ) * I, h2⟩ := by
      apply UpperHalfPlane.ext; push_cast; simp; ring
    rw [hshift, hper]
  obtain ⟨hg0t, hg_zero⟩ := hf y' hy'
  have hg_int : ∀ a c : ℝ, IntervalIntegrable g volume a c := hg_per.intervalIntegrable₀ ht hg0t
  have hfun : (fun x : ℝ ↦ ((fun z : ℍ ↦ f (u • z)) ∘ UpperHalfPlane.ofComplex)
      ((x : ℂ) + (y : ℂ) * I)) = fun x : ℝ ↦ g (s * x + b) := by
    ext x
    have hxy : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have h2 : 0 < (((s * x + b : ℝ) : ℂ) + (y' : ℂ) * I).im := by simp [hy']
    simp only [Function.comp_apply, g, UpperHalfPlane.ofComplex_apply_of_im_pos hxy,
      UpperHalfPlane.ofComplex_apply_of_im_pos h2]
    congr 1; apply UpperHalfPlane.ext
    set w : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, hxy⟩
    have hw_re : w.re = x := by simp [w]
    have hw_im : w.im = y := by simp [w]
    apply Complex.ext
    · change (u • w).re = _; rw [re_smul_of_lowerLeft_zero u hu w, hw_re]; simp [s, b]
    · change (u • w).im = _; rw [im_smul_of_lowerLeft_zero u hu w, hw_im]; simp [y', s]
  rw [hfun]
  have hst : s * ((u 1 1 / u 0 0) * t) + b = b + t := by simp only [s]; field_simp [ha, hd]; ring
  refine ⟨?_, ?_⟩
  · have h1 : IntervalIntegrable (fun v : ℝ ↦ g (v + b)) volume (s * 0)
        (s * ((u 1 1 / u 0 0) * t)) := by
      simpa [add_sub_cancel_right] using
        (hg_int (s * 0 + b) (s * ((u 1 1 / u 0 0) * t) + b)).comp_add_right b
    simpa [hs] using h1.comp_mul_left (c := s)
  · rw [intervalIntegral.integral_comp_mul_add (f := g) hs b, mul_zero, zero_add, hst,
      hg_per.intervalIntegral_add_eq b 0, zero_add, hg_zero, smul_zero]

/-- If `f` is `t`-periodic (`t ≠ 0`) and has vanishing constant term of period `t`, then it also
has vanishing constant term of period `k * t` for every integer `k : ℤ`. -/
theorem HasZeroConstantTermOfPeriod.zsmul {t : ℝ} (ht : t ≠ 0) {f : ℍ → ℂ}
    (hper : ∀ z : ℍ, f (t +ᵥ z) = f z) (hf : HasZeroConstantTermOfPeriod t f) (k : ℤ) :
    HasZeroConstantTermOfPeriod ((k : ℝ) * t) f := by
  intro y hy
  set g : ℝ → ℂ := fun x ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)
  have hg_per : Function.Periodic g t := fun x ↦ by
    dsimp only [g, Function.comp_apply]
    have h1 : 0 < (((x + t : ℝ) : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have h2 : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos h1, UpperHalfPlane.ofComplex_apply_of_im_pos h2]
    have hshift : (⟨((x + t : ℝ) : ℂ) + (y : ℂ) * I, h1⟩ : ℍ) =
        t +ᵥ ⟨(x : ℂ) + (y : ℂ) * I, h2⟩ := by
      apply UpperHalfPlane.ext; push_cast; simp; ring
    rw [hshift, hper]
  obtain ⟨hg0t, hg_zero⟩ := hf y hy
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := hg_per.intervalIntegrable₀ ht hg0t
  refine ⟨hg_int 0 ((k : ℝ) * t), ?_⟩
  have h := hg_per.intervalIntegral_add_zsmul_eq k 0 hg_int
  simp only [zero_add, zsmul_eq_mul] at h
  rw [h, hg_zero, mul_zero]

/-! ### Specialization at `i∞` and Equivalence on `SL(2, ℤ)` -/

theorem HasRapidDecayAtCusps.hasPolynomialGrowthAtCusps {Γ : Subgroup (GL (Fin 2) ℝ)} {f : ℍ → ℂ}
    (hf : HasRapidDecayAtCusps Γ f) : HasPolynomialGrowthAtCusps Γ f :=
  fun hc g hg ↦ (hf hc g hg).hasPolynomialGrowthAtInfty

theorem HasPolynomialGrowthAtCusps.atInfty {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Fact (IsCusp OnePoint.infty Γ)] {f : ℍ → ℂ} (hf : HasPolynomialGrowthAtCusps Γ f) :
    HasPolynomialGrowthAtInfty f := by
  simpa using hf (c := OnePoint.infty) Fact.out 1 (by simp)

theorem HasRapidDecayAtCusps.atInfty {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Fact (IsCusp OnePoint.infty Γ)] {f : ℍ → ℂ} (hf : HasRapidDecayAtCusps Γ f) :
    HasRapidDecayAtInfty f := by
  simpa using hf (c := OnePoint.infty) Fact.out 1 (by simp)

/-- If `mapGL ℝ ModularGroup.T ∈ Γ`, vanishing constant term at all cusps implies vanishing
period-`1` constant term at `i∞`. -/
theorem HasZeroConstantTermAtCusps.atInfty_of_T_mem {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hT : mapGL ℝ ModularGroup.T ∈ Γ) {f : ℍ → ℂ} (hf : HasZeroConstantTermAtCusps Γ f) :
    HasZeroConstantTermAtInfty f := by
  have hTpar : (mapGL ℝ ModularGroup.T).IsParabolic := by
    have h10 : (mapGL ℝ ModularGroup.T) 1 0 = 0 := by simp [ModularGroup.coe_T]
    rw [Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular h10]
    simp [ModularGroup.coe_T]
  have hTfix : mapGL ℝ ModularGroup.T • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
    rw [OnePoint.smul_infty_eq_self_iff]; simp [ModularGroup.coe_T]
  have hc : IsCusp OnePoint.infty Γ := ⟨mapGL ℝ ModularGroup.T, hT, hTpar, hTfix⟩
  have h := hf hc 1 (by simp) (mapGL ℝ ModularGroup.T) hT hTpar hTfix
  simpa [HasZeroConstantTermAtInfty, ModularGroup.coe_T] using h

private lemma mapGL_entry (γ : SL(2, ℤ)) (i j : Fin 2) : (mapGL ℝ γ) i j = (γ i j : ℝ) := by
  simp [mapGL_coe_matrix]

/-- For `SL(2, ℤ)`-invariant functions, polynomial growth at all cusps is equivalent to polynomial
growth at `i∞`. -/
theorem hasPolynomialGrowthAtCusps_SL2Z_iff {f : ℍ → ℂ} (hinv : IsGroupInvariant 𝒮ℒ f) :
    HasPolynomialGrowthAtCusps 𝒮ℒ f ↔ HasPolynomialGrowthAtInfty f := by
  refine ⟨fun h ↦ h.atInfty, fun h c hc g hg ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc
  set u : GL (Fin 2) ℝ := (mapGL ℝ γ)⁻¹ * g
  have hu : u 1 0 = 0 := by
    rw [← OnePoint.smul_infty_eq_self_iff]
    simp [u, mul_smul, hg]
  have hfun : (fun z : ℍ ↦ f (g • z)) = fun z : ℍ ↦ f (u • z) := by
    ext z
    have hgu : g = mapGL ℝ γ * u := by simp [u]
    rw [hgu, mul_smul, hinv (mapGL ℝ γ) ⟨γ, rfl⟩ (u • z)]
  rw [hfun]
  exact h.comp_smul_of_lowerLeft_zero hu

/-- For `SL(2, ℤ)`-invariant functions, rapid decay at all cusps is equivalent to rapid decay at
`i∞`. -/
theorem hasRapidDecayAtCusps_SL2Z_iff {f : ℍ → ℂ} (hinv : IsGroupInvariant 𝒮ℒ f) :
    HasRapidDecayAtCusps 𝒮ℒ f ↔ HasRapidDecayAtInfty f := by
  refine ⟨fun h ↦ h.atInfty, fun h c hc g hg ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc
  set u : GL (Fin 2) ℝ := (mapGL ℝ γ)⁻¹ * g
  have hu : u 1 0 = 0 := by
    rw [← OnePoint.smul_infty_eq_self_iff]
    simp [u, mul_smul, hg]
  have hfun : (fun z : ℍ ↦ f (g • z)) = fun z : ℍ ↦ f (u • z) := by
    ext z
    have hgu : g = mapGL ℝ γ * u := by simp [u]
    rw [hgu, mul_smul, hinv (mapGL ℝ γ) ⟨γ, rfl⟩ (u • z)]
  rw [hfun]
  exact h.comp_smul_of_lowerLeft_zero hu

/-- Any parabolic element `p ∈ 𝒮ℒ` fixing `mapGL ℝ γ • i∞` conjugates by `mapGL ℝ γ` to an integer
translation `(k : ℝ) +ᵥ ·` with `k ≠ 0`. -/
theorem exists_int_period_of_parabolic_SL2Z {γ : SL(2, ℤ)} {p : GL (Fin 2) ℝ} (hp : p ∈ 𝒮ℒ)
    (hpar : p.IsParabolic)
    (hfix : p • (mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ)) = mapGL ℝ γ • OnePoint.infty) :
    ∃ k : ℤ, k ≠ 0 ∧
      ((mapGL ℝ γ)⁻¹ * p * mapGL ℝ γ) 0 1 / ((mapGL ℝ γ)⁻¹ * p * mapGL ℝ γ) 1 1 = (k : ℝ) ∧
      ∀ z : ℍ, ((mapGL ℝ γ)⁻¹ * p * mapGL ℝ γ) • z = (k : ℝ) +ᵥ z := by
  set q : GL (Fin 2) ℝ := (mapGL ℝ γ)⁻¹ * p * mapGL ℝ γ
  have hq10 : q 1 0 = 0 := by
    rw [← OnePoint.smul_infty_eq_self_iff]
    simp [q, mul_smul, hfix]
  have hqpar : q.IsParabolic := by
    simpa [q] using (Matrix.GeneralLinearGroup.isParabolic_conj_iff' (mapGL ℝ γ) p).mpr hpar
  obtain ⟨p₀, rfl⟩ := hp
  set q₀ : SL(2, ℤ) := γ⁻¹ * p₀ * γ
  have hq_eq : q = mapGL ℝ q₀ := by simp [q, q₀]
  have hq₀10 : q₀ 1 0 = 0 := by
    have h1 : (q₀ 1 0 : ℝ) = 0 := by rw [← mapGL_entry, ← hq_eq, hq10]
    exact_mod_cast h1
  have hq₀00 : q₀ 0 0 = q₀ 1 1 := by
    have h00 := (Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular hq10).mp hqpar |>.1
    rw [hq_eq, mapGL_entry, mapGL_entry] at h00
    exact_mod_cast h00
  have hq₀11_sq : q₀ 1 1 * q₀ 1 1 = 1 := by
    have hdet := q₀.prop
    rw [Matrix.det_fin_two, hq₀10, mul_zero, sub_zero, hq₀00] at hdet
    exact hdet
  set k : ℤ := q₀ 0 1 * q₀ 1 1
  have ht_eq : q 0 1 / q 1 1 = (k : ℝ) := by
    have hq₀11_ne : (q₀ 1 1 : ℝ) ≠ 0 := by
      intro hz; have hz' : q₀ 1 1 = 0 := by exact_mod_cast hz
      rw [hz', zero_mul] at hq₀11_sq; exact zero_ne_one hq₀11_sq
    rw [hq_eq, mapGL_entry, mapGL_entry]
    simp only [k, Int.cast_mul]
    rw [div_eq_iff hq₀11_ne, mul_assoc]
    have h1 : (q₀ 1 1 : ℝ) * (q₀ 1 1 : ℝ) = 1 := by exact_mod_cast hq₀11_sq
    rw [h1, mul_one]
  have hk_ne : k ≠ 0 := by
    intro hk0
    have h0 : q 0 1 / q 1 1 = 0 := by rw [ht_eq, hk0, Int.cast_zero]
    exact parabolic_period_ne_zero hq10 hqpar h0
  exact ⟨k, hk_ne, ht_eq, fun z ↦ by rw [parabolic_smul_eq_vadd hq10 hqpar z, ht_eq]⟩

/-- For `SL(2, ℤ)`-invariant functions, vanishing constant term at all cusps is equivalent to
vanishing period-`1` constant term at `i∞`. -/
theorem hasZeroConstantTermAtCusps_SL2Z_iff {f : ℍ → ℂ} (hinv : IsGroupInvariant 𝒮ℒ f) :
    HasZeroConstantTermAtCusps 𝒮ℒ f ↔ HasZeroConstantTermAtInfty f := by
  refine ⟨fun h ↦ h.atInfty_of_T_mem (Γ := 𝒮ℒ) ⟨ModularGroup.T, rfl⟩,
    fun h c hc g hg p hp hpar hfix ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc
  set u : GL (Fin 2) ℝ := (mapGL ℝ γ)⁻¹ * g
  have hu : u 1 0 = 0 := by
    rw [← OnePoint.smul_infty_eq_self_iff]
    simp [u, mul_smul, hg]
  have hgu : g = mapGL ℝ γ * u := by simp [u]
  set q : GL (Fin 2) ℝ := (mapGL ℝ γ)⁻¹ * p * mapGL ℝ γ
  have hq10 : q 1 0 = 0 := by
    rw [← OnePoint.smul_infty_eq_self_iff]
    simp [q, mul_smul, hfix]
  have hqpar : q.IsParabolic := by
    simpa [q] using (Matrix.GeneralLinearGroup.isParabolic_conj_iff' (mapGL ℝ γ) p).mpr hpar
  obtain ⟨k, _, ht_eq, hq_smul⟩ := exists_int_period_of_parabolic_SL2Z hp hpar hfix
  have hf_per1 : ∀ z : ℍ, f ((1 : ℝ) +ᵥ z) = f z := fun z ↦ by
    have hT10 : (mapGL ℝ ModularGroup.T) 1 0 = 0 := by simp [ModularGroup.coe_T]
    have hTpar : (mapGL ℝ ModularGroup.T).IsParabolic := by
      rw [Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular hT10]
      simp [ModularGroup.coe_T]
    have hv' : mapGL ℝ ModularGroup.T • z = (1 : ℝ) +ᵥ z := by
      have hv := parabolic_smul_eq_vadd hT10 hTpar z
      rw [mapGL_entry, mapGL_entry] at hv
      simpa [ModularGroup.coe_T] using hv
    rw [← hv']
    exact hinv (mapGL ℝ ModularGroup.T) ⟨ModularGroup.T, rfl⟩ z
  have hzero_q : HasZeroConstantTermOfPeriod (q 0 1 / q 1 1) f := by
    rw [ht_eq, ← mul_one (k : ℝ)]; exact h.zsmul one_ne_zero hf_per1 k
  have hf_per_q : ∀ z : ℍ, f ((q 0 1 / q 1 1) +ᵥ z) = f z := fun z ↦ by
    rw [ht_eq, ← hq_smul z]
    obtain ⟨p₀, rfl⟩ := hp
    have hq_mem : q ∈ 𝒮ℒ := ⟨γ⁻¹ * p₀ * γ, by simp [q]⟩
    exact hinv q hq_mem z
  have hper_eq : (g⁻¹ * p * g) 0 1 / (g⁻¹ * p * g) 1 1 =
      (u 1 1 / u 0 0) * (q 0 1 / q 1 1) := by
    have hconj : g⁻¹ * p * g = u⁻¹ * q * u := by simp [hgu, q, mul_assoc]
    rw [hconj]
    exact parabolic_conj_period_of_lowerLeft_zero hu hq10 hqpar
  have hfun : (fun z : ℍ ↦ f (g • z)) = fun z : ℍ ↦ f (u • z) := by
    ext z; rw [hgu, mul_smul, hinv (mapGL ℝ γ) ⟨γ, rfl⟩ (u • z)]
  rw [hper_eq, hfun]
  exact hzero_q.comp_smul_of_lowerLeft_zero (parabolic_period_ne_zero hq10 hqpar) hf_per_q hu

/-- For a `Γ`-invariant function `f`, the vanishing constant term condition at a cusp `c` for a
parabolic stabilizer element `p ∈ Γ` is independent of the choice of scaling matrix mapping `i∞`
to `c`. -/
theorem HasZeroConstantTermOfPeriod.of_same_cusp {Γ : Subgroup (GL (Fin 2) ℝ)} {f : ℍ → ℂ}
    (hinv : IsGroupInvariant Γ f) {c : OnePoint ℝ} {g₀ g : GL (Fin 2) ℝ}
    (hg₀ : g₀ • (OnePoint.infty : OnePoint ℝ) = c)
    (hg : g • (OnePoint.infty : OnePoint ℝ) = c)
    {p : GL (Fin 2) ℝ} (hp : p ∈ Γ) (hpar : p.IsParabolic) (hfix : p • c = c)
    (hf : HasZeroConstantTermOfPeriod ((g₀⁻¹ * p * g₀) 0 1 / (g₀⁻¹ * p * g₀) 1 1)
      (fun z : ℍ ↦ f (g₀ • z))) :
    HasZeroConstantTermOfPeriod ((g⁻¹ * p * g) 0 1 / (g⁻¹ * p * g) 1 1)
      (fun z : ℍ ↦ f (g • z)) := by
  set u : GL (Fin 2) ℝ := g₀⁻¹ * g
  have hu : u 1 0 = 0 := by
    rw [← OnePoint.smul_infty_eq_self_iff]
    have hginv : g₀⁻¹ • c = OnePoint.infty := by rw [← hg₀, inv_smul_smul]
    simp [u, mul_smul, hg, hginv]
  have hgu : g = g₀ * u := by simp [u]
  set q : GL (Fin 2) ℝ := g₀⁻¹ * p * g₀
  have hq10 : q 1 0 = 0 := by
    rw [← OnePoint.smul_infty_eq_self_iff]
    have hginv : g₀⁻¹ • c = OnePoint.infty := by rw [← hg₀, inv_smul_smul]
    simp [q, mul_smul, hg₀, hfix, hginv]
  have hqpar : q.IsParabolic := by
    simpa [q] using (Matrix.GeneralLinearGroup.isParabolic_conj_iff' g₀ p).mpr hpar
  have hper_q : ∀ z : ℍ, f (g₀ • ((q 0 1 / q 1 1) +ᵥ z)) = f (g₀ • z) := fun z ↦ by
    rw [← parabolic_smul_eq_vadd hq10 hqpar z, ← mul_smul]
    have hmul : g₀ * q = p * g₀ := by simp [q, mul_assoc]
    rw [hmul, mul_smul]
    exact hinv p hp (g₀ • z)
  have hper_eq : (g⁻¹ * p * g) 0 1 / (g⁻¹ * p * g) 1 1 =
      (u 1 1 / u 0 0) * (q 0 1 / q 1 1) := by
    have hconj : g⁻¹ * p * g = u⁻¹ * q * u := by simp [hgu, q, mul_assoc]
    rw [hconj]
    exact parabolic_conj_period_of_lowerLeft_zero hu hq10 hqpar
  have hfun : (fun z : ℍ ↦ f (g • z)) = fun z : ℍ ↦ f (g₀ • (u • z)) := by
    ext z; rw [hgu, mul_smul]
  rw [hper_eq, hfun]
  exact hf.comp_smul_of_lowerLeft_zero (parabolic_period_ne_zero hq10 hqpar) hper_q hu

/-! ### Structural Properties of Maass Forms and Maass Cusp Forms -/

theorem IsMaassCuspForm.isMaassForm {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} {f : ℍ → ℂ}
    (hf : IsMaassCuspForm Γ lam f) : IsMaassForm Γ lam f := hf.1

/-- Every Maass cusp form vanishes at every cusp `c` of `Γ`. -/
theorem IsMaassCuspForm.isZeroAt_cusp {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} {f : ℍ → ℂ}
    (hf : IsMaassCuspForm Γ lam f) {c : OnePoint ℝ} (hc : IsCusp c Γ) (g : GL (Fin 2) ℝ)
    (hg : g • (OnePoint.infty : OnePoint ℝ) = c) :
    UpperHalfPlane.IsZeroAtImInfty (fun z : ℍ ↦ f (g • z)) :=
  (hf.2.1 hc g hg).isZeroAtImInfty

theorem IsMaassCuspForm.isZeroAtImInfty {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Fact (IsCusp OnePoint.infty Γ)] {lam : ℂ} {f : ℍ → ℂ} (hf : IsMaassCuspForm Γ lam f) :
    UpperHalfPlane.IsZeroAtImInfty f :=
  (HasRapidDecayAtCusps.atInfty hf.2.1).isZeroAtImInfty

theorem isMaassForm_zero (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) : IsMaassForm Γ lam 0 :=
  ⟨contDiffOn_const, fun _ _ _ ↦ rfl, fun z ↦ by simp,
    fun _ _ _ ↦ ⟨0, 0, 1, le_rfl, one_pos, fun _ _ ↦ by simp⟩⟩

theorem IsMaassForm.add {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} {f g : ℍ → ℂ}
    (hf : IsMaassForm Γ lam f) (hg : IsMaassForm Γ lam g) : IsMaassForm Γ lam (f + g) := by
  refine ⟨ContDiffOn.add hf.1 hg.1, fun γ hγ z ↦ by simp [hf.2.1 γ hγ z, hg.2.1 γ hγ z],
    fun z ↦ by
      rw [hyperbolicLaplacian_add hf.1.isC2 hg.1.isC2 z, hf.2.2.1 z, hg.2.2.1 z]; simp; ring,
    fun hc γ hγ ↦ ?_⟩
  obtain ⟨C₁, N₁, Y₁, hC₁, _, hle₁⟩ := hf.2.2.2 hc γ hγ
  obtain ⟨C₂, N₂, Y₂, hC₂, _, hle₂⟩ := hg.2.2.2 hc γ hγ
  refine ⟨C₁ + C₂, max N₁ N₂, max (max Y₁ Y₂) 1, add_nonneg hC₁ hC₂,
    lt_of_lt_of_le one_pos (le_max_right _ _), fun z hz ↦ ?_⟩
  have h1 : 1 ≤ z.im := (le_max_right _ _).trans hz
  calc ‖(f + g) (γ • z)‖ ≤ ‖f (γ • z)‖ + ‖g (γ • z)‖ := norm_add_le _ _
    _ ≤ C₁ * z.im ^ N₁ + C₂ * z.im ^ N₂ := add_le_add
        (hle₁ z (((le_max_left _ _).trans (le_max_left _ _)).trans hz))
        (hle₂ z (((le_max_right _ _).trans (le_max_left _ _)).trans hz))
    _ ≤ C₁ * z.im ^ max N₁ N₂ + C₂ * z.im ^ max N₁ N₂ := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC₁)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hC₂)
    _ = (C₁ + C₂) * z.im ^ max N₁ N₂ := by ring

theorem IsMaassForm.smul {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} (c : ℂ) {f : ℍ → ℂ}
    (hf : IsMaassForm Γ lam f) : IsMaassForm Γ lam (c • f) := by
  refine ⟨contDiffOn_const.smul hf.1, fun γ hγ z ↦ by simp [hf.2.1 γ hγ z],
    fun z ↦ by rw [hyperbolicLaplacian_smul c hf.1.isC2 z, hf.2.2.1 z]; simp; ring,
    fun hc γ hγ ↦ ?_⟩
  obtain ⟨C, N, Y, hC, hY, hle⟩ := hf.2.2.2 hc γ hγ
  refine ⟨‖c‖ * C, N, Y, mul_nonneg (norm_nonneg c) hC, hY, fun z hz ↦ ?_⟩
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle z hz) (norm_nonneg c)

/-- Subgroup monotonicity for Maass forms. -/
theorem IsMaassForm.mono {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} (h : Γ₁ ≤ Γ₂) {lam : ℂ} {f : ℍ → ℂ}
    (hf : IsMaassForm Γ₂ lam f) : IsMaassForm Γ₁ lam f :=
  ⟨hf.1, fun g hg z ↦ hf.2.1 g (h hg) z, hf.2.2.1, fun hc g hg ↦ hf.2.2.2 (hc.mono h) g hg⟩

theorem isMaassCuspForm_zero (Γ : Subgroup (GL (Fin 2) ℝ)) (lam : ℂ) : IsMaassCuspForm Γ lam 0 :=
  ⟨isMaassForm_zero Γ lam,
    fun _ _ _ _ ↦ ⟨0, 1, le_rfl, one_pos, fun _ _ ↦ by simp⟩,
    fun _ _ _ _ _ _ _ _ _ ↦ ⟨intervalIntegrable_const, by simp⟩⟩

theorem IsMaassCuspForm.add {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} {f g : ℍ → ℂ}
    (hf : IsMaassCuspForm Γ lam f) (hg : IsMaassCuspForm Γ lam g) :
    IsMaassCuspForm Γ lam (f + g) := by
  refine ⟨hf.1.add hg.1, fun hc γ hγ N ↦ ?_, fun hc γ hγ p hp hpar hfix y hy ↦ ?_⟩
  · obtain ⟨C₁, Y₁, hC₁, hY₁, hle₁⟩ := hf.2.1 hc γ hγ N
    obtain ⟨C₂, Y₂, hC₂, _, hle₂⟩ := hg.2.1 hc γ hγ N
    refine ⟨C₁ + C₂, max Y₁ Y₂, add_nonneg hC₁ hC₂, lt_of_lt_of_le hY₁ (le_max_left _ _),
      fun z hz ↦ ?_⟩
    calc ‖(f + g) (γ • z)‖ * z.im ^ N ≤ (‖f (γ • z)‖ + ‖g (γ • z)‖) * z.im ^ N :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg z.im_pos.le N)
      _ = ‖f (γ • z)‖ * z.im ^ N + ‖g (γ • z)‖ * z.im ^ N := add_mul _ _ _
      _ ≤ C₁ + C₂ :=
          add_le_add (hle₁ z ((le_max_left _ _).trans hz)) (hle₂ z ((le_max_right _ _).trans hz))
  · obtain ⟨hfi, hfeq⟩ := hf.2.2 hc γ hγ p hp hpar hfix y hy
    obtain ⟨hgi, hgeq⟩ := hg.2.2 hc γ hγ p hp hpar hfix y hy
    refine ⟨hfi.add hgi, ?_⟩
    have hfg : (fun x : ℝ ↦ ((fun z : ℍ ↦ (f + g) (γ • z)) ∘ UpperHalfPlane.ofComplex)
        ((x : ℂ) + (y : ℂ) * I)) =
        fun x : ℝ ↦ ((fun z : ℍ ↦ f (γ • z)) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) +
          ((fun z : ℍ ↦ g (γ • z)) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) := rfl
    rw [hfg, intervalIntegral.integral_add hfi hgi, hfeq, hgeq, add_zero]

theorem IsMaassCuspForm.smul {Γ : Subgroup (GL (Fin 2) ℝ)} {lam : ℂ} (c : ℂ) {f : ℍ → ℂ}
    (hf : IsMaassCuspForm Γ lam f) : IsMaassCuspForm Γ lam (c • f) := by
  refine ⟨hf.1.smul c, fun hc γ hγ N ↦ ?_, fun hc γ hγ p hp hpar hfix y hy ↦ ?_⟩
  · obtain ⟨C, Y, hC, hY, hle⟩ := hf.2.1 hc γ hγ N
    refine ⟨‖c‖ * C, Y, mul_nonneg (norm_nonneg c) hC, hY, fun z hz ↦ ?_⟩
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hle z hz) (norm_nonneg c)
  · obtain ⟨hfi, hfeq⟩ := hf.2.2 hc γ hγ p hp hpar hfix y hy
    refine ⟨hfi.const_mul c, ?_⟩
    have hcf : (fun x : ℝ ↦ ((fun z : ℍ ↦ (c • f) (γ • z)) ∘ UpperHalfPlane.ofComplex)
        ((x : ℂ) + (y : ℂ) * I)) =
        fun x : ℝ ↦ c * ((fun z : ℍ ↦ f (γ • z)) ∘ UpperHalfPlane.ofComplex)
          ((x : ℂ) + (y : ℂ) * I) := rfl
    rw [hcf, intervalIntegral.integral_const_mul, hfeq, mul_zero]

/-- Subgroup monotonicity for Maass cusp forms. -/
theorem IsMaassCuspForm.mono {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} (h : Γ₁ ≤ Γ₂) {lam : ℂ} {f : ℍ → ℂ}
    (hf : IsMaassCuspForm Γ₂ lam f) : IsMaassCuspForm Γ₁ lam f :=
  ⟨hf.1.mono h, fun hc g hg ↦ hf.2.1 (hc.mono h) g hg,
    fun hc g hg p hp hpar hfix ↦ hf.2.2 (hc.mono h) g hg p (h hp) hpar hfix⟩

/-! ### Witnesses and Non-Examples -/

/-- Positive witness: every constant `c : ℂ` is a Maass form of eigenvalue `0` for any `Γ`. -/
theorem isMaassForm_const (Γ : Subgroup (GL (Fin 2) ℝ)) (c : ℂ) : IsMaassForm Γ 0 (fun _ ↦ c) :=
  ⟨contDiffOn_const, fun _ _ _ ↦ rfl, fun z ↦ by simp,
    fun _ _ _ ↦ ⟨‖c‖, 0, 1, norm_nonneg c, one_pos, fun _ _ ↦ by simp⟩⟩

/-- Negative witness: constant `1` is not a Maass cusp form for any `Γ` possessing a cusp `c`. -/
theorem not_isMaassCuspForm_one_of_isCusp {Γ : Subgroup (GL (Fin 2) ℝ)} {c : OnePoint ℝ}
    (hc : IsCusp c Γ) (lam : ℂ) : ¬ IsMaassCuspForm Γ lam (fun _ ↦ (1 : ℂ)) := fun h ↦ by
  obtain ⟨p, hp, hpar, hfix⟩ := hc
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) ℝ, g • (OnePoint.infty : OnePoint ℝ) = c := by
    cases c with
    | infty => exact ⟨1, by simp⟩
    | coe x =>
      let M : Matrix (Fin 2) (Fin 2) ℝ := !![x, -1; 1, 0]
      have hdet : M.det ≠ 0 := by simp [M]
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_⟩
      simp [OnePoint.smul_infty_eq_ite, M]
  set q := g⁻¹ * p * g
  have hq10 : q 1 0 = 0 := by
    rw [← OnePoint.smul_infty_eq_self_iff]
    have hginv : g⁻¹ • c = OnePoint.infty := by rw [← hg, inv_smul_smul]
    simp [q, mul_smul, hg, hfix, hginv]
  have hqpar : q.IsParabolic := by
    simpa [q] using (Matrix.GeneralLinearGroup.isParabolic_conj_iff' g p).mpr hpar
  have ht_ne : q 0 1 / q 1 1 ≠ 0 := parabolic_period_ne_zero hq10 hqpar
  have h0 := (h.2.2 ⟨p, hp, hpar, hfix⟩ g hg p hp hpar hfix 1 one_pos).2
  simp only [Function.comp_apply, intervalIntegral.integral_const, Complex.real_smul, mul_one,
    sub_zero, Complex.ofReal_eq_zero] at h0
  exact ht_ne h0

/-- Negative witness: constant `1` is not a Maass cusp form for any `Γ` with cusp `i∞` (including
every arithmetic subgroup such as `SL(2, ℤ)`, `Γ₀(N)`, `Γ₁(N)`, `Γ(N)`). -/
theorem not_isMaassCuspForm_one (Γ : Subgroup (GL (Fin 2) ℝ)) [Fact (IsCusp OnePoint.infty Γ)]
    (lam : ℂ) : ¬ IsMaassCuspForm Γ lam (fun _ ↦ (1 : ℂ)) :=
  not_isMaassCuspForm_one_of_isCusp (c := OnePoint.infty) Fact.out lam

/-- Negative witness: `z ↦ y ^ s` is not a Maass form for any eigenvalue `lam ≠ s * (1 - s)`. -/
theorem not_isMaassForm_im_cpow_of_ne (Γ : Subgroup (GL (Fin 2) ℝ)) {s lam : ℂ}
    (h : lam ≠ s * (1 - s)) : ¬ IsMaassForm Γ lam (fun z ↦ (z.im : ℂ) ^ s) := fun hf ↦ by
  have hI := hf.2.2.1 UpperHalfPlane.I
  rw [hyperbolicLaplacian_im_cpow] at hI
  simp only [UpperHalfPlane.I_im, Complex.ofReal_one, Complex.one_cpow, mul_one] at hI
  exact h hI.symm

/-- Nonzero witness of rapid decay at `i∞`: `z ↦ exp (-z.im)`. -/
theorem hasRapidDecayAtInfty_exp_neg_im :
    HasRapidDecayAtInfty (fun z : ℍ ↦ Complex.exp (-(z.im : ℂ))) := fun N ↦
  ⟨(N.factorial : ℝ), 1, Nat.cast_nonneg _, one_pos, fun z _ ↦ by
    have hpow := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp
      (Real.pow_div_factorial_le_exp z.im z.im_pos.le N)
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_neg, inv_mul_eq_div,
      div_le_iff₀ (Real.exp_pos z.im)]
    linarith⟩

/-- Period-`N` Fourier mode witness: for any `N ≥ 2`, `z ↦ exp (2π i Re(z) / N)` has vanishing
constant Fourier term of period `N` (as required for `Γ(N)` cusp forms), whereas its period-`1`
integral over `[0, 1]` does not vanish. -/
theorem hasZeroConstantTermOfPeriod_exp_div_and_not_one {N : ℕ} (hN : 2 ≤ N) :
    HasZeroConstantTermOfPeriod (N : ℝ)
      (fun z : ℍ ↦ Complex.exp (2 * Real.pi * I * (z.re : ℂ) / (N : ℂ))) ∧
    ¬ HasZeroConstantTermAtInfty
      (fun z : ℍ ↦ Complex.exp (2 * Real.pi * I * (z.re : ℂ) / (N : ℂ))) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c : ℂ := 2 * Real.pi * I / (N : ℂ)
  have hc0 : c ≠ 0 := by
    simp only [c, ne_eq, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, I_ne_zero, hN0, or_self, not_false_eq_true]
  have hslice (y : ℝ) (hy : 0 < y) :
      (fun x : ℝ ↦ ((fun z : ℍ ↦ Complex.exp (2 * Real.pi * I * (z.re : ℂ) / (N : ℂ))) ∘
        UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) =
      fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) := by
    ext x
    have hxy : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hxy]
    congr 1
    have hre : (⟨(x : ℂ) + (y : ℂ) * I, hxy⟩ : ℍ).re = x := by simp
    rw [hre]; simp only [c]; ring
  constructor
  · intro y hy
    rw [hslice y hy]
    have hcont : Continuous fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    refine ⟨hcont.intervalIntegrable 0 (N : ℝ), ?_⟩
    rw [integral_exp_mul_complex hc0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hmul : c * ((N : ℝ) : ℂ) = 2 * Real.pi * I := by
      simp only [c, Complex.ofReal_natCast]; field_simp [hN0]
    rw [hmul, Complex.exp_two_pi_mul_I, sub_self, zero_div]
  · intro h1
    have hint := (h1 1 one_pos).2
    rw [hslice 1 one_pos, integral_exp_mul_complex hc0, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, Complex.ofReal_one, mul_one, div_eq_zero_iff] at hint
    have hexp : Complex.exp c = 1 := sub_eq_zero.mp (hint.resolve_right hc0)
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨m, hm⟩ := hexp
    have hre : (1 : ℝ) / (N : ℝ) = (m : ℝ) := by
      have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, I_ne_zero]
      have hmul : (1 / (N : ℂ)) * (2 * Real.pi * I) = (m : ℂ) * (2 * Real.pi * I) := by
        calc (1 / (N : ℂ)) * (2 * Real.pi * I) = c := by simp only [c]; ring
          _ = (m : ℂ) * (2 * Real.pi * I) := hm
      have hC : (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by
        simpa using mul_right_cancel₀ h2piI hmul
      exact Complex.ofReal_injective hC
    have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have h0lt : (0 : ℝ) < (m : ℝ) := hre ▸ div_pos one_pos (by linarith)
    have hlt1 : (m : ℝ) < 1 := hre ▸ (div_lt_one (by linarith)).mpr hN_gt
    have hm1 : 1 ≤ m := by
      have h0 : (0 : ℤ) < m := by exact_mod_cast h0lt
      omega
    have hm0 : m < 1 := by exact_mod_cast hlt1
    omega

end ModularForm

end

