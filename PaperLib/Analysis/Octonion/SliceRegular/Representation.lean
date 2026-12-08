module

public import PaperLib.Analysis.Octonion.SliceRegular.Basic

import Mathlib.Analysis.Complex.Liouville

/-!
# Slice Regular Functions on the Real Octonions: Representation Formula

Global function theory for slice regular functions on the real division octonions
$\mathbb{O} = \mathrm{CayleyDickson}(\mathbb{H})$:

1. **Orthogonal slice projections and standard $\mathbf{i}$-splitting frame**:
   - `TauCeti.DivisionOctonionReal.sliceProj`, `TauCeti.DivisionOctonionReal.sliceProjCLM`:
     orthogonal projection $\pi_{I, e}(y) = \langle y, e \rangle_{\mathbb{R}} +
     i \langle y, I e \rangle_{\mathbb{R}} \in \mathbb{C}$, left-multiplication equivariance
     $\pi_{I, e}(\iota_I(w) y) = w\,\pi_{I, e}(y)$, and Bessel bound
     $|\pi_{I, e}(y)| \le \|y\| \|e\|$.
   - `TauCeti.DivisionOctonionReal.splittingFrame`,
     `TauCeti.DivisionOctonionReal.sum_sliceEmbed_imI_sliceProj_splittingFrame`:
     standard $\mathbf{i}$-splitting $4$-frame $(e_0, e_1, e_2, e_3)$ and orthogonal reconstruction
     $y = \sum_{m=0}^3 \iota_{\mathbf{i}}(\pi_{\mathbf{i}, e_m}(y)) e_m$.
2. **Splitting Lemma, Slice Liouville Theorem, Identity Principle, and Representation Formula**:
   - `TauCeti.DivisionOctonionReal.hasDerivAt_sliceProj_of_hasLeftSliceDerivAt`,
     `TauCeti.DivisionOctonionReal.isLeftSliceRegularOn_imI_iff_holomorphic_splittingFrame`:
     octonionic Splitting Lemma.
   - `TauCeti.DivisionOctonionReal.eq_const_of_isLeftSliceRegularOn_univ_of_bounded`:
     octonionic Slice Liouville Theorem.
   - `TauCeti.DivisionOctonionReal.isPreconnected_slicePreimage_of_isSliceDomain`,
     `TauCeti.DivisionOctonionReal.eqOn_of_isLeftSliceRegularOn_of_accPt_real`,
     `TauCeti.DivisionOctonionReal.eqOn_of_isLeftSliceRegularOn_of_eqOn_real`:
     connectedness of slice preimages and Identity Principle on axially symmetric slice domains.
   - `TauCeti.DivisionOctonionReal.leftSliceRegular_representation_formula`,
     `TauCeti.DivisionOctonionReal.isLeftSliceRegularOn_iff_isSliceRegularOn`:
     octonionic Representation Formula across slices $\mathbb{C}_I$ and $\mathbb{C}_J$, and full
     equivalence of Cullen slice regularity and stem-function slice regularity on axially symmetric
     slice domains.

## Main declarations

- `TauCeti.DivisionOctonionReal.sliceProj`, `TauCeti.DivisionOctonionReal.sliceProjCLM`,
  `TauCeti.DivisionOctonionReal.splittingFrame`,
  `TauCeti.DivisionOctonionReal.sum_sliceEmbed_imI_sliceProj_splittingFrame`,
  `TauCeti.DivisionOctonionReal.exists_mem_imaginaryUnitSphere_sliceEmbed_eq`.
- `TauCeti.DivisionOctonionReal.hasDerivAt_sliceProj_of_hasLeftSliceDerivAt`,
  `TauCeti.DivisionOctonionReal.isLeftSliceRegularOn_imI_iff_holomorphic_splittingFrame`,
  `TauCeti.DivisionOctonionReal.eq_const_of_isLeftSliceRegularOn_univ_of_bounded`,
  `TauCeti.DivisionOctonionReal.eqOn_of_isLeftSliceRegularOn_of_accPt_real`,
  `TauCeti.DivisionOctonionReal.eqOn_of_isLeftSliceRegularOn_of_eqOn_real`,
  `TauCeti.DivisionOctonionReal.leftSliceRegular_representation_formula`,
  `TauCeti.DivisionOctonionReal.isLeftSliceRegularOn_iff_isSliceRegularOn`,
  `TauCeti.DivisionOctonionReal.isSliceRegularOn_tsum_pow_mul`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate Quaternion RealInnerProductSpace

namespace TauCeti.DivisionOctonionReal

open CayleyDickson

/-! ### 1. Orthogonal slice projections and standard $\mathbf{i}$-splitting frame -/

section SliceProjection

/-- The orthogonal slice projection
$\pi_{I, e}(y) := \langle y, e \rangle_{\mathbb{R}} + i \langle y, I e \rangle_{\mathbb{R}} \in
\mathbb{C}$ for $I, e, y \in \mathbb{O}$. -/
noncomputable def sliceProj (I e y : DivisionOctonionReal) : ℂ :=
  ⟨⟪y, e⟫, ⟪y, I * e⟫⟩

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.sliceProj`. -/
theorem sliceProj_def (I e y : DivisionOctonionReal) :
    sliceProj I e y = ⟨⟪y, e⟫, ⟪y, I * e⟫⟩ :=
  rfl

/-- Real part of `TauCeti.DivisionOctonionReal.sliceProj`. -/
@[simp, grind =]
theorem sliceProj_re (I e y : DivisionOctonionReal) :
    (sliceProj I e y).re = ⟪y, e⟫ :=
  rfl

/-- Imaginary part of `TauCeti.DivisionOctonionReal.sliceProj`. -/
@[simp, grind =]
theorem sliceProj_im (I e y : DivisionOctonionReal) :
    (sliceProj I e y).im = ⟪y, I * e⟫ :=
  rfl

/-- Orthogonal slice projection `sliceProj I e` bundled as a continuous $\mathbb{R}$-linear map. -/
noncomputable def sliceProjCLM (I e : DivisionOctonionReal) :
    DivisionOctonionReal →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ e) +
    (Complex.I • Complex.ofRealCLM).comp (innerSL ℝ (I * e))

/-- Evaluation of `TauCeti.DivisionOctonionReal.sliceProjCLM`. -/
@[simp, grind =]
theorem sliceProjCLM_apply (I e y : DivisionOctonionReal) :
    sliceProjCLM I e y = sliceProj I e y := by
  apply Complex.ext <;> simp [sliceProjCLM, real_inner_comm]

/-- Continuity of `sliceProj I e : DivisionOctonionReal → ℂ`. -/
@[continuity, fun_prop]
theorem continuous_sliceProj (I e : DivisionOctonionReal) :
    Continuous (sliceProj I e) := by
  have h : sliceProj I e = ⇑(sliceProjCLM I e) :=
    funext fun y ↦ (sliceProjCLM_apply I e y).symm
  rw [h]
  exact (sliceProjCLM I e).continuous

/-- Left multiplication by $I \in \mathbb{S}_{\mathbb{O}}$ is skew-symmetric for the Euclidean
inner product on $\mathbb{O}$: $\langle I u, v \rangle_{\mathbb{R}} =
-\langle u, I v \rangle_{\mathbb{R}}$. -/
theorem inner_left_mul_of_mem_imaginaryUnitSphere {I : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) (u v : DivisionOctonionReal) :
    ⟪I * u, v⟫ = -⟪u, I * v⟫ := by
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  calc ⟪I * u, v⟫
      = ⟪I * u, -((-1 : DivisionOctonionReal) * v)⟫ := by rw [neg_mul, one_mul, neg_neg]
    _ = ⟪I * u, -((I * I) * v)⟫ := by rw [hII]
    _ = ⟪I * u, -(I * (I * v))⟫ := by rw [left_alternative]
    _ = -⟪I * u, I * (I * v)⟫ := inner_neg_right _ _
    _ = -(‖I‖ ^ 2 * ⟪u, I * v⟫) := by rw [inner_mul_mul_left]
    _ = -⟪u, I * v⟫ := by rw [hI.2, one_pow, one_mul]

/-- Left-multiplication equivariance of `sliceProj`:
$\pi_{I, e}(\iota_I(w) y) = w\,\pi_{I, e}(y)$ for $I \in \mathbb{S}_{\mathbb{O}}$. -/
theorem sliceProj_sliceEmbed_mul {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    (e y : DivisionOctonionReal) (w : ℂ) :
    sliceProj I e (sliceEmbed I w * y) = w * sliceProj I e y := by
  rw [sliceEmbed_def, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  apply Complex.ext
  · simp only [sliceProj, inner_add_left, real_inner_smul_left,
      inner_left_mul_of_mem_imaginaryUnitSphere hI y e, Complex.mul_re]
    ring
  · simp only [sliceProj, inner_add_left, real_inner_smul_left,
      inner_mul_mul_left I y e, hI.2, one_pow, Complex.mul_im]
    ring

private lemma inner_self_left_mul_eq_zero {I : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) (e : DivisionOctonionReal) :
    ⟪e, I * e⟫ = 0 := by
  have h1 : ⟪I * e, e⟫ = -⟪e, I * e⟫ :=
    inner_left_mul_of_mem_imaginaryUnitSphere hI e e
  have h2 : ⟪I * e, e⟫ = ⟪e, I * e⟫ := real_inner_comm _ _
  linarith

/-- Bessel inequality for `sliceProj` with a unit direction: if $I \in \mathbb{S}_{\mathbb{O}}$
and $\|e\| = 1$, then $|\pi_{I, e}(y)| \le \|y\|$. -/
theorem norm_sliceProj_le {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    {e : DivisionOctonionReal} (he : ‖e‖ = 1) (y : DivisionOctonionReal) :
    ‖sliceProj I e y‖ ≤ ‖y‖ := by
  have horth : ⟪e, I * e⟫ = 0 := inner_self_left_mul_eq_zero hI e
  have hIe : ‖I * e‖ = 1 := by rw [norm_mul, hI.2, he, mul_one]
  set p : DivisionOctonionReal := ⟪y, e⟫ • e + ⟪y, I * e⟫ • (I * e)
  have hnonneg : 0 ≤ ‖y - p‖ ^ 2 := sq_nonneg _
  have hp_sq : ‖p‖ ^ 2 = ⟪y, e⟫ ^ 2 + ⟪y, I * e⟫ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, he, hIe, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero, mul_zero,
      add_zero]
  have hyp : ⟪y, p⟫ = ⟪y, e⟫ ^ 2 + ⟪y, I * e⟫ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, sq, sq]
  rw [norm_sub_sq_real, hp_sq, hyp] at hnonneg
  have hsq : ‖sliceProj I e y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sliceProj_re, sliceProj_im, ← sq, ← sq]
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg y)

/-- General Bessel bound for `sliceProj`: $|\pi_{I, e}(y)| \le \|y\| \|e\|$ for all
$I \in \mathbb{S}_{\mathbb{O}}$ and $e, y \in \mathbb{O}$. -/
theorem norm_sliceProj_le_mul_norm {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    (e y : DivisionOctonionReal) :
    ‖sliceProj I e y‖ ≤ ‖y‖ * ‖e‖ := by
  by_cases he : e = 0
  · subst he
    have h0 : sliceProj I 0 y = 0 := by apply Complex.ext <;> simp [sliceProj]
    rw [h0, norm_zero, norm_zero, mul_zero]
  · have hpos : 0 < ‖e‖ := norm_pos_iff.mpr he
    have hu : ‖‖e‖⁻¹ • e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hbound := norm_sliceProj_le hI hu y
    have hsmul : sliceProj I (‖e‖⁻¹ • e) y = (‖e‖⁻¹ : ℂ) * sliceProj I e y := by
      apply Complex.ext <;>
        simp [sliceProj, mul_smul_comm, real_inner_smul_right, Complex.mul_re, Complex.mul_im]
    rw [hsmul, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hbound
    exact (inv_mul_le_iff₀' hpos).mp hbound

/-- The standard $\mathbf{i}$-splitting $4$-frame $(e_0, e_1, e_2, e_3)$ in $\mathbb{O}$, where
$e_0 = 1$, $e_1 = \mathbf{j}$, $e_2 = \ell = (0, 1)$, and $e_3 = (0, \mathbf{j})$. -/
def splittingFrame : Fin 4 → DivisionOctonionReal
  | 0 => 1
  | 1 => ⟨⟨0, 0, 1, 0⟩, 0⟩
  | 2 => ⟨0, 1⟩
  | 3 => ⟨0, ⟨0, 0, 1, 0⟩⟩

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.splittingFrame`. -/
theorem splittingFrame_def :
    splittingFrame = ![1, ⟨⟨0, 0, 1, 0⟩, 0⟩, ⟨0, 1⟩, ⟨0, ⟨0, 0, 1, 0⟩⟩] := by
  ext m <;> fin_cases m <;> rfl

/-- First element `splittingFrame 0 = 1`. -/
@[simp, grind =]
theorem splittingFrame_zero : splittingFrame 0 = 1 := rfl

/-- Second element `splittingFrame 1 = ⟨⟨0, 0, 1, 0⟩, 0⟩`. -/
@[simp, grind =]
theorem splittingFrame_one : splittingFrame 1 = ⟨⟨0, 0, 1, 0⟩, 0⟩ := rfl

/-- Third element `splittingFrame 2 = ⟨0, 1⟩`. -/
@[simp, grind =]
theorem splittingFrame_two : splittingFrame 2 = ⟨0, 1⟩ := rfl

/-- Fourth element `splittingFrame 3 = ⟨0, ⟨0, 0, 1, 0⟩⟩`. -/
@[simp, grind =]
theorem splittingFrame_three : splittingFrame 3 = ⟨0, ⟨0, 0, 1, 0⟩⟩ := rfl

/-- Every vector in the standard $\mathbf{i}$-splitting frame has unit norm. -/
theorem norm_splittingFrame (m : Fin 4) : ‖splittingFrame m‖ = 1 := by
  fin_cases m <;> simp [norm_eq_sqrt_normSq, normSq_def, Quaternion.normSq_def']

/-- Orthogonal $4$-frame reconstruction along $I_0 = \mathbf{i}$:
$y = \sum_{m=0}^3 \iota_{\mathbf{i}}(\pi_{\mathbf{i}, e_m}(y))\,e_m$ for all
$y \in \mathbb{O}$. -/
theorem sum_sliceEmbed_imI_sliceProj_splittingFrame (y : DivisionOctonionReal) :
    ∑ m : Fin 4,
      sliceEmbed ⟨⟨0, 1, 0, 0⟩, 0⟩
        (sliceProj ⟨⟨0, 1, 0, 0⟩, 0⟩ (splittingFrame m) y) * splittingFrame m = y := by
  set I₀ : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩
  have h0 : sliceProj I₀ (splittingFrame 0) y = ⟨y.fst.re, y.fst.imI⟩ := by
    apply Complex.ext
    · rw [sliceProj_re, real_inner_eq_re_mul_star]; simp
    · rw [sliceProj_im, real_inner_eq_re_mul_star]; simp [I₀]
  have h1 : sliceProj I₀ (splittingFrame 1) y = ⟨y.fst.imJ, y.fst.imK⟩ := by
    apply Complex.ext
    · rw [sliceProj_re, real_inner_eq_re_mul_star]; simp
    · rw [sliceProj_im, real_inner_eq_re_mul_star]; simp [I₀]
  have h2 : sliceProj I₀ (splittingFrame 2) y = ⟨y.snd.re, y.snd.imI⟩ := by
    apply Complex.ext
    · rw [sliceProj_re, real_inner_eq_re_mul_star]; simp
    · rw [sliceProj_im, real_inner_eq_re_mul_star]; simp [I₀]
  have h3 : sliceProj I₀ (splittingFrame 3) y = ⟨y.snd.imJ, -y.snd.imK⟩ := by
    apply Complex.ext
    · rw [sliceProj_re, real_inner_eq_re_mul_star]; simp
    · rw [sliceProj_im, real_inner_eq_re_mul_star]; simp [I₀]
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  ext <;> simp [I₀, sliceEmbed_def]

/-- Slice representation of an arbitrary octonion: every $x \in \mathbb{O}$ can be written as
$x = \iota_I(z)$ for some $I \in \mathbb{S}_{\mathbb{O}}$ and $z \in \mathbb{C}$ with
$\|z\| = \|x\|$ and $\mathrm{Re}(z) = \mathrm{Re}(x)$. -/
theorem exists_mem_imaginaryUnitSphere_sliceEmbed_eq (x : DivisionOctonionReal) :
    ∃ I ∈ imaginaryUnitSphere, ∃ z : ℂ,
      sliceEmbed I z = x ∧ ‖z‖ = ‖x‖ ∧ z.re = x.fst.re := by
  have hx_decomp : x = x.fst.re • (1 : DivisionOctonionReal) +
      (x - x.fst.re • (1 : DivisionOctonionReal)) := (add_sub_cancel _ _).symm
  obtain ⟨I, hI, hslice⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_add x.fst.re
    (sub_re_smul_one_mem_imaginary x)
  rw [← hx_decomp] at hslice
  set z : ℂ := ⟨x.fst.re, ‖x - x.fst.re • (1 : DivisionOctonionReal)‖⟩
  refine ⟨I, hI, z, hslice, ?_, rfl⟩
  rw [← norm_sliceEmbed hI z, hslice]

private lemma eq_zero_of_forall_inner_eq_zero {x : DivisionOctonionReal}
    (hx : ∀ e : DivisionOctonionReal, ⟪x, e⟫ = 0) : x = 0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [real_inner_self_eq_norm_sq] using hx x))

/-- Two octonions with identical `sliceProj I e` projections for all $e \in \mathbb{O}$ coincide.
-/
theorem eq_of_forall_sliceProj_eq {I x y : DivisionOctonionReal}
    (h : ∀ e : DivisionOctonionReal, sliceProj I e x = sliceProj I e y) : x = y := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_inner_eq_zero fun e ↦ ?_
  rw [inner_sub_left, ← sliceProj_re I e x, ← sliceProj_re I e y, h e, sub_self]

end SliceProjection

/-! ### 2. Splitting Lemma, Slice Liouville, Identity Principle, and Representation Formula -/

section SplittingAndRepresentation

/-- **Octonionic Splitting Lemma (pointwise derivative)**: if $f$ has left slice derivative $b$
along $I$ at $z$, then $w \mapsto \pi_{I, e}(f(\iota_I(w)))$ is complex differentiable at $z$
with complex derivative $\pi_{I, e}(b)$. -/
theorem hasDerivAt_sliceProj_of_hasLeftSliceDerivAt
    {f : DivisionOctonionReal → DivisionOctonionReal} {b I : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) {z : ℂ} (hf : HasLeftSliceDerivAt f b I z)
    (e : DivisionOctonionReal) :
    HasDerivAt (fun w : ℂ ↦ sliceProj I e (f (sliceEmbed I w))) (sliceProj I e b) z := by
  rw [hasLeftSliceDerivAt_iff] at hf
  have hcomp : HasFDerivAt (fun w : ℂ ↦ sliceProj I e (f (sliceEmbed I w)))
      ((sliceProjCLM I e).comp (leftSliceDerivMap I b)) z := by
    have hfun : (fun w : ℂ ↦ sliceProj I e (f (sliceEmbed I w))) =
        ⇑(sliceProjCLM I e) ∘ (fun w ↦ f (sliceEmbed I w)) :=
      funext fun w ↦ (sliceProjCLM_apply I e _).symm
    rw [hfun]
    exact (sliceProjCLM I e).hasFDerivAt.comp z hf
  rw [hasDerivAt_iff_isLittleO]
  refine hcomp.isLittleO.congr' (Eventually.of_forall fun w ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, sliceProjCLM_apply,
    leftSliceDerivMap_apply, sliceProj_sliceEmbed_mul hI, smul_eq_mul]

/-- If $f$ is left slice regular on $U$, then $w \mapsto \pi_{I, e}(f(\iota_I(w)))$ is complex
holomorphic on $U_I$. -/
theorem differentiableOn_sliceProj {f : DivisionOctonionReal → DivisionOctonionReal}
    {U : Set DivisionOctonionReal} (hf : IsLeftSliceRegularOn f U)
    {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere) (e : DivisionOctonionReal) :
    DifferentiableOn ℂ (fun w : ℂ ↦ sliceProj I e (f (sliceEmbed I w))) (slicePreimage U I) := by
  intro z hz
  obtain ⟨b, hb⟩ := hf hI z hz
  exact (hasDerivAt_sliceProj_of_hasLeftSliceDerivAt hI hb e).differentiableAt
    |>.differentiableWithinAt

private lemma sliceEmbed_mul_assoc {I : DivisionOctonionReal} (w₁ w₂ : ℂ)
    (b : DivisionOctonionReal) :
    (sliceEmbed I w₁ * sliceEmbed I w₂) * b = sliceEmbed I w₁ * (sliceEmbed I w₂ * b) := by
  simp only [sliceEmbed_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    left_alternative I b]

private lemma hasFDerivAt_sliceEmbed_mul {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    (e : DivisionOctonionReal) {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    HasFDerivAt (fun w : ℂ ↦ sliceEmbed I (g w) * e)
      (leftSliceDerivMap I (sliceEmbed I (deriv g z) * e)) z := by
  set L : ℂ →L[ℝ] DivisionOctonionReal := (mulL.flip e).comp (sliceEmbedCLM I)
  have hfun : (fun w : ℂ ↦ sliceEmbed I (g w) * e) = ⇑L ∘ g := funext fun w ↦ by simp [L]
  rw [hfun]
  refine (L.hasFDerivAt.comp z (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun h : ℂ ↦ ?_)
  simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.flip_apply, mulL_apply, sliceEmbedCLM_apply, smul_eq_mul,
    leftSliceDerivMap_apply]
  rw [sliceEmbed_mul hI h (deriv g z)]
  exact sliceEmbed_mul_assoc h (deriv g z) e

/-- **Octonionic Splitting Lemma (full equivalence along $\mathbf{i}$)**: on an open set
$V \subseteq \mathbb{C}$, $f$ has a left slice derivative along $\mathbf{i}$ at every point of $V$
if and only if each of the four coordinate projections
$z \mapsto \pi_{\mathbf{i}, e_m}(f(\iota_{\mathbf{i}}(z)))$ ($m \in \mathrm{Fin}\,4$) is complex
holomorphic on $V$. -/
theorem isLeftSliceRegularOn_imI_iff_holomorphic_splittingFrame
    {f : DivisionOctonionReal → DivisionOctonionReal} {V : Set ℂ} (hV : IsOpen V) :
    (∀ z ∈ V, ∃ b : DivisionOctonionReal,
      HasLeftSliceDerivAt f b ⟨⟨0, 1, 0, 0⟩, 0⟩ z) ↔
      ∀ m : Fin 4, DifferentiableOn ℂ
        (fun z : ℂ ↦
          sliceProj ⟨⟨0, 1, 0, 0⟩, 0⟩ (splittingFrame m)
            (f (sliceEmbed ⟨⟨0, 1, 0, 0⟩, 0⟩ z))) V := by
  set I₀ : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩
  have hI₀ : I₀ ∈ imaginaryUnitSphere := imI_mem_imaginaryUnitSphere
  constructor
  · intro hf m z hz
    obtain ⟨b, hb⟩ := hf z hz
    exact (hasDerivAt_sliceProj_of_hasLeftSliceDerivAt hI₀ hb (splittingFrame m)).differentiableAt
      |>.differentiableWithinAt
  · intro hhol z hz
    have hm : ∀ m : Fin 4, HasFDerivAt
        (fun w : ℂ ↦
          sliceEmbed I₀ (sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ w))) *
            splittingFrame m)
        (leftSliceDerivMap I₀
          (sliceEmbed I₀
            (deriv (fun w : ℂ ↦ sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ w))) z) *
            splittingFrame m)) z := fun m ↦
      hasFDerivAt_sliceEmbed_mul hI₀ (splittingFrame m)
        ((hhol m).differentiableAt (hV.mem_nhds hz))
    refine ⟨∑ m : Fin 4,
      sliceEmbed I₀
        (deriv (fun w : ℂ ↦ sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ w))) z) *
        splittingFrame m, ?_⟩
    rw [hasLeftSliceDerivAt_iff]
    have hfun : (fun w : ℂ ↦ f (sliceEmbed I₀ w)) =
        fun w : ℂ ↦ ∑ m : Fin 4,
          sliceEmbed I₀ (sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ w))) *
            splittingFrame m :=
      funext fun w ↦ (sum_sliceEmbed_imI_sliceProj_splittingFrame (f (sliceEmbed I₀ w))).symm
    rw [hfun]
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hm m
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun h : ℂ ↦ ?_)
    simp only [FunLike.coe_sum, Finset.sum_apply, leftSliceDerivMap_apply, Finset.mul_sum]

/-- **Octonionic Slice Liouville Theorem**: a bounded left slice regular function on all of
$\mathbb{O}$ is constant. -/
theorem eq_const_of_isLeftSliceRegularOn_univ_of_bounded
    {f : DivisionOctonionReal → DivisionOctonionReal} (hf : IsLeftSliceRegularOn f Set.univ)
    {M : ℝ} (hM : ∀ x : DivisionOctonionReal, ‖f x‖ ≤ M) (x : DivisionOctonionReal) :
    f x = f 0 := by
  have hx_decomp : x = x.fst.re • (1 : DivisionOctonionReal) +
      (x - x.fst.re • (1 : DivisionOctonionReal)) := (add_sub_cancel _ _).symm
  obtain ⟨I, hI, hslice⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_add x.fst.re
    (sub_re_smul_one_mem_imaginary x)
  rw [← hx_decomp] at hslice
  rw [← hslice, ← sliceEmbed_zero I]
  refine @eq_of_forall_sliceProj_eq I _ _ fun e ↦ ?_
  let g : ℂ → ℂ := fun w ↦ sliceProj I e (f (sliceEmbed I w))
  have hg_diff : Differentiable ℂ g := by
    rw [← differentiableOn_univ]
    have hpre : slicePreimage (Set.univ : Set DivisionOctonionReal) I = Set.univ := rfl
    simpa [hpre] using differentiableOn_sliceProj hf hI e
  refine hg_diff.apply_eq_apply_of_bounded
    (Metric.isBounded_range_iff.mpr ⟨M * ‖e‖ + M * ‖e‖, fun w₁ w₂ ↦ ?_⟩) _ 0
  have hb : ∀ w : ℂ, ‖g w‖ ≤ M * ‖e‖ := fun w ↦
    (norm_sliceProj_le_mul_norm hI e _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg e))
  exact (dist_le_norm_add_norm (g w₁) (g w₂)).trans (add_le_add (hb w₁) (hb w₂))

/-- For an axially symmetric slice domain $U \subseteq \mathbb{O}$ and
$I \in \mathbb{S}_{\mathbb{O}}$, the slice preimage $U_I = \iota_I^{-1}(U)$ is preconnected in
$\mathbb{C}$. -/
theorem isPreconnected_slicePreimage_of_isSliceDomain
    {U : Set DivisionOctonionReal} (hU_sym : IsAxiallySymmetric U)
    (hU_dom : IsSliceDomain U) {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere) :
    IsPreconnected (slicePreimage U I) :=
  (isSliceDomain_of_isAxiallySymmetric hU_sym hU_dom.1 hU_dom.2.1 hU_dom.2.2.1).2.2.2 I hI

/-- **Octonionic Identity Principle**: if $f, g$ are left slice regular on an axially symmetric
slice domain $U \subseteq \mathbb{O}$ and $\{t \in \mathbb{R} \mid t \cdot 1 \in U,\; t \ne x_0,\;
f(t \cdot 1) = g(t \cdot 1)\}$ accumulates at $x_0$ ($x_0 \cdot 1 \in U$), then $f = g$ on $U$.
-/
theorem eqOn_of_isLeftSliceRegularOn_of_accPt_real
    {f g : DivisionOctonionReal → DivisionOctonionReal} {U : Set DivisionOctonionReal}
    (hU_sym : IsAxiallySymmetric U) (hU_dom : IsSliceDomain U)
    (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U)
    {x₀ : ℝ} (hx₀ : x₀ • (1 : DivisionOctonionReal) ∈ U)
    (hacc : ClusterPt x₀
      (𝓟 {t : ℝ | t • (1 : DivisionOctonionReal) ∈ U ∧ t ≠ x₀ ∧
        f (t • (1 : DivisionOctonionReal)) = g (t • (1 : DivisionOctonionReal))})) :
    Set.EqOn f g U := by
  have hU_open : IsOpen U := hU_dom.1
  intro x hx
  have hx_decomp : x = x.fst.re • (1 : DivisionOctonionReal) +
      (x - x.fst.re • (1 : DivisionOctonionReal)) := (add_sub_cancel _ _).symm
  obtain ⟨K, hK, hslice⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_add x.fst.re
    (sub_re_smul_one_mem_imaginary x)
  rw [← hx_decomp] at hslice
  set z : ℂ := ⟨x.fst.re, ‖x - x.fst.re • (1 : DivisionOctonionReal)‖⟩
  have hzS : z ∈ slicePreimage U K := by rwa [mem_slicePreimage_iff, hslice]
  have hx₀S : (x₀ : ℂ) ∈ slicePreimage U K := by
    rwa [mem_slicePreimage_iff, sliceEmbed_ofReal]
  have hS_open : IsOpen (slicePreimage U K) := isOpen_slicePreimage hU_open K
  have hS_pre : IsPreconnected (slicePreimage U K) :=
    isPreconnected_slicePreimage_of_isSliceDomain hU_sym hU_dom hK
  rw [← hslice]
  refine @eq_of_forall_sliceProj_eq K _ _ fun e ↦ ?_
  let φ : ℂ → ℂ := fun w ↦ sliceProj K e (f (sliceEmbed K w) - g (sliceEmbed K w))
  have hφ_diff : DifferentiableOn ℂ φ (slicePreimage U K) :=
    differentiableOn_sliceProj (hf.sub hg) hK e
  have hφ_an : AnalyticOnNhd ℂ φ (slicePreimage U K) := hφ_diff.analyticOnNhd hS_open
  have hmem_clos : (x₀ : ℂ) ∈ closure ({w | φ w = 0} \ {(x₀ : ℂ)}) := by
    rw [mem_closure_iff_clusterPt]
    have hmap : ClusterPt (x₀ : ℂ)
        (Filter.map (fun t : ℝ ↦ (t : ℂ))
          (𝓟 {t : ℝ | t • (1 : DivisionOctonionReal) ∈ U ∧ t ≠ x₀ ∧
            f (t • (1 : DivisionOctonionReal)) = g (t • (1 : DivisionOctonionReal))})) :=
      NeBot.mono (NeBot.map hacc Complex.ofReal)
        (Filter.map_inf_le.trans
          (inf_le_inf_right _ Complex.continuous_ofReal.continuousAt.tendsto))
    refine hmap.mono (le_principal_iff.mpr (mem_map.mpr ?_))
    refine mem_of_superset (mem_principal_self _) ?_
    rintro t ⟨_, htx₀, hteq⟩
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, φ]
    refine ⟨?_, fun h ↦ htx₀ (Complex.ofReal_injective h)⟩
    rw [sliceEmbed_ofReal, hteq, sub_self]
    simp [sliceProj, Complex.ext_iff]
  have hφ_eq := hφ_an.eqOn_zero_of_preconnected_of_mem_closure hS_pre hx₀S hmem_clos hzS
  have h0 : φ z = 0 := hφ_eq
  rw [Complex.ext_iff] at h0
  simpa [φ, sliceProj, inner_sub_left, sub_eq_zero] using h0

/-- **Octonionic Identity Principle (real-slice version)**: if two left slice regular functions
on an axially symmetric slice domain $U \subseteq \mathbb{O}$ agree on
$U \cap (\mathbb{R} \cdot 1)$, then they agree on all of $U$. -/
theorem eqOn_of_isLeftSliceRegularOn_of_eqOn_real
    {f g : DivisionOctonionReal → DivisionOctonionReal} {U : Set DivisionOctonionReal}
    (hU_sym : IsAxiallySymmetric U) (hU_dom : IsSliceDomain U)
    (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U)
    (hreal : ∀ t : ℝ, t • (1 : DivisionOctonionReal) ∈ U →
      f (t • (1 : DivisionOctonionReal)) = g (t • (1 : DivisionOctonionReal))) :
    Set.EqOn f g U := by
  have hU_open : IsOpen U := hU_dom.1
  obtain ⟨_, ht₀U, x₀, rfl⟩ := hU_dom.2.2.1
  have hcont_real : Continuous fun t : ℝ ↦ t • (1 : DivisionOctonionReal) :=
    continuous_id.smul continuous_const
  have hopen_real : IsOpen {t : ℝ | t • (1 : DivisionOctonionReal) ∈ U} :=
    hU_open.preimage hcont_real
  have hacc : ClusterPt x₀
      (𝓟 {t : ℝ | t • (1 : DivisionOctonionReal) ∈ U ∧ t ≠ x₀ ∧
        f (t • (1 : DivisionOctonionReal)) = g (t • (1 : DivisionOctonionReal))}) := by
    rw [clusterPt_principal_iff]
    intro V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV (hopen_real.mem_nhds ht₀U))
    have hdist : dist (x₀ + ε / 2) x₀ < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hUmem : (x₀ + ε / 2) • (1 : DivisionOctonionReal) ∈ U := (hball hdist).2
    refine ⟨x₀ + ε / 2, (hball hdist).1, hUmem, ?_, hreal _ hUmem⟩
    linarith
  exact eqOn_of_isLeftSliceRegularOn_of_accPt_real hU_sym hU_dom hf hg ht₀U hacc

private lemma circularization_slicePreimage_of_isAxiallySymmetric
    {U : Set DivisionOctonionReal} (hU : IsAxiallySymmetric U)
    {J : DivisionOctonionReal} (hJ : J ∈ imaginaryUnitSphere) :
    circularization (slicePreimage U J) = U := by
  ext x
  constructor
  · rintro ⟨I, hI, z, hz, rfl⟩
    exact hU hz (sliceEmbed_mem_axialSphere hI hJ z)
  · intro hx
    rw [mem_circularization_iff_sliceCoord_mem
      (isConjInvariant_slicePreimage_of_isAxiallySymmetric hU hJ)]
    exact hU hx (sliceEmbed_sliceCoord_mem_axialSphere hJ x)

private lemma exists_holomorphicStemPair_of_isLeftSliceRegularOn
    {f : DivisionOctonionReal → DivisionOctonionReal} {U : Set DivisionOctonionReal}
    (hU_sym : IsAxiallySymmetric U) (hU_open : IsOpen U)
    (hf : IsLeftSliceRegularOn f U) {J : DivisionOctonionReal} (hJ : J ∈ imaginaryUnitSphere) :
    let D := slicePreimage U J
    let F₁ : ℂ → DivisionOctonionReal :=
      fun w ↦ (1 / 2 : ℝ) • (f (sliceEmbed J w) + f (sliceEmbed J (star w)))
    let F₂ : ℂ → DivisionOctonionReal :=
      fun w ↦ (1 / 2 : ℝ) • (J * (f (sliceEmbed J (star w)) - f (sliceEmbed J w)))
    IsHolomorphicStemPair D F₁ F₂ := by
  intro D F₁ F₂
  have hD_open : IsOpen D := isOpen_slicePreimage hU_open J
  have hD_conj : Complex.IsConjInvariant D :=
    isConjInvariant_slicePreimage_of_isAxiallySymmetric hU_sym hJ
  have hII : J * J = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hJ
  refine ⟨hD_open, hD_conj, ?_, ?_⟩
  · intro w _
    refine ⟨?_, ?_⟩
    · simp only [F₁, star_star, add_comm]
    · simp only [F₂, star_star, ← neg_sub (f (sliceEmbed J (star w))), mul_neg, smul_neg]
  · intro w hw
    have hw_star : star w ∈ D := hD_conj hw
    obtain ⟨b₁, hb₁⟩ := hf hJ w hw
    obtain ⟨b₂, hb₂⟩ := hf hJ (star w) hw_star
    rw [hasLeftSliceDerivAt_iff] at hb₁ hb₂
    have hb₂_conj : HasFDerivAt (fun u : ℂ ↦ f (sliceEmbed J (star u)))
        ((leftSliceDerivMap J b₂).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w :=
      hb₂.comp w (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
    have hd₁ : HasFDerivAt F₁
        ((1 / 2 : ℝ) •
          (leftSliceDerivMap J b₁ +
            (leftSliceDerivMap J b₂).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)))
        w :=
      (hb₁.add hb₂_conj).const_smul (1 / 2 : ℝ)
    have hd₂ : HasFDerivAt F₂
        ((1 / 2 : ℝ) •
          ((mulL J).comp
            ((leftSliceDerivMap J b₂).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) -
              leftSliceDerivMap J b₁))) w := by
      have hsub : HasFDerivAt
          (fun u : ℂ ↦ f (sliceEmbed J (star u)) - f (sliceEmbed J u))
          ((leftSliceDerivMap J b₂).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) -
            leftSliceDerivMap J b₁) w :=
        hb₂_conj.sub hb₁
      have hfun : F₂ =
          (1 / 2 : ℝ) • ⇑(mulL J) ∘ fun u : ℂ ↦
            f (sliceEmbed J (star u)) - f (sliceEmbed J u) :=
        funext fun u ↦ by simp [F₂]
      rw [hfun]
      exact ((mulL J).hasFDerivAt.comp w hsub).const_smul (1 / 2 : ℝ)
    refine ⟨hd₁.differentiableAt, hd₂.differentiableAt, ?_, ?_⟩
    · rw [hd₁.fderiv, hd₂.fderiv]
      simp only [smul_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        sub_apply, leftSliceDerivMap_apply, sliceEmbed_one, one_mul, sliceEmbed_I, mulL_apply]
      have hconj1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := by simp
      have hconjI : (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I = -Complex.I := by simp
      rw [hconj1, hconjI, sliceEmbed_one, sliceEmbed_neg, sliceEmbed_I, one_mul, neg_mul,
        mul_sub, mul_neg, ← left_alternative J b₂, hII, neg_mul, one_mul, neg_neg,
        ← left_alternative J b₁, hII, neg_mul, one_mul, sub_neg_eq_add, add_comm]
    · rw [hd₁.fderiv, hd₂.fderiv]
      simp only [smul_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        sub_apply, leftSliceDerivMap_apply, sliceEmbed_I, sliceEmbed_one, one_mul, mulL_apply,
        ← smul_neg]
      have hconj1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := by simp
      have hconjI : (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I = -Complex.I := by simp
      rw [hconj1, hconjI, sliceEmbed_one, sliceEmbed_neg, sliceEmbed_I, one_mul, neg_mul,
        mul_sub, neg_sub, sub_eq_add_neg, add_comm]

/-- **Octonionic Representation Formula**: on an axially symmetric slice domain
$U \subseteq \mathbb{O}$, any left slice regular function $f$ satisfies
$f(\iota_I(z)) = \frac{1}{2}(f(\iota_J(z)) + f(\iota_J(\bar{z}))) +
\frac{1}{2} I (J (f(\iota_J(\bar{z})) - f(\iota_J(z))))$ for all $I, J \in \mathbb{S}_{\mathbb{O}}$
and $z \in U_I$. -/
theorem leftSliceRegular_representation_formula
    {f : DivisionOctonionReal → DivisionOctonionReal} {U : Set DivisionOctonionReal}
    (hU_sym : IsAxiallySymmetric U) (hU_dom : IsSliceDomain U)
    (hf : IsLeftSliceRegularOn f U) {I J : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ slicePreimage U I) :
    f (sliceEmbed I z) =
      (1 / 2 : ℝ) • (f (sliceEmbed J z) + f (sliceEmbed J (star z))) +
        (1 / 2 : ℝ) • (I * (J * (f (sliceEmbed J (star z)) - f (sliceEmbed J z)))) := by
  set D := slicePreimage U J
  set F₁ : ℂ → DivisionOctonionReal :=
    fun w ↦ (1 / 2 : ℝ) • (f (sliceEmbed J w) + f (sliceEmbed J (star w)))
  set F₂ : ℂ → DivisionOctonionReal :=
    fun w ↦ (1 / 2 : ℝ) • (J * (f (sliceEmbed J (star w)) - f (sliceEmbed J w)))
  have hstem : IsHolomorphicStemPair D F₁ F₂ :=
    exists_holomorphicStemPair_of_isLeftSliceRegularOn hU_sym hU_dom.1 hf hJ
  have hcirc : U = circularization D :=
    (circularization_slicePreimage_of_isAxiallySymmetric hU_sym hJ).symm
  have hreg_ind : IsSliceRegularOn (inducedSliceFun F₁ F₂) U :=
    ⟨D, hcirc, F₁, F₂, hstem, Set.eqOn_refl _ _⟩
  have heq_on : Set.EqOn (inducedSliceFun F₁ F₂) f U := by
    refine eqOn_of_isLeftSliceRegularOn_of_eqOn_real hU_sym hU_dom
      hreg_ind.isLeftSliceRegularOn hf fun t htU ↦ ?_
    have htD : (t : ℂ) ∈ D := by rwa [mem_slicePreimage_iff, sliceEmbed_ofReal]
    rw [← sliceEmbed_ofReal J t, inducedSliceFun_sliceEmbed hstem.2.2.1 hJ htD]
    have hstar : star (t : ℂ) = (t : ℂ) := by simp
    simp only [F₁, F₂, hstar, sub_self, mul_zero, smul_zero, add_zero, ← two_smul ℝ,
      smul_smul]
    norm_num
  have hzD : z ∈ D := (slicePreimage_eq_of_isAxiallySymmetric hU_sym hI hJ).subset hz
  have hzU : sliceEmbed I z ∈ U := hz
  rw [← heq_on hzU, inducedSliceFun_sliceEmbed hstem.2.2.1 hI hzD]
  dsimp only [F₁, F₂]
  rw [mul_smul_comm]

/-- **Equivalence of Cullen and stem-function slice regularities**: on an axially symmetric slice
domain $U \subseteq \mathbb{O}$, $f$ is left slice regular on $U$ if and only if $f$ is slice
regular on $U$ via a holomorphic stem pair. -/
theorem isLeftSliceRegularOn_iff_isSliceRegularOn
    {f : DivisionOctonionReal → DivisionOctonionReal} {U : Set DivisionOctonionReal}
    (hU_sym : IsAxiallySymmetric U) (hU_dom : IsSliceDomain U) :
    IsLeftSliceRegularOn f U ↔ IsSliceRegularOn f U := by
  classical
  constructor
  · intro hf
    set I₀ : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩
    have hI₀ : I₀ ∈ imaginaryUnitSphere := imI_mem_imaginaryUnitSphere
    set D := slicePreimage U I₀
    set F₁ : ℂ → DivisionOctonionReal :=
      fun w ↦ (1 / 2 : ℝ) • (f (sliceEmbed I₀ w) + f (sliceEmbed I₀ (star w)))
    set F₂ : ℂ → DivisionOctonionReal :=
      fun w ↦ (1 / 2 : ℝ) • (I₀ * (f (sliceEmbed I₀ (star w)) - f (sliceEmbed I₀ w)))
    have hstem : IsHolomorphicStemPair D F₁ F₂ :=
      exists_holomorphicStemPair_of_isLeftSliceRegularOn hU_sym hU_dom.1 hf hI₀
    refine ⟨D, (circularization_slicePreimage_of_isAxiallySymmetric hU_sym hI₀).symm,
      F₁, F₂, hstem, fun x hx ↦ ?_⟩
    have hzx : sliceCoord x ∈ D := hU_sym hx (sliceEmbed_sliceCoord_mem_axialSphere hI₀ x)
    have hx_eq : x = sliceEmbed (if x - x.fst.re • 1 = 0 then I₀ else sliceImUnit x)
        (sliceCoord x) := by
      split_ifs with hv
      · have him0 : (sliceCoord x).im = 0 := by rw [sliceCoord_im, hv, norm_zero]
        rw [sliceEmbed_def, sliceCoord_re, him0, zero_smul, add_zero, ← sub_eq_zero.mp hv]
      · exact (re_smul_one_add_im_smul_sliceImUnit x).symm
    have hIu : (if x - x.fst.re • 1 = 0 then I₀ else sliceImUnit x) ∈ imaginaryUnitSphere := by
      split_ifs with hv
      · exact hI₀
      · exact sliceImUnit_mem_imaginaryUnitSphere hv
    have hzx' : sliceCoord x ∈
        slicePreimage U (if x - x.fst.re • 1 = 0 then I₀ else sliceImUnit x) :=
      (slicePreimage_eq_of_isAxiallySymmetric hU_sym hIu hI₀).symm.subset hzx
    conv_lhs => rw [hx_eq, leftSliceRegular_representation_formula hU_sym hU_dom hf hIu hI₀ hzx']
    conv_rhs => rw [hx_eq, inducedSliceFun_sliceEmbed hstem.2.2.1 hIu hzx]
    dsimp only [F₁, F₂]
    rw [mul_smul_comm]
  · exact IsSliceRegularOn.isLeftSliceRegularOn

/-- Convergent right-coefficient power series $g(x) = \sum_{n=0}^\infty x^n a_n$ are slice regular
on $B_{\mathbb{O}}(0, R)$ when $R > 0$. -/
theorem isSliceRegularOn_tsum_pow_mul {a : ℕ → DivisionOctonionReal} {R : ℝ} (hR : 0 < R)
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ ‖a n‖ * r ^ n) :
    IsSliceRegularOn (fun x ↦ ∑' n : ℕ, pow x n * a n)
      (Metric.ball (0 : DivisionOctonionReal) R) :=
  (isLeftSliceRegularOn_iff_isSliceRegularOn (isAxiallySymmetric_ball R)
    (isSliceDomain_ball hR)).mp (isLeftSliceRegularOn_tsum_pow_mul ha)

end SplittingAndRepresentation

end TauCeti.DivisionOctonionReal
