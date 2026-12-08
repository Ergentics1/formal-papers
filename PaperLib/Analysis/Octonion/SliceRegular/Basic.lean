module

public import PaperLib.Analysis.Octonion.Exponential

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# Slice Regular Functions on the Real Octonions: Stem Functions and Cullen Regularity

Foundational definitions and local properties of slice regular functions on the real division
octonions $\mathbb{O} = \mathrm{CayleyDickson}(\mathbb{H})$:

1. **Axial $6$-spheres, circularization, and stem functions**:
   - `TauCeti.DivisionOctonionReal.axialSphere`: the axial $6$-sphere
     $[p] = \{q \in \mathbb{O} \mid \mathrm{Re}(q) = \mathrm{Re}(p),\; \|q\| = \|p\|\}$.
   - `TauCeti.DivisionOctonionReal.IsAxiallySymmetric`: axial symmetry
     ($p \in U \implies [p] \subseteq U$).
   - `Complex.IsConjInvariant`: conjugation invariance of planar sets $D \subseteq \mathbb{C}$.
   - `TauCeti.DivisionOctonionReal.circularization`: circularization
     $\Omega_D = \{\iota_I(z) \mid I \in \mathbb{S}_{\mathbb{O}},\; z \in D\}$.
   - `TauCeti.DivisionOctonionReal.sliceCoord`, `TauCeti.DivisionOctonionReal.sliceImUnit`:
     polar-slice coordinates $(z_x, I_x)$ of $x \in \mathbb{O}$.
   - `TauCeti.DivisionOctonionReal.IsStemPair`,
     `TauCeti.DivisionOctonionReal.inducedSliceFun`,
     `TauCeti.DivisionOctonionReal.IsHolomorphicStemPair`,
     `TauCeti.DivisionOctonionReal.IsSliceRegularOn`: stem-function formulation of slice
     regularity ($\mathcal{SR}(U)$).
2. **Cullen slice differentiability, difference quotients, and power-series closure**:
   - `TauCeti.DivisionOctonionReal.leftSliceDerivMap`,
     `TauCeti.DivisionOctonionReal.HasLeftSliceDerivAt`,
     `TauCeti.DivisionOctonionReal.leftSliceDeriv`,
     `TauCeti.DivisionOctonionReal.slicePreimage`,
     `TauCeti.DivisionOctonionReal.IsLeftSliceRegularOn`,
     `TauCeti.DivisionOctonionReal.IsSliceDomain`: Cullen left slice derivative, slice preimage
     $U_I = \iota_I^{-1}(U)$, left slice regularity, and slice domains.
   - `TauCeti.DivisionOctonionReal.inducedSliceFun_sliceEmbed`: evaluation
     $\mathcal{I}(F_1, F_2)(\iota_I(z)) = F_1(z) + I F_2(z)$ on slices.
   - `TauCeti.DivisionOctonionReal.cullenCR_iff_hasLeftSliceDerivAt`: equivalence of left slice
     differentiability with the Cullen--Cauchy--Riemann equation
     $\partial_\alpha(f \circ \iota_I) + I\,\partial_\beta(f \circ \iota_I) = 0$.
   - `TauCeti.DivisionOctonionReal.tendsto_inv_sliceEmbed_mul_sub_iff_hasLeftSliceDerivAt`:
     non-associative difference-quotient characterization
     $\lim_{h \to 0} \iota_I(h)^{-1}(f(\iota_I(z + h)) - f(\iota_I(z))) = b$.
   - `TauCeti.DivisionOctonionReal.isLeftSliceRegularOn_tsum_pow_mul`,
     `TauCeti.DivisionOctonionReal.hasLeftSliceDerivAt_tsum_pow_mul`: termwise slice
     differentiability of convergent right-coefficient power series $\sum_{n=0}^\infty x^n a_n$.
   - `TauCeti.DivisionOctonionReal.IsSliceRegularOn.isLeftSliceRegularOn`,
     `TauCeti.DivisionOctonionReal.not_isLeftSliceRegularOn_star`: stem-regular functions are left
     slice regular, whereas octonionic conjugation $x \mapsto \bar{x}$ is nowhere left slice
     regular.

## Main declarations

- `TauCeti.DivisionOctonionReal.axialSphere`, `TauCeti.DivisionOctonionReal.IsAxiallySymmetric`,
  `Complex.IsConjInvariant`, `TauCeti.DivisionOctonionReal.circularization`.
- `TauCeti.DivisionOctonionReal.IsStemPair`, `TauCeti.DivisionOctonionReal.inducedSliceFun`,
  `TauCeti.DivisionOctonionReal.IsHolomorphicStemPair`,
  `TauCeti.DivisionOctonionReal.IsSliceRegularOn`.
- `TauCeti.DivisionOctonionReal.leftSliceDerivMap`,
  `TauCeti.DivisionOctonionReal.HasLeftSliceDerivAt`,
  `TauCeti.DivisionOctonionReal.leftSliceDeriv`,
  `TauCeti.DivisionOctonionReal.IsLeftSliceRegularOn`,
  `TauCeti.DivisionOctonionReal.IsSliceDomain`.
- `TauCeti.DivisionOctonionReal.inducedSliceFun_sliceEmbed`,
  `TauCeti.DivisionOctonionReal.cullenCR_iff_hasLeftSliceDerivAt`,
  `TauCeti.DivisionOctonionReal.tendsto_inv_sliceEmbed_mul_sub_iff_hasLeftSliceDerivAt`,
  `TauCeti.DivisionOctonionReal.isLeftSliceRegularOn_tsum_pow_mul`,
  `TauCeti.DivisionOctonionReal.IsSliceRegularOn.isLeftSliceRegularOn`,
  `TauCeti.DivisionOctonionReal.not_isLeftSliceRegularOn_star`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate Quaternion RealInnerProductSpace

namespace Complex

/-- A subset $D \subseteq \mathbb{C}$ is conjugation-invariant if $z \in D \implies \bar{z} \in D$.
-/
def IsConjInvariant (D : Set ℂ) : Prop :=
  ∀ ⦃z : ℂ⦄, z ∈ D → star z ∈ D

/-- Definitional characterization of `Complex.IsConjInvariant`. -/
@[simp, grind =]
theorem isConjInvariant_iff {D : Set ℂ} :
    IsConjInvariant D ↔ ∀ ⦃z : ℂ⦄, z ∈ D → star z ∈ D :=
  Iff.rfl

/-- Every open disc centered at $0$ is conjugation-invariant. -/
theorem isConjInvariant_ball (R : ℝ) : IsConjInvariant (Metric.ball (0 : ℂ) R) := by
  intro z hz
  simpa [mem_ball_zero_iff] using hz

/-- The whole complex plane is conjugation-invariant. -/
theorem isConjInvariant_univ : IsConjInvariant (Set.univ : Set ℂ) := fun _ _ ↦ Set.mem_univ _

end Complex

namespace TauCeti.DivisionOctonionReal

open CayleyDickson

/-! ### 1. Axial $6$-spheres, circularization, and stem functions -/

section AxialAndStem

/-- For $p \in \mathbb{O}$, the axial $6$-sphere through $p$ is
$[p] = \{q \in \mathbb{O} \mid \mathrm{Re}(q) = \mathrm{Re}(p),\; \|q\| = \|p\|\}$. -/
def axialSphere (p : DivisionOctonionReal) : Set DivisionOctonionReal :=
  {q : DivisionOctonionReal | q.fst.re = p.fst.re ∧ ‖q‖ = ‖p‖}

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.axialSphere`. -/
theorem axialSphere_def (p : DivisionOctonionReal) :
    axialSphere p = {q : DivisionOctonionReal | q.fst.re = p.fst.re ∧ ‖q‖ = ‖p‖} :=
  rfl

/-- Membership characterization of `TauCeti.DivisionOctonionReal.axialSphere`. -/
@[simp, grind =]
theorem mem_axialSphere_iff {p q : DivisionOctonionReal} :
    q ∈ axialSphere p ↔ q.fst.re = p.fst.re ∧ ‖q‖ = ‖p‖ :=
  Iff.rfl

/-- Every octonion belongs to its own axial $6$-sphere. -/
theorem self_mem_axialSphere (p : DivisionOctonionReal) : p ∈ axialSphere p :=
  ⟨rfl, rfl⟩

/-- Symmetry of axial $6$-sphere membership. -/
theorem mem_axialSphere_symm {p q : DivisionOctonionReal} (h : q ∈ axialSphere p) :
    p ∈ axialSphere q :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of axial $6$-sphere membership. -/
theorem mem_axialSphere_trans {p q r : DivisionOctonionReal}
    (hpq : q ∈ axialSphere p) (hqr : r ∈ axialSphere q) :
    r ∈ axialSphere p :=
  ⟨hqr.1.trans hpq.1, hqr.2.trans hpq.2⟩

/-- Any two elements of the same axial $6$-sphere have equal norms. -/
theorem norm_eq_of_mem_axialSphere {p q : DivisionOctonionReal} (h : q ∈ axialSphere p) :
    ‖q‖ = ‖p‖ :=
  h.2

/-- Two slice embeddings $\iota_I(z)$ and $\iota_J(z)$ for $I, J \in \mathbb{S}_{\mathbb{O}}$ lie
on the same axial $6$-sphere. -/
theorem sliceEmbed_mem_axialSphere {I J : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (z : ℂ) :
    sliceEmbed I z ∈ axialSphere (sliceEmbed J z) :=
  ⟨(re_sliceEmbed hI z).trans (re_sliceEmbed hJ z).symm,
    (norm_sliceEmbed hI z).trans (norm_sliceEmbed hJ z).symm⟩

/-- Conjugate slice embeddings $\iota_I(\bar{z})$ and $\iota_I(z)$ for
$I \in \mathbb{S}_{\mathbb{O}}$ lie on the same axial $6$-sphere. -/
theorem sliceEmbed_star_mem_axialSphere {I : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) (z : ℂ) :
    sliceEmbed I (star z) ∈ axialSphere (sliceEmbed I z) :=
  ⟨by simp [re_sliceEmbed hI], by simp [norm_sliceEmbed hI]⟩

/-- A subset $U \subseteq \mathbb{O}$ is axially symmetric if $p \in U$ implies $[p] \subseteq U$.
-/
def IsAxiallySymmetric (U : Set DivisionOctonionReal) : Prop :=
  ∀ ⦃p : DivisionOctonionReal⦄, p ∈ U → axialSphere p ⊆ U

/-- Definitional characterization of `TauCeti.DivisionOctonionReal.IsAxiallySymmetric`. -/
@[simp, grind =]
theorem isAxiallySymmetric_iff {U : Set DivisionOctonionReal} :
    IsAxiallySymmetric U ↔ ∀ ⦃p : DivisionOctonionReal⦄, p ∈ U → axialSphere p ⊆ U :=
  Iff.rfl

/-- Open balls centered at $0$ in $\mathbb{O}$ are axially symmetric. -/
theorem isAxiallySymmetric_ball (R : ℝ) :
    IsAxiallySymmetric (Metric.ball (0 : DivisionOctonionReal) R) := by
  intro p hp q hq
  rw [mem_ball_zero_iff] at hp ⊢
  rwa [hq.2]

/-- Closed balls centered at $0$ in $\mathbb{O}$ are axially symmetric. -/
theorem isAxiallySymmetric_closedBall (R : ℝ) :
    IsAxiallySymmetric (Metric.closedBall (0 : DivisionOctonionReal) R) := by
  intro p hp q hq
  rw [mem_closedBall_zero_iff] at hp ⊢
  rwa [hq.2]

/-- The whole octonion algebra $\mathbb{O}$ is axially symmetric. -/
theorem isAxiallySymmetric_univ : IsAxiallySymmetric (Set.univ : Set DivisionOctonionReal) :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- Intersection of two axially symmetric sets is axially symmetric. -/
theorem IsAxiallySymmetric.inter {U V : Set DivisionOctonionReal}
    (hU : IsAxiallySymmetric U) (hV : IsAxiallySymmetric V) :
    IsAxiallySymmetric (U ∩ V) :=
  fun _ hp _ hq ↦ ⟨hU hp.1 hq, hV hp.2 hq⟩

/-- The polar-slice complex coordinate $z_x = \mathrm{Re}(x) + i \|x - \mathrm{Re}(x) \cdot 1\|$ of
$x \in \mathbb{O}$. -/
noncomputable def sliceCoord (x : DivisionOctonionReal) : ℂ :=
  ⟨x.fst.re, ‖x - x.fst.re • (1 : DivisionOctonionReal)‖⟩

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.sliceCoord`. -/
theorem sliceCoord_def (x : DivisionOctonionReal) :
    sliceCoord x = ⟨x.fst.re, ‖x - x.fst.re • (1 : DivisionOctonionReal)‖⟩ :=
  rfl

/-- Real part of `TauCeti.DivisionOctonionReal.sliceCoord`. -/
@[simp, grind =]
theorem sliceCoord_re (x : DivisionOctonionReal) : (sliceCoord x).re = x.fst.re :=
  rfl

/-- Imaginary part of `TauCeti.DivisionOctonionReal.sliceCoord`. -/
@[simp, grind =]
theorem sliceCoord_im (x : DivisionOctonionReal) :
    (sliceCoord x).im = ‖x - x.fst.re • (1 : DivisionOctonionReal)‖ :=
  rfl

/-- The map `sliceCoord : DivisionOctonionReal → ℂ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sliceCoord : Continuous sliceCoord := by
  have hre : Continuous fun x : DivisionOctonionReal ↦ x.fst.re := by
    have htr : Continuous fun x : DivisionOctonionReal ↦ trace x / 2 :=
      (LinearMap.toContinuousLinearMap (trace : DivisionOctonionReal →ₗ[ℝ] ℝ)).continuous.div_const
        2
    exact htr.congr fun x ↦ by rw [trace_apply, mul_div_cancel_left₀ _ two_ne_zero]
  have him : Continuous fun x : DivisionOctonionReal ↦
      ‖x - x.fst.re • (1 : DivisionOctonionReal)‖ :=
    (continuous_id.sub (hre.smul continuous_const)).norm
  exact ((Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul (continuous_const (y := Complex.I)))).congr
      fun x ↦ by apply Complex.ext <;> simp

/-- The normalized imaginary direction $I_x = \|v\|^{-1} v$ (set to $0$ when $v = 0$) where
$v = x - \mathrm{Re}(x) \cdot 1$. -/
noncomputable def sliceImUnit (x : DivisionOctonionReal) : DivisionOctonionReal := by
  classical
  exact
    let v := x - x.fst.re • (1 : DivisionOctonionReal)
    if v = 0 then 0 else ‖v‖⁻¹ • v

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.sliceImUnit`. -/
theorem sliceImUnit_def (x : DivisionOctonionReal) :
    sliceImUnit x =
      let _ := Classical.propDecidable
      if x - x.fst.re • (1 : DivisionOctonionReal) = 0 then 0
      else ‖x - x.fst.re • (1 : DivisionOctonionReal)‖⁻¹ •
        (x - x.fst.re • (1 : DivisionOctonionReal)) := by
  classical
  rfl

/-- Every $x \in \mathbb{O}$ decomposes as $\mathrm{Re}(x)\cdot 1 + \mathrm{Im}(z_x) I_x$. -/
theorem re_smul_one_add_im_smul_sliceImUnit (x : DivisionOctonionReal) :
    x.fst.re • (1 : DivisionOctonionReal) + (sliceCoord x).im • sliceImUnit x = x := by
  classical
  rw [sliceImUnit_def, sliceCoord_im]
  set v := x - x.fst.re • (1 : DivisionOctonionReal)
  by_cases hv : v = 0
  · rw [ite_eq_left hv, smul_zero, add_zero, ← sub_eq_zero.mp hv]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [ite_eq_right hv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]

/-- When $x \notin \mathbb{R} \cdot 1$, $I_x \in \mathbb{S}_{\mathbb{O}}$ and
$\iota_{I_x}(z_x) = x$. -/
theorem sliceImUnit_mem_imaginaryUnitSphere {x : DivisionOctonionReal}
    (hx : x - x.fst.re • (1 : DivisionOctonionReal) ≠ 0) :
    sliceImUnit x ∈ imaginaryUnitSphere := by
  classical
  rw [sliceImUnit_def, ite_eq_right hx]
  have hpos : 0 < ‖x - x.fst.re • (1 : DivisionOctonionReal)‖ := norm_pos_iff.mpr hx
  refine ⟨Submodule.smul_mem _ _ (sub_re_smul_one_mem_imaginary x), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private theorem norm_sq_eq_re_sq_add_sub_re_smul_one_sq (y : DivisionOctonionReal) :
    ‖y‖ ^ 2 = y.fst.re ^ 2 + ‖y - y.fst.re • (1 : DivisionOctonionReal)‖ ^ 2 := by
  have hcross : imaginaryForm (y.fst.re • (1 : DivisionOctonionReal))
      (y - y.fst.re • (1 : DivisionOctonionReal)) = 0 := by
    rw [imaginaryForm_apply, smul_mul_assoc, one_mul, smul_fst, Quaternion.re_smul,
      mem_imaginary_iff_re.mp (sub_re_smul_one_mem_imaginary y), smul_zero, neg_zero]
  conv_lhs => rw [show y = y.fst.re • (1 : DivisionOctonionReal) +
    (y - y.fst.re • (1 : DivisionOctonionReal)) from (add_sub_cancel _ _).symm]
  rw [norm_sq_eq_normSq, normSq_add_of_mem _ (sub_re_smul_one_mem_imaginary y), hcross, mul_zero,
    add_zero, normSq_smul, map_one, mul_one, ← norm_sq_eq_normSq]

/-- Every $x \in \mathbb{O}$ satisfies $\iota_I(z_x) \in [x]$ for every
$I \in \mathbb{S}_{\mathbb{O}}$. -/
theorem sliceEmbed_sliceCoord_mem_axialSphere {I : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) (x : DivisionOctonionReal) :
    sliceEmbed I (sliceCoord x) ∈ axialSphere x := by
  refine ⟨by simp [re_sliceEmbed hI], ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sliceEmbed hI,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, sliceCoord_re, sliceCoord_im,
    norm_sq_eq_re_sq_add_sub_re_smul_one_sq x]

/-- The circularization $\Omega_D = \{x \in \mathbb{O} \mid \exists I \in \mathbb{S}_{\mathbb{O}},\;
\exists z \in D,\; x = \iota_I(z)\}$ of a planar subset $D \subseteq \mathbb{C}$. -/
def circularization (D : Set ℂ) : Set DivisionOctonionReal :=
  {x : DivisionOctonionReal | ∃ I ∈ imaginaryUnitSphere, ∃ z ∈ D, x = sliceEmbed I z}

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.circularization`. -/
theorem circularization_def (D : Set ℂ) :
    circularization D =
      {x : DivisionOctonionReal | ∃ I ∈ imaginaryUnitSphere, ∃ z ∈ D, x = sliceEmbed I z} :=
  rfl

/-- Membership characterization of `TauCeti.DivisionOctonionReal.circularization`. -/
@[simp, grind =]
theorem mem_circularization_iff {D : Set ℂ} {x : DivisionOctonionReal} :
    x ∈ circularization D ↔ ∃ I ∈ imaginaryUnitSphere, ∃ z ∈ D, x = sliceEmbed I z :=
  Iff.rfl

/-- For a conjugation-invariant set $D \subseteq \mathbb{C}$, $\iota_I(z) \in \Omega_D$ for all
$I \in \mathbb{S}_{\mathbb{O}}$ and $z \in D$. -/
theorem sliceEmbed_mem_circularization {D : Set ℂ} {I : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) {z : ℂ} (hz : z ∈ D) :
    sliceEmbed I z ∈ circularization D :=
  ⟨I, hI, z, hz, rfl⟩

/-- For a conjugation-invariant set $D \subseteq \mathbb{C}$, $x \in \Omega_D$ if and only if
$z_x \in D$. -/
theorem mem_circularization_iff_sliceCoord_mem {D : Set ℂ} (hD : Complex.IsConjInvariant D)
    {x : DivisionOctonionReal} :
    x ∈ circularization D ↔ sliceCoord x ∈ D := by
  classical
  constructor
  · rintro ⟨I, hI, z, hz, rfl⟩
    have hcoord_re : (sliceCoord (sliceEmbed I z)).re = z.re := by
      rw [sliceCoord_re, re_sliceEmbed hI]
    have hcoord_im : (sliceCoord (sliceEmbed I z)).im = |z.im| := by
      rw [sliceCoord_im, re_sliceEmbed hI, sliceEmbed_def, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, hI.2, mul_one]
    rcases le_total 0 z.im with him | him
    · have heq : sliceCoord (sliceEmbed I z) = z := by
        apply Complex.ext
        · exact hcoord_re
        · rw [hcoord_im, abs_of_nonneg him]
      rwa [heq]
    · have heq : sliceCoord (sliceEmbed I z) = star z := by
        apply Complex.ext
        · rw [Complex.star_def, Complex.conj_re]
          exact hcoord_re
        · rw [Complex.star_def, Complex.conj_im, hcoord_im, abs_of_nonpos him]
      rw [heq]
      exact hD hz
  · intro hzx
    by_cases hv : x - x.fst.re • (1 : DivisionOctonionReal) = 0
    · refine ⟨⟨⟨0, 1, 0, 0⟩, 0⟩, imI_mem_imaginaryUnitSphere, sliceCoord x, hzx, ?_⟩
      have him0 : (sliceCoord x).im = 0 := by rw [sliceCoord_im, hv, norm_zero]
      rw [sliceEmbed_def, sliceCoord_re, him0, zero_smul, add_zero, ← sub_eq_zero.mp hv]
    · refine ⟨sliceImUnit x, sliceImUnit_mem_imaginaryUnitSphere hv, sliceCoord x, hzx, ?_⟩
      exact (re_smul_one_add_im_smul_sliceImUnit x).symm

/-- The circularization of a conjugation-invariant subset $D \subseteq \mathbb{C}$ is axially
symmetric. -/
theorem isAxiallySymmetric_circularization {D : Set ℂ} (hD : Complex.IsConjInvariant D) :
    IsAxiallySymmetric (circularization D) := by
  intro p hp q hq
  rw [mem_circularization_iff_sliceCoord_mem hD] at hp ⊢
  have heq : sliceCoord q = sliceCoord p := by
    apply Complex.ext
    · exact hq.1
    · rw [sliceCoord_im, sliceCoord_im]
      have hp_orth := norm_sq_eq_re_sq_add_sub_re_smul_one_sq p
      have hq_orth := norm_sq_eq_re_sq_add_sub_re_smul_one_sq q
      rw [hq.1, hq.2] at hq_orth
      rw [hq.1]
      nlinarith [norm_nonneg (p - p.fst.re • (1 : DivisionOctonionReal)),
        norm_nonneg (q - p.fst.re • (1 : DivisionOctonionReal))]
  rwa [heq]

/-- The circularization of a conjugation-invariant open subset $D \subseteq \mathbb{C}$ is open in
$\mathbb{O}$. -/
theorem isOpen_circularization {D : Set ℂ} (hopen : IsOpen D)
    (hconj : Complex.IsConjInvariant D) :
    IsOpen (circularization D) := by
  have heq : circularization D = sliceCoord ⁻¹' D := by
    ext x
    exact mem_circularization_iff_sliceCoord_mem hconj
  rw [heq]
  exact hopen.preimage continuous_sliceCoord

/-- Circularization of the complex open disc `Metric.ball (0 : ℂ) R` is the octonion open ball
`Metric.ball (0 : DivisionOctonionReal) R`. -/
theorem circularization_ball (R : ℝ) :
    circularization (Metric.ball (0 : ℂ) R) = Metric.ball (0 : DivisionOctonionReal) R := by
  ext x
  rw [mem_circularization_iff_sliceCoord_mem (Complex.isConjInvariant_ball R),
    mem_ball_zero_iff, mem_ball_zero_iff]
  have hnorm : ‖sliceCoord x‖ = ‖x‖ := by
    rw [← norm_sliceEmbed imI_mem_imaginaryUnitSphere (sliceCoord x)]
    exact (sliceEmbed_sliceCoord_mem_axialSphere imI_mem_imaginaryUnitSphere x).2
  rw [hnorm]

/-- Circularization of `Set.univ : Set ℂ` is `Set.univ : Set DivisionOctonionReal`. -/
theorem circularization_univ :
    circularization (Set.univ : Set ℂ) = (Set.univ : Set DivisionOctonionReal) := by
  ext x
  simp [mem_circularization_iff_sliceCoord_mem Complex.isConjInvariant_univ]

/-- A pair of maps $F_1, F_2 : D \to \mathbb{O}$ on $D \subseteq \mathbb{C}$ is a stem pair if
$F_1(\bar{z}) = F_1(z)$ and $F_2(\bar{z}) = -F_2(z)$ for all $z \in D$. -/
def IsStemPair (D : Set ℂ) (F₁ F₂ : ℂ → DivisionOctonionReal) : Prop :=
  ∀ ⦃z : ℂ⦄, z ∈ D → F₁ (star z) = F₁ z ∧ F₂ (star z) = -F₂ z

/-- Definitional characterization of `TauCeti.DivisionOctonionReal.IsStemPair`. -/
@[simp, grind =]
theorem isStemPair_iff {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal} :
    IsStemPair D F₁ F₂ ↔ ∀ ⦃z : ℂ⦄, z ∈ D → F₁ (star z) = F₁ z ∧ F₂ (star z) = -F₂ z :=
  Iff.rfl

/-- For a stem pair $(F_1, F_2)$, $F_2$ vanishes on real points of $D$. -/
theorem IsStemPair.snd_eq_zero_of_im_eq_zero {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (h : IsStemPair D F₁ F₂) {z : ℂ} (hz : z ∈ D) (him : z.im = 0) :
    F₂ z = 0 := by
  have hconj : star z = z := by
    apply Complex.ext <;> simp [him]
  have hneg := (h hz).2
  rw [hconj] at hneg
  have h2 : (2 : ℝ) • F₂ z = 0 := by
    rw [two_smul]
    nth_rw 2 [hneg]
    exact add_neg_cancel (F₂ z)
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The left slice function $\mathcal{I}(F_1, F_2)(x) := F_1(z_x) + I_x F_2(z_x)$ induced by a pair
$F_1, F_2 : \mathbb{C} \to \mathbb{O}$. -/
noncomputable def inducedSliceFun (F₁ F₂ : ℂ → DivisionOctonionReal)
    (x : DivisionOctonionReal) : DivisionOctonionReal :=
  F₁ (sliceCoord x) + sliceImUnit x * F₂ (sliceCoord x)

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.inducedSliceFun`. -/
theorem inducedSliceFun_def (F₁ F₂ : ℂ → DivisionOctonionReal) (x : DivisionOctonionReal) :
    inducedSliceFun F₁ F₂ x = F₁ (sliceCoord x) + sliceImUnit x * F₂ (sliceCoord x) :=
  rfl

/-- Evaluation of $\mathcal{I}(F_1, F_2)$ on any slice $\iota_I(z)$
($I \in \mathbb{S}_{\mathbb{O}}$, $z \in D$) equals $F_1(z) + I F_2(z)$. -/
theorem inducedSliceFun_sliceEmbed {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (h : IsStemPair D F₁ F₂) {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ D) :
    inducedSliceFun F₁ F₂ (sliceEmbed I z) = F₁ z + I * F₂ z := by
  classical
  rw [inducedSliceFun_def]
  have hre : (sliceEmbed I z).fst.re = z.re := re_sliceEmbed hI z
  have hv : sliceEmbed I z - (sliceEmbed I z).fst.re • (1 : DivisionOctonionReal) = z.im • I := by
    rw [hre, sliceEmbed_def, add_sub_cancel_left]
  have hI0 : I ≠ 0 := ne_zero_of_mem_imaginaryUnitSphere hI
  rcases lt_trichotomy z.im 0 with him | him | him
  · have hne : sliceEmbed I z - (sliceEmbed I z).fst.re • (1 : DivisionOctonionReal) ≠ 0 := by
      rw [hv]
      exact smul_ne_zero him.ne hI0
    have hcoord : sliceCoord (sliceEmbed I z) = star z := by
      apply Complex.ext
      · rw [Complex.star_def, Complex.conj_re]
        exact hre
      · rw [Complex.star_def, Complex.conj_im, sliceCoord_im, hv, norm_smul,
          Real.norm_of_nonpos him.le, hI.2, mul_one]
    have himu : sliceImUnit (sliceEmbed I z) = -I := by
      rw [sliceImUnit_def, ite_eq_right hne, hv, norm_smul, Real.norm_of_nonpos him.le, hI.2,
        mul_one, inv_neg, neg_smul, smul_smul, inv_mul_cancel₀ him.ne, one_smul]
    rw [hcoord, himu, (h hz).1, (h hz).2, neg_mul_neg]
  · have hne : sliceEmbed I z - (sliceEmbed I z).fst.re • (1 : DivisionOctonionReal) = 0 := by
      rw [hv, him, zero_smul]
    have hcoord : sliceCoord (sliceEmbed I z) = z := by
      apply Complex.ext
      · exact hre
      · simp [hne, him]
    rw [sliceImUnit_def, ite_eq_left hne, hcoord, h.snd_eq_zero_of_im_eq_zero hz him, zero_mul,
      mul_zero]
  · have hne : sliceEmbed I z - (sliceEmbed I z).fst.re • (1 : DivisionOctonionReal) ≠ 0 := by
      rw [hv]
      exact smul_ne_zero him.ne' hI0
    have hcoord : sliceCoord (sliceEmbed I z) = z := by
      apply Complex.ext
      · exact hre
      · simp [hv, norm_smul, Real.norm_of_nonneg him.le, hI.2]
    have himu : sliceImUnit (sliceEmbed I z) = I := by
      rw [sliceImUnit_def, ite_eq_right hne, hv, norm_smul, Real.norm_of_nonneg him.le, hI.2,
        mul_one, smul_smul, inv_mul_cancel₀ him.ne', one_smul]
    rw [hcoord, himu]

/-- A stem pair $(F_1, F_2)$ on an open conjugation-invariant set $D \subseteq \mathbb{C}$ is a
holomorphic stem pair if $F_1, F_2$ are real Fr\'echet differentiable on $D$ and satisfy the
Cauchy--Riemann system $DF_1(z)(1) = DF_2(z)(i)$ and $DF_1(z)(i) = -DF_2(z)(1)$. -/
def IsHolomorphicStemPair (D : Set ℂ) (F₁ F₂ : ℂ → DivisionOctonionReal) : Prop :=
  IsOpen D ∧ Complex.IsConjInvariant D ∧ IsStemPair D F₁ F₂ ∧
    ∀ z ∈ D, DifferentiableAt ℝ F₁ z ∧ DifferentiableAt ℝ F₂ z ∧
      fderiv ℝ F₁ z 1 = fderiv ℝ F₂ z Complex.I ∧
      fderiv ℝ F₁ z Complex.I = -fderiv ℝ F₂ z 1

/-- Definitional characterization of `TauCeti.DivisionOctonionReal.IsHolomorphicStemPair`. -/
@[simp, grind =]
theorem isHolomorphicStemPair_iff {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal} :
    IsHolomorphicStemPair D F₁ F₂ ↔
      IsOpen D ∧ Complex.IsConjInvariant D ∧ IsStemPair D F₁ F₂ ∧
        ∀ z ∈ D, DifferentiableAt ℝ F₁ z ∧ DifferentiableAt ℝ F₂ z ∧
          fderiv ℝ F₁ z 1 = fderiv ℝ F₂ z Complex.I ∧
          fderiv ℝ F₁ z Complex.I = -fderiv ℝ F₂ z 1 :=
  Iff.rfl

/-- A function $f : \mathbb{O} \to \mathbb{O}$ is slice regular on $U \subseteq \mathbb{O}$
($f \in \mathcal{SR}(U)$) if $U = \Omega_D$ for an open conjugation-invariant set
$D \subseteq \mathbb{C}$ and $f$ agrees on $U$ with $\mathcal{I}(F_1, F_2)$ for a holomorphic stem
pair $(F_1, F_2)$ on $D$. -/
def IsSliceRegularOn (f : DivisionOctonionReal → DivisionOctonionReal)
    (U : Set DivisionOctonionReal) : Prop :=
  ∃ D : Set ℂ, U = circularization D ∧
    ∃ F₁ F₂ : ℂ → DivisionOctonionReal, IsHolomorphicStemPair D F₁ F₂ ∧
      Set.EqOn f (inducedSliceFun F₁ F₂) U

/-- Definitional characterization of `TauCeti.DivisionOctonionReal.IsSliceRegularOn`. -/
@[simp, grind =]
theorem isSliceRegularOn_iff {f : DivisionOctonionReal → DivisionOctonionReal}
    {U : Set DivisionOctonionReal} :
    IsSliceRegularOn f U ↔
      ∃ D : Set ℂ, U = circularization D ∧
        ∃ F₁ F₂ : ℂ → DivisionOctonionReal, IsHolomorphicStemPair D F₁ F₂ ∧
          Set.EqOn f (inducedSliceFun F₁ F₂) U :=
  Iff.rfl

end AxialAndStem

/-! ### 2. Cullen slice derivatives, Cauchy--Riemann, difference quotients, and power series -/

section CullenDeriv

/-- The continuous $\mathbb{R}$-linear map $R_{I, b} : \mathbb{C} \to \mathbb{O}$ given by
$R_{I, b}(h) = \iota_I(h) \cdot b$. -/
noncomputable def leftSliceDerivMap (I b : DivisionOctonionReal) :
    ℂ →L[ℝ] DivisionOctonionReal :=
  (mulL.flip b).comp (sliceEmbedCLM I)

/-- Evaluation of `TauCeti.DivisionOctonionReal.leftSliceDerivMap`. -/
@[simp, grind =]
theorem leftSliceDerivMap_apply (I b : DivisionOctonionReal) (h : ℂ) :
    leftSliceDerivMap I b h = sliceEmbed I h * b := by
  simp [leftSliceDerivMap]

/-- Operator norm bound for `leftSliceDerivMap I b` when $I \in \mathbb{S}_{\mathbb{O}}$. -/
theorem norm_leftSliceDerivMap_le {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    (b : DivisionOctonionReal) :
    ‖leftSliceDerivMap I b‖ ≤ ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun h ↦ ?_
  rw [leftSliceDerivMap_apply, norm_mul, norm_sliceEmbed hI, mul_comm]

/-- Linearity of `leftSliceDerivMap I` in the derivative value $b$, bundled as a continuous
$\mathbb{R}$-linear map. -/
noncomputable def leftSliceDerivMapCLM (I : DivisionOctonionReal) :
    DivisionOctonionReal →L[ℝ] (ℂ →L[ℝ] DivisionOctonionReal) :=
  LinearMap.mkContinuous
    { toFun := leftSliceDerivMap I
      map_add' := fun b₁ b₂ ↦ ContinuousLinearMap.ext fun h ↦ by simp [mul_add]
      map_smul' := fun r b ↦ ContinuousLinearMap.ext fun h ↦ by simp [mul_smul_comm] }
    ‖sliceEmbedCLM I‖
    (fun b ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, leftSliceDerivMap_apply, norm_mul, ← sliceEmbedCLM_apply]
      calc ‖sliceEmbedCLM I h‖ * ‖b‖
          ≤ (‖sliceEmbedCLM I‖ * ‖h‖) * ‖b‖ :=
            mul_le_mul_of_nonneg_right ((sliceEmbedCLM I).le_opNorm h) (norm_nonneg b)
        _ = ‖sliceEmbedCLM I‖ * ‖b‖ * ‖h‖ := by ring)

/-- Evaluation of `TauCeti.DivisionOctonionReal.leftSliceDerivMapCLM`. -/
@[simp, grind =]
theorem leftSliceDerivMapCLM_apply (I b : DivisionOctonionReal) :
    leftSliceDerivMapCLM I b = leftSliceDerivMap I b :=
  rfl

/-- A function $f : \mathbb{O} \to \mathbb{O}$ has left slice derivative $b \in \mathbb{O}$ along
$I$ at $z \in \mathbb{C}$ if the real Fr\'echet derivative of $w \mapsto f(\iota_I(w))$ at $z$ is
$R_{I, b}$. -/
def HasLeftSliceDerivAt (f : DivisionOctonionReal → DivisionOctonionReal)
    (b I : DivisionOctonionReal) (z : ℂ) : Prop :=
  HasFDerivAt (fun w ↦ f (sliceEmbed I w)) (leftSliceDerivMap I b) z

/-- Definitional characterization of `TauCeti.DivisionOctonionReal.HasLeftSliceDerivAt`. -/
@[simp, grind =]
theorem hasLeftSliceDerivAt_iff {f : DivisionOctonionReal → DivisionOctonionReal}
    {b I : DivisionOctonionReal} {z : ℂ} :
    HasLeftSliceDerivAt f b I z ↔
      HasFDerivAt (fun w ↦ f (sliceEmbed I w)) (leftSliceDerivMap I b) z :=
  Iff.rfl

/-- The left slice derivative along $I$ at $z \in \mathbb{C}$ is unique. -/
theorem HasLeftSliceDerivAt.unique {f : DivisionOctonionReal → DivisionOctonionReal}
    {b₁ b₂ I : DivisionOctonionReal} {z : ℂ}
    (h₁ : HasLeftSliceDerivAt f b₁ I z) (h₂ : HasLeftSliceDerivAt f b₂ I z) :
    b₁ = b₂ := by
  have heq : leftSliceDerivMap I b₁ = leftSliceDerivMap I b₂ := HasFDerivAt.unique h₁ h₂
  have h1 : leftSliceDerivMap I b₁ 1 = leftSliceDerivMap I b₂ 1 :=
    DFunLike.congr_fun heq 1
  simpa [sliceEmbed_one] using h1

/-- The canonical left slice derivative $f'_I(z) := D(f \circ \iota_I)(z)(1)$. -/
noncomputable def leftSliceDeriv (f : DivisionOctonionReal → DivisionOctonionReal)
    (I : DivisionOctonionReal) (z : ℂ) : DivisionOctonionReal :=
  fderiv ℝ (fun w ↦ f (sliceEmbed I w)) z 1

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.leftSliceDeriv`. -/
theorem leftSliceDeriv_def (f : DivisionOctonionReal → DivisionOctonionReal)
    (I : DivisionOctonionReal) (z : ℂ) :
    leftSliceDeriv f I z = fderiv ℝ (fun w ↦ f (sliceEmbed I w)) z 1 :=
  rfl

/-- If $f$ has left slice derivative $b$ along $I$ at $z$, then `leftSliceDeriv f I z = b`. -/
theorem HasLeftSliceDerivAt.leftSliceDeriv {f : DivisionOctonionReal → DivisionOctonionReal}
    {b I : DivisionOctonionReal} {z : ℂ} (h : HasLeftSliceDerivAt f b I z) :
    leftSliceDeriv f I z = b := by
  rw [leftSliceDeriv_def, h.fderiv, leftSliceDerivMap_apply, sliceEmbed_one, one_mul]

/-- **Cullen--Cauchy--Riemann equivalence**: for $I \in \mathbb{S}_{\mathbb{O}}$, $f$ has left
slice derivative $b$ along $I$ at $z$ if and only if $w \mapsto f(\iota_I(w))$ is real Fr\'echet
differentiable at $z$, $D(f \circ \iota_I)(z)(1) = b$, and
$D(f \circ \iota_I)(z)(1) + I \cdot D(f \circ \iota_I)(z)(i) = 0$. -/
theorem cullenCR_iff_hasLeftSliceDerivAt {f : DivisionOctonionReal → DivisionOctonionReal}
    {b I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere) {z : ℂ} :
    HasLeftSliceDerivAt f b I z ↔
      DifferentiableAt ℝ (fun w ↦ f (sliceEmbed I w)) z ∧
        fderiv ℝ (fun w ↦ f (sliceEmbed I w)) z 1 = b ∧
        fderiv ℝ (fun w ↦ f (sliceEmbed I w)) z 1 +
          I * fderiv ℝ (fun w ↦ f (sliceEmbed I w)) z Complex.I = 0 := by
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  constructor
  · intro h
    refine ⟨h.differentiableAt, ?_, ?_⟩
    · simp [h.fderiv]
    · simp only [h.fderiv, leftSliceDerivMap_apply, sliceEmbed_one, sliceEmbed_I, one_mul]
      rw [← left_alternative I b, hII, neg_mul, one_mul, add_neg_cancel]
  · rintro ⟨hdiff, hb, hcr⟩
    rw [hasLeftSliceDerivAt_iff]
    convert hdiff.hasFDerivAt
    refine ContinuousLinearMap.ext fun h ↦ ?_
    have hsplit : h = h.re • (1 : ℂ) + h.im • Complex.I := by
      apply Complex.ext <;> simp
    have hImul : fderiv ℝ (fun w ↦ f (sliceEmbed I w)) z Complex.I = I * b := by
      rw [hb] at hcr
      have hneg : I * fderiv ℝ (fun w ↦ f (sliceEmbed I w)) z Complex.I = -b :=
        eq_neg_of_add_eq_zero_right hcr
      calc fderiv ℝ (fun w ↦ f (sliceEmbed I w)) z Complex.I
          = -((-1 : DivisionOctonionReal) *
              fderiv ℝ (fun w ↦ f (sliceEmbed I w)) z Complex.I) := by
              rw [neg_mul, one_mul, neg_neg]
        _ = -((I * I) * fderiv ℝ (fun w ↦ f (sliceEmbed I w)) z Complex.I) := by rw [hII]
        _ = -(I * (I * fderiv ℝ (fun w ↦ f (sliceEmbed I w)) z Complex.I)) := by
              rw [left_alternative]
        _ = -(I * (-b)) := by rw [hneg]
        _ = I * b := by rw [mul_neg, neg_neg]
    conv_rhs => rw [hsplit]
    rw [map_add, map_smul, map_smul, hb, hImul, leftSliceDerivMap_apply, sliceEmbed_def, add_mul,
      smul_mul_assoc, smul_mul_assoc, one_mul]

/-- **Non-associative difference-quotient characterization**: for $I \in \mathbb{S}_{\mathbb{O}}$,
$f$ has left slice derivative $b$ along $I$ at $z$ if and only if
$\lim_{h \to 0,\; h \ne 0} \iota_I(h)^{-1} (f(\iota_I(z + h)) - f(\iota_I(z))) = b$. -/
theorem tendsto_inv_sliceEmbed_mul_sub_iff_hasLeftSliceDerivAt
    {f : DivisionOctonionReal → DivisionOctonionReal} {b I : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) {z : ℂ} :
    Tendsto
      (fun h : ℂ ↦ (sliceEmbed I h)⁻¹ * (f (sliceEmbed I (z + h)) - f (sliceEmbed I z)))
      (𝓝[≠] 0) (𝓝 b) ↔ HasLeftSliceDerivAt f b I z := by
  rw [hasLeftSliceDerivAt_iff, hasFDerivAt_iff_tendsto, tendsto_iff_norm_sub_tendsto_zero,
    Metric.tendsto_nhdsWithin_nhds, Metric.tendsto_nhds_nhds]
  have hnorm_eq : ∀ h : ℂ, h ≠ 0 →
      ‖(sliceEmbed I h)⁻¹ * (f (sliceEmbed I (z + h)) - f (sliceEmbed I z)) - b‖ =
        ‖h‖⁻¹ * ‖f (sliceEmbed I (z + h)) - f (sliceEmbed I z) - leftSliceDerivMap I b h‖ := by
    intro h hh0
    have hs0 : sliceEmbed I h ≠ 0 := by
      intro hs
      have hn : ‖h‖ = 0 := by rw [← norm_sliceEmbed hI h, hs, norm_zero]
      exact hh0 (norm_eq_zero.mp hn)
    have hsub :
        (sliceEmbed I h)⁻¹ * (f (sliceEmbed I (z + h)) - f (sliceEmbed I z)) - b =
          (sliceEmbed I h)⁻¹ *
            (f (sliceEmbed I (z + h)) - f (sliceEmbed I z) - sliceEmbed I h * b) := by
      rw [mul_sub (sliceEmbed I h)⁻¹ (f (sliceEmbed I (z + h)) - f (sliceEmbed I z))
        (sliceEmbed I h * b), CayleyDickson.inv_mul_cancel_left₀ b hs0]
    rw [hsub, norm_mul, CayleyDickson.norm_inv, norm_sliceEmbed hI h, leftSliceDerivMap_apply]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hmem⟩ := h ε hε
    refine ⟨δ, hδ, fun x' hx' ↦ ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg (x' - z)))
      (norm_nonneg (f (sliceEmbed I x') - f (sliceEmbed I z) -
        leftSliceDerivMap I b (x' - z))))]
    by_cases hxz : x' - z = 0
    · rw [hxz, norm_zero, _root_.inv_zero, zero_mul]
      exact hε
    · have hdist : dist (x' - z) 0 < δ := by rwa [dist_zero_right, ← dist_eq_norm]
      have hmain := hmem hxz hdist
      have hsub_eq : f (sliceEmbed I (z + (x' - z))) = f (sliceEmbed I x') := by
        rw [add_sub_cancel]
      rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (norm_nonneg _), hnorm_eq (x' - z) hxz,
        hsub_eq] at hmain
      exact hmain
  · intro h ε hε
    obtain ⟨δ, hδ, hmem⟩ := h ε hε
    refine ⟨δ, hδ, fun y hy0 hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    have hdist : dist (z + y) z < δ := by rwa [dist_eq_norm, add_sub_cancel_left]
    have hmain := hmem hdist
    rw [dist_zero_right, add_sub_cancel_left,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg y))
        (norm_nonneg (f (sliceEmbed I (z + y)) - f (sliceEmbed I z) -
          leftSliceDerivMap I b y)))] at hmain
    rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (norm_nonneg _), hnorm_eq y hy0]
    exact hmain

/-- Addition law for left slice derivatives. -/
theorem HasLeftSliceDerivAt.add {f g : DivisionOctonionReal → DivisionOctonionReal}
    {bf bg I : DivisionOctonionReal} {z : ℂ}
    (hf : HasLeftSliceDerivAt f bf I z) (hg : HasLeftSliceDerivAt g bg I z) :
    HasLeftSliceDerivAt (fun x ↦ f x + g x) (bf + bg) I z := by
  rw [hasLeftSliceDerivAt_iff] at hf hg ⊢
  convert hf.add hg using 1
  exact ContinuousLinearMap.ext fun h ↦ by simp [mul_add]

/-- Subtraction law for left slice derivatives. -/
theorem HasLeftSliceDerivAt.sub {f g : DivisionOctonionReal → DivisionOctonionReal}
    {bf bg I : DivisionOctonionReal} {z : ℂ}
    (hf : HasLeftSliceDerivAt f bf I z) (hg : HasLeftSliceDerivAt g bg I z) :
    HasLeftSliceDerivAt (fun x ↦ f x - g x) (bf - bg) I z := by
  rw [hasLeftSliceDerivAt_iff] at hf hg ⊢
  convert hf.sub hg using 1
  exact ContinuousLinearMap.ext fun h ↦ by simp [mul_sub]

/-- Negation law for left slice derivatives. -/
theorem HasLeftSliceDerivAt.neg {f : DivisionOctonionReal → DivisionOctonionReal}
    {bf I : DivisionOctonionReal} {z : ℂ} (hf : HasLeftSliceDerivAt f bf I z) :
    HasLeftSliceDerivAt (fun x ↦ -f x) (-bf) I z := by
  rw [hasLeftSliceDerivAt_iff] at hf ⊢
  convert hf.neg using 1
  exact ContinuousLinearMap.ext fun h ↦ by simp

/-- Real scalar multiplication law for left slice derivatives. -/
theorem HasLeftSliceDerivAt.smul {f : DivisionOctonionReal → DivisionOctonionReal}
    {bf I : DivisionOctonionReal} {z : ℂ} (c : ℝ) (hf : HasLeftSliceDerivAt f bf I z) :
    HasLeftSliceDerivAt (fun x ↦ c • f x) (c • bf) I z := by
  rw [hasLeftSliceDerivAt_iff] at hf ⊢
  convert hf.const_smul c using 1
  exact ContinuousLinearMap.ext fun h ↦ by simp [mul_smul_comm]

/-- Constant functions have zero left slice derivative everywhere. -/
theorem HasLeftSliceDerivAt.const (c I : DivisionOctonionReal) (z : ℂ) :
    HasLeftSliceDerivAt (fun _ ↦ c) 0 I z := by
  rw [hasLeftSliceDerivAt_iff]
  convert hasFDerivAt_const c z using 1
  exact ContinuousLinearMap.ext fun h ↦ by simp

/-- Monomials $x \mapsto x^n c$ with right octonionic coefficient $c \in \mathbb{O}$ have left
slice derivative $n\,\iota_I(z)^{n-1} c$ along $I \in \mathbb{S}_{\mathbb{O}}$ at
$z \in \mathbb{C}$, via Artin's theorem on the subalgebra generated by $\{1, I, c\}$. -/
theorem HasLeftSliceDerivAt.pow_mul_const {I : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) (n : ℕ) (c : DivisionOctonionReal) (z : ℂ) :
    HasLeftSliceDerivAt (fun x ↦ pow x n * c)
      ((n : ℝ) • (pow (sliceEmbed I z) (n - 1) * c)) I z := by
  cases n with
  | zero =>
    simpa [pow_zero] using HasLeftSliceDerivAt.const c I z
  | succ m =>
    rw [hasLeftSliceDerivAt_iff]
    have hfun : (fun w : ℂ ↦ pow (sliceEmbed I w) (m + 1) * c) =
        ⇑((mulL.flip c).comp (sliceEmbedCLM I)) ∘ (fun w : ℂ ↦ w ^ (m + 1)) := by
      funext w
      simp [sliceEmbed_pow hI]
    rw [hfun]
    have hpow : HasFDerivAt (fun w : ℂ ↦ w ^ (m + 1))
        ((ContinuousLinearMap.toSpanSingleton ℂ
          (((m + 1 : ℕ) : ℂ) * z ^ m)).restrictScalars ℝ) z :=
      (hasDerivAt_pow (m + 1) z).hasFDerivAt.restrictScalars ℝ
    refine HasFDerivAt.congr_fderiv
      (((mulL.flip c).comp (sliceEmbedCLM I)).hasFDerivAt.comp z hpow) ?_
    refine ContinuousLinearMap.ext fun (h : ℂ) ↦ ?_
    simp only [Nat.add_sub_cancel, leftSliceDerivMap_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.flip_apply, mulL_apply, sliceEmbedCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply]
    have hsmul : h • (((m + 1 : ℕ) : ℂ) * z ^ m) = ((m + 1 : ℕ) : ℝ) • (h * z ^ m) := by
      rw [smul_eq_mul, Complex.real_smul, Complex.ofReal_natCast]
      ring
    rw [hsmul, sliceEmbed_smul, sliceEmbed_mul hI, sliceEmbed_pow hI z m, smul_mul_assoc,
      mul_smul_comm]
    congr 1
    set S := NonUnitalAlgebra.adjoin ℝ ({1, I, c} : Set DivisionOctonionReal)
    have h1S : (1 : DivisionOctonionReal) ∈ S := NonUnitalAlgebra.subset_adjoin ℝ (by simp)
    have hIS : I ∈ S := NonUnitalAlgebra.subset_adjoin ℝ (by simp)
    have hcS : c ∈ S := NonUnitalAlgebra.subset_adjoin ℝ (by simp)
    have hsliceS : ∀ w : ℂ, sliceEmbed I w ∈ S := fun w ↦
      add_mem (SMulMemClass.smul_mem w.re h1S) (SMulMemClass.smul_mem w.im hIS)
    have hpowS : pow (sliceEmbed I z) m ∈ S := by
      rw [← sliceEmbed_pow hI z m]
      exact hsliceS (z ^ m)
    exact mul_assoc_of_mem_adjoin (hsliceS h) hpowS hcS

/-- The slice preimage $U_I := \iota_I^{-1}(U) \subseteq \mathbb{C}$ of a subset
$U \subseteq \mathbb{O}$. -/
def slicePreimage (U : Set DivisionOctonionReal) (I : DivisionOctonionReal) : Set ℂ :=
  sliceEmbed I ⁻¹' U

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.slicePreimage`. -/
theorem slicePreimage_def (U : Set DivisionOctonionReal) (I : DivisionOctonionReal) :
    slicePreimage U I = sliceEmbed I ⁻¹' U :=
  rfl

/-- Membership characterization of `TauCeti.DivisionOctonionReal.slicePreimage`. -/
@[simp, grind =]
theorem mem_slicePreimage_iff {U : Set DivisionOctonionReal} {I : DivisionOctonionReal} {z : ℂ} :
    z ∈ slicePreimage U I ↔ sliceEmbed I z ∈ U :=
  Iff.rfl

/-- Slice preimages of open subsets $U \subseteq \mathbb{O}$ are open in $\mathbb{C}$. -/
theorem isOpen_slicePreimage {U : Set DivisionOctonionReal} (hU : IsOpen U)
    (I : DivisionOctonionReal) :
    IsOpen (slicePreimage U I) :=
  hU.preimage (continuous_sliceEmbed I)

/-- For an axially symmetric set $U \subseteq \mathbb{O}$, all slice preimages $U_I$
($I \in \mathbb{S}_{\mathbb{O}}$) coincide and are conjugation-invariant. -/
theorem slicePreimage_eq_of_isAxiallySymmetric {U : Set DivisionOctonionReal}
    (hU : IsAxiallySymmetric U) {I J : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) :
    slicePreimage U I = slicePreimage U J := by
  ext z
  exact ⟨fun hz ↦ hU hz (sliceEmbed_mem_axialSphere hJ hI z),
    fun hz ↦ hU hz (sliceEmbed_mem_axialSphere hI hJ z)⟩

/-- For an axially symmetric set $U \subseteq \mathbb{O}$ and $I \in \mathbb{S}_{\mathbb{O}}$, the
slice preimage $U_I$ is conjugation-invariant. -/
theorem isConjInvariant_slicePreimage_of_isAxiallySymmetric {U : Set DivisionOctonionReal}
    (hU : IsAxiallySymmetric U) {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere) :
    Complex.IsConjInvariant (slicePreimage U I) := by
  intro z hz
  exact hU hz (sliceEmbed_star_mem_axialSphere hI z)

/-- Slice preimage of `Metric.ball (0 : DivisionOctonionReal) R` along
$I \in \mathbb{S}_{\mathbb{O}}$ is `Metric.ball (0 : ℂ) R`. -/
theorem slicePreimage_ball {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere) (R : ℝ) :
    slicePreimage (Metric.ball (0 : DivisionOctonionReal) R) I = Metric.ball (0 : ℂ) R := by
  ext z
  simp [norm_sliceEmbed hI]

/-- A function $f : \mathbb{O} \to \mathbb{O}$ is left slice regular on $U \subseteq \mathbb{O}$
if for every $I \in \mathbb{S}_{\mathbb{O}}$ and every $z \in U_I$, $f$ admits a left slice
derivative along $I$ at $z$. -/
def IsLeftSliceRegularOn (f : DivisionOctonionReal → DivisionOctonionReal)
    (U : Set DivisionOctonionReal) : Prop :=
  ∀ ⦃I : DivisionOctonionReal⦄, I ∈ imaginaryUnitSphere →
    ∀ z ∈ slicePreimage U I, ∃ b : DivisionOctonionReal, HasLeftSliceDerivAt f b I z

/-- Definitional characterization of `TauCeti.DivisionOctonionReal.IsLeftSliceRegularOn`. -/
@[simp, grind =]
theorem isLeftSliceRegularOn_iff {f : DivisionOctonionReal → DivisionOctonionReal}
    {U : Set DivisionOctonionReal} :
    IsLeftSliceRegularOn f U ↔
      ∀ ⦃I : DivisionOctonionReal⦄, I ∈ imaginaryUnitSphere →
        ∀ z ∈ slicePreimage U I, ∃ b : DivisionOctonionReal, HasLeftSliceDerivAt f b I z :=
  Iff.rfl

/-- Restriction of a left slice regular function to a subset is left slice regular. -/
theorem IsLeftSliceRegularOn.mono {f : DivisionOctonionReal → DivisionOctonionReal}
    {U V : Set DivisionOctonionReal} (hUV : V ⊆ U) (hf : IsLeftSliceRegularOn f U) :
    IsLeftSliceRegularOn f V :=
  fun _ hI z hz ↦ hf hI z (hUV hz)

/-- Congruence of left slice regularity on an open set. -/
theorem IsLeftSliceRegularOn.congr_of_isOpen {f g : DivisionOctonionReal → DivisionOctonionReal}
    {U : Set DivisionOctonionReal} (hU : IsOpen U) (hf : IsLeftSliceRegularOn f U)
    (hfg : Set.EqOn f g U) : IsLeftSliceRegularOn g U := by
  intro I hI z hz
  obtain ⟨b, hb⟩ := hf hI z hz
  refine ⟨b, ?_⟩
  rw [hasLeftSliceDerivAt_iff] at hb ⊢
  have hopen : IsOpen (slicePreimage U I) := hU.preimage (sliceEmbedCLM I).continuous
  have hev : (fun w ↦ g (sliceEmbed I w)) =ᶠ[𝓝 z] (fun w ↦ f (sliceEmbed I w)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦ (hfg hw).symm
  exact hb.congr_of_eventuallyEq hev

/-- Sum of two left slice regular functions on $U$ is left slice regular on $U$. -/
theorem IsLeftSliceRegularOn.add {f g : DivisionOctonionReal → DivisionOctonionReal}
    {U : Set DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U) :
    IsLeftSliceRegularOn (fun x ↦ f x + g x) U := by
  intro I hI z hz
  obtain ⟨bf, hbf⟩ := hf hI z hz
  obtain ⟨bg, hbg⟩ := hg hI z hz
  exact ⟨bf + bg, hbf.add hbg⟩

/-- Difference of two left slice regular functions on $U$ is left slice regular on $U$. -/
theorem IsLeftSliceRegularOn.sub {f g : DivisionOctonionReal → DivisionOctonionReal}
    {U : Set DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U) :
    IsLeftSliceRegularOn (fun x ↦ f x - g x) U := by
  intro I hI z hz
  obtain ⟨bf, hbf⟩ := hf hI z hz
  obtain ⟨bg, hbg⟩ := hg hI z hz
  exact ⟨bf - bg, hbf.sub hbg⟩

/-- Negation of a left slice regular function on $U$ is left slice regular on $U$. -/
theorem IsLeftSliceRegularOn.neg {f : DivisionOctonionReal → DivisionOctonionReal}
    {U : Set DivisionOctonionReal} (hf : IsLeftSliceRegularOn f U) :
    IsLeftSliceRegularOn (fun x ↦ -f x) U := by
  intro I hI z hz
  obtain ⟨bf, hbf⟩ := hf hI z hz
  exact ⟨-bf, hbf.neg⟩

/-- Real scalar multiple of a left slice regular function on $U$ is left slice regular on $U$. -/
theorem IsLeftSliceRegularOn.smul {f : DivisionOctonionReal → DivisionOctonionReal}
    {U : Set DivisionOctonionReal} (c : ℝ) (hf : IsLeftSliceRegularOn f U) :
    IsLeftSliceRegularOn (fun x ↦ c • f x) U := by
  intro I hI z hz
  obtain ⟨bf, hbf⟩ := hf hI z hz
  exact ⟨c • bf, hbf.smul c⟩

/-- Constant functions are left slice regular on every subset of $\mathbb{O}$. -/
theorem IsLeftSliceRegularOn.const (c : DivisionOctonionReal) (U : Set DivisionOctonionReal) :
    IsLeftSliceRegularOn (fun _ ↦ c) U :=
  fun _ _ z _ ↦ ⟨0, HasLeftSliceDerivAt.const c _ z⟩

/-- Finite sum rule for left slice derivatives. -/
theorem HasLeftSliceDerivAt.sum {ι : Type*} (s : Finset ι)
    {f : ι → DivisionOctonionReal → DivisionOctonionReal}
    {b : ι → DivisionOctonionReal} {I : DivisionOctonionReal} {z : ℂ}
    (hf : ∀ i ∈ s, HasLeftSliceDerivAt (f i) (b i) I z) :
    HasLeftSliceDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, b i) I z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using HasLeftSliceDerivAt.const 0 I z
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) =
        fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact h1.add h2

/-- Finite sums of left slice regular functions on $U$ are left slice regular on $U$. -/
theorem IsLeftSliceRegularOn.sum {ι : Type*} (s : Finset ι)
    {f : ι → DivisionOctonionReal → DivisionOctonionReal} {U : Set DivisionOctonionReal}
    (hf : ∀ i ∈ s, IsLeftSliceRegularOn (f i) U) :
    IsLeftSliceRegularOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  intro I hI z hz
  choose b hb using fun (i : s) ↦ hf i.1 i.2 hI z hz
  classical
  refine ⟨∑ i ∈ s, if h : i ∈ s then b ⟨i, h⟩ else 0, ?_⟩
  exact HasLeftSliceDerivAt.sum s fun i hi ↦ by simpa [hi] using hb ⟨i, hi⟩

/-- Monomials $x \mapsto x^n c$ ($c \in \mathbb{O}$) are left slice regular on every subset of
$\mathbb{O}$. -/
theorem IsLeftSliceRegularOn.pow_mul_const (n : ℕ) (c : DivisionOctonionReal)
    (U : Set DivisionOctonionReal) :
    IsLeftSliceRegularOn (fun x ↦ pow x n * c) U :=
  fun _ hI z _ ↦ ⟨_, HasLeftSliceDerivAt.pow_mul_const hI n c z⟩

/-- Summability of a convergent power series $\sum_{n=0}^\infty x^n a_n$ on
$B_{\mathbb{O}}(0, R)$. -/
theorem summable_pow_mul_of_mem_ball {a : ℕ → DivisionOctonionReal} {R : ℝ}
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ ‖a n‖ * r ^ n)
    {x : DivisionOctonionReal} (hx : x ∈ Metric.ball (0 : DivisionOctonionReal) R) :
    Summable fun n : ℕ ↦ pow x n * a n := by
  rw [mem_ball_zero_iff] at hx
  refine Summable.of_norm_bounded (ha ‖x‖ (norm_nonneg x) hx) fun n ↦ ?_
  rw [norm_mul, norm_pow, mul_comm]

private noncomputable def tsumPowMajorant (a : ℕ → DivisionOctonionReal) (M ρ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((M + 1) / ρ) * (‖a n‖ * ρ ^ n)

/-- Termwise slice differentiability of a convergent power series
$g(x) = \sum_{n=0}^\infty x^n a_n$ on $B_{\mathbb{O}}(0, R)$. -/
theorem hasLeftSliceDerivAt_tsum_pow_mul {a : ℕ → DivisionOctonionReal} {R : ℝ}
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ ‖a n‖ * r ^ n)
    {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasLeftSliceDerivAt (fun x ↦ ∑' n : ℕ, pow x n * a n)
      (∑' n : ℕ, (n : ℝ) • (pow (sliceEmbed I z) (n - 1) * a n)) I z := by
  rw [hasLeftSliceDerivAt_iff]
  rw [mem_ball_zero_iff] at hz
  obtain ⟨r, hzr, hrR⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  obtain ⟨ρ, hrρ, hρR⟩ := exists_between hrR
  have hρ0 : 0 < ρ := hr0.trans hrρ
  have hq0 : 0 ≤ r / ρ := div_nonneg hr0.le hρ0.le
  have hq1 : ‖r / ρ‖ < 1 := by
    rw [Real.norm_of_nonneg hq0]
    exact (div_lt_one hρ0).mpr hrρ
  have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) * (r / ρ) ^ m) atTop (𝓝 0) := by
    have hsum := summable_pow_mul_geometric_of_norm_lt_one 1 hq1
    simpa using hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have hM_exists : ∃ M : ℝ, ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * (r / ρ) ^ m ≤ M + 1 := by
    refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun m ↦ (m : ℝ) * (r / ρ) ^ m), fun m ↦ ?_⟩
    have hm1 : (m : ℝ) * (r / ρ) ^ m ≤ max 1 ((Finset.range (N + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun k ↦ (k : ℝ) * (r / ρ) ^ k) := by
      by_cases hm : m < N + 1
      · exact (Finset.le_sup' (fun k : ℕ ↦ (k : ℝ) * (r / ρ) ^ k)
          (Finset.mem_range.mpr hm)).trans (le_max_right _ _)
      · have hlt := hN m (Nat.le_of_succ_le (not_lt.mp hm))
        rw [Real.dist_0_eq_abs,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hq0 m))] at hlt
        exact hlt.le.trans (le_max_left _ _)
    have hqpow : (r / ρ) ^ m ≤ 1 := pow_le_one₀ hq0 ((div_le_one hρ0).mpr hrρ.le)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add hm1 hqpow
  obtain ⟨M, hM⟩ := hM_exists
  have hu : Summable (tsumPowMajorant a M ρ) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun m : ℕ ↦ tsumPowMajorant a M ρ (m + 1)) =
        fun m : ℕ ↦ ((M + 1) / ρ) * (‖a (m + 1)‖ * ρ ^ (m + 1)) := by
      funext m
      simp [tsumPowMajorant]
    rw [heq]
    exact (ha ρ hρ0.le hρR).mul_left ((M + 1) / ρ) |>.comp_injective Nat.succ_injective
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr0
  have hf0 : Summable fun n : ℕ ↦ pow (sliceEmbed I 0) n * a n :=
    summable_pow_mul_of_mem_ball ha (by simpa [mem_ball_zero_iff] using hr0.trans hrR)
  have hf : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      HasFDerivAt (fun y : ℂ ↦ pow (sliceEmbed I y) n * a n)
        (leftSliceDerivMap I ((n : ℝ) • (pow (sliceEmbed I w) (n - 1) * a n))) w :=
    fun n w _ ↦ HasLeftSliceDerivAt.pow_mul_const hI n (a n) w
  have hf' : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      ‖leftSliceDerivMap I ((n : ℝ) • (pow (sliceEmbed I w) (n - 1) * a n))‖ ≤
        tsumPowMajorant a M ρ n := by
    intro n w hw
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_smul, tsumPowMajorant, ite_true]
      rw [show leftSliceDerivMap I 0 = 0 from map_zero (leftSliceDerivMapCLM I), norm_zero]
    | succ m =>
      rw [mem_ball_zero_iff] at hw
      simp only [tsumPowMajorant, Nat.succ_ne_zero, ite_false]
      have h1 : ‖leftSliceDerivMap I (((m + 1 : ℕ) : ℝ) • (pow (sliceEmbed I w) m * a (m + 1)))‖ ≤
          ‖((m + 1 : ℕ) : ℝ) • (pow (sliceEmbed I w) m * a (m + 1))‖ :=
        norm_leftSliceDerivMap_le hI _
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_mul, norm_pow,
        norm_sliceEmbed hI] at h1
      have h2 : ((m + 1 : ℕ) : ℝ) * (‖w‖ ^ m * ‖a (m + 1)‖) ≤
          ((m + 1 : ℕ) : ℝ) * (r ^ m * ‖a (m + 1)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw.le m)
            (norm_nonneg _))
          (Nat.cast_nonneg _)
      have h3 : ((m + 1 : ℕ) : ℝ) * (r ^ m * ‖a (m + 1)‖) =
          (((m + 1 : ℕ) : ℝ) * (r / ρ) ^ m / ρ) * (‖a (m + 1)‖ * ρ ^ (m + 1)) := by
        rw [div_pow, _root_.pow_succ ρ m]
        field_simp [hρ0.ne']
      have h4 : (((m + 1 : ℕ) : ℝ) * (r / ρ) ^ m / ρ) * (‖a (m + 1)‖ * ρ ^ (m + 1)) ≤
          ((M + 1) / ρ) * (‖a (m + 1)‖ * ρ ^ (m + 1)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM m) hρ0.le)
          (mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le _))
      rw [h3] at h2
      exact h1.trans (h2.trans h4)
  have hmain : HasFDerivAt (fun y : ℂ ↦ ∑' n : ℕ, pow (sliceEmbed I y) n * a n)
      (∑' n : ℕ, leftSliceDerivMap I ((n : ℝ) • (pow (sliceEmbed I z) (n - 1) * a n))) z :=
    hasFDerivAt_tsum_of_isPreconnected hu isOpen_ball
      (convex_ball (0 : ℂ) r).isPreconnected hf hf' h0ball hf0 (mem_ball_zero_iff.mpr hzr)
  have hsum_deriv : Summable fun n : ℕ ↦
      (n : ℝ) • (pow (sliceEmbed I z) (n - 1) * a n) := by
    refine Summable.of_norm_bounded hu fun n ↦ ?_
    cases n with
    | zero => simp [tsumPowMajorant]
    | succ m =>
      simp only [tsumPowMajorant, Nat.succ_ne_zero, ite_false]
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_mul, norm_pow,
        norm_sliceEmbed hI]
      have h2 : ((m + 1 : ℕ) : ℝ) * (‖z‖ ^ m * ‖a (m + 1)‖) ≤
          ((m + 1 : ℕ) : ℝ) * (r ^ m * ‖a (m + 1)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hzr.le m)
            (norm_nonneg _))
          (Nat.cast_nonneg _)
      have h3 : ((m + 1 : ℕ) : ℝ) * (r ^ m * ‖a (m + 1)‖) =
          (((m + 1 : ℕ) : ℝ) * (r / ρ) ^ m / ρ) * (‖a (m + 1)‖ * ρ ^ (m + 1)) := by
        rw [div_pow, _root_.pow_succ ρ m]
        field_simp [hρ0.ne']
      have h4 : (((m + 1 : ℕ) : ℝ) * (r / ρ) ^ m / ρ) * (‖a (m + 1)‖ * ρ ^ (m + 1)) ≤
          ((M + 1) / ρ) * (‖a (m + 1)‖ * ρ ^ (m + 1)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM m) hρ0.le)
          (mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le _))
      rw [h3] at h2
      exact h2.trans h4
  have hclm : leftSliceDerivMapCLM I (∑' n : ℕ, (n : ℝ) • (pow (sliceEmbed I z) (n - 1) * a n)) =
      ∑' n : ℕ, leftSliceDerivMapCLM I ((n : ℝ) • (pow (sliceEmbed I z) (n - 1) * a n)) :=
    (leftSliceDerivMapCLM I).map_tsum hsum_deriv
  have heq_clm :
      (∑' n : ℕ, leftSliceDerivMap I ((n : ℝ) • (pow (sliceEmbed I z) (n - 1) * a n))) =
        leftSliceDerivMap I (∑' n : ℕ, (n : ℝ) • (pow (sliceEmbed I z) (n - 1) * a n)) :=
    hclm.symm
  rw [← heq_clm]
  exact hmain

/-- Convergent right-coefficient power series $g(x) = \sum_{n=0}^\infty x^n a_n$ are left slice
regular on $B_{\mathbb{O}}(0, R)$. -/
theorem isLeftSliceRegularOn_tsum_pow_mul {a : ℕ → DivisionOctonionReal} {R : ℝ}
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ ‖a n‖ * r ^ n) :
    IsLeftSliceRegularOn (fun x ↦ ∑' n : ℕ, pow x n * a n)
      (Metric.ball (0 : DivisionOctonionReal) R) := by
  intro I hI z hz
  rw [slicePreimage_ball hI R] at hz
  exact ⟨_, hasLeftSliceDerivAt_tsum_pow_mul ha hI hz⟩

/-- First component
$\left(\frac{\partial F}{\partial z}\right)_1(z) :=
\frac{1}{2}\bigl(DF_1(z)(1) + DF_2(z)(i)\bigr)$ of the Wirtinger stem derivative. -/
noncomputable def stemDerivFst (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    DivisionOctonionReal :=
  (2 : ℝ)⁻¹ • (fderiv ℝ F₁ z 1 + fderiv ℝ F₂ z Complex.I)

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.stemDerivFst`. -/
theorem stemDerivFst_def (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    stemDerivFst F₁ F₂ z = (2 : ℝ)⁻¹ • (fderiv ℝ F₁ z 1 + fderiv ℝ F₂ z Complex.I) :=
  rfl

/-- Second component
$\left(\frac{\partial F}{\partial z}\right)_2(z) :=
\frac{1}{2}\bigl(DF_2(z)(1) - DF_1(z)(i)\bigr)$ of the Wirtinger stem derivative. -/
noncomputable def stemDerivSnd (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    DivisionOctonionReal :=
  (2 : ℝ)⁻¹ • (fderiv ℝ F₂ z 1 - fderiv ℝ F₁ z Complex.I)

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.stemDerivSnd`. -/
theorem stemDerivSnd_def (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    stemDerivSnd F₁ F₂ z = (2 : ℝ)⁻¹ • (fderiv ℝ F₂ z 1 - fderiv ℝ F₁ z Complex.I) :=
  rfl

/-- Stem slice derivative $f'(x) := \mathcal{I}\!\left(\frac{\partial F}{\partial z}\right)(x)$
induced by the Wirtinger stem derivative of `(F₁, F₂)`. -/
noncomputable def stemSliceDeriv (F₁ F₂ : ℂ → DivisionOctonionReal)
    (x : DivisionOctonionReal) : DivisionOctonionReal :=
  inducedSliceFun (stemDerivFst F₁ F₂) (stemDerivSnd F₁ F₂) x

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.stemSliceDeriv`. -/
theorem stemSliceDeriv_def (F₁ F₂ : ℂ → DivisionOctonionReal) (x : DivisionOctonionReal) :
    stemSliceDeriv F₁ F₂ x = inducedSliceFun (stemDerivFst F₁ F₂) (stemDerivSnd F₁ F₂) x :=
  rfl

/-- For a holomorphic stem pair `(F₁, F₂)` on $D$, the Wirtinger stem derivative components
simplify to $DF_1(z)(1)$ and $DF_2(z)(1)$. -/
theorem IsHolomorphicStemPair.stemDeriv_eq {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hF : IsHolomorphicStemPair D F₁ F₂) {z : ℂ} (hz : z ∈ D) :
    stemDerivFst F₁ F₂ z = fderiv ℝ F₁ z 1 ∧ stemDerivSnd F₁ F₂ z = fderiv ℝ F₂ z 1 := by
  obtain ⟨_, _, hcr1, hcr2⟩ := hF.2.2.2 z hz
  refine ⟨?_, ?_⟩
  · rw [stemDerivFst_def, ← hcr1, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · rw [stemDerivSnd_def, hcr2, sub_neg_eq_add, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The Wirtinger stem derivative of a holomorphic stem pair on $D$ is again a stem pair on $D$. -/
theorem IsHolomorphicStemPair.isStemPair_stemDeriv {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hF : IsHolomorphicStemPair D F₁ F₂) :
    IsStemPair D (stemDerivFst F₁ F₂) (stemDerivSnd F₁ F₂) := by
  rcases hF with ⟨hDopen, hDconj, hstem, hcr⟩
  intro z hz
  have hz' : star z ∈ D := hDconj hz
  obtain ⟨hd1, hd2, _, _⟩ := hcr z hz
  obtain ⟨hd1', hd2', _, _⟩ := hcr (star z) hz'
  let conjL : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have h1_comp : HasFDerivAt (fun w : ℂ ↦ F₁ (star w))
      ((fderiv ℝ F₁ (star z)).comp conjL) z := by
    rw [show (fun w : ℂ ↦ F₁ (star w)) = F₁ ∘ conjL from rfl]
    exact hd1'.hasFDerivAt.comp z conjL.hasFDerivAt
  have h1_ev : (fun w : ℂ ↦ F₁ (star w)) =ᶠ[𝓝 z] F₁ :=
    Filter.eventually_of_mem (hDopen.mem_nhds hz) fun w hw ↦ (hstem hw).1
  have h1_fderiv : (fderiv ℝ F₁ (star z)).comp conjL = fderiv ℝ F₁ z :=
    HasFDerivAt.unique (h1_comp.congr_of_eventuallyEq h1_ev.symm) hd1.hasFDerivAt
  have h2_comp : HasFDerivAt (fun w : ℂ ↦ F₂ (star w))
      ((fderiv ℝ F₂ (star z)).comp conjL) z := by
    rw [show (fun w : ℂ ↦ F₂ (star w)) = F₂ ∘ conjL from rfl]
    exact hd2'.hasFDerivAt.comp z conjL.hasFDerivAt
  have h2_ev : (fun w : ℂ ↦ F₂ (star w)) =ᶠ[𝓝 z] fun w ↦ -F₂ w :=
    Filter.eventually_of_mem (hDopen.mem_nhds hz) fun w hw ↦ (hstem hw).2
  have h2_fderiv : (fderiv ℝ F₂ (star z)).comp conjL = -fderiv ℝ F₂ z :=
    HasFDerivAt.unique (h2_comp.congr_of_eventuallyEq h2_ev.symm) hd2.hasFDerivAt.neg
  have hconjI : conjL Complex.I = -Complex.I := by simp [conjL]
  have hF1_1 : fderiv ℝ F₁ (star z) 1 = fderiv ℝ F₁ z 1 := by
    have h := DFunLike.congr_fun h1_fderiv 1
    simpa [conjL] using h
  have hF1_I : fderiv ℝ F₁ (star z) Complex.I = -fderiv ℝ F₁ z Complex.I := by
    have h := DFunLike.congr_fun h1_fderiv Complex.I
    simp only [ContinuousLinearMap.comp_apply, hconjI, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have hF2_1 : fderiv ℝ F₂ (star z) 1 = -fderiv ℝ F₂ z 1 := by
    have h := DFunLike.congr_fun h2_fderiv 1
    simpa [conjL] using h
  have hF2_I : fderiv ℝ F₂ (star z) Complex.I = fderiv ℝ F₂ z Complex.I := by
    have h := DFunLike.congr_fun h2_fderiv Complex.I
    simp only [ContinuousLinearMap.comp_apply, neg_apply, hconjI, map_neg, neg_inj] at h
    exact h
  refine ⟨?_, ?_⟩
  · rw [stemDerivFst_def, stemDerivFst_def, hF1_1, hF2_I]
  · rw [stemDerivSnd_def, stemDerivSnd_def, hF2_1, hF1_I]
    simp only [sub_neg_eq_add, ← smul_neg]
    congr 1
    abel

/-- Along any slice $I \in \mathbb{S}_{\mathbb{O}}$, the induced slice function of a holomorphic
stem pair `(F₁, F₂)` on $D$ has left slice derivative equal to the stem slice derivative
`stemSliceDeriv F₁ F₂ (sliceEmbed I z)` at every $z \in D$. -/
theorem hasLeftSliceDerivAt_inducedSliceFun {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hF : IsHolomorphicStemPair D F₁ F₂) {I : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) {z : ℂ} (hz : z ∈ D) :
    HasLeftSliceDerivAt (inducedSliceFun F₁ F₂) (stemSliceDeriv F₁ F₂ (sliceEmbed I z)) I z := by
  have hstem_d := hF.isStemPair_stemDeriv
  have hsd := hF.stemDeriv_eq hz
  obtain ⟨hDopen, _, hstem, hcr⟩ := hF
  obtain ⟨hd1, hd2, hcr1, hcr2⟩ := hcr z hz
  have hderiv_sum : HasFDerivAt (fun w ↦ F₁ w + I * F₂ w)
      (fderiv ℝ F₁ z + (mulL I).comp (fderiv ℝ F₂ z)) z := by
    have hfun_eq : (F₁ + ⇑(mulL I) ∘ F₂) = fun w ↦ F₁ w + I * F₂ w :=
      funext fun w ↦ by simp only [Pi.add_apply, Function.comp_apply, mulL_apply]
    have hraw := hd1.hasFDerivAt.add ((mulL I).hasFDerivAt.comp z hd2.hasFDerivAt)
    rwa [hfun_eq] at hraw
  have hev : (fun w ↦ inducedSliceFun F₁ F₂ (sliceEmbed I w)) =ᶠ[𝓝 z]
      (fun w ↦ F₁ w + I * F₂ w) := by
    filter_upwards [hDopen.mem_nhds hz] with w hw
    exact inducedSliceFun_sliceEmbed hstem hI hw
  have hderiv_f := hderiv_sum.congr_of_eventuallyEq hev
  have hval : stemSliceDeriv F₁ F₂ (sliceEmbed I z) =
      (fderiv ℝ F₁ z + (mulL I).comp (fderiv ℝ F₂ z)) 1 := by
    rw [stemSliceDeriv_def, inducedSliceFun_sliceEmbed hstem_d hI hz, hsd.1, hsd.2]
    simp
  rw [hval, cullenCR_iff_hasLeftSliceDerivAt hI]
  refine ⟨hderiv_f.differentiableAt, by rw [hderiv_f.fderiv], ?_⟩
  rw [hderiv_f.fderiv]
  have hL1 : (fderiv ℝ F₁ z + (mulL I).comp (fderiv ℝ F₂ z)) 1 =
      fderiv ℝ F₁ z 1 + I * fderiv ℝ F₂ z 1 := by simp
  have hLI : (fderiv ℝ F₁ z + (mulL I).comp (fderiv ℝ F₂ z)) Complex.I =
      -fderiv ℝ F₂ z 1 + I * fderiv ℝ F₁ z 1 := by
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, mulL_apply]
    rw [← hcr1, hcr2, add_comm]
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  rw [hL1, hLI, mul_add, mul_neg, ← left_alternative I (fderiv ℝ F₁ z 1), hII, neg_mul, one_mul]
  abel

/-- Agreement of the Cullen left slice derivative and the stem slice derivative:
$f'_I(z) = f'(\iota_I(z))$ for $f = \mathcal{I}(F_1, F_2)$ induced by a holomorphic stem pair. -/
theorem leftSliceDeriv_inducedSliceFun_eq_stemSliceDeriv {D : Set ℂ}
    {F₁ F₂ : ℂ → DivisionOctonionReal} (hF : IsHolomorphicStemPair D F₁ F₂)
    {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere) {z : ℂ} (hz : z ∈ D) :
    leftSliceDeriv (inducedSliceFun F₁ F₂) I z = stemSliceDeriv F₁ F₂ (sliceEmbed I z) :=
  (hasLeftSliceDerivAt_inducedSliceFun hF hI hz).leftSliceDeriv

/-- Every stem-regular function $f \in \mathcal{SR}(U)$ is left slice regular on $U$. -/
theorem IsSliceRegularOn.isLeftSliceRegularOn {f : DivisionOctonionReal → DivisionOctonionReal}
    {U : Set DivisionOctonionReal} (hf : IsSliceRegularOn f U) :
    IsLeftSliceRegularOn f U := by
  rcases hf with ⟨D, rfl, F₁, F₂, hF, heq⟩
  have hreg_ind : IsLeftSliceRegularOn (inducedSliceFun F₁ F₂) (circularization D) := by
    intro I hI z hz
    rw [mem_slicePreimage_iff, mem_circularization_iff_sliceCoord_mem hF.2.1] at hz
    have hre : (sliceEmbed I z).fst.re = z.re := re_sliceEmbed hI z
    have hv : sliceEmbed I z - (sliceEmbed I z).fst.re • (1 : DivisionOctonionReal) =
        z.im • I := by
      rw [hre, sliceEmbed_def, add_sub_cancel_left]
    have hzD : z ∈ D := by
      rcases le_total 0 z.im with him | him
      · have hcoord : sliceCoord (sliceEmbed I z) = z := by
          apply Complex.ext
          · exact hre
          · rw [sliceCoord_im, hv, norm_smul, Real.norm_of_nonneg him, hI.2, mul_one]
        rwa [← hcoord]
      · have hcoord : sliceCoord (sliceEmbed I z) = star z := by
          apply Complex.ext
          · rw [Complex.star_def, Complex.conj_re]; exact hre
          · rw [Complex.star_def, Complex.conj_im, sliceCoord_im, hv, norm_smul,
              Real.norm_of_nonpos him, hI.2, mul_one]
        rw [hcoord] at hz
        simpa using hF.2.1 hz
    exact ⟨_, hasLeftSliceDerivAt_inducedSliceFun hF hI hzD⟩
  exact hreg_ind.congr_of_isOpen (isOpen_circularization hF.1 hF.2.1) fun x hx ↦ (heq hx).symm

/-- Octonionic conjugation $x \mapsto \bar{x}$ does not admit a left slice derivative along any
$I \in \mathbb{S}_{\mathbb{O}}$ at any $z \in \mathbb{C}$. -/
theorem not_hasLeftSliceDerivAt_star {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    (z : ℂ) (b : DivisionOctonionReal) :
    ¬ HasLeftSliceDerivAt star b I z := by
  intro hderiv
  rw [hasLeftSliceDerivAt_iff] at hderiv
  let S : ℂ →L[ℝ] DivisionOctonionReal :=
    Complex.reCLM.smulRight (1 : DivisionOctonionReal) - Complex.imCLM.smulRight I
  have hS : HasFDerivAt (fun w ↦ star (sliceEmbed I w)) S z := by
    have heq : (fun w ↦ star (sliceEmbed I w)) = S := by
      funext w
      rw [star_sliceEmbed hI w, sliceEmbed_def]
      simp [S, Complex.conj_re, Complex.conj_im, neg_smul, sub_eq_add_neg]
    rw [heq]
    exact S.hasFDerivAt
  have heq_map : S = leftSliceDerivMap I b := HasFDerivAt.unique hS hderiv
  have h1 : S 1 = leftSliceDerivMap I b 1 := DFunLike.congr_fun heq_map 1
  have hb1 : b = 1 := by
    have hS1 : S 1 = 1 := by simp [S]
    have hL1 : leftSliceDerivMap I b 1 = b := by simp
    exact hL1.symm.trans (h1.symm.trans hS1)
  have hI_eq : S Complex.I = leftSliceDerivMap I b Complex.I :=
    DFunLike.congr_fun heq_map Complex.I
  have hSI : S Complex.I = -I := by simp [S]
  have hLI : leftSliceDerivMap I b Complex.I = I := by simp [hb1]
  have hneg : -I = I := hSI.symm.trans (hI_eq.trans hLI)
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg.symm
  have hI0 : I = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact ne_zero_of_mem_imaginaryUnitSphere hI hI0

/-- Octonionic conjugation $x \mapsto \bar{x}$ is not left slice regular on any nonempty subset of
$\mathbb{O}$. -/
theorem not_isLeftSliceRegularOn_star {U : Set DivisionOctonionReal} (hU : U.Nonempty) :
    ¬ IsLeftSliceRegularOn star U := by
  intro hreg
  obtain ⟨x, hx⟩ := hU
  have hx_decomp : x = x.fst.re • (1 : DivisionOctonionReal) +
      (x - x.fst.re • (1 : DivisionOctonionReal)) := (add_sub_cancel _ _).symm
  obtain ⟨I, hI, hslice⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_add x.fst.re
    (sub_re_smul_one_mem_imaginary x)
  rw [← hx_decomp] at hslice
  have hz : ⟨x.fst.re, ‖x - x.fst.re • (1 : DivisionOctonionReal)‖⟩ ∈ slicePreimage U I := by
    rw [mem_slicePreimage_iff, hslice]
    exact hx
  obtain ⟨b, hb⟩ := hreg hI _ hz
  exact not_hasLeftSliceDerivAt_star hI _ b hb

/-- A subset $U \subseteq \mathbb{O}$ is a slice domain if it is open, preconnected, meets the
real axis $\mathbb{R} \cdot 1$, and every slice preimage $U_I = \iota_I^{-1}(U)$
($I \in \mathbb{S}_{\mathbb{O}}$) is preconnected in $\mathbb{C}$. -/
def IsSliceDomain (U : Set DivisionOctonionReal) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧
    (U ∩ Set.range (fun t : ℝ ↦ t • (1 : DivisionOctonionReal))).Nonempty ∧
    ∀ I ∈ imaginaryUnitSphere, IsPreconnected (slicePreimage U I)

/-- Definitional characterization of `TauCeti.DivisionOctonionReal.IsSliceDomain`. -/
@[simp, grind =]
theorem isSliceDomain_iff {U : Set DivisionOctonionReal} :
    IsSliceDomain U ↔ IsOpen U ∧ IsPreconnected U ∧
      (U ∩ Set.range (fun t : ℝ ↦ t • (1 : DivisionOctonionReal))).Nonempty ∧
      ∀ I ∈ imaginaryUnitSphere, IsPreconnected (slicePreimage U I) :=
  Iff.rfl

/-- Every open ball $B_{\mathbb{O}}(0, R)$ with $R > 0$ is a slice domain. -/
theorem isSliceDomain_ball {R : ℝ} (hR : 0 < R) :
    IsSliceDomain (Metric.ball (0 : DivisionOctonionReal) R) :=
  ⟨isOpen_ball, (convex_ball (0 : DivisionOctonionReal) R).isPreconnected,
    ⟨0, mem_ball_self hR, ⟨0, zero_smul ℝ _⟩⟩,
    fun _ hI ↦ by
      rw [slicePreimage_ball hI R]
      exact (convex_ball (0 : ℂ) R).isPreconnected⟩

/-- The whole octonion space $\mathbb{O}$ is a slice domain. -/
theorem isSliceDomain_univ : IsSliceDomain (Set.univ : Set DivisionOctonionReal) :=
  ⟨isOpen_univ, isPreconnected_univ, ⟨0, Set.mem_univ _, ⟨0, zero_smul ℝ _⟩⟩,
    fun _ _ ↦ isPreconnected_univ⟩

/-- An axially symmetric open preconnected set $U \subseteq \mathbb{O}$ meeting the real axis
$\mathbb{R} \cdot 1$ is automatically a slice domain: every slice preimage $U_I = \iota_I^{-1}(U)$
($I \in \mathbb{S}_{\mathbb{O}}$) is preconnected in $\mathbb{C}$. -/
theorem isSliceDomain_of_isAxiallySymmetric {U : Set DivisionOctonionReal}
    (hU_sym : IsAxiallySymmetric U) (hU_open : IsOpen U) (hU_pre : IsPreconnected U)
    (hU_real : (U ∩ Set.range (fun t : ℝ ↦ t • (1 : DivisionOctonionReal))).Nonempty) :
    IsSliceDomain U := by
  refine ⟨hU_open, hU_pre, hU_real, fun I hI ↦ ?_⟩
  obtain ⟨_, ht₀U, t, rfl⟩ := hU_real
  set S : Set ℂ := slicePreimage U I
  set Splus : Set ℂ := S ∩ {z : ℂ | 0 ≤ z.im}
  have hSplus_eq : Splus = sliceCoord '' U := by
    ext z
    constructor
    · rintro ⟨hzS, hzim⟩
      refine ⟨sliceEmbed I z, hzS, ?_⟩
      apply Complex.ext
      · exact re_sliceEmbed hI z
      · rw [sliceCoord_im, re_sliceEmbed hI z, sliceEmbed_def, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hzim, hI.2, mul_one]
    · rintro ⟨x, hxU, rfl⟩
      refine ⟨hU_sym hxU (sliceEmbed_sliceCoord_mem_axialSphere hI x), norm_nonneg _⟩
  have hSplus_pre : IsPreconnected Splus := by
    rw [hSplus_eq]
    exact hU_pre.image sliceCoord continuous_sliceCoord.continuousOn
  have hS_conj : Complex.IsConjInvariant S :=
    isConjInvariant_slicePreimage_of_isAxiallySymmetric hU_sym hI
  have hS_eq : S = Splus ∪ star '' Splus := by
    ext z
    constructor
    · intro hzS
      rcases le_total 0 z.im with hzim | hzim
      · exact Or.inl ⟨hzS, hzim⟩
      · refine Or.inr ⟨star z, ⟨hS_conj hzS, by simp [hzim]⟩, star_star z⟩
    · rintro (⟨hzS, _⟩ | ⟨w, ⟨hwS, _⟩, rfl⟩)
      · exact hzS
      · exact hS_conj hwS
  have ht_mem : (t : ℂ) ∈ Splus := by
    refine ⟨?_, by simp⟩
    rw [mem_slicePreimage_iff, sliceEmbed_ofReal]
    exact ht₀U
  have ht_inter : (Splus ∩ star '' Splus).Nonempty :=
    ⟨(t : ℂ), ht_mem, ⟨(t : ℂ), ht_mem, by simp⟩⟩
  rw [hS_eq]
  exact hSplus_pre.union' ht_inter (hSplus_pre.image star continuous_star.continuousOn)

end CullenDeriv

end TauCeti.DivisionOctonionReal
