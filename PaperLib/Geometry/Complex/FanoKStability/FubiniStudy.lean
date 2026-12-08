/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerPotential
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Fubini–Study Kähler Form and Hyperplane Class on Complex Projective Space

Construction (under standard Lean axioms) of the canonical Fubini–Study Kähler two-form
$\omega_{\mathrm{FS}} = \frac{i}{2\pi}\partial\bar{\partial}\log\lVert Z\rVert^2$ on
`ComplexProjectiveSpace N` in `PaperLib.Geometry.Complex.FanoKStability.FubiniStudy`, together
with its smoothness, $J$-invariance, taming, $d$-closedness, Kählerity, and de Rham hyperplane
class $H = [\omega_{\mathrm{FS}}]$.

## Main definitions

- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm`: the canonical Fubini–Study
  smooth two-form on `ComplexProjectiveSpace N`, normalized so that $\int_{\mathbb{CP}^1}
  \omega_{\mathrm{FS}} = 1$.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.hyperplaneClass`: the degree-$2$ de Rham
  cohomology hyperplane class $H = [\omega_{\mathrm{FS}}] \in H^2_{\mathrm{dR}}(\mathbb{CP}^N,
  \mathbb{R})$.

## Main results

- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.invariant_fubiniStudyForm`: $J$-invariance of
  the Fubini–Study form under the standard complex structure on `ComplexProjectiveSpace N`.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.tames_fubiniStudyForm`: positivity (taming) of
  the Fubini–Study form via the Hermitian Lagrange identity.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.isClosed_fubiniStudyForm`: $d$-closedness of
  the Fubini–Study form via local pullback to the affine Kähler potential.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.isKahler_fubiniStudyForm`: the Fubini–Study
  form is a Kähler form on `ComplexProjectiveSpace N`.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.hyperplaneClass_def`: definitional unfolding
  of the hyperplane de Rham class.

## References

- P. Griffiths and J. Harris, *Principles of Algebraic Geometry*,
  John Wiley & Sons, 1994, doi:10.1002/9781118032527.
- T. Bouche, *Convergence de la métrique de Fubini–Study d'un fibré linéaire positif*,
  Ann. Inst. Fourier 40 (1990), 117–130, doi:10.5802/aif.1206.
- S. K. Donaldson, *Scalar curvature and stability of toric varieties*,
  J. Differential Geom. 62 (2002), 289–349, doi:10.4310/jdg/1090950195.
- G. Székelyhidi, *An Introduction to Extremal Kähler Metrics*,
  Graduate Studies in Mathematics 152, AMS, 2014, doi:10.1090/gsm/152.
-/

public section
noncomputable section

open Bundle ComplexConjugate Set
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Complex.ComplexProjectiveSpace

open TauCeti TauCeti.ComplexProjectiveSpace

/-! ### Fubini–Study Kähler form on `ComplexProjectiveSpace N` -/

section FubiniStudy

variable (N : ℕ)

private def homHerm (u v : Fin (N + 1) → ℂ) : ℂ := ∑ j, conj (u j) * v j

private def homNormSq (z : Fin (N + 1) → ℂ) : ℝ := ∑ j, ‖z j‖ ^ 2

private def fubiniStudyHerm (Z U V : Fin (N + 1) → ℂ) : ℂ :=
  ((homNormSq N Z : ℂ) * homHerm N U V - homHerm N U Z * homHerm N Z V) /
    ((Real.pi * (homNormSq N Z) ^ 2 : ℝ) : ℂ)

private lemma homHerm_self (z : Fin (N + 1) → ℂ) : homHerm N z z = (homNormSq N z : ℂ) := by
  simp only [homHerm, homNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun j _ ↦ Complex.conj_mul' (z j)

private lemma homNormSq_insertNth_one_eq (k : Fin (N + 1)) (z : Fin N → ℂ) :
    homNormSq N (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) = 1 + ∑ j : Fin N, ‖z j‖ ^ 2 := by
  rw [homNormSq, Fin.sum_univ_succAbove _ k]; simp

private lemma homNormSq_insertNth_one_pos (k : Fin (N + 1)) (z : Fin N → ℂ) :
    0 < homNormSq N (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) := by
  rw [homNormSq_insertNth_one_eq]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖z j‖]

private lemma homHerm_add_left (U₁ U₂ V : Fin (N + 1) → ℂ) :
    homHerm N (U₁ + U₂) V = homHerm N U₁ V + homHerm N U₂ V := by
  simp only [homHerm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma homHerm_add_right (U V₁ V₂ : Fin (N + 1) → ℂ) :
    homHerm N U (V₁ + V₂) = homHerm N U V₁ + homHerm N U V₂ := by
  simp only [homHerm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma homHerm_smul_left (c : ℂ) (U V : Fin (N + 1) → ℂ) :
    homHerm N (c • U) V = conj c * homHerm N U V := by
  simp only [homHerm, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

private lemma homHerm_smul_right (c : ℂ) (U V : Fin (N + 1) → ℂ) :
    homHerm N U (c • V) = c * homHerm N U V := by
  simp only [homHerm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma homHerm_conj_swap (U V : Fin (N + 1) → ℂ) : conj (homHerm N U V) = homHerm N V U := by
  simp only [homHerm, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private lemma homNormSq_smul (c : ℂ) (Z : Fin (N + 1) → ℂ) :
    homNormSq N (c • Z) = ‖c‖ ^ 2 * homNormSq N Z := by
  simp only [homNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma insertNth_zero_add (k : Fin (N + 1)) (a b : Fin N → ℂ) :
    Fin.insertNth (α := fun _ ↦ ℂ) k 0 (a + b) = Fin.insertNth k 0 a + Fin.insertNth k 0 b := by
  ext j; induction j using k.succAboveCases <;> simp

private lemma insertNth_zero_smul (k : Fin (N + 1)) (c : ℂ) (a : Fin N → ℂ) :
    Fin.insertNth (α := fun _ ↦ ℂ) k 0 (c • a) = c • Fin.insertNth k 0 a := by
  ext j; induction j using k.succAboveCases <;> simp

private lemma insertNth_zero_rsmul (k : Fin (N + 1)) (r : ℝ) (a : Fin N → ℂ) :
    Fin.insertNth (α := fun _ ↦ ℂ) k 0 (r • a) = (r : ℂ) • Fin.insertNth k 0 a := by
  ext j; induction j using k.succAboveCases <;> simp [Complex.real_smul]

private lemma fubiniStudyHerm_invariant {c : ℂ} (hc : c ≠ 0) (α β : ℂ)
    (Z U V : Fin (N + 1) → ℂ) :
    fubiniStudyHerm N (c • Z) (c • U + α • Z) (c • V + β • Z) = fubiniStudyHerm N Z U V := by
  have hc2 : (‖c‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hcc : conj c * c = ((‖c‖ : ℂ) ^ 2) := Complex.conj_mul' c
  simp only [fubiniStudyHerm, homNormSq_smul, homHerm_add_right, homHerm_add_left,
    homHerm_smul_right, homHerm_smul_left, homHerm_self]
  have hnum : (((‖c‖ ^ 2 * homNormSq N Z : ℝ) : ℂ) *
        (c * (conj c * homHerm N U V + conj α * homHerm N Z V) +
          β * (conj c * homHerm N U Z + conj α * (homNormSq N Z : ℂ))) -
      c * (conj c * homHerm N U Z + conj α * (homNormSq N Z : ℂ)) *
        (c * (conj c * homHerm N Z V) + β * (conj c * (homNormSq N Z : ℂ)))) =
      (((‖c‖ ^ 2 : ℝ) : ℂ) ^ 2) *
        ((homNormSq N Z : ℂ) * homHerm N U V - homHerm N U Z * homHerm N Z V) := by
    push_cast
    calc _ = ((homNormSq N Z : ℂ) * homHerm N U V - homHerm N U Z * homHerm N Z V) *
              (conj c * c) ^ 2 + ((‖c‖ : ℂ) ^ 2 - conj c * c) * (homNormSq N Z : ℂ) *
              (c * (conj c * homHerm N U V + conj α * homHerm N Z V) +
                β * (conj c * homHerm N U Z + conj α * (homNormSq N Z : ℂ))) := by ring
      _ = _ := by rw [hcc, sub_self, zero_mul, zero_mul, add_zero]; ring
  have hden : ((Real.pi * (‖c‖ ^ 2 * homNormSq N Z) ^ 2 : ℝ) : ℂ) =
      (((‖c‖ ^ 2 : ℝ) : ℂ) ^ 2) * ((Real.pi * (homNormSq N Z) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc2))]

private lemma fubiniStudyHerm_self_im (Z U : Fin (N + 1) → ℂ) :
    (fubiniStudyHerm N Z U U).im = 0 := by
  have hconj : conj (fubiniStudyHerm N Z U U) = fubiniStudyHerm N Z U U := by
    simp only [fubiniStudyHerm, map_div₀, map_sub, map_mul, Complex.conj_ofReal,
      homHerm_conj_swap]; ring
  linarith [Complex.conj_im (fubiniStudyHerm N Z U U), congrArg Complex.im hconj]

private def fubiniStudyAlt (k : Fin (N + 1)) (z : Fin N → ℂ) :
    (Fin N → ℂ) [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := (fubiniStudyHerm N (Fin.insertNth k 1 z) (Fin.insertNth k 0 (v 0))
    (Fin.insertNth k 0 (v 1))).im
  map_update_add' v i a b := by
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
        Function.update_of_ne (by simp : (1 : Fin 2) ≠ 0),
        Function.update_of_ne (by simp : (0 : Fin 2) ≠ 1), insertNth_zero_add, fubiniStudyHerm,
        homHerm_add_left, homHerm_add_right, mul_add, add_mul, Complex.div_ofReal_im,
        Complex.sub_im, Complex.add_im]; ring
  map_update_smul' v i r a := by
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Function.update_self, smul_eq_mul, RingHom.id_apply,
        Function.update_of_ne (by simp : (1 : Fin 2) ≠ 0),
        Function.update_of_ne (by simp : (0 : Fin 2) ≠ 1), insertNth_zero_rsmul, fubiniStudyHerm,
        homHerm_smul_left, homHerm_smul_right, Complex.conj_ofReal, Complex.div_ofReal_im,
        Complex.sub_im, Complex.mul_im, Complex.re_ofReal_mul, Complex.ofReal_re,
        Complex.ofReal_im]; ring
  map_eq_zero_of_eq' v {i j} hv hij := by
    rw [show v 0 = v 1 by fin_cases i <;> fin_cases j <;> simp_all]
    exact fubiniStudyHerm_self_im N _ _
  cont := by
    have hins (i : Fin 2) : Continuous (fun v : Fin 2 → Fin N → ℂ ↦
        Fin.insertNth (α := fun _ ↦ ℂ) k 0 (v i)) :=
      continuous_const.finInsertNth k (continuous_apply i)
    have hH (f g : (Fin 2 → Fin N → ℂ) → Fin (N + 1) → ℂ) (hf : Continuous f) (hg : Continuous g) :
        Continuous (fun v ↦ homHerm N (f v) (g v)) := by dsimp only [homHerm]; fun_prop
    exact Complex.continuous_im.comp (((continuous_const.mul (hH _ _ (hins 0) (hins 1))).sub
      ((hH _ _ (hins 0) continuous_const).mul (hH _ _ continuous_const (hins 1)))).div_const _)

private def chartIdx (p : ComplexProjectiveSpace N) : Fin (N + 1) :=
  (exists_mem_affineOpen p).choose

private lemma chartAt_eq_affineChart (p : ComplexProjectiveSpace N) :
    chartAt (Fin N → ℂ) p = affineChart (chartIdx N p) := rfl

private def fubiniStudyRough : RoughForm 𝓘(ℝ, Fin N → ℂ) (ComplexProjectiveSpace N) ℝ 2 :=
  fun p ↦ fubiniStudyAlt N (chartIdx N p) (affineChart (chartIdx N p) p)

private lemma insertNth_fderiv_transition (k l : Fin (N + 1)) {z : Fin N → ℂ}
    (hz : Fin.insertNth (α := fun _ ↦ ℂ) k 1 z l ≠ 0) (u : Fin N → ℂ) :
    ∃ α : ℂ, Fin.insertNth (α := fun _ ↦ ℂ) l 0
        (fderiv ℝ ((affineChart k).symm.trans (affineChart l)) z u) =
      (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z l)⁻¹ • Fin.insertNth k 0 u +
        α • Fin.insertNth k 1 z := by
  let Z : (Fin N → ℂ) → (Fin (N + 1) → ℂ) := fun w ↦ Fin.insertNth (α := fun _ ↦ ℂ) k 1 w
  let c : (Fin N → ℂ) → ℂ := fun w ↦ (Z w l)⁻¹
  let Φ : (Fin N → ℂ) → (Fin N → ℂ) := (affineChart k).symm.trans (affineChart l)
  let mkL (idx : Fin (N + 1)) : (Fin N → ℂ) →L[ℝ] (Fin (N + 1) → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ idx.succAboveCases (0 : (Fin N → ℂ) →L[ℝ] ℂ)
      (fun m ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) m) j
  have hmkL (idx : Fin (N + 1)) (v : Fin N → ℂ) :
      mkL idx v = Fin.insertNth (α := fun _ ↦ ℂ) idx 0 v := by
    ext j; induction j using idx.succAboveCases <;> simp [mkL]
  have hIns (idx : Fin (N + 1)) (y : Fin N → ℂ) :
      HasFDerivAt (fun w : Fin N → ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) idx 1 w) (mkL idx) y :=
    hasFDerivAt_pi.2 fun j ↦ by
      induction j using idx.succAboveCases with
      | x => simpa [mkL] using hasFDerivAt_const (1 : ℂ) y
      | p m => simpa [mkL] using hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℂ) m y
  have hZ_diff : HasFDerivAt Z (mkL k) z := hIns k z
  have hc_diff : DifferentiableAt ℝ c z := ((hasFDerivAt_pi.mp hZ_diff l).differentiableAt).inv hz
  have hΦ_eq : ∀ᶠ w in 𝓝 z, Fin.insertNth (α := fun _ ↦ ℂ) l 1 (Φ w) = c w • Z w := by
    have hcont : Continuous (fun w : Fin N → ℂ ↦ Z w l) := (continuous_apply l).comp
      (continuous_const.finInsertNth (A := fun _ : Fin (N + 1) ↦ ℂ) k continuous_id)
    filter_upwards [(isOpen_ne.preimage hcont).mem_nhds hz] with w (hw : Z w l ≠ 0)
    ext j; induction j using l.succAboveCases with
    | x => simp [c, hw]
    | p m => simp [Φ, Z, c, div_eq_inv_mul]
  have hΦ_diff : DifferentiableAt ℝ Φ z := by
    have hmem : z ∈ ((affineChart k).symm.trans (affineChart l)).source := by
      simpa [OpenPartialHomeomorph.trans_source, affineChart_symm_apply, affineChart_source,
        affineChart_target, affineParam_mem_affineOpen_iff] using hz
    exact (((contDiffOn_affineChart_transition k l 1).restrict_scalars ℝ).differentiableOn
      one_ne_zero z hmem).differentiableAt
      (((affineChart k).symm.trans (affineChart l)).open_source.mem_nhds hmem)
  have hLHS : HasFDerivAt (fun w ↦ c w • Z w) ((mkL l).comp (fderiv ℝ Φ z)) z :=
    ((hIns l (Φ z)).comp z hΦ_diff.hasFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm hΦ_eq)
  have heq := hLHS.unique (hc_diff.hasFDerivAt.smul (hZ_diff.fderiv ▸ hZ_diff))
  exact ⟨fderiv ℝ c z u, by
    simpa only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hZ_diff.fderiv, hmkL] using
      congrArg (fun L : (Fin N → ℂ) →L[ℝ] (Fin (N + 1) → ℂ) ↦ L u) heq⟩

private lemma fubiniStudyAlt_transition (k l : Fin (N + 1)) {p : ComplexProjectiveSpace N}
    (hpk : p ∈ (affineChart k).source) (hpl : p ∈ affineOpen l) (u v : Fin N → ℂ) :
    let z := affineChart k p
    (fubiniStudyHerm N (Fin.insertNth l 1 (affineChart l p))
      (Fin.insertNth l 0 (fderiv ℝ ((affineChart k).symm.trans (affineChart l)) z u))
      (Fin.insertNth l 0 (fderiv ℝ ((affineChart k).symm.trans (affineChart l)) z v))).im =
    fubiniStudyAlt N k z ![u, v] := by
  intro z
  have hz : Fin.insertNth (α := fun _ ↦ ℂ) k 1 z l ≠ 0 := by
    rw [← affineParam_mem_affineOpen_iff k l z, ← affineChart_symm_apply k z,
      (affineChart k).left_inv hpk]; exact hpl
  obtain ⟨α, hα⟩ := insertNth_fderiv_transition N k l hz u
  obtain ⟨β, hβ⟩ := insertNth_fderiv_transition N k l hz v
  have hZ : Fin.insertNth (α := fun _ ↦ ℂ) l 1 (affineChart l p) =
      (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z l)⁻¹ • Fin.insertNth k 1 z := by
    ext j
    rw [insertNth_affineChart l hpl j, ← (affineChart k).left_inv hpk, affineChart_symm_apply,
      ratio_affineParam]; simp [div_eq_inv_mul]; rfl
  rw [hα, hβ, hZ, fubiniStudyHerm_invariant N (inv_ne_zero hz) α β]; rfl

private lemma isSmoothForm_fubiniStudyRough :
    IsSmoothForm 𝓘(ℝ, Fin N → ℂ) ∞ (fubiniStudyRough N) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v; let k := chartIdx N x
  have hZ : ContDiff ℝ ∞ (fun z : Fin N → ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) :=
    contDiff_pi.2 fun j ↦ by
      induction j using k.succAboveCases with
      | x => simpa using contDiff_const (c := (1 : ℂ))
      | p m => simpa using contDiff_apply ℝ (fun _ : Fin N ↦ ℂ) m
  have hH (f g : (Fin N → ℂ) → Fin (N + 1) → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun z ↦ homHerm N (f z) (g z)) :=
    ContDiff.sum fun j _ ↦
      (Complex.conjCLE.contDiff.comp (contDiff_pi.1 hf j)).mul (contDiff_pi.1 hg j)
  have hns : ContDiff ℝ ∞ (fun z : Fin N → ℂ ↦ homNormSq N (Fin.insertNth k 1 z)) :=
    ContDiff.sum fun j _ ↦ (contDiff_norm_sq ℝ).comp (contDiff_pi.1 hZ j)
  have hsmooth_coord : ContDiff ℝ ∞ (fun z : Fin N → ℂ ↦ fubiniStudyAlt N k z v) := by
    have hnum : ContDiff ℝ ∞ (fun z : Fin N → ℂ ↦
        (homNormSq N (Fin.insertNth k 1 z) : ℂ) *
          homHerm N (Fin.insertNth k 0 (v 0)) (Fin.insertNth k 0 (v 1)) -
        homHerm N (Fin.insertNth k 0 (v 0)) (Fin.insertNth k 1 z) *
          homHerm N (Fin.insertNth k 1 z) (Fin.insertNth k 0 (v 1))) :=
      ((Complex.ofRealCLM.contDiff.comp hns).mul contDiff_const).sub
        ((hH _ _ contDiff_const hZ).mul (hH _ _ hZ contDiff_const))
    have hden := (contDiff_const.mul (hns.pow 2)).inv fun z ↦
      (mul_pos Real.pi_pos (pow_pos (homNormSq_insertNth_one_pos N k z) 2)).ne'
    have hdiv : ContDiff ℝ ∞ (fun z : Fin N → ℂ ↦ fubiniStudyHerm N (Fin.insertNth k 1 z)
        (Fin.insertNth k 0 (v 0)) (Fin.insertNth k 0 (v 1))) := by
      convert hnum.mul (Complex.ofRealCLM.contDiff.comp hden) using 1
      ext z; simp [fubiniStudyHerm, div_eq_mul_inv]
    exact Complex.imCLM.contDiff.comp hdiv
  refine (hsmooth_coord.contMDiff.contMDiffAt.comp x
    contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Fin N → ℂ) x).open_source.mem_nhds
    (mem_chart_source (Fin N → ℂ) x)] with y hy
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  have htrans (i : Fin 2) : tangentCoordChange 𝓘(ℝ, Fin N → ℂ) x y y (v i) =
      fderiv ℝ ((affineChart k).symm.trans (affineChart (chartIdx N y)))
        (affineChart k y) (v i) := by
    rw [tangentCoordChange_def]
    simp only [extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      Function.id_comp, OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
      Function.comp_id, chartAt_eq_affineChart, Set.range_id, fderivWithin_univ]; rfl
  change (fubiniStudyHerm N (Fin.insertNth (chartIdx N y) 1 (affineChart (chartIdx N y) y))
      (Fin.insertNth (chartIdx N y) 0 (tangentCoordChange 𝓘(ℝ, Fin N → ℂ) x y y (v 0)))
      (Fin.insertNth (chartIdx N y) 0 (tangentCoordChange 𝓘(ℝ, Fin N → ℂ) x y y (v 1)))).im = _
  rw [htrans 0, htrans 1, fubiniStudyAlt_transition N k (chartIdx N y) hy
    (exists_mem_affineOpen y).choose_spec (v 0) (v 1)]; rfl

/-- The canonical **Fubini–Study Kähler two-form** `ω_FS = (i / 2π) ∂∂bar log ‖Z‖²` on
`ComplexProjectiveSpace N`, normalized so that `∫_{ℂP¹} ω_FS = 1`. -/
def fubiniStudyForm : SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) (ComplexProjectiveSpace N) :=
  ⟨fubiniStudyRough N, (isSmoothForm_fubiniStudyRough N).mem_smoothBundleForms⟩

private lemma eval₂_fubiniStudyForm_eq (p : ComplexProjectiveSpace N)
    (u v : TangentSpace 𝓘(ℝ, Fin N → ℂ) p) :
    (fubiniStudyForm N).eval₂ p u v =
      (fubiniStudyHerm N (Fin.insertNth (chartIdx N p) 1 (affineChart (chartIdx N p) p))
        (Fin.insertNth (chartIdx N p) 0 u) (Fin.insertNth (chartIdx N p) 0 v)).im := by
  rw [SmoothBundleForm.eval₂_apply]; rfl

private lemma insertNth_ofComplexManifold (p : ComplexProjectiveSpace N)
    (w : TangentSpace 𝓘(ℝ, Fin N → ℂ) p) :
    Fin.insertNth (α := fun _ ↦ ℂ) (chartIdx N p) 0
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
          (ComplexProjectiveSpace N) p w) =
      Complex.I • Fin.insertNth (chartIdx N p) 0 (w : Fin N → ℂ) := by
  let w' : Fin N → ℂ := w
  have h1 : SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
      (ComplexProjectiveSpace N) p w' = (Complex.I • w' : Fin N → ℂ) :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply p w'
  change Fin.insertNth (α := fun _ ↦ ℂ) (chartIdx N p) 0
    (SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
      (ComplexProjectiveSpace N) p w') = Complex.I • Fin.insertNth (chartIdx N p) 0 w'
  rw [h1, insertNth_zero_smul]

/-- `fubiniStudyForm N` is `J`-invariant for the standard complex structure on `ℂP^N`. -/
theorem invariant_fubiniStudyForm :
    (fubiniStudyForm N).Invariant
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) (ComplexProjectiveSpace N)) := by
  rw [SmoothTwoForm.invariant_iff]; intro p u v
  rw [eval₂_fubiniStudyForm_eq, eval₂_fubiniStudyForm_eq,
    insertNth_ofComplexManifold, insertNth_ofComplexManifold]
  congr 1; simp only [fubiniStudyHerm, homHerm_smul_left, homHerm_smul_right, Complex.conj_I]
  ring_nf; simp [Complex.I_sq]; ring

/-- `fubiniStudyForm N` tames the standard complex structure on `ℂP^N`. -/
theorem tames_fubiniStudyForm :
    (fubiniStudyForm N).Tames
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) (ComplexProjectiveSpace N)) := by
  rw [SmoothTwoForm.tames_iff]; intro p u hu
  rw [eval₂_fubiniStudyForm_eq, insertNth_ofComplexManifold]
  let k := chartIdx N p; let u' : Fin N → ℂ := u
  let Z : Fin (N + 1) → ℂ := Fin.insertNth k 1 (affineChart k p)
  let U : Fin (N + 1) → ℂ := Fin.insertNth k 0 u'
  have him : (fubiniStudyHerm N Z U (Complex.I • U)).im =
      (homNormSq N Z * homNormSq N U - ‖homHerm N Z U‖ ^ 2) / (Real.pi * (homNormSq N Z) ^ 2) := by
    have hUZ : homHerm N U Z * homHerm N Z U = ((‖homHerm N Z U‖ : ℂ) ^ 2) := by
      rw [← homHerm_conj_swap N Z U, Complex.conj_mul']
    simp only [fubiniStudyHerm, homHerm_smul_right, homHerm_self, Complex.div_ofReal_im]
    rw [show (homNormSq N Z : ℂ) * (Complex.I * (homNormSq N U : ℂ)) -
        homHerm N U Z * (Complex.I * homHerm N Z U) =
        Complex.I * ((homNormSq N Z * homNormSq N U - ‖homHerm N Z U‖ ^ 2 : ℝ) : ℂ) by
      push_cast; rw [← hUZ]; ring, Complex.I_mul_im, Complex.ofReal_re]
  rw [him]; refine div_pos ?_ (mul_pos Real.pi_pos (pow_pos (homNormSq_insertNth_one_pos N k _) 2))
  have hLag : homNormSq N Z * homNormSq N U - ‖homHerm N Z U‖ ^ 2 =
      ∑ j : Fin (N + 1), ∑ l : Fin (N + 1), (2 : ℝ)⁻¹ * ‖Z j * U l - Z l * U j‖ ^ 2 := by
    have hsq (a b : ℂ) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (conj a * b).re := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    simp only [hsq, norm_mul, mul_pow, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hcross : ∑ j : Fin (N + 1), ∑ l : Fin (N + 1),
        (conj (Z j * U l) * (Z l * U j)).re = ‖homHerm N Z U‖ ^ 2 := by
      rw [show ‖homHerm N Z U‖ ^ 2 = (homHerm N Z U * conj (homHerm N Z U)).re by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re],
        show (∑ j, ∑ l, (conj (Z j * U l) * (Z l * U j)).re) =
          (∑ j, ∑ l, conj (Z j * U l) * (Z l * U j)).re by simp [Complex.re_sum]]
      congr 1; simp only [homHerm, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp only [hcross, homNormSq]; ring
  rw [hLag]; obtain ⟨m, hm⟩ : ∃ m : Fin N, u' m ≠ 0 := by by_contra! h; exact hu (funext h)
  have hterm : 0 < (2 : ℝ)⁻¹ * ‖Z k * U (k.succAbove m) - Z (k.succAbove m) * U k‖ ^ 2 := by
    simp only [Z, U, Fin.insertNth_apply_same (α := fun _ ↦ ℂ),
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ), one_mul, mul_zero, sub_zero]; positivity
  linarith [Finset.single_le_sum (f := fun l ↦ (2 : ℝ)⁻¹ * ‖Z k * U l - Z l * U k‖ ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ (k.succAbove m)),
    Finset.single_le_sum (f := fun j ↦ ∑ l, (2 : ℝ)⁻¹ * ‖Z j * U l - Z l * U j‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ k)]

private lemma contMDiff_real_affineChart_symm (k : Fin (N + 1)) :
    ContMDiff 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ) ∞ (affineChart k).symm := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_affineChart_symm k ∞).restrictScalars ℝ

private lemma mpullback_affineChart_symm_fubiniStudyForm (k : Fin (N + 1)) :
    SmoothForm.mpullback (affineChart k).symm
        (contMDiff_real_affineChart_symm N k) (fubiniStudyForm N) =
      realIDelDelBar (Fin N → ℂ)
        ⟨fun z : Fin N → ℂ ↦ (2 * Real.pi)⁻¹ * Real.log (1 + ∑ j : Fin N, ‖z j‖ ^ 2),
          (contDiff_const.mul ((contDiff_const.add (ContDiff.sum fun j _ ↦
              (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ : Fin N ↦ ℂ) j))).log fun z ↦ by
            have : (0 : ℝ) ≤ ∑ j : Fin N, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            change 1 + ∑ j : Fin N, ‖z j‖ ^ 2 ≠ 0; linarith)).contMDiff⟩ := by
  let S : (Fin N → ℂ) → ℝ := fun z ↦ 1 + ∑ j : Fin N, ‖z j‖ ^ 2
  have hS_pos (z : Fin N → ℂ) : 0 < S z := by
    have : (0 : ℝ) ≤ ∑ j : Fin N, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [S]; linarith
  let φ : C^∞⟮𝓘(ℝ, Fin N → ℂ), Fin N → ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun z ↦ (2 * Real.pi)⁻¹ * Real.log (S z),
      (contDiff_const.mul ((contDiff_const.add (ContDiff.sum fun j _ ↦
        (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ : Fin N ↦ ℂ) j))).log
        fun z ↦ (hS_pos z).ne')).contMDiff⟩
  let dS (z : Fin N → ℂ) : (Fin N → ℂ) →L[ℝ] ℝ :=
    ∑ j : Fin N, (((2 * (z j).re) • Complex.reCLM + (2 * (z j).im) • Complex.imCLM).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j))
  have hdS_apply (z u : Fin N → ℂ) : dS z u = 2 * ∑ j : Fin N, (conj (z j) * u j).re := by
    simp only [dS, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hS_deriv (z : Fin N → ℂ) : HasFDerivAt S (dS z) z := by
    have hnormsq (x : ℂ) : HasFDerivAt (fun y : ℂ ↦ ‖y‖ ^ 2)
        ((2 * x.re) • Complex.reCLM + (2 * x.im) • Complex.imCLM) x := by
      rw [show (fun y : ℂ ↦ ‖y‖ ^ 2) = fun y : ℂ ↦ y.re ^ 2 + y.im ^ 2 by
          ext y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
        show (2 * x.re) • Complex.reCLM + (2 * x.im) • Complex.imCLM =
          ((2 : ℕ) • Complex.reCLM x ^ (2 - 1)) • Complex.reCLM +
          ((2 : ℕ) • Complex.imCLM x ^ (2 - 1)) • Complex.imCLM by ext y; simp [nsmul_eq_mul]]
      exact (Complex.reCLM.hasFDerivAt (x := x) |>.pow 2).add
        (Complex.imCLM.hasFDerivAt (x := x) |>.pow 2)
    have hsum : HasFDerivAt (fun w : Fin N → ℂ ↦ ∑ j : Fin N, ‖w j‖ ^ 2) (dS z) z := by
      simpa [dS] using HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hnormsq (z j)).comp z (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℂ) j z)
    simpa [S] using (hasFDerivAt_const (1 : ℝ) z).fun_add hsum
  have hα (z : Fin N → ℂ) (v : TangentSpace 𝓘(ℝ, Fin N → ℂ) z) :
      (realHalfDC (Fin N → ℂ) φ).1 z ![v] =
        (2 * Real.pi)⁻¹ * (∑ j : Fin N, (conj (z j) * (v : Fin N → ℂ) j).im) / S z := by
    let v' : Fin N → ℂ := v
    rw [realHalfDC_apply, mvfderiv_eq_fderiv_apply,
      show (SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) (Fin N → ℂ) z v :
        Fin N → ℂ) = Complex.I • v' from SmoothAlmostComplexStructure.ofComplexManifold_apply z v',
      (show HasFDerivAt (φ : (Fin N → ℂ) → ℝ) ((2 * Real.pi)⁻¹ • ((S z)⁻¹ • dS z)) z by
        simpa [φ] using ((hS_deriv z).log (hS_pos z).ne').const_mul (2 * Real.pi)⁻¹).fderiv]
    simp only [smul_apply, smul_eq_mul, hdS_apply]
    have him : ∑ j : Fin N, (conj (z j) * (Complex.I • v') j).re =
        -(∑ j : Fin N, (conj (z j) * v' j).im) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show conj (z j) * (Complex.I * v' j) = Complex.I * (conj (z j) * v' j) by ring,
          Complex.I_mul_re]
    rw [him]; ring
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  have hLHS : (SmoothForm.mpullback (affineChart k).symm
      (contMDiff_real_affineChart_symm N k) (fubiniStudyForm N)).eval₂ z u v =
      fubiniStudyAlt N k z ![u, v] := by
    rw [SmoothForm.eval₂_mpullback, eval₂_fubiniStudyForm_eq]
    let p := (affineChart k).symm z
    have hzt : z ∈ (affineChart k).target := by simpa only [affineChart_target] using Set.mem_univ z
    have hmf (w : Fin N → ℂ) : mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ) (affineChart k).symm z w =
        fderiv ℝ ((affineChart k).symm.trans (affineChart (chartIdx N p))) z w := by
      have hd := (contMDiff_real_affineChart_symm N k).mdifferentiableAt (x := z) (by simp)
      simp only [mfderiv, hd, ↓reduceIte, writtenInExtChartAt, extChartAt,
        OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id,
        chartAt_eq_affineChart, Set.range_id, fderivWithin_univ]; rfl
    let u' : Fin N → ℂ := u; let v' : Fin N → ℂ := v
    change (fubiniStudyHerm N (Fin.insertNth (chartIdx N p) 1 (affineChart (chartIdx N p) p))
      (Fin.insertNth (chartIdx N p) 0
        (mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ) (affineChart k).symm z u'))
      (Fin.insertNth (chartIdx N p) 0
        (mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ) (affineChart k).symm z v'))).im =
      fubiniStudyAlt N k z ![u', v']
    rw [hmf u', hmf v', ← (affineChart k).right_inv hzt]
    exact fubiniStudyAlt_transition N k (chartIdx N p) ((affineChart k).map_target hzt)
      (exists_mem_affineOpen p).choose_spec u' v'
  have hRHS : (realIDelDelBar (Fin N → ℂ) φ).eval₂ z u v = fubiniStudyAlt N k z ![u, v] := by
    rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar]
    let Θ : (Fin N → ℂ) → (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℝ := (realHalfDC (Fin N → ℂ) φ).1
    have hdΘ : Differentiable ℝ Θ :=
      (isSmoothForm_modelSpace_iff.1 (realHalfDC (Fin N → ℂ) φ).isSmoothForm).differentiable
        (by simp)
    have hcoord (a w : Fin N → ℂ) :
        Θ w (fun _ ↦ a) = (2 * Real.pi)⁻¹ * (∑ j : Fin N, (conj (w j) * a j).im) / S w := by
      let a_t : TangentSpace 𝓘(ℝ, Fin N → ℂ) w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm a
      have hv : (fun _ : Fin 1 ↦ (a : TangentSpace 𝓘(ℝ, Fin N → ℂ) w)) = ![a_t] := by
        funext i; fin_cases i; exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) w a).symm
      change (realHalfDC (Fin N → ℂ) φ).1 w (fun _ ↦ a) = _; rw [hv, hα w a_t]; rfl
    have hstep : mextDeriv (realHalfDC (Fin N → ℂ) φ).1 z ![u, v] =
        fderiv ℝ (fun w ↦ Θ w fun _ ↦ v) z u - fderiv ℝ (fun w ↦ Θ w fun _ ↦ u) z v :=
      (congrArg (fun A : (Fin N → ℂ) [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![u, v])
        (mextDeriv_eq_extDeriv (realHalfDC (Fin N → ℂ) φ).1 z)).trans
        (extDeriv_apply_pair_of_differentiableAt (hdΘ z) u v)
    rw [hstep]
    have hd_α (a b : Fin N → ℂ) : fderiv ℝ (fun w ↦ Θ w fun _ ↦ a) z b =
        (2 * Real.pi)⁻¹ * ((∑ j, (conj (b j) * a j).im) * S z -
          (∑ j, (conj (z j) * a j).im) * (2 * ∑ j, (conj (z j) * b j).re)) / (S z) ^ 2 := by
      let L : (Fin N → ℂ) →L[ℝ] ℝ := (2 * Real.pi)⁻¹ • ∑ j : Fin N,
        ((Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (a j))).comp
          (Complex.conjCLE.toContinuousLinearMap.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j)))
      have hL_apply (w : Fin N → ℂ) :
          L w = (2 * Real.pi)⁻¹ * ∑ j : Fin N, (conj (w j) * a j).im := by
        simp only [L, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
          ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul]
      have hinvS : HasFDerivAt (fun w ↦ (S w)⁻¹) ((-(S z ^ 2)⁻¹) • dS z) z := by
        rw [show ((-(S z ^ 2)⁻¹) • dS z) =
            (ContinuousLinearMap.toSpanSingleton ℝ (-(S z ^ 2)⁻¹)).comp (dS z) by
          ext w; simp [mul_comm]]
        exact ((hasDerivAt_inv (hS_pos z).ne').hasFDerivAt).comp z (hS_deriv z)
      rw [show (fun w ↦ Θ w fun _ ↦ a) = fun w ↦ L w * (S w)⁻¹ from
          funext fun w ↦ by rw [hcoord a w, hL_apply w, div_eq_mul_inv],
        ((show HasFDerivAt L L z from L.hasFDerivAt).fun_mul hinvS).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hL_apply, hdS_apply]
      have hS0 : S z ≠ 0 := (hS_pos z).ne'; field_simp; ring
    let u' : Fin N → ℂ := u; let v' : Fin N → ℂ := v; rw [hd_α v' u', hd_α u' v']
    change _ = (fubiniStudyHerm N (Fin.insertNth k 1 z) (Fin.insertNth k 0 u')
      (Fin.insertNth k 0 v')).im
    have hHuv : homHerm N (Fin.insertNth k 0 u') (Fin.insertNth k 0 v') = ∑ j, conj (u' j) * v' j :=
      by rw [homHerm, Fin.sum_univ_succAbove _ k]; simp
    have hHuz : homHerm N (Fin.insertNth k 0 u') (Fin.insertNth k 1 z) = ∑ j, conj (u' j) * z j :=
      by rw [homHerm, Fin.sum_univ_succAbove _ k]; simp
    have hHzv : homHerm N (Fin.insertNth k 1 z) (Fin.insertNth k 0 v') = ∑ j, conj (z j) * v' j :=
      by rw [homHerm, Fin.sum_univ_succAbove _ k]; simp
    have hHvu_im : ∑ j, (conj (v' j) * u' j).im = -(∑ j, (conj (u' j) * v' j).im) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← show conj (conj (u' j) * v' j) = conj (v' j) * u' j by simp [mul_comm],
          Complex.conj_im]
    have hHuz_conj : conj (∑ j, conj (z j) * u' j) = ∑ j, conj (u' j) * z j := by
      simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    rw [hHvu_im]
    simp only [fubiniStudyHerm, homNormSq_insertNth_one_eq, hHuv, hHuz, hHzv, Complex.div_ofReal_im,
      Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ← hHuz_conj,
      Complex.conj_re, Complex.conj_im, Complex.re_sum, Complex.im_sum]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hS0 : S z ≠ 0 := (hS_pos z).ne'
    field_simp; ring
  rw [hLHS, hRHS]

/-- `fubiniStudyForm N` is `d`-closed on `ComplexProjectiveSpace N`. -/
theorem isClosed_fubiniStudyForm : (fubiniStudyForm N).IsClosed := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]; intro p
  let k := chartIdx N p; let z := affineChart k p
  have hp_open : p ∈ affineOpen k := (exists_mem_affineOpen p).choose_spec
  have hp : p ∈ (affineChart k).source := by simpa only [affineChart_source] using hp_open
  have hsymm : IsLocalDiffeomorph 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ) ∞ (affineChart k).symm := by
    have hℂ : IsLocalDiffeomorph 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) ∞ (affineChart k).symm := fun w ↦
      (affineChart k).isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas ((mem_atlas_iff _).2 ⟨k, rfl⟩))
        (by simpa only [affineChart_target] using Set.mem_univ w)
    simpa only [modelWithCornersSelf_restrictScalars] using hℂ.restrictScalars ℝ
  have hm0 : (SmoothForm.mpullback (affineChart k).symm (contMDiff_real_affineChart_symm N k)
      (mextDerivₗ 𝓘(ℝ, Fin N → ℂ) 2 (fubiniStudyForm N))).1 z = 0 := by
    rw [← SmoothForm.mextDerivₗ_mpullback, mextDerivₗ_apply]
    exact (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).mp
      (by rw [mpullback_affineChart_symm_fubiniStudyForm N k]; exact isClosed_realIDelDelBar _) z
  have hinv := hsymm.isInvertible_mfderiv (by simp) z
  have hm_at_symm : mextDeriv (fubiniStudyForm N).1 ((affineChart k).symm z) = 0 := by
    ext v; choose w hw using fun i : Fin 3 ↦ hinv.surjective (v i)
    have happ := congrArg (fun A : TangentSpace 𝓘(ℝ, Fin N → ℂ) z [⋀^Fin 3]→L[ℝ] ℝ ↦ A w) hm0
    rw [SmoothForm.coe_mpullback, mextDerivₗ_apply, mpullback_apply, funext hw] at happ
    simpa using happ
  rwa [(affineChart k).left_inv hp] at hm_at_symm

/-- **The Fubini–Study form on `ℂP^N` is a Kähler form.** -/
theorem isKahler_fubiniStudyForm : (fubiniStudyForm N).IsKahlerForm (Fin N → ℂ) :=
  SmoothTwoForm.isKahlerForm_iff.mpr
    ⟨isClosed_fubiniStudyForm N, ⟨invariant_fubiniStudyForm N, tames_fubiniStudyForm N⟩⟩

/-- The **hyperplane class** `H = [ω_FS] ∈ H²_dR(ℂP^N, ℝ)` represented by the Fubini–Study form. -/
def hyperplaneClass : deRhamCohomology 𝓘(ℝ, Fin N → ℂ) (ComplexProjectiveSpace N) 2 :=
  deRhamCohomology.mk 𝓘(ℝ, Fin N → ℂ) 2 ⟨fubiniStudyForm N,
    (mem_closedForms 𝓘(ℝ, Fin N → ℂ) _).mpr
      ((SmoothForm.isClosed_def _).mp (isClosed_fubiniStudyForm N))⟩

/-- Definitional unfolding of
`PaperLib.Geometry.Complex.ComplexProjectiveSpace.hyperplaneClass`. -/
theorem hyperplaneClass_def : hyperplaneClass N = deRhamCohomology.mk 𝓘(ℝ, Fin N → ℂ) 2
    ⟨fubiniStudyForm N, (mem_closedForms 𝓘(ℝ, Fin N → ℂ) _).mpr
      ((SmoothForm.isClosed_def _).mp (isClosed_fubiniStudyForm N))⟩ := (rfl)

end FubiniStudy

end PaperLib.Geometry.Complex.ComplexProjectiveSpace

end
