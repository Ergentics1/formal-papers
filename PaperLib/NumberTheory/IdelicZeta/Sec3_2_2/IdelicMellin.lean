/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_2.IdelicHaar
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Global Idelic Zeta Functions, Functional Equation, and Shell Holomorphicity

This module defines the global idelic zeta integrals, truncated shell integrals, $\omega$-isotypic
Mellin integrals, and the split-integral global idelic $Z$-function (Section 3.2.2) for any number
field `K`, any global adelic Schwartz–Bruhat function `f : AdelicSchwartz K`, any finite Haar
measure `μ₁` on `C_K¹`, and any continuous homomorphic section `τ : IdeleNormSection K` of the
idelic norm:

1. **Core definitions** (`idelicZetaIntegral`, `idelicZetaTruncated`, `idelicZetaUpper`,
   `isotypicMellinIntegral`, `isotypicMellinTruncated`, `quasiCharParam`, `globalIdelicZeta`):
   - `idelicZetaIntegral K τ μ₁ f c`: the global idelic zeta integral
     $L(f, c) = \int_{C_K} \Phi_K(f)(x)\,c(x)\,\mathrm{d}\mu(x)$ against `ideleClassHaar τ μ₁`.
   - `idelicZetaTruncated` and `idelicZetaUpper`: the integrals over the compact norm shell
     $C_K[a, b]$ and the upper shell $\{|x|_K \ge 1\}$, respectively.
   - `isotypicMellinIntegral` and `isotypicMellinTruncated`: the $\omega$-isotypic Mellin integral
     $\int_0^\infty \Phi_{K,\omega}(f)(\tau(t))\,t^s\,\frac{\mathrm{d}t}{t}$ and its truncation to
     $[a, b]$.
   - `quasiCharParam τ c`: the unique complex parameter $s \in \mathbb{C}$ such that
     `c = quasiCharOfSection τ (quasiCharNormOneRestriction c) s`.
   - `globalIdelicZeta K τ μ₁ f c`: the split-integral formula
     $$Z(f, \omega \otimes |\cdot|^s) =
       \int_{|x|_K \ge 1} \Phi_K(f)(x)\,c(x)\,\mathrm{d}\mu(x) +
       \int_{|x|_K \ge 1} \Phi_K(\hat{f})(x)\,\hat{c}(x)\,\mathrm{d}\mu(x) +
       \delta_{\omega, 1}\,\mu_1(C_K^1)\left(\frac{\hat{f}(0)}{s - 1} - \frac{f(0)}{s}\right),$$
     together with simplified forms `globalIdelicZeta_of_ne_one`, `globalIdelicZeta_of_eq_one`,
     and `globalIdelicZeta_of_vanish`.
2. **Exact global functional equation** (`globalIdelicZeta_functional_eq`):
   - $Z(f, c) = Z(\hat{f}, \hat{c})$ for every `f : AdelicSchwartz K` and every
     `c : HeckeCharacter K` (via `adelicThetaClass_fourier_fourier`).
3. **Fubini identities and entirety of upper-shell and truncated integrals**:
   - `idelicZetaUpper_eq_mellin`: Fubini identity identifying the upper-shell integral over
     $|x|_K \ge 1$ with the $\omega$-isotypic Mellin integral over $[1, \infty)$.
   - `differentiable_idelicZetaUpper`: entirety in $s \in \mathbb{C}$ of the upper-shell integral
     `s ↦ idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ ω s)`.
   - `idelicZetaTruncated_eq_isotypicMellinTruncated`: Fubini identity identifying the truncated
     shell integral over $C_K[a, b]$ ($0 < a$) with `isotypicMellinTruncated`.
   - `differentiable_isotypicMellinTruncated`: entirety in $s \in \mathbb{C}$ of every truncated
     $\omega$-isotypic Mellin integral over $[a, b]$ ($0 < a$).
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Measure NumberField Set
  TauCeti TauCeti.GlobalNumberFields Topology
open PaperLib.DirichletEta
open scoped BigOperators ENNReal NNReal NumberField Real SchwartzMap

namespace NumberField.IdelicZeta

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Core Definitions: Integrals, Truncations, and Global Idelic Z-Function -/

variable (K) in
/-- The global idelic zeta / Mellin integral on $C_K$:
$$L(f, c) = \int_{C_K} \Phi_K(f)(x)\,c(x)\,\mathrm{d}\mu(x),$$
where $\mu = \mathrm{ideleClassHaar}\,\tau\,\mu_1$ is independent of the section $\tau$. -/
def idelicZetaIntegral (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (c : HeckeCharacter K) : ℂ :=
  ∫ x : IdeleClassGroup (𝓞 K) K,
    adelicThetaClass K f x * ((c x : ℂˣ) : ℂ) ∂ideleClassHaar τ μ₁

variable (K) in
/-- The truncated global idelic zeta integral over the compact norm shell $C_K[a, b]$:
$$\int_{C_K[a, b]} \Phi_K(f)(x)\,c(x)\,\mathrm{d}\mu(x).$$ -/
def idelicZetaTruncated (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (a b : ℝ) (c : HeckeCharacter K) : ℂ :=
  ∫ x in ideleClassInterval K a b,
    adelicThetaClass K f x * ((c x : ℂˣ) : ℂ) ∂ideleClassHaar τ μ₁

variable (K) in
/-- The upper-shell integral $\int_{|x|_K \ge 1} \Phi_K(f)(x)\,c(x)\,\mathrm{d}\mu(x)$, which is
entire in $c \in \Omega(C_K)$ by rapid decay of $\Phi_K(f)$ at $\infty$. -/
def idelicZetaUpper (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (c : HeckeCharacter K) : ℂ :=
  ∫ x in {x : IdeleClassGroup (𝓞 K) K | 1 ≤ ideleClassNormReal K x},
    adelicThetaClass K f x * ((c x : ℂˣ) : ℂ) ∂ideleClassHaar τ μ₁

variable (K) in
/-- The $\omega$-isotypic Mellin integral over $\mathbb{R}_{>0}$:
$$\int_0^\infty \Phi_{K,\omega}(f)(\tau(t))\,t^s\,\frac{\mathrm{d}t}{t}.$$ -/
def isotypicMellinIntegral (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) : ℂ :=
  ∫ t : ℝ,
    isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s
    ∂TauCeti.multHaar

variable (K) in
/-- The truncated $\omega$-isotypic Mellin integral over $[a, b] \subset (0, \infty)$:
$$\int_a^b \Phi_{K,\omega}(f)(\tau(t))\,t^s\,\frac{\mathrm{d}t}{t}.$$ -/
def isotypicMellinTruncated (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    (a b : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Icc a b,
    isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s
    ∂TauCeti.multHaar

/-- The unique complex parameter $s \in \mathbb{C}$ such that
`c = quasiCharOfSection τ (quasiCharNormOneRestriction c) s`, extracted via
`existsUnique_quasiCharOfSection`. -/
def quasiCharParam (τ : IdeleNormSection K) (c : HeckeCharacter K) : ℂ :=
  (existsUnique_quasiCharOfSection τ c).choose

theorem eq_quasiCharOfSection_quasiCharParam (τ : IdeleNormSection K) (c : HeckeCharacter K) :
    c = quasiCharOfSection τ (quasiCharNormOneRestriction c) (quasiCharParam τ c) :=
  (existsUnique_quasiCharOfSection τ c).choose_spec.1

@[simp, grind =]
theorem quasiCharParam_quasiCharOfSection (τ : IdeleNormSection K)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) :
    quasiCharParam τ (quasiCharOfSection τ ω s) = s := by
  have h1 := eq_quasiCharOfSection_quasiCharParam τ (quasiCharOfSection τ ω s)
  rw [quasiCharNormOneRestriction_quasiCharOfSection] at h1
  exact ((existsUnique_quasiCharOfSection τ (quasiCharOfSection τ ω s)).unique
    (existsUnique_quasiCharOfSection τ (quasiCharOfSection τ ω s)).choose_spec.1
    (by simp))

@[simp, grind =]
theorem quasiCharParam_dualQuasiChar (τ : IdeleNormSection K) (c : HeckeCharacter K) :
    quasiCharParam τ (dualQuasiChar c) = 1 - quasiCharParam τ c := by
  have hc := eq_quasiCharOfSection_quasiCharParam τ c
  conv_lhs => rw [hc, dualQuasiChar_quasiCharOfSection, quasiCharParam_quasiCharOfSection]

@[simp, grind =]
theorem re_quasiCharParam (τ : IdeleNormSection K) (c : HeckeCharacter K) :
    (quasiCharParam τ c).re = c.shift := by
  have hc := eq_quasiCharOfSection_quasiCharParam τ c
  conv_rhs => rw [hc, shift_quasiCharOfSection]

variable (K) in
/-- **Definition 3.2.2.5 (Global Idelic Z-function)**: the meromorphic continuation of the global
idelic zeta integral $Z(f, c)$ to all of $\Omega(C_K)$, given by the split-integral formula
$$Z(f, c) = \int_{|x|_K \ge 1} \Phi_K(f)(x)\,c(x)\,\mathrm{d}\mu(x) +
  \int_{|x|_K \ge 1} \Phi_K(\hat{f})(x)\,\hat{c}(x)\,\mathrm{d}\mu(x) +
  \delta_{\omega, 1}\,\mu_1(C_K^1)\left(\frac{\hat{f}(0)}{s - 1} - \frac{f(0)}{s}\right),$$
where $\omega = c|_{C_K^1}$ and $s = \mathrm{quasiCharParam}\,\tau\,c$. -/
def globalIdelicZeta (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (c : HeckeCharacter K) : ℂ :=
  idelicZetaUpper K τ μ₁ f c +
    idelicZetaUpper K τ μ₁ f.fourier (dualQuasiChar c) +
    let _ := Classical.propDecidable
    if quasiCharNormOneRestriction c = 1 then
      (μ₁.real Set.univ : ℂ) *
        (f.fourier 0 / (quasiCharParam τ c - 1) - f 0 / quasiCharParam τ c)
    else 0

theorem globalIdelicZeta_of_ne_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) (f : AdelicSchwartz K)
    {c : HeckeCharacter K} (hω : quasiCharNormOneRestriction c ≠ 1) :
    globalIdelicZeta K τ μ₁ f c =
      idelicZetaUpper K τ μ₁ f c + idelicZetaUpper K τ μ₁ f.fourier (dualQuasiChar c) := by
  simp [globalIdelicZeta, hω]

theorem globalIdelicZeta_of_eq_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) (f : AdelicSchwartz K)
    {c : HeckeCharacter K} (hω : quasiCharNormOneRestriction c = 1) :
    globalIdelicZeta K τ μ₁ f c =
      idelicZetaUpper K τ μ₁ f c + idelicZetaUpper K τ μ₁ f.fourier (dualQuasiChar c) +
        (μ₁.real Set.univ : ℂ) *
          (f.fourier 0 / (quasiCharParam τ c - 1) - f 0 / quasiCharParam τ c) := by
  simp [globalIdelicZeta, hω]

/-- Helper: `adelicThetaClass K f.fourier.fourier x = adelicThetaClass K f x` because `-1 ∈ Kˣ`
is a principal idele and `f.fourier.fourier y = f (-y)`. -/
theorem adelicThetaClass_fourier_fourier (f : AdelicSchwartz K) (x : IdeleClassGroup (𝓞 K) K) :
    adelicThetaClass K f.fourier.fourier x = adelicThetaClass K f x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [adelicThetaClass_mk, adelicThetaClass_mk, adelicTheta_def, adelicTheta_def]
  have hterm : (fun q : Kˣ ↦ f.fourier.fourier ((g : AdeleRing (𝓞 K) K) *
      algebraMap K (AdeleRing (𝓞 K) K) (q : K))) =
      fun q : Kˣ ↦ f ((g : AdeleRing (𝓞 K) K) *
        algebraMap K (AdeleRing (𝓞 K) K) (((-1 : Kˣ) * q : Kˣ) : K)) := by
    funext q
    rw [AdelicSchwartz.fourier_fourier_apply]
    congr 1
    simp only [Units.val_neg, neg_one_mul, map_neg, mul_neg]
  rw [hterm]
  exact (Equiv.mulLeft (-1 : Kˣ)).tsum_eq fun q : Kˣ ↦
    f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K))

/-- **Theorem 3.2.2.1 (1)(b) — Exact Global Functional Equation (3.2.2.2)**:
$$Z(f, c) = Z(\hat{f}, \hat{c})$$
for every `f : AdelicSchwartz K` and every quasi-character `c : HeckeCharacter K`. -/
theorem globalIdelicZeta_functional_eq (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) (f : AdelicSchwartz K) (c : HeckeCharacter K) :
    globalIdelicZeta K τ μ₁ f c = globalIdelicZeta K τ μ₁ f.fourier (dualQuasiChar c) := by
  have hupper_ff : idelicZetaUpper K τ μ₁ f.fourier.fourier (dualQuasiChar (dualQuasiChar c)) =
      idelicZetaUpper K τ μ₁ f c := by
    rw [dualQuasiChar_dualQuasiChar]
    unfold idelicZetaUpper
    refine setIntegral_congr_fun
      (isClosed_le continuous_const continuous_ideleClassNormReal).measurableSet fun x _ ↦ ?_
    rw [adelicThetaClass_fourier_fourier]
  have hfhat_hat0 : f.fourier.fourier 0 = f 0 := by
    rw [AdelicSchwartz.fourier_fourier_apply, neg_zero]
  have hω_dual : quasiCharNormOneRestriction (dualQuasiChar c) =
      (quasiCharNormOneRestriction c)⁻¹ := by
    have hc := eq_quasiCharOfSection_quasiCharParam τ c
    conv_lhs => rw [hc, dualQuasiChar_quasiCharOfSection,
      quasiCharNormOneRestriction_quasiCharOfSection]
  have hω_iff : quasiCharNormOneRestriction (dualQuasiChar c) = 1 ↔
      quasiCharNormOneRestriction c = 1 := by
    rw [hω_dual, inv_eq_one]
  by_cases hω : quasiCharNormOneRestriction c = 1
  · have hω' : quasiCharNormOneRestriction (dualQuasiChar c) = 1 := hω_iff.mpr hω
    rw [globalIdelicZeta_of_eq_one τ μ₁ f hω, globalIdelicZeta_of_eq_one τ μ₁ f.fourier hω',
      hupper_ff, hfhat_hat0, quasiCharParam_dualQuasiChar]
    set s := quasiCharParam τ c
    have h1 : 1 - s - 1 = -s := by ring
    have h2 : f 0 / (-s) - f.fourier 0 / (1 - s) = f.fourier 0 / (s - 1) - f 0 / s := by
      have hsub : -(1 - s) = s - 1 := by ring
      rw [div_neg, ← neg_div_neg_eq (f.fourier 0) (1 - s), hsub]
      ring
    rw [h1, h2]
    ring
  · have hω' : quasiCharNormOneRestriction (dualQuasiChar c) ≠ 1 := mt hω_iff.mp hω
    rw [globalIdelicZeta_of_ne_one τ μ₁ f hω, globalIdelicZeta_of_ne_one τ μ₁ f.fourier hω',
      hupper_ff, add_comm]

/-! ### 2. Fubini Identities and Holomorphicity of Upper-Shell and Truncated Integrals -/

theorem idelicZetaIntegral_def (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (c : HeckeCharacter K) :
    idelicZetaIntegral K τ μ₁ f c =
      ∫ x : IdeleClassGroup (𝓞 K) K,
        adelicThetaClass K f x * ((c x : ℂˣ) : ℂ) ∂ideleClassHaar τ μ₁ := by rfl

theorem isotypicMellinIntegral_def (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) :
    isotypicMellinIntegral K τ μ₁ f ω s =
      ∫ t : ℝ,
        isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s
        ∂TauCeti.multHaar := by rfl

theorem isotypicMellinTruncated_def (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    (a b : ℝ) (s : ℂ) :
    isotypicMellinTruncated K τ μ₁ f ω a b s =
      ∫ t in Set.Icc a b,
        isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s
        ∂TauCeti.multHaar := by rfl

theorem globalIdelicZeta_of_vanish (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) {f : AdelicSchwartz K}
    (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0) (c : HeckeCharacter K) :
    globalIdelicZeta K τ μ₁ f c =
      idelicZetaUpper K τ μ₁ f c + idelicZetaUpper K τ μ₁ f.fourier (dualQuasiChar c) := by
  simp [globalIdelicZeta, hf0, hfhat0]

theorem continuousOn_realToNNRealUnits :
    ContinuousOn realToNNRealUnits (Set.Ioi (0 : ℝ)) := by
  rw [Units.isEmbedding_embedProduct.continuousOn_iff]
  refine ContinuousOn.prodMk ?_ ?_
  · refine continuous_real_toNNReal.continuousOn.congr fun t ht ↦ ?_
    apply NNReal.eq
    simpa [Real.coe_toNNReal t (le_of_lt ht)] using coe_realToNNRealUnits ht
  · have hinv_cont : ContinuousOn (fun t : ℝ ↦ MulOpposite.op (Real.toNNReal t⁻¹))
        (Set.Ioi (0 : ℝ)) :=
      MulOpposite.continuous_op.comp_continuousOn <|
        continuous_real_toNNReal.comp_continuousOn
          (continuousOn_id.inv₀ fun t ht ↦ ne_of_gt ht)
    refine hinv_cont.congr fun t ht ↦ ?_
    congr 1; apply NNReal.eq
    rw [Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_realToNNRealUnits ht,
      Real.coe_toNNReal _ (inv_pos.mpr ht).le]

theorem continuousOn_isotypic_along_section (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) :
    ContinuousOn (fun t : ℝ ↦
      isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t))) (Set.Ioi (0 : ℝ)) :=
  (continuous_isotypicAdelicTheta μ₁ f ω).comp_continuousOn
    (τ.toClassHom.continuous.comp_continuousOn continuousOn_realToNNRealUnits)

/-- General parametric holomorphicity lemma for a measurable kernel `g : ℝ → ℂ` against `t^s dt/t`
on a measurable set `E ⊆ (0, ∞)` where `t ↦ ‖g t‖ * (1 + |log t|) * t^σ` is uniformly dominated. -/
private theorem differentiableOn_mellin_integral_of_bound {U : Set ℂ}
    {E : Set ℝ} (hE : MeasurableSet E) (hE_pos : ∀ t ∈ E, 0 < t)
    {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g (TauCeti.multHaar.restrict E))
    (hdom : ∀ s₀ ∈ U, ∃ r > 0, ∃ B : ℝ → ℝ, IntegrableOn B E TauCeti.multHaar ∧
      ∀ s ∈ Metric.ball s₀ r, ∀ t ∈ E,
        ‖g t‖ * (1 + |Real.log t|) * t ^ s.re ≤ B t) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ t in E, g t * (t : ℂ) ^ s ∂TauCeti.multHaar) U := by
  intro s₀ hs₀
  obtain ⟨r, hr, B, hB_int, hB⟩ := hdom s₀ hs₀
  let F : ℂ → ℝ → ℂ := fun s t ↦ g t * (t : ℂ) ^ s
  let F' : ℂ → ℝ → ℂ := fun s t ↦ g t * ((t : ℂ) ^ s * (Real.log t : ℂ))
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (TauCeti.multHaar.restrict E) := fun s ↦ by
    refine hg_meas.mul ?_
    have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ s) E := fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t s
        (Or.inr (ne_of_gt (hE_pos t ht)))).continuousWithinAt
    exact hcont.aestronglyMeasurable hE
  have hF'_meas : AEStronglyMeasurable (F' s₀) (TauCeti.multHaar.restrict E) := by
    refine hg_meas.mul ?_
    have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ s₀ * (Real.log t : ℂ)) E := fun t ht ↦ by
      have h1 : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ s₀) t :=
        Complex.continuousAt_ofReal_cpow_const t s₀ (Or.inr (ne_of_gt (hE_pos t ht)))
      have h2 : ContinuousAt (fun x : ℝ ↦ (Real.log x : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log (ne_of_gt (hE_pos t ht)))
      exact (h1.mul h2).continuousWithinAt
    exact hcont.aestronglyMeasurable hE
  have hF_int : Integrable (F s₀) (TauCeti.multHaar.restrict E) := by
    refine hB_int.mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem hE] with t ht
    have hpos := hE_pos t ht
    have h1 := hB s₀ (Metric.mem_ball_self hr) t ht
    have hle : ‖F s₀ t‖ ≤ ‖g t‖ * (1 + |Real.log t|) * t ^ s₀.re := by
      simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      have h1log : ‖g t‖ ≤ ‖g t‖ * (1 + |Real.log t|) :=
        le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))
      exact mul_le_mul_of_nonneg_right h1log (Real.rpow_nonneg hpos.le _)
    exact hle.trans h1
  have hderiv : ∀ᵐ t ∂(TauCeti.multHaar.restrict E), ∀ s ∈ Metric.ball s₀ r,
      HasDerivAt (fun z ↦ F z t) (F' s t) s := by
    filter_upwards [ae_restrict_mem hE] with t ht s _
    have hpos := hE_pos t ht
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hcp : HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ z) ((t : ℂ) ^ s * Complex.log (t : ℂ)) s := by
      simpa using HasDerivAt.const_cpow (hasDerivAt_id s) (Or.inl hne)
    rw [← Complex.ofReal_log hpos.le] at hcp
    exact hcp.const_mul (g t)
  have hbound : ∀ᵐ t ∂(TauCeti.multHaar.restrict E), ∀ s ∈ Metric.ball s₀ r,
      ‖F' s t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem hE] with t ht s hs
    have hpos := hE_pos t ht
    have h1 := hB s hs t ht
    have hle : ‖F' s t‖ ≤ ‖g t‖ * (1 + |Real.log t|) * t ^ s.re := by
      simp only [F', norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.norm_real,
        Real.norm_eq_abs]
      have h1log : ‖g t‖ * |Real.log t| ≤ ‖g t‖ * (1 + |Real.log t|) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
      have hprod : ‖g t‖ * (t ^ s.re * |Real.log t|) = (‖g t‖ * |Real.log t|) * t ^ s.re := by ring
      rw [hprod]
      exact mul_le_mul_of_nonneg_right h1log (Real.rpow_nonneg hpos.le _)
    exact hle.trans h1
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hr)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound hB_int hderiv
  exact hd.2.differentiableAt.differentiableWithinAt

/-- Helper: `1 + |log t| ≤ 2 * t` for `t ≥ 1`. -/
private theorem one_add_abs_log_le_two_mul {t : ℝ} (ht : 1 ≤ t) :
    1 + |Real.log t| ≤ 2 * t := by
  have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlog_le : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht)
  rw [abs_of_nonneg hlog_nonneg]
  linarith

/-- Helper: `1 + |log t| ≤ 2 * t⁻¹` for `0 < t ≤ 1`. -/
private theorem one_add_abs_log_le_two_mul_inv {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 + |Real.log t| ≤ 2 * t⁻¹ := by
  have h := one_add_abs_log_le_two_mul ((one_le_inv₀ ht0).mpr ht1)
  rwa [Real.log_inv, abs_neg] at h

/-- **Upper-shell Fubini identity**: for any `f`, `ω`, and `s : ℂ`,
$$\int_{|x|_K \ge 1} \Phi_K(f)(x)\,(\omega \otimes |\cdot|^s)(x)\,\mathrm{d}\mu(x) =
  \int_1^\infty \Phi_{K,\omega}(f)(\tau(t))\,t^s\,\frac{\mathrm{d}t}{t}.$$ -/
theorem idelicZetaUpper_eq_mellin (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) :
    idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ ω s) =
      ∫ t in Set.Ici (1 : ℝ),
        isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s
        ∂TauCeti.multHaar := by
  set S : Set (IdeleClassGroup (𝓞 K) K) := {x | 1 ≤ ideleClassNormReal K x}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_ideleClassNormReal).measurableSet
  set N : ℕ := Nat.floor (max 0 s.re) + 2
  obtain ⟨C, hC, hbound⟩ := exists_norm_adelicThetaClass_le_rpow_neg f N
  have hN_gt : s.re - (N : ℝ) < 0 := by
    have h1 : max 0 s.re < (Nat.floor (max 0 s.re) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : s.re ≤ max 0 s.re := le_max_right _ _
    have hN : (N : ℝ) = (Nat.floor (max 0 s.re) : ℝ) + 2 := by push_cast [N]; ring
    linarith
  have hg_int : Integrable (Set.indicator (Set.Ici (1 : ℝ)) fun t : ℝ ↦ C * t ^ (s.re - (N : ℝ)))
      TauCeti.multHaar :=
    (integrable_indicator_iff measurableSet_Ici).mpr
      ((integrableOn_multHaar_Ici_one_rpow hN_gt).const_mul C)
  have hF_meas : AEStronglyMeasurable (S.indicator fun x : IdeleClassGroup (𝓞 K) K ↦
      adelicThetaClass K f x * ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ)) (ideleClassHaar τ μ₁) := by
    have hcont : Continuous fun x : IdeleClassGroup (𝓞 K) K ↦
        adelicThetaClass K f x * ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ) :=
      (continuous_adelicThetaClass f).mul
        (Units.continuous_val.comp (quasiCharOfSection τ ω s).continuous)
    exact hcont.aestronglyMeasurable.indicator hS_meas
  have hint_S : Integrable (S.indicator fun x : IdeleClassGroup (𝓞 K) K ↦
      adelicThetaClass K f x * ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ)) (ideleClassHaar τ μ₁) := by
    refine integrable_ideleClassHaar_of_bound τ μ₁ hF_meas hg_int fun x ↦ ?_
    by_cases hx : 1 ≤ ideleClassNormReal K x
    · have hxS : x ∈ S := hx
      have hxIci : ideleClassNormReal K x ∈ Set.Ici (1 : ℝ) := hx
      rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxIci, norm_mul,
        HeckeCharacter.norm_apply_eq_rpow_shift, shift_quasiCharOfSection]
      have hb := hbound x hx
      have hpos : 0 < ideleClassNormReal K x := ideleClassNormReal_pos x
      calc ‖adelicThetaClass K f x‖ * (ideleClassNormReal K x) ^ s.re
          ≤ (C * (ideleClassNormReal K x) ^ (-(N : ℤ))) * (ideleClassNormReal K x) ^ s.re :=
            mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hpos.le _)
        _ = C * (ideleClassNormReal K x) ^ (s.re - (N : ℝ)) := by
            rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add hpos]
            congr 2; push_cast; ring
    · have hxS : x ∉ S := hx
      have hxIci : ideleClassNormReal K x ∉ Set.Ici (1 : ℝ) := hx
      rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxIci, norm_zero]
  rw [idelicZetaUpper, ← integral_indicator hS_meas, integral_ideleClassHaar τ μ₁ hint_S,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht
  by_cases h1t : (1 : ℝ) ≤ t
  · have hmemIci : t ∈ Set.Ici (1 : ℝ) := h1t
    rw [Set.indicator_of_mem hmemIci]
    have hinner : (fun u : IdeleClassGroup.normOne K ↦
        S.indicator (fun x ↦ adelicThetaClass K f x * ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ))
          ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t))) =
        fun u : IdeleClassGroup.normOne K ↦ (adelicThetaClass K f
            ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) *
          ((ω u : Circle) : ℂ)) * (t : ℂ) ^ s := by
      funext u
      have hnorm : ideleClassNormReal K
          ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) = t := by
        rw [ideleClassNormReal_mul, ideleClassNormReal_def, IdeleClassGroup.mem_normOne_iff.mp u.2,
          Units.val_one, NNReal.coe_one, one_mul, ideleClassNormReal_def,
          IdeleNormSection.ideleClassNorm_toClassHom, coe_realToNNRealUnits ht]
      have hmemS : ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) ∈ S := by
        change 1 ≤ ideleClassNormReal K _; rwa [hnorm]
      rw [Set.indicator_of_mem hmemS, map_mul, Units.val_mul,
        quasiCharOfSection_apply_normOne, quasiCharOfSection_apply_section,
        coe_realToNNRealUnits ht]
      ring
    rw [hinner, integral_mul_const, isotypicAdelicTheta_def]
  · have hnotIci : t ∉ Set.Ici (1 : ℝ) := h1t
    rw [Set.indicator_of_notMem hnotIci]
    have hinner : (fun u : IdeleClassGroup.normOne K ↦
        S.indicator (fun x ↦ adelicThetaClass K f x * ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ))
          ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t))) =
        fun _ ↦ 0 := by
      funext u
      have hnorm : ideleClassNormReal K
          ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) = t := by
        rw [ideleClassNormReal_mul, ideleClassNormReal_def, IdeleClassGroup.mem_normOne_iff.mp u.2,
          Units.val_one, NNReal.coe_one, one_mul, ideleClassNormReal_def,
          IdeleNormSection.ideleClassNorm_toClassHom, coe_realToNNRealUnits ht]
      have hnotS : ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) ∉ S := by
        change ¬ 1 ≤ ideleClassNormReal K _; rwa [hnorm]
      rw [Set.indicator_of_notMem hnotS]
    rw [hinner, integral_zero]

/-- **Entirety of the upper-shell integral**: for every `f` and `ω`,
`s ↦ idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ ω s)` is an entire function on `ℂ`. -/
theorem differentiable_idelicZetaUpper (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) :
    Differentiable ℂ (fun s : ℂ ↦ idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ ω s)) := by
  have heq : (fun s : ℂ ↦ idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ ω s)) =
      fun s ↦ ∫ t in Set.Ici (1 : ℝ),
        isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s
        ∂TauCeti.multHaar := funext (idelicZetaUpper_eq_mellin τ μ₁ f ω)
  rw [heq, ← differentiableOn_univ]
  refine differentiableOn_mellin_integral_of_bound measurableSet_Ici
    (fun t ht ↦ zero_lt_one.trans_le ht)
    (((continuousOn_isotypic_along_section τ μ₁ f ω).mono
      fun t ht ↦ zero_lt_one.trans_le ht).aestronglyMeasurable measurableSet_Ici) ?_
  intro s₀ _
  set M : ℝ := max 0 s₀.re + 1
  set N : ℕ := Nat.floor M + 3
  obtain ⟨C, hC, hbound⟩ := exists_norm_isotypicAdelicTheta_le_rpow_neg μ₁ f ω N
  have hexp : M + 1 - (N : ℝ) < 0 := by
    have h1 : M < (Nat.floor M : ℝ) + 1 := Nat.lt_floor_add_one M
    have hN : (N : ℝ) = (Nat.floor M : ℝ) + 3 := by push_cast [N]; ring
    linarith
  refine ⟨1, zero_lt_one, fun t ↦ (2 * C) * t ^ (M + 1 - (N : ℝ)),
    (integrableOn_multHaar_Ici_one_rpow hexp).const_mul (2 * C), fun s hs t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hs_re : s.re ≤ M := by
    have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
    linarith [(abs_lt.mp (hre.trans_lt hdist)).2, le_max_right 0 s₀.re]
  have hnorm_t : ideleClassNormReal K (τ.toClassHom (realToNNRealUnits t)) = t := by
    rw [ideleClassNormReal_def, IdeleNormSection.ideleClassNorm_toClassHom,
      coe_realToNNRealUnits ht_pos]
  have hPhi := hbound (τ.toClassHom (realToNNRealUnits t)) (by rwa [hnorm_t])
  rw [hnorm_t] at hPhi
  have hlog := one_add_abs_log_le_two_mul ht
  have hts : t ^ s.re ≤ t ^ M := Real.rpow_le_rpow_of_exponent_le ht hs_re
  have hpow_comb : t ^ (-(N : ℤ)) * t * t ^ M = t ^ (M + 1 - (N : ℝ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add_one ht_pos.ne', ← Real.rpow_add ht_pos]
    congr 1; push_cast; ring
  calc ‖isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t))‖ *
          (1 + |Real.log t|) * t ^ s.re
      ≤ (C * t ^ (-(N : ℤ))) * (2 * t) * t ^ M := by
        have h1 : 0 ≤ C * t ^ (-(N : ℤ)) := by positivity
        have h2 : 0 ≤ 1 + |Real.log t| := by positivity
        have h3 : 0 ≤ 2 * t := by positivity
        have h4 : 0 ≤ t ^ s.re := Real.rpow_nonneg ht_pos.le _
        exact mul_le_mul (mul_le_mul hPhi hlog h2 h1) hts h4 (mul_nonneg h1 h3)
    _ = (2 * C) * (t ^ (-(N : ℤ)) * t * t ^ M) := by ring
    _ = (2 * C) * t ^ (M + 1 - (N : ℝ)) := by rw [hpow_comb]

/-- **Truncated shell Fubini identity**: for any `0 < a ≤ b`, `f`, `ω`, and `s : ℂ`,
$$\int_{C_K[a, b]} \Phi_K(f)(x)\,(\omega \otimes |\cdot|^s)(x)\,\mathrm{d}\mu(x) =
  \int_a^b \Phi_{K,\omega}(f)(\tau(t))\,t^s\,\frac{\mathrm{d}t}{t}.$$ -/
theorem idelicZetaTruncated_eq_isotypicMellinTruncated (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    {a b : ℝ} (ha : 0 < a) (s : ℂ) :
    idelicZetaTruncated K τ μ₁ f a b (quasiCharOfSection τ ω s) =
      isotypicMellinTruncated K τ μ₁ f ω a b s := by
  have hK_meas : MeasurableSet (ideleClassInterval K a b) :=
    (isClosed_ideleClassInterval a b).measurableSet
  have hcont : Continuous fun x : IdeleClassGroup (𝓞 K) K ↦
      adelicThetaClass K f x * ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ) :=
    (continuous_adelicThetaClass f).mul
      (Units.continuous_val.comp (quasiCharOfSection τ ω s).continuous)
  obtain ⟨M, hM⟩ := ((isCompact_ideleClassInterval (K := K) ha (b := b)).image
    (continuous_norm.comp hcont)).isBounded.subset_closedBall 0
  set M₀ : ℝ := max 0 M
  have hg_int : Integrable (Set.indicator (Set.Icc a b) fun _ : ℝ ↦ M₀) TauCeti.multHaar := by
    rw [integrable_indicator_iff measurableSet_Icc]
    by_cases hab : a ≤ b
    · exact integrableOn_const (by rw [TauCeti.multHaar_Icc ha hab]; exact ENNReal.ofReal_ne_top)
    · rw [Set.Icc_eq_empty hab]; exact integrableOn_empty
  have hint_shell : Integrable ((ideleClassInterval K a b).indicator fun x ↦
      adelicThetaClass K f x * ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ)) (ideleClassHaar τ μ₁) := by
    refine integrable_ideleClassHaar_of_bound τ μ₁
      (hcont.aestronglyMeasurable.indicator hK_meas) hg_int fun x ↦ ?_
    by_cases hx : x ∈ ideleClassInterval K a b
    · have hxIcc : ideleClassNormReal K x ∈ Set.Icc a b := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxIcc]
      have hmem : ‖adelicThetaClass K f x * ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ)‖ ∈
          Metric.closedBall (0 : ℝ) M := hM ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        at hmem
      exact hmem.trans (le_max_right 0 M)
    · have hxIcc : ideleClassNormReal K x ∉ Set.Icc a b := hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxIcc, norm_zero]
  rw [idelicZetaTruncated, ← integral_indicator hK_meas, integral_ideleClassHaar τ μ₁ hint_shell,
    isotypicMellinTruncated, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht
  by_cases hIcc : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hIcc]
    have hinner : (fun u : IdeleClassGroup.normOne K ↦
        (ideleClassInterval K a b).indicator
          (fun x ↦ adelicThetaClass K f x * ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ))
          ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t))) =
        fun u : IdeleClassGroup.normOne K ↦ (adelicThetaClass K f
            ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) *
          ((ω u : Circle) : ℂ)) * (t : ℂ) ^ s := by
      funext u
      have hnorm : ideleClassNormReal K
          ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) = t := by
        rw [ideleClassNormReal_mul, ideleClassNormReal_def, IdeleClassGroup.mem_normOne_iff.mp u.2,
          Units.val_one, NNReal.coe_one, one_mul, ideleClassNormReal_def,
          IdeleNormSection.ideleClassNorm_toClassHom, coe_realToNNRealUnits ht]
      have hmem : ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) ∈
          ideleClassInterval K a b := by
        rw [mem_ideleClassInterval_iff, hnorm]; exact hIcc
      rw [Set.indicator_of_mem hmem, map_mul, Units.val_mul,
        quasiCharOfSection_apply_normOne, quasiCharOfSection_apply_section,
        coe_realToNNRealUnits ht]
      ring
    rw [hinner, integral_mul_const, isotypicAdelicTheta_def]
  · rw [Set.indicator_of_notMem hIcc]
    have hinner : (fun u : IdeleClassGroup.normOne K ↦
        (ideleClassInterval K a b).indicator
          (fun x ↦ adelicThetaClass K f x * ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ))
          ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t))) =
        fun _ ↦ 0 := by
      funext u
      have hnorm : ideleClassNormReal K
          ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) = t := by
        rw [ideleClassNormReal_mul, ideleClassNormReal_def, IdeleClassGroup.mem_normOne_iff.mp u.2,
          Units.val_one, NNReal.coe_one, one_mul, ideleClassNormReal_def,
          IdeleNormSection.ideleClassNorm_toClassHom, coe_realToNNRealUnits ht]
      have hnot : ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) ∉
          ideleClassInterval K a b := by
        rw [mem_ideleClassInterval_iff, hnorm]; exact hIcc
      rw [Set.indicator_of_notMem hnot]
    rw [hinner, integral_zero]

/-- **Remark 3.2.2.2 — Every truncated integral over $C_K[a, b]$ ($0 < a$) is entire in $s$**. -/
theorem differentiable_isotypicMellinTruncated (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    {a b : ℝ} (ha : 0 < a) :
    Differentiable ℂ (isotypicMellinTruncated K τ μ₁ f ω a b) := by
  rw [← differentiableOn_univ]
  have hcont := continuousOn_isotypic_along_section τ μ₁ f ω
  have hsubIoi : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
  refine differentiableOn_mellin_integral_of_bound measurableSet_Icc hsubIoi
    ((hcont.mono hsubIoi).aestronglyMeasurable measurableSet_Icc) ?_
  intro s₀ _
  by_cases hab : a ≤ b
  · let Φlog : ℝ → ℝ := fun t ↦
      ‖isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t))‖ * (1 + |Real.log t|)
    have hΦlog_cont : ContinuousOn Φlog (Set.Icc a b) :=
      (continuous_norm.comp_continuousOn (hcont.mono hsubIoi)).mul
        (continuousOn_const.add (continuous_abs.comp_continuousOn
          (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (hsubIoi ht))))
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a) (b := b)).image_of_continuousOn
      hΦlog_cont).isBounded.subset_closedBall 0
    set σ_lo : ℝ := s₀.re - 1
    set σ_hi : ℝ := s₀.re + 1
    set P : ℝ := max (max (a ^ σ_lo) (a ^ σ_hi)) (max (b ^ σ_lo) (b ^ σ_hi))
    have hP_bound : ∀ t ∈ Set.Icc a b, ∀ σ ∈ Set.Icc σ_lo σ_hi, t ^ σ ≤ P := fun t ht σ hσ ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
      have h1 : t ^ σ ≤ max (a ^ σ) (b ^ σ) := by
        rcases le_or_gt (0 : ℝ) σ with hpos | hneg
        · exact (Real.rpow_le_rpow ht_pos.le ht.2 hpos).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos ha ht.1 hneg.le).trans (le_max_left _ _)
      have ha_le : a ^ σ ≤ max (a ^ σ_lo) (a ^ σ_hi) := by
        rcases le_or_gt (1 : ℝ) a with h1a | ha1
        · exact (Real.rpow_le_rpow_of_exponent_le h1a hσ.2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1.le hσ.1).trans (le_max_left _ _)
      have hb_le : b ^ σ ≤ max (b ^ σ_lo) (b ^ σ_hi) := by
        have hb_pos : 0 < b := lt_of_lt_of_le ha hab
        rcases le_or_gt (1 : ℝ) b with h1b | hb1
        · exact (Real.rpow_le_rpow_of_exponent_le h1b hσ.2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hb_pos hb1.le hσ.1).trans (le_max_left _ _)
      exact h1.trans (max_le (ha_le.trans (le_max_left _ _)) (hb_le.trans (le_max_right _ _)))
    refine ⟨1, zero_lt_one, fun _ ↦ max 0 M * max 0 P,
      integrableOn_const (by rw [TauCeti.multHaar_Icc ha hab]; exact ENNReal.ofReal_ne_top),
      fun s hs t ht ↦ ?_⟩
    have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
    have hσ : s.re ∈ Set.Icc σ_lo σ_hi := by
      have habs := abs_lt.mp (hre.trans_lt hdist)
      exact ⟨by linarith, by linarith⟩
    have hM_le : Φlog t ≤ max 0 M := by
      have hmem : Φlog t ∈ Metric.closedBall (0 : ℝ) M := hM ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (by dsimp only [Φlog]; positivity)] at hmem
      exact hmem.trans (le_max_right 0 M)
    exact mul_le_mul hM_le ((hP_bound t ht s.re hσ).trans (le_max_right 0 P))
      (Real.rpow_nonneg (hsubIoi ht).le _) (le_max_left 0 M)
  · refine ⟨1, zero_lt_one, fun _ ↦ 0, by rw [Set.Icc_eq_empty hab]; exact integrableOn_empty,
      fun _ _ t ht ↦ (Set.Icc_eq_empty hab ▸ ht).elim⟩

end NumberField.IdelicZeta
