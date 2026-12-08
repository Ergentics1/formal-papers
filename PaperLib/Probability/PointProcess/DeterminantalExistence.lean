module

public import PaperLib.Analysis.FredholmDeterminant.Perturbation
public import PaperLib.Probability.PointProcess.MercerKernel
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import PaperLib.Probability.RandomMatrixUniversality.FredholmDet
public import PaperLib.Probability.RandomMeasure.VagueConvergence

import PaperLib.Probability.PointProcess.SoshnikovConstruction
import PaperLib.Probability.RandomMatrixUniversality.FredholmDyadic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-!
# Determinantal Point Processes for Mercer Hermitian Contraction Kernels

This module proves Soshnikov's determinantal point process existence and uniqueness theorem
together with Mercer's local trace-class and Plemelj–Fredholm determinant identity on proper
metric Borel spaces unconditionally under standard Lean axioms, and establishes extended
probability-generating-functional (PGF) identities, strict positivity criteria, base cases, and a
contraction-sharpness counterexample.

## Main declarations

* `ProbabilityTheory.measureFredholmDetC_mul_eq_sqrt_conj`,
  `ProbabilityTheory.isUnit_one_sub_iff_forall_eq_zero_of_nuclearENorm_lt_top`.
* `ProbabilityTheory.mercer_nuclearENorm_lt_top`,
  `ProbabilityTheory.mercer_fredholmDet_eq_measureFredholmDetC`,
  `ProbabilityTheory.soshnikov_determinantal_point_process_existence`,
  `ProbabilityTheory.soshnikovDeterminantalLaw`,
  `ProbabilityTheory.soshnikovDeterminantalLaw_spec`,
  `ProbabilityTheory.soshnikovDeterminantalLaw_eq`,
  `ProbabilityTheory.nuclearENorm_l2BoundedRealMul_mercerKernelOp_lt_top`,
  `ProbabilityTheory.fredholmDet_neg_l2BoundedRealMul_mercerKernelOp_eq`,
  `ProbabilityTheory.integral_limUnder_prod_one_sub_soshnikovDeterminantalLaw`,
  `ProbabilityTheory.re_measureFredholmDetC_pos_iff_isUnit_one_sub`,
  `ProbabilityTheory.re_measureFredholmDetC_pos_iff_forall_eq_zero`,
  `ProbabilityTheory.isUnit_one_sub_mercerKernelOp_conj_of_ae_lt_one`,
  `ProbabilityTheory.re_measureFredholmDetC_pos_of_ae_lt_one`.
* `ProbabilityTheory.dirac_zero_determinantal_spec`,
  `ProbabilityTheory.hermiteOneParticleLaw`,
  `ProbabilityTheory.hermiteOneParticleLaw_determinantal_spec`,
  `ProbabilityTheory.exists_not_determinantal_of_norm_gt_one`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexInnerProductSpace ENNReal NNReal Topology

universe u

namespace ProbabilityTheory

/-! ### 1. Fredholm determinant conjugation and trace-class Fredholm alternative -/

section FredholmAux

/-- Diagonal-conjugation identity for the measure-theoretic Fredholm determinant: for any
nonnegative weight `g : X → ℝ`, `det(I - g K) = det(I - √g K √g)`. -/
theorem measureFredholmDetC_mul_eq_sqrt_conj {X : Type u} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℂ) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v) =
      measureFredholmDetC μ
        (fun u v ↦ (Real.sqrt (g u) : ℂ) * K u v * (Real.sqrt (g v) : ℂ)) := by
  rw [measureFredholmDetC_def, measureFredholmDetC_def]; congr 1; funext k; congr 1
  rw [measureFredholmTermC_def, measureFredholmTermC_def]; congr 1; funext x
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (g (x i)) : ℂ)
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦ K (x i) (x j)
  have hL : (Matrix.of fun i j : Fin k ↦ (g (x i) : ℂ) * K (x i) (x j)) = (D * D) * M := by
    ext i j; simp only [D, M, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.of_apply]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hg (x i))]
  have hR : (Matrix.of fun i j : Fin k ↦
      (Real.sqrt (g (x i)) : ℂ) * K (x i) (x j) * (Real.sqrt (g (x j)) : ℂ)) = D * M * D := by
    ext i j; simp [D, M, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hL, hR, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm]

/-- Fredholm alternative for trace-class operators: if `A : H →L[ℂ] H` has `A.nuclearENorm < ∞`,
then `1 - A` is invertible if and only if `1` is not an eigenvalue of `A`. -/
theorem isUnit_one_sub_iff_forall_eq_zero_of_nuclearENorm_lt_top
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    IsUnit (1 - A) ↔ ∀ f : H, A f = f → f = 0 := by
  refine ⟨fun ⟨u, hu⟩ f hf ↦ ?_, fun hker ↦ ?_⟩
  · have hinv : u.inv ((u : H →L[ℂ] H) f) = f := congrArg (fun T : H →L[ℂ] H ↦ T f) u.inv_val
    rwa [show (u : H →L[ℂ] H) f = 0 by rw [hu, sub_apply, one_apply_eq_self, hf, sub_self],
      map_zero, eq_comm] at hinv
  · by_contra hnot
    obtain ⟨w, hw_mem, hw_ne⟩ := (((A.isCompactOperator_of_nuclearENorm_ne_top
      hA.ne).hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_right fun hu ↦
        hnot (by simpa using spectrum.mem_resolventSet_iff.mp hu)).exists_hasEigenvector
    exact hw_ne (hker w (by simpa [Module.End.mem_eigenspace_iff] using hw_mem))

end FredholmAux

/-! ### 2. Mercer local trace-class identities and Soshnikov's DPP existence theorem -/

/-- **Mercer's local trace-class theorem** for locally continuous Hermitian positive-semidefinite
contraction kernels (B. Simon (2005), *Trace Ideals and Their Applications*, 2nd ed., Amer. Math.
Soc., Theorem 2.12; T. Shirai and Y. Takahashi (2003), *J. Funct. Anal.* **205**(2), 414–463,
Lemma 2.1). -/
theorem mercer_nuclearENorm_lt_top
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) :
    (l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
      l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))).nuclearENorm < ∞ :=
  PaperLib.ProbabilityTheory.mercer_nuclearENorm_lt_top_proof μ hK hφ_meas hφ_nn hφ_bdd hφ_int

/-- **Mercer's Plemelj–Fredholm determinant identity** equating the operator Fredholm determinant
with the measure-theoretic Plemelj–Fredholm series (B. Simon (2005), *Trace Ideals and Their
Applications*, 2nd ed., Amer. Math. Soc., Theorem 3.11; A. Soshnikov (2000), *Uspekhi Mat. Nauk*
**55**(5), 107–160, Lemma 2). -/
theorem mercer_fredholmDet_eq_measureFredholmDetC
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) :
    (-(l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
      l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)))).hilbertFredholmDet =
      measureFredholmDetC μ
        (fun u v ↦ (Real.sqrt (φ u) : ℂ) * K u v * (Real.sqrt (φ v) : ℂ)) :=
  PaperLib.ProbabilityTheory.mercer_fredholmDet_eq_measureFredholmDetC_proof
    μ hK hφ_meas hφ_nn hφ_bdd hφ_int

/-- **Soshnikov's determinantal point process existence and uniqueness theorem**
(A. Soshnikov (2000), *Uspekhi Mat. Nauk* **55**(5), 107–160 [*Russian Math. Surveys* **55**(5),
923–975], Theorem 3; T. Shirai and Y. Takahashi (2003), *J. Funct. Anal.* **205**(2), 414–463,
Theorem 3.2). -/
theorem soshnikov_determinantal_point_process_existence
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) :
    ∃! P : ProbabilityMeasure (LocallyFiniteMeasure X),
      (P : Measure (LocallyFiniteMeasure X))
        {η : LocallyFiniteMeasure X |
          (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0 ∧
      ∀ g : X → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
        ∀ hbdd : IsBounded (Function.support g),
        Integrable
          (fun η : LocallyFiniteMeasure X ↦
            ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x))
          (P : Measure (LocallyFiniteMeasure X)) ∧
        ((∫ η : LocallyFiniteMeasure X,
            ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
          ∂(P : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
          measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v) :=
  PaperLib.ProbabilityTheory.soshnikov_determinantal_point_process_existence_proof μ hK

/-! ### 3. Determinantal law interface, extended PGF, and strict positivity corollaries -/

section Corollaries

/-- The canonical Soshnikov determinantal point process probability law on
`LocallyFiniteMeasure X` associated with a Mercer Hermitian contraction kernel `K`. -/
def soshnikovDeterminantalLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) : ProbabilityMeasure (LocallyFiniteMeasure X) :=
  (soshnikov_determinantal_point_process_existence μ hK).choose

/-- Defining characterization of `soshnikovDeterminantalLaw hK`: concentration on simple
integer-valued locally finite measures and the bounded-support PGF Fredholm identity. -/
theorem soshnikovDeterminantalLaw_spec
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) :
    ((soshnikovDeterminantalLaw hK : ProbabilityMeasure (LocallyFiniteMeasure X)) :
        Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0 ∧
    ∀ g : X → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      ∀ hbdd : IsBounded (Function.support g),
      Integrable
        (fun η : LocallyFiniteMeasure X ↦
          ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x))
        ((soshnikovDeterminantalLaw hK : ProbabilityMeasure (LocallyFiniteMeasure X)) :
          Measure (LocallyFiniteMeasure X)) ∧
      ((∫ η : LocallyFiniteMeasure X,
          ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
        ∂((soshnikovDeterminantalLaw hK : ProbabilityMeasure (LocallyFiniteMeasure X)) :
          Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
        measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v) :=
  (soshnikov_determinantal_point_process_existence μ hK).choose_spec.1

/-- Uniqueness of `soshnikovDeterminantalLaw hK`. -/
theorem soshnikovDeterminantalLaw_eq
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {P : ProbabilityMeasure (LocallyFiniteMeasure X)}
    (hsimple : (P : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0)
    (hpgf : ∀ g : X → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      ∀ hbdd : IsBounded (Function.support g),
      Integrable
        (fun η : LocallyFiniteMeasure X ↦
          ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x))
        (P : Measure (LocallyFiniteMeasure X)) ∧
      ((∫ η : LocallyFiniteMeasure X,
          ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
        ∂(P : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
        measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v)) :
    P = soshnikovDeterminantalLaw hK :=
  (soshnikov_determinantal_point_process_existence μ hK).choose_spec.2 P ⟨hsimple, hpgf⟩

/-- Trace-class bound `(√φ K_op √φ).nuclearENorm < ∞` for nonnegative bounded Borel `φ` with
integrable diagonal `φ(x) Re K(x, x)`. -/
theorem nuclearENorm_l2BoundedRealMul_mercerKernelOp_lt_top
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {φ : X → ℝ}
    (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) :
    (l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
      l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))).nuclearENorm < ∞ :=
  mercer_nuclearENorm_lt_top μ hK hφ_meas hφ_nn hφ_bdd hφ_int

/-- Plemelj–Fredholm determinant identity `det(I - √φ K_op √φ) = measureFredholmDetC μ (√φ K √φ)`
for nonnegative bounded Borel `φ` with integrable diagonal `φ(x) Re K(x, x)`. -/
theorem fredholmDet_neg_l2BoundedRealMul_mercerKernelOp_eq
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {φ : X → ℝ}
    (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C)
    (hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ) :
    (-(l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
      l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)))).hilbertFredholmDet =
      measureFredholmDetC μ
        (fun u v ↦ (Real.sqrt (φ u) : ℂ) * K u v * (Real.sqrt (φ v) : ℂ)) :=
  mercer_fredholmDet_eq_measureFredholmDetC μ hK hφ_meas hφ_nn hφ_bdd hφ_int

private lemma prod_one_sub_eq_of_support_subset {X : Type u} [Bornology X]
    (ω : PointConfig X) {g : X → ℝ} {B : Set X} (hbdd : IsBounded (Function.support g))
    (hB : IsBounded B) (hsub : Function.support g ⊆ B) :
    ∏ x ∈ (ω.finite_inter hB).toFinset, (1 - g x) =
      ∏ x ∈ (ω.finite_inter hbdd).toFinset, (1 - g x) := by
  refine (Finset.prod_subset (fun x hx ↦ ?_) (fun x hxB hnot ↦ ?_)).symm
  · rw [Set.Finite.mem_toFinset] at hx ⊢; exact ⟨hx.1, hsub hx.2⟩
  · rw [Set.Finite.mem_toFinset] at hxB hnot
    have hg0 : g x = 0 := by by_contra hgx; exact hnot ⟨hxB.1, hgx⟩
    simp [hg0]

private lemma ae_pi_pair_of_ae_prod {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {P : X → X → Prop} (hPm : MeasurableSet {p : X × X | P p.1 p.2})
    (hP_prod : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, P u v) (hP_diag : ∀ᵐ u ∂μ, P u u) (k : ℕ) :
    ∀ᵐ x : Fin k → X ∂(Measure.pi fun _ : Fin k ↦ μ), ∀ i j : Fin k, P (x i) (x j) := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · subst hij; exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin k ↦ μ) i).ae hP_diag
  · have hpair : ∀ᵐ p : X × X ∂(μ.prod μ), P p.1 p.2 :=
      (Measure.ae_prod_iff_ae_ae hPm).mpr hP_prod
    have hqmp : QuasiMeasurePreserving (fun x : Fin k → X ↦ (x i, x j))
        (Measure.pi fun _ : Fin k ↦ μ) (μ.prod μ) := by
      refine ⟨((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable,
        Measure.AbsolutelyContinuous.mk fun s hsm hs0 ↦ ?_⟩
      rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hsm]
      have hequiv := measurePreserving_piEquivPiSubtypeProd
        (α := fun _ : Fin k ↦ X) (fun _ ↦ μ) (fun r : Fin k ↦ r = i ∨ r = j)
      let e₁ : ({r : Fin k // r = i ∨ r = j} → X) ≃ᵐ X × X :=
        { toFun := fun f ↦ (f ⟨i, Or.inl rfl⟩, f ⟨j, Or.inr rfl⟩)
          invFun := fun p r ↦ if r.1 = i then p.1 else p.2
          left_inv := fun f ↦ by ext ⟨r, hr⟩; rcases hr with rfl | rfl <;> simp [Ne.symm hij]
          right_inv := fun ⟨a, b⟩ ↦ by simp [Ne.symm hij]
          measurable_toFun := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
          measurable_invFun := Measurable.of_eval fun ⟨r, _⟩ ↦ by
            by_cases hri : r = i <;> simp [hri, measurable_fst, measurable_snd] }
      have hmp₁ : MeasurePreserving e₁
          (Measure.pi fun _ : {r : Fin k // r = i ∨ r = j} ↦ μ) (μ.prod μ) := by
        refine ⟨e₁.measurable, (Measure.prod_eq fun A B hAm hBm ↦ ?_).symm⟩
        rw [Measure.map_apply e₁.measurable (hAm.prod hBm)]
        have hpre : e₁ ⁻¹' (A ×ˢ B) = Set.univ.pi fun r : {r : Fin k // r = i ∨ r = j} ↦
            if r.1 = i then A else B := by
          ext f; constructor
          · rintro ⟨hA, hB⟩ ⟨r, hr⟩ _; rcases hr with rfl | rfl <;> simpa [e₁, Ne.symm hij]
          · intro hf; exact ⟨by simpa [e₁] using hf ⟨i, Or.inl rfl⟩ (mem_univ _),
              by simpa [e₁, Ne.symm hij] using hf ⟨j, Or.inr rfl⟩ (mem_univ _)⟩
        rw [hpre, Measure.pi_pi]
        have hfin : (Finset.univ : Finset {r : Fin k // r = i ∨ r = j}) =
            {⟨i, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩} := by
          ext ⟨r, hr⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            Subtype.mk.injEq, true_iff]; exact hr
        rw [hfin, Finset.prod_pair (fun h ↦ hij (congrArg Subtype.val h))]; simp [Ne.symm hij]
      have hmp_prod := (hmp₁.prod (MeasurePreserving.id _)).comp hequiv
      have hcomp : (fun x : Fin k → X ↦ (x i, x j)) =
          Prod.fst ∘ (Prod.map e₁ id) ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ X)
            (fun r : Fin k ↦ r = i ∨ r = j) := by ext x <;> rfl
      rw [hcomp, Set.preimage_comp, hmp_prod.measure_preimage
        (measurable_fst hsm).nullMeasurableSet]
      have hpre_fst :
          (Prod.fst : (X × X) × ({r : Fin k // ¬(r = i ∨ r = j)} → X) → X × X) ⁻¹' s =
            s ×ˢ Set.univ := by ext p; simp
      rw [hpre_fst, Measure.prod_prod, hs0, zero_mul]
    exact hqmp.ae hpair

private lemma measurable_matrix_det_comp {X : Type u} [MeasurableSpace X] {m : ℕ}
    {M : X → X → ℂ} (hM : Measurable (Function.uncurry M)) :
    Measurable (fun x : Fin m → X ↦ (Matrix.of fun i j : Fin m ↦ M (x i) (x j)).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum _ fun σ _ ↦ (Finset.measurable_prod _ fun i _ ↦ ?_).const_smul _
  have hp : Measurable (fun x : Fin m → X ↦ (x (σ i), x i)) :=
    (measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i)
  simpa [Function.comp_def, Function.uncurry] using hM.comp hp

/-- **Extended PGF Fredholm identity**: for any nonnegative Borel `h : X → ℝ` bounded globally by
`C` and bounded by `1` outside a bounded set `B`, whose kernel `√h K √h` is a.e. dominated by
`w₁(u) w₂(v)` with `w₁, w₂ ∈ L^2(μ)`, the radial-exhaustion PGF under
`soshnikovDeterminantalLaw hK` equals both `measureFredholmDetC μ (√h K √h)` and
`det(I - √h K_op √h)`. -/
theorem integral_limUnder_prod_one_sub_soshnikovDeterminantalLaw
    {X : Type u} [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K)
    {h w₁ w₂ : X → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ u, 0 ≤ h u)
    (hB : ∃ B : Set X, IsBounded B ∧ ∃ C : ℝ, (∀ u, h u ≤ C) ∧ ∀ u ∉ B, h u ≤ 1)
    (hw₁_meas : Measurable w₁) (hw₂_meas : Measurable w₂)
    (hw₁_L2 : MemLp w₁ 2 μ) (hw₂_L2 : MemLp w₂ 2 μ)
    (hw₁_nn : ∀ u, 0 ≤ w₁ u) (hw₂_nn : ∀ v, 0 ≤ w₂ v)
    (hdom : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, Real.sqrt (h u) * ‖K u v‖ * Real.sqrt (h v) ≤ w₁ u * w₂ v) :
    ((∫ η : LocallyFiniteMeasure X,
        limUnder atTop (fun R : ℕ ↦
          ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter
            (isBounded_closedBall (x := (0 : X)) (r := (R : ℝ)))).toFinset, (1 - h x))
      ∂((soshnikovDeterminantalLaw hK : ProbabilityMeasure (LocallyFiniteMeasure X)) :
        Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
      measureFredholmDetC μ
        (fun u v ↦ (Real.sqrt (h u) : ℂ) * K u v * (Real.sqrt (h v) : ℂ)) ∧
    measureFredholmDetC μ
        (fun u v ↦ (Real.sqrt (h u) : ℂ) * K u v * (Real.sqrt (h v) : ℂ)) =
      (-(l2BoundedRealMul μ (fun x ↦ Real.sqrt (h x)) ∘L mercerKernelOp hK ∘L
        l2BoundedRealMul μ (fun x ↦ Real.sqrt (h x)))).hilbertFredholmDet := by
  classical
  have hK_meas : Measurable (Function.uncurry K) := (isMercerContractionKernel_iff.mp hK).1
  have hae_supp : ∀ᵐ u ∂μ, u ∈ μ.support := ae_iff.mpr μ.measure_compl_support
  obtain ⟨B, hB_bdd, C, hC, h_out⟩ := hB
  obtain ⟨R₀_real, hB_sub_real⟩ := hB_bdd.subset_closedBall (0 : X)
  let R₀ : ℕ := Nat.ceil (max R₀_real 0)
  have hB_sub : B ⊆ closedBall (0 : X) (R₀ : ℝ) :=
    hB_sub_real.trans (closedBall_subset_closedBall ((le_max_left _ _).trans (Nat.le_ceil _)))
  let P : Measure (LocallyFiniteMeasure X) :=
    (soshnikovDeterminantalLaw hK : ProbabilityMeasure (LocallyFiniteMeasure X))
  have hspec := (soshnikovDeterminantalLaw_spec hK).2
  have hw_int : Integrable (fun x ↦ w₁ x * w₂ x) μ := hw₁_L2.integrable_mul hw₂_L2
  have hdiag_ae : ∀ᵐ u ∂μ, h u * (K u u).re ≤ w₁ u * w₂ u :=
    hK.ae_diag_le_of_ae_prod_le hh_meas hh_nn hw₁_meas hw₂_meas hw₁_nn hw₂_nn hdom
  have hdiag_int : Integrable (fun u ↦ h u * (K u u).re) μ := by
    refine hw_int.mono' (hh_meas.mul (Complex.continuous_re.measurable.comp
      (hK_meas.comp (measurable_id.prodMk measurable_id)))).aestronglyMeasurable ?_
    filter_upwards [hae_supp, hdiag_ae] with u hu hle
    rw [Real.norm_of_nonneg (mul_nonneg (hh_nn u) (hK.re_diag_nonneg hu))]; exact hle
  refine ⟨?_, (fredholmDet_neg_l2BoundedRealMul_mercerKernelOp_eq hK hh_meas hh_nn ⟨C, hC⟩
    hdiag_int).symm⟩
  let F : ℕ → LocallyFiniteMeasure X → ℝ := fun R η ↦
    ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter
      (isBounded_closedBall (x := (0 : X)) (r := (R : ℝ)))).toFinset, (1 - h x)
  let hR : ℕ → X → ℝ := fun R ↦ (closedBall (0 : X) (R : ℝ)).indicator h
  have hhR_meas (R : ℕ) : Measurable (hR R) := hh_meas.indicator measurableSet_closedBall
  have hhR_sub (R : ℕ) : Function.support (hR R) ⊆ closedBall (0 : X) (R : ℝ) := by
    rw [Set.support_indicator]; exact inter_subset_left
  have hhR_supp (R : ℕ) : IsBounded (Function.support (hR R)) :=
    (isBounded_closedBall (x := (0 : X)) (r := (R : ℝ))).subset (hhR_sub R)
  have hF_spec (R : ℕ) : Integrable (F R) P ∧ ((∫ η, F R η ∂P : ℝ) : ℂ) =
      measureFredholmDetC μ
        (fun u v ↦ (Real.sqrt (hR R u) : ℂ) * K u v * (Real.sqrt (hR R v) : ℂ)) := by
    have hhR_bdd : ∃ M : ℝ, ∀ x, |hR R x| ≤ M := ⟨max C 0, fun x ↦ by
      dsimp [hR]; by_cases hx : x ∈ closedBall (0 : X) (R : ℝ)
      · rw [indicator_of_mem hx, abs_of_nonneg (hh_nn x)]; exact (hC x).trans (le_max_left _ _)
      · rw [indicator_of_notMem hx, abs_zero]; exact le_max_right _ _⟩
    obtain ⟨hi, heq⟩ := hspec (hR R) (hhR_meas R) hhR_bdd (hhR_supp R)
    rw [measureFredholmDetC_mul_eq_sqrt_conj μ K fun x ↦ by
      dsimp [hR]; by_cases hx : x ∈ closedBall (0 : X) (R : ℝ) <;> simp [hx, hh_nn x]] at heq
    have hfun : F R = fun η : LocallyFiniteMeasure X ↦
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter (hhR_supp R)).toFinset,
          (1 - hR R x) := by
      ext η
      rw [← prod_one_sub_eq_of_support_subset _ (hhR_supp R)
        (isBounded_closedBall (x := (0 : X)) (r := (R : ℝ))) (hhR_sub R)]
      exact Finset.prod_congr rfl fun x hx ↦ by simp [hR, ((Set.Finite.mem_toFinset _).mp hx).2]
    rw [← hfun] at hi heq; exact ⟨hi, heq⟩
  let C₁ : ℝ := max C 1
  have hC₁_nn : 0 ≤ C₁ := le_trans zero_le_one (le_max_right _ _)
  let g_dom : X → ℝ := (closedBall (0 : X) (R₀ : ℝ)).indicator fun _ ↦ -C₁
  have hg_dom_sub : Function.support g_dom ⊆ closedBall (0 : X) (R₀ : ℝ) := by
    rw [Set.support_indicator]; exact inter_subset_left
  have hg_dom_supp : IsBounded (Function.support g_dom) :=
    (isBounded_closedBall (x := (0 : X)) (r := (R₀ : ℝ))).subset hg_dom_sub
  let G_dom : LocallyFiniteMeasure X → ℝ := fun η ↦
    ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter
      (isBounded_closedBall (x := (0 : X)) (r := (R₀ : ℝ)))).toFinset, (1 + C₁)
  have hG_dom_int : Integrable G_dom P := by
    have hi := (hspec g_dom (measurable_const.indicator measurableSet_closedBall)
      ⟨C₁, fun x ↦ by dsimp [g_dom]; by_cases hx : x ∈ closedBall (0 : X) (R₀ : ℝ) <;>
        simp [hx, abs_of_nonneg hC₁_nn, hC₁_nn]⟩ hg_dom_supp).1
    have hG_eq : G_dom = fun η : LocallyFiniteMeasure X ↦
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hg_dom_supp).toFinset,
          (1 - g_dom x) := by
      ext η
      rw [← prod_one_sub_eq_of_support_subset _ hg_dom_supp
        (isBounded_closedBall (x := (0 : X)) (r := (R₀ : ℝ))) hg_dom_sub]
      exact Finset.prod_congr rfl fun x hx ↦ by
        simp [g_dom, ((Set.Finite.mem_toFinset _).mp hx).2, sub_neg_eq_add]
    exact hG_eq ▸ hi
  let finBall (η : LocallyFiniteMeasure X) (R : ℕ) :=
    ((PointConfig.ofMeasure (η : Measure X)).finite_inter
      (isBounded_closedBall (x := (0 : X)) (r := (R : ℝ)))).toFinset
  have hfinBall_mono (η : LocallyFiniteMeasure X) {m n : ℕ} (hmn : m ≤ n) :
      finBall η m ⊆ finBall η n := fun x hx ↦ by
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact ⟨hx.1, closedBall_subset_closedBall (Nat.cast_le.mpr hmn) hx.2⟩
  have hfac_out (η : LocallyFiniteMeasure X) (R : ℕ) {x : X}
      (hx : x ∈ finBall η R \ finBall η R₀) : 0 ≤ 1 - h x ∧ 1 - h x ≤ 1 := by
    have hxnot : x ∉ closedBall (0 : X) (R₀ : ℝ) := fun hm ↦ (Finset.mem_sdiff.mp hx).2
      ((Set.Finite.mem_toFinset _).mpr
        ⟨((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp hx).1).1, hm⟩)
    exact ⟨sub_nonneg.mpr (h_out x fun hxB ↦ hxnot (hB_sub hxB)), by linarith [hh_nn x]⟩
  have hF_bound (R : ℕ) (hR_ge : R₀ ≤ R) (η : LocallyFiniteMeasure X) : ‖F R η‖ ≤ G_dom η := by
    have hsplit : F R η = (∏ x ∈ finBall η R₀, (1 - h x)) *
        (∏ x ∈ finBall η R \ finBall η R₀, (1 - h x)) := by
      dsimp [F, finBall]; rw [← Finset.prod_sdiff (hfinBall_mono η hR_ge), mul_comm]
    rw [hsplit, Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod]
    have h1 : ∏ x ∈ finBall η R₀, |1 - h x| ≤ G_dom η :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun x _ ↦
        abs_le.mpr ⟨by linarith [hC x, le_max_left C 1], by linarith [hh_nn x, hC₁_nn]⟩
    have h2 : ∏ x ∈ finBall η R \ finBall η R₀, |1 - h x| ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun x hx ↦ by
        rw [abs_of_nonneg (hfac_out η R hx).1]; exact (hfac_out η R hx).2
    exact (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ by linarith)).trans (mul_one _).le
  have hF_tendsto_pt (η : LocallyFiniteMeasure X) :
      Tendsto (fun R : ℕ ↦ F R η) atTop (𝓝 (limUnder atTop (fun R : ℕ ↦ F R η))) := by
    let tail (k : ℕ) : ℝ := ∏ x ∈ finBall η (k + R₀) \ finBall η R₀, (1 - h x)
    have htail_anti : Antitone tail := fun m n hmn ↦ by
      have hsub : finBall η (m + R₀) \ finBall η R₀ ⊆ finBall η (n + R₀) \ finBall η R₀ :=
        Finset.sdiff_subset_sdiff (hfinBall_mono η (Nat.add_le_add_right hmn R₀))
          (Finset.Subset.refl _)
      dsimp [tail]; rw [← Finset.prod_sdiff hsub]
      exact (mul_le_mul_of_nonneg_right
        (Finset.prod_le_one₀ (fun x hx ↦ (hfac_out η (n + R₀) (Finset.sdiff_subset hx)).1)
          (fun x hx ↦ (hfac_out η (n + R₀) (Finset.sdiff_subset hx)).2))
        (Finset.prod_nonneg fun x hx ↦ (hfac_out η (n + R₀) (hsub hx)).1)).trans (one_mul _).le
    have htail_bdd : BddBelow (range tail) := ⟨0, by
      rintro _ ⟨k, rfl⟩; exact Finset.prod_nonneg fun x hx ↦ (hfac_out η (k + R₀) hx).1⟩
    have hshift : Tendsto (fun k ↦ F (k + R₀) η) atTop
        (𝓝 ((∏ x ∈ finBall η R₀, (1 - h x)) * ⨅ k, tail k)) :=
      ((tendsto_atTop_ciInf htail_anti htail_bdd).const_mul _).congr fun k ↦ by
        dsimp [F, tail, finBall]
        rw [← Finset.prod_sdiff (hfinBall_mono η (Nat.le_add_left R₀ k)), mul_comm]
    have hfull := (tendsto_add_atTop_iff_nat (f := fun R : ℕ ↦ F R η) R₀).mp hshift
    exact hfull.limUnder_eq.symm ▸ hfull
  have hLHS_lim : Tendsto (fun k : ℕ ↦ ((∫ η, F (k + R₀) η ∂P : ℝ) : ℂ)) atTop
      (𝓝 ((∫ η, limUnder atTop (fun R : ℕ ↦ F R η) ∂P : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence G_dom (fun k ↦ (hF_spec (k + R₀)).1.1) hG_dom_int
        (fun k ↦ Eventually.of_forall fun η ↦ hF_bound (k + R₀) (Nat.le_add_left R₀ k) η)
        (Eventually.of_forall fun η ↦ (hF_tendsto_pt η).comp (tendsto_add_atTop_nat R₀)))
  let Kh (u v : X) : ℂ := (Real.sqrt (h u) : ℂ) * K u v * (Real.sqrt (h v) : ℂ)
  let KhR (n : ℕ) (u v : X) : ℂ := (Real.sqrt (hR n u) : ℂ) * K u v * (Real.sqrt (hR n v) : ℂ)
  have hKhR_meas (n : ℕ) : Measurable (Function.uncurry (KhR n)) :=
    (((Complex.continuous_ofReal.measurable.comp (hhR_meas n).sqrt).comp measurable_fst).mul
      hK_meas).mul
      ((Complex.continuous_ofReal.measurable.comp (hhR_meas n).sqrt).comp measurable_snd)
  have hP_meas : MeasurableSet
      {p : X × X | Real.sqrt (h p.1) * ‖K p.1 p.2‖ * Real.sqrt (h p.2) ≤ w₁ p.1 * w₂ p.2} :=
    measurableSet_le (((hh_meas.sqrt.comp measurable_fst).mul hK_meas.norm).mul
      (hh_meas.sqrt.comp measurable_snd))
      ((hw₁_meas.comp measurable_fst).mul (hw₂_meas.comp measurable_snd))
  have hdiag_norm : ∀ᵐ u ∂μ, Real.sqrt (h u) * ‖K u u‖ * Real.sqrt (h u) ≤ w₁ u * w₂ u := by
    filter_upwards [hae_supp, hdiag_ae] with u hu hle
    have hK_eq : ‖K u u‖ = (K u u).re := by
      have hre_c : K u u = ((K u u).re : ℂ) := Complex.ext rfl (by simp [hK.im_diag_eq_zero hu])
      rw [hre_c, Complex.norm_real, Real.norm_of_nonneg (hK.re_diag_nonneg hu)]; rfl
    rw [hK_eq, mul_right_comm, Real.mul_self_sqrt (hh_nn u)]; exact hle
  have hpt_ae (m k : ℕ) : ∀ᵐ x : Fin m → X ∂(Measure.pi fun _ ↦ μ),
      ‖(Matrix.of fun i j : Fin m ↦ KhR (k + R₀) (x i) (x j)).det‖ ≤
        (m : ℝ) ^ ((m : ℝ) / 2) * ∏ i : Fin m, (w₁ (x i) * w₂ (x i)) := by
    filter_upwards [ae_pi_pair_of_ae_prod hP_meas hdom hdiag_norm m] with x hx
    have hb := norm_det_le_of_le_mul_complex
      (M := Matrix.of fun i j : Fin m ↦ KhR (k + R₀) (x i) (x j))
      (a := fun i ↦ w₁ (x i)) (b := fun j ↦ w₂ (x j))
      (fun i ↦ hw₁_nn (x i)) (fun j ↦ hw₂_nn (x j)) fun i j ↦ by
        simp only [Matrix.of_apply, KhR, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hle (z : X) : Real.sqrt (hR (k + R₀) z) ≤ Real.sqrt (h z) := Real.sqrt_le_sqrt (by
          dsimp only [hR]; by_cases hmem : z ∈ closedBall (0 : X) ((k + R₀ : ℕ) : ℝ)
          · rw [indicator_of_mem hmem]
          · rw [indicator_of_notMem hmem]; exact hh_nn z)
        exact (mul_le_mul (mul_le_mul_of_nonneg_right (hle (x i)) (norm_nonneg _)) (hle (x j))
          (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).trans (hx i j)
    rwa [mul_assoc, ← Finset.prod_mul_distrib] at hb
  have hmeas_det (m k : ℕ) : Measurable
      (fun x : Fin m → X ↦ (Matrix.of fun i j : Fin m ↦ KhR (k + R₀) (x i) (x j)).det) :=
    measurable_matrix_det_comp (hKhR_meas (k + R₀))
  have hdom_pi (m : ℕ) : Integrable
      (fun x : Fin m → X ↦ (m : ℝ) ^ ((m : ℝ) / 2) * ∏ i : Fin m, (w₁ (x i) * w₂ (x i)))
      (Measure.pi fun _ ↦ μ) :=
    (Integrable.fintype_prod (f := fun _ : Fin m ↦ fun y ↦ w₁ y * w₂ y)
      (fun _ ↦ hw_int)).const_mul _
  have hRHS_lim : Tendsto (fun k : ℕ ↦ measureFredholmDetC μ (KhR (k + R₀))) atTop
      (𝓝 (measureFredholmDetC μ Kh)) := by
    have hterm (m : ℕ) : Tendsto (fun k ↦ measureFredholmTermC μ (KhR (k + R₀)) m) atTop
        (𝓝 (measureFredholmTermC μ Kh m)) := by
      rw [measureFredholmTermC_def]; simp_rw [measureFredholmTermC_def]
      refine tendsto_integral_of_dominated_convergence _
        (fun k ↦ (hmeas_det m k).aestronglyMeasurable) (hdom_pi m) (hpt_ae m)
        (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop
            (Finset.univ.sup fun i : Fin m ↦ Nat.ceil (dist (x i) 0))] with k hk
          have hall (i : Fin m) : x i ∈ closedBall (0 : X) ((k + R₀ : ℕ) : ℝ) :=
            mem_closedBall.mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr
              ((Finset.le_sup (Finset.mem_univ i)).trans (hk.trans (Nat.le_add_right k R₀)))))
          congr 1; ext i j; dsimp only [Matrix.of_apply, Kh, KhR, hR]
          rw [indicator_of_mem (hall i), indicator_of_mem (hall j)]))
    simp_rw [measureFredholmDetC_def]
    refine tendsto_tsum_of_dominated_convergence
      (summable_pow_mul_rpow_div_factorial (∫ x, w₁ x * w₂ x ∂μ))
      (fun m ↦ (hterm m).const_mul _) (Eventually.of_forall fun k m ↦ ?_)
    have hI_nn : 0 ≤ ∫ x, w₁ x * w₂ x ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (hw₁_nn x) (hw₂_nn x)
    have hnorm_term : ‖measureFredholmTermC μ (KhR (k + R₀)) m‖ ≤
        (m : ℝ) ^ ((m : ℝ) / 2) * (∫ x, w₁ x * w₂ x ∂μ) ^ m := by
      rw [measureFredholmTermC_def]
      calc _ ≤ ∫ x : Fin m → X, ‖(Matrix.of fun i j ↦ KhR (k + R₀) (x i) (x j)).det‖
              ∂Measure.pi (fun _ ↦ μ) := norm_integral_le_integral_norm _
        _ ≤ ∫ x : Fin m → X, (m : ℝ) ^ ((m : ℝ) / 2) * ∏ i : Fin m, (w₁ (x i) * w₂ (x i))
              ∂Measure.pi (fun _ ↦ μ) :=
            integral_mono_ae
              ((hdom_pi m).mono' (hmeas_det m k).aestronglyMeasurable (hpt_ae m k)).norm
              (hdom_pi m) (hpt_ae m k)
        _ = (m : ℝ) ^ ((m : ℝ) / 2) * (∫ x, w₁ x * w₂ x ∂μ) ^ m := by
            rw [integral_const_mul, integral_fintype_prod_eq_pow (f := fun y ↦ w₁ y * w₂ y)]; simp
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      abs_of_nonneg hI_nn]
    calc 1 / (m.factorial : ℝ) * ‖measureFredholmTermC μ (KhR (k + R₀)) m‖
        ≤ 1 / (m.factorial : ℝ) * ((m : ℝ) ^ ((m : ℝ) / 2) * (∫ x, w₁ x * w₂ x ∂μ) ^ m) :=
          mul_le_mul_of_nonneg_left hnorm_term (by positivity)
      _ = (∫ x, w₁ x * w₂ x ∂μ) ^ m * (m : ℝ) ^ ((m : ℝ) / 2) / (m.factorial : ℝ) := by ring
  exact tendsto_nhds_unique (hLHS_lim.congr fun k ↦ (hF_spec (k + R₀)).2) hRHS_lim

/-- Strict positivity criterion for `Re measureFredholmDetC μ (√σ K √σ)` via invertibility of
`1 - √σ K_op √σ`. -/
theorem re_measureFredholmDetC_pos_iff_isUnit_one_sub
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {σ : X → ℝ}
    (hσ_meas : Measurable σ) (hσ_mem : ∀ x, σ x ∈ Icc (0 : ℝ) 1)
    (hσ_int : Integrable (fun x ↦ σ x * (K x x).re) μ) :
    0 < (measureFredholmDetC μ
        (fun u v ↦ (Real.sqrt (σ u) : ℂ) * K u v * (Real.sqrt (σ v) : ℂ))).re ↔
      IsUnit (1 - l2BoundedRealMul μ (fun x ↦ Real.sqrt (σ x)) ∘L mercerKernelOp hK ∘L
        l2BoundedRealMul μ (fun x ↦ Real.sqrt (σ x))) := by
  let S := l2BoundedRealMul μ (fun x ↦ Real.sqrt (σ x))
  let A := S ∘L mercerKernelOp hK ∘L S
  have hS_norm : ‖S‖ ≤ 1 := norm_l2BoundedRealMul_le μ zero_le_one fun x ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]; exact (hσ_mem x).2
  have hA_pos : A.IsPositive := by
    have hSa : ContinuousLinearMap.adjoint S = S := isSelfAdjoint_l2BoundedRealMul μ _
    simpa [A, hSa, ContinuousLinearMap.comp_assoc] using
      (isPositive_mercerKernelOp hK).conj_adjoint S
  have hA_norm : ‖A‖ ≤ 1 := by
    calc ‖A‖ ≤ ‖S‖ * ‖mercerKernelOp hK ∘L S‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖S‖ * (‖mercerKernelOp hK‖ * ‖S‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * (1 * 1) := mul_le_mul hS_norm (mul_le_mul (norm_mercerKernelOp_le_one hK) hS_norm
            (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
      _ = 1 := by norm_num
  have hA_tc : A.nuclearENorm < ∞ :=
    nuclearENorm_l2BoundedRealMul_mercerKernelOp_lt_top hK hσ_meas
      (fun x ↦ (hσ_mem x).1) ⟨1, fun x ↦ (hσ_mem x).2⟩ hσ_int
  rw [← fredholmDet_neg_l2BoundedRealMul_mercerKernelOp_eq hK hσ_meas
    (fun x ↦ (hσ_mem x).1) ⟨1, fun x ↦ (hσ_mem x).2⟩ hσ_int]
  exact ContinuousLinearMap.re_fredholmDet_neg_pos_iff_isUnit_one_sub hA_pos hA_norm hA_tc

/-- Eigenvalue characterization of strict positivity for `Re measureFredholmDetC μ (√σ K √σ)`. -/
theorem re_measureFredholmDetC_pos_iff_forall_eq_zero
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {σ : X → ℝ}
    (hσ_meas : Measurable σ) (hσ_mem : ∀ x, σ x ∈ Icc (0 : ℝ) 1)
    (hσ_int : Integrable (fun x ↦ σ x * (K x x).re) μ) :
    0 < (measureFredholmDetC μ
        (fun u v ↦ (Real.sqrt (σ u) : ℂ) * K u v * (Real.sqrt (σ v) : ℂ))).re ↔
      ∀ f : Lp ℂ 2 μ,
        l2BoundedRealMul μ (fun x ↦ Real.sqrt (σ x))
          (mercerKernelOp hK (l2BoundedRealMul μ (fun x ↦ Real.sqrt (σ x)) f)) = f → f = 0 := by
  rw [re_measureFredholmDetC_pos_iff_isUnit_one_sub hK hσ_meas hσ_mem hσ_int]
  exact isUnit_one_sub_iff_forall_eq_zero_of_nuclearENorm_lt_top
    (nuclearENorm_l2BoundedRealMul_mercerKernelOp_lt_top hK hσ_meas
      (fun x ↦ (hσ_mem x).1) ⟨1, fun x ↦ (hσ_mem x).2⟩ hσ_int)

/-- Invertibility of `1 - √σ K_op √σ` whenever `σ ∈ [0, 1]` and `σ < 1` `μ`-a.e. with integrable
diagonal `σ(x) Re K(x, x)`. -/
theorem isUnit_one_sub_mercerKernelOp_conj_of_ae_lt_one
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {σ : X → ℝ}
    (hσ_meas : Measurable σ) (hσ_mem : ∀ x, σ x ∈ Icc (0 : ℝ) 1)
    (hσ_lt : ∀ᵐ x ∂μ, σ x < 1) (hσ_int : Integrable (fun x ↦ σ x * (K x x).re) μ) :
    IsUnit (1 - l2BoundedRealMul μ (fun x ↦ Real.sqrt (σ x)) ∘L mercerKernelOp hK ∘L
      l2BoundedRealMul μ (fun x ↦ Real.sqrt (σ x))) := by
  rw [isUnit_one_sub_iff_forall_eq_zero_of_nuclearENorm_lt_top
    (nuclearENorm_l2BoundedRealMul_mercerKernelOp_lt_top hK hσ_meas
      (fun x ↦ (hσ_mem x).1) ⟨1, fun x ↦ (hσ_mem x).2⟩ hσ_int)]
  intro f hf
  refine eq_zero_of_l2BoundedRealMul_comp_eq_self (norm_mercerKernelOp_le_one hK)
    hσ_meas.sqrt (fun x ↦ ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (hσ_mem x).2⟩) ?_ hf
  filter_upwards [hσ_lt] with x hx
  exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hx)

/-- Strict positivity `0 < Re measureFredholmDetC μ (√σ K √σ)` whenever `σ ∈ [0, 1]`, `σ < 1`
`μ`-a.e., and `σ(x) Re K(x, x)` is `μ`-integrable. -/
theorem re_measureFredholmDetC_pos_of_ae_lt_one
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {σ : X → ℝ}
    (hσ_meas : Measurable σ) (hσ_mem : ∀ x, σ x ∈ Icc (0 : ℝ) 1)
    (hσ_lt : ∀ᵐ x ∂μ, σ x < 1) (hσ_int : Integrable (fun x ↦ σ x * (K x x).re) μ) :
    0 < (measureFredholmDetC μ
        (fun u v ↦ (Real.sqrt (σ u) : ℂ) * K u v * (Real.sqrt (σ v) : ℂ))).re :=
  (re_measureFredholmDetC_pos_iff_isUnit_one_sub hK hσ_meas hσ_mem hσ_int).mpr
    (isUnit_one_sub_mercerKernelOp_conj_of_ae_lt_one hK hσ_meas hσ_mem hσ_lt hσ_int)

end Corollaries

/-! ### 4. Unconditional base cases and contraction-sharpness counterexample -/

section BaseCasesAndSharpness

private lemma measurableSet_simpleLocallyFiniteCompl
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] :
    MeasurableSet {η : LocallyFiniteMeasure X |
      (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ := by
  have h : {η : LocallyFiniteMeasure X |
      (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1} =
      LocallyFiniteMeasure.toMeasure ⁻¹'
        {ν : Measure X | IsLocallyFiniteMeasure ν ∧ ν.IsIntegerValued ∧ ∀ x, ν {x} ≤ 1} := by
    ext η; simp [LocallyFiniteMeasure.instIsLocallyFiniteMeasure]
  rw [h]
  exact (LocallyFiniteMeasure.measurable_toMeasure
    (measurableSet_isSimpleLocallyFiniteIntegerValued (S := X))).compl

private lemma eq_of_simple_and_same_pgf
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {P₁ P₂ : ProbabilityMeasure (LocallyFiniteMeasure X)}
    (hs₁ : (P₁ : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0)
    (hs₂ : (P₂ : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0)
    (hpgf : ∀ g : X → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      ∀ hbdd : IsBounded (Function.support g),
      ∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
        ∂(P₁ : Measure (LocallyFiniteMeasure X)) =
      ∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
        ∂(P₂ : Measure (LocallyFiniteMeasure X))) :
    P₁ = P₂ := by
  have : IsProbabilityMeasure (P₁ : Measure (LocallyFiniteMeasure X)) := P₁.prop
  have : IsProbabilityMeasure (P₂ : Measure (LocallyFiniteMeasure X)) := P₂.prop
  have hmap_id (P : ProbabilityMeasure (LocallyFiniteMeasure X)) :
      ProbabilityMeasure.map P (id : LocallyFiniteMeasure X → LocallyFiniteMeasure X) = P := by
    ext s; simp [ProbabilityMeasure.toMeasure_map]
  rw [← hmap_id P₁, ← hmap_id P₂]
  refine (probabilityMeasure_map_eq_iff_forall_laplace_compactlySupported
    (P₁ := (P₁ : Measure (LocallyFiniteMeasure X)))
    (P₂ := (P₂ : Measure (LocallyFiniteMeasure X)))
    measurable_id measurable_id).mpr fun f hf ↦ ?_
  let g (x : X) : ℝ := 1 - Real.exp (-f x)
  have hg_meas : Measurable g :=
    measurable_const.sub (Real.continuous_exp.measurable.comp f.continuous.measurable.neg)
  have hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C := ⟨1, fun x ↦ by
    have hle : Real.exp (-f x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x))
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [Real.exp_pos (-f x)]⟩
  have hg_supp : IsBounded (Function.support g) :=
    f.hasCompactSupport.isBounded.subset fun x hx ↦
      subset_tsupport f fun hfx0 ↦ hx (by dsimp [g]; simp [hfx0])
  have hbridge (η : LocallyFiniteMeasure X) (hint : (η : Measure X).IsIntegerValued)
      (hsim : ∀ x : X, (η : Measure X) {x} ≤ 1) :
      Real.exp (- ∫ x, f x ∂(η : Measure X)) =
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hg_supp).toFinset,
          (1 - g x) := by
    set ω := PointConfig.ofMeasure (η : Measure X)
    have hto : ω.toMeasure = (η : Measure X) := PointConfig.toMeasure_ofMeasure hint hsim
    have hts : IsBounded (tsupport (f : X → ℝ)) := f.hasCompactSupport.isBounded
    have hf_int : Integrable (fun x ↦ f x) ω.toMeasure := by rw [hto]; exact f.integrable
    rw [← hto, ω.integral_toMeasure (f := fun x ↦ f x) f.continuous.measurable hf_int]
    have hfin := ω.finite_inter hts
    have hsum : ∑' x : ω.pts, f x.1 = ∑ x ∈ hfin.toFinset, f x := by
      rw [tsum_eq_sum (s := hfin.toFinset.preimage Subtype.val Subtype.val_injective.injOn)
        fun ⟨x, hx⟩ hnot ↦ by
          by_contra hfx
          exact hnot (Finset.mem_preimage.mpr ((Set.Finite.mem_toFinset _).mpr
            ⟨hx, subset_tsupport _ hfx⟩))]
      refine Finset.sum_nbij (fun x : ω.pts ↦ x.1) (fun x hx ↦ Finset.mem_preimage.mp hx)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      exact ⟨⟨x, ((Set.Finite.mem_toFinset _).mp hx).1⟩, Finset.mem_preimage.mpr hx, rfl⟩
    rw [hsum, ← Finset.sum_neg_distrib, Real.exp_sum,
      ← prod_one_sub_eq_of_support_subset ω hg_supp hts
        (fun x hx ↦ subset_tsupport _ fun hfx0 ↦ hx (by dsimp [g]; simp [hfx0]))]
    exact Finset.prod_congr rfl fun x _ ↦ by simp [g]
  have hae₁ : ∀ᵐ η : LocallyFiniteMeasure X ∂(P₁ : Measure (LocallyFiniteMeasure X)),
      Real.exp (- ∫ x, f x ∂(η : Measure X)) =
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hg_supp).toFinset,
          (1 - g x) := by
    have h : ∀ᵐ η : LocallyFiniteMeasure X ∂(P₁ : Measure (LocallyFiniteMeasure X)),
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1 := ae_iff.mpr hs₁
    filter_upwards [h] with η hη using hbridge η hη.1 hη.2
  have hae₂ : ∀ᵐ η : LocallyFiniteMeasure X ∂(P₂ : Measure (LocallyFiniteMeasure X)),
      Real.exp (- ∫ x, f x ∂(η : Measure X)) =
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hg_supp).toFinset,
          (1 - g x) := by
    have h : ∀ᵐ η : LocallyFiniteMeasure X ∂(P₂ : Measure (LocallyFiniteMeasure X)),
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1 := ae_iff.mpr hs₂
    filter_upwards [h] with η hη using hbridge η hη.1 hη.2
  dsimp only [id_eq]; rw [integral_congr_ae hae₁, integral_congr_ae hae₂]
  exact hpgf g hg_meas hg_bdd hg_supp

/-- Base case 1 (unconditional under standard Lean axioms): for the zero kernel `K = 0`, the Dirac
probability measure at the empty configuration `0 : LocallyFiniteMeasure X` is the unique simple
determinantal point process law. -/
theorem dirac_zero_determinantal_spec
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) :
    ∃! P : ProbabilityMeasure (LocallyFiniteMeasure X),
      (P : Measure (LocallyFiniteMeasure X))
        {η : LocallyFiniteMeasure X |
          (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0 ∧
      ∀ g : X → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
        ∀ hbdd : IsBounded (Function.support g),
        Integrable
          (fun η : LocallyFiniteMeasure X ↦
            ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x))
          (P : Measure (LocallyFiniteMeasure X)) ∧
        ((∫ η : LocallyFiniteMeasure X,
            ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
          ∂(P : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
          measureFredholmDetC μ (fun u _ ↦ (g u : ℂ) * (0 : ℂ)) := by
  let P₀ : ProbabilityMeasure (LocallyFiniteMeasure X) :=
    ⟨Measure.dirac (0 : LocallyFiniteMeasure X), inferInstance⟩
  have hzero_det (g : X → ℝ) : measureFredholmDetC μ (fun u _ ↦ (g u : ℂ) * (0 : ℂ)) = 1 := by
    rw [measureFredholmDetC_def, tsum_eq_single 0]
    · simp [measureFredholmTermC_zero]
    · intro k hk; rw [measureFredholmTermC_def]
      have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
      have h0 (x : Fin k → X) :
          (Matrix.of fun i j : Fin k ↦ (g (x i) : ℂ) * (0 : ℂ)).det = 0 := by
        rw [show (Matrix.of fun i j : Fin k ↦ (g (x i) : ℂ) * (0 : ℂ)) = 0 by ext i j; simp,
          Matrix.det_zero]
      simp_rw [h0, integral_zero, mul_zero]
  have hsimple : (P₀ : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0 := by
    change Measure.dirac (0 : LocallyFiniteMeasure X) _ = 0
    rw [Measure.dirac_apply' _ measurableSet_simpleLocallyFiniteCompl]
    have hmem : (0 : LocallyFiniteMeasure X) ∈ {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1} :=
      ⟨by rw [LocallyFiniteMeasure.toMeasure_zero]
          have h := (PointConfig.empty (S := X)).isIntegerValued_toMeasure
          rwa [PointConfig.toMeasure_empty] at h,
        fun x ↦ by simp [LocallyFiniteMeasure.toMeasure_zero]⟩
    simp [hmem]
  have hpgf : ∀ g : X → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      ∀ hbdd : IsBounded (Function.support g),
      Integrable (fun η : LocallyFiniteMeasure X ↦
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x))
        (P₀ : Measure (LocallyFiniteMeasure X)) ∧
      ((∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
        ∂(P₀ : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
        measureFredholmDetC μ (fun u _ ↦ (g u : ℂ) * (0 : ℂ)) := fun g _ _ hbdd ↦ by
    refine ⟨integrable_dirac (by simp), ?_⟩
    change ((∫ η, ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset,
      (1 - g x) ∂Measure.dirac (0 : LocallyFiniteMeasure X) : ℝ) : ℂ) = _
    rw [integral_dirac, LocallyFiniteMeasure.toMeasure_zero, PointConfig.ofMeasure_zero,
      hzero_det g]
    have hempty : ((PointConfig.empty (S := X)).finite_inter hbdd).toFinset = ∅ := by
      ext x; simp [PointConfig.pts_empty]
    rw [hempty, Finset.prod_empty, Complex.ofReal_one]
  refine ⟨P₀, ⟨hsimple, hpgf⟩, fun P ⟨hPs, hPpgf⟩ ↦
    eq_of_simple_and_same_pgf hPs hsimple fun g hg_m hg_b hbdd ↦
      Complex.ofReal_injective ((hPpgf g hg_m hg_b hbdd).2.trans (hpgf g hg_m hg_b hbdd).2.symm)⟩

/-- The one-particle determinantal probability law on `LocallyFiniteMeasure ℝ` obtained by pushing
forward the Hermite ground-state density `φ₀(x)^2 dx` along `LocallyFiniteMeasure.dirac`. -/
def hermiteOneParticleLaw : ProbabilityMeasure (LocallyFiniteMeasure ℝ) :=
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (hermiteGroundState x ^ 2)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_hermiteGroundState_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      integral_hermiteGroundState_sq, ENNReal.ofReal_one]⟩
  ProbabilityMeasure.map ⟨ν, hν_prob⟩ (LocallyFiniteMeasure.dirac : ℝ → LocallyFiniteMeasure ℝ)

/-- Base case 2 (unconditional under standard Lean axioms): `hermiteOneParticleLaw` is the unique
simple determinantal point process law for `hermiteGroundKernel`. -/
theorem hermiteOneParticleLaw_determinantal_spec :
    ∃! P : ProbabilityMeasure (LocallyFiniteMeasure ℝ),
      (P : Measure (LocallyFiniteMeasure ℝ))
        {η : LocallyFiniteMeasure ℝ |
          (η : Measure ℝ).IsIntegerValued ∧ ∀ x : ℝ, (η : Measure ℝ) {x} ≤ 1}ᶜ = 0 ∧
      ∀ g : ℝ → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
        ∀ hbdd : IsBounded (Function.support g),
        Integrable
          (fun η : LocallyFiniteMeasure ℝ ↦
            ∏ x ∈ ((PointConfig.ofMeasure (η : Measure ℝ)).finite_inter hbdd).toFinset, (1 - g x))
          (P : Measure (LocallyFiniteMeasure ℝ)) ∧
        ((∫ η : LocallyFiniteMeasure ℝ,
            ∏ x ∈ ((PointConfig.ofMeasure (η : Measure ℝ)).finite_inter hbdd).toFinset, (1 - g x)
          ∂(P : Measure (LocallyFiniteMeasure ℝ)) : ℝ) : ℂ) =
          measureFredholmDetC (volume : Measure ℝ)
            (fun u v ↦ (g u : ℂ) * hermiteGroundKernel u v) := by
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (hermiteGroundState x ^ 2)
  have hφ_meas : Measurable hermiteGroundState := continuous_hermiteGroundState.measurable
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_hermiteGroundState_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      integral_hermiteGroundState_sq, ENNReal.ofReal_one]⟩
  have hdirac_cont : Continuous (LocallyFiniteMeasure.dirac : ℝ → LocallyFiniteMeasure ℝ) := by
    rw [continuous_iff_continuousAt]; intro x₀
    rw [ContinuousAt, LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hfun : (fun x : ℝ ↦ ∫ y, f y ∂((LocallyFiniteMeasure.dirac x : LocallyFiniteMeasure ℝ) :
        Measure ℝ)) = f := by
      ext x; rw [LocallyFiniteMeasure.toMeasure_dirac, integral_dirac]
    rw [hfun, LocallyFiniteMeasure.toMeasure_dirac, integral_dirac]
    exact f.continuous.continuousAt
  have hdirac_inj : Injective (LocallyFiniteMeasure.dirac : ℝ → LocallyFiniteMeasure ℝ) := by
    intro x y hxy
    have h1 := congrArg (fun m : LocallyFiniteMeasure ℝ ↦ (m : Measure ℝ) {x}) hxy
    simp only [LocallyFiniteMeasure.toMeasure_dirac,
      Measure.dirac_apply' _ (measurableSet_singleton x),
      mem_singleton_iff, indicator_of_mem, Pi.one_apply] at h1
    by_contra hne
    have h0 : ({x} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) y = 0 := indicator_of_notMem (Ne.symm hne) _
    rw [h0] at h1; exact one_ne_zero h1
  have hdirac_emb :
      MeasurableEmbedding (LocallyFiniteMeasure.dirac : ℝ → LocallyFiniteMeasure ℝ) :=
    hdirac_cont.measurableEmbedding hdirac_inj
  have hlaw_toM : (hermiteOneParticleLaw : Measure (LocallyFiniteMeasure ℝ)) =
      ν.map LocallyFiniteMeasure.dirac := by unfold hermiteOneParticleLaw; rfl
  have hsimple : (hermiteOneParticleLaw : Measure (LocallyFiniteMeasure ℝ))
      {η : LocallyFiniteMeasure ℝ |
        (η : Measure ℝ).IsIntegerValued ∧ ∀ x : ℝ, (η : Measure ℝ) {x} ≤ 1}ᶜ = 0 := by
    rw [hlaw_toM, Measure.map_apply hdirac_emb.measurable measurableSet_simpleLocallyFiniteCompl]
    have hempty : LocallyFiniteMeasure.dirac ⁻¹' {η : LocallyFiniteMeasure ℝ |
        (η : Measure ℝ).IsIntegerValued ∧ ∀ x : ℝ, (η : Measure ℝ) {x} ≤ 1}ᶜ = ∅ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_not]
      refine ⟨by rw [LocallyFiniteMeasure.toMeasure_dirac]
                 have h := (PointConfig.singleton x).isIntegerValued_toMeasure
                 rwa [PointConfig.toMeasure_singleton] at h,
        fun y ↦ by rw [LocallyFiniteMeasure.toMeasure_dirac, Measure.dirac_apply' _
          (measurableSet_singleton y)]; by_cases hxy : x ∈ ({y} : Set ℝ) <;> simp [hxy]⟩
    rw [hempty, measure_empty]
  have hpgf : ∀ g : ℝ → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      ∀ hbdd : IsBounded (Function.support g),
      Integrable (fun η : LocallyFiniteMeasure ℝ ↦
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure ℝ)).finite_inter hbdd).toFinset, (1 - g x))
        (hermiteOneParticleLaw : Measure (LocallyFiniteMeasure ℝ)) ∧
      ((∫ η : LocallyFiniteMeasure ℝ,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure ℝ)).finite_inter hbdd).toFinset, (1 - g x)
        ∂(hermiteOneParticleLaw : Measure (LocallyFiniteMeasure ℝ)) : ℝ) : ℂ) =
        measureFredholmDetC (volume : Measure ℝ)
          (fun u v ↦ (g u : ℂ) * hermiteGroundKernel u v) := fun g hg_meas hg_bdd hbdd ↦ by
    have hcomp_eq : (fun x : ℝ ↦ ∏ y ∈ ((PointConfig.ofMeasure
        ((LocallyFiniteMeasure.dirac x : LocallyFiniteMeasure ℝ) : Measure ℝ)).finite_inter
        hbdd).toFinset, (1 - g y)) = fun x : ℝ ↦ 1 - g x := by
      ext x; rw [LocallyFiniteMeasure.toMeasure_dirac, ← PointConfig.toMeasure_singleton,
        PointConfig.ofMeasure_toMeasure]
      by_cases hx : x ∈ Function.support g
      · rw [show ((PointConfig.singleton x).finite_inter hbdd).toFinset = {x} by
          ext y; simp [PointConfig.pts_singleton, hx], Finset.prod_singleton]
      · rw [show ((PointConfig.singleton x).finite_inter hbdd).toFinset = ∅ by
          ext y; simp only [Set.Finite.mem_toFinset, mem_inter_iff, PointConfig.pts_singleton,
            mem_singleton_iff, Finset.notMem_empty, iff_false, not_and]
          rintro rfl; exact hx, Finset.prod_empty, Function.notMem_support.mp hx, sub_zero]
    have hint_comp : Integrable (fun x : ℝ ↦ 1 - g x) ν :=
      (integrable_const (1 + max hg_bdd.choose 0)).mono'
        (measurable_const.sub hg_meas).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_sub 1 (g x)).trans (by
            rw [abs_one]; linarith [(hg_bdd.choose_spec x).trans (le_max_left _ 0)]))
    rw [hlaw_toM]
    refine ⟨hdirac_emb.integrable_map_iff.mpr (by
      change Integrable (fun x : ℝ ↦ ∏ y ∈ ((PointConfig.ofMeasure
        ((LocallyFiniteMeasure.dirac x : LocallyFiniteMeasure ℝ) : Measure ℝ)).finite_inter
        hbdd).toFinset, (1 - g y)) ν
      rw [hcomp_eq]; exact hint_comp), ?_⟩
    rw [hdirac_emb.integral_map]
    change ((∫ x : ℝ, (fun x : ℝ ↦ ∏ y ∈ ((PointConfig.ofMeasure
      ((LocallyFiniteMeasure.dirac x : LocallyFiniteMeasure ℝ) : Measure ℝ)).finite_inter
      hbdd).toFinset, (1 - g y)) x ∂ν : ℝ) : ℂ) = _
    rw [hcomp_eq]
    have hreal : (fun u v : ℝ ↦ (g u : ℂ) * hermiteGroundKernel u v) =
        fun u v ↦ (((g u * hermiteGroundState u) * hermiteGroundState v : ℝ) : ℂ) := by
      ext u v; simp [hermiteGroundKernel_apply]; ring
    rw [hreal, measureFredholmDetC_ofReal, measureFredholmDet_rank1]
    congr 1; dsimp only [ν]
    have hw_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (hermiteGroundState x ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hφ_meas.pow_const 2)
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hprod_int : Integrable (fun x : ℝ ↦ g x * hermiteGroundState x ^ 2) volume :=
      (integrable_hermiteGroundState_sq.const_mul (max hg_bdd.choose 0)).mono'
        (hg_meas.mul (hφ_meas.pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (hermiteGroundState x))]
          exact mul_le_mul_of_nonneg_right ((hg_bdd.choose_spec x).trans (le_max_left _ _))
            (sq_nonneg _))
    have hrew : (fun x : ℝ ↦ (ENNReal.ofReal (hermiteGroundState x ^ 2)).toReal • (1 - g x)) =
        fun x ↦ hermiteGroundState x ^ 2 - g x * hermiteGroundState x ^ 2 := by
      ext x; rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]; ring
    rw [hrew, integral_sub integrable_hermiteGroundState_sq hprod_int,
      integral_hermiteGroundState_sq]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
  refine ⟨hermiteOneParticleLaw, ⟨hsimple, hpgf⟩, fun P ⟨hPs, hPpgf⟩ ↦
    eq_of_simple_and_same_pgf hPs hsimple fun g hg_m hg_b hbdd ↦
      Complex.ofReal_injective ((hPpgf g hg_m hg_b hbdd).2.trans (hpgf g hg_m hg_b hbdd).2.symm)⟩

/-- Sharpness counterexample (unconditional under standard Lean axioms): doubling the rank-one
Hermite ground-state kernel yields a continuous Hermitian positive-semidefinite kernel of operator
norm `2` that fails `IsMercerContractionKernel` and admits **no** probability measure `P` on
`LocallyFiniteMeasure ℝ` satisfying the Soshnikov PGF Fredholm identity. -/
theorem exists_not_determinantal_of_norm_gt_one :
    ∃ K : ℝ → ℝ → ℂ,
      Measurable (Function.uncurry K) ∧
      Continuous (Function.uncurry K) ∧
      (∀ x y : ℝ, K y x = starRingEnd ℂ (K x y)) ∧
      (∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
        IsBounded (Function.support f) →
        0 ≤ (∫ x : ℝ, ∫ y : ℝ, starRingEnd ℂ (f x) * K x y * f y).re) ∧
      ¬ IsMercerContractionKernel (volume : Measure ℝ) K ∧
      ¬ ∃ P : ProbabilityMeasure (LocallyFiniteMeasure ℝ),
        ∀ g : ℝ → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
          ∀ hbdd : IsBounded (Function.support g),
          ((∫ η : LocallyFiniteMeasure ℝ,
              ∏ x ∈ ((PointConfig.ofMeasure (η : Measure ℝ)).finite_inter hbdd).toFinset,
                (1 - g x)
            ∂(P : Measure (LocallyFiniteMeasure ℝ)) : ℝ) : ℂ) =
            measureFredholmDetC (volume : Measure ℝ) (fun u v ↦ (g u : ℂ) * K u v) := by
  let K : ℝ → ℝ → ℂ := fun x y ↦ (2 : ℂ) * hermiteGroundKernel x y
  have hcont_φ : Continuous hermiteGroundState := continuous_hermiteGroundState
  have hcont_K : Continuous (Function.uncurry K) := by
    dsimp only [K]; simp_rw [hermiteGroundKernel_def]
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((hcont_φ.comp continuous_fst).mul (hcont_φ.comp continuous_snd)))
  have htail : Tendsto (fun R : ℕ ↦
      ∫ x in closedBall (0 : ℝ) (R : ℝ), hermiteGroundState x ^ 2) atTop (𝓝 1) := by
    rw [← integral_hermiteGroundState_sq]
    refine (tendsto_integral_of_dominated_convergence (fun x ↦ hermiteGroundState x ^ 2)
      (fun R ↦ ((hcont_φ.measurable.pow_const 2).indicator
        measurableSet_closedBall).aestronglyMeasurable)
      integrable_hermiteGroundState_sq
      (fun R ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ closedBall (0 : ℝ) (R : ℝ) <;>
          simp [hx, Real.norm_of_nonneg (sq_nonneg _), sq_nonneg])
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with R hR
        have hx : x ∈ closedBall (0 : ℝ) (R : ℝ) := by
          rw [mem_closedBall, Real.dist_eq, sub_zero]
          exact (Nat.le_ceil |x|).trans (Nat.cast_le.mpr hR)
        simp [hx]))).congr fun R ↦ integral_indicator measurableSet_closedBall
  obtain ⟨R, hR_gt⟩ := (htail.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).exists
  let B : Set ℝ := closedBall (0 : ℝ) (R : ℝ)
  have hdet_neg : (measureFredholmDetC (volume : Measure ℝ)
      (fun u v ↦ ((B.indicator (1 : ℝ → ℝ) u : ℝ) : ℂ) * K u v)).re < 0 := by
    have hreal : (fun u v : ℝ ↦ ((B.indicator (1 : ℝ → ℝ) u : ℝ) : ℂ) * K u v) = fun u v ↦
        ((B.indicator (fun x ↦ 2 * hermiteGroundState x) u * hermiteGroundState v : ℝ) : ℂ) := by
      ext u v; dsimp only [K]; rw [hermiteGroundKernel_apply]
      by_cases hu : u ∈ B
      · rw [indicator_of_mem hu, indicator_of_mem hu, Pi.one_apply, Complex.ofReal_one, one_mul]
        push_cast; ring
      · rw [indicator_of_notMem hu, indicator_of_notMem hu]; simp
    rw [hreal, measureFredholmDetC_ofReal, Complex.ofReal_re, measureFredholmDet_rank1]
    have hint_eq : ∫ x : ℝ,
        B.indicator (fun y ↦ 2 * hermiteGroundState y) x * hermiteGroundState x =
        2 * ∫ x in B, hermiteGroundState x ^ 2 := by
      rw [← integral_indicator measurableSet_closedBall, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [B]
      by_cases hx : x ∈ closedBall (0 : ℝ) (R : ℝ)
      · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul, mul_zero]
    rw [hint_eq]; linarith
  refine ⟨K, hcont_K.measurable, hcont_K, fun x y ↦ ?_, fun f hf_m hf_b hf_s ↦ ?_, ?_, ?_⟩
  · dsimp only [K]; rw [hermiteGroundKernel_apply, hermiteGroundKernel_apply, map_mul,
      Complex.conj_ofReal, map_ofNat, mul_comm (hermiteGroundState y)]
  · have hpos :=
      ((isMercerContractionKernel_iff.mp isMercerContractionKernel_hermiteGroundKernel).2.2.2
        f hf_m hf_b hf_s).1
    have heq : (∫ x : ℝ, ∫ y : ℝ, starRingEnd ℂ (f x) * K x y * f y) =
        (2 : ℂ) * (∫ x : ℝ, ∫ y : ℝ, starRingEnd ℂ (f x) * hermiteGroundKernel x y * f y) := by
      dsimp only [K]
      simp_rw [show ∀ x y : ℝ, starRingEnd ℂ (f x) * ((2 : ℂ) * hermiteGroundKernel x y) * f y =
        (2 : ℂ) * (starRingEnd ℂ (f x) * hermiteGroundKernel x y * f y) by intro x y; ring]
      simp_rw [integral_const_mul]
    rw [heq]; simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  · intro hcontr
    let f : ℝ → ℂ := B.indicator fun x ↦ (hermiteGroundState x : ℂ)
    have hf_m : Measurable f :=
      (Complex.continuous_ofReal.measurable.comp hcont_φ.measurable).indicator
        measurableSet_closedBall
    have hf_b : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := ⟨Real.pi ^ (-(1 / 4 : ℝ)), fun x ↦ by
      dsimp only [f]; by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, Complex.norm_real, hermiteGroundState_apply,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
            (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg Real.pi_pos.le _)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
      · rw [indicator_of_notMem hx, norm_zero]; exact Real.rpow_nonneg Real.pi_pos.le _⟩
    have hle := ((isMercerContractionKernel_iff.mp hcontr).2.2.2 f hf_m hf_b
      (isBounded_closedBall.subset (by rw [Set.support_indicator]; exact inter_subset_left))).2
    have hL : (∫ x : ℝ, ∫ y : ℝ, starRingEnd ℂ (f x) * K x y * f y).re =
        2 * (∫ x in B, hermiteGroundState x ^ 2) ^ 2 := by
      have hinner (x : ℝ) : ∫ y : ℝ, starRingEnd ℂ (f x) * K x y * f y =
          (2 : ℂ) * ((B.indicator (fun z ↦ hermiteGroundState z ^ 2) x : ℝ) : ℂ) *
            ((∫ y in B, hermiteGroundState y ^ 2 : ℝ) : ℂ) := by
        rw [← integral_indicator measurableSet_closedBall, ← integral_complex_ofReal,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [f, K, B]
        by_cases hx : x ∈ closedBall (0 : ℝ) (R : ℝ) <;>
          by_cases hy : y ∈ closedBall (0 : ℝ) (R : ℝ)
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hy,
            Complex.conj_ofReal, hermiteGroundKernel_apply]; push_cast; ring
        · rw [indicator_of_mem hx, indicator_of_notMem hy, indicator_of_notMem hy]; simp
        · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
        · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
      simp_rw [hinner]
      rw [integral_mul_const, integral_const_mul, integral_complex_ofReal,
        integral_indicator measurableSet_closedBall]
      dsimp only [B]; norm_cast; ring
    have hR_int : ∫ x : ℝ, ‖f x‖ ^ 2 = ∫ x in B, hermiteGroundState x ^ 2 := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [f, B]
      by_cases hx : x ∈ closedBall (0 : ℝ) (R : ℝ)
      · rw [indicator_of_mem hx, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
    rw [hL, hR_int] at hle; nlinarith
  · rintro ⟨P, hP⟩
    let g : ℝ → ℝ := B.indicator 1
    have hg_s : IsBounded (Function.support g) :=
      isBounded_closedBall.subset (by rw [Set.support_indicator]; exact inter_subset_left)
    have heq := congrArg Complex.re (hP g (measurable_const.indicator measurableSet_closedBall)
      ⟨1, fun x ↦ by dsimp [g]; by_cases hx : x ∈ B <;> simp [hx]⟩ hg_s)
    rw [Complex.ofReal_re] at heq
    have hnn : 0 ≤ ∫ η : LocallyFiniteMeasure ℝ,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure ℝ)).finite_inter hg_s).toFinset, (1 - g x)
        ∂(P : Measure (LocallyFiniteMeasure ℝ)) :=
      integral_nonneg fun η ↦ Finset.prod_nonneg fun x _ ↦ by
        dsimp [g]; by_cases hx : x ∈ B <;> simp [hx]
    linarith

end BaseCasesAndSharpness

end ProbabilityTheory
