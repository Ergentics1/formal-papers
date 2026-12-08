/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.Complex.KahlerRicci.Models

import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauContinuity
import PaperLib.Geometry.ComplexGeometricAnalysis.YauCalabiProof
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Yau's Solution of the Calabi Conjecture and the Aubin–Yau Theorem

This module registers the two canonical complex Monge–Ampère existence and uniqueness pillars on
compact connected Hausdorff complex manifolds — Yau's solution of the Calabi conjecture for
prescribed Ricci forms (`yau_calabi_prescribed_ricciForm`) and the Aubin–Yau existence and
uniqueness theorem for negative-first-Chern-class Kähler–Einstein metrics
(`aubinYau_existsUnique_kahlerEinstein_neg_one`) — together with their standard geometric
corollaries and base cases under standard Lean axioms and hypothesis-sharpness counterexamples.

## Main declarations

* standard Lean axioms Kähler–Ricci helper lemmas:
  `TauCeti.SmoothTwoForm.IsKahler.firstChernClass_eq_zero_iff_ricciClass_eq_zero`,
  `TauCeti.SmoothTwoForm.IsKahler.ricciClass_smul_of_pos`,
  `TauCeti.SmoothTwoForm.IsKahler.mongeAmpereTotalVolume_perturbedForm_eq`.
* Canonical `megatheorem`s:
  `TauCeti.SmoothTwoForm.IsKahler.yau_calabi_prescribed_ricciForm` (Yau 1978, Theorem 1) and
  `TauCeti.SmoothTwoForm.IsKahler.aubinYau_existsUnique_kahlerEinstein_neg_one`
  (Aubin 1976; Yau 1978, Theorem 4).
* `@[megatheorem_corollary]` consequences:
  `TauCeti.SmoothTwoForm.IsKahler.yau_calabi_existsUnique_ricciFlat_of_ricciClass_eq_zero`,
  `TauCeti.SmoothTwoForm.IsKahler.yau_calabi_existsUnique_ricciFlat`,
  `TauCeti.SmoothTwoForm.IsKahler.yau_calabi_exists_zeroMean_ricciFlat_potential`,
  `TauCeti.SmoothTwoForm.IsKahler.yau_calabi_ricciFlat_mongeAmpereTotalVolume_eq`,
  `TauCeti.SmoothTwoForm.IsKahler.yau_calabi_ricciFlat_scalarCurvature_eq_zero`,
  `TauCeti.SmoothTwoForm.IsKahler.yau_calabi_eq_of_isRicciFlat`,
  `TauCeti.SmoothTwoForm.IsKahler.aubinYau_existsUnique_kahlerEinstein_of_neg`,
  `TauCeti.SmoothTwoForm.IsKahler.aubinYau_kahlerEinstein_mpullback_eq`,
  `TauCeti.SmoothTwoForm.IsKahler.aubinYau_kahlerEinstein_inner_mfderiv_eq`.
* Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples:
  `TauCeti.gaussianComplexTorus_calabiYau_witness`,
  `TauCeti.onePoint_fano_kahlerEinstein_witness`,
  `TauCeti.onePoint_firstChernClass_ne_zero_and_not_exists_ricciFlat`,
  `TauCeti.not_exists_kahlerEinstein_neg_gaussianComplexTorus_and_onePoint`,
  `TauCeti.isRicciFlat_complexPlaneKahlerForm`,
  `TauCeti.realIDelDelBar_complexPlaneNegNormSq`,
  `TauCeti.complexPlaneKahlerForm_perturbedForm_neg_half_negNormSq`,
  `TauCeti.complexPlane_noncompact_not_unique_ricciFlat`.
-/

public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

open PaperLib.Geometry.Complex
  (IsKahlerEinstein IsRicciFlat isKahlerEinstein_iff isRicciFlat_iff
   isRicciFlat_iff_isKahlerEinstein_zero isKahlerEinstein_smul_of_pos isRicciFlat_smul_of_pos
   GaussianComplexTorus isKahler_gaussianTorusKahlerForm isRicciFlat_gaussianTorusKahlerForm
   isKahlerEinstein_gaussianTorusKahlerForm_zero firstChernClass_gaussianTorusKahlerForm_eq_zero
   not_isKahlerEinstein_gaussianComplexTorus_of_ne_zero)

/-! ### Part 1: standard Lean axioms Kähler–Ricci helper lemmas -/

namespace SmoothTwoForm.IsKahler

section StandardAxiomsHelpers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The first Chern class of a Kähler manifold vanishes in `H²_dR(M, ℝ)` if and only if its Ricci
cohomology class vanishes. -/
theorem firstChernClass_eq_zero_iff_ricciClass_eq_zero [T2Space M] (hσ : σ.IsKahlerForm E) :
    hσ.firstChernClass = 0 ↔ hσ.ricciClass = 0 := by
  rw [firstChernClass_def, smul_eq_zero]
  exact or_iff_right (inv_ne_zero (by positivity))

/-- Constant positive rescaling of a Kähler form leaves its Ricci cohomology class unchanged. -/
theorem ricciClass_smul_of_pos [T2Space M] (hσ : σ.IsKahlerForm E) {c : ℝ} (hc : 0 < c) :
    (hσ.smul_of_pos hc).ricciClass = hσ.ricciClass := by
  rw [ricciClass_def, ricciClass_def]
  congr 1; ext1
  exact hσ.ricciForm_smul_of_pos hc

/-- Perturbing a Kähler form `σ` by any smooth real potential `φ` preserves its normalized total
Monge–Ampère volume `mongeAmpereTotalVolume`. -/
theorem mongeAmpereTotalVolume_perturbedForm_eq [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (σ.perturbedForm φ).mongeAmpereTotalVolume hn = σ.mongeAmpereTotalVolume hn := by
  rw [SmoothTwoForm.mongeAmpereTotalVolume_def, SmoothTwoForm.mongeAmpereTotalVolume_def]
  congr 1
  by_cases hn0 : n = 0
  · subst hn0
    congr 1; funext x; ext v; simp
  · exact integralTopForm_perturbedForm_wedgePow_eq hn (Nat.one_le_iff_ne_zero.mpr hn0) hσ φ

end StandardAxiomsHelpers

/-! ### Part 2: Yau's solution of the Calabi conjecture and the Aubin–Yau theorem -/

section CalabiYauMegatheorems

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Yau's Solution of the Calabi Conjecture** (S.-T. Yau 1978, *Comm. Pure Appl. Math.* 31(3),
339–411, Theorem 1): on a compact connected Hausdorff complex manifold `M` with a Kähler form `σ`,
every smooth `d`-closed `J_M`-invariant real two-form `ρ` representing the Ricci cohomology class
`[ρ_σ] ∈ H²_dR(M, ℝ)` is the Ricci form of a unique Kähler form `τ` in the `i∂∂̄`-perturbation
class of `σ`. -/
theorem yau_calabi_prescribed_ricciForm [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hσ : σ.IsKahlerForm E)
    {ρ : SmoothTwoForm 𝓘(ℝ, E) M} (hρ_closed : ρ.IsClosed)
    (hρ_inv : ρ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hρ_class : deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨ρ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hρ_closed)⟩ =
      hσ.ricciClass) :
    ∃! τ : SmoothTwoForm 𝓘(ℝ, E) M,
      (∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, τ = σ.perturbedForm φ) ∧
        ∃ hτ : τ.IsKahlerForm E, hτ.ricciForm = ρ :=
  yau_calabi_prescribed_ricciForm_proof hσ hρ_closed hρ_inv hρ_class

/-- **Aubin–Yau Theorem for Negative First Chern Class** (T. Aubin 1976, *C. R. Acad. Sci. Paris
Sér. A-B* 283, A119–A121; S.-T. Yau 1978, *Comm. Pure Appl. Math.* 31(3), 339–411, Theorem 4):
on a compact connected Hausdorff complex manifold `M` admitting a Kähler form `σ` with
`[ρ_σ] = -[σ]` in `H²_dR(M, ℝ)` (equivalently `c₁(M) < 0` in the Kähler class of `σ`), there
exists a unique Kähler–Einstein form `τ` with Einstein constant `-1` on `M`, and it lies in the
`i∂∂̄`-perturbation class of `σ`. -/
theorem aubinYau_existsUnique_kahlerEinstein_neg_one
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (hσ : σ.IsKahlerForm E)
    (hσ_class : hσ.ricciClass = -(deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩)) :
    (∃! τ : SmoothTwoForm 𝓘(ℝ, E) M, ∃ hτ : τ.IsKahlerForm E, IsKahlerEinstein hτ (-1)) ∧
      ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        ∃ hτ : (σ.perturbedForm φ).IsKahlerForm E, IsKahlerEinstein hτ (-1) :=
  aubinYau_existsUnique_kahlerEinstein_neg_one_proof hσ hσ_class

/-! ### Part 3: Standard corollaries of Yau's Calabi–Yau and Aubin–Yau theorems -/

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Ricci-flat Kähler existence and uniqueness from `[ρ_σ] = 0`**: when the Ricci de Rham class
of a Kähler form `σ` vanishes on a compact connected complex manifold `M`, there is a unique
Ricci-flat Kähler form `τ` in the `i∂∂̄`-perturbation class of `σ`. -/
theorem yau_calabi_existsUnique_ricciFlat_of_ricciClass_eq_zero (hσ : σ.IsKahlerForm E)
    (hric : hσ.ricciClass = 0) :
    ∃! τ : SmoothTwoForm 𝓘(ℝ, E) M,
      (∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, τ = σ.perturbedForm φ) ∧
        ∃ hτ : τ.IsKahlerForm E, IsRicciFlat hτ := by
  have h0_closed : (0 : SmoothTwoForm 𝓘(ℝ, E) M).IsClosed :=
    (SmoothForm.isClosed_def _).mpr (by rw [← mem_closedForms 𝓘(ℝ, E)]; exact Submodule.zero_mem _)
  have h0_inv : (0 : SmoothTwoForm 𝓘(ℝ, E) M).Invariant
      (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
    SmoothTwoForm.invariant_iff.mpr fun x u v ↦ by
      rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]; rfl
  have h0_class : deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨0, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp h0_closed)⟩ =
      hσ.ricciClass := by
    rw [hric]; exact map_zero (deRhamCohomology.mk 𝓘(ℝ, E) 2)
  simpa only [isRicciFlat_iff] using
    hσ.yau_calabi_prescribed_ricciForm h0_closed h0_inv h0_class

/-- **Calabi–Yau Ricci-flat existence and uniqueness (`c₁(M) = 0`)**: on a compact connected
Hausdorff complex manifold `M` with a Kähler form `σ` satisfying `c₁(M) = 0` in `H²_dR(M, ℝ)`,
there exists a unique Ricci-flat Kähler form `τ` in the `i∂∂̄`-perturbation class of `σ`. -/
theorem yau_calabi_existsUnique_ricciFlat (hσ : σ.IsKahlerForm E)
    (hc1 : hσ.firstChernClass = 0) :
    ∃! τ : SmoothTwoForm 𝓘(ℝ, E) M,
      (∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, τ = σ.perturbedForm φ) ∧
        ∃ hτ : τ.IsKahlerForm E, IsRicciFlat hτ :=
  hσ.yau_calabi_existsUnique_ricciFlat_of_ricciClass_eq_zero
    (hσ.firstChernClass_eq_zero_iff_ricciClass_eq_zero.mp hc1)

/-- **Zero-mean Ricci-flat Kähler potential**: on a compact connected Hausdorff complex manifold
`M` of complex dimension `n ≥ 1` with a Kähler form `σ` satisfying `c₁(M) = 0`, there exists a
smooth Kähler potential `φ ∈ σ.kahlerPotentials` normalized to zero Monge–Ampère mean
`∫_M φ σ^n = 0` whose perturbed Kähler form `σ_φ` is Ricci-flat. -/
theorem yau_calabi_exists_zeroMean_ricciFlat_potential (hσ : σ.IsKahlerForm E)
    (hc1 : hσ.firstChernClass = 0) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) :
    ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ σ.kahlerPotentials ∧
        integralTopForm
          ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ φ (σ.wedgePow n)).1 = 0 ∧
        ∃ hτ : (σ.perturbedForm φ).IsKahlerForm E, IsRicciFlat hτ := by
  obtain ⟨τ, ⟨⟨φ₀, rfl⟩, ⟨hτ, hRF⟩⟩, _⟩ := hσ.yau_calabi_existsUnique_ricciFlat hc1
  have hφ₀ : φ₀ ∈ σ.kahlerPotentials := (hσ.isKahler_perturbedForm_iff φ₀).mp hτ
  obtain ⟨c, ⟨hφc, hint⟩, _⟩ := hσ.existsUnique_add_const_integral_eq_zero hn hn1 hφ₀
  refine ⟨φ₀ + ContMDiffMap.const c, hφc, hint, ?_⟩
  rw [SmoothTwoForm.perturbedForm_add_const]
  exact ⟨hτ, hRF⟩

/-- **Volume preservation of the Calabi–Yau Ricci-flat metric**: when `c₁(M) = 0`, the unique
Ricci-flat Kähler form `τ` in the `i∂∂̄`-perturbation class of `σ` has the same normalized total
Monge–Ampère volume `mongeAmpereTotalVolume` as `σ`. -/
theorem yau_calabi_ricciFlat_mongeAmpereTotalVolume_eq (hσ : σ.IsKahlerForm E)
    (hc1 : hσ.firstChernClass = 0) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    ∃! τ : SmoothTwoForm 𝓘(ℝ, E) M,
      (∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, τ = σ.perturbedForm φ) ∧
        (∃ hτ : τ.IsKahlerForm E, IsRicciFlat hτ) ∧
        τ.mongeAmpereTotalVolume hn = σ.mongeAmpereTotalVolume hn := by
  obtain ⟨τ, ⟨⟨φ, rfl⟩, ⟨hτ, hRF⟩⟩, huniq⟩ := hσ.yau_calabi_existsUnique_ricciFlat hc1
  refine ⟨σ.perturbedForm φ,
    ⟨⟨φ, rfl⟩, ⟨hτ, hRF⟩, hσ.mongeAmpereTotalVolume_perturbedForm_eq hn φ⟩,
    fun η ⟨hηφ, hηRF, _⟩ ↦ huniq η ⟨hηφ, hηRF⟩⟩

/-- **Vanishing scalar curvature of the Calabi–Yau Ricci-flat metric**: when `c₁(M) = 0`, the
unique Ricci-flat Kähler form `τ` in the `i∂∂̄`-perturbation class of `σ` has identically zero
Riemannian scalar curvature. -/
theorem yau_calabi_ricciFlat_scalarCurvature_eq_zero (hσ : σ.IsKahlerForm E)
    (hc1 : hσ.firstChernClass = 0) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    ∃! τ : SmoothTwoForm 𝓘(ℝ, E) M,
      (∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, τ = σ.perturbedForm φ) ∧
        ∃ hτ : τ.IsKahlerForm E, IsRicciFlat hτ ∧
          ∀ x : M, hτ.toContMDiffRiemannianMetric.scalarCurvature x = 0 := by
  dsimp only
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨τ, ⟨hφ, ⟨hτ, hRF⟩⟩, huniq⟩ := hσ.yau_calabi_existsUnique_ricciFlat hc1
  refine ⟨τ, ⟨hφ, ⟨hτ, hRF, fun x ↦ ?_⟩⟩,
    fun η ⟨hηφ, ⟨hη, hηRF, _⟩⟩ ↦ huniq η ⟨hηφ, ⟨hη, hηRF⟩⟩⟩
  simpa only [mul_zero] using
    ((isRicciFlat_iff_isKahlerEinstein_zero hτ).mp hRF).scalarCurvature_eq x

/-- **Uniqueness of Ricci-flat metrics in a Kähler class**: on a compact connected Hausdorff
complex manifold `M`, if `σ` is already Ricci-flat and `σ_φ = σ + i∂∂̄ φ` is also Ricci-flat, then
`σ_φ = σ`. -/
theorem yau_calabi_eq_of_isRicciFlat (hσ : σ.IsKahlerForm E) (hσ_rf : IsRicciFlat hσ)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {hτ : (σ.perturbedForm φ).IsKahlerForm E}
    (hτ_rf : IsRicciFlat hτ) :
    σ.perturbedForm φ = σ := by
  obtain ⟨η, _, huniq⟩ := hσ.yau_calabi_existsUnique_ricciFlat hσ_rf.firstChernClass_eq_zero
  exact (huniq (σ.perturbedForm φ) ⟨⟨φ, rfl⟩, ⟨hτ, hτ_rf⟩⟩).trans
    (huniq σ ⟨⟨0, (σ.perturbedForm_zero).symm⟩, ⟨hσ, hσ_rf⟩⟩).symm

/-- **Aubin–Yau existence and uniqueness for arbitrary negative Einstein constant `lam < 0`**:
if `[ρ_σ] = lam • [σ]` with `lam < 0`, there is a unique Kähler–Einstein form `τ` on `M` with
constant `lam`, realized as `σ.perturbedForm φ`, and its Riemannian scalar curvature is constantly
`dim_ℝ(E) * lam`. -/
theorem aubinYau_existsUnique_kahlerEinstein_of_neg (hσ : σ.IsKahlerForm E)
    {lam : ℝ} (hlam : lam < 0)
    (hσ_class : hσ.ricciClass = lam • deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    (∃! τ : SmoothTwoForm 𝓘(ℝ, E) M, ∃ hτ : τ.IsKahlerForm E, IsKahlerEinstein hτ lam) ∧
      ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        ∃ hτ : (σ.perturbedForm φ).IsKahlerForm E,
          IsKahlerEinstein hτ lam ∧
            ∀ x : M, hτ.toContMDiffRiemannianMetric.scalarCurvature x =
              (Module.finrank ℝ E : ℝ) * lam := by
  dsimp only
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  set c : ℝ := -lam
  have hc : 0 < c := neg_pos.mpr hlam
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hcl : c⁻¹ * lam = -1 := by
    rw [show lam = -c by simp [c], mul_neg, inv_mul_cancel₀ hc.ne']
  have hσ' : (c • σ).IsKahlerForm E := hσ.smul_of_pos hc
  have hσ'_class : hσ'.ricciClass = -(deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨c • σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ'.isClosed)⟩) := by
    rw [hσ.ricciClass_smul_of_pos hc, hσ_class]
    have hmk_smul : deRhamCohomology.mk 𝓘(ℝ, E) 2
        ⟨c • σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ'.isClosed)⟩ =
        c • deRhamCohomology.mk 𝓘(ℝ, E) 2
          ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩ := by
      rw [← map_smul]; rfl
    rw [hmk_smul, show c = -lam from rfl, neg_smul, _root_.neg_neg]
  obtain ⟨⟨τ', ⟨hτ', hKE'⟩, huniq'⟩, ⟨φ', hτφ', hKEφ'⟩⟩ :=
    hσ'.aubinYau_existsUnique_kahlerEinstein_neg_one hσ'_class
  have hke_iff : ∀ {η : SmoothTwoForm 𝓘(ℝ, E) M} (hη : η.IsKahlerForm E),
      IsKahlerEinstein hη lam ↔ IsKahlerEinstein (hη.smul_of_pos hc) (-1) := fun {η} hη ↦ by
    rw [← hcl]; exact (isKahlerEinstein_smul_of_pos hη hc lam).symm
  refine ⟨⟨c⁻¹ • τ', ⟨hτ'.smul_of_pos hcinv, ?_⟩, fun η ⟨hη, hKEη⟩ ↦ ?_⟩, ?_⟩
  · rw [hke_iff (hτ'.smul_of_pos hcinv)]
    have heq : c • (c⁻¹ • τ') = τ' := smul_inv_smul₀ hc.ne' τ'
    simpa only [heq] using hKE'
  · have hη' : c • η = τ' := huniq' (c • η) ⟨hη.smul_of_pos hc, (hke_iff hη).mp hKEη⟩
    calc η = c⁻¹ • (c • η) := (inv_smul_smul₀ hc.ne' η).symm
      _ = c⁻¹ • τ' := congrArg (c⁻¹ • ·) hη'
  · refine ⟨c⁻¹ • φ', ?_⟩
    have hpert : σ.perturbedForm (c⁻¹ • φ') = c⁻¹ • (c • σ).perturbedForm φ' := by
      rw [SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def, map_smul, smul_add,
        inv_smul_smul₀ hc.ne']
    have hτφ : (σ.perturbedForm (c⁻¹ • φ')).IsKahlerForm E := by
      rw [hpert]; exact hτφ'.smul_of_pos hcinv
    have hKEφ : IsKahlerEinstein hτφ lam := by
      rw [hke_iff hτφ]
      have heq : c • σ.perturbedForm (c⁻¹ • φ') = (c • σ).perturbedForm φ' := by
        rw [hpert, smul_inv_smul₀ hc.ne']
      simpa only [heq] using hKEφ'
    exact ⟨hτφ, hKEφ, fun x ↦ hKEφ.scalarCurvature_eq x⟩

/-- **Biholomorphic isometry rigidity of Aubin–Yau metrics**: every biholomorphism `Φ` of a compact
connected Hausdorff complex manifold `M` preserves any Kähler–Einstein form `τ` with negative
Einstein constant `lam < 0` (`Φ^* τ = τ`). -/
theorem aubinYau_kahlerEinstein_mpullback_eq {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {lam : ℝ} (hlam : lam < 0) (hKE : IsKahlerEinstein hτ lam)
    (Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff τ = τ := by
  obtain ⟨⟨η, _, huniq⟩, _⟩ :=
    hτ.aubinYau_existsUnique_kahlerEinstein_of_neg hlam hKE.ricciClass_eq
  exact (huniq _ ⟨hτ.mpullback_diffeomorph Φ, hKE.mpullback Φ⟩).trans
    (huniq τ ⟨hτ, hKE⟩).symm

/-- **Riemannian isometry rigidity of Aubin–Yau metrics**: every biholomorphism `Φ` of a compact
connected Hausdorff complex manifold `M` is a Riemannian isometry of the Kähler metric induced by
any negative-constant Kähler–Einstein form `τ`. -/
theorem aubinYau_kahlerEinstein_inner_mfderiv_eq {τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : τ.IsKahlerForm E)
    {lam : ℝ} (hlam : lam < 0) (hKE : IsKahlerEinstein hτ lam)
    (Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    hτ.toContMDiffRiemannianMetric.inner (Φ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v) =
      hτ.toContMDiffRiemannianMetric.inner x u v := by
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (Φ.contMDiff.mdifferentiable (by simp))
  rw [hτ.toContMDiffRiemannianMetric_inner, hτ.toContMDiffRiemannianMetric_inner,
    ← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v,
    ← SmoothForm.eval₂_mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff τ,
    hτ.aubinYau_kahlerEinstein_mpullback_eq hlam hKE Φ]

end CalabiYauMegatheorems
end SmoothTwoForm.IsKahler

/-! ### Part 4: Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples -/

section StandardAxiomsWitnesses

/-- **Base case 1 (Compact Ricci-flat torus)**: `GaussianComplexTorus = ℂ / (ℤ + ℤ i)` is a compact
connected Hausdorff complex manifold with vanishing first Chern class `c₁ = 0`, admitting the
flat Kähler form `gaussianTorusKahlerForm`, which is Ricci-flat (`IsRicciFlat`,
`IsKahlerEinstein 0`) with identically zero Riemannian scalar curvature. -/
theorem gaussianComplexTorus_calabiYau_witness :
    isKahler_gaussianTorusKahlerForm.firstChernClass = 0 ∧
      IsRicciFlat isKahler_gaussianTorusKahlerForm ∧
      IsKahlerEinstein isKahler_gaussianTorusKahlerForm 0 ∧
      ∀ x : GaussianComplexTorus,
        isKahler_gaussianTorusKahlerForm.toContMDiffRiemannianMetric.scalarCurvature x = 0 :=
  ⟨firstChernClass_gaussianTorusKahlerForm_eq_zero,
    isRicciFlat_gaussianTorusKahlerForm,
    isKahlerEinstein_gaussianTorusKahlerForm_zero,
    fun x ↦ by
      simpa only [mul_zero] using
        isKahlerEinstein_gaussianTorusKahlerForm_zero.scalarCurvature_eq x⟩

/-- **Base case 2 (Positive-`c₁` Fano Kähler–Einstein sphere)**: `OnePoint ℂ ≅ ℂℙ¹` admits both
the Fubini–Study form `OnePoint.fubiniStudyForm` (`λ = 4π`, scalar curvature `8π > 0`) and its
canonical Fano rescaling `4π • OnePoint.fubiniStudyForm` (`λ = 1`, scalar curvature `2 > 0`). -/
theorem onePoint_fano_kahlerEinstein_witness :
    IsKahlerEinstein OnePoint.isKahler_fubiniStudyForm (4 * Real.pi) ∧
      (∀ x : OnePoint ℂ,
        OnePoint.isKahler_fubiniStudyForm.toContMDiffRiemannianMetric.scalarCurvature x =
          8 * Real.pi) ∧
      IsKahlerEinstein (OnePoint.isKahler_fubiniStudyForm.smul_of_pos
        (by positivity : (0 : ℝ) < 4 * Real.pi)) 1 ∧
      (∀ x : OnePoint ℂ,
        (OnePoint.isKahler_fubiniStudyForm.smul_of_pos
          (by positivity : (0 : ℝ) < 4 * Real.pi)).toContMDiffRiemannianMetric.scalarCurvature
          x = 2) := by
  refine ⟨PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_fubiniStudyForm, fun x ↦ ?_,
    PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_canonicalFano, fun x ↦ ?_⟩
  · rw [PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_fubiniStudyForm.scalarCurvature_eq x,
      Complex.finrank_real_complex]
    norm_num; ring
  · rw [PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_canonicalFano.scalarCurvature_eq x,
      Complex.finrank_real_complex]
    norm_num

/-- **Sharpness 1 (`c₁(M) = 0` is sharp for Calabi–Yau)**: `OnePoint ℂ` is a compact connected
Hausdorff Kähler manifold whose first Chern class is nonzero (`firstChernClass ≠ 0`), and no
Kähler form on `OnePoint ℂ` is Ricci-flat. -/
theorem onePoint_firstChernClass_ne_zero_and_not_exists_ricciFlat :
    OnePoint.isKahler_fubiniStudyForm.firstChernClass ≠ 0 ∧
      ¬ ∃ (σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) (hσ : σ.IsKahlerForm ℂ), IsRicciFlat hσ :=
  ⟨PaperLib.Geometry.Complex.OnePoint.firstChernClass_fubiniStudyForm_ne_zero,
    fun ⟨_, hσ, hRF⟩ ↦ PaperLib.Geometry.Complex.OnePoint.not_isRicciFlat_of_isKahler hσ hRF⟩

/-- **Sharpness 2 (`c₁(M) < 0` is sharp for Aubin–Yau)**: neither `GaussianComplexTorus`
(`c₁ = 0`) nor `OnePoint ℂ` (`c₁ > 0`) admits any Kähler–Einstein form with negative Einstein
constant `lam < 0`. -/
theorem not_exists_kahlerEinstein_neg_gaussianComplexTorus_and_onePoint :
    (¬ ∃ (σ : SmoothTwoForm 𝓘(ℝ, ℂ) GaussianComplexTorus) (hσ : σ.IsKahlerForm ℂ) (lam : ℝ),
      lam < 0 ∧ IsKahlerEinstein hσ lam) ∧
    (¬ ∃ (σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) (hσ : σ.IsKahlerForm ℂ) (lam : ℝ),
      lam < 0 ∧ IsKahlerEinstein hσ lam) :=
  ⟨fun ⟨_, hσ, _, hlam, hKE⟩ ↦
      not_isKahlerEinstein_gaussianComplexTorus_of_ne_zero hσ hlam.ne hKE,
    fun ⟨_, hσ, _, hlam, hKE⟩ ↦
      PaperLib.Geometry.Complex.OnePoint.not_isKahlerEinstein_of_nonpos hσ hlam.le hKE⟩

/-- The standard Euclidean Kähler form `dx ∧ dy` on `ℂ` is Ricci-flat (in Lean with standard
axioms). -/
theorem isRicciFlat_complexPlaneKahlerForm : IsRicciFlat isKahler_complexPlaneKahlerForm := by
  rw [isRicciFlat_iff,
    SmoothTwoForm.IsKahler.ricciForm_eq_zero_iff_ricciTensor_eq_zero]
  let g := isKahler_complexPlaneKahlerForm.toContMDiffRiemannianMetric
  have : T2Space (WithMetric g) := (WithMetric.homeomorph g).isEmbedding.t2Space
  have hinner (z : ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ) z) : g.inner z u v = ⟪u, v⟫ := by
    let u' : ℂ := u; let v' : ℂ := v
    trans (u'.re * (Complex.I * v').im - u'.im * (Complex.I * v').re)
    · rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
        show SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v =
          (Complex.I • v' : TangentSpace 𝓘(ℝ, ℂ) z) from
            SmoothAlmostComplexStructure.ofComplexManifold_apply z v']
      exact complexPlaneKahlerForm_eval₂ z u' (Complex.I * v')
    · change _ = ⟪u', v'⟫
      simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im]; ring
  have hisom₁ : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (WithMetric.ofWithMetric : WithMetric g → ℂ) :=
    { contMDiff := WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun y ↦ by
        rw [← WithMetric.coe_diffeomorph (g := g) ∞]
        exact (WithMetric.diffeomorph g ∞).isLocalDiffeomorph.isInvertible_mfderiv (by simp) y
      inner_mfderiv := fun y a b ↦ by
        rw [WithMetric.inner_def]
        exact (hinner y.ofWithMetric _ _).symm }
  have hWM (y : WithMetric g) (a b : TangentSpace 𝓘(ℝ, ℂ) y) :
      (leviCivitaConnection 𝓘(ℝ, ℂ) (WithMetric g)).ricciTensor y a b = 0 := by
    have hric := hisom₁.ricciTensor_mfderiv y a b
    rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space,
      LinearMap.zero_apply, LinearMap.zero_apply] at hric
    exact hric.symm
  intro z; ext u v
  rw [SmoothTwoForm.IsKahler.ricciTensor_eq_leviCivitaConnection]
  let _ : RiemannianBundle (fun y : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun y : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hisom₂ : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (WithMetric.toWithMetric g : ℂ → WithMetric g) :=
    { contMDiff := by
        rw [← WithMetric.coe_diffeomorph_symm (g := g) ∞]
        exact (WithMetric.diffeomorph g ∞).symm.contMDiff
      isInvertible_mfderiv := fun y ↦ by
        rw [← WithMetric.coe_diffeomorph_symm (g := g) ∞]
        exact (WithMetric.diffeomorph g ∞).symm.isLocalDiffeomorph.isInvertible_mfderiv (by simp) y
      inner_mfderiv := fun y a b ↦ by
        rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
          WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]; rfl }
  exact (hisom₂.ricciTensor_mfderiv z u v).symm.trans (hWM _ _ _)

/-- On `ℂ`, `i ∂ ∂bar (-|z|²) = -2 (dx ∧ dy)`. -/
theorem realIDelDelBar_complexPlaneNegNormSq :
    realIDelDelBar ℂ complexPlaneNegNormSq = (-2 : ℝ) • complexPlaneKahlerForm := by
  have hφ_fn : (complexPlaneNegNormSq : ℂ → ℝ) = fun y ↦ -(y.re * y.re + y.im * y.im) :=
    funext complexPlaneNegNormSq_apply
  have hη (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
      (realHalfDC ℂ complexPlaneNegNormSq).1 z ![v] =
        z.im * (NormedSpace.fromTangentSpace z v).re -
          z.re * (NormedSpace.fromTangentSpace z v).im := by
    rw [realHalfDC_apply, mvfderiv_eq_fderiv_apply, hφ_fn]
    have hvI : (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v : ℂ) =
        Complex.I * NormedSpace.fromTangentSpace z v :=
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) z _).symm.trans
        ((NormedSpace.fromTangentSpace_apply z _).trans
          ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) z v).trans
            (smul_eq_mul Complex.I (NormedSpace.fromTangentSpace z v))))
    have hd1 : HasFDerivAt (fun y : ℂ ↦ -(y.re * y.re + y.im * y.im))
        (-((z.re • Complex.reCLM + z.re • Complex.reCLM) +
          (z.im • Complex.imCLM + z.im • Complex.imCLM))) z :=
      (((Complex.reCLM.hasFDerivAt (x := z)).fun_mul (Complex.reCLM.hasFDerivAt (x := z))).add
        ((Complex.imCLM.hasFDerivAt (x := z)).fun_mul (Complex.imCLM.hasFDerivAt (x := z)))).neg
    rw [hvI, hd1.fderiv]
    simp only [neg_apply, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]; ring
  let Θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := (realHalfDC ℂ complexPlaneNegNormSq).1
  have hdΘ : Differentiable ℝ Θ :=
    (isSmoothForm_modelSpace_iff.1 (realHalfDC ℂ complexPlaneNegNormSq).isSmoothForm).differentiable
      (by simp)
  have hcoord (u y : ℂ) : Θ y (fun _ ↦ u) = y.im * u.re - y.re * u.im := by
    have hv : (fun _ : Fin 1 ↦ (u : TangentSpace 𝓘(ℝ, ℂ) y)) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u] := by
      ext i; fin_cases i; exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) y u).symm
    change (realHalfDC ℂ complexPlaneNegNormSq).1 y (fun _ ↦ u) = _
    rw [hv, hη, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply]
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar, SmoothForm.eval₂_smul, smul_eq_mul,
    complexPlaneKahlerForm_eval₂]
  let u' : ℂ := NormedSpace.fromTangentSpace z u
  let v' : ℂ := NormedSpace.fromTangentSpace z v
  have huv : ![u, v] = (![u', v'] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) z) := by
    ext i; fin_cases i <;> rfl
  rw [huv]
  refine ((congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![u', v'])
    (mextDeriv_eq_extDeriv (realHalfDC ℂ complexPlaneNegNormSq).1 z)).trans
    (extDeriv_apply_pair_of_differentiableAt (hdΘ z) u' v')).trans ?_
  have h1 : (fun y : ℂ ↦ Θ y fun _ ↦ v') =
      v'.re • Complex.imCLM - v'.im • Complex.reCLM := by
    funext y; simp [hcoord]; ring
  have h2 : (fun y : ℂ ↦ Θ y fun _ ↦ u') =
      u'.re • Complex.imCLM - u'.im • Complex.reCLM := by
    funext y; simp [hcoord]; ring
  rw [h1, h2, ((Complex.imCLM.hasFDerivAt (x := z)).const_smul v'.re |>.sub
      ((Complex.reCLM.hasFDerivAt (x := z)).const_smul v'.im)).fderiv,
    ((Complex.imCLM.hasFDerivAt (x := z)).const_smul u'.re |>.sub
      ((Complex.reCLM.hasFDerivAt (x := z)).const_smul u'.im)).fderiv]
  simp only [sub_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]; ring

/-- Perturbing `complexPlaneKahlerForm` by `φ = -(1/2) • complexPlaneNegNormSq` (i.e.
`z ↦ (1/2) |z|²`) doubles the Kähler form: `ω_φ = 2 • ω`. -/
theorem complexPlaneKahlerForm_perturbedForm_neg_half_negNormSq :
    complexPlaneKahlerForm.perturbedForm ((-(2⁻¹ : ℝ)) • complexPlaneNegNormSq) =
      (2 : ℝ) • complexPlaneKahlerForm := by
  rw [SmoothTwoForm.perturbedForm_def, map_smul, realIDelDelBar_complexPlaneNegNormSq, smul_smul]
  norm_num
  module

/-- **Sharpness 3 (Compactness is sharp for uniqueness in Yau's Calabi conjecture)**: on the
non-compact connected complex manifold `ℂ`, the explicit smooth potential
`φ = -(1/2) • complexPlaneNegNormSq` produces a second Ricci-flat Kähler form
`2 • complexPlaneKahlerForm ≠ complexPlaneKahlerForm` in the same `i∂∂̄`-perturbation class. -/
theorem complexPlane_noncompact_not_unique_ricciFlat :
    ¬ CompactSpace ℂ ∧
      IsRicciFlat isKahler_complexPlaneKahlerForm ∧
      ∃ φ : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯,
        complexPlaneKahlerForm.perturbedForm φ = (2 : ℝ) • complexPlaneKahlerForm ∧
        (2 : ℝ) • complexPlaneKahlerForm ≠ complexPlaneKahlerForm ∧
        ∃ hτ : (complexPlaneKahlerForm.perturbedForm φ).IsKahlerForm ℂ, IsRicciFlat hτ := by
  refine ⟨not_compactSpace_iff.mpr inferInstance, isRicciFlat_complexPlaneKahlerForm,
    (-(2⁻¹ : ℝ)) • complexPlaneNegNormSq,
    complexPlaneKahlerForm_perturbedForm_neg_half_negNormSq, ?_, ?_⟩
  · intro heq
    have hpt := congrArg (fun α : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ ↦
      α.eval₂ (0 : ℂ) ((NormedSpace.fromTangentSpace (0 : ℂ)).symm 1)
        ((NormedSpace.fromTangentSpace (0 : ℂ)).symm Complex.I)) heq
    rw [SmoothForm.eval₂_smul, smul_eq_mul, complexPlaneKahlerForm_eval₂,
      (NormedSpace.fromTangentSpace (0 : ℂ)).apply_symm_apply,
      (NormedSpace.fromTangentSpace (0 : ℂ)).apply_symm_apply] at hpt
    simp at hpt
  · rw [complexPlaneKahlerForm_perturbedForm_neg_half_negNormSq]
    exact ⟨isKahler_complexPlaneKahlerForm.smul_of_pos (by norm_num : (0 : ℝ) < 2),
      (isRicciFlat_smul_of_pos isKahler_complexPlaneKahlerForm
        (by norm_num : (0 : ℝ) < 2)).mpr isRicciFlat_complexPlaneKahlerForm⟩

end StandardAxiomsWitnesses

end TauCeti

end
