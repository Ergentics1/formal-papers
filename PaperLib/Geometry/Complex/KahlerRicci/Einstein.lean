/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic

/-!
# Kähler–Einstein and Ricci-Flat Metrics

Definitions and structural properties (under standard Lean axioms) of Kähler–Einstein and
Ricci-flat Kähler forms on Hausdorff complex manifolds in
`PaperLib.Geometry.Complex.KahlerRicci.Einstein`.

## Main definitions

- `PaperLib.Geometry.Complex.IsKahlerEinstein`: a Kähler form `σ` with `ρ_σ = lam • σ`.
- `PaperLib.Geometry.Complex.IsRicciFlat`: a Kähler form `σ` with `ρ_σ = 0`.

## Main results

- `PaperLib.Geometry.Complex.isRicciFlat_iff_isKahlerEinstein_zero`: Ricci-flatness is
  equivalent to Kähler–Einstein with constant `0`.
- `PaperLib.Geometry.Complex.isKahlerEinstein_iff_ricciTensor_eq`: pointwise tensor
  characterization `Ric_σ(u, v) = lam * g_σ(u, v)`.
- `PaperLib.Geometry.Complex.isKahlerEinstein_smul_of_pos`,
  `PaperLib.Geometry.Complex.isRicciFlat_smul_of_pos`: positive constant rescaling laws.
- `PaperLib.Geometry.Complex.IsKahlerEinstein.ricciClass_eq`,
  `PaperLib.Geometry.Complex.IsRicciFlat.firstChernClass_eq_zero`: de Rham cohomology class
  identities.
- `PaperLib.Geometry.Complex.IsKahlerEinstein.mpullback`: biholomorphic pullback invariance.
- `PaperLib.Geometry.Complex.IsKahlerEinstein.scalarCurvature_eq`: constant scalar curvature
  `dim_ℝ(E) * lam`.

## References

- A. L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) **10**,
  Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-540-74311-8.
- G. Tian, *Canonical Metrics in Kähler Geometry*, Lectures in Mathematics ETH Zürich,
  Birkhäuser, Basel, 2000, doi:10.1007/978-3-0348-8389-4.
- G. Székelyhidi, *An Introduction to Extremal Kähler Metrics*, Graduate Studies in Mathematics
  **152**, American Mathematical Society, Providence, RI, 2014, doi:10.1090/gsm/152.
-/

public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative MeasureTheory TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Complex

section KahlerEinstein

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- A Kähler form `σ` is **Kähler–Einstein** with constant `lam : ℝ` if `ρ_σ = lam • σ`. -/
def IsKahlerEinstein (hσ : σ.IsKahlerForm E) (lam : ℝ) : Prop := hσ.ricciForm = lam • σ

/-- Definitional unfolding of `PaperLib.Geometry.Complex.IsKahlerEinstein`. -/
theorem isKahlerEinstein_def (hσ : σ.IsKahlerForm E) (lam : ℝ) :
    IsKahlerEinstein hσ lam = (hσ.ricciForm = lam • σ) := (rfl)

/-- Characterization of `PaperLib.Geometry.Complex.IsKahlerEinstein`. -/
@[simp, grind =]
theorem isKahlerEinstein_iff (hσ : σ.IsKahlerForm E) (lam : ℝ) :
    IsKahlerEinstein hσ lam ↔ hσ.ricciForm = lam • σ := Iff.rfl

/-- A Kähler form `σ` is **Ricci-flat** if its Ricci form vanishes (`ρ_σ = 0`). -/
def IsRicciFlat (hσ : σ.IsKahlerForm E) : Prop := hσ.ricciForm = 0

/-- Definitional unfolding of `PaperLib.Geometry.Complex.IsRicciFlat`. -/
theorem isRicciFlat_def (hσ : σ.IsKahlerForm E) : IsRicciFlat hσ = (hσ.ricciForm = 0) := (rfl)

/-- Characterization of `PaperLib.Geometry.Complex.IsRicciFlat`. -/
@[simp, grind =]
theorem isRicciFlat_iff (hσ : σ.IsKahlerForm E) : IsRicciFlat hσ ↔ hσ.ricciForm = 0 := Iff.rfl

/-- A Kähler form is Ricci-flat if and only if it is Kähler–Einstein with constant `0`. -/
theorem isRicciFlat_iff_isKahlerEinstein_zero (hσ : σ.IsKahlerForm E) :
    IsRicciFlat hσ ↔ IsKahlerEinstein hσ 0 := by simp [IsRicciFlat, IsKahlerEinstein]

/-- Pointwise tensor characterization:
`ρ_σ = lam • σ ↔ ∀ x u v, Ric_σ(u, v) = lam * g_σ(u, v)`. -/
theorem isKahlerEinstein_iff_ricciTensor_eq (hσ : σ.IsKahlerForm E) (lam : ℝ) :
    IsKahlerEinstein hσ lam ↔
      ∀ x u v, hσ.ricciTensor x u v = lam * hσ.toContMDiffRiemannianMetric.inner x u v := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  refine ⟨fun hKE x u v ↦ ?_, fun hR ↦ SmoothBundleForm.ext_eval₂ fun x u v ↦ by
    rw [hσ.ricciForm_eval₂, SmoothForm.eval₂_smul, smul_eq_mul, hR,
      hσ.toContMDiffRiemannianMetric_inner, SmoothTwoForm.invariant_iff.mp hσ.invariant x u v]⟩
  have h := congrArg (fun α : SmoothTwoForm 𝓘(ℝ, E) M ↦ α.eval₂ x u (J x v)) hKE
  rw [hσ.ricciForm_eval₂, SmoothForm.eval₂_smul, smul_eq_mul,
    ← hσ.toContMDiffRiemannianMetric_inner] at h
  linarith [hσ.ricciTensor_apply_apply x u v]

/-- Positive rescaling transforms Kähler–Einstein constant `lam` to `c⁻¹ * lam`. -/
theorem isKahlerEinstein_smul_of_pos (hσ : σ.IsKahlerForm E) {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    IsKahlerEinstein (hσ.smul_of_pos hc) (c⁻¹ * lam) ↔ IsKahlerEinstein hσ lam := by
  rw [isKahlerEinstein_iff, isKahlerEinstein_iff, hσ.ricciForm_smul_of_pos hc, smul_smul,
    mul_comm c⁻¹ lam, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Positive rescaling preserves and reflects Ricci-flatness. -/
theorem isRicciFlat_smul_of_pos (hσ : σ.IsKahlerForm E) {c : ℝ} (hc : 0 < c) :
    IsRicciFlat (hσ.smul_of_pos hc) ↔ IsRicciFlat hσ := by
  rw [isRicciFlat_iff, isRicciFlat_iff, hσ.ricciForm_smul_of_pos hc]

/-- For a Kähler–Einstein metric `ρ_σ = lam • σ`, the Ricci cohomology class is `lam • [σ]`. -/
theorem IsKahlerEinstein.ricciClass_eq {hσ : σ.IsKahlerForm E} {lam : ℝ}
    (hKE : IsKahlerEinstein hσ lam) :
    hσ.ricciClass = lam • deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩ := by
  rw [SmoothTwoForm.IsKahler.ricciClass_def, ← map_smul]; congr 1; ext1; exact hKE

/-- A Ricci-flat Kähler metric has vanishing first Chern class in de Rham cohomology. -/
theorem IsRicciFlat.firstChernClass_eq_zero {hσ : σ.IsKahlerForm E} (hRF : IsRicciFlat hσ) :
    hσ.firstChernClass = 0 := by
  rw [SmoothTwoForm.IsKahler.firstChernClass_def,
    ((isRicciFlat_iff_isKahlerEinstein_zero hσ).mp hRF).ricciClass_eq, zero_smul, smul_zero]

/-- Biholomorphic pullback preserves the Kähler–Einstein property with the same constant. -/
theorem IsKahlerEinstein.mpullback {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [FiniteDimensional ℂ E'] [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    [T2Space N] {τ : SmoothTwoForm 𝓘(ℝ, E') N} {hτ : τ.IsKahlerForm E'} {lam : ℝ}
    (hKE : IsKahlerEinstein hτ lam) (Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) :
    IsKahlerEinstein (hτ.mpullback_diffeomorph Φ) lam := by
  rw [isKahlerEinstein_iff, hτ.ricciForm_mpullback Φ, hKE, SmoothForm.mpullback_smul]

/-- A Kähler–Einstein metric with constant `lam` has constant scalar curvature
`dim_ℝ(E) * lam`. -/
theorem IsKahlerEinstein.scalarCurvature_eq {hσ : σ.IsKahlerForm E} {lam : ℝ}
    (hKE : IsKahlerEinstein hσ lam) (x : M) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    hσ.toContMDiffRiemannianMetric.scalarCurvature x = (Module.finrank ℝ E : ℝ) * lam := by
  dsimp only; have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [g.scalarCurvature_def]
  have hRic : (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x =
      lam • innerₗ (TangentSpace 𝓘(ℝ, E) x) := by
    ext u v; rw [LinearMap.smul_apply, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
      ← hσ.ricciTensor_eq_leviCivitaConnection x u v,
      (isKahlerEinstein_iff_ricciTensor_eq hσ lam).mp hKE x u v]; rfl
  simpa only [TauCeti.finrank_tangentSpace] using
    (leviCivitaConnection 𝓘(ℝ, E) M).scalarCurvature_eq_of_ricciTensor_eq_smul_inner x lam hRic

end KahlerEinstein

end PaperLib.Geometry.Complex

end
