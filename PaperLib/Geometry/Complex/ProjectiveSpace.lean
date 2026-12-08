/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Automorphism
public import PaperLib.Geometry.Complex.KahlerPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerDDbar
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Global Fubini–Study Kähler Geometry of Complex Projective Space

Global Fubini–Study Kähler form, Riemannian metric, and transitive $\mathrm{U}(d + 1)$
biholomorphic isometries on complex projective space `ℙ ℂ (Fin (d + 1) → ℂ)`
(see `PaperLib.Geometry.Complex.ProjectiveSpaceCurvature` for constant holomorphic sectional
curvature, the Kähler–Einstein identity, and explicit first Laplace–Beltrami eigenfunctions):

1. **Global Fubini–Study Kähler form and Riemannian metric** (`\label{def:cpn-fubini-study}`):
   `TauCeti.fsR2`, `TauCeti.fsHinner`, `TauCeti.fsHerm`, `TauCeti.fsMetric`,
   `TauCeti.fubiniStudyKahlerForm`, `TauCeti.isKahler_fubiniStudyKahlerForm`,
   `TauCeti.fubiniStudyMetric`, `TauCeti.isKahlerStructure_fubiniStudy`,
   `TauCeti.fubiniStudyOrientation`.
2. **Transitive $\mathrm{U}(d + 1)$ biholomorphic Riemannian isometries**
   (`\label{prop:cpn-unitary-isometry}`):
   `TauCeti.unitaryBiholomorph`, `TauCeti.mpullback_unitaryBiholomorph_fubiniStudyKahlerForm`,
   `TauCeti.exists_unitaryAction_eq`, `TauCeti.unitaryAction_isRiemannianIsometry`,
   `TauCeti.unitaryRiemannianIsometry`.

## Main declarations

- `TauCeti.fsR2`, `TauCeti.fsHinner`, `TauCeti.fsHerm`, `TauCeti.fsMetric`: standard affine
  Fubini–Study conformal denominator, Hermitian pairing, Hermitian form, and real metric form.
- `TauCeti.fubiniStudyKahlerForm`, `TauCeti.isKahler_fubiniStudyKahlerForm`,
  `TauCeti.fubiniStudyMetric`, `TauCeti.isKahlerStructure_fubiniStudy`,
  `TauCeti.fubiniStudyOrientation`.
- `TauCeti.fubiniStudyBasepoint`, `TauCeti.unitaryBiholomorph`, `TauCeti.exists_unitaryAction_eq`,
  `TauCeti.unitaryRiemannianIsometry`, `TauCeti.unitaryAction_isRiemannianIsometry`.
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Finset Function Matrix MeasureTheory Module
open Projectivization Set Topology VectorField
open scoped ContDiff ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix MatrixGroups TauCeti.ComplexManifold

namespace TauCeti
open SmoothAlmostComplexStructure

/-! ### Part 1: Affine Fubini–Study Hermitian and Riemannian Forms -/

section AffineForms

/-- The inhomogeneous Fubini–Study conformal denominator `1 + ∑ j, ‖z j‖ ^ 2` on
`Fin d → ℂ`. -/
def fsR2 {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  1 + ∑ j : Fin d, ‖z j‖ ^ 2

/-- Definitional unfolding of `TauCeti.fsR2`. -/
theorem fsR2_def {d : ℕ} (z : Fin d → ℂ) : fsR2 z = 1 + ∑ j : Fin d, ‖z j‖ ^ 2 := rfl

/-- At the origin `0`, `fsR2 0 = 1`. -/
@[simp, grind =]
theorem fsR2_zero {d : ℕ} : fsR2 (0 : Fin d → ℂ) = 1 := by simp [fsR2_def]

/-- Lower bound `1 ≤ fsR2 z` on the Fubini–Study denominator. -/
theorem one_le_fsR2 {d : ℕ} (z : Fin d → ℂ) : 1 ≤ fsR2 z := by
  rw [fsR2_def]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖z j‖]

/-- Strict positivity `0 < fsR2 z` of the Fubini–Study denominator. -/
theorem fsR2_pos {d : ℕ} (z : Fin d → ℂ) : 0 < fsR2 z :=
  lt_of_lt_of_le zero_lt_one (one_le_fsR2 z)

/-- Nonvanishing `fsR2 z ≠ 0` of the Fubini–Study denominator. -/
theorem fsR2_ne_zero {d : ℕ} (z : Fin d → ℂ) : fsR2 z ≠ 0 := (fsR2_pos z).ne'

/-- Standard $\mathbb{C}$-linear-in-first, conjugate-linear-in-second Hermitian pairing
`∑ j, u j * conj (v j)` on `Fin d → ℂ`. -/
def fsHinner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ j : Fin d, u j * conj (v j)

/-- Definitional unfolding of `TauCeti.fsHinner`. -/
theorem fsHinner_def {d : ℕ} (u v : Fin d → ℂ) :
    fsHinner u v = ∑ j : Fin d, u j * conj (v j) := rfl

@[simp, grind =]
theorem fsHinner_zero_left {d : ℕ} (v : Fin d → ℂ) : fsHinner 0 v = 0 := by
  simp [fsHinner_def]

@[simp, grind =]
theorem fsHinner_zero_right {d : ℕ} (u : Fin d → ℂ) : fsHinner u 0 = 0 := by
  simp [fsHinner_def]

theorem conj_fsHinner {d : ℕ} (u v : Fin d → ℂ) : conj (fsHinner u v) = fsHinner v u := by
  simp only [fsHinner_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    mul_comm]

theorem fsHinner_add_left {d : ℕ} (u₁ u₂ v : Fin d → ℂ) :
    fsHinner (u₁ + u₂) v = fsHinner u₁ v + fsHinner u₂ v := by
  simp only [fsHinner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem fsHinner_add_right {d : ℕ} (u v₁ v₂ : Fin d → ℂ) :
    fsHinner u (v₁ + v₂) = fsHinner u v₁ + fsHinner u v₂ := by
  simp only [fsHinner_def, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem fsHinner_smul_left {d : ℕ} (c : ℂ) (u v : Fin d → ℂ) :
    fsHinner (c • u) v = c * fsHinner u v := by
  simp only [fsHinner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem fsHinner_smul_right {d : ℕ} (u : Fin d → ℂ) (c : ℂ) (v : Fin d → ℂ) :
    fsHinner u (c • v) = conj c * fsHinner u v := by
  simp only [fsHinner_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem fsHinner_self_eq_sum_norm_sq {d : ℕ} (u : Fin d → ℂ) :
    fsHinner u u = ((∑ j : Fin d, ‖u j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [fsHinner_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

/-- The affine Fubini–Study Hermitian form normalized to constant holomorphic sectional curvature
$2$: `fsHerm z u v = 2 * (fsHinner u v / fsR2 z - fsHinner u z * fsHinner z v / (fsR2 z) ^ 2)`. -/
def fsHerm {d : ℕ} (z u v : Fin d → ℂ) : ℂ :=
  2 * (fsHinner u v / (fsR2 z : ℂ) - fsHinner u z * fsHinner z v / (fsR2 z : ℂ) ^ 2)

/-- Definitional unfolding of `TauCeti.fsHerm`. -/
theorem fsHerm_def {d : ℕ} (z u v : Fin d → ℂ) :
    fsHerm z u v =
      2 * (fsHinner u v / (fsR2 z : ℂ) - fsHinner u z * fsHinner z v / (fsR2 z : ℂ) ^ 2) := rfl

@[simp, grind =]
theorem fsHerm_zero {d : ℕ} (u v : Fin d → ℂ) : fsHerm 0 u v = 2 * fsHinner u v := by
  simp [fsHerm_def]

theorem conj_fsHerm {d : ℕ} (z u v : Fin d → ℂ) : conj (fsHerm z u v) = fsHerm z v u := by
  simp only [fsHerm_def, map_mul, map_ofNat, map_sub, map_div₀, map_pow, Complex.conj_ofReal,
    conj_fsHinner]
  ring

theorem fsHerm_add_left {d : ℕ} (z u₁ u₂ v : Fin d → ℂ) :
    fsHerm z (u₁ + u₂) v = fsHerm z u₁ v + fsHerm z u₂ v := by
  simp only [fsHerm_def, fsHinner_add_left]; ring

theorem fsHerm_add_right {d : ℕ} (z u v₁ v₂ : Fin d → ℂ) :
    fsHerm z u (v₁ + v₂) = fsHerm z u v₁ + fsHerm z u v₂ := by
  simp only [fsHerm_def, fsHinner_add_right]; ring

theorem fsHerm_smul_left {d : ℕ} (z : Fin d → ℂ) (c : ℂ) (u v : Fin d → ℂ) :
    fsHerm z (c • u) v = c * fsHerm z u v := by
  simp only [fsHerm_def, fsHinner_smul_left]; ring

theorem fsHerm_smul_right {d : ℕ} (z u : Fin d → ℂ) (c : ℂ) (v : Fin d → ℂ) :
    fsHerm z u (c • v) = conj c * fsHerm z u v := by
  simp only [fsHerm_def, fsHinner_smul_right]; ring

/-- Real Fubini–Study inner product `fsMetric z u v = (fsHerm z u v).re` in affine coordinates. -/
def fsMetric {d : ℕ} (z u v : Fin d → ℂ) : ℝ :=
  (fsHerm z u v).re

/-- Definitional unfolding of `TauCeti.fsMetric`. -/
theorem fsMetric_def {d : ℕ} (z u v : Fin d → ℂ) : fsMetric z u v = (fsHerm z u v).re := rfl

@[simp, grind =]
theorem fsMetric_zero {d : ℕ} (u v : Fin d → ℂ) :
    fsMetric 0 u v = 2 * (fsHinner u v).re := by
  simp [fsMetric_def]

theorem fsMetric_symm {d : ℕ} (z u v : Fin d → ℂ) : fsMetric z u v = fsMetric z v u := by
  rw [fsMetric_def, ← conj_fsHerm z v u, Complex.conj_re, fsMetric_def]

/-- Coercivity lower bound `(2 / (fsR2 z) ^ 2) * ∑ j, ‖u j‖ ^ 2 ≤ fsMetric z u u`. -/
theorem fsMetric_self_ge {d : ℕ} (z u : Fin d → ℂ) :
    2 / (fsR2 z) ^ 2 * (∑ j : Fin d, ‖u j‖ ^ 2) ≤ fsMetric z u u := by
  have hr : 0 < fsR2 z := fsR2_pos z
  have hr_ne : fsR2 z ≠ 0 := hr.ne'
  have hcs : Complex.normSq (fsHinner u z) ≤
      (∑ j : Fin d, ‖u j‖ ^ 2) * (∑ j : Fin d, ‖z j‖ ^ 2) := by
    have hnn : 0 ≤ ∑ j : Fin d, ‖u j * conj (z j)‖ :=
      Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    calc Complex.normSq (fsHinner u z)
        = ‖∑ j : Fin d, u j * conj (z j)‖ ^ 2 := Complex.normSq_eq_norm_sq _
      _ ≤ (∑ j : Fin d, ‖u j * conj (z j)‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (∑ j, u j * conj (z j))]) (norm_sum_le _ _)
      _ = (∑ j : Fin d, ‖u j‖ * ‖z j‖) ^ 2 := by simp
      _ ≤ (∑ j : Fin d, ‖u j‖ ^ 2) * (∑ j : Fin d, ‖z j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖u j‖) (fun j ↦ ‖z j‖)
  have hre : fsMetric z u u =
      2 * ((∑ j : Fin d, ‖u j‖ ^ 2) / fsR2 z -
        Complex.normSq (fsHinner u z) / (fsR2 z) ^ 2) := by
    have hprod : fsHinner u z * fsHinner z u = (Complex.normSq (fsHinner u z) : ℂ) := by
      rw [← conj_fsHinner u z, Complex.mul_conj]
    rw [fsMetric_def, fsHerm_def, fsHinner_self_eq_sum_norm_sq, hprod, ← Complex.ofReal_pow]
    norm_cast
  rw [hre]
  have hnum : ∑ j : Fin d, ‖u j‖ ^ 2 ≤
      (∑ j : Fin d, ‖u j‖ ^ 2) * fsR2 z - Complex.normSq (fsHinner u z) := by
    rw [fsR2_def]; linarith
  have hdiv : (∑ j : Fin d, ‖u j‖ ^ 2) / (fsR2 z) ^ 2 ≤
      (∑ j : Fin d, ‖u j‖ ^ 2) / fsR2 z - Complex.normSq (fsHinner u z) / (fsR2 z) ^ 2 := by
    have hrew : (∑ j : Fin d, ‖u j‖ ^ 2) / fsR2 z -
        Complex.normSq (fsHinner u z) / (fsR2 z) ^ 2 =
        ((∑ j : Fin d, ‖u j‖ ^ 2) * fsR2 z -
          Complex.normSq (fsHinner u z)) / (fsR2 z) ^ 2 := by
      field_simp [hr_ne]
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)
  linarith [show 2 * ((∑ j : Fin d, ‖u j‖ ^ 2) / (fsR2 z) ^ 2) =
    2 / (fsR2 z) ^ 2 * ∑ j : Fin d, ‖u j‖ ^ 2 by ring]

/-! ### Part 2: Global KKS Pullback Construction of `fubiniStudyKahlerForm` -/

/-- A real-valued function on `ℙ ℂ (Fin (d + 1) → ℂ)` given on nonzero homogeneous vectors
by a real-`C^r` function `F` is `C^r` on the underlying real manifold. -/
theorem contMDiff_real_of_contDiffOn_mk {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℙ ℂ (Fin (d + 1) → ℂ) → E} {F : (Fin (d + 1) → ℂ) → E}
    {r : ℕ∞ω} (hF : ContDiffOn ℝ r F {v | v ≠ 0})
    (hf : ∀ v (hv : v ≠ 0), f (Projectivization.mk ℂ v hv) = F v) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) r f := by
  intro x
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen x
  have hins : ContDiff ℝ r fun z : Fin d → ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) i 1 z :=
    (contDiff_const (c := (1 : ℂ))).finInsertNth (𝕜 := ℝ) (F := fun _ ↦ ℂ) i contDiff_id
  have hG : ContDiff ℝ r fun z : Fin d → ℂ ↦
      F (Fin.insertNth (α := fun _ ↦ ℂ) i 1 z) :=
    hF.comp_contDiff hins fun z ↦ Fin.insertNth_one_ne_zero i z
  have hchart : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) r (affineChart i)
      (affineOpen (K := ℂ) i) := by
    simpa using (contMDiffOn_affineChart (𝕜 := ℂ) i r).restrictScalars ℝ
  refine ((hG.contMDiff.comp_contMDiffOn hchart).congr fun y hy ↦ ?_)
    |>.contMDiffAt ((isOpen_affineOpen i).mem_nhds hi)
  obtain ⟨z, rfl⟩ : ∃ z, (affineChart i).symm z = y :=
    ⟨_, (affineChart i).left_inv (by simpa using hy)⟩
  rw [Function.comp_apply, (affineChart i).right_inv (by simp), affineChart_symm_apply, hf]

/-- Entry-flattened rank-one Hermitian projector
`p ↦ fun (a, b) ↦ hermitianProjector p a b` into `Fin (d + 1) × Fin (d + 1) → ℂ`. -/
def projectorFlat (d : ℕ) (p : ℙ ℂ (Fin (d + 1) → ℂ)) :
    Fin (d + 1) × Fin (d + 1) → ℂ :=
  fun q ↦ Projectivization.hermitianProjector p q.1 q.2

theorem projectorFlat_def (d : ℕ) (p : ℙ ℂ (Fin (d + 1) → ℂ)) :
    projectorFlat d p = fun q ↦ Projectivization.hermitianProjector p q.1 q.2 := rfl

/-- Smoothness (`C^r`) of the entry-flattened rank-one Hermitian projector `projectorFlat d`. -/
theorem contMDiff_projectorFlat (d : ℕ) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ) r
      (projectorFlat d) := by
  refine contMDiff_real_of_contDiffOn_mk
    (F := fun v q ↦ v q.1 * conj (v q.2) / ((∑ k : Fin (d + 1), ‖v k‖ ^ 2 : ℝ) : ℂ))
    (contDiffOn_pi.2 fun q ↦ ?_) fun v hv ↦ ?_
  · have hc (k : Fin (d + 1)) : ContDiff ℝ r fun v : Fin (d + 1) → ℂ ↦ v k :=
      contDiff_apply ℝ (fun _ ↦ ℂ) k
    have hnum : ContDiff ℝ r fun v : Fin (d + 1) → ℂ ↦ v q.1 * conj (v q.2) :=
      (hc q.1).mul (Complex.conjCLE.contDiff.comp (hc q.2))
    have hnsq (k : Fin (d + 1)) : ContDiff ℝ r fun v : Fin (d + 1) → ℂ ↦ ‖v k‖ ^ 2 := by
      have hre : ContDiff ℝ r fun v : Fin (d + 1) → ℂ ↦ (v k).re :=
        Complex.reCLM.contDiff.comp (hc k)
      have him : ContDiff ℝ r fun v : Fin (d + 1) → ℂ ↦ (v k).im :=
        Complex.imCLM.contDiff.comp (hc k)
      have heq : (fun v : Fin (d + 1) → ℂ ↦ ‖v k‖ ^ 2) =
          fun v ↦ (v k).re * (v k).re + (v k).im * (v k).im := by
        funext v; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [heq]; exact (hre.mul hre).add (him.mul him)
    have hdenR : ContDiff ℝ r fun v : Fin (d + 1) → ℂ ↦
        ∑ k : Fin (d + 1), ‖v k‖ ^ 2 :=
      ContDiff.sum fun k _ ↦ hnsq k
    have hinv : ContDiffOn ℝ r (fun v : Fin (d + 1) → ℂ ↦
        (((∑ k : Fin (d + 1), ‖v k‖ ^ 2)⁻¹ : ℝ) : ℂ)) {v | v ≠ 0} := by
      refine Complex.ofRealCLM.contDiff.comp_contDiffOn (hdenR.contDiffOn.inv fun v hv ↦ ?_)
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
      exact (Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖v i‖)
        ⟨k, Finset.mem_univ k, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩).ne'
    have hdiv_eq : (fun v : Fin (d + 1) → ℂ ↦
        v q.1 * conj (v q.2) / ((∑ k : Fin (d + 1), ‖v k‖ ^ 2 : ℝ) : ℂ)) =
        fun v ↦ v q.1 * conj (v q.2) *
          (((∑ k : Fin (d + 1), ‖v k‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      funext v; rw [div_eq_mul_inv, Complex.ofReal_inv]
    rw [hdiv_eq]
    exact hnum.contDiffOn.mul hinv
  · funext q
    change Projectivization.hermitianProjector (Projectivization.mk ℂ v hv) q.1 q.2 = _
    rw [Projectivization.hermitianProjector_mk, rankOneHermitianProjector_apply]
    congr 1
    simp [dotProduct, Complex.conj_mul']

/-- Real-part entry term of the ambient Kirillov–Kostant–Souriau two-form. -/
def kksEntryReForm (d : ℕ) (i j k : Fin (d + 1)) :
    SmoothTwoForm 𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ)
      (Fin (d + 1) × Fin (d + 1) → ℂ) :=
  let pij := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (i, j)
  let pjk := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (j, k)
  let pki := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (k, i)
  let mulIm : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
    Complex.reCLM.smulRight Complex.imCLM + Complex.imCLM.smulRight Complex.reCLM
  let B : (Fin (d + 1) × Fin (d + 1) → ℂ) →L[ℝ]
      (Fin (d + 1) × Fin (d + 1) → ℂ) →L[ℝ] ℝ :=
    mulIm.bilinearComp pjk pki - mulIm.bilinearComp pki pjk
  let g : C^∞⟮𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ),
      Fin (d + 1) × Fin (d + 1) → ℂ; ℝ⟯ :=
    ⟨⇑(Complex.reCLM.comp pij), (Complex.reCLM.comp pij).contDiff.contMDiff⟩
  SmoothForm.funSMulₗ g (SmoothTwoForm.const B)

/-- Imaginary-part entry term of the ambient Kirillov–Kostant–Souriau two-form. -/
def kksEntryImForm (d : ℕ) (i j k : Fin (d + 1)) :
    SmoothTwoForm 𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ)
      (Fin (d + 1) × Fin (d + 1) → ℂ) :=
  let pij := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (i, j)
  let pjk := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (j, k)
  let pki := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (k, i)
  let mulRe : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
    Complex.reCLM.smulRight Complex.reCLM - Complex.imCLM.smulRight Complex.imCLM
  let B : (Fin (d + 1) × Fin (d + 1) → ℂ) →L[ℝ]
      (Fin (d + 1) × Fin (d + 1) → ℂ) →L[ℝ] ℝ :=
    mulRe.bilinearComp pjk pki - mulRe.bilinearComp pki pjk
  let g : C^∞⟮𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ),
      Fin (d + 1) × Fin (d + 1) → ℂ; ℝ⟯ :=
    ⟨⇑(Complex.imCLM.comp pij), (Complex.imCLM.comp pij).contDiff.contMDiff⟩
  SmoothForm.funSMulₗ g (SmoothTwoForm.const B)

/-- Imaginary part of the commutator trace
`Im ∑_{i, j, k} M_{i j} (A_{j k} B_{k i} - B_{j k} A_{k i})`. -/
def matTraceComm (d : ℕ) (M A B : Fin (d + 1) × Fin (d + 1) → ℂ) : ℝ :=
  (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
    M (i, j) * (A (j, k) * B (k, i) - B (j, k) * A (k, i))).im

/-- Matrix-trace form of `TauCeti.matTraceComm`. -/
theorem matTraceComm_eq_trace {d : ℕ} (M A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    matTraceComm d (fun q ↦ M q.1 q.2) (fun q ↦ A q.1 q.2) (fun q ↦ B q.1 q.2) =
      (M * (A * B - B * A)).trace.im := by
  rw [matTraceComm]
  congr 1
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib,
    Finset.mul_sum]

/-- Ambient Kirillov–Kostant–Souriau smooth two-form on flattened `(d + 1) × (d + 1)`
matrices. -/
def kksAmbientForm (d : ℕ) :
    SmoothTwoForm 𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ)
      (Fin (d + 1) × Fin (d + 1) → ℂ) :=
  ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
    (kksEntryReForm d i j k + kksEntryImForm d i j k)

/-- Pointwise evaluation of `kksAmbientForm d` as `matTraceComm`. -/
theorem kksAmbientForm_eval₂ {d : ℕ} (M : Fin (d + 1) × Fin (d + 1) → ℂ)
    (u v : TangentSpace 𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ) M) :
    (kksAmbientForm d).eval₂ M u v =
      matTraceComm d M (NormedSpace.fromTangentSpace M u) (NormedSpace.fromTangentSpace M v) := by
  let A : Fin (d + 1) × Fin (d + 1) → ℂ := NormedSpace.fromTangentSpace M u
  let B : Fin (d + 1) × Fin (d + 1) → ℂ := NormedSpace.fromTangentSpace M v
  have heval_sum (s : Finset (Fin (d + 1)))
      (f : Fin (d + 1) → SmoothTwoForm 𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ)
        (Fin (d + 1) × Fin (d + 1) → ℂ)) :
      (∑ x ∈ s, f x).eval₂ M u v = ∑ x ∈ s, (f x).eval₂ M u v := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, SmoothBundleForm.eval₂_add, ih, Finset.sum_insert ha]
  rw [kksAmbientForm, heval_sum]
  simp only [heval_sum, SmoothBundleForm.eval₂_add]
  rw [matTraceComm, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hre : (kksEntryReForm d i j k).eval₂ M u v =
      (M (i, j)).re * (A (j, k) * B (k, i) - B (j, k) * A (k, i)).im := by
    let pij := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (i, j)
    let pjk := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (j, k)
    let pki := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (k, i)
    let mulIm : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
      Complex.reCLM.smulRight Complex.imCLM + Complex.imCLM.smulRight Complex.reCLM
    let B' : (Fin (d + 1) × Fin (d + 1) → ℂ) →L[ℝ]
        (Fin (d + 1) × Fin (d + 1) → ℂ) →L[ℝ] ℝ :=
      mulIm.bilinearComp pjk pki - mulIm.bilinearComp pki pjk
    let g : C^∞⟮𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ),
        Fin (d + 1) × Fin (d + 1) → ℂ; ℝ⟯ :=
      ⟨⇑(Complex.reCLM.comp pij), (Complex.reCLM.comp pij).contDiff.contMDiff⟩
    have hcoe := congrFun (SmoothForm.coe_funSMulₗ g (SmoothTwoForm.const B')) M
    rw [SmoothBundleForm.eval₂_apply]
    change (SmoothForm.funSMulₗ g (SmoothTwoForm.const B')).1 M ![u, v] = _
    rw [hcoe, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← SmoothBundleForm.eval₂_apply]
    congr 1
    rw [SmoothTwoForm.const_apply _ fun w ↦ by
      simp only [B', mulIm, pjk, pki, sub_apply, add_apply, bilinearComp_apply, smulRight_apply,
        smul_apply, proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]; ring]
    simp only [B', mulIm, pjk, pki, sub_apply, add_apply, bilinearComp_apply, smulRight_apply,
      smul_apply, proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, A, B,
      Complex.sub_im, Complex.mul_im]
    ring
  have him : (kksEntryImForm d i j k).eval₂ M u v =
      (M (i, j)).im * (A (j, k) * B (k, i) - B (j, k) * A (k, i)).re := by
    let pij := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (i, j)
    let pjk := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (j, k)
    let pki := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (k, i)
    let mulRe : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
      Complex.reCLM.smulRight Complex.reCLM - Complex.imCLM.smulRight Complex.imCLM
    let B' : (Fin (d + 1) × Fin (d + 1) → ℂ) →L[ℝ]
        (Fin (d + 1) × Fin (d + 1) → ℂ) →L[ℝ] ℝ :=
      mulRe.bilinearComp pjk pki - mulRe.bilinearComp pki pjk
    let g : C^∞⟮𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ),
        Fin (d + 1) × Fin (d + 1) → ℂ; ℝ⟯ :=
      ⟨⇑(Complex.imCLM.comp pij), (Complex.imCLM.comp pij).contDiff.contMDiff⟩
    have hcoe := congrFun (SmoothForm.coe_funSMulₗ g (SmoothTwoForm.const B')) M
    rw [SmoothBundleForm.eval₂_apply]
    change (SmoothForm.funSMulₗ g (SmoothTwoForm.const B')).1 M ![u, v] = _
    rw [hcoe, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← SmoothBundleForm.eval₂_apply]
    congr 1
    rw [SmoothTwoForm.const_apply _ fun w ↦ by
      simp only [B', mulRe, pjk, pki, sub_apply, bilinearComp_apply, smulRight_apply,
        smul_apply, proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]; ring]
    simp only [B', mulRe, pjk, pki, sub_apply, bilinearComp_apply, smulRight_apply,
      smul_apply, proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, A, B,
      Complex.sub_re, Complex.mul_re]
    ring
  rw [hre, him, Complex.mul_im]

/-- The global **Fubini–Study Kähler two-form** on `ℙ ℂ (Fin (d + 1) → ℂ)`, normalized so
that in each standard affine chart `z : Fin d → ℂ` the associated Riemannian metric is
`fsMetric z u v = 2 Re (⟨u, v⟩ / (1 + |z|²) - ⟨u, z⟩ ⟨z, v⟩ / (1 + |z|²)²)`. -/
def fubiniStudyKahlerForm (d : ℕ) :
    SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ)) :=
  SmoothForm.mpullback (projectorFlat d) (contMDiff_projectorFlat d ∞) (kksAmbientForm d)

/-- Definitional unfolding of `TauCeti.fubiniStudyKahlerForm`. -/
theorem fubiniStudyKahlerForm_def (d : ℕ) :
    fubiniStudyKahlerForm d =
      SmoothForm.mpullback (projectorFlat d) (contMDiff_projectorFlat d ∞) (kksAmbientForm d) :=
  rfl

/-- Canonical orientation of `ℙ ℂ (Fin (d + 1) → ℂ)` indexed by `Fin (2 * d)`, obtained by
reindexing `TauCeti.complexManifoldOrientation`. -/
def fubiniStudyOrientation (d : ℕ) :
    Manifold.Orientation 𝓘(ℝ, Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ)) (Fin (2 * d)) :=
  (complexManifoldOrientation (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))).reindex
    (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))

/-- Definitional unfolding of `TauCeti.fubiniStudyOrientation`. -/
theorem fubiniStudyOrientation_def (d : ℕ) :
    fubiniStudyOrientation d =
      (complexManifoldOrientation (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))).reindex
        (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ))) := rfl

end AffineForms

/-! ### Part 3: Unitary Action, Affine Chart Formula, and Global Kähler Metric -/

section UnitaryAndKahler

/-- Standard coordinate basepoint `[e₀] = [1 : 0 : … : 0]` of
`ℙ ℂ (Fin (d + 1) → ℂ)`. -/
def fubiniStudyBasepoint (d : ℕ) : ℙ ℂ (Fin (d + 1) → ℂ) :=
  Projectivization.mk ℂ (Pi.single (0 : Fin (d + 1)) (1 : ℂ)) (by simp)

/-- Definitional unfolding of `TauCeti.fubiniStudyBasepoint`. -/
theorem fubiniStudyBasepoint_def (d : ℕ) :
    fubiniStudyBasepoint d =
      Projectivization.mk ℂ (Pi.single (0 : Fin (d + 1)) (1 : ℂ)) (by simp) := rfl

/-- The inverse of the `0`-th affine chart sends `0 : Fin d → ℂ` to `fubiniStudyBasepoint d`. -/
@[grind =]
theorem affineChart_symm_zero_eq_basepoint (d : ℕ) :
    (affineChart (K := ℂ) (0 : Fin (d + 1))).symm 0 = fubiniStudyBasepoint d := by
  rw [affineChart_symm_apply, fubiniStudyBasepoint_def]
  congr 1
  ext k
  induction k using Fin.cases with
  | zero => simp
  | succ j => simp

/-- Real smoothness of
`(affineChart i).symm : (Fin d → ℂ) → ℙ ℂ (Fin (d + 1) → ℂ)`. -/
theorem contMDiff_affineChart_symm_real {d : ℕ} (i : Fin (d + 1)) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) r
      (affineChart (K := ℂ) i).symm := by
  simpa using (contMDiff_affineChart_symm (𝕜 := ℂ) i r).restrictScalars ℝ

/-- Every `(affineChart i).symm` is a smooth local biholomorphism onto its open image. -/
theorem isLocalDiffeomorph_affineChart_symm {d : ℕ} (i : Fin (d + 1)) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞
      (affineChart (K := ℂ) i).symm := by
  intro z
  have hmem : affineOpenPartialHomeomorph (K := ℂ) i ∈
      IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ∞ (ℙ ℂ (Fin (d + 1) → ℂ)) :=
    affineOpenPartialHomeomorph_mem_maximalAtlas i
  simpa using
    (affineOpenPartialHomeomorph (K := ℂ) i).isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      hmem (by simp)

/-- The biholomorphism of `ℙ ℂ (Fin (d + 1) → ℂ)` induced by
`U : Matrix.unitaryGroup (Fin (d + 1)) ℂ`. -/
def unitaryBiholomorph (d : ℕ) (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) :
    ℙ ℂ (Fin (d + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯
      ℙ ℂ (Fin (d + 1) → ℂ) :=
  Projectivization.mapDiffeomorph (Matrix.UnitaryGroup.toLinearEquiv U) ∞

/-- Definitional unfolding of `TauCeti.unitaryBiholomorph`. -/
theorem unitaryBiholomorph_def (d : ℕ) (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) :
    unitaryBiholomorph d U =
      Projectivization.mapDiffeomorph (Matrix.UnitaryGroup.toLinearEquiv U) ∞ := rfl

/-- Action of `unitaryBiholomorph d U` in homogeneous coordinates `[v] ↦ [U *ᵥ v]`. -/
@[simp, grind =]
theorem unitaryBiholomorph_mk {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (v : Fin (d + 1) → ℂ) (hv : v ≠ 0) :
    unitaryBiholomorph d U (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ v)
        (by
          have hinj := (Matrix.UnitaryGroup.toLinearEquiv U).injective
          intro h0
          exact hv (hinj (by simpa [Matrix.UnitaryGroup.toLinearEquiv_apply] using h0))) := by
  rw [unitaryBiholomorph_def, coe_mapDiffeomorph, map_mk]
  rfl

/-- Agreement of `unitaryBiholomorph d U` with the projective `GL` action of `Unitary.toUnits U`. -/
theorem unitaryBiholomorph_eq_units_smul {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (p : ℙ ℂ (Fin (d + 1) → ℂ)) :
    unitaryBiholomorph d U p = (Unitary.toUnits U : GL (Fin (d + 1)) ℂ) • p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [unitaryBiholomorph_mk, Projectivization.smul_mk]
    rfl

private def conjFlatCLM {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) :
    (Fin (d + 1) × Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) × Fin (d + 1) → ℂ) :=
  ContinuousLinearMap.pi fun q ↦
    ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
      ((((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) q.1 a *
          (star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) b q.2) •
        ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) (a, b))

private lemma conjFlatCLM_apply {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    conjFlatCLM U (fun q ↦ M q.1 q.2) =
      fun q ↦ ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) * M *
        star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) q.1 q.2 := by
  funext q
  simp only [conjFlatCLM, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma projectorFlat_comp_unitaryBiholomorph {d : ℕ}
    (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) :
    projectorFlat d ∘ unitaryBiholomorph d U = conjFlatCLM U ∘ projectorFlat d := by
  funext p
  rw [Function.comp_apply, Function.comp_apply, unitaryBiholomorph_eq_units_smul,
    projectorFlat_def, Projectivization.hermitianProjector_unitary_smul, ← conjFlatCLM_apply,
    projectorFlat_def]

private lemma mpullback_conjFlatCLM_kksAmbientForm {d : ℕ}
    (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) :
    SmoothForm.mpullback (conjFlatCLM U) (conjFlatCLM U).contDiff.contMDiff (kksAmbientForm d) =
      kksAmbientForm d := by
  refine SmoothBundleForm.ext_eval₂ fun M u v ↦ ?_
  rw [SmoothForm.eval₂_mpullback, kksAmbientForm_eval₂, kksAmbientForm_eval₂]
  have hderiv (w : TangentSpace 𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ) M) :
      NormedSpace.fromTangentSpace (conjFlatCLM U M)
        (mfderiv 𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ)
          𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ) (conjFlatCLM U) M w) =
        conjFlatCLM U (NormedSpace.fromTangentSpace M w) := by
    rw [mfderiv_eq_fderiv, (conjFlatCLM U).fderiv]
    rfl
  rw [hderiv u, hderiv v]
  let M_mat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Matrix.of fun a b ↦ M (a, b)
  let A_mat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    Matrix.of fun a b ↦ NormedSpace.fromTangentSpace M u (a, b)
  let B_mat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    Matrix.of fun a b ↦ NormedSpace.fromTangentSpace M v (a, b)
  have hM' : conjFlatCLM U M =
      fun q ↦ ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) * M_mat *
        star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) q.1 q.2 :=
    conjFlatCLM_apply U M_mat
  have hA' : conjFlatCLM U (NormedSpace.fromTangentSpace M u) =
      fun q ↦ ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) * A_mat *
        star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) q.1 q.2 :=
    conjFlatCLM_apply U A_mat
  have hB' : conjFlatCLM U (NormedSpace.fromTangentSpace M v) =
      fun q ↦ ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) * B_mat *
        star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) q.1 q.2 :=
    conjFlatCLM_apply U B_mat
  have hRHS : matTraceComm d M (NormedSpace.fromTangentSpace M u)
      (NormedSpace.fromTangentSpace M v) = (M_mat * (A_mat * B_mat - B_mat * A_mat)).trace.im :=
    matTraceComm_eq_trace M_mat A_mat B_mat
  rw [hM', hA', hB', matTraceComm_eq_trace, hRHS]
  congr 1
  let U_mat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := U
  have hU1 : star U_mat * U_mat = 1 := Unitary.star_mul_self_of_mem U.2
  have hcomm : (U_mat * A_mat * star U_mat) * (U_mat * B_mat * star U_mat) -
      (U_mat * B_mat * star U_mat) * (U_mat * A_mat * star U_mat) =
      U_mat * (A_mat * B_mat - B_mat * A_mat) * star U_mat := by
    have h1 : (U_mat * A_mat * star U_mat) * (U_mat * B_mat * star U_mat) =
        U_mat * (A_mat * B_mat) * star U_mat := by
      calc (U_mat * A_mat * star U_mat) * (U_mat * B_mat * star U_mat)
          = U_mat * A_mat * (star U_mat * U_mat) * B_mat * star U_mat := by
            simp only [Matrix.mul_assoc]
        _ = U_mat * (A_mat * B_mat) * star U_mat := by
            rw [hU1, Matrix.mul_one, Matrix.mul_assoc U_mat A_mat B_mat]
    have h2 : (U_mat * B_mat * star U_mat) * (U_mat * A_mat * star U_mat) =
        U_mat * (B_mat * A_mat) * star U_mat := by
      calc (U_mat * B_mat * star U_mat) * (U_mat * A_mat * star U_mat)
          = U_mat * B_mat * (star U_mat * U_mat) * A_mat * star U_mat := by
            simp only [Matrix.mul_assoc]
        _ = U_mat * (B_mat * A_mat) * star U_mat := by
            rw [hU1, Matrix.mul_one, Matrix.mul_assoc U_mat B_mat A_mat]
    rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub]
  change ((U_mat * M_mat * star U_mat) *
    ((U_mat * A_mat * star U_mat) * (U_mat * B_mat * star U_mat) -
      (U_mat * B_mat * star U_mat) * (U_mat * A_mat * star U_mat))).trace = _
  rw [hcomm]
  have hprod :
      (U_mat * M_mat * star U_mat) * (U_mat * (A_mat * B_mat - B_mat * A_mat) * star U_mat) =
        U_mat * (M_mat * (A_mat * B_mat - B_mat * A_mat)) * star U_mat := by
    calc (U_mat * M_mat * star U_mat) * (U_mat * (A_mat * B_mat - B_mat * A_mat) * star U_mat)
        = U_mat * M_mat * (star U_mat * U_mat) * (A_mat * B_mat - B_mat * A_mat) * star U_mat := by
          simp only [Matrix.mul_assoc]
      _ = U_mat * (M_mat * (A_mat * B_mat - B_mat * A_mat)) * star U_mat := by
          rw [hU1, Matrix.mul_one, Matrix.mul_assoc U_mat M_mat]
  rw [hprod, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

/-- Every unitary transformation `U ∈ U(d + 1)` preserves `fubiniStudyKahlerForm d`. -/
theorem mpullback_unitaryBiholomorph_fubiniStudyKahlerForm (d : ℕ)
    (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) :
    SmoothForm.mpullback (unitaryBiholomorph d U)
        ((unitaryBiholomorph d U).isLocalDiffeomorph.restrictScalars ℝ).contMDiff
        (fubiniStudyKahlerForm d) =
      fubiniStudyKahlerForm d := by
  have hU_smooth :
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (unitaryBiholomorph d U) :=
    ((unitaryBiholomorph d U).isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  rw [fubiniStudyKahlerForm_def, SmoothForm.mpullback_mpullback]
  have hcomp := projectorFlat_comp_unitaryBiholomorph U
  have hcongr : SmoothForm.mpullback (projectorFlat d ∘ unitaryBiholomorph d U)
      ((contMDiff_projectorFlat d ∞).comp hU_smooth) (kksAmbientForm d) =
      SmoothForm.mpullback (conjFlatCLM U ∘ projectorFlat d)
        ((conjFlatCLM U).contDiff.contMDiff.comp (contMDiff_projectorFlat d ∞))
        (kksAmbientForm d) := by
    ext x v
    simp only [SmoothForm.coe_mpullback, hcomp]
  rw [hcongr, ← SmoothForm.mpullback_mpullback (projectorFlat d) (conjFlatCLM U)
    (contMDiff_projectorFlat d ∞) (conjFlatCLM U).contDiff.contMDiff,
    mpullback_conjFlatCLM_kksAmbientForm]

/-- **Transitivity of $\mathrm{U}(d + 1)$ on $\mathbb{C}\mathbb{P}^d$**: every point `x` is the
image of `fubiniStudyBasepoint d = [e₀]` under some `U ∈ U(d + 1)`. -/
theorem exists_unitaryAction_eq {d : ℕ} (x : ℙ ℂ (Fin (d + 1) → ℂ)) :
    ∃ U : Matrix.unitaryGroup (Fin (d + 1)) ℂ,
      unitaryBiholomorph d U (fubiniStudyBasepoint d) = x := by
  induction x using Projectivization.ind with
  | h v hv =>
    let vE : EuclideanSpace ℂ (Fin (d + 1)) := WithLp.toLp 2 v
    have hvE_ne : vE ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    have hn_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE_ne
    let w : EuclideanSpace ℂ (Fin (d + 1)) := ((‖vE‖ : ℂ)⁻¹) • vE
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
        inv_mul_cancel₀ hn_pos.ne']
    let fam : Fin (d + 1) → EuclideanSpace ℂ (Fin (d + 1)) := fun _ ↦ w
    have horth : Orthonormal ℂ (({0} : Set (Fin (d + 1))).domRestrict fam) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      rw [mem_singleton_iff] at hi hj
      subst hi hj
      simp [fam, inner_self_eq_norm_sq_to_K, hw_norm]
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
    have hb0 : b 0 = w := hb 0 (mem_singleton 0)
    let e0 := EuclideanSpace.basisFun (Fin (d + 1)) ℂ
    let L : EuclideanSpace ℂ (Fin (d + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
      e0.repr.trans b.repr.symm
    have hL0 : L (e0 0) = w := by
      change b.repr.symm (e0.repr (e0 0)) = w
      rw [e0.repr_self, b.repr_symm_single, hb0]
    let U : Matrix.unitaryGroup (Fin (d + 1)) ℂ :=
      ⟨L.toMatrix e0.toBasis e0.toBasis, L.toMatrix_mem_unitaryGroup e0 e0⟩
    refine ⟨U, ?_⟩
    rw [fubiniStudyBasepoint_def, unitaryBiholomorph_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨(‖vE‖ : ℂ)⁻¹, ?_⟩
    have hmul :
        (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ Pi.single 0 1 = WithLp.ofLp w := by
      ext i
      have hrepr := LinearMap.toMatrix_mulVec_repr e0.toBasis e0.toBasis L.toLinearMap (e0 0)
      have hi := congrFun hrepr i
      have hsingle : ⇑(e0.toBasis.repr (e0 0)) = Pi.single (0 : Fin (d + 1)) (1 : ℂ) := by
        ext j
        dsimp [e0]
        rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply]
        rfl
      have hRHS : (e0.toBasis.repr (L.toLinearMap (e0 0))) i = w.ofLp i := by
        change (e0.toBasis.repr (L (e0 0))) i = w.ofLp i
        rw [hL0]
        dsimp [e0]
        rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      rw [hsingle, hRHS] at hi
      exact hi
    rw [hmul]
    ext i
    simp [w, vE]

/-- Pullback of `fubiniStudyKahlerForm d` along `(affineChart 0).symm` evaluated on model vectors:
`(affineChart 0).symm^* ω_FS (z)(u, v) = -(fsHerm z u v).im`. -/
theorem mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂ {d : ℕ}
    (z : Fin d → ℂ) (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    (SmoothForm.mpullback (affineChart (K := ℂ) 0).symm
      (contMDiff_affineChart_symm_real 0 ∞) (fubiniStudyKahlerForm d)).eval₂ z u v =
      -(fsHerm z (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v)).im := by
  let u0 : Fin d → ℂ := NormedSpace.fromTangentSpace z u
  let v0 : Fin d → ℂ := NormedSpace.fromTangentSpace z v
  let G : (Fin d → ℂ) → Fin (d + 1) × Fin (d + 1) → ℂ :=
    projectorFlat d ∘ (affineChart (K := ℂ) 0).symm
  have hG_smooth : ContDiff ℝ ∞ G :=
    contMDiff_iff_contDiff.mp
      ((contMDiff_projectorFlat d ∞).comp (contMDiff_affineChart_symm_real 0 ∞))
  have hpull : SmoothForm.mpullback (affineChart (K := ℂ) 0).symm
      (contMDiff_affineChart_symm_real 0 ∞) (fubiniStudyKahlerForm d) =
      SmoothForm.mpullback G hG_smooth.contMDiff (kksAmbientForm d) := by
    rw [fubiniStudyKahlerForm_def, SmoothForm.mpullback_mpullback]
  rw [hpull, SmoothForm.eval₂_mpullback, kksAmbientForm_eval₂]
  have hdf (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
      NormedSpace.fromTangentSpace (G z)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) × Fin (d + 1) → ℂ) G z w) =
        fderiv ℝ G z (NormedSpace.fromTangentSpace z w) := by
    rw [mfderiv_eq_fderiv]; rfl
  rw [hdf u, hdf v]
  let Z : (Fin d → ℂ) → Fin (d + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) 0 1
  have hZ_0 (w : Fin d → ℂ) : Z w 0 = 1 := Fin.insertNth_apply_same (α := fun _ ↦ ℂ) 0 1 w
  have hZ_succ (w : Fin d → ℂ) (j : Fin d) : Z w j.succ = w j := by
    simpa only [Fin.succAbove_zero] using
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) 0 1 w j
  have hG_eq (w : Fin d → ℂ) (q : Fin (d + 1) × Fin (d + 1)) :
      G w q = Z w q.1 * conj (Z w q.2) * ((fsR2 w : ℂ)⁻¹) := by
    change Projectivization.hermitianProjector ((affineChart (K := ℂ) 0).symm w) q.1 q.2 = _
    rw [affineChart_symm_apply, Projectivization.hermitianProjector_mk,
      rankOneHermitianProjector_apply, div_eq_mul_inv]
    congr 2
    rw [dotProduct, Fin.sum_univ_succ, Pi.star_apply, RCLike.star_def]
    simp only [Pi.star_apply, RCLike.star_def, show Fin.insertNth (α := fun _ ↦ ℂ) 0 1 w = Z w
      from rfl, hZ_0, hZ_succ, map_one, mul_one, Complex.conj_mul', ← Complex.ofReal_pow,
      fsR2_def, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]
  let U_vec (y : Fin d → ℂ) : Fin (d + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) 0 0 y
  have hU_0 (y : Fin d → ℂ) : U_vec y 0 = 0 :=
    Fin.insertNth_apply_same (α := fun _ ↦ ℂ) 0 0 y
  have hU_succ (y : Fin d → ℂ) (j : Fin d) : U_vec y j.succ = y j := by
    simpa only [Fin.succAbove_zero] using
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) 0 0 y j
  let dZ_clm : Fin (d + 1) → (Fin d → ℂ) →L[ℝ] ℂ :=
    Fin.cases 0 fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j
  have hZ_fderiv (k : Fin (d + 1)) :
      HasFDerivAt (fun w : Fin d → ℂ ↦ Z w k) (dZ_clm k) z := by
    induction k using Fin.cases with
    | zero =>
      simp only [hZ_0, dZ_clm, Fin.cases_zero]
      exact hasFDerivAt_const (1 : ℂ) z
    | succ j =>
      simp only [hZ_succ, dZ_clm, Fin.cases_succ]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt
  have hZ_apply (k : Fin (d + 1)) (y : Fin d → ℂ) : dZ_clm k y = U_vec y k := by
    induction k using Fin.cases with
    | zero => simp [dZ_clm, hU_0]
    | succ j => simp [dZ_clm, hU_succ]
  let dr2_clm : (Fin d → ℂ) →L[ℝ] ℂ :=
    ∑ j : Fin d,
      (z j • (Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) +
        conj (z j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)
  have hr2_fderiv : HasFDerivAt (fun w : Fin d → ℂ ↦ (fsR2 w : ℂ)) dr2_clm z := by
    have hterm (j : Fin d) :
        HasFDerivAt (fun w : Fin d → ℂ ↦ w j * conj (w j))
          (z j • (Complex.conjCLE.toContinuousLinearMap.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) +
            conj (z j) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j) z := by
      have pj : HasFDerivAt (fun w : Fin d → ℂ ↦ w j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt
      have pc : HasFDerivAt (fun w : Fin d → ℂ ↦ conj (w j))
          (Complex.conjCLE.toContinuousLinearMap.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) z :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z pj
      exact pj.mul pc
    have hsum : HasFDerivAt (fun w : Fin d → ℂ ↦ ∑ j : Fin d, w j * conj (w j)) dr2_clm z :=
      HasFDerivAt.fun_sum fun j _ ↦ hterm j
    exact ((hasFDerivAt_const (1 : ℂ) z).add hsum).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by
        simp [fsR2_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
      |>.congr_fderiv (zero_add dr2_clm)
  have hr2_inv_fderiv : HasFDerivAt (fun w : Fin d → ℂ ↦ (fsR2 w : ℂ)⁻¹)
      ((-((fsR2 z : ℂ) ^ 2)⁻¹) • dr2_clm) z := by
    have hne : (fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsR2_ne_zero z)
    have hinv :
        HasDerivAt (fun t : ℂ ↦ t⁻¹) (-((fsR2 z : ℂ) ^ 2)⁻¹) (fsR2 z : ℂ) := by
      simpa [neg_div, one_div] using hasDerivAt_inv hne
    refine ((hinv.hasFDerivAt.restrictScalars ℝ).comp z hr2_fderiv).congr_fderiv ?_
    ext y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]
    ring
  have hconj_clm (c : ℂ) : Complex.conjCLE.toContinuousLinearMap c = conj c := rfl
  have hfderiv_G (y : Fin d → ℂ) (q : Fin (d + 1) × Fin (d + 1)) :
      fderiv ℝ G z y q =
        (U_vec y q.1 * conj (Z z q.2) + Z z q.1 * conj (U_vec y q.2)) / (fsR2 z : ℂ) -
          (fsHinner y z + fsHinner z y) * (Z z q.1 * conj (Z z q.2)) / (fsR2 z : ℂ) ^ 2 := by
    have hproj : fderiv ℝ G z y q = fderiv ℝ (fun w ↦ G w q) z y := by
      have hp := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (d + 1) × Fin (d + 1) ↦ ℂ) q).hasFDerivAt (x := G z)
      exact (hp.comp z (hG_smooth.differentiable (by simp) z).hasFDerivAt).fderiv ▸ rfl
    have hq1 : HasFDerivAt (fun w ↦ Z w q.1) (dZ_clm q.1) z := hZ_fderiv q.1
    have hq2 : HasFDerivAt (fun w ↦ conj (Z w q.2))
        (Complex.conjCLE.toContinuousLinearMap.comp (dZ_clm q.2)) z :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (hZ_fderiv q.2)
    have hprod : HasFDerivAt (fun w ↦ G w q) _ z :=
      ((hq1.mul hq2).mul hr2_inv_fderiv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ hG_eq w q)
    rw [hproj, hprod.fderiv]
    have hdr2_apply : dr2_clm y = fsHinner y z + fsHinner z y := by
      simp only [dr2_clm, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, hconj_clm, smul_eq_mul, fsHinner_def,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, hZ_apply, hconj_clm,
      hdr2_apply, Pi.mul_apply, smul_eq_mul, neg_mul]
    have hrne : (fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsR2_ne_zero z)
    field_simp [hrne]
    ring
  let r : ℂ := (fsR2 z : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (fsR2_ne_zero z)
  let P_mat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    Matrix.of fun a b ↦ Z z a * conj (Z z b) / r
  let dP_mat (y : Fin d → ℂ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    Matrix.of fun a b ↦
      (U_vec y a * conj (Z z b) + Z z a * conj (U_vec y b)) / r -
        (fsHinner y z + fsHinner z y) * (Z z a * conj (Z z b)) / r ^ 2
  have hG_mat : G z = fun q ↦ P_mat q.1 q.2 := by
    funext q; simp [P_mat, r, hG_eq z q, div_eq_mul_inv]
  have hdPu : fderiv ℝ G z u0 = fun q ↦ dP_mat u0 q.1 q.2 := funext (hfderiv_G u0)
  have hdPv : fderiv ℝ G z v0 = fun q ↦ dP_mat v0 q.1 q.2 := funext (hfderiv_G v0)
  rw [hG_mat, hdPu, hdPv, matTraceComm_eq_trace]
  have hZ_Z : ∑ k : Fin (d + 1), conj (Z z k) * Z z k = r := by
    rw [Fin.sum_univ_succ]
    simp only [hZ_0, hZ_succ, map_one, mul_one, Complex.conj_mul', ← Complex.ofReal_pow, r,
      fsR2_def, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]
  have hZ_U (y : Fin d → ℂ) : ∑ k : Fin (d + 1), conj (Z z k) * U_vec y k = fsHinner y z := by
    rw [Fin.sum_univ_succ]
    simp only [hZ_0, hU_0, hZ_succ, hU_succ, mul_zero, zero_add, fsHinner_def]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hU_Z (y : Fin d → ℂ) : ∑ k : Fin (d + 1), conj (U_vec y k) * Z z k = fsHinner z y := by
    rw [Fin.sum_univ_succ]
    simp only [hZ_0, hU_0, hZ_succ, hU_succ, map_zero, zero_mul, zero_add, fsHinner_def]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hU_U (x y : Fin d → ℂ) :
      ∑ k : Fin (d + 1), conj (U_vec x k) * U_vec y k = fsHinner y x := by
    rw [Fin.sum_univ_succ]
    simp only [hU_0, hU_succ, map_zero, zero_mul, zero_add, fsHinner_def]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have htr_prod (x y : Fin d → ℂ) :
      (P_mat * (dP_mat x * dP_mat y)).trace = (2 : ℂ)⁻¹ * fsHerm z y x := by
    have hPdP (a c : Fin (d + 1)) :
        (P_mat * dP_mat x) a c =
          Z z a * (conj (U_vec x c) / r - fsHinner z x * conj (Z z c) / r ^ 2) := by
      rw [Matrix.mul_apply]
      have hterm (b : Fin (d + 1)) :
          P_mat a b * dP_mat x b c =
            (Z z a * conj (U_vec x c) / r ^ 2) * (conj (Z z b) * Z z b) +
              (Z z a * conj (Z z c) / r ^ 2) * (conj (Z z b) * U_vec x b) -
              (Z z a * conj (Z z c) * (fsHinner x z + fsHinner z x) / r ^ 3) *
                (conj (Z z b) * Z z b) := by
        simp only [P_mat, dP_mat, of_apply]
        field_simp [hr]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hZ_Z, hZ_U]
      field_simp [hr]
      ring
    rw [← Matrix.mul_assoc, Matrix.trace]
    have hdiag (a : Fin (d + 1)) :
        (P_mat * dP_mat x * dP_mat y).diag a =
          (conj (Z z a) * Z z a) *
            ((fsHinner y x / r ^ 2 - fsHinner y z * fsHinner z x / r ^ 3)) +
          (conj (U_vec y a) * Z z a) *
            (fsHinner x z / r ^ 2 - fsHinner x z / r ^ 2) := by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      have hterm2 (c : Fin (d + 1)) :
          (P_mat * dP_mat x) a c * dP_mat y c a =
            (Z z a * conj (Z z a) / r ^ 2) * (conj (U_vec x c) * U_vec y c) +
              (Z z a * conj (U_vec y a) / r ^ 2) * (conj (U_vec x c) * Z z c) -
              (Z z a * conj (Z z a) * (fsHinner y z + fsHinner z y) / r ^ 3) *
                (conj (U_vec x c) * Z z c) -
              (Z z a * conj (Z z a) * fsHinner z x / r ^ 3) * (conj (Z z c) * U_vec y c) -
              (Z z a * conj (U_vec y a) * fsHinner z x / r ^ 3) * (conj (Z z c) * Z z c) +
              (Z z a * conj (Z z a) * fsHinner z x * (fsHinner y z + fsHinner z y) / r ^ 4) *
                (conj (Z z c) * Z z c) := by
        rw [hPdP a c]
        simp only [dP_mat, of_apply]
        field_simp [hr]
        ring
      rw [Finset.sum_congr rfl fun c _ ↦ hterm2 c, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum, hU_U, hU_Z, hZ_U, hZ_Z]
      field_simp [hr]
      ring
    simp_rw [hdiag, sub_self, mul_zero, add_zero, ← Finset.sum_mul, hZ_Z, fsHerm_def, r]
    field_simp [hr]
  rw [Matrix.mul_sub, Matrix.trace_sub, htr_prod u0 v0, htr_prod v0 u0, ← conj_fsHerm z u0 v0]
  simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

/-- The Fubini–Study two-form on `ℙ ℂ (Fin (d + 1) → ℂ)` is `d`-closed. -/
theorem isClosed_fubiniStudyKahlerForm (d : ℕ) : (fubiniStudyKahlerForm d).IsClosed := by
  let ψ : (Fin d → ℂ) → ℙ ℂ (Fin (d + 1) → ℂ) := (affineChart (K := ℂ) 0).symm
  let ω₀ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) :=
    SmoothForm.mpullback ψ (contMDiff_affineChart_symm_real 0 ∞) (fubiniStudyKahlerForm d)
  have hd0 : mextDeriv ω₀.1 0 = 0 := by
    rw [mextDeriv_eq_extDeriv]
    let Θ : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ := ω₀.1
    have hsm : ContDiff ℝ ∞ Θ := isSmoothForm_modelSpace_iff.mp ω₀.isSmoothForm
    have hdiff : Differentiable ℝ Θ := hsm.differentiable (by simp)
    ext v
    change extDeriv Θ 0 v = 0
    rw [extDeriv_apply (hdiff 0) v]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    let u := p.removeNth v
    have hfun : (fun z ↦ Θ z u) = fun z ↦ -(fsHerm z (u 0) (u 1)).im := by
      funext z
      have hvec : (u : Fin 2 → TangentSpace 𝓘(ℝ, Fin d → ℂ) z) =
          ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u 0),
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u 1)] := by
        funext k
        fin_cases k <;> exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) z _).symm
      calc Θ z u = ω₀.1 z ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u 0),
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u 1)] :=
          congrArg (ω₀.1 z) hvec
        _ = ω₀.eval₂ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u 0))
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u 1)) :=
          (SmoothBundleForm.eval₂_apply _ _ _ _).symm
        _ = -(fsHerm z (u 0) (u 1)).im := by
          rw [mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂,
            ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [hfun]
    let a := u 0
    let b := u 1
    have hr2_0 : HasFDerivAt (fsR2 (d := d)) (0 : (Fin d → ℂ) →L[ℝ] ℝ) 0 := by
      have hf : fsR2 (d := d) =
          fun z : Fin d → ℂ ↦ (1 : ℝ) + ∑ j : Fin d, ‖z j‖ ^ 2 :=
        funext fsR2_def
      rw [hf]
      have hterm (j : Fin d) :
          HasFDerivAt (fun z : Fin d → ℂ ↦ ‖z j‖ ^ 2)
            (0 : (Fin d → ℂ) →L[ℝ] ℝ) 0 := by
        have h1 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ (0 : ℂ)) 0 :=
          (hasStrictFDerivAt_norm_sq (0 : ℂ)).hasFDerivAt
        have hc := h1.comp (0 : Fin d → ℂ)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt
        exact hc.congr_fderiv (by ext y; simp)
      have hsum : HasFDerivAt (fun z : Fin d → ℂ ↦ ∑ j : Fin d, ‖z j‖ ^ 2)
          (0 : (Fin d → ℂ) →L[ℝ] ℝ) 0 :=
        (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) fun j _ ↦ hterm j).congr_fderiv
          (by simp)
      exact ((hasFDerivAt_const (1 : ℝ) (0 : Fin d → ℂ)).add hsum).congr_fderiv (by simp)
    have hr2c_0 : HasFDerivAt (fun z : Fin d → ℂ ↦ (fsR2 z : ℂ))
        (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp (0 : Fin d → ℂ) hr2_0).congr_fderiv (by simp)
    have hinv1 : HasFDerivAt (fun z : Fin d → ℂ ↦ (fsR2 z : ℂ)⁻¹)
        (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
      have hi : HasDerivAt (fun t : ℂ ↦ t⁻¹) (-((fsR2 (0 : Fin d → ℂ) : ℂ) ^ 2)⁻¹)
          (fsR2 (0 : Fin d → ℂ) : ℂ) := by
        simpa [neg_div, one_div] using
          hasDerivAt_inv (by simp : (fsR2 (0 : Fin d → ℂ) : ℂ) ≠ 0)
      exact ((hi.hasFDerivAt.restrictScalars ℝ).comp (0 : Fin d → ℂ) hr2c_0).congr_fderiv
        (by simp)
    have hprod_0 : HasFDerivAt (fun z : Fin d → ℂ ↦ fsHinner a z * fsHinner z b)
        (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
      have hl : HasFDerivAt (fun z : Fin d → ℂ ↦ fsHinner a z)
          (∑ j : Fin d, ((a j • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
            (Complex.conjCLE.toContinuousLinearMap.comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j))) 0 := by
        have heq : (fun z : Fin d → ℂ ↦ fsHinner a z) =
            fun z ↦ ∑ j : Fin d, a j * conj (z j) := funext fun z ↦ fsHinner_def a z
        rw [heq]
        exact HasFDerivAt.fun_sum fun j _ ↦
          (((Complex.conjCLE.toContinuousLinearMap.comp
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin d ↦ ℂ) j)).hasFDerivAt).const_mul
            (a j)).congr_fderiv (by ext y; simp [smul_eq_mul])
      have hr : HasFDerivAt (fun z : Fin d → ℂ ↦ fsHinner z b)
          (∑ j : Fin d, ((conj (b j) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j)) 0 := by
        have heq : (fun z : Fin d → ℂ ↦ fsHinner z b) =
            fun z ↦ ∑ j : Fin d, z j * conj (b j) := funext fun z ↦ fsHinner_def z b
        rw [heq]
        exact HasFDerivAt.fun_sum fun j _ ↦
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt.mul_const
            (conj (b j))).congr_fderiv (by ext y; simp [smul_eq_mul, mul_comm])
      exact (hl.mul hr).congr_fderiv (by ext; simp)
    have hfs_0 : HasFDerivAt (fun z : Fin d → ℂ ↦ fsHerm z a b)
        (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
      have heq : (fun z : Fin d → ℂ ↦ fsHerm z a b) =
          fun z ↦ (2 * fsHinner a b) * (fsR2 z : ℂ)⁻¹ -
            (2 : ℂ) * ((fsHinner a z * fsHinner z b) *
              ((fsR2 z : ℂ)⁻¹ * (fsR2 z : ℂ)⁻¹)) := by
        funext z; simp only [fsHerm_def, div_eq_mul_inv, sq, mul_inv]; ring
      rw [heq]
      have hterm1 : HasFDerivAt (fun z : Fin d → ℂ ↦ (2 * fsHinner a b) * (fsR2 z : ℂ)⁻¹)
          (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 :=
        (hinv1.const_mul (2 * fsHinner a b)).congr_fderiv (by ext; simp)
      have hterm2 : HasFDerivAt (fun z : Fin d → ℂ ↦
          (2 : ℂ) * ((fsHinner a z * fsHinner z b) *
            ((fsR2 z : ℂ)⁻¹ * (fsR2 z : ℂ)⁻¹))) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 :=
        ((hprod_0.mul (hinv1.mul hinv1)).const_mul (2 : ℂ)).congr_fderiv (by ext; simp)
      exact (hterm1.sub hterm2).congr_fderiv (by simp)
    have him_0 : HasFDerivAt (fun z : Fin d → ℂ ↦ -(fsHerm z a b).im)
        (0 : (Fin d → ℂ) →L[ℝ] ℝ) 0 :=
      (Complex.imCLM.hasFDerivAt.comp (0 : Fin d → ℂ) hfs_0).neg.congr_fderiv (by simp)
    change (-1 : ℤ) ^ (p : ℕ) • fderiv ℝ (fun z ↦ -(fsHerm z a b).im) 0 (v p) = 0
    rw [him_0.fderiv, zero_apply, smul_zero]
  have hψ_loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ ψ 0 :=
    (isLocalDiffeomorph_affineChart_symm (d := d) 0).restrictScalars ℝ 0
  have hd_base : mextDeriv (fubiniStudyKahlerForm d).1 (fubiniStudyBasepoint d) = 0 := by
    have hm0 : (SmoothForm.mpullback ψ (contMDiff_affineChart_symm_real 0 ∞)
        (mextDerivₗ 𝓘(ℝ, Fin d → ℂ) 2 (fubiniStudyKahlerForm d))).1 0 = 0 := by
      rw [← SmoothForm.mextDerivₗ_mpullback, mextDerivₗ_apply]
      exact hd0
    have hnat : TauCeti.mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ψ
        (mextDeriv (fubiniStudyKahlerForm d).1) 0 = 0 := by
      simpa only [SmoothForm.coe_mpullback, mextDerivₗ_apply] using hm0
    have hzero := (hψ_loc.mpullback_apply_eq_zero_iff (by simp)).mp hnat
    rwa [show ψ 0 = fubiniStudyBasepoint d from affineChart_symm_zero_eq_basepoint d] at hzero
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro x
  obtain ⟨U, rfl⟩ := exists_unitaryAction_eq x
  have hU_loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (unitaryBiholomorph d U) (fubiniStudyBasepoint d) :=
    ((unitaryBiholomorph d U).isLocalDiffeomorph.restrictScalars ℝ) (fubiniStudyBasepoint d)
  refine (hU_loc.mpullback_apply_eq_zero_iff (by simp)).mp ?_
  have hmU : (SmoothForm.mpullback (unitaryBiholomorph d U)
      ((unitaryBiholomorph d U).isLocalDiffeomorph.restrictScalars ℝ).contMDiff
      (mextDerivₗ 𝓘(ℝ, Fin d → ℂ) 2 (fubiniStudyKahlerForm d))).1
      (fubiniStudyBasepoint d) = 0 := by
    rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_unitaryBiholomorph_fubiniStudyKahlerForm,
      mextDerivₗ_apply]
    exact hd_base
  simpa only [SmoothForm.coe_mpullback, mextDerivₗ_apply] using hmU

/-- **`fubiniStudyKahlerForm d` is a Kähler form** on `ℙ ℂ (Fin (d + 1) → ℂ)`. -/
theorem isKahler_fubiniStudyKahlerForm (d : ℕ) :
    (fubiniStudyKahlerForm d).IsKahlerForm (Fin d → ℂ) := by
  have hcomp_chart (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) :
      IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞
        (unitaryBiholomorph d U ∘ (affineChart (K := ℂ) 0).symm) := fun z ↦
    IsLocalDiffeomorphAt.comp 𝓘(ℂ, Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))
      (isLocalDiffeomorph_affineChart_symm (d := d) 0 z)
      ((unitaryBiholomorph d U).isLocalDiffeomorph _)
  have hcomp_zero (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) :
      (unitaryBiholomorph d U ∘ (affineChart (K := ℂ) 0).symm) 0 =
        unitaryBiholomorph d U (fubiniStudyBasepoint d) := by
    rw [Function.comp_apply, affineChart_symm_zero_eq_basepoint]
  rw [SmoothTwoForm.isKahlerForm_iff]
  refine ⟨isClosed_fubiniStudyKahlerForm d, ⟨?_, ?_⟩⟩
  · rw [SmoothTwoForm.invariant_iff]
    intro x
    obtain ⟨U, rfl⟩ := exists_unitaryAction_eq x
    rw [← hcomp_zero U]
    let Φ : (Fin d → ℂ) → ℙ ℂ (Fin (d + 1) → ℂ) :=
      unitaryBiholomorph d U ∘ (affineChart (K := ℂ) 0).symm
    have hΦ_hol :
        IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ Φ := hcomp_chart U
    have hΦR : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Φ :=
      hΦ_hol.restrictScalars ℝ
    have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr
      (hΦ_hol.contMDiff.mdifferentiable (by simp))
    have hcomm := (isPseudoholomorphic_iff.mp hJ 0).mfderiv_apply_commute
    have hpull_Φ : SmoothForm.mpullback Φ hΦR.contMDiff (fubiniStudyKahlerForm d) =
        SmoothForm.mpullback (affineChart (K := ℂ) 0).symm
          (contMDiff_affineChart_symm_real 0 ∞) (fubiniStudyKahlerForm d) := by
      change
        SmoothForm.mpullback (unitaryBiholomorph d U ∘ (affineChart (K := ℂ) 0).symm) _ _ = _
      rw [← SmoothForm.mpullback_mpullback (affineChart (K := ℂ) 0).symm
        (unitaryBiholomorph d U) (contMDiff_affineChart_symm_real 0 ∞)
        ((unitaryBiholomorph d U).isLocalDiffeomorph.restrictScalars ℝ).contMDiff,
        mpullback_unitaryBiholomorph_fubiniStudyKahlerForm]
    intro v w
    obtain ⟨v₀, rfl⟩ := (hΦR.isInvertible_mfderiv (by simp) 0).surjective v
    obtain ⟨w₀, rfl⟩ := (hΦR.isInvertible_mfderiv (by simp) 0).surjective w
    change (fubiniStudyKahlerForm d).eval₂ (Φ 0) _ _ =
      (fubiniStudyKahlerForm d).eval₂ (Φ 0) _ _
    rw [← hcomm v₀, ← hcomm w₀,
      ← SmoothForm.eval₂_mpullback Φ hΦR.contMDiff,
      ← SmoothForm.eval₂_mpullback Φ hΦR.contMDiff, hpull_Φ,
      mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂,
      mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂]
    have hJ0 (y : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
        NormedSpace.fromTangentSpace (0 : Fin d → ℂ)
          (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) 0 y) =
          Complex.I • NormedSpace.fromTangentSpace (0 : Fin d → ℂ) y :=
      ofComplexManifold_apply (E := Fin d → ℂ) (0 : Fin d → ℂ) y
    rw [hJ0 v₀, hJ0 w₀, fsHerm_smul_left, fsHerm_smul_right, Complex.conj_I]
    ring_nf
    simp
  · rw [SmoothTwoForm.tames_iff]
    intro x
    obtain ⟨U, rfl⟩ := exists_unitaryAction_eq x
    rw [← hcomp_zero U]
    let Φ : (Fin d → ℂ) → ℙ ℂ (Fin (d + 1) → ℂ) :=
      unitaryBiholomorph d U ∘ (affineChart (K := ℂ) 0).symm
    have hΦ_hol :
        IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ Φ := hcomp_chart U
    have hΦR : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Φ :=
      hΦ_hol.restrictScalars ℝ
    have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr
      (hΦ_hol.contMDiff.mdifferentiable (by simp))
    have hcomm := (isPseudoholomorphic_iff.mp hJ 0).mfderiv_apply_commute
    have hpull_Φ : SmoothForm.mpullback Φ hΦR.contMDiff (fubiniStudyKahlerForm d) =
        SmoothForm.mpullback (affineChart (K := ℂ) 0).symm
          (contMDiff_affineChart_symm_real 0 ∞) (fubiniStudyKahlerForm d) := by
      change
        SmoothForm.mpullback (unitaryBiholomorph d U ∘ (affineChart (K := ℂ) 0).symm) _ _ = _
      rw [← SmoothForm.mpullback_mpullback (affineChart (K := ℂ) 0).symm
        (unitaryBiholomorph d U) (contMDiff_affineChart_symm_real 0 ∞)
        ((unitaryBiholomorph d U).isLocalDiffeomorph.restrictScalars ℝ).contMDiff,
        mpullback_unitaryBiholomorph_fubiniStudyKahlerForm]
    intro v hv
    obtain ⟨v₀, rfl⟩ := (hΦR.isInvertible_mfderiv (by simp) 0).surjective v
    have hv₀ : NormedSpace.fromTangentSpace (0 : Fin d → ℂ) v₀ ≠ 0 := by
      intro h0
      apply hv
      have h0' : v₀ = 0 := (NormedSpace.fromTangentSpace (0 : Fin d → ℂ)).injective
        (h0.trans (map_zero _).symm)
      simp [h0']
    change 0 < (fubiniStudyKahlerForm d).eval₂ (Φ 0) _ _
    rw [← hcomm v₀, ← SmoothForm.eval₂_mpullback Φ hΦR.contMDiff, hpull_Φ,
      mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂]
    have hJ0 : NormedSpace.fromTangentSpace (0 : Fin d → ℂ)
        (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ) 0 v₀) =
        Complex.I • NormedSpace.fromTangentSpace (0 : Fin d → ℂ) v₀ :=
      ofComplexManifold_apply (E := Fin d → ℂ) (0 : Fin d → ℂ) v₀
    rw [hJ0, fsHerm_smul_right, Complex.conj_I, fsHerm_zero, fsHinner_self_eq_sum_norm_sq]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv₀
    have hpos :
        0 < ∑ k : Fin d, ‖NormedSpace.fromTangentSpace (0 : Fin d → ℂ) v₀ k‖ ^ 2 :=
      Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
        ⟨j, Finset.mem_univ j, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
    have hval : ∀ r : ℝ, -(-Complex.I * (2 * (r : ℂ))).im = 2 * r := fun r ↦ by
      simp [Complex.mul_im]
    rw [hval]
    linarith

/-- Pullback of `fubiniStudyKahlerForm d` along any standard affine chart `(affineChart i).symm`
evaluates to `-(fsHerm z u v).im`. -/
theorem mpullback_affineChart_symm_fubiniStudyKahlerForm_eval₂ {d : ℕ} (i : Fin (d + 1))
    (z : Fin d → ℂ) (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    (SmoothForm.mpullback (affineChart (K := ℂ) i).symm
      (contMDiff_affineChart_symm_real i ∞) (fubiniStudyKahlerForm d)).eval₂ z u v =
      -(fsHerm z (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z v)).im := by
  let f : Fin (d + 1) → Fin (d + 1) := Fin.cases i i.succAbove
  have hf_inj : Function.Injective f := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ b' =>
        simp only [f, Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd hab.symm (Fin.succAbove_ne i b')
    | succ a' =>
      induction b using Fin.cases with
      | zero =>
        simp only [f, Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd hab (Fin.succAbove_ne i a')
      | succ b' =>
        simp only [f, Fin.cases_succ] at hab
        exact congrArg Fin.succ (Fin.succAbove_right_injective hab)
  have hf_bij : Function.Bijective f := ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective f hf_bij
  have hσ_apply (x : Fin (d + 1)) : σ x = f x := Equiv.ofBijective_apply f hf_bij x
  let U : Matrix.unitaryGroup (Fin (d + 1)) ℂ := Matrix.permutationUnitary σ
  have hU_chart : (affineChart (K := ℂ) i).symm =
      unitaryBiholomorph d U ∘ (affineChart (K := ℂ) 0).symm := by
    funext w
    rw [Function.comp_apply, affineChart_symm_apply, affineChart_symm_apply,
      unitaryBiholomorph_mk]
    congr 1
    ext k
    have hmul : ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
        Fin.insertNth (α := fun _ ↦ ℂ) 0 1 w) k =
        Fin.insertNth (α := fun _ ↦ ℂ) 0 1 w (σ⁻¹ k) := by
      simp only [U, Matrix.coe_permutationUnitary, Matrix.permMatrix_mulVec, Function.comp_apply]
    rw [hmul]
    induction k using i.succAboveCases with
    | x =>
      have hσ : σ⁻¹ i = 0 := σ.symm_apply_eq.mpr (by rw [hσ_apply]; rfl)
      rw [hσ]; simp
    | p j =>
      have hσ : σ⁻¹ (i.succAbove j) = j.succ :=
        σ.symm_apply_eq.mpr (by rw [hσ_apply]; simp [f])
      rw [hσ]; simp
  have hU_sm :
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (unitaryBiholomorph d U) :=
    ((unitaryBiholomorph d U).isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  have hpull : SmoothForm.mpullback (affineChart (K := ℂ) i).symm
      (contMDiff_affineChart_symm_real i ∞) (fubiniStudyKahlerForm d) =
      SmoothForm.mpullback (affineChart (K := ℂ) 0).symm
        (contMDiff_affineChart_symm_real 0 ∞) (fubiniStudyKahlerForm d) := by
    have hcongr : SmoothForm.mpullback (affineChart (K := ℂ) i).symm
        (contMDiff_affineChart_symm_real i ∞) (fubiniStudyKahlerForm d) =
        SmoothForm.mpullback (unitaryBiholomorph d U ∘ (affineChart (K := ℂ) 0).symm)
          (hU_sm.comp (contMDiff_affineChart_symm_real 0 ∞)) (fubiniStudyKahlerForm d) := by
      ext y a
      simp only [SmoothForm.coe_mpullback, hU_chart]
    rw [hcongr, ← SmoothForm.mpullback_mpullback (affineChart (K := ℂ) 0).symm
      (unitaryBiholomorph d U) (contMDiff_affineChart_symm_real 0 ∞) hU_sm,
      mpullback_unitaryBiholomorph_fubiniStudyKahlerForm]
  rw [hpull, mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂]

/-- The global **Fubini–Study Riemannian metric** on `ℙ ℂ (Fin (d + 1) → ℂ)` induced by
`fubiniStudyKahlerForm d` and the canonical complex structure:
`g_FS(u, v) = ω_FS(u, J v)`. -/
def fubiniStudyMetric (d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : ℙ ℂ (Fin (d + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
  (isKahler_fubiniStudyKahlerForm d).toContMDiffRiemannianMetric

/-- Definitional unfolding of `TauCeti.fubiniStudyMetric`. -/
theorem fubiniStudyMetric_def (d : ℕ) :
    fubiniStudyMetric d = (isKahler_fubiniStudyKahlerForm d).toContMDiffRiemannianMetric := rfl

/-- Canonical Fubini–Study `RiemannianBundle` instance on `ℙ ℂ (Fin (d + 1) → ℂ)`. -/
instance instRiemannianBundleProjectivization (d : ℕ) :
    RiemannianBundle
      (fun x : ℙ ℂ (Fin (d + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
  ⟨(fubiniStudyMetric d).toRiemannianMetric⟩

/-- Smoothness (`C^∞`) of the Fubini–Study Riemannian metric bundle on
`ℙ ℂ (Fin (d + 1) → ℂ)`. -/
instance instIsContMDiffRiemannianBundleProjectivization (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : ℙ ℂ (Fin (d + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
  Bundle.instIsContMDiffRiemannianBundle (fubiniStudyMetric d)

/-- Pointwise inner product formula `⟪u, v⟫_ℝ = ω_FS(u, J v)` on
`ℙ ℂ (Fin (d + 1) → ℂ)`. -/
theorem fubiniStudy_inner_eq_eval₂_J {d : ℕ} (x : ℙ ℂ (Fin (d + 1) → ℂ))
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    inner ℝ u v =
      (fubiniStudyKahlerForm d).eval₂ x u
        (ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ)) x v) :=
  (isKahler_fubiniStudyKahlerForm d).toContMDiffRiemannianMetric_inner x u v

/-- The canonical complex structure on `ℙ ℂ (Fin (d + 1) → ℂ)` is a Kähler structure
(`∇ J = 0`) with respect to the Fubini–Study Riemannian metric. -/
theorem isKahlerStructure_fubiniStudy (d : ℕ) :
    (ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ))).IsKahlerStructure :=
  isKahlerStructure_ofComplexManifold (isKahler_fubiniStudyKahlerForm d)

/-- Every unitary transformation `U ∈ U(d + 1)` preserves the Fubini–Study Riemannian inner
product on tangent spaces. -/
theorem unitaryAction_isRiemannianIsometry {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (x : ℙ ℂ (Fin (d + 1) → ℂ)) (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    inner ℝ
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryBiholomorph d U) x u)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryBiholomorph d U) x v) =
      inner ℝ u v := by
  have hJ := PaperLib.Diffeomorph.isPseudoholomorphic_ofComplexManifold (unitaryBiholomorph d U)
  have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v
  have hU_smooth :
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (unitaryBiholomorph d U) :=
    ((unitaryBiholomorph d U).isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  rw [fubiniStudy_inner_eq_eval₂_J, fubiniStudy_inner_eq_eval₂_J, ← hcomm,
    ← SmoothForm.eval₂_mpullback (unitaryBiholomorph d U) hU_smooth,
    mpullback_unitaryBiholomorph_fubiniStudyKahlerForm]

/-- Bundled global `RiemannianIsometry` of `ℙ ℂ (Fin (d + 1) → ℂ)` induced by
`U : Matrix.unitaryGroup (Fin (d + 1)) ℂ`. -/
def unitaryRiemannianIsometry (d : ℕ) (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) :
    RiemannianIsometry 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (ℙ ℂ (Fin (d + 1) → ℂ)) (ℙ ℂ (Fin (d + 1) → ℂ)) where
  toDiffeomorph := PaperLib.Diffeomorph.toRealDiffHom (unitaryBiholomorph d U)
  inner_mfderiv' x u v := by
    rw [PaperLib.Diffeomorph.coe_toRealDiffHom]
    exact unitaryAction_isRiemannianIsometry U x u v

@[simp, grind =]
theorem coe_unitaryRiemannianIsometry (d : ℕ) (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ) :
    ⇑(unitaryRiemannianIsometry d U) = unitaryBiholomorph d U := by
  rw [← RiemannianIsometry.coe_toDiffeomorph]
  exact PaperLib.Diffeomorph.coe_toRealDiffHom (unitaryBiholomorph d U)

end UnitaryAndKahler
end TauCeti
