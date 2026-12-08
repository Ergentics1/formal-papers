/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.EddingtonFinkelstein
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Null Geometry of Codimension-Two Surfaces, Trapped Surfaces, and Raychaudhuri Focusing

Null normal pairs, horizontal orthogonal splittings, null second fundamental forms, null
expansions, trace-free shears, closed trapped surfaces, Raychaudhuri focusing, and Schwarzschild
Eddington--Finkelstein trapped and non-trapped witnesses.

## Main declarations

* `TauCeti.Manifold.IsNullNormalPair`, `TauCeti.Manifold.IsFutureNullNormalPair`,
  `TauCeti.Manifold.isNullNormalPair_smul_inv`, `TauCeti.Manifold.isFutureNullNormalPair_smul_inv`.
* `TauCeti.Manifold.nullPerp`, `TauCeti.Manifold.nullProj`,
  `TauCeti.Manifold.IsNullNormalPair.isCompl_span_nullPerp`,
  `TauCeti.Manifold.IsNullNormalPair.posDef_restrict_nullPerp`,
  `TauCeti.Manifold.IsLorentzianMetric.pos_of_mem_nullPerp`.
* `TauCeti.Manifold.nullExpansion`, `TauCeti.Manifold.traceFreeShear`,
  `TauCeti.Manifold.nullExpansion_traceFreeShear_eq_zero`, `TauCeti.Manifold.bilinInner`,
  `TauCeti.Manifold.bilinNormSq`, `TauCeti.Manifold.bilinNormSq_eq_traceFreeShear_add`,
  `TauCeti.Manifold.sq_nullExpansion_div_finrank_le_bilinNormSq`.
* `TauCeti.Manifold.IsTrappedAt`, `TauCeti.Manifold.IsMarginallyOuterTrappedAt`,
  `TauCeti.Manifold.inducedMetric`, `TauCeti.Manifold.nullSecondFundForm`,
  `TauCeti.Manifold.IsClosedTrappedSurface`, `TauCeti.Manifold.raychaudhuri_neg_of_integral_bound`.
* `TauCeti.Manifold.schwarzschildLapse`, `TauCeti.Manifold.schwarzschildNullIn`,
  `TauCeti.Manifold.schwarzschildNullOut`, `TauCeti.Manifold.efSphereMetric`,
  `TauCeti.Manifold.efSphereNullSecondFundForm`,
  `TauCeti.Manifold.nullExpansion_schwarzschildNullOut`,
  `TauCeti.Manifold.nullExpansion_schwarzschildNullIn`,
  `TauCeti.Manifold.isTrappedAt_schwarzschild`, `TauCeti.Manifold.not_isTrappedAt_minkowski_ef`,
  `TauCeti.Manifold.not_isTrappedAt_schwarzschild_exterior`.
-/

@[expose] public section
noncomputable section
open Bundle Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff Manifold
namespace TauCeti.Manifold

/-! ### 1. Null Normal Pairs and Horizontal Orthogonal Splitting -/

section NullNormalPairs
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem pos_mul_neg_iff {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg ha h⟩

/-- A pair `(e₃, e₄)` is a **null normal pair** for `B` if `B e₃ e₃ = 0`, `B e₄ e₄ = 0`,
and `B e₃ e₄ = -2`. -/
def IsNullNormalPair (B : LinearMap.BilinForm ℝ V) (e₃ e₄ : V) : Prop :=
  B e₃ e₃ = 0 ∧ B e₄ e₄ = 0 ∧ B e₃ e₄ = -2

@[simp, grind =] theorem isNullNormalPair_iff (B : LinearMap.BilinForm ℝ V) (e₃ e₄ : V) :
    IsNullNormalPair B e₃ e₄ ↔ B e₃ e₃ = 0 ∧ B e₄ e₄ = 0 ∧ B e₃ e₄ = -2 := Iff.rfl

/-- Swapping a null normal pair preserves `IsNullNormalPair` when `B` is symmetric. -/
theorem IsNullNormalPair.symm {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) {e₃ e₄ : V}
    (hp : IsNullNormalPair B e₃ e₄) : IsNullNormalPair B e₄ e₃ :=
  ⟨hp.2.1, hp.1, (hB.eq e₄ e₃).trans hp.2.2⟩

/-- The first vector of a null normal pair is nonzero. -/
theorem IsNullNormalPair.e₃_ne_zero {B : LinearMap.BilinForm ℝ V} {e₃ e₄ : V}
    (hp : IsNullNormalPair B e₃ e₄) : e₃ ≠ 0 := by
  rintro rfl; have h := hp.2.2; simp only [map_zero, LinearMap.zero_apply] at h; norm_num at h

/-- The second vector of a null normal pair is nonzero. -/
theorem IsNullNormalPair.e₄_ne_zero {B : LinearMap.BilinForm ℝ V} {e₃ e₄ : V}
    (hp : IsNullNormalPair B e₃ e₄) : e₄ ≠ 0 := by
  rintro rfl; have h := hp.2.2; simp only [map_zero] at h; norm_num at h

/-- Any null normal pair for a symmetric bilinear form is linearly independent. -/
theorem IsNullNormalPair.linearIndependent {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {e₃ e₄ : V} (hp : IsNullNormalPair B e₃ e₄) : LinearIndependent ℝ ![e₃, e₄] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hsum : c 0 • e₃ + c 1 • e₄ = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hc
  have h0 : B e₃ (c 0 • e₃ + c 1 • e₄) = 0 := by rw [hsum, map_zero]
  have h1 : B e₄ (c 0 • e₃ + c 1 • e₄) = 0 := by rw [hsum, map_zero]
  simp only [map_add, map_smul, smul_eq_mul, hp.1, hp.2.1, hp.2.2, hB.eq e₄ e₃] at h0 h1
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  fin_cases i <;> assumption

/-- Boost invariance of `IsNullNormalPair` under `(s • e₃, s⁻¹ • e₄)` for any `s ≠ 0`. -/
theorem isNullNormalPair_smul_inv (B : LinearMap.BilinForm ℝ V) (e₃ e₄ : V) {s : ℝ}
    (hs : s ≠ 0) : IsNullNormalPair B (s • e₃) (s⁻¹ • e₄) ↔ IsNullNormalPair B e₃ e₄ := by
  simp only [isNullNormalPair_iff, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨fun ⟨h3, h4, h34⟩ ↦ ?_, fun ⟨h3, h4, h34⟩ ↦ ⟨by simp [h3], by simp [h4], ?_⟩⟩
  · have hprod : (s * s⁻¹) * B e₃ e₄ = -2 := by linear_combination h34
    rw [mul_inv_cancel₀ hs, one_mul] at hprod
    exact ⟨(mul_eq_zero.mp (by linear_combination h3 : (s * s) * B e₃ e₃ = 0)).resolve_left
        (mul_ne_zero hs hs),
      (mul_eq_zero.mp (by linear_combination h4 : (s⁻¹ * s⁻¹) * B e₄ e₄ = 0)).resolve_left
        (mul_ne_zero (inv_ne_zero hs) (inv_ne_zero hs)), hprod⟩
  · rw [show s⁻¹ * (s * B e₃ e₄) = (s * s⁻¹) * B e₃ e₄ by ring, mul_inv_cancel₀ hs, h34, one_mul]

/-- The sum `e₃ + e₄` of a null normal pair has squared norm `-4`, hence is timelike. -/
theorem IsNullNormalPair.add_self_apply {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {e₃ e₄ : V} (hp : IsNullNormalPair B e₃ e₄) : B (e₃ + e₄) (e₃ + e₄) = -4 := by
  simp only [map_add, LinearMap.add_apply, hp.1, hp.2.1, hp.2.2, hB.eq e₄ e₃]; norm_num

/-- For symmetric `B`, the sum `e₃ + e₄` of a null normal pair is strictly timelike. -/
theorem IsNullNormalPair.add_timelike {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {e₃ e₄ : V} (hp : IsNullNormalPair B e₃ e₄) : B (e₃ + e₄) (e₃ + e₄) < 0 := by
  rw [hp.add_self_apply hB]; norm_num

/-- A null normal pair `(e₃, e₄)` is **future-pointing** w.r.t. `τ` if `B τ e₃ < 0 ∧ B τ e₄ < 0`. -/
def IsFutureNullNormalPair (B : LinearMap.BilinForm ℝ V) (τ e₃ e₄ : V) : Prop :=
  IsNullNormalPair B e₃ e₄ ∧ B τ e₃ < 0 ∧ B τ e₄ < 0

@[simp, grind =] theorem isFutureNullNormalPair_iff
    (B : LinearMap.BilinForm ℝ V) (τ e₃ e₄ : V) :
    IsFutureNullNormalPair B τ e₃ e₄ ↔ IsNullNormalPair B e₃ e₄ ∧ B τ e₃ < 0 ∧ B τ e₄ < 0 :=
  Iff.rfl

/-- Positive boost invariance of `IsFutureNullNormalPair` under `(s • e₃, s⁻¹ • e₄)` (`0 < s`). -/
theorem isFutureNullNormalPair_smul_inv (B : LinearMap.BilinForm ℝ V) (τ e₃ e₄ : V) {s : ℝ}
    (hs : 0 < s) :
    IsFutureNullNormalPair B τ (s • e₃) (s⁻¹ • e₄) ↔ IsFutureNullNormalPair B τ e₃ e₄ := by
  simp only [isFutureNullNormalPair_iff, isNullNormalPair_smul_inv B e₃ e₄ hs.ne', map_smul,
    smul_eq_mul, pos_mul_neg_iff hs, pos_mul_neg_iff (inv_pos.mpr hs)]

/-- The **horizontal orthogonal complement** `{v | B e₃ v = 0 ∧ B e₄ v = 0}` of `(e₃, e₄)`. -/
def nullPerp (B : LinearMap.BilinForm ℝ V) (e₃ e₄ : V) : Submodule ℝ V where
  carrier := {v : V | B e₃ v = 0 ∧ B e₄ v = 0}
  add_mem' ha hb := ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨map_zero _, map_zero _⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

theorem nullPerp_def (B : LinearMap.BilinForm ℝ V) (e₃ e₄ : V) :
    (nullPerp B e₃ e₄ : Set V) = {v : V | B e₃ v = 0 ∧ B e₄ v = 0} := rfl

@[simp, grind =] theorem mem_nullPerp_iff (B : LinearMap.BilinForm ℝ V) (e₃ e₄ v : V) :
    v ∈ nullPerp B e₃ e₄ ↔ B e₃ v = 0 ∧ B e₄ v = 0 := Iff.rfl

/-- Horizontal orthogonal complement `nullPerp` is invariant under boost `(s • e₃, s⁻¹ • e₄)`
for any `s ≠ 0`. -/
theorem nullPerp_smul_inv (B : LinearMap.BilinForm ℝ V) (e₃ e₄ : V) {s : ℝ} (hs : s ≠ 0) :
    nullPerp B (s • e₃) (s⁻¹ • e₄) = nullPerp B e₃ e₄ := by
  ext v; simp only [mem_nullPerp_iff, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hs,
    inv_ne_zero hs, false_or]

/-- The **canonical null projection** `v ↦ v + (B e₄ v / 2) • e₃ + (B e₃ v / 2) • e₄`. -/
def nullProj (B : LinearMap.BilinForm ℝ V) (e₃ e₄ : V) : V →ₗ[ℝ] V where
  toFun v := v + (B e₄ v / 2) • e₃ + (B e₃ v / 2) • e₄
  map_add' _ _ := by simp only [map_add, add_div, add_smul]; abel
  map_smul' _ _ := by simp only [map_smul, smul_eq_mul, mul_div_assoc, RingHom.id_apply,
    smul_add, smul_smul]

theorem nullProj_def (B : LinearMap.BilinForm ℝ V) (e₃ e₄ : V) (v : V) :
    nullProj B e₃ e₄ v = v + (B e₄ v / 2) • e₃ + (B e₃ v / 2) • e₄ := rfl

@[simp, grind =] theorem nullProj_apply (B : LinearMap.BilinForm ℝ V) (e₃ e₄ v : V) :
    nullProj B e₃ e₄ v = v + (B e₄ v / 2) • e₃ + (B e₃ v / 2) • e₄ := rfl

/-- Canonical null projection `nullProj` is invariant under boost `(s • e₃, s⁻¹ • e₄)`
for any `s ≠ 0`. -/
theorem nullProj_smul_inv (B : LinearMap.BilinForm ℝ V) (e₃ e₄ : V) {s : ℝ} (hs : s ≠ 0) :
    nullProj B (s • e₃) (s⁻¹ • e₄) = nullProj B e₃ e₄ := by
  ext v; simp only [nullProj_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
  rw [show s⁻¹ * B e₄ v / 2 * s = B e₄ v / 2 by field_simp [hs],
    show s * B e₃ v / 2 * s⁻¹ = B e₃ v / 2 by field_simp [hs]]

/-- `nullProj` acts as the identity on `nullPerp`. -/
theorem nullProj_eq_self_of_mem (B : LinearMap.BilinForm ℝ V) {e₃ e₄ v : V}
    (hv : v ∈ nullPerp B e₃ e₄) : nullProj B e₃ e₄ v = v := by
  rw [mem_nullPerp_iff] at hv; simp [nullProj_apply, hv.1, hv.2]

/-- `nullProj` annihilates the second vector `e₄` of a null normal pair. -/
theorem nullProj_e₄ {B : LinearMap.BilinForm ℝ V} {e₃ e₄ : V}
    (hp : IsNullNormalPair B e₃ e₄) : nullProj B e₃ e₄ e₄ = 0 := by
  simp only [nullProj_apply, hp.2.1, zero_div, zero_smul, add_zero, hp.2.2]
  rw [show (-2 : ℝ) / 2 = -1 by norm_num, neg_one_smul, add_neg_cancel]

/-- Pairing `nullProj B e₃ e₄ v` on the left with `u ∈ nullPerp` equals `B v u`. -/
theorem apply_nullProj_left {B : LinearMap.BilinForm ℝ V} {e₃ e₄ u : V}
    (hu : u ∈ nullPerp B e₃ e₄) (v : V) : B (nullProj B e₃ e₄ v) u = B v u := by
  rw [mem_nullPerp_iff] at hu; simp only [nullProj_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hu.1, hu.2, mul_zero, add_zero]

section NullSplitting
variable {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) {e₃ e₄ : V}
include hB
/-- For symmetric `B` and a null normal pair `(e₃, e₄)`, `nullProj` maps into `nullPerp`. -/
theorem nullProj_mem_nullPerp (hp : IsNullNormalPair B e₃ e₄) (v : V) :
    nullProj B e₃ e₄ v ∈ nullPerp B e₃ e₄ := by
  rw [mem_nullPerp_iff, nullProj_apply]
  exact ⟨by simp only [map_add, map_smul, smul_eq_mul, hp.1, hp.2.2]; ring,
    by simp only [map_add, map_smul, smul_eq_mul, hp.2.1, hB.eq e₄ e₃, hp.2.2]; ring⟩

/-- For symmetric `B` and a null normal pair `(e₃, e₄)`, `nullProj` annihilates `e₃`. -/
theorem nullProj_e₃ (hp : IsNullNormalPair B e₃ e₄) : nullProj B e₃ e₄ e₃ = 0 := by
  simp only [nullProj_apply, hB.eq e₄ e₃, hp.2.2, hp.1, zero_div, zero_smul, add_zero]
  rw [show (-2 : ℝ) / 2 = -1 by norm_num, neg_one_smul, add_neg_cancel]

/-- For symmetric `B` and a null normal pair `(e₃, e₄)`, `nullProj` fixes `v` iff
`v ∈ nullPerp`. -/
theorem nullProj_eq_self_iff (hp : IsNullNormalPair B e₃ e₄) {v : V} :
    nullProj B e₃ e₄ v = v ↔ v ∈ nullPerp B e₃ e₄ :=
  ⟨fun h ↦ h ▸ nullProj_mem_nullPerp hB hp v, fun h ↦ nullProj_eq_self_of_mem B h⟩

/-- For symmetric `B` and a null normal pair `(e₃, e₄)`, `nullProj` is idempotent. -/
theorem nullProj_nullProj (hp : IsNullNormalPair B e₃ e₄) (v : V) :
    nullProj B e₃ e₄ (nullProj B e₃ e₄ v) = nullProj B e₃ e₄ v :=
  nullProj_eq_self_of_mem B (nullProj_mem_nullPerp hB hp v)

/-- For symmetric `B` and a null normal pair `(e₃, e₄)`, projecting both arguments of `B`
reduces to projecting the first argument. -/
theorem apply_nullProj_nullProj (hp : IsNullNormalPair B e₃ e₄) (u v : V) :
    B (nullProj B e₃ e₄ u) (nullProj B e₃ e₄ v) = B (nullProj B e₃ e₄ u) v := by
  rw [hB.eq _ (nullProj B e₃ e₄ v), apply_nullProj_left (nullProj_mem_nullPerp hB hp u) v, hB.eq]

/-- Direct-sum splitting `V = span {e₃, e₄} ⊕ nullPerp B e₃ e₄` for a null normal pair. -/
theorem IsNullNormalPair.isCompl_span_nullPerp (hp : IsNullNormalPair B e₃ e₄) :
    IsCompl (Submodule.span ℝ ({e₃, e₄} : Set V)) (nullPerp B e₃ e₄) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]; refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]; intro v ⟨hspan, hperp⟩
    have hv := (Submodule.span_le.mpr (by
      rintro x (rfl | rfl) <;> [exact nullProj_e₃ hB hp; exact nullProj_e₄ hp]) :
      Submodule.span ℝ ({e₃, e₄} : Set V) ≤ LinearMap.ker (nullProj B e₃ e₄)) hspan
    rw [LinearMap.mem_ker, nullProj_eq_self_of_mem B hperp] at hv; rw [hv]; rfl
  · rw [eq_top_iff]; intro v _; rw [Submodule.mem_sup]
    refine ⟨-(B e₄ v / 2) • e₃ - (B e₃ v / 2) • e₄, Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))),
      nullProj B e₃ e₄ v, nullProj_mem_nullPerp hB hp v,
      by simp only [nullProj_apply, neg_smul]; abel⟩

/-- Codimension-two dimension formula `finrank (nullPerp B e₃ e₄) + 2 = finrank V`. -/
theorem IsNullNormalPair.finrank_nullPerp [FiniteDimensional ℝ V]
    (hp : IsNullNormalPair B e₃ e₄) :
    Module.finrank ℝ (nullPerp B e₃ e₄) + 2 = Module.finrank ℝ V := by
  have hsum := Submodule.finrank_add_eq_of_isCompl (hp.isCompl_span_nullPerp hB)
  have hset : ({e₃, e₄} : Set V) = Set.range ![e₃, e₄] := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({e₃, e₄} : Set V)) = 2 := by
    rw [hset, finrank_span_eq_card (hp.linearIndependent hB), Fintype.card_fin]
  omega
end NullSplitting

section LorentzianPosDef
variable [FiniteDimensional ℝ V]
/-- If `sigNeg B.toQuadraticMap = 1` and `B T T < 0`, any `u ⊥ T` has `0 ≤ B u u`. -/
theorem nonneg_of_ortho_timelike_of_sigNeg_eq_one {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hsig : sigNeg B.toQuadraticMap = 1) {T u : V} (hT : B T T < 0) (hu : B T u = 0) :
    0 ≤ B u u := by
  by_contra hlt; push Not at hlt
  have hortho : B.iIsOrtho (![T, u] : Fin 2 → V) := by
    rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hu | (rw [hB.eq]; exact hu)
  have hcard := LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B hortho
    (fun i ↦ by fin_cases i <;> assumption)
  rw [Fintype.card_fin, hsig] at hcard; omega

/-- For nondegenerate `B` with `sigNeg = 1` and `B T T < 0`, nonzero `u ⊥ T` has `B u u > 0`. -/
theorem pos_of_ortho_timelike_of_sigNeg_eq_one {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hsig : sigNeg B.toQuadraticMap = 1) {T u : V}
    (hT : B T T < 0) (hu : B T u = 0) (hu0 : u ≠ 0) : 0 < B u u := by
  refine lt_of_le_of_ne (nonneg_of_ortho_timelike_of_sigNeg_eq_one hB hsig hT hu) fun hz ↦ ?_
  have hortho_perp : ∀ w : V, B T w = 0 → B u w = 0 := fun w hw ↦ by
    by_contra huw; set t : ℝ := -(B w w + 1) / (2 * B u w)
    have hval := nonneg_of_ortho_timelike_of_sigNeg_eq_one hB hsig hT
      (by simp only [map_add, map_smul, smul_eq_mul, hu, hw, mul_zero, add_zero] :
        B T (t • u + w) = 0)
    have hexp : B (t • u + w) (t • u + w) = 2 * t * B u w + B w w := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hz.symm, hB.eq w u]; ring
    have hcalc : 2 * t * B u w + B w w = -1 := by dsimp only [t]; field_simp [huw]; ring
    linarith
  refine hu0 (hnd.1 u fun v ↦ ?_); set α : ℝ := B T v / B T T
  have hw : B T (v - α • T) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, α]; field_simp [hT.ne]; ring
  rw [show v = α • T + (v - α • T) by simp, map_add, map_smul, smul_eq_mul, hB.eq u T, hu,
    hortho_perp _ hw, mul_zero, add_zero]

/-- **Positive definiteness on `nullPerp`.** When `sigNeg = 1`, `B` restricted to `nullPerp` of
any null normal pair is strictly positive definite. -/
theorem IsNullNormalPair.pos_of_mem_nullPerp {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hsig : sigNeg B.toQuadraticMap = 1) {e₃ e₄ : V}
    (hp : IsNullNormalPair B e₃ e₄) {u : V} (hu : u ∈ nullPerp B e₃ e₄) (hu0 : u ≠ 0) :
    0 < B u u := by
  rw [mem_nullPerp_iff] at hu
  exact pos_of_ortho_timelike_of_sigNeg_eq_one hB hnd hsig (hp.add_timelike hB)
    (by simp only [map_add, LinearMap.add_apply, hu.1, hu.2, add_zero]) hu0

/-- When `B` is symmetric, nondegenerate, and `sigNeg B.toQuadraticMap = 1`, `B` restricts to
a positive-definite quadratic form on `nullPerp B e₃ e₄`. -/
theorem IsNullNormalPair.posDef_restrict_nullPerp {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hsig : sigNeg B.toQuadraticMap = 1) {e₃ e₄ : V}
    (hp : IsNullNormalPair B e₃ e₄) :
    (B.restrict (nullPerp B e₃ e₄)).toQuadraticMap.PosDef := fun u hu0 ↦
  hp.pos_of_mem_nullPerp hB hnd hsig u.2 (fun h ↦ hu0 (Subtype.ext h))

/-- When `B` is symmetric, nondegenerate, and `sigNeg B.toQuadraticMap = 1`, `B` restricts to
a nondegenerate bilinear form on `nullPerp B e₃ e₄`. -/
theorem IsNullNormalPair.nondegenerate_restrict_nullPerp {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hsig : sigNeg B.toQuadraticMap = 1) {e₃ e₄ : V}
    (hp : IsNullNormalPair B e₃ e₄) : (B.restrict (nullPerp B e₃ e₄)).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun u hu ↦ by
    by_contra hu0; exact (hp.posDef_restrict_nullPerp hB hnd hsig u hu0).ne' (hu u)
end LorentzianPosDef

section ManifoldNullBridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
/-- The first vector of a null normal pair for `g x` is lightlike. -/
theorem IsNullNormalPair.isLightlikeVector_left
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {x : X} {e₃ e₄ : TangentSpace I x}
    (hp : IsNullNormalPair (g x).toBilinForm e₃ e₄) : IsLightlikeVector g x e₃ :=
  (isLightlikeVector_iff g x e₃).2 ⟨hp.1, hp.e₃_ne_zero⟩

/-- The second vector of a null normal pair for `g x` is lightlike. -/
theorem IsNullNormalPair.isLightlikeVector_right
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {x : X} {e₃ e₄ : TangentSpace I x}
    (hp : IsNullNormalPair (g x).toBilinForm e₃ e₄) : IsLightlikeVector g x e₄ :=
  (isLightlikeVector_iff g x e₄).2 ⟨hp.2.1, hp.e₄_ne_zero⟩

/-- The first vector of a future null normal pair for `g x` is future-causal. -/
theorem IsFutureNullNormalPair.isFutureCausalVector_left
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g} {x : X}
    {e₃ e₄ : TangentSpace I x} (hp : IsFutureNullNormalPair (g x).toBilinForm (τ x) e₃ e₄) :
    IsFutureCausalVector τ x e₃ := (isFutureCausalVector_iff τ x e₃).2 ⟨hp.1.1.le, hp.2.1⟩

/-- The second vector of a future null normal pair for `g x` is future-causal. -/
theorem IsFutureNullNormalPair.isFutureCausalVector_right
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g} {x : X}
    {e₃ e₄ : TangentSpace I x} (hp : IsFutureNullNormalPair (g x).toBilinForm (τ x) e₃ e₄) :
    IsFutureCausalVector τ x e₄ := (isFutureCausalVector_iff τ x e₄).2 ⟨hp.1.2.1.le, hp.2.2⟩

/-- The sum `e₃ + e₄` of a future null normal pair for `g x` is future-timelike. -/
theorem IsFutureNullNormalPair.add_isFutureTimelikeVector
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g} {x : X}
    {e₃ e₄ : TangentSpace I x} (hp : IsFutureNullNormalPair (g x).toBilinForm (τ x) e₃ e₄) :
    IsFutureTimelikeVector τ x (e₃ + e₄) := (isFutureTimelikeVector_iff τ x (e₃ + e₄)).2
  ⟨hp.1.add_timelike (g.symm x), by rw [map_add]; exact add_neg hp.2.1 hp.2.2⟩

/-- For a Lorentzian metric `g`, any nonzero vector in `nullPerp (g x).toBilinForm e₃ e₄` has
strictly positive `g x` squared norm. -/
theorem IsLorentzianMetric.pos_of_mem_nullPerp [FiniteDimensional ℝ E] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g) {x : X}
    {e₃ e₄ : TangentSpace I x} (hp : IsNullNormalPair (g x).toBilinForm e₃ e₄)
    {u : TangentSpace I x} (hu : u ∈ nullPerp (g x).toBilinForm e₃ e₄) (hu0 : u ≠ 0) :
    0 < g x u u :=
  hp.pos_of_mem_nullPerp (g.symm x) (g.nondegenerate x)
    (by rw [← ContMDiffNondegenerateMetric.signature_snd g x, (isLorentzianMetric_iff n g).1 hg x])
    hu hu0

/-- For a Lorentzian metric `g`, `(g x).toBilinForm` restricts to a positive-definite quadratic
form on `nullPerp (g x).toBilinForm e₃ e₄`. -/
theorem IsLorentzianMetric.posDef_restrict_nullPerp [FiniteDimensional ℝ E] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g) {x : X}
    {e₃ e₄ : TangentSpace I x} (hp : IsNullNormalPair (g x).toBilinForm e₃ e₄) :
    ((g x).toBilinForm.restrict (nullPerp (g x).toBilinForm e₃ e₄)).toQuadraticMap.PosDef :=
  hp.posDef_restrict_nullPerp (g.symm x) (g.nondegenerate x) (by
    rw [← ContMDiffNondegenerateMetric.signature_snd g x, (isLorentzianMetric_iff n g).1 hg x])
end ManifoldNullBridge
end NullNormalPairs

/-! ### 2. Null Expansion, Trace-Free Shear, and Orthogonal Norm Decomposition -/

section ExpansionAndShear
variable {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  (γ : LinearMap.BilinForm ℝ H) (hnd : γ.Nondegenerate)

/-- The **null expansion** `tr_γ(χ)` of a bilinear form `χ` with respect to `γ`. -/
def nullExpansion (χ : LinearMap.BilinForm ℝ H) : ℝ := γ.metricTrace hnd χ

theorem nullExpansion_def (χ : LinearMap.BilinForm ℝ H) :
    nullExpansion γ hnd χ = γ.metricTrace hnd χ := rfl

@[simp] theorem nullExpansion_zero : nullExpansion γ hnd 0 = 0 :=
  LinearMap.BilinForm.metricTrace_zero γ hnd

@[simp] theorem nullExpansion_add (χ₁ χ₂ : LinearMap.BilinForm ℝ H) :
    nullExpansion γ hnd (χ₁ + χ₂) = nullExpansion γ hnd χ₁ + nullExpansion γ hnd χ₂ :=
  LinearMap.BilinForm.metricTrace_add γ hnd χ₁ χ₂

@[simp] theorem nullExpansion_smul (c : ℝ) (χ : LinearMap.BilinForm ℝ H) :
    nullExpansion γ hnd (c • χ) = c * nullExpansion γ hnd χ :=
  LinearMap.BilinForm.metricTrace_smul γ hnd c χ

@[simp] theorem nullExpansion_sub (χ₁ χ₂ : LinearMap.BilinForm ℝ H) :
    nullExpansion γ hnd (χ₁ - χ₂) = nullExpansion γ hnd χ₁ - nullExpansion γ hnd χ₂ :=
  LinearMap.BilinForm.metricTrace_sub γ hnd χ₁ χ₂

@[simp] theorem nullExpansion_self : nullExpansion γ hnd γ = (Module.finrank ℝ H : ℝ) :=
  LinearMap.BilinForm.metricTrace_self γ hnd

/-- For any `γ`-orthonormal basis `b`, `nullExpansion γ hnd χ` equals `∑ i, χ (b i) (b i)`. -/
theorem nullExpansion_eq_sum_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : LinearMap.BilinForm ℝ H) (b : Module.Basis ι ℝ H)
    (hb : ∀ i j, γ (b i) (b j) = if i = j then 1 else 0) :
    nullExpansion γ hnd χ = ∑ i, χ (b i) (b i) := by
  rw [nullExpansion_def]; simpa only [one_mul] using
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal γ hnd χ b (fun _ ↦ 1)
      (fun _ ↦ by norm_num) hb

/-- The **trace-free shear** `χ̂ = χ - (tr_γ(χ) / dim H) • γ`. -/
def traceFreeShear (χ : LinearMap.BilinForm ℝ H) : LinearMap.BilinForm ℝ H :=
  χ - (nullExpansion γ hnd χ / (Module.finrank ℝ H : ℝ)) • γ

theorem traceFreeShear_def (χ : LinearMap.BilinForm ℝ H) :
    traceFreeShear γ hnd χ = χ - (nullExpansion γ hnd χ / (Module.finrank ℝ H : ℝ)) • γ := rfl

@[simp, grind =] theorem traceFreeShear_apply (χ : LinearMap.BilinForm ℝ H) (u v : H) :
    traceFreeShear γ hnd χ u v =
      χ u v - (nullExpansion γ hnd χ / (Module.finrank ℝ H : ℝ)) * γ u v := rfl

@[simp] theorem traceFreeShear_zero : traceFreeShear γ hnd 0 = 0 := by simp [traceFreeShear_def]

@[simp] theorem traceFreeShear_add (χ₁ χ₂ : LinearMap.BilinForm ℝ H) :
    traceFreeShear γ hnd (χ₁ + χ₂) = traceFreeShear γ hnd χ₁ + traceFreeShear γ hnd χ₂ := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  simp only [traceFreeShear_apply, LinearMap.add_apply, nullExpansion_add, add_div]; ring

@[simp] theorem traceFreeShear_smul (c : ℝ) (χ : LinearMap.BilinForm ℝ H) :
    traceFreeShear γ hnd (c • χ) = c • traceFreeShear γ hnd χ := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  simp only [traceFreeShear_apply, LinearMap.smul_apply, smul_eq_mul, nullExpansion_smul]; ring

/-- The trace-free shear of `γ` itself vanishes whenever `dim H ≠ 0`. -/
theorem traceFreeShear_self (hdim : Module.finrank ℝ H ≠ 0) : traceFreeShear γ hnd γ = 0 := by
  rw [traceFreeShear_def, nullExpansion_self, div_self (Nat.cast_ne_zero.mpr hdim), one_smul,
    sub_self]

/-- The trace-free shear of a symmetric bilinear form `χ` with respect to symmetric `γ` is
symmetric. -/
theorem isSymm_traceFreeShear {γ : LinearMap.BilinForm ℝ H} (hγ : γ.IsSymm)
    (hnd : γ.Nondegenerate) {χ : LinearMap.BilinForm ℝ H} (hχ : χ.IsSymm) :
    (traceFreeShear γ hnd χ).IsSymm :=
  ⟨fun u v ↦ by simp only [traceFreeShear_apply, hχ.eq u v, hγ.eq u v]⟩

/-- The null expansion of the trace-free shear vanishes whenever `dim H ≠ 0`. -/
theorem nullExpansion_traceFreeShear_eq_zero (hdim : Module.finrank ℝ H ≠ 0)
    (χ : LinearMap.BilinForm ℝ H) : nullExpansion γ hnd (traceFreeShear γ hnd χ) = 0 := by
  rw [traceFreeShear_def, nullExpansion_sub, nullExpansion_smul, nullExpansion_self,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hdim), sub_self]

/-- `traceFreeShear` is idempotent whenever `dim H ≠ 0`. -/
theorem traceFreeShear_traceFreeShear (hdim : Module.finrank ℝ H ≠ 0)
    (χ : LinearMap.BilinForm ℝ H) :
    traceFreeShear γ hnd (traceFreeShear γ hnd χ) = traceFreeShear γ hnd χ := by
  rw [traceFreeShear_def γ hnd (traceFreeShear γ hnd χ),
    nullExpansion_traceFreeShear_eq_zero γ hnd hdim, zero_div, zero_smul, sub_zero]

/-- The **metric Frobenius inner product** `⟨χ₁, χ₂⟩_γ = tr((γ♯ χ₁) ∘ (γ♯ χ₂))`. -/
def bilinInner (χ₁ χ₂ : LinearMap.BilinForm ℝ H) : ℝ :=
  LinearMap.trace ℝ H ((γ.metricOp hnd χ₁).comp (γ.metricOp hnd χ₂))

theorem bilinInner_def (χ₁ χ₂ : LinearMap.BilinForm ℝ H) :
    bilinInner γ hnd χ₁ χ₂ =
      LinearMap.trace ℝ H ((γ.metricOp hnd χ₁).comp (γ.metricOp hnd χ₂)) := rfl

/-- Symmetry of the metric Frobenius inner product `bilinInner`. -/
theorem bilinInner_comm (χ₁ χ₂ : LinearMap.BilinForm ℝ H) :
    bilinInner γ hnd χ₁ χ₂ = bilinInner γ hnd χ₂ χ₁ :=
  LinearMap.trace_mul_comm ℝ (γ.metricOp hnd χ₁) (γ.metricOp hnd χ₂)

@[simp] theorem bilinInner_zero_left (χ : LinearMap.BilinForm ℝ H) :
    bilinInner γ hnd 0 χ = 0 := by simp [bilinInner_def]

/-- Left homogeneity of `bilinInner`. -/
theorem bilinInner_smul_left (c : ℝ) (χ₁ χ₂ : LinearMap.BilinForm ℝ H) :
    bilinInner γ hnd (c • χ₁) χ₂ = c * bilinInner γ hnd χ₁ χ₂ := by
  simp [bilinInner_def, LinearMap.smul_comp]

/-- Pairing `γ` with `χ` under `bilinInner` recovers `nullExpansion γ hnd χ`. -/
theorem bilinInner_self_left (χ : LinearMap.BilinForm ℝ H) :
    bilinInner γ hnd γ χ = nullExpansion γ hnd χ := by
  simp [bilinInner_def, nullExpansion_def, LinearMap.BilinForm.metricTrace_def]

/-- `traceFreeShear γ hnd χ` is Frobenius-orthogonal to `γ` whenever `dim H ≠ 0`. -/
theorem bilinInner_traceFreeShear_self (hdim : Module.finrank ℝ H ≠ 0)
    (χ : LinearMap.BilinForm ℝ H) : bilinInner γ hnd (traceFreeShear γ hnd χ) γ = 0 := by
  rw [bilinInner_comm, bilinInner_self_left, nullExpansion_traceFreeShear_eq_zero γ hnd hdim]

/-- The **metric Frobenius squared norm** `‖χ‖_γ² = tr((γ♯ χ)²)` of a bilinear form `χ`. -/
def bilinNormSq (χ : LinearMap.BilinForm ℝ H) : ℝ := bilinInner γ hnd χ χ

theorem bilinNormSq_def (χ : LinearMap.BilinForm ℝ H) :
    bilinNormSq γ hnd χ = LinearMap.trace ℝ H ((γ.metricOp hnd χ).comp (γ.metricOp hnd χ)) := rfl

@[simp] theorem bilinNormSq_zero : bilinNormSq γ hnd 0 = 0 := bilinInner_zero_left γ hnd 0

@[simp] theorem bilinNormSq_self : bilinNormSq γ hnd γ = (Module.finrank ℝ H : ℝ) := by
  rw [bilinNormSq, bilinInner_self_left, nullExpansion_self]

/-- **Orthogonal trace--shear norm decomposition.** Whenever `dim H ≠ 0`,
`‖χ‖_γ² = ‖χ̂‖_γ² + (tr_γ(χ))² / dim H`. -/
theorem bilinNormSq_eq_traceFreeShear_add (hdim : Module.finrank ℝ H ≠ 0)
    (χ : LinearMap.BilinForm ℝ H) :
    bilinNormSq γ hnd χ = bilinNormSq γ hnd (traceFreeShear γ hnd χ) +
      (nullExpansion γ hnd χ) ^ 2 / (Module.finrank ℝ H : ℝ) := by
  set c : ℝ := nullExpansion γ hnd χ / (Module.finrank ℝ H : ℝ)
  set T : H →ₗ[ℝ] H := γ.metricOp hnd χ
  have hS : γ.metricOp hnd (traceFreeShear γ hnd χ) = T - c • LinearMap.id := by
    rw [traceFreeShear_def, LinearMap.BilinForm.metricOp_sub, LinearMap.BilinForm.metricOp_smul,
      LinearMap.BilinForm.metricOp_self]
  have hcomp : (T - c • LinearMap.id).comp (T - c • LinearMap.id) =
      T.comp T - (2 * c) • T + (c ^ 2) • LinearMap.id := by
    refine LinearMap.ext fun v ↦ ?_; simp only [LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul]; module
  have htrS : bilinNormSq γ hnd (traceFreeShear γ hnd χ) =
      bilinNormSq γ hnd χ - 2 * c * nullExpansion γ hnd χ + c ^ 2 * (Module.finrank ℝ H : ℝ) := by
    rw [bilinNormSq_def, hS, hcomp, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      LinearMap.trace_id, ← LinearMap.BilinForm.metricTrace_def, ← nullExpansion_def,
      ← bilinNormSq_def]
  have hd : (Module.finrank ℝ H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim
  rw [htrS]; dsimp only [c]; field_simp [hd]; ring

section PosDefNorm
/-- Any symmetric positive-definite bilinear form on finite-dimensional `H` admits an
orthonormal basis. -/
theorem exists_orthonormal_basis_of_posDef {γ : LinearMap.BilinForm ℝ H} (hγ : γ.IsSymm)
    (hpos : ∀ v : H, v ≠ 0 → 0 < γ v v) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ H)) ℝ H,
      ∀ i j, γ (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨b₀, hb₀⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hγ)
  let e : Fin (Module.finrank ℝ H) ≃ _ :=
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm).symm
  let b₁ : Module.Basis (Fin (Module.finrank ℝ H)) ℝ H := b₀.reindex e.symm
  have hpos_b (i : Fin (Module.finrank ℝ H)) : 0 < γ (b₁ i) (b₁ i) := hpos (b₁ i) (b₁.ne_zero i)
  let c : Fin (Module.finrank ℝ H) → ℝˣ := fun i ↦
    Units.mk0 (Real.sqrt (γ (b₁ i) (b₁ i)))⁻¹ (inv_ne_zero (Real.sqrt_pos.mpr (hpos_b i)).ne')
  refine ⟨b₁.unitsSMul c, fun i j ↦ ?_⟩
  simp only [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, c, Units.val_mk0]
    field_simp [(Real.sqrt_pos.mpr (hpos_b i)).ne']; rw [Real.sq_sqrt (hpos_b i).le]
  · simp only [hij, ↓reduceIte, b₁, Module.Basis.coe_reindex, Function.comp_apply]
    rw [hb₀ (fun h ↦ hij (e.symm.symm.injective h)), mul_zero, mul_zero]

private theorem bilinNormSq_eq_sum_orthonormal {γ : LinearMap.BilinForm ℝ H}
    (hnd : γ.Nondegenerate) {χ : LinearMap.BilinForm ℝ H} (hχ : χ.IsSymm)
    (b : Module.Basis (Fin (Module.finrank ℝ H)) ℝ H)
    (hb : ∀ i j, γ (b i) (b j) = if i = j then 1 else 0) :
    bilinNormSq γ hnd χ = ∑ i, ∑ j, χ (b i) (b j) ^ 2 := by
  let T : H →ₗ[ℝ] H := γ.metricOp hnd χ
  rw [bilinNormSq_def, ← LinearMap.BilinForm.metricTrace_compLeft γ hnd (T.comp T),
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal γ hnd _ b (fun _ ↦ 1)
      (fun _ ↦ by norm_num) hb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_mul, LinearMap.BilinForm.compLeft_apply, LinearMap.comp_apply]
  have hrepr : T (b i) = ∑ j, χ (b i) (b j) • b j := by
    conv_lhs => rw [← b.sum_repr (T (b i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoeff : γ (T (b i)) (b j) = b.repr (T (b i)) j := by
      conv_lhs => rw [← b.sum_repr (T (b i))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hb,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hcoeff, LinearMap.BilinForm.apply_metricOp_apply]
  rw [LinearMap.BilinForm.apply_metricOp_apply, hrepr]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hχ.eq (b j) (b i), sq]

/-- Nonnegativity of `bilinNormSq` for symmetric `χ` when `γ` is symmetric and positive
definite. -/
theorem bilinNormSq_nonneg_of_posDef {γ : LinearMap.BilinForm ℝ H} (hγ : γ.IsSymm)
    (hnd : γ.Nondegenerate) (hpos : ∀ v : H, v ≠ 0 → 0 < γ v v)
    {χ : LinearMap.BilinForm ℝ H} (hχ : χ.IsSymm) : 0 ≤ bilinNormSq γ hnd χ := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_posDef hγ hpos
  rw [bilinNormSq_eq_sum_orthonormal hnd hχ b hb]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Definiteness of `bilinNormSq`: for symmetric `χ` and positive-definite symmetric `γ`,
`bilinNormSq γ hnd χ = 0 ↔ χ = 0`. -/
theorem bilinNormSq_eq_zero_iff_of_posDef {γ : LinearMap.BilinForm ℝ H} (hγ : γ.IsSymm)
    (hnd : γ.Nondegenerate) (hpos : ∀ v : H, v ≠ 0 → 0 < γ v v)
    {χ : LinearMap.BilinForm ℝ H} (hχ : χ.IsSymm) : bilinNormSq γ hnd χ = 0 ↔ χ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, bilinNormSq_zero]⟩
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_posDef hγ hpos
  rw [bilinNormSq_eq_sum_orthonormal hnd hχ b hb] at h
  have hzero : ∀ i j, χ (b i) (b j) = 0 := fun i j ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
        h i (Finset.mem_univ i)) j (Finset.mem_univ j))
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_; rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    smul_eq_mul, hzero, mul_zero, Finset.sum_const_zero]

/-- **Cauchy--Schwarz lower bound for null expansion**: `(tr_γ(χ))² / dim H ≤ ‖χ‖_γ²`. -/
theorem sq_nullExpansion_div_finrank_le_bilinNormSq {γ : LinearMap.BilinForm ℝ H} (hγ : γ.IsSymm)
    (hnd : γ.Nondegenerate) (hpos : ∀ v : H, v ≠ 0 → 0 < γ v v)
    (hdim : Module.finrank ℝ H ≠ 0) {χ : LinearMap.BilinForm ℝ H} (hχ : χ.IsSymm) :
    (nullExpansion γ hnd χ) ^ 2 / (Module.finrank ℝ H : ℝ) ≤ bilinNormSq γ hnd χ := by
  rw [bilinNormSq_eq_traceFreeShear_add γ hnd hdim χ]
  linarith [bilinNormSq_nonneg_of_posDef hγ hnd hpos (isSymm_traceFreeShear hγ hnd hχ)]
end PosDefNorm
end ExpansionAndShear

/-! ### 3. Trapped Surface Predicates, Closed Trapped Surfaces, and Raychaudhuri Focusing -/
section TrappedPredicates
/-- Pointwise **trapped** condition: both null expansions are strictly negative. -/
def IsTrappedAt (trChi trChiBar : ℝ) : Prop := trChi < 0 ∧ trChiBar < 0

@[simp, grind =] theorem isTrappedAt_iff (trChi trChiBar : ℝ) :
    IsTrappedAt trChi trChiBar ↔ trChi < 0 ∧ trChiBar < 0 := Iff.rfl

/-- Positive boost invariance of `IsTrappedAt` under `(s * trChi, s⁻¹ * trChiBar)` (`0 < s`). -/
theorem isTrappedAt_smul_inv (trChi trChiBar : ℝ) {s : ℝ} (hs : 0 < s) :
    IsTrappedAt (s * trChi) (s⁻¹ * trChiBar) ↔ IsTrappedAt trChi trChiBar := by
  simp only [isTrappedAt_iff, pos_mul_neg_iff hs, pos_mul_neg_iff (inv_pos.mpr hs)]

/-- Pointwise **marginally outer trapped** condition: `trChi = 0` and `trChiBar < 0`. -/
def IsMarginallyOuterTrappedAt (trChi trChiBar : ℝ) : Prop := trChi = 0 ∧ trChiBar < 0

@[simp, grind =] theorem isMarginallyOuterTrappedAt_iff (trChi trChiBar : ℝ) :
    IsMarginallyOuterTrappedAt trChi trChiBar ↔ trChi = 0 ∧ trChiBar < 0 := Iff.rfl

/-- Positive boost invariance of `IsMarginallyOuterTrappedAt` under
`(s * trChi, s⁻¹ * trChiBar)` (`0 < s`). -/
theorem isMarginallyOuterTrappedAt_smul_inv (trChi trChiBar : ℝ) {s : ℝ} (hs : 0 < s) :
    IsMarginallyOuterTrappedAt (s * trChi) (s⁻¹ * trChiBar) ↔
      IsMarginallyOuterTrappedAt trChi trChiBar := by
  simp only [isMarginallyOuterTrappedAt_iff, mul_eq_zero, hs.ne', false_or,
    pos_mul_neg_iff (inv_pos.mpr hs)]

/-- A marginally outer trapped point is not trapped. -/
theorem IsMarginallyOuterTrappedAt.not_isTrappedAt {trChi trChiBar : ℝ}
    (h : IsMarginallyOuterTrappedAt trChi trChiBar) : ¬ IsTrappedAt trChi trChiBar :=
  fun ht ↦ by linarith [h.1, ht.1]
end TrappedPredicates

section ClosedTrappedSurface
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S]

/-- The **induced metric** `γ = ι* g` on `TangentSpace J s` for a map `ι : S → X`. -/
def inducedMetric (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (ι : S → X) (s : S) :
    LinearMap.BilinForm ℝ (TangentSpace J s) :=
  (g (ι s)).toBilinForm.comp (mfderiv J I ι s).toLinearMap (mfderiv J I ι s).toLinearMap

theorem inducedMetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (ι : S → X)
    (s : S) : inducedMetric g (J := J) ι s =
      (g (ι s)).toBilinForm.comp (mfderiv J I ι s).toLinearMap (mfderiv J I ι s).toLinearMap := rfl

@[simp, grind =] theorem inducedMetric_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (ι : S → X)
    (s : S) (u v : TangentSpace J s) :
    inducedMetric g (J := J) ι s u v = g (ι s) (mfderiv J I ι s u) (mfderiv J I ι s v) := rfl

/-- Symmetry of the induced metric `inducedMetric g ι s`. -/
theorem isSymm_inducedMetric (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (ι : S → X)
    (s : S) : (inducedMetric g (J := J) ι s).IsSymm := ⟨fun _ _ ↦ g.apply_comm (ι s) _ _⟩

/-- Positive definiteness of `inducedMetric` for a spacelike embedding `ι`. -/
theorem pos_inducedMetric_of_isSpacelikeEmbedding
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {ι : S → X}
    (hι : IsSpacelikeEmbedding g (J := J) ι) (s : S) {u : TangentSpace J s} (hu : u ≠ 0) :
    0 < inducedMetric g (J := J) ι s u u := ((isSpacelikeEmbedding_iff g ι).1 hι).2.2 s u hu

/-- Nondegeneracy of `inducedMetric` on finite-dimensional tangent spaces for a spacelike
embedding `ι`. -/
theorem nondegenerate_inducedMetric_of_isSpacelikeEmbedding [FiniteDimensional ℝ F]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {ι : S → X}
    (hι : IsSpacelikeEmbedding g (J := J) ι) (s : S) :
    (inducedMetric g (J := J) ι s).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun u hu ↦ by
    by_contra hu0; exact (pos_inducedMetric_of_isSpacelikeEmbedding hι s hu0).ne' (hu u)

/-- The **null second fundamental form** `χ_e(u, v) = g(∇_{dι(u)} e, dι(v))` along `ι : S → X`. -/
def nullSecondFundForm (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    (ι : S → X) (e : Π x : X, TangentSpace I x) (s : S) :
    LinearMap.BilinForm ℝ (TangentSpace J s) :=
  ((g (ι s)).toBilinForm.compLeft (cov e (ι s)).toLinearMap).comp
    (mfderiv J I ι s).toLinearMap (mfderiv J I ι s).toLinearMap

theorem nullSecondFundForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    (ι : S → X) (e : Π x : X, TangentSpace I x) (s : S) :
    nullSecondFundForm g cov (J := J) ι e s =
      ((g (ι s)).toBilinForm.compLeft (cov e (ι s)).toLinearMap).comp
        (mfderiv J I ι s).toLinearMap (mfderiv J I ι s).toLinearMap := rfl

@[simp, grind =] theorem nullSecondFundForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    (ι : S → X) (e : Π x : X, TangentSpace I x) (s : S) (u v : TangentSpace J s) :
    nullSecondFundForm g cov (J := J) ι e s u v =
      g (ι s) (cov e (ι s) (mfderiv J I ι s u)) (mfderiv J I ι s v) := rfl

/-- Rescaling a normal vector field `e` by `φ` multiplies `χ_e` by `φ (ι s)`. -/
theorem nullSecondFundForm_smul_of_ortho
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    {ι : S → X} {φ : X → ℝ} {e : Π x : X, TangentSpace I x} {s : S}
    (hφ : MDiffAt φ (ι s)) (he : MDiffAt (T% e) (ι s))
    (hortho : ∀ v : TangentSpace J s, g (ι s) (e (ι s)) (mfderiv J I ι s v) = 0) :
    nullSecondFundForm g cov (J := J) ι (fun x ↦ φ x • e x) s =
      φ (ι s) • nullSecondFundForm g cov (J := J) ι e s := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  change g (ι s) (cov (φ • e) (ι s) (mfderiv J I ι s u)) (mfderiv J I ι s v) =
    φ (ι s) * g (ι s) (cov e (ι s) (mfderiv J I ι s u)) (mfderiv J I ι s v)
  rw [CovariantDerivative.covariantDerivative_smul_section_apply cov hφ he (mfderiv J I ι s u),
    map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    hortho v, mul_zero, add_zero]

/-- A smooth embedded closed codimension-two spacelike submanifold `ι : S → X` is a
**closed trapped surface** if `S` is nonempty, compact, and boundaryless (`J.Boundaryless`),
has codimension two in `X` (`Module.finrank ℝ F + 2 = Module.finrank ℝ E`), `ι` is a smooth
spacelike embedding, and `S` admits an orthogonal future-pointing null normal pair `(e₃, e₄)`
whose two null expansions are strictly negative at every point of `S`. -/
def IsClosedTrappedSurface (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) (cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    [FiniteDimensional ℝ F] (ι : S → X) : Prop :=
  Nonempty S ∧ CompactSpace S ∧ J.Boundaryless ∧
    Module.finrank ℝ F + 2 = Module.finrank ℝ E ∧
    IsSpacelikeEmbedding g (J := J) ι ∧
    ∃ (e₃ e₄ : Π x : X, TangentSpace I x),
      (∀ s : S, MDiffAt (T% e₃) (ι s) ∧ MDiffAt (T% e₄) (ι s)) ∧
      (∀ s : S, IsFutureNullNormalPair (g (ι s)).toBilinForm (τ (ι s)) (e₃ (ι s)) (e₄ (ι s))) ∧
      (∀ (s : S) (v : TangentSpace J s), g (ι s) (e₃ (ι s)) (mfderiv J I ι s v) = 0 ∧
        g (ι s) (e₄ (ι s)) (mfderiv J I ι s v) = 0) ∧
      ∀ s : S, ∃ hnd : (inducedMetric g (J := J) ι s).Nondegenerate, IsTrappedAt
        (nullExpansion (inducedMetric g (J := J) ι s) hnd
          (nullSecondFundForm g cov (J := J) ι e₄ s))
        (nullExpansion (inducedMetric g (J := J) ι s) hnd
          (nullSecondFundForm g cov (J := J) ι e₃ s))

theorem isClosedTrappedSurface_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) (cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    [FiniteDimensional ℝ F] (ι : S → X) :
    IsClosedTrappedSurface g τ cov (J := J) ι ↔
      Nonempty S ∧ CompactSpace S ∧ J.Boundaryless ∧
        Module.finrank ℝ F + 2 = Module.finrank ℝ E ∧
        IsSpacelikeEmbedding g (J := J) ι ∧
        ∃ (e₃ e₄ : Π x : X, TangentSpace I x),
          (∀ s : S, MDiffAt (T% e₃) (ι s) ∧ MDiffAt (T% e₄) (ι s)) ∧
          (∀ s : S, IsFutureNullNormalPair (g (ι s)).toBilinForm (τ (ι s)) (e₃ (ι s)) (e₄ (ι s)))
          ∧ (∀ (s : S) (v : TangentSpace J s), g (ι s) (e₃ (ι s)) (mfderiv J I ι s v) = 0 ∧
            g (ι s) (e₄ (ι s)) (mfderiv J I ι s v) = 0) ∧
          ∀ s : S, ∃ hnd : (inducedMetric g (J := J) ι s).Nondegenerate, IsTrappedAt
            (nullExpansion (inducedMetric g (J := J) ι s) hnd
              (nullSecondFundForm g cov (J := J) ι e₄ s))
            (nullExpansion (inducedMetric g (J := J) ι s) hnd
              (nullSecondFundForm g cov (J := J) ι e₃ s)) := Iff.rfl

/-- A closed trapped surface has boundaryless model space (`J.Boundaryless`). -/
theorem IsClosedTrappedSurface.boundaryless
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x)}
    [FiniteDimensional ℝ F] {ι : S → X}
    (hcts : IsClosedTrappedSurface g τ cov (J := J) ι) : J.Boundaryless :=
  hcts.2.2.1

/-- A closed trapped surface has codimension two in the ambient manifold. -/
theorem IsClosedTrappedSurface.codim_two
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x)}
    [FiniteDimensional ℝ F] {ι : S → X}
    (hcts : IsClosedTrappedSurface g τ cov (J := J) ι) :
    Module.finrank ℝ F + 2 = Module.finrank ℝ E :=
  hcts.2.2.2.1

/-- The ambient model space of a closed trapped surface is finite-dimensional. -/
theorem IsClosedTrappedSurface.finiteDimensional_ambient
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x)}
    [FiniteDimensional ℝ F] {ι : S → X}
    (hcts : IsClosedTrappedSurface g τ cov (J := J) ι) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (by have := hcts.codim_two; omega)

/-- A closed trapped surface has strictly positive dimension (`0 < finrank ℝ F`), since on a
zero-dimensional tangent space every null expansion vanishes. -/
theorem IsClosedTrappedSurface.finrank_pos
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x)}
    [FiniteDimensional ℝ F] {ι : S → X}
    (hcts : IsClosedTrappedSurface g τ cov (J := J) ι) : 0 < Module.finrank ℝ F := by
  by_contra h0
  have hzero : Module.finrank ℝ F = 0 := by omega
  obtain ⟨⟨s⟩, -, -, -, -, e₃, e₄, -, -, -, htrap⟩ := hcts
  obtain ⟨hnd, hs⟩ := htrap s
  have : Subsingleton (TangentSpace J s) := (Module.finrank_zero_iff (R := ℝ) (M := F)).mp hzero
  have htr : nullExpansion (inducedMetric g (J := J) ι s) hnd
      (nullSecondFundForm g cov (J := J) ι e₄ s) = 0 := by
    rw [nullExpansion_def, LinearMap.BilinForm.metricTrace_def]
    have hmap : (inducedMetric g (J := J) ι s).metricOp hnd
        (nullSecondFundForm g cov (J := J) ι e₄ s) = 0 :=
      LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hmap, map_zero]
  linarith [hs.1]

/-- For a codimension-two spacelike embedding `ι : S → X` and an orthogonal null normal pair
`(e₃, e₄)` at `ι s`, the image of `mfderiv J I ι s` equals `nullPerp (g (ι s)) e₃ e₄`. -/
theorem range_mfderiv_eq_nullPerp_of_codim_two
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {ι : S → X}
    (hι : IsSpacelikeEmbedding g (J := J) ι)
    (hcodim : Module.finrank ℝ F + 2 = Module.finrank ℝ E)
    {s : S} {e₃ e₄ : TangentSpace I (ι s)}
    (hp : IsNullNormalPair (g (ι s)).toBilinForm e₃ e₄)
    (hortho : ∀ v : TangentSpace J s,
      g (ι s) e₃ (mfderiv J I ι s v) = 0 ∧ g (ι s) e₄ (mfderiv J I ι s v) = 0) :
    LinearMap.range (mfderiv J I ι s).toLinearMap =
      nullPerp (g (ι s)).toBilinForm e₃ e₄ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hle : LinearMap.range (mfderiv J I ι s).toLinearMap ≤
      nullPerp (g (ι s)).toBilinForm e₃ e₄ := by
    rintro _ ⟨v, rfl⟩
    exact hortho v
  have hinj : Function.Injective (mfderiv J I ι s).toLinearMap := fun u v huv ↦ by
    by_contra hne
    have hpos := pos_inducedMetric_of_isSpacelikeEmbedding hι s (sub_ne_zero.mpr hne)
    have hsub : mfderiv J I ι s (u - v) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr huv
    simp only [inducedMetric_apply, hsub, map_zero] at hpos
    exact lt_irrefl 0 hpos
  have hrk_range : Module.finrank ℝ (LinearMap.range (mfderiv J I ι s).toLinearMap) =
      Module.finrank ℝ F :=
    LinearMap.finrank_range_of_inj hinj
  have hrk_perp : Module.finrank ℝ (nullPerp (g (ι s)).toBilinForm e₃ e₄) + 2 =
      Module.finrank ℝ E :=
    hp.finrank_nullPerp (g.symm (ι s))
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
end ClosedTrappedSurface

section Raychaudhuri
/-- **Raychaudhuri ODE focusing criterion.** If `Ω > 0` on `[0, 1]`,
`(d/ds)(Ω(s)⁻¹ tr_γ χ(s)) = d(s) ≤ -(1/2) (tr_γ χ(s))² - err(s)`, and the initial weighted
expansion minus `∫₀¹ err(s) ds` is strictly negative, then `tr_γ χ(1) < 0`. -/
theorem raychaudhuri_neg_of_integral_bound {Ω trChi d err : ℝ → ℝ}
    (hΩ_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < Ω s)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ (Ω t)⁻¹ * trChi t) (d s) s)
    (hd_int : IntervalIntegrable d MeasureTheory.volume 0 1)
    (herr_int : IntervalIntegrable err MeasureTheory.volume 0 1)
    (hineq : ∀ s ∈ Set.Icc (0 : ℝ) 1, d s ≤ -(1 / 2 : ℝ) * trChi s ^ 2 - err s)
    (hinit : (Ω 0)⁻¹ * trChi 0 - ∫ s in (0 : ℝ)..1, err s < 0) : trChi 1 < 0 := by
  have hftc : (∫ s in (0 : ℝ)..1, d s) = (Ω 1)⁻¹ * trChi 1 - (Ω 0)⁻¹ * trChi 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv s (by simpa only [Set.uIcc_of_le (zero_le_one' ℝ)] using hs)) hd_int
  have hint_mono : (∫ s in (0 : ℝ)..1, d s) ≤ ∫ s in (0 : ℝ)..1, (-err s) :=
    intervalIntegral.integral_mono_on zero_le_one hd_int herr_int.neg fun s hs ↦ by
      have : 0 ≤ (1 / 2 : ℝ) * trChi s ^ 2 := by positivity
      linarith [hineq s hs]
  rw [hftc, intervalIntegral.integral_neg] at hint_mono
  exact (mul_neg_iff.mp (by linarith : (Ω 1)⁻¹ * trChi 1 < 0)).elim (fun h ↦ h.2)
    (fun h ↦ ((inv_pos.mpr (hΩ_pos 1 ⟨zero_le_one, le_rfl⟩)).asymm h.1).elim)

/-- Concrete focusing witness: `trChi(s) = 1 - 2s` (`trChi(0) = 1 > 0`) focuses to `-1 < 0`. -/
theorem raychaudhuri_focusing_witness :
    let Ω : ℝ → ℝ := fun _ ↦ 1; let trChi : ℝ → ℝ := fun s ↦ 1 - 2 * s
    let d : ℝ → ℝ := fun _ ↦ -2; let err : ℝ → ℝ := fun _ ↦ 3 / 2
    0 < trChi 0 ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < Ω s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ (Ω t)⁻¹ * trChi t) (d s) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, d s ≤ -(1 / 2 : ℝ) * trChi s ^ 2 - err s) ∧
      (Ω 0)⁻¹ * trChi 0 - ∫ s in (0 : ℝ)..1, err s < 0 ∧ trChi 1 < 0 := by
  intro Ω trChi d err
  refine ⟨by norm_num [trChi], fun _ _ ↦ one_pos, fun s _ ↦ ?_, fun s hs ↦ ?_, ?_, ?_⟩
  · convert ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 1 using 1
    · ext t; simp [Ω, trChi]
    · norm_num [d]
  · have : -1 ≤ 1 - 2 * s ∧ 1 - 2 * s ≤ 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 : (1 - 2 * s) ^ 2 ≤ 1 := by nlinarith
    dsimp only [d, trChi, err]; linarith
  · simp [Ω, trChi, err]; norm_num
  · norm_num [trChi]
end Raychaudhuri

/-! ### 4. Concrete `[Nontrivial]` Schwarzschild Eddington--Finkelstein Witnesses -/

section EddingtonFinkelsteinWitnesses
private theorem vec4_two (a b c d : ℝ) : ![a, b, c, d] 2 = c := rfl

private theorem vec4_three (a b c d : ℝ) : ![a, b, c, d] 3 = d := rfl

/-- Schwarzschild lapse `f(t, r) = 1 - 2M / r` in ingoing Eddington--Finkelstein coordinates. -/
def schwarzschildLapse (M : ℝ) : ℝ → ℝ → ℝ := fun _ r ↦ 1 - 2 * M / r

/-- Time partial derivative `∂_t f = 0` of the Schwarzschild lapse. -/
def schwarzschildLapseDt : ℝ → ℝ → ℝ := fun _ _ ↦ 0

/-- Radial partial derivative `∂_r f = 2M / r²` of the Schwarzschild lapse. -/
def schwarzschildLapseDr (M : ℝ) : ℝ → ℝ → ℝ := fun _ r ↦ 2 * M / r ^ 2

/-- Ingoing radial null vector `(0, -1, 0, 0)` in ingoing Eddington--Finkelstein (`κ = 1`). -/
def schwarzschildNullIn : Fin 4 → ℝ := ![0, -1, 0, 0]

/-- Outgoing radial null vector `(2, 1 - 2M / r, 0, 0)` in ingoing Eddington--Finkelstein. -/
def schwarzschildNullOut (M r : ℝ) : Fin 4 → ℝ := ![2, 1 - 2 * M / r, 0, 0]

/-- Future-pointing timelike reference vector `(1, -M / r, 0, 0)` in ingoing EF coordinates. -/
def schwarzschildTimeVec (M r : ℝ) : Fin 4 → ℝ := ![1, ((1 - 2 * M / r) - 1) / 2, 0, 0]

/-- `(schwarzschildNullIn, schwarzschildNullOut M (x 1))` forms a null normal pair for the
Schwarzschild ingoing Eddington--Finkelstein metric. -/
theorem isNullNormalPair_schwarzschild (M : ℝ) (x : Fin 4 → ℝ) :
    IsNullNormalPair (Lorentzian.efBilinForm 1 (schwarzschildLapse M) x)
      schwarzschildNullIn (schwarzschildNullOut M (x 1)) := by
  simp only [isNullNormalPair_iff, Lorentzian.efBilinForm_apply, Lorentzian.efBilin_eq,
    schwarzschildLapse, schwarzschildNullIn, schwarzschildNullOut, Matrix.cons_val_zero,
    Matrix.cons_val_one, vec4_two, vec4_three]; refine ⟨by ring, by ring, by ring⟩

/-- `(schwarzschildNullIn, schwarzschildNullOut M (x 1))` is future-pointing with respect to
`schwarzschildTimeVec M (x 1)`. -/
theorem isFutureNullNormalPair_schwarzschild (M : ℝ) (x : Fin 4 → ℝ) :
    IsFutureNullNormalPair (Lorentzian.efBilinForm 1 (schwarzschildLapse M) x)
      (schwarzschildTimeVec M (x 1)) schwarzschildNullIn (schwarzschildNullOut M (x 1)) := by
  refine ⟨isNullNormalPair_schwarzschild M x, ?_, ?_⟩ <;>
  · simp only [Lorentzian.efBilinForm_apply, Lorentzian.efBilin_eq, schwarzschildLapse,
      schwarzschildTimeVec, schwarzschildNullIn, schwarzschildNullOut, Matrix.cons_val_zero,
      Matrix.cons_val_one, vec4_two, vec4_three]; linarith

/-- Embedding of angular coordinates `(u₀, u₁) ∈ ℝ²` into `Fin 4 → ℝ` as `(0, 0, u₀, u₁)`. -/
def efSphereVec : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun u := ![0, 0, u 0, u 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

@[simp, grind =] theorem efSphereVec_apply_zero (u : Fin 2 → ℝ) : efSphereVec u 0 = 0 := rfl

@[simp, grind =] theorem efSphereVec_apply_one (u : Fin 2 → ℝ) : efSphereVec u 1 = 0 := rfl

@[simp, grind =] theorem efSphereVec_apply_two (u : Fin 2 → ℝ) : efSphereVec u 2 = u 0 := rfl

@[simp, grind =] theorem efSphereVec_apply_three (u : Fin 2 → ℝ) : efSphereVec u 3 = u 1 := rfl

/-- A vector lies in the Schwarzschild horizontal orthogonal complement `nullPerp` iff its
`(v, r)` components vanish. -/
theorem mem_nullPerp_schwarzschild_iff (M : ℝ) (x v : Fin 4 → ℝ) :
    v ∈ nullPerp (Lorentzian.efBilinForm 1 (schwarzschildLapse M) x)
        schwarzschildNullIn (schwarzschildNullOut M (x 1)) ↔ v 0 = 0 ∧ v 1 = 0 := by
  simp only [mem_nullPerp_iff, Lorentzian.efBilinForm_apply, Lorentzian.efBilin_eq,
    schwarzschildLapse, schwarzschildNullIn, schwarzschildNullOut, Matrix.cons_val_zero,
    Matrix.cons_val_one, vec4_two, vec4_three]
  refine ⟨fun ⟨_, h4⟩ ↦ ?_, fun ⟨hv0, hv1⟩ ↦ ⟨by simp [hv0, hv1], by simp [hv0, hv1]⟩⟩
  have hv0 : v 0 = 0 := by linarith
  exact ⟨hv0, by rw [hv0] at h4; linarith⟩

/-- Induced round 2-sphere bilinear form `r² (dθ² + sin² θ dφ²)` on `Fin 2 → ℝ` at `x`. -/
def efSphereMetric (x : Fin 4 → ℝ) : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  (Lorentzian.efBilinForm 1 (schwarzschildLapse 0) x).comp efSphereVec efSphereVec

/-- Coordinate formula `r² (u₀ w₀ + sin² θ u₁ w₁)` for `efSphereMetric`. -/
theorem efSphereMetric_apply (x : Fin 4 → ℝ) (u w : Fin 2 → ℝ) :
    efSphereMetric x u w = (x 1) ^ 2 * (u 0 * w 0 + Real.sin (x 2) ^ 2 * (u 1 * w 1)) := by
  simp only [efSphereMetric, LinearMap.BilinForm.comp_apply, Lorentzian.efBilinForm_apply,
    Lorentzian.efBilin_eq, efSphereVec_apply_zero, efSphereVec_apply_one, efSphereVec_apply_two,
    efSphereVec_apply_three]; ring

/-- Positive definiteness of `efSphereMetric x` on `efExteriorDomain`. -/
theorem efSphereMetric_posDef {x : Fin 4 → ℝ} (hx : x ∈ Lorentzian.efExteriorDomain)
    {u : Fin 2 → ℝ} (hu : u ≠ 0) : 0 < efSphereMetric x u u := by
  rw [efSphereMetric_apply]
  have hsin : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  rcases (by by_contra h; push Not at h; exact hu (by ext i; fin_cases i <;>
    [exact h.1; exact h.2]) : u 0 ≠ 0 ∨ u 1 ≠ 0) with h0 | h1
  · exact mul_pos (pow_pos hx.1 2) (add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0)
      (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)))
  · exact mul_pos (pow_pos hx.1 2) (add_pos_of_nonneg_of_pos (mul_self_nonneg _)
      (mul_pos (pow_pos hsin 2) (mul_self_pos.mpr h1)))

/-- Nondegeneracy of `efSphereMetric x` on `efExteriorDomain`. -/
theorem efSphereMetric_nondegenerate {x : Fin 4 → ℝ} (hx : x ∈ Lorentzian.efExteriorDomain) :
    (efSphereMetric x).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun u hu ↦ by
    by_contra hu0; exact (efSphereMetric_posDef hx hu0).ne' (hu u)

/-- Coordinate covariant derivative map `u ↦ ∇_{efSphereVec u} V` in Eddington--Finkelstein. -/
def efChristoffelCovDeriv (f ft fr : ℝ → ℝ → ℝ) (x V : Fin 4 → ℝ) :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun u α :=
    ∑ μ : Fin 4, ∑ ν : Fin 4, Lorentzian.efChristoffel 1 f ft fr x α μ ν * efSphereVec u μ * V ν
  map_add' u₁ u₂ := by
    ext α; have hadd : ∀ μ, efSphereVec (u₁ + u₂) μ = efSphereVec u₁ μ + efSphereVec u₂ μ :=
      fun μ ↦ congr_fun (efSphereVec.map_add u₁ u₂) μ
    simp only [Pi.add_apply, hadd, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext α; have hsmul : ∀ μ, efSphereVec (c • u) μ = c * efSphereVec u μ :=
      fun μ ↦ congr_fun (efSphereVec.map_smul c u) μ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hsmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring

/-- Coordinate null second fundamental form `χ_V(u, w) = g(∇_u V, w)` of a radial vector `V`. -/
def efSphereNullSecondFundForm (f ft fr : ℝ → ℝ → ℝ) (x V : Fin 4 → ℝ) :
    LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  (Lorentzian.efBilinForm 1 f x).comp (efChristoffelCovDeriv f ft fr x V) efSphereVec

/-- Evaluation formula for `efSphereNullSecondFundForm f ft fr x V u w`. -/
theorem efSphereNullSecondFundForm_apply (f ft fr : ℝ → ℝ → ℝ) (x V : Fin 4 → ℝ)
    (u w : Fin 2 → ℝ) : efSphereNullSecondFundForm f ft fr x V u w =
      Lorentzian.efBilin 1 f x (fun α ↦ ∑ μ : Fin 4, ∑ ν : Fin 4,
        Lorentzian.efChristoffel 1 f ft fr x α μ ν * efSphereVec u μ * V ν) (efSphereVec w) := by
  simp only [efSphereNullSecondFundForm, LinearMap.BilinForm.comp_apply,
    Lorentzian.efBilinForm_apply]; rfl

private theorem efSphereNullSecondFundForm_radial (f ft fr : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)
    (v₀ v₁ : ℝ) :
    efSphereNullSecondFundForm f ft fr x ![v₀, v₁, 0, 0] = (v₁ / x 1) • efSphereMetric x := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun w ↦ ?_
  have hc1 : Lorentzian.efChristoffel 1 f ft fr x 2 2 0 = 0 := rfl
  have hc2 : Lorentzian.efChristoffel 1 f ft fr x 2 2 1 = 1 / x 1 := rfl
  have hc3 : Lorentzian.efChristoffel 1 f ft fr x 2 3 0 = 0 := rfl
  have hc4 : Lorentzian.efChristoffel 1 f ft fr x 2 3 1 = 0 := rfl
  have hc5 : Lorentzian.efChristoffel 1 f ft fr x 3 2 0 = 0 := rfl
  have hc6 : Lorentzian.efChristoffel 1 f ft fr x 3 2 1 = 0 := rfl
  have hc7 : Lorentzian.efChristoffel 1 f ft fr x 3 3 0 = 0 := rfl
  have hc8 : Lorentzian.efChristoffel 1 f ft fr x 3 3 1 = 1 / x 1 := rfl
  change _ = (v₁ / x 1) * efSphereMetric x u w
  rw [efSphereNullSecondFundForm_apply, Lorentzian.efBilin_eq, efSphereMetric_apply]
  simp only [efSphereVec_apply_zero, efSphereVec_apply_one, efSphereVec_apply_two,
    efSphereVec_apply_three, mul_zero, zero_mul, add_zero, zero_add, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec4_two, vec4_three,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]; ring

/-- Exact outgoing spherical null expansion `tr_γ χ = 2 * (1 - 2M / r) / r` in Schwarzschild EF. -/
theorem nullExpansion_schwarzschildNullOut (M : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ Lorentzian.efExteriorDomain) :
    nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
          (schwarzschildLapseDr M) x (schwarzschildNullOut M (x 1))) =
      2 * (1 - 2 * M / x 1) / x 1 := by
  change nullExpansion _ _ (efSphereNullSecondFundForm _ _ _ x ![2, 1 - 2 * M / x 1, 0, 0]) = _
  rw [efSphereNullSecondFundForm_radial, nullExpansion_smul, nullExpansion_self]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.cast_ofNat]; ring

/-- Exact ingoing spherical null expansion `tr_γ \underline{χ} = -2 / r` in Schwarzschild EF. -/
theorem nullExpansion_schwarzschildNullIn (M : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ Lorentzian.efExteriorDomain) :
    nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
          (schwarzschildLapseDr M) x schwarzschildNullIn) = -2 / x 1 := by
  change nullExpansion _ _ (efSphereNullSecondFundForm _ _ _ x ![0, -1, 0, 0]) = _
  rw [efSphereNullSecondFundForm_radial, nullExpansion_smul, nullExpansion_self]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.cast_ofNat]; ring

/-- Spherical symmetry forces both trace-free shears to vanish in Schwarzschild spacetime. -/
theorem traceFreeShear_schwarzschildNull_eq_zero (M : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ Lorentzian.efExteriorDomain) :
    traceFreeShear (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
          (schwarzschildLapseDr M) x (schwarzschildNullOut M (x 1))) = 0 ∧
      traceFreeShear (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
          (schwarzschildLapseDr M) x schwarzschildNullIn) = 0 := by
  change traceFreeShear _ _ (efSphereNullSecondFundForm _ _ _ x ![2, 1 - 2 * M / x 1, 0, 0]) = 0
    ∧ traceFreeShear _ _ (efSphereNullSecondFundForm _ _ _ x ![0, -1, 0, 0]) = 0
  rw [efSphereNullSecondFundForm_radial, efSphereNullSecondFundForm_radial, traceFreeShear_smul,
    traceFreeShear_smul, traceFreeShear_self _ _ (by simp), smul_zero, smul_zero]; exact ⟨rfl, rfl⟩

/-- **Positive trapped witness**: every Schwarzschild sphere with `0 < r < 2M` is trapped. -/
theorem isTrappedAt_schwarzschild {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ Lorentzian.efExteriorDomain) (hlt : x 1 < 2 * M) :
    IsTrappedAt
      (nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
          (schwarzschildLapseDr M) x (schwarzschildNullOut M (x 1))))
      (nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
          (schwarzschildLapseDr M) x schwarzschildNullIn)) := by
  rw [nullExpansion_schwarzschildNullOut M hx, nullExpansion_schwarzschildNullIn M hx,
    isTrappedAt_iff]
  have h1 : 1 - 2 * M / x 1 < 0 := by rw [sub_neg, one_lt_div hx.1]; exact hlt
  refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) hx.1⟩
  rw [show 2 * (1 - 2 * M / x 1) / x 1 = -(2 * (2 * M / x 1 - 1) / x 1) by ring]
  exact neg_neg_of_pos (div_pos (mul_pos two_pos (by linarith)) hx.1)

/-- Concrete numerical trapped witness at `M = 1`, `r = 1`, `θ = π / 2`. -/
theorem exists_isTrappedAt_schwarzschild_witness :
    let x := Lorentzian.mkEfPt 0 1 (Real.pi / 2) 0
    ∃ hx : x ∈ Lorentzian.efExteriorDomain,
      let γ := efSphereMetric x; let hnd := efSphereMetric_nondegenerate hx
      let χ := efSphereNullSecondFundForm (schwarzschildLapse 1) schwarzschildLapseDt
        (schwarzschildLapseDr 1) x (schwarzschildNullOut 1 (x 1))
      let χBar := efSphereNullSecondFundForm (schwarzschildLapse 1) schwarzschildLapseDt
        (schwarzschildLapseDr 1) x schwarzschildNullIn
      nullExpansion γ hnd χ = -2 ∧ nullExpansion γ hnd χBar = -2 ∧
        IsTrappedAt (nullExpansion γ hnd χ) (nullExpansion γ hnd χBar) := by
  have hx := Lorentzian.mem_efExteriorDomain_witness
  refine ⟨hx, ?_, ?_, isTrappedAt_schwarzschild hx (by simp)⟩
  · rw [nullExpansion_schwarzschildNullOut 1 hx]; simp; norm_num
  · rw [nullExpansion_schwarzschildNullIn 1 hx]; simp

/-- **Horizon MOTS witness**: at `r = 2M` (`0 < M`), the Schwarzschild horizon sphere is MOTS. -/
theorem isMarginallyOuterTrappedAt_schwarzschild_horizon {M : ℝ} (hM : 0 < M) {x : Fin 4 → ℝ}
    (hx : x ∈ Lorentzian.efExteriorDomain) (heq : x 1 = 2 * M) :
    IsMarginallyOuterTrappedAt
      (nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
          (schwarzschildLapseDr M) x (schwarzschildNullOut M (x 1))))
      (nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
          (schwarzschildLapseDr M) x schwarzschildNullIn)) := by
  rw [nullExpansion_schwarzschildNullOut M hx, nullExpansion_schwarzschildNullIn M hx,
    isMarginallyOuterTrappedAt_iff, heq, div_self (mul_ne_zero two_ne_zero hM.ne')]
  exact ⟨by norm_num, div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩

/-- **Negative witness (exterior Schwarzschild)**: for `2M < r`, spheres are not trapped. -/
theorem not_isTrappedAt_schwarzschild_exterior {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ Lorentzian.efExteriorDomain) (hgt : 2 * M < x 1) :
    ¬ IsTrappedAt
      (nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
          (schwarzschildLapseDr M) x (schwarzschildNullOut M (x 1))))
      (nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
          (schwarzschildLapseDr M) x schwarzschildNullIn)) := by
  rw [nullExpansion_schwarzschildNullOut M hx, nullExpansion_schwarzschildNullIn M hx,
    isTrappedAt_iff]; intro ⟨h1, _⟩
  have hsub : 0 < 1 - 2 * M / x 1 := by rw [sub_pos, div_lt_one hx.1]; exact hgt
  have hpos : 0 < 2 * (1 - 2 * M / x 1) / x 1 := div_pos (mul_pos two_pos hsub) hx.1; linarith

/-- **Negative witness (Minkowski space)**: when `M = 0`, spheres are not trapped. -/
theorem not_isTrappedAt_minkowski_ef {x : Fin 4 → ℝ} (hx : x ∈ Lorentzian.efExteriorDomain) :
    ¬ IsTrappedAt
      (nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse 0) schwarzschildLapseDt
          (schwarzschildLapseDr 0) x (schwarzschildNullOut 0 (x 1))))
      (nullExpansion (efSphereMetric x) (efSphereMetric_nondegenerate hx)
        (efSphereNullSecondFundForm (schwarzschildLapse 0) schwarzschildLapseDt
          (schwarzschildLapseDr 0) x schwarzschildNullIn)) :=
  not_isTrappedAt_schwarzschild_exterior hx (by simpa using hx.1)
end EddingtonFinkelsteinWitnesses
end TauCeti.Manifold
end
