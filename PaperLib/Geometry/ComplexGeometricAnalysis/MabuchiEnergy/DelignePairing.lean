/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.MabuchiEnergy
public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.AubinEnergy
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy

import PaperLib.Geometry.Symplectic.Cohomology
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Archimedean Deligne Pairing Bridge, Cocycle Law, and Aubin Inequalities

On a compact Hausdorff boundaryless complex manifold `M` modelled on a complex normed space `E` of
complex dimension `n`, this module constructs the symmetric `(n + 1)`-multilinear archimedean
Deligne/Bott–Chern pairing relative to a closed `J_M`-invariant real two-form `σ` and bridges
archimedean Monge–Ampère energy and Aubin functionals to `AlgebraicGeometry.mongeAmpereEnergy`,
deriving the exact Aubin–Yau cocycle identity, first directional derivative, unconditional
dimension `n ≤ 1` vertical semipositivity, sharp two-sided Aubin inequalities, concavity on convex
vertically semipositive cones, and compact Kähler witnesses on `OnePoint ℂ`.

## Main declarations

- `TauCeti.SmoothTwoForm.archimedeanDelignePairing`,
  `TauCeti.SmoothTwoForm.archimedeanDelignePairing_apply`,
  `TauCeti.SmoothTwoForm.archimedeanDelignePairing_cons_zero`,
  `TauCeti.SmoothTwoForm.isSymmetric_archimedeanDelignePairing`.
- `TauCeti.SmoothTwoForm.archimedeanMongeAmpereEnergy_eq_deligne`,
  `TauCeti.SmoothTwoForm.archimedeanMongeAmpereEnergy_sub_eq`,
  `TauCeti.SmoothTwoForm.hasDerivAt_archimedeanMongeAmpereEnergy`,
  `TauCeti.SmoothTwoForm.deriv_archimedeanMongeAmpereEnergy_zero`.
- `TauCeti.SmoothTwoForm.isArchimedeanVerticallySemipositive_of_le_one`,
  `TauCeti.SmoothTwoForm.archimedeanAubinI_nonneg`,
  `TauCeti.SmoothTwoForm.one_div_succ_mul_archimedeanAubinI_le_archimedeanAubinJ`,
  `TauCeti.SmoothTwoForm.archimedeanAubinJ_le_div_succ_mul_archimedeanAubinI`,
  `TauCeti.SmoothTwoForm.concaveOn_archimedeanMongeAmpereEnergy`.
- `OnePoint.isKahler_fubiniStudyForm`, `OnePoint.not_isKahler_neg_fubiniStudyForm`,
  `OnePoint.mongeAmpereTotalVolume_fubiniStudyForm_pos`.
-/

@[expose] public section
noncomputable section

open Finset Function Filter
open scoped Manifold ContDiff ComplexConjugate Topology TauCeti.ComplexManifold

namespace TauCeti
namespace SmoothTwoForm

section ArchimedeanEnergy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

omit [FiniteDimensional ℂ E] in
private lemma funSMulₗ_add_left {k : ℕ} (f g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.funSMulₗ (f + g) α = SmoothForm.funSMulₗ f α + SmoothForm.funSMulₗ g α := by
  ext x v; simp [add_mul]

omit [FiniteDimensional ℂ E] in
private lemma funSMulₗ_smul_left {k : ℕ} (c : ℝ) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.funSMulₗ (c • f) α = c • SmoothForm.funSMulₗ f α := by
  ext x v; simp [mul_assoc]

omit [FiniteDimensional ℂ E] in
private lemma funSMulₗ_cast {a b : ℕ} (h : a = b) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ a) :
    SmoothForm.funSMulₗ f (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h α) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h (SmoothForm.funSMulₗ f α) := by
  subst h; rfl

omit [FiniteDimensional ℂ E] in
private lemma funSMulₗ_wedge_left {k l : ℕ} (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (β : SmoothForm 𝓘(ℝ, E) M ℝ l) :
    SmoothForm.funSMulₗ f (SmoothForm.wedge α β) =
      SmoothForm.wedge (SmoothForm.funSMulₗ f α) β := by
  ext x v
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, SmoothForm.coe_wedge,
    SmoothForm.coe_wedge, RoughForm.wedge_apply, RoughForm.wedge_apply, SmoothForm.coe_funSMulₗ]
  simp only [ContinuousAlternatingMap.smul_apply, smul_mul_assoc,
    smul_comm (Equiv.Perm.sign _) (f x)]
  rw [← Finset.smul_sum, smul_comm (f x)]

/-- Curvature two-form `t • σ` or `t • σ + realIDelDelBar E φ` used in slot `i` of the `j`-th
summand of the Deligne/Bott–Chern pairing. -/
private def deligneSlotCurv (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ} (j : Fin (n + 1))
    (p : Fin (n + 1) → ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (i : Fin n) : SmoothTwoForm 𝓘(ℝ, E) M :=
  if (j.succAbove i).val < j.val then (p (j.succAbove i)).1 • σ
  else (p (j.succAbove i)).1 • σ + realIDelDelBar E (p (j.succAbove i)).2

private lemma deligneSummand_update_add [CompactSpace M] (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) [DecidableEq (Fin (n + 1))] (j k : Fin (n + 1))
    (p : Fin (n + 1) → ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (x y : ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (Function.update p k (x + y) j).2
          (wedgeProd (deligneSlotCurv σ j (Function.update p k (x + y))))).1 =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ (Function.update p k x j).2
            (wedgeProd (deligneSlotCurv σ j (Function.update p k x)))).1 +
        integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ (Function.update p k y j).2
            (wedgeProd (deligneSlotCurv σ j (Function.update p k y)))).1 := by
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  by_cases hkj : k = j
  · subst hkj
    have hcurv (z : ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
        deligneSlotCurv σ k (Function.update p k z) = deligneSlotCurv σ k p := by
      ext i; simp [deligneSlotCurv, Fin.succAbove_ne]
    simp only [Function.update_self, Prod.snd_add, hcurv, funSMulₗ_add_left, Submodule.coe_add]
    exact integralTopForm_add_of_compactSpace o
      ((SmoothForm.funSMulₗ x.2 _).isSmoothForm.of_le bot_le)
      ((SmoothForm.funSMulₗ y.2 _).isSmoothForm.of_le bot_le)
  · obtain ⟨i₀, rfl⟩ := Fin.exists_succAbove_eq hkj
    have hj (z : ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
        (Function.update p (j.succAbove i₀) z j).2 = (p j).2 := by
      rw [Function.update_of_ne (Fin.succAbove_ne j i₀).symm]
    let cOf : ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ → SmoothTwoForm 𝓘(ℝ, E) M := fun z ↦
      if (j.succAbove i₀).val < j.val then z.1 • σ else z.1 • σ + realIDelDelBar E z.2
    have hcurv (z : ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
        deligneSlotCurv σ j (Function.update p (j.succAbove i₀) z) =
          Function.update (deligneSlotCurv σ j p) i₀ (cOf z) := by
      ext i; by_cases hi : i = i₀
      · subst hi; simp [deligneSlotCurv, cOf]
      · have hne : j.succAbove i ≠ j.succAbove i₀ := Fin.succAbove_right_injective.ne hi
        simp [deligneSlotCurv, hi, hne]
    have hc_add : cOf (x + y) = cOf x + cOf y := by
      dsimp [cOf]; split_ifs
      · simp [add_smul]
      · simp [add_smul, map_add]; abel
    simp only [hj, hcurv, hc_add, wedgeProd_update_add, map_add, Submodule.coe_add]
    exact integralTopForm_add_of_compactSpace o
      ((SmoothForm.funSMulₗ (p j).2 _).isSmoothForm.of_le bot_le)
      ((SmoothForm.funSMulₗ (p j).2 _).isSmoothForm.of_le bot_le)

private lemma deligneSummand_update_smul (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) [DecidableEq (Fin (n + 1))] (j k : Fin (n + 1))
    (p : Fin (n + 1) → ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ)
    (x : ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (Function.update p k (c • x) j).2
          (wedgeProd (deligneSlotCurv σ j (Function.update p k (c • x))))).1 =
      c * integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (Function.update p k x j).2
          (wedgeProd (deligneSlotCurv σ j (Function.update p k x)))).1 := by
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  by_cases hkj : k = j
  · subst hkj
    have hcurv (z : ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
        deligneSlotCurv σ k (Function.update p k z) = deligneSlotCurv σ k p := by
      ext i; simp [deligneSlotCurv, Fin.succAbove_ne]
    simp only [Function.update_self, Prod.smul_snd, hcurv, funSMulₗ_smul_left,
      SmoothForm.smul_toRoughForm, integralTopForm_smul]
  · obtain ⟨i₀, rfl⟩ := Fin.exists_succAbove_eq hkj
    have hj (z : ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
        (Function.update p (j.succAbove i₀) z j).2 = (p j).2 := by
      rw [Function.update_of_ne (Fin.succAbove_ne j i₀).symm]
    let cOf : ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ → SmoothTwoForm 𝓘(ℝ, E) M := fun z ↦
      if (j.succAbove i₀).val < j.val then z.1 • σ else z.1 • σ + realIDelDelBar E z.2
    have hcurv (z : ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
        deligneSlotCurv σ j (Function.update p (j.succAbove i₀) z) =
          Function.update (deligneSlotCurv σ j p) i₀ (cOf z) := by
      ext i; by_cases hi : i = i₀
      · subst hi; simp [deligneSlotCurv, cOf]
      · have hne : j.succAbove i ≠ j.succAbove i₀ := Fin.succAbove_right_injective.ne hi
        simp [deligneSlotCurv, hi, hne]
    have hc_smul : cOf (c • x) = c • cOf x := by
      dsimp [cOf]; split_ifs
      · simp [mul_smul]
      · simp [mul_smul, map_smul, smul_add]
    simp only [hj, hcurv, hc_smul, wedgeProd_update_smul, map_smul, SmoothForm.smul_toRoughForm,
      integralTopForm_smul]

/-- **Archimedean Deligne/Bott–Chern `(n + 1)`-multilinear intersection pairing** on formal
metrized pairs `ℝ × C^∞(M, ℝ)` relative to `σ`. -/
def archimedeanDelignePairing [CompactSpace M] (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    (Fin (n + 1) → ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) →ₘₗ[ℝ] ℝ where
  toFun p := (n.factorial : ℝ)⁻¹ * ∑ j : Fin (n + 1),
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (SmoothForm.funSMulₗ (p j).2 (wedgeProd fun i : Fin n ↦
        if (j.succAbove i).val < j.val then (p (j.succAbove i)).1 • σ
        else (p (j.succAbove i)).1 • σ + realIDelDelBar E (p (j.succAbove i)).2)).1
  map_update_add' p k x y := by
    change (n.factorial : ℝ)⁻¹ * ∑ j : Fin (n + 1),
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (Function.update p k (x + y) j).2
          (wedgeProd (deligneSlotCurv σ j (Function.update p k (x + y))))).1 = _
    rw [Finset.sum_congr rfl fun j _ ↦ deligneSummand_update_add σ hn j k p x y,
      Finset.sum_add_distrib, mul_add]
    rfl
  map_update_smul' p k c x := by
    change (n.factorial : ℝ)⁻¹ * ∑ j : Fin (n + 1),
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (Function.update p k (c • x) j).2
          (wedgeProd (deligneSlotCurv σ j (Function.update p k (c • x))))).1 =
      c * ((n.factorial : ℝ)⁻¹ * ∑ j : Fin (n + 1),
        integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ (Function.update p k x j).2
            (wedgeProd (deligneSlotCurv σ j (Function.update p k x)))).1)
    rw [Finset.sum_congr rfl fun j _ ↦ deligneSummand_update_smul σ hn j k p c x,
      ← Finset.mul_sum]; ring

/-- Pointwise evaluation formula for `archimedeanDelignePairing`. -/
theorem archimedeanDelignePairing_apply [CompactSpace M] (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n)
    (p : Fin (n + 1) → ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanDelignePairing hn p = (n.factorial : ℝ)⁻¹ * ∑ j : Fin (n + 1),
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (p j).2 (wedgeProd fun i : Fin n ↦
          if (j.succAbove i).val < j.val then (p (j.succAbove i)).1 • σ
          else (p (j.succAbove i)).1 • σ + realIDelDelBar E (p (j.succAbove i)).2)).1 := (rfl)

/-- Evaluating `archimedeanDelignePairing` with `(0, v)` in slot `0` collapses to the `j = 0`
integral `(1 / n!) ∫_M v ∧ ⋀_i (t_i σ + i ∂ ∂bar φ_i)`. -/
theorem archimedeanDelignePairing_cons_zero [CompactSpace M] (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (q : Fin n → ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanDelignePairing hn (Fin.cons ((0 : ℝ), v) q) =
      (n.factorial : ℝ)⁻¹ *
        integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ v
            (wedgeProd fun i : Fin n ↦ (q i).1 • σ + realIDelDelBar E (q i).2)).1 := by
  let p : Fin (n + 1) → ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := Fin.cons ((0 : ℝ), v) q
  have hzero : deligneSlotCurv σ 0 p =
      fun i : Fin n ↦ (q i).1 • σ + realIDelDelBar E (q i).2 := by
    ext i; simp [deligneSlotCurv, p]
  have hsucc : ∀ k : Fin n,
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (p k.succ).2 (wedgeProd (deligneSlotCurv σ k.succ p))).1 = 0 :=
    fun k ↦ by
      let i₀ : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩
      have hw : wedgeProd (deligneSlotCurv σ k.succ p) = 0 := by
        refine wedgeProd_coord_zero (i := i₀) ?_
        have h0 : k.succ.succAbove i₀ = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)
        simp [deligneSlotCurv, h0, p]
      rw [hw, map_zero, Submodule.coe_zero, integralTopForm_zero]
  change (n.factorial : ℝ)⁻¹ * ∑ j : Fin (n + 1),
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (SmoothForm.funSMulₗ (p j).2 (wedgeProd (deligneSlotCurv σ j p))).1 = _
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ ↦ hsucc k, add_zero, hzero]
  rfl

/-- **Symmetry of the archimedean Deligne pairing** when `σ` is `d`-closed and `J_M`-invariant. -/
theorem isSymmetric_archimedeanDelignePairing [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ_closed : σ.IsClosed)
    (hσ_inv : σ.Invariant (ofComplexManifold E M)) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    (σ.archimedeanDelignePairing hn).IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]; intro π p
  exact apply_comp_perm_of_adj (fun a ha u ↦ by
    set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    let a₀ : Fin (n + 1) := ⟨a, Nat.lt_of_succ_lt ha⟩
    let a₁ : Fin (n + 1) := ⟨a + 1, ha⟩
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap a₀ a₁
    let S : (Fin (n + 1) → ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) → Fin (n + 1) → ℝ := fun q j ↦
      integralTopForm o (SmoothForm.funSMulₗ (q j).2 (wedgeProd (deligneSlotCurv σ j q))).1
    change (n.factorial : ℝ)⁻¹ * ∑ j : Fin (n + 1), S (u ∘ sw) j =
      (n.factorial : ℝ)⁻¹ * ∑ j : Fin (n + 1), S u j
    congr 1
    have hother : ∀ j : Fin (n + 1), j ≠ a₀ → j ≠ a₁ → S (u ∘ sw) j = S u j := by
      intro j hj0 hj1
      have hja : j.val ≠ a ∧ j.val ≠ a + 1 :=
        ⟨fun h ↦ hj0 (Fin.ext h), fun h ↦ hj1 (Fin.ext h)⟩
      have hswj : sw j = j := Equiv.swap_apply_of_ne_of_ne hj0 hj1
      have htau_ex : ∀ i : Fin n, ∃ i' : Fin n, j.succAbove i' = sw (j.succAbove i) := fun i ↦
        Fin.exists_succAbove_eq fun h ↦ Fin.succAbove_ne j i (sw.injective (h.trans hswj.symm))
      let fτ : Fin n → Fin n := fun i ↦ (htau_ex i).choose
      have hfτ : ∀ i : Fin n, j.succAbove (fτ i) = sw (j.succAbove i) := fun i ↦
        (htau_ex i).choose_spec
      have hfτ_inv : ∀ i : Fin n, fτ (fτ i) = i := fun i ↦
        Fin.succAbove_right_injective (by rw [hfτ, hfτ]; exact Equiv.swap_apply_self a₀ a₁ _)
      let τ : Equiv.Perm (Fin n) := ⟨fτ, fτ, hfτ_inv, hfτ_inv⟩
      have hcurv : deligneSlotCurv σ j (u ∘ sw) = deligneSlotCurv σ j u ∘ τ := by
        funext i
        have hlt_iff : (j.succAbove i).val < j.val ↔ (sw (j.succAbove i)).val < j.val := by
          by_cases h0 : j.succAbove i = a₀
          · rw [h0, Equiv.swap_apply_left]; dsimp [a₀, a₁]; omega
          · by_cases h1 : j.succAbove i = a₁
            · rw [h1, Equiv.swap_apply_right]; dsimp [a₀, a₁]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
        simp only [deligneSlotCurv, Function.comp_apply, τ, Equiv.coe_fn_mk, hfτ, hlt_iff]
      dsimp [S]; rw [hswj, hcurv, wedgeProd_comp_perm]
    have hpair : S (u ∘ sw) a₀ + S (u ∘ sw) a₁ = S u a₀ + S u a₁ := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      let i_p : Fin (m + 1) := ⟨a, by omega⟩
      have ha₀_succ : a₀.succAbove i_p = a₁ := by
        rw [Fin.succAbove_of_le_castSucc]; · rfl
        · exact le_rfl
      have ha₁_succ : a₁.succAbove i_p = a₀ := by
        rw [Fin.succAbove_of_castSucc_lt]; · rfl
        · change a < a + 1; omega
      have hrest : ∀ k : Fin m, a₀.succAbove (i_p.succAbove k) =
          a₁.succAbove (i_p.succAbove k) := fun k ↦ by
        rcases lt_or_ge k.val a with hlt | hge
        · have h1 : k.castSucc < i_p := hlt
          rw [Fin.succAbove_of_castSucc_lt i_p k h1,
            Fin.succAbove_of_castSucc_lt a₀ k.castSucc hlt,
            Fin.succAbove_of_castSucc_lt a₁ k.castSucc (by change k.val < a + 1; omega)]
        · have h1 : i_p ≤ k.castSucc := hge
          rw [Fin.succAbove_of_le_castSucc i_p k h1,
            Fin.succAbove_of_le_castSucc a₀ k.succ (by change a ≤ k.val + 1; omega),
            Fin.succAbove_of_le_castSucc a₁ k.succ (by change a + 1 ≤ k.val + 1; omega)]
      let ξ : Fin m → SmoothTwoForm 𝓘(ℝ, E) M := fun k ↦
        if (a₀.succAbove (i_p.succAbove k)).val < a then
          (u (a₀.succAbove (i_p.succAbove k))).1 • σ
        else (u (a₀.succAbove (i_p.succAbove k))).1 • σ +
          realIDelDelBar E (u (a₀.succAbove (i_p.succAbove k))).2
      let Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m) := wedgeProd ξ
      have hΘ_closed : Θ.IsClosed := wedgeProd_isClosed fun k ↦ by
        dsimp [ξ]; split_ifs
        · exact hσ_closed.smul _
        · exact (hσ_closed.smul _).add (isClosed_realIDelDelBar _)
      have hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType
          (ofComplexManifold E M) m m := wedgeProd_isOfType fun k ↦ by
        dsimp [ξ]; split_ifs
        · exact hσ_inv.smul _
        · exact (hσ_inv.smul _).add (invariant_realIDelDelBar _)
      let gπ : Fin (m + 1) → Fin (m + 1) := Fin.cases i_p i_p.succAbove
      have hgπ_inj : Function.Injective gπ := by
        intro x y hxy
        induction x using Fin.cases with
        | zero =>
          induction y using Fin.cases with
          | zero => rfl
          | succ k => exact absurd hxy.symm (Fin.succAbove_ne i_p k)
        | succ k₁ =>
          induction y using Fin.cases with
          | zero => exact absurd hxy (Fin.succAbove_ne i_p k₁)
          | succ k₂ => exact congrArg Fin.succ (Fin.succAbove_right_injective hxy)
      let π_p : Equiv.Perm (Fin (m + 1)) :=
        Equiv.ofBijective gπ (Finite.injective_iff_bijective.mp hgπ_inj)
      have htail_eq : ∀ q : Fin (m + 2) → ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
          (∀ k : Fin m, q (a₀.succAbove (i_p.succAbove k)) =
            u (a₀.succAbove (i_p.succAbove k))) →
          deligneSlotCurv σ a₀ q ∘ π_p =
            Fin.cons ((q a₁).1 • σ + realIDelDelBar E (q a₁).2) ξ ∧
          deligneSlotCurv σ a₁ q ∘ π_p = Fin.cons ((q a₀).1 • σ) ξ := by
        intro q hq; refine ⟨?_, ?_⟩
        · funext l; refine Fin.cases ?_ (fun k ↦ ?_) l
          · simp only [Function.comp_apply, π_p, Equiv.ofBijective_apply, gπ, Fin.cases_zero,
              Fin.cons_zero, deligneSlotCurv, ha₀_succ]
            exact ite_eq_right (by change ¬ (a + 1 < a); omega)
          · simp only [Function.comp_apply, π_p, Equiv.ofBijective_apply, gπ, Fin.cases_succ,
              Fin.cons_succ, deligneSlotCurv, hq k, ξ]; rfl
        · funext l; refine Fin.cases ?_ (fun k ↦ ?_) l
          · simp only [Function.comp_apply, π_p, Equiv.ofBijective_apply, gπ, Fin.cases_zero,
              Fin.cons_zero, deligneSlotCurv, ha₁_succ]
            exact ite_eq_left (by change a < a + 1; omega)
          · simp only [Function.comp_apply, π_p, Equiv.ofBijective_apply, gπ, Fin.cases_succ,
              Fin.cons_succ, deligneSlotCurv, ← hrest k, hq k, ξ]
            have hiff : (a₀.succAbove (i_p.succAbove k)).val < a + 1 ↔
                (a₀.succAbove (i_p.succAbove k)).val < a := by
              have hne0 : (a₀.succAbove (i_p.succAbove k)).val ≠ a :=
                fun hv ↦ Fin.succAbove_ne a₀ _ (Fin.ext hv)
              omega
            simp only [a₁, hiff]
      obtain ⟨hu0, hu1⟩ := htail_eq u fun _ ↦ rfl
      obtain ⟨hsw0, hsw1⟩ := htail_eq (u ∘ sw) fun k ↦ by
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne a₀ _)
          (by rw [hrest k]; exact Fin.succAbove_ne a₁ _)]
      let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1))
      have hexpand : ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (η : SmoothTwoForm 𝓘(ℝ, E) M),
          SmoothForm.funSMulₗ φ (wedgeProd (Fin.cons η ξ)) =
            L (SmoothForm.wedge (SmoothForm.funSMulₗ φ η) Θ) := fun φ η ↦ by
        rw [wedgeProd_cons, funSMulₗ_cast, funSMulₗ_wedge_left]
      have evalS : ∀ (q : Fin (m + 2) → ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
          (h0 : deligneSlotCurv σ a₀ q ∘ π_p =
            Fin.cons ((q a₁).1 • σ + realIDelDelBar E (q a₁).2) ξ)
          (h1 : deligneSlotCurv σ a₁ q ∘ π_p = Fin.cons ((q a₀).1 • σ) ξ),
          S q a₀ + S q a₁ =
            integralTopForm o (L (SmoothForm.wedge
                (SmoothForm.funSMulₗ (q a₀).2 ((q a₁).1 • σ)) Θ)).1 +
              integralTopForm o (L (SmoothForm.wedge
                (SmoothForm.funSMulₗ (q a₀).2 (realIDelDelBar E (q a₁).2)) Θ)).1 +
              integralTopForm o (L (SmoothForm.wedge
                (SmoothForm.funSMulₗ (q a₁).2 ((q a₀).1 • σ)) Θ)).1 := by
        intro q h0 h1; dsimp [S]
        rw [← wedgeProd_comp_perm (deligneSlotCurv σ a₀ q) π_p, h0,
          ← wedgeProd_comp_perm (deligneSlotCurv σ a₁ q) π_p, h1,
          hexpand, hexpand, map_add (SmoothForm.funSMulₗ (q a₀).2),
          LinearMap.map_add₂, map_add L, Submodule.coe_add,
          integralTopForm_add_of_compactSpace o
            ((L _).isSmoothForm.of_le bot_le) ((L _).isSmoothForm.of_le bot_le)]
      rw [evalS (u ∘ sw) hsw0 hsw1, evalS u hu0 hu1]
      simp only [Function.comp_apply, sw, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hsymm := integralTopForm_funSMul_realIDelDelBar_wedge_eq_succ hn
        (u a₁).2 (u a₀).2 hΘ_closed hΘ_type
      dsimp [o, L] at hsymm ⊢; linarith
    have ha₀1 : a₀ ≠ a₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [a₀, a₁] at this; omega
    have hsplit : ∀ f : Fin (n + 1) → ℝ, ∑ j : Fin (n + 1), f j = (f a₀ + f a₁) +
          ∑ j ∈ (Finset.univ.erase a₀).erase a₁, f j := fun f ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha₀1.symm, Finset.mem_univ a₁⟩),
        add_assoc]
    rw [hsplit (S (u ∘ sw)), hsplit (S u), hpair]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ hother j
      (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1) π p

/-- Vertical embedding `ι(φ) = (0, φ)` into `ℝ × C^∞(M, ℝ)`. -/
private abbrev deligneInr : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ]
    ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  LinearMap.inr ℝ ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯

/-- Basepoint metrized pair `L₀ = (1, 0)` representing the unperturbed form `σ`. -/
private abbrev deligneBase : ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := (1, 0)

private lemma archimedean_pureMongeAmpere_eq [CompactSpace M] (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (ψ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    AlgebraicGeometry.pureMongeAmpere (σ.archimedeanDelignePairing hn) deligneInr deligneBase ψ v =
      (n.factorial : ℝ)⁻¹ *
        integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ v ((σ.perturbedForm ψ).wedgePow n)).1 := by
  rw [AlgebraicGeometry.pureMongeAmpere_apply]
  change σ.archimedeanDelignePairing hn (Fin.cons ((0 : ℝ), v) _) = _
  rw [archimedeanDelignePairing_cons_zero]
  have hcurv : (fun _ : Fin n ↦
      (AlgebraicGeometry.twistedClass deligneInr deligneBase ψ).1 • σ +
        realIDelDelBar E (AlgebraicGeometry.twistedClass deligneInr deligneBase ψ).2) =
      fun _ : Fin n ↦ σ.perturbedForm ψ := by
    ext _; simp [AlgebraicGeometry.twistedClass_def, perturbedForm_def]
  rw [hcurv, wedgeProd_const]

/-- Bridge identity: `σ.archimedeanMongeAmpereEnergy` agrees with
`AlgebraicGeometry.mongeAmpereEnergy` of `σ.archimedeanDelignePairing`. -/
theorem archimedeanMongeAmpereEnergy_eq_deligne [CompactSpace M] (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanMongeAmpereEnergy hn φ =
      AlgebraicGeometry.mongeAmpereEnergy (σ.archimedeanDelignePairing hn)
        (LinearMap.inr ℝ ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (1, 0) φ := by
  rw [archimedeanMongeAmpereEnergy_def, AlgebraicGeometry.mongeAmpereEnergy_def]
  have hterm : ∀ j : Fin (n + 1),
      (σ.archimedeanDelignePairing hn)
        (Fin.cons (deligneInr φ)
          (fun i : Fin n ↦ if i.val < j.val then
            AlgebraicGeometry.twistedClass deligneInr deligneBase φ else deligneBase)) =
        (n.factorial : ℝ)⁻¹ *
          integralTopForm
            ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
            (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
              (by omega : 2 * j.val + 2 * (n - j.val) = 2 * n)
              (SmoothForm.funSMulₗ φ (SmoothForm.wedge
                ((σ.perturbedForm φ).wedgePow j.val) (σ.wedgePow (n - j.val))))).1 := fun j ↦ by
    change σ.archimedeanDelignePairing hn (Fin.cons ((0 : ℝ), φ) _) = _
    rw [archimedeanDelignePairing_cons_zero]; congr 1
    have hcurv : (fun i : Fin n ↦
        (if i.val < j.val then AlgebraicGeometry.twistedClass deligneInr deligneBase φ
          else deligneBase).1 • σ +
        realIDelDelBar E (if i.val < j.val then
          AlgebraicGeometry.twistedClass deligneInr deligneBase φ else deligneBase).2) =
        fun i : Fin n ↦ if i.val < j.val then σ.perturbedForm φ else σ := by
      ext i; split_ifs <;> simp [AlgebraicGeometry.twistedClass_def, perturbedForm_def]
    rw [hcurv, wedgeProd_prefix_eq_cast_wedgePow]
    rw [funSMulₗ_cast]
  simp only [hterm, ← Finset.mul_sum, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_inv_rev]; ring

private lemma archimedeanMongeAmpereEnergy_perturbedForm_eq_deligne [CompactSpace M]
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (ψ η : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (σ.perturbedForm ψ).archimedeanMongeAmpereEnergy hn η =
      AlgebraicGeometry.mongeAmpereEnergy (σ.archimedeanDelignePairing hn) deligneInr
        (AlgebraicGeometry.twistedClass deligneInr deligneBase ψ) η := by
  rw [archimedeanMongeAmpereEnergy_def, AlgebraicGeometry.mongeAmpereEnergy_def]
  have hterm : ∀ j : Fin (n + 1),
      (σ.archimedeanDelignePairing hn)
        (Fin.cons (deligneInr η)
          (fun i : Fin n ↦ if i.val < j.val then
            AlgebraicGeometry.twistedClass deligneInr
              (AlgebraicGeometry.twistedClass deligneInr deligneBase ψ) η
            else AlgebraicGeometry.twistedClass deligneInr deligneBase ψ)) =
        (n.factorial : ℝ)⁻¹ *
          integralTopForm
            ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
            (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
              (by omega : 2 * j.val + 2 * (n - j.val) = 2 * n)
              (SmoothForm.funSMulₗ η (SmoothForm.wedge
                (((σ.perturbedForm ψ).perturbedForm η).wedgePow j.val)
                ((σ.perturbedForm ψ).wedgePow (n - j.val))))).1 := fun j ↦ by
    change σ.archimedeanDelignePairing hn (Fin.cons ((0 : ℝ), η) _) = _
    rw [archimedeanDelignePairing_cons_zero]; congr 1
    have hcurv : (fun i : Fin n ↦
        (if i.val < j.val then AlgebraicGeometry.twistedClass deligneInr
            (AlgebraicGeometry.twistedClass deligneInr deligneBase ψ) η
          else AlgebraicGeometry.twistedClass deligneInr deligneBase ψ).1 • σ +
        realIDelDelBar E (if i.val < j.val then AlgebraicGeometry.twistedClass deligneInr
            (AlgebraicGeometry.twistedClass deligneInr deligneBase ψ) η
          else AlgebraicGeometry.twistedClass deligneInr deligneBase ψ).2) =
        fun i : Fin n ↦ if i.val < j.val then (σ.perturbedForm ψ).perturbedForm η
          else σ.perturbedForm ψ := by
      ext i; split_ifs
      · simp [AlgebraicGeometry.twistedClass_def, perturbedForm_def, map_add, add_assoc]
      · simp [AlgebraicGeometry.twistedClass_def, perturbedForm_def]
    rw [hcurv, wedgeProd_prefix_eq_cast_wedgePow]
    rw [funSMulₗ_cast]
  simp only [hterm, ← Finset.mul_sum, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_inv_rev]; ring

private lemma archimedeanAubinI_eq_deligne [CompactSpace M] (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanAubinI hn φ ψ =
      AlgebraicGeometry.aubinMabuchiI (σ.archimedeanDelignePairing hn) deligneInr
        deligneBase φ ψ := by
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  rw [AlgebraicGeometry.aubinMabuchiI_def, archimedean_pureMongeAmpere_eq,
    archimedean_pureMongeAmpere_eq, archimedeanAubinI_def]
  let F₁ := SmoothForm.funSMulₗ (φ - ψ) ((σ.perturbedForm ψ).wedgePow n)
  let F₂ := SmoothForm.funSMulₗ (φ - ψ) ((σ.perturbedForm φ).wedgePow n)
  have hsub : (SmoothForm.funSMulₗ (φ - ψ)
      ((σ.perturbedForm ψ).wedgePow n - (σ.perturbedForm φ).wedgePow n)).1 =
      F₁.1 + ((-1 : ℝ) • F₂).1 := by
    rw [map_sub]; ext x v; simp [F₁, F₂, sub_eq_add_neg]
  rw [hsub, integralTopForm_add_of_compactSpace o (F₁.isSmoothForm.of_le bot_le)
    (((-1 : ℝ) • F₂).isSmoothForm.of_le bot_le), SmoothForm.smul_toRoughForm,
    integralTopForm_smul]; ring

private lemma archimedeanAubinJ_eq_deligne [CompactSpace M] (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanAubinJ hn φ ψ =
      AlgebraicGeometry.aubinMabuchiJ (σ.archimedeanDelignePairing hn) deligneInr
        deligneBase ψ φ := by
  rw [archimedeanAubinJ_def, AlgebraicGeometry.aubinMabuchiJ_def, archimedean_pureMongeAmpere_eq,
    archimedeanMongeAmpereEnergy_eq_deligne, archimedeanMongeAmpereEnergy_eq_deligne]

/-- **Exact Aubin–Yau cocycle identity**: `E_σ(φ) - E_σ(ψ) = E_{σ_ψ}(φ - ψ)` when `σ` is closed and
`J_M`-invariant. -/
theorem archimedeanMongeAmpereEnergy_sub_eq [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ_closed : σ.IsClosed)
    (hσ_inv : σ.Invariant (ofComplexManifold E M)) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanMongeAmpereEnergy hn φ - σ.archimedeanMongeAmpereEnergy hn ψ =
      (σ.perturbedForm ψ).archimedeanMongeAmpereEnergy hn (φ - ψ) := by
  rw [archimedeanMongeAmpereEnergy_eq_deligne, archimedeanMongeAmpereEnergy_eq_deligne,
    archimedeanMongeAmpereEnergy_perturbedForm_eq_deligne]
  exact AlgebraicGeometry.mongeAmpereEnergy_sub_mongeAmpereEnergy
    (isSymmetric_archimedeanDelignePairing hσ_closed hσ_inv hn) deligneInr deligneBase φ ψ

/-- **First directional derivative of archimedean Monge–Ampère energy** along `t ↦ φ + t • v`:
`HasDerivAt (fun t ↦ E_σ(φ + t • v)) ((1 / n!) ∫_M v σ_{φ + t₀ • v}^n) t₀`. -/
theorem hasDerivAt_archimedeanMongeAmpereEnergy [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ_closed : σ.IsClosed)
    (hσ_inv : σ.Invariant (ofComplexManifold E M)) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ σ.archimedeanMongeAmpereEnergy hn (φ + t • v))
      ((n.factorial : ℝ)⁻¹ *
        integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ v ((σ.perturbedForm (φ + t₀ • v)).wedgePow n)).1) t₀ := by
  have hfun : (fun t : ℝ ↦ σ.archimedeanMongeAmpereEnergy hn (φ + t • v)) =
      fun t : ℝ ↦ AlgebraicGeometry.mongeAmpereEnergy (σ.archimedeanDelignePairing hn)
        deligneInr deligneBase (φ + t • v) :=
    funext fun t ↦ σ.archimedeanMongeAmpereEnergy_eq_deligne hn (φ + t • v)
  rw [hfun, ← archimedean_pureMongeAmpere_eq]
  exact AlgebraicGeometry.hasDerivAt_mongeAmpereEnergy
    (isSymmetric_archimedeanDelignePairing hσ_closed hσ_inv hn) deligneInr deligneBase φ v t₀

/-- Directional derivative at `t = 0`: `d/dt|_{t=0} E_σ(φ + t • v) = (1 / n!) ∫_M v σ_φ^n`. -/
theorem deriv_archimedeanMongeAmpereEnergy_zero [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ_closed : σ.IsClosed)
    (hσ_inv : σ.Invariant (ofComplexManifold E M)) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    deriv (fun t : ℝ ↦ σ.archimedeanMongeAmpereEnergy hn (φ + t • v)) 0 =
      (n.factorial : ℝ)⁻¹ *
        integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ v ((σ.perturbedForm φ).wedgePow n)).1 := by
  simpa using (hasDerivAt_archimedeanMongeAmpereEnergy hσ_closed hσ_inv hn φ v 0).deriv

private lemma isVerticallySemipositive_deligne_of_archimedean [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ_closed : σ.IsClosed)
    (hσ_inv : σ.Invariant (ofComplexManifold E M)) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {C : Set C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hC_ne : C.Nonempty)
    (hC : σ.IsArchimedeanVerticallySemipositive hn C) :
    AlgebraicGeometry.IsVerticallySemipositive (σ.archimedeanDelignePairing hn) deligneInr
      deligneBase C := by
  cases n with
  | zero => exact AlgebraicGeometry.isVerticallySemipositive_zero _ _ _ C
  | succ m =>
    have hsymm := isSymmetric_archimedeanDelignePairing hσ_closed hσ_inv hn
    rw [AlgebraicGeometry.isVerticallySemipositive_iff_cons_cons hsymm deligneInr deligneBase hC_ne]
    intro v φ hφ
    let q : Fin (m + 1) → ℝ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      Fin.cons (deligneInr v)
        (fun k : Fin m ↦ AlgebraicGeometry.twistedClass deligneInr deligneBase (φ k))
    change σ.archimedeanDelignePairing hn (Fin.cons ((0 : ℝ), v) q) ≤ 0
    rw [archimedeanDelignePairing_cons_zero]
    have hcurv : (fun i : Fin (m + 1) ↦ (q i).1 • σ + realIDelDelBar E (q i).2) =
        Fin.cons (realIDelDelBar E v) (fun k : Fin m ↦ σ.perturbedForm (φ k)) :=
      funext fun i ↦ Fin.cases (by simp [q, deligneInr])
        (fun k ↦ by simp [q, AlgebraicGeometry.twistedClass_def, perturbedForm_def]) i
    rw [hcurv, wedgeProd_cons]
    have hsmul : SmoothForm.funSMulₗ v
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.wedge (realIDelDelBar E v) (wedgeProd fun k ↦ σ.perturbedForm (φ k)))) =
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E v))
            (wedgeProd fun k ↦ σ.perturbedForm (φ k))) := by
      rw [funSMulₗ_cast, funSMulₗ_wedge_left]
    rw [hsmul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonneg.mp ((isArchimedeanVerticallySemipositive_def σ hn C).mp hC
        (Nat.succ_le_succ (Nat.zero_le m)) v φ hφ))

/-- **Unconditional vertical semipositivity in complex dimension `n ≤ 1`**: when `n ≤ 1`, all of
`C^∞(M, ℝ)` is vertically semipositive relative to any `σ`. -/
theorem isArchimedeanVerticallySemipositive_of_le_one [CompactSpace M] [T2Space M]
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ} (hn : Module.finrank ℂ E = n) (hle : n ≤ 1)
    (C : Set C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.IsArchimedeanVerticallySemipositive hn C := by
  rw [isArchimedeanVerticallySemipositive_def]
  intro hn1 v φ _
  have hn_eq : n = 1 := le_antisymm hle hn1; subst hn_eq
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  let W₁ : SmoothForm 𝓘(ℝ, E) M ℝ 2 :=
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E v)
  let W₂ : SmoothForm 𝓘(ℝ, E) M ℝ 2 := SmoothForm.funSMulₗ v (realIDelDelBar E v)
  have hex : W₁ + W₂ ∈ exactForms 𝓘(ℝ, E) M 2 := by
    rw [← funSMul_realHalfDC_mextDeriv v v, exactForms_succ, LinearMap.mem_range]; exact ⟨_, rfl⟩
  have hint_ex : integralTopForm o (W₁ + W₂).1 = 0 :=
    integralTopForm_eq_zero_of_mem_exactForms (by omega) o hex
  have hcast_eq : (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 2 + 2 * (1 - 1) = 2 * 1)
      (SmoothForm.wedge W₂ (wedgeProd fun i : Fin 0 ↦ σ.perturbedForm (φ i)))).1 = W₂.1 := by
    ext x u; rw [SmoothForm.cast_apply, SmoothForm.coe_wedge]
    have h0 : (wedgeProd fun i : Fin 0 ↦ σ.perturbedForm (φ i)).1 =
        RoughForm.ofFunction 𝓘(ℝ, E) fun _ ↦ (1 : ℝ) := by funext y; ext w; simp
    rw [h0, RoughForm.wedge_apply_zero_right, RoughForm.ofFunction_apply, mul_one]
    exact congrArg (W₂.1 x) (funext fun _ ↦ rfl)
  rw [hcast_eq]
  have hsum_int : integralTopForm o W₁.1 + integralTopForm o W₂.1 = 0 := by
    rw [← integralTopForm_add_of_compactSpace o (W₁.isSmoothForm.of_le bot_le)
      (W₂.isSmoothForm.of_le bot_le), ← Submodule.coe_add, hint_ex]
  rw [show -integralTopForm o W₂.1 = integralTopForm o W₁.1 by linarith]
  have : NeZero (2 * 1) := ⟨by omega⟩
  refine integralTopForm_nonneg o fun x b hb ↦ ?_
  let c : Module.Basis (Fin 1) ℂ E := Module.finBasisOfFinrankEq ℂ E hn
  let b₀ : Module.Basis (Fin (2 * 1)) ℝ E := c.complexToReal.reindex (complexRealIndexEquiv 1)
  have hb₀_orient : b₀.orientation = o.orientationAt x := by
    change (c.complexToReal.reindex (complexRealIndexEquiv 1)).orientation = _
    rw [Manifold.Orientation.orientationAt_reindex,
      orientationAt_complexManifoldOrientation_eq_complexOrientation,
      Module.Basis.orientation_reindex]
    exact c.complexOrientation_eq_reindex hn.symm
  have hdet_pos : 0 < b₀.det b :=
    (b₀.orientation_eq_iff_det_pos b).mp (hb₀_orient.trans hb.symm)
  have hb_eval : W₁.1 x b = b₀.det b * W₁.1 x b₀ := by
    have heq := (W₁.1 x).toAlternatingMap.eq_smul_basis_det b₀
    have hval := congrArg (fun A : E [⋀^Fin (2 * 1)]→ₗ[ℝ] ℝ ↦ A b) heq
    change W₁.1 x b = W₁.1 x b₀ * b₀.det b at hval
    linarith
  have hb₀_eval : 0 ≤ W₁.1 x b₀ := by
    have hb00 : b₀ 0 = c 0 := by
      have hsymm0 : (complexRealIndexEquiv 1).symm 0 = (0, 0) :=
        (complexRealIndexEquiv 1).injective <| by
          rw [Equiv.apply_symm_apply]; exact Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl)
      change (c.complexToReal.reindex (complexRealIndexEquiv 1)) 0 = c 0
      rw [Module.Basis.reindex_apply, hsymm0]; simp
    have hb01 : b₀ 1 = Complex.I • c 0 := by
      have hsymm1 : (complexRealIndexEquiv 1).symm 1 = (0, 1) :=
        (complexRealIndexEquiv 1).injective <| by
          rw [Equiv.apply_symm_apply]; exact Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl)
      change (c.complexToReal.reindex (complexRealIndexEquiv 1)) 1 = Complex.I • c 0
      rw [Module.Basis.reindex_apply, hsymm1]; simp
    let v0 : TangentSpace 𝓘(ℝ, E) x := c 0
    let v1 : TangentSpace 𝓘(ℝ, E) x := Complex.I • c 0
    have heta : (b₀ : Fin 2 → TangentSpace 𝓘(ℝ, E) x) = ![v0, v1] := by
      funext i; fin_cases i
      · exact hb00
      · exact hb01
    have hJ0 : ofComplexManifold E M x v0 = v1 := ofComplexManifold_apply x (c 0)
    have hJ1 : ofComplexManifold E M x v1 = -v0 := by
      change ofComplexManifold E M x (Complex.I • c 0) = -(c 0)
      rw [ofComplexManifold_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hw_eq : W₁.1 x (b₀ : Fin 2 → TangentSpace 𝓘(ℝ, E) x) =
        W₁.1 x ![v0, v1] := congrArg (W₁.1 x) heta
    rw [show W₁.1 x b₀ = W₁.1 x ![v0, v1] from hw_eq]
    dsimp only [W₁]
    rw [SmoothForm.wedge_apply_one_one, mextDerivₗ_apply,
      SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      realHalfDC_apply, realHalfDC_apply, hJ0, hJ1, map_neg]
    simp only [Matrix.cons_val_zero]
    have hsq : mvfderiv 𝓘(ℝ, E) v x v0 * (-(2⁻¹ : ℝ) * -mvfderiv 𝓘(ℝ, E) v x v0) -
        mvfderiv 𝓘(ℝ, E) v x v1 * (-(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) v x v1) =
        (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, E) v x v0 ^ 2 + mvfderiv 𝓘(ℝ, E) v x v1 ^ 2) := by ring
    rw [hsq]; positivity
  rw [hb_eval]; exact mul_nonneg hdet_pos.le hb₀_eval

/-- **Nonnegativity of $I_\sigma$** on a vertically semipositive subset `C`. -/
theorem archimedeanAubinI_nonneg [CompactSpace M] [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ_closed : σ.IsClosed) (hσ_inv : σ.Invariant (ofComplexManifold E M)) {n : ℕ}
    (hn : Module.finrank ℂ E = n) {C : Set C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hC : σ.IsArchimedeanVerticallySemipositive hn C) {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ C) (hψ : ψ ∈ C) : 0 ≤ σ.archimedeanAubinI hn φ ψ := by
  rw [archimedeanAubinI_eq_deligne]
  exact AlgebraicGeometry.aubinMabuchiI_nonneg
    (isVerticallySemipositive_deligne_of_archimedean hσ_closed hσ_inv hn ⟨φ, hφ⟩ hC) hφ hψ

/-- **Sharp lower Aubin inequality**: `(1 / (n + 1)) * I_σ(φ, ψ) ≤ J_σ(φ, ψ)` on `C`. -/
theorem one_div_succ_mul_archimedeanAubinI_le_archimedeanAubinJ [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ_closed : σ.IsClosed)
    (hσ_inv : σ.Invariant (ofComplexManifold E M)) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {C : Set C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hC : σ.IsArchimedeanVerticallySemipositive hn C)
    {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ C) (hψ : ψ ∈ C) :
    (1 / ((n : ℝ) + 1)) * σ.archimedeanAubinI hn φ ψ ≤ σ.archimedeanAubinJ hn φ ψ := by
  rw [archimedeanAubinI_eq_deligne, archimedeanAubinJ_eq_deligne]
  exact AlgebraicGeometry.one_div_succ_mul_aubinMabuchiI_le_aubinMabuchiJ
    (isSymmetric_archimedeanDelignePairing hσ_closed hσ_inv hn)
    (isVerticallySemipositive_deligne_of_archimedean hσ_closed hσ_inv hn ⟨φ, hφ⟩ hC) hφ hψ

/-- **Sharp upper Aubin inequality**: `J_σ(φ, ψ) ≤ (n / (n + 1)) * I_σ(φ, ψ)` on `C`. -/
theorem archimedeanAubinJ_le_div_succ_mul_archimedeanAubinI [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ_closed : σ.IsClosed)
    (hσ_inv : σ.Invariant (ofComplexManifold E M)) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {C : Set C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hC : σ.IsArchimedeanVerticallySemipositive hn C)
    {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ C) (hψ : ψ ∈ C) :
    σ.archimedeanAubinJ hn φ ψ ≤ ((n : ℝ) / ((n : ℝ) + 1)) * σ.archimedeanAubinI hn φ ψ := by
  rw [archimedeanAubinI_eq_deligne, archimedeanAubinJ_eq_deligne]
  exact AlgebraicGeometry.aubinMabuchiJ_le_div_succ_mul_aubinMabuchiI
    (isSymmetric_archimedeanDelignePairing hσ_closed hσ_inv hn)
    (isVerticallySemipositive_deligne_of_archimedean hσ_closed hσ_inv hn ⟨φ, hφ⟩ hC) hφ hψ

/-- **Concavity of archimedean Monge–Ampère energy** on any convex vertically semipositive subset
`C ⊆ C^∞(M, ℝ)`. -/
theorem concaveOn_archimedeanMongeAmpereEnergy [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ_closed : σ.IsClosed)
    (hσ_inv : σ.Invariant (ofComplexManifold E M)) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {C : Set C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hconv : Convex ℝ C)
    (hC : σ.IsArchimedeanVerticallySemipositive hn C) :
    ConcaveOn ℝ C (σ.archimedeanMongeAmpereEnergy hn) := by
  by_cases hC_ne : C.Nonempty
  · have hfun : σ.archimedeanMongeAmpereEnergy hn =
        AlgebraicGeometry.mongeAmpereEnergy (σ.archimedeanDelignePairing hn) deligneInr
          deligneBase := funext (σ.archimedeanMongeAmpereEnergy_eq_deligne hn)
    rw [hfun]
    exact AlgebraicGeometry.concaveOn_mongeAmpereEnergy
      (isSymmetric_archimedeanDelignePairing hσ_closed hσ_inv hn) hconv
      (isVerticallySemipositive_deligne_of_archimedean hσ_closed hσ_inv hn hC_ne hC)
  · rw [Set.not_nonempty_iff_eq_empty.mp hC_ne]
    exact ⟨convex_empty, fun _ hx ↦ False.elim hx⟩

end ArchimedeanEnergy
end SmoothTwoForm
end TauCeti

section OnePointWitnesses

open TauCeti

/-- **Compact Kähler witness on the Riemann sphere `OnePoint ℂ`**: the Fubini–Study form is
Kähler. -/
theorem OnePoint.isKahler_fubiniStudyForm : OnePoint.fubiniStudyForm.IsKahlerForm ℂ :=
  SmoothTwoForm.isKahlerForm_iff.mpr
    ⟨OnePoint.isSymplectic_fubiniStudyForm.isClosed, OnePoint.compatible_fubiniStudyForm⟩

/-- **Negative Kähler witness on `OnePoint ℂ`**: `-fubiniStudyForm` is closed and `J`-invariant
yet fails tameness and is not Kähler. -/
theorem OnePoint.not_isKahler_neg_fubiniStudyForm :
    (-OnePoint.fubiniStudyForm).IsClosed ∧
      (-OnePoint.fubiniStudyForm).Invariant
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) ∧
      ¬ (-OnePoint.fubiniStudyForm).IsKahlerForm ℂ := by
  refine ⟨OnePoint.isKahler_fubiniStudyForm.isClosed.neg,
    OnePoint.isKahler_fubiniStudyForm.invariant.neg, fun h ↦ ?_⟩
  let v : TangentSpace 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ) :=
    show TangentSpace 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ) from (1 : ℂ)
  have hv : v ≠ 0 := show (1 : ℂ) ≠ 0 from one_ne_zero
  have htame := SmoothTwoForm.tames_iff.mp h.tames (OnePoint.infty : OnePoint ℂ) v hv
  rw [SmoothBundleForm.eval₂_neg] at htame
  have heval : OnePoint.fubiniStudyForm.eval₂ (OnePoint.infty : OnePoint ℂ) v
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)
        (OnePoint.infty : OnePoint ℂ) v) = Real.pi⁻¹ := by
    change OnePoint.fubiniStudyForm.eval₂ (OnePoint.infty : OnePoint ℂ) (1 : ℂ)
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)
        (OnePoint.infty : OnePoint ℂ) (1 : ℂ)) = Real.pi⁻¹
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply, smul_eq_mul, mul_one,
      OnePoint.eval₂_fubiniStudyForm_infty]
    simp
  rw [heval] at htame
  have hpi : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos; linarith

/-- On `OnePoint ℂ`, `fubiniStudyForm` has strictly positive Monge–Ampère total volume and
globally concave Monge–Ampère energy on `C^∞(OnePoint ℂ, ℝ)`. -/
theorem OnePoint.mongeAmpereTotalVolume_fubiniStudyForm_pos :
    0 < OnePoint.fubiniStudyForm.mongeAmpereTotalVolume (Module.finrank_self ℂ) ∧
      ConcaveOn ℝ Set.univ
        (OnePoint.fubiniStudyForm.archimedeanMongeAmpereEnergy (Module.finrank_self ℂ)) := by
  refine ⟨?_, OnePoint.fubiniStudyForm.concaveOn_archimedeanMongeAmpereEnergy
    OnePoint.isKahler_fubiniStudyForm.isClosed OnePoint.isKahler_fubiniStudyForm.invariant
    (Module.finrank_self ℂ) convex_univ
    (OnePoint.fubiniStudyForm.isArchimedeanVerticallySemipositive_of_le_one
      (Module.finrank_self ℂ) le_rfl Set.univ)⟩
  rw [SmoothTwoForm.mongeAmpereTotalVolume_def, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  exact OnePoint.isKahler_fubiniStudyForm.mongeAmpereVolume_pos (Module.finrank_self ℂ) le_rfl

end OnePointWitnesses

end
