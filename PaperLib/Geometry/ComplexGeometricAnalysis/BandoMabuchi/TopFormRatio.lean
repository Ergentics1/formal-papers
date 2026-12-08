/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.FlowPotential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm

/-!
# Top-Form Ratios and Riemannian Pointwise Form Bounds

This module defines the pointwise scalar ratio `topFormRatio` of a smooth top form relative to a
Kähler volume form, proves its smoothness and Riemannian norm bounds for wedge products, and
establishes uniform pointwise Riemannian norm bounds for smooth 2-forms on compact Kähler
manifolds.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti
namespace BandoMabuchi


section TopFormRatio

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Pointwise scalar ratio `η.1 x / (σ.volumeForm n).1 x` of a smooth top form `η` relative to
the volume form of a Kähler form `σ`. -/
def topFormRatio {σ : SmoothTwoForm 𝓘(ℝ, E) M} (_hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M) : ℝ :=
  let b : Module.Basis (Fin (2 * n)) ℝ E :=
    unitaryRealBasis (E := E) (Module.finBasisOfFinrankEq ℂ E hn)
  η.1 x b / (σ.volumeForm n).1 x b

/-- Definitional formula for `topFormRatio`. -/
theorem topFormRatio_def {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M) :
    topFormRatio hσ hn η x =
      η.1 x (unitaryRealBasis (E := E) (Module.finBasisOfFinrankEq ℂ E hn)) /
        (σ.volumeForm n).1 x (unitaryRealBasis (E := E) (Module.finBasisOfFinrankEq ℂ E hn)) := rfl

/-- Pointwise proportionality `η.1 x = topFormRatio hσ hn η x • (σ.volumeForm n).1 x`. -/
theorem topFormRatio_smul_volumeForm {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M) :
    η.1 x = topFormRatio hσ hn η x • (σ.volumeForm n).1 x := by
  let b : Module.Basis (Fin (2 * n)) ℝ E :=
    unitaryRealBasis (E := E) (Module.finBasisOfFinrankEq ℂ E hn)
  have hne : (σ.volumeForm n).1 x b ≠ 0 := by
    intro h0
    have hdet := ((σ.volumeForm n).1 x).toAlternatingMap.eq_smul_basis_det b
    have hall : (σ.volumeForm n).1 x = 0 := by
      ext u
      have hu := congrArg (fun A : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A u) hdet
      change (σ.volumeForm n).1 x u = (σ.volumeForm n).1 x b * b.det u at hu
      rw [hu, h0, zero_mul]; rfl
    exact hσ.isNondegenerate.volumeForm_apply_ne_zero
      ((_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)) x hall
  ext u
  have h1 := (η.1 x).toAlternatingMap.eq_smul_basis_det b
  have h2 := ((σ.volumeForm n).1 x).toAlternatingMap.eq_smul_basis_det b
  have hu1 := congrArg (fun A : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A u) h1
  have hu2 := congrArg (fun A : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A u) h2
  change η.1 x u = η.1 x b * b.det u at hu1
  change (σ.volumeForm n).1 x u = (σ.volumeForm n).1 x b * b.det u at hu2
  change η.1 x u = (η.1 x b / (σ.volumeForm n).1 x b) * (σ.volumeForm n).1 x u
  rw [hu1, hu2]
  field_simp [hne]

/-- Relating `topFormRatio` of a wedge power `τ^n` to `volumeRatioFun σ τ`. -/
@[simp]
theorem topFormRatio_wedgePow {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    topFormRatio hσ hn (τ.wedgePow n) x = (n.factorial : ℝ) * volumeRatioFun σ τ hn x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have h1 := topFormRatio_smul_volumeForm hσ hn (τ.wedgePow n) x
  have h2 : (τ.wedgePow n).1 x = ((n.factorial : ℝ) * volumeRatioFun σ τ hn x) •
      (σ.volumeForm n).1 x := by
    have hv := volumeForm_eq_volumeRatioFun_smul hσ hn (τ := τ) x
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hτ : (τ.wedgePow n).1 x = (n.factorial : ℝ) • (τ.volumeForm n).1 x := by
      ext u
      rw [SmoothForm.wedgePow_apply, SmoothTwoForm.volumeForm_apply]
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      field_simp [hfac]
    rw [hτ, hv, smul_smul]
  have hdiff : (topFormRatio hσ hn (τ.wedgePow n) x -
      (n.factorial : ℝ) * volumeRatioFun σ τ hn x) • (σ.volumeForm n).1 x = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  have hne : (σ.volumeForm n).1 x ≠ 0 := hσ.isNondegenerate.volumeForm_apply_ne_zero
    ((_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)) x
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne)

/-- The scalar ratio `topFormRatio hσ hn η` of any smooth top form `η` is smooth on `M`. -/
theorem contMDiff_topFormRatio {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (topFormRatio hσ hn η) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  intro x
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have hx_mem : x ∈ tr.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  let b : Module.Basis (Fin (2 * n)) ℝ E :=
    unitaryRealBasis (E := E) (Module.finBasisOfFinrankEq ℂ E hn)
  have hη_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ η.1 y (tr.symmL ℝ y ∘ b)) x :=
    (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp η.isSmoothForm) x b
  have hσ_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun y ↦ (σ.volumeForm n).1 y (tr.symmL ℝ y ∘ b)) x :=
    (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
      (σ.volumeForm n).isSmoothForm) x b
  have hne : (σ.volumeForm n).1 x (tr.symmL ℝ x ∘ b) ≠ 0 := by
    intro h0
    let eL : E ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x := (tr.linearEquivAt ℝ x hx_mem).symm
    let b' : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) := b.map eL
    have hb'_eq : (b' : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) = tr.symmL ℝ x ∘ b := by
      funext i
      change tr.symm x (b i) = tr.symmL ℝ x (b i)
      exact (tr.symmL_apply hx_mem (b i)).symm
    have hdet := ((σ.volumeForm n).1 x).toAlternatingMap.eq_smul_basis_det b'
    have hall : (σ.volumeForm n).1 x = 0 := by
      ext u
      have hu := congrArg (fun A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A u) hdet
      change (σ.volumeForm n).1 x u = (σ.volumeForm n).1 x b' * b'.det u at hu
      rw [hb'_eq, h0, zero_mul] at hu
      exact hu
    exact hσ.isNondegenerate.volumeForm_apply_ne_zero
      ((_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)) x hall
  refine (hη_at.div₀ hσ_at hne).congr_of_eventuallyEq ?_
  filter_upwards [hσ_at.continuousAt.eventually_ne hne] with y hy
  have hsmul := congrArg (fun A : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦
      A (tr.symmL ℝ y ∘ b)) (topFormRatio_smul_volumeForm hσ hn η y)
  change η.1 y (tr.symmL ℝ y ∘ b) =
    topFormRatio hσ hn η y * (σ.volumeForm n).1 y (tr.symmL ℝ y ∘ b) at hsmul
  change topFormRatio hσ hn η y =
    η.1 y (tr.symmL ℝ y ∘ b) / (σ.volumeForm n).1 y (tr.symmL ℝ y ∘ b)
  rw [hsmul, mul_div_cancel_right₀ _ hy]

/-- Continuity of `topFormRatio hσ hn η`. -/
theorem continuous_topFormRatio {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
    Continuous (topFormRatio hσ hn η) :=
  (contMDiff_topFormRatio hσ hn η).continuous

/-- Smoothness of `volumeRatioFun σ τ hn` for any smooth 2-form `τ` (without requiring `τ` to be
Kähler). -/
theorem contMDiff_volumeRatioFun_of_smooth {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (volumeRatioFun σ τ hn) := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have heq : volumeRatioFun σ τ hn =
      fun x ↦ (n.factorial : ℝ)⁻¹ * topFormRatio hσ hn (τ.wedgePow n) x := by
    funext x
    rw [topFormRatio_wedgePow hσ hn, inv_mul_cancel_left₀ hfac]
  rw [heq]
  exact contMDiff_const.mul (contMDiff_topFormRatio hσ hn (τ.wedgePow n))

/-! ### Riemannian-Metric Pointwise Bounds for Wedge Products -/

private theorem abs_wedge_le_of_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p q : ℕ} (α : V [⋀^Fin p]→L[ℝ] ℝ) (β : V [⋀^Fin q]→L[ℝ] ℝ)
    {nV : V → ℝ} (hnV : ∀ v, 0 ≤ nV v) {Cα Cβ : ℝ} (hCα : 0 ≤ Cα) (_hCβ : 0 ≤ Cβ)
    (hα : ∀ v : Fin p → V, |α v| ≤ Cα * ∏ i, nV (v i))
    (hβ : ∀ w : Fin q → V, |β w| ≤ Cβ * ∏ j, nV (w j))
    (u : Fin (p + q) → V) :
    |ContinuousAlternatingMap.wedge α β u| ≤
      ((p + q).choose q : ℝ) * Cα * Cβ * ∏ i, nV (u i) := by
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply,
    smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  have hsum : |∑ s : Equiv.Perm (Fin (p + q)),
      Equiv.Perm.sign s •
        (ContinuousLinearMap.mul ℝ ℝ) (α (fun i ↦ u (s (Fin.castAdd q i))))
          (β (fun j ↦ u (s (Fin.natAdd p j))))| ≤
      ∑ _s : Equiv.Perm (Fin (p + q)), (Cα * Cβ * ∏ i : Fin (p + q), nV (u i)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [ContinuousLinearMap.mul_apply', Units.smul_def, zsmul_eq_mul, abs_mul, abs_mul]
    have hsign : |((Equiv.Perm.sign s : ℤ) : ℝ)| = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign s) with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hsign, one_mul]
    have h1 := hα (fun i ↦ u (s (Fin.castAdd q i)))
    have h2 := hβ (fun j ↦ u (s (Fin.natAdd p j)))
    have hprod : (∏ i : Fin p, nV (u (s (Fin.castAdd q i)))) *
        (∏ j : Fin q, nV (u (s (Fin.natAdd p j)))) = ∏ i : Fin (p + q), nV (u i) := by
      rw [← Fin.prod_univ_add (fun i : Fin (p + q) ↦ nV (u (s i))),
        Fintype.prod_equiv s _ (fun i ↦ nV (u i)) (fun _ ↦ rfl)]
    have hp1 : 0 ≤ ∏ i : Fin p, nV (u (s (Fin.castAdd q i))) :=
      Finset.prod_nonneg fun i _ ↦ hnV _
    calc |α (fun i ↦ u (s (Fin.castAdd q i)))| * |β (fun j ↦ u (s (Fin.natAdd p j)))|
        ≤ (Cα * ∏ i : Fin p, nV (u (s (Fin.castAdd q i)))) *
          (Cβ * ∏ j : Fin q, nV (u (s (Fin.natAdd p j)))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hCα hp1)
      _ = Cα * Cβ * ∏ i : Fin (p + q), nV (u i) := by rw [← hprod]; ring
  calc (((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹) *
        |∑ s : Equiv.Perm (Fin (p + q)),
          Equiv.Perm.sign s •
            (ContinuousLinearMap.mul ℝ ℝ) (α (fun i ↦ u (s (Fin.castAdd q i))))
              (β (fun j ↦ u (s (Fin.natAdd p j))))|
      ≤ (((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹) *
          ∑ _s : Equiv.Perm (Fin (p + q)), (Cα * Cβ * ∏ i : Fin (p + q), nV (u i)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((p + q).choose q : ℝ) * Cα * Cβ * ∏ i, nV (u i) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        have hfac : ((p.factorial : ℝ) * (q.factorial : ℝ)) ≠ 0 := by positivity
        field_simp [hfac]
        have hchoose : ((p + q).choose q : ℝ) * q.factorial * p.factorial = (p + q).factorial := by
          have h := Nat.add_choose_mul_factorial_mul_factorial p q
          norm_cast
          simpa [Nat.add_comm, mul_comm, mul_left_comm, mul_assoc] using h
        rw [← hchoose]
        ring

private theorem choose_two_mul_factorial_le (k : ℕ) :
    ((2 * k + 2).choose 2 : ℝ) * ((2 * k).factorial : ℝ) ≤ ((2 * (k + 1)).factorial : ℝ) := by
  have hnat : (2 * k + 2).choose 2 * (2 * k).factorial ≤ (2 * (k + 1)).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ 2 * k + 2 by omega)
    have hsub : 2 * k + 2 - 2 = 2 * k := by omega
    rw [hsub] at hc
    have h2f : 1 ≤ Nat.factorial 2 := by decide
    calc (2 * k + 2).choose 2 * (2 * k).factorial
        ≤ (2 * k + 2).choose 2 * Nat.factorial 2 * (2 * k).factorial := by nlinarith
      _ = (2 * (k + 1)).factorial := by simpa [Nat.mul_add] using hc
  exact_mod_cast hnat

private theorem abs_altWedgeProd_le_of_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {nV : V → ℝ} (hnV : ∀ v, 0 ≤ nV v) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (k : ℕ) (f : Fin k → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hf : ∀ (i : Fin k) (u w : V), |f i ![u, w]| ≤ M₁ * nV u * nV w)
    (v : Fin (2 * k) → V) :
    |altWedgeProd (E := V) f v| ≤ ((2 * k).factorial : ℝ) * M₁ ^ k * ∏ i, nV (v i) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one,
      Finset.univ_eq_empty, Finset.prod_empty]
    rw [altWedgeProd_zero]; simp
  | succ k ih =>
    rw [altWedgeProd_succ]
    have hlast : ∀ w : Fin 2 → V, |f (Fin.last k) w| ≤ M₁ * ∏ j : Fin 2, nV (w j) := fun w ↦ by
      have hw : w = ![w 0, w 1] := (FinVec.etaExpand_eq w).symm
      rw [hw, Fin.prod_univ_two]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc]
        using hf (Fin.last k) (w 0) (w 1)
    have hstep : |ContinuousAlternatingMap.wedge (altWedgeProd (E := V) (Fin.init f))
        (f (Fin.last k)) v| ≤
        ((2 * k + 2).choose 2 : ℝ) * (((2 * k).factorial : ℝ) * M₁ ^ k) * M₁ *
          ∏ i : Fin (2 * (k + 1)), nV (v i) :=
      abs_wedge_le_of_bound (altWedgeProd (E := V) (Fin.init f)) (f (Fin.last k))
        hnV (by positivity) hM₁ (ih (Fin.init f) (fun i ↦ hf i.castSucc)) hlast v
    have hp : 0 ≤ ∏ i : Fin (2 * (k + 1)), nV (v i) := Finset.prod_nonneg fun i _ ↦ hnV _
    calc |ContinuousAlternatingMap.wedge (altWedgeProd (E := V) (Fin.init f)) (f (Fin.last k)) v|
        ≤ ((2 * k + 2).choose 2 : ℝ) * (((2 * k).factorial : ℝ) * M₁ ^ k) * M₁ *
            ∏ i : Fin (2 * (k + 1)), nV (v i) := hstep
      _ = (((2 * k + 2).choose 2 : ℝ) * ((2 * k).factorial : ℝ)) * M₁ ^ (k + 1) *
            ∏ i : Fin (2 * (k + 1)), nV (v i) := by rw [pow_succ]; ring
      _ ≤ ((2 * (k + 1)).factorial : ℝ) * M₁ ^ (k + 1) *
            ∏ i : Fin (2 * (k + 1)), nV (v i) := by
          gcongr
          exact choose_two_mul_factorial_le k

private theorem abs_sub_altWedgeProd_le_of_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {nV : V → ℝ} (hnV : ∀ v, 0 ≤ nV v) {M₁ D : ℝ} (hM₁ : 0 ≤ M₁) (hD : 0 ≤ D)
    (k : ℕ) (A B : V [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : ∀ u w : V, |A ![u, w]| ≤ M₁ * nV u * nV w)
    (hB : ∀ u w : V, |B ![u, w]| ≤ M₁ * nV u * nV w)
    (hAB : ∀ u w : V, |(A - B) ![u, w]| ≤ D * nV u * nV w)
    (v : Fin (2 * k) → V) :
    |altWedgeProd (E := V) (fun _ : Fin k ↦ A) v - altWedgeProd (E := V) (fun _ : Fin k ↦ B) v| ≤
      (k : ℝ) * ((2 * k).factorial : ℝ) * M₁ ^ (k - 1) * D * ∏ i, nV (v i) := by
  induction k with
  | zero =>
    rw [altWedgeProd_zero]; simp
  | succ k ih =>
    rw [altWedgeProd_succ, altWedgeProd_succ]
    have hsplit : ContinuousAlternatingMap.wedge (altWedgeProd (E := V) (fun _ : Fin k ↦ A)) A v -
        ContinuousAlternatingMap.wedge (altWedgeProd (E := V) (fun _ : Fin k ↦ B)) B v =
        ContinuousAlternatingMap.wedge
          (altWedgeProd (E := V) (fun _ : Fin k ↦ A) -
            altWedgeProd (E := V) (fun _ : Fin k ↦ B)) A v +
        ContinuousAlternatingMap.wedge
          (altWedgeProd (E := V) (fun _ : Fin k ↦ B)) (A - B) v := by
      set PA := altWedgeProd (E := V) (fun _ : Fin k ↦ A)
      set PB := altWedgeProd (E := V) (fun _ : Fin k ↦ B)
      have h1 : PA.wedge A = (PA - PB).wedge A + PB.wedge A := by
        rw [← ContinuousAlternatingMap.wedge_add_left, sub_add_cancel]
      have h2 : PB.wedge A = PB.wedge (A - B) + PB.wedge B := by
        rw [← ContinuousAlternatingMap.wedge_add_right, sub_add_cancel]
      rw [h1, h2]
      simp only [ContinuousAlternatingMap.add_apply]
      ring
    rw [show (Fin.init (fun _ : Fin (k + 1) ↦ A)) = fun _ : Fin k ↦ A from rfl,
      show (Fin.init (fun _ : Fin (k + 1) ↦ B)) = fun _ : Fin k ↦ B from rfl, hsplit]
    have hA' : ∀ w : Fin 2 → V, |A w| ≤ M₁ * ∏ j : Fin 2, nV (w j) := fun w ↦ by
      have hw : w = ![w 0, w 1] := (FinVec.etaExpand_eq w).symm
      rw [hw, Fin.prod_univ_two]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc]
        using hA (w 0) (w 1)
    have hAB' : ∀ w : Fin 2 → V, |(A - B) w| ≤ D * ∏ j : Fin 2, nV (w j) := fun w ↦ by
      have hw : w = ![w 0, w 1] := (FinVec.etaExpand_eq w).symm
      rw [hw, Fin.prod_univ_two]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc]
        using hAB (w 0) (w 1)
    have h1 : |ContinuousAlternatingMap.wedge
        (altWedgeProd (E := V) (fun _ : Fin k ↦ A) - altWedgeProd (E := V) (fun _ : Fin k ↦ B)) A
          v| ≤
        ((2 * k + 2).choose 2 : ℝ) *
          ((k : ℝ) * ((2 * k).factorial : ℝ) * M₁ ^ (k - 1) * D) * M₁ *
          ∏ i : Fin (2 * (k + 1)), nV (v i) :=
      abs_wedge_le_of_bound
        (altWedgeProd (E := V) (fun _ : Fin k ↦ A) - altWedgeProd (E := V) (fun _ : Fin k ↦ B)) A
        hnV (by positivity) hM₁ ih hA' v
    have h2 : |ContinuousAlternatingMap.wedge
        (altWedgeProd (E := V) (fun _ : Fin k ↦ B)) (A - B) v| ≤
        ((2 * k + 2).choose 2 : ℝ) * (((2 * k).factorial : ℝ) * M₁ ^ k) * D *
          ∏ i : Fin (2 * (k + 1)), nV (v i) :=
      abs_wedge_le_of_bound
        (altWedgeProd (E := V) (fun _ : Fin k ↦ B)) (A - B)
        hnV (by positivity) hD (abs_altWedgeProd_le_of_bound hnV hM₁ k (fun _ ↦ B) (fun _ ↦ hB))
        hAB' v
    have hpow : (k : ℝ) * M₁ ^ (k - 1) * M₁ = (k : ℝ) * M₁ ^ k := by
      cases k with
      | zero => simp
      | succ k' => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    have hp : 0 ≤ ∏ i : Fin (2 * (k + 1)), nV (v i) := Finset.prod_nonneg fun i _ ↦ hnV _
    calc |ContinuousAlternatingMap.wedge _ A v + ContinuousAlternatingMap.wedge _ (A - B) v|
        ≤ |ContinuousAlternatingMap.wedge _ A v| + |ContinuousAlternatingMap.wedge _ (A - B) v| :=
          abs_add_le _ _
      _ ≤ (((2 * k + 2).choose 2 : ℝ) * ((2 * k).factorial : ℝ)) *
            ((k : ℝ) * M₁ ^ (k - 1) * M₁ + M₁ ^ k) * D * ∏ i : Fin (2 * (k + 1)), nV (v i) := by
          linarith
      _ = (((2 * k + 2).choose 2 : ℝ) * ((2 * k).factorial : ℝ)) *
            (((k + 1 : ℕ) : ℝ) * M₁ ^ k) * D * ∏ i : Fin (2 * (k + 1)), nV (v i) := by
          rw [hpow]; push_cast; ring
      _ ≤ ((2 * (k + 1)).factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * M₁ ^ k) * D *
            ∏ i : Fin (2 * (k + 1)), nV (v i) := by
          gcongr
          exact choose_two_mul_factorial_le k
      _ = ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).factorial : ℝ) * M₁ ^ (k + 1 - 1) * D *
            ∏ i : Fin (2 * (k + 1)), nV (v i) := by
          simp only [Nat.add_sub_cancel]; ring

private theorem abs_topFormRatio_eq_abs_eval_unitary {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : KahlerSpace hσ) :
    ∃ ob : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x),
      |topFormRatio hσ hn η x.ofWithMetric| =
        |η.1 x.ofWithMetric
          (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i))| := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let xm : M := x.ofWithMetric
  obtain ⟨c, hc00, hc11, hc01⟩ := exists_unitaryBasis hσ hn xm
  let d : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) := unitaryRealBasis (E := E) c
  have hortho : Orthonormal ℝ d := by
    have hx' : WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric xm = x :=
      WithMetric.toWithMetric_ofWithMetric _ x
    have h0 := unitaryRealBasis_orthonormal_kahlerSpace hσ xm hc00 hc11 hc01
    simpa only [hx'] using h0
  let ob : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) := d.toOrthonormalBasis hortho
  refine ⟨ob, ?_⟩
  have hmf (i : Fin (2 * n)) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i) = unitaryRealBasis (E := E) c i := by
    rw [Module.Basis.coe_toOrthonormalBasis d hortho]
    exact WithMetric.mfderiv_ofWithMetric_apply x (d i)
  have hvol_abs : |(σ.volumeForm n).1 xm
      (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i))| = 1 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    have hvf := volumeForm_eq_riemannianVolumeForm hσ hn xm
    let bM : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) xm) := unitaryRealBasis (E := E) c
    have horthoM : Orthonormal ℝ bM := by
      rw [orthonormal_iff_ite]
      intro i j
      have hij := orthonormal_iff_ite.mp hortho i j
      rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
        WithMetric.mfderiv_ofWithMetric_apply] at hij
      exact hij
    let obM : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) xm) :=
      bM.toOrthonormalBasis horthoM
    have hfun : (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i)) = obM := by
      funext i
      rw [hmf i, Module.Basis.coe_toOrthonormalBasis bM horthoM]
      rfl
    rw [hvf, hfun]
    exact abs_riemannianVolumeForm_apply_orthonormal o xm obM
  have hsmul := congrArg (fun A : TangentSpace 𝓘(ℝ, E) xm [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦
      A (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i)))
    (topFormRatio_smul_volumeForm hσ hn η xm)
  change η.1 xm _ = topFormRatio hσ hn η xm * (σ.volumeForm n).1 xm _ at hsmul
  rw [hsmul, abs_mul, hvol_abs, mul_one]

/-- Pointwise Riemannian norm bound on `topFormRatio` of a wedge product of `n` two-forms. -/
theorem abs_topFormRatio_wedgeProd_le {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    (τ : Fin n → SmoothTwoForm 𝓘(ℝ, E) M) (x : KahlerSpace hσ) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hτ : ∀ (i : Fin n) (u v : TangentSpace 𝓘(ℝ, E) x),
      |(τ i).1 x.ofWithMetric
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤ M₁ * ‖u‖ * ‖v‖) :
    |topFormRatio hσ hn (SmoothTwoForm.wedgeProd τ) x.ofWithMetric| ≤
      ((2 * n).factorial : ℝ) * M₁ ^ n := by
  obtain ⟨ob, hob⟩ := abs_topFormRatio_eq_abs_eval_unitary hσ hn (SmoothTwoForm.wedgeProd τ) x
  rw [hob]
  have hwp : (SmoothTwoForm.wedgeProd τ).1 x.ofWithMetric =
      altWedgeProd (E := E) (fun i ↦ (τ i).1 x.ofWithMetric) := formAt_wedgeProd τ x.ofWithMetric
  have hwp_eval : (SmoothTwoForm.wedgeProd τ).1 x.ofWithMetric
      (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i)) =
      altWedgeProd (E := E) (fun i ↦ (τ i).1 x.ofWithMetric)
        (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i)) := by
    rw [← hwp]; rfl
  rw [hwp_eval]
  let nV : E → ℝ := fun v ↦ @Norm.norm (TangentSpace 𝓘(ℝ, E) x) _ v
  have hbd := abs_altWedgeProd_le_of_bound (V := E) (nV := nV)
    (fun v ↦ @norm_nonneg (TangentSpace 𝓘(ℝ, E) x) _ v) hM₁ n
    (fun i ↦ (τ i).1 x.ofWithMetric) (fun i u w ↦ by
      have h := hτ i u w
      rw [WithMetric.mfderiv_ofWithMetric_apply x u,
        WithMetric.mfderiv_ofWithMetric_apply x w] at h
      exact h)
    (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i))
  have hprod : (∏ i : Fin (2 * n),
      nV (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i))) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      rw [WithMetric.mfderiv_ofWithMetric_apply x (ob i)]
      exact ob.orthonormal.1 i
  simpa only [hprod, mul_one] using hbd

/-- Pointwise Riemannian Lipschitz bound on `volumeRatioFun σ τ₁ - volumeRatioFun σ τ₂`. -/
theorem abs_sub_volumeRatioFun_le_of_kahlerNorm {σ τ₁ τ₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (x : KahlerSpace hσ)
    {M₁ D : ℝ} (hM₁ : 0 ≤ M₁) (hD : 0 ≤ D)
    (h₁ : ∀ u v : TangentSpace 𝓘(ℝ, E) x,
      |τ₁.1 x.ofWithMetric
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤ M₁ * ‖u‖ * ‖v‖)
    (h₂ : ∀ u v : TangentSpace 𝓘(ℝ, E) x,
      |τ₂.1 x.ofWithMetric
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤ M₁ * ‖u‖ * ‖v‖)
    (hdiff : ∀ u v : TangentSpace 𝓘(ℝ, E) x,
      |(τ₁.1 x.ofWithMetric - τ₂.1 x.ofWithMetric)
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤ D * ‖u‖ * ‖v‖) :
    |volumeRatioFun σ τ₁ hn x.ofWithMetric - volumeRatioFun σ τ₂ hn x.ofWithMetric| ≤
      (n.factorial : ℝ)⁻¹ * ((n : ℝ) * ((2 * n).factorial : ℝ) * M₁ ^ (n - 1) * D) := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsub_ratio : volumeRatioFun σ τ₁ hn x.ofWithMetric - volumeRatioFun σ τ₂ hn x.ofWithMetric =
      (n.factorial : ℝ)⁻¹ * topFormRatio hσ hn (τ₁.wedgePow n - τ₂.wedgePow n) x.ofWithMetric := by
    have hsmul1 := topFormRatio_smul_volumeForm hσ hn (τ₁.wedgePow n) x.ofWithMetric
    have hsmul2 := topFormRatio_smul_volumeForm hσ hn (τ₂.wedgePow n) x.ofWithMetric
    have hsmul12 :=
      topFormRatio_smul_volumeForm hσ hn (τ₁.wedgePow n - τ₂.wedgePow n) x.ofWithMetric
    have hlin : topFormRatio hσ hn (τ₁.wedgePow n - τ₂.wedgePow n) x.ofWithMetric =
        topFormRatio hσ hn (τ₁.wedgePow n) x.ofWithMetric -
          topFormRatio hσ hn (τ₂.wedgePow n) x.ofWithMetric := by
      have hne : (σ.volumeForm n).1 x.ofWithMetric ≠ 0 :=
        hσ.isNondegenerate.volumeForm_apply_ne_zero
          ((_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)) x.ofWithMetric
      have hsub : (topFormRatio hσ hn (τ₁.wedgePow n - τ₂.wedgePow n) x.ofWithMetric -
          (topFormRatio hσ hn (τ₁.wedgePow n) x.ofWithMetric -
            topFormRatio hσ hn (τ₂.wedgePow n) x.ofWithMetric)) •
            (σ.volumeForm n).1 x.ofWithMetric = 0 := by
        rw [sub_smul, sub_smul, ← hsmul12, ← hsmul1, ← hsmul2]
        exact sub_self _
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
    rw [hlin, topFormRatio_wedgePow hσ hn, topFormRatio_wedgePow hσ hn, ← mul_sub,
      inv_mul_cancel_left₀ hfac]
  rw [hsub_ratio, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨ob, hob⟩ :=
    abs_topFormRatio_eq_abs_eval_unitary hσ hn (τ₁.wedgePow n - τ₂.wedgePow n) x
  rw [hob]
  have hwp1 : (τ₁.wedgePow n).1 x.ofWithMetric =
      altWedgeProd (E := E) (fun _ : Fin n ↦ τ₁.1 x.ofWithMetric) :=
    formAt_wedgePow τ₁ n x.ofWithMetric
  have hwp2 : (τ₂.wedgePow n).1 x.ofWithMetric =
      altWedgeProd (E := E) (fun _ : Fin n ↦ τ₂.1 x.ofWithMetric) :=
    formAt_wedgePow τ₂ n x.ofWithMetric
  have hsub_eval : (τ₁.wedgePow n - τ₂.wedgePow n).1 x.ofWithMetric
      (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i)) =
      altWedgeProd (E := E) (fun _ : Fin n ↦ τ₁.1 x.ofWithMetric)
        (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i)) -
      altWedgeProd (E := E) (fun _ : Fin n ↦ τ₂.1 x.ofWithMetric)
        (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i)) := by
    rw [← hwp1, ← hwp2]; rfl
  rw [hsub_eval]
  let nV : E → ℝ := fun v ↦ @Norm.norm (TangentSpace 𝓘(ℝ, E) x) _ v
  have hbd := abs_sub_altWedgeProd_le_of_bound (V := E) (nV := nV)
    (fun v ↦ @norm_nonneg (TangentSpace 𝓘(ℝ, E) x) _ v) hM₁ hD n
    (τ₁.1 x.ofWithMetric) (τ₂.1 x.ofWithMetric)
    (fun u w ↦ by
      have h := h₁ u w
      rw [WithMetric.mfderiv_ofWithMetric_apply x u,
        WithMetric.mfderiv_ofWithMetric_apply x w] at h
      exact h)
    (fun u w ↦ by
      have h := h₂ u w
      rw [WithMetric.mfderiv_ofWithMetric_apply x u,
        WithMetric.mfderiv_ofWithMetric_apply x w] at h
      exact h)
    (fun u w ↦ by
      have h := hdiff u w
      rw [WithMetric.mfderiv_ofWithMetric_apply x u,
        WithMetric.mfderiv_ofWithMetric_apply x w] at h
      exact h)
    (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i))
  have hprod : (∏ i : Fin (2 * n),
      nV (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x (ob i))) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      rw [WithMetric.mfderiv_ofWithMetric_apply x (ob i)]
      exact ob.orthonormal.1 i
  simpa only [hprod, mul_one] using hbd

/-- Continuity at a point of a finite sum of real-valued functions. -/
theorem continuousAt_sum_finset {N ι : Type*} [TopologicalSpace N]
    (s : Finset ι) {f : ι → N → ℝ} {p₀ : N}
    (hf : ∀ i ∈ s, ContinuousAt (f i) p₀) :
    ContinuousAt (fun p ↦ ∑ i ∈ s, f i p) p₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousAt_const
  | insert a s ha ih =>
    have heq : (fun p ↦ ∑ i ∈ insert a s, f i p) = fun p ↦ f a p + ∑ i ∈ s, f i p := by
      funext p; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of evaluating a smooth 2-form `α` on two continuous `TangentBundle`-valued maps
covering the same base map `f : N → M`. -/
theorem continuousAt_eval₂_tangentBundle {N : Type*} [TopologicalSpace N]
    (α : SmoothTwoForm 𝓘(ℝ, E) M) {p₀ : N}
    {V W : N → TangentBundle 𝓘(ℝ, E) M} (hV : ContinuousAt V p₀) (hW : ContinuousAt W p₀)
    (hproj : ∀ p, (V p).proj = (W p).proj) :
    ContinuousAt (fun p ↦ α.eval₂ (V p).proj (V p).2 (W p).2) p₀ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let y₀ : M := (V p₀).proj
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀
  let bE : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  have hy₀ : y₀ ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀
  have hproj_cont : ContinuousAt (fun p ↦ (V p).proj) p₀ :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).continuousAt.comp hV
  have hbase_nhds : ∀ᶠ p in 𝓝 p₀, (V p).proj ∈ tr.baseSet :=
    hproj_cont.eventually (tr.open_baseSet.mem_nhds hy₀)
  have hcoord (U : N → TangentBundle 𝓘(ℝ, E) M) (hU : ContinuousAt U p₀)
      (hUproj : (U p₀).proj = y₀) (a : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun p ↦ bE.repr (tr (U p)).2 a) p₀ := by
    have hmem : U p₀ ∈ tr.source := by
      rw [tr.mem_source, hUproj]; exact hy₀
    have htrU : ContinuousAt (fun p ↦ (tr (U p)).2) p₀ :=
      continuous_snd.continuousAt.comp
        ((tr.continuousOn.continuousAt (tr.open_source.mem_nhds hmem)).comp hU)
    exact ((bE.coord a).toContinuousLinearMap.continuous.continuousAt).comp htrU
  have hcomp_cont (a b : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun p ↦ α.1 (V p).proj (tr.symmL ℝ (V p).proj ∘ ![bE a, bE b])) p₀ := by
    have hsm := (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp α.isSmoothForm)
      y₀ ![bE a, bE b]
    exact hsm.continuousAt.comp hproj_cont
  have hsum_cont : ContinuousAt (fun p ↦
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        bE.repr (tr (V p)).2 a * bE.repr (tr (W p)).2 b *
          α.1 (V p).proj (tr.symmL ℝ (V p).proj ∘ ![bE a, bE b])) p₀ :=
    continuousAt_sum_finset Finset.univ fun a _ ↦
      continuousAt_sum_finset Finset.univ fun b _ ↦
        ((hcoord V hV rfl a).mul (hcoord W hW (hproj p₀).symm b)).mul (hcomp_cont a b)
  refine hsum_cont.congr ?_
  filter_upwards [hbase_nhds] with p hp
  have hVp : (V p).2 = ∑ a, bE.repr (tr (V p)).2 a • tr.symmL ℝ (V p).proj (bE a) := by
    have h1 := (bE.sum_repr (tr (V p)).2).symm
    have h2 : tr.symmL ℝ (V p).proj (tr (V p)).2 = (V p).2 := by
      rw [tr.symmL_apply hp]
      exact tr.symm_apply_apply_mk hp (V p).2
    conv_lhs => rw [← h2, h1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
  have hWp : (W p).2 = ∑ b, bE.repr (tr (W p)).2 b • tr.symmL ℝ (V p).proj (bE b) := by
    have hpW : (W p).proj ∈ tr.baseSet := by rw [← hproj p]; exact hp
    have h1 := (bE.sum_repr (tr (W p)).2).symm
    have h2 : tr.symmL ℝ (V p).proj (tr (W p)).2 = (W p).2 := by
      rw [hproj p, tr.symmL_apply hpW]
      exact tr.symm_apply_apply_mk hpW (W p).2
    conv_lhs => rw [← h2, h1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ map_smul _ _ _
  conv_rhs => rw [hVp, hWp]
  have hsum_left : α.eval₂ (V p).proj
      (∑ a, bE.repr (tr (V p)).2 a • tr.symmL ℝ (V p).proj (bE a))
      (∑ b, bE.repr (tr (W p)).2 b • tr.symmL ℝ (V p).proj (bE b)) =
      ∑ a, ∑ b, bE.repr (tr (V p)).2 a * bE.repr (tr (W p)).2 b *
        α.eval₂ (V p).proj (tr.symmL ℝ (V p).proj (bE a)) (tr.symmL ℝ (V p).proj (bE b)) := by
    have haddL : ∀ (s : Finset (Fin (Module.finrank ℝ E))) (f : _ → TangentSpace 𝓘(ℝ, E) (V p).proj)
        (w : TangentSpace 𝓘(ℝ, E) (V p).proj),
        α.eval₂ (V p).proj (∑ a ∈ s, f a) w = ∑ a ∈ s, α.eval₂ (V p).proj (f a) w := by
      intro s f w
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact SmoothBundleForm.eval₂_zero_left α (V p).proj w
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothBundleForm.eval₂_add_left, ih]
    have haddR : ∀ (s : Finset (Fin (Module.finrank ℝ E))) (u : TangentSpace 𝓘(ℝ, E) (V p).proj)
        (g : _ → TangentSpace 𝓘(ℝ, E) (V p).proj),
        α.eval₂ (V p).proj u (∑ b ∈ s, g b) = ∑ b ∈ s, α.eval₂ (V p).proj u (g b) := by
      intro s u g
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact SmoothBundleForm.eval₂_zero_right α (V p).proj u
      | insert b s hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothBundleForm.eval₂_add_right, ih]
    rw [haddL]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [haddR]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [hsum_left]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  rw [SmoothBundleForm.eval₂_apply]
  congr 1
  funext i; fin_cases i <;> rfl

/-- Uniform pointwise Riemannian norm bound for any smooth 2-form `α` on a compact Kähler
manifold `(M, σ)`. -/
theorem exists_kahlerNorm_bound_twoForm [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (α : SmoothTwoForm 𝓘(ℝ, E) M) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (x : KahlerSpace hσ) (u v : TangentSpace 𝓘(ℝ, E) x),
      |α.1 x.ofWithMetric
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤ M₀ * ‖u‖ * ‖v‖ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : T2Space (KahlerSpace hσ) :=
    (WithMetric.homeomorph hσ.toContMDiffRiemannianMetric).isEmbedding.t2Space
  have hloc (x₀ : KahlerSpace hσ) : ∃ U : Set (KahlerSpace hσ), IsOpen U ∧ x₀ ∈ U ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ u v : TangentSpace 𝓘(ℝ, E) x,
        |α.1 x.ofWithMetric
          ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x u,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v]| ≤ C * ‖u‖ * ‖v‖ := by
    obtain ⟨r, hr, hnorm⟩ :=
      TauCeti.Manifold.exists_isNormalDomain_ball (I := 𝓘(ℝ, E)) (M := KahlerSpace hσ) x₀
    let W : Set (KahlerSpace hσ) :=
      TauCeti.Manifold.riemannianExp 𝓘(ℝ, E) (KahlerSpace hσ) x₀ '' Metric.ball 0 r
    let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x₀) :=
      stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x₀)
    let F : Fin (Module.finrank ℝ E) → (q : KahlerSpace hσ) → TangentSpace 𝓘(ℝ, E) q :=
      fun i ↦ TauCeti.Manifold.normalOrthonormalFrame 𝓘(ℝ, E) (KahlerSpace hσ) x₀
        (Metric.ball 0 r) b₀ i
    let V : Fin (Module.finrank ℝ E) → KahlerSpace hσ → TangentBundle 𝓘(ℝ, E) M :=
      fun i q ↦ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric ⟨q, F i q⟩
    have hV_cont (i : Fin (Module.finrank ℝ E)) : ContinuousAt (V i) x₀ := by
      have hFi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (F i)) x₀ :=
        (hnorm.contMDiffOn_normalOrthonormalFrame b₀ i).contMDiffAt
          (hnorm.isOpen_image.mem_nhds hnorm.self_mem_image)
      have htm := (WithMetric.contMDiff_ofWithMetric (g := hσ.toContMDiffRiemannianMetric)
        (k := ∞)).contMDiffAt.contMDiffAt_tangentMap (X := ⟨x₀, F i x₀⟩) (m := ∞) (by simp)
      exact (htm.comp x₀ hFi).continuousAt
    let g : KahlerSpace hσ → ℝ := fun q ↦
      ∑ i, ∑ j, |α.eval₂ (V i q).proj (V i q).2 (V j q).2|
    have hg_cont : ContinuousAt g x₀ :=
      continuousAt_sum_finset Finset.univ fun i _ ↦
        continuousAt_sum_finset Finset.univ fun j _ ↦
          (continuousAt_eval₂_tangentBundle α (hV_cont i) (hV_cont j) (fun _ ↦ rfl)).abs
    have hW_nhds : W ∈ 𝓝 x₀ := hnorm.image_mem_nhds
    have hlt_nhds : {q | g q < g x₀ + 1} ∈ 𝓝 x₀ :=
      hg_cont.eventually (Iio_mem_nhds (lt_add_one (g x₀)))
    obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ := mem_nhds_iff.mp (Filter.inter_mem hW_nhds hlt_nhds)
    refine ⟨U, hU_open, hx₀_U, g x₀ + 1, ?_, fun q hq u v ↦ ?_⟩
    · have h0 : 0 ≤ g x₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    · have hqW : q ∈ W := (hU_sub hq).1
      have hqg : g q < g x₀ + 1 := (hU_sub hq).2
      have hortho : Orthonormal ℝ (fun i ↦ F i q) :=
        hnorm.orthonormal_normalOrthonormalFrame b₀ hqW
      have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
          Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) q) := by
        rw [Fintype.card_fin]
        exact (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) q).symm
      have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (fun i ↦ F i q)) :=
        (Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card hortho.linearIndependent).trans hcard)).ge
      have hortho' : Orthonormal ℝ ⇑(Module.Basis.mk hortho.linearIndependent hspan) := by
        simpa only [Module.Basis.coe_mk] using hortho
      let ob : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) q) :=
        (Module.Basis.mk hortho.linearIndependent hspan).toOrthonormalBasis hortho'
      have hu : u = ∑ i, inner ℝ (F i q) u • F i q := by
        have h := ob.sum_repr' u
        simpa only [ob, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk] using h.symm
      have hv : v = ∑ j, inner ℝ (F j q) v • F j q := by
        have h := ob.sum_repr' v
        simpa only [ob, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk] using h.symm
      set L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric q
      have hLu : L u = ∑ i, inner ℝ (F i q) u • L (F i q) := by
        conv_lhs => rw [hu]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      have hLv : L v = ∑ j, inner ℝ (F j q) v • L (F j q) := by
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
      have hexp : α.1 q.ofWithMetric ![L u, L v] =
          ∑ i, ∑ j, inner ℝ (F i q) u * inner ℝ (F j q) v *
            α.eval₂ (V i q).proj (V i q).2 (V j q).2 := by
        rw [← SmoothBundleForm.eval₂_apply]
        rw [hLu, hLv]
        have haddL : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
            (f : _ → TangentSpace 𝓘(ℝ, E) q.ofWithMetric)
            (w : TangentSpace 𝓘(ℝ, E) q.ofWithMetric),
            α.eval₂ q.ofWithMetric (∑ i ∈ s, f i) w = ∑ i ∈ s, α.eval₂ q.ofWithMetric (f i) w := by
          intro s f w
          classical
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            exact SmoothBundleForm.eval₂_zero_left α q.ofWithMetric w
          | insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, SmoothBundleForm.eval₂_add_left, ih]
        have haddR : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
            (w : TangentSpace 𝓘(ℝ, E) q.ofWithMetric)
            (f : _ → TangentSpace 𝓘(ℝ, E) q.ofWithMetric),
            α.eval₂ q.ofWithMetric w (∑ j ∈ s, f j) = ∑ j ∈ s, α.eval₂ q.ofWithMetric w (f j) := by
          intro s w f
          classical
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            exact SmoothBundleForm.eval₂_zero_right α q.ofWithMetric w
          | insert j s hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj, SmoothBundleForm.eval₂_add_right, ih]
        rw [haddL]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [haddR]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right, smul_eq_mul,
          smul_eq_mul, ← mul_assoc]
        rfl
      rw [hexp]
      calc |∑ i, ∑ j, inner ℝ (F i q) u * inner ℝ (F j q) v *
              α.eval₂ (V i q).proj (V i q).2 (V j q).2|
          ≤ ∑ i, ∑ j, |inner ℝ (F i q) u| * |inner ℝ (F j q) v| *
              |α.eval₂ (V i q).proj (V i q).2 (V j q).2| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, abs_mul]
        _ ≤ ∑ i, ∑ j, ‖u‖ * ‖v‖ * |α.eval₂ (V i q).proj (V i q).2 (V j q).2| := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hiu : |inner ℝ (F i q) u| ≤ ‖u‖ := by
              have h := abs_real_inner_le_norm (F i q) u
              rwa [hortho.1 i, one_mul] at h
            have hjv : |inner ℝ (F j q) v| ≤ ‖v‖ := by
              have h := abs_real_inner_le_norm (F j q) v
              rwa [hortho.1 j, one_mul] at h
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hiu hjv (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
        _ = g q * ‖u‖ * ‖v‖ := by
            dsimp only [g]
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ (g x₀ + 1) * ‖u‖ * ‖v‖ := by
            have hle : g q ≤ g x₀ + 1 := hqg.le
            have huv : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
            nlinarith
  choose U hU_open hU_mem C hC_nn hC_bd using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hU_mem x⟩)
  refine ⟨∑ x ∈ s, C x, Finset.sum_nonneg fun x _ ↦ hC_nn x, fun x u v ↦ ?_⟩
  have hx : x ∈ ⋃ y ∈ s, U y := hs (Set.mem_univ x)
  obtain ⟨y, hy_s, hx_Uy⟩ := Set.mem_iUnion₂.mp hx
  have hCy : C y ≤ ∑ z ∈ s, C z :=
    Finset.single_le_sum (fun z _ ↦ hC_nn z) hy_s
  have huv : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (hC_bd y x hx_Uy u v).trans (by nlinarith)

end TopFormRatio

end BandoMabuchi
end TauCeti

end
