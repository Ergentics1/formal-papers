/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejComparison
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure

import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejBridge
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejClosed
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejInvert
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejOpen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Yau's Smooth Existence Theorem for the Complex Monge–Ampère Equation

Pure-proof under standard Lean axioms of Yau's smooth Calabi–Yau existence theorem
(`SmoothYauHyp`) on compact connected
Hausdorff Kähler manifolds of positive complex dimension, assembling:

* **Base point `t = 0`**: the trivial potential `φ = 0, c = 0` (`maRatio σ = 1`).
* **Openness**: `KolodziejOpen.isOpen_continuitySet_of_linear_equiv` combined with the global
  Schauder Banach isomorphism `KolodziejInvert.exists_kahlerLaplacian_add_const_equiv`.
* **Closedness**: `KolodziejClosed.isClosed_continuitySet` (a priori $C^0$, $C^2$, and
  $C^{2,\alpha}$ bounds + Arzelà–Ascoli compactness + higher-order Schauder $C^\infty$ bootstrap).
* **Connectedness of `[0, 1]`**: yields a smooth solution at `t = 1` with `c = 0`, shifted to
  `sSup (Set.range φ) = 0`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothTwoForm.IsKahler

/-- **Yau's Smooth Complex Monge–Ampère Existence Theorem** (S.-T. Yau 1978): on a compact
connected Hausdorff Kähler manifold `(M, σ)` of positive complex dimension `n`, every smooth
strictly positive density `f` with
`∫ x, f x ∂hσ.kahlerVolMeasure = (hσ.kahlerVolMeasure Set.univ).toReal`
admits a smooth Kähler potential `φ ∈ σ.kahlerPotentials` normalized by `sSup (Set.range φ) = 0`
solving `hσ.maRatio (σ.perturbedForm φ) hn = f`. -/
theorem smoothYau_exists
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) :
    hσ.SmoothYauHyp hn := by
  intro f hf_pos hf_int
  let F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ Real.log (f x), fun x ↦
      (Real.contDiffAt_log.mpr (hf_pos x).ne').contMDiffAt.comp x (f.contMDiff x)⟩
  let U : Set ℝ :=
    {t : ℝ | ∃ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ),
      φ ∈ σ.kahlerPotentials ∧
      ∫ x, φ x ∂hσ.kahlerVolMeasure = 0 ∧
      ∀ x, hσ.maRatio (σ.perturbedForm φ) hn x = Real.exp (t * F x + c)}
  have hU_open : IsOpen U :=
    hσ.isOpen_continuitySet_of_linear_equiv hn hn0 F fun A _ hτ _ hα0 hα1 ↦
      exists_kahlerLaplacian_add_const_equiv A hσ hτ hα0 hα1
  have hS_closed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ U) :=
    hσ.isClosed_continuitySet hn hn0 F
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ U := by
    refine ⟨Set.left_mem_Icc.mpr zero_le_one, ContMDiffMap.const 0, 0,
      hσ.const_mem_kahlerPotentials 0, ?_, fun x ↦ ?_⟩
    · simp [ContMDiffMap.const]
    · rw [σ.perturbedForm_const 0, hσ.maRatio_self hn x, zero_mul, zero_add, Real.exp_zero]
  have h1_mem : (1 : ℝ) ∈ U := by
    by_contra h1_not
    have hcov : Set.Icc (0 : ℝ) 1 ⊆ U ∪ (Set.Icc (0 : ℝ) 1 ∩ U)ᶜ := fun t _ ↦ by
      by_cases ht : t ∈ U
      · exact Or.inl ht
      · exact Or.inr fun h ↦ ht h.2
    have hne1 : (Set.Icc (0 : ℝ) 1 ∩ U).Nonempty := ⟨0, h0_mem⟩
    have hne2 : (Set.Icc (0 : ℝ) 1 ∩ (Set.Icc (0 : ℝ) 1 ∩ U)ᶜ).Nonempty :=
      ⟨1, Set.right_mem_Icc.mpr zero_le_one, fun h ↦ h1_not h.2⟩
    obtain ⟨t, ht_icc, ht_u, ht_not⟩ :=
      isPreconnected_Icc U (Set.Icc (0 : ℝ) 1 ∩ U)ᶜ hU_open hS_closed.isOpen_compl hcov hne1 hne2
    exact ht_not ⟨ht_icc, ht_u⟩
  obtain ⟨φ₁, c₁, hφ₁_mem, _, hφ₁_ma⟩ := h1_mem
  have hF_exp : ∀ x, Real.exp (F x) = f x := fun x ↦ Real.exp_log (hf_pos x)
  have hc₁ : c₁ = 0 :=
    hσ.const_eq_zero_of_maRatio_exp_one hn hn0 (F := fun x ↦ F x)
      (by simp_rw [hF_exp]; exact hf_int) hφ₁_mem (fun x ↦ by rw [hφ₁_ma x, one_mul])
  have hφ₁_f : ∀ x, hσ.maRatio (σ.perturbedForm φ₁) hn x = f x := fun x ↦ by
    rw [hφ₁_ma x, one_mul, hc₁, add_zero, hF_exp x]
  set s : ℝ := sSup (Set.range φ₁)
  let φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ₁ + ContMDiffMap.const (-s)
  have hpert : σ.perturbedForm φ = σ.perturbedForm φ₁ := σ.perturbedForm_add_const φ₁ (-s)
  have hφ_mem : φ ∈ σ.kahlerPotentials :=
    (hσ.isKahler_perturbedForm_iff φ).mp (hpert ▸ (hσ.isKahler_perturbedForm_iff φ₁).mpr hφ₁_mem)
  have hbdd₁ : BddAbove (Set.range φ₁) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image φ₁.contMDiff.continuous).bddAbove
  have hφ_sup : sSup (Set.range φ) = 0 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty φ) ?_
      rintro _ ⟨x, rfl⟩
      have hx : φ₁ x ≤ s := le_csSup hbdd₁ ⟨x, rfl⟩
      change φ₁ x + (-s) ≤ 0
      linarith
    · by_contra hlt
      push Not at hlt
      have hbd : ∀ y ∈ Set.range φ₁, y ≤ s + sSup (Set.range φ) := by
        rintro _ ⟨x, rfl⟩
        have hbdd : BddAbove (Set.range φ) := by
          rw [← Set.image_univ]; exact (isCompact_univ.image φ.contMDiff.continuous).bddAbove
        have hx : φ x ≤ sSup (Set.range φ) := le_csSup hbdd ⟨x, rfl⟩
        change φ₁ x + (-s) ≤ sSup (Set.range φ) at hx
        linarith
      have hs_le : s ≤ s + sSup (Set.range φ) := csSup_le (Set.range_nonempty φ₁) hbd
      linarith
  exact ⟨φ, hφ_mem, hφ_sup, fun x ↦ by rw [hpert]; exact hφ₁_f x⟩

end SmoothTwoForm.IsKahler

end TauCeti
end
