/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PotentialTheory.ResistanceForm.UnitIntervalH1
public import PaperLib.Analysis.Variational.VariationalBracketing
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Harmonic Structures, Self-Similar Resistance Forms, and Spectral Exponents

Kigami harmonic structures, self-similar resistance forms on p.c.f. self-similar sets, spectral
exponents, Kigami--Lapidus spectral asymptotics, and an unconditional $O(1)$ renewal theorem for
homogeneous recursive bracketing inequalities.

## Main declarations

* `PaperLib.Analysis.IsDiscreteLaplacian`, `PaperLib.Analysis.levelZeroEnergy`,
  `PaperLib.Analysis.levelZeroEnergy_eq_half_sum_sq`,
  `PaperLib.Analysis.levelZeroEnergy_eq_zero_iff`, `PaperLib.Analysis.levelEnergy`,
  `PaperLib.Analysis.levelEnergy_succ`: discrete Laplacians and level-$n$ energies.
* `PaperLib.Analysis.IsHarmonicStructure`, `PaperLib.Analysis.IsRegularHarmonicStructure`,
  `PaperLib.Analysis.IsHarmonicStructure.monotone_levelEnergy`,
  `PaperLib.Analysis.resistanceEnergy`, `PaperLib.Analysis.resistanceEnergyENNReal`,
  `PaperLib.Analysis.resistanceEnergy_self_similar`, `PaperLib.Analysis.polarizedEnergy`,
  `PaperLib.Analysis.cellEnergy`, `PaperLib.Analysis.dirichletEnergyOne`,
  `PaperLib.Analysis.IsResistanceForm`, `PaperLib.Analysis.IsSelfSimilarResistanceForm`,
  `PaperLib.Analysis.IsSelfSimilarResistanceForm.energy_eq_sum_wordsOfLengthFinset`,
  `PaperLib.Analysis.IsWeakEigenfunction`: harmonic structures and self-similar resistance forms.
* `PaperLib.Analysis.spectralScaleFactor`, `PaperLib.Analysis.spectralPartitionSum`,
  `PaperLib.Analysis.existsUnique_spectralExponent`, `PaperLib.Analysis.spectralExponent`,
  `PaperLib.Analysis.homogeneousSpectralExponent`,
  `PaperLib.Analysis.spectralExponent_eq_homogeneous`,
  `PaperLib.Analysis.kigamiCharacteristicQuotient`,
  `PaperLib.Analysis.kigamiCharacteristicQuotient_homogeneous`,
  `PaperLib.Analysis.IsKigamiLapidusNonLattice`, `PaperLib.Analysis.IsKigamiLapidusLattice`,
  `PaperLib.Analysis.IsKigamiLatticeRemainderBound`,
  `PaperLib.Analysis.exists_periodic_profile_of_homogeneous_bracketing`,
  `PaperLib.Analysis.isKigamiLatticeRemainderBound_one_of_homogeneous_bracketing`: spectral
  exponents and renewal asymptotics.
* `PaperLib.Analysis.twoPointLaplacian`, `PaperLib.Analysis.isDiscreteLaplacian_twoPoint`,
  `PaperLib.Analysis.not_isDiscreteLaplacian_zero`,
  `PaperLib.Analysis.isRegularHarmonicStructure_dyadic`,
  `PaperLib.Analysis.not_isHarmonicStructure_unit_scale`,
  `PaperLib.Analysis.not_isRegularHarmonicStructure_unit_scale`,
  `PaperLib.Analysis.spectralExponent_dyadic_eq_one`,
  `PaperLib.Analysis.isResistanceForm_unitIntervalH1`,
  `PaperLib.Analysis.isSelfSimilarResistanceForm_dyadic_H1`,
  `PaperLib.Analysis.not_isResistanceForm_zero`,
  `PaperLib.Analysis.not_isSelfSimilarResistanceForm_dyadic_affine`,
  `PaperLib.Analysis.not_isSelfSimilarResistanceForm_dyadic_unit`,
  `PaperLib.Analysis.not_isSelfSimilarResistanceForm_dyadic_H1_unit`: concrete `[Nontrivial]`
  dyadic witnesses.
-/

public section

noncomputable section

open Asymptotics Filter Matrix MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib.Analysis

/-! ### Discrete Laplacians and level energies -/

section DiscreteLaplacian

variable {V₀ Sigma X : Type*}

/-- A real symmetric matrix `D` on a finite vertex set `V₀` is a **discrete Laplacian** (in
Kigami's sign convention) if its kernel consists precisely of constant functions and all
off-diagonal entries are nonnegative. -/
def IsDiscreteLaplacian [Fintype V₀] (D : Matrix V₀ V₀ ℝ) : Prop :=
  D.IsSymm ∧
    (∀ u : V₀ → ℝ, D *ᵥ u = 0 ↔ ∃ c : ℝ, u = Function.const V₀ c) ∧
    (∀ p q : V₀, p ≠ q → 0 ≤ D p q)

lemma isDiscreteLaplacian_def [Fintype V₀] (D : Matrix V₀ V₀ ℝ) :
    IsDiscreteLaplacian D = (D.IsSymm ∧
      (∀ u : V₀ → ℝ, D *ᵥ u = 0 ↔ ∃ c : ℝ, u = Function.const V₀ c) ∧
      (∀ p q : V₀, p ≠ q → 0 ≤ D p q)) := by rfl

@[grind =]
lemma isDiscreteLaplacian_iff [Fintype V₀] {D : Matrix V₀ V₀ ℝ} :
    IsDiscreteLaplacian D ↔ D.IsSymm ∧
      (∀ u : V₀ → ℝ, D *ᵥ u = 0 ↔ ∃ c : ℝ, u = Function.const V₀ c) ∧
      (∀ p q : V₀, p ≠ q → 0 ≤ D p q) := Iff.rfl

lemma IsDiscreteLaplacian.isSymm [Fintype V₀] {D : Matrix V₀ V₀ ℝ}
    (hD : IsDiscreteLaplacian D) : D.IsSymm := hD.1

lemma IsDiscreteLaplacian.mulVec_eq_zero_iff [Fintype V₀] {D : Matrix V₀ V₀ ℝ}
    (hD : IsDiscreteLaplacian D) (u : V₀ → ℝ) :
    D *ᵥ u = 0 ↔ ∃ c : ℝ, u = Function.const V₀ c := hD.2.1 u

lemma IsDiscreteLaplacian.offDiag_nonneg [Fintype V₀] {D : Matrix V₀ V₀ ℝ}
    (hD : IsDiscreteLaplacian D) {p q : V₀} (hpq : p ≠ q) : 0 ≤ D p q := hD.2.2 p q hpq

/-- Every row of a discrete Laplacian sums to `0`. -/
theorem IsDiscreteLaplacian.rowSum_eq_zero [Fintype V₀] {D : Matrix V₀ V₀ ℝ}
    (hD : IsDiscreteLaplacian D) (p : V₀) : ∑ q : V₀, D p q = 0 := by
  have h1 : D *ᵥ Function.const V₀ (1 : ℝ) = 0 := (hD.mulVec_eq_zero_iff _).mpr ⟨1, rfl⟩
  simpa [mulVec, dotProduct] using congr_fun h1 p

/-- Every column of a discrete Laplacian sums to `0`. -/
theorem IsDiscreteLaplacian.colSum_eq_zero [Fintype V₀] {D : Matrix V₀ V₀ ℝ}
    (hD : IsDiscreteLaplacian D) (q : V₀) : ∑ p : V₀, D p q = 0 := by
  have hsymm : ∀ p : V₀, D p q = D q p := fun p ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hD.isSymm q) p
  simp_rw [hsymm]
  exact hD.rowSum_eq_zero q

/-- Every diagonal entry of a discrete Laplacian is nonpositive. -/
theorem IsDiscreteLaplacian.diag_nonpos [Fintype V₀] {D : Matrix V₀ V₀ ℝ}
    (hD : IsDiscreteLaplacian D) (p : V₀) : D p p ≤ 0 := by
  classical
  have hrow := hD.rowSum_eq_zero p
  rw [← Finset.add_sum_erase Finset.univ (fun q ↦ D p q) (Finset.mem_univ p)] at hrow
  have hoff : 0 ≤ ∑ q ∈ Finset.univ.erase p, D p q :=
    Finset.sum_nonneg fun q hq ↦ hD.offDiag_nonneg (Finset.ne_of_mem_erase hq).symm
  linarith

/-- The **level-0 discrete energy** `E_0[u] = -∑_{p, q} D_{pq} u(p) u(q)`. -/
def levelZeroEnergy [Fintype V₀] (D : Matrix V₀ V₀ ℝ) (u : V₀ → ℝ) : ℝ :=
  -∑ p : V₀, ∑ q : V₀, D p q * u p * u q

lemma levelZeroEnergy_def [Fintype V₀] (D : Matrix V₀ V₀ ℝ) (u : V₀ → ℝ) :
    levelZeroEnergy D u = -∑ p : V₀, ∑ q : V₀, D p q * u p * u q := by rfl

lemma levelZeroEnergy_smul [Fintype V₀] (D : Matrix V₀ V₀ ℝ) (c : ℝ) (u : V₀ → ℝ) :
    levelZeroEnergy D (c • u) = c ^ 2 * levelZeroEnergy D u := by
  simp only [levelZeroEnergy_def, Pi.smul_apply, smul_eq_mul]
  have hterm (p q : V₀) : D p q * (c * u p) * (c * u q) = c ^ 2 * (D p q * u p * u q) := by ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Quadratic difference representation of `levelZeroEnergy` for a discrete Laplacian:
`E_0[u] = (1/2) ∑_{p, q} D_{pq} (u(p) - u(q))²`. -/
theorem levelZeroEnergy_eq_half_sum_sq [Fintype V₀] {D : Matrix V₀ V₀ ℝ}
    (hD : IsDiscreteLaplacian D) (u : V₀ → ℝ) :
    levelZeroEnergy D u = (1 / 2 : ℝ) * ∑ p : V₀, ∑ q : V₀, D p q * (u p - u q) ^ 2 := by
  have h1 : ∑ p : V₀, ∑ q : V₀, D p q * u p ^ 2 = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [← Finset.sum_mul, hD.rowSum_eq_zero p, zero_mul]
  have h2 : ∑ p : V₀, ∑ q : V₀, D p q * u q ^ 2 = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [← Finset.sum_mul, hD.colSum_eq_zero q, zero_mul]
  have hterm (p q : V₀) : D p q * (u p - u q) ^ 2 =
      D p q * u p ^ 2 - 2 * (D p q * u p * u q) + D p q * u q ^ 2 := by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, levelZeroEnergy_def]; ring

/-- Nonnegativity of `levelZeroEnergy` for a discrete Laplacian. -/
theorem levelZeroEnergy_nonneg [Fintype V₀] {D : Matrix V₀ V₀ ℝ}
    (hD : IsDiscreteLaplacian D) (u : V₀ → ℝ) : 0 ≤ levelZeroEnergy D u := by
  rw [levelZeroEnergy_eq_half_sum_sq hD]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_)
  by_cases hpq : p = q
  · subst hpq; simp
  · exact mul_nonneg (hD.offDiag_nonneg hpq) (sq_nonneg _)

/-- Every constant function has zero level-0 energy. -/
theorem levelZeroEnergy_const [Fintype V₀] {D : Matrix V₀ V₀ ℝ}
    (hD : IsDiscreteLaplacian D) (c : ℝ) : levelZeroEnergy D (Function.const V₀ c) = 0 := by
  rw [levelZeroEnergy_eq_half_sum_sq hD]; simp

/-- A function has zero level-0 energy for a discrete Laplacian if and only if it is constant. -/
theorem levelZeroEnergy_eq_zero_iff [Fintype V₀] {D : Matrix V₀ V₀ ℝ}
    (hD : IsDiscreteLaplacian D) (u : V₀ → ℝ) :
    levelZeroEnergy D u = 0 ↔ ∃ c : ℝ, u = Function.const V₀ c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ levelZeroEnergy_const hD c⟩
  rw [levelZeroEnergy_eq_half_sum_sq hD] at h0
  have hsum : ∑ p : V₀, ∑ q : V₀, D p q * (u p - u q) ^ 2 = 0 := by linarith
  have hnn (p q : V₀) : 0 ≤ D p q * (u p - u q) ^ 2 := by
    by_cases hpq : p = q
    · subst hpq; simp
    · exact mul_nonneg (hD.offDiag_nonneg hpq) (sq_nonneg _)
  have hpair (p q : V₀) : D p q * (u p - u q) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hnn p r).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        Finset.sum_nonneg fun s _ ↦ hnn r s).mp hsum p (Finset.mem_univ p)) q (Finset.mem_univ q)
  refine (hD.mulVec_eq_zero_iff u).mp (funext fun p ↦ ?_)
  simp only [mulVec, dotProduct, Pi.zero_apply]
  have hdiff : ∑ q : V₀, D p q * (u q - u p) = 0 := Finset.sum_eq_zero fun q _ ↦ by
    rcases mul_eq_zero.mp (hpair p q) with hD0 | hsq
    · rw [hD0, zero_mul]
    · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq), sub_self, mul_zero]
  have hsplit : ∑ q : V₀, D p q * (u q - u p) =
      (∑ q : V₀, D p q * u q) - (∑ q : V₀, D p q) * u p := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsplit, hD.rowSum_eq_zero p, zero_mul, sub_zero] at hdiff
  exact hdiff

/-- The **level-$n$ renormalized energy**
`E_n[u] = ∑_{w ∈ Σⁿ} r_w⁻¹ E_0[u ∘ F_w ∘ ι]` for branch maps `F`, boundary embedding `ι : V₀ → X`,
discrete Laplacian `D`, and scaling weights `r`. -/
def levelEnergy [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) (n : ℕ) (u : X → ℝ) : ℝ :=
  ∑ w ∈ Dynamics.wordsOfLengthFinset Sigma n,
    (Dynamics.wordProd r w)⁻¹ * levelZeroEnergy D (fun p : V₀ ↦ u (Dynamics.wordMap F w (ι p)))

lemma levelEnergy_def [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) (n : ℕ) (u : X → ℝ) :
    levelEnergy F ι D r n u =
      ∑ w ∈ Dynamics.wordsOfLengthFinset Sigma n,
        (Dynamics.wordProd r w)⁻¹ *
          levelZeroEnergy D (fun p : V₀ ↦ u (Dynamics.wordMap F w (ι p))) := by rfl

@[simp, grind =]
theorem levelEnergy_zero [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) (u : X → ℝ) :
    levelEnergy F ι D r 0 u = levelZeroEnergy D (u ∘ ι) := by
  simp [levelEnergy, Dynamics.wordsOfLengthFinset_zero, Function.comp_def]

private lemma sum_wordsOfLengthFinset_succ [Fintype Sigma] {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : Dynamics.Word Sigma → M) :
    ∑ w ∈ Dynamics.wordsOfLengthFinset Sigma (n + 1), f w =
      ∑ i : Sigma, ∑ w ∈ Dynamics.wordsOfLengthFinset Sigma n, f (i :: w) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ p.1 :: p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨i, u⟩ hp
    rw [Finset.mem_product] at hp
    rw [Dynamics.mem_wordsOfLengthFinset_iff, List.length_cons,
      Dynamics.mem_wordsOfLengthFinset_iff.mp hp.2]
  · rintro ⟨i₁, u₁⟩ _ ⟨i₂, u₂⟩ _ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
  · intro w hw
    rw [Dynamics.mem_wordsOfLengthFinset_iff] at hw
    cases w with
    | nil => simp at hw
    | cons i u =>
      exact ⟨(i, u), Finset.mem_product.mpr ⟨Finset.mem_univ i,
        Dynamics.mem_wordsOfLengthFinset_iff.mpr (Nat.succ.inj hw)⟩, rfl⟩
  · intro _ _; rfl

/-- Recursive one-step scaling `E_{n+1}[u] = ∑ i, r_i⁻¹ E_n[u ∘ F_i]`. -/
theorem levelEnergy_succ [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) (n : ℕ) (u : X → ℝ) :
    levelEnergy F ι D r (n + 1) u =
      ∑ i : Sigma, (r i)⁻¹ * levelEnergy F ι D r n (u ∘ F i) := by
  rw [levelEnergy_def, sum_wordsOfLengthFinset_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [levelEnergy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Dynamics.wordProd_cons, Dynamics.wordMap_cons, Function.comp_apply, mul_inv]; ring

/-- Explicit level-1 energy formula `E_1[u] = ∑ i, r_i⁻¹ E_0[u ∘ F_i ∘ ι]`. -/
theorem levelEnergy_one [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) (u : X → ℝ) :
    levelEnergy F ι D r 1 u =
      ∑ i : Sigma, (r i)⁻¹ * levelZeroEnergy D (fun p : V₀ ↦ u (F i (ι p))) := by
  rw [levelEnergy_succ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [levelEnergy_zero]; rfl

/-- Nonnegativity of `levelEnergy` for a discrete Laplacian with positive scaling weights. -/
theorem levelEnergy_nonneg [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X} {ι : V₀ → X}
    {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ} (hD : IsDiscreteLaplacian D)
    (hr : ∀ i : Sigma, 0 < r i) (n : ℕ) (u : X → ℝ) : 0 ≤ levelEnergy F ι D r n u :=
  Finset.sum_nonneg fun w _ ↦
    mul_nonneg (inv_nonneg.mpr (Dynamics.wordProd_pos hr w).le) (levelZeroEnergy_nonneg hD _)

/-- Every constant function has zero level-$n$ energy. -/
theorem levelEnergy_const [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X} {ι : V₀ → X}
    {D : Matrix V₀ V₀ ℝ} (hD : IsDiscreteLaplacian D) (r : Sigma → ℝ) (n : ℕ) (c : ℝ) :
    levelEnergy F ι D r n (Function.const X c) = 0 :=
  Finset.sum_eq_zero fun w _ ↦ by
    rw [show (fun p : V₀ ↦ Function.const X c (Dynamics.wordMap F w (ι p))) =
      Function.const V₀ c from rfl, levelZeroEnergy_const hD c, mul_zero]

end DiscreteLaplacian

/-! ### Harmonic structures, resistance energy, and self-similar resistance forms -/

section HarmonicStructure

variable {Sigma X V₀ : Type*}

/-- A pair `(D, r)` is a **harmonic structure** for `(F, ι)` if `ι : V₀ → X` is injective, `D` is
a discrete Laplacian, `r i > 0` for all `i`, and every boundary profile `u : V₀ → ℝ` satisfies
Kigami's variational compatibility condition `E_0[u] = inf {E_1[v] | v ∘ ι = u}`. -/
def IsHarmonicStructure [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) : Prop :=
  Function.Injective ι ∧ IsDiscreteLaplacian D ∧ (∀ i : Sigma, 0 < r i) ∧
    ∀ u : V₀ → ℝ,
      levelZeroEnergy D u =
        sInf {e : ℝ | ∃ v : X → ℝ, (∀ p : V₀, v (ι p) = u p) ∧ e = levelEnergy F ι D r 1 v}

lemma isHarmonicStructure_def [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) :
    IsHarmonicStructure F ι D r =
      (Function.Injective ι ∧ IsDiscreteLaplacian D ∧ (∀ i : Sigma, 0 < r i) ∧
        ∀ u : V₀ → ℝ, levelZeroEnergy D u =
          sInf {e : ℝ | ∃ v : X → ℝ, (∀ p : V₀, v (ι p) = u p) ∧
            e = levelEnergy F ι D r 1 v}) := by rfl

@[grind =]
lemma isHarmonicStructure_iff [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X} {ι : V₀ → X}
    {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ} :
    IsHarmonicStructure F ι D r ↔
      Function.Injective ι ∧ IsDiscreteLaplacian D ∧ (∀ i : Sigma, 0 < r i) ∧
        ∀ u : V₀ → ℝ, levelZeroEnergy D u =
          sInf {e : ℝ | ∃ v : X → ℝ, (∀ p : V₀, v (ι p) = u p) ∧
            e = levelEnergy F ι D r 1 v} := Iff.rfl

lemma IsHarmonicStructure.injective_embedding [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X}
    {ι : V₀ → X} {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ} (h : IsHarmonicStructure F ι D r) :
    Function.Injective ι := h.1

lemma IsHarmonicStructure.isDiscreteLaplacian [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X}
    {ι : V₀ → X} {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ} (h : IsHarmonicStructure F ι D r) :
    IsDiscreteLaplacian D := h.2.1

lemma IsHarmonicStructure.scale_pos [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X}
    {ι : V₀ → X} {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ} (h : IsHarmonicStructure F ι D r)
    (i : Sigma) : 0 < r i := h.2.2.1 i

/-- When `ι` is injective, the level-1 energy extension set of any `u : V₀ → ℝ` is nonempty. -/
lemma nonempty_levelEnergy_one_extensions [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X}
    {ι : V₀ → X} (hι : Function.Injective ι) (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) (u : V₀ → ℝ) :
    {e : ℝ | ∃ v : X → ℝ, (∀ p : V₀, v (ι p) = u p) ∧ e = levelEnergy F ι D r 1 v}.Nonempty := by
  classical
  let v : X → ℝ := fun x ↦ if hx : ∃ p : V₀, ι p = x then u hx.choose else 0
  refine ⟨levelEnergy F ι D r 1 v, v, fun p ↦ ?_, rfl⟩
  have hex : ∃ q : V₀, ι q = ι p := ⟨p, rfl⟩
  change (if hx : ∃ q : V₀, ι q = ι p then u hx.choose else 0) = u p
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congr_arg u (hι hex.choose_spec)

/-- Level-1 extension energies of a discrete Laplacian with positive weights are bounded below. -/
lemma bddBelow_levelEnergy_one_extensions [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X}
    {ι : V₀ → X} {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ} (hD : IsDiscreteLaplacian D)
    (hr : ∀ i : Sigma, 0 < r i) (u : V₀ → ℝ) :
    BddBelow {e : ℝ | ∃ v : X → ℝ, (∀ p : V₀, v (ι p) = u p) ∧ e = levelEnergy F ι D r 1 v} :=
  ⟨0, fun _ ⟨v, _, he⟩ ↦ he ▸ levelEnergy_nonneg hD hr 1 v⟩

/-- Variational compatibility implies `E_0[v ∘ ι] ≤ E_1[v]` for every function `v : X → ℝ`. -/
theorem IsHarmonicStructure.levelZeroEnergy_le_levelEnergy_one [Fintype Sigma] [Fintype V₀]
    {F : Sigma → X → X} {ι : V₀ → X} {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ}
    (h : IsHarmonicStructure F ι D r) (v : X → ℝ) :
    levelZeroEnergy D (v ∘ ι) ≤ levelEnergy F ι D r 1 v := by
  rw [h.2.2.2 (v ∘ ι)]
  exact csInf_le (bddBelow_levelEnergy_one_extensions h.isDiscreteLaplacian h.scale_pos (v ∘ ι))
    ⟨v, fun _ ↦ rfl, rfl⟩

/-- One-step monotonicity `E_n[v] ≤ E_{n+1}[v]` for any harmonic structure. -/
theorem IsHarmonicStructure.levelEnergy_le_succ [Fintype Sigma] [Fintype V₀]
    {F : Sigma → X → X} {ι : V₀ → X} {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ}
    (h : IsHarmonicStructure F ι D r) (n : ℕ) (v : X → ℝ) :
    levelEnergy F ι D r n v ≤ levelEnergy F ι D r (n + 1) v := by
  induction n generalizing v with
  | zero => rw [levelEnergy_zero]; exact h.levelZeroEnergy_le_levelEnergy_one v
  | succ n ih =>
    rw [levelEnergy_succ, levelEnergy_succ]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (ih (v ∘ F i)) (inv_nonneg.mpr (h.scale_pos i).le)

/-- Monotonicity of the sequence `n ↦ E_n[v]` for any harmonic structure. -/
theorem IsHarmonicStructure.monotone_levelEnergy [Fintype Sigma] [Fintype V₀]
    {F : Sigma → X → X} {ι : V₀ → X} {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ}
    (h : IsHarmonicStructure F ι D r) (v : X → ℝ) :
    Monotone (fun n : ℕ ↦ levelEnergy F ι D r n v) :=
  monotone_nat_of_le_succ fun n ↦ h.levelEnergy_le_succ n v

/-- A harmonic structure `(D, r)` is **regular** if all resistance weights satisfy `r i < 1`. -/
def IsRegularHarmonicStructure [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) : Prop :=
  IsHarmonicStructure F ι D r ∧ ∀ i : Sigma, r i < 1

lemma isRegularHarmonicStructure_def [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) :
    IsRegularHarmonicStructure F ι D r = (IsHarmonicStructure F ι D r ∧ ∀ i : Sigma, r i < 1) := by
  rfl

@[grind =]
lemma isRegularHarmonicStructure_iff [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X} {ι : V₀ → X}
    {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ} :
    IsRegularHarmonicStructure F ι D r ↔ IsHarmonicStructure F ι D r ∧ ∀ i : Sigma, r i < 1 :=
  Iff.rfl

lemma IsRegularHarmonicStructure.isHarmonicStructure [Fintype Sigma] [Fintype V₀]
    {F : Sigma → X → X} {ι : V₀ → X} {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ}
    (h : IsRegularHarmonicStructure F ι D r) : IsHarmonicStructure F ι D r := h.1

lemma IsRegularHarmonicStructure.scale_lt_one [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X}
    {ι : V₀ → X} {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ} (h : IsRegularHarmonicStructure F ι D r)
    (i : Sigma) : r i < 1 := h.2 i

/-- Extended-real limit resistance energy `⨆ n, ENNReal.ofReal (E_n[u])`. -/
def resistanceEnergyENNReal [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) (u : X → ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (levelEnergy F ι D r n u)

lemma resistanceEnergyENNReal_def [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) (u : X → ℝ) :
    resistanceEnergyENNReal F ι D r u = ⨆ n : ℕ, ENNReal.ofReal (levelEnergy F ι D r n u) := by rfl

/-- Real-valued limit resistance energy `sSup (Set.range (fun n ↦ E_n[u]))` (meaningful when
`n ↦ E_n[u]` is bounded above). -/
def resistanceEnergy [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) (u : X → ℝ) : ℝ :=
  sSup (Set.range fun n : ℕ ↦ levelEnergy F ι D r n u)

lemma resistanceEnergy_def [Fintype Sigma] [Fintype V₀] (F : Sigma → X → X) (ι : V₀ → X)
    (D : Matrix V₀ V₀ ℝ) (r : Sigma → ℝ) (u : X → ℝ) :
    resistanceEnergy F ι D r u = sSup (Set.range fun n : ℕ ↦ levelEnergy F ι D r n u) := by rfl

/-- For a harmonic structure and a finite-energy function, `E_n[u]` converges to
`resistanceEnergy F ι D r u`. -/
theorem tendsto_levelEnergy_resistanceEnergy [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X}
    {ι : V₀ → X} {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ} (h : IsHarmonicStructure F ι D r)
    {u : X → ℝ} (hbdd : BddAbove (Set.range fun n : ℕ ↦ levelEnergy F ι D r n u)) :
    Tendsto (fun n : ℕ ↦ levelEnergy F ι D r n u) atTop (𝓝 (resistanceEnergy F ι D r u)) := by
  rw [resistanceEnergy_def, sSup_range]
  exact tendsto_atTop_ciSup (h.monotone_levelEnergy u) hbdd

/-- **One-step self-similarity of `resistanceEnergy`**: for a harmonic structure and a function
with bounded level energies, each branch pullback has bounded level energies and
`ℰ[u] = ∑ i, r_i⁻¹ ℰ[u ∘ F_i]`. -/
theorem resistanceEnergy_self_similar [Fintype Sigma] [Fintype V₀] {F : Sigma → X → X}
    {ι : V₀ → X} {D : Matrix V₀ V₀ ℝ} {r : Sigma → ℝ} (h : IsHarmonicStructure F ι D r)
    {u : X → ℝ} (hbdd : BddAbove (Set.range fun n : ℕ ↦ levelEnergy F ι D r n u)) :
    (∀ i : Sigma, BddAbove (Set.range fun n : ℕ ↦ levelEnergy F ι D r n (u ∘ F i))) ∧
      resistanceEnergy F ι D r u =
        ∑ i : Sigma, (r i)⁻¹ * resistanceEnergy F ι D r (u ∘ F i) := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_i (i : Sigma) : BddAbove (Set.range fun n : ℕ ↦ levelEnergy F ι D r n (u ∘ F i)) := by
    refine ⟨r i * M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle1 : (r i)⁻¹ * levelEnergy F ι D r n (u ∘ F i) ≤ levelEnergy F ι D r (n + 1) u := by
      rw [levelEnergy_succ]
      exact Finset.single_le_sum (f := fun j ↦ (r j)⁻¹ * levelEnergy F ι D r n (u ∘ F j))
        (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (h.scale_pos j).le)
          (levelEnergy_nonneg h.isDiscreteLaplacian h.scale_pos n _)) (Finset.mem_univ i)
    have hmul := mul_le_mul_of_nonneg_left (hle1.trans (hM ⟨n + 1, rfl⟩)) (h.scale_pos i).le
    rwa [← mul_assoc, mul_inv_cancel₀ (h.scale_pos i).ne', one_mul] at hmul
  refine ⟨hbdd_i, ?_⟩
  have ht1 := (tendsto_levelEnergy_resistanceEnergy h ⟨M, hM⟩).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun n : ℕ ↦ ∑ i : Sigma, (r i)⁻¹ * levelEnergy F ι D r n (u ∘ F i)) atTop
      (𝓝 (∑ i : Sigma, (r i)⁻¹ * resistanceEnergy F ι D r (u ∘ F i))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_levelEnergy_resistanceEnergy h (hbdd_i i)).const_mul (r i)⁻¹
  have heq : (fun n : ℕ ↦ levelEnergy F ι D r (n + 1) u) =
      fun n : ℕ ↦ ∑ i : Sigma, (r i)⁻¹ * levelEnergy F ι D r n (u ∘ F i) :=
    funext fun n ↦ levelEnergy_succ F ι D r n u
  rw [show (fun n ↦ levelEnergy F ι D r n u) ∘ (· + 1) =
      fun n ↦ levelEnergy F ι D r (n + 1) u from rfl, heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Polarization `ℰ(u, v) = (1/4) (ℰ[u + v] - ℰ[u - v])` of a quadratic energy functional. -/
def polarizedEnergy (ℰ : (X → ℝ) → ℝ) (u v : X → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (ℰ (u + v) - ℰ (u - v))

lemma polarizedEnergy_def (ℰ : (X → ℝ) → ℝ) (u v : X → ℝ) :
    polarizedEnergy ℰ u v = (1 / 4 : ℝ) * (ℰ (u + v) - ℰ (u - v)) := by rfl

lemma polarizedEnergy_symm {ℰ : (X → ℝ) → ℝ} (heven : ∀ w : X → ℝ, ℰ (-w) = ℰ w) (u v : X → ℝ) :
    polarizedEnergy ℰ u v = polarizedEnergy ℰ v u := by
  rw [polarizedEnergy_def, polarizedEnergy_def, add_comm u v, ← heven (u - v), neg_sub]

lemma polarizedEnergy_self {ℰ : (X → ℝ) → ℝ} (h0 : ℰ 0 = 0) (h2 : ∀ u : X → ℝ, ℰ (u + u) = 4 * ℰ u)
    (u : X → ℝ) : polarizedEnergy ℰ u u = ℰ u := by
  rw [polarizedEnergy_def, sub_self, h0, h2 u]; ring

/-- The **cell energy** `r_w⁻¹ ℰ[u ∘ F_w]` of a function `u` on the cell `K_w`. -/
def cellEnergy (F : Sigma → X → X) (r : Sigma → ℝ) (ℰ : (X → ℝ) → ℝ) (w : Dynamics.Word Sigma)
    (u : X → ℝ) : ℝ :=
  (Dynamics.wordProd r w)⁻¹ * ℰ (u ∘ Dynamics.wordMap F w)

lemma cellEnergy_def (F : Sigma → X → X) (r : Sigma → ℝ) (ℰ : (X → ℝ) → ℝ)
    (w : Dynamics.Word Sigma) (u : X → ℝ) :
    cellEnergy F r ℰ w u = (Dynamics.wordProd r w)⁻¹ * ℰ (u ∘ Dynamics.wordMap F w) := by rfl

@[simp, grind =]
lemma cellEnergy_nil (F : Sigma → X → X) (r : Sigma → ℝ) (ℰ : (X → ℝ) → ℝ) (u : X → ℝ) :
    cellEnergy F r ℰ [] u = ℰ u := by simp [cellEnergy]

lemma cellEnergy_append (F : Sigma → X → X) (r : Sigma → ℝ) (ℰ : (X → ℝ) → ℝ)
    (w₁ w₂ : Dynamics.Word Sigma) (u : X → ℝ) :
    cellEnergy F r ℰ (w₁ ++ w₂) u =
      (Dynamics.wordProd r w₁)⁻¹ * cellEnergy F r ℰ w₂ (u ∘ Dynamics.wordMap F w₁) := by
  simp only [cellEnergy_def, Dynamics.wordProd_append, Dynamics.wordMap_append, mul_inv,
    Function.comp_assoc]; ring

/-- The unit-shifted Dirichlet energy `ℰ_1[u] = ℰ[u] + ∫ u² dμ`. -/
def dirichletEnergyOne [MeasurableSpace X] (ℰ : (X → ℝ) → ℝ) (μ : Measure X) (u : X → ℝ) : ℝ :=
  ℰ u + ∫ x, u x ^ 2 ∂μ

lemma dirichletEnergyOne_def [MeasurableSpace X] (ℰ : (X → ℝ) → ℝ) (μ : Measure X) (u : X → ℝ) :
    dirichletEnergyOne ℰ μ u = ℰ u + ∫ x, u x ^ 2 ∂μ := by rfl

lemma dirichletEnergyOne_nonneg [MeasurableSpace X] {ℰ : (X → ℝ) → ℝ} (μ : Measure X) {u : X → ℝ}
    (hℰ : 0 ≤ ℰ u) : 0 ≤ dirichletEnergyOne ℰ μ u :=
  add_nonneg hℰ (integral_nonneg fun _ ↦ sq_nonneg _)

/-- An unbundled **Kigami resistance form** `(ℰ, ℱ)` on a set `X`, satisfying Kigami's five axioms
(RF1)–(RF5):
* (RF1) `ℱ` contains all constant functions, and `ℰ` is a symmetric nonnegative bilinear form on
  `ℱ` whose kernel consists precisely of constant functions;
* (RF2) `(ℱ / ~, ℰ)` is complete (every `ℰ`-Cauchy sequence in `ℱ` converges in `ℰ`-seminorm to
  an element of `ℱ`);
* (RF3) `ℱ` interpolates arbitrary values on every finite subset of `X`;
* (RF4) effective resistance between any two points `p, q ∈ X` is finite:
  `∃ C ≥ 0, ∀ u ∈ ℱ, (u p - u q) ^ 2 ≤ C * ℰ u u`;
* (RF5) Markov property: `ℱ` is closed under unit clamping `u ↦ min (max u 0) 1`, which does not
  increase energy. -/
def IsResistanceForm (ℱ : Submodule ℝ (X → ℝ)) (ℰ : (X → ℝ) → (X → ℝ) → ℝ) : Prop :=
  (∀ c : ℝ, Function.const X c ∈ ℱ) ∧
    (∀ u ∈ ℱ, ∀ v ∈ ℱ, ℰ u v = ℰ v u) ∧
    (∀ u ∈ ℱ, 0 ≤ ℰ u u) ∧
    (∀ u ∈ ℱ, ∀ v ∈ ℱ, ∀ w ∈ ℱ, ℰ (u + v) w = ℰ u w + ℰ v w) ∧
    (∀ (c : ℝ), ∀ u ∈ ℱ, ∀ v ∈ ℱ, ℰ (c • u) v = c * ℰ u v) ∧
    (∀ u ∈ ℱ, ℰ u u = 0 ↔ ∃ c : ℝ, u = Function.const X c) ∧
    (∀ s : ℕ → X → ℝ, (∀ n : ℕ, s n ∈ ℱ) →
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ℰ (s m - s n) (s m - s n) < ε) →
      ∃ u ∈ ℱ, Tendsto (fun n : ℕ ↦ ℰ (s n - u) (s n - u)) atTop (𝓝 0)) ∧
    (∀ (V : Finset X) (v : X → ℝ), ∃ u ∈ ℱ, ∀ x ∈ V, u x = v x) ∧
    (∀ p q : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ ℱ, (u p - u q) ^ 2 ≤ C * ℰ u u) ∧
    (∀ u ∈ ℱ, (fun x ↦ min (max (u x) 0) 1) ∈ ℱ ∧
      ℰ (fun x ↦ min (max (u x) 0) 1) (fun x ↦ min (max (u x) 0) 1) ≤ ℰ u u)

lemma isResistanceForm_def (ℱ : Submodule ℝ (X → ℝ)) (ℰ : (X → ℝ) → (X → ℝ) → ℝ) :
    IsResistanceForm ℱ ℰ =
      ((∀ c : ℝ, Function.const X c ∈ ℱ) ∧
        (∀ u ∈ ℱ, ∀ v ∈ ℱ, ℰ u v = ℰ v u) ∧
        (∀ u ∈ ℱ, 0 ≤ ℰ u u) ∧
        (∀ u ∈ ℱ, ∀ v ∈ ℱ, ∀ w ∈ ℱ, ℰ (u + v) w = ℰ u w + ℰ v w) ∧
        (∀ (c : ℝ), ∀ u ∈ ℱ, ∀ v ∈ ℱ, ℰ (c • u) v = c * ℰ u v) ∧
        (∀ u ∈ ℱ, ℰ u u = 0 ↔ ∃ c : ℝ, u = Function.const X c) ∧
        (∀ s : ℕ → X → ℝ, (∀ n : ℕ, s n ∈ ℱ) →
          (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ℰ (s m - s n) (s m - s n) < ε) →
          ∃ u ∈ ℱ, Tendsto (fun n : ℕ ↦ ℰ (s n - u) (s n - u)) atTop (𝓝 0)) ∧
        (∀ (V : Finset X) (v : X → ℝ), ∃ u ∈ ℱ, ∀ x ∈ V, u x = v x) ∧
        (∀ p q : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ ℱ, (u p - u q) ^ 2 ≤ C * ℰ u u) ∧
        (∀ u ∈ ℱ, (fun x ↦ min (max (u x) 0) 1) ∈ ℱ ∧
          ℰ (fun x ↦ min (max (u x) 0) 1) (fun x ↦ min (max (u x) 0) 1) ≤ ℰ u u)) := by rfl

@[grind =]
lemma isResistanceForm_iff {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ} :
    IsResistanceForm ℱ ℰ ↔
      (∀ c : ℝ, Function.const X c ∈ ℱ) ∧
        (∀ u ∈ ℱ, ∀ v ∈ ℱ, ℰ u v = ℰ v u) ∧
        (∀ u ∈ ℱ, 0 ≤ ℰ u u) ∧
        (∀ u ∈ ℱ, ∀ v ∈ ℱ, ∀ w ∈ ℱ, ℰ (u + v) w = ℰ u w + ℰ v w) ∧
        (∀ (c : ℝ), ∀ u ∈ ℱ, ∀ v ∈ ℱ, ℰ (c • u) v = c * ℰ u v) ∧
        (∀ u ∈ ℱ, ℰ u u = 0 ↔ ∃ c : ℝ, u = Function.const X c) ∧
        (∀ s : ℕ → X → ℝ, (∀ n : ℕ, s n ∈ ℱ) →
          (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ℰ (s m - s n) (s m - s n) < ε) →
          ∃ u ∈ ℱ, Tendsto (fun n : ℕ ↦ ℰ (s n - u) (s n - u)) atTop (𝓝 0)) ∧
        (∀ (V : Finset X) (v : X → ℝ), ∃ u ∈ ℱ, ∀ x ∈ V, u x = v x) ∧
        (∀ p q : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ ℱ, (u p - u q) ^ 2 ≤ C * ℰ u u) ∧
        (∀ u ∈ ℱ, (fun x ↦ min (max (u x) 0) 1) ∈ ℱ ∧
          ℰ (fun x ↦ min (max (u x) 0) 1) (fun x ↦ min (max (u x) 0) 1) ≤ ℰ u u) := Iff.rfl

lemma IsResistanceForm.const_mem {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsResistanceForm ℱ ℰ) (c : ℝ) : Function.const X c ∈ ℱ := h.1 c

lemma IsResistanceForm.symm {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsResistanceForm ℱ ℰ) {u v : X → ℝ} (hu : u ∈ ℱ) (hv : v ∈ ℱ) :
    ℰ u v = ℰ v u := h.2.1 u hu v hv

lemma IsResistanceForm.nonneg {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsResistanceForm ℱ ℰ) {u : X → ℝ} (hu : u ∈ ℱ) : 0 ≤ ℰ u u := h.2.2.1 u hu

lemma IsResistanceForm.add_left {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsResistanceForm ℱ ℰ) {u v w : X → ℝ} (hu : u ∈ ℱ) (hv : v ∈ ℱ) (hw : w ∈ ℱ) :
    ℰ (u + v) w = ℰ u w + ℰ v w := h.2.2.2.1 u hu v hv w hw

lemma IsResistanceForm.smul_left {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsResistanceForm ℱ ℰ) (c : ℝ) {u v : X → ℝ} (hu : u ∈ ℱ) (hv : v ∈ ℱ) :
    ℰ (c • u) v = c * ℰ u v := h.2.2.2.2.1 c u hu v hv

lemma IsResistanceForm.eq_zero_iff {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsResistanceForm ℱ ℰ) {u : X → ℝ} (hu : u ∈ ℱ) :
    ℰ u u = 0 ↔ ∃ c : ℝ, u = Function.const X c := h.2.2.2.2.2.1 u hu

lemma IsResistanceForm.complete {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsResistanceForm ℱ ℰ) {s : ℕ → X → ℝ} (hs : ∀ n : ℕ, s n ∈ ℱ)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ℰ (s m - s n) (s m - s n) < ε) :
    ∃ u ∈ ℱ, Tendsto (fun n : ℕ ↦ ℰ (s n - u) (s n - u)) atTop (𝓝 0) :=
  h.2.2.2.2.2.2.1 s hs hcauchy

lemma IsResistanceForm.interp {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsResistanceForm ℱ ℰ) (V : Finset X) (v : X → ℝ) :
    ∃ u ∈ ℱ, ∀ x ∈ V, u x = v x := h.2.2.2.2.2.2.2.1 V v

lemma IsResistanceForm.separates_points {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsResistanceForm ℱ ℰ) {p q : X} (hpq : p ≠ q) :
    ∃ u ∈ ℱ, u p ≠ u q := by
  classical
  obtain ⟨u, hu, hinterp⟩ := h.interp {p, q} (fun x ↦ if x = p then (1 : ℝ) else 0)
  refine ⟨u, hu, ?_⟩
  have hp : u p = 1 := by simpa using hinterp p (by simp)
  have hq : u q = 0 := by simpa [hpq.symm] using hinterp q (by simp)
  rw [hp, hq]; norm_num

lemma IsResistanceForm.finite_resistance {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsResistanceForm ℱ ℰ) (p q : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ ℱ, (u p - u q) ^ 2 ≤ C * ℰ u u := h.2.2.2.2.2.2.2.2.1 p q

lemma IsResistanceForm.markov {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsResistanceForm ℱ ℰ) {u : X → ℝ} (hu : u ∈ ℱ) :
    (fun x ↦ min (max (u x) 0) 1) ∈ ℱ ∧
      ℰ (fun x ↦ min (max (u x) 0) 1) (fun x ↦ min (max (u x) 0) 1) ≤ ℰ u u :=
  h.2.2.2.2.2.2.2.2.2 u hu

/-- An unbundled **strongly recurrent self-similar resistance form** `(ℰ, ℱ)` for an IFS `F` and
renormalization weights `r ∈ (0, 1)^Σ`: `(ℰ, ℱ)` is a Kigami resistance form (`IsResistanceForm`),
every weight satisfies `0 < r i < 1`, `ℱ` is pullback-invariant under each `F i`, and `ℰ` satisfies
the self-similar energy identity `ℰ u v = ∑ i, (r i)⁻¹ * ℰ (u ∘ F i) (v ∘ F i)`. -/
def IsSelfSimilarResistanceForm [Fintype Sigma] (F : Sigma → X → X) (r : Sigma → ℝ)
    (ℱ : Submodule ℝ (X → ℝ)) (ℰ : (X → ℝ) → (X → ℝ) → ℝ) : Prop :=
  IsResistanceForm ℱ ℰ ∧
    (∀ i : Sigma, 0 < r i ∧ r i < 1) ∧
    (∀ u ∈ ℱ, ∀ i : Sigma, u ∘ F i ∈ ℱ) ∧
    (∀ u ∈ ℱ, ∀ v ∈ ℱ, ℰ u v = ∑ i : Sigma, (r i)⁻¹ * ℰ (u ∘ F i) (v ∘ F i))

lemma isSelfSimilarResistanceForm_def [Fintype Sigma] (F : Sigma → X → X) (r : Sigma → ℝ)
    (ℱ : Submodule ℝ (X → ℝ)) (ℰ : (X → ℝ) → (X → ℝ) → ℝ) :
    IsSelfSimilarResistanceForm F r ℱ ℰ =
      (IsResistanceForm ℱ ℰ ∧ (∀ i : Sigma, 0 < r i ∧ r i < 1) ∧
        (∀ u ∈ ℱ, ∀ i : Sigma, u ∘ F i ∈ ℱ) ∧
        (∀ u ∈ ℱ, ∀ v ∈ ℱ, ℰ u v = ∑ i : Sigma, (r i)⁻¹ * ℰ (u ∘ F i) (v ∘ F i))) := by rfl

@[grind =]
lemma isSelfSimilarResistanceForm_iff [Fintype Sigma] {F : Sigma → X → X} {r : Sigma → ℝ}
    {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ} :
    IsSelfSimilarResistanceForm F r ℱ ℰ ↔
      IsResistanceForm ℱ ℰ ∧ (∀ i : Sigma, 0 < r i ∧ r i < 1) ∧
        (∀ u ∈ ℱ, ∀ i : Sigma, u ∘ F i ∈ ℱ) ∧
        (∀ u ∈ ℱ, ∀ v ∈ ℱ, ℰ u v = ∑ i : Sigma, (r i)⁻¹ * ℰ (u ∘ F i) (v ∘ F i)) := Iff.rfl

lemma IsSelfSimilarResistanceForm.isResistanceForm [Fintype Sigma] {F : Sigma → X → X}
    {r : Sigma → ℝ} {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) : IsResistanceForm ℱ ℰ := h.1

lemma IsSelfSimilarResistanceForm.scale_pos [Fintype Sigma] {F : Sigma → X → X} {r : Sigma → ℝ}
    {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) (i : Sigma) : 0 < r i := (h.2.1 i).1

lemma IsSelfSimilarResistanceForm.scale_lt_one [Fintype Sigma] {F : Sigma → X → X} {r : Sigma → ℝ}
    {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) (i : Sigma) : r i < 1 := (h.2.1 i).2

lemma IsSelfSimilarResistanceForm.const_mem [Fintype Sigma] {F : Sigma → X → X} {r : Sigma → ℝ}
    {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) (c : ℝ) : Function.const X c ∈ ℱ :=
  h.1.const_mem c

lemma IsSelfSimilarResistanceForm.symm [Fintype Sigma] {F : Sigma → X → X} {r : Sigma → ℝ}
    {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) {u v : X → ℝ} (hu : u ∈ ℱ) (hv : v ∈ ℱ) :
    ℰ u v = ℰ v u := h.1.symm hu hv

lemma IsSelfSimilarResistanceForm.nonneg [Fintype Sigma] {F : Sigma → X → X} {r : Sigma → ℝ}
    {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) {u : X → ℝ} (hu : u ∈ ℱ) : 0 ≤ ℰ u u :=
  h.1.nonneg hu

lemma IsSelfSimilarResistanceForm.eq_zero_iff [Fintype Sigma] {F : Sigma → X → X} {r : Sigma → ℝ}
    {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) {u : X → ℝ} (hu : u ∈ ℱ) :
    ℰ u u = 0 ↔ ∃ c : ℝ, u = Function.const X c := h.1.eq_zero_iff hu

lemma IsSelfSimilarResistanceForm.complete [Fintype Sigma] {F : Sigma → X → X} {r : Sigma → ℝ}
    {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) {s : ℕ → X → ℝ} (hs : ∀ n : ℕ, s n ∈ ℱ)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ℰ (s m - s n) (s m - s n) < ε) :
    ∃ u ∈ ℱ, Tendsto (fun n : ℕ ↦ ℰ (s n - u) (s n - u)) atTop (𝓝 0) :=
  h.1.complete hs hcauchy

lemma IsSelfSimilarResistanceForm.interp [Fintype Sigma] {F : Sigma → X → X} {r : Sigma → ℝ}
    {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) (V : Finset X) (v : X → ℝ) :
    ∃ u ∈ ℱ, ∀ x ∈ V, u x = v x := h.1.interp V v

lemma IsSelfSimilarResistanceForm.separates_points [Fintype Sigma] {F : Sigma → X → X}
    {r : Sigma → ℝ} {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) {p q : X} (hpq : p ≠ q) :
    ∃ u ∈ ℱ, u p ≠ u q := h.1.separates_points hpq

lemma IsSelfSimilarResistanceForm.finite_resistance [Fintype Sigma] {F : Sigma → X → X}
    {r : Sigma → ℝ} {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) (p q : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ ℱ, (u p - u q) ^ 2 ≤ C * ℰ u u := h.1.finite_resistance p q

lemma IsSelfSimilarResistanceForm.markov [Fintype Sigma] {F : Sigma → X → X} {r : Sigma → ℝ}
    {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) {u : X → ℝ} (hu : u ∈ ℱ) :
    (fun x ↦ min (max (u x) 0) 1) ∈ ℱ ∧
      ℰ (fun x ↦ min (max (u x) 0) 1) (fun x ↦ min (max (u x) 0) 1) ≤ ℰ u u :=
  h.1.markov hu

lemma IsSelfSimilarResistanceForm.comp_mem [Fintype Sigma] {F : Sigma → X → X} {r : Sigma → ℝ}
    {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) {u : X → ℝ} (hu : u ∈ ℱ) (i : Sigma) :
    u ∘ F i ∈ ℱ := h.2.2.1 u hu i

lemma IsSelfSimilarResistanceForm.energy_eq_sum_one [Fintype Sigma] {F : Sigma → X → X}
    {r : Sigma → ℝ} {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) {u v : X → ℝ} (hu : u ∈ ℱ) (hv : v ∈ ℱ) :
    ℰ u v = ∑ i : Sigma, (r i)⁻¹ * ℰ (u ∘ F i) (v ∘ F i) := h.2.2.2 u hu v hv

/-- Pullback invariance of `ℱ` under arbitrary finite word maps `F_w`. -/
lemma IsSelfSimilarResistanceForm.comp_wordMap_mem [Fintype Sigma] {F : Sigma → X → X}
    {r : Sigma → ℝ} {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) (w : Dynamics.Word Sigma) {u : X → ℝ} (hu : u ∈ ℱ) :
    u ∘ Dynamics.wordMap F w ∈ ℱ := by
  induction w generalizing u with
  | nil => simpa using hu
  | cons i w ih => rw [Dynamics.wordMap_cons, ← Function.comp_assoc]; exact ih (h.comp_mem hu i)

/-- **Iterated level-$n$ self-similar energy identity**:
`ℰ(u, v) = ∑_{w ∈ Σⁿ} r_w⁻¹ ℰ(u ∘ F_w, v ∘ F_w)`. -/
theorem IsSelfSimilarResistanceForm.energy_eq_sum_wordsOfLengthFinset [Fintype Sigma]
    {F : Sigma → X → X} {r : Sigma → ℝ} {ℱ : Submodule ℝ (X → ℝ)} {ℰ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsSelfSimilarResistanceForm F r ℱ ℰ) (n : ℕ) {u v : X → ℝ} (hu : u ∈ ℱ) (hv : v ∈ ℱ) :
    ℰ u v =
      ∑ w ∈ Dynamics.wordsOfLengthFinset Sigma n,
        (Dynamics.wordProd r w)⁻¹ * ℰ (u ∘ Dynamics.wordMap F w) (v ∘ Dynamics.wordMap F w) := by
  induction n generalizing u v with
  | zero => simp [Dynamics.wordsOfLengthFinset_zero]
  | succ n ih =>
    rw [sum_wordsOfLengthFinset_succ, h.energy_eq_sum_one hu hv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ih (h.comp_mem hu i) (h.comp_mem hv i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Dynamics.wordProd_cons, Dynamics.wordMap_cons, Function.comp_assoc, mul_inv]; ring

/-- A nonzero vector `u ∈ V` is a **weak eigenfunction** of `(E, J)` with eigenvalue `lam` if
`E u v = lam * ⟪J u, J v⟫_ℝ` for all `v ∈ V`. -/
def IsWeakEigenfunction {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) (lam : ℝ) (u : V) : Prop :=
  u ≠ 0 ∧ ∀ v : V, E u v = lam * ⟪J u, J v⟫_ℝ

lemma isWeakEigenfunction_def {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) (lam : ℝ) (u : V) :
    IsWeakEigenfunction E J lam u = (u ≠ 0 ∧ ∀ v : V, E u v = lam * ⟪J u, J v⟫_ℝ) := by rfl

@[grind =]
lemma isWeakEigenfunction_iff {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} {lam : ℝ} {u : V} :
    IsWeakEigenfunction E J lam u ↔ u ≠ 0 ∧ ∀ v : V, E u v = lam * ⟪J u, J v⟫_ℝ := Iff.rfl

/-- Bridge to `VariationalBracketing`: weak eigenfunctions of `(E, J)` at `lam` coincide with
weak eigenfunctions of `(shiftedForm E J, J)` at `lam + 1`. -/
theorem isWeakEigenfunction_iff_shiftedForm {V H : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) (lam : ℝ) (u : V) :
    IsWeakEigenfunction E J lam u ↔ IsWeakEigenfunction (shiftedForm E J) J (lam + 1) u :=
  and_congr_right fun _ ↦ forall_apply_eq_smul_inner_iff_shiftedForm E J lam u

/-- Under shift-coercivity and nonnegativity of `E`, every weak eigenfunction has nonnegative
eigenvalue and nonzero `J`-image. -/
theorem IsWeakEigenfunction.nonneg_and_apply_ne_zero {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} (hcoerc : IsFormShiftCoercive E J)
    (hnonneg : ∀ w : V, 0 ≤ E w w) {lam : ℝ} {u : V} (hu : IsWeakEigenfunction E J lam u) :
    0 ≤ lam ∧ J u ≠ 0 :=
  nonneg_of_forall_apply_eq_smul_inner hcoerc hnonneg hu.1 hu.2

end HarmonicStructure

/-! ### Spectral exponent, Kigami--Lapidus asymptotics, and homogeneous renewal theorem -/

section SpectralExponent

variable {Sigma : Type*}

/-- The **spectral scaling factor** `γ_i = √(r_i μ_i)` of branch `i`. -/
def spectralScaleFactor (r μw : Sigma → ℝ) (i : Sigma) : ℝ := Real.sqrt (r i * μw i)

lemma spectralScaleFactor_def (r μw : Sigma → ℝ) (i : Sigma) :
    spectralScaleFactor r μw i = Real.sqrt (r i * μw i) := by rfl

@[simp, grind =]
lemma spectralScaleFactor_apply (r μw : Sigma → ℝ) (i : Sigma) :
    spectralScaleFactor r μw i = Real.sqrt (r i * μw i) := by rfl

lemma spectralScaleFactor_pos {r μw : Sigma → ℝ} {i : Sigma} (hr : 0 < r i) (hμ : 0 < μw i) :
    0 < spectralScaleFactor r μw i := Real.sqrt_pos.mpr (mul_pos hr hμ)

lemma spectralScaleFactor_lt_one {r μw : Sigma → ℝ} {i : Sigma} (hr0 : 0 < r i) (hr1 : r i < 1)
    (hμ1 : μw i ≤ 1) : spectralScaleFactor r μw i < 1 := by
  rw [spectralScaleFactor_def, Real.sqrt_lt' one_pos, one_pow]; nlinarith

lemma sq_spectralScaleFactor {r μw : Sigma → ℝ} {i : Sigma} (hr : 0 ≤ r i) (hμ : 0 ≤ μw i) :
    spectralScaleFactor r μw i ^ 2 = r i * μw i := Real.sq_sqrt (mul_nonneg hr hμ)

/-- The **spectral partition sum** `Φ(s) = ∑_{i ∈ Σ} γ_i^s`. -/
def spectralPartitionSum [Fintype Sigma] (r μw : Sigma → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Sigma, spectralScaleFactor r μw i ^ s

lemma spectralPartitionSum_def [Fintype Sigma] (r μw : Sigma → ℝ) (s : ℝ) :
    spectralPartitionSum r μw s = ∑ i : Sigma, spectralScaleFactor r μw i ^ s := by rfl

@[simp, grind =]
lemma spectralPartitionSum_zero [Fintype Sigma] (r μw : Sigma → ℝ) :
    spectralPartitionSum r μw 0 = (Fintype.card Sigma : ℝ) := by simp [spectralPartitionSum]

lemma continuous_spectralPartitionSum [Fintype Sigma] {r μw : Sigma → ℝ}
    (hr : ∀ i : Sigma, 0 < r i) (hμ : ∀ i : Sigma, 0 < μw i) :
    Continuous (spectralPartitionSum r μw) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.rpow continuous_id fun _ ↦ Or.inl (spectralScaleFactor_pos (hr i) (hμ i)).ne'

lemma strictAnti_spectralPartitionSum [Fintype Sigma] [Nonempty Sigma] {r μw : Sigma → ℝ}
    (hr0 : ∀ i : Sigma, 0 < r i) (hr1 : ∀ i : Sigma, r i < 1)
    (hμ0 : ∀ i : Sigma, 0 < μw i) (hμ1 : ∀ i : Sigma, μw i ≤ 1) :
    StrictAnti (spectralPartitionSum r μw) := fun _ _ hlt ↦
  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
    Real.rpow_lt_rpow_of_exponent_gt (spectralScaleFactor_pos (hr0 i) (hμ0 i))
      (spectralScaleFactor_lt_one (hr0 i) (hr1 i) (hμ1 i)) hlt

lemma tendsto_spectralPartitionSum_atTop [Fintype Sigma] {r μw : Sigma → ℝ}
    (hr0 : ∀ i : Sigma, 0 < r i) (hr1 : ∀ i : Sigma, r i < 1)
    (hμ0 : ∀ i : Sigma, 0 < μw i) (hμ1 : ∀ i : Sigma, μw i ≤ 1) :
    Tendsto (spectralPartitionSum r μw) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ _i : Sigma, (0 : ℝ) by simp]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have hγpos := spectralScaleFactor_pos (hr0 i) (hμ0 i)
  have hlog : Real.log (spectralScaleFactor r μw i) < 0 :=
    Real.log_neg hγpos (spectralScaleFactor_lt_one (hr0 i) (hr1 i) (hμ1 i))
  have heq : (HPow.hPow (spectralScaleFactor r μw i)) =
      fun s : ℝ ↦ Real.exp (Real.log (spectralScaleFactor r μw i) * s) :=
    funext fun s ↦ Real.rpow_def_of_pos hγpos s
  rw [heq]
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hlog tendsto_id)

/-- **Existence and uniqueness of the spectral exponent `d_S > 0`**: for `≥ 2` branches with
`0 < r_i < 1`, `0 < μ_i`, and `∑_i μ_i = 1`, there exists a unique `d_S > 0` satisfying
`∑_i (√(r_i μ_i))^{d_S} = 1`. -/
theorem existsUnique_spectralExponent [Fintype Sigma] {r μw : Sigma → ℝ}
    (hcard : 2 ≤ Fintype.card Sigma)
    (hr0 : ∀ i : Sigma, 0 < r i) (hr1 : ∀ i : Sigma, r i < 1)
    (hμ0 : ∀ i : Sigma, 0 < μw i) (hμsum : ∑ i : Sigma, μw i = 1) :
    ∃! d : ℝ, 0 < d ∧ spectralPartitionSum r μw d = 1 := by
  have hne : Nonempty Sigma := Fintype.card_pos_iff.mp (by omega)
  have hμ1 (i : Sigma) : μw i ≤ 1 :=
    hμsum ▸ Finset.single_le_sum (fun j _ ↦ (hμ0 j).le) (Finset.mem_univ i)
  have hanti := strictAnti_spectralPartitionSum hr0 hr1 hμ0 hμ1
  have h0 : (1 : ℝ) < spectralPartitionSum r μw 0 := by
    rw [spectralPartitionSum_zero]; exact_mod_cast (by omega : 1 < Fintype.card Sigma)
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((tendsto_spectralPartitionSum_atTop hr0 hr1 hμ0 hμ1).eventually (gt_mem_nhds one_pos))
  let b : ℝ := max B 1
  obtain ⟨d, hd_mem, hd_eq⟩ := intermediate_value_Icc' (le_trans zero_le_one (le_max_right B 1))
    (continuous_spectralPartitionSum hr0 hμ0).continuousOn ⟨(hB b (le_max_left B 1)).le, h0.le⟩
  have hd_pos : 0 < d := hd_mem.1.lt_of_ne' fun h ↦ by subst h; linarith
  exact ⟨d, ⟨hd_pos, hd_eq⟩, fun _ ⟨_, hd'_eq⟩ ↦ hanti.injective (hd'_eq.trans hd_eq.symm)⟩

/-- The **spectral exponent** `d_S` determined by `∑_i (√(r_i μ_i))^{d_S} = 1` (returns `0` when
no positive solution exists). -/
def spectralExponent [Fintype Sigma] (r μw : Sigma → ℝ) : ℝ :=
  by classical exact if h : ∃ d : ℝ, 0 < d ∧ spectralPartitionSum r μw d = 1 then h.choose else 0

lemma spectralExponent_pos [Fintype Sigma] {r μw : Sigma → ℝ}
    (hcard : 2 ≤ Fintype.card Sigma)
    (hr0 : ∀ i : Sigma, 0 < r i) (hr1 : ∀ i : Sigma, r i < 1)
    (hμ0 : ∀ i : Sigma, 0 < μw i) (hμsum : ∑ i : Sigma, μw i = 1) :
    0 < spectralExponent r μw := by
  classical
  have hex := (existsUnique_spectralExponent hcard hr0 hr1 hμ0 hμsum).exists
  change 0 < if h : ∃ d : ℝ, 0 < d ∧ spectralPartitionSum r μw d = 1 then h.choose else 0
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.1

lemma spectralPartitionSum_spectralExponent [Fintype Sigma] {r μw : Sigma → ℝ}
    (hcard : 2 ≤ Fintype.card Sigma)
    (hr0 : ∀ i : Sigma, 0 < r i) (hr1 : ∀ i : Sigma, r i < 1)
    (hμ0 : ∀ i : Sigma, 0 < μw i) (hμsum : ∑ i : Sigma, μw i = 1) :
    spectralPartitionSum r μw (spectralExponent r μw) = 1 := by
  classical
  have hex := (existsUnique_spectralExponent hcard hr0 hr1 hμ0 hμsum).exists
  change spectralPartitionSum r μw
    (if h : ∃ d : ℝ, 0 < d ∧ spectralPartitionSum r μw d = 1 then h.choose else 0) = 1
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2

lemma spectralExponent_unique [Fintype Sigma] {r μw : Sigma → ℝ}
    (hcard : 2 ≤ Fintype.card Sigma)
    (hr0 : ∀ i : Sigma, 0 < r i) (hr1 : ∀ i : Sigma, r i < 1)
    (hμ0 : ∀ i : Sigma, 0 < μw i) (hμsum : ∑ i : Sigma, μw i = 1)
    {d : ℝ} (hd : 0 < d) (hsum : spectralPartitionSum r μw d = 1) :
    spectralExponent r μw = d :=
  (existsUnique_spectralExponent hcard hr0 hr1 hμ0 hμsum).unique
    ⟨spectralExponent_pos hcard hr0 hr1 hμ0 hμsum,
      spectralPartitionSum_spectralExponent hcard hr0 hr1 hμ0 hμsum⟩ ⟨hd, hsum⟩

/-- The **homogeneous spectral exponent** `d_S = log N / (-log γ)`. -/
def homogeneousSpectralExponent (N : ℕ) (γ : ℝ) : ℝ := Real.log N / (-Real.log γ)

lemma homogeneousSpectralExponent_def (N : ℕ) (γ : ℝ) :
    homogeneousSpectralExponent N γ = Real.log N / (-Real.log γ) := by rfl

lemma homogeneousSpectralExponent_pos {N : ℕ} {γ : ℝ} (hN : 2 ≤ N) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < homogeneousSpectralExponent N γ :=
  div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) (neg_pos.mpr (Real.log_neg hγ0 hγ1))

lemma rpow_homogeneousSpectralExponent {N : ℕ} {γ : ℝ} (hN : 1 ≤ N) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    γ ^ homogeneousSpectralExponent N γ = (N : ℝ)⁻¹ := by
  have hlogγ_ne : Real.log γ ≠ 0 := (Real.log_neg hγ0 hγ1).ne
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [homogeneousSpectralExponent_def, Real.rpow_def_of_pos hγ0,
    show Real.log γ * (Real.log N / -Real.log γ) = -Real.log N by field_simp [hlogγ_ne],
    Real.exp_neg, Real.exp_log hN_pos]

/-- In the homogeneous regime `γ_i = γ` for all `i ∈ Σ`, the spectral exponent equals
`log (#Σ) / (-log γ)`. -/
theorem spectralExponent_eq_homogeneous [Fintype Sigma] {r μw : Sigma → ℝ} {γ : ℝ}
    (hcard : 2 ≤ Fintype.card Sigma)
    (hr0 : ∀ i : Sigma, 0 < r i) (hr1 : ∀ i : Sigma, r i < 1)
    (hμ0 : ∀ i : Sigma, 0 < μw i) (hμsum : ∑ i : Sigma, μw i = 1)
    (hhom : ∀ i : Sigma, spectralScaleFactor r μw i = γ) :
    spectralExponent r μw = homogeneousSpectralExponent (Fintype.card Sigma) γ := by
  obtain ⟨i₀⟩ : Nonempty Sigma := Fintype.card_pos_iff.mp (by omega)
  have hμ1 : μw i₀ ≤ 1 := hμsum ▸ Finset.single_le_sum (fun j _ ↦ (hμ0 j).le) (Finset.mem_univ i₀)
  have hγ0 : 0 < γ := hhom i₀ ▸ spectralScaleFactor_pos (hr0 i₀) (hμ0 i₀)
  have hγ1 : γ < 1 := hhom i₀ ▸ spectralScaleFactor_lt_one (hr0 i₀) (hr1 i₀) hμ1
  refine spectralExponent_unique hcard hr0 hr1 hμ0 hμsum
    (homogeneousSpectralExponent_pos hcard hγ0 hγ1) ?_
  rw [spectralPartitionSum_def]
  have hpow := rpow_homogeneousSpectralExponent (by omega : 1 ≤ Fintype.card Sigma) hγ0 hγ1
  simp_rw [hhom, hpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (by omega : Fintype.card Sigma ≠ 0))

/-- Kigami's **characteristic quotient** `Q(z) = (1 - ∑_i (z / p)^{m_i}) / (1 - z)`. -/
def kigamiCharacteristicQuotient {K : Type*} [Fintype Sigma] [Field K]
    (p : K) (m : Sigma → ℕ) (z : K) : K :=
  (1 - ∑ i : Sigma, (z / p) ^ m i) / (1 - z)

lemma kigamiCharacteristicQuotient_def {K : Type*} [Fintype Sigma] [Field K]
    (p : K) (m : Sigma → ℕ) (z : K) :
    kigamiCharacteristicQuotient p m z = (1 - ∑ i : Sigma, (z / p) ^ m i) / (1 - z) := by rfl

/-- In the homogeneous case `m_i = 1` and `p = #Σ`, Kigami's characteristic quotient equals `1`
for all `z ≠ 1`. -/
theorem kigamiCharacteristicQuotient_homogeneous {K : Type*} [Fintype Sigma] [Field K]
    {z : K} (hN : (Fintype.card Sigma : K) ≠ 0) (hz : z ≠ 1) :
    kigamiCharacteristicQuotient (Fintype.card Sigma : K) (fun _ : Sigma ↦ 1) z = 1 := by
  rw [kigamiCharacteristicQuotient_def]
  simp only [pow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hN, div_self (sub_ne_zero.mpr hz.symm)]

/-- Kigami--Lapidus non-lattice spectral asymptotics
`ρ(x) = C x^{d_S / 2} + o(x^{d_S / 2})` for some `C > 0`. -/
def IsKigamiLapidusNonLattice (d_S : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∃ C > 0, (fun x : ℝ ↦ ρ x - C * x ^ (d_S / 2)) =o[atTop] (fun x : ℝ ↦ x ^ (d_S / 2))

lemma isKigamiLapidusNonLattice_def (d_S : ℝ) (ρ : ℝ → ℝ) :
    IsKigamiLapidusNonLattice d_S ρ =
      (∃ C > 0, (fun x : ℝ ↦ ρ x - C * x ^ (d_S / 2)) =o[atTop] (fun x : ℝ ↦ x ^ (d_S / 2))) := by
  rfl

@[grind =]
lemma isKigamiLapidusNonLattice_iff {d_S : ℝ} {ρ : ℝ → ℝ} :
    IsKigamiLapidusNonLattice d_S ρ ↔
      ∃ C > 0, (fun x : ℝ ↦ ρ x - C * x ^ (d_S / 2)) =o[atTop] (fun x : ℝ ↦ x ^ (d_S / 2)) :=
  Iff.rfl

/-- Kigami--Lapidus lattice spectral asymptotics
`ρ(x) = G((log x) / 2) x^{d_S / 2} + o(x^{d_S / 2})` with a positive (bounded away from `0`),
bounded, right-continuous, `T`-periodic profile `G`. -/
def IsKigamiLapidusLattice (T d_S : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∃ G : ℝ → ℝ, Function.Periodic G T ∧ (∃ m > 0, ∀ t : ℝ, m ≤ G t) ∧
    (∃ M : ℝ, ∀ t : ℝ, G t ≤ M) ∧ (∀ t : ℝ, ContinuousWithinAt G (Ici t) t) ∧
    (fun x : ℝ ↦ ρ x - G (Real.log x / 2) * x ^ (d_S / 2)) =o[atTop] (fun x : ℝ ↦ x ^ (d_S / 2))

lemma isKigamiLapidusLattice_def (T d_S : ℝ) (ρ : ℝ → ℝ) :
    IsKigamiLapidusLattice T d_S ρ =
      (∃ G : ℝ → ℝ, Function.Periodic G T ∧ (∃ m > 0, ∀ t : ℝ, m ≤ G t) ∧
        (∃ M : ℝ, ∀ t : ℝ, G t ≤ M) ∧ (∀ t : ℝ, ContinuousWithinAt G (Ici t) t) ∧
        (fun x : ℝ ↦ ρ x - G (Real.log x / 2) * x ^ (d_S / 2)) =o[atTop]
          (fun x : ℝ ↦ x ^ (d_S / 2))) := by rfl

@[grind =]
lemma isKigamiLapidusLattice_iff {T d_S : ℝ} {ρ : ℝ → ℝ} :
    IsKigamiLapidusLattice T d_S ρ ↔
      ∃ G : ℝ → ℝ, Function.Periodic G T ∧ (∃ m > 0, ∀ t : ℝ, m ≤ G t) ∧
        (∃ M : ℝ, ∀ t : ℝ, G t ≤ M) ∧ (∀ t : ℝ, ContinuousWithinAt G (Ici t) t) ∧
        (fun x : ℝ ↦ ρ x - G (Real.log x / 2) * x ^ (d_S / 2)) =o[atTop]
          (fun x : ℝ ↦ x ^ (d_S / 2)) := Iff.rfl

/-- Kigami lattice-case remainder bound `ρ(x) = G((log x) / 2) x^{d_S / 2} + O(rem(x))` with a
positive (bounded away from `0`), bounded, `T`-periodic profile `G`. -/
def IsKigamiLatticeRemainderBound (T d_S : ℝ) (rem : ℝ → ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∃ G : ℝ → ℝ, Function.Periodic G T ∧ (∃ m > 0, ∀ t : ℝ, m ≤ G t) ∧
    (∃ M : ℝ, ∀ t : ℝ, G t ≤ M) ∧
    (fun x : ℝ ↦ ρ x - G (Real.log x / 2) * x ^ (d_S / 2)) =O[atTop] rem

lemma isKigamiLatticeRemainderBound_def (T d_S : ℝ) (rem : ℝ → ℝ) (ρ : ℝ → ℝ) :
    IsKigamiLatticeRemainderBound T d_S rem ρ =
      (∃ G : ℝ → ℝ, Function.Periodic G T ∧ (∃ m > 0, ∀ t : ℝ, m ≤ G t) ∧
        (∃ M : ℝ, ∀ t : ℝ, G t ≤ M) ∧
        (fun x : ℝ ↦ ρ x - G (Real.log x / 2) * x ^ (d_S / 2)) =O[atTop] rem) := by rfl

@[grind =]
lemma isKigamiLatticeRemainderBound_iff {T d_S : ℝ} {rem : ℝ → ℝ} {ρ : ℝ → ℝ} :
    IsKigamiLatticeRemainderBound T d_S rem ρ ↔
      ∃ G : ℝ → ℝ, Function.Periodic G T ∧ (∃ m > 0, ∀ t : ℝ, m ≤ G t) ∧
        (∃ M : ℝ, ∀ t : ℝ, G t ≤ M) ∧
        (fun x : ℝ ↦ ρ x - G (Real.log x / 2) * x ^ (d_S / 2)) =O[atTop] rem := Iff.rfl

/-- Helper: right-continuity transfers from `ρ` to the uniform renewal limit `G`. -/
private lemma renewal_rightContinuous {N_val γ M d_S : ℝ} (hN : 1 < N_val) (hγ0 : 0 < γ)
    (hM : 0 ≤ M) (hd_pos : 0 < d_S) {ρ G : ℝ → ℝ}
    (hdist : ∀ (k : ℕ) (t : ℝ),
      |(N_val⁻¹) ^ k * Real.exp (-d_S * t) * ρ (Real.exp (2 * t) * (γ ^ 2)⁻¹ ^ k) - G t| ≤
        Real.exp (-d_S * t) * (M / (N_val - 1)) * (N_val⁻¹) ^ k)
    (hρ_rc : ∀ x : ℝ, ContinuousWithinAt ρ (Ici x) x) (t : ℝ) :
    ContinuousWithinAt G (Ici t) t := by
  have hN0 : 0 < N_val := by linarith
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have htend0 : Tendsto (fun k : ℕ ↦ Real.exp (-d_S * t) * (M / (N_val - 1)) * (N_val⁻¹) ^ k)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hN0.le)
      (inv_lt_one_of_one_lt₀ hN)).const_mul (Real.exp (-d_S * t) * (M / (N_val - 1)))
  obtain ⟨k, hk⟩ := (htend0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * s) * (γ ^ 2)⁻¹ ^ k
  have hf_cont : ContinuousWithinAt
      (fun s ↦ (N_val⁻¹) ^ k * Real.exp (-d_S * s) * ρ (g s)) (Ici t) t := by
    have h1 : ContinuousWithinAt (fun s : ℝ ↦ (N_val⁻¹) ^ k * Real.exp (-d_S * s)) (Ici t) t :=
      ((continuous_const.mul continuous_id).rexp.const_mul _).continuousWithinAt
    have h2 : ContinuousWithinAt (ρ ∘ g) (Ici t) t :=
      (hρ_rc (g t)).comp (((continuous_const.mul continuous_id).rexp).mul
        continuous_const).continuousWithinAt fun s hs ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hs]))
          (pow_nonneg (inv_nonneg.mpr hγ2_pos.le) k)
    exact h1.mul h2
  obtain ⟨δ, hδ, hδ_le⟩ := Metric.continuousWithinAt_iff.mp hf_cont (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  have hfk : |(N_val⁻¹) ^ k * Real.exp (-d_S * s) * ρ (g s) -
      (N_val⁻¹) ^ k * Real.exp (-d_S * t) * ρ (g t)| < ε / 3 := by
    simpa only [Real.dist_eq] using hδ_le hs hst
  have hexp_le : Real.exp (-d_S * s) ≤ Real.exp (-d_S * t) :=
    Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hs])
  have hs_err : |(N_val⁻¹) ^ k * Real.exp (-d_S * s) * ρ (g s) - G s| < ε / 3 :=
    (hdist k s).trans_lt <| (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp_le (div_nonneg hM (by linarith)))
      (pow_nonneg (inv_nonneg.mpr hN0.le) k)).trans_lt hk
  have ht_err : |(N_val⁻¹) ^ k * Real.exp (-d_S * t) * ρ (g t) - G t| < ε / 3 :=
    (hdist k t).trans_lt hk
  rw [Real.dist_eq]
  have htri := abs_add_le
    ((G s - (N_val⁻¹) ^ k * Real.exp (-d_S * s) * ρ (g s)) +
      ((N_val⁻¹) ^ k * Real.exp (-d_S * s) * ρ (g s) -
        (N_val⁻¹) ^ k * Real.exp (-d_S * t) * ρ (g t)))
    ((N_val⁻¹) ^ k * Real.exp (-d_S * t) * ρ (g t) - G t)
  have htri2 := abs_add_le
    (G s - (N_val⁻¹) ^ k * Real.exp (-d_S * s) * ρ (g s))
    ((N_val⁻¹) ^ k * Real.exp (-d_S * s) * ρ (g s) -
      (N_val⁻¹) ^ k * Real.exp (-d_S * t) * ρ (g t))
  rw [abs_sub_comm (G s)] at htri2
  have heq : (G s - (N_val⁻¹) ^ k * Real.exp (-d_S * s) * ρ (g s)) +
      ((N_val⁻¹) ^ k * Real.exp (-d_S * s) * ρ (g s) -
        (N_val⁻¹) ^ k * Real.exp (-d_S * t) * ρ (g t)) +
      ((N_val⁻¹) ^ k * Real.exp (-d_S * t) * ρ (g t) - G t) = G s - G t := by ring
  rw [heq] at htri
  linarith

/-- Helper: for a monotone `ρ`, strict positivity of the `T`-periodic renewal limit `G` at a single
point upgrades to a uniform positive lower bound. -/
private lemma renewal_pos_away {N_val γ d_S T : ℝ} (hN0 : 0 < N_val) (hγ0 : 0 < γ) (hT_pos : 0 < T)
    (hd_pos : 0 < d_S) (hexp_dT : Real.exp (d_S * T) = N_val) {ρ G : ℝ → ℝ}
    (hper : Function.Periodic G T)
    (hG : ∀ t : ℝ, Tendsto (fun k : ℕ ↦
      (N_val⁻¹) ^ k * Real.exp (-d_S * t) * ρ (Real.exp (2 * t) * (γ ^ 2)⁻¹ ^ k)) atTop (𝓝 (G t)))
    (hmono : Monotone ρ) {t₀ : ℝ} (ht₀ : 0 < G t₀) :
    ∃ m > 0, ∀ t : ℝ, m ≤ G t := by
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  have hGmono : Monotone (fun t : ℝ ↦ Real.exp (d_S * t) * G t) := fun t₁ t₂ hle ↦ by
    refine le_of_tendsto_of_tendsto ((hG t₁).const_mul _) ((hG t₂).const_mul _)
      (Eventually.of_forall fun k ↦ ?_)
    have simp_f (s : ℝ) : Real.exp (d_S * s) *
        ((N_val⁻¹) ^ k * Real.exp (-d_S * s) * ρ (Real.exp (2 * s) * (γ ^ 2)⁻¹ ^ k)) =
        (N_val⁻¹) ^ k * ρ (Real.exp (2 * s) * (γ ^ 2)⁻¹ ^ k) := by
      have h0 : Real.exp (d_S * s) * Real.exp (-d_S * s) = 1 := by
        rw [← Real.exp_add, show d_S * s + -d_S * s = 0 by ring, Real.exp_zero]
      calc Real.exp (d_S * s) * ((N_val⁻¹) ^ k * Real.exp (-d_S * s) *
              ρ (Real.exp (2 * s) * (γ ^ 2)⁻¹ ^ k))
          = (Real.exp (d_S * s) * Real.exp (-d_S * s)) *
              ((N_val⁻¹) ^ k * ρ (Real.exp (2 * s) * (γ ^ 2)⁻¹ ^ k)) := by ring
        _ = (N_val⁻¹) ^ k * ρ (Real.exp (2 * s) * (γ ^ 2)⁻¹ ^ k) := by rw [h0, one_mul]
    dsimp only; rw [simp_f t₁, simp_f t₂]
    exact mul_le_mul_of_nonneg_left
      (hmono (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (pow_nonneg (inv_nonneg.mpr hγ2_pos.le) k))) (pow_nonneg (inv_nonneg.mpr hN0.le) k)
  refine ⟨N_val⁻¹ * G t₀, mul_pos (inv_pos.mpr hN0) ht₀, fun t ↦ ?_⟩
  let n : ℤ := Int.floor ((t - t₀) / T)
  let s : ℝ := t - (n : ℝ) * T
  have hs_ge : t₀ ≤ s := by
    have := (le_div_iff₀ hT_pos).mp (Int.floor_le ((t - t₀) / T)); simp only [s]; linarith
  have hs_le : s ≤ t₀ + T := by
    have := (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one ((t - t₀) / T)); simp only [s]; linarith
  rw [← show G s = G t by rw [← show s + (n : ℝ) * T = t by simp only [s]; ring, hper.int_mul]]
  have hle1 : Real.exp (d_S * t₀) * G t₀ ≤ Real.exp (d_S * s) * G s := hGmono hs_ge
  have hGs_pos : 0 < G s :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (Real.exp_pos _) ht₀) hle1) (Real.exp_pos _).le
  have hexp_sum : Real.exp (d_S * (t₀ + T)) = Real.exp (d_S * t₀) * N_val := by
    rw [show d_S * (t₀ + T) = d_S * t₀ + d_S * T by ring, Real.exp_add, hexp_dT]
  have hle2 : Real.exp (d_S * s) ≤ Real.exp (d_S * (t₀ + T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hle3 : Real.exp (d_S * t₀) * G t₀ ≤ Real.exp (d_S * t₀) * (N_val * G s) := by
    calc Real.exp (d_S * t₀) * G t₀ ≤ Real.exp (d_S * s) * G s := hle1
      _ ≤ Real.exp (d_S * (t₀ + T)) * G s := mul_le_mul_of_nonneg_right hle2 hGs_pos.le
      _ = Real.exp (d_S * t₀) * (N_val * G s) := by rw [hexp_sum, mul_assoc]
  have hle4 : G t₀ ≤ N_val * G s := le_of_mul_le_mul_left hle3 (Real.exp_pos (d_S * t₀))
  have hmul := mul_le_mul_of_nonneg_left hle4 (inv_nonneg.mpr hN0.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hN0.ne', one_mul] at hmul

/-- **Unconditional homogeneous $O(1)$ renewal theorem**: any function `ρ : ℝ → ℝ` vanishing below
some `x₀ > 0` and satisfying `|ρ(x) - N_val * ρ(γ² x)| ≤ M` for `x ≥ x₀` (with `N_val > 1`,
`0 < γ < 1`, `M ≥ 0`) admits a bounded `(-log γ)`-periodic profile `G : ℝ → ℝ` such that
`|ρ(x) - G((log x) / 2) x^{d_S / 2}| ≤ M / (N_val - 1)` for all `x > 0`, where
`d_S = log N_val / (-log γ)`. Moreover, `G` inherits right-continuity from `ρ` and is bounded away
from `0` whenever `ρ` is monotone and `G` is positive at some point. -/
theorem exists_periodic_profile_of_homogeneous_bracketing
    {N_val γ x₀ M : ℝ} (hN : 1 < N_val) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hx₀ : 0 < x₀) (hM : 0 ≤ M) {ρ : ℝ → ℝ}
    (hzero : ∀ x < x₀, ρ x = 0)
    (hrec : ∀ x ≥ x₀, |ρ x - N_val * ρ (γ ^ 2 * x)| ≤ M) :
    let T := -Real.log γ
    let d_S := Real.log N_val / T
    ∃ G : ℝ → ℝ, Function.Periodic G T ∧ (∃ B : ℝ, ∀ t : ℝ, |G t| ≤ B) ∧
      (∀ x > 0, |ρ x - G (Real.log x / 2) * x ^ (d_S / 2)| ≤ M / (N_val - 1)) ∧
      ((∀ x : ℝ, ContinuousWithinAt ρ (Ici x) x) → ∀ t : ℝ, ContinuousWithinAt G (Ici t) t) ∧
      (Monotone ρ → (∃ t₀ : ℝ, 0 < G t₀) → ∃ m > 0, ∀ t : ℝ, m ≤ G t) := by
  intro T d_S
  have hN0 : 0 < N_val := by linarith
  have hT_pos : 0 < T := neg_pos.mpr (Real.log_neg hγ0 hγ1)
  have hd_pos : 0 < d_S := div_pos (Real.log_pos hN) hT_pos
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  have hγ2_lt : γ ^ 2 < 1 := by nlinarith
  have hexp_2T : Real.exp (2 * T) = (γ ^ 2)⁻¹ := by
    rw [show 2 * T = -(2 * Real.log γ) by simp only [T]; ring,
      Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hγ0, sq]
  have hexp_dT : Real.exp (d_S * T) = N_val := by
    rw [div_mul_cancel₀ _ hT_pos.ne', Real.exp_log hN0]
  have hrec_all (y : ℝ) : |ρ y - N_val * ρ (γ ^ 2 * y)| ≤ M := by
    by_cases hy : x₀ ≤ y
    · exact hrec y hy
    · push Not at hy
      have hy2 : γ ^ 2 * y < x₀ := by
        rcases le_or_gt y 0 with hy0 | _hy0
        · exact (mul_nonpos_of_nonneg_of_nonpos hγ2_pos.le hy0).trans_lt hx₀
        · nlinarith
      rw [hzero y hy, hzero (γ ^ 2 * y) hy2, mul_zero, sub_zero, abs_zero]; exact hM
  let f : ℕ → ℝ → ℝ := fun k t ↦
    (N_val⁻¹) ^ k * Real.exp (-d_S * t) * ρ (Real.exp (2 * t) * (γ ^ 2)⁻¹ ^ k)
  have hf_shift (k : ℕ) (t : ℝ) : f k (t + T) = f (k + 1) t := by
    simp only [f]
    rw [show -d_S * (t + T) = -d_S * t + -(d_S * T) by ring, Real.exp_add, Real.exp_neg, hexp_dT,
      show 2 * (t + T) = 2 * t + 2 * T by ring, Real.exp_add, hexp_2T, pow_succ, pow_succ]
    ring_nf
  have hf_step (k : ℕ) (t : ℝ) :
      dist (f k t) (f (k + 1) t) ≤ (M * Real.exp (-d_S * t) * N_val⁻¹) * (N_val⁻¹) ^ k := by
    rw [Real.dist_eq, abs_sub_comm]
    let y : ℝ := Real.exp (2 * t) * (γ ^ 2)⁻¹ ^ (k + 1)
    have hy : γ ^ 2 * y = Real.exp (2 * t) * (γ ^ 2)⁻¹ ^ k := by
      simp only [y, pow_succ]; field_simp [hγ2_pos.ne']
    have hdiff : f (k + 1) t - f k t =
        (N_val⁻¹) ^ (k + 1) * Real.exp (-d_S * t) * (ρ y - N_val * ρ (γ ^ 2 * y)) := by
      change (N_val⁻¹) ^ (k + 1) * Real.exp (-d_S * t) * ρ y -
          (N_val⁻¹) ^ k * Real.exp (-d_S * t) * ρ (Real.exp (2 * t) * (γ ^ 2)⁻¹ ^ k) = _
      rw [← hy, pow_succ (N_val⁻¹) k]; field_simp [hN0.ne']
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hN0.le) _),
      abs_of_nonneg (Real.exp_pos (-d_S * t)).le]
    have hle := mul_le_mul_of_nonneg_left (hrec_all y)
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hN0.le) (k + 1)) (Real.exp_pos (-d_S * t)).le)
    calc (N_val⁻¹) ^ (k + 1) * Real.exp (-d_S * t) * |ρ y - N_val * ρ (γ ^ 2 * y)|
        ≤ (N_val⁻¹) ^ (k + 1) * Real.exp (-d_S * t) * M := hle
      _ = (M * Real.exp (-d_S * t) * N_val⁻¹) * (N_val⁻¹) ^ k := by rw [pow_succ]; ring
  have hinv_lt : N_val⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN
  choose G hG using fun t : ℝ ↦ cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric (N_val⁻¹) (M * Real.exp (-d_S * t) * N_val⁻¹) hinv_lt (hf_step · t)
  have hper : Function.Periodic G T := fun t ↦ by
    have h1 := hG (t + T); simp_rw [hf_shift] at h1
    exact tendsto_nhds_unique h1 ((hG t).comp (tendsto_add_atTop_nat 1))
  have hdist_k (k : ℕ) (t : ℝ) :
      |f k t - G t| ≤ Real.exp (-d_S * t) * (M / (N_val - 1)) * (N_val⁻¹) ^ k := by
    have hle := dist_le_of_le_geometric_of_tendsto (N_val⁻¹) (M * Real.exp (-d_S * t) * N_val⁻¹)
      hinv_lt (hf_step · t) (hG t) k
    rw [Real.dist_eq] at hle
    have hden : 1 - N_val⁻¹ = (N_val - 1) / N_val := by field_simp [hN0.ne']
    have hsimp : M * Real.exp (-d_S * t) * N_val⁻¹ * (N_val⁻¹) ^ k / (1 - N_val⁻¹) =
        Real.exp (-d_S * t) * (M / (N_val - 1)) * (N_val⁻¹) ^ k := by
      rw [hden]; field_simp [hN0.ne', (show N_val - 1 ≠ 0 by linarith)]
    linarith
  have hbound_x (x : ℝ) (hx : 0 < x) :
      |ρ x - G (Real.log x / 2) * x ^ (d_S / 2)| ≤ M / (N_val - 1) := by
    let t : ℝ := Real.log x / 2
    have h2t : Real.exp (2 * t) = x := by
      rw [show 2 * t = Real.log x by simp only [t]; ring, Real.exp_log hx]
    have hdt : Real.exp (d_S * t) = x ^ (d_S / 2) := by
      rw [Real.rpow_def_of_pos hx]; congr 1; simp only [t]; ring
    have h0 := hdist_k 0 t
    simp only [f, h2t, pow_zero, one_mul, mul_one] at h0
    have hmul := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (d_S * t)).le
    have hcancel : Real.exp (d_S * t) * Real.exp (-d_S * t) = 1 := by
      rw [← Real.exp_add, show d_S * t + -d_S * t = 0 by ring, Real.exp_zero]
    rw [← abs_of_pos (Real.exp_pos (d_S * t)), ← abs_mul, abs_of_pos (Real.exp_pos (d_S * t))]
      at hmul
    have hlhs : Real.exp (d_S * t) * (Real.exp (-d_S * t) * ρ x - G t) =
        ρ x - G t * x ^ (d_S / 2) := by
      rw [mul_sub, ← mul_assoc, hcancel, one_mul, hdt]; ring
    have hrhs : Real.exp (d_S * t) * (Real.exp (-d_S * t) * (M / (N_val - 1))) =
        M / (N_val - 1) := by
      rw [← mul_assoc, hcancel, one_mul]
    rwa [hlhs, hrhs] at hmul
  have hG_bdd : ∃ B : ℝ, ∀ t : ℝ, |G t| ≤ B := by
    let t₀ : ℝ := Real.log x₀ / 2
    refine ⟨Real.exp (-d_S * t₀) * (M + M / (N_val - 1)), fun t ↦ ?_⟩
    let n : ℤ := Int.floor ((t - t₀) / T)
    let s : ℝ := t - (n : ℝ) * T
    have hs_ge : t₀ ≤ s := by
      have := (le_div_iff₀ hT_pos).mp (Int.floor_le ((t - t₀) / T)); simp only [s]; linarith
    have hs_lt : s < t₀ + T := by
      have := (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one ((t - t₀) / T)); simp only [s]; linarith
    rw [← show G s = G t by rw [← show s + (n : ℝ) * T = t by simp only [s]; ring, hper.int_mul]]
    have h2t₀ : Real.exp (2 * t₀) = x₀ := by
      rw [show 2 * t₀ = Real.log x₀ by simp only [t₀]; ring, Real.exp_log hx₀]
    have hys_ge : x₀ ≤ Real.exp (2 * s) := h2t₀ ▸ Real.exp_le_exp.mpr (by linarith)
    have hys_lt : γ ^ 2 * Real.exp (2 * s) < x₀ := by
      have hlt : Real.exp (2 * s) < x₀ * (γ ^ 2)⁻¹ := by
        rw [← h2t₀, ← hexp_2T, ← Real.exp_add]; exact Real.exp_lt_exp.mpr (by linarith)
      calc γ ^ 2 * Real.exp (2 * s) < γ ^ 2 * (x₀ * (γ ^ 2)⁻¹) :=
            mul_lt_mul_of_pos_left hlt hγ2_pos
        _ = x₀ := by field_simp [hγ2_pos.ne']
    have hρs : |ρ (Real.exp (2 * s))| ≤ M := by
      have hr := hrec (Real.exp (2 * s)) hys_ge
      rwa [hzero (γ ^ 2 * Real.exp (2 * s)) hys_lt, mul_zero, sub_zero] at hr
    have hexp_le : Real.exp (-d_S * s) ≤ Real.exp (-d_S * t₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hf0_le : |f 0 s| ≤ Real.exp (-d_S * t₀) * M := by
      simp only [f, pow_zero, one_mul, mul_one, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hexp_le hρs (abs_nonneg _) (Real.exp_pos _).le
    have hdiff0 : |G s - f 0 s| ≤ Real.exp (-d_S * t₀) * (M / (N_val - 1)) := by
      rw [abs_sub_comm]
      have h0 := hdist_k 0 s; rw [pow_zero, mul_one] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right hexp_le (div_nonneg hM (by linarith)))
    have htri : |G s| ≤ |G s - f 0 s| + |f 0 s| := by simpa using abs_add_le (G s - f 0 s) (f 0 s)
    linarith
  exact ⟨G, hper, hG_bdd, hbound_x,
    fun hρ_rc ↦ renewal_rightContinuous hN hγ0 hM hd_pos hdist_k hρ_rc,
    fun hmono ⟨t₀, ht₀⟩ ↦ renewal_pos_away hN0 hγ0 hT_pos hd_pos hexp_dT hper hG hmono ht₀⟩

/-- Specialization of `exists_periodic_profile_of_homogeneous_bracketing` to monotone counting
functions growing at least at rate `c x^{d_S / 2}`, yielding `IsKigamiLatticeRemainderBound` with
constant remainder `1`. -/
theorem isKigamiLatticeRemainderBound_one_of_homogeneous_bracketing
    {N_val γ x₀ M c : ℝ} (hN : 1 < N_val) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hx₀ : 0 < x₀) (hM : 0 ≤ M) (hc : 0 < c) {ρ : ℝ → ℝ}
    (hzero : ∀ x < x₀, ρ x = 0)
    (hrec : ∀ x ≥ x₀, |ρ x - N_val * ρ (γ ^ 2 * x)| ≤ M)
    (hmono : Monotone ρ)
    (hlower : ∀ᶠ x in atTop, c * x ^ (Real.log N_val / (-Real.log γ) / 2) ≤ ρ x) :
    IsKigamiLatticeRemainderBound (-Real.log γ) (Real.log N_val / (-Real.log γ))
      (fun _ : ℝ ↦ (1 : ℝ)) ρ := by
  obtain ⟨G, hper, ⟨B, hB⟩, hbound, -, hpos⟩ :=
    exists_periodic_profile_of_homogeneous_bracketing hN hγ0 hγ1 hx₀ hM hzero hrec
  have hT_pos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ0 hγ1)
  have hd_pos : 0 < Real.log N_val / (-Real.log γ) := div_pos (Real.log_pos hN) hT_pos
  have hex_pos : ∃ t₀ : ℝ, 0 < G t₀ := by
    have hev1 : ∀ᶠ x : ℝ in atTop,
        (M / (N_val - 1)) / (c / 2) < x ^ (Real.log N_val / (-Real.log γ) / 2) :=
      (tendsto_rpow_atTop (by positivity)).eventually (eventually_gt_atTop _)
    obtain ⟨x, hx_gt, hx_low, hx_pos⟩ :=
      (hev1.and (hlower.and (eventually_gt_atTop (0 : ℝ)))).exists
    refine ⟨Real.log x / 2, ?_⟩
    have hpow_pos : 0 < x ^ (Real.log N_val / (-Real.log γ) / 2) := Real.rpow_pos_of_pos hx_pos _
    have hmul : M / (N_val - 1) < x ^ (Real.log N_val / (-Real.log γ) / 2) * (c / 2) :=
      (div_lt_iff₀ (by linarith : (0 : ℝ) < c / 2)).mp hx_gt
    have h1 := (abs_sub_le_iff.mp (hbound x hx_pos)).1
    exact pos_of_mul_pos_left (by nlinarith) hpow_pos.le
  obtain ⟨m, hm, hGm⟩ := hpos hmono hex_pos
  refine ⟨G, hper, ⟨m, hm, hGm⟩, ⟨B, fun t ↦ (le_abs_self _).trans (hB t)⟩, ?_⟩
  rw [Asymptotics.isBigO_iff]
  exact ⟨M / (N_val - 1), eventually_atTop.mpr ⟨1, fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hbound x (by linarith)⟩⟩

end SpectralExponent

/-! ### Concrete `[Nontrivial]` dyadic witnesses -/

section DyadicHarmonicWitnesses

/-- The 2-point discrete Laplacian matrix on `Fin 2`: diagonal `-1`, off-diagonal `+1`. -/
def twoPointLaplacian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (-1 : ℝ) else 1

lemma twoPointLaplacian_def :
    twoPointLaplacian = Matrix.of (fun i j : Fin 2 ↦ if i = j then (-1 : ℝ) else 1) := by rfl

@[simp, grind =]
lemma twoPointLaplacian_apply (i j : Fin 2) :
    twoPointLaplacian i j = if i = j then (-1 : ℝ) else 1 := by rfl

/-- Positive witness for `IsDiscreteLaplacian` on `[Nontrivial]` `Fin 2`. -/
theorem isDiscreteLaplacian_twoPoint : IsDiscreteLaplacian twoPointLaplacian := by
  refine ⟨?_, fun u ↦ ?_, fun p q hpq ↦ by simp [twoPointLaplacian_apply, hpq]⟩
  · ext i j; simp only [Matrix.transpose_apply, twoPointLaplacian_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  · refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, twoPointLaplacian_apply]⟩
    have h0 := congr_fun h 0
    simp only [mulVec, dotProduct, Fin.sum_univ_two, twoPointLaplacian_apply, Pi.zero_apply] at h0
    norm_num at h0
    refine ⟨u 0, funext fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · change u 1 = u 0; linarith

/-- Negative witness for `IsDiscreteLaplacian` on `[Nontrivial]` `Fin 2`. -/
theorem not_isDiscreteLaplacian_zero :
    ¬ IsDiscreteLaplacian (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  obtain ⟨c, hc⟩ := (h.mulVec_eq_zero_iff ![1, 0]).mp (by ext i; simp [mulVec, dotProduct])
  have h0 : (1 : ℝ) = c := by simpa using congr_fun hc 0
  have h1 : (0 : ℝ) = c := by simpa using congr_fun hc 1
  linarith

/-- Explicit formula `levelZeroEnergy twoPointLaplacian u = (u 0 - u 1) ^ 2`. -/
theorem levelZeroEnergy_twoPoint (u : Fin 2 → ℝ) :
    levelZeroEnergy twoPointLaplacian u = (u 0 - u 1) ^ 2 := by
  simp only [levelZeroEnergy_def, Fin.sum_univ_two, twoPointLaplacian_apply]; norm_num; ring

/-- Positive witness for `IsRegularHarmonicStructure`: the dyadic IFS on `[0, 1]` with boundary
`{0, 1}`, two-point Laplacian `twoPointLaplacian`, and weights `r = (1/2, 1/2)`. -/
theorem isRegularHarmonicStructure_dyadic :
    IsRegularHarmonicStructure Dynamics.dyadicIFS (fun p : Fin 2 ↦ (p : ℝ))
      twoPointLaplacian (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  refine ⟨⟨?_, isDiscreteLaplacian_twoPoint, fun _ ↦ by norm_num, fun u ↦ ?_⟩,
    fun _ ↦ by norm_num⟩
  · intro p q hpq
    fin_cases p <;> fin_cases q <;> first | rfl | norm_num at hpq
  · symm
    refine IsLeast.csInf_eq ⟨?_, ?_⟩
    · let v : ℝ → ℝ := fun x ↦ (1 - x) * u 0 + x * u 1
      refine ⟨v, fun p ↦ by fin_cases p <;> simp [v], ?_⟩
      rw [levelEnergy_one, Fin.sum_univ_two, levelZeroEnergy_twoPoint, levelZeroEnergy_twoPoint,
        levelZeroEnergy_twoPoint]
      norm_num [v, Dynamics.dyadicIFS_apply]; ring
    · rintro e ⟨v, hv, rfl⟩
      rw [levelEnergy_one, Fin.sum_univ_two, levelZeroEnergy_twoPoint, levelZeroEnergy_twoPoint,
        levelZeroEnergy_twoPoint]
      have hv0 : v 0 = u 0 := by simpa using hv 0
      have hv1 : v 1 = u 1 := by simpa using hv 1
      have h00 : Dynamics.dyadicIFS 0 0 = 0 := by norm_num [Dynamics.dyadicIFS_apply]
      have h01 : Dynamics.dyadicIFS 0 1 = 1 / 2 := by norm_num [Dynamics.dyadicIFS_apply]
      have h10 : Dynamics.dyadicIFS 1 0 = 1 / 2 := by norm_num [Dynamics.dyadicIFS_apply]
      have h11 : Dynamics.dyadicIFS 1 1 = 1 := by norm_num [Dynamics.dyadicIFS_apply]
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, h00, h01, h10, h11,
        hv0, hv1]
      nlinarith [sq_nonneg (2 * v (1 / 2) - u 0 - u 1)]

/-- Negative witness for `IsHarmonicStructure`: unit scaling `r = (1, 1)` fails variational
compatibility on `Dynamics.dyadicIFS`. -/
theorem not_isHarmonicStructure_unit_scale :
    ¬ IsHarmonicStructure Dynamics.dyadicIFS (fun p : Fin 2 ↦ (p : ℝ))
      twoPointLaplacian (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  intro h
  have hle := h.levelZeroEnergy_le_levelEnergy_one id
  rw [levelEnergy_one, Fin.sum_univ_two, levelZeroEnergy_twoPoint, levelZeroEnergy_twoPoint,
    levelZeroEnergy_twoPoint] at hle
  norm_num [Dynamics.dyadicIFS_apply] at hle

/-- Negative witness for `IsRegularHarmonicStructure`: unit scaling `r = (1, 1)` is not regular. -/
theorem not_isRegularHarmonicStructure_unit_scale :
    ¬ IsRegularHarmonicStructure Dynamics.dyadicIFS (fun p : Fin 2 ↦ (p : ℝ))
      twoPointLaplacian (fun _ : Fin 2 ↦ (1 : ℝ)) :=
  fun h ↦ not_isHarmonicStructure_unit_scale h.isHarmonicStructure

/-- The spectral exponent of the uniform dyadic harmonic structure (`r = μw = (1/2, 1/2)`) is
`d_S = 1`. -/
theorem spectralExponent_dyadic_eq_one :
    spectralExponent (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 := by
  refine spectralExponent_unique (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (by norm_num) one_pos ?_
  rw [spectralPartitionSum_def, Fin.sum_univ_two]
  have hγ (i : Fin 2) : spectralScaleFactor (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) i = 1 / 2 := by
    rw [spectralScaleFactor_def, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  simp only [hγ, Real.rpow_one]; norm_num

/-- Positive witness for `IsResistanceForm`: the Sobolev space `H¹([0, 1])` with Dirichlet energy
`ℰ(u, v) = ∫₀¹ u'(t) v'(t) dt` satisfies all five Kigami resistance-form axioms (RF1)–(RF5). -/
theorem isResistanceForm_unitIntervalH1 :
    IsResistanceForm unitIntervalH1Submodule unitIntervalH1Energy :=
  ⟨unitIntervalH1_const_mem,
    fun _ hu _ hv ↦ unitIntervalH1Energy_symm hu hv,
    fun _ hu ↦ unitIntervalH1Energy_nonneg hu,
    fun _ hu _ hv _ hw ↦ unitIntervalH1Energy_add_left hu hv hw,
    fun c _ hu _ hv ↦ unitIntervalH1Energy_smul_left c hu hv,
    fun _ hu ↦ unitIntervalH1Energy_eq_zero_iff hu,
    fun _ hs hcauchy ↦ unitIntervalH1_complete hs hcauchy,
    unitIntervalH1_interp,
    unitIntervalH1_finite_resistance,
    fun _ hu ↦ unitIntervalH1_markov hu⟩

/-- Positive witness for `IsSelfSimilarResistanceForm`: the Sobolev space `H¹([0, 1])` with
Dirichlet energy `ℰ(u, v) = ∫₀¹ u'(t) v'(t) dt`, dyadic IFS on `[0, 1]`, and weights
`r = (1/2, 1/2)`. -/
theorem isSelfSimilarResistanceForm_dyadic_H1 :
    IsSelfSimilarResistanceForm dyadicUnitIntervalIFS (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      unitIntervalH1Submodule unitIntervalH1Energy :=
  ⟨isResistanceForm_unitIntervalH1,
    fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ hu i ↦ unitIntervalH1_comp_dyadic_mem hu i,
    fun _ hu _ hv ↦ unitIntervalH1Energy_dyadic_selfSimilar hu hv⟩

/-- Negative witness for `IsResistanceForm`: the identically zero form on `[Nontrivial]` `Fin 2`
violates the kernel = constants axiom (RF1). -/
theorem not_isResistanceForm_zero :
    ¬ IsResistanceForm (⊤ : Submodule ℝ (Fin 2 → ℝ)) (fun _ _ ↦ 0) := by
  intro h
  obtain ⟨c, hc⟩ := (h.eq_zero_iff (u := fun i : Fin 2 ↦ (i : ℝ)) Submodule.mem_top).mp rfl
  have h0 : (0 : ℝ) = c := by simpa using congr_fun hc 0
  have h1 : (1 : ℝ) = c := by simpa using congr_fun hc 1
  linarith

/-- Negative witness for `IsSelfSimilarResistanceForm`: the 2D affine space on `ℝ` with
`ℰ(u, v) = (u 1 - u 0)(v 1 - v 0)` violates Kigami's Markov property (RF5) (clamping `id` leaves
the 2D affine space). -/
theorem not_isSelfSimilarResistanceForm_dyadic_affine :
    ¬ IsSelfSimilarResistanceForm Dynamics.dyadicIFS (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (Submodule.span ℝ ({fun _ : ℝ ↦ (1 : ℝ), id} : Set (ℝ → ℝ)))
      (fun u v ↦ (u 1 - u 0) * (v 1 - v 0)) := by
  intro h
  have hid_mem : (id : ℝ → ℝ) ∈ Submodule.span ℝ ({fun _ : ℝ ↦ (1 : ℝ), id} : Set (ℝ → ℝ)) :=
    Submodule.subset_span (by simp)
  have hclamp := (h.markov hid_mem).1
  rw [Submodule.mem_span_pair] at hclamp
  obtain ⟨a, b, hab⟩ := hclamp
  have h0 := congr_fun hab 0
  have h1 := congr_fun hab 1
  have h2 := congr_fun hab 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq] at h0 h1 h2
  norm_num at h0 h1 h2
  linarith

/-- Negative witness for `IsSelfSimilarResistanceForm`: unit weights `r = (1, 1)` violate
`r i < 1`. -/
theorem not_isSelfSimilarResistanceForm_dyadic_unit :
    ¬ IsSelfSimilarResistanceForm Dynamics.dyadicIFS (fun _ : Fin 2 ↦ (1 : ℝ))
      (Submodule.span ℝ ({fun _ : ℝ ↦ (1 : ℝ), id} : Set (ℝ → ℝ)))
      (fun u v ↦ (u 1 - u 0) * (v 1 - v 0)) :=
  fun h ↦ lt_irrefl (1 : ℝ) (h.scale_lt_one 0)

/-- Negative witness for `IsSelfSimilarResistanceForm`: the genuine `H¹([0, 1])` resistance form
fails self-similarity at unit weights `r = (1, 1)`. -/
theorem not_isSelfSimilarResistanceForm_dyadic_H1_unit :
    ¬ IsSelfSimilarResistanceForm dyadicUnitIntervalIFS (fun _ : Fin 2 ↦ (1 : ℝ))
      unitIntervalH1Submodule unitIntervalH1Energy :=
  fun h ↦ lt_irrefl (1 : ℝ) (h.scale_lt_one 0)

end DyadicHarmonicWitnesses

end PaperLib.Analysis

end
