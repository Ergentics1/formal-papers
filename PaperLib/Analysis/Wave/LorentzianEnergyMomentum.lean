/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Real.Sqrt

/-!
# Lorentzian Wave Energy-Momentum Formalism and Forward Timelike Symbols

This module develops the dimension-polymorphic `(1 + n)`-dimensional Lorentzian wave
energy-momentum tensor, divergence-form multiplier identity, forward time-like symbol positivity
equivalence, and Tataru's nonlinear null condition on `Fin (n + 1) → ℝ`:

1. **Minkowski and Symmetric Dual Lorentzian Metrics**:
   canonical dual Minkowski metric `TauCeti.minkowskiDual`, principal symbol
   `PaperLib.Analysis.Wave.LorentzianEnergyMomentum.principalSymbol`, and cotangent Poisson
   bracket `TauCeti.symbolPoissonBracket`.
2. **Divergence-Form Wave Operator and Energy-Momentum Tensor**:
   divergence and non-divergence second-order operators (`TauCeti.divWaveOp`,
   `TauCeti.nonDivWaveOp`), stress-energy tensor `TauCeti.energyMomentumTensor`, contracted
   energy density `TauCeti.contractedEnergyDensity`, symbol-level energy density
   `TauCeti.energyDensitySymbol`, flux symbol `TauCeti.energyFluxSymbol`, and pointwise
   multiplier identity `TauCeti.two_mul_divWaveOp_mul_dirDeriv_eq`.
3. **Forward Time-Like Symbols and Root Decomposition**:
   quadratic symbol `TauCeti.quadSymbol`, discriminant `TauCeti.quadDiscriminant`, characteristic
   sheet roots `TauCeti.charRootNeg` and `TauCeti.charRootPos`, predicate
   `TauCeti.IsForwardTimelikeSymbol`, root decomposition
   `TauCeti.quadEnergyDensitySymbol_eq_root_decomp`, and positivity equivalence
   `TauCeti.energyDensitySymbol_pos_iff_isForwardTimelikeSymbol`.
4. **Tataru's Nonlinear Null Condition and Witnesses**:
   `TauCeti.HasNonlinearNullCondition`, Minkowski time-like positivity witnesses, spatial and
   space-like counterexamples, and constant vs perturbed null-condition witnesses.

## Main declarations

* `TauCeti.minkowskiDual`, `PaperLib.Analysis.Wave.LorentzianEnergyMomentum.principalSymbol`,
  `TauCeti.symbolPoissonBracket`.
* `TauCeti.divWaveOp`, `TauCeti.nonDivWaveOp`, `TauCeti.divWaveOp_eq_nonDivWaveOp`,
  `TauCeti.energyMomentumTensor`, `TauCeti.contractedEnergyDensity`,
  `TauCeti.energyDensitySymbol`, `TauCeti.contractedEnergyDensity_eq_energyDensitySymbol`,
  `TauCeti.energyFluxSymbol`, `TauCeti.two_mul_divWaveOp_mul_dirDeriv_eq`,
  `TauCeti.div_energyCurrent_eq`.
* `TauCeti.quadSymbol`, `TauCeti.quadDiscriminant`, `TauCeti.charRootNeg`, `TauCeti.charRootPos`,
  `TauCeti.IsForwardTimelikeSymbol`, `TauCeti.quadEnergyDensitySymbol`,
  `TauCeti.quadEnergyDensitySymbol_eq_root_decomp`,
  `TauCeti.quadEnergyDensitySymbol_pos_iff_isForwardTimelikeSymbol`,
  `TauCeti.energyDensitySymbol_pos_iff_isForwardTimelikeSymbol`.
* `TauCeti.HasNonlinearNullCondition`, `TauCeti.hasNonlinearNullCondition_iff_fderiv`.
* `TauCeti.isForwardTimelikeSymbol_minkowskiDual_time`,
  `TauCeti.energyDensitySymbol_minkowskiDual_time`,
  `TauCeti.not_isForwardTimelikeSymbol_zero`, `TauCeti.not_isForwardTimelikeSymbol_spacelike`,
  `TauCeti.hasNonlinearNullCondition_const`, `TauCeti.not_hasNonlinearNullCondition_perturb`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace TauCeti

/-! ### 1. Minkowski Dual Metric, Principal Symbol, and Cotangent Poisson Bracket -/

section Symbols

variable {n : ℕ}

/-- Dual Minkowski metric `m^{αβ}` on `Fin (n + 1)` with signature `(-, +, ..., +)`. -/
def minkowskiDual (n : ℕ) (α β : Fin (n + 1)) : ℝ :=
  if α = 0 ∧ β = 0 then -1 else if α = β then 1 else 0

/-- Definitional unfolding of `TauCeti.minkowskiDual`. -/
theorem minkowskiDual_def (n : ℕ) (α β : Fin (n + 1)) :
    minkowskiDual n α β = if α = 0 ∧ β = 0 then -1 else if α = β then 1 else 0 := rfl

@[simp, grind =]
theorem minkowskiDual_zero_zero : minkowskiDual n 0 0 = -1 := by simp [minkowskiDual]

@[simp, grind =]
theorem minkowskiDual_succ_succ (j : Fin n) : minkowskiDual n j.succ j.succ = 1 := by
  simp [minkowskiDual]

@[simp, grind =]
theorem minkowskiDual_of_ne {α β : Fin (n + 1)} (h : α ≠ β) : minkowskiDual n α β = 0 := by
  have h0 : ¬ (α = 0 ∧ β = 0) := fun ⟨hα, hβ⟩ ↦ h (hα.trans hβ.symm)
  simp [minkowskiDual, h, h0]

/-- Diagonal entry of `minkowskiDual` at a nonzero spatial index equals `1`. -/
theorem minkowskiDual_self_of_ne_zero {α : Fin (n + 1)} (h : α ≠ 0) :
    minkowskiDual n α α = 1 := by simp [minkowskiDual, h]

/-- Symmetry of the dual Minkowski metric. -/
theorem minkowskiDual_symm (α β : Fin (n + 1)) :
    minkowskiDual n α β = minkowskiDual n β α := by simp [minkowskiDual, and_comm, eq_comm]

/-- `minkowskiDual` is its own matrix inverse. -/
theorem minkowskiDual_mul_minkowskiDual (α β : Fin (n + 1)) :
    ∑ γ : Fin (n + 1), minkowskiDual n α γ * minkowskiDual n γ β = if α = β then 1 else 0 := by
  by_cases h : α = β
  · subst h; simp only [↓reduceIte]; rw [Finset.sum_eq_single α]
    · by_cases h0 : α = 0 <;> simp [h0, minkowskiDual_self_of_ne_zero]
    · intro γ _ hγα; simp [minkowskiDual_of_ne hγα.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases hαγ : α = γ
    · subst hαγ; simp [minkowskiDual_of_ne h]
    · simp [minkowskiDual_of_ne hαγ]

/-- Pairing row `0` of `minkowskiDual` with `ξ` returns `-ξ 0`. -/
theorem sum_minkowskiDual_zero_mul (ξ : Fin (n + 1) → ℝ) :
    ∑ α : Fin (n + 1), minkowskiDual n 0 α * ξ α = -ξ 0 := by
  rw [Finset.sum_eq_single 0] <;> simp +contextual [minkowskiDual_of_ne, eq_comm]

private lemma sum_minkowskiDual_zero_succ (ξ' : Fin n → ℝ) :
    ∑ j : Fin n, minkowskiDual n 0 j.succ * ξ' j = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by simp [minkowskiDual_of_ne (Fin.succ_ne_zero j).symm]

private lemma sum_minkowskiDual_succ_succ (ξ' : Fin n → ℝ) :
    ∑ j : Fin n, ∑ k : Fin n, minkowskiDual n j.succ k.succ * ξ' j * ξ' k =
      ∑ j : Fin n, ξ' j ^ 2 := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_eq_single j]
  · simp; ring
  · intro k _ hkj; simp [minkowskiDual_of_ne (Fin.succ_injective _ |>.ne hkj.symm)]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end Symbols

end TauCeti

namespace PaperLib.Analysis.Wave.LorentzianEnergyMomentum

variable {n : ℕ}

/-- Principal symbol `p(x, ξ) = ∑ α β, g^{αβ}(x) ξ_α ξ_β` of a second-order operator with dual
metric coefficients `g`. -/
def principalSymbol (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (x ξ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ α : Fin (n + 1), ∑ β : Fin (n + 1), g x α β * ξ α * ξ β

/-- Definitional unfolding of
`PaperLib.Analysis.Wave.LorentzianEnergyMomentum.principalSymbol`. -/
theorem principalSymbol_def (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (x ξ : Fin (n + 1) → ℝ) :
    principalSymbol g x ξ = ∑ α : Fin (n + 1), ∑ β : Fin (n + 1), g x α β * ξ α * ξ β := rfl

end PaperLib.Analysis.Wave.LorentzianEnergyMomentum

namespace TauCeti

open PaperLib.Analysis.Wave.LorentzianEnergyMomentum (principalSymbol)

section Symbols

variable {n : ℕ}

@[simp, grind =]
theorem principalSymbol_zero_right (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) : principalSymbol g x 0 = 0 := by simp [principalSymbol]

@[simp, grind =]
theorem principalSymbol_smul_right (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) (c : ℝ) (ξ : Fin (n + 1) → ℝ) :
    principalSymbol g x (c • ξ) = c ^ 2 * principalSymbol g x ξ := by
  simp only [principalSymbol, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

@[simp, grind =]
theorem principalSymbol_neg_right (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (x ξ : Fin (n + 1) → ℝ) : principalSymbol g x (-ξ) = principalSymbol g x ξ := by
  simpa using principalSymbol_smul_right g x (-1) ξ

@[simp, grind =]
theorem principalSymbol_minkowskiDual (x ξ : Fin (n + 1) → ℝ) :
    principalSymbol (fun _ ↦ minkowskiDual n) x ξ =
      -(ξ 0) ^ 2 + ∑ j : Fin n, (ξ j.succ) ^ 2 := by
  simp only [principalSymbol, Fin.sum_univ_succ]
  have h0 : ∑ j : Fin n, minkowskiDual n 0 j.succ * ξ 0 * ξ j.succ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [minkowskiDual_of_ne (Fin.succ_ne_zero j).symm]
  have h2 : ∀ i : Fin n, ∑ j : Fin n, minkowskiDual n i.succ j.succ * ξ i.succ * ξ j.succ =
      ξ i.succ ^ 2 := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [minkowskiDual_of_ne ((Fin.succ_injective _).ne hji.symm)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp [h0, h2]; ring

private lemma fderiv_coord_proj (γ δ : Fin (n + 1)) (ξ : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun η : Fin (n + 1) → ℝ ↦ η δ) ξ (Pi.single γ 1) = if δ = γ then 1 else 0 := by
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) δ) ξ _ = _
  rw [ContinuousLinearMap.fderiv]; simp [Pi.single_apply]

private lemma fderiv_fun_sum_apply {ι : Type*} [Fintype ι] (f : ι → (Fin (n + 1) → ℝ) → ℝ)
    {x v : Fin (n + 1) → ℝ} (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    fderiv ℝ (fun y ↦ ∑ i : ι, f i y) x v = ∑ i : ι, fderiv ℝ (f i) x v := by
  rw [(HasFDerivAt.fun_sum fun i _ ↦ (hf i).hasFDerivAt).fderiv, sum_apply]

private lemma fderiv_fun_mul_apply (f g : (Fin (n + 1) → ℝ) → ℝ) {x v : Fin (n + 1) → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]; ring

private lemma fderiv_fun_sub_apply (f g : (Fin (n + 1) → ℝ) → ℝ) {x v : Fin (n + 1) → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ f y - g y) x v = fderiv ℝ f x v - fderiv ℝ g x v := by
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, sub_apply]

private lemma sum_mul_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) :
    (∑ i : ι, a i) * (∑ j : κ, b j) = ∑ i : ι, ∑ j : κ, a i * b j := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _

/-- Frequency partial derivative of `principalSymbol g` for symmetric `g x`. -/
theorem fderiv_principalSymbol_right {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {x : Fin (n + 1) → ℝ} (hgSym : ∀ α β, g x α β = g x β α)
    (ξ : Fin (n + 1) → ℝ) (γ : Fin (n + 1)) :
    fderiv ℝ (principalSymbol g x) ξ (Pi.single γ 1) = 2 * ∑ β : Fin (n + 1), g x γ β * ξ β := by
  have hterm : ∀ α β, DifferentiableAt ℝ (fun η : Fin (n + 1) → ℝ ↦ g x α β * η α * η β) ξ :=
    fun α β ↦ ((differentiableAt_const _).mul (differentiableAt_apply α ξ)).mul
      (differentiableAt_apply β ξ)
  change fderiv ℝ (fun η ↦ ∑ α, ∑ β, g x α β * η α * η β) ξ _ = _
  rw [fderiv_fun_sum_apply _ (fun α ↦ DifferentiableAt.fun_sum fun β _ ↦ hterm α β)]
  have hinner : ∀ α, fderiv ℝ (fun η ↦ ∑ β, g x α β * η α * η β) ξ (Pi.single γ 1) =
      ∑ β, (g x α β * (if α = γ then 1 else 0) * ξ β +
        g x α β * ξ α * (if β = γ then 1 else 0)) := fun α ↦ by
    rw [fderiv_fun_sum_apply (fun β η ↦ g x α β * η α * η β) (fun β ↦ hterm α β)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [fderiv_fun_mul_apply (fun η ↦ g x α β * η α) (fun η ↦ η β)
        ((differentiableAt_const _).mul (differentiableAt_apply α ξ)) (differentiableAt_apply β ξ),
      fderiv_const_mul (differentiableAt_apply α ξ), smul_apply, smul_eq_mul,
      fderiv_coord_proj, fderiv_coord_proj]
  simp_rw [hinner, Finset.sum_add_distrib]
  have s1 : ∑ α, ∑ β, g x α β * (if α = γ then 1 else 0) * ξ β = ∑ β, g x γ β * ξ β := by
    rw [Finset.sum_eq_single γ] <;> simp +contextual
  have s2 : ∑ α, ∑ β, g x α β * ξ α * (if β = γ then 1 else 0) = ∑ β, g x γ β * ξ β :=
    Finset.sum_congr rfl fun α _ ↦ by
      rw [Finset.sum_eq_single γ] <;> simp +contextual [hgSym α γ]
  rw [s1, s2, two_mul]

/-- Spatial partial derivative of `principalSymbol g`. -/
theorem fderiv_principalSymbol_left {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {x : Fin (n + 1) → ℝ} (hg : ∀ α β, DifferentiableAt ℝ (fun y ↦ g y α β) x)
    (ξ : Fin (n + 1) → ℝ) (γ : Fin (n + 1)) :
    fderiv ℝ (fun y ↦ principalSymbol g y ξ) x (Pi.single γ 1) =
      ∑ α, ∑ β, fderiv ℝ (fun y ↦ g y α β) x (Pi.single γ 1) * ξ α * ξ β := by
  have hterm : ∀ α β, DifferentiableAt ℝ (fun y ↦ g y α β * ξ α * ξ β) x :=
    fun α β ↦ ((hg α β).mul_const _).mul_const _
  simp only [principalSymbol]
  rw [fderiv_fun_sum_apply _ (fun α ↦ DifferentiableAt.fun_sum fun β _ ↦ hterm α β)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [fderiv_fun_sum_apply _ (fun β ↦ hterm α β)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [fderiv_mul_const ((hg α β).mul_const _), fderiv_mul_const (hg α β), smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]; ring

/-- Canonical cotangent Poisson bracket `{p, q}(x, ξ) = ∑ γ, (p_{ξ_γ} q_{x_γ} - p_{x_γ} q_{ξ_γ})`
for phase-space symbols `p, q : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ`. -/
def symbolPoissonBracket (p q : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (x ξ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ γ : Fin (n + 1),
    (fderiv ℝ (p x) ξ (Pi.single γ 1) * fderiv ℝ (fun y ↦ q y ξ) x (Pi.single γ 1) -
     fderiv ℝ (fun y ↦ p y ξ) x (Pi.single γ 1) * fderiv ℝ (q x) ξ (Pi.single γ 1))

/-- Definitional unfolding of `TauCeti.symbolPoissonBracket`. -/
theorem symbolPoissonBracket_def (p q : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (x ξ : Fin (n + 1) → ℝ) :
    symbolPoissonBracket p q x ξ = ∑ γ : Fin (n + 1),
      (fderiv ℝ (p x) ξ (Pi.single γ 1) * fderiv ℝ (fun y ↦ q y ξ) x (Pi.single γ 1) -
       fderiv ℝ (fun y ↦ p y ξ) x (Pi.single γ 1) * fderiv ℝ (q x) ξ (Pi.single γ 1)) := rfl

/-- Skew-symmetry of the cotangent Poisson bracket. -/
theorem symbolPoissonBracket_skew (p q : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (x ξ : Fin (n + 1) → ℝ) : symbolPoissonBracket p q x ξ = -symbolPoissonBracket q p x ξ := by
  simp only [symbolPoissonBracket, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun γ _ ↦ by ring

@[simp, grind =]
theorem symbolPoissonBracket_self (p : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (x ξ : Fin (n + 1) → ℝ) : symbolPoissonBracket p p x ξ = 0 := by
  simp [symbolPoissonBracket, mul_comm]

@[simp, grind =]
theorem symbolPoissonBracket_zero_left (q : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (x ξ : Fin (n + 1) → ℝ) : symbolPoissonBracket 0 q x ξ = 0 := by simp [symbolPoissonBracket]

@[simp, grind =]
theorem symbolPoissonBracket_zero_right (p : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (x ξ : Fin (n + 1) → ℝ) : symbolPoissonBracket p 0 x ξ = 0 := by simp [symbolPoissonBracket]

private lemma fderiv_linearSymbol_right (X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (x ξ : Fin (n + 1) → ℝ) (γ : Fin (n + 1)) :
    fderiv ℝ (fun η ↦ ∑ δ : Fin (n + 1), X x δ * η δ) ξ (Pi.single γ 1) = X x γ := by
  rw [fderiv_fun_sum_apply (fun δ η ↦ X x δ * η δ)
    (fun δ ↦ (differentiableAt_const _).mul (differentiableAt_apply δ ξ))]
  have h1 : ∑ δ, fderiv ℝ (fun η ↦ X x δ * η δ) ξ (Pi.single γ 1) =
      ∑ δ, (if δ = γ then X x δ else 0) := Finset.sum_congr rfl fun δ _ ↦ by
    rw [fderiv_fun_mul_apply (fun _ ↦ X x δ) (fun η ↦ η δ) (differentiableAt_const _)
        (differentiableAt_apply δ ξ),
      fderiv_const_apply, zero_apply, zero_mul, zero_add, fderiv_coord_proj]
    split_ifs <;> ring
  rw [h1]; simp

private lemma fderiv_linearSymbol_left {X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {x : Fin (n + 1) → ℝ} (hX : ∀ δ, DifferentiableAt ℝ (fun y ↦ X y δ) x)
    (ξ : Fin (n + 1) → ℝ) (γ : Fin (n + 1)) :
    fderiv ℝ (fun y ↦ ∑ δ : Fin (n + 1), X y δ * ξ δ) x (Pi.single γ 1) =
      ∑ δ, fderiv ℝ (fun y ↦ X y δ) x (Pi.single γ 1) * ξ δ := by
  rw [fderiv_fun_sum_apply (fun δ y ↦ X y δ * ξ δ) (fun δ ↦ (hX δ).mul_const _)]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [fderiv_mul_const (hX δ), smul_apply, smul_eq_mul, mul_comm]

/-- Poisson bracket of `principalSymbol g` with a linear vector-field symbol `∑ δ, X y δ * ξ δ`. -/
theorem symbolPoissonBracket_principalSymbol_linear
    {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {x : Fin (n + 1) → ℝ}
    (hgSym : ∀ α β, g x α β = g x β α) (hg : ∀ α β, DifferentiableAt ℝ (fun y ↦ g y α β) x)
    (hX : ∀ δ, DifferentiableAt ℝ (fun y ↦ X y δ) x) (ξ : Fin (n + 1) → ℝ) :
    symbolPoissonBracket (principalSymbol g) (fun y η ↦ ∑ δ, X y δ * η δ) x ξ =
      2 * ∑ γ, ∑ β, ∑ δ, g x γ β * fderiv ℝ (fun y ↦ X y δ) x (Pi.single γ 1) * ξ β * ξ δ -
      ∑ γ, ∑ α, ∑ β, X x γ * fderiv ℝ (fun y ↦ g y α β) x (Pi.single γ 1) * ξ α * ξ β := by
  simp only [symbolPoissonBracket, Finset.sum_sub_distrib,
    fderiv_principalSymbol_right hgSym, fderiv_principalSymbol_left hg,
    fderiv_linearSymbol_right, fderiv_linearSymbol_left hX]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [mul_assoc, sum_mul_sum]; refine congrArg (2 * ·) ?_
    exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  · refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ ↦ by ring

end Symbols

/-! ### 2. Divergence Wave Operator, Energy-Momentum Tensor, and Multiplier Identity -/

section EnergyMomentum

variable {n : ℕ}

/-- Divergence-form second-order wave operator
`P v(x) = ∑ α, ∂_α (∑ β, g^{αβ} ∂_β v)(x) - ∑ γ, A^γ(x) ∂_γ v(x)`. -/
def divWaveOp (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (A : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (v : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ α, fderiv ℝ (fun y ↦ ∑ β, g y α β * fderiv ℝ v y (Pi.single β 1)) x (Pi.single α 1) -
    ∑ γ, A x γ * fderiv ℝ v x (Pi.single γ 1)

/-- Non-divergence-form second-order wave operator
`∑ α β, g^{αβ}(x) ∂_α ∂_β v(x) + ∑ γ, B^γ(x) ∂_γ v(x)`. -/
def nonDivWaveOp (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (B : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (v : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ α, ∑ β, g x α β * fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single β 1)) x (Pi.single α 1) +
    ∑ γ, B x γ * fderiv ℝ v x (Pi.single γ 1)

/-- Definitional unfolding of `TauCeti.divWaveOp`. -/
theorem divWaveOp_def (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (A : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (v : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    divWaveOp g A v x =
      ∑ α, fderiv ℝ (fun y ↦ ∑ β, g y α β * fderiv ℝ v y (Pi.single β 1)) x (Pi.single α 1) -
        ∑ γ, A x γ * fderiv ℝ v x (Pi.single γ 1) := rfl

/-- Definitional unfolding of `TauCeti.nonDivWaveOp`. -/
theorem nonDivWaveOp_def (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (B : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (v : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    nonDivWaveOp g B v x =
      ∑ α, ∑ β, g x α β * fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single β 1)) x (Pi.single α 1) +
        ∑ γ, B x γ * fderiv ℝ v x (Pi.single γ 1) := rfl

/-- Evaluating `divWaveOp` on any constant function yields `0`. -/
theorem divWaveOp_const (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (A : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (c : ℝ) (x : Fin (n + 1) → ℝ) :
    divWaveOp g A (fun _ ↦ c) x = 0 := by
  have hd : ∀ y, fderiv ℝ (fun _ : Fin (n + 1) → ℝ ↦ c) y = 0 := fun y ↦ fderiv_const_apply c
  simp [divWaveOp, hd]

/-- Evaluating `nonDivWaveOp` on any constant function yields `0`. -/
theorem nonDivWaveOp_const (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (B : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (c : ℝ) (x : Fin (n + 1) → ℝ) :
    nonDivWaveOp g B (fun _ ↦ c) x = 0 := by
  have hd : ∀ y, fderiv ℝ (fun _ : Fin (n + 1) → ℝ ↦ c) y = 0 := fun y ↦ fderiv_const_apply c
  simp [nonDivWaveOp, hd]

/-- Expansion of `divWaveOp` into `nonDivWaveOp` with drift `B^β = ∑ α, ∂_α g^{αβ} - A^β`. -/
theorem divWaveOp_eq_nonDivWaveOp {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {A : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {v : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ}
    (hg : ∀ α β, DifferentiableAt ℝ (fun y ↦ g y α β) x)
    (hv : ∀ β, DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y (Pi.single β 1)) x) :
    divWaveOp g A v x = nonDivWaveOp g
      (fun y β ↦ (∑ α : Fin (n + 1), fderiv ℝ (fun z ↦ g z α β) y (Pi.single α 1)) - A y β)
      v x := by
  simp only [divWaveOp, nonDivWaveOp]
  have hsum : ∑ α, fderiv ℝ (fun y ↦ ∑ β, g y α β * fderiv ℝ v y (Pi.single β 1)) x
      (Pi.single α 1) = ∑ α, ∑ β,
        (g x α β * fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single β 1)) x (Pi.single α 1) +
         fderiv ℝ (fun y ↦ g y α β) x (Pi.single α 1) * fderiv ℝ v x (Pi.single β 1)) :=
    Finset.sum_congr rfl fun α _ ↦ by
      rw [fderiv_fun_sum_apply (fun β y ↦ g y α β * fderiv ℝ v y (Pi.single β 1))
        (fun β ↦ (hg α β).mul (hv β))]
      exact Finset.sum_congr rfl fun β _ ↦ by
        rw [fderiv_fun_mul_apply (fun y ↦ g y α β) (fun y ↦ fderiv ℝ v y (Pi.single β 1))
          (hg α β) (hv β)]; ring
  rw [hsum]; simp only [Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun α β ↦ fderiv ℝ (fun y ↦ g y α β) x (Pi.single α 1) * fderiv ℝ v x (Pi.single β 1))]
  ring

/-- Stress-energy-momentum tensor
`Q_{αβ}(v) = ∂_α v * ∂_β v - (1 / 2) * g_{αβ} * (∑ γ δ, g^{γδ} ∂_γ v ∂_δ v)`. -/
def energyMomentumTensor (g gInv : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (v : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) (α β : Fin (n + 1)) : ℝ :=
  fderiv ℝ v x (Pi.single α 1) * fderiv ℝ v x (Pi.single β 1) -
    (1 / 2 : ℝ) * gInv x α β * principalSymbol g x (fun γ ↦ fderiv ℝ v x (Pi.single γ 1))

/-- Definitional unfolding of `TauCeti.energyMomentumTensor`. -/
theorem energyMomentumTensor_def (g gInv : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (v : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) (α β : Fin (n + 1)) :
    energyMomentumTensor g gInv v x α β =
      fderiv ℝ v x (Pi.single α 1) * fderiv ℝ v x (Pi.single β 1) -
        (1 / 2 : ℝ) * gInv x α β *
          principalSymbol g x (fun γ ↦ fderiv ℝ v x (Pi.single γ 1)) := rfl

/-- Evaluating `energyMomentumTensor` on any constant function yields `0`. -/
theorem energyMomentumTensor_const (g gInv : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (c : ℝ) (x : Fin (n + 1) → ℝ) (α β : Fin (n + 1)) :
    energyMomentumTensor g gInv (fun _ ↦ c) x α β = 0 := by
  have hd : fderiv ℝ (fun _ : Fin (n + 1) → ℝ ↦ c) x = 0 := fderiv_const_apply c
  simp [energyMomentumTensor, hd, principalSymbol]

/-- Symmetry of the energy-momentum tensor when the metric `gInv x` is symmetric. -/
theorem energyMomentumTensor_symm {g gInv : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {v : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ} {α β : Fin (n + 1)}
    (hgInvSym : gInv x α β = gInv x β α) :
    energyMomentumTensor g gInv v x α β = energyMomentumTensor g gInv v x β α := by
  simp only [energyMomentumTensor, hgInvSym]; ring

/-- Contracted energy density `-2 * ∑ α β, g^{0α}(x) X^β(x) Q_{αβ}(v)(x)` on constant-time
slices `{x_0 = const}`. -/
def contractedEnergyDensity (g gInv : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (v : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  -2 * ∑ α, ∑ β, g x 0 α * X x β * energyMomentumTensor g gInv v x α β

/-- Definitional unfolding of `TauCeti.contractedEnergyDensity`. -/
theorem contractedEnergyDensity_def (g gInv : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (v : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    contractedEnergyDensity g gInv X v x =
      -2 * ∑ α, ∑ β, g x 0 α * X x β * energyMomentumTensor g gInv v x α β := rfl

/-- Symbol-level energy density
`e_X(x, ξ) = p(x, ξ) X^0(x) - 2 (∑ α, g^{0α}(x) ξ_α) (∑ β, X^β(x) ξ_β)`. -/
def energyDensitySymbol (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (x ξ : Fin (n + 1) → ℝ) : ℝ :=
  principalSymbol g x ξ * X x 0 - 2 * (∑ α, g x 0 α * ξ α) * (∑ β, X x β * ξ β)

/-- Definitional unfolding of `TauCeti.energyDensitySymbol`. -/
theorem energyDensitySymbol_def (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (x ξ : Fin (n + 1) → ℝ) :
    energyDensitySymbol g X x ξ =
      principalSymbol g x ξ * X x 0 - 2 * (∑ α, g x 0 α * ξ α) * (∑ β, X x β * ξ β) := rfl

@[simp, grind =]
theorem energyDensitySymbol_zero_right (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) :
    energyDensitySymbol g X x 0 = 0 := by simp [energyDensitySymbol]

@[simp, grind =]
theorem energyDensitySymbol_smul_right (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) (c : ℝ)
    (ξ : Fin (n + 1) → ℝ) :
    energyDensitySymbol g X x (c • ξ) = c ^ 2 * energyDensitySymbol g X x ξ := by
  simp only [energyDensitySymbol, principalSymbol_smul_right, Pi.smul_apply, smul_eq_mul]
  have s1 : ∑ α, g x 0 α * (c * ξ α) = c * ∑ α, g x 0 α * ξ α := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  have s2 : ∑ β, X x β * (c * ξ β) = c * ∑ β, X x β * ξ β := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [s1, s2]; ring

private lemma contracted_current_component
    {g gInv : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {v : (Fin (n + 1) → ℝ) → ℝ}
    {y : Fin (n + 1) → ℝ} {α : Fin (n + 1)}
    (hgInv : ∀ δ, ∑ β : Fin (n + 1), g y α β * gInv y β δ = if α = δ then 1 else 0) :
    2 * ∑ β, ∑ δ, g y α β * X y δ * energyMomentumTensor g gInv v y β δ =
      2 * (∑ β, g y α β * fderiv ℝ v y (Pi.single β 1)) *
          (∑ δ, X y δ * fderiv ℝ v y (Pi.single δ 1)) -
        X y α * principalSymbol g y (fun γ ↦ fderiv ℝ v y (Pi.single γ 1)) := by
  set dv : Fin (n + 1) → ℝ := fun γ ↦ fderiv ℝ v y (Pi.single γ 1)
  simp only [energyMomentumTensor, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ β, ∑ δ, g y α β * X y δ * (dv β * dv δ) =
      (∑ β, g y α β * dv β) * (∑ δ, X y δ * dv δ) := by
    rw [sum_mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  have h2 : ∑ β, ∑ δ, g y α β * X y δ * ((1 / 2 : ℝ) * gInv y β δ * principalSymbol g y dv) =
      (1 / 2 : ℝ) * X y α * principalSymbol g y dv := by
    rw [Finset.sum_comm]
    have hi : ∀ δ, ∑ β, g y α β * X y δ * ((1 / 2 : ℝ) * gInv y β δ * principalSymbol g y dv) =
        (if α = δ then 1 else 0) * ((1 / 2 : ℝ) * X y δ * principalSymbol g y dv) := fun δ ↦ by
      rw [← hgInv δ, Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by ring
    simp_rw [hi]; rw [Finset.sum_eq_single α] <;> simp +contextual [eq_comm]
  rw [h1, h2]; ring

/-- Equality between the contracted energy-momentum density and `energyDensitySymbol` whenever
`gInv x` is a right inverse of `g x` on row `0`. -/
theorem contractedEnergyDensity_eq_energyDensitySymbol
    {g gInv : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {v : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ}
    (hgInv : ∀ δ, ∑ α : Fin (n + 1),
      g x 0 α * gInv x α δ = if (0 : Fin (n + 1)) = δ then 1 else 0) :
    contractedEnergyDensity g gInv X v x =
      energyDensitySymbol g X x (fun γ ↦ fderiv ℝ v x (Pi.single γ 1)) := by
  have h := contracted_current_component (g := g) (gInv := gInv) (X := X) (v := v)
    (y := x) (α := 0) hgInv
  simp only [contractedEnergyDensity, energyDensitySymbol]
  rw [show -2 * ∑ α, ∑ β, g x 0 α * X x β * energyMomentumTensor g gInv v x α β =
      -(2 * ∑ α, ∑ β, g x 0 α * X x β * energyMomentumTensor g gInv v x α β) by ring, h]
  ring

/-- Energy flux symbol `c_X(x, ξ) = {p, X^γ ξ_γ} - (∂_γ X^γ) p + 2 (A^γ ξ_γ)(X^δ ξ_δ)`. -/
def energyFluxSymbol (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (A X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (x ξ : Fin (n + 1) → ℝ) : ℝ :=
  symbolPoissonBracket (principalSymbol g) (fun y η ↦ ∑ δ, X y δ * η δ) x ξ -
    (∑ γ, fderiv ℝ (fun y ↦ X y γ) x (Pi.single γ 1)) * principalSymbol g x ξ +
    2 * (∑ γ, A x γ * ξ γ) * (∑ δ, X x δ * ξ δ)

/-- Definitional unfolding of `TauCeti.energyFluxSymbol`. -/
theorem energyFluxSymbol_def (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (A X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (x ξ : Fin (n + 1) → ℝ) :
    energyFluxSymbol g A X x ξ =
      symbolPoissonBracket (principalSymbol g) (fun y η ↦ ∑ δ, X y δ * η δ) x ξ -
        (∑ γ, fderiv ℝ (fun y ↦ X y γ) x (Pi.single γ 1)) * principalSymbol g x ξ +
        2 * (∑ γ, A x γ * ξ γ) * (∑ δ, X x δ * ξ δ) := rfl

/-- Expanded pointwise formula for `energyFluxSymbol` for symmetric differentiable `g` and `X`. -/
theorem energyFluxSymbol_eq {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {A X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {x : Fin (n + 1) → ℝ}
    (hgSym : ∀ α β, g x α β = g x β α) (hg : ∀ α β, DifferentiableAt ℝ (fun y ↦ g y α β) x)
    (hX : ∀ δ, DifferentiableAt ℝ (fun y ↦ X y δ) x) (ξ : Fin (n + 1) → ℝ) :
    energyFluxSymbol g A X x ξ =
      2 * ∑ γ, ∑ β, ∑ δ, g x γ β * fderiv ℝ (fun y ↦ X y δ) x (Pi.single γ 1) * ξ β * ξ δ -
      ∑ γ, ∑ α, ∑ β, X x γ * fderiv ℝ (fun y ↦ g y α β) x (Pi.single γ 1) * ξ α * ξ β -
      (∑ γ, fderiv ℝ (fun y ↦ X y γ) x (Pi.single γ 1)) * principalSymbol g x ξ +
      2 * (∑ γ, A x γ * ξ γ) * (∑ δ, X x δ * ξ δ) := by
  rw [energyFluxSymbol, symbolPoissonBracket_principalSymbol_linear hgSym hg hX]

private lemma differentiableAt_fderiv_coord {v : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ}
    (hv : ContDiffAt ℝ 2 v x) (γ : Fin (n + 1)) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y (Pi.single γ 1)) x :=
  ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

private lemma fderiv_snd_symm_coord {v : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ}
    (hv : ContDiffAt ℝ 2 v x) (α β : Fin (n + 1)) :
    fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single β 1)) x (Pi.single α 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single α 1)) x (Pi.single β 1) := by
  have hdf : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x :=
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [(hdf.clm_apply (hasFDerivAt_const (Pi.single β (1 : ℝ)) x)).fderiv,
    (hdf.clm_apply (hasFDerivAt_const (Pi.single α (1 : ℝ)) x)).fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hv.isSymmSndFDerivAt (by norm_num)).eq (Pi.single α 1) (Pi.single β 1)

private lemma deriv_principalSymbol_v {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {v : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ} (hv : ContDiffAt ℝ 2 v x)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ g y μ ν) x) (hgSym : ∀ μ ν, g x μ ν = g x ν μ)
    (α : Fin (n + 1)) :
    fderiv ℝ (fun y ↦ principalSymbol g y (fun γ ↦ fderiv ℝ v y (Pi.single γ 1))) x
        (Pi.single α 1) =
      ∑ μ, ∑ ν, fderiv ℝ (fun y ↦ g y μ ν) x (Pi.single α 1) *
          fderiv ℝ v x (Pi.single μ 1) * fderiv ℝ v x (Pi.single ν 1) +
      2 * ∑ μ, ∑ ν, g x μ ν * fderiv ℝ v x (Pi.single μ 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single ν 1)) x (Pi.single α 1) := by
  have hdv := differentiableAt_fderiv_coord hv
  have hterm : ∀ μ ν, DifferentiableAt ℝ (fun y ↦
      g y μ ν * fderiv ℝ v y (Pi.single μ 1) * fderiv ℝ v y (Pi.single ν 1)) x := fun μ ν ↦
    ((hg μ ν).mul (hdv μ)).mul (hdv ν)
  simp only [principalSymbol]
  rw [fderiv_fun_sum_apply _ (fun μ ↦ DifferentiableAt.fun_sum fun ν _ ↦ hterm μ ν)]
  have hinner : ∀ μ, fderiv ℝ (fun y ↦ ∑ ν,
        g y μ ν * fderiv ℝ v y (Pi.single μ 1) * fderiv ℝ v y (Pi.single ν 1)) x (Pi.single α 1) =
      ∑ ν, (fderiv ℝ (fun y ↦ g y μ ν) x (Pi.single α 1) *
        fderiv ℝ v x (Pi.single μ 1) * fderiv ℝ v x (Pi.single ν 1) +
        (g x μ ν * fderiv ℝ v x (Pi.single μ 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single ν 1)) x (Pi.single α 1) +
         g x μ ν * fderiv ℝ v x (Pi.single ν 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single μ 1)) x (Pi.single α 1))) := fun μ ↦ by
    rw [fderiv_fun_sum_apply (fun ν y ↦
        g y μ ν * fderiv ℝ v y (Pi.single μ 1) * fderiv ℝ v y (Pi.single ν 1)) (fun ν ↦ hterm μ ν)]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [fderiv_fun_mul_apply (fun y ↦ g y μ ν * fderiv ℝ v y (Pi.single μ 1))
          (fun y ↦ fderiv ℝ v y (Pi.single ν 1)) ((hg μ ν).mul (hdv μ)) (hdv ν),
        fderiv_fun_mul_apply (fun y ↦ g y μ ν) (fun y ↦ fderiv ℝ v y (Pi.single μ 1))
          (hg μ ν) (hdv μ)]; ring
  simp_rw [hinner, Finset.sum_add_distrib]
  have hswap : ∑ μ, ∑ ν, g x μ ν * fderiv ℝ v x (Pi.single ν 1) *
        fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single μ 1)) x (Pi.single α 1) =
      ∑ μ, ∑ ν, g x μ ν * fderiv ℝ v x (Pi.single μ 1) *
        fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single ν 1)) x (Pi.single α 1) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ by rw [hgSym μ ν]
  rw [hswap]; ring

private lemma div_energyCurrent_component_fderiv
    {g gInv : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {v : (Fin (n + 1) → ℝ) → ℝ}
    {x : Fin (n + 1) → ℝ} (hv : ContDiffAt ℝ 2 v x)
    (hg : ∀ α β, DifferentiableAt ℝ (fun y ↦ g y α β) x)
    (hX : ∀ δ, DifferentiableAt ℝ (fun y ↦ X y δ) x)
    (hgInv : ∀ᶠ y in 𝓝 x, ∀ α δ, ∑ β, g y α β * gInv y β δ = if α = δ then 1 else 0)
    (α : Fin (n + 1)) :
    fderiv ℝ (fun y ↦ 2 * ∑ β, ∑ δ,
        g y α β * X y δ * energyMomentumTensor g gInv v y β δ) x (Pi.single α 1) =
      2 * (fderiv ℝ (fun y ↦ ∑ β, g y α β * fderiv ℝ v y (Pi.single β 1)) x (Pi.single α 1) *
            (∑ δ, X x δ * fderiv ℝ v x (Pi.single δ 1)) +
          (∑ β, g x α β * fderiv ℝ v x (Pi.single β 1)) * ∑ δ,
            (fderiv ℝ (fun y ↦ X y δ) x (Pi.single α 1) * fderiv ℝ v x (Pi.single δ 1) +
              X x δ * fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single δ 1)) x (Pi.single α 1))) -
        (fderiv ℝ (fun y ↦ X y α) x (Pi.single α 1) *
            principalSymbol g x (fun γ ↦ fderiv ℝ v x (Pi.single γ 1)) +
          X x α * fderiv ℝ (fun y ↦ principalSymbol g y (fun γ ↦ fderiv ℝ v y (Pi.single γ 1)))
            x (Pi.single α 1)) := by
  have hdv := differentiableAt_fderiv_coord hv
  have hfg : DifferentiableAt ℝ (fun y ↦ ∑ β, g y α β * fderiv ℝ v y (Pi.single β 1)) x :=
    DifferentiableAt.fun_sum fun β _ ↦ (hg α β).mul (hdv β)
  have hXv : DifferentiableAt ℝ (fun y ↦ ∑ δ, X y δ * fderiv ℝ v y (Pi.single δ 1)) x :=
    DifferentiableAt.fun_sum fun δ _ ↦ (hX δ).mul (hdv δ)
  have hpv : DifferentiableAt ℝ
      (fun y ↦ principalSymbol g y (fun γ ↦ fderiv ℝ v y (Pi.single γ 1))) x :=
    DifferentiableAt.fun_sum fun μ _ ↦ DifferentiableAt.fun_sum fun ν _ ↦
      ((hg μ ν).mul (hdv μ)).mul (hdv ν)
  have hev : (fun y ↦ 2 * ∑ β, ∑ δ, g y α β * X y δ * energyMomentumTensor g gInv v y β δ) =ᶠ[𝓝 x]
      (fun y ↦ 2 * (∑ β, g y α β * fderiv ℝ v y (Pi.single β 1)) *
          (∑ δ, X y δ * fderiv ℝ v y (Pi.single δ 1)) -
        X y α * principalSymbol g y (fun γ ↦ fderiv ℝ v y (Pi.single γ 1))) :=
    hgInv.mono fun y hy ↦ contracted_current_component (hy α)
  have hXv_d : fderiv ℝ (fun y ↦ ∑ δ, X y δ * fderiv ℝ v y (Pi.single δ 1)) x (Pi.single α 1) =
      ∑ δ, (fderiv ℝ (fun y ↦ X y δ) x (Pi.single α 1) * fderiv ℝ v x (Pi.single δ 1) +
        X x δ * fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single δ 1)) x (Pi.single α 1)) := by
    rw [fderiv_fun_sum_apply (fun δ y ↦ X y δ * fderiv ℝ v y (Pi.single δ 1))
      (fun δ ↦ (hX δ).mul (hdv δ))]
    exact Finset.sum_congr rfl fun δ _ ↦
      fderiv_fun_mul_apply (fun y ↦ X y δ) (fun y ↦ fderiv ℝ v y (Pi.single δ 1)) (hX δ) (hdv δ)
  rw [hev.fderiv_eq, fderiv_fun_sub_apply
      (fun y ↦ 2 * (∑ β, g y α β * fderiv ℝ v y (Pi.single β 1)) *
        (∑ δ, X y δ * fderiv ℝ v y (Pi.single δ 1)))
      (fun y ↦ X y α * principalSymbol g y (fun γ ↦ fderiv ℝ v y (Pi.single γ 1)))
      (((differentiableAt_const 2).mul hfg).mul hXv) ((hX α).mul hpv),
    fderiv_fun_mul_apply (fun y ↦ 2 * ∑ β, g y α β * fderiv ℝ v y (Pi.single β 1))
      (fun y ↦ ∑ δ, X y δ * fderiv ℝ v y (Pi.single δ 1)) ((differentiableAt_const 2).mul hfg) hXv,
    fderiv_const_mul hfg, smul_apply, smul_eq_mul, fderiv_fun_mul_apply (fun y ↦ X y α)
      (fun y ↦ principalSymbol g y (fun γ ↦ fderiv ℝ v y (Pi.single γ 1))) (hX α) hpv, hXv_d]
  ring

/-- Pointwise divergence / multiplier identity for the divergence-form wave operator:
`2 * (P v)(x) * (X v)(x) = -c_X(x, ∇v(x)) + ∑ α, ∂_α (2 ∑ β δ, g^{αβ} X^δ Q_{βδ}(v))(x)`. -/
theorem two_mul_divWaveOp_mul_dirDeriv_eq
    {g gInv : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {A X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {v : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ}
    (hv : ContDiffAt ℝ 2 v x) (hg : ∀ α β, DifferentiableAt ℝ (fun y ↦ g y α β) x)
    (hX : ∀ δ, DifferentiableAt ℝ (fun y ↦ X y δ) x) (hgSym : ∀ α β, g x α β = g x β α)
    (hgInv : ∀ᶠ y in 𝓝 x, ∀ α δ, ∑ β, g y α β * gInv y β δ = if α = δ then 1 else 0) :
    2 * divWaveOp g A v x * (∑ δ, X x δ * fderiv ℝ v x (Pi.single δ 1)) =
      -energyFluxSymbol g A X x (fun α ↦ fderiv ℝ v x (Pi.single α 1)) +
        ∑ α, fderiv ℝ (fun y ↦ 2 * ∑ β, ∑ δ,
            g y α β * X y δ * energyMomentumTensor g gInv v y β δ) x (Pi.single α 1) := by
  set dv : Fin (n + 1) → ℝ := fun γ ↦ fderiv ℝ v x (Pi.single γ 1)
  set ddv : Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun α δ ↦ fderiv ℝ (fun y ↦ fderiv ℝ v y (Pi.single δ 1)) x (Pi.single α 1)
  have hcancel : ∑ α, 2 * ((∑ β, g x α β * dv β) * ∑ δ, X x δ * ddv α δ) =
      ∑ α, X x α * (2 * ∑ μ, ∑ ν, g x μ ν * dv μ * ddv α ν) := by
    have hL : ∑ α, 2 * ((∑ β, g x α β * dv β) * ∑ δ, X x δ * ddv α δ) =
        2 * ∑ α, ∑ β, ∑ δ, X x δ * g x α β * dv β * ddv α δ := by
      rw [← Finset.mul_sum]; refine congrArg (2 * ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
      rw [sum_mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
    have hR : ∑ δ, X x δ * (2 * ∑ μ, ∑ ν, g x μ ν * dv μ * ddv δ ν) =
        2 * ∑ α, ∑ β, ∑ δ, X x δ * g x α β * dv β * ddv α δ := by
      have s0 : ∑ δ, X x δ * (2 * ∑ μ, ∑ ν, g x μ ν * dv μ * ddv δ ν) =
          2 * ∑ δ, ∑ β, ∑ α, X x δ * g x α β * dv β * ddv α δ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [mul_left_comm (X x δ) 2]; refine congrArg (2 * ·) ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hgSym β α, show ddv δ α = ddv α δ from fderiv_snd_symm_coord hv δ α]; ring
      rw [s0]; refine congrArg (2 * ·) ?_
      calc ∑ δ, ∑ β, ∑ α, X x δ * g x α β * dv β * ddv α δ
          = ∑ δ, ∑ α, ∑ β, _ := Finset.sum_congr rfl fun δ _ ↦ Finset.sum_comm
        _ = ∑ α, ∑ δ, ∑ β, _ := Finset.sum_comm
        _ = ∑ α, ∑ β, ∑ δ, _ := Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
    rw [hL, hR]
  simp_rw [div_energyCurrent_component_fderiv hv hg hX hgInv, deriv_principalSymbol_v hv hg hgSym]
  rw [energyFluxSymbol_eq hgSym hg hX, divWaveOp]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ α, 2 * ((∑ β, g x α β * dv β) *
        ∑ δ, fderiv ℝ (fun y ↦ X y δ) x (Pi.single α 1) * dv δ) =
      2 * ∑ γ, ∑ β, ∑ δ, g x γ β * fderiv ℝ (fun y ↦ X y δ) x (Pi.single γ 1) * dv β * dv δ := by
    rw [← Finset.mul_sum]; refine congrArg (2 * ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
    rw [sum_mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  have h2 : ∑ α, X x α * ∑ μ, ∑ ν, fderiv ℝ (fun y ↦ g y μ ν) x (Pi.single α 1) * dv μ * dv ν =
      ∑ γ, ∑ α, ∑ β, X x γ * fderiv ℝ (fun y ↦ g y α β) x (Pi.single γ 1) * dv α * dv β := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  have h3 : ∑ α, 2 * (fderiv ℝ (fun y ↦ ∑ β, g y α β * fderiv ℝ v y (Pi.single β 1)) x
        (Pi.single α 1) * ∑ δ, X x δ * dv δ) =
      2 * (∑ α, fderiv ℝ (fun y ↦ ∑ β, g y α β * fderiv ℝ v y (Pi.single β 1)) x
        (Pi.single α 1)) * ∑ δ, X x δ * dv δ := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have h4 : ∑ α, fderiv ℝ (fun y ↦ X y α) x (Pi.single α 1) * principalSymbol g x dv =
      (∑ γ, fderiv ℝ (fun y ↦ X y γ) x (Pi.single γ 1)) * principalSymbol g x dv := by
    rw [← Finset.sum_mul]
  rw [h1, h2, h3, h4, hcancel]; ring

/-- Divergence form of the energy-momentum current identity:
`∑ α, ∂_α (-2 ∑ β δ, g^{αβ} X^δ Q_{βδ}(v))(x) = -(2 P v(x) (X v)(x) + c_X(x, ∇v(x)))`. -/
theorem div_energyCurrent_eq
    {g gInv : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {A X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {v : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ}
    (hv : ContDiffAt ℝ 2 v x) (hg : ∀ α β, DifferentiableAt ℝ (fun y ↦ g y α β) x)
    (hX : ∀ δ, DifferentiableAt ℝ (fun y ↦ X y δ) x) (hgSym : ∀ α β, g x α β = g x β α)
    (hgInv : ∀ᶠ y in 𝓝 x, ∀ α δ, ∑ β, g y α β * gInv y β δ = if α = δ then 1 else 0) :
    ∑ α, fderiv ℝ (fun y ↦ -2 * ∑ β, ∑ δ,
        g y α β * X y δ * energyMomentumTensor g gInv v y β δ) x (Pi.single α 1) =
      -(2 * divWaveOp g A v x * (∑ δ, X x δ * fderiv ℝ v x (Pi.single δ 1)) +
        energyFluxSymbol g A X x (fun α ↦ fderiv ℝ v x (Pi.single α 1))) := by
  have h := two_mul_divWaveOp_mul_dirDeriv_eq (A := A) hv hg hX hgSym hgInv
  have hneg : ∀ α, fderiv ℝ (fun y ↦ -2 * ∑ β, ∑ δ,
        g y α β * X y δ * energyMomentumTensor g gInv v y β δ) x (Pi.single α 1) =
      -fderiv ℝ (fun y ↦ 2 * ∑ β, ∑ δ,
        g y α β * X y δ * energyMomentumTensor g gInv v y β δ) x (Pi.single α 1) := fun α ↦ by
    have hfun : (fun y ↦ -2 * ∑ β, ∑ δ, g y α β * X y δ * energyMomentumTensor g gInv v y β δ) =
        -(fun y ↦ 2 * ∑ β, ∑ δ, g y α β * X y δ * energyMomentumTensor g gInv v y β δ) := by
      ext y; simp [neg_mul]
    rw [hfun, fderiv_neg, neg_apply]
  simp_rw [hneg, Finset.sum_neg_distrib]; linarith

end EnergyMomentum

/-! ### 3. Forward Time-Like Symbols and Positivity Equivalence -/

section ForwardTimelike

variable {n : ℕ}

/-- Quadratic principal symbol decomposed into `(ξ₀, ξ') ∈ ℝ × (Fin n → ℝ)`:
`g^{00} ξ₀² + 2 (∑ j, g^{0, j+1} ξ'_j) ξ₀ + ∑ j k, g^{j+1, k+1} ξ'_j ξ'_k`. -/
def quadSymbol (g : Fin (n + 1) → Fin (n + 1) → ℝ) (ξ₀ : ℝ) (ξ' : Fin n → ℝ) : ℝ :=
  g 0 0 * ξ₀ ^ 2 + 2 * (∑ j : Fin n, g 0 j.succ * ξ' j) * ξ₀ +
    ∑ j : Fin n, ∑ k : Fin n, g j.succ k.succ * ξ' j * ξ' k

/-- Definitional unfolding of `TauCeti.quadSymbol`. -/
theorem quadSymbol_def (g : Fin (n + 1) → Fin (n + 1) → ℝ) (ξ₀ : ℝ) (ξ' : Fin n → ℝ) :
    quadSymbol g ξ₀ ξ' = g 0 0 * ξ₀ ^ 2 + 2 * (∑ j : Fin n, g 0 j.succ * ξ' j) * ξ₀ +
      ∑ j : Fin n, ∑ k : Fin n, g j.succ k.succ * ξ' j * ξ' k := rfl

@[simp, grind =]
theorem quadSymbol_zero_right (g : Fin (n + 1) → Fin (n + 1) → ℝ) (ξ₀ : ℝ) :
    quadSymbol g ξ₀ 0 = g 0 0 * ξ₀ ^ 2 := by simp [quadSymbol]

/-- Decomposition of `principalSymbol` along `Fin.cons ξ₀ ξ'` for symmetric `g`. -/
theorem principalSymbol_cons {g : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hgSym : ∀ α β, g α β = g β α) (x : Fin (n + 1) → ℝ) (ξ₀ : ℝ) (ξ' : Fin n → ℝ) :
    principalSymbol (fun _ ↦ g) x (Fin.cons ξ₀ ξ') = quadSymbol g ξ₀ ξ' := by
  simp only [principalSymbol, quadSymbol, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.sum_add_distrib]
  have hsym : ∑ i : Fin n, g i.succ 0 * ξ' i * ξ₀ = (∑ j : Fin n, g 0 j.succ * ξ' j) * ξ₀ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hgSym j.succ 0]
  have h0 : ∑ j : Fin n, g 0 j.succ * ξ₀ * ξ' j = (∑ j : Fin n, g 0 j.succ * ξ' j) * ξ₀ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsym, h0]; ring

/-- Half-discriminant of `ξ₀ ↦ quadSymbol g ξ₀ ξ'`:
`(∑ j, g^{0, j+1} ξ'_j)² - g^{00} ∑ j k, g^{j+1, k+1} ξ'_j ξ'_k`. -/
def quadDiscriminant (g : Fin (n + 1) → Fin (n + 1) → ℝ) (ξ' : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, g 0 j.succ * ξ' j) ^ 2 -
    g 0 0 * ∑ j : Fin n, ∑ k : Fin n, g j.succ k.succ * ξ' j * ξ' k

/-- Definitional unfolding of `TauCeti.quadDiscriminant`. -/
theorem quadDiscriminant_def (g : Fin (n + 1) → Fin (n + 1) → ℝ) (ξ' : Fin n → ℝ) :
    quadDiscriminant g ξ' = (∑ j : Fin n, g 0 j.succ * ξ' j) ^ 2 -
      g 0 0 * ∑ j : Fin n, ∑ k : Fin n, g j.succ k.succ * ξ' j * ξ' k := rfl

/-- Positivity of `quadDiscriminant` under `g^{00} < 0` and positive-definite spatial block. -/
theorem quadDiscriminant_pos_of_spatial_posDef {g : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hg₀₀ : g 0 0 < 0) (hpos : ∀ ξ' : Fin n → ℝ, ξ' ≠ 0 →
      0 < ∑ j : Fin n, ∑ k : Fin n, g j.succ k.succ * ξ' j * ξ' k)
    {ξ' : Fin n → ℝ} (hξ' : ξ' ≠ 0) : 0 < quadDiscriminant g ξ' := by
  have hsq : 0 ≤ (∑ j : Fin n, g 0 j.succ * ξ' j) ^ 2 := sq_nonneg _
  have hprod : 0 < (-g 0 0) * ∑ j : Fin n, ∑ k : Fin n, g j.succ k.succ * ξ' j * ξ' k :=
    mul_pos (neg_pos.mpr hg₀₀) (hpos ξ' hξ')
  rw [quadDiscriminant]; linarith

/-- Smaller characteristic root `r₁(ξ')` of `ξ₀ ↦ quadSymbol g ξ₀ ξ' = 0`. -/
def charRootNeg (g : Fin (n + 1) → Fin (n + 1) → ℝ) (ξ' : Fin n → ℝ) : ℝ :=
  ((∑ j : Fin n, g 0 j.succ * ξ' j) - Real.sqrt (quadDiscriminant g ξ')) / (-g 0 0)

/-- Larger characteristic root `r₂(ξ')` of `ξ₀ ↦ quadSymbol g ξ₀ ξ' = 0`. -/
def charRootPos (g : Fin (n + 1) → Fin (n + 1) → ℝ) (ξ' : Fin n → ℝ) : ℝ :=
  ((∑ j : Fin n, g 0 j.succ * ξ' j) + Real.sqrt (quadDiscriminant g ξ')) / (-g 0 0)

/-- Definitional unfolding of `TauCeti.charRootNeg`. -/
theorem charRootNeg_def (g : Fin (n + 1) → Fin (n + 1) → ℝ) (ξ' : Fin n → ℝ) :
    charRootNeg g ξ' =
      ((∑ j : Fin n, g 0 j.succ * ξ' j) - Real.sqrt (quadDiscriminant g ξ')) / (-g 0 0) := rfl

/-- Definitional unfolding of `TauCeti.charRootPos`. -/
theorem charRootPos_def (g : Fin (n + 1) → Fin (n + 1) → ℝ) (ξ' : Fin n → ℝ) :
    charRootPos g ξ' =
      ((∑ j : Fin n, g 0 j.succ * ξ' j) + Real.sqrt (quadDiscriminant g ξ')) / (-g 0 0) := rfl

/-- Strict ordering `charRootNeg g ξ' < charRootPos g ξ'` under Lorentzian signature. -/
theorem charRootNeg_lt_charRootPos {g : Fin (n + 1) → Fin (n + 1) → ℝ} {ξ' : Fin n → ℝ}
    (hg₀₀ : g 0 0 < 0) (hΔ : 0 < quadDiscriminant g ξ') :
    charRootNeg g ξ' < charRootPos g ξ' :=
  div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr hΔ]) (neg_pos.mpr hg₀₀)

private lemma charRoot_vieta {g : Fin (n + 1) → Fin (n + 1) → ℝ} {ξ' : Fin n → ℝ}
    (hg₀₀ : g 0 0 < 0) (hΔ : 0 ≤ quadDiscriminant g ξ') :
    (-g 0 0) * (charRootNeg g ξ' + charRootPos g ξ') / 2 = ∑ j : Fin n, g 0 j.succ * ξ' j ∧
      -(-g 0 0) * charRootNeg g ξ' * charRootPos g ξ' =
        ∑ j : Fin n, ∑ k : Fin n, g j.succ k.succ * ξ' j * ξ' k := by
  have ha : g 0 0 ≠ 0 := ne_of_lt hg₀₀
  have hsq : Real.sqrt (quadDiscriminant g ξ') * Real.sqrt (quadDiscriminant g ξ') =
      quadDiscriminant g ξ' := Real.mul_self_sqrt hΔ
  rw [charRootNeg, charRootPos]; constructor
  · field_simp [ha]; ring
  · field_simp [ha]
    calc (∑ x, g 0 x.succ * ξ' x - √(quadDiscriminant g ξ')) *
          (∑ x, g 0 x.succ * ξ' x + √(quadDiscriminant g ξ'))
        = (∑ x, g 0 x.succ * ξ' x) ^ 2 -
            Real.sqrt (quadDiscriminant g ξ') * Real.sqrt (quadDiscriminant g ξ') := by ring
      _ = g 0 0 * ∑ x, ∑ x_1, g x.succ x_1.succ * ξ' x * ξ' x_1 := by
          rw [hsq, quadDiscriminant]; ring

/-- Factorization `quadSymbol g ξ₀ ξ' = g^{00} (ξ₀ - r₁)(ξ₀ - r₂)`. -/
theorem quadSymbol_eq_factor {g : Fin (n + 1) → Fin (n + 1) → ℝ} {ξ' : Fin n → ℝ}
    (hg₀₀ : g 0 0 < 0) (hΔ : 0 ≤ quadDiscriminant g ξ') (ξ₀ : ℝ) :
    quadSymbol g ξ₀ ξ' = g 0 0 * (ξ₀ - charRootNeg g ξ') * (ξ₀ - charRootPos g ξ') := by
  obtain ⟨hb, hc⟩ := charRoot_vieta hg₀₀ hΔ; rw [quadSymbol, ← hb, ← hc]; ring

/-- `charRootNeg g ξ'` is a root of `quadSymbol g · ξ'`. -/
theorem quadSymbol_charRootNeg_eq_zero {g : Fin (n + 1) → Fin (n + 1) → ℝ} {ξ' : Fin n → ℝ}
    (hg₀₀ : g 0 0 < 0) (hΔ : 0 ≤ quadDiscriminant g ξ') :
    quadSymbol g (charRootNeg g ξ') ξ' = 0 := by rw [quadSymbol_eq_factor hg₀₀ hΔ]; ring

/-- `charRootPos g ξ'` is a root of `quadSymbol g · ξ'`. -/
theorem quadSymbol_charRootPos_eq_zero {g : Fin (n + 1) → Fin (n + 1) → ℝ} {ξ' : Fin n → ℝ}
    (hg₀₀ : g 0 0 < 0) (hΔ : 0 ≤ quadDiscriminant g ξ') :
    quadSymbol g (charRootPos g ξ') ξ' = 0 := by rw [quadSymbol_eq_factor hg₀₀ hΔ]; ring

/-- Characterization of all roots of `quadSymbol g · ξ' = 0`. -/
theorem quadSymbol_eq_zero_iff {g : Fin (n + 1) → Fin (n + 1) → ℝ} {ξ' : Fin n → ℝ}
    (hg₀₀ : g 0 0 < 0) (hΔ : 0 ≤ quadDiscriminant g ξ') (ξ₀ : ℝ) :
    quadSymbol g ξ₀ ξ' = 0 ↔ ξ₀ = charRootNeg g ξ' ∨ ξ₀ = charRootPos g ξ' := by
  rw [quadSymbol_eq_factor hg₀₀ hΔ]; simp [mul_eq_zero, ne_of_lt hg₀₀, sub_eq_zero]

/-- A symbol `(X₀, X₁)` is forward time-like for `g` if `X₀ > 0` and for every `ξ' ≠ 0`,
`X₀ ξ₀ + X₁(ξ')` takes strictly opposite signs on the two characteristic sheets `r₁ < r₂` of
`quadSymbol g ξ₀ ξ' = 0`. -/
def IsForwardTimelikeSymbol (g : Fin (n + 1) → Fin (n + 1) → ℝ)
    (X₀ : ℝ) (X₁ : (Fin n → ℝ) → ℝ) : Prop :=
  0 < X₀ ∧ ∀ ξ' : Fin n → ℝ, ξ' ≠ 0 →
    ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ quadSymbol g r₁ ξ' = 0 ∧ quadSymbol g r₂ ξ' = 0 ∧
      (X₀ * r₁ + X₁ ξ') * (X₀ * r₂ + X₁ ξ') < 0

/-- Definitional unfolding of `TauCeti.IsForwardTimelikeSymbol`. -/
theorem isForwardTimelikeSymbol_def (g : Fin (n + 1) → Fin (n + 1) → ℝ)
    (X₀ : ℝ) (X₁ : (Fin n → ℝ) → ℝ) :
    IsForwardTimelikeSymbol g X₀ X₁ ↔
      0 < X₀ ∧ ∀ ξ' : Fin n → ℝ, ξ' ≠ 0 →
        ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ quadSymbol g r₁ ξ' = 0 ∧ quadSymbol g r₂ ξ' = 0 ∧
          (X₀ * r₁ + X₁ ξ') * (X₀ * r₂ + X₁ ξ') < 0 := Iff.rfl

/-- Explicit root characterization of `IsForwardTimelikeSymbol` under Lorentzian discriminant
positivity. -/
theorem isForwardTimelikeSymbol_iff {g : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hg₀₀ : g 0 0 < 0) (hΔ : ∀ ξ' : Fin n → ℝ, ξ' ≠ 0 → 0 < quadDiscriminant g ξ')
    (X₀ : ℝ) (X₁ : (Fin n → ℝ) → ℝ) :
    IsForwardTimelikeSymbol g X₀ X₁ ↔
      0 < X₀ ∧ ∀ ξ' : Fin n → ℝ, ξ' ≠ 0 →
        (X₀ * charRootNeg g ξ' + X₁ ξ') * (X₀ * charRootPos g ξ' + X₁ ξ') < 0 := by
  constructor
  · rintro ⟨hX₀, h⟩; refine ⟨hX₀, fun ξ' hξ' ↦ ?_⟩
    obtain ⟨r₁, r₂, hlt, hr₁, hr₂, hprod⟩ := h ξ' hξ'
    have hΔ' := (hΔ ξ' hξ').le; have hlt' := charRootNeg_lt_charRootPos hg₀₀ (hΔ ξ' hξ')
    rcases (quadSymbol_eq_zero_iff hg₀₀ hΔ' r₁).mp hr₁ with rfl | rfl <;>
      rcases (quadSymbol_eq_zero_iff hg₀₀ hΔ' r₂).mp hr₂ with rfl | rfl
    · exact (lt_irrefl _ hlt).elim
    · exact hprod
    · exact (lt_asymm hlt hlt').elim
    · exact (lt_irrefl _ hlt).elim
  · rintro ⟨hX₀, h⟩; exact ⟨hX₀, fun ξ' hξ' ↦ ⟨charRootNeg g ξ', charRootPos g ξ',
      charRootNeg_lt_charRootPos hg₀₀ (hΔ ξ' hξ'),
      quadSymbol_charRootNeg_eq_zero hg₀₀ (hΔ ξ' hξ').le,
      quadSymbol_charRootPos_eq_zero hg₀₀ (hΔ ξ' hξ').le, h ξ' hξ'⟩⟩

/-- Opposite-sign characterization on the two characteristic sheets. -/
theorem isForwardTimelikeSymbol_iff_opposite_signs {g : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hg₀₀ : g 0 0 < 0) (hΔ : ∀ ξ' : Fin n → ℝ, ξ' ≠ 0 → 0 < quadDiscriminant g ξ')
    (X₀ : ℝ) (X₁ : (Fin n → ℝ) → ℝ) :
    IsForwardTimelikeSymbol g X₀ X₁ ↔
      0 < X₀ ∧ ∀ ξ' : Fin n → ℝ, ξ' ≠ 0 →
        X₀ * charRootNeg g ξ' + X₁ ξ' < 0 ∧ 0 < X₀ * charRootPos g ξ' + X₁ ξ' := by
  rw [isForwardTimelikeSymbol_iff hg₀₀ hΔ]
  refine and_congr_right fun hX₀ ↦ forall₂_congr fun ξ' hξ' ↦ ?_
  have hlt : X₀ * charRootNeg g ξ' + X₁ ξ' < X₀ * charRootPos g ξ' + X₁ ξ' := by
    nlinarith [charRootNeg_lt_charRootPos hg₀₀ (hΔ ξ' hξ')]
  constructor
  · intro hp; rcases mul_neg_iff.mp hp with ⟨_, _⟩ | ⟨hn, hp'⟩ <;> [linarith; exact ⟨hn, hp'⟩]
  · rintro ⟨hn, hp'⟩; exact mul_neg_of_neg_of_pos hn hp'

/-- Quadratic energy density symbol in `(ξ₀, ξ')` coordinates:
`e_X(ξ₀, ξ') = quadSymbol g ξ₀ ξ' * X₀ - 2 (g^{00} ξ₀ + ∑ j, g^{0, j+1} ξ'_j)(X₀ ξ₀ + X₁ ξ')`. -/
def quadEnergyDensitySymbol (g : Fin (n + 1) → Fin (n + 1) → ℝ)
    (X₀ : ℝ) (X₁ : (Fin n → ℝ) → ℝ) (ξ₀ : ℝ) (ξ' : Fin n → ℝ) : ℝ :=
  quadSymbol g ξ₀ ξ' * X₀ -
    2 * (g 0 0 * ξ₀ + ∑ j : Fin n, g 0 j.succ * ξ' j) * (X₀ * ξ₀ + X₁ ξ')

/-- Definitional unfolding of `TauCeti.quadEnergyDensitySymbol`. -/
theorem quadEnergyDensitySymbol_def (g : Fin (n + 1) → Fin (n + 1) → ℝ)
    (X₀ : ℝ) (X₁ : (Fin n → ℝ) → ℝ) (ξ₀ : ℝ) (ξ' : Fin n → ℝ) :
    quadEnergyDensitySymbol g X₀ X₁ ξ₀ ξ' = quadSymbol g ξ₀ ξ' * X₀ -
      2 * (g 0 0 * ξ₀ + ∑ j : Fin n, g 0 j.succ * ξ' j) * (X₀ * ξ₀ + X₁ ξ') := rfl

@[simp, grind =]
theorem quadEnergyDensitySymbol_zero_right (g : Fin (n + 1) → Fin (n + 1) → ℝ)
    (X₀ : ℝ) (X₁ : (Fin n → ℝ) → ℝ) (hX₁ : X₁ 0 = 0) (ξ₀ : ℝ) :
    quadEnergyDensitySymbol g X₀ X₁ ξ₀ 0 = (-g 0 0) * X₀ * ξ₀ ^ 2 := by
  simp [quadEnergyDensitySymbol, hX₁]; ring

/-- Identification of `energyDensitySymbol` at `Fin.cons ξ₀ ξ'` with `quadEnergyDensitySymbol`
when `g x` is symmetric. -/
theorem energyDensitySymbol_cons {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {x : Fin (n + 1) → ℝ}
    (hgSym : ∀ α β, g x α β = g x β α) (ξ₀ : ℝ) (ξ' : Fin n → ℝ) :
    energyDensitySymbol g X x (Fin.cons ξ₀ ξ') =
      quadEnergyDensitySymbol (g x) (X x 0) (fun η' ↦ ∑ j : Fin n, X x j.succ * η' j) ξ₀ ξ' := by
  simp only [energyDensitySymbol, quadEnergyDensitySymbol]
  have hp : principalSymbol g x (Fin.cons ξ₀ ξ') =
      principalSymbol (fun _ ↦ g x) x (Fin.cons ξ₀ ξ') := rfl
  rw [hp, principalSymbol_cons hgSym x ξ₀ ξ']; simp [Fin.sum_univ_succ]

/-- Canonical root-square decomposition of the quadratic energy density symbol:
`e_X(ξ₀, ξ') = (-g^{00}) X₀ (a₁ (ξ₀ - r₁)² + a₂ (ξ₀ - r₂)²)` with `a₁ + a₂ = 1`. -/
theorem quadEnergyDensitySymbol_eq_root_decomp {g : Fin (n + 1) → Fin (n + 1) → ℝ}
    {X₀ : ℝ} {X₁ : (Fin n → ℝ) → ℝ} {ξ' : Fin n → ℝ}
    (hg₀₀ : g 0 0 < 0) (hΔ : 0 < quadDiscriminant g ξ') (hX₀ : X₀ ≠ 0) (ξ₀ : ℝ) :
    let r₁ := charRootNeg g ξ'
    let r₂ := charRootPos g ξ'
    let a₁ := (X₀ * r₂ + X₁ ξ') / (X₀ * (r₂ - r₁))
    let a₂ := -(X₀ * r₁ + X₁ ξ') / (X₀ * (r₂ - r₁))
    a₁ + a₂ = 1 ∧ quadEnergyDensitySymbol g X₀ X₁ ξ₀ ξ' =
        (-g 0 0) * X₀ * (a₁ * (ξ₀ - r₁) ^ 2 + a₂ * (ξ₀ - r₂) ^ 2) := by
  have hdiff : charRootPos g ξ' - charRootNeg g ξ' ≠ 0 :=
    sub_ne_zero.mpr (charRootNeg_lt_charRootPos hg₀₀ hΔ).ne'
  obtain ⟨hb, hc⟩ := charRoot_vieta hg₀₀ hΔ.le
  constructor
  · field_simp [hX₀, hdiff]; ring
  · rw [quadEnergyDensitySymbol, quadSymbol, ← hb, ← hc]; field_simp [hX₀, hdiff]; ring

/-- Exact equivalence between global positivity of `quadEnergyDensitySymbol` on `(ξ₀, ξ') ≠ 0`
and `IsForwardTimelikeSymbol`, assuming `X₁ 0 = 0` and Lorentzian signature. -/
theorem quadEnergyDensitySymbol_pos_iff_isForwardTimelikeSymbol
    {g : Fin (n + 1) → Fin (n + 1) → ℝ} (hg₀₀ : g 0 0 < 0)
    (hΔ : ∀ ξ' : Fin n → ℝ, ξ' ≠ 0 → 0 < quadDiscriminant g ξ')
    {X₀ : ℝ} {X₁ : (Fin n → ℝ) → ℝ} (hX₁ : X₁ 0 = 0) :
    (∀ (ξ₀ : ℝ) (ξ' : Fin n → ℝ), (ξ₀ ≠ 0 ∨ ξ' ≠ 0) →
      0 < quadEnergyDensitySymbol g X₀ X₁ ξ₀ ξ') ↔ IsForwardTimelikeSymbol g X₀ X₁ := by
  rw [isForwardTimelikeSymbol_iff_opposite_signs hg₀₀ hΔ]; constructor
  · intro hpos
    have h10 := hpos 1 0 (Or.inl one_ne_zero)
    rw [quadEnergyDensitySymbol_zero_right g X₀ X₁ hX₁] at h10
    have hX₀ : 0 < X₀ := by nlinarith
    refine ⟨hX₀, fun ξ' hξ' ↦ ?_⟩
    have hr₁ := hpos (charRootNeg g ξ') ξ' (Or.inr hξ')
    have hr₂ := hpos (charRootPos g ξ') ξ' (Or.inr hξ')
    obtain ⟨_, hd₁⟩ := quadEnergyDensitySymbol_eq_root_decomp (X₁ := X₁) hg₀₀ (hΔ ξ' hξ')
      hX₀.ne' (charRootNeg g ξ')
    obtain ⟨_, hd₂⟩ := quadEnergyDensitySymbol_eq_root_decomp (X₁ := X₁) hg₀₀ (hΔ ξ' hξ')
      hX₀.ne' (charRootPos g ξ')
    have hlt := charRootNeg_lt_charRootPos hg₀₀ (hΔ ξ' hξ')
    have hdiff : charRootPos g ξ' - charRootNeg g ξ' ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have he₁ : quadEnergyDensitySymbol g X₀ X₁ (charRootNeg g ξ') ξ' =
        (-g 0 0) * (-(X₀ * charRootNeg g ξ' + X₁ ξ')) * (charRootPos g ξ' - charRootNeg g ξ') := by
      rw [hd₁]; field_simp [hX₀.ne', hdiff]; ring
    have he₂ : quadEnergyDensitySymbol g X₀ X₁ (charRootPos g ξ') ξ' =
        (-g 0 0) * (X₀ * charRootPos g ξ' + X₁ ξ') * (charRootPos g ξ' - charRootNeg g ξ') := by
      rw [hd₂]; field_simp [hX₀.ne', hdiff]; ring
    rw [he₁] at hr₁; rw [he₂] at hr₂
    have had : 0 < (-g 0 0) * (charRootPos g ξ' - charRootNeg g ξ') :=
      mul_pos (neg_pos.mpr hg₀₀) (sub_pos.mpr hlt)
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hX₀, hopp⟩ ξ₀ ξ' hne
    by_cases hξ' : ξ' = 0
    · subst hξ'; rw [quadEnergyDensitySymbol_zero_right g X₀ X₁ hX₁]
      exact mul_pos (mul_pos (neg_pos.mpr hg₀₀) hX₀)
        (sq_pos_of_ne_zero (hne.resolve_right (not_not.mpr rfl)))
    · obtain ⟨_, hdecomp⟩ := quadEnergyDensitySymbol_eq_root_decomp (X₁ := X₁) hg₀₀ (hΔ ξ' hξ')
        hX₀.ne' ξ₀
      rw [hdecomp]; obtain ⟨hneg, hpos'⟩ := hopp ξ' hξ'
      have hlt := charRootNeg_lt_charRootPos hg₀₀ (hΔ ξ' hξ')
      have hd : 0 < charRootPos g ξ' - charRootNeg g ξ' := sub_pos.mpr hlt
      have ha₁ : 0 < (X₀ * charRootPos g ξ' + X₁ ξ') /
          (X₀ * (charRootPos g ξ' - charRootNeg g ξ')) := div_pos hpos' (mul_pos hX₀ hd)
      have ha₂ : 0 < -(X₀ * charRootNeg g ξ' + X₁ ξ') /
          (X₀ * (charRootPos g ξ' - charRootNeg g ξ')) :=
        div_pos (neg_pos.mpr hneg) (mul_pos hX₀ hd)
      refine mul_pos (mul_pos (neg_pos.mpr hg₀₀) hX₀) ?_
      by_cases hr : ξ₀ = charRootNeg g ξ'
      · subst hr; have h2 := mul_pos ha₂ (sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)); linarith
      · have h1 := mul_pos ha₁ (sq_pos_of_ne_zero (sub_ne_zero.mpr hr))
        have h2 := mul_nonneg ha₂.le (sq_nonneg (ξ₀ - charRootPos g ξ')); linarith

/-- Exact equivalence between positivity of `energyDensitySymbol g X x` on `ξ ≠ 0` and
`IsForwardTimelikeSymbol (g x) (X x 0) (fun ξ' ↦ ∑ j, X x j.succ * ξ' j)` under Lorentzian
discriminant positivity at `x`. -/
theorem energyDensitySymbol_pos_iff_isForwardTimelikeSymbol
    {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {x : Fin (n + 1) → ℝ}
    (hgSym : ∀ α β, g x α β = g x β α) (hg₀₀ : g x 0 0 < 0)
    (hΔ : ∀ ξ' : Fin n → ℝ, ξ' ≠ 0 → 0 < quadDiscriminant (g x) ξ') :
    (∀ ξ : Fin (n + 1) → ℝ, ξ ≠ 0 → 0 < energyDensitySymbol g X x ξ) ↔
      IsForwardTimelikeSymbol (g x) (X x 0) (fun ξ' ↦ ∑ j : Fin n, X x j.succ * ξ' j) := by
  have hX₁ : (fun ξ' : Fin n → ℝ ↦ ∑ j : Fin n, X x j.succ * ξ' j) 0 = 0 := by simp
  rw [← quadEnergyDensitySymbol_pos_iff_isForwardTimelikeSymbol hg₀₀ hΔ hX₁]; constructor
  · intro h ξ₀ ξ' hne; rw [← energyDensitySymbol_cons hgSym ξ₀ ξ']
    refine h (Fin.cons ξ₀ ξ') fun h0 ↦ ?_
    rcases hne with hξ₀ | hξ'
    · exact hξ₀ (by simpa using congrFun h0 0)
    · exact hξ' (funext fun j ↦ by simpa using congrFun h0 j.succ)
  · intro h ξ hξ
    have hsplit : ξ = Fin.cons (ξ 0) (fun j : Fin n ↦ ξ j.succ) := by
      ext α; refine Fin.cases ?_ ?_ α <;> simp
    rw [hsplit, energyDensitySymbol_cons hgSym]; refine h (ξ 0) (fun j ↦ ξ j.succ) ?_
    by_contra hzero; push Not at hzero
    exact hξ (by ext α; refine Fin.cases hzero.1 (fun j ↦ congrFun hzero.2 j) α)

/-- Corollary of `energyDensitySymbol_pos_iff_isForwardTimelikeSymbol` under `g^{00} < 0` and
positive-definite spatial block. -/
theorem energyDensitySymbol_pos_iff_isForwardTimelikeSymbol_of_spatial_posDef
    {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {x : Fin (n + 1) → ℝ}
    (hgSym : ∀ α β, g x α β = g x β α) (hg₀₀ : g x 0 0 < 0)
    (hpos : ∀ ξ' : Fin n → ℝ, ξ' ≠ 0 →
      0 < ∑ j : Fin n, ∑ k : Fin n, g x j.succ k.succ * ξ' j * ξ' k) :
    (∀ ξ : Fin (n + 1) → ℝ, ξ ≠ 0 → 0 < energyDensitySymbol g X x ξ) ↔
      IsForwardTimelikeSymbol (g x) (X x 0) (fun ξ' ↦ ∑ j : Fin n, X x j.succ * ξ' j) :=
  energyDensitySymbol_pos_iff_isForwardTimelikeSymbol hgSym hg₀₀
    (fun _ hξ' ↦ quadDiscriminant_pos_of_spatial_posDef hg₀₀ hpos hξ')

end ForwardTimelike

/-! ### 4. Tataru's Nonlinear Null Condition -/

section NullCondition

variable {n : ℕ}

/-- Tataru's nonlinear null condition for a parameter-dependent dual Lorentzian metric `g(p)`:
on the null cone `g(p)^{αβ} ξ_α ξ_β = 0`, the cubic contraction
`∑ α β γ, (∂_{p_γ} g^{αβ}(p)) ξ_α ξ_β ξ_γ = 0` vanishes. -/
def HasNonlinearNullCondition
    (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ) : Prop :=
  ∀ p ξ : Fin (n + 1) → ℝ, principalSymbol g p ξ = 0 →
    ∑ α, ∑ β, ∑ γ, fderiv ℝ (fun q ↦ g q α β) p (Pi.single γ 1) * ξ α * ξ β * ξ γ = 0

/-- Definitional unfolding of `TauCeti.HasNonlinearNullCondition`. -/
theorem hasNonlinearNullCondition_def
    (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ) :
    HasNonlinearNullCondition g ↔ ∀ p ξ : Fin (n + 1) → ℝ, principalSymbol g p ξ = 0 →
      ∑ α, ∑ β, ∑ γ, fderiv ℝ (fun q ↦ g q α β) p (Pi.single γ 1) * ξ α * ξ β * ξ γ = 0 :=
  Iff.rfl

/-- Directional-derivative formulation of `HasNonlinearNullCondition`:
on `principalSymbol g p ξ = 0`, `D_p (q ↦ principalSymbol g q ξ)(p)(ξ) = 0`. -/
theorem hasNonlinearNullCondition_iff_fderiv
    {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    (hg : ∀ p α β, DifferentiableAt ℝ (fun q ↦ g q α β) p) :
    HasNonlinearNullCondition g ↔ ∀ p ξ : Fin (n + 1) → ℝ,
      principalSymbol g p ξ = 0 → fderiv ℝ (fun q ↦ principalSymbol g q ξ) p ξ = 0 := by
  have hid : ∀ p ξ : Fin (n + 1) → ℝ, fderiv ℝ (fun q ↦ principalSymbol g q ξ) p ξ =
      ∑ α, ∑ β, ∑ γ, fderiv ℝ (fun q ↦ g q α β) p (Pi.single γ 1) * ξ α * ξ β * ξ γ :=
    fun p ξ ↦ by
      have hξ : ξ = ∑ γ, ξ γ • Pi.single γ (1 : ℝ) := by
        ext δ; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => arg 2; rw [hξ]
      rw [map_sum]
      have hterm : ∀ γ, (fderiv ℝ (fun q ↦ principalSymbol g q ξ) p) (ξ γ • Pi.single γ 1) =
          ∑ α, ∑ β, fderiv ℝ (fun q ↦ g q α β) p (Pi.single γ 1) * ξ α * ξ β * ξ γ := fun γ ↦ by
        rw [map_smul, smul_eq_mul, fderiv_principalSymbol_left (hg p), Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
      rw [Finset.sum_congr rfl fun γ _ ↦ hterm γ, Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
  simp only [HasNonlinearNullCondition, ← hid]

end NullCondition

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {n : ℕ}

/-- Explicit characteristic roots for the dual Minkowski metric: `r₁ = -√(∑ j, ξ'_j²)`. -/
@[simp]
theorem charRootNeg_minkowskiDual (ξ' : Fin n → ℝ) :
    charRootNeg (minkowskiDual n) ξ' = -Real.sqrt (∑ j : Fin n, ξ' j ^ 2) := by
  simp [charRootNeg, quadDiscriminant, sum_minkowskiDual_zero_succ, sum_minkowskiDual_succ_succ]

/-- Explicit characteristic roots for the dual Minkowski metric: `r₂ = √(∑ j, ξ'_j²)`. -/
@[simp]
theorem charRootPos_minkowskiDual (ξ' : Fin n → ℝ) :
    charRootPos (minkowskiDual n) ξ' = Real.sqrt (∑ j : Fin n, ξ' j ^ 2) := by
  simp [charRootPos, quadDiscriminant, sum_minkowskiDual_zero_succ, sum_minkowskiDual_succ_succ]

/-- `quadDiscriminant` of `minkowskiDual n` is positive for every `ξ' ≠ 0`. -/
theorem quadDiscriminant_minkowskiDual_pos {ξ' : Fin n → ℝ} (hξ' : ξ' ≠ 0) :
    0 < quadDiscriminant (minkowskiDual n) ξ' := by
  refine quadDiscriminant_pos_of_spatial_posDef (by simp) (fun η hη ↦ ?_) hξ'
  rw [sum_minkowskiDual_succ_succ]
  obtain ⟨j, hj⟩ : ∃ j : Fin n, η j ≠ 0 := by by_contra h; push Not at h; exact hη (funext h)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (η i)) (Finset.mem_univ j))

/-- Positive witness: `∂_t` (`X₀ = 1, X₁ = 0`) is forward time-like for `minkowskiDual n`. -/
theorem isForwardTimelikeSymbol_minkowskiDual_time :
    IsForwardTimelikeSymbol (minkowskiDual n) 1 0 := by
  rw [isForwardTimelikeSymbol_iff (by simp) (fun _ hξ' ↦ quadDiscriminant_minkowskiDual_pos hξ')]
  refine ⟨one_pos, fun ξ' hξ' ↦ ?_⟩
  simp only [Pi.zero_apply, one_mul, add_zero, charRootNeg_minkowskiDual,
    charRootPos_minkowskiDual]
  obtain ⟨j, hj⟩ : ∃ j : Fin n, ξ' j ≠ 0 := by by_contra h; push Not at h; exact hξ' (funext h)
  have hsum : 0 < ∑ i : Fin n, ξ' i ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hj)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ' i)) (Finset.mem_univ j))
  rw [neg_mul, Real.mul_self_sqrt hsum.le]; linarith

/-- Positive witness: for `minkowskiDual n` and `X = ∂_t`, the energy density symbol equals
`|ξ|² = ∑ α, ξ_α²`. -/
theorem energyDensitySymbol_minkowskiDual_time (x ξ : Fin (n + 1) → ℝ) :
    energyDensitySymbol (fun _ ↦ minkowskiDual n)
      (fun _ ↦ Pi.single (0 : Fin (n + 1)) (1 : ℝ)) x ξ = ∑ α : Fin (n + 1), ξ α ^ 2 := by
  have h0 : ∑ β : Fin (n + 1), (Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) β * ξ β = ξ 0 := by
    simp [Pi.single_apply]
  simp only [energyDensitySymbol, principalSymbol_minkowskiDual, sum_minkowskiDual_zero_mul,
    Pi.single_eq_same, h0]
  rw [Fin.sum_univ_succ]; ring

/-- Strict positivity of `energyDensitySymbol` for `minkowskiDual n` and `X = ∂_t` at `ξ ≠ 0`. -/
theorem energyDensitySymbol_minkowskiDual_time_pos {x ξ : Fin (n + 1) → ℝ} (hξ : ξ ≠ 0) :
    0 < energyDensitySymbol (fun _ ↦ minkowskiDual n)
      (fun _ ↦ Pi.single (0 : Fin (n + 1)) (1 : ℝ)) x ξ := by
  rw [energyDensitySymbol_minkowskiDual_time]
  obtain ⟨α, hα⟩ : ∃ α : Fin (n + 1), ξ α ≠ 0 := by by_contra h; push Not at h; exact hξ (funext h)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hα)
    (Finset.single_le_sum (fun β _ ↦ sq_nonneg (ξ β)) (Finset.mem_univ α))

/-- Negative witness: any spatial direction `X₀ = 0` (such as `X = ∂_{x₁}`) fails
`IsForwardTimelikeSymbol`. -/
theorem not_isForwardTimelikeSymbol_zero (g : Fin (n + 1) → Fin (n + 1) → ℝ)
    (X₁ : (Fin n → ℝ) → ℝ) : ¬ IsForwardTimelikeSymbol g 0 X₁ := fun ⟨h0, _⟩ ↦ lt_irrefl 0 h0

/-- Whenever `X x 0 = 0` (e.g. `X = ∂_{x₁}`), `energyDensitySymbol` vanishes at `ξ = e₀ ≠ 0`. -/
theorem not_energyDensitySymbol_pos_of_zero_time
    {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {x : Fin (n + 1) → ℝ} (hX0 : X x 0 = 0) :
    ¬ ∀ ξ : Fin (n + 1) → ℝ, ξ ≠ 0 → 0 < energyDensitySymbol g X x ξ := by
  intro h
  have he := h (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) (by intro h0; simpa using congrFun h0 0)
  have hval : energyDensitySymbol g X x (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) = 0 := by
    have hsum : ∑ β, X x β * (Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) β = 0 := by
      simp [Pi.single_apply, hX0]
    simp [energyDensitySymbol, hX0, hsum]
  linarith

/-- Negative witness: in dimension `n ≥ 1`, the space-like symbol `X₀ = 1, X₁(ξ') = 2 ξ'_0`
fails `IsForwardTimelikeSymbol` for `minkowskiDual n`. -/
theorem not_isForwardTimelikeSymbol_spacelike [NeZero n] :
    ¬ IsForwardTimelikeSymbol (minkowskiDual n) 1 (fun ξ' : Fin n → ℝ ↦ 2 * ξ' 0) := by
  intro h
  rw [isForwardTimelikeSymbol_iff (by simp)
    (fun _ hξ' ↦ quadDiscriminant_minkowskiDual_pos hξ')] at h
  have hneg := h.2 (Pi.single (0 : Fin n) (1 : ℝ)) (by intro h0; simpa using congrFun h0 0)
  have hsum : ∑ j : Fin n, (if j = (0 : Fin n) then (1 : ℝ) else 0) ^ 2 = 1 := by simp
  simp only [charRootNeg_minkowskiDual, charRootPos_minkowskiDual, Pi.single_apply, hsum,
    Real.sqrt_one, ↓reduceIte, mul_one, one_mul] at hneg
  norm_num at hneg

/-- Negative witness: for `minkowskiDual n` (`n ≥ 1`) and space-like `X = (1, 2, 0, ..., 0)`,
`energyDensitySymbol` evaluates to `-2 < 0` at `ξ = (-1, 1, 0, ..., 0) ≠ 0`. -/
theorem energyDensitySymbol_spacelike_neg [NeZero n] (x : Fin (n + 1) → ℝ) :
    energyDensitySymbol (fun _ ↦ minkowskiDual n)
      (fun _ ↦ Fin.cons 1 (Pi.single (0 : Fin n) (2 : ℝ))) x
      (Fin.cons (-1) (Pi.single (0 : Fin n) (1 : ℝ))) = -2 := by
  rw [energyDensitySymbol_cons (fun α β ↦ minkowskiDual_symm α β)]
  simp only [quadEnergyDensitySymbol, quadSymbol, sum_minkowskiDual_zero_succ,
    sum_minkowskiDual_succ_succ, Fin.cons_zero, Fin.cons_succ]
  have hsum : ∑ j : Fin n, ((Pi.single 0 (1 : ℝ) : Fin n → ℝ) j) ^ 2 = 1 := by
    simp [Pi.single_apply]
  have hX1 : ∑ j : Fin n, (Pi.single 0 (2 : ℝ) : Fin n → ℝ) j *
      (Pi.single 0 (1 : ℝ) : Fin n → ℝ) j = 2 := by simp [Pi.single_apply]
  rw [hsum, hX1]; simp; norm_num

/-- Positive witness: every constant dual metric `fun _ ↦ g₀` satisfies Tataru's nonlinear null
condition. -/
theorem hasNonlinearNullCondition_const (g₀ : Fin (n + 1) → Fin (n + 1) → ℝ) :
    HasNonlinearNullCondition (fun _ ↦ g₀) := by
  intro p ξ _
  have hd : ∀ α β, fderiv ℝ (fun _ : Fin (n + 1) → ℝ ↦ g₀ α β) p = 0 :=
    fun α β ↦ fderiv_const_apply _
  simp [hd]

/-- Negative witness: in dimension `n ≥ 1`, perturbing `m^{00}` by `-p₀` violates Tataru's
nonlinear null condition. -/
theorem not_hasNonlinearNullCondition_perturb [NeZero n] :
    ¬ HasNonlinearNullCondition (fun (p : Fin (n + 1) → ℝ) (α β : Fin (n + 1)) ↦
      if α = 0 ∧ β = 0 then -1 - p 0 else minkowskiDual n α β) := by
  intro h
  set g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun p α β ↦ if α = 0 ∧ β = 0 then -1 - p 0 else minkowskiDual n α β
  set ξ : Fin (n + 1) → ℝ := Fin.cons 1 (Pi.single (0 : Fin n) (1 : ℝ))
  have hp0 : principalSymbol g 0 ξ = 0 := by
    have hg0 : g 0 = minkowskiDual n := by
      ext α β; simp only [g, Pi.zero_apply, sub_zero]
      split_ifs with h0
      · rcases h0 with ⟨rfl, rfl⟩; simp
      · rfl
    have hps : principalSymbol g 0 ξ = principalSymbol (fun _ ↦ minkowskiDual n) 0 ξ := by
      simp [principalSymbol, hg0]
    rw [hps, principalSymbol_minkowskiDual]; simp [ξ, Pi.single_apply]
  have hnull := h 0 ξ hp0
  have hconst : ∀ α β, ¬ (α = 0 ∧ β = 0) → fderiv ℝ (fun q ↦ g q α β) 0 = 0 := fun α β hne ↦ by
    have hfun : (fun q ↦ g q α β) = fun _ ↦ minkowskiDual n α β := by ext q; simp [g, hne]
    rw [hfun]; exact fderiv_const_apply _
  have h00 : ∀ γ : Fin (n + 1),
      fderiv ℝ (fun q ↦ g q 0 0) 0 (Pi.single γ 1) = if γ = 0 then -1 else 0 := fun γ ↦ by
    have hfun : (fun q : Fin (n + 1) → ℝ ↦ g q 0 0) = fun q ↦ (-1 : ℝ) -
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) q := by
      ext q; simp [g]
    rw [hfun, fderiv_fun_sub_apply (fun _ ↦ (-1 : ℝ))
        (fun q ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) q)
        (differentiableAt_const (-1 : ℝ))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0).differentiableAt),
      fderiv_const_apply, ContinuousLinearMap.fderiv]
    simp [Pi.single_apply, eq_comm]; split_ifs <;> ring
  rw [Finset.sum_eq_single 0] at hnull
  · rw [Finset.sum_eq_single 0] at hnull
    · rw [Finset.sum_eq_single 0] at hnull
      · simp [h00, ξ] at hnull
      · intro γ _ hγ; simp [h00, hγ]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro β _ hβ; exact Finset.sum_eq_zero fun γ _ ↦ by simp [hconst 0 β (fun ⟨_, h⟩ ↦ hβ h)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro α _ hα
    exact Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ by
      simp [hconst α β (fun ⟨h, _⟩ ↦ hα h)]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end Witnesses

end TauCeti
