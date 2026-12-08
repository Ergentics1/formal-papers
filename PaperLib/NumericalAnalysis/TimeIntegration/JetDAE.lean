/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.SignatureMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Jet-Prolongation DAEs, Determinant Invariance, and Structural Amenability

Analytic and structural theory of nonlinear differential-algebraic equation (DAE) systems in
infinite-jet form `F i t X = 0` over any nontrivially normed field `𝕜` and finite index type `ι`.
Connects signature bounds to Pryce's system Jacobian `systemJacobian F c d t X`, establishes
Nedialkov–Pryce determinant invariance across tight offset pairs, proves the trajectory chain rule
and Griewank's partial-derivative shift identity for `totalJetDeriv`, and proves invariance of the
system Jacobian and preservation of `S`-amenability under single-row, multi-row, and stagewise DAE
differentiation.

## Main definitions

- `NumericalAnalysis.jetProlong`, `NumericalAnalysis.IsJetDAESolutionOn`,
  `NumericalAnalysis.IsJetDAESolutionNear`: infinite jet prolongation and global/local DAE
  trajectories.
- `NumericalAnalysis.updateJet`, `NumericalAnalysis.partialJet`: coordinate jet updates and
  partial jet derivatives.
- `NumericalAnalysis.HasOrderBound`, `NumericalAnalysis.HasSignatureBound`,
  `NumericalAnalysis.systemJacobian`: order bounds, signature bounds, and Pryce's system Jacobian.
- `NumericalAnalysis.totalJetDeriv`, `NumericalAnalysis.diffRowDAE`,
  `NumericalAnalysis.diffMultiDAE`, `NumericalAnalysis.sssStageEquation`: formal total jet
  derivative, row/multi-row DAE differentiation, and Pryce's stage equations.
- `NumericalAnalysis.IsSAmenableWith`, `NumericalAnalysis.IsSAmenableAt`: structural
  (`S`-)amenability at a jet point.
- `NumericalAnalysis.daeIndexOneJet`, `NumericalAnalysis.daeIndexTwoJet`,
  `NumericalAnalysis.daeCancelledJet`: concrete `Fin 2` real DAE examples illustrating index-1
  and Hessenberg index-2 amenability and numerical Jacobian cancellation.

## Main results

- `NumericalAnalysis.HasSignatureBound.exists_hasOrderBound`,
  `NumericalAnalysis.HasSignatureBound.partialJet_eq_zero_of_lt`,
  `NumericalAnalysis.systemJacobian_eq_zero_of_lt`,
  `NumericalAnalysis.systemJacobian_eq_partialJet_of_eq`: uniform order bounds and signature
  control of Jacobian entries.
- `NumericalAnalysis.det_systemJacobian_eq_zero_of_not_isTightOffsets`,
  `NumericalAnalysis.det_systemJacobian_eq_of_isTightOffsets`,
  `NumericalAnalysis.isTightOffsets_of_det_systemJacobian_ne_zero`: Nedialkov–Pryce determinant
  invariance across tight offset pairs.
- `NumericalAnalysis.totalJetDeriv_eq_sum_range`,
  `NumericalAnalysis.deriv_jetProlong_comp_eq_totalJetDeriv`,
  `NumericalAnalysis.IsJetDAESolutionNear.diffRowDAE`: finite-order truncation, trajectory chain
  rule, and preservation of smooth local solutions under row differentiation.
- `NumericalAnalysis.totalJetDeriv_updateJet_succ`,
  `NumericalAnalysis.partialJet_totalJetDeriv_succ`,
  `NumericalAnalysis.totalJetDeriv_updateJet_of_gt`,
  `NumericalAnalysis.totalJetDeriv_updateJet_of_indep`,
  `NumericalAnalysis.HasOrderBound.totalJetDeriv`: Griewank's affine dependence and
  partial-derivative shift identities.
- `NumericalAnalysis.HasSignatureBound.diffRowDAE`,
  `NumericalAnalysis.HasSignatureBound.diffMultiDAE`,
  `NumericalAnalysis.systemJacobian_diffRowDAE_sub_one`,
  `NumericalAnalysis.systemJacobian_diffRowDAE_shift`,
  `NumericalAnalysis.systemJacobian_diffMultiDAE`,
  `NumericalAnalysis.systemJacobian_diffMultiDAE_toNat`,
  `NumericalAnalysis.partialJet_sssStageEquation`: signature-bound preservation and system
  Jacobian invariance under differentiation and stage formation.
- `NumericalAnalysis.isSAmenableAt_iff_exists_isCanonicalOffsets`,
  `NumericalAnalysis.isSAmenableAt_iff_exists_isNormalizedOffsets`,
  `NumericalAnalysis.IsSAmenableAt.diffRowDAE`,
  `NumericalAnalysis.IsSAmenableWith.diffMultiDAE`,
  `NumericalAnalysis.IsSAmenableAt.diffMultiDAE`,
  `NumericalAnalysis.isSAmenableAt_daeIndexTwoJet`,
  `NumericalAnalysis.exists_jetDAE_witnesses`: equivalences, unconditional preservation of
  structural amenability, and concrete `Fin 2` examples.

## References

- J. D. Pryce, *A simple structural analysis method for DAEs*, BIT Numerical Mathematics **41**
  (2001), no. 2, 364–394, `doi:10.1023/a:1021998624799`.
- P. Kunkel and V. Mehrmann, *Differential-Algebraic Equations: Analysis and Numerical Solution*,
  EMS Textbooks in Mathematics, European Mathematical Society, 2006, `doi:10.4171/017`.
- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, Springer, 1996, `doi:10.1007/978-3-642-05221-7`.
-/

public section

open scoped Topology

namespace NumericalAnalysis

/-! ### Jet prolongation and DAE trajectories -/

section JetProlong

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*}

/-- The infinite jet prolongation `j^∞ x(t)` of a trajectory `x : 𝕜 → ι → 𝕜` at `t : 𝕜`, assigning
to variable `j : ι` and derivative order `d : ℕ` the `d`-th iterated derivative of `s ↦ x s j`. -/
@[expose] noncomputable def jetProlong (x : 𝕜 → ι → 𝕜) (t : 𝕜) (j : ι) (d : ℕ) : 𝕜 :=
  iteratedDeriv d (fun s ↦ x s j) t

theorem jetProlong_def (x : 𝕜 → ι → 𝕜) (t : 𝕜) (j : ι) (d : ℕ) :
    jetProlong x t j d = iteratedDeriv d (fun s ↦ x s j) t := rfl

@[simp, grind =] theorem jetProlong_zero (x : 𝕜 → ι → 𝕜) (t : 𝕜) (j : ι) :
    jetProlong x t j 0 = x t j := by simp [jetProlong]

theorem jetProlong_succ (x : 𝕜 → ι → 𝕜) (t : 𝕜) (j : ι) (d : ℕ) :
    jetProlong x t j (d + 1) = deriv (fun s ↦ jetProlong x s j d) t := by
  simp [jetProlong, iteratedDeriv_succ]

/-- `x : 𝕜 → ι → 𝕜` is a solution of the jet DAE `F` on `U : Set 𝕜` if `F i t (jetProlong x t) = 0`
for all `t ∈ U` and `i : ι`. -/
@[expose] def IsJetDAESolutionOn (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (x : 𝕜 → ι → 𝕜) (U : Set 𝕜) :
    Prop :=
  ∀ t ∈ U, ∀ i, F i t (jetProlong x t) = 0

theorem isJetDAESolutionOn_def (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (x : 𝕜 → ι → 𝕜) (U : Set 𝕜) :
    IsJetDAESolutionOn F x U = ∀ t ∈ U, ∀ i, F i t (jetProlong x t) = 0 := rfl

theorem isJetDAESolutionOn_iff {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {x : 𝕜 → ι → 𝕜} {U : Set 𝕜} :
    IsJetDAESolutionOn F x U ↔ ∀ t ∈ U, ∀ i, F i t (jetProlong x t) = 0 := Iff.rfl

/-- `x : 𝕜 → ι → 𝕜` is a local (germ) solution of the jet DAE `F` near `t₀ : 𝕜` if
`F i t (jetProlong x t) = 0` for all `i` eventually in `𝓝 t₀`. -/
@[expose] def IsJetDAESolutionNear (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (x : 𝕜 → ι → 𝕜) (t₀ : 𝕜) :
    Prop :=
  ∀ᶠ t in 𝓝 t₀, ∀ i, F i t (jetProlong x t) = 0

theorem isJetDAESolutionNear_def (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (x : 𝕜 → ι → 𝕜) (t₀ : 𝕜) :
    IsJetDAESolutionNear F x t₀ = ∀ᶠ t in 𝓝 t₀, ∀ i, F i t (jetProlong x t) = 0 := rfl

theorem isJetDAESolutionNear_iff {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {x : 𝕜 → ι → 𝕜} {t₀ : 𝕜} :
    IsJetDAESolutionNear F x t₀ ↔ ∀ᶠ t in 𝓝 t₀, ∀ i, F i t (jetProlong x t) = 0 := Iff.rfl

theorem IsJetDAESolutionOn.isJetDAESolutionNear
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {x : 𝕜 → ι → 𝕜} {U : Set 𝕜} {t₀ : 𝕜}
    (hsol : IsJetDAESolutionOn F x U) (hU : U ∈ 𝓝 t₀) : IsJetDAESolutionNear F x t₀ :=
  Filter.eventually_of_mem hU hsol

end JetProlong

/-! ### Coordinate jet updates, order bounds, and signature bounds -/

section UpdateAndOrderBound

variable {𝕜 ι : Type*} [DecidableEq ι]

/-- Replace jet coordinate `(j, d)` of `X : ι → ℕ → 𝕜` with `w : 𝕜`, leaving all other coordinates
unchanged. -/
@[expose] def updateJet (X : ι → ℕ → 𝕜) (j : ι) (d : ℕ) (w : 𝕜) : ι → ℕ → 𝕜 :=
  Function.update X j (Function.update (X j) d w)

theorem updateJet_def (X : ι → ℕ → 𝕜) (j : ι) (d : ℕ) (w : 𝕜) :
    updateJet X j d w = Function.update X j (Function.update (X j) d w) := rfl

@[simp, grind =] theorem updateJet_self (X : ι → ℕ → 𝕜) (j : ι) (d : ℕ) :
    updateJet X j d (X j d) = X := by simp [updateJet]

@[simp, grind =] theorem updateJet_apply_self (X : ι → ℕ → 𝕜) (j : ι) (d : ℕ) (w : 𝕜) :
    updateJet X j d w j d = w := by simp [updateJet]

@[simp, grind =] theorem updateJet_ne_var {j j' : ι} (h : j' ≠ j) (X : ι → ℕ → 𝕜)
    (d d' : ℕ) (w : 𝕜) : updateJet X j d w j' d' = X j' d' := by simp [updateJet, h]

@[simp, grind =] theorem updateJet_ne_ord {d d' : ℕ} (h : d' ≠ d) (X : ι → ℕ → 𝕜)
    (j : ι) (w : 𝕜) : updateJet X j d w j d' = X j d' := by simp [updateJet, h]

@[simp, grind =] theorem updateJet_idem (X : ι → ℕ → 𝕜) (j : ι) (d : ℕ) (w₁ w₂ : 𝕜) :
    updateJet (updateJet X j d w₁) j d w₂ = updateJet X j d w₂ := by
  ext j' d'; by_cases hj : j' = j
  · subst hj; by_cases hd : d' = d <;> simp [hd]
  · simp [hj]

private lemma updateJet_apply_of_ne {j j' : ι} {d d' : ℕ} (h : j' ≠ j ∨ d' ≠ d)
    (X : ι → ℕ → 𝕜) (w : 𝕜) : updateJet X j d w j' d' = X j' d' := by
  rcases h with hj | hd
  · exact updateJet_ne_var hj X d d' w
  · by_cases hj : j' = j
    · subst hj; exact updateJet_ne_ord hd X j' w
    · exact updateJet_ne_var hj X d d' w

/-- Updates at distinct jet coordinates `(j₁, d₁) ≠ (j₂, d₂)` commute. -/
theorem updateJet_comm {j₁ j₂ : ι} {d₁ d₂ : ℕ} (h : j₁ ≠ j₂ ∨ d₁ ≠ d₂)
    (X : ι → ℕ → 𝕜) (w₁ w₂ : 𝕜) : updateJet (updateJet X j₁ d₁ w₁) j₂ d₂ w₂ =
      updateJet (updateJet X j₂ d₂ w₂) j₁ d₁ w₁ := by
  ext j d
  by_cases hj₂ : j = j₂ <;> by_cases hj₁ : j = j₁ <;>
    by_cases hd₂ : d = d₂ <;> by_cases hd₁ : d = d₁ <;> subst_vars <;> simp_all

/-- `g` has order bound `M : ℕ` if it is independent of all coordinates `(j, d)` with `M < d`. -/
@[expose] def HasOrderBound (g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (M : ℕ) : Prop :=
  ∀ j d, M < d → ∀ t X w, g t (updateJet X j d w) = g t X

theorem hasOrderBound_def (g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (M : ℕ) :
    HasOrderBound g M = ∀ j d, M < d → ∀ t X w, g t (updateJet X j d w) = g t X := rfl

theorem hasOrderBound_iff {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {M : ℕ} :
    HasOrderBound g M ↔ ∀ j d, M < d → ∀ t X w, g t (updateJet X j d w) = g t X := Iff.rfl

theorem HasOrderBound.mono {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {M N : ℕ}
    (hg : HasOrderBound g M) (hMN : M ≤ N) : HasOrderBound g N :=
  fun j d hd ↦ hg j d (hMN.trans_lt hd)

/-- A jet DAE `F` satisfies the signature bound of `S : Matrix ι ι (WithBot ℤ)` if `S` has
nonnegative finite entries and `F i` is independent of `(j, d)` whenever `S i j < d`. -/
@[expose] def HasSignatureBound (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (S : Matrix ι ι (WithBot ℤ)) :
    Prop :=
  IsNonnegSignature S ∧
    ∀ i j (d : ℕ), S i j < ((d : ℤ) : WithBot ℤ) → ∀ t X w, F i t (updateJet X j d w) = F i t X

theorem hasSignatureBound_def (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (S : Matrix ι ι (WithBot ℤ)) :
    HasSignatureBound F S =
      (IsNonnegSignature S ∧ ∀ i j (d : ℕ), S i j < ((d : ℤ) : WithBot ℤ) →
        ∀ t X w, F i t (updateJet X j d w) = F i t X) := rfl

theorem hasSignatureBound_iff {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {S : Matrix ι ι (WithBot ℤ)} : HasSignatureBound F S ↔
      IsNonnegSignature S ∧ ∀ i j (d : ℕ), S i j < ((d : ℤ) : WithBot ℤ) →
        ∀ t X w, F i t (updateJet X j d w) = F i t X := Iff.rfl

theorem HasSignatureBound.isNonnegSignature
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) : IsNonnegSignature S := hF.1

/-- Over a finite index type `ι`, `HasSignatureBound F S` implies a uniform finite order bound `M`
shared by all equations `F i`. -/
theorem HasSignatureBound.exists_hasOrderBound [Finite ι]
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)} (hF : HasSignatureBound F S) :
    ∃ M : ℕ, ∀ i, HasOrderBound (F i) M := by
  cases nonempty_fintype ι
  let entryNat : ι × ι → ℕ := fun p ↦ match S p.1 p.2 with | ⊥ => 0 | (z : ℤ) => z.toNat
  refine ⟨Finset.univ.sup entryNat, fun i j d hd t X w ↦ hF.2 i j d ?_ t X w⟩
  have hlt_nat : entryNat (i, j) < d :=
    (Finset.le_sup (f := entryNat) (Finset.mem_univ (i, j))).trans_lt hd
  by_cases hbot : S i j = ⊥
  · rw [hbot]; exact WithBot.bot_lt_coe (d : ℤ)
  · obtain ⟨m, hm⟩ := hF.1.exists_nat_of_ne_bot hbot
    have hent : entryNat (i, j) = m := by simp [entryNat, hm]
    rw [hm]; exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (hent ▸ hlt_nat))

end UpdateAndOrderBound

/-! ### Partial jet derivatives and system Jacobian -/

section PartialAndJacobian

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [DecidableEq ι]

/-- Partial derivative of `g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜` with respect to jet coordinate `X j d` at
`(t, X)`. -/
@[expose] noncomputable def partialJet (g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (j : ι) (d : ℕ)
    (t : 𝕜) (X : ι → ℕ → 𝕜) : 𝕜 := deriv (fun w ↦ g t (updateJet X j d w)) (X j d)

theorem partialJet_def (g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (j : ι) (d : ℕ) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    partialJet g j d t X = deriv (fun w ↦ g t (updateJet X j d w)) (X j d) := rfl

/-- If `g t` does not depend on coordinate `(j, d)` along `X`, its partial jet derivative is `0`. -/
theorem partialJet_eq_zero_of_indep {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {j : ι} {d : ℕ}
    {t : 𝕜} {X : ι → ℕ → 𝕜} (hind : ∀ w, g t (updateJet X j d w) = g t X) :
    partialJet g j d t X = 0 := by
  rw [partialJet_def, show (fun w ↦ g t (updateJet X j d w)) = fun _ ↦ g t X from funext hind,
    deriv_const]

@[simp] theorem partialJet_const (c : 𝕜) (j : ι) (d : ℕ) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    partialJet (fun _ _ ↦ c) j d t X = 0 := deriv_const (X j d) c

@[simp] theorem partialJet_const_mul (c : 𝕜) (g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜)
    (j : ι) (d : ℕ) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    partialJet (fun s Y ↦ c * g s Y) j d t X = c * partialJet g j d t X := deriv_const_mul_field c

@[simp] theorem partialJet_neg (g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (j : ι) (d : ℕ) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    partialJet (fun s Y ↦ -g s Y) j d t X = -partialJet g j d t X := deriv.neg

theorem partialJet_add {g₁ g₂ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {j : ι} {d : ℕ} {t : 𝕜} {X : ι → ℕ → 𝕜}
    (h₁ : DifferentiableAt 𝕜 (fun w ↦ g₁ t (updateJet X j d w)) (X j d))
    (h₂ : DifferentiableAt 𝕜 (fun w ↦ g₂ t (updateJet X j d w)) (X j d)) :
    partialJet (fun s Y ↦ g₁ s Y + g₂ s Y) j d t X =
      partialJet g₁ j d t X + partialJet g₂ j d t X := deriv_add h₁ h₂

theorem partialJet_sub {g₁ g₂ : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {j : ι} {d : ℕ} {t : 𝕜} {X : ι → ℕ → 𝕜}
    (h₁ : DifferentiableAt 𝕜 (fun w ↦ g₁ t (updateJet X j d w)) (X j d))
    (h₂ : DifferentiableAt 𝕜 (fun w ↦ g₂ t (updateJet X j d w)) (X j d)) :
    partialJet (fun s Y ↦ g₁ s Y - g₂ s Y) j d t X =
      partialJet g₁ j d t X - partialJet g₂ j d t X := deriv_sub h₁ h₂

@[simp] theorem partialJet_coord_self (j : ι) (d : ℕ) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    partialJet (fun _ Y ↦ Y j d) j d t X = 1 := by simp [partialJet]

theorem partialJet_coord_of_ne {j j' : ι} {d d' : ℕ} (h : j' ≠ j ∨ d' ≠ d)
    (t : 𝕜) (X : ι → ℕ → 𝕜) : partialJet (fun _ Y ↦ Y j' d') j d t X = 0 :=
  partialJet_eq_zero_of_indep (updateJet_apply_of_ne h X)

theorem HasOrderBound.partialJet_eq_zero_of_lt {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {M : ℕ}
    (hg : HasOrderBound g M) (j : ι) {d : ℕ} (hd : M < d) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    partialJet g j d t X = 0 := partialJet_eq_zero_of_indep (hg j d hd t X)

/-- Any partial jet derivative of `F i` strictly above the signature entry `S i j` vanishes. -/
theorem HasSignatureBound.partialJet_eq_zero_of_lt
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {i j : ι} {d : ℕ}
    (hlt : S i j < ((d : ℤ) : WithBot ℤ)) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    partialJet (F i) j d t X = 0 := partialJet_eq_zero_of_indep (hF.2 i j d hlt t X)

private lemma finsum_partialJet_eq_sum_range {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {j : ι} {M : ℕ}
    {t : 𝕜} {X Z : ι → ℕ → 𝕜} (hzero : ∀ d > M, partialJet g j d t X = 0) :
    ∑ᶠ d : ℕ, partialJet g j d t X * Z j (d + 1) =
      ∑ d ∈ Finset.range (M + 1), partialJet g j d t X * Z j (d + 1) := by
  refine finsum_eq_sum_of_support_subset _ (s := Finset.range (M + 1)) fun d hd ↦ ?_
  rw [Function.mem_support] at hd
  rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
  by_contra! hgt; exact hd (by rw [hzero d hgt, zero_mul])

private lemma partialJet_updateJet_eq_of_indep_gt {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {j₀ : ι} {d₀ m : ℕ}
    (hg : ∀ k > d₀, ∀ t X w, g t (updateJet X j₀ k w) = g t X) (hm : d₀ < m)
    (j : ι) (d : ℕ) (t : 𝕜) (X : ι → ℕ → 𝕜) (w : 𝕜) :
    partialJet g j d t (updateJet X j₀ m w) = partialJet g j d t X := by
  by_cases hjd : j = j₀ ∧ d = m
  · obtain ⟨rfl, rfl⟩ := hjd
    rw [partialJet_eq_zero_of_indep fun u ↦ by rw [updateJet_idem, hg d hm t X u, hg d hm t X w],
      partialJet_eq_zero_of_indep (hg d hm t X)]
  · have hor : j₀ ≠ j ∨ m ≠ d := by
      by_cases hj : j = j₀
      · exact Or.inr fun hd ↦ hjd ⟨hj, hd.symm⟩
      · exact Or.inl (Ne.symm hj)
    have hpt : updateJet X j₀ m w j d = X j d :=
      updateJet_apply_of_ne (hor.imp Ne.symm Ne.symm) X w
    have hfun : (fun u ↦ g t (updateJet (updateJet X j₀ m w) j d u)) =
        fun u ↦ g t (updateJet X j d u) := by
      ext u; rw [updateJet_comm hor, hg m hm t (updateJet X j d u) w]
    rw [partialJet_def, partialJet_def, hpt, hfun]

/-- Pryce's system Jacobian `J(c, d)` of `F` at `(t, X)`, with `(i, j)` entry equal to
`partialJet (F i) j (d j - c i).toNat t X` when `0 ≤ d j - c i` and `0` otherwise. -/
@[expose] noncomputable def systemJacobian (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (c d : ι → ℤ)
    (t : 𝕜) (X : ι → ℕ → 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j ↦
    if 0 ≤ d j - c i then partialJet (F i) j (d j - c i).toNat t X else 0

theorem systemJacobian_def (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (c d : ι → ℤ) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    systemJacobian F c d t X = Matrix.of fun i j ↦
      if 0 ≤ d j - c i then partialJet (F i) j (d j - c i).toNat t X else 0 := rfl

@[simp, grind =] theorem systemJacobian_apply (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (c d : ι → ℤ)
    (t : 𝕜) (X : ι → ℕ → 𝕜) (i j : ι) : systemJacobian F c d t X i j =
      if 0 ≤ d j - c i then partialJet (F i) j (d j - c i).toNat t X else 0 := rfl

@[simp] theorem systemJacobian_add_const (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (c d : ι → ℤ) (m : ℤ)
    (t : 𝕜) (X : ι → ℕ → 𝕜) :
    systemJacobian F (fun i ↦ c i + m) (fun j ↦ d j + m) t X = systemJacobian F c d t X := by
  ext i j; simp [show (d j + m) - (c i + m) = d j - c i by ring]

/-- Whenever `S i j < d j - c i`, the `(i, j)` entry of `systemJacobian F c d t X` vanishes. -/
theorem systemJacobian_eq_zero_of_lt {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} {i j : ι}
    (hlt : S i j < ((d j - c i : ℤ) : WithBot ℤ)) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    systemJacobian F c d t X i j = 0 := by
  rw [systemJacobian_apply]; split_ifs with hnn
  · exact hF.partialJet_eq_zero_of_lt ((Int.toNat_of_nonneg hnn).symm ▸ hlt) t X
  · rfl

/-- Whenever `S i j = d j - c i` under `HasSignatureBound F S`, `0 ≤ d j - c i` holds automatically
and `systemJacobian F c d t X i j = partialJet (F i) j (d j - c i).toNat t X`. -/
theorem systemJacobian_eq_partialJet_of_eq
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} {i j : ι}
    (heq : S i j = ((d j - c i : ℤ) : WithBot ℤ)) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    systemJacobian F c d t X i j = partialJet (F i) j (d j - c i).toNat t X := by
  have hnn : 0 ≤ d j - c i :=
    WithBot.coe_le_coe.mp (heq ▸ hF.1.nonneg_of_ne_bot (heq ▸ WithBot.coe_ne_bot))
  rw [systemJacobian_apply]; split_ifs; rfl

end PartialAndJacobian

/-! ### Nedialkov–Pryce determinant invariance, total jet derivative, and amenability -/

section FintypeSystem

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_eq_sum_perm_row (M : Matrix ι ι 𝕜) :
    M.det = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, M i (σ i) := by
  rw [Matrix.det_apply]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm ι))
    fun σ : Equiv.Perm ι ↦ Equiv.Perm.sign σ • ∏ i, M (σ i) i).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change Equiv.Perm.sign σ⁻¹ • ∏ i, M (σ⁻¹ i) i = Equiv.Perm.sign σ • ∏ i, M i (σ i)
  rw [Equiv.Perm.sign_inv]; congr 1
  exact (Equiv.prod_comp σ fun i ↦ M (σ⁻¹ i) i).symm.trans (Finset.prod_congr rfl fun _ _ ↦ by simp)

private lemma prod_systemJacobian_eq_zero_of_not_forall_eq
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    {σ : Equiv.Perm ι} (hnot : ¬ ∀ i, S i (σ i) = ((d (σ i) - c i : ℤ) : WithBot ℤ))
    (t : 𝕜) (X : ι → ℕ → 𝕜) : ∏ i, systemJacobian F c d t X i (σ i) = 0 := by
  push Not at hnot; rcases hnot with ⟨i₀, hi₀⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
    (systemJacobian_eq_zero_of_lt hF (lt_of_le_of_ne (hv.entry_le i₀ (σ i₀)) hi₀) t X)

/-- For any feasible offset pair `(c, d)` that is not tight for `S`, the determinant of the system
Jacobian vanishes identically. -/
theorem det_systemJacobian_eq_zero_of_not_isTightOffsets
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    (hnot : ¬ IsTightOffsets S c d) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    (systemJacobian F c d t X).det = 0 := by
  rw [det_eq_sum_perm_row]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hne : ¬ ∀ i, S i (σ i) = ((d (σ i) - c i : ℤ) : WithBot ℤ) := fun hall ↦
    hnot (isHighestValTransversal_and_isTightOffsets_of_forall_eq hv hall).2
  rw [prod_systemJacobian_eq_zero_of_not_forall_eq hF hv hne t X, smul_zero]

/-- Nedialkov–Pryce determinant invariance: any two tight offset pairs `(c, d)` and `(c', d')` of
`S` yield the exact same determinant `(systemJacobian F c d t X).det`. -/
theorem det_systemJacobian_eq_of_isTightOffsets
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d c' d' : ι → ℤ}
    (ht : IsTightOffsets S c d) (ht' : IsTightOffsets S c' d') (t : 𝕜) (X : ι → ℕ → 𝕜) :
    (systemJacobian F c d t X).det = (systemJacobian F c' d' t X).det := by
  rw [det_eq_sum_perm_row, det_eq_sum_perm_row]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : IsHighestValTransversal S σ
  · congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have heq := (isTightOffsets_and_isHighestValTransversal_iff ht.1 hσ).mp ht i
    have heq' := (isTightOffsets_and_isHighestValTransversal_iff ht'.1 hσ).mp ht' i
    rw [systemJacobian_eq_partialJet_of_eq hF heq, systemJacobian_eq_partialJet_of_eq hF heq',
      WithBot.coe_inj.mp (heq.symm.trans heq')]
  · rw [prod_systemJacobian_eq_zero_of_not_forall_eq hF ht.1
        (fun h ↦ hσ (isHighestValTransversal_and_isTightOffsets_of_forall_eq ht.1 h).1) t X,
      prod_systemJacobian_eq_zero_of_not_forall_eq hF ht'.1
        (fun h ↦ hσ (isHighestValTransversal_and_isTightOffsets_of_forall_eq ht'.1 h).1) t X]

/-- If `(c, d)` is feasible for `S` and `(systemJacobian F c d t X).det ≠ 0`, then `(c, d)` is
tight for `S` and `sigVal S ≠ ⊥`. -/
theorem isTightOffsets_of_det_systemJacobian_ne_zero
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    {t : 𝕜} {X : ι → ℕ → 𝕜} (hdet : (systemJacobian F c d t X).det ≠ 0) :
    IsTightOffsets S c d ∧ sigVal S ≠ ⊥ := by
  have ht : IsTightOffsets S c d := by
    by_contra hnot; exact hdet (det_systemJacobian_eq_zero_of_not_isTightOffsets hF hv hnot t X)
  exact ⟨ht, ht.sigVal_ne_bot⟩

/-! ### Formal total jet derivative, trajectory chain rule, and Griewank shift -/

/-- The formal total time derivative `D_t g` on the infinite jet space, combining the explicit
time partial derivative with `∑ j, ∑ᶠ d, partialJet g j d t X * X j (d + 1)`. -/
@[expose] noncomputable def totalJetDeriv (g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (t : 𝕜) (X : ι → ℕ → 𝕜) : 𝕜 :=
  deriv (fun s ↦ g s X) t + ∑ j, ∑ᶠ d : ℕ, partialJet g j d t X * X j (d + 1)

theorem totalJetDeriv_def (g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    totalJetDeriv g t X =
      deriv (fun s ↦ g s X) t + ∑ j, ∑ᶠ d : ℕ, partialJet g j d t X * X j (d + 1) := rfl

/-- Under `HasOrderBound g M`, the inner `finsum` in `totalJetDeriv g` reduces to a finite sum over
`Finset.range (M + 1)`. -/
theorem totalJetDeriv_eq_sum_range {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {M : ℕ}
    (hg : HasOrderBound g M) (t : 𝕜) (X : ι → ℕ → 𝕜) : totalJetDeriv g t X =
      deriv (fun s ↦ g s X) t +
        ∑ j, ∑ d ∈ Finset.range (M + 1), partialJet g j d t X * X j (d + 1) := by
  rw [totalJetDeriv_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    finsum_partialJet_eq_sum_range fun d hd ↦ hg.partialJet_eq_zero_of_lt j hd t X

/-- Trajectory chain rule: when `g` factors through a Fréchet-differentiable map
`G : 𝕜 × (ι → Fin (M + 1) → 𝕜) → 𝕜` and `x` has differentiable iterated derivatives up to order
`M` at `t`, `deriv (fun s ↦ g s (jetProlong x s)) t = totalJetDeriv g t (jetProlong x t)`. -/
theorem deriv_jetProlong_comp_eq_totalJetDeriv
    {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {M : ℕ} {G : 𝕜 × (ι → Fin (M + 1) → 𝕜) → 𝕜}
    (hg : ∀ s X, g s X = G (s, fun j k ↦ X j k.1)) {x : 𝕜 → ι → 𝕜} {t : 𝕜}
    (hG : DifferentiableAt 𝕜 G (t, fun j k ↦ jetProlong x t j k.1))
    (hx : ∀ j k, k ≤ M → DifferentiableAt 𝕜 (iteratedDeriv k (fun s ↦ x s j)) t) :
    deriv (fun s ↦ g s (jetProlong x s)) t = totalJetDeriv g t (jetProlong x t) := by
  let Y₀ : ι → Fin (M + 1) → 𝕜 := fun j k ↦ jetProlong x t j k.1
  let V : ι → Fin (M + 1) → 𝕜 := fun j k ↦ jetProlong x t j (k.1 + 1)
  let L := fderiv 𝕜 G (t, Y₀)
  have hfderiv : HasFDerivAt G L (t, Y₀) := hG.hasFDerivAt
  -- Step 1: differentiate the finite-order trajectory curve and apply the Fréchet chain rule.
  have hΨ : HasDerivAt (fun s ↦ fun j (k : Fin (M + 1)) ↦ jetProlong x s j k.1) V t := by
    refine hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mpr fun k ↦ ?_
    have hd := (hx j k.1 (Nat.lt_succ_iff.mp k.2)).hasDerivAt
    rwa [← iteratedDeriv_succ] at hd
  have hcomp : HasDerivAt (fun s ↦ G (s, fun j k ↦ jetProlong x s j k.1)) (L (1, V)) t :=
    hfderiv.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hΨ)
  have hlhs : deriv (fun s ↦ g s (jetProlong x s)) t = L (1, V) := by
    rw [show (fun s ↦ g s (jetProlong x s)) = fun s ↦ G (s, fun j k ↦ jetProlong x s j k.1) from
      funext fun s ↦ hg s _, hcomp.deriv]
  -- Step 2: identify the explicit time derivative and each coordinate partial jet derivative.
  have htime : deriv (fun s ↦ g s (jetProlong x t)) t = L (1, 0) := by
    have ht_der : HasDerivAt (fun s ↦ G (s, Y₀)) (L (1, 0)) t :=
      hfderiv.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t Y₀))
    rw [show (fun s ↦ g s (jetProlong x t)) = fun s ↦ G (s, Y₀) from funext fun s ↦ hg s _,
      ht_der.deriv]
  have hpart : ∀ j (k : Fin (M + 1)),
      partialJet g j k.1 t (jetProlong x t) = L (0, Pi.single j (Pi.single k 1)) := by
    intro j k
    let e : ι → Fin (M + 1) → 𝕜 := Pi.single j (Pi.single k 1)
    have hfun : (fun w ↦ g t (updateJet (jetProlong x t) j k.1 w)) =
        fun w ↦ G (t, Y₀ + (w - Y₀ j k) • e) := by
      ext w; rw [hg]; congr 2; ext j' k'
      by_cases hj : j' = j
      · subst hj
        by_cases hk : k' = k
        · subst hk; simp [Y₀, e]
        · simp [Y₀, e, hk, show k'.1 ≠ k.1 from fun h ↦ hk (Fin.ext h)]
      · simp [Y₀, e, hj]
    have hlin : HasDerivAt (fun w ↦ Y₀ + (w - Y₀ j k) • e) e (Y₀ j k) := by
      have hd := (hasDerivAt_const (Y₀ j k) Y₀).add
        (((hasDerivAt_id (Y₀ j k)).sub_const (Y₀ j k)).smul_const e)
      rwa [one_smul, zero_add] at hd
    have hf₀ : HasFDerivAt G L (t, Y₀ + (Y₀ j k - Y₀ j k) • e) := by simpa using hfderiv
    have hw_der := hf₀.comp_hasDerivAt (Y₀ j k) ((hasDerivAt_const (Y₀ j k) t).prodMk hlin)
    rw [partialJet_def, hfun]; exact hw_der.deriv
  -- Step 3: expand `(1, V)` in the standard basis and match `totalJetDeriv_eq_sum_range`.
  have hord : HasOrderBound g M := fun j d hd s X w ↦ by
    rw [hg, hg]; congr 2; ext j' k
    by_cases hj : j' = j
    · subst hj; exact updateJet_ne_ord (ne_of_lt (k.2.trans_le hd)) X j' w
    · exact updateJet_ne_var hj X d k.1 w
  have hdecomp : (1, V) = (1, 0) +
      ∑ j : ι, ∑ k : Fin (M + 1), V j k • ((0 : 𝕜), Pi.single j (Pi.single k (1 : 𝕜))) := by
    ext <;> [simp [Prod.fst_sum]; simp [Prod.snd_sum, Pi.single_apply]]
  rw [hlhs, totalJetDeriv_eq_sum_range hord, htime, hdecomp, map_add, map_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, hpart j k, mul_comm]

/-- Griewank's affine dependence identity: if `g` is independent of `(j₀, k)` for all `k > d₀`,
then `totalJetDeriv g t (updateJet X j₀ (d₀ + 1) w)` is affine in `w` with slope
`partialJet g j₀ d₀ t X`. -/
theorem totalJetDeriv_updateJet_succ {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {j₀ : ι} {d₀ : ℕ}
    (hg : ∀ k > d₀, ∀ t X w, g t (updateJet X j₀ k w) = g t X) (t : 𝕜) (X : ι → ℕ → 𝕜) (w : 𝕜) :
    totalJetDeriv g t (updateJet X j₀ (d₀ + 1) w) =
      totalJetDeriv g t X + partialJet g j₀ d₀ t X * (w - X j₀ (d₀ + 1)) := by
  have hm : d₀ < d₀ + 1 := Nat.lt_succ_self d₀
  have hzero : ∀ d > d₀, partialJet g j₀ d t X = 0 := fun d hd ↦
    partialJet_eq_zero_of_indep (hg d hd t X)
  rw [totalJetDeriv_def, totalJetDeriv_def,
    show (fun s ↦ g s (updateJet X j₀ (d₀ + 1) w)) = fun s ↦ g s X from
      funext fun s ↦ hg (d₀ + 1) hm s X w]
  let Y := updateJet X j₀ (d₀ + 1) w
  -- Step 1: all `j ≠ j₀` summands are invariant under updating `(j₀, d₀ + 1)`.
  have herase : ∑ j ∈ Finset.univ.erase j₀, ∑ᶠ d, partialJet g j d t Y * Y j (d + 1) =
      ∑ j ∈ Finset.univ.erase j₀, ∑ᶠ d, partialJet g j d t X * X j (d + 1) :=
    Finset.sum_congr rfl fun j hj ↦ finsum_congr fun d ↦ by
      dsimp only [Y]
      rw [partialJet_updateJet_eq_of_indep_gt hg hm, updateJet_ne_var (Finset.mem_erase.mp hj).1]
  -- Step 2: isolate the single shifted `d = d₀` term in the `j = j₀` finite sum.
  have hj₀_lhs : ∑ᶠ d, partialJet g j₀ d t Y * Y j₀ (d + 1) =
      (∑ d ∈ Finset.range d₀, partialJet g j₀ d t X * X j₀ (d + 1)) +
        partialJet g j₀ d₀ t X * w := by
    rw [show (∑ᶠ d, partialJet g j₀ d t Y * Y j₀ (d + 1)) =
          ∑ᶠ d, partialJet g j₀ d t X * Y j₀ (d + 1) from
        finsum_congr fun d ↦ by dsimp only [Y]; rw [partialJet_updateJet_eq_of_indep_gt hg hm],
      finsum_partialJet_eq_sum_range hzero, Finset.sum_range_succ]
    dsimp only [Y]; rw [updateJet_apply_self]; congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hne : d + 1 ≠ d₀ + 1 := by have := Finset.mem_range.mp hd; omega
    rw [updateJet_ne_ord hne]
  have hj₀_rhs : ∑ᶠ d, partialJet g j₀ d t X * X j₀ (d + 1) =
      (∑ d ∈ Finset.range d₀, partialJet g j₀ d t X * X j₀ (d + 1)) +
        partialJet g j₀ d₀ t X * X j₀ (d₀ + 1) := by
    rw [finsum_partialJet_eq_sum_range hzero, Finset.sum_range_succ]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
    ← Finset.sum_erase_add Finset.univ (fun j ↦ ∑ᶠ d, partialJet g j d t X * X j (d + 1))
      (Finset.mem_univ j₀), herase, hj₀_lhs, hj₀_rhs]; ring

/-- Griewank's partial-derivative shift lemma: if `g` is independent of `(j₀, k)` for all `k > d₀`,
then `partialJet (totalJetDeriv g) j₀ (d₀ + 1) t X = partialJet g j₀ d₀ t X`. -/
theorem partialJet_totalJetDeriv_succ {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {j₀ : ι} {d₀ : ℕ}
    (hg : ∀ k > d₀, ∀ t X w, g t (updateJet X j₀ k w) = g t X) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    partialJet (totalJetDeriv g) j₀ (d₀ + 1) t X = partialJet g j₀ d₀ t X := by
  have hd := (hasDerivAt_const (X j₀ (d₀ + 1)) (totalJetDeriv g t X)).add
    (((hasDerivAt_id (X j₀ (d₀ + 1))).sub_const (X j₀ (d₀ + 1))).const_mul
      (partialJet g j₀ d₀ t X))
  rw [mul_one, zero_add] at hd
  rw [partialJet_def, funext (totalJetDeriv_updateJet_succ hg t X)]; exact hd.deriv

/-- If `g` is independent of `(j₀, k)` for all `k > d₀`, then `totalJetDeriv g` is independent of
`(j₀, k)` for all `k > d₀ + 1`. -/
theorem totalJetDeriv_updateJet_of_gt {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {j₀ : ι} {d₀ : ℕ}
    (hg : ∀ k > d₀, ∀ t X w, g t (updateJet X j₀ k w) = g t X)
    {k : ℕ} (hk : d₀ + 1 < k) (t : 𝕜) (X : ι → ℕ → 𝕜) (w : 𝕜) :
    totalJetDeriv g t (updateJet X j₀ k w) = totalJetDeriv g t X := by
  have hk0 : d₀ < k := Nat.lt_of_succ_lt hk
  rw [totalJetDeriv_def, totalJetDeriv_def,
    show (fun s ↦ g s (updateJet X j₀ k w)) = fun s ↦ g s X from funext fun s ↦ hg k hk0 s X w]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ finsum_congr fun d ↦ ?_
  rw [partialJet_updateJet_eq_of_indep_gt hg hk0]
  by_cases hj : j = j₀
  · subst hj
    by_cases hd : d + 1 = k
    · rw [partialJet_eq_zero_of_indep (hg d (by omega) t X), zero_mul, zero_mul]
    · rw [updateJet_ne_ord hd]
  · rw [updateJet_ne_var hj]

/-- If `g` is completely independent of variable `j₀` across all derivative orders, then so is
`totalJetDeriv g`. -/
theorem totalJetDeriv_updateJet_of_indep {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {j₀ : ι}
    (hg : ∀ k t X w, g t (updateJet X j₀ k w) = g t X) (k : ℕ) (t : 𝕜) (X : ι → ℕ → 𝕜) (w : 𝕜) :
    totalJetDeriv g t (updateJet X j₀ k w) = totalJetDeriv g t X := by
  rw [totalJetDeriv_def, totalJetDeriv_def,
    show (fun s ↦ g s (updateJet X j₀ k w)) = fun s ↦ g s X from funext fun s ↦ hg k s X w]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ finsum_congr fun d ↦ ?_
  by_cases hj : j = j₀
  · subst hj
    rw [partialJet_eq_zero_of_indep (hg d t (updateJet X j k w)),
      partialJet_eq_zero_of_indep (hg d t X), zero_mul, zero_mul]
  · have hfun : (fun u ↦ g t (updateJet (updateJet X j₀ k w) j d u)) =
        fun u ↦ g t (updateJet X j d u) := by
      ext u; rw [updateJet_comm (Or.inl (Ne.symm hj)), hg k t (updateJet X j d u) w]
    rw [partialJet_def, partialJet_def, updateJet_ne_var hj X k d w, hfun, updateJet_ne_var hj]

/-- `totalJetDeriv` increments a uniform order bound `M` to `M + 1`. -/
theorem HasOrderBound.totalJetDeriv {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {M : ℕ}
    (hg : HasOrderBound g M) : HasOrderBound (NumericalAnalysis.totalJetDeriv g) (M + 1) :=
  fun j _ hd ↦ totalJetDeriv_updateJet_of_gt (hg j) hd

private lemma iterate_totalJetDeriv_indep_gt {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {j₀ : ι} {d₀ : ℕ}
    (m : ℕ) (hg : ∀ k > d₀, ∀ t X w, g t (updateJet X j₀ k w) = g t X) : ∀ k > d₀ + m, ∀ t X w,
      (totalJetDeriv^[m] g) t (updateJet X j₀ k w) = (totalJetDeriv^[m] g) t X := by
  induction m with
  | zero => simpa using hg
  | succ m ih =>
    intro k hk t X w; rw [Function.iterate_succ_apply']
    exact totalJetDeriv_updateJet_of_gt ih (by omega) t X w

private lemma partialJet_iterate_totalJetDeriv_add {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {j₀ : ι} {d₀ : ℕ}
    (m : ℕ) (hg : ∀ k > d₀, ∀ t X w, g t (updateJet X j₀ k w) = g t X) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    partialJet (totalJetDeriv^[m] g) j₀ (d₀ + m) t X = partialJet g j₀ d₀ t X := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Nat.add_succ,
      partialJet_totalJetDeriv_succ (iterate_totalJetDeriv_indep_gt m hg), ih]

/-! ### Single-row and multi-row DAE differentiation -/

/-- Replace equation `r : ι` of a jet DAE `F` by `totalJetDeriv (F r)`. -/
@[expose] noncomputable def diffRowDAE (r : ι) (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 := Function.update F r (totalJetDeriv (F r))

theorem diffRowDAE_def (r : ι) (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    diffRowDAE r F = Function.update F r (totalJetDeriv (F r)) := rfl

@[simp, grind =] theorem diffRowDAE_self (r : ι) (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    diffRowDAE r F r = totalJetDeriv (F r) := Function.update_self r _ F

@[simp, grind =] theorem diffRowDAE_of_ne {r i : ι} (h : i ≠ r) (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    diffRowDAE r F i = F i := Function.update_of_ne h _ F

/-- Smooth local solutions of `F` near `t₀` remain local solutions of `diffRowDAE r F` near `t₀`. -/
theorem IsJetDAESolutionNear.diffRowDAE {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {x : 𝕜 → ι → 𝕜} {t₀ : 𝕜}
    (hsol : IsJetDAESolutionNear F x t₀) (r : ι) {M : ℕ} {G : 𝕜 × (ι → Fin (M + 1) → 𝕜) → 𝕜}
    (hFr : ∀ s X, F r s X = G (s, fun j k ↦ X j k.1))
    (hG : ∀ᶠ t in 𝓝 t₀, DifferentiableAt 𝕜 G (t, fun j k ↦ jetProlong x t j k.1))
    (hx : ∀ᶠ t in 𝓝 t₀, ∀ j k, k ≤ M → DifferentiableAt 𝕜 (iteratedDeriv k (fun s ↦ x s j)) t) :
    IsJetDAESolutionNear (NumericalAnalysis.diffRowDAE r F) x t₀ := by
  have hFr_zero : (fun s ↦ F r s (jetProlong x s)) =ᶠ[𝓝 t₀] 0 := hsol.mono fun s hs ↦ hs r
  have hder_zero : ∀ᶠ t in 𝓝 t₀, deriv (fun s ↦ F r s (jetProlong x s)) t = 0 :=
    hFr_zero.deriv.mono fun t ht ↦ by simpa using ht
  refine (hsol.and (hder_zero.and (hG.and hx))).mono ?_
  rintro t ⟨ht_all, ht_der, ht_G, ht_x⟩ i
  by_cases hi : i = r
  · subst hi; rw [diffRowDAE_self, ← deriv_jetProlong_comp_eq_totalJetDeriv hFr ht_G ht_x, ht_der]
  · rw [diffRowDAE_of_ne hi]; exact ht_all i

/-- `HasSignatureBound` is preserved under differentiating row `r`. -/
theorem HasSignatureBound.diffRowDAE {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) (r : ι) :
    HasSignatureBound (NumericalAnalysis.diffRowDAE r F) (diffRowSig r S) := by
  refine ⟨hF.1.diffRowSig r, fun i j d hlt t X w ↦ ?_⟩
  by_cases hir : i = r
  · subst hir; rw [diffRowDAE_self]; simp only [diffRowSig_apply, ↓reduceIte] at hlt
    by_cases hbot : S i j = ⊥
    · exact totalJetDeriv_updateJet_of_indep
        (fun k s Y u ↦ hF.2 i j k (hbot ▸ WithBot.bot_lt_coe (k : ℤ)) s Y u) d t X w
    · obtain ⟨d₀, hd₀⟩ := hF.1.exists_nat_of_ne_bot hbot
      rw [hd₀] at hlt
      have hd_gt : d₀ + 1 < d := by
        have hlt_z : (d₀ : ℤ) + 1 < (d : ℤ) := WithBot.coe_lt_coe.mp hlt; omega
      exact totalJetDeriv_updateJet_of_gt
        (fun k hk s Y u ↦ hF.2 i j k (hd₀ ▸ WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr hk)) s Y u)
        hd_gt t X w
  · rw [diffRowDAE_of_ne hir]; simp only [diffRowSig_apply, hir, ↓reduceIte] at hlt
    exact hF.2 i j d hlt t X w

/-- Differentiate each equation `i : ι` of `F` `(k i)` times via `totalJetDeriv^[k i]`. -/
@[expose] noncomputable def diffMultiDAE (k : ι → ℕ) (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜 := fun i ↦ (totalJetDeriv^[k i]) (F i)

theorem diffMultiDAE_def (k : ι → ℕ) (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    diffMultiDAE k F = fun i ↦ (totalJetDeriv^[k i]) (F i) := rfl

@[simp, grind =] theorem diffMultiDAE_apply (k : ι → ℕ) (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (i : ι) :
    diffMultiDAE k F i = (totalJetDeriv^[k i]) (F i) := rfl

@[simp] theorem diffMultiDAE_zero (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) : diffMultiDAE 0 F = F := rfl

theorem diffMultiDAE_update_succ (k : ι → ℕ) (r : ι) (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) :
    diffMultiDAE (Function.update k r (k r + 1)) F = diffRowDAE r (diffMultiDAE k F) := by
  ext i t X
  by_cases hir : i = r
  · subst hir; simp [Function.iterate_succ_apply']
  · simp [hir]

/-- `HasSignatureBound` is preserved under arbitrary multi-row differentiation
`diffMultiDAE k F`. -/
theorem HasSignatureBound.diffMultiDAE {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) (k : ι → ℕ) :
    HasSignatureBound (NumericalAnalysis.diffMultiDAE k F) (diffMultiSig k S) := by
  refine nat_multi_induction (P := fun k ↦ HasSignatureBound (NumericalAnalysis.diffMultiDAE k F)
      (diffMultiSig k S)) (by simpa using hF) (fun k₀ r ih ↦ ?_) k
  rw [diffMultiDAE_update_succ, diffMultiSig_update_succ]; exact ih.diffRowDAE r

private lemma partialJet_iterate_eq_systemJacobian
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    {i j : ι} {m q : ℕ} (hq : (q : ℤ) = d j - c i + (m : ℤ)) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    partialJet ((totalJetDeriv^[m]) (F i)) j q t X = systemJacobian F c d t X i j := by
  rcases lt_or_eq_of_le (hv.entry_le i j) with hlt | heq
  · have hrow : (totalJetDeriv^[m]) (F i) = diffMultiDAE (Function.update 0 i m) F i := by simp
    have hlt_m : diffMultiSig (Function.update 0 i m) S i j < ((q : ℤ) : WithBot ℤ) := by
      rw [diffMultiSig_apply, Function.update_self, hq]
      by_cases hbot : S i j = ⊥
      · rw [hbot]; exact WithBot.bot_lt_coe _
      · rcases WithBot.ne_bot_iff_exists.mp hbot with ⟨z, hz⟩
        rw [← hz] at hlt ⊢
        have hzlt := WithBot.coe_lt_coe.mp hlt
        rw [← WithBot.coe_add]; exact WithBot.coe_lt_coe.mpr (by omega)
    rw [hrow, (hF.diffMultiDAE (Function.update 0 i m)).partialJet_eq_zero_of_lt hlt_m t X,
      systemJacobian_eq_zero_of_lt hF hlt t X]
  · have hnn : 0 ≤ d j - c i :=
      WithBot.coe_le_coe.mp (heq ▸ hF.1.nonneg_of_ne_bot (heq ▸ WithBot.coe_ne_bot))
    let d₀ : ℕ := (d j - c i).toNat
    have hd₀_coe : (d₀ : ℤ) = d j - c i := Int.toNat_of_nonneg hnn
    have hq_eq : q = d₀ + m := by omega
    rw [hq_eq, systemJacobian_eq_partialJet_of_eq hF heq]
    refine partialJet_iterate_totalJetDeriv_add m (fun l hl s Y w ↦ hF.2 i j l ?_ s Y w) t X
    rw [heq, ← hd₀_coe]; exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr hl)

/-- Differentiating row `r` and decrementing `c r` by `1` leaves `systemJacobian` unchanged for
any feasible offset pair `(c, d)`. -/
theorem systemJacobian_diffRowDAE_sub_one
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    (r : ι) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    systemJacobian (diffRowDAE r F) (Function.update c r (c r - 1)) d t X =
      systemJacobian F c d t X := by
  ext i j
  by_cases hir : i = r
  · subst hir
    by_cases hnn : 0 ≤ d j - (c i - 1)
    · rw [systemJacobian_apply, Function.update_self]; split_ifs; rw [diffRowDAE_self]
      exact partialJet_iterate_eq_systemJacobian hF hv (m := 1)
        (by rw [Int.toNat_of_nonneg hnn]; ring) t X
    · rw [systemJacobian_apply, systemJacobian_apply, Function.update_self]
      split_ifs <;> [omega; rfl]
  · simp [systemJacobian_apply, hir]

theorem systemJacobian_diffRowDAE_shift {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    (r : ι) (t : 𝕜) (X : ι → ℕ → 𝕜) : systemJacobian (diffRowDAE r F)
        (Function.update (fun i ↦ c i + 1) r (c r)) (fun j ↦ d j + 1) t X =
      systemJacobian F c d t X := by
  simpa using systemJacobian_diffRowDAE_sub_one hF (hv.add_const zero_le_one) r t X

/-- When `c r = 0`, differentiating row `r` with `c' := Function.update (c + 1) r 0` and
`d' := d + 1` preserves `systemJacobian`. -/
theorem systemJacobian_diffRowDAE_of_eq_zero
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    {r : ι} (hcr : c r = 0) (t : 𝕜) (X : ι → ℕ → 𝕜) : systemJacobian (diffRowDAE r F)
        (Function.update (fun i ↦ c i + 1) r 0) (fun j ↦ d j + 1) t X =
      systemJacobian F c d t X := by
  rw [← hcr]; exact systemJacobian_diffRowDAE_shift hF hv r t X

/-- When `(k i : ℤ) ≤ c i` for all `i`, `diffMultiDAE k F` with offsets `(c - k, d)` has the exact
same `systemJacobian` as `F` with `(c, d)`. -/
theorem systemJacobian_diffMultiDAE {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    {k : ι → ℕ} (hk : ∀ i, (k i : ℤ) ≤ c i) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    systemJacobian (diffMultiDAE k F) (fun i ↦ c i - k i) d t X =
      systemJacobian F c d t X := by
  revert hk
  refine nat_multi_induction
    (P := fun k ↦ (∀ i, (k i : ℤ) ≤ c i) →
      systemJacobian (diffMultiDAE k F) (fun i ↦ c i - k i) d t X = systemJacobian F c d t X)
    (fun _ ↦ by simp) (fun k₀ r ih hk ↦ ?_) k
  have hk₀ : ∀ i, (k₀ i : ℤ) ≤ c i := fun i ↦ by
    by_cases hir : i = r
    · subst hir
      have hr := hk i; simp only [Function.update_self, Nat.cast_add, Nat.cast_one] at hr; omega
    · simpa [hir] using hk i
  have hupd_c : (fun i ↦ c i - (Function.update k₀ r (k₀ r + 1) i : ℤ)) =
      Function.update (fun i ↦ c i - k₀ i) r ((c r - k₀ r) - 1) := by
    ext i; by_cases hir : i = r
    · subst hir; simp only [Function.update_self, Nat.cast_add, Nat.cast_one]; ring
    · simp [hir]
  rw [diffMultiDAE_update_succ, hupd_c,
    systemJacobian_diffRowDAE_sub_one (hF.diffMultiDAE k₀) (hv.diffMultiSig hk₀) r, ih hk₀]

/-- Equation-offset reduction: differentiating equation `i` `(c i).toNat` times reduces feasible
offsets `(c, d)` to `(0, d)` (structural index `0` when all `d j > 0`, and `1` when some `d j = 0`)
while preserving `systemJacobian` identically. -/
theorem systemJacobian_diffMultiDAE_toNat
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    (t : 𝕜) (X : ι → ℕ → 𝕜) : systemJacobian (diffMultiDAE (fun i ↦ (c i).toNat) F) 0 d t X =
      systemJacobian F c d t X := by
  have hk : ∀ i, (((c i).toNat : ℕ) : ℤ) ≤ c i := fun i ↦ by
    rw [Int.toNat_of_nonneg (hv.nonneg_c i)]
  have hzero : (fun i ↦ c i - ((c i).toNat : ℤ)) = 0 := by
    ext i; rw [Int.toNat_of_nonneg (hv.nonneg_c i), sub_self, Pi.zero_apply]
  rw [← hzero]; exact systemJacobian_diffMultiDAE hF hv hk t X

/-- Pryce's stage-`k` equation (`k : ℤ`) for equation `i` with offset `c i`, equal to
`(totalJetDeriv^[(k + c i).toNat]) (F i)` when `0 ≤ k + c i` and `0` otherwise. -/
@[expose] noncomputable def sssStageEquation (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (c : ι → ℤ)
    (k : ℤ) (i : ι) : 𝕜 → (ι → ℕ → 𝕜) → 𝕜 :=
  if 0 ≤ k + c i then (totalJetDeriv^[(k + c i).toNat]) (F i) else fun _ _ ↦ 0

theorem sssStageEquation_def (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (c : ι → ℤ) (k : ℤ) (i : ι) :
    sssStageEquation F c k i =
      if 0 ≤ k + c i then (totalJetDeriv^[(k + c i).toNat]) (F i) else fun _ _ ↦ 0 := rfl

theorem sssStageEquation_of_nonneg {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {c : ι → ℤ} {k : ℤ} {i : ι}
    (hci : 0 ≤ k + c i) : sssStageEquation F c k i = (totalJetDeriv^[(k + c i).toNat]) (F i) := by
  simp [sssStageEquation, hci]

theorem sssStageEquation_of_neg {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {c : ι → ℤ} {k : ℤ} {i : ι}
    (hci : k + c i < 0) : sssStageEquation F c k i = fun _ _ ↦ 0 := by
  simp [sssStageEquation, not_le.mpr hci]

/-- Stage-`k` Jacobian identity: when `0 ≤ k + c i` and `0 ≤ k + d j`, the partial derivative of
`sssStageEquation F c k i` with respect to `(j, (k + d j).toNat)` equals
`systemJacobian F c d t X i j`. -/
theorem partialJet_sssStageEquation {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    (hF : HasSignatureBound F S) {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    {k : ℤ} {i j : ι} (hci : 0 ≤ k + c i) (hdj : 0 ≤ k + d j) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    partialJet (sssStageEquation F c k i) j (k + d j).toNat t X =
      systemJacobian F c d t X i j := by
  rw [sssStageEquation_of_nonneg hci]
  exact partialJet_iterate_eq_systemJacobian hF hv
    (by rw [Int.toNat_of_nonneg hdj, Int.toNat_of_nonneg hci]; ring) t X

/-! ### Structural amenability (`S`-amenability) and preservation -/

/-- `(F, S)` is structurally amenable (`S`-amenable) at `(t₀, X₀)` with offsets `(c, d)` if
`HasSignatureBound F S` holds, `(c, d)` is tight for `S`, and
`(systemJacobian F c d t₀ X₀).det ≠ 0`. -/
@[expose] def IsSAmenableWith (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (S : Matrix ι ι (WithBot ℤ))
    (c d : ι → ℤ) (t₀ : 𝕜) (X₀ : ι → ℕ → 𝕜) : Prop :=
  HasSignatureBound F S ∧ IsTightOffsets S c d ∧ (systemJacobian F c d t₀ X₀).det ≠ 0

theorem isSAmenableWith_def (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (S : Matrix ι ι (WithBot ℤ))
    (c d : ι → ℤ) (t₀ : 𝕜) (X₀ : ι → ℕ → 𝕜) : IsSAmenableWith F S c d t₀ X₀ =
      (HasSignatureBound F S ∧ IsTightOffsets S c d ∧ (systemJacobian F c d t₀ X₀).det ≠ 0) := rfl

@[simp, grind =] theorem isSAmenableWith_iff {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} {t₀ : 𝕜} {X₀ : ι → ℕ → 𝕜} :
    IsSAmenableWith F S c d t₀ X₀ ↔
      HasSignatureBound F S ∧ IsTightOffsets S c d ∧ (systemJacobian F c d t₀ X₀).det ≠ 0 :=
  Iff.rfl

/-- Equivalent characterization of `IsSAmenableWith` using `IsFeasibleOffsets`. -/
theorem isSAmenableWith_iff_isFeasibleOffsets
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    {c d : ι → ℤ} {t₀ : 𝕜} {X₀ : ι → ℕ → 𝕜} : IsSAmenableWith F S c d t₀ X₀ ↔
      HasSignatureBound F S ∧ IsFeasibleOffsets S c d ∧ (systemJacobian F c d t₀ X₀).det ≠ 0 :=
  ⟨fun ⟨hF, ht, hdet⟩ ↦ ⟨hF, ht.1, hdet⟩,
    fun ⟨hF, hv, hdet⟩ ↦ ⟨hF, (isTightOffsets_of_det_systemJacobian_ne_zero hF hv hdet).1, hdet⟩⟩

/-- `(F, S)` is structurally amenable (`S`-amenable) at `(t₀, X₀)` if there exists an offset pair
`(c, d)` with `IsSAmenableWith F S c d t₀ X₀`. -/
@[expose] def IsSAmenableAt (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (S : Matrix ι ι (WithBot ℤ))
    (t₀ : 𝕜) (X₀ : ι → ℕ → 𝕜) : Prop := ∃ c d, IsSAmenableWith F S c d t₀ X₀

theorem isSAmenableAt_def (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (S : Matrix ι ι (WithBot ℤ))
    (t₀ : 𝕜) (X₀ : ι → ℕ → 𝕜) :
    IsSAmenableAt F S t₀ X₀ = ∃ c d, IsSAmenableWith F S c d t₀ X₀ := rfl

theorem isSAmenableAt_iff {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜}
    {S : Matrix ι ι (WithBot ℤ)} {t₀ : 𝕜} {X₀ : ι → ℕ → 𝕜} :
    IsSAmenableAt F S t₀ X₀ ↔ ∃ c d, IsSAmenableWith F S c d t₀ X₀ := Iff.rfl

/-- `(F, S)` is `S`-amenable at `(t₀, X₀)` iff it is `S`-amenable with its canonical offsets. -/
theorem isSAmenableAt_iff_exists_isCanonicalOffsets
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)} {t₀ : 𝕜} {X₀ : ι → ℕ → 𝕜} :
    IsSAmenableAt F S t₀ X₀ ↔
      ∃ c d, IsCanonicalOffsets S c d ∧ IsSAmenableWith F S c d t₀ X₀ := by
  refine ⟨?_, fun ⟨c, d, _, h⟩ ↦ ⟨c, d, h⟩⟩
  rintro ⟨c, d, hF, ht, hdet⟩
  obtain ⟨cStar, dStar, hcan⟩ := exists_isCanonicalOffsets_of_exists_isTightOffsets ⟨c, d, ht⟩
  refine ⟨cStar, dStar, hcan, hF, hcan.1, ?_⟩
  rwa [det_systemJacobian_eq_of_isTightOffsets hF hcan.1 ht]

/-- `(F, S)` is `S`-amenable at `(t₀, X₀)` iff it is `S`-amenable with normalized tight offsets. -/
theorem isSAmenableAt_iff_exists_isNormalizedOffsets
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)} {t₀ : 𝕜} {X₀ : ι → ℕ → 𝕜} :
    IsSAmenableAt F S t₀ X₀ ↔
      ∃ c d, IsNormalizedOffsets c ∧ IsSAmenableWith F S c d t₀ X₀ := by
  refine ⟨fun h ↦ ?_, fun ⟨c, d, _, h⟩ ↦ ⟨c, d, h⟩⟩
  obtain ⟨c, d, hcan, ham⟩ := isSAmenableAt_iff_exists_isCanonicalOffsets.mp h
  exact ⟨c, d, hcan.isNormalizedOffsets, ham⟩

/-- Structural amenability at `(t₀, X₀)` is preserved unconditionally under `diffRowDAE r F`. -/
theorem IsSAmenableAt.diffRowDAE
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)} {t₀ : 𝕜} {X₀ : ι → ℕ → 𝕜}
    (h : IsSAmenableAt F S t₀ X₀) (r : ι) :
    IsSAmenableAt (NumericalAnalysis.diffRowDAE r F) (diffRowSig r S) t₀ X₀ := by
  rcases h with ⟨c, d, hF, ht, hdet⟩
  refine ⟨Function.update (fun i ↦ c i + 1) r (c r), fun j ↦ d j + 1,
    hF.diffRowDAE r, ht.diffRowSig_shift r, ?_⟩
  rwa [systemJacobian_diffRowDAE_shift hF ht.1 r]

/-- When `(k i : ℤ) ≤ c i` for all `i`, `IsSAmenableWith` transfers to `diffMultiDAE k F` with
offsets `(c - k, d)`. -/
theorem IsSAmenableWith.diffMultiDAE {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)}
    {c d : ι → ℤ} {t₀ : 𝕜} {X₀ : ι → ℕ → 𝕜}
    (h : IsSAmenableWith F S c d t₀ X₀) {k : ι → ℕ} (hk : ∀ i, (k i : ℤ) ≤ c i) :
    IsSAmenableWith (NumericalAnalysis.diffMultiDAE k F) (diffMultiSig k S)
      (fun i ↦ c i - k i) d t₀ X₀ := by
  rcases h with ⟨hF, ht, hdet⟩
  refine ⟨hF.diffMultiDAE k, ht.diffMultiSig hk, ?_⟩
  rwa [systemJacobian_diffMultiDAE hF ht.1 hk]

/-- Structural amenability at `(t₀, X₀)` is preserved unconditionally under `diffMultiDAE k F`. -/
theorem IsSAmenableAt.diffMultiDAE
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)} {t₀ : 𝕜} {X₀ : ι → ℕ → 𝕜}
    (h : IsSAmenableAt F S t₀ X₀) (k : ι → ℕ) :
    IsSAmenableAt (NumericalAnalysis.diffMultiDAE k F) (diffMultiSig k S) t₀ X₀ := by
  refine nat_multi_induction
    (P := fun k ↦ IsSAmenableAt (NumericalAnalysis.diffMultiDAE k F) (diffMultiSig k S) t₀ X₀)
    (by simpa using h) (fun k₀ r ih ↦ ?_) k
  rw [diffMultiDAE_update_succ, diffMultiSig_update_succ]; exact ih.diffRowDAE r

end FintypeSystem

/-! ### Concrete `Fin 2` examples over `ℝ` -/

/-- Canonical semi-explicit index-1 DAE on `Fin 2` over `ℝ`: `x₀' + x₁ = 0` and
`x₀ + x₁ - t + 1 = 0`. -/
@[expose] def daeIndexOneJet : Fin 2 → ℝ → (Fin 2 → ℕ → ℝ) → ℝ :=
  fun i t X ↦ if i = 0 then X 0 1 + X 1 0 else X 0 0 + X 1 0 - t + 1

/-- Canonical semi-explicit Hessenberg index-2 DAE on `Fin 2` over `ℝ`: `x₀' + x₁ = 0` and
`x₀ - t = 0`. -/
@[expose] def daeIndexTwoJet : Fin 2 → ℝ → (Fin 2 → ℕ → ℝ) → ℝ :=
  fun i t X ↦ if i = 0 then X 0 1 + X 1 0 else X 0 0 - t

/-- Structurally nonsingular `Fin 2` DAE over `ℝ` whose Jacobian determinant cancels to `0`:
`x₀' + x₁' = 0` and `x₀ + x₁ = 0`. -/
@[expose] def daeCancelledJet : Fin 2 → ℝ → (Fin 2 → ℕ → ℝ) → ℝ :=
  fun i _ X ↦ if i = 0 then X 0 1 + X 1 1 else X 0 0 + X 1 0

/-- Concrete Hessenberg index-2 DAE witness over `ℝ`: `daeIndexTwoJet` satisfies
`HasSignatureBound` with `daeIndexTwoSig` and is `S`-amenable at every `(t, X)` with global
solution `x s = (s, -1)`. -/
theorem isSAmenableAt_daeIndexTwoJet :
    (∀ t X, IsSAmenableAt daeIndexTwoJet daeIndexTwoSig t X) ∧
    IsJetDAESolutionOn daeIndexTwoJet (fun s j ↦ if j = 0 then s else -1) Set.univ := by
  obtain ⟨hnn, _, _, hcan, _⟩ := isCanonicalOffsets_daeIndexTwoSig
  have hsig : HasSignatureBound daeIndexTwoJet daeIndexTwoSig := by
    refine ⟨hnn, fun i j d hlt t X w ↦ ?_⟩; fin_cases i <;> fin_cases j
    · have hd : (1 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa using hlt); omega
      simp [daeIndexTwoJet, updateJet_ne_ord hd]
    · have hd : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa using hlt); omega
      simp [daeIndexTwoJet, updateJet_ne_ord hd]
    · have hd : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa using hlt); omega
      simp [daeIndexTwoJet, updateJet_ne_ord hd]
    · simp [daeIndexTwoJet]
  refine ⟨fun t X ↦ ⟨fun i ↦ if i = 0 then 0 else 1, fun j ↦ if j = 0 then 1 else 0, hsig, hcan.1,
    by rw [Matrix.det_fin_two]; simp [systemJacobian_apply, partialJet_def, daeIndexTwoJet]⟩, ?_⟩
  intro t _ i; fin_cases i <;> simp [daeIndexTwoJet, jetProlong_succ, jetProlong_zero]

/-- Concrete `Fin 2` examples over `ℝ`: `daeIndexOneJet` satisfies `HasSignatureBound` with
`daeIndexOneSig` and is `S`-amenable at every `(t, X)` with global solution `x s = (s, -1)`,
whereas `daeCancelledJet` has a structurally nonsingular signature matrix with `sigVal = 1` yet
fails `IsSAmenableAt` due to numerical Jacobian cancellation. -/
theorem exists_jetDAE_witnesses : (∀ t X, IsSAmenableAt daeIndexOneJet daeIndexOneSig t X) ∧
    IsJetDAESolutionOn daeIndexOneJet (fun s j ↦ if j = 0 then s else -1) Set.univ ∧
    (∃ (F : Fin 2 → ℝ → (Fin 2 → ℕ → ℝ) → ℝ) (S : Matrix (Fin 2) (Fin 2) (WithBot ℤ)),
      HasSignatureBound F S ∧ sigVal S ≠ ⊥ ∧ ¬ IsSAmenableAt F S 0 0) := by
  -- Step 1: verify signature bound, amenability, and exact global solution for `daeIndexOneJet`.
  obtain ⟨hnn, _, _, hcan, _⟩ := isCanonicalOffsets_daeIndexOneSig
  have hsig1 : HasSignatureBound daeIndexOneJet daeIndexOneSig := by
    refine ⟨hnn, fun i j d hlt t X w ↦ ?_⟩; fin_cases i <;> fin_cases j
    · have hd : (1 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa using hlt); omega
      simp [daeIndexOneJet, updateJet_ne_ord hd]
    · have hd : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa using hlt); omega
      simp [daeIndexOneJet, updateJet_ne_ord hd]
    · have hd : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa using hlt); omega
      simp [daeIndexOneJet, updateJet_ne_ord hd]
    · have hd : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa using hlt); omega
      simp [daeIndexOneJet, updateJet_ne_ord hd]
  have ham1 : ∀ t X, IsSAmenableAt daeIndexOneJet daeIndexOneSig t X := fun t X ↦
    ⟨0, fun j ↦ if j = 0 then 1 else 0, hsig1, hcan.1, by
      rw [Matrix.det_fin_two]
      simp [systemJacobian_apply, partialJet_def, daeIndexOneJet, deriv_add_const,
        deriv_sub_const]⟩
  have hsol1 : IsJetDAESolutionOn daeIndexOneJet (fun s j ↦ if j = 0 then s else -1) Set.univ := by
    intro t _ i; fin_cases i <;> simp [daeIndexOneJet, jetProlong_succ, jetProlong_zero]
  -- Step 2: construct the structurally nonsingular cancellation counterexample `daeCancelledJet`.
  let S₂ : Matrix (Fin 2) (Fin 2) (WithBot ℤ) :=
    Matrix.of fun i _ ↦ if i = 0 then (1 : WithBot ℤ) else 0
  let c₂ : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 1
  let d₂ : Fin 2 → ℤ := fun _ ↦ 1
  have hfeas₂ : IsFeasibleOffsets S₂ c₂ d₂ := ⟨fun i ↦ by fin_cases i <;> simp [c₂],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [S₂, c₂, d₂]⟩
  have ht₂ : IsTightOffsets S₂ c₂ d₂ :=
    isTightOffsets_of_diag_eq hfeas₂ fun i ↦ by fin_cases i <;> simp [S₂, c₂, d₂]
  have hsig₂ : HasSignatureBound daeCancelledJet S₂ := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [S₂], fun i j d hlt _ X w ↦ ?_⟩
    fin_cases i
    · have hd : (1 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa [S₂] using hlt); omega
      fin_cases j <;> simp [daeCancelledJet, updateJet_ne_ord hd]
    · have hd : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp (by simpa [S₂] using hlt); omega
      fin_cases j <;> simp [daeCancelledJet, updateJet_ne_ord hd]
  have hdet₂ : (systemJacobian daeCancelledJet c₂ d₂ 0 0).det = 0 := by
    rw [Matrix.det_fin_two]; simp [systemJacobian_apply, c₂, d₂, partialJet_def, daeCancelledJet]
  refine ⟨ham1, hsol1, daeCancelledJet, S₂, hsig₂, ht₂.sigVal_ne_bot, fun ⟨_, _, _, ht', hdet'⟩ ↦
    hdet' ((det_systemJacobian_eq_of_isTightOffsets hsig₂ ht' ht₂ 0 0).trans hdet₂)⟩

end NumericalAnalysis
