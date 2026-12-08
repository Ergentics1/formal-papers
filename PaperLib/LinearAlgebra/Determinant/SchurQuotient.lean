/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.GeneralizedVandermonde
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Combinatorics.Young.Diagram

/-!
# Generalized Vandermonde Schur Quotients and Tableau Permutations

Over an arbitrary commutative ring `R`, this module bridges generalized Vandermonde determinants
`Matrix.genVandermonde` with Jacobi's bialternant formula for Schur polynomials, constructs
weight-permuting bijections on bounded semistandard Young tableaux via Bender--Knuth involutions,
and develops closed and recursive tableau-counting formulas from the branching rule:

1. **Reversed beta-numbers and exponent-to-diagram inversion** (`YoungDiagram.betaRev`,
   `YoungDiagram.diagramOfArray`): for a Young diagram `μ` with at most `M` rows, the reversed
   beta-numbers `μ.betaRev M i = μ.rowLen (M - 1 - i) + i` strictly increase on `Fin M` and equal
   `μ.betaNumber M (Fin.rev i)`. Conversely, `YoungDiagram.diagramOfArray r` turns any exponent
   tuple `r : Fin M → ℕ` (such that `i ≤ r i` and `i ↦ r i - i` is monotone) into the unique
   Young diagram with at most `M` rows whose reversed beta-numbers recover `r`.
2. **Jacobi's generalized Vandermonde quotient identity** (`Matrix.det_genVandermonde_betaRev`,
   `Matrix.det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde`,
   `Matrix.det_genVandermonde_div_det_vandermonde`, and integral-domain vanishing criteria):
   applying the order-reversal permutation `Fin.rev` to both sides of
   `TauCeti.diagramSchurPoly_mul_alternant` equates the generalized Vandermonde determinant
   `(Matrix.genVandermonde z r).det` with the Schur polynomial evaluation
   `MvPolynomial.eval z (TauCeti.diagramSchurPoly M R (YoungDiagram.diagramOfArray r))` times the
   classical Vandermonde determinant `(Matrix.vandermonde z).det`. Over a field with pairwise
   distinct nodes `z`, this expresses `eval z (diagramSchurPoly ...)` as the exact determinant
   quotient `(genVandermonde z r).det / (vandermonde z).det`.
3. **Weight-permuting bijections on `TauCeti.BoundedSSYT`**
   (`TauCeti.BoundedSSYT.benderKnuthEquiv`, `TauCeti.BoundedSSYT.permEquiv`,
   `TauCeti.BoundedSSYT.weight_permEquiv`): generating `Equiv.Perm (Fin N)` by adjacent
   transpositions (`Equiv.Perm.mclosure_swap_castSucc_succ`) associates to any permutation `τ` of
   the alphabet `Fin N` a bijection `TauCeti.BoundedSSYT N μ ≃ TauCeti.BoundedSSYT N μ`
   transporting weights by `(permEquiv N μ τ T).weight i = T.weight (τ⁻¹ i)` and preserving
   weight-fiber cardinalities.
4. **Branching-rule tableau cardinalities**
   (`TauCeti.BoundedSSYT.card_eq_eval_one_diagramSchurPoly`,
   `TauCeti.BoundedSSYT.card_of_colLen_le_one`, `TauCeti.BoundedSSYT.card_of_rowLen_le_one`):
   linking `Fintype.card (BoundedSSYT N μ)` to the `1`-specialization of `diagramSchurPoly` and
   deriving the closed single-row (`Nat.multichoose`) and single-column (`Nat.choose`) counts as
   well as small-shape evaluations via `TauCeti.BoundedSSYT.card_eq_sum_interlacingShapes`.

## Main declarations

* `YoungDiagram.betaRev`, `YoungDiagram.betaRev_def`, `YoungDiagram.betaRev_apply`,
  `YoungDiagram.betaRev_eq_betaNumber_rev`, `YoungDiagram.betaNumber_rev_eq_betaRev`,
  `YoungDiagram.betaRev_comp_rev`, `YoungDiagram.strictMono_betaRev`,
  `YoungDiagram.injective_betaRev`, `YoungDiagram.le_betaRev`,
  `YoungDiagram.monotone_betaRev_sub`
* `YoungDiagram.diagramOfArray`, `YoungDiagram.diagramOfArray_def`,
  `YoungDiagram.colLen_zero_diagramOfArray_le`,
  `YoungDiagram.rowLen_diagramOfArray_eq_zero_of_le`,
  `YoungDiagram.rowLen_diagramOfArray_of_monotone`,
  `YoungDiagram.rowLen_diagramOfArray_rev_of_monotone`,
  `YoungDiagram.rowLen_diagramOfArray_add_eq`, `YoungDiagram.betaRev_diagramOfArray`,
  `YoungDiagram.betaNumber_rev_diagramOfArray`, `YoungDiagram.diagramOfArray_betaRev`
* `Matrix.det_genVandermonde_X_betaRev`, `Matrix.det_genVandermonde_betaRev`,
  `Matrix.det_genVandermonde_betaNumber_rev`, `Matrix.det_of_pow_betaRev`,
  `Matrix.det_of_pow_betaNumber_rev`,
  `Matrix.det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde`,
  `Matrix.det_of_pow_eq_diagramSchurPoly_mul_vandermonde`,
  `Matrix.det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde_of_strictMono`,
  `Matrix.det_genVandermonde_betaRev_div_det_vandermonde`,
  `Matrix.det_genVandermonde_div_det_vandermonde`,
  `Matrix.det_genVandermonde_eq_zero_of_eval_diagramSchurPoly_eq_zero`,
  `Matrix.det_genVandermonde_eq_zero_iff_eval_diagramSchurPoly_eq_zero`,
  `Matrix.det_genVandermonde_betaRev_eq_zero_of_eval_eq_zero`,
  `Matrix.det_genVandermonde_betaRev_eq_zero_iff`
* `Matrix.det_genVandermonde_schur_witness_fin_two`,
  `Matrix.det_genVandermonde_betaRev_colLen_sharpness`
* `TauCeti.BoundedSSYT.benderKnuthEquiv`, `TauCeti.BoundedSSYT.benderKnuthEquiv_def`,
  `TauCeti.BoundedSSYT.benderKnuthEquiv_apply`, `TauCeti.BoundedSSYT.benderKnuthEquiv_symm`,
  `TauCeti.BoundedSSYT.weight_benderKnuthEquiv`, `TauCeti.BoundedSSYT.permEquiv`,
  `TauCeti.BoundedSSYT.permEquiv_zero`, `TauCeti.BoundedSSYT.weight_permEquiv`,
  `TauCeti.BoundedSSYT.weight_permEquiv_symm`, `TauCeti.BoundedSSYT.mapDomain_weight_permEquiv`,
  `TauCeti.BoundedSSYT.card_weight_perm`
* `TauCeti.BoundedSSYT.card_eq_eval_one_diagramSchurPoly`,
  `TauCeti.BoundedSSYT.cast_card_eq_eval_one_diagramSchurPoly`,
  `TauCeti.BoundedSSYT.card_eq_zero_of_lt_colLen`, `TauCeti.BoundedSSYT.card_bot`,
  `TauCeti.BoundedSSYT.card_zero_eq`, `TauCeti.BoundedSSYT.card_zero_of_ne_bot`,
  `TauCeti.BoundedSSYT.card_one_eq`, `TauCeti.BoundedSSYT.card_of_colLen_le_one`,
  `TauCeti.BoundedSSYT.card_of_rowLen_le_one`, `TauCeti.BoundedSSYT.card_two_one_fin_two`,
  `TauCeti.BoundedSSYT.card_two_one_fin_three`, `TauCeti.BoundedSSYT.card_two_two_fin_three`
-/

public section

namespace YoungDiagram

/-! ### 1. Reversed beta-numbers and `diagramOfArray` -/

/-- The reversed `N`-row beta-number sequence of a Young diagram `μ`, given by
`μ.betaRev N i = μ.rowLen (N - 1 - i) + i`. When `μ.colLen 0 ≤ N`, this strictly increasing
exponent vector appears in the generalized Vandermonde factorization
`Matrix.det_genVandermonde_betaRev`. -/
def betaRev (μ : YoungDiagram) (N : ℕ) (i : Fin N) : ℕ :=
  μ.rowLen (N - 1 - i.1) + i.1

/-- Definitional characterization of `YoungDiagram.betaRev`. -/
theorem betaRev_def (μ : YoungDiagram) (N : ℕ) :
    μ.betaRev N = fun i : Fin N ↦ μ.rowLen (N - 1 - i.1) + i.1 := (rfl)

/-- Evaluation of `YoungDiagram.betaRev` at `i : Fin N`. -/
@[simp, grind =]
theorem betaRev_apply (μ : YoungDiagram) (N : ℕ) (i : Fin N) :
    μ.betaRev N i = μ.rowLen (N - 1 - i.1) + i.1 := (rfl)

/-- Reversed beta-numbers agree with `YoungDiagram.betaNumber` composed with `Fin.rev`. -/
theorem betaRev_eq_betaNumber_rev (μ : YoungDiagram) (N : ℕ) (i : Fin N) :
    μ.betaRev N i = μ.betaNumber N (Fin.rev i) := by
  rw [betaRev_apply, betaNumber_def, Fin.val_rev]
  have hi : i.1 < N := i.isLt
  have h1 : N - (i.1 + 1) = N - 1 - i.1 := by omega
  have h2 : N - 1 - (N - 1 - i.1) = i.1 := by omega
  rw [h1, h2]

/-- `YoungDiagram.betaNumber` composed with `Fin.rev` equals `YoungDiagram.betaRev`. -/
theorem betaNumber_rev_eq_betaRev (μ : YoungDiagram) (N : ℕ) (i : Fin N) :
    μ.betaNumber N (Fin.rev i) = μ.betaRev N i :=
  (μ.betaRev_eq_betaNumber_rev N i).symm

/-- Reversing `YoungDiagram.betaRev` recovers `YoungDiagram.betaNumber`. -/
theorem betaRev_comp_rev (μ : YoungDiagram) (N : ℕ) :
    μ.betaRev N ∘ Fin.rev = fun i : Fin N ↦ μ.betaNumber N i := by
  funext i
  rw [Function.comp_apply, betaRev_eq_betaNumber_rev, Fin.rev_rev]

/-- The reversed beta-numbers `μ.betaRev N` are strictly increasing on `Fin N`. -/
theorem strictMono_betaRev (μ : YoungDiagram) (N : ℕ) : StrictMono (μ.betaRev N) := by
  intro i j hij
  rw [betaRev_eq_betaNumber_rev, betaRev_eq_betaNumber_rev]
  exact μ.strictAnti_betaNumber N (Fin.rev_lt_rev.mpr hij)

/-- The reversed beta-numbers `μ.betaRev N` are injective on `Fin N`. -/
theorem injective_betaRev (μ : YoungDiagram) (N : ℕ) : Function.Injective (μ.betaRev N) :=
  (μ.strictMono_betaRev N).injective

/-- Every reversed beta-number dominates its index: `i ≤ μ.betaRev N i`. -/
theorem le_betaRev (μ : YoungDiagram) (N : ℕ) (i : Fin N) : i.1 ≤ μ.betaRev N i := by
  rw [betaRev_apply]
  omega

/-- Subtracting the index from `μ.betaRev N` yields a monotone function `Fin N → ℕ`. -/
theorem monotone_betaRev_sub (μ : YoungDiagram) (N : ℕ) :
    Monotone (fun i : Fin N ↦ μ.betaRev N i - i.1) := by
  intro i j hij
  simp only [betaRev_apply, Nat.add_sub_cancel]
  exact μ.rowLen_anti _ _ (Nat.sub_le_sub_left (Fin.le_def.mp hij) (N - 1))

/-- Constructs the Young diagram of at most `M` rows whose reversed row lengths form the least
antitone majorant of `i ↦ r i - i`. When `i ↦ r i - i` is monotone and `∀ i, i ≤ r i`, the
reversed beta-numbers of `diagramOfArray r` recover `r` exactly. -/
def diagramOfArray {M : ℕ} (r : Fin M → ℕ) : YoungDiagram :=
  ofRowLensFin
    (fun i : Fin M ↦ (Finset.Ici i).sup fun j ↦ r (Fin.rev j) - (Fin.rev j).1)
    (fun ⦃_ _⦄ hij ↦ Finset.sup_mono (Finset.Ici_subset_Ici.mpr hij))

/-- Definitional characterization of `YoungDiagram.diagramOfArray`. -/
theorem diagramOfArray_def {M : ℕ} (r : Fin M → ℕ) :
    diagramOfArray r =
      ofRowLensFin
        (fun i : Fin M ↦ (Finset.Ici i).sup fun j ↦ r (Fin.rev j) - (Fin.rev j).1)
        (fun ⦃_ _⦄ hij ↦ Finset.sup_mono (Finset.Ici_subset_Ici.mpr hij)) := (rfl)

/-- `YoungDiagram.diagramOfArray r` has at most `M` rows. -/
theorem colLen_zero_diagramOfArray_le {M : ℕ} (r : Fin M → ℕ) :
    (diagramOfArray r).colLen 0 ≤ M := by
  rw [diagramOfArray_def]
  exact colLen_zero_ofRowLensFin_le _ _

/-- Every row of `YoungDiagram.diagramOfArray r` at index `≥ M` is empty. -/
theorem rowLen_diagramOfArray_eq_zero_of_le {M : ℕ} (r : Fin M → ℕ) {i : ℕ} (hi : M ≤ i) :
    (diagramOfArray r).rowLen i = 0 := by
  rw [diagramOfArray_def]
  exact rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- Under monotonicity of `i ↦ r i - i`, row `i` of `YoungDiagram.diagramOfArray r` has length
`r (Fin.rev i) - (Fin.rev i).1`. -/
theorem rowLen_diagramOfArray_of_monotone {M : ℕ} {r : Fin M → ℕ}
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) (i : Fin M) :
    (diagramOfArray r).rowLen i.1 = r (Fin.rev i) - (Fin.rev i).1 := by
  have h := rowLen_ofRowLensFin
    (fun j : Fin M ↦ (Finset.Ici j).sup fun k ↦ r (Fin.rev k) - (Fin.rev k).1)
    (fun ⦃_ _⦄ hij ↦ Finset.sup_mono (Finset.Ici_subset_Ici.mpr hij)) i
  rw [diagramOfArray_def, h]
  refine le_antisymm ?_ (Finset.le_sup (f := fun j ↦ r (Fin.rev j) - (Fin.rev j).1)
    (Finset.mem_Ici.mpr le_rfl))
  refine Finset.sup_le fun j hj ↦ ?_
  exact hr (Fin.rev_le_rev.mpr (Finset.mem_Ici.mp hj))

/-- Under monotonicity of `i ↦ r i - i`, row `M - 1 - i` of `YoungDiagram.diagramOfArray r` has
length `r i - i`. -/
theorem rowLen_diagramOfArray_rev_of_monotone {M : ℕ} {r : Fin M → ℕ}
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) (i : Fin M) :
    (diagramOfArray r).rowLen (M - 1 - i.1) = r i - i.1 := by
  have hi : i.1 < M := i.isLt
  have h1 : M - 1 - i.1 = (Fin.rev i).1 := by rw [Fin.val_rev]; omega
  rw [h1, rowLen_diagramOfArray_of_monotone hr (Fin.rev i), Fin.rev_rev]

/-- Under `∀ i, i ≤ r i` and monotonicity of `i ↦ r i - i`, adding `i` to row `M - 1 - i` of
`YoungDiagram.diagramOfArray r` recovers `r i`. -/
theorem rowLen_diagramOfArray_add_eq {M : ℕ} {r : Fin M → ℕ} (hr_ge : ∀ i : Fin M, i.1 ≤ r i)
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) (i : Fin M) :
    (diagramOfArray r).rowLen (M - 1 - i.1) + i.1 = r i := by
  rw [rowLen_diagramOfArray_rev_of_monotone hr i]
  exact Nat.sub_add_cancel (hr_ge i)

/-- Under `∀ i, i ≤ r i` and monotonicity of `i ↦ r i - i`, the reversed beta-numbers of
`YoungDiagram.diagramOfArray r` equal `r`. -/
theorem betaRev_diagramOfArray {M : ℕ} {r : Fin M → ℕ} (hr_ge : ∀ i : Fin M, i.1 ≤ r i)
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) (i : Fin M) :
    (diagramOfArray r).betaRev M i = r i := by
  rw [betaRev_apply, rowLen_diagramOfArray_add_eq hr_ge hr i]

/-- Under `∀ i, i ≤ r i` and monotonicity of `i ↦ r i - i`, the beta-numbers of
`YoungDiagram.diagramOfArray r` at `Fin.rev i` equal `r i`. -/
theorem betaNumber_rev_diagramOfArray {M : ℕ} {r : Fin M → ℕ} (hr_ge : ∀ i : Fin M, i.1 ≤ r i)
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) (i : Fin M) :
    (diagramOfArray r).betaNumber M (Fin.rev i) = r i := by
  rw [betaNumber_rev_eq_betaRev, betaRev_diagramOfArray hr_ge hr i]

/-- Reconstructing a diagram from the reversed beta-numbers of `μ` recovers `μ` whenever
`μ.colLen 0 ≤ M`. -/
theorem diagramOfArray_betaRev {M : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ M) :
    diagramOfArray (μ.betaRev M) = μ := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rcases lt_or_ge i M with hi | hi
  · let j : Fin M := ⟨i, hi⟩
    have hj : j.1 = i := rfl
    rw [← hj, rowLen_diagramOfArray_of_monotone (μ.monotone_betaRev_sub M)]
    rw [betaRev_apply, Fin.val_rev, Nat.add_sub_cancel]
    have hlt : M - 1 - (M - (i + 1)) = i := by omega
    rw [hj, hlt]
  · rw [rowLen_diagramOfArray_eq_zero_of_le _ hi, rowLen_eq_zero_of_colLen_le (hμ.trans hi)]

end YoungDiagram

namespace Matrix

/-! ### 2. Generalized Vandermonde Schur-quotient identities -/

private def revPerm (M : ℕ) : Equiv.Perm (Fin M) :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

private lemma revPerm_apply (M : ℕ) (i : Fin M) : revPerm M i = Fin.rev i := (rfl)

private lemma le_and_monotone_sub_of_strictMono {M : ℕ} {r : Fin M → ℕ} (hr : StrictMono r) :
    (∀ i : Fin M, i.1 ≤ r i) ∧ Monotone (fun i : Fin M ↦ r i - i.1) := by
  have hle : ∀ i : Fin M, i.1 ≤ r i := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < M := Nat.lt_of_succ_lt hk
      have hlt : r ⟨k, hk'⟩ < r ⟨k + 1, hk⟩ := hr (Fin.lt_def.mpr (Nat.lt_succ_self k))
      have hih : (⟨k, hk'⟩ : Fin M).1 ≤ r ⟨k, hk'⟩ := ih hk'
      change k ≤ r ⟨k, hk'⟩ at hih
      change k + 1 ≤ r ⟨k + 1, hk⟩
      omega
  refine ⟨hle, ?_⟩
  cases M with
  | zero => exact fun i ↦ i.elim0
  | succ n =>
    refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
    have hlt : r i.castSucc < r i.succ := hr (Fin.castSucc_lt_succ (i := i))
    have h1 := hle i.castSucc
    have h2 : i.succ.1 = i.castSucc.1 + 1 := Fin.val_succ i
    omega

/-- Polynomial-level generalized Vandermonde bialternant identity in `MvPolynomial (Fin M) R`:
for `μ.colLen 0 ≤ M`, the determinant of `(X i ^ μ.betaRev M j)` equals `diagramSchurPoly M R μ`
times the classical Vandermonde determinant `(vandermonde X).det`. -/
theorem det_genVandermonde_X_betaRev {R : Type*} [CommRing R] {M : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ M) :
    (genVandermonde (MvPolynomial.X : Fin M → MvPolynomial (Fin M) R) (μ.betaRev M)).det =
      TauCeti.diagramSchurPoly M R μ *
        (vandermonde (MvPolynomial.X : Fin M → MvPolynomial (Fin M) R)).det := by
  have hbialt := congrArg (fun p : MvPolynomial (Fin M) R ↦ Equiv.Perm.sign (revPerm M) • p)
    (TauCeti.diagramSchurPoly_mul_alternant (R := R) M μ hμ)
  rw [← mul_smul_comm, ← TauCeti.alternant_comp_perm (revPerm M) (fun j : Fin M ↦ M - 1 - j.1),
    ← TauCeti.alternant_comp_perm (revPerm M) (fun j : Fin M ↦ μ.betaNumber M j.1)] at hbialt
  have hcomp_van : (fun j : Fin M ↦ M - 1 - (j : ℕ)) ∘ revPerm M = fun j : Fin M ↦ (j : ℕ) := by
    funext j
    simp only [Function.comp_apply, revPerm_apply, Fin.val_rev]
    have := j.isLt
    omega
  have hcomp_beta : (fun j : Fin M ↦ μ.betaNumber M (j : ℕ)) ∘ revPerm M = μ.betaRev M := by
    funext j
    rw [Function.comp_apply, revPerm_apply, YoungDiagram.betaNumber_rev_eq_betaRev]
  rw [hcomp_van, hcomp_beta] at hbialt
  rw [genVandermonde_def, ← TauCeti.alternant_def, ← hbialt, TauCeti.alternant_def,
    ← genVandermonde_def, genVandermonde_eq_vandermonde]

/-- **Jacobi's generalized Vandermonde Schur-quotient identity** (for `YoungDiagram.betaRev`):
over any commutative ring `R`, if `μ.colLen 0 ≤ M` and `z : Fin M → R`, then
`(genVandermonde z (μ.betaRev M)).det = eval z (diagramSchurPoly M R μ) * (vandermonde z).det`. -/
theorem det_genVandermonde_betaRev {R : Type*} [CommRing R] {M : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ M) (z : Fin M → R) :
    (genVandermonde z (μ.betaRev M)).det =
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M R μ) * (vandermonde z).det := by
  have h := congrArg (MvPolynomial.eval z) (det_genVandermonde_X_betaRev (R := R) hμ)
  rw [map_mul] at h
  have hL :
      MvPolynomial.eval z
          (genVandermonde (MvPolynomial.X : Fin M → MvPolynomial (Fin M) R) (μ.betaRev M)).det =
        (genVandermonde z (μ.betaRev M)).det := by
    rw [← MvPolynomial.aeval_eq_eval, AlgHom.map_det]
    congr 1
    ext i j
    simp [genVandermonde_apply]
  have hR :
      MvPolynomial.eval z
          (vandermonde (MvPolynomial.X : Fin M → MvPolynomial (Fin M) R)).det =
        (vandermonde z).det := by
    rw [← MvPolynomial.aeval_eq_eval, AlgHom.map_det]
    congr 1
    ext i j
    simp [vandermonde_apply]
  rwa [hL, hR] at h

/-- **Jacobi's generalized Vandermonde Schur-quotient identity** in terms of
`YoungDiagram.betaNumber M (Fin.rev i)`. -/
theorem det_genVandermonde_betaNumber_rev {R : Type*} [CommRing R] {M : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ M) (z : Fin M → R) :
    (genVandermonde z (fun i : Fin M ↦ μ.betaNumber M (Fin.rev i))).det =
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M R μ) * (vandermonde z).det := by
  have hfun : (fun i : Fin M ↦ μ.betaNumber M (Fin.rev i)) = μ.betaRev M :=
    funext (μ.betaNumber_rev_eq_betaRev M)
  rw [hfun]
  exact det_genVandermonde_betaRev hμ z

/-- Transpose form of `Matrix.det_genVandermonde_betaRev` for `(z j ^ μ.betaRev M i)`. -/
theorem det_of_pow_betaRev {R : Type*} [CommRing R] {M : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ M) (z : Fin M → R) :
    (Matrix.of fun i j : Fin M ↦ z j ^ μ.betaRev M i).det =
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M R μ) * (vandermonde z).det := by
  rw [det_genVandermonde_transpose, det_genVandermonde_betaRev hμ z]

/-- Transpose form of `Matrix.det_genVandermonde_betaNumber_rev` for
`(z j ^ μ.betaNumber M (Fin.rev i))`. -/
theorem det_of_pow_betaNumber_rev {R : Type*} [CommRing R] {M : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ M) (z : Fin M → R) :
    (Matrix.of fun i j : Fin M ↦ z j ^ μ.betaNumber M (Fin.rev i)).det =
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M R μ) * (vandermonde z).det := by
  rw [det_genVandermonde_transpose, det_genVandermonde_betaNumber_rev hμ z]

/-- **Generalized Vandermonde determinant as Schur polynomial times Vandermonde**: for any
`r : Fin M → ℕ` satisfying `∀ i, i ≤ r i` and `Monotone (fun i ↦ r i - i)`,
`(genVandermonde z r).det` equals
`eval z (diagramSchurPoly M R (diagramOfArray r)) * (vandermonde z).det`. -/
theorem det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde {R : Type*} [CommRing R] {M : ℕ}
    {r : Fin M → ℕ} (hr_ge : ∀ i : Fin M, i.1 ≤ r i)
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) (z : Fin M → R) :
    (genVandermonde z r).det =
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M R (YoungDiagram.diagramOfArray r)) *
        (vandermonde z).det := by
  have hbeta : (YoungDiagram.diagramOfArray r).betaRev M = r :=
    funext (YoungDiagram.betaRev_diagramOfArray hr_ge hr)
  conv_lhs => rw [← hbeta]
  exact det_genVandermonde_betaRev (YoungDiagram.colLen_zero_diagramOfArray_le r) z

/-- Transpose form of `Matrix.det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde` for the
matrix `(z j ^ r i)`. -/
theorem det_of_pow_eq_diagramSchurPoly_mul_vandermonde {R : Type*} [CommRing R] {M : ℕ}
    {r : Fin M → ℕ} (hr_ge : ∀ i : Fin M, i.1 ≤ r i)
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) (z : Fin M → R) :
    (Matrix.of fun i j : Fin M ↦ z j ^ r i).det =
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M R (YoungDiagram.diagramOfArray r)) *
        (vandermonde z).det := by
  rw [det_genVandermonde_transpose,
    det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde hr_ge hr z]

/-- Specialization of `Matrix.det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde` to strictly
monotone exponent tuples `r : Fin M → ℕ`. -/
theorem det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde_of_strictMono {R : Type*}
    [CommRing R] {M : ℕ} {r : Fin M → ℕ} (hr : StrictMono r) (z : Fin M → R) :
    (genVandermonde z r).det =
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M R (YoungDiagram.diagramOfArray r)) *
        (vandermonde z).det :=
  let ⟨hge, hmono⟩ := le_and_monotone_sub_of_strictMono hr
  det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde hge hmono z

/-- **Jacobi's Schur quotient over a field** (for `YoungDiagram.betaRev`): if `z : Fin M → K` is
injective and `μ.colLen 0 ≤ M`, then `eval z (diagramSchurPoly M K μ)` is the quotient
`(genVandermonde z (μ.betaRev M)).det / (vandermonde z).det`. -/
theorem det_genVandermonde_betaRev_div_det_vandermonde {K : Type*} [Field K] {M : ℕ}
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ M) {z : Fin M → K} (hz : Function.Injective z) :
    (genVandermonde z (μ.betaRev M)).det / (vandermonde z).det =
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M K μ) := by
  rw [det_genVandermonde_betaRev hμ z,
    mul_div_cancel_right₀ _ (det_vandermonde_ne_zero_iff.mpr hz)]

/-- **Jacobi's Schur quotient over a field** (for `diagramOfArray`): if `z : Fin M → K` is
injective, `∀ i, i ≤ r i`, and `i ↦ r i - i` is monotone, then
`eval z (diagramSchurPoly M K (diagramOfArray r))` equals
`(genVandermonde z r).det / (vandermonde z).det`. -/
theorem det_genVandermonde_div_det_vandermonde {K : Type*} [Field K] {M : ℕ} {r : Fin M → ℕ}
    (hr_ge : ∀ i : Fin M, i.1 ≤ r i) (hr : Monotone (fun i : Fin M ↦ r i - i.1))
    {z : Fin M → K} (hz : Function.Injective z) :
    (genVandermonde z r).det / (vandermonde z).det =
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M K (YoungDiagram.diagramOfArray r)) := by
  rw [det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde hr_ge hr z,
    mul_div_cancel_right₀ _ (det_vandermonde_ne_zero_iff.mpr hz)]

/-- Vanishing of the Schur polynomial evaluation implies vanishing of the generalized Vandermonde
determinant. -/
theorem det_genVandermonde_eq_zero_of_eval_diagramSchurPoly_eq_zero {R : Type*} [CommRing R]
    {M : ℕ} {r : Fin M → ℕ} (hr_ge : ∀ i : Fin M, i.1 ≤ r i)
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) {z : Fin M → R}
    (hschur :
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M R (YoungDiagram.diagramOfArray r)) = 0) :
    (genVandermonde z r).det = 0 := by
  rw [det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde hr_ge hr z, hschur, zero_mul]

/-- Over an integral domain `R`, for pairwise distinct nodes `z : Fin M → R`, the generalized
Vandermonde determinant vanishes if and only if the Schur polynomial of `diagramOfArray r`
vanishes at `z`. -/
theorem det_genVandermonde_eq_zero_iff_eval_diagramSchurPoly_eq_zero {R : Type*} [CommRing R]
    [IsDomain R] {M : ℕ} {r : Fin M → ℕ} (hr_ge : ∀ i : Fin M, i.1 ≤ r i)
    (hr : Monotone (fun i : Fin M ↦ r i - i.1)) {z : Fin M → R}
    (hz : Function.Injective z) :
    (genVandermonde z r).det = 0 ↔
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M R (YoungDiagram.diagramOfArray r)) = 0 := by
  rw [det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde hr_ge hr z, mul_eq_zero,
    or_iff_left (det_vandermonde_ne_zero_iff.mpr hz)]

/-- Vanishing of the Schur polynomial at `z` implies vanishing of the generalized Vandermonde
determinant at `μ.betaRev M`. -/
theorem det_genVandermonde_betaRev_eq_zero_of_eval_eq_zero {R : Type*} [CommRing R] {M : ℕ}
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ M) {z : Fin M → R}
    (hschur : MvPolynomial.eval z (TauCeti.diagramSchurPoly M R μ) = 0) :
    (genVandermonde z (μ.betaRev M)).det = 0 := by
  rw [det_genVandermonde_betaRev hμ z, hschur, zero_mul]

/-- Over an integral domain `R`, for pairwise distinct nodes `z : Fin M → R` and
`μ.colLen 0 ≤ M`, `(genVandermonde z (μ.betaRev M)).det = 0` if and only if
`eval z (diagramSchurPoly M R μ) = 0`. -/
theorem det_genVandermonde_betaRev_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] {M : ℕ}
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ M) {z : Fin M → R} (hz : Function.Injective z) :
    (genVandermonde z (μ.betaRev M)).det = 0 ↔
      MvPolynomial.eval z (TauCeti.diagramSchurPoly M R μ) = 0 := by
  rw [det_genVandermonde_betaRev hμ z, mul_eq_zero,
    or_iff_left (det_vandermonde_ne_zero_iff.mpr hz)]

end Matrix

namespace TauCeti.BoundedSSYT

/-! ### 3. Weight-permuting bijections on `TauCeti.BoundedSSYT` via Bender--Knuth -/

/-- A single Bender--Knuth involution packaged as a permutation of `BoundedSSYT N μ`. -/
def benderKnuthEquiv (N : ℕ) (μ : YoungDiagram) {a b : Fin N} (hab : (b : ℕ) = (a : ℕ) + 1) :
    Equiv.Perm (BoundedSSYT N μ) where
  toFun T := T.benderKnuth hab
  invFun T := T.benderKnuth hab
  left_inv T := T.benderKnuth_benderKnuth hab
  right_inv T := T.benderKnuth_benderKnuth hab

/-- Definitional characterization of `TauCeti.BoundedSSYT.benderKnuthEquiv`. -/
theorem benderKnuthEquiv_def (N : ℕ) (μ : YoungDiagram) {a b : Fin N}
    (hab : (b : ℕ) = (a : ℕ) + 1) :
    (benderKnuthEquiv N μ hab : BoundedSSYT N μ → BoundedSSYT N μ) =
      fun T ↦ T.benderKnuth hab := (rfl)

/-- Evaluation of `TauCeti.BoundedSSYT.benderKnuthEquiv` on a bounded tableau. -/
@[simp]
theorem benderKnuthEquiv_apply (N : ℕ) (μ : YoungDiagram) {a b : Fin N}
    (hab : (b : ℕ) = (a : ℕ) + 1) (T : BoundedSSYT N μ) :
    benderKnuthEquiv N μ hab T = T.benderKnuth hab := (rfl)

/-- `TauCeti.BoundedSSYT.benderKnuthEquiv` is an involution, hence self-inverse. -/
@[simp]
theorem benderKnuthEquiv_symm (N : ℕ) (μ : YoungDiagram) {a b : Fin N}
    (hab : (b : ℕ) = (a : ℕ) + 1) :
    (benderKnuthEquiv N μ hab).symm = benderKnuthEquiv N μ hab := (rfl)

/-- Effect of `TauCeti.BoundedSSYT.benderKnuthEquiv` on tableau weights. -/
theorem weight_benderKnuthEquiv {N : ℕ} {μ : YoungDiagram} (T : BoundedSSYT N μ) {a b : Fin N}
    (hab : (b : ℕ) = (a : ℕ) + 1) (i : Fin N) :
    (benderKnuthEquiv N μ hab T).weight i = T.weight (Equiv.swap a b i) :=
  T.weight_benderKnuth hab i

private lemma exists_list_swap_prod_eq {M : ℕ} (τ : Equiv.Perm (Fin (M + 1))) :
    ∃ l : List (Fin M), (l.map fun k : Fin M ↦ Equiv.swap k.castSucc k.succ).prod = τ := by
  have hmem : τ ∈ Submonoid.closure (Set.range fun k : Fin M ↦ Equiv.swap k.castSucc k.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hmem using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨[k], by simp⟩
  | one =>
    exact ⟨[], by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨lx, hlx⟩ := hx
    obtain ⟨ly, hly⟩ := hy
    exact ⟨lx ++ ly, by simp [hlx, hly]⟩

private lemma weight_list_prod_benderKnuth {M : ℕ} (μ : YoungDiagram) (l : List (Fin M))
    (T : BoundedSSYT (M + 1) μ) (i : Fin (M + 1)) :
    ((l.map fun k : Fin M ↦
        benderKnuthEquiv (M + 1) μ
          (by simp : (k.succ : ℕ) = (k.castSucc : ℕ) + 1)).prod T).weight i =
      T.weight (((l.map fun k : Fin M ↦ Equiv.swap k.castSucc k.succ).prod)⁻¹ i) := by
  induction l generalizing T i with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply,
      mul_inv_rev, Equiv.swap_inv]
    rw [weight_benderKnuthEquiv, ih]

/-- A bijection `Equiv.Perm (BoundedSSYT N μ)` associated to a permutation
`τ : Equiv.Perm (Fin N)`, constructed by choosing a factorization of `τ` into adjacent
transpositions (`Equiv.Perm.mclosure_swap_castSucc_succ`) and composing the corresponding
Bender--Knuth involutions. -/
noncomputable def permEquiv (N : ℕ) (μ : YoungDiagram) (τ : Equiv.Perm (Fin N)) :
    Equiv.Perm (BoundedSSYT N μ) :=
  match N with
  | 0 => 1
  | M + 1 =>
    ((Classical.choose (exists_list_swap_prod_eq τ)).map fun k : Fin M ↦
      benderKnuthEquiv (M + 1) μ (by simp : (k.succ : ℕ) = (k.castSucc : ℕ) + 1)).prod

/-- On the empty alphabet `Fin 0`, `TauCeti.BoundedSSYT.permEquiv` is the identity permutation. -/
@[simp]
theorem permEquiv_zero (μ : YoungDiagram) (τ : Equiv.Perm (Fin 0)) :
    permEquiv 0 μ τ = 1 := (rfl)

/-- **Weight transport of `TauCeti.BoundedSSYT.permEquiv`**: applying
`TauCeti.BoundedSSYT.permEquiv` at `τ` transports the weight vector by `τ`, i.e.,
`(permEquiv N μ τ T).weight i = T.weight (τ⁻¹ i)`. -/
theorem weight_permEquiv {N : ℕ} {μ : YoungDiagram} (T : BoundedSSYT N μ)
    (τ : Equiv.Perm (Fin N)) (i : Fin N) :
    (permEquiv N μ τ T).weight i = T.weight (τ⁻¹ i) := by
  cases N with
  | zero => exact i.elim0
  | succ M =>
    rw [permEquiv, weight_list_prod_benderKnuth,
      Classical.choose_spec (exists_list_swap_prod_eq τ)]

/-- Weight transport of the inverse bijection `(permEquiv N μ τ).symm`:
`((permEquiv N μ τ).symm T).weight i = T.weight (τ i)`. -/
theorem weight_permEquiv_symm {N : ℕ} {μ : YoungDiagram} (T : BoundedSSYT N μ)
    (τ : Equiv.Perm (Fin N)) (i : Fin N) :
    ((permEquiv N μ τ).symm T).weight i = T.weight (τ i) := by
  have h := weight_permEquiv ((permEquiv N μ τ).symm T) τ (τ i)
  simpa using h.symm

/-- Weight-vector form of `TauCeti.BoundedSSYT.weight_permEquiv`:
`(permEquiv N μ τ T).weight = Finsupp.mapDomain τ T.weight`. -/
theorem mapDomain_weight_permEquiv {N : ℕ} {μ : YoungDiagram} (T : BoundedSSYT N μ)
    (τ : Equiv.Perm (Fin N)) :
    (permEquiv N μ τ T).weight = Finsupp.mapDomain τ T.weight := by
  ext i
  rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]
  change (permEquiv N μ τ T).weight i = T.weight (τ⁻¹ i)
  exact weight_permEquiv T τ i

/-- The number of bounded tableaux of shape `μ` with weight `Finsupp.mapDomain τ d` equals the
number with weight `d`. -/
theorem card_weight_perm (N : ℕ) (μ : YoungDiagram) (τ : Equiv.Perm (Fin N))
    (d : Fin N →₀ ℕ) :
    Nat.card {T : BoundedSSYT N μ // T.weight = Finsupp.mapDomain τ d} =
      Nat.card {T : BoundedSSYT N μ // T.weight = d} := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨T, hT⟩ ↦ ⟨(permEquiv N μ τ).symm T, by
        ext i
        rw [weight_permEquiv_symm, hT, ← Finsupp.equivMapDomain_eq_mapDomain,
          Finsupp.equivMapDomain_apply]
        simp⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨permEquiv N μ τ T, by
        rw [mapDomain_weight_permEquiv, hT]⟩
      left_inv := fun ⟨T, _⟩ ↦ Subtype.ext ((permEquiv N μ τ).apply_symm_apply T)
      right_inv := fun ⟨T, _⟩ ↦ Subtype.ext ((permEquiv N μ τ).symm_apply_apply T) }

/-! ### 4. Branching-rule evaluation and tableau cardinalities -/

/-- The number of bounded semistandard Young tableaux of shape `μ` in `Fin N` equals the
evaluation at `(1, …, 1)` of `TauCeti.diagramSchurPoly N ℕ μ`. -/
theorem card_eq_eval_one_diagramSchurPoly (N : ℕ) (μ : YoungDiagram) :
    Fintype.card (BoundedSSYT N μ) =
      MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℕ)) (TauCeti.diagramSchurPoly N ℕ μ) := by
  rw [TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT, Nat.card_eq_fintype_card,
    Nat.cast_id]

/-- Over any commutative semiring `R`, the cast `(Fintype.card (BoundedSSYT N μ) : R)` equals
the evaluation at `(1, …, 1)` of `TauCeti.diagramSchurPoly N R μ`. -/
theorem cast_card_eq_eval_one_diagramSchurPoly (N : ℕ) (μ : YoungDiagram) (R : Type*)
    [CommSemiring R] :
    (Fintype.card (BoundedSSYT N μ) : R) =
      MvPolynomial.eval (fun _ : Fin N ↦ (1 : R)) (TauCeti.diagramSchurPoly N R μ) := by
  rw [TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT, Nat.card_eq_fintype_card]

/-- A shape with more than `N` rows admits zero bounded tableaux in `Fin N`. -/
theorem card_eq_zero_of_lt_colLen {N : ℕ} {μ : YoungDiagram} (h : N < μ.colLen 0) :
    Fintype.card (BoundedSSYT N μ) = 0 := by
  have : IsEmpty (BoundedSSYT N μ) := BoundedSSYT.isEmpty_of_lt_colLen h
  exact Fintype.card_eq_zero

/-- The empty Young diagram has a unique bounded tableau in `Fin N`. -/
theorem card_bot (N : ℕ) : Fintype.card (BoundedSSYT N (⊥ : YoungDiagram)) = 1 :=
  Fintype.card_unique

private lemma colLen_zero_eq_zero_iff {μ : YoungDiagram} : μ.colLen 0 = 0 ↔ μ = ⊥ := by
  constructor
  · intro h
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
    intro hc
    have hi : i < μ.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hc
    omega
  · rintro rfl
    exact YoungDiagram.colLen_bot 0

/-- In the empty alphabet `Fin 0`, `BoundedSSYT 0 μ` has cardinality `1` if `μ.colLen 0 = 0`
(i.e. `μ = ⊥`) and `0` otherwise. -/
theorem card_zero_eq (μ : YoungDiagram) :
    Fintype.card (BoundedSSYT 0 μ) = if μ.colLen 0 = 0 then 1 else 0 := by
  split_ifs with h
  · rw [colLen_zero_eq_zero_iff.mp h]
    exact card_bot 0
  · exact card_eq_zero_of_lt_colLen (Nat.pos_of_ne_zero h)

/-- Any nonempty Young diagram admits zero bounded tableaux in the empty alphabet `Fin 0`. -/
theorem card_zero_of_ne_bot {μ : YoungDiagram} (h : μ ≠ ⊥) :
    Fintype.card (BoundedSSYT 0 μ) = 0 := by
  rw [card_zero_eq, ite_eq_right]
  exact fun h0 ↦ h (colLen_zero_eq_zero_iff.mp h0)

/-- In the one-letter alphabet `Fin 1`, `BoundedSSYT 1 μ` has cardinality `1` if `μ.colLen 0 ≤ 1`
and `0` otherwise. -/
theorem card_one_eq (μ : YoungDiagram) :
    Fintype.card (BoundedSSYT 1 μ) = if μ.colLen 0 ≤ 1 then 1 else 0 := by
  split_ifs with h
  · have huniq : Unique (BoundedSSYT 1 μ) :=
      { default :=
          ⟨{ entry := fun _ _ ↦ 0
             row_weak' := fun _ _ ↦ le_rfl
             col_strict' := fun {i₁ i₂ j} hi hc ↦ by
               have h1 : i₂ < μ.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hc
               omega
             zeros' := fun _ ↦ rfl },
           fun _ _ _ ↦ Nat.zero_lt_one⟩
        uniq := fun T ↦ by
          refine Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)
          by_cases hc : (i, j) ∈ μ
          · exact Nat.lt_one_iff.mp (T.entry_lt hc)
          · exact T.1.zeros hc }
    exact Fintype.card_unique
  · exact card_eq_zero_of_lt_colLen (Nat.lt_of_not_ge h)

private lemma sum_range_multichoose (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), Nat.multichoose n j = Nat.multichoose (n + 1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.multichoose_succ_succ, add_comm]

private lemma rowLen_zero_interlacingShapes_of_colLen_le_one {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 1) :
    (YoungDiagram.interlacingShapes n μ).image (fun ν ↦ ν.rowLen 0) =
      if n = 0 then {0} else Finset.range (μ.rowLen 0 + 1) := by
  classical
  ext m
  simp only [Finset.mem_image, YoungDiagram.mem_interlacingShapes, YoungDiagram.interlacedBy_iff]
  split_ifs with hn
  · subst hn
    simp only [Nat.le_zero, colLen_zero_eq_zero_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨ν, ⟨_, rfl⟩, rfl⟩
      simp
    · rintro rfl
      refine ⟨⊥, ⟨fun i ↦ ?_, rfl⟩, YoungDiagram.rowLen_bot 0⟩
      rw [YoungDiagram.rowLen_bot, YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (by omega))]
      exact ⟨le_rfl, Nat.zero_le _⟩
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨ν, ⟨hint, _⟩, rfl⟩
      exact (hint 0).2
    · intro hm
      let f : Fin 1 → ℕ := fun _ ↦ m
      have hf : Antitone f := antitone_const
      refine ⟨YoungDiagram.ofRowLensFin f hf, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
      · cases i with
        | zero =>
          have h0 : (YoungDiagram.ofRowLensFin f hf).rowLen 0 = m :=
            YoungDiagram.rowLen_ofRowLensFin f hf 0
          rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hμ, h0]
          exact ⟨Nat.zero_le _, hm⟩
        | succ k =>
          have hzero := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf
            (Nat.succ_le_succ (Nat.zero_le k))
          rw [hzero, YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (Nat.le_add_left 1 _)),
            YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (Nat.le_add_left 1 _))]
          exact ⟨le_rfl, le_rfl⟩
      · exact (YoungDiagram.colLen_zero_ofRowLensFin_le f hf).trans hn_pos
      · exact YoungDiagram.rowLen_ofRowLensFin f hf 0

/-- **Single-row tableau cardinality**: if `μ` has at most one row (`μ.colLen 0 ≤ 1`), then
`Fintype.card (BoundedSSYT N μ) = Nat.multichoose N (μ.rowLen 0)`. -/
theorem card_of_colLen_le_one (N : ℕ) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 1) :
    Fintype.card (BoundedSSYT N μ) = Nat.multichoose N (μ.rowLen 0) := by
  classical
  induction N generalizing μ with
  | zero =>
    rw [card_zero_eq]
    rcases Nat.eq_zero_or_pos (μ.rowLen 0) with h0 | hpos
    · have hcol0 : μ.colLen 0 = 0 := by
        by_contra hne
        have hmem : ((0, 0) : ℕ × ℕ) ∈ μ :=
          YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
        have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
        omega
      rw [ite_eq_left hcol0, h0, Nat.multichoose_zero_right]
    · have hcol_ne : μ.colLen 0 ≠ 0 := by
        intro h0
        rw [colLen_zero_eq_zero_iff.mp h0, YoungDiagram.rowLen_bot] at hpos
        exact Nat.lt_irrefl 0 hpos
      rw [ite_eq_right hcol_ne]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hk, Nat.multichoose_zero_succ]
  | succ n ih =>
    rw [card_eq_sum_interlacingShapes]
    rcases eq_or_ne n 0 with rfl | hn
    · have hshapes : YoungDiagram.interlacingShapes 0 μ = {⊥} := by
        ext ν
        simp only [YoungDiagram.mem_interlacingShapes, Nat.le_zero, colLen_zero_eq_zero_iff,
          Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.2
        · rintro rfl
          refine ⟨YoungDiagram.interlacedBy_iff.mpr fun i ↦ ?_, rfl⟩
          rw [YoungDiagram.rowLen_bot,
            YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (by omega))]
          exact ⟨le_rfl, Nat.zero_le _⟩
      rw [hshapes, Finset.sum_singleton, card_bot, Nat.multichoose_one]
    · have hinj :
          Set.InjOn (fun ν : YoungDiagram ↦ ν.rowLen 0)
            (YoungDiagram.interlacingShapes n μ : Set YoungDiagram) := by
        intro ν₁ hν₁ ν₂ hν₂ heq
        have hc₁ : ν₁.colLen 0 ≤ 1 := by
          have hle := (YoungDiagram.mem_interlacingShapes.mp hν₁).1.le
          exact (YoungDiagram.colLen_le_of_le hle 0).trans hμ
        have hc₂ : ν₂.colLen 0 ≤ 1 := by
          have hle := (YoungDiagram.mem_interlacingShapes.mp hν₂).1.le
          exact (YoungDiagram.colLen_le_of_le hle 0).trans hμ
        refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
        cases i with
        | zero => exact heq
        | succ k =>
          rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hc₁.trans (Nat.le_add_left 1 _)),
            YoungDiagram.rowLen_eq_zero_of_colLen_le (hc₂.trans (Nat.le_add_left 1 _))]
      have hcol : ∀ ν ∈ YoungDiagram.interlacingShapes n μ, ν.colLen 0 ≤ 1 := fun ν hν ↦
        (YoungDiagram.colLen_le_of_le (YoungDiagram.mem_interlacingShapes.mp hν).1.le 0).trans hμ
      calc
        ∑ ν ∈ YoungDiagram.interlacingShapes n μ, Fintype.card (BoundedSSYT n ν)
            = ∑ ν ∈ YoungDiagram.interlacingShapes n μ, Nat.multichoose n (ν.rowLen 0) :=
              Finset.sum_congr rfl fun ν hν ↦ ih (hcol ν hν)
        _ = ∑ m ∈ (YoungDiagram.interlacingShapes n μ).image (fun ν ↦ ν.rowLen 0),
              Nat.multichoose n m := (Finset.sum_image hinj).symm
        _ = ∑ m ∈ Finset.range (μ.rowLen 0 + 1), Nat.multichoose n m := by
            rw [rowLen_zero_interlacingShapes_of_colLen_le_one hμ, ite_eq_right hn]
        _ = Nat.multichoose (n + 1) (μ.rowLen 0) := sum_range_multichoose n (μ.rowLen 0)

private lemma rowLen_oneCol (k i : ℕ) :
    (YoungDiagram.ofRowLensFin (fun _ : Fin k ↦ 1) antitone_const).rowLen i =
      if i < k then 1 else 0 := by
  split_ifs with hi
  · exact YoungDiagram.rowLen_ofRowLensFin (fun _ : Fin k ↦ 1) antitone_const ⟨i, hi⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

private lemma colLen_zero_oneCol (k : ℕ) :
    (YoungDiagram.ofRowLensFin (fun _ : Fin k ↦ 1) antitone_const).colLen 0 = k := by
  apply le_antisymm
  · exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  · by_cases hk : k = 0
    · subst hk; exact Nat.zero_le _
    · have hmem : ((k - 1, 0) : ℕ × ℕ) ∈
          YoungDiagram.ofRowLensFin (fun _ : Fin k ↦ 1) antitone_const := by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_oneCol,
          ite_eq_left (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos)]
        exact Nat.zero_lt_one
      have hlt := YoungDiagram.lt_colLen_zero_of_mem hmem
      omega

private lemma eq_oneCol_of_rowLen_le_one {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ 1) :
    μ = YoungDiagram.ofRowLensFin (fun _ : Fin (μ.colLen 0) ↦ 1) antitone_const := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_oneCol]
  split_ifs with hi
  · have hmem : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hi
    have hpos := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hle := (μ.rowLen_anti 0 i (Nat.zero_le i)).trans hμ
    omega
  · exact YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi)

private lemma interlacedBy_oneCol_iff {m : ℕ} {ν : YoungDiagram} :
    (YoungDiagram.ofRowLensFin (fun _ : Fin (m + 1) ↦ 1) antitone_const).InterlacedBy ν ↔
      ν = YoungDiagram.ofRowLensFin (fun _ : Fin m ↦ 1) antitone_const ∨
        ν = YoungDiagram.ofRowLensFin (fun _ : Fin (m + 1) ↦ 1) antitone_const := by
  constructor
  · intro hint
    have hν_le : ν.rowLen 0 ≤ 1 := by
      have h0 := hint.rowLen_le 0
      rw [rowLen_oneCol, ite_eq_left (Nat.zero_lt_succ m)] at h0
      exact h0
    have hcol_le : ν.colLen 0 ≤ m + 1 := by
      have hle := hint.le
      have h1 := YoungDiagram.colLen_le_of_le hle 0
      rwa [colLen_zero_oneCol] at h1
    have hm_le : m ≤ ν.colLen 0 := by
      rcases eq_or_ne m 0 with rfl | hm0
      · exact Nat.zero_le _
      · by_contra hlt
        have hc : ν.colLen 0 ≤ m - 1 := by omega
        have h1 := hint.rowLen_succ_le (m - 1)
        rw [rowLen_oneCol, ite_eq_left (by omega : m - 1 + 1 < m + 1),
          YoungDiagram.rowLen_eq_zero_of_colLen_le hc] at h1
        omega
    rw [eq_oneCol_of_rowLen_le_one hν_le]
    rcases Nat.eq_or_lt_of_le hcol_le with htop | hlt
    · exact Or.inr (by rw [htop])
    · have hm_eq : ν.colLen 0 = m := by omega
      exact Or.inl (by rw [hm_eq])
  · rintro (rfl | rfl)
    · rw [YoungDiagram.interlacedBy_iff]
      intro i
      rw [rowLen_oneCol (m + 1) (i + 1), rowLen_oneCol m i, rowLen_oneCol (m + 1) i]
      split_ifs <;> omega
    · rw [YoungDiagram.interlacedBy_iff]
      intro i
      rw [rowLen_oneCol (m + 1) (i + 1), rowLen_oneCol (m + 1) i]
      split_ifs <;> omega

/-- **Single-column tableau cardinality**: if `μ` has at most one column (`μ.rowLen 0 ≤ 1`), then
`Fintype.card (BoundedSSYT N μ) = N.choose (μ.colLen 0)`. -/
theorem card_of_rowLen_le_one (N : ℕ) {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ 1) :
    Fintype.card (BoundedSSYT N μ) = N.choose (μ.colLen 0) := by
  classical
  induction N generalizing μ with
  | zero =>
    rw [card_zero_eq]
    rcases eq_or_ne (μ.colLen 0) 0 with h0 | hpos
    · rw [ite_eq_left h0, h0, Nat.choose_zero_right]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [ite_eq_right hpos, hm, Nat.choose_zero_succ]
  | succ n ih =>
    rcases eq_or_ne (μ.colLen 0) 0 with h0 | hk
    · have hbot : μ = ⊥ := colLen_zero_eq_zero_iff.mp h0
      subst hbot
      simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [hm]
      have hμ_eq :
          μ = YoungDiagram.ofRowLensFin (fun _ : Fin (m + 1) ↦ 1) antitone_const := by
        rw [eq_oneCol_of_rowLen_le_one hμ, hm]
      rw [hμ_eq, card_eq_sum_interlacingShapes]
      let ν₀ := YoungDiagram.ofRowLensFin (fun _ : Fin m ↦ 1) antitone_const
      let ν₁ := YoungDiagram.ofRowLensFin (fun _ : Fin (m + 1) ↦ 1) antitone_const
      have hν₀_row : ν₀.rowLen 0 ≤ 1 := by
        rw [rowLen_oneCol]; split_ifs <;> omega
      have hν₁_row : ν₁.rowLen 0 ≤ 1 := by
        rw [rowLen_oneCol]; split_ifs <;> omega
      have hν₀_col : ν₀.colLen 0 = m := colLen_zero_oneCol m
      have hν₁_col : ν₁.colLen 0 = m + 1 := colLen_zero_oneCol (m + 1)
      have hint_iff : ∀ ν : YoungDiagram, ν₁.InterlacedBy ν ↔ ν = ν₀ ∨ ν = ν₁ :=
        fun ν ↦ interlacedBy_oneCol_iff
      rcases lt_trichotomy n m with hnm | rfl | hmn
      · have hempty : YoungDiagram.interlacingShapes n ν₁ = ∅ := by
          ext ν
          rw [YoungDiagram.mem_interlacingShapes, hint_iff]
          simp only [Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl)
          · rw [hν₀_col]; omega
          · rw [hν₁_col]; omega
        rw [hempty, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
      · have hsing : YoungDiagram.interlacingShapes n ν₁ = {ν₀} := by
          ext ν
          rw [YoungDiagram.mem_interlacingShapes, hint_iff]
          simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hc⟩
            · rfl
            · rw [hν₁_col] at hc; omega
          · rintro rfl
            exact ⟨Or.inl rfl, hν₀_col.le⟩
        rw [hsing, Finset.sum_singleton, ih hν₀_row, hν₀_col, Nat.choose_self, Nat.choose_self]
      · have hne : ν₀ ≠ ν₁ := fun h ↦ by
          have := congrArg (fun d : YoungDiagram ↦ d.colLen 0) h
          rw [hν₀_col, hν₁_col] at this
          omega
        have hpair : YoungDiagram.interlacingShapes n ν₁ = {ν₀, ν₁} := by
          ext ν
          rw [YoungDiagram.mem_interlacingShapes, hint_iff]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h, _⟩; exact h
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, by rw [hν₀_col]; omega⟩
            · exact ⟨Or.inr rfl, by rw [hν₁_col]; omega⟩
        rw [hpair, Finset.sum_pair hne, ih hν₀_row, ih hν₁_row, hν₀_col, hν₁_col,
          Nat.choose_succ_succ, add_comm]

private def gtCard : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | n + 1, f =>
    ∑ s ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.Icc (f j.succ) (f j.castSucc)), gtCard n s

private lemma card_ofRowLensFin_eq_gtCard :
    ∀ (n : ℕ) (f : Fin n → ℕ) (hf : Antitone f),
      Fintype.card (BoundedSSYT n (YoungDiagram.ofRowLensFin f hf)) = gtCard n f
  | 0, f, hf => by
    have hbot : YoungDiagram.ofRowLensFin f hf = ⊥ :=
      colLen_zero_eq_zero_iff.mp (Nat.le_zero.mp (YoungDiagram.colLen_zero_ofRowLensFin_le f hf))
    rw [hbot, card_bot, gtCard]
  | n + 1, f, hf => by
    let μ := YoungDiagram.ofRowLensFin f hf
    have hμ : μ.colLen 0 ≤ n + 1 := YoungDiagram.colLen_zero_ofRowLensFin_le f hf
    rw [card_eq_sum_interlacingShapes]
    have hpi := YoungDiagram.sum_interlacingShapes_eq_sum_piFinset hμ
      (fun r : Fin n → ℕ ↦
        if hr : Antitone r then Fintype.card (BoundedSSYT n (YoungDiagram.ofRowLensFin r hr))
        else 0)
    have hL :
        ∑ ν ∈ YoungDiagram.interlacingShapes n μ, Fintype.card (BoundedSSYT n ν) =
          ∑ ν ∈ YoungDiagram.interlacingShapes n μ,
            if hr : Antitone (fun j : Fin n ↦ ν.rowLen j.1) then
              Fintype.card
                (BoundedSSYT n (YoungDiagram.ofRowLensFin (fun j : Fin n ↦ ν.rowLen j.1) hr))
            else 0 := by
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      have hanti : Antitone (fun j : Fin n ↦ ν.rowLen j.1) := fun _ _ h ↦ ν.rowLen_anti _ _ h
      split_ifs
      rw [YoungDiagram.ofRowLensFin_rowLen ν (YoungDiagram.mem_interlacingShapes.mp hν).2]
    have hIcc :
        (fun j : Fin n ↦ Finset.Icc (μ.rowLen (j.1 + 1)) (μ.rowLen j.1)) =
          (fun j : Fin n ↦ Finset.Icc (f j.succ) (f j.castSucc)) := by
      funext j
      dsimp only [μ]
      change Finset.Icc ((YoungDiagram.ofRowLensFin f hf).rowLen j.succ.1)
          ((YoungDiagram.ofRowLensFin f hf).rowLen j.castSucc.1) =
        Finset.Icc (f j.succ) (f j.castSucc)
      rw [YoungDiagram.rowLen_ofRowLensFin f hf j.castSucc,
        YoungDiagram.rowLen_ofRowLensFin f hf j.succ]
    rw [hL, hpi, hIcc, gtCard]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' : ∀ j : Fin n, f j.succ ≤ s j ∧ s j ≤ f j.castSucc := fun j ↦
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hs j)
    have hs_anti : Antitone s := fun j k hjk ↦ by
      rcases hjk.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact ((hs' k).2.trans
          (hf (Fin.le_def.mpr (by rw [Fin.val_succ, Fin.val_castSucc]; exact hlt)))).trans
            (hs' j).1
    split_ifs
    exact card_ofRowLensFin_eq_gtCard n s hs_anti

private lemma ofRowLens_two_one_eq_two :
    YoungDiagram.ofRowLens [2, 1] (by decide) =
      YoungDiagram.ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rcases Nat.lt_or_ge i 2 with hi | hi
  · interval_cases i
    · have h0 := YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨0, by decide⟩
      have h1 := YoungDiagram.rowLen_ofRowLensFin ![2, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide)) 0
      simpa using h0.trans h1.symm
    · have h0 := YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨1, by decide⟩
      have h1 := YoungDiagram.rowLen_ofRowLensFin ![2, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide)) 1
      simpa using h0.trans h1.symm
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le ?_,
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi]
    have hle : (YoungDiagram.ofRowLens [2, 1] (by decide)).colLen 0 ≤ 2 := by
      rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]
      decide
    exact hle.trans hi

private lemma ofRowLens_two_one_eq_three :
    YoungDiagram.ofRowLens [2, 1] (by decide) =
      YoungDiagram.ofRowLensFin ![2, 1, 0] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rcases Nat.lt_or_ge i 3 with hi | hi
  · interval_cases i
    · have h0 := YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨0, by decide⟩
      have h1 := YoungDiagram.rowLen_ofRowLensFin ![2, 1, 0]
        (Fin.antitone_iff_succ_le.mpr (by decide)) 0
      simpa using h0.trans h1.symm
    · have h0 := YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨1, by decide⟩
      have h1 := YoungDiagram.rowLen_ofRowLensFin ![2, 1, 0]
        (Fin.antitone_iff_succ_le.mpr (by decide)) 1
      simpa using h0.trans h1.symm
    · have h0 : (YoungDiagram.ofRowLens [2, 1] (by decide)).rowLen 2 = 0 :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le (by
          rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]
          decide)
      have h1 := YoungDiagram.rowLen_ofRowLensFin ![2, 1, 0]
        (Fin.antitone_iff_succ_le.mpr (by decide)) 2
      simpa using h0.trans h1.symm
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le ?_,
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi]
    have hle : (YoungDiagram.ofRowLens [2, 1] (by decide)).colLen 0 ≤ 3 := by
      rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]
      decide
    exact hle.trans hi

private lemma ofRowLens_two_two_eq_three :
    YoungDiagram.ofRowLens [2, 2] (by decide) =
      YoungDiagram.ofRowLensFin ![2, 2, 0] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rcases Nat.lt_or_ge i 3 with hi | hi
  · interval_cases i
    · have h0 := YoungDiagram.rowLen_ofRowLens (w := [2, 2]) (hw := by decide) ⟨0, by decide⟩
      have h1 := YoungDiagram.rowLen_ofRowLensFin ![2, 2, 0]
        (Fin.antitone_iff_succ_le.mpr (by decide)) 0
      simpa using h0.trans h1.symm
    · have h0 := YoungDiagram.rowLen_ofRowLens (w := [2, 2]) (hw := by decide) ⟨1, by decide⟩
      have h1 := YoungDiagram.rowLen_ofRowLensFin ![2, 2, 0]
        (Fin.antitone_iff_succ_le.mpr (by decide)) 1
      simpa using h0.trans h1.symm
    · have h0 : (YoungDiagram.ofRowLens [2, 2] (by decide)).rowLen 2 = 0 :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le (by
          rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]
          decide)
      have h1 := YoungDiagram.rowLen_ofRowLensFin ![2, 2, 0]
        (Fin.antitone_iff_succ_le.mpr (by decide)) 2
      simpa using h0.trans h1.symm
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le ?_,
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi]
    have hle : (YoungDiagram.ofRowLens [2, 2] (by decide)).colLen 0 ≤ 3 := by
      rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]
      decide
    exact hle.trans hi

/-- Number of semistandard Young tableaux of shape `(2, 1)` in `Fin 2` equals `2`. -/
theorem card_two_one_fin_two :
    Fintype.card (BoundedSSYT 2 (YoungDiagram.ofRowLens [2, 1] (by decide))) = 2 := by
  rw [ofRowLens_two_one_eq_two, card_ofRowLensFin_eq_gtCard]
  decide

/-- Number of semistandard Young tableaux of shape `(2, 1)` in `Fin 3` equals `8`. -/
theorem card_two_one_fin_three :
    Fintype.card (BoundedSSYT 3 (YoungDiagram.ofRowLens [2, 1] (by decide))) = 8 := by
  rw [ofRowLens_two_one_eq_three, card_ofRowLensFin_eq_gtCard]
  decide

/-- Number of semistandard Young tableaux of shape `(2, 2)` in `Fin 3` equals `6`. -/
theorem card_two_two_fin_three :
    Fintype.card (BoundedSSYT 3 (YoungDiagram.ofRowLens [2, 2] (by decide))) = 6 := by
  rw [ofRowLens_two_two_eq_three, card_ofRowLensFin_eq_gtCard]
  decide

end TauCeti.BoundedSSYT

namespace Matrix

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for `Matrix.det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde`: for
exponents `r = ![1, 3]` (`diagramOfArray r = ofRowLens [2, 1]`) and `z = ![1, 2] : Fin 2 → ℤ`,
the generalized Vandermonde determinant `6` factors as
`eval z (diagramSchurPoly 2 ℤ (diagramOfArray r)) * (vandermonde z).det = 6 * 1 = 6`. -/
theorem det_genVandermonde_schur_witness_fin_two :
    (genVandermonde (![1, 2] : Fin 2 → ℤ) ![1, 3]).det = 6 ∧
      (vandermonde (![1, 2] : Fin 2 → ℤ)).det = 1 ∧
      MvPolynomial.eval (![1, 2] : Fin 2 → ℤ)
        (TauCeti.diagramSchurPoly 2 ℤ (YoungDiagram.diagramOfArray ![1, 3])) = 6 := by
  have hdet : (genVandermonde (![1, 2] : Fin 2 → ℤ) ![1, 3]).det = 6 :=
    det_genVandermonde_witness_fin_two.1
  have hvan : (vandermonde (![1, 2] : Fin 2 → ℤ)).det = 1 := by
    rw [Matrix.det_vandermonde, Fin.prod_univ_two]
    decide
  have hfac := det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde (R := ℤ)
    (r := ![1, 3]) (by decide) (Fin.monotone_iff_le_succ.mpr (by decide)) ![1, 2]
  rw [hdet, hvan, mul_one] at hfac
  exact ⟨hdet, hvan, hfac.symm⟩

/-- Sharpness of the row bound `μ.colLen 0 ≤ M` in `Matrix.det_genVandermonde_betaRev`: for
`M = 1`, `μ = YoungDiagram.ofRowLens [1, 1] (by decide)` (which has `μ.colLen 0 = 2 > 1`), and
`z = ![2] : Fin 1 → ℤ`, the Schur polynomial `diagramSchurPoly 1 ℤ μ` vanishes identically while
`(genVandermonde z (μ.betaRev 1)).det = 2 ≠ 0`. -/
theorem det_genVandermonde_betaRev_colLen_sharpness :
    let μ := YoungDiagram.ofRowLens [1, 1] (by decide)
    1 < μ.colLen 0 ∧
      MvPolynomial.eval (![2] : Fin 1 → ℤ) (TauCeti.diagramSchurPoly 1 ℤ μ) = 0 ∧
      (genVandermonde (![2] : Fin 1 → ℤ) (μ.betaRev 1)).det = 2 := by
  dsimp only
  have hcol : 1 < (YoungDiagram.ofRowLens [1, 1] (by decide)).colLen 0 := by
    rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]
    decide
  have hschur :
      TauCeti.diagramSchurPoly 1 ℤ (YoungDiagram.ofRowLens [1, 1] (by decide)) = 0 :=
    TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hcol
  have hrow0 : (YoungDiagram.ofRowLens [1, 1] (by decide)).rowLen 0 = 1 :=
    YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
  refine ⟨hcol, by simp [hschur], ?_⟩
  simp [genVandermonde_apply, YoungDiagram.betaRev_apply, hrow0]

end Matrix
