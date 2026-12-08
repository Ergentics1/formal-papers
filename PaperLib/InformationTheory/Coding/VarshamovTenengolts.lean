module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Varshamov–Tenengolts Codes, Higher-Order Syndromes, and Deletion–Substitution Channels

This module develops reusable infrastructure for binary and finite-alphabet deletion–substitution
channels and Varshamov–Tenengolts (VT) codes on `Mathlib` and `TauCeti` carriers:
1. **Single-deletion, single-substitution, and combined operators**: `Fin.deleteIdx`,
   `TauCeti.deleteAt`, `TauCeti.flipAt`, `TauCeti.delSub`, general $(t, s)$ deletion–substitution
   error balls `TauCeti.delSubBall`, list-decodability `TauCeti.IsListDecodableDelSub`, exact
   non-constant binary representation of $(1, 1)$-ball elements as single-deletion plus distinct
   single-substitution descendants, and the exact weight-difference identity modulo $4$ with
   explicit bit-recovery decoder `TauCeti.decodeDelSubBits`.
2. **Higher-order VT syndromes and single-deletion correction**: `TauCeti.higherOrderVTSyndrome`,
   `TauCeti.vtSyndrome`, tail-weight difference `TauCeti.tailWeightDiff`, summation rearrangement
   `TauCeti.vtSyndrome_sub_vtSyndrome_eq`, classical VT codes `TauCeti.vtCode`, and Levenshtein's
   single-deletion correction theorem `TauCeti.vtCode_single_deletion_unique`.
3. **Sima–Bruck sign-block moment vanishing and witnesses**: the general $m$-cutpoint sign-block
   moment-vanishing theorem `TauCeti.eq_zero_of_sum_mul_pow_eq_zero_of_signBlocks`, its
   two-block word equality specialization `TauCeti.eq_of_vtSyndrome_eq_of_two_signBlocks`, and
   concrete positive and hypothesis-sharpness witnesses.

## Main declarations

* `Fin.deleteIdx`, `TauCeti.deleteAt`, `TauCeti.flipAt`, `TauCeti.delSub`,
  `TauCeti.delSubBall`, `TauCeti.IsListDecodableDelSub`: coordinate deletion, binary substitution,
  combined deletion–substitution, $(t, s)$ error balls, and list-decodability.
* `TauCeti.exists_delSub_eq_deleteAt_of_nonconst`,
  `TauCeti.mem_delSubBall_one_one_iff`,
  `TauCeti.exists_delSub_of_mem_delSubBall_of_nonconst`: representation of $(1, 1)$-error ball
  elements of non-constant binary words via distinct deletion and substitution indices.
* `TauCeti.int_hammingNorm_sub_delSub`, `TauCeti.decodeDelSubBits`,
  `TauCeti.decodeDelSubBits_spec`, `TauCeti.eq_of_delSub_eq_of_hammingNorm_modEq`:
  exact integer weight-difference formula $\mathrm{wt}(x) - \mathrm{wt}(E(x, d, e)) =
  x_d + 2 x_e - 1$, modulo-$4$ recovery of $(x_d, x_e)$, and equality of deleted/substituted bits
  and total weights under $\mathrm{wt}(x) \equiv \mathrm{wt}(x') \pmod{4}$.
* `TauCeti.higherOrderVTSyndrome`, `TauCeti.vtSyndrome`, `TauCeti.tailWeightDiff`,
  `TauCeti.vtSyndrome_sub_vtSyndrome_eq`, `TauCeti.eq_of_tailWeightDiff_eq_zero`,
  `TauCeti.vtCode`, `TauCeti.vtCode_single_deletion_unique`: higher-order VT syndromes,
  summation rearrangement, classical VT codes, and Levenshtein single-deletion uniqueness.
* `TauCeti.eq_zero_of_sum_mul_pow_eq_zero_of_signBlocks`,
  `TauCeti.eq_of_vtSyndrome_eq_of_two_signBlocks`: Sima–Bruck sign-block moment-vanishing theorem
  and its two-block specialization for binary words.
* `TauCeti.vtCode_four_zero_single_deletion_witness`,
  `TauCeti.signBlocks_m_one_sharpness_witness`,
  `TauCeti.signBlocks_p0_zero_sharpness_witness`: concrete positive and sharpness witnesses.
-/

@[expose] public section

namespace Fin

/-- Order-preserving index inclusion `Fin (n - 1) → Fin n` skipping coordinate `d : Fin n`. -/
def deleteIdx {n : ℕ} (d : Fin n) (i : Fin (n - 1)) : Fin n :=
  (Fin.succAbove (d.cast (Nat.sub_add_cancel d.pos).symm) i).cast (Nat.sub_add_cancel d.pos)

@[simp]
theorem deleteIdx_succ {n : ℕ} (d : Fin (n + 1)) (i : Fin n) :
    Fin.deleteIdx d i = d.succAbove i :=
  rfl

theorem deleteIdx_injective {n : ℕ} (d : Fin n) : Function.Injective (Fin.deleteIdx d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.pos.ne'
  exact Fin.succAbove_right_injective

theorem deleteIdx_ne {n : ℕ} (d : Fin n) (i : Fin (n - 1)) : Fin.deleteIdx d i ≠ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.pos.ne'
  exact Fin.succAbove_ne d i

theorem deleteIdx_of_lt {n : ℕ} {d : Fin n} {i : Fin (n - 1)} (h : i.val < d.val) :
    (Fin.deleteIdx d i).val = i.val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.pos.ne'
  have hi : i.castSucc < d := Fin.lt_def.mpr h
  rw [deleteIdx_succ, Fin.succAbove_of_castSucc_lt d i hi, Fin.val_castSucc]

theorem deleteIdx_of_ge {n : ℕ} {d : Fin n} {i : Fin (n - 1)} (h : d.val ≤ i.val) :
    (Fin.deleteIdx d i).val = i.val + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.pos.ne'
  have hi : d ≤ i.castSucc := Fin.le_def.mpr h
  rw [deleteIdx_succ, Fin.succAbove_of_le_castSucc d i hi, Fin.val_succ]

theorem deleteIdx_lt_iff {n : ℕ} (d : Fin n) (i : Fin (n - 1)) :
    Fin.deleteIdx d i < d ↔ i.val < d.val := by
  rcases lt_or_ge i.val d.val with h | h
  · simp [Fin.lt_def, deleteIdx_of_lt h, h]
  · simp only [Fin.lt_def, deleteIdx_of_ge h]
    omega

theorem le_deleteIdx_iff {n : ℕ} (d : Fin n) (i : Fin (n - 1)) :
    d ≤ Fin.deleteIdx d i ↔ d.val ≤ i.val := by
  rw [← not_lt, deleteIdx_lt_iff, not_lt]

theorem sum_univ_deleteIdx {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) (d : Fin n) :
    (∑ i : Fin (n - 1), f (Fin.deleteIdx d i)) + f d = ∑ i : Fin n, f i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.pos.ne'
  rw [Fin.sum_univ_succAbove f d, add_comm]
  rfl

end Fin

namespace TauCeti

/-! ### Single-deletion, single-substitution, and combined error balls -/

section DelSubOps

/-- Delete coordinate `d` from a word `x : Fin n → A`. -/
def deleteAt {n : ℕ} {A : Type*} (x : Fin n → A) (d : Fin n) : Fin (n - 1) → A :=
  fun i ↦ x (Fin.deleteIdx d i)

theorem deleteAt_def {n : ℕ} {A : Type*} (x : Fin n → A) (d : Fin n) :
    deleteAt x d = fun i ↦ x (Fin.deleteIdx d i) :=
  rfl

@[simp, grind =]
theorem deleteAt_apply {n : ℕ} {A : Type*} (x : Fin n → A) (d : Fin n) (i : Fin (n - 1)) :
    deleteAt x d i = x (Fin.deleteIdx d i) :=
  rfl

/-- Deleting either of two adjacent coordinates with equal symbols yields the same word. -/
theorem deleteAt_eq_deleteAt_of_adj_eq {n : ℕ} {A : Type*} (x : Fin (n + 1) → A) (k : Fin n)
    (hk : x k.castSucc = x k.succ) :
    deleteAt x k.castSucc = deleteAt x k.succ := by
  ext i
  simp only [deleteAt_apply, Fin.deleteIdx_succ]
  rcases lt_trichotomy i k with hik | rfl | hki
  · have hi1 : i.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hik
    rw [Fin.succAbove_of_castSucc_lt _ _ hi1,
      Fin.succAbove_of_castSucc_lt _ _ (hi1.trans (Fin.castSucc_lt_succ (i := k)))]
  · rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := i)), hk]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hki.le),
      Fin.succAbove_of_le_castSucc _ _ hki]

/-- Flip coordinate `e` of a binary word `x : ι → ZMod 2`. -/
def flipAt {ι : Type*} [DecidableEq ι] (x : ι → ZMod 2) (e : ι) : ι → ZMod 2 :=
  Function.update x e (x e + 1)

theorem flipAt_def {ι : Type*} [DecidableEq ι] (x : ι → ZMod 2) (e : ι) :
    flipAt x e = Function.update x e (x e + 1) :=
  rfl

@[simp, grind =]
theorem flipAt_apply {ι : Type*} [DecidableEq ι] (x : ι → ZMod 2) (e i : ι) :
    flipAt x e i = if i = e then x e + 1 else x i := by
  simp [flipAt, Function.update]

theorem flipAt_apply_self {ι : Type*} [DecidableEq ι] (x : ι → ZMod 2) (e : ι) :
    flipAt x e e = x e + 1 := by
  simp

theorem flipAt_apply_ne {ι : Type*} [DecidableEq ι] (x : ι → ZMod 2) {e i : ι} (h : i ≠ e) :
    flipAt x e i = x i := by
  simp [h]

@[simp]
theorem flipAt_flipAt {ι : Type*} [DecidableEq ι] (x : ι → ZMod 2) (e : ι) :
    flipAt (flipAt x e) e = x := by
  ext i
  by_cases h : i = e
  · subst h
    simp only [flipAt_apply_self]
    have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    rw [add_assoc, htwo, add_zero]
  · simp [h]

theorem flipAt_ne_self {ι : Type*} [DecidableEq ι] (x : ι → ZMod 2) (e : ι) :
    flipAt x e e ≠ x e := by
  rw [flipAt_apply_self]
  have hne : ∀ a : ZMod 2, a + 1 ≠ a := by decide
  exact hne (x e)

/-- Substitute coordinate `e` and delete coordinate `d` in a binary word `x : Fin n → ZMod 2`. -/
def delSub {n : ℕ} (x : Fin n → ZMod 2) (d e : Fin n) : Fin (n - 1) → ZMod 2 :=
  deleteAt (flipAt x e) d

theorem delSub_def {n : ℕ} (x : Fin n → ZMod 2) (d e : Fin n) :
    delSub x d e = deleteAt (flipAt x e) d :=
  rfl

@[simp, grind =]
theorem delSub_apply {n : ℕ} (x : Fin n → ZMod 2) (d e : Fin n) (i : Fin (n - 1)) :
    delSub x d e i = flipAt x e (Fin.deleteIdx d i) :=
  rfl

@[simp]
theorem delSub_self {n : ℕ} (x : Fin n → ZMod 2) (d : Fin n) :
    delSub x d d = deleteAt x d := by
  ext i
  simp [Fin.deleteIdx_ne d i]

private lemma zmod_two_add_one_of_ne : ∀ {a b : ZMod 2}, a ≠ b → a + 1 = b := by
  decide

/-- At an adjacent transition $x_k \neq x_{k+1}$, deleting one coordinate equals flipping it and
deleting the adjacent coordinate. -/
theorem deleteAt_eq_delSub_of_adj_ne {n : ℕ} (x : Fin (n + 1) → ZMod 2) (k : Fin n)
    (hk : x k.castSucc ≠ x k.succ) :
    deleteAt x k.castSucc = delSub x k.succ k.castSucc ∧
      deleteAt x k.succ = delSub x k.castSucc k.succ := by
  constructor <;> ext i <;> simp only [deleteAt_apply, delSub_apply, Fin.deleteIdx_succ]
  · rcases lt_trichotomy i k with hik | rfl | hki
    · have hi1 : i.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hik
      have hi2 : i.castSucc < k.succ := hi1.trans (Fin.castSucc_lt_succ (i := k))
      rw [Fin.succAbove_of_castSucc_lt _ _ hi1, Fin.succAbove_of_castSucc_lt _ _ hi2,
        flipAt_apply_ne _ hi1.ne]
    · rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := i)),
        flipAt_apply_self, zmod_two_add_one_of_ne hk]
    · have hi1 : k.castSucc ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.mpr hki.le
      have hne : i.succ ≠ k.castSucc := ((Fin.castSucc_lt_succ (i := k)).trans_le
        (Fin.succ_le_succ_iff.mpr hki.le)).ne'
      rw [Fin.succAbove_of_le_castSucc _ _ hi1, Fin.succAbove_of_le_castSucc _ _ hki,
        flipAt_apply_ne _ hne]
  · rcases lt_trichotomy i k with hik | rfl | hki
    · have hi2 : i.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hik
      have hi1 : i.castSucc < k.succ := hi2.trans (Fin.castSucc_lt_succ (i := k))
      rw [Fin.succAbove_of_castSucc_lt _ _ hi1, Fin.succAbove_of_castSucc_lt _ _ hi2,
        flipAt_apply_ne _ hi1.ne]
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := i)),
        Fin.succAbove_of_le_castSucc _ _ le_rfl,
        flipAt_apply_self, zmod_two_add_one_of_ne hk.symm]
    · have hi2 : k.castSucc ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.mpr hki.le
      have hne : i.succ ≠ k.succ := (Fin.succ_lt_succ_iff.mpr hki).ne'
      rw [Fin.succAbove_of_le_castSucc _ _ hki, Fin.succAbove_of_le_castSucc _ _ hi2,
        flipAt_apply_ne _ hne]

private lemma exists_adj_ne_of_nonconst {n : ℕ} {x : Fin (n + 1) → ZMod 2}
    (hx₀ : x ≠ Function.const _ 0) (hx₁ : x ≠ Function.const _ 1) :
    ∃ k : Fin n, x k.castSucc ≠ x k.succ := by
  by_contra h
  push Not at h
  have hconst : ∀ i : Fin (n + 1), x i = x 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact (h j).symm.trans ih
  have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hval (x 0) with h0 | h1
  · exact hx₀ (funext fun i ↦ (hconst i).trans h0)
  · exact hx₁ (funext fun i ↦ (hconst i).trans h1)

private lemma deleteAt_eq_of_eq_range {n : ℕ} (x : Fin (n + 1) → ZMod 2)
    {a b : Fin (n + 1)} (hab : a ≤ b)
    (hconst : ∀ k : Fin n, a.val ≤ k.val → k.val < b.val → x k.castSucc = x k.succ) :
    deleteAt x a = deleteAt x b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing a with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this
    rfl
  | succ d ih =>
    have ha_lt : a.val < n := by omega
    let k : Fin n := ⟨a.val, ha_lt⟩
    have hka : k.castSucc = a := Fin.ext rfl
    have hk_val : k.val = a.val := rfl
    have hks_val : k.succ.val = a.val + 1 := rfl
    have hks_le : k.succ ≤ b := Fin.le_def.mpr (by rw [hks_val]; omega)
    have hbd : b.val = k.succ.val + d := by rw [hd, hks_val]; ring
    have hxk : x k.castSucc = x k.succ := hconst k (by omega) (by omega)
    rw [← hka, deleteAt_eq_deleteAt_of_adj_eq x k hxk]
    exact ih hks_le (fun j hj1 hj2 ↦ hconst j (by omega) hj2) hbd

/-- Every single deletion on a non-constant binary word can be realized as a single deletion
together with a single substitution at a distinct coordinate. -/
theorem exists_delSub_eq_deleteAt_of_nonconst {n : ℕ} {x : Fin n → ZMod 2}
    (hx₀ : x ≠ Function.const _ 0) (hx₁ : x ≠ Function.const _ 1) (d : Fin n) :
    ∃ d' e' : Fin n, d' ≠ e' ∧ deleteAt x d = delSub x d' e' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.pos.ne'
  obtain ⟨k, hk⟩ := exists_adj_ne_of_nonconst hx₀ hx₁
  rcases le_total d k.castSucc with hdk | hkd
  · by_cases hex : ∃ j : Fin m, d.val ≤ j.val ∧ j.val < k.castSucc.val ∧
        x j.castSucc ≠ x j.succ
    · classical
      let S : Finset (Fin m) := Finset.univ.filter
        (fun j : Fin m ↦ d.val ≤ j.val ∧ j.val < k.castSucc.val ∧ x j.castSucc ≠ x j.succ)
      have hSne : S.Nonempty := by
        rcases hex with ⟨j, hj1, hj2, hj3⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2, hj3⟩⟩
      let j₀ := S.min' hSne
      have hj₀_mem := Finset.min'_mem S hSne
      rw [Finset.mem_filter] at hj₀_mem
      rcases hj₀_mem with ⟨_, hd_le, hk_lt, hxj₀⟩
      have hrun : ∀ j : Fin m, d.val ≤ j.val → j.val < j₀.castSucc.val →
          x j.castSucc = x j.succ := by
        intro j hj1 hj2
        by_contra hne
        have hjS : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hj1, lt_trans hj2 hk_lt, hne⟩
        exact absurd (Finset.min'_le S j hjS) (not_le_of_gt hj2)
      rw [deleteAt_eq_of_eq_range x (Fin.le_def.mpr hd_le) hrun]
      exact ⟨j₀.succ, j₀.castSucc, (Fin.castSucc_lt_succ (i := j₀)).ne',
        (deleteAt_eq_delSub_of_adj_ne x j₀ hxj₀).1⟩
    · push Not at hex
      rw [deleteAt_eq_of_eq_range x hdk hex]
      exact ⟨k.succ, k.castSucc, (Fin.castSucc_lt_succ (i := k)).ne',
        (deleteAt_eq_delSub_of_adj_ne x k hk).1⟩
  · rcases eq_or_lt_of_le hkd with rfl | hkd_lt
    · exact ⟨k.succ, k.castSucc, (Fin.castSucc_lt_succ (i := k)).ne',
        (deleteAt_eq_delSub_of_adj_ne x k hk).1⟩
    · have hks_le : k.succ ≤ d := hkd_lt
      by_cases hex : ∃ j : Fin m, k.succ.val ≤ j.val ∧ j.val < d.val ∧
          x j.castSucc ≠ x j.succ
      · classical
        let S : Finset (Fin m) := Finset.univ.filter
          (fun j : Fin m ↦ k.succ.val ≤ j.val ∧ j.val < d.val ∧ x j.castSucc ≠ x j.succ)
        have hSne : S.Nonempty := by
          rcases hex with ⟨j, hj1, hj2, hj3⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2, hj3⟩⟩
        let j₀ := S.max' hSne
        have hj₀_mem := Finset.max'_mem S hSne
        rw [Finset.mem_filter] at hj₀_mem
        rcases hj₀_mem with ⟨_, hk_le, hd_lt, hxj₀⟩
        have hrun : ∀ j : Fin m, j₀.succ.val ≤ j.val → j.val < d.val →
            x j.castSucc = x j.succ := by
          intro j hj1 hj2
          by_contra hne
          have hj1' : j₀.val + 1 ≤ j.val := hj1
          have hjS : j ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by omega, hj2, hne⟩
          have hle : j.val ≤ j₀.val := Finset.le_max' S j hjS
          omega
        have hd_le : j₀.succ ≤ d := Fin.le_def.mpr (Nat.succ_le_of_lt hd_lt)
        rw [← deleteAt_eq_of_eq_range x hd_le hrun]
        exact ⟨j₀.castSucc, j₀.succ, (Fin.castSucc_lt_succ (i := j₀)).ne,
          (deleteAt_eq_delSub_of_adj_ne x j₀ hxj₀).2⟩
      · push Not at hex
        rw [← deleteAt_eq_of_eq_range x hks_le hex]
        exact ⟨k.castSucc, k.succ, (Fin.castSucc_lt_succ (i := k)).ne,
          (deleteAt_eq_delSub_of_adj_ne x k hk).2⟩

/-- The `(t, s)` deletion–substitution error ball of `x : Fin n → A`: words obtained by deleting
`t` coordinates of `x` (so `t ≤ n`) and substituting at most `s` remaining symbols. -/
def delSubBall {n : ℕ} {A : Type*} [DecidableEq A] (x : Fin n → A) (t s : ℕ) :
    Set (Fin (n - t) → A) :=
  {y | ∃ (_ : t ≤ n) (ι : Fin (n - t) ↪o Fin n), hammingDist (x ∘ ι) y ≤ s}

theorem mem_delSubBall_def {n : ℕ} {A : Type*} [DecidableEq A] (x : Fin n → A) (t s : ℕ)
    (y : Fin (n - t) → A) :
    y ∈ delSubBall x t s ↔ ∃ (_ : t ≤ n) (ι : Fin (n - t) ↪o Fin n), hammingDist (x ∘ ι) y ≤ s :=
  Iff.rfl

/-- A code `C ⊆ Fin n → A` is list-decodable for `t`-deletion `s`-substitution with list size
`ℓ` if every word in `Fin (n - t) → A` lies in the `(t, s)` error ball of at most `ℓ` codewords. -/
def IsListDecodableDelSub {n : ℕ} {A : Type*} [DecidableEq A] (C : Set (Fin n → A)) (t s ℓ : ℕ) :
    Prop :=
  ∀ y : Fin (n - t) → A, {x ∈ C | y ∈ delSubBall x t s}.encard ≤ ℓ

theorem isListDecodableDelSub_def {n : ℕ} {A : Type*} [DecidableEq A] (C : Set (Fin n → A))
    (t s ℓ : ℕ) :
    IsListDecodableDelSub C t s ℓ ↔
      ∀ y : Fin (n - t) → A, {x ∈ C | y ∈ delSubBall x t s}.encard ≤ ℓ :=
  Iff.rfl

/-- List-decodability is equivalent to every decoding list being finite of `Set.ncard` at most
`ℓ`. -/
theorem isListDecodableDelSub_iff_finite_and_ncard {n : ℕ} {A : Type*} [DecidableEq A]
    (C : Set (Fin n → A)) (t s ℓ : ℕ) :
    IsListDecodableDelSub C t s ℓ ↔
      ∀ y : Fin (n - t) → A,
        {x ∈ C | y ∈ delSubBall x t s}.Finite ∧ {x ∈ C | y ∈ delSubBall x t s}.ncard ≤ ℓ := by
  simp only [isListDecodableDelSub_def, Set.encard_le_coe_iff_finite_ncard_le]

/-- Over a finite alphabet `A`, list-decodability reduces to the `Set.ncard` bound on each decoding
list. -/
theorem isListDecodableDelSub_iff_ncard {n : ℕ} {A : Type*} [DecidableEq A] [Finite A]
    (C : Set (Fin n → A)) (t s ℓ : ℕ) :
    IsListDecodableDelSub C t s ℓ ↔
      ∀ y : Fin (n - t) → A, {x ∈ C | y ∈ delSubBall x t s}.ncard ≤ ℓ := by
  simp only [isListDecodableDelSub_iff_finite_and_ncard, Set.toFinite, true_and]

private lemma orderEmb_succ_eq_succAbove {m : ℕ} (ι : Fin m ↪o Fin (m + 1)) :
    ∃ d : Fin (m + 1), ∀ i : Fin m, ι i = d.succAbove i := by
  classical
  let s : Finset (Fin (m + 1)) := Finset.univ.map ι.toEmbedding
  have hscard : s.card = m := by simp [s]
  have hcompl : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hscard, Nat.add_sub_cancel_left]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨d, fun i ↦ ?_⟩
  have hmem : ∀ j : Fin m, ι j ∈ ({d}ᶜ : Finset (Fin (m + 1))) := by
    intro j
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro h
    have h1 : d ∈ s := h ▸ Finset.mem_map_of_mem ι.toEmbedding (Finset.mem_univ j)
    have h2 : d ∈ Finset.univ \ s := hd ▸ Finset.mem_singleton_self d
    exact (Finset.mem_sdiff.mp h2).2 h1
  have hcard_c : ({d}ᶜ : Finset (Fin (m + 1))).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Nat.add_sub_cancel]
  have heq := Finset.orderEmbOfFin_unique hcard_c hmem ι.strictMono
  have hi := congrFun heq i
  rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb, Fin.succAboveOrderEmb_apply] at hi
  exact hi

/-- A binary word `y` lies in `delSubBall x 1 1` if and only if `y` is obtained from `x` by
a single deletion or by a single deletion together with a substitution at a distinct index. -/
theorem mem_delSubBall_one_one_iff {n : ℕ} (x : Fin n → ZMod 2) (y : Fin (n - 1) → ZMod 2) :
    y ∈ delSubBall x 1 1 ↔
      (∃ d : Fin n, y = deleteAt x d) ∨ (∃ d e : Fin n, d ≠ e ∧ y = delSub x d e) := by
  constructor
  · rintro ⟨hn, ι, hdist⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨d, hd⟩ := orderEmb_succ_eq_succAbove ι
    have hcomp : x ∘ ι = deleteAt x d := by
      ext i
      exact congrArg x (hd i)
    rw [hcomp, hammingDist] at hdist
    let diff : Finset (Fin m) := Finset.univ.filter (fun i ↦ deleteAt x d i ≠ y i)
    have hle1 : diff.card ≤ 1 := hdist
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · left
      refine ⟨d, funext fun i ↦ ?_⟩
      by_contra hne
      have hi : i ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne h.symm⟩
      rw [Finset.card_eq_zero.mp h0] at hi
      exact Finset.notMem_empty i hi
    · right
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      refine ⟨d, d.succAbove i₀, (Fin.succAbove_ne d i₀).symm, funext fun i ↦ ?_⟩
      simp only [delSub_apply, Fin.deleteIdx_succ]
      by_cases hii₀ : i = i₀
      · subst hii₀
        rw [flipAt_apply_self]
        have hmem : i ∈ diff := hi₀ ▸ Finset.mem_singleton_self i
        have hne : deleteAt x d i ≠ y i := (Finset.mem_filter.mp hmem).2
        exact (zmod_two_add_one_of_ne hne).symm
      · rw [flipAt_apply_ne _ (Fin.succAbove_right_injective.ne hii₀)]
        by_contra hne
        have hmem : i ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne h.symm⟩
        rw [hi₀, Finset.mem_singleton] at hmem
        exact hii₀ hmem
  · rintro (⟨d, rfl⟩ | ⟨d, e, hne, rfl⟩)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.pos.ne'
      refine ⟨Nat.succ_pos _, d.succAboveOrderEmb, ?_⟩
      have hcomp : x ∘ d.succAboveOrderEmb = deleteAt x d := rfl
      rw [hcomp, hammingDist_self]
      exact Nat.zero_le 1
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.pos.ne'
      refine ⟨Nat.succ_pos _, d.succAboveOrderEmb, ?_⟩
      rw [hammingDist]
      have hsub : Finset.univ.filter
          (fun i : Fin m ↦ (x ∘ d.succAboveOrderEmb) i ≠ delSub x d e i) ⊆
          Finset.univ.filter (fun i : Fin m ↦ d.succAbove i = e) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hne_i
        exact hi.2 (flipAt_apply_ne x hne_i).symm
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_le_one]
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact Fin.succAbove_right_injective (hi.trans hj.symm)

/-- For a non-constant binary word `x`, every element of `delSubBall x 1 1` is obtained by
deleting one symbol and substituting one symbol at a distinct position. -/
theorem exists_delSub_of_mem_delSubBall_of_nonconst {n : ℕ} {x : Fin n → ZMod 2}
    (hx₀ : x ≠ Function.const _ 0) (hx₁ : x ≠ Function.const _ 1)
    {y : Fin (n - 1) → ZMod 2} (hy : y ∈ delSubBall x 1 1) :
    ∃ d e : Fin n, d ≠ e ∧ y = delSub x d e := by
  rcases (mem_delSubBall_one_one_iff x y).1 hy with ⟨d, rfl⟩ | ⟨d, e, hne, rfl⟩
  · exact exists_delSub_eq_deleteAt_of_nonconst hx₀ hx₁ d
  · exact ⟨d, e, hne, rfl⟩

private lemma int_zmod_two_val_add_one (a : ZMod 2) :
    ((a + 1 : ZMod 2).val : ℤ) = 1 - (a.val : ℤ) := by
  fin_cases a <;> decide

private lemma int_hammingNorm_eq_sum {ι : Type*} [Fintype ι] (z : ι → ZMod 2) :
    (hammingNorm z : ℤ) = ∑ i : ι, ((z i).val : ℤ) := by
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h01 : ∀ a : ZMod 2, ((if a ≠ 0 then 1 else 0 : ℕ) : ℤ) = (a.val : ℤ) := by decide
  exact h01 (z i)

private lemma int_hammingNorm_flipAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ZMod 2) (e : ι) :
    (hammingNorm (flipAt x e) : ℤ) = (hammingNorm x : ℤ) + (1 - 2 * ((x e).val : ℤ)) := by
  rw [int_hammingNorm_eq_sum, int_hammingNorm_eq_sum]
  have h1 : (∑ i : ι, ((flipAt x e i).val : ℤ)) =
      (∑ i : ι, ((x i).val : ℤ)) + (((flipAt x e e).val : ℤ) - ((x e).val : ℤ)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
    have hcongr : ∑ i ∈ Finset.univ.erase e, ((flipAt x e i).val : ℤ) =
        ∑ i ∈ Finset.univ.erase e, ((x i).val : ℤ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [flipAt_apply_ne _ (Finset.ne_of_mem_erase hi)]
    rw [hcongr]
    ring
  rw [h1, flipAt_apply_self, int_zmod_two_val_add_one]
  ring

/-- Exact integer weight-difference formula $\mathrm{wt}(x) - \mathrm{wt}(E(x, d, e)) =
x_d + 2 x_e - 1 \in \{-1, 0, 1, 2\}$ for $d \neq e$. -/
theorem int_hammingNorm_sub_delSub {n : ℕ} (x : Fin n → ZMod 2) {d e : Fin n} (hne : d ≠ e) :
    (hammingNorm x : ℤ) - (hammingNorm (delSub x d e) : ℤ) =
      ((x d).val : ℤ) + 2 * ((x e).val : ℤ) - 1 := by
  have hdel : (hammingNorm (delSub x d e) : ℤ) + ((flipAt x e d).val : ℤ) =
      (hammingNorm (flipAt x e) : ℤ) := by
    rw [int_hammingNorm_eq_sum, int_hammingNorm_eq_sum, delSub_def]
    exact Fin.sum_univ_deleteIdx (fun i ↦ ((flipAt x e i).val : ℤ)) d
  rw [flipAt_apply_ne _ hne, int_hammingNorm_flipAt] at hdel
  omega

/-- Recover the deleted and substituted bits $(x_d, x_e) \in \mathbb{F}_2 \times \mathbb{F}_2$
from $\mathrm{wt}(x) \bmod 4$ and $\mathrm{wt}(E(x, d, e))$. -/
def decodeDelSubBits (w₀ : ZMod 4) (wy : ℕ) : ZMod 2 × ZMod 2 :=
  let diff : ZMod 4 := w₀ - (wy : ZMod 4) + 1
  (if diff.val % 2 = 1 then 1 else 0, if 2 ≤ diff.val then 1 else 0)

theorem decodeDelSubBits_spec {n : ℕ} (x : Fin n → ZMod 2) {d e : Fin n} (hne : d ≠ e) :
    decodeDelSubBits (hammingNorm x : ZMod 4) (hammingNorm (delSub x d e)) = (x d, x e) := by
  have hwt := int_hammingNorm_sub_delSub x hne
  have hnat : hammingNorm x + 1 =
      hammingNorm (delSub x d e) + ((x d).val + 2 * (x e).val) := by
    omega
  have hz : ((hammingNorm x + 1 : ℕ) : ZMod 4) =
      ((hammingNorm (delSub x d e) + ((x d).val + 2 * (x e).val) : ℕ) : ZMod 4) := by
    rw [hnat]
  have hcast : ((hammingNorm x : ZMod 4) - (hammingNorm (delSub x d e) : ZMod 4) + 1 : ZMod 4) =
      ((x d).val : ZMod 4) + 2 * ((x e).val : ZMod 4) := by
    push_cast at hz
    linear_combination hz
  simp only [decodeDelSubBits]
  rw [hcast]
  have hx2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hx2 (x d) with hd | hd <;> rcases hx2 (x e) with he | he <;>
    simp only [hd, he] <;> decide

/-- If two words have congruent weights modulo $4$ and yield the same word after a deletion and
distinct substitution, then their deleted bits, substituted bits, and total weights coincide. -/
theorem eq_of_delSub_eq_of_hammingNorm_modEq {n : ℕ} {x x' : Fin n → ZMod 2}
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    {d₁ e₁ d₂ e₂ : Fin n} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hE : delSub x d₁ e₁ = delSub x' d₂ e₂) :
    x d₁ = x' d₂ ∧ x e₁ = x' e₂ ∧ hammingNorm x = hammingNorm x' := by
  have hbits1 := decodeDelSubBits_spec x hne₁
  have hbits2 := decodeDelSubBits_spec x' hne₂
  rw [hwt, hE, hbits2] at hbits1
  obtain ⟨hxd, hxe⟩ := Prod.mk.inj hbits1
  have h1 := int_hammingNorm_sub_delSub x hne₁
  have h2 := int_hammingNorm_sub_delSub x' hne₂
  rw [hE, ← hxd, ← hxe] at h1
  exact ⟨hxd.symm, hxe.symm, by omega⟩

end DelSubOps

/-! ### Higher-order Varshamov–Tenengolts syndromes and single-deletion correction -/

section VTSyndromes

/-- Auxiliary $k$th-order cumulative-weight VT syndrome ($k = j - 1$). -/
def higherOrderVTSyndrome {n : ℕ} (k : ℕ) (x : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, (∑ ℓ : Fin n, if ℓ ≤ i then (ℓ.val + 1) ^ k else 0) * (x i).val

/-- The $j$th-order Varshamov–Tenengolts syndrome $f_j(x)$ for $j \ge 1$. -/
def vtSyndrome {n : ℕ} (j : ℕ) (x : Fin n → ZMod 2) : ℕ :=
  higherOrderVTSyndrome (j - 1) x

theorem vtSyndrome_def {n : ℕ} (j : ℕ) (x : Fin n → ZMod 2) :
    vtSyndrome j x =
      ∑ i : Fin n, (∑ ℓ : Fin n, if ℓ ≤ i then (ℓ.val + 1) ^ (j - 1) else 0) * (x i).val :=
  rfl

theorem vtSyndrome_one_eq {n : ℕ} (x : Fin n → ZMod 2) :
    vtSyndrome 1 x = ∑ i : Fin n, (i.val + 1) * (x i).val := by
  simp only [vtSyndrome_def, Nat.sub_self, pow_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcnt : (∑ ℓ : Fin n, if ℓ ≤ i then 1 else 0) = i.val + 1 := by
    rw [← Finset.card_filter]
    have hsub : Finset.univ.filter (fun ℓ : Fin n ↦ ℓ ≤ i) = Finset.Iic i := by
      ext ℓ
      simp
    rw [hsub, Fin.card_Iic]
  rw [hcnt]

/-- Tail-weight difference
$u_i(x, x') = \sum_{\ell = i}^{n-1} (x_\ell - x'_\ell)$ in $\mathbb{Z}$. -/
def tailWeightDiff {n : ℕ} (x x' : Fin n → ZMod 2) (i : Fin n) : ℤ :=
  ∑ ℓ : Fin n, if i ≤ ℓ then ((x ℓ).val : ℤ) - ((x' ℓ).val : ℤ) else 0

theorem tailWeightDiff_def {n : ℕ} (x x' : Fin n → ZMod 2) (i : Fin n) :
    tailWeightDiff x x' i =
      ∑ ℓ : Fin n, if i ≤ ℓ then ((x ℓ).val : ℤ) - ((x' ℓ).val : ℤ) else 0 :=
  rfl

private lemma int_vtSyndrome_eq_sum_tail {n : ℕ} (j : ℕ) (x : Fin n → ZMod 2) :
    (vtSyndrome j x : ℤ) =
      ∑ ℓ : Fin n, (∑ i : Fin n, if ℓ ≤ i then ((x i).val : ℤ) else 0) *
        ((ℓ.val + 1 : ℤ) ^ (j - 1)) := by
  rw [vtSyndrome_def]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Summation rearrangement identity:
$f_j(x) - f_j(x') = \sum_{i=0}^{n-1} u_i(x, x') (i + 1)^{j - 1}$. -/
theorem vtSyndrome_sub_vtSyndrome_eq {n : ℕ} (j : ℕ) (x x' : Fin n → ZMod 2) :
    (vtSyndrome j x : ℤ) - (vtSyndrome j x' : ℤ) =
      ∑ i : Fin n, tailWeightDiff x x' i * ((i.val + 1 : ℤ) ^ (j - 1)) := by
  rw [int_vtSyndrome_eq_sum_tail, int_vtSyndrome_eq_sum_tail, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tailWeightDiff_def, ← sub_mul, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> ring

/-- Vanishing of all tail-weight differences $u_i(x, x') = 0$ implies $x = x'$. -/
theorem eq_of_tailWeightDiff_eq_zero {n : ℕ} {x x' : Fin n → ZMod 2}
    (hu : ∀ i : Fin n, tailWeightDiff x x' i = 0) : x = x' := by
  ext i
  have hval : ((x i).val : ℤ) = ((x' i).val : ℤ) := by
    by_cases hi : i.val + 1 < n
    · let i' : Fin n := ⟨i.val + 1, hi⟩
      have hi_lt : i < i' := Fin.lt_def.mpr (by simp [i'])
      have hsub : tailWeightDiff x x' i - tailWeightDiff x x' i' =
          ((x i).val : ℤ) - ((x' i).val : ℤ) := by
        rw [tailWeightDiff_def, tailWeightDiff_def, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single i]
        · have hnot : ¬ (i' ≤ i) := not_le_of_gt hi_lt
          simp [hnot]
        · intro ℓ _ hℓi
          have hiff : i ≤ ℓ ↔ i' ≤ ℓ := by
            simp only [Fin.le_def, i']
            omega
          by_cases hle : i ≤ ℓ
          · have hle' : i' ≤ ℓ := hiff.mp hle
            simp [hle, hle']
          · have hle' : ¬ (i' ≤ ℓ) := fun h ↦ hle (hiff.mpr h)
            simp [hle, hle']
        · intro hmem
          exact absurd (Finset.mem_univ i) hmem
      rw [hu i, hu i', sub_zero] at hsub
      omega
    · have h1 := hu i
      rw [tailWeightDiff_def, Finset.sum_eq_single i] at h1
      · simp only [le_refl, ↓reduceIte] at h1
        omega
      · intro ℓ _ hℓi
        have hnot : ¬ (i ≤ ℓ) := by
          simp only [Fin.le_def]
          have hℓ_lt : ℓ.val < n := ℓ.isLt
          have hne : ℓ.val ≠ i.val := Fin.val_ne_of_ne hℓi
          omega
        simp [hnot]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
  exact ZMod.val_injective 2 (Int.ofNat.inj hval)

/-- Flipping coordinate `e` shifts the first-order VT syndrome by $(e + 1)(1 - 2 x_e)$. -/
theorem vtSyndrome_flipAt_sub {n : ℕ} (x : Fin n → ZMod 2) (e : Fin n) :
    (vtSyndrome 1 (flipAt x e) : ℤ) - (vtSyndrome 1 x : ℤ) =
      (e.val + 1 : ℤ) * (1 - 2 * ((x e).val : ℤ)) := by
  rw [vtSyndrome_one_eq, vtSyndrome_one_eq]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
  · rw [flipAt_apply_self, int_zmod_two_val_add_one]
    ring
  · intro i _ hie
    rw [flipAt_apply_ne _ hie, sub_self]
  · intro hmem
    exact absurd (Finset.mem_univ e) hmem

/-- The classical binary Varshamov–Tenengolts code $\mathrm{VT}_n(a)$. -/
def vtCode (n : ℕ) (a : ZMod (n + 1)) : Set (Fin n → ZMod 2) :=
  {x | (vtSyndrome 1 x : ZMod (n + 1)) = a}

@[simp, grind =]
theorem mem_vtCode_iff {n : ℕ} (a : ZMod (n + 1)) (x : Fin n → ZMod 2) :
    x ∈ vtCode n a ↔ (vtSyndrome 1 x : ZMod (n + 1)) = a :=
  Iff.rfl

private lemma sum_ite_le_succAbove {m : ℕ} (z : Fin (m + 1) → ZMod 2) (d i : Fin (m + 1)) :
    (∑ k : Fin (m + 1), if i ≤ k then ((z k).val : ℤ) else 0) =
      (∑ j : Fin m, if (if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1)
        then ((z (d.succAbove j)).val : ℤ) else 0) +
      (if i ≤ d then ((z d).val : ℤ) else 0) := by
  have hsplit := Fin.sum_univ_succAbove
    (fun k : Fin (m + 1) ↦ if i ≤ k then ((z k).val : ℤ) else 0) d
  rw [hsplit, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : i ≤ d.succAbove j ↔ if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1 := by
    split_ifs with hid
    · constructor
      · intro h
        by_contra hlt
        rw [not_le] at hlt
        have h1 : j.castSucc < d := (Fin.lt_def.mpr hlt).trans_le hid
        rw [Fin.succAbove_of_castSucc_lt _ _ h1] at h
        exact absurd h (not_le_of_gt (Fin.lt_def.mpr hlt))
      · intro h
        by_cases hjd : j.castSucc < d
        · rw [Fin.succAbove_of_castSucc_lt _ _ hjd]
          exact Fin.le_def.mpr h
        · rw [not_lt] at hjd
          rw [Fin.succAbove_of_le_castSucc _ _ hjd]
          exact Fin.le_def.mpr (by simp; omega)
    · rw [not_le] at hid
      constructor
      · intro h
        have hle : d.succAbove j ≤ j.succ := by
          by_cases hjd : j.castSucc < d
          · rw [Fin.succAbove_of_castSucc_lt _ _ hjd]
            exact (Fin.castSucc_lt_succ (i := j)).le
          · rw [not_lt] at hjd
            rw [Fin.succAbove_of_le_castSucc _ _ hjd]
        exact Fin.le_def.mp (h.trans hle)
      · intro h
        have hlt : d < j.succ := hid.trans_le (Fin.le_def.mpr h)
        have hle : d ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        exact Fin.le_def.mpr h
  simp only [hiff]

private lemma tailWeightDiff_deleteAt_of_le {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ d₂ : Fin (m + 1)} (hd : d₁ ≤ d₂) (hdel : deleteAt x d₁ = deleteAt x' d₂) :
    (∀ i : Fin (m + 1), i ≤ d₁ →
      tailWeightDiff x x' i = ((x d₁).val : ℤ) - ((x' d₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), d₁ < i → i ≤ d₂ →
      tailWeightDiff x x' i = ((x i).val : ℤ) - ((x' d₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), d₂ < i →
      tailWeightDiff x x' i = 0) := by
  have hy : ∀ j : Fin m, ((x (d₁.succAbove j)).val : ℤ) = ((x' (d₂.succAbove j)).val : ℤ) := by
    intro j
    have hj := congrFun hdel j
    simp only [deleteAt_apply, Fin.deleteIdx_succ] at hj
    rw [hj]
  have htail_sub : ∀ i : Fin (m + 1),
      tailWeightDiff x x' i =
        (∑ k : Fin (m + 1), if i ≤ k then ((x k).val : ℤ) else 0) -
        (∑ k : Fin (m + 1), if i ≤ k then ((x' k).val : ℤ) else 0) := by
    intro i
    rw [tailWeightDiff_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  refine ⟨fun i hi1 ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi2 ↦ ?_⟩
  · have hi2 : i ≤ d₂ := hi1.trans hd
    rw [htail_sub, sum_ite_le_succAbove x d₁ i, sum_ite_le_succAbove x' d₂ i]
    simp only [hi1, ↓reduceIte, hi2]
    have hsum_eq : (∑ j : Fin m, if i.val ≤ j.val then ((x (d₁.succAbove j)).val : ℤ) else 0) =
        ∑ j : Fin m, if i.val ≤ j.val then ((x' (d₂.succAbove j)).val : ℤ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hy j]
    omega
  · have hnot1 : ¬ (i ≤ d₁) := not_le_of_gt hi1
    rw [htail_sub, sum_ite_le_succAbove x d₁ i, sum_ite_le_succAbove x' d₂ i]
    simp only [hnot1, ↓reduceIte, hi2]
    have hi_le_val : i.val ≤ d₂.val := Fin.le_def.mp hi2
    have hd2_lt : d₂.val < m + 1 := d₂.isLt
    have hd1_lt_val : d₁.val < i.val := Fin.lt_def.mp hi1
    let j₀ : Fin m := ⟨i.val - 1, by omega⟩
    have hj₀_val : j₀.val = i.val - 1 := rfl
    have hj₀_succ : j₀.succ = i := Fin.ext (by simp [j₀]; omega)
    have hj₀_d1 : d₁.succAbove j₀ = i := by
      have hle : d₁ ≤ j₀.castSucc := Fin.le_def.mpr (by simp [j₀]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle, hj₀_succ]
    have hdiff_sum :
        (∑ j : Fin m, if i.val ≤ j.val + 1 then ((x (d₁.succAbove j)).val : ℤ) else 0) -
        (∑ j : Fin m, if i.val ≤ j.val then ((x' (d₂.succAbove j)).val : ℤ) else 0) =
          ((x i).val : ℤ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
      · have h1 : i.val ≤ j₀.val + 1 := by omega
        have h2 : ¬ (i.val ≤ j₀.val) := by omega
        simp [h1, h2, hj₀_d1]
      · intro j _ hjj₀
        have hne_val : j.val ≠ j₀.val := Fin.val_ne_of_ne hjj₀
        have hiff : i.val ≤ j.val + 1 ↔ i.val ≤ j.val := by omega
        rw [hy j]
        by_cases hle : i.val ≤ j.val
        · have hle1 : i.val ≤ j.val + 1 := hiff.mpr hle
          simp [hle, hle1]
        · have hle1 : ¬ (i.val ≤ j.val + 1) := fun h ↦ hle (hiff.mp h)
          simp [hle, hle1]
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    omega
  · have hnot1 : ¬ (i ≤ d₁) := not_le_of_gt (hd.trans_lt hi2)
    have hnot2 : ¬ (i ≤ d₂) := not_le_of_gt hi2
    rw [htail_sub, sum_ite_le_succAbove x d₁ i, sum_ite_le_succAbove x' d₂ i]
    simp only [hnot1, ↓reduceIte, hnot2]
    have hsum_eq :
        (∑ j : Fin m, if i.val ≤ j.val + 1 then ((x (d₁.succAbove j)).val : ℤ) else 0) =
        ∑ j : Fin m, if i.val ≤ j.val + 1 then ((x' (d₂.succAbove j)).val : ℤ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hy j]
    omega

private lemma vtCode_single_deletion_unique_le {n : ℕ} {a : ZMod (n + 1)}
    {x x' : Fin n → ZMod 2} (hx : x ∈ vtCode n a) (hx' : x' ∈ vtCode n a)
    {d₁ d₂ : Fin n} (hd : d₁ ≤ d₂) (hdel : deleteAt x d₁ = deleteAt x' d₂) :
    x = x' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d₁.pos.ne'
  obtain ⟨h1, h2, h3⟩ := tailWeightDiff_deleteAt_of_le hd hdel
  have hsign_and_bound :
      ((∀ i : Fin (m + 1), 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), tailWeightDiff x x' i ≤ 0)) ∧
      (∀ i : Fin (m + 1), |tailWeightDiff x x' i| ≤ 1) := by
    have hxd1_0 : (0 : ℤ) ≤ ((x d₁).val : ℤ) := Int.natCast_nonneg _
    have hxd1_1 : ((x d₁).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x d₁); omega
    have hxd2_0 : (0 : ℤ) ≤ ((x' d₂).val : ℤ) := Int.natCast_nonneg _
    have hxd2_1 : ((x' d₂).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x' d₂); omega
    have hb : ∀ i : Fin (m + 1), |tailWeightDiff x x' i| ≤ 1 := by
      intro i
      have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
      have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, abs_le]; omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, abs_le]; omega
        · rw [h3 i hd2i]; norm_num
    refine ⟨?_, hb⟩
    by_cases hzd2 : x' d₂ = 0
    · left
      intro i
      have hval0 : ((x' d₂).val : ℤ) = 0 := by simp [hzd2]
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hval0, sub_zero]; exact Int.natCast_nonneg _
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hval0, sub_zero]; exact Int.natCast_nonneg _
        · rw [h3 i hd2i]
    · right
      intro i
      have hval1 : ((x' d₂).val : ℤ) = 1 := by
        have hnz : ∀ z : ZMod 2, z ≠ 0 → (z.val : ℤ) = 1 := by decide
        exact hnz (x' d₂) hzd2
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hval1]; omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hval1]
          have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
          omega
        · rw [h3 i hd2i]
  rcases hsign_and_bound with ⟨hsign, hbound⟩
  have hsum_abs : |∑ i : Fin (m + 1), tailWeightDiff x x' i| ≤ (m + 1 : ℤ) := by
    calc |∑ i : Fin (m + 1), tailWeightDiff x x' i|
      _ ≤ ∑ i : Fin (m + 1), |tailWeightDiff x x' i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (m + 1), (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ hbound i
      _ = (m + 1 : ℤ) := by simp
  have hdvd : ((m + 1 + 1 : ℕ) : ℤ) ∣ ∑ i : Fin (m + 1), tailWeightDiff x x' i := by
    have hdiff := vtSyndrome_sub_vtSyndrome_eq 1 x x'
    simp only [Nat.sub_self, pow_zero, mul_one] at hdiff
    rw [← hdiff]
    have hmod : (vtSyndrome 1 x : ZMod (m + 1 + 1)) = (vtSyndrome 1 x' : ZMod (m + 1 + 1)) :=
      hx.trans hx'.symm
    rw [← sub_eq_zero] at hmod
    have hcast : (((vtSyndrome 1 x : ℤ) - (vtSyndrome 1 x' : ℤ) : ℤ) : ZMod (m + 1 + 1)) = 0 := by
      push_cast
      exact hmod
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have hsum_zero : (∑ i : Fin (m + 1), tailWeightDiff x x' i) = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, abs_mul] at hsum_abs
    have hpos : (0 : ℤ) ≤ ((m + 1 + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [abs_of_nonneg hpos] at hsum_abs
    have hk0 : k = 0 := by
      by_contra hk_ne
      have habs : 1 ≤ |k| := Int.one_le_abs hk_ne
      have hmul : ((m + 1 + 1 : ℕ) : ℤ) * 1 ≤ ((m + 1 + 1 : ℕ) : ℤ) * |k| :=
        Int.mul_le_mul_of_nonneg_left habs hpos
      omega
    simp [hk, hk0]
  have hu_zero : ∀ i : Fin (m + 1), tailWeightDiff x x' i = 0 := by
    rcases hsign with hpos | hneg
    · exact fun i ↦ Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hpos j) |>.mp hsum_zero i
        (Finset.mem_univ i)
    · have hsum_neg : (∑ i : Fin (m + 1), -tailWeightDiff x x' i) = 0 := by
        rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
      intro i
      have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ neg_nonneg.mpr (hneg j)) |>.mp
        hsum_neg i (Finset.mem_univ i)
      omega
  exact eq_of_tailWeightDiff_eq_zero hu_zero

/-- Levenshtein's single-deletion correction theorem: if two words in $\mathrm{VT}_n(a)$ agree
after deleting one coordinate from each, then the two words are equal. -/
theorem vtCode_single_deletion_unique {n : ℕ} {a : ZMod (n + 1)}
    {x x' : Fin n → ZMod 2} (hx : x ∈ vtCode n a) (hx' : x' ∈ vtCode n a)
    {d₁ d₂ : Fin n} (hdel : deleteAt x d₁ = deleteAt x' d₂) :
    x = x' := by
  rcases le_total d₁ d₂ with hd | hd
  · exact vtCode_single_deletion_unique_le hx hx' hd hdel
  · exact (vtCode_single_deletion_unique_le hx' hx hd hdel.symm).symm

end VTSyndromes

/-! ### Sima–Bruck sign-block moment vanishing and concrete witnesses -/

section SimaBruck

private lemma sum_mul_poly_eval_eq_zero {n m : ℕ} {u : Fin n → ℤ}
    (hmom : ∀ k ≤ m, ∑ i : Fin n, u i * ((i.val + 1 : ℤ) ^ k) = 0)
    (P : Polynomial ℤ) (hdeg : P.natDegree ≤ m) :
    ∑ i : Fin n, u i * P.eval (i.val + 1 : ℤ) = 0 := by
  have hP := Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)
  calc ∑ i : Fin n, u i * P.eval (i.val + 1 : ℤ)
    _ = ∑ i : Fin n, u i *
        (∑ k ∈ Finset.range (m + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k).eval
          (i.val + 1 : ℤ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hP]
    _ = ∑ i : Fin n, ∑ k ∈ Finset.range (m + 1),
        P.coeff k * (u i * ((i.val + 1 : ℤ) ^ k)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X_pow]
        ring
    _ = ∑ k ∈ Finset.range (m + 1), P.coeff k * (∑ i : Fin n, u i * ((i.val + 1 : ℤ) ^ k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [hmom k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_zero]

private lemma odd_linear_sign {a b : ℕ} :
    (a < b → 2 * (a + 1 : ℤ) - (2 * (b : ℤ) + 1) < 0) ∧
    (b ≤ a → 0 < 2 * (a + 1 : ℤ) - (2 * (b : ℤ) + 1)) := by
  constructor <;> intro h <;> omega

private lemma prod_odd_linear_ne_zero {m : ℕ} (p : ℕ → ℕ) (a : ℕ) :
    (∏ r ∈ Finset.range m, (2 * (a + 1 : ℤ) - (2 * (p r : ℤ) + 1))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro r _
  omega

private lemma prod_odd_linear_sign {m : ℕ} (p : ℕ → ℕ)
    (j : ℕ) (hj : j ≤ m) (a : ℕ) (ha1 : ∀ r < j, p r ≤ a) (ha2 : ∀ r, j ≤ r → r < m → a < p r) :
    0 < (-1 : ℤ) ^ (m - j) * (∏ r ∈ Finset.range m, (2 * (a + 1 : ℤ) - (2 * (p r : ℤ) + 1))) := by
  induction m generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hj with rfl | hj_lt
    · have hprod : 0 < ∏ r ∈ Finset.range (m + 1), (2 * (a + 1 : ℤ) - (2 * (p r : ℤ) + 1)) := by
        refine Finset.prod_pos fun r hr ↦ ?_
        exact (odd_linear_sign).2 (ha1 r (Finset.mem_range.mp hr))
      simpa using hprod
    · have hjm : j ≤ m := Nat.lt_succ_iff.mp hj_lt
      have ih' := ih j hjm ha1 (fun r hr1 hr2 ↦ ha2 r hr1 (Nat.lt_succ_of_lt hr2))
      have hm_neg : 2 * (a + 1 : ℤ) - (2 * (p m : ℤ) + 1) < 0 :=
        (odd_linear_sign).1 (ha2 m hjm (Nat.lt_succ_self m))
      have hexp : m + 1 - j = (m - j) + 1 := by omega
      rw [hexp, pow_succ, Finset.prod_range_succ]
      have hmul :
          ((-1 : ℤ) ^ (m - j) * (-1)) *
            ((∏ r ∈ Finset.range m, (2 * (a + 1 : ℤ) - (2 * (p r : ℤ) + 1))) *
              (2 * (a + 1 : ℤ) - (2 * (p m : ℤ) + 1))) =
          ((-1 : ℤ) ^ (m - j) *
            ∏ r ∈ Finset.range m, (2 * (a + 1 : ℤ) - (2 * (p r : ℤ) + 1))) *
            -(2 * (a + 1 : ℤ) - (2 * (p m : ℤ) + 1)) := by
        ring
      rw [hmul]
      exact mul_pos ih' (neg_pos.mpr hm_neg)

private lemma mono_step_le {p : ℕ → ℕ} {M : ℕ} (hmono : ∀ r ≤ M, p r ≤ p (r + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M + 1) : p a ≤ p b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : a + d ≤ M + 1 := by omega
    have h2 : a + d ≤ M := by omega
    exact (ih (by omega) h1).trans (hmono (a + d) h2)

private lemma neg_one_pow_eq_one_or_neg_one (k : ℕ) :
    (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    rcases ih with hk | hk <;> [right; left] <;> simp [pow_succ, hk]

private lemma eq_zero_of_sum_mul_pow_eq_zero_of_signed_blocks :
    ∀ (m n : ℕ) (u : Fin n → ℤ) (p : ℕ → ℕ) (s : ℕ → ℤ),
      (∀ k ≤ m, ∑ i : Fin n, u i * ((i.val + 1 : ℤ) ^ k) = 0) →
      p 0 = 0 →
      p (m + 1) = n →
      (∀ r ≤ m, p r ≤ p (r + 1)) →
      (∀ r ≤ m, s r = 1 ∨ s r = -1) →
      (∀ r ≤ m, ∀ i : Fin n, p r ≤ i.val → i.val < p (r + 1) → 0 ≤ s r * u i) →
      ∀ i : Fin n, u i = 0 := by
  intro m
  induction m with
  | zero =>
    intro n u p s hmom hp0 hp1 _ hs hblock i
    have h0 := hmom 0 le_rfl
    simp only [pow_zero, mul_one] at h0
    have hnonneg : ∀ j : Fin n, 0 ≤ s 0 * u j := by
      intro j
      exact hblock 0 le_rfl j (by rw [hp0]; exact Nat.zero_le _) (hp1 ▸ j.isLt)
    have hsum_zero : (∑ j : Fin n, s 0 * u j) = 0 := by
      rw [← Finset.mul_sum, h0, mul_zero]
    have hsi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnonneg j) |>.mp
      hsum_zero i (Finset.mem_univ i)
    rcases hs 0 le_rfl with hs1 | hs1 <;> rw [hs1] at hsi <;> omega
  | succ m ih =>
    intro n u p s hmom hp0 hpm hmono hs hblock i
    by_cases hadj : ∃ r ≤ m, s r = s (r + 1)
    · obtain ⟨r₀, hr₀, hsr₀⟩ := hadj
      let p' : ℕ → ℕ := fun k ↦ if k ≤ r₀ then p k else p (k + 1)
      let s' : ℕ → ℤ := fun k ↦ if k < r₀ then s k else s (k + 1)
      refine ih n u p' s' (fun k hk ↦ hmom k (Nat.le_succ_of_le hk)) ?_ ?_ ?_ ?_ ?_ i
      · simp [p', hp0]
      · have hnot : ¬ (m + 1 ≤ r₀) := by omega
        simp [p', hnot, hpm]
      · intro r hr
        by_cases h1 : r < r₀
        · have h2 : r ≤ r₀ := h1.le
          have h3 : r + 1 ≤ r₀ := h1
          simp [p', h2, h3, hmono r (Nat.le_succ_of_le hr)]
        · by_cases h2 : r = r₀
          · subst h2
            have h3 : ¬ (r + 1 ≤ r) := by omega
            simp only [p', le_refl, ↓reduceIte, h3]
            exact (hmono r (Nat.le_succ_of_le hr)).trans (hmono (r + 1) (Nat.succ_le_succ hr))
          · have h3 : ¬ (r ≤ r₀) := by omega
            have h4 : ¬ (r + 1 ≤ r₀) := by omega
            simp [p', h3, h4, hmono (r + 1) (Nat.succ_le_succ hr)]
      · intro r hr
        by_cases h1 : r < r₀
        · simp [s', h1, hs r (Nat.le_succ_of_le hr)]
        · simp [s', h1, hs (r + 1) (Nat.succ_le_succ hr)]
      · intro r hr j hj1 hj2
        by_cases h1 : r < r₀
        · have h2 : r ≤ r₀ := h1.le
          have h3 : r + 1 ≤ r₀ := h1
          simp only [p', s', h1, ↓reduceIte, h2, h3] at hj1 hj2 ⊢
          exact hblock r (Nat.le_succ_of_le hr) j hj1 hj2
        · by_cases h2 : r = r₀
          · subst h2
            have h3 : ¬ (r + 1 ≤ r) := by omega
            simp only [p', s', lt_irrefl, ↓reduceIte, le_refl, h3] at hj1 hj2 ⊢
            rcases lt_or_ge j.val (p (r + 1)) with hjmid | hjmid
            · rw [← hsr₀]
              exact hblock r (Nat.le_succ_of_le hr) j hj1 hjmid
            · exact hblock (r + 1) (Nat.succ_le_succ hr) j hjmid hj2
          · have h3 : ¬ (r ≤ r₀) := by omega
            have h4 : ¬ (r + 1 ≤ r₀) := by omega
            simp only [p', s', h1, ↓reduceIte, h3, h4] at hj1 hj2 ⊢
            exact hblock (r + 1) (Nat.succ_le_succ hr) j hj1 hj2
    · push Not at hadj
      have halt : ∀ r ≤ m + 1, s r = (-1 : ℤ) ^ r * s 0 := by
        intro r hr
        induction r with
        | zero => simp
        | succ r ihr =>
          have ih_prev := ihr (Nat.le_of_succ_le hr)
          have hne := hadj r (Nat.lt_succ_iff.mp hr)
          rcases hs r (Nat.le_of_succ_le hr) with hr1 | hr1 <;>
            rcases hs (r + 1) hr with hr2 | hr2 <;>
            simp [hr1, hr2, pow_succ] at ih_prev hne ⊢ <;> omega
      let P : Polynomial ℤ :=
        ∏ r ∈ Finset.range (m + 1),
          (Polynomial.C 2 * Polynomial.X - Polynomial.C (2 * (p (r + 1) : ℤ) + 1))
      have hdeg : P.natDegree ≤ m + 1 := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        calc ∑ r ∈ Finset.range (m + 1),
            (Polynomial.C 2 * Polynomial.X - Polynomial.C (2 * (p (r + 1) : ℤ) + 1)).natDegree
          _ ≤ ∑ _ ∈ Finset.range (m + 1), 1 := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              rw [Polynomial.natDegree_sub_C]
              exact (Polynomial.natDegree_C_mul_le 2 Polynomial.X).trans (by simp)
          _ = m + 1 := by simp
      have hPeval : ∀ a : ℕ, P.eval (a + 1 : ℤ) =
          ∏ r ∈ Finset.range (m + 1), (2 * (a + 1 : ℤ) - (2 * (p (r + 1) : ℤ) + 1)) := by
        intro a
        rw [Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_C]
      have hsumP := sum_mul_poly_eval_eq_zero hmom P hdeg
      have hnonneg :
          ∀ j : Fin n, 0 ≤ s 0 * (-1 : ℤ) ^ (m + 1) * (u j * P.eval (j.val + 1 : ℤ)) := by
        intro j
        have hex_block : ∃ r ≤ m + 1, p r ≤ j.val ∧ j.val < p (r + 1) := by
          by_contra hno
          push Not at hno
          have hle_all : ∀ r ≤ m + 2, p r ≤ j.val := by
            intro r hr
            induction r with
            | zero =>
              rw [hp0]
              exact Nat.zero_le _
            | succ r ihr =>
              exact hno r (Nat.lt_succ_iff.mp hr) (ihr (Nat.le_of_succ_le hr))
          have hn_le := hle_all (m + 2) le_rfl
          rw [hpm] at hn_le
          exact absurd j.isLt (not_lt_of_ge hn_le)
        obtain ⟨r, hr, hj1, hj2⟩ := hex_block
        have hblock_j := hblock r hr j hj1 hj2
        rw [halt r hr] at hblock_j
        have hPpos := prod_odd_linear_sign (fun k ↦ p (k + 1)) r hr j.val
          (fun k hk ↦ (mono_step_le hmono hk (by omega)).trans hj1)
          (fun k hk1 hk2 ↦ hj2.trans_le (mono_step_le hmono (Nat.succ_le_succ hk1) (by omega)))
        rw [← hPeval j.val] at hPpos
        have hpow_id : (-1 : ℤ) ^ (m + 1) = (-1 : ℤ) ^ r * (-1 : ℤ) ^ (m + 1 - r) := by
          rw [← pow_add, Nat.add_sub_cancel' hr]
        have hrewrite :
            s 0 * (-1 : ℤ) ^ (m + 1) * (u j * P.eval (j.val + 1 : ℤ)) =
              ((-1 : ℤ) ^ r * s 0 * u j) *
                ((-1 : ℤ) ^ (m + 1 - r) * P.eval (j.val + 1 : ℤ)) := by
          rw [hpow_id]
          ring
        rw [hrewrite]
        exact mul_nonneg hblock_j hPpos.le
      have hsum_nonneg_zero :
          (∑ j : Fin n, s 0 * (-1 : ℤ) ^ (m + 1) * (u j * P.eval (j.val + 1 : ℤ))) = 0 := by
        rw [← Finset.mul_sum, hsumP, mul_zero]
      have hi_zero := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnonneg j) |>.mp
        hsum_nonneg_zero i (Finset.mem_univ i)
      have hPne : P.eval (i.val + 1 : ℤ) ≠ 0 := by
        rw [hPeval i.val]
        exact prod_odd_linear_ne_zero (fun k ↦ p (k + 1)) i.val
      have hmul_zero : u i * P.eval (i.val + 1 : ℤ) = 0 := by
        rcases hs 0 (Nat.zero_le _) with hs1 | hs1 <;>
          rcases neg_one_pow_eq_one_or_neg_one (m + 1) with hp | hp <;>
          rw [hs1, hp] at hi_zero
        · linear_combination hi_zero
        · linear_combination -hi_zero
        · linear_combination -hi_zero
        · linear_combination hi_zero
      exact (mul_eq_zero.mp hmul_zero).resolve_right hPne

/-- **Sima–Bruck Sign-Block Moment Vanishing Theorem**:
If $u \colon \mathrm{Fin}\,n \to \mathbb{Z}$ satisfies $\sum_{i=0}^{n-1} u_i (i + 1)^k = 0$ for
all $0 \le k \le m$ and admits cutpoints $0 = p_0 \le p_1 \le \cdots \le p_{m+1} = n$ on each of
whose blocks $u$ has constant sign, then $u_i = 0$ for all $i$. -/
theorem eq_zero_of_sum_mul_pow_eq_zero_of_signBlocks {n m : ℕ} {u : Fin n → ℤ}
    (hmom : ∀ k ≤ m, ∑ i : Fin n, u i * ((i.val + 1 : ℤ) ^ k) = 0)
    (p : ℕ → ℕ) (hp0 : p 0 = 0) (hpm : p (m + 1) = n) (hmono : ∀ r ≤ m, p r ≤ p (r + 1))
    (hsign : ∀ r ≤ m,
      (∀ i : Fin n, p r ≤ i.val → i.val < p (r + 1) → 0 ≤ u i) ∨
      (∀ i : Fin n, p r ≤ i.val → i.val < p (r + 1) → u i ≤ 0)) :
    ∀ i : Fin n, u i = 0 := by
  classical
  let s : ℕ → ℤ := fun r ↦
    if ∀ i : Fin n, p r ≤ i.val → i.val < p (r + 1) → 0 ≤ u i then 1 else -1
  have hs : ∀ r ≤ m, s r = 1 ∨ s r = -1 := by
    intro r _
    dsimp only [s]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hblock : ∀ r ≤ m, ∀ i : Fin n, p r ≤ i.val → i.val < p (r + 1) → 0 ≤ s r * u i := by
    intro r hr i hi1 hi2
    dsimp only [s]
    split_ifs with h
    · rw [one_mul]
      exact h i hi1 hi2
    · have hneg := (hsign r hr).resolve_left h i hi1 hi2
      omega
  exact eq_zero_of_sum_mul_pow_eq_zero_of_signed_blocks m n u p s hmom hp0 hpm hmono hs hblock

/-- Two-block specialization ($m = 1$) of Sima–Bruck moment vanishing for binary words: if
$f_1(x) = f_1(x')$ and $f_2(x) = f_2(x')$, and $u_i(x, x')$ has constant sign on $\{i < p_1\}$ and
on $\{p_1 \le i\}$, then $x = x'$. -/
theorem eq_of_vtSyndrome_eq_of_two_signBlocks {n : ℕ} {x x' : Fin n → ZMod 2}
    (hf1 : vtSyndrome 1 x = vtSyndrome 1 x')
    (hf2 : vtSyndrome 2 x = vtSyndrome 2 x')
    (p₁ : ℕ) (hp₁ : p₁ ≤ n)
    (hb1 : (∀ i : Fin n, i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
      (∀ i : Fin n, i.val < p₁ → tailWeightDiff x x' i ≤ 0))
    (hb2 : (∀ i : Fin n, p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
      (∀ i : Fin n, p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0)) :
    x = x' := by
  let p : ℕ → ℕ := fun r ↦ if r = 0 then 0 else if r = 1 then p₁ else n
  have hmom : ∀ k ≤ 1, ∑ i : Fin n, tailWeightDiff x x' i * ((i.val + 1 : ℤ) ^ k) = 0 := by
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · have h := vtSyndrome_sub_vtSyndrome_eq 1 x x'
      simp only [Nat.sub_self] at h
      omega
    · have h := vtSyndrome_sub_vtSyndrome_eq 2 x x'
      simp only [Nat.reduceSub] at h
      omega
  have hu := eq_zero_of_sum_mul_pow_eq_zero_of_signBlocks hmom p rfl rfl
    (fun r hr ↦ by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl <;> simp [p, hp₁])
    (fun r hr ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
      · simpa [p] using hb1
      · simpa [p] using hb2)
  exact eq_of_tailWeightDiff_eq_zero hu

/-! ### Concrete witnesses and hypothesis sharpness -/

/-- Positive single-deletion witness in $\mathrm{VT}_4(0)$: `![0, 1, 1, 0]` and `![1, 0, 0, 1]`
are distinct codewords in `vtCode 4 0` with no common single-deletion word. -/
theorem vtCode_four_zero_single_deletion_witness :
    let x : Fin 4 → ZMod 2 := ![0, 1, 1, 0]
    let x' : Fin 4 → ZMod 2 := ![1, 0, 0, 1]
    x ∈ vtCode 4 0 ∧ x' ∈ vtCode 4 0 ∧ x ≠ x' ∧
      ∀ d₁ d₂ : Fin 4, deleteAt x d₁ ≠ deleteAt x' d₂ := by
  intro x x'
  have hx : x ∈ vtCode 4 0 := by
    rw [mem_vtCode_iff, vtSyndrome_one_eq, Fin.sum_univ_four]
    decide
  have hx' : x' ∈ vtCode 4 0 := by
    rw [mem_vtCode_iff, vtSyndrome_one_eq, Fin.sum_univ_four]
    decide
  have hne : x ≠ x' := by
    intro h
    have h0 : x 0 = x' 0 := congrFun h 0
    revert h0
    decide
  exact ⟨hx, hx', hne, fun d₁ d₂ hdel ↦ hne (vtCode_single_deletion_unique hx hx' hdel)⟩

/-- Sharpness of the number of matching syndromes ($m + 1 = 2$ for $m = 1$ sign change):
`![1, 0, 0, 1]` and `![0, 1, 1, 0]` share $f_1 = 5$ and have $m = 1$ sign change in
`tailWeightDiff`, yet $f_2(x) \neq f_2(x')$ and $x \neq x'$. -/
theorem signBlocks_m_one_sharpness_witness :
    let x : Fin 4 → ZMod 2 := ![1, 0, 0, 1]
    let x' : Fin 4 → ZMod 2 := ![0, 1, 1, 0]
    vtSyndrome 1 x = vtSyndrome 1 x' ∧
      (∀ i : Fin 4, i.val < 2 → tailWeightDiff x x' i ≤ 0) ∧
      (∀ i : Fin 4, 2 ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∧
      vtSyndrome 2 x ≠ vtSyndrome 2 x' ∧ x ≠ x' := by
  intro x x'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [vtSyndrome_one_eq, vtSyndrome_one_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    decide
  · intro i hi
    fin_cases i <;>
      first | exact absurd hi (by decide) | (rw [tailWeightDiff_def, Fin.sum_univ_four]; decide)
  · intro i hi
    fin_cases i <;>
      first | exact absurd hi (by decide) | (rw [tailWeightDiff_def, Fin.sum_univ_four]; decide)
  · rw [vtSyndrome_def, vtSyndrome_def, Fin.sum_univ_four, Fin.sum_univ_four]
    decide
  · intro h
    have h0 : x 0 = x' 0 := congrFun h 0
    revert h0
    decide

/-- Sharpness of starting the first block at $p_0 = 0$ rather than $p_0 = 1$:
`![1, 1, 0, 0, 0, 1]` and `![0, 0, 0, 1, 1, 0]` match both $f_1 = 9$ and $f_2 = 25$ and have
constant sign on $\{1, 2, 3\}$ ($\le 0$) and on $\{4, 5\}$ ($\ge 0$), yet fail at index $0$
($u_0 = 1 \neq 0$) and are distinct. -/
theorem signBlocks_p0_zero_sharpness_witness :
    let x : Fin 6 → ZMod 2 := ![1, 1, 0, 0, 0, 1]
    let x' : Fin 6 → ZMod 2 := ![0, 0, 0, 1, 1, 0]
    vtSyndrome 1 x = vtSyndrome 1 x' ∧
      vtSyndrome 2 x = vtSyndrome 2 x' ∧
      (∀ i : Fin 6, 1 ≤ i.val → i.val < 4 → tailWeightDiff x x' i ≤ 0) ∧
      (∀ i : Fin 6, 4 ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∧
      tailWeightDiff x x' 0 = 1 ∧ x ≠ x' := by
  intro x x'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vtSyndrome_one_eq, vtSyndrome_one_eq, Fin.sum_univ_six, Fin.sum_univ_six]
    decide
  · rw [vtSyndrome_def, vtSyndrome_def, Fin.sum_univ_six, Fin.sum_univ_six]
    decide
  · intro i hi1 hi2
    fin_cases i <;>
      first
      | exact absurd hi1 (by decide)
      | exact absurd hi2 (by decide)
      | (rw [tailWeightDiff_def, Fin.sum_univ_six]; decide)
  · intro i hi
    fin_cases i <;>
      first | exact absurd hi (by decide) | (rw [tailWeightDiff_def, Fin.sum_univ_six]; decide)
  · rw [tailWeightDiff_def, Fin.sum_univ_six]
    decide
  · intro h
    have h0 : x 0 = x' 0 := congrFun h 0
    revert h0
    decide

end SimaBruck

end TauCeti
