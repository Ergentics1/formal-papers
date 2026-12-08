/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Binary and Real Matrix Pivoting and Camion's Lemma

This module develops the matrix-theoretic core for Gerards's short proof of Tutte's excluded-minor
characterization of regular (totally unimodular) matroids:

- **Signings and pivoting**: `Matrix.IsSignMatrix`, `Matrix.IsSigning`, `Matrix.IsRegularBinary`,
  binary pivoting (`Matrix.binPivot`), real integer pivoting (`Matrix.realPivot`), Schur-complement
  determinant formulas, total-unimodularity preservation under `realPivot`, and regularity
  preservation under `binPivot`.
- **Camion's minimal non-TU lemma**: every minimal non-totally-unimodular `{0, ±1}` square matrix
  (`Matrix.IsMinimalNonTU`) has determinant `±2`, every `(k - 1) × (k - 1)` minor equal to `±1`,
  and even row and column supports (`Matrix.IsMinimalNonTU.abs_det_eq_two_and_minors`,
  `Matrix.IsMinimalNonTU.row_sum_zmod_two`, `Matrix.IsMinimalNonTU.col_sum_zmod_two`).
-/

@[expose] public section

open Set Function Matrix

namespace Matrix

/-! ### 1. Sign Matrices, Signings, and Binary/Real Pivoting -/

section SignAndPivot

variable {m n : Type*}

/-- A matrix over `ℤ` is a *sign matrix* if every entry lies in `{0, 1, -1}` (i.e. `SignType`). -/
def IsSignMatrix (B : Matrix m n ℤ) : Prop :=
  ∀ i j, B i j ∈ Set.range (SignType.cast : SignType → ℤ)

/-- `B : Matrix m n ℤ` is a *signing* of a binary matrix `A : Matrix m n (ZMod 2)` if `B` is a
sign matrix whose entries reduce modulo `2` to `A`. -/
def IsSigning (B : Matrix m n ℤ) (A : Matrix m n (ZMod 2)) : Prop :=
  B.IsSignMatrix ∧ ∀ i j, (B i j : ZMod 2) = A i j

/-- A binary matrix `A : Matrix m n (ZMod 2)` is *regular* (TU-signable) if it admits a totally
unimodular signing over `ℤ`. -/
def IsRegularBinary (A : Matrix m n (ZMod 2)) : Prop :=
  ∃ B : Matrix m n ℤ, B.IsTotallyUnimodular ∧ B.IsSigning A

@[simp] lemma isSignMatrix_zero : (0 : Matrix m n ℤ).IsSignMatrix :=
  fun _ _ ↦ ⟨0, rfl⟩

@[simp] lemma isSigning_zero : (0 : Matrix m n ℤ).IsSigning 0 :=
  ⟨isSignMatrix_zero, fun _ _ ↦ rfl⟩

lemma isSignMatrix_iff {B : Matrix m n ℤ} :
    B.IsSignMatrix ↔ ∀ i j, B i j = 0 ∨ B i j = 1 ∨ B i j = -1 := by
  refine forall₂_congr fun i j ↦ ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases s <;> simp [← hs]
  · rcases h with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩

lemma IsTotallyUnimodular.isSignMatrix {B : Matrix m n ℤ} (hB : B.IsTotallyUnimodular) :
    B.IsSignMatrix := fun i j ↦ hB.apply i j

lemma IsSignMatrix.eq_zero_or_sq_eq_one {B : Matrix m n ℤ} (hB : B.IsSignMatrix) (i : m) (j : n) :
    B i j = 0 ∨ B i j * B i j = 1 := by
  rcases isSignMatrix_iff.mp hB i j with h | h | h <;> simp [h]

lemma IsSignMatrix.sq_eq_one_of_ne_zero {B : Matrix m n ℤ} (hB : B.IsSignMatrix)
    {i : m} {j : n} (hne : B i j ≠ 0) : B i j * B i j = 1 :=
  (hB.eq_zero_or_sq_eq_one i j).resolve_left hne

lemma IsSigning.ne_zero_iff {B : Matrix m n ℤ} {A : Matrix m n (ZMod 2)}
    (h : B.IsSigning A) (i : m) (j : n) : B i j ≠ 0 ↔ A i j = 1 := by
  rw [← h.2 i j]
  rcases isSignMatrix_iff.mp h.1 i j with hv | hv | hv <;> simp [hv]

lemma IsSigning.eq_zero_iff {B : Matrix m n ℤ} {A : Matrix m n (ZMod 2)}
    (h : B.IsSigning A) (i : m) (j : n) : B i j = 0 ↔ A i j = 0 := by
  rw [← h.2 i j]
  rcases isSignMatrix_iff.mp h.1 i j with hv | hv | hv <;> simp [hv]

lemma IsSigning.submatrix {m' n' : Type*} {B : Matrix m n ℤ} {A : Matrix m n (ZMod 2)}
    (h : B.IsSigning A) (f : m' → m) (g : n' → n) :
    (B.submatrix f g).IsSigning (A.submatrix f g) :=
  ⟨fun i j ↦ h.1 (f i) (g j), fun i j ↦ h.2 (f i) (g j)⟩

lemma IsSigning.transpose {B : Matrix m n ℤ} {A : Matrix m n (ZMod 2)}
    (h : B.IsSigning A) : Bᵀ.IsSigning Aᵀ :=
  ⟨fun i j ↦ h.1 j i, fun i j ↦ h.2 j i⟩

lemma IsRegularBinary.submatrix {m' n' : Type*} {A : Matrix m n (ZMod 2)}
    (h : A.IsRegularBinary) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).IsRegularBinary :=
  let ⟨B, hTU, hS⟩ := h; ⟨B.submatrix f g, hTU.submatrix f g, hS.submatrix f g⟩

lemma IsRegularBinary.transpose {A : Matrix m n (ZMod 2)} (h : A.IsRegularBinary) :
    Aᵀ.IsRegularBinary :=
  let ⟨B, hTU, hS⟩ := h; ⟨Bᵀ, hTU.transpose, hS.transpose⟩

lemma isRegularBinary_transpose_iff {A : Matrix m n (ZMod 2)} :
    Aᵀ.IsRegularBinary ↔ A.IsRegularBinary :=
  ⟨fun h ↦ by simpa using h.transpose, IsRegularBinary.transpose⟩

lemma IsSigning.mul_row_sign {B : Matrix m n ℤ} {A : Matrix m n (ZMod 2)}
    (h : B.IsSigning A) (s : m → SignType) (hs : ∀ i, s i ≠ 0) :
    (of fun i j ↦ (s i : ℤ) * B i j).IsSigning A := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h.1 i j
    refine ⟨s i * t, ?_⟩
    simp [← ht]
  · simp only [of_apply, Int.cast_mul, h.2 i j]
    have hsi : ((s i : ℤ) : ZMod 2) = 1 := by
      cases h' : s i with
      | zero => exact (hs i h').elim
      | pos => simp
      | neg => simp
    rw [hsi, one_mul]

lemma IsSigning.mul_col_sign {B : Matrix m n ℤ} {A : Matrix m n (ZMod 2)}
    (h : B.IsSigning A) (s : n → SignType) (hs : ∀ j, s j ≠ 0) :
    (of fun i j ↦ B i j * (s j : ℤ)).IsSigning A := by
  have htr : (of fun i j ↦ B i j * (s j : ℤ)) = (of fun j i ↦ (s j : ℤ) * Bᵀ j i)ᵀ := by
    ext i j; simp [mul_comm]
  rw [htr]
  exact (h.transpose.mul_row_sign s hs).transpose

/-- Binary pivot of `A : Matrix m n (ZMod 2)` on entry `(p, q)` (intended when `A p q = 1`). -/
def binPivot [DecidableEq m] [DecidableEq n] (A : Matrix m n (ZMod 2)) (p : m) (q : n) :
    Matrix m n (ZMod 2) :=
  of fun i j ↦ if i = p ∨ j = q then A i j else A i j + A i q * A p j

/-- Real integer pivot of `B : Matrix m n ℤ` on entry `(p, q)` (intended when `B p q = ±1`). -/
def realPivot [DecidableEq m] [DecidableEq n] (B : Matrix m n ℤ) (p : m) (q : n) :
    Matrix m n ℤ :=
  of fun i j ↦
    if i = p then
      if j = q then B p q else B p q * B p j
    else if j = q then
      -(B p q * B i q)
    else
      B i j - B p q * B i q * B p j

lemma binPivot_apply_self [DecidableEq m] [DecidableEq n] (A : Matrix m n (ZMod 2)) (p : m)
    (q : n) : A.binPivot p q p q = A p q := by simp [binPivot]

lemma binPivot_apply_row [DecidableEq m] [DecidableEq n] (A : Matrix m n (ZMod 2)) (p : m) (q : n)
    (j : n) : A.binPivot p q p j = A p j := by simp [binPivot]

lemma binPivot_apply_col [DecidableEq m] [DecidableEq n] (A : Matrix m n (ZMod 2)) (p : m) (q : n)
    (i : m) : A.binPivot p q i q = A i q := by simp [binPivot]

lemma binPivot_apply_ne [DecidableEq m] [DecidableEq n] (A : Matrix m n (ZMod 2)) {p i : m}
    {q j : n} (hi : i ≠ p) (hj : j ≠ q) :
    A.binPivot p q i j = A i j + A i q * A p j := by simp [binPivot, hi, hj]

lemma binPivot_involutive [DecidableEq m] [DecidableEq n] (A : Matrix m n (ZMod 2)) (p : m)
    (q : n) : (A.binPivot p q).binPivot p q = A := by
  ext i j
  by_cases hi : i = p <;> by_cases hj : j = q
  · subst hi hj; simp [binPivot]
  · subst hi; simp [binPivot]
  · subst hj; simp [binPivot]
  · simp only [binPivot_apply_ne _ hi hj, binPivot_apply_col, binPivot_apply_row]
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [add_assoc, h2, add_zero]

lemma realPivot_apply_self [DecidableEq m] [DecidableEq n] (B : Matrix m n ℤ) (p : m) (q : n) :
    B.realPivot p q p q = B p q := by simp [realPivot]

lemma realPivot_apply_row [DecidableEq m] [DecidableEq n] (B : Matrix m n ℤ) (p : m) {q j : n}
    (hj : j ≠ q) : B.realPivot p q p j = B p q * B p j := by simp [realPivot, hj]

lemma realPivot_apply_col [DecidableEq m] [DecidableEq n] (B : Matrix m n ℤ) {p i : m} (q : n)
    (hi : i ≠ p) : B.realPivot p q i q = -(B p q * B i q) := by simp [realPivot, hi]

lemma realPivot_apply_ne [DecidableEq m] [DecidableEq n] (B : Matrix m n ℤ) {p i : m} {q j : n}
    (hi : i ≠ p) (hj : j ≠ q) :
    B.realPivot p q i j = B i j - B p q * B i q * B p j := by simp [realPivot, hi, hj]

lemma realPivot_mod_two [DecidableEq m] [DecidableEq n] {B : Matrix m n ℤ} {A : Matrix m n (ZMod 2)}
    (hS : B.IsSigning A) {p : m} {q : n} (hpq : B p q ≠ 0) (i : m) (j : n) :
    (B.realPivot p q i j : ZMod 2) = A.binPivot p q i j := by
  have hε : (B p q : ZMod 2) = 1 := (hS.2 p q).trans ((hS.ne_zero_iff p q).mp hpq)
  by_cases hi : i = p
  · subst hi
    by_cases hj : j = q
    · subst hj; simp [realPivot, binPivot, hS.2]
    · simp [realPivot, binPivot, hj, hε, hS.2]
  · by_cases hj : j = q
    · subst hj
      have hneg : ∀ x : ZMod 2, -x = x := by decide
      simp [realPivot, binPivot, hi, hε, hS.2, hneg]
    · have hsub : ∀ x y : ZMod 2, x - y = x + y := by decide
      simp [realPivot, binPivot, hi, hj, hε, hS.2, hsub]

lemma realPivot_submatrix [DecidableEq m] [DecidableEq n] {m' n' : Type*}
    [DecidableEq m'] [DecidableEq n'] (B : Matrix m n ℤ) (f : m' → m) (g : n' → n)
    (hf : Injective f) (hg : Injective g) (p' : m') (q' : n') :
    (B.realPivot (f p') (g q')).submatrix f g = (B.submatrix f g).realPivot p' q' := by
  ext i j
  simp only [submatrix_apply, realPivot, of_apply, hf.eq_iff, hg.eq_iff]

lemma binPivot_submatrix [DecidableEq m] [DecidableEq n] {m' n' : Type*}
    [DecidableEq m'] [DecidableEq n'] (A : Matrix m n (ZMod 2)) (f : m' → m) (g : n' → n)
    (hf : Injective f) (hg : Injective g) (p' : m') (q' : n') :
    (A.binPivot (f p') (g q')).submatrix f g = (A.submatrix f g).binPivot p' q' := by
  ext i j
  simp only [submatrix_apply, binPivot, of_apply, hf.eq_iff, hg.eq_iff]

lemma binPivot_transpose [DecidableEq m] [DecidableEq n] (A : Matrix m n (ZMod 2)) (p : m)
    (q : n) : (A.binPivot p q)ᵀ = Aᵀ.binPivot q p := by
  ext j i
  by_cases hi : i = p <;> by_cases hj : j = q <;> simp [binPivot, hi, hj, mul_comm]

/-! ### 2. Determinant Identities for Real Pivoting and TU Preservation -/

/-- Row-elimination lemma: adding `c i` times row `0` to each row `i ≠ 0` preserves determinant. -/
private lemma det_add_row_zero {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (c : Fin (k + 1) → ℤ) (hc0 : c 0 = 0) :
    (of fun i j ↦ M i j + c i * M 0 j).det = M.det := by
  let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
    of fun i j ↦ (if i = j then 1 else 0) + if j = 0 then c i else 0
  have hLM : L * M = of fun i j ↦ M i j + c i * M 0 j := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [of_apply, L]
    rw [Finset.sum_congr rfl fun r _ ↦ add_mul _ _ _, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  have hLtri : L.IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hj0 : j ≠ 0 := by intro h; subst h; exact (Fin.not_lt_zero i) hlt
    simp [L, hne, hj0]
  have hLdet : L.det = 1 := by
    rw [det_of_isLowerTriangular L hLtri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi; simp [L, hc0]
    · simp [L, hi]
  rw [← hLM, det_mul, hLdet, one_mul]

/-- Schur complement determinant identity: for `ε = B p q` with `ε * ε = 1`, the determinant of any
`k × k` submatrix of `B.realPivot p q` avoiding row `p` and column `q` equals `ε` times the
`(k + 1) × (k + 1)` determinant of `B` bordered by `(p, q)`. -/
theorem det_submatrix_realPivot_avoid [DecidableEq m] [DecidableEq n] (B : Matrix m n ℤ)
    {p : m} {q : n} (hε : B p q * B p q = 1) {k : ℕ} (f : Fin k → m) (g : Fin k → n)
    (hf : ∀ t, f t ≠ p) (hg : ∀ t, g t ≠ q) :
    ((B.realPivot p q).submatrix f g).det =
      B p q * (B.submatrix (Fin.cons p f) (Fin.cons q g)).det := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := B.submatrix (Fin.cons p f) (Fin.cons q g)
  let c : Fin (k + 1) → ℤ := Fin.cons 0 fun t ↦ -(B p q * B (f t) q)
  have hdet := det_add_row_zero M c rfl
  let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := of fun i j ↦ M i j + c i * M 0 j
  have hcol0 : ∀ i : Fin (k + 1), M' i 0 = if i = 0 then B p q else 0 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [M', M, c]
    · intro t
      simp only [M', M, c, of_apply, submatrix_apply, Fin.cons_succ, Fin.cons_zero,
        Fin.succ_ne_zero, ↓reduceIte]
      have : -(B p q * B (f t) q) * B p q = -(B (f t) q * (B p q * B p q)) := by ring
      rw [this, hε, mul_one, add_neg_cancel]
  have hsub : M'.submatrix Fin.succ Fin.succ = (B.realPivot p q).submatrix f g := by
    ext t s
    simp only [M', M, c, submatrix_apply, of_apply, Fin.cons_succ, Fin.cons_zero,
      realPivot_apply_ne B (hf t) (hg s)]
    ring
  have hexp : M'.det = B p q * ((B.realPivot p q).submatrix f g).det := by
    rw [det_succ_column_zero M', Finset.sum_eq_single 0]
    · simp [hcol0, hsub]
    · intro i _ hi; simp [hcol0, hi]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  have hM : M.det = B p q * ((B.realPivot p q).submatrix f g).det := hdet.symm.trans hexp
  calc
    ((B.realPivot p q).submatrix f g).det =
        (B p q * B p q) * ((B.realPivot p q).submatrix f g).det := by rw [hε, one_mul]
    _ = B p q * M.det := by rw [hM]; ring

/-- Determinant of a submatrix of `B.realPivot p q` containing row `p` (at index `0`) and avoiding
column `q`: it equals `B p q` times the corresponding determinant of `B`. -/
private lemma det_submatrix_realPivot_row_only [DecidableEq m] [DecidableEq n] (B : Matrix m n ℤ)
    {p : m} {q : n} {k : ℕ} (f : Fin k → m) (g : Fin (k + 1) → n)
    (hf : ∀ t, f t ≠ p) (hg : ∀ s, g s ≠ q) :
    ((B.realPivot p q).submatrix (Fin.cons p f) g).det =
      B p q * (B.submatrix (Fin.cons p f) g).det := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := (B.realPivot p q).submatrix (Fin.cons p f) g
  let c : Fin (k + 1) → ℤ := Fin.cons 0 fun t ↦ B (f t) q
  have hdet := det_add_row_zero M c rfl
  let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := of fun i j ↦ M i j + c i * M 0 j
  have hM' : M' =
      of fun i j ↦ (if i = 0 then B p q else 1) * (B.submatrix (Fin.cons p f) g) i j := by
    ext i j
    refine Fin.cases ?_ ?_ i
    · simp [M', M, c, realPivot_apply_row B p (hg j)]
    · intro t
      simp only [M', M, c, of_apply, submatrix_apply, Fin.cons_succ, Fin.cons_zero,
        realPivot_apply_ne B (hf t) (hg j), realPivot_apply_row B p (hg j), Fin.succ_ne_zero,
        ↓reduceIte, one_mul]
      ring
  rw [← hdet]
  change M'.det = _
  rw [hM', det_mul_column, Finset.prod_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact (h (Finset.mem_univ 0)).elim

/-- Determinant of a submatrix of `B.realPivot p q` containing both row `p` (at `0`) and column
`q` (at `0`): it equals `B p q` times the `(k × k)` minor of `B` omitting `p` and `q`. -/
private lemma det_submatrix_realPivot_both [DecidableEq m] [DecidableEq n] (B : Matrix m n ℤ)
    {p : m} {q : n} {k : ℕ} (f : Fin k → m) (g : Fin k → n)
    (hf : ∀ t, f t ≠ p) (hg : ∀ s, g s ≠ q) :
    ((B.realPivot p q).submatrix (Fin.cons p f) (Fin.cons q g)).det =
      B p q * (B.submatrix f g).det := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
    (B.realPivot p q).submatrix (Fin.cons p f) (Fin.cons q g)
  let c : Fin (k + 1) → ℤ := Fin.cons 0 fun t ↦ B (f t) q
  have hdet := det_add_row_zero M c rfl
  let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := of fun i j ↦ M i j + c i * M 0 j
  have hcol0 : ∀ i : Fin (k + 1), M' i 0 = if i = 0 then B p q else 0 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [M', M, c, realPivot_apply_self]
    · intro t
      simp only [M', M, c, of_apply, submatrix_apply, Fin.cons_succ, Fin.cons_zero,
        realPivot_apply_col B q (hf t), realPivot_apply_self, Fin.succ_ne_zero, ↓reduceIte]
      ring
  have hsub : M'.submatrix Fin.succ Fin.succ = B.submatrix f g := by
    ext t s
    simp only [M', M, c, submatrix_apply, of_apply, Fin.cons_succ, Fin.cons_zero,
      realPivot_apply_ne B (hf t) (hg s), realPivot_apply_row B p (hg s)]
    ring
  rw [← hdet]
  change M'.det = _
  rw [det_succ_column_zero M', Finset.sum_eq_single 0]
  · simp [hcol0, hsub]
  · intro i _ hi; simp [hcol0, hi]
  · intro h; exact (h (Finset.mem_univ 0)).elim

/-- Helper: transposing `B.realPivot p q` agrees with `(Bᵀ).realPivot q p` up to negating row `q`
and column `p` (except at `(q, p)`). Specifically, multiplying row `q` by `-1` and col `p` by `-1`
transforms `(B.realPivot p q)ᵀ` into `(Bᵀ).realPivot q p`! -/
private lemma realPivot_transpose_eq [DecidableEq m] [DecidableEq n] (B : Matrix m n ℤ)
    (p : m) (q : n) :
    (B.realPivot p q)ᵀ =
      of fun j i ↦
        ((if j = q then (-1 : SignType) else 1 : SignType) : ℤ) *
          (Bᵀ.realPivot q p j i * ((if i = p then (-1 : SignType) else 1 : SignType) : ℤ)) := by
  ext j i
  by_cases hi : i = p <;> by_cases hj : j = q
  · subst hi hj; simp [realPivot]
  · subst hi; simp [realPivot, hj]
  · subst hj; simp [realPivot, hi]
  · simp [realPivot, hi, hj]; ring

/-- Pivoting a totally unimodular integer matrix on any `±1` entry preserves total unimodularity. -/
theorem IsTotallyUnimodular.realPivot [DecidableEq m] [DecidableEq n] {B : Matrix m n ℤ}
    (hB : B.IsTotallyUnimodular) {p : m} {q : n} (hpq : B p q ≠ 0) :
    (B.realPivot p q).IsTotallyUnimodular := by
  have hε : B p q * B p q = 1 := hB.isSignMatrix.sq_eq_one_of_ne_zero hpq
  have hε_sign : B p q ∈ Set.range (SignType.cast : SignType → ℤ) := hB.apply p q
  intro k f g hf hg
  have hmul_sign : ∀ x : ℤ, x ∈ Set.range (SignType.cast : SignType → ℤ) →
      B p q * x ∈ Set.range (SignType.cast : SignType → ℤ) := fun x hx ↦ by
    obtain ⟨s₁, hs₁⟩ := hε_sign; obtain ⟨s₂, hs₂⟩ := hx
    exact ⟨s₁ * s₂, by simp [hs₁, hs₂]⟩
  have hneg_sign : ∀ x : ℤ, x ∈ Set.range (SignType.cast : SignType → ℤ) →
      -x ∈ Set.range (SignType.cast : SignType → ℤ) := fun x ⟨s, hs⟩ ↦ ⟨-s, by simp [hs]⟩
  cases k with
  | zero => exact ⟨1, by simp⟩
  | succ k =>
    by_cases hp : ∃ i₀ : Fin (k + 1), f i₀ = p
    · obtain ⟨i₀, hi₀⟩ := hp
      let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i₀
      let f' : Fin k → m := fun t ↦ f (σ t.succ)
      have hfσ : f ∘ σ = Fin.cons p f' := by
        ext i; refine Fin.cases ?_ ?_ i
        · simp [σ, hi₀]
        · intro t; rfl
      have hf'_ne : ∀ t, f' t ≠ p := fun t h ↦ by
        have := hf (h.trans hi₀.symm)
        have h0 : σ t.succ = σ 0 := by simpa [σ] using this
        exact Fin.succ_ne_zero t (σ.injective h0)
      have hdet_row : ((B.realPivot p q).submatrix f g).det =
          (Equiv.Perm.sign σ : ℤ) * ((B.realPivot p q).submatrix (Fin.cons p f') g).det := by
        have h1 : (B.realPivot p q).submatrix (Fin.cons p f') g =
            ((B.realPivot p q).submatrix f g).submatrix σ id := by
          rw [← hfσ]; rfl
        rw [h1, det_permute]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hsign_mul : ∀ x : ℤ, x ∈ Set.range (SignType.cast : SignType → ℤ) →
          (Equiv.Perm.sign σ : ℤ) * x ∈ Set.range (SignType.cast : SignType → ℤ) := fun x hx ↦ by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simpa [h] using hx
        · simpa [h] using hneg_sign x hx
      rw [hdet_row]
      refine hsign_mul _ ?_
      by_cases hq : ∃ j₀ : Fin (k + 1), g j₀ = q
      · obtain ⟨j₀, hj₀⟩ := hq
        let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j₀
        let g' : Fin k → n := fun t ↦ g (τ t.succ)
        have hgτ : g ∘ τ = Fin.cons q g' := by
          ext j; refine Fin.cases ?_ ?_ j
          · simp [τ, hj₀]
          · intro t; rfl
        have hg'_ne : ∀ t, g' t ≠ q := fun t h ↦ by
          have := hg (h.trans hj₀.symm)
          have h0 : τ t.succ = τ 0 := by simpa [τ] using this
          exact Fin.succ_ne_zero t (τ.injective h0)
        have hdet_col : ((B.realPivot p q).submatrix (Fin.cons p f') g).det =
            (Equiv.Perm.sign τ : ℤ) *
              ((B.realPivot p q).submatrix (Fin.cons p f') (Fin.cons q g')).det := by
          have h1 : (B.realPivot p q).submatrix (Fin.cons p f') (Fin.cons q g') =
              ((B.realPivot p q).submatrix (Fin.cons p f') g).submatrix id τ := by
            rw [← hgτ]; rfl
          rw [h1, det_permute']
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        rw [hdet_col, det_submatrix_realPivot_both B f' g' hf'_ne hg'_ne]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
        · simpa [h] using hmul_sign _ ((isTotallyUnimodular_iff B).mp hB k f' g')
        · simpa [h] using hneg_sign _ (hmul_sign _ ((isTotallyUnimodular_iff B).mp hB k f' g'))
      · push Not at hq
        rw [det_submatrix_realPivot_row_only B f' g hf'_ne hq]
        exact hmul_sign _ ((isTotallyUnimodular_iff B).mp hB (k + 1) (Fin.cons p f') g)
    · push Not at hp
      by_cases hq : ∃ j₀ : Fin (k + 1), g j₀ = q
      · -- Reduce to the row-only case via transpose!
        obtain ⟨j₀, hj₀⟩ := hq
        let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j₀
        let g' : Fin k → n := fun t ↦ g (τ t.succ)
        have hgτ : g ∘ τ = Fin.cons q g' := by
          ext j; refine Fin.cases ?_ ?_ j
          · simp [τ, hj₀]
          · intro t; rfl
        have hg'_ne : ∀ t, g' t ≠ q := fun t h ↦ by
          have := hg (h.trans hj₀.symm)
          have h0 : τ t.succ = τ 0 := by simpa [τ] using this
          exact Fin.succ_ne_zero t (τ.injective h0)
        rw [← det_transpose, transpose_submatrix, realPivot_transpose_eq B p q]
        let R : Matrix n m ℤ := Bᵀ.realPivot q p
        let A₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
          of fun a b ↦
            (R.submatrix g f) a b * ((if f b = p then (-1 : SignType) else 1 : SignType) : ℤ)
        have hR : (of fun j i ↦
            ((if j = q then (-1 : SignType) else 1 : SignType) : ℤ) *
              (R j i * ((if i = p then (-1 : SignType) else 1 : SignType) : ℤ))).submatrix g f =
            of fun a b ↦
              ((if g a = q then (-1 : SignType) else 1 : SignType) : ℤ) * A₁ a b := by
          ext a b; rfl
        rw [hR, det_mul_column, ← det_transpose]
        have hcol_tr : A₁ᵀ =
            of fun b a ↦ ((if f b = p then (-1 : SignType) else 1 : SignType) : ℤ) *
              (R.submatrix g f)ᵀ b a := by
          ext b a; simp [A₁, mul_comm]
        rw [hcol_tr, det_mul_column, det_transpose]
        have hprod1 : (∏ i : Fin (k + 1),
            ((if g i = q then (-1 : SignType) else 1 : SignType) : ℤ)) ∈
            Set.range (SignType.cast : SignType → ℤ) := by
          change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
          exact prod_mem fun i _ ↦ ⟨if g i = q then -1 else 1, rfl⟩
        have hprod2 : (∏ i : Fin (k + 1),
            ((if f i = p then (-1 : SignType) else 1 : SignType) : ℤ)) ∈
            Set.range (SignType.cast : SignType → ℤ) := by
          change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
          exact prod_mem fun i _ ↦ ⟨if f i = p then -1 else 1, rfl⟩
        have hRdet : (R.submatrix g f).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
          have h1 : R.submatrix (Fin.cons q g') f = (R.submatrix g f).submatrix τ id := by
            rw [← hgτ]; rfl
          have hdet_τ : (R.submatrix g f).det =
              (Equiv.Perm.sign τ : ℤ) * (R.submatrix (Fin.cons q g') f).det := by
            rw [h1, det_permute]
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
          rw [hdet_τ, det_submatrix_realPivot_row_only Bᵀ g' f hg'_ne hp]
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
          · simpa [h] using hmul_sign _ ((isTotallyUnimodular_iff Bᵀ).mp hB.transpose (k + 1)
              (Fin.cons q g') f)
          · simpa [h] using hneg_sign _ (hmul_sign _ ((isTotallyUnimodular_iff Bᵀ).mp hB.transpose
              (k + 1) (Fin.cons q g') f))
        change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
        exact mul_mem hprod1 (mul_mem hprod2 hRdet)
      · push Not at hq
        rw [det_submatrix_realPivot_avoid B hε f g hp hq]
        exact hmul_sign _ ((isTotallyUnimodular_iff B).mp hB (k + 2) (Fin.cons p f) (Fin.cons q g))

/-- Regularity of a binary matrix is preserved by binary pivoting on any `1` entry. -/
theorem IsRegularBinary.binPivot [DecidableEq m] [DecidableEq n] {A : Matrix m n (ZMod 2)}
    (hA : A.IsRegularBinary) {p : m} {q : n} (hpq : A p q = 1) :
    (A.binPivot p q).IsRegularBinary := by
  obtain ⟨B, hTU, hS⟩ := hA
  have hBpq : B p q ≠ 0 := (hS.ne_zero_iff p q).mpr hpq
  refine ⟨B.realPivot p q, hTU.realPivot hBpq, (hTU.realPivot hBpq).isSignMatrix,
    fun i j ↦ realPivot_mod_two hS hBpq i j⟩

lemma isRegularBinary_binPivot_iff [DecidableEq m] [DecidableEq n] {A : Matrix m n (ZMod 2)}
    {p : m} {q : n} (hpq : A p q = 1) :
    (A.binPivot p q).IsRegularBinary ↔ A.IsRegularBinary :=
  ⟨fun h ↦ A.binPivot_involutive p q ▸ h.binPivot (by simpa [binPivot] using hpq),
   fun h ↦ h.binPivot hpq⟩

end SignAndPivot

/-! ### 3. Camion's Minimal Non-Totally-Unimodular Matrix Lemma -/

section CamionLemma

lemma mem_signRange_iff (z : ℤ) :
    z ∈ Set.range (SignType.cast : SignType → ℤ) ↔ z = 0 ∨ z = 1 ∨ z = -1 := by
  constructor
  · rintro ⟨s, rfl⟩; cases s <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩

lemma mem_signRange_iff_abs_le_one (z : ℤ) :
    z ∈ Set.range (SignType.cast : SignType → ℤ) ↔ |z| ≤ 1 := by
  constructor
  · rintro ⟨s, rfl⟩; cases s <;> decide
  · intro hz
    rw [abs_le] at hz
    rcases (by omega : z = 0 ∨ z = 1 ∨ z = -1) with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩

private lemma not_mem_signRange_iff_two_le_abs (z : ℤ) :
    z ∉ Set.range (SignType.cast : SignType → ℤ) ↔ 2 ≤ |z| := by
  rw [mem_signRange_iff_abs_le_one]; omega

lemma abs_eq_one_of_mul_self_eq_one {z : ℤ} (hz : z * z = 1) : |z| = 1 := by
  rcases mul_self_eq_one_iff.mp hz with rfl | rfl <;> simp

/-- If two pairs of index maps have the same ranges and the first pair is injective, their
corresponding submatrices have determinants differing by a sign `ε ∈ {±1}`. -/
theorem det_submatrix_eq_unit_mul_of_range_eq {k : ℕ} {m n : Type*} (B : Matrix m n ℤ)
    {f₁ f₂ : Fin k → m} {g₁ g₂ : Fin k → n}
    (hf₁ : Injective f₁) (hg₁ : Injective g₁)
    (hfr : Set.range f₁ = Set.range f₂) (hgr : Set.range g₁ = Set.range g₂) :
    ∃ ε : ℤ, ε * ε = 1 ∧ (B.submatrix f₁ g₁).det = ε * (B.submatrix f₂ g₂).det := by
  have hσ_ex : ∀ i : Fin k, ∃ j : Fin k, f₂ j = f₁ i := fun i ↦ by
    have : f₁ i ∈ Set.range f₂ := hfr ▸ ⟨i, rfl⟩
    exact this
  let σfun : Fin k → Fin k := fun i ↦ Classical.choose (hσ_ex i)
  have hσ_spec : ∀ i, f₂ (σfun i) = f₁ i := fun i ↦ Classical.choose_spec (hσ_ex i)
  have hσ_inj : Injective σfun := fun a b h ↦ hf₁ ((hσ_spec a).symm.trans (congrArg f₂ h |>.trans
    (hσ_spec b)))
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  have hτ_ex : ∀ i : Fin k, ∃ j : Fin k, g₂ j = g₁ i := fun i ↦ by
    have : g₁ i ∈ Set.range g₂ := hgr ▸ ⟨i, rfl⟩
    exact this
  let τfun : Fin k → Fin k := fun i ↦ Classical.choose (hτ_ex i)
  have hτ_spec : ∀ i, g₂ (τfun i) = g₁ i := fun i ↦ Classical.choose_spec (hτ_ex i)
  have hτ_inj : Injective τfun := fun a b h ↦ hg₁ ((hτ_spec a).symm.trans (congrArg g₂ h |>.trans
    (hτ_spec b)))
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
  have hsub : B.submatrix f₁ g₁ = ((B.submatrix f₂ g₂).submatrix σ id).submatrix id τ := by
    ext i j
    simp only [submatrix_apply, id_eq]
    change B (f₁ i) (g₁ j) = B (f₂ (σfun i)) (g₂ (τfun j))
    rw [hσ_spec i, hτ_spec j]
  refine ⟨(Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2 <;> simp [h1, h2]
  · rw [hsub, det_permute', det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2 <;> simp [h1, h2]

lemma abs_det_submatrix_eq_of_range_eq {k : ℕ} {m n : Type*} (B : Matrix m n ℤ)
    {f₁ f₂ : Fin k → m} {g₁ g₂ : Fin k → n}
    (hf₁ : Injective f₁) (hg₁ : Injective g₁)
    (hfr : Set.range f₁ = Set.range f₂) (hgr : Set.range g₁ = Set.range g₂) :
    |(B.submatrix f₁ g₁).det| = |(B.submatrix f₂ g₂).det| := by
  obtain ⟨ε, hε, hdet⟩ := det_submatrix_eq_unit_mul_of_range_eq B hf₁ hg₁ hfr hgr
  rw [hdet, abs_mul, abs_eq_one_of_mul_self_eq_one hε, one_mul]

/-- A square `{0, ±1}` matrix `M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ` is *minimal non-TU* if
`|M.det| ≥ 2` while deleting any single row or any single column yields a totally unimodular
matrix. -/
def IsMinimalNonTU {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) : Prop :=
  M.IsSignMatrix ∧ M.det ∉ Set.range (SignType.cast : SignType → ℤ) ∧
    (∀ i : Fin (k + 1), (M.submatrix i.succAbove id).IsTotallyUnimodular) ∧
    (∀ j : Fin (k + 1), (M.submatrix id j.succAbove).IsTotallyUnimodular)

lemma IsMinimalNonTU.transpose {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hM : M.IsMinimalNonTU) : Mᵀ.IsMinimalNonTU := by
  refine ⟨fun i j ↦ hM.1 j i, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [det_transpose] using hM.2.1
  · have h := (hM.2.2.2 i).transpose
    simpa [transpose_submatrix] using h
  · have h := (hM.2.2.1 j).transpose
    simpa [transpose_submatrix] using h

/-- Pivoting a minimal non-TU `(n + 3) × (n + 3)` matrix on any nonzero entry `(p, q)` and deleting
row `p` and column `q` yields a minimal non-TU `(n + 2) × (n + 2)` matrix with the same `|det|`. -/
private lemma IsMinimalNonTU.realPivot_delete {n : ℕ}
    {M : Matrix (Fin (n + 3)) (Fin (n + 3)) ℤ} (hM : M.IsMinimalNonTU)
    {p q : Fin (n + 3)} (hpq : M p q ≠ 0) :
    let M' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
      (M.realPivot p q).submatrix p.succAbove q.succAbove
    M'.IsMinimalNonTU ∧ |M'.det| = |M.det| := by
  intro M'
  have hε : M p q * M p q = 1 := hM.1.sq_eq_one_of_ne_zero hpq
  have hε_abs : |M p q| = 1 := abs_eq_one_of_mul_self_eq_one hε
  have hcons_inj : ∀ a : Fin (n + 3),
      Injective (Fin.cons a a.succAbove : Fin (n + 3) → Fin (n + 3)) := by
    intro a i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ t => exact (Fin.succAbove_ne a t (by simpa using hij.symm)).elim
    | succ s =>
      cases j using Fin.cases with
      | zero => exact (Fin.succAbove_ne a s (by simp at hij)).elim
      | succ t =>
        simp only [Fin.cons_succ] at hij
        exact congrArg Fin.succ (Fin.succAbove_right_injective hij)
  have hcons_range : ∀ a : Fin (n + 3),
      Set.range (Fin.cons a a.succAbove : Fin (n + 3) → Fin (n + 3)) = Set.range id := by
    intro a; ext x; simp only [Set.mem_range, id_eq, exists_eq, iff_true]
    by_cases hx : x = a
    · exact ⟨0, by simp [hx]⟩
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hx
      exact ⟨t.succ, by simp⟩
  have hdet_abs : |M'.det| = |M.det| := by
    rw [det_submatrix_realPivot_avoid M hε p.succAbove q.succAbove
      (fun t ↦ Fin.succAbove_ne p t) (fun t ↦ Fin.succAbove_ne q t), abs_mul, hε_abs, one_mul]
    have h := abs_det_submatrix_eq_of_range_eq M (hcons_inj p) (hcons_inj q)
      (hcons_range p) (hcons_range q)
    simpa [submatrix_id_id] using h
  have hmul_sign : ∀ x : ℤ, x ∈ Set.range (SignType.cast : SignType → ℤ) →
      M p q * x ∈ Set.range (SignType.cast : SignType → ℤ) := fun x hx ↦ by
    obtain ⟨s₁, hs₁⟩ := hM.1 p q; obtain ⟨s₂, hs₂⟩ := hx
    exact ⟨s₁ * s₂, by simp [hs₁, hs₂]⟩
  have hM'_row : ∀ r : Fin (n + 2), (M'.submatrix r.succAbove id).IsTotallyUnimodular := by
    intro r
    rw [isTotallyUnimodular_iff]
    intro k f g
    let f' : Fin k → Fin (n + 3) := fun t ↦ p.succAbove (r.succAbove (f t))
    let g' : Fin k → Fin (n + 3) := fun t ↦ q.succAbove (g t)
    have hsub : (M'.submatrix r.succAbove id).submatrix f g =
        (M.realPivot p q).submatrix f' g' := by ext t s; rfl
    rw [hsub, det_submatrix_realPivot_avoid M hε f' g'
      (fun t ↦ Fin.succAbove_ne p _) (fun t ↦ Fin.succAbove_ne q _)]
    refine hmul_sign _ ?_
    let a : Fin (n + 3) := p.succAbove r
    have havoid : ∀ i : Fin (k + 1), (Fin.cons p f' : Fin (k + 1) → Fin (n + 3)) i ≠ a := by
      intro i
      cases i using Fin.cases with
      | zero => exact (Fin.succAbove_ne p r).symm
      | succ t =>
        intro h
        simp only [Fin.cons_succ] at h
        exact Fin.succAbove_ne r (f t) (Fin.succAbove_right_injective h)
    let f'' : Fin (k + 1) → Fin (n + 2) := fun i ↦
      Classical.choose (Fin.exists_succAbove_eq (havoid i))
    have hf'' : ∀ i, a.succAbove (f'' i) = (Fin.cons p f' : Fin (k + 1) → Fin (n + 3)) i :=
      fun i ↦ Classical.choose_spec (Fin.exists_succAbove_eq (havoid i))
    have hEq : M.submatrix (Fin.cons p f') (Fin.cons q g') =
        (M.submatrix a.succAbove id).submatrix f'' (Fin.cons q g') := by
      ext i j; simp [hf'' i]
    rw [hEq]
    exact (isTotallyUnimodular_iff _).mp (hM.2.2.1 a) (k + 1) f'' (Fin.cons q g')
  have hM'_col : ∀ s : Fin (n + 2), (M'.submatrix id s.succAbove).IsTotallyUnimodular := by
    intro s
    rw [isTotallyUnimodular_iff]
    intro k f g
    let f' : Fin k → Fin (n + 3) := fun t ↦ p.succAbove (f t)
    let g' : Fin k → Fin (n + 3) := fun t ↦ q.succAbove (s.succAbove (g t))
    have hsub : (M'.submatrix id s.succAbove).submatrix f g =
        (M.realPivot p q).submatrix f' g' := by ext t u; rfl
    rw [hsub, det_submatrix_realPivot_avoid M hε f' g'
      (fun t ↦ Fin.succAbove_ne p _) (fun t ↦ Fin.succAbove_ne q _)]
    refine hmul_sign _ ?_
    let b : Fin (n + 3) := q.succAbove s
    have havoid : ∀ j : Fin (k + 1), (Fin.cons q g' : Fin (k + 1) → Fin (n + 3)) j ≠ b := by
      intro j
      cases j using Fin.cases with
      | zero => exact (Fin.succAbove_ne q s).symm
      | succ t =>
        intro h
        simp only [Fin.cons_succ] at h
        exact Fin.succAbove_ne s (g t) (Fin.succAbove_right_injective h)
    let g'' : Fin (k + 1) → Fin (n + 2) := fun j ↦
      Classical.choose (Fin.exists_succAbove_eq (havoid j))
    have hg'' : ∀ j, b.succAbove (g'' j) = (Fin.cons q g' : Fin (k + 1) → Fin (n + 3)) j :=
      fun j ↦ Classical.choose_spec (Fin.exists_succAbove_eq (havoid j))
    have hEq : M.submatrix (Fin.cons p f') (Fin.cons q g') =
        (M.submatrix id b.succAbove).submatrix (Fin.cons p f') g'' := by
      ext i j; simp [hg'' j]
    rw [hEq]
    exact (isTotallyUnimodular_iff _).mp (hM.2.2.2 b) (k + 1) (Fin.cons p f') g''
  have hM'_sign : M'.IsSignMatrix := fun i j ↦ by
    have hne : ∃ r : Fin (n + 2), r ≠ i := by
      by_cases h0 : (0 : Fin (n + 2)) = i
      · exact ⟨1, by rw [← h0]; exact (Fin.zero_ne_one).symm⟩
      · exact ⟨0, h0⟩
    obtain ⟨r, hr⟩ := hne
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hr.symm
    have hTU := (hM'_row r).apply i' j
    simpa [hi'] using hTU
  refine ⟨⟨hM'_sign, ?_, hM'_row, hM'_col⟩, hdet_abs⟩
  rw [not_mem_signRange_iff_two_le_abs, hdet_abs]
  exact (not_mem_signRange_iff_two_le_abs _).mp hM.2.1

/-- **Camion's Lemma (Part 1)**: every minimal non-TU `(n + 2) × (n + 2)` matrix has `|det M| = 2`,
and every `(n + 1) × (n + 1)` minor of `M` has absolute value `1`. -/
theorem IsMinimalNonTU.abs_det_eq_two_and_minors {n : ℕ} :
    ∀ {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ}, M.IsMinimalNonTU →
      |M.det| = 2 ∧ ∀ i j : Fin (n + 2), |(M.submatrix i.succAbove j.succAbove).det| = 1 := by
  induction n with
  | zero =>
    intro M hM
    have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := det_fin_two M
    have hge : 2 ≤ |M.det| := (not_mem_signRange_iff_two_le_abs _).mp hM.2.1
    have h00 := isSignMatrix_iff.mp hM.1 0 0
    have h01 := isSignMatrix_iff.mp hM.1 0 1
    have h10 := isSignMatrix_iff.mp hM.1 1 0
    have h11 := isSignMatrix_iff.mp hM.1 1 1
    have hall : |M.det| = 2 ∧ |M 0 0| = 1 ∧ |M 0 1| = 1 ∧ |M 1 0| = 1 ∧ |M 1 1| = 1 := by
      rcases h00 with a | a | a <;> rcases h01 with b | b | b <;>
        rcases h10 with c | c | c <;> rcases h11 with d | d | d <;>
        simp [hdet, a, b, c, d] at hge ⊢
    refine ⟨hall.1, fun i j ↦ ?_⟩
    rw [det_fin_one]
    fin_cases i <;> fin_cases j <;> simp [Fin.succAbove, hall.2]
  | succ n ih =>
    intro M hM
    have hdet_ne : M.det ≠ 0 := fun h0 ↦ by
      have hge := (not_mem_signRange_iff_two_le_abs _).mp hM.2.1
      simp [h0] at hge
    have hex_nz : ∃ p q : Fin (n + 3), M p q ≠ 0 := by
      by_contra h
      push Not at h
      exact hdet_ne (det_eq_zero_of_row_eq_zero (0 : Fin (n + 3)) (h 0))
    have habs2 : |M.det| = 2 := by
      obtain ⟨p, q, hpq⟩ := hex_nz
      obtain ⟨hM', hdet'⟩ := hM.realPivot_delete hpq
      exact hdet'.symm.trans (ih hM').1
    refine ⟨habs2, fun i j ↦ ?_⟩
    have hex_sub : ∃ r s : Fin (n + 2), M (i.succAbove r) (j.succAbove s) ≠ 0 := by
      by_contra h
      push Not at h
      let i₀ : Fin (n + 3) := i.succAbove 0
      let i₁ : Fin (n + 3) := i.succAbove 1
      have hne : i₀ ≠ i₁ := fun heq ↦
        Fin.zero_ne_one (Fin.succAbove_right_injective heq)
      have hz0 : ∀ c : Fin (n + 3), c ≠ j → M i₀ c = 0 := fun c hc ↦ by
        obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hc
        exact h 0 s
      have hz1 : ∀ c : Fin (n + 3), c ≠ j → M i₁ c = 0 := fun c hc ↦ by
        obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hc
        exact h 1 s
      have hdet0 : M.det = 0 := by
        rcases isSignMatrix_iff.mp hM.1 i₀ j with h0 | h0 | h0
        · exact det_eq_zero_of_row_eq_zero i₀ fun c ↦ by
            by_cases hc : c = j; · exact hc ▸ h0
            · exact hz0 c hc
        · rcases isSignMatrix_iff.mp hM.1 i₁ j with h1 | h1 | h1
          · exact det_eq_zero_of_row_eq_zero i₁ fun c ↦ by
              by_cases hc : c = j; · exact hc ▸ h1
              · exact hz1 c hc
          · exact det_zero_of_row_eq hne (funext fun c ↦ by
              by_cases hc : c = j; · subst hc; rw [h0, h1]
              · rw [hz0 c hc, hz1 c hc])
          · rw [← det_updateRow_add_smul_self M hne 1]
            exact det_eq_zero_of_row_eq_zero i₀ fun c ↦ by
              simp only [updateRow_self, Pi.add_apply, one_smul]
              by_cases hc : c = j; · subst hc; rw [h0, h1]; ring
              · rw [hz0 c hc, hz1 c hc]; ring
        · rcases isSignMatrix_iff.mp hM.1 i₁ j with h1 | h1 | h1
          · exact det_eq_zero_of_row_eq_zero i₁ fun c ↦ by
              by_cases hc : c = j; · exact hc ▸ h1
              · exact hz1 c hc
          · rw [← det_updateRow_add_smul_self M hne 1]
            exact det_eq_zero_of_row_eq_zero i₀ fun c ↦ by
              simp only [updateRow_self, Pi.add_apply, one_smul]
              by_cases hc : c = j; · subst hc; rw [h0, h1]; ring
              · rw [hz0 c hc, hz1 c hc]; ring
          · exact det_zero_of_row_eq hne (funext fun c ↦ by
              by_cases hc : c = j; · subst hc; rw [h0, h1]
              · rw [hz0 c hc, hz1 c hc])
      exact hdet_ne hdet0
    obtain ⟨r, s, hrs⟩ := hex_sub
    let p : Fin (n + 3) := i.succAbove r
    let q : Fin (n + 3) := j.succAbove s
    have hpi : p ≠ i := Fin.succAbove_ne i r
    have hqj : q ≠ j := Fin.succAbove_ne j s
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hpi.symm
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hqj.symm
    obtain ⟨hM', -⟩ := hM.realPivot_delete hrs
    have hih := (ih hM').2 i' j'
    have hε : M p q * M p q = 1 := hM.1.sq_eq_one_of_ne_zero hrs
    have hε_abs : |M p q| = 1 := abs_eq_one_of_mul_self_eq_one hε
    have hsub_eq : (((M.realPivot p q).submatrix p.succAbove q.succAbove).submatrix
        i'.succAbove j'.succAbove) =
        (M.realPivot p q).submatrix (p.succAbove ∘ i'.succAbove) (q.succAbove ∘ j'.succAbove) := by
      ext a b; rfl
    rw [hsub_eq, det_submatrix_realPivot_avoid M hε
      (p.succAbove ∘ i'.succAbove) (q.succAbove ∘ j'.succAbove)
      (fun t ↦ Fin.succAbove_ne p _) (fun t ↦ Fin.succAbove_ne q _),
      abs_mul, hε_abs, one_mul] at hih
    have hfinj : Injective
        (Fin.cons p (p.succAbove ∘ i'.succAbove) : Fin (n + 2) → Fin (n + 3)) := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ t =>
          exact (Fin.succAbove_ne p (i'.succAbove t) (by simpa using hab.symm)).elim
      | succ u =>
        cases b using Fin.cases with
        | zero => exact (Fin.succAbove_ne p (i'.succAbove u) (by simp at hab)).elim
        | succ t =>
          simp only [Fin.cons_succ, Function.comp_apply] at hab
          exact congrArg Fin.succ (Fin.succAbove_right_injective
            (Fin.succAbove_right_injective hab))
    have hginj : Injective
        (Fin.cons q (q.succAbove ∘ j'.succAbove) : Fin (n + 2) → Fin (n + 3)) := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ t =>
          exact (Fin.succAbove_ne q (j'.succAbove t) (by simpa using hab.symm)).elim
      | succ u =>
        cases b using Fin.cases with
        | zero => exact (Fin.succAbove_ne q (j'.succAbove u) (by simp at hab)).elim
        | succ t =>
          simp only [Fin.cons_succ, Function.comp_apply] at hab
          exact congrArg Fin.succ (Fin.succAbove_right_injective
            (Fin.succAbove_right_injective hab))
    have hfrange : Set.range
        (Fin.cons p (p.succAbove ∘ i'.succAbove) : Fin (n + 2) → Fin (n + 3)) =
        Set.range i.succAbove := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        cases a using Fin.cases with
        | zero => exact ⟨r, rfl⟩
        | succ t =>
          have hne : p.succAbove (i'.succAbove t) ≠ i := fun h ↦
            Fin.succAbove_ne i' t (Fin.succAbove_right_injective (h.trans hi'.symm))
          exact Fin.exists_succAbove_eq hne
      · rintro ⟨t, rfl⟩
        by_cases hxp : i.succAbove t = p
        · exact ⟨0, by simp [hxp]⟩
        · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hxp
          have hui' : u ≠ i' := fun h ↦
            Fin.succAbove_ne i t (hu.symm.trans (h ▸ hi'))
          obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hui'
          exact ⟨v.succ, by simpa using hu⟩
    have hgrange : Set.range
        (Fin.cons q (q.succAbove ∘ j'.succAbove) : Fin (n + 2) → Fin (n + 3)) =
        Set.range j.succAbove := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        cases a using Fin.cases with
        | zero => exact ⟨s, rfl⟩
        | succ t =>
          have hne : q.succAbove (j'.succAbove t) ≠ j := fun h ↦
            Fin.succAbove_ne j' t (Fin.succAbove_right_injective (h.trans hj'.symm))
          exact Fin.exists_succAbove_eq hne
      · rintro ⟨t, rfl⟩
        by_cases hxq : j.succAbove t = q
        · exact ⟨0, by simp [hxq]⟩
        · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hxq
          have huj' : u ≠ j' := fun h ↦
            Fin.succAbove_ne j t (hu.symm.trans (h ▸ hj'))
          obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq huj'
          exact ⟨v.succ, by simpa using hu⟩
    have heq := abs_det_submatrix_eq_of_range_eq M hfinj hginj hfrange hgrange
    exact heq.symm.trans hih

/-- **Camion's Lemma (Part 2)**: every row of a minimal non-TU matrix has an even number of
nonzero entries (sum `= 0` in `ZMod 2`). -/
theorem IsMinimalNonTU.row_sum_zmod_two {n : ℕ}
    {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ} (hM : M.IsMinimalNonTU) (i : Fin (n + 2)) :
    ∑ j : Fin (n + 2), (M i j : ZMod 2) = 0 := by
  obtain ⟨hdet2, hmin⟩ := hM.abs_det_eq_two_and_minors
  have hadj : ∀ r c : Fin (n + 2), ((adjugate M r c : ℤ) : ZMod 2) = 1 := fun r c ↦ by
    rw [adjugate_fin_succ_eq_det_submatrix]
    have h1 : |(M.submatrix c.succAbove r.succAbove).det| = 1 := hmin c r
    have hpm : (M.submatrix c.succAbove r.succAbove).det = 1 ∨
        (M.submatrix c.succAbove r.succAbove).det = -1 := eq_or_eq_neg_of_abs_eq h1
    have hm1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    rcases hpm with h | h
    · simp [h, hm1]
    · simp [h, hm1]
  have hmul : (M * adjugate M) i i = M.det := by
    rw [mul_adjugate]; simp
  have hdet0 : (M.det : ZMod 2) = 0 := by
    have hpm : M.det = 2 ∨ M.det = -2 := eq_or_eq_neg_of_abs_eq hdet2
    rcases hpm with h | h <;> rw [h] <;> decide
  have hcast : ((M * adjugate M) i i : ZMod 2) = 0 := hmul.symm ▸ hdet0
  rw [Matrix.mul_apply, Int.cast_sum] at hcast
  simpa [Int.cast_mul, hadj] using hcast

/-- **Camion's Lemma (Part 3)**: every column of a minimal non-TU matrix has an even number of
nonzero entries (sum `= 0` in `ZMod 2`). -/
theorem IsMinimalNonTU.col_sum_zmod_two {n : ℕ}
    {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ} (hM : M.IsMinimalNonTU) (j : Fin (n + 2)) :
    ∑ i : Fin (n + 2), (M i j : ZMod 2) = 0 :=
  hM.transpose.row_sum_zmod_two j

end CamionLemma

end Matrix
