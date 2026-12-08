module

public import PaperLib.Combinatorics.Matroid.BasisExchange

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Symmetric Basis Exchange Sequences and Gabow, White, and Hamidoune Conjectures

This module develops multi-step symmetric basis exchange sequences on arbitrary matroids `Matroid α`
(on both pairs and arbitrary `k`-tuples of bases), compatibility invariance, and the canonical open
conjecture `Prop` predicates for Gabow (1976), White (1980), and Hamidoune (Cordovil–Moreira 1993).

## Main declarations

- Pair exchange: `Matroid.IsSymmExchangeStep`, `Matroid.IsSymmExchangeSeq`,
  `Matroid.symmExchangeSeqAppend`, `Matroid.CompatibleBasePairs`.
- `k`-tuple exchange: `Matroid.IsTupleSymmExchangeStep`, `Matroid.IsTupleSymmExchangeSeq`,
  `Matroid.tupleSymmExchangeSeqAppend`, `Matroid.CompatibleBaseTuples`.
- Open conjectures: `Matroid.GabowConjectureOn`, `Matroid.GabowConjectureFor`,
  `Matroid.GabowConjecture`, `Matroid.WhiteConjectureOn` (full `k`-tuple form modulo permutations),
  `Matroid.WhiteConjectureFor`, `Matroid.WhiteConjectureTuple`, `Matroid.WhiteConjecture`,
  `Matroid.HamidouneConjectureOn`, `Matroid.HamidouneConjectureFor`, `Matroid.HamidouneConjecture`.
- Implications: `Matroid.HamidouneConjectureOn.whiteConjectureTuple_two`,
  `Matroid.HamidouneConjecture.whiteConjectureTuple_two`,
  `Matroid.HamidouneConjectureOn.gabowConjectureOn`,
  `Matroid.HamidouneConjectureFor.gabowConjectureFor`,
  `Matroid.HamidouneConjecture.gabowConjecture`.
- Unconditional base cases (`r ≤ 2`, `k ≤ 1`): `Matroid.hamidouneConjectureFor_zero`,
  `Matroid.hamidouneConjectureFor_one`, `Matroid.hamidouneConjectureFor_two`,
  `Matroid.gabowConjectureFor_zero`, `Matroid.gabowConjectureFor_one`,
  `Matroid.gabowConjectureFor_two`, `Matroid.whiteConjectureTuple_zero`,
  `Matroid.whiteConjectureTuple_one`, `Matroid.whiteConjectureFor_zero`,
  `Matroid.whiteConjectureFor_one`, `Matroid.whiteConjectureFor_two`.
- Witnesses on `Matroid.unif 2 4`: `Matroid.unif_two_four_isSymmExchangeSeq_witness`,
  `Matroid.unif_two_four_not_isSymmExchangeSeq_of_lt_two`,
  `Matroid.unif_two_four_not_isSymmExchangeSeq_incompatible`,
  `Matroid.unif_two_four_isTupleSymmExchangeSeq_witness`,
  `Matroid.unif_two_four_not_isTupleSymmExchangeSeq_incompatible`.
-/

@[expose] public section

namespace Matroid

open Set

/-! ### 1. Symmetric Basis Exchange Steps -/

section SymmExchangeStep

variable {α : Type*} {M : Matroid α} {A B A₁ B₁ A₂ B₂ : Set α}

/-- A single *symmetric basis exchange step* in `M` transforms a pair `(A₁, B₁)` into `(A₂, B₂)`
by selecting `e ∈ A₁ \ B₁` and `f ∈ B₁ \ A₁` such that `A₂ = insert f (A₁ \ {e})` and
`B₂ = insert e (B₁ \ {f})` are both bases of `M`. -/
def IsSymmExchangeStep (M : Matroid α) (A₁ B₁ A₂ B₂ : Set α) : Prop :=
  ∃ e ∈ A₁ \ B₁, ∃ f ∈ B₁ \ A₁,
    A₂ = insert f (A₁ \ {e}) ∧ B₂ = insert e (B₁ \ {f}) ∧ M.IsBase A₂ ∧ M.IsBase B₂

/-- Unfolded definition of `Matroid.IsSymmExchangeStep`. -/
lemma isSymmExchangeStep_def (M : Matroid α) (A₁ B₁ A₂ B₂ : Set α) :
    M.IsSymmExchangeStep A₁ B₁ A₂ B₂ = (∃ e ∈ A₁ \ B₁, ∃ f ∈ B₁ \ A₁,
      A₂ = insert f (A₁ \ {e}) ∧ B₂ = insert e (B₁ \ {f}) ∧ M.IsBase A₂ ∧ M.IsBase B₂) := rfl

/-- Logical characterization of `Matroid.IsSymmExchangeStep`. -/
@[simp, grind =] lemma isSymmExchangeStep_iff : M.IsSymmExchangeStep A₁ B₁ A₂ B₂ ↔
    ∃ e ∈ A₁ \ B₁, ∃ f ∈ B₁ \ A₁,
      A₂ = insert f (A₁ \ {e}) ∧ B₂ = insert e (B₁ \ {f}) ∧ M.IsBase A₂ ∧ M.IsBase B₂ := Iff.rfl

/-- The target left set `A₂` of a symmetric basis exchange step is a base of `M`. -/
lemma IsSymmExchangeStep.isBase_left (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) : M.IsBase A₂ :=
  let ⟨_, _, _, _, _, _, hA₂, _⟩ := h; hA₂

/-- The target right set `B₂` of a symmetric basis exchange step is a base of `M`. -/
lemma IsSymmExchangeStep.isBase_right (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) : M.IsBase B₂ :=
  let ⟨_, _, _, _, _, _, _, hB₂⟩ := h; hB₂

/-- A symmetric basis exchange step preserves the intersection `A₁ ∩ B₁ = A₂ ∩ B₂`. -/
theorem IsSymmExchangeStep.inter_eq (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) :
    A₁ ∩ B₁ = A₂ ∩ B₂ := by
  obtain ⟨e, he, f, hf, rfl, rfl, -, -⟩ := h
  have hef : e ≠ f := fun h ↦ hf.2 (h ▸ he.1)
  ext x; by_cases hxe : x = e
  · subst hxe; simp [hef, he.2]
  · by_cases hxf : x = f <;> simp_all [hef.symm, hf.2]

/-- A symmetric basis exchange step preserves the union `A₁ ∪ B₁ = A₂ ∪ B₂`. -/
theorem IsSymmExchangeStep.union_eq (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) :
    A₁ ∪ B₁ = A₂ ∪ B₂ := by
  obtain ⟨e, he, f, hf, rfl, rfl, -, -⟩ := h
  ext x; by_cases hxe : x = e
  · subst hxe; simp [he.1]
  · by_cases hxf : x = f <;> simp_all [hf.1]

/-- Swapping both pairs preserves `Matroid.IsSymmExchangeStep`. -/
theorem IsSymmExchangeStep.swap (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) :
    M.IsSymmExchangeStep B₁ A₁ B₂ A₂ :=
  let ⟨e, he, f, hf, hA₂, hB₂, hbA₂, hbB₂⟩ := h; ⟨f, hf, e, he, hB₂, hA₂, hbB₂, hbA₂⟩

/-- Time-reversal symmetry of `Matroid.IsSymmExchangeStep`: when `A₁` and `B₁` are bases of `M`,
any symmetric exchange step from `(A₁, B₁)` to `(A₂, B₂)` reverses to a step from `(A₂, B₂)` to
`(A₁, B₁)`. -/
theorem IsSymmExchangeStep.symm (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂)
    (hA₁ : M.IsBase A₁) (hB₁ : M.IsBase B₁) : M.IsSymmExchangeStep A₂ B₂ A₁ B₁ := by
  obtain ⟨e, he, f, hf, rfl, rfl, -, -⟩ := h
  have hef : e ≠ f := fun h ↦ hf.2 (h ▸ he.1)
  refine ⟨f, ⟨mem_insert f _, fun h ↦ h.elim hef.symm fun h' ↦ h'.2 rfl⟩,
    e, ⟨mem_insert e _, fun h ↦ h.elim hef fun h' ↦ h'.2 rfl⟩, ?_, ?_, hA₁, hB₁⟩ <;>
  · ext x; by_cases hxe : x = e
    · subst hxe; simp [hef, he.1, he.2]
    · by_cases hxf : x = f <;> simp_all [hef.symm, hf.1, hf.2]

private lemma IsSymmExchangeStep.exists_sdiff_eq_singleton
    (h : M.IsSymmExchangeStep A₁ B₁ A₂ B₂) : ∃ e ∈ A₁ \ B₁, A₁ \ A₂ = {e} := by
  obtain ⟨e, he, f, hf, rfl, -, -, -⟩ := h
  have hef : e ≠ f := fun h ↦ hf.2 (h ▸ he.1)
  refine ⟨e, he, ?_⟩; ext x; by_cases hxe : x = e
  · subst hxe; simp [hef, he.1]
  · by_cases hxf : x = f <;> simp_all [hef.symm, hf.2]

/-- Single-step existence from `Matroid.IsBase.symmetric_exchange`: for any bases `A, B` and
`e ∈ A \ B`, there exists `f ∈ B \ A` realizing a symmetric exchange step. -/
theorem IsBase.exists_isSymmExchangeStep (hA : M.IsBase A) (hB : M.IsBase B) {e : α}
    (he : e ∈ A \ B) :
    ∃ f ∈ B \ A, M.IsSymmExchangeStep A B (insert f (A \ {e})) (insert e (B \ {f})) :=
  let ⟨f, hf, h1, h2⟩ := hA.symmetric_exchange hB he; ⟨f, hf, e, he, f, hf, rfl, rfl, h1, h2⟩

end SymmExchangeStep

private lemma seqAppend_path {β : Type*} {R : β → β → Prop} {x y z : β} {q₁ q₂ : ℕ}
    {P₁ : Fin (q₁ + 1) → β} {P₂ : Fin (q₂ + 1) → β}
    (h10 : P₁ 0 = x) (h1L : P₁ (Fin.last q₁) = y)
    (h1s : ∀ i : Fin q₁, R (P₁ i.castSucc) (P₁ i.succ))
    (h20 : P₂ 0 = y) (h2L : P₂ (Fin.last q₂) = z)
    (h2s : ∀ i : Fin q₂, R (P₂ i.castSucc) (P₂ i.succ)) :
    let P : Fin (q₁ + q₂ + 1) → β :=
      fun k ↦ if hk : k.1 < q₁ then P₁ ⟨k.1, Nat.lt_succ_of_lt hk⟩ else P₂ ⟨k.1 - q₁, by omega⟩
    P 0 = x ∧ P (Fin.last (q₁ + q₂)) = z ∧ ∀ i : Fin (q₁ + q₂), R (P i.castSucc) (P i.succ) := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · by_cases hq₁ : 0 < q₁
    · simp only [Fin.val_zero, hq₁, ↓reduceDIte]; exact (congrArg P₁ (Fin.ext rfl)).trans h10
    · obtain rfl : q₁ = 0 := by omega
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Nat.sub_zero]
      exact (congrArg P₂ (Fin.ext rfl)).trans (h20.trans (h1L.symm.trans h10))
  · simp only [Fin.val_last]; split_ifs with hlt
    · omega
    · exact (congrArg P₂ (Fin.ext (by simp))).trans h2L
  · simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs with h0 h1 h1
    · exact h1s ⟨i.1, h0⟩
    · rw [show (⟨i.1 + 1 - q₁, by omega⟩ : Fin (q₂ + 1)) = 0 from Fin.ext (by simp; omega),
        h20, ← h1L]
      have hst := h1s ⟨i.1, h0⟩
      rwa [show (⟨i.1, h0⟩ : Fin q₁).succ = Fin.last q₁ from Fin.ext (by simp; omega)] at hst
    · omega
    · have hq2 : i.1 - q₁ < q₂ := (by omega); have hst := h2s ⟨i.1 - q₁, hq2⟩
      rwa [show (⟨i.1 - q₁, hq2⟩ : Fin q₂).succ = ⟨i.1 + 1 - q₁, by omega⟩ from
        Fin.ext (by simp; omega)] at hst

/-! ### 2. Symmetric Basis Exchange Sequences -/

section SymmExchangeSeq

variable {α : Type*} {M : Matroid α} {A B A' B' A'' B'' : Set α}

/-- A finite *symmetric basis exchange sequence* of length `q` from `(A, B)` to `(A', B')` is a
path `P : Fin (q + 1) → Set α × Set α` starting at `(A, B)`, ending at `(A', B')`, and taking a
`Matroid.IsSymmExchangeStep` at every index `i : Fin q`. -/
def IsSymmExchangeSeq (M : Matroid α) (A B A' B' : Set α) {q : ℕ}
    (P : Fin (q + 1) → Set α × Set α) : Prop :=
  P 0 = (A, B) ∧ P (Fin.last q) = (A', B') ∧
    ∀ i : Fin q,
      M.IsSymmExchangeStep (P i.castSucc).1 (P i.castSucc).2 (P i.succ).1 (P i.succ).2

/-- Unfolded definition of `Matroid.IsSymmExchangeSeq`. -/
lemma isSymmExchangeSeq_def (M : Matroid α) (A B A' B' : Set α) {q : ℕ}
    (P : Fin (q + 1) → Set α × Set α) :
    M.IsSymmExchangeSeq A B A' B' P = (P 0 = (A, B) ∧ P (Fin.last q) = (A', B') ∧ ∀ i : Fin q,
      M.IsSymmExchangeStep (P i.castSucc).1 (P i.castSucc).2 (P i.succ).1 (P i.succ).2) := rfl

/-- Logical characterization of `Matroid.IsSymmExchangeSeq`. -/
@[simp, grind =] lemma isSymmExchangeSeq_iff {q : ℕ} {P : Fin (q + 1) → Set α × Set α} :
    M.IsSymmExchangeSeq A B A' B' P ↔ P 0 = (A, B) ∧ P (Fin.last q) = (A', B') ∧ ∀ i : Fin q,
      M.IsSymmExchangeStep (P i.castSucc).1 (P i.castSucc).2 (P i.succ).1 (P i.succ).2 := Iff.rfl

/-- Initial pair of a symmetric basis exchange sequence. -/
lemma IsSymmExchangeSeq.head_eq {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : P 0 = (A, B) := h.1

/-- Terminal pair of a symmetric basis exchange sequence. -/
lemma IsSymmExchangeSeq.last_eq {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : P (Fin.last q) = (A', B') := h.2.1

/-- Single transition of a symmetric basis exchange sequence at index `i : Fin q`. -/
lemma IsSymmExchangeSeq.step {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) (i : Fin q) :
    M.IsSymmExchangeStep (P i.castSucc).1 (P i.castSucc).2 (P i.succ).1 (P i.succ).2 := h.2.2 i

/-- Zero-step reflexivity witness for `Matroid.IsSymmExchangeSeq`. -/
lemma IsSymmExchangeSeq.refl (M : Matroid α) (A B : Set α) :
    M.IsSymmExchangeSeq A B A B (fun _ : Fin 1 ↦ (A, B)) := ⟨rfl, rfl, fun i ↦ Fin.elim0 i⟩

/-- One-step symmetric exchange sequence constructed from a single `Matroid.IsSymmExchangeStep`. -/
lemma IsSymmExchangeSeq.of_step (h : M.IsSymmExchangeStep A B A' B') :
    M.IsSymmExchangeSeq A B A' B' ![(A, B), (A', B')] := ⟨rfl, rfl, fun i ↦ by fin_cases i; exact h⟩

/-- Every pair along a symmetric exchange sequence starting from bases `(A, B)` consists of bases
of `M`. -/
theorem IsSymmExchangeSeq.isBase_apply {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) (hA : M.IsBase A) (hB : M.IsBase B)
    (k : Fin (q + 1)) : M.IsBase (P k).1 ∧ M.IsBase (P k).2 := by
  induction k using Fin.cases with
  | zero => rw [h.head_eq]; exact ⟨hA, hB⟩
  | succ i => exact ⟨(h.step i).isBase_left, (h.step i).isBase_right⟩

/-- Reversing a symmetric exchange sequence starting at bases `(A, B)` yields a valid sequence
from `(A', B')` to `(A, B)` of the same length. -/
theorem IsSymmExchangeSeq.symm {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) (hA : M.IsBase A) (hB : M.IsBase B) :
    M.IsSymmExchangeSeq A' B' A B (P ∘ Fin.rev) := by
  refine ⟨by simp [h.last_eq], by simp [h.head_eq], fun i ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [show i.castSucc.rev = i.rev.succ by ext; simp; omega,
    show i.succ.rev = i.rev.castSucc by ext; simp]
  have hb := h.isBase_apply hA hB i.rev.castSucc; exact (h.step i.rev).symm hb.1 hb.2

/-- Concatenation of two symmetric exchange sequences `P₁ : Fin (q₁ + 1) → Set α × Set α` and
`P₂ : Fin (q₂ + 1) → Set α × Set α` into a length-`(q₁ + q₂)` sequence. -/
def symmExchangeSeqAppend {q₁ q₂ : ℕ} (P₁ : Fin (q₁ + 1) → Set α × Set α)
    (P₂ : Fin (q₂ + 1) → Set α × Set α) : Fin (q₁ + q₂ + 1) → Set α × Set α :=
  fun k ↦ if hk : k.1 < q₁ then P₁ ⟨k.1, Nat.lt_succ_of_lt hk⟩ else P₂ ⟨k.1 - q₁, by omega⟩

/-- Unfolded definition of `Matroid.symmExchangeSeqAppend`. -/
lemma symmExchangeSeqAppend_def {q₁ q₂ : ℕ} (P₁ : Fin (q₁ + 1) → Set α × Set α)
    (P₂ : Fin (q₂ + 1) → Set α × Set α) :
    symmExchangeSeqAppend P₁ P₂ = fun k ↦ if hk : k.1 < q₁ then
      P₁ ⟨k.1, Nat.lt_succ_of_lt hk⟩ else P₂ ⟨k.1 - q₁, by omega⟩ := rfl

/-- Concatenation of compatible symmetric basis exchange sequences yields a symmetric exchange
sequence of length `q₁ + q₂`. -/
theorem IsSymmExchangeSeq.trans {q₁ q₂ : ℕ} {P₁ : Fin (q₁ + 1) → Set α × Set α}
    {P₂ : Fin (q₂ + 1) → Set α × Set α} (h₁ : M.IsSymmExchangeSeq A B A' B' P₁)
    (h₂ : M.IsSymmExchangeSeq A' B' A'' B'' P₂) :
    M.IsSymmExchangeSeq A B A'' B'' (symmExchangeSeqAppend P₁ P₂) :=
  seqAppend_path (R := fun u v : Set α × Set α ↦ M.IsSymmExchangeStep u.1 u.2 v.1 v.2)
    h₁.head_eq h₁.last_eq (fun i ↦ h₁.step i) h₂.head_eq h₂.last_eq (fun i ↦ h₂.step i)

/-- Swapping the two components at every index of a symmetric exchange sequence from `(A, B)` to
`(A', B')` yields a symmetric exchange sequence from `(B, A)` to `(B', A')`. -/
theorem IsSymmExchangeSeq.swap {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) :
    M.IsSymmExchangeSeq B A B' A' (fun i ↦ ((P i).2, (P i).1)) :=
  ⟨by dsimp only; rw [h.head_eq], by dsimp only; rw [h.last_eq], fun i ↦ (h.step i).swap⟩

private lemma IsSymmExchangeSeq.inter_and_union_eq_apply {q : ℕ}
    {P : Fin (q + 1) → Set α × Set α} (h : M.IsSymmExchangeSeq A B A' B' P)
    (k : Fin (q + 1)) : A ∩ B = (P k).1 ∩ (P k).2 ∧ A ∪ B = (P k).1 ∪ (P k).2 := by
  induction k using Fin.induction with
  | zero => rw [h.head_eq]; exact ⟨rfl, rfl⟩
  | succ i ih => exact ⟨ih.1.trans (h.step i).inter_eq, ih.2.trans (h.step i).union_eq⟩

/-- Every symmetric basis exchange sequence preserves the intersection `A ∩ B = A' ∩ B'`. -/
theorem IsSymmExchangeSeq.inter_eq {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : A ∩ B = A' ∩ B' := by
  have hk := h.inter_and_union_eq_apply (Fin.last q); rw [h.last_eq] at hk; exact hk.1

/-- Every symmetric basis exchange sequence preserves the union `A ∪ B = A' ∪ B'`. -/
theorem IsSymmExchangeSeq.union_eq {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : A ∪ B = A' ∪ B' := by
  have hk := h.inter_and_union_eq_apply (Fin.last q); rw [h.last_eq] at hk; exact hk.2

private lemma IsSymmExchangeSeq.finite_and_ncard_sdiff_le {q : ℕ}
    {P : Fin (q + 1) → Set α × Set α} (h : M.IsSymmExchangeSeq A B A' B' P) :
    (A \ A').Finite ∧ (A \ A').ncard ≤ q := by
  suffices hstep : ∀ k (hk : k ≤ q), (A \ (P ⟨k, Nat.lt_succ_of_le hk⟩).1).Finite ∧
      (A \ (P ⟨k, Nat.lt_succ_of_le hk⟩).1).ncard ≤ k by
    have hq := hstep q le_rfl
    rwa [show (⟨q, _⟩ : Fin (q + 1)) = Fin.last q from rfl, h.last_eq] at hq
  intro k; induction k with
  | zero =>
    intro hk; rw [show (⟨0, _⟩ : Fin (q + 1)) = 0 from rfl, h.head_eq, sdiff_self]
    exact ⟨finite_empty, by simp⟩
  | succ k ih =>
    intro hk; obtain ⟨ih_fin, ih_card⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨e, -, he_eq⟩ := (h.step ⟨k, hk⟩).exists_sdiff_eq_singleton
    have hsub : A \ (P ⟨k + 1, Nat.lt_succ_of_le hk⟩).1 ⊆
        (A \ (P ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).1) ∪ {e} := fun x hx ↦ by
      rw [← he_eq]; by_cases hxmid : x ∈ (P ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).1
      · exact Or.inr ⟨hxmid, hx.2⟩
      · exact Or.inl ⟨hx.1, hxmid⟩
    have hUfin := ih_fin.union (finite_singleton e)
    exact ⟨hUfin.subset hsub, (ncard_le_ncard hsub hUfin).trans
      ((ncard_union_le _ _).trans (by rw [ncard_singleton]; omega))⟩

/-- Every symmetric basis exchange sequence of length `q` moves only finitely many elements out
of `A`, i.e., `(A \ A').Finite`. -/
theorem IsSymmExchangeSeq.finite_sdiff {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : (A \ A').Finite := h.finite_and_ncard_sdiff_le.1

/-- Lower bound on the length of a symmetric basis exchange sequence: `(A \ A').ncard ≤ q`. -/
theorem IsSymmExchangeSeq.ncard_sdiff_le {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) : (A \ A').ncard ≤ q := h.finite_and_ncard_sdiff_le.2

end SymmExchangeSeq

/-! ### 3. Compatible Basis Pairs -/

section CompatibleBasePairs

variable {α : Type*} {M : Matroid α} {A B A' B' A'' B'' : Set α}

/-- Two pairs `(A, B)` and `(A', B')` of subsets of `α` are *compatible basis pairs* in `M` if all
four sets are bases of `M` and they share the same intersection and union:
`A ∩ B = A' ∩ B'` and `A ∪ B = A' ∪ B'`. -/
def CompatibleBasePairs (M : Matroid α) (A B A' B' : Set α) : Prop :=
  M.IsBase A ∧ M.IsBase B ∧ M.IsBase A' ∧ M.IsBase B' ∧ A ∩ B = A' ∩ B' ∧ A ∪ B = A' ∪ B'

/-- Unfolded definition of `Matroid.CompatibleBasePairs`. -/
lemma compatibleBasePairs_def (M : Matroid α) (A B A' B' : Set α) :
    M.CompatibleBasePairs A B A' B' = (M.IsBase A ∧ M.IsBase B ∧ M.IsBase A' ∧ M.IsBase B' ∧
      A ∩ B = A' ∩ B' ∧ A ∪ B = A' ∪ B') := rfl

/-- Logical characterization of `Matroid.CompatibleBasePairs`. -/
@[simp, grind =] lemma compatibleBasePairs_iff : M.CompatibleBasePairs A B A' B' ↔
    M.IsBase A ∧ M.IsBase B ∧ M.IsBase A' ∧ M.IsBase B' ∧
      A ∩ B = A' ∩ B' ∧ A ∪ B = A' ∪ B' := Iff.rfl

/-- Reflexivity of `Matroid.CompatibleBasePairs` on any pair of bases `(A, B)`. -/
lemma CompatibleBasePairs.refl (hA : M.IsBase A) (hB : M.IsBase B) :
    M.CompatibleBasePairs A B A B := ⟨hA, hB, hA, hB, rfl, rfl⟩

/-- Symmetry of `Matroid.CompatibleBasePairs`. -/
lemma CompatibleBasePairs.symm (h : M.CompatibleBasePairs A B A' B') :
    M.CompatibleBasePairs A' B' A B :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- Transitivity of `Matroid.CompatibleBasePairs`. -/
lemma CompatibleBasePairs.trans (h₁ : M.CompatibleBasePairs A B A' B')
    (h₂ : M.CompatibleBasePairs A' B' A'' B'') : M.CompatibleBasePairs A B A'' B'' :=
  ⟨h₁.1, h₁.2.1, h₂.2.2.1, h₂.2.2.2.1,
    h₁.2.2.2.2.1.trans h₂.2.2.2.2.1, h₁.2.2.2.2.2.trans h₂.2.2.2.2.2⟩

/-- Swapping left and right members in both pairs preserves `Matroid.CompatibleBasePairs`. -/
lemma CompatibleBasePairs.swap (h : M.CompatibleBasePairs A B A' B') :
    M.CompatibleBasePairs B A B' A' :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, by rw [inter_comm, h.2.2.2.2.1, inter_comm],
    by rw [union_comm, h.2.2.2.2.2, union_comm]⟩

/-- Any pair of bases `(A, B)` is compatible with `(B, A)`. -/
lemma CompatibleBasePairs.swap_right (hA : M.IsBase A) (hB : M.IsBase B) :
    M.CompatibleBasePairs A B B A := ⟨hA, hB, hB, hA, inter_comm A B, union_comm A B⟩

/-- Necessity of compatibility: any symmetric basis exchange sequence starting from bases `(A, B)`
produces compatible basis pairs `(A, B)` and `(A', B')`. -/
theorem IsSymmExchangeSeq.compatibleBasePairs {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : M.IsSymmExchangeSeq A B A' B' P) (hA : M.IsBase A) (hB : M.IsBase B) :
    M.CompatibleBasePairs A B A' B' := by
  have hlast := h.isBase_apply hA hB (Fin.last q); rw [h.last_eq] at hlast
  exact ⟨hA, hB, hlast.1, hlast.2, h.inter_eq, h.union_eq⟩

end CompatibleBasePairs

/-! ### 4. Symmetric Basis Exchange on `k`-Tuples and Compatible Basis Tuples -/

section TupleSymmExchange

variable {α : Type*} {M : Matroid α} {k : ℕ} {T₁ T₂ A B C : Fin k → Set α}

/-- A single *tuple symmetric basis exchange step* in `M` transforms a `k`-tuple `T₁` into `T₂`
by selecting two distinct coordinates `i ≠ j` and performing a `Matroid.IsSymmExchangeStep`
between `(T₁ i, T₁ j)` and `(T₂ i, T₂ j)` while leaving all other coordinates unchanged. -/
def IsTupleSymmExchangeStep (M : Matroid α) {k : ℕ} (T₁ T₂ : Fin k → Set α) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧
    M.IsSymmExchangeStep (T₁ i) (T₁ j) (T₂ i) (T₂ j) ∧ ∀ l : Fin k, l ≠ i → l ≠ j → T₂ l = T₁ l

/-- Unfolded definition of `Matroid.IsTupleSymmExchangeStep`. -/
lemma isTupleSymmExchangeStep_def (M : Matroid α) {k : ℕ} (T₁ T₂ : Fin k → Set α) :
    M.IsTupleSymmExchangeStep T₁ T₂ = (∃ i j : Fin k, i ≠ j ∧
      M.IsSymmExchangeStep (T₁ i) (T₁ j) (T₂ i) (T₂ j) ∧
        ∀ l : Fin k, l ≠ i → l ≠ j → T₂ l = T₁ l) := rfl

/-- Logical characterization of `Matroid.IsTupleSymmExchangeStep`. -/
@[simp, grind =] lemma isTupleSymmExchangeStep_iff : M.IsTupleSymmExchangeStep T₁ T₂ ↔
    ∃ i j : Fin k, i ≠ j ∧ M.IsSymmExchangeStep (T₁ i) (T₁ j) (T₂ i) (T₂ j) ∧
      ∀ l : Fin k, l ≠ i → l ≠ j → T₂ l = T₁ l := Iff.rfl

/-- Every coordinate of the target tuple of a tuple symmetric exchange step starting from bases
is a base of `M`. -/
lemma IsTupleSymmExchangeStep.isBase_apply (h : M.IsTupleSymmExchangeStep T₁ T₂)
    (hT₁ : ∀ l : Fin k, M.IsBase (T₁ l)) (l : Fin k) : M.IsBase (T₂ l) := by
  obtain ⟨i, j, -, hstep, hother⟩ := h
  by_cases hli : l = i
  · exact hli ▸ hstep.isBase_left
  · by_cases hlj : l = j
    · exact hlj ▸ hstep.isBase_right
    · rw [hother l hli hlj]; exact hT₁ l

private lemma ncard_mem_eq_sum_ite (T : Fin k → Set α) (x : α) :
    letI := Classical.decPred (fun l : Fin k ↦ x ∈ T l)
    {l : Fin k | x ∈ T l}.ncard = ∑ l : Fin k, if x ∈ T l then 1 else 0 := by
  classical
  rw [ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]

/-- A tuple symmetric basis exchange step preserves the multiplicity of every element `x : α`
across the `k` coordinates. -/
theorem IsTupleSymmExchangeStep.ncard_mem_eq (h : M.IsTupleSymmExchangeStep T₁ T₂) (x : α) :
    {l : Fin k | x ∈ T₁ l}.ncard = {l : Fin k | x ∈ T₂ l}.ncard := by
  classical
  obtain ⟨i, j, hij, hstep, hother⟩ := h
  have hinter := Set.ext_iff.mp hstep.inter_eq x; have hunion := Set.ext_iff.mp hstep.union_eq x
  simp only [mem_inter_iff, mem_union] at hinter hunion
  rw [ncard_mem_eq_sum_ite, ncard_mem_eq_sum_ite,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, (if x ∈ T₁ l then 1 else 0) =
      ∑ l ∈ (Finset.univ.erase i).erase j, (if x ∈ T₂ l then 1 else 0) :=
    Finset.sum_congr rfl fun l hl ↦ by
      rw [hother l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
        (Finset.ne_of_mem_erase hl)]
  rw [hrest]
  by_cases h1 : x ∈ T₁ i <;> by_cases h2 : x ∈ T₁ j <;>
    by_cases h3 : x ∈ T₂ i <;> by_cases h4 : x ∈ T₂ j <;> simp_all

/-- Time-reversal symmetry of `Matroid.IsTupleSymmExchangeStep` when starting from a tuple of
bases. -/
theorem IsTupleSymmExchangeStep.symm (h : M.IsTupleSymmExchangeStep T₁ T₂)
    (hT₁ : ∀ l : Fin k, M.IsBase (T₁ l)) : M.IsTupleSymmExchangeStep T₂ T₁ :=
  let ⟨i, j, hij, hstep, hother⟩ := h
  ⟨i, j, hij, hstep.symm (hT₁ i) (hT₁ j), fun l hli hlj ↦ (hother l hli hlj).symm⟩

/-- Reindexing both tuples by a coordinate permutation `σ : Equiv.Perm (Fin k)` preserves
`Matroid.IsTupleSymmExchangeStep`. -/
theorem IsTupleSymmExchangeStep.comp_perm (h : M.IsTupleSymmExchangeStep T₁ T₂)
    (σ : Equiv.Perm (Fin k)) : M.IsTupleSymmExchangeStep (T₁ ∘ σ) (T₂ ∘ σ) := by
  obtain ⟨i, j, hij, hstep, hother⟩ := h
  refine ⟨σ.symm i, σ.symm j, fun heq ↦ hij (σ.symm.injective heq), ?_, fun l hli hlj ↦ ?_⟩
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hstep
  · exact hother (σ l) (fun h1 ↦ hli (σ.symm_apply_eq.mpr h1.symm).symm)
      (fun h2 ↦ hlj (σ.symm_apply_eq.mpr h2.symm).symm)

/-- At `k = 2`, `Matroid.IsTupleSymmExchangeStep` agrees with `Matroid.IsSymmExchangeStep`. -/
theorem isTupleSymmExchangeStep_pair_iff {A₁ B₁ A₂ B₂ : Set α} :
    M.IsTupleSymmExchangeStep ![A₁, B₁] ![A₂, B₂] ↔ M.IsSymmExchangeStep A₁ B₁ A₂ B₂ :=
  ⟨fun ⟨i, j, hij, hstep, _⟩ ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hstep | exact hstep.swap,
   fun hstep ↦ ⟨0, 1, by decide, hstep, fun l hl0 hl1 ↦ by fin_cases l <;> simp_all⟩⟩

/-- A finite *tuple symmetric basis exchange sequence* of length `q` from `A` to `B` is a path
`P : Fin (q + 1) → Fin k → Set α` starting at `A`, ending at `B`, and taking a
`Matroid.IsTupleSymmExchangeStep` at every index `m : Fin q`. -/
def IsTupleSymmExchangeSeq (M : Matroid α) {k : ℕ} (A B : Fin k → Set α) {q : ℕ}
    (P : Fin (q + 1) → Fin k → Set α) : Prop :=
  P 0 = A ∧ P (Fin.last q) = B ∧ ∀ m : Fin q, M.IsTupleSymmExchangeStep (P m.castSucc) (P m.succ)

/-- Unfolded definition of `Matroid.IsTupleSymmExchangeSeq`. -/
lemma isTupleSymmExchangeSeq_def (M : Matroid α) {k : ℕ} (A B : Fin k → Set α) {q : ℕ}
    (P : Fin (q + 1) → Fin k → Set α) : M.IsTupleSymmExchangeSeq A B P =
      (P 0 = A ∧ P (Fin.last q) = B ∧
        ∀ m : Fin q, M.IsTupleSymmExchangeStep (P m.castSucc) (P m.succ)) := rfl

/-- Logical characterization of `Matroid.IsTupleSymmExchangeSeq`. -/
@[simp, grind =] lemma isTupleSymmExchangeSeq_iff {q : ℕ} {P : Fin (q + 1) → Fin k → Set α} :
    M.IsTupleSymmExchangeSeq A B P ↔ P 0 = A ∧ P (Fin.last q) = B ∧
      ∀ m : Fin q, M.IsTupleSymmExchangeStep (P m.castSucc) (P m.succ) := Iff.rfl

/-- Initial tuple of a tuple symmetric basis exchange sequence. -/
lemma IsTupleSymmExchangeSeq.head_eq {q : ℕ} {P : Fin (q + 1) → Fin k → Set α}
    (h : M.IsTupleSymmExchangeSeq A B P) : P 0 = A := h.1

/-- Terminal tuple of a tuple symmetric basis exchange sequence. -/
lemma IsTupleSymmExchangeSeq.last_eq {q : ℕ} {P : Fin (q + 1) → Fin k → Set α}
    (h : M.IsTupleSymmExchangeSeq A B P) : P (Fin.last q) = B := h.2.1

/-- Single transition of a tuple symmetric basis exchange sequence at index `m : Fin q`. -/
lemma IsTupleSymmExchangeSeq.step {q : ℕ} {P : Fin (q + 1) → Fin k → Set α}
    (h : M.IsTupleSymmExchangeSeq A B P) (m : Fin q) :
    M.IsTupleSymmExchangeStep (P m.castSucc) (P m.succ) := h.2.2 m

/-- Zero-step reflexivity witness for `Matroid.IsTupleSymmExchangeSeq`. -/
lemma IsTupleSymmExchangeSeq.refl (M : Matroid α) (A : Fin k → Set α) :
    M.IsTupleSymmExchangeSeq A A (fun _ : Fin 1 ↦ A) := ⟨rfl, rfl, fun m ↦ Fin.elim0 m⟩

/-- One-step tuple symmetric exchange sequence from a single `Matroid.IsTupleSymmExchangeStep`. -/
lemma IsTupleSymmExchangeSeq.of_step (h : M.IsTupleSymmExchangeStep A B) :
    M.IsTupleSymmExchangeSeq A B ![A, B] := ⟨rfl, rfl, fun m ↦ by fin_cases m; exact h⟩

/-- Every tuple along a tuple symmetric exchange sequence starting from bases consists of bases
of `M`. -/
theorem IsTupleSymmExchangeSeq.isBase_apply {q : ℕ} {P : Fin (q + 1) → Fin k → Set α}
    (h : M.IsTupleSymmExchangeSeq A B P) (hA : ∀ i : Fin k, M.IsBase (A i))
    (m : Fin (q + 1)) (l : Fin k) : M.IsBase (P m l) := by
  revert l; induction m using Fin.induction with
  | zero => intro l; rw [h.head_eq]; exact hA l
  | succ i ih => exact (h.step i).isBase_apply ih

/-- Reversing a tuple symmetric exchange sequence starting from bases yields a valid sequence
from `B` to `A` of the same length. -/
theorem IsTupleSymmExchangeSeq.symm {q : ℕ} {P : Fin (q + 1) → Fin k → Set α}
    (h : M.IsTupleSymmExchangeSeq A B P) (hA : ∀ i : Fin k, M.IsBase (A i)) :
    M.IsTupleSymmExchangeSeq B A (P ∘ Fin.rev) := by
  refine ⟨by simp [h.last_eq], by simp [h.head_eq], fun m ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [show m.castSucc.rev = m.rev.succ by ext; simp; omega,
    show m.succ.rev = m.rev.castSucc by ext; simp]
  exact (h.step m.rev).symm (h.isBase_apply hA m.rev.castSucc)

/-- Concatenation of two tuple symmetric exchange sequences `P₁` and `P₂` into a length-`(q₁ + q₂)`
sequence. -/
def tupleSymmExchangeSeqAppend {q₁ q₂ : ℕ} (P₁ : Fin (q₁ + 1) → Fin k → Set α)
    (P₂ : Fin (q₂ + 1) → Fin k → Set α) : Fin (q₁ + q₂ + 1) → Fin k → Set α :=
  fun m ↦ if hm : m.1 < q₁ then P₁ ⟨m.1, Nat.lt_succ_of_lt hm⟩ else P₂ ⟨m.1 - q₁, by omega⟩

/-- Unfolded definition of `Matroid.tupleSymmExchangeSeqAppend`. -/
lemma tupleSymmExchangeSeqAppend_def {q₁ q₂ : ℕ} (P₁ : Fin (q₁ + 1) → Fin k → Set α)
    (P₂ : Fin (q₂ + 1) → Fin k → Set α) :
    tupleSymmExchangeSeqAppend P₁ P₂ = fun m ↦ if hm : m.1 < q₁ then
      P₁ ⟨m.1, Nat.lt_succ_of_lt hm⟩ else P₂ ⟨m.1 - q₁, by omega⟩ := rfl

/-- Concatenation of compatible tuple symmetric basis exchange sequences yields a sequence of
length `q₁ + q₂`. -/
theorem IsTupleSymmExchangeSeq.trans {q₁ q₂ : ℕ} {P₁ : Fin (q₁ + 1) → Fin k → Set α}
    {P₂ : Fin (q₂ + 1) → Fin k → Set α} (h₁ : M.IsTupleSymmExchangeSeq A B P₁)
    (h₂ : M.IsTupleSymmExchangeSeq B C P₂) :
    M.IsTupleSymmExchangeSeq A C (tupleSymmExchangeSeqAppend P₁ P₂) :=
  seqAppend_path (R := M.IsTupleSymmExchangeStep)
    h₁.head_eq h₁.last_eq h₁.step h₂.head_eq h₂.last_eq h₂.step

/-- Reindexing every state of a tuple symmetric exchange sequence by a permutation
`σ : Equiv.Perm (Fin k)` yields a valid sequence from `A ∘ σ` to `B ∘ σ`. -/
theorem IsTupleSymmExchangeSeq.comp_perm {q : ℕ} {P : Fin (q + 1) → Fin k → Set α}
    (h : M.IsTupleSymmExchangeSeq A B P) (σ : Equiv.Perm (Fin k)) :
    M.IsTupleSymmExchangeSeq (A ∘ σ) (B ∘ σ) (fun m ↦ P m ∘ σ) :=
  ⟨by dsimp only; rw [h.head_eq], by dsimp only; rw [h.last_eq], fun m ↦ (h.step m).comp_perm σ⟩

/-- Every tuple symmetric basis exchange sequence preserves element multiplicities across
coordinates. -/
theorem IsTupleSymmExchangeSeq.ncard_mem_eq {q : ℕ} {P : Fin (q + 1) → Fin k → Set α}
    (h : M.IsTupleSymmExchangeSeq A B P) (x : α) :
    {i : Fin k | x ∈ A i}.ncard = {i : Fin k | x ∈ B i}.ncard := by
  suffices hinv : ∀ m : Fin (q + 1),
      {i : Fin k | x ∈ A i}.ncard = {i : Fin k | x ∈ P m i}.ncard by
    simpa only [h.last_eq] using hinv (Fin.last q)
  intro m; induction m using Fin.induction with
  | zero => rw [h.head_eq]
  | succ i ih => exact ih.trans ((h.step i).ncard_mem_eq x)

/-- Lifting a pair symmetric basis exchange sequence to a `2`-tuple sequence. -/
theorem IsSymmExchangeSeq.toTuple {A₁ B₁ A₂ B₂ : Set α} {q : ℕ}
    {P : Fin (q + 1) → Set α × Set α} (h : M.IsSymmExchangeSeq A₁ B₁ A₂ B₂ P) :
    M.IsTupleSymmExchangeSeq ![A₁, B₁] ![A₂, B₂] (fun m ↦ ![(P m).1, (P m).2]) :=
  ⟨by dsimp only; rw [h.head_eq], by dsimp only; rw [h.last_eq],
    fun m ↦ isTupleSymmExchangeStep_pair_iff.mpr (h.step m)⟩

/-- Projecting a `2`-tuple symmetric basis exchange sequence to a pair sequence. -/
theorem IsTupleSymmExchangeSeq.toPair {A B : Fin 2 → Set α} {q : ℕ}
    {P : Fin (q + 1) → Fin 2 → Set α} (h : M.IsTupleSymmExchangeSeq A B P) :
    M.IsSymmExchangeSeq (A 0) (A 1) (B 0) (B 1) (fun m ↦ (P m 0, P m 1)) := by
  refine ⟨by dsimp only; rw [h.head_eq], by dsimp only; rw [h.last_eq], fun m ↦ ?_⟩
  have hst := h.step m
  rw [show P m.castSucc = ![P m.castSucc 0, P m.castSucc 1] by ext i; fin_cases i <;> rfl,
    show P m.succ = ![P m.succ 0, P m.succ 1] by ext i; fin_cases i <;> rfl] at hst
  exact isTupleSymmExchangeStep_pair_iff.mp hst

/-- Two `k`-tuples `A, B : Fin k → Set α` are *compatible basis tuples* in `M` if every coordinate
is a base of `M` and every element `x : α` occurs in the same number of coordinates of `A` as of
`B` (i.e., `A` and `B` have the same multiset union). -/
def CompatibleBaseTuples (M : Matroid α) {k : ℕ} (A B : Fin k → Set α) : Prop :=
  (∀ i : Fin k, M.IsBase (A i)) ∧ (∀ i : Fin k, M.IsBase (B i)) ∧
    ∀ x : α, {i : Fin k | x ∈ A i}.ncard = {i : Fin k | x ∈ B i}.ncard

/-- Unfolded definition of `Matroid.CompatibleBaseTuples`. -/
lemma compatibleBaseTuples_def (M : Matroid α) {k : ℕ} (A B : Fin k → Set α) :
    M.CompatibleBaseTuples A B = ((∀ i : Fin k, M.IsBase (A i)) ∧ (∀ i : Fin k, M.IsBase (B i)) ∧
      ∀ x : α, {i : Fin k | x ∈ A i}.ncard = {i : Fin k | x ∈ B i}.ncard) := rfl

/-- Logical characterization of `Matroid.CompatibleBaseTuples`. -/
@[simp, grind =] lemma compatibleBaseTuples_iff : M.CompatibleBaseTuples A B ↔
    (∀ i : Fin k, M.IsBase (A i)) ∧ (∀ i : Fin k, M.IsBase (B i)) ∧
      ∀ x : α, {i : Fin k | x ∈ A i}.ncard = {i : Fin k | x ∈ B i}.ncard := Iff.rfl

/-- Reflexivity of `Matroid.CompatibleBaseTuples` on any `k`-tuple of bases. -/
lemma CompatibleBaseTuples.refl (hA : ∀ i : Fin k, M.IsBase (A i)) :
    M.CompatibleBaseTuples A A := ⟨hA, hA, fun _ ↦ rfl⟩

/-- Symmetry of `Matroid.CompatibleBaseTuples`. -/
lemma CompatibleBaseTuples.symm (h : M.CompatibleBaseTuples A B) :
    M.CompatibleBaseTuples B A := ⟨h.2.1, h.1, fun x ↦ (h.2.2 x).symm⟩

/-- Transitivity of `Matroid.CompatibleBaseTuples`. -/
lemma CompatibleBaseTuples.trans (h₁ : M.CompatibleBaseTuples A B)
    (h₂ : M.CompatibleBaseTuples B C) : M.CompatibleBaseTuples A C :=
  ⟨h₁.1, h₂.2.1, fun x ↦ (h₁.2.2 x).trans (h₂.2.2 x)⟩

private lemma ncard_mem_comp_perm (T : Fin k → Set α) (σ : Equiv.Perm (Fin k)) (x : α) :
    {i : Fin k | x ∈ T (σ i)}.ncard = {i : Fin k | x ∈ T i}.ncard := by
  have himg : σ '' {i : Fin k | x ∈ T (σ i)} = {i : Fin k | x ∈ T i} := by
    ext i; simp [Equiv.image_eq_preimage_symm]
  rw [← himg, ncard_image_of_injective _ σ.injective]

/-- Permuting the right tuple preserves `Matroid.CompatibleBaseTuples`. -/
lemma CompatibleBaseTuples.comp_perm_right (h : M.CompatibleBaseTuples A B)
    (σ : Equiv.Perm (Fin k)) : M.CompatibleBaseTuples A (B ∘ σ) :=
  ⟨h.1, fun i ↦ h.2.1 (σ i), fun x ↦ (h.2.2 x).trans (ncard_mem_comp_perm B σ x).symm⟩

/-- Permuting the left tuple preserves `Matroid.CompatibleBaseTuples`. -/
lemma CompatibleBaseTuples.comp_perm_left (h : M.CompatibleBaseTuples A B)
    (σ : Equiv.Perm (Fin k)) : M.CompatibleBaseTuples (A ∘ σ) B := (h.symm.comp_perm_right σ).symm

/-- At `k = 2`, `Matroid.CompatibleBaseTuples` agrees with `Matroid.CompatibleBasePairs`. -/
theorem compatibleBaseTuples_pair_iff {A₁ B₁ A₂ B₂ : Set α} :
    M.CompatibleBaseTuples ![A₁, B₁] ![A₂, B₂] ↔ M.CompatibleBasePairs A₁ B₁ A₂ B₂ := by
  classical
  have hpair : ∀ (X Y : Set α) (x : α), {i : Fin 2 | x ∈ ![X, Y] i}.ncard =
      (if x ∈ X then 1 else 0) + (if x ∈ Y then 1 else 0) := fun X Y x ↦ by
    rw [ncard_mem_eq_sum_ite, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide)]; rfl
  constructor
  · rintro ⟨h1, h2, hcard⟩
    refine ⟨h1 0, h1 1, h2 0, h2 1, ?_, ?_⟩ <;> (
      ext x; have hx := hcard x; rw [hpair, hpair] at hx
      by_cases hA₁ : x ∈ A₁ <;> by_cases hB₁ : x ∈ B₁ <;>
        by_cases hA₂ : x ∈ A₂ <;> by_cases hB₂ : x ∈ B₂ <;> simp_all)
  · rintro ⟨hA₁, hB₁, hA₂, hB₂, hinter, hunion⟩
    refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
      fun x ↦ ?_⟩
    rw [hpair, hpair]; have hi := Set.ext_iff.mp hinter x; have hu := Set.ext_iff.mp hunion x
    simp only [mem_inter_iff, mem_union] at hi hu
    by_cases hxA₁ : x ∈ A₁ <;> by_cases hxB₁ : x ∈ B₁ <;>
      by_cases hxA₂ : x ∈ A₂ <;> by_cases hxB₂ : x ∈ B₂ <;> simp_all

/-- Necessity of compatibility: any tuple symmetric basis exchange sequence starting from a tuple
of bases `A` produces compatible basis tuples `A` and `B`. -/
theorem IsTupleSymmExchangeSeq.compatibleBaseTuples {q : ℕ} {P : Fin (q + 1) → Fin k → Set α}
    (h : M.IsTupleSymmExchangeSeq A B P) (hA : ∀ i : Fin k, M.IsBase (A i)) :
    M.CompatibleBaseTuples A B := by
  refine ⟨hA, fun i ↦ ?_, h.ncard_mem_eq⟩
  have hlast := h.isBase_apply hA (Fin.last q) i; rwa [h.last_eq] at hlast

end TupleSymmExchange

/-! ### 5. Canonical Open Conjecture `Prop`s: Gabow, White, and Hamidoune Conjectures -/

section OpenConjectures

universe u

variable {α : Type*} {M : Matroid α}

/-- **Gabow's symmetric basis exchange conjecture** on a matroid `M` (Gabow 1976): whenever `M`
has finite rank and `A, B` are disjoint bases of `M`, there exists an `M.rank`-step symmetric
basis exchange sequence transforming `(A, B)` into `(B, A)`. -/
def GabowConjectureOn (M : Matroid α) : Prop :=
  M.RankFinite → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
    ∃ P : Fin (M.rank + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P

/-- Unfolded definition of `Matroid.GabowConjectureOn`. -/
lemma gabowConjectureOn_def (M : Matroid α) : M.GabowConjectureOn =
    (M.RankFinite → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
      ∃ P : Fin (M.rank + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P) := rfl

/-- Logical characterization of `Matroid.GabowConjectureOn`. -/
@[grind =] lemma gabowConjectureOn_iff (M : Matroid α) : M.GabowConjectureOn ↔
    (M.RankFinite → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
      ∃ P : Fin (M.rank + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P) := Iff.rfl

/-- **Gabow's symmetric basis exchange conjecture** at rank `r : ℕ` on `M`. -/
def GabowConjectureFor (M : Matroid α) (r : ℕ) : Prop :=
  M.RankFinite → M.rank = r → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
    ∃ P : Fin (r + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P

/-- Unfolded definition of `Matroid.GabowConjectureFor`. -/
lemma gabowConjectureFor_def (M : Matroid α) (r : ℕ) : M.GabowConjectureFor r =
    (M.RankFinite → M.rank = r → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
      ∃ P : Fin (r + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P) := rfl

/-- Logical characterization of `Matroid.GabowConjectureFor`. -/
@[grind =] lemma gabowConjectureFor_iff (M : Matroid α) (r : ℕ) : M.GabowConjectureFor r ↔
    (M.RankFinite → M.rank = r → ∀ A B : Set α, M.IsBase A → M.IsBase B → Disjoint A B →
      ∃ P : Fin (r + 1) → Set α × Set α, M.IsSymmExchangeSeq A B B A P) := Iff.rfl

/-- Specializing `Matroid.GabowConjectureOn` to rank `r`. -/
lemma GabowConjectureOn.gabowConjectureFor {r : ℕ} (h : M.GabowConjectureOn) :
    M.GabowConjectureFor r :=
  fun hfin hr A B hA hB hdisj ↦ by subst hr; exact h hfin A B hA hB hdisj

/-- `Matroid.GabowConjectureOn` holds iff `Matroid.GabowConjectureFor r` holds for all `r : ℕ`. -/
theorem gabowConjectureOn_iff_forall_gabowConjectureFor (M : Matroid α) :
    M.GabowConjectureOn ↔ ∀ r : ℕ, M.GabowConjectureFor r :=
  ⟨fun h _ ↦ h.gabowConjectureFor, fun h hfin A B hA hB hdisj ↦ h M.rank hfin rfl A B hA hB hdisj⟩

/-- **Global Gabow symmetric basis exchange conjecture** in universe `u` (Gabow 1976). -/
def GabowConjecture : Prop := ∀ (α : Type u) (M : Matroid α), M.GabowConjectureOn

/-- Unfolded definition of `Matroid.GabowConjecture`. -/
lemma gabowConjecture_def :
    GabowConjecture.{u} = ∀ (α : Type u) (M : Matroid α), M.GabowConjectureOn := rfl

/-- Logical characterization of `Matroid.GabowConjecture`. -/
@[grind =] lemma gabowConjecture_iff :
    GabowConjecture.{u} ↔ ∀ (α : Type u) (M : Matroid α), M.GabowConjectureOn := Iff.rfl

/-- **White's compatible basis exchange conjecture** on a matroid `M` (White 1980): whenever `M`
has finite rank and `k : ℕ`, any two compatible `k`-tuples of bases `A` and `B` of `M` can be
connected (up to a permutation of `B`) by a finite sequence of single-element symmetric basis
exchanges between pairs of coordinates. Equivalently, the toric ideal of `M` is generated by
quadratic symmetric-exchange binomials. -/
def WhiteConjectureOn (M : Matroid α) : Prop :=
  M.RankFinite → ∀ (k : ℕ) (A B : Fin k → Set α), M.CompatibleBaseTuples A B →
    ∃ (σ : Equiv.Perm (Fin k)) (q : ℕ) (P : Fin (q + 1) → Fin k → Set α),
      M.IsTupleSymmExchangeSeq A (B ∘ σ) P

/-- Unfolded definition of `Matroid.WhiteConjectureOn`. -/
lemma whiteConjectureOn_def (M : Matroid α) : M.WhiteConjectureOn =
    (M.RankFinite → ∀ (k : ℕ) (A B : Fin k → Set α), M.CompatibleBaseTuples A B →
      ∃ (σ : Equiv.Perm (Fin k)) (q : ℕ) (P : Fin (q + 1) → Fin k → Set α),
        M.IsTupleSymmExchangeSeq A (B ∘ σ) P) := rfl

/-- Logical characterization of `Matroid.WhiteConjectureOn`. -/
@[grind =] lemma whiteConjectureOn_iff (M : Matroid α) : M.WhiteConjectureOn ↔
    (M.RankFinite → ∀ (k : ℕ) (A B : Fin k → Set α), M.CompatibleBaseTuples A B →
      ∃ (σ : Equiv.Perm (Fin k)) (q : ℕ) (P : Fin (q + 1) → Fin k → Set α),
        M.IsTupleSymmExchangeSeq A (B ∘ σ) P) := Iff.rfl

/-- **White's compatible basis exchange conjecture** at rank `r : ℕ` on `M` (White 1980). -/
def WhiteConjectureFor (M : Matroid α) (r : ℕ) : Prop :=
  M.RankFinite → M.rank = r → ∀ (k : ℕ) (A B : Fin k → Set α), M.CompatibleBaseTuples A B →
    ∃ (σ : Equiv.Perm (Fin k)) (q : ℕ) (P : Fin (q + 1) → Fin k → Set α),
      M.IsTupleSymmExchangeSeq A (B ∘ σ) P

/-- Unfolded definition of `Matroid.WhiteConjectureFor`. -/
lemma whiteConjectureFor_def (M : Matroid α) (r : ℕ) : M.WhiteConjectureFor r =
    (M.RankFinite → M.rank = r → ∀ (k : ℕ) (A B : Fin k → Set α), M.CompatibleBaseTuples A B →
      ∃ (σ : Equiv.Perm (Fin k)) (q : ℕ) (P : Fin (q + 1) → Fin k → Set α),
        M.IsTupleSymmExchangeSeq A (B ∘ σ) P) := rfl

/-- Logical characterization of `Matroid.WhiteConjectureFor`. -/
@[grind =] lemma whiteConjectureFor_iff (M : Matroid α) (r : ℕ) : M.WhiteConjectureFor r ↔
    (M.RankFinite → M.rank = r → ∀ (k : ℕ) (A B : Fin k → Set α), M.CompatibleBaseTuples A B →
      ∃ (σ : Equiv.Perm (Fin k)) (q : ℕ) (P : Fin (q + 1) → Fin k → Set α),
        M.IsTupleSymmExchangeSeq A (B ∘ σ) P) := Iff.rfl

/-- Specializing `Matroid.WhiteConjectureOn` to rank `r`. -/
lemma WhiteConjectureOn.whiteConjectureFor {r : ℕ} (h : M.WhiteConjectureOn) :
    M.WhiteConjectureFor r := fun hfin hr k A B hcomp ↦ by subst hr; exact h hfin k A B hcomp

/-- `Matroid.WhiteConjectureOn` holds iff `Matroid.WhiteConjectureFor r` holds for all `r : ℕ`. -/
theorem whiteConjectureOn_iff_forall_whiteConjectureFor (M : Matroid α) :
    M.WhiteConjectureOn ↔ ∀ r : ℕ, M.WhiteConjectureFor r :=
  ⟨fun h _ ↦ h.whiteConjectureFor, fun h hfin k A B hcomp ↦ h M.rank hfin rfl k A B hcomp⟩

/-- **White's compatible basis exchange conjecture** restricted to a fixed tuple length `k : ℕ`
on `M` (degree-`k` case of White 1980). -/
def WhiteConjectureTuple (M : Matroid α) (k : ℕ) : Prop :=
  M.RankFinite → ∀ A B : Fin k → Set α, M.CompatibleBaseTuples A B →
    ∃ (σ : Equiv.Perm (Fin k)) (q : ℕ) (P : Fin (q + 1) → Fin k → Set α),
      M.IsTupleSymmExchangeSeq A (B ∘ σ) P

/-- Unfolded definition of `Matroid.WhiteConjectureTuple`. -/
lemma whiteConjectureTuple_def (M : Matroid α) (k : ℕ) : M.WhiteConjectureTuple k =
    (M.RankFinite → ∀ A B : Fin k → Set α, M.CompatibleBaseTuples A B →
      ∃ (σ : Equiv.Perm (Fin k)) (q : ℕ) (P : Fin (q + 1) → Fin k → Set α),
        M.IsTupleSymmExchangeSeq A (B ∘ σ) P) := rfl

/-- Logical characterization of `Matroid.WhiteConjectureTuple`. -/
@[grind =] lemma whiteConjectureTuple_iff (M : Matroid α) (k : ℕ) : M.WhiteConjectureTuple k ↔
    (M.RankFinite → ∀ A B : Fin k → Set α, M.CompatibleBaseTuples A B →
      ∃ (σ : Equiv.Perm (Fin k)) (q : ℕ) (P : Fin (q + 1) → Fin k → Set α),
        M.IsTupleSymmExchangeSeq A (B ∘ σ) P) := Iff.rfl

/-- Specializing `Matroid.WhiteConjectureOn` to `k`-tuples. -/
lemma WhiteConjectureOn.whiteConjectureTuple {k : ℕ} (h : M.WhiteConjectureOn) :
    M.WhiteConjectureTuple k := fun hfin A B hcomp ↦ h hfin k A B hcomp

/-- `Matroid.WhiteConjectureOn` holds iff `Matroid.WhiteConjectureTuple k` holds for all
`k : ℕ`. -/
theorem whiteConjectureOn_iff_forall_whiteConjectureTuple (M : Matroid α) :
    M.WhiteConjectureOn ↔ ∀ k : ℕ, M.WhiteConjectureTuple k :=
  ⟨fun h _ ↦ h.whiteConjectureTuple, fun h hfin k A B hcomp ↦ h k hfin A B hcomp⟩

/-- **Global White compatible basis exchange conjecture** in universe `u` (White 1980). -/
def WhiteConjecture : Prop := ∀ (α : Type u) (M : Matroid α), M.WhiteConjectureOn

/-- Unfolded definition of `Matroid.WhiteConjecture`. -/
lemma whiteConjecture_def :
    WhiteConjecture.{u} = ∀ (α : Type u) (M : Matroid α), M.WhiteConjectureOn := rfl

/-- Logical characterization of `Matroid.WhiteConjecture`. -/
@[grind =] lemma whiteConjecture_iff :
    WhiteConjecture.{u} ↔ ∀ (α : Type u) (M : Matroid α), M.WhiteConjectureOn := Iff.rfl

/-- **Hamidoune's bounded symmetric basis exchange conjecture** on a matroid `M` (recorded in
Cordovil–Moreira 1993): whenever `M` has finite rank, any two compatible basis pairs `(A, B)` and
`(A', B')` are connected by a symmetric basis exchange sequence of length at most `M.rank`. -/
def HamidouneConjectureOn (M : Matroid α) : Prop :=
  M.RankFinite → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
    ∃ (q : ℕ), q ≤ M.rank ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P

/-- Unfolded definition of `Matroid.HamidouneConjectureOn`. -/
lemma hamidouneConjectureOn_def (M : Matroid α) : M.HamidouneConjectureOn =
    (M.RankFinite → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
      ∃ (q : ℕ), q ≤ M.rank ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P) :=
  rfl

/-- Logical characterization of `Matroid.HamidouneConjectureOn`. -/
@[grind =] lemma hamidouneConjectureOn_iff (M : Matroid α) : M.HamidouneConjectureOn ↔
    (M.RankFinite → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
      ∃ (q : ℕ), q ≤ M.rank ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P) :=
  Iff.rfl

/-- **Hamidoune's bounded symmetric basis exchange conjecture** at rank `r : ℕ` on `M`. -/
def HamidouneConjectureFor (M : Matroid α) (r : ℕ) : Prop :=
  M.RankFinite → M.rank = r → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
    ∃ (q : ℕ), q ≤ r ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P

/-- Unfolded definition of `Matroid.HamidouneConjectureFor`. -/
lemma hamidouneConjectureFor_def (M : Matroid α) (r : ℕ) : M.HamidouneConjectureFor r =
    (M.RankFinite → M.rank = r → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
      ∃ (q : ℕ), q ≤ r ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P) := rfl

/-- Logical characterization of `Matroid.HamidouneConjectureFor`. -/
@[grind =] lemma hamidouneConjectureFor_iff (M : Matroid α) (r : ℕ) : M.HamidouneConjectureFor r ↔
    (M.RankFinite → M.rank = r → ∀ A B A' B' : Set α, M.CompatibleBasePairs A B A' B' →
      ∃ (q : ℕ), q ≤ r ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P) :=
  Iff.rfl

/-- Specializing `Matroid.HamidouneConjectureOn` to rank `r`. -/
lemma HamidouneConjectureOn.hamidouneConjectureFor {r : ℕ} (h : M.HamidouneConjectureOn) :
    M.HamidouneConjectureFor r :=
  fun hfin hr A B A' B' hcomp ↦ by subst hr; exact h hfin A B A' B' hcomp

/-- `Matroid.HamidouneConjectureOn` holds iff `Matroid.HamidouneConjectureFor r` holds for all
`r : ℕ`. -/
theorem hamidouneConjectureOn_iff_forall_hamidouneConjectureFor (M : Matroid α) :
    M.HamidouneConjectureOn ↔ ∀ r : ℕ, M.HamidouneConjectureFor r :=
  ⟨fun h _ ↦ h.hamidouneConjectureFor,
    fun h hfin A B A' B' hcomp ↦ h M.rank hfin rfl A B A' B' hcomp⟩

/-- **Global Hamidoune bounded symmetric basis exchange conjecture** in universe `u`
(Cordovil–Moreira 1993). -/
def HamidouneConjecture : Prop := ∀ (α : Type u) (M : Matroid α), M.HamidouneConjectureOn

/-- Unfolded definition of `Matroid.HamidouneConjecture`. -/
lemma hamidouneConjecture_def :
    HamidouneConjecture.{u} = ∀ (α : Type u) (M : Matroid α), M.HamidouneConjectureOn := rfl

/-- Logical characterization of `Matroid.HamidouneConjecture`. -/
@[grind =] lemma hamidouneConjecture_iff :
    HamidouneConjecture.{u} ↔ ∀ (α : Type u) (M : Matroid α), M.HamidouneConjectureOn := Iff.rfl

end OpenConjectures

/-! ### 6. Implications Between Hamidoune, White, and Gabow Conjectures -/

section Implications

universe u

variable {α : Type*} {M : Matroid α}

/-- Hamidoune's pair conjecture on `M` implies the `k = 2` case of White's conjecture on `M`
(compatible basis pairs are connected by a finite symmetric exchange sequence). -/
theorem HamidouneConjectureOn.whiteConjectureTuple_two (h : M.HamidouneConjectureOn) :
    M.WhiteConjectureTuple 2 := fun hfin A B hcomp ↦ by
  rw [show A = ![A 0, A 1] by ext i; fin_cases i <;> rfl,
    show B = ![B 0, B 1] by ext i; fin_cases i <;> rfl] at hcomp ⊢
  obtain ⟨q, -, P, hP⟩ := h hfin (A 0) (A 1) (B 0) (B 1) (compatibleBaseTuples_pair_iff.mp hcomp)
  exact ⟨1, q, _, hP.toTuple⟩

/-- The global Hamidoune conjecture implies the `k = 2` case of White's conjecture on every
matroid. -/
theorem HamidouneConjecture.whiteConjectureTuple_two (h : HamidouneConjecture.{u}) :
    ∀ (α : Type u) (M : Matroid α), M.WhiteConjectureTuple 2 :=
  fun α M ↦ (h α M).whiteConjectureTuple_two

/-- Hamidoune's conjecture at rank `r` implies Gabow's conjecture at rank `r`: any sequence
transforming `(A, B)` to `(B, A)` with `Disjoint A B` has length `q ≥ (A \ B).ncard = r`, forcing
`q = r`. -/
theorem HamidouneConjectureFor.gabowConjectureFor {r : ℕ} (h : M.HamidouneConjectureFor r) :
    M.GabowConjectureFor r := fun hfin hr A B hA hB hdisj ↦ by
  obtain ⟨q, hq_le, P, hP⟩ := h hfin hr A B B A (CompatibleBasePairs.swap_right hA hB)
  have hle : r ≤ q := by
    rw [← hr, ← hA.ncard_eq_rank, ← hdisj.sdiff_eq_left]; exact hP.ncard_sdiff_le
  obtain rfl : q = r := le_antisymm hq_le hle; exact ⟨P, hP⟩

/-- Hamidoune's conjecture on `M` implies Gabow's conjecture on `M`. -/
theorem HamidouneConjectureOn.gabowConjectureOn (h : M.HamidouneConjectureOn) :
    M.GabowConjectureOn :=
  (gabowConjectureOn_iff_forall_gabowConjectureFor M).mpr
    fun _ ↦ h.hamidouneConjectureFor.gabowConjectureFor

/-- The global Hamidoune conjecture implies the global Gabow conjecture. -/
theorem HamidouneConjecture.gabowConjecture (h : HamidouneConjecture.{u}) :
    GabowConjecture.{u} := fun α M ↦ (h α M).gabowConjectureOn

end Implications

/-! ### 7. Unconditional Low-Rank (`r ≤ 2`) and Small-Tuple (`k ≤ 1`) Cases -/

section LowRank

variable {α : Type*}

private lemma isBase_eq_empty_of_rank_zero {M : Matroid α} (hfin : M.RankFinite)
    (hr : M.rank = 0) {B : Set α} (hB : M.IsBase B) : B = ∅ :=
  (ncard_eq_zero hB.finite).mp (hB.ncard_eq_rank.trans hr)

/-- Hamidoune's conjecture holds unconditionally at rank `0` for every matroid `M`. -/
theorem hamidouneConjectureFor_zero (M : Matroid α) : M.HamidouneConjectureFor 0 := by
  rintro hfin hr A B A' B' ⟨hA, hB, hA', hB', -, -⟩
  rw [isBase_eq_empty_of_rank_zero hfin hr hA, isBase_eq_empty_of_rank_zero hfin hr hB,
    isBase_eq_empty_of_rank_zero hfin hr hA', isBase_eq_empty_of_rank_zero hfin hr hB']
  exact ⟨0, le_rfl, _, IsSymmExchangeSeq.refl M ∅ ∅⟩

/-- Gabow's conjecture holds unconditionally at rank `0` for every matroid `M`. -/
theorem gabowConjectureFor_zero (M : Matroid α) : M.GabowConjectureFor 0 :=
  (hamidouneConjectureFor_zero M).gabowConjectureFor

private lemma isBase_eq_singleton_of_rank_one {M : Matroid α} (hfin : M.RankFinite)
    (hr : M.rank = 1) {B : Set α} (hB : M.IsBase B) : ∃ x : α, B = {x} :=
  Set.encard_eq_one.mp (by rw [hB.encard_eq_eRank, ← M.cast_rank_eq, hr, Nat.cast_one])

/-- Hamidoune's conjecture holds unconditionally at rank `1` for every matroid `M`. -/
theorem hamidouneConjectureFor_one (M : Matroid α) : M.HamidouneConjectureFor 1 := by
  rintro hfin hr A B A' B' ⟨hA, hB, hA', hB', hinter, hunion⟩
  obtain ⟨a, ha⟩ := isBase_eq_singleton_of_rank_one hfin hr hA
  obtain ⟨b, hb⟩ := isBase_eq_singleton_of_rank_one hfin hr hB
  obtain ⟨a', ha'⟩ := isBase_eq_singleton_of_rank_one hfin hr hA'
  obtain ⟨b', hb'⟩ := isBase_eq_singleton_of_rank_one hfin hr hB'
  have hu : ({a} : Set α) ∪ {b} = {a'} ∪ {b'} := by simpa [ha, hb, ha', hb'] using hunion
  have hi : ({a} : Set α) ∩ {b} = {a'} ∩ {b'} := by simpa [ha, hb, ha', hb'] using hinter
  by_cases hab : a = b
  · rw [show A' = A by rw [ha, ha', show a' = a by
        simpa [hab] using (hu ▸ Or.inl rfl : a' ∈ ({a} : Set α) ∪ {b})],
      show B' = B by rw [hb, hb', ← hab, show b' = a by
        simpa [hab] using (hu ▸ Or.inr rfl : b' ∈ ({a} : Set α) ∪ {b})]]
    exact ⟨0, Nat.zero_le 1, _, IsSymmExchangeSeq.refl M A B⟩
  · have ha'b' : a' ≠ b' := fun heq ↦
      have hmem : a' ∈ ({a} : Set α) ∩ {b} := hi ▸ heq ▸ ⟨rfl, rfl⟩; hab (hmem.1.symm.trans hmem.2)
    have ha'_mem : a' = a ∨ a' = b :=
      or_comm.mp (by simpa using (hu ▸ Or.inl rfl : a' ∈ ({a} : Set α) ∪ {b}))
    have hb'_mem : b' = a ∨ b' = b :=
      or_comm.mp (by simpa using (hu ▸ Or.inr rfl : b' ∈ ({a} : Set α) ∪ {b}))
    rcases ha'_mem with ha'_a | ha'_b
    · have hb'_b : b' = b := hb'_mem.resolve_left fun h ↦ ha'b' (ha'_a.trans h.symm)
      rw [show A' = A by rw [ha, ha', ha'_a], show B' = B by rw [hb, hb', hb'_b]]
      exact ⟨0, Nat.zero_le 1, _, IsSymmExchangeSeq.refl M A B⟩
    · have hb'_a : b' = a := hb'_mem.resolve_right fun h ↦ ha'b' (ha'_b.trans h.symm)
      exact ⟨1, le_rfl, _, IsSymmExchangeSeq.of_step ⟨a, ⟨by rw [ha]; rfl, fun h ↦
          hab (mem_singleton_iff.mp (hb ▸ h))⟩, b, ⟨by rw [hb]; rfl, fun h ↦
          Ne.symm hab (mem_singleton_iff.mp (ha ▸ h))⟩,
        by rw [ha', ha'_b, ha, Set.sdiff_self, insert_empty_eq],
        by rw [hb', hb'_a, hb, Set.sdiff_self, insert_empty_eq], hA', hB'⟩⟩

/-- Gabow's conjecture holds unconditionally at rank `1` for every matroid `M`. -/
theorem gabowConjectureFor_one (M : Matroid α) : M.GabowConjectureFor 1 :=
  (hamidouneConjectureFor_one M).gabowConjectureFor

private lemma pair_sdiff_left {x y : α} (hxy : x ≠ y) : ({x, y} : Set α) \ {x} = {y} := by
  ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨hz, hzx⟩ ↦ hz.resolve_left hzx, fun hzy ↦ ⟨Or.inr hzy, hzy ▸ hxy.symm⟩⟩

private lemma isSymmExchangeStep_pair_swap {M : Matroid α} {x u y v : α}
    (hux : u ≠ x) (huy : u ≠ y) (huv : u ≠ v) (hxy : x ≠ y) (hyv : y ≠ v)
    (hB1 : M.IsBase {x, y}) (hB2 : M.IsBase {u, v}) :
    M.IsSymmExchangeStep {x, u} {y, v} {x, y} {u, v} :=
  ⟨u, ⟨mem_insert_of_mem x rfl, fun h ↦ h.elim huy huv⟩,
    y, ⟨mem_insert y {v}, fun h ↦ h.elim hxy.symm huy.symm⟩,
    by rw [pair_comm x u, pair_sdiff_left hux, pair_comm y x],
    by rw [pair_sdiff_left hyv], hB1, hB2⟩

private lemma pair_eq_and_sdiff_of_mem {b₁ b₂ y : α} (hb : b₁ ≠ b₂)
    (hy : y ∈ ({b₁, b₂} : Set α)) :
    ∃ z : α, y ≠ z ∧ ({b₁, b₂} : Set α) = {y, z} ∧ ({b₁, b₂} : Set α) \ {y} = {z} :=
  hy.elim (fun h ↦ by subst h; exact ⟨b₂, hb, rfl, pair_sdiff_left hb⟩)
    (fun h ↦ by
      subst h; exact ⟨b₁, hb.symm, pair_comm b₁ y, pair_comm b₁ y ▸ pair_sdiff_left hb.symm⟩)

/-- **Gabow's conjecture at rank `2`**: for every matroid `M` of rank `2`, any two disjoint bases
`A` and `B` are connected by a `2`-step symmetric basis exchange sequence transforming `(A, B)` to
`(B, A)`. -/
theorem gabowConjectureFor_two (M : Matroid α) : M.GabowConjectureFor 2 := by
  intro hfin hr A B hA hB hdisj
  obtain ⟨a₁, a₂, ha_ne, rfl⟩ := Set.encard_eq_two.mp
    (by rw [hA.encard_eq_eRank, ← M.cast_rank_eq, hr]; rfl : A.encard = 2)
  obtain ⟨b₁, b₂, hb_ne, rfl⟩ := Set.encard_eq_two.mp
    (by rw [hB.encard_eq_eRank, ← M.cast_rank_eq, hr]; rfl : B.encard = 2)
  have ha₁B : a₁ ∉ ({b₁, b₂} : Set α) := Set.disjoint_left.mp hdisj (mem_insert a₁ {a₂})
  have ha₂B : a₂ ∉ ({b₁, b₂} : Set α) := Set.disjoint_left.mp hdisj (mem_insert_of_mem a₁ rfl)
  obtain ⟨y, ⟨hyB, hyA⟩, hA₁, hB₁⟩ := hA.symmetric_exchange hB ⟨mem_insert a₁ {a₂}, ha₁B⟩
  obtain ⟨z, hyz, hBeq, hBsdiff⟩ := pair_eq_and_sdiff_of_mem hb_ne hyB
  rw [hBeq] at hB ha₁B ha₂B ⊢; rw [pair_sdiff_left ha_ne] at hA₁; rw [hBsdiff] at hB₁
  have hs1 : M.IsSymmExchangeStep {a₁, a₂} {y, z} {y, a₂} {a₁, z} :=
    ⟨a₁, ⟨mem_insert a₁ {a₂}, ha₁B⟩, y, ⟨mem_insert y {z}, hyA⟩,
      by rw [pair_sdiff_left ha_ne], by rw [pair_sdiff_left hyz], hA₁, hB₁⟩
  have hs2 : M.IsSymmExchangeStep {y, a₂} {a₁, z} {y, z} {a₁, a₂} := by
    rw [pair_comm a₁ z, pair_comm a₁ a₂]
    exact isSymmExchangeStep_pair_swap (fun h : a₂ = y ↦ hyA (h ▸ mem_insert_of_mem a₁ rfl))
      (fun h ↦ ha₂B (h ▸ mem_insert_of_mem y rfl)) ha_ne.symm hyz
      (fun h : z = a₁ ↦ ha₁B (h ▸ mem_insert_of_mem y rfl)) hB (pair_comm a₁ a₂ ▸ hA)
  exact ⟨_, (IsSymmExchangeSeq.of_step hs1).trans (IsSymmExchangeSeq.of_step hs2)⟩

private lemma exists_pair_of_mem_of_ncard_eq_two {S : Set α} (hfin : S.Finite)
    (hcard : S.ncard = 2) {x : α} (hx : x ∈ S) : ∃ a : α, a ≠ x ∧ S = {x, a} := by
  obtain ⟨a, ha_eq⟩ := encard_eq_one.mp
    (by rw [← hfin.sdiff.cast_ncard_eq, ncard_sdiff_singleton_of_mem hx, hcard]; rfl)
  have ha_mem : a ∈ S \ {x} := ha_eq ▸ mem_singleton a
  exact ⟨a, ha_mem.2, ext fun z ↦
    ⟨fun hz ↦ (em (z = x)).elim Or.inl fun hzx ↦
        Or.inr (mem_singleton_iff.mp (by rw [← ha_eq]; exact ⟨hz, hzx⟩)),
     fun hz ↦ hz.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ ha_mem.1)⟩⟩

private lemma hamidouneConjectureFor_two_of_disjoint_inter_one {M : Matroid α}
    (hfin : M.RankFinite) {A B A' B' : Set α} (hA : M.IsBase A) (hA' : M.IsBase A')
    (hB' : M.IsBase B') (hdisj : Disjoint A B) (hdisj' : Disjoint A' B')
    (hunion : A ∪ B = A' ∪ B') (hcA : A.ncard = 2) (hcA' : A'.ncard = 2)
    (hAA'1 : (A ∩ A').ncard = 1) :
    ∃ (q : ℕ), q ≤ 2 ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P := by
  have hAsdiff : (A \ A').ncard = 1 := by
    have := ncard_inter_add_ncard_sdiff_eq_ncard A A' hA.finite; omega
  have hA'sdiff : (A' \ A).ncard = 1 := by
    have := ncard_inter_add_ncard_sdiff_eq_ncard A' A hA'.finite; rw [inter_comm] at this; omega
  obtain ⟨a₂, ha₂_eq⟩ := encard_eq_one.mp (by rw [← hA.finite.sdiff.cast_ncard_eq, hAsdiff]; rfl)
  obtain ⟨b₁, hb₁_eq⟩ := encard_eq_one.mp (by rw [← hA'.finite.sdiff.cast_ncard_eq, hA'sdiff]; rfl)
  have ha₂_mem : a₂ ∈ A \ A' := ha₂_eq ▸ mem_singleton a₂
  have hb₁_mem : b₁ ∈ A' \ A := hb₁_eq ▸ mem_singleton b₁
  have h1 : ∀ x, x ∈ A \ A' ↔ x = a₂ := fun x ↦ by rw [ha₂_eq, mem_singleton_iff]
  have h2 : ∀ x, x ∈ A' \ A ↔ x = b₁ := fun x ↦ by rw [hb₁_eq, mem_singleton_iff]
  refine ⟨1, by omega, _, IsSymmExchangeSeq.of_step ⟨a₂, ⟨ha₂_mem.1,
    Set.disjoint_left.mp hdisj ha₂_mem.1⟩, b₁, ⟨(hunion ▸ Or.inl hb₁_mem.1 :
      b₁ ∈ A ∪ B).resolve_left hb₁_mem.2, hb₁_mem.2⟩, ?_, ?_, hA', hB'⟩⟩
  · ext x; have h1x := h1 x; have h2x := h2 x
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff] at h1x h2x ⊢; tauto
  · ext x; have h1x := h1 x; have h2x := h2 x; have hu := Set.ext_iff.mp hunion x
    have hd : x ∈ A → x ∉ B := fun h ↦ Set.disjoint_left.mp hdisj h
    have hd' : x ∈ A' → x ∉ B' := fun h ↦ Set.disjoint_left.mp hdisj' h
    simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff] at h1x h2x hu ⊢; tauto

private lemma hamidouneConjectureFor_two_of_disjoint {M : Matroid α} (hfin : M.RankFinite)
    (hr : M.rank = 2) {A B A' B' : Set α} (hA : M.IsBase A) (hB : M.IsBase B)
    (hA' : M.IsBase A') (hB' : M.IsBase B') (hinter : A ∩ B = A' ∩ B')
    (hunion : A ∪ B = A' ∪ B') (hcA : A.ncard = 2) (hcB : B.ncard = 2) (hcA' : A'.ncard = 2)
    (hinter_empty : A ∩ B = ∅) :
    ∃ (q : ℕ), q ≤ 2 ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P := by
  have hdisj : Disjoint A B := Set.disjoint_iff_inter_eq_empty.mpr hinter_empty
  have hdisj' : Disjoint A' B' := Set.disjoint_iff_inter_eq_empty.mpr (hinter ▸ hinter_empty)
  have hcompl : ∀ {X Y X' Y' : Set α}, Disjoint X Y → Disjoint X' Y' → X ∪ Y = X' ∪ Y' →
      X = X' → Y = Y' := fun {X Y X' Y'} d1 d2 hu heq ↦ by
    ext x; have hux := Set.ext_iff.mp hu x; simp only [mem_union] at hux
    have h1 : x ∈ X → x ∉ Y := fun h ↦ Set.disjoint_left.mp d1 h
    have h2 : x ∈ X' → x ∉ Y' := fun h ↦ Set.disjoint_left.mp d2 h
    rw [heq] at hux h1; tauto
  have hle : (A ∩ A').ncard ≤ 2 := (ncard_le_ncard inter_subset_left hA.finite).trans_eq hcA
  rcases Nat.lt_or_eq_of_le hle with hlt | h2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt1 | h1
    · have hAA'_empty : A ∩ A' = ∅ := (ncard_eq_zero (hA.finite.inter_of_left A')).mp (by omega)
      have hA'eq : A' = B := eq_of_subset_of_ncard_le (fun x hx ↦ (hunion ▸ Or.inl hx :
        x ∈ A ∪ B).elim (fun hxA ↦ (Set.eq_empty_iff_forall_notMem.mp hAA'_empty x ⟨hxA, hx⟩).elim)
        id) (hcA'.trans hcB.symm).ge hB.finite
      have hB'eq := (hcompl hdisj.symm hdisj' (by rw [union_comm, hunion]) hA'eq.symm).symm
      obtain ⟨P, hP⟩ := gabowConjectureFor_two M hfin hr A B hA hB hdisj
      rw [hA'eq, hB'eq]; exact ⟨2, le_rfl, P, hP⟩
    · exact hamidouneConjectureFor_two_of_disjoint_inter_one hfin hA hA' hB' hdisj hdisj' hunion
        hcA hcA' h1
  · have hAA' : A = A' := (eq_of_subset_of_ncard_le inter_subset_left (by rw [h2, hcA])
      hA.finite).symm.trans (eq_of_subset_of_ncard_le inter_subset_right (by rw [h2, hcA'])
      hA'.finite)
    rw [← hAA', ← hcompl hdisj hdisj' hunion hAA']
    exact ⟨0, Nat.zero_le 2, _, IsSymmExchangeSeq.refl M A B⟩

private lemma hamidouneConjectureFor_two_of_inter_one {M : Matroid α} (hfin : M.RankFinite)
    {A B A' B' : Set α} (hA : M.IsBase A) (hB : M.IsBase B) (hA' : M.IsBase A')
    (hB' : M.IsBase B') (hinter : A ∩ B = A' ∩ B') (hunion : A ∪ B = A' ∪ B')
    (hcA : A.ncard = 2) (hcB : B.ncard = 2) (hcA' : A'.ncard = 2) (hcB' : B'.ncard = 2)
    (h1 : (A ∩ B).ncard = 1) :
    ∃ (q : ℕ), q ≤ 2 ∧ ∃ P : Fin (q + 1) → Set α × Set α, M.IsSymmExchangeSeq A B A' B' P := by
  obtain ⟨x, hx_eq⟩ := encard_eq_one.mp
    (by rw [← (hA.finite.inter_of_left B).cast_ncard_eq, h1]; rfl)
  have hxI : x ∈ A ∩ B := hx_eq ▸ mem_singleton x; have hxI' : x ∈ A' ∩ B' := hinter ▸ hxI
  obtain ⟨a, hax, hA_pair⟩ := exists_pair_of_mem_of_ncard_eq_two hA.finite hcA hxI.1
  obtain ⟨b, hbx, hB_pair⟩ := exists_pair_of_mem_of_ncard_eq_two hB.finite hcB hxI.2
  obtain ⟨a', ha'x, hA'_pair⟩ := exists_pair_of_mem_of_ncard_eq_two hA'.finite hcA' hxI'.1
  obtain ⟨b', hb'x, hB'_pair⟩ := exists_pair_of_mem_of_ncard_eq_two hB'.finite hcB' hxI'.2
  have ha'b' : a' ≠ b' := fun h ↦ ha'x (by
    rw [← mem_singleton_iff, ← hx_eq, hinter]
    exact ⟨hA'_pair ▸ mem_insert_of_mem x rfl, hB'_pair ▸ h ▸ mem_insert_of_mem x rfl⟩)
  have hmemU : ∀ z, z ∈ A ∪ B → z ≠ x → z = a ∨ z = b := fun z hz hzx ↦ by
    rw [hA_pair, hB_pair] at hz
    simp only [mem_union, mem_insert_iff, mem_singleton_iff] at hz; tauto
  have ha'mem := hmemU a' (hunion ▸ Or.inl (hA'_pair ▸ mem_insert_of_mem x rfl)) ha'x
  have hb'mem := hmemU b' (hunion ▸ Or.inr (hB'_pair ▸ mem_insert_of_mem x rfl)) hb'x
  rcases ha'mem with ha'_a | ha'_b
  · have hb'_b := hb'mem.resolve_left fun h ↦ ha'b' (ha'_a.trans h.symm)
    rw [show A' = A by rw [hA_pair, hA'_pair, ha'_a], show B' = B by rw [hB_pair, hB'_pair, hb'_b]]
    exact ⟨0, Nat.zero_le 2, _, IsSymmExchangeSeq.refl M A B⟩
  · have hb'_a := hb'mem.resolve_right fun h ↦ ha'b' (ha'_b.trans h.symm)
    exact ⟨1, by omega, _, IsSymmExchangeSeq.of_step ⟨a, ⟨hA_pair ▸ mem_insert_of_mem x rfl,
      fun haB ↦ hax (by rw [← mem_singleton_iff, ← hx_eq]; exact ⟨hA_pair ▸ Or.inr rfl, haB⟩)⟩,
      b, ⟨hB_pair ▸ mem_insert_of_mem x rfl,
      fun hbA ↦ hbx (by rw [← mem_singleton_iff, ← hx_eq]; exact ⟨hbA, hB_pair ▸ Or.inr rfl⟩)⟩,
      by rw [hA'_pair, ha'_b, hA_pair, pair_comm x a, pair_sdiff_left hax, pair_comm b x],
      by rw [hB'_pair, hb'_a, hB_pair, pair_comm x b, pair_sdiff_left hbx, pair_comm a x],
      hA', hB'⟩⟩

/-- **Hamidoune's conjecture at rank `2`**: for every matroid `M` of rank `2`, any two compatible
basis pairs `(A, B)` and `(A', B')` are connected by a symmetric basis exchange sequence of length
at most `2`. -/
theorem hamidouneConjectureFor_two (M : Matroid α) : M.HamidouneConjectureFor 2 := by
  rintro hfin hr A B A' B' ⟨hA, hB, hA', hB', hinter, hunion⟩
  have hcA := hA.ncard_eq_rank.trans hr; have hcB := hB.ncard_eq_rank.trans hr
  have hcA' := hA'.ncard_eq_rank.trans hr; have hcB' := hB'.ncard_eq_rank.trans hr
  have hle : (A ∩ B).ncard ≤ 2 := (ncard_le_ncard inter_subset_left hA.finite).trans_eq hcA
  rcases Nat.lt_or_eq_of_le hle with hlt | h2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt1 | h1
    · exact hamidouneConjectureFor_two_of_disjoint hfin hr hA hB hA' hB' hinter hunion hcA hcB hcA'
        ((ncard_eq_zero (hA.finite.inter_of_left B)).mp (by omega))
    · exact hamidouneConjectureFor_two_of_inter_one hfin hA hB hA' hB' hinter hunion hcA hcB hcA'
        hcB' h1
  · have heq : ∀ {X Y : Set α}, X.Finite → Y.Finite → X.ncard = 2 → Y.ncard = 2 →
        (X ∩ Y).ncard = 2 → X = Y := fun hXf hYf hXc hYc hI ↦
      (eq_of_subset_of_ncard_le inter_subset_left (by rw [hI, hXc]) hXf).symm.trans
        (eq_of_subset_of_ncard_le inter_subset_right (by rw [hI, hYc]) hYf)
    have hAB := heq hA.finite hB.finite hcA hcB h2
    have hA'B' := heq hA'.finite hB'.finite hcA' hcB' (hinter ▸ h2)
    have hAA' : A = A' := by rwa [← hAB, ← hA'B', union_self, union_self] at hunion
    rw [← hAA', show B' = B by rw [← hAB, hAA', hA'B']]
    exact ⟨0, Nat.zero_le 2, _, IsSymmExchangeSeq.refl M A B⟩

/-- White's conjecture holds unconditionally for `0`-tuples on every matroid `M`. -/
theorem whiteConjectureTuple_zero (M : Matroid α) : M.WhiteConjectureTuple 0 := fun _ A B _ ↦
  ⟨1, 0, fun _ ↦ A, (show B ∘ (1 : Equiv.Perm (Fin 0)) = A by ext i; exact Fin.elim0 i) ▸
    IsTupleSymmExchangeSeq.refl M A⟩

/-- White's conjecture holds unconditionally for `1`-tuples on every matroid `M`. -/
theorem whiteConjectureTuple_one (M : Matroid α) : M.WhiteConjectureTuple 1 := by
  classical
  rintro _ A B ⟨_, _, hcard⟩
  refine ⟨1, 0, fun _ ↦ A, ?_⟩
  rw [show B ∘ (1 : Equiv.Perm (Fin 1)) = A by
    ext i x; fin_cases i; have hx := hcard x
    rw [ncard_mem_eq_sum_ite, ncard_mem_eq_sum_ite, show (Finset.univ : Finset (Fin 1)) = {0} by
      decide, Finset.sum_singleton, Finset.sum_singleton] at hx
    by_cases h1 : x ∈ A 0 <;> by_cases h2 : x ∈ B 0 <;> simp_all]
  exact IsTupleSymmExchangeSeq.refl M A

/-- White's full `k`-tuple conjecture holds unconditionally at rank `0` for every matroid `M`. -/
theorem whiteConjectureFor_zero (M : Matroid α) : M.WhiteConjectureFor 0 := fun hfin hr k A B h ↦
  ⟨1, 0, fun _ ↦ A, by
    rw [show B ∘ (1 : Equiv.Perm (Fin k)) = A by
      ext i; simp only [Function.comp_apply, Equiv.Perm.one_apply]
      rw [isBase_eq_empty_of_rank_zero hfin hr (h.2.1 i),
        isBase_eq_empty_of_rank_zero hfin hr (h.1 i)]]
    exact IsTupleSymmExchangeSeq.refl M A⟩

private lemma ncard_mem_succ {k : ℕ} (T : Fin (k + 1) → Set α) (x : α) :
    letI := Classical.dec (x ∈ T 0)
    {i : Fin (k + 1) | x ∈ T i}.ncard =
      (if x ∈ T 0 then 1 else 0) + {m : Fin k | x ∈ T m.succ}.ncard := by
  classical
  rw [ncard_mem_eq_sum_ite, ncard_mem_eq_sum_ite, Fin.sum_univ_succ]

private lemma exists_perm_tupleSeq_of_eq_apply {M : Matroid α} {k : ℕ}
    {A B : Fin (k + 1) → Set α} (hcomp : M.CompatibleBaseTuples A B)
    {i₀ j₀ : Fin (k + 1)} (heq : A i₀ = B j₀)
    (ih : ∀ A' B' : Fin k → Set α, M.CompatibleBaseTuples A' B' →
      ∃ (σ : Equiv.Perm (Fin k)) (q : ℕ) (P : Fin (q + 1) → Fin k → Set α),
        M.IsTupleSymmExchangeSeq A' (B' ∘ σ) P) :
    ∃ (σ : Equiv.Perm (Fin (k + 1))) (q : ℕ) (P : Fin (q + 1) → Fin (k + 1) → Set α),
      M.IsTupleSymmExchangeSeq A (B ∘ σ) P := by
  classical
  let τA : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i₀
  let τB : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j₀
  let A₁ := A ∘ τA; let B₁ := B ∘ τB
  have hcomp₁ := (hcomp.comp_perm_left τA).comp_perm_right τB
  have h0 : A₁ 0 = B₁ 0 := by simp [A₁, B₁, τA, τB, heq]
  obtain ⟨σ', q, P', hP'⟩ := ih (A₁ ∘ Fin.succ) (B₁ ∘ Fin.succ)
    ⟨fun m ↦ hcomp₁.1 m.succ, fun m ↦ hcomp₁.2.1 m.succ, fun x ↦ by
      have hx := hcomp₁.2.2 x
      rw [ncard_mem_succ A₁ x, ncard_mem_succ B₁ x, h0] at hx; exact Nat.add_left_cancel hx⟩
  let σ₁ : Equiv.Perm (Fin (k + 1)) :=
    { toFun := Fin.cases 0 (fun m ↦ (σ' m).succ), invFun := Fin.cases 0 (fun m ↦ (σ'.symm m).succ),
      left_inv := fun i ↦ by cases i using Fin.cases <;> simp
      right_inv := fun i ↦ by cases i using Fin.cases <;> simp }
  let P₁ : Fin (q + 1) → Fin (k + 1) → Set α := fun m ↦ Fin.cons (A₁ 0) (P' m)
  have hP₁ : M.IsTupleSymmExchangeSeq A₁ (B₁ ∘ σ₁) P₁ := by
    refine ⟨by ext i; cases i using Fin.cases <;> simp [P₁, hP'.head_eq],
      by ext i; cases i using Fin.cases <;> simp [P₁, σ₁, hP'.last_eq, h0], fun m ↦ ?_⟩
    obtain ⟨i, j, hij, hstep, hother⟩ := hP'.step m
    refine ⟨i.succ, j.succ, fun h ↦ hij (Fin.succ_injective k h), hstep, fun l hli hlj ↦ ?_⟩
    cases l using Fin.cases with
    | zero => rfl
    | succ l' =>
      exact hother l' (fun h ↦ hli (congrArg Fin.succ h)) (fun h ↦ hlj (congrArg Fin.succ h))
  refine ⟨τA.trans (σ₁.trans τB), q, fun m ↦ P₁ m ∘ τA, ?_⟩
  have hseq := hP₁.comp_perm τA; rwa [show A₁ ∘ τA = A by ext i; simp [A₁, τA]] at hseq

/-- White's full `k`-tuple conjecture holds unconditionally at rank `1` for every matroid `M`. -/
theorem whiteConjectureFor_one (M : Matroid α) : M.WhiteConjectureFor 1 := by
  intro hfin hr k; induction k with
  | zero => exact fun A B hcomp ↦ whiteConjectureTuple_zero M hfin A B hcomp
  | succ k ih =>
    intro A B hcomp
    obtain ⟨a, ha⟩ := isBase_eq_singleton_of_rank_one hfin hr (hcomp.1 0)
    obtain ⟨j₀, hj₀⟩ := (ncard_pos (toFinite _)).mp
      (by rw [← hcomp.2.2 a]; exact (ncard_pos (toFinite _)).mpr ⟨0, by simp [ha]⟩)
    obtain ⟨b, hb⟩ := isBase_eq_singleton_of_rank_one hfin hr (hcomp.2.1 j₀)
    have hj₀' : a ∈ B j₀ := hj₀; rw [hb] at hj₀'
    exact exists_perm_tupleSeq_of_eq_apply hcomp (by rw [ha, hb, mem_singleton_iff.mp hj₀']) ih

private lemma isBase_pair_iff_notMem_closure_of_rank_two {M : Matroid α} (hfin : M.RankFinite)
    (hr : M.rank = 2) {a b : α} (ha : M.Indep {a}) (hb : M.Indep {b}) :
    M.IsBase {a, b} ↔ b ∉ M.closure {a} :=
  ⟨fun hB hbcl ↦ by
    have h1 := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set {a})
      (hb.subset_ground rfl)).mp hbcl
    rw [pair_comm, hB.indep.rk_eq_ncard, hB.ncard_eq_rank, hr, ha.rk_eq_ncard,
      ncard_singleton] at h1; omega,
   fun hbcl ↦ by
    have hne : a ≠ b := fun h ↦ hbcl (h ▸ M.mem_closure_of_mem' rfl (ha.subset_ground rfl))
    obtain ⟨B, hB, hsub⟩ := (show M.Indep {a, b} by
      rw [pair_comm]; exact ha.insert_indep_iff.mpr (Or.inl ⟨hb.subset_ground rfl, hbcl⟩)
      ).exists_isBase_superset
    rwa [eq_of_subset_of_ncard_le hsub (by rw [hB.ncard_eq_rank, hr, ncard_pair hne]) hB.finite]⟩

private lemma closure_singleton_eq_of_mem {M : Matroid α} (hfin : M.RankFinite) {a b : α}
    (ha : M.Indep {a}) (hb : M.Indep {b}) (hbcl : b ∈ M.closure {a}) :
    M.closure {b} = M.closure {a} := by
  have hba : a ∈ M.closure {b} := by
    rw [M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set {b}) (ha.subset_ground rfl), pair_comm,
      (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set {a}) (hb.subset_ground rfl)).mp hbcl,
      ha.rk_eq_ncard, hb.rk_eq_ncard, ncard_singleton, ncard_singleton]
  exact subset_antisymm (M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hbcl))
    (M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hba))

private lemma not_subset_closure_singleton_of_rank_two {M : Matroid α} (hfin : M.RankFinite)
    (hr : M.rank = 2) {a : α} (ha : M.Indep {a}) {B : Set α} (hB : M.IsBase B) :
    ¬ (B ⊆ M.closure {a}) := fun hsub ↦ by
  have hle := M.rk_mono hsub
  rw [hB.indep.rk_eq_ncard, hB.ncard_eq_rank, hr, rk_closure_eq, ha.rk_eq_ncard,
    ncard_singleton] at hle; omega

private lemma exists_disjoint_closure_of_rank_two {M : Matroid α} (hfin : M.RankFinite)
    (hr : M.rank = 2) {k : ℕ} {A B : Fin (k + 1) → Set α} (hcomp : M.CompatibleBaseTuples A B)
    {u₀ : α} (hu : M.Indep {u₀}) (hB0 : ∀ z ∈ B 0, z ∉ M.closure {u₀}) :
    ∃ l : Fin (k + 1), ∀ z ∈ A l, z ∉ M.closure {u₀} := by
  classical
  set P := M.closure {u₀}
  have hUfin : ((⋃ i, A i) ∪ (⋃ j, B j)).Finite :=
    (finite_iUnion fun i ↦ (hcomp.1 i).finite).union (finite_iUnion fun j ↦ (hcomp.2.1 j).finite)
  let S : Finset α := hUfin.toFinset
  have hcount : ∀ X : Set α, M.IsBase X → X ⊆ (S : Set α) →
      (∑ z ∈ S, if z ∈ X ∧ z ∈ P then (1 : ℕ) else 0) = if (X ∩ P).Nonempty then 1 else 0 :=
    fun X hX hXS ↦ by
    have hcard_le : (X ∩ P).ncard ≤ 1 := by
      have hle2 : (X ∩ P).ncard ≤ 2 :=
        (ncard_le_ncard inter_subset_left hX.finite).trans_eq (hX.ncard_eq_rank.trans hr)
      by_contra hgt
      exact not_subset_closure_singleton_of_rank_two hfin hr hu hX
        ((eq_of_subset_of_ncard_le (s := X ∩ P) inter_subset_left
          (by rw [hX.ncard_eq_rank, hr]; omega) hX.finite) ▸ inter_subset_right)
    have hsum_eq : (∑ z ∈ S, if z ∈ X ∧ z ∈ P then (1 : ℕ) else 0) = (X ∩ P).ncard := by
      rw [← Finset.card_filter, ← ncard_coe_finset]; congr 1; ext z
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hXS h.1, h⟩⟩
    rw [hsum_eq]; by_cases hne : (X ∩ P).Nonempty
    · have := (ncard_pos (hX.finite.inter_of_left P)).mpr hne; simp only [hne, ↓reduceIte]; omega
    · simp only [hne, ↓reduceIte,
        (ncard_eq_zero (hX.finite.inter_of_left P)).mpr (not_nonempty_iff_eq_empty.mp hne)]
  have hdouble : ∀ T : Fin (k + 1) → Set α, (∀ i, M.IsBase (T i)) → (∀ i, T i ⊆ (S : Set α)) →
      (∑ i : Fin (k + 1), if (T i ∩ P).Nonempty then (1 : ℕ) else 0) =
        ∑ z ∈ S, if z ∈ P then {i : Fin (k + 1) | z ∈ T i}.ncard else 0 := fun T hT hTS ↦ by
    simp_rw [← fun i ↦ hcount (T i) (hT i) (hTS i)]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z ∈ P <;> simp [hz, ncard_mem_eq_sum_ite]
  have hsum_eq : (∑ i : Fin (k + 1), if (A i ∩ P).Nonempty then (1 : ℕ) else 0) =
      ∑ j : Fin (k + 1), if (B j ∩ P).Nonempty then (1 : ℕ) else 0 := by
    rw [hdouble A hcomp.1 (fun i z hz ↦ hUfin.mem_toFinset.mpr (Or.inl (mem_iUnion.mpr ⟨i, hz⟩))),
      hdouble B hcomp.2.1 (fun j z hz ↦ hUfin.mem_toFinset.mpr (Or.inr (mem_iUnion.mpr ⟨j, hz⟩)))]
    exact Finset.sum_congr rfl fun z _ ↦ by simp [hcomp.2.2 z]
  have hlt : (∑ j : Fin (k + 1), if (B j ∩ P).Nonempty then (1 : ℕ) else 0) < k + 1 := by
    rw [← Finset.card_filter]
    have hss : (Finset.univ.filter fun j : Fin (k + 1) ↦ (B j ∩ P).Nonempty) ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun h ↦ by
        obtain ⟨z, hzB, hzP⟩ :=
          (Finset.mem_filter.mp (h.symm ▸ Finset.mem_univ (0 : Fin (k + 1)))).2
        exact hB0 z hzB hzP
    simpa using Finset.card_lt_card hss
  by_contra hall; push Not at hall
  have hge : (∑ i : Fin (k + 1), if (A i ∩ P).Nonempty then (1 : ℕ) else 0) = k + 1 := by
    have : ∀ i : Fin (k + 1), (A i ∩ P).Nonempty := fun i ↦ let ⟨z, h1, h2⟩ := hall i; ⟨z, h1, h2⟩
    simp [this]
  omega

/-- **White's full `k`-tuple conjecture at rank `2`**: for every matroid `M` of rank `2` and
every `k : ℕ`, any two compatible `k`-tuples of bases of `M` are connected (up to a coordinate
permutation) by a finite sequence of tuple symmetric basis exchanges. -/
theorem whiteConjectureFor_two (M : Matroid α) : M.WhiteConjectureFor 2 := by
  intro hfin hr k; induction k with
  | zero => exact fun A B hcomp ↦ whiteConjectureTuple_zero M hfin A B hcomp
  | succ k ih =>
    intro A B hcomp
    by_cases hmatch : ∃ i₀ j₀ : Fin (k + 1), A i₀ = B j₀
    · obtain ⟨i₀, j₀, heq⟩ := hmatch; exact exists_perm_tupleSeq_of_eq_apply hcomp heq ih
    · push Not at hmatch
      obtain ⟨x, y, hxy, hB0⟩ := Set.encard_eq_two.mp
        (by rw [(hcomp.2.1 0).encard_eq_eRank, ← M.cast_rank_eq, hr]; rfl : (B 0).encard = 2)
      have hexA : ∀ z ∈ B 0, ∃ i : Fin (k + 1), z ∈ A i := fun z hz ↦ by
        obtain ⟨i, hi⟩ := (ncard_pos (toFinite _)).mp
          (by rw [hcomp.2.2 z]; exact (ncard_pos (toFinite _)).mpr ⟨0, hz⟩)
        exact ⟨i, hi⟩
      have hx_pair : ∀ i, x ∈ A i → ∃ u, u ≠ x ∧ u ≠ y ∧ A i = {x, u} := fun i hxi ↦ by
        obtain ⟨u, hux, hAi⟩ := exists_pair_of_mem_of_ncard_eq_two (hcomp.1 i).finite
          ((hcomp.1 i).ncard_eq_rank.trans hr) hxi
        exact ⟨u, hux, fun huy ↦ hmatch i 0 (by rw [hAi, huy, hB0]), hAi⟩
      have hy_pair : ∀ j, y ∈ A j → ∃ v, v ≠ y ∧ v ≠ x ∧ A j = {y, v} := fun j hyj ↦ by
        obtain ⟨v, hvy, hAj⟩ := exists_pair_of_mem_of_ncard_eq_two (hcomp.1 j).finite
          ((hcomp.1 j).ncard_eq_rank.trans hr) hyj
        exact ⟨v, hvy, fun hvx ↦ hmatch j 0 (by rw [hAj, hvx, pair_comm, hB0]), hAj⟩
      have hne_pair : ∀ {a b : α}, M.IsBase {a, b} → a ≠ b := fun hB h ↦ by
        have hc := hB.ncard_eq_rank.trans hr; rw [h, pair_eq_singleton] at hc; simp at hc
      by_cases hdir : ∃ (i j : Fin (k + 1)) (u v : α),
          A i = {x, u} ∧ A j = {y, v} ∧ M.IsBase {u, v}
      · obtain ⟨i, j, u, v, hAi, hAj, huvB⟩ := hdir
        have hux := (hne_pair (hAi ▸ hcomp.1 i)).symm; have hyv := hne_pair (hAj ▸ hcomp.1 j)
        have huy : u ≠ y := fun h ↦ hmatch i 0 (by rw [hAi, h, hB0])
        have hij : i ≠ j := fun h ↦
          (hAi ▸ h ▸ hAj ▸ mem_insert y {v} : y ∈ ({x, u} : Set α)).elim hxy.symm huy.symm
        classical
        let A₁ := Function.update (Function.update A i (B 0)) j {u, v}
        have hseq1 : M.IsTupleSymmExchangeSeq A A₁ ![A, A₁] := IsTupleSymmExchangeSeq.of_step
          ⟨i, j, hij, by
            simp only [A₁, Function.update_of_ne hij, Function.update_self, hAi, hAj, hB0]
            exact isSymmExchangeStep_pair_swap hux huy (hne_pair huvB) hxy hyv
              (hB0 ▸ hcomp.2.1 0) huvB, fun l hli hlj ↦ by simp [A₁, hli, hlj]⟩
        obtain ⟨σ, q, P, hP⟩ := exists_perm_tupleSeq_of_eq_apply
          ((hseq1.compatibleBaseTuples hcomp.1).symm.trans hcomp)
          (show A₁ i = B 0 by simp [A₁, hij]) ih
        exact ⟨σ, 1 + q, _, hseq1.trans hP⟩
      · push Not at hdir
        obtain ⟨i₀, hi₀⟩ := hexA x (hB0 ▸ mem_insert x {y})
        obtain ⟨j₀, hj₀⟩ := hexA y (hB0 ▸ mem_insert_of_mem x rfl)
        obtain ⟨u₀, hu₀x, hu₀y, hAi₀⟩ := hx_pair i₀ hi₀
        obtain ⟨v₀, hv₀y, hv₀x, hAj₀⟩ := hy_pair j₀ hj₀
        have hind : ∀ {S : Set α} {a : α}, M.IsBase S → a ∈ S → M.Indep {a} := fun hS ha ↦
          hS.indep.subset (singleton_subset_iff.mpr ha)
        have hxI := hind (hcomp.2.1 0) (hB0 ▸ mem_insert x {y})
        have hyI := hind (hcomp.2.1 0) (hB0 ▸ mem_insert_of_mem x rfl)
        have hu₀I := hind (hcomp.1 i₀) (hAi₀ ▸ mem_insert_of_mem x rfl)
        have hv₀I := hind (hcomp.1 j₀) (hAj₀ ▸ mem_insert_of_mem y rfl)
        have hv₀P : v₀ ∈ M.closure {u₀} := by
          by_contra hnot; exact hdir i₀ j₀ u₀ v₀ hAi₀ hAj₀
            ((isBase_pair_iff_notMem_closure_of_rank_two hfin hr hu₀I hv₀I).mpr hnot)
        have hcl_v₀ := closure_singleton_eq_of_mem hfin hu₀I hv₀I hv₀P
        have hB0P : ∀ z ∈ B 0, z ∉ M.closure {u₀} := fun z hz ↦ by
          rw [hB0] at hz; rcases hz with rfl | rfl
          · exact (isBase_pair_iff_notMem_closure_of_rank_two hfin hr hu₀I hxI).mp
              (by rw [pair_comm, ← hAi₀]; exact hcomp.1 i₀)
          · rw [← hcl_v₀]; exact (isBase_pair_iff_notMem_closure_of_rank_two hfin hr hv₀I hyI).mp
              (by rw [pair_comm, ← hAj₀]; exact hcomp.1 j₀)
        obtain ⟨l, hlP⟩ := exists_disjoint_closure_of_rank_two hfin hr hcomp hu₀I hB0P
        have hxl : x ∉ A l := fun h ↦ by
          obtain ⟨u, -, -, hAl⟩ := hx_pair l h
          have huI := hind (hcomp.1 l) (hAl ▸ mem_insert_of_mem x rfl)
          exact hlP u (hAl ▸ mem_insert_of_mem x rfl) (hcl_v₀ ▸ by
            by_contra hnot; refine hdir l j₀ u v₀ hAl hAj₀ ?_; rw [pair_comm]
            exact (isBase_pair_iff_notMem_closure_of_rank_two hfin hr hv₀I huI).mpr hnot)
        have hyl : y ∉ A l := fun h ↦ by
          obtain ⟨v, -, -, hAl⟩ := hy_pair l h
          have hvI := hind (hcomp.1 l) (hAl ▸ mem_insert_of_mem y rfl)
          exact hlP v (hAl ▸ mem_insert_of_mem y rfl) (by
            by_contra hnot; exact hdir i₀ l u₀ v hAi₀ hAl
              ((isBase_pair_iff_notMem_closure_of_rank_two hfin hr hu₀I hvI).mpr hnot))
        have hli₀ : l ≠ i₀ := fun h ↦ hxl (h ▸ hi₀); have hlj₀ : l ≠ j₀ := fun h ↦ hyl (h ▸ hj₀)
        have hi₀j₀ : i₀ ≠ j₀ := fun h ↦
          (hAi₀ ▸ h ▸ hj₀ : y ∈ ({x, u₀} : Set α)).elim hxy.symm hu₀y.symm
        obtain ⟨w₀, z₀, hw₀z₀, hAl₀⟩ := Set.encard_eq_two.mp
          (by rw [(hcomp.1 l).encard_eq_eRank, ← M.cast_rank_eq, hr]; rfl : (A l).encard = 2)
        obtain ⟨w, z, hwz, hAl, hwclx⟩ : ∃ w z, w ≠ z ∧ A l = {w, z} ∧ w ∉ M.closure {x} := by
          by_cases hw : w₀ ∈ M.closure {x}
          · exact ⟨z₀, w₀, hw₀z₀.symm, hAl₀.trans (pair_comm w₀ z₀), fun hz ↦
              not_subset_closure_singleton_of_rank_two hfin hr hxI (hcomp.1 l)
                (by rw [hAl₀]; exact pair_subset hw hz)⟩
          · exact ⟨w₀, z₀, hw₀z₀, hAl₀, hw⟩
        have hwI := hind (hcomp.1 l) (hAl ▸ mem_insert w {z})
        have hzI := hind (hcomp.1 l) (hAl ▸ mem_insert_of_mem w rfl)
        have hwP := hlP w (hAl ▸ mem_insert w {z})
        have hzP := hlP z (hAl ▸ mem_insert_of_mem w rfl)
        have hxwB := (isBase_pair_iff_notMem_closure_of_rank_two hfin hr hxI hwI).mpr hwclx
        have hu₀zB := (isBase_pair_iff_notMem_closure_of_rank_two hfin hr hu₀I hzI).mpr hzP
        have hwv₀B : M.IsBase {w, v₀} := pair_comm v₀ w ▸
          (isBase_pair_iff_notMem_closure_of_rank_two hfin hr hv₀I hwI).mpr (hcl_v₀.symm ▸ hwP)
        have hu₀cl : u₀ ∈ M.closure {u₀} := M.mem_closure_of_mem' rfl (hu₀I.subset_ground rfl)
        have hwx : w ≠ x := fun h ↦ hxl (hAl ▸ h ▸ mem_insert w {z})
        have hwy : w ≠ y := fun h ↦ hyl (hAl ▸ h ▸ mem_insert w {z})
        classical
        let A₁ := Function.update (Function.update A i₀ {x, w}) l {u₀, z}
        let A₂ := Function.update (Function.update A₁ i₀ (B 0)) j₀ {w, v₀}
        have hstep1 : M.IsTupleSymmExchangeStep A A₁ := ⟨i₀, l, hli₀.symm, by
          simp only [A₁, Function.update_of_ne hli₀.symm, Function.update_self, hAi₀, hAl]
          exact isSymmExchangeStep_pair_swap hu₀x (fun h ↦ hwP (h ▸ hu₀cl))
            (fun h ↦ hzP (h ▸ hu₀cl)) hwx.symm hwz hxwB hu₀zB,
          fun m hmi hml ↦ by simp [A₁, hmi, hml]⟩
        have hstep2 : M.IsTupleSymmExchangeStep A₁ A₂ := ⟨i₀, j₀, hi₀j₀, by
          have hA1i : A₁ i₀ = {x, w} := by simp [A₁, hli₀.symm]
          have hA1j : A₁ j₀ = {y, v₀} := by simp [A₁, hlj₀.symm, hi₀j₀.symm, hAj₀]
          simp only [A₂, Function.update_of_ne hi₀j₀, Function.update_self, hA1i, hA1j, hB0]
          exact isSymmExchangeStep_pair_swap hwx hwy (fun h ↦ hwP (h ▸ hv₀P)) hxy hv₀y.symm
            (hB0 ▸ hcomp.2.1 0) hwv₀B, fun m hmi hmj ↦ by simp [A₂, hmi, hmj]⟩
        have hseq12 := (IsTupleSymmExchangeSeq.of_step hstep1).trans
          (IsTupleSymmExchangeSeq.of_step hstep2)
        obtain ⟨σ, q, P, hP⟩ := exists_perm_tupleSeq_of_eq_apply
          ((hseq12.compatibleBaseTuples hcomp.1).symm.trans hcomp)
          (show A₂ i₀ = B 0 by simp [A₂, hi₀j₀]) ih
        exact ⟨σ, (1 + 1) + q, _, hseq12.trans hP⟩

end LowRank

/-! ### 8. Concrete Non-Vacuity and Sharpness Witnesses on `unif 2 4` -/

section Witnesses

private lemma unif_two_four_isBase_pair {a b : Fin 4} (hab : a ≠ b) :
    (unif 2 4).IsBase ({a, b} : Set (Fin 4)) := by
  simp [unif_isBase_iff (by omega : 2 ≤ 4), encard_pair hab]

private lemma unif_two_four_step {x u y v : Fin 4} (hux : u ≠ x) (huy : u ≠ y) (huv : u ≠ v)
    (hxy : x ≠ y) (hyv : y ≠ v) :
    (unif 2 4).IsSymmExchangeStep ({x, u} : Set (Fin 4)) {y, v} {x, y} {u, v} :=
  isSymmExchangeStep_pair_swap hux huy huv hxy hyv
    (unif_two_four_isBase_pair hxy) (unif_two_four_isBase_pair huv)

/-- Positive non-vacuity witness on `unif 2 4`: an explicit `2`-step symmetric basis exchange
sequence transforming `({0, 1}, {2, 3})` to `({2, 3}, {0, 1})`. -/
theorem unif_two_four_isSymmExchangeSeq_witness :
    (unif 2 4).IsSymmExchangeSeq ({0, 1} : Set (Fin 4)) {2, 3} {2, 3} {0, 1}
      ![({0, 1}, {2, 3}), ({0, 2}, {1, 3}), ({2, 3}, {0, 1})] := by
  refine ⟨rfl, rfl, fun i ↦ ?_⟩; fin_cases i
  · dsimp only; exact unif_two_four_step (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only; rw [pair_comm (0 : Fin 4) 2, pair_comm (1 : Fin 4) 3]
    exact unif_two_four_step (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Length sharpness on `unif 2 4`: no symmetric basis exchange sequence of length `q < 2`
transforms `({0, 1}, {2, 3})` to `({2, 3}, {0, 1})`. -/
theorem unif_two_four_not_isSymmExchangeSeq_of_lt_two {q : ℕ} (hq : q < 2)
    (P : Fin (q + 1) → Set (Fin 4) × Set (Fin 4)) :
    ¬ (unif 2 4).IsSymmExchangeSeq ({0, 1} : Set (Fin 4)) {2, 3} {2, 3} {0, 1} P := by
  intro hP; have hle := hP.ncard_sdiff_le
  rw [show ({0, 1} : Set (Fin 4)) \ {2, 3} = {0, 1} by ext x; fin_cases x <;> simp [Fin.ext_iff],
    ncard_pair (by decide : (0 : Fin 4) ≠ 1)] at hle; omega

/-- Compatibility sharpness on `unif 2 4`: `{0, 1}`, `{2, 3}`, and `{0, 2}` are bases of
`unif 2 4`, yet the incompatible basis pairs `({0, 1}, {2, 3})` and `({0, 1}, {0, 2})` admit no
symmetric basis exchange sequence of any length. -/
theorem unif_two_four_not_isSymmExchangeSeq_incompatible :
    (unif 2 4).IsBase ({0, 1} : Set (Fin 4)) ∧ (unif 2 4).IsBase ({2, 3} : Set (Fin 4)) ∧
      (unif 2 4).IsBase ({0, 2} : Set (Fin 4)) ∧
      ¬ ∃ (q : ℕ) (P : Fin (q + 1) → Set (Fin 4) × Set (Fin 4)),
        (unif 2 4).IsSymmExchangeSeq ({0, 1} : Set (Fin 4)) {2, 3} {0, 1} {0, 2} P := by
  have h01 := unif_two_four_isBase_pair (by decide : (0 : Fin 4) ≠ 1)
  have h23 := unif_two_four_isBase_pair (by decide : (2 : Fin 4) ≠ 3)
  refine ⟨h01, h23, unif_two_four_isBase_pair (by decide), ?_⟩; rintro ⟨q, P, hP⟩
  have hmem : (0 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) ∩ {0, 2} := by simp
  rw [← (hP.compatibleBasePairs h01 h23).2.2.2.2.1] at hmem; simp at hmem

/-- Positive `3`-tuple non-vacuity witness on `unif 2 4`: an explicit `2`-step tuple symmetric
basis exchange sequence transforming `![{0, 1}, {0, 2}, {2, 3}]` to
`![{0, 2}, {0, 3}, {1, 2}]`. -/
theorem unif_two_four_isTupleSymmExchangeSeq_witness :
    (unif 2 4).IsTupleSymmExchangeSeq
      (![({0, 1} : Set (Fin 4)), {0, 2}, {2, 3}]) (![({0, 2} : Set (Fin 4)), {0, 3}, {1, 2}])
      ![![{0, 1}, {0, 2}, {2, 3}], ![{0, 2}, {0, 2}, {1, 3}], ![{0, 2}, {0, 3}, {1, 2}]] := by
  refine ⟨rfl, rfl, fun m ↦ ?_⟩; fin_cases m
  · refine ⟨0, 2, by decide, ?_, fun l hl0 hl2 ↦ by fin_cases l <;> simp_all⟩
    dsimp only; exact unif_two_four_step (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨1, 2, by decide, ?_, fun l hl1 hl2 ↦ by fin_cases l <;> simp_all⟩
    dsimp only; rw [pair_comm (1 : Fin 4) 3, pair_comm (1 : Fin 4) 2]
    exact unif_two_four_step (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Multiplicity sharpness for `3`-tuples on `unif 2 4`: incompatible `3`-tuples of bases
`![{0, 1}, {0, 2}, {2, 3}]` and `![{0, 1}, {0, 2}, {0, 3}]` admit no tuple symmetric basis
exchange sequence of any length (even up to coordinate permutation). -/
theorem unif_two_four_not_isTupleSymmExchangeSeq_incompatible :
    ¬ ∃ (σ : Equiv.Perm (Fin 3)) (q : ℕ) (P : Fin (q + 1) → Fin 3 → Set (Fin 4)),
      (unif 2 4).IsTupleSymmExchangeSeq (![({0, 1} : Set (Fin 4)), {0, 2}, {2, 3}])
        ((![({0, 1} : Set (Fin 4)), {0, 2}, {0, 3}]) ∘ σ) P := by
  rintro ⟨σ, q, P, hP⟩; have hcomp := hP.ncard_mem_eq 0
  simp only [Function.comp_apply] at hcomp; rw [ncard_mem_comp_perm] at hcomp
  rw [show {i : Fin 3 | (0 : Fin 4) ∈ ![({0, 1} : Set (Fin 4)), {0, 2}, {2, 3}] i} = {0, 1} by
      ext i; fin_cases i <;> simp [Fin.ext_iff],
    show {i : Fin 3 | (0 : Fin 4) ∈ ![({0, 1} : Set (Fin 4)), {0, 2}, {0, 3}] i} = Set.univ by
      ext i; fin_cases i <;> simp [Fin.ext_iff],
    ncard_pair (by decide : (0 : Fin 3) ≠ 1), ncard_univ, Nat.card_fin] at hcomp; omega

end Witnesses

end Matroid
