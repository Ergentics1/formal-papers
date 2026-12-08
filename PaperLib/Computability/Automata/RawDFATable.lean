/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.AutomaticStructure

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Computability.Primrec.Bitwise

/-!
# Primitive Recursive Transition-Table Combinators for Synchronous Automata

This module implements explicit transition-table (`RawTable`) counterparts of the finite-automaton
constructions used for automatic structures and first-order counting logic, together with proofs
that each table combinator is primitive recursive and faithfully simulates the corresponding
`FinDFA` operation under base-`(k + 1)` tuple alphabet coding (`tupleOptionEquiv`).

## Main declarations

* `Computability.RawDFATable.RawTable`, `Computability.RawDFATable.tupleOptionEquiv`,
  `Computability.RawDFATable.TableMatches`.
* Raw transition-table combinators `rawFalsum`, `rawProd`, `rawReindexPair`, `rawConvWordDFA`,
  `rawLiftLast`, `rawTailCountVec`, `rawHasInfTail`, `rawShortTailSumOdd`, `rawSubsetProj`,
  `rawProjLastDFA`, `rawProjInfDFA`, `rawComplRelDFA`, `rawInterRelDFA`, `rawParityDFA`,
  `rawProjOddDFA`, `rawProjEvenDFA`, `rawCanonicalDomainDFA`, `rawCompileStep`, and `rawDecide`.
* `Computability.RawDFATable.primrec₂_rawDecide`: uniform primitive recursiveness of the raw
  postfix formula-compilation and sentence-evaluation pipeline.
-/

@[expose] public section

namespace Computability.RawDFATable

/-- Explicit raw DFA transition table `(stateCount, rows, start, accept)`. -/
abbrev RawTable := ℕ × List (List ℕ) × ℕ × List Bool

/-- Transition lookup in a raw transition table, defaulting to `0` out of bounds. -/
def rawStep (T : RawTable) (q j : ℕ) : ℕ :=
  (T.2.1.getD q []).getD j 0

/-- Acceptance lookup in a raw transition table, defaulting to `false` out of bounds. -/
def rawAcc (T : RawTable) (q : ℕ) : Bool :=
  T.2.2.2.getD q false

/-- Little-endian bit packing of a Boolean list into a natural number. -/
def packBits (l : List Bool) : ℕ :=
  l.foldr (fun b acc ↦ (if b then 1 else 0) + 2 * acc) 0

/-- Extracts the `i`-th base-`(k + 1)` digit of a tuple alphabet code `c`. -/
def coordDigit (k n c i : ℕ) : ℕ :=
  (c / (k + 1) ^ (n - 1 - i)) % (k + 1)

private theorem val_finProdFinEquiv {m n : ℕ} (x : Fin m) (y : Fin n) :
    (finProdFinEquiv (x, y)).val = x.val * n + y.val := by
  change y.val + n * x.val = x.val * n + y.val
  rw [Nat.add_comm, Nat.mul_comm]

private theorem val_finProdFinEquiv_symm_fst {m n : ℕ} (z : Fin (m * n)) :
    (finProdFinEquiv.symm z).1.val = z.val / n := rfl

private theorem val_finProdFinEquiv_symm_snd {m n : ℕ} (z : Fin (m * n)) :
    (finProdFinEquiv.symm z).2.val = z.val % n := rfl

private theorem val_pairOptionFinEquiv {k : ℕ} (a b : Option (Fin k)) :
    (pairOptionFinEquiv k (a, b)).val =
      (optionFinSuccEquiv k a).val * (k + 1) + (optionFinSuccEquiv k b).val := by
  rw [pairOptionFinEquiv_def]
  exact val_finProdFinEquiv (optionFinSuccEquiv k a) (optionFinSuccEquiv k b)

private theorem primrec_if_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x ↦ if c x then f x else g x :=
  (Primrec.ite (Primrec.eq.comp hc (Primrec.const true)) hf hg).of_eq fun x ↦ by
    cases c x <;> rfl

private theorem primrec_map_range {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → ℕ → β} (hn : Primrec n) (hf : Primrec fun p : α × ℕ ↦ f p.1 p.2) :
    Primrec fun x ↦ (List.range (n x)).map (f x) :=
  Primrec.list_map (Primrec.list_range.comp hn) hf

private theorem primrec_map_range₂ {α β : Type*} [Primcodable α] [Primcodable β]
    {N A : α → ℕ} {f : α → ℕ → ℕ → β} (hN : Primrec N) (hA : Primrec A)
    (hf : Primrec fun y : (α × ℕ) × ℕ ↦ f y.1.1 y.1.2 y.2) :
    Primrec fun x ↦ (List.range (N x)).map fun q ↦ (List.range (A x)).map fun c ↦ f x q c :=
  primrec_map_range hN (primrec_map_range (hA.comp Primrec.fst) hf)

private theorem primrec_any_range {α : Type*} [Primcodable α]
    {n : α → ℕ} {p : α → ℕ → Bool} (hn : Primrec n) (hp : Primrec fun x : α × ℕ ↦ p x.1 x.2) :
    Primrec fun x ↦ (List.range (n x)).any (p x) :=
  Primrec.list_any (Primrec.list_range.comp hn) hp

private theorem primrec_sum_range {α : Type*} [Primcodable α]
    {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (hf : Primrec fun p : α × ℕ ↦ f p.1 p.2) :
    Primrec fun x ↦ ((List.range (n x)).map (f x)).sum :=
  Primrec.list_sum (primrec_map_range hn hf)

private theorem primrec_iterate {α β : Type*} [Primcodable α] [Primcodable β]
    {m : α → ℕ} {init : α → β} {step : α → β → β}
    (hm : Primrec m) (hinit : Primrec init) (hstep : Primrec fun p : α × β ↦ step p.1 p.2) :
    Primrec fun x ↦ (step x)^[m x] (init x) :=
  (Primrec.nat_rec' hm hinit
    (Primrec.to₂ (hstep.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))))).of_eq fun x ↦ by
      induction m x with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact congrArg (step x) ih

private theorem primrec_tStart {α : Type*} [Primcodable α] {T : α → RawTable} (h : Primrec T) :
    Primrec fun x ↦ (T x).2.2.1 := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp h

private theorem primrec_tAcc {α : Type*} [Primcodable α] {T : α → RawTable} (h : Primrec T) :
    Primrec fun x ↦ (T x).2.2.2 := (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp h

private theorem primrec_rawStep {α : Type*} [Primcodable α]
    {T : α → RawTable} {q j : α → ℕ} (hT : Primrec T) (hq : Primrec q) (hj : Primrec j) :
    Primrec fun x ↦ rawStep (T x) (q x) (j x) :=
  (Primrec.list_getD 0).comp
    ((Primrec.list_getD []).comp ((Primrec.fst.comp Primrec.snd).comp hT) hq) hj

private theorem primrec_rawAcc {α : Type*} [Primcodable α]
    {T : α → RawTable} {q : α → ℕ} (hT : Primrec T) (hq : Primrec q) :
    Primrec fun x ↦ rawAcc (T x) (q x) :=
  (Primrec.list_getD false).comp (primrec_tAcc hT) hq

private theorem primrec_packBits : Primrec packBits :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.to₂ (Primrec.nat_add.comp
      (primrec_if_bool (Primrec.fst.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))))

private theorem primrec_startBitmask :
    Primrec fun T : RawTable ↦ packBits ((List.range T.1).map fun q ↦ decide (q = T.2.2.1)) :=
  primrec_packBits.comp (primrec_map_range Primrec.fst
    ((Primrec.eq.comp Primrec.snd (primrec_tStart Primrec.fst)).decide))

private theorem primrec_packBitEntry {bitFn : ℕ → RawTable → ℕ → ℕ → ℕ → Bool}
    (hbit : Primrec fun x : (ℕ × RawTable) × (ℕ × ℕ × ℕ) ↦
      bitFn x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :
    Primrec fun y : (ℕ × RawTable) × (ℕ × ℕ) ↦
      packBits ((List.range y.1.2.1).map fun q' ↦ bitFn y.1.1 y.1.2 y.2.1 y.2.2 q') := by
  have hN : Primrec fun y : (ℕ × RawTable) × (ℕ × ℕ) ↦ y.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  refine primrec_packBits.comp ?_
  refine primrec_map_range hN ?_
  exact hbit.comp
    ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))

private theorem primrec_packBitRows {bitFn : ℕ → RawTable → ℕ → ℕ → ℕ → Bool}
    (hbit : Primrec fun x : (ℕ × RawTable) × (ℕ × ℕ × ℕ) ↦
      bitFn x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :
    Primrec fun x : (ℕ × ℕ) × RawTable ↦
      (List.range (2 ^ x.2.1)).map fun mask ↦
        (List.range ((x.1.1 + 1) ^ x.1.2)).map fun a ↦
          packBits ((List.range x.2.1).map fun q' ↦ bitFn x.1.1 x.2 mask a q') := by
  let X := (ℕ × ℕ) × RawTable
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have h2N : Primrec fun x : X ↦ 2 ^ x.2.1 :=
    Primrec.nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)
  have hA : Primrec fun x : X ↦ (x.1.1 + 1) ^ x.1.2 :=
    Primrec.nat_pow.comp (Primrec.succ.comp hk) hn
  refine primrec_map_range₂ h2N hA ?_
  have hx : Primrec fun y : (X × ℕ) × ℕ ↦ y.1.1 := Primrec.fst.comp Primrec.fst
  exact (primrec_packBitEntry hbit).comp
    (((hk.comp hx).pair (Primrec.snd.comp hx)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

private theorem primrec_coordDigit {α : Type*} [Primcodable α]
    {k n c i : α → ℕ} (hk : Primrec k) (hn : Primrec n) (hc : Primrec c) (hi : Primrec i) :
    Primrec fun x ↦ coordDigit (k x) (n x) (c x) (i x) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp hc
      (Primrec.nat_pow.comp (Primrec.succ.comp hk)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp hn (Primrec.const 1)) hi)))
    (Primrec.succ.comp hk)

/-- Indexing into `(List.range N).map f` at any `i < N` returns `f i`. -/
theorem getD_map_range {β : Type*} (N : ℕ) (f : ℕ → β) (d : β) {i : ℕ} (hi : i < N) :
    ((List.range N).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem map_range_eq_ofFn {β : Type*} (N : ℕ) (f : ℕ → β) :
    (List.range N).map f = List.ofFn fun i : Fin N ↦ f i.val :=
  List.ext_getElem (by simp) fun i hi _ ↦ by simp

/-- `packBits` on `(List.range N).map f` agrees with `FinDFA.boolFunEquivFin N S`. -/
theorem packBits_map_range (N : ℕ) (f : ℕ → Bool) (S : Fin N → Bool)
    (h : ∀ i : Fin N, f i.val = S i) :
    packBits ((List.range N).map f) = (FinDFA.boolFunEquivFin N S).val := by
  rw [packBits, map_range_eq_ofFn, FinDFA.val_boolFunEquivFin]
  congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by
    have hi' : i < N := by simpa using hi
    simp [h ⟨i, hi'⟩]

/-- Sum of `(List.range N).map f` equals `∑ i ∈ Finset.range N, f i`. -/
theorem sum_map_range_eq_finset_sum (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- Sum of `(List.range N).map f` equals `∑ i : Fin N, f i.val`. -/
theorem sum_map_range_eq_fin_sum (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ i : Fin N, f i.val := by
  rw [sum_map_range_eq_finset_sum]
  refine Finset.sum_bij (fun i hi ↦ (⟨i, Finset.mem_range.mp hi⟩ : Fin N))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i _ ↦ ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩) (fun _ _ ↦ rfl)

private theorem any_range_eq_decide_exists (N : ℕ) (p : ℕ → Bool) :
    (List.range N).any p = decide (∃ i : Fin N, p i.val = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨i, hi, hp⟩ ↦ ⟨⟨i, hi⟩, hp⟩, fun ⟨i, hp⟩ ↦ ⟨i.val, i.isLt, hp⟩⟩

/-- Base-`(k + 1)` big-endian encoding of `n`-tuples of padded letters `Fin n → Option (Fin k)`,
with `Fin.last n` as the least significant digit. -/
def tupleOptionEquiv (k : ℕ) : (n : ℕ) → (Fin n → Option (Fin k)) ≃ Fin ((k + 1) ^ n)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, Nat.one_pos⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun _ ↦ funext fun i ↦ i.elim0
      right_inv := fun j ↦ Fin.ext (Nat.lt_one_iff.mp j.isLt).symm }
  | n + 1 =>
    { toFun := fun a ↦
        finProdFinEquiv (tupleOptionEquiv k n (fun i ↦ a i.castSucc),
          optionFinSuccEquiv k (a (Fin.last n)))
      invFun := fun j ↦
        let p := finProdFinEquiv.symm j
        Fin.snoc (α := fun _ ↦ Option (Fin k))
          ((tupleOptionEquiv k n).symm p.1) ((optionFinSuccEquiv k).symm p.2)
      left_inv := fun a ↦ by
        simp only [Equiv.symm_apply_apply]
        funext i
        refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp
      right_inv := fun j ↦ by
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Equiv.apply_symm_apply, Prod.mk.eta]
        exact finProdFinEquiv.apply_symm_apply j }

/-- Extending a tuple with `Fin.snoc` shifts the base-`(k + 1)` code by `k + 1` and adds the
new least-significant digit. -/
theorem tupleOptionEquiv_snoc (k n : ℕ) (a : Fin n → Option (Fin k))
    (b : Option (Fin k)) :
    (tupleOptionEquiv k (n + 1) (Fin.snoc a b)).val =
      (tupleOptionEquiv k n a).val * (k + 1) + (optionFinSuccEquiv k b).val := by
  have h : (tupleOptionEquiv k (n + 1) (Fin.snoc a b)).val =
      (finProdFinEquiv (tupleOptionEquiv k n (fun i ↦ (Fin.snoc (α := fun _ ↦ Option (Fin k)) a b)
        i.castSucc),
        optionFinSuccEquiv k ((Fin.snoc (α := fun _ ↦ Option (Fin k)) a b) (Fin.last n)))).val :=
    rfl
  rw [h, val_finProdFinEquiv]; simp

private theorem optionFinSuccEquiv_tupleOptionEquiv_symm (k : ℕ) :
    ∀ (n : ℕ) (j : Fin ((k + 1) ^ n)) (i : Fin n),
      (optionFinSuccEquiv k ((tupleOptionEquiv k n).symm j i)).val = coordDigit k n j.val i.val
  | 0, _, i => i.elim0
  | n + 1, j, i => by
    let j' : Fin ((k + 1) ^ n * (k + 1)) := j
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · have h : (tupleOptionEquiv k (n + 1)).symm j (Fin.last n) =
          (optionFinSuccEquiv k).symm (finProdFinEquiv.symm j').2 :=
        Fin.snoc_last (α := fun _ ↦ Option (Fin k)) _ _
      rw [h, Equiv.apply_symm_apply, val_finProdFinEquiv_symm_snd j']
      simp [coordDigit, j']
    · have h : (tupleOptionEquiv k (n + 1)).symm j r.castSucc =
          (tupleOptionEquiv k n).symm (finProdFinEquiv.symm j').1 r :=
        Fin.snoc_castSucc (α := fun _ ↦ Option (Fin k)) _ _ r
      rw [h, optionFinSuccEquiv_tupleOptionEquiv_symm k n (finProdFinEquiv.symm j').1 r,
        coordDigit, coordDigit, val_finProdFinEquiv_symm_fst j', Fin.val_castSucc]
      have hpow : (k + 1) ^ (n + 1 - 1 - r.val) = (k + 1) * (k + 1) ^ (n - 1 - r.val) := by
        rw [show n + 1 - 1 - r.val = (n - 1 - r.val) + 1 by omega, Nat.pow_succ']
      rw [hpow, Nat.div_div_eq_div_mul]

private theorem tupleOptionEquiv_symm_all_isNone (k : ℕ) :
    ∀ (n : ℕ) (j : Fin ((k + 1) ^ n)),
      ((List.finRange n).all fun i ↦ ((tupleOptionEquiv k n).symm j i).isNone) =
        decide (j.val = 0)
  | 0, j => by
    have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    simp [hj]
  | n + 1, j => by
    let j' : Fin ((k + 1) ^ n * (k + 1)) := j
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Option.isNone_iff_eq_none,
      decide_eq_true_eq]
    constructor
    · intro hall
      have hlast : (tupleOptionEquiv k (n + 1)).symm j (Fin.last n) = none := hall (Fin.last n)
      have hmod : j.val % (k + 1) = 0 := by
        have h1 := optionFinSuccEquiv_tupleOptionEquiv_symm k (n + 1) j (Fin.last n)
        rw [hlast] at h1
        simpa [coordDigit] using h1.symm
      have hdiv : j.val / (k + 1) = 0 := by
        have hprev := tupleOptionEquiv_symm_all_isNone k n (finProdFinEquiv.symm j').1
        have hall' : ∀ r : Fin n,
            (tupleOptionEquiv k n).symm (finProdFinEquiv.symm j').1 r = none := fun r ↦ by
          have hr : (tupleOptionEquiv k (n + 1)).symm j r.castSucc =
              (tupleOptionEquiv k n).symm (finProdFinEquiv.symm j').1 r :=
            Fin.snoc_castSucc (α := fun _ ↦ Option (Fin k)) _ _ r
          rw [← hr]; exact hall r.castSucc
        have ht : ((List.finRange n).all fun r ↦
            ((tupleOptionEquiv k n).symm (finProdFinEquiv.symm j').1 r).isNone) = true :=
          List.all_eq_true.mpr fun r _ ↦ Option.isNone_iff_eq_none.mpr (hall' r)
        rw [ht] at hprev
        exact of_decide_eq_true hprev.symm
      have hdm := Nat.div_add_mod j.val (k + 1)
      rw [hdiv, hmod] at hdm; omega
    · intro hj0 i
      have h1 : (optionFinSuccEquiv k ((tupleOptionEquiv k (n + 1)).symm j i)).val = 0 := by
        rw [optionFinSuccEquiv_tupleOptionEquiv_symm, coordDigit, hj0, Nat.zero_div, Nat.zero_mod]
      have h2 : optionFinSuccEquiv k ((tupleOptionEquiv k (n + 1)).symm j i) = 0 := Fin.ext h1
      simpa using congrArg (optionFinSuccEquiv k).symm h2

/-- A unary tail letter `Fin.snoc (fun _ ↦ none) (some c)` has code `c.val + 1`. -/
theorem tupleOptionEquiv_snoc_none_some (k n : ℕ) (c : Fin k) :
    (tupleOptionEquiv k (n + 1) (Fin.snoc (fun _ ↦ none) (some c))).val = c.val + 1 := by
  rw [tupleOptionEquiv_snoc]
  have hz : (tupleOptionEquiv k n (fun _ ↦ none)).val = 0 := by
    have h := tupleOptionEquiv_symm_all_isNone k n (tupleOptionEquiv k n (fun _ ↦ none))
    rw [Equiv.symm_apply_apply] at h
    have ht : ((List.finRange n).all fun _ : Fin n ↦ (none : Option (Fin k)).isNone) = true :=
      List.all_eq_true.mpr fun _ _ ↦ rfl
    rw [ht] at h
    exact of_decide_eq_true h.symm
  rw [hz]; simp

private theorem tupleOptionEquiv_one_some (k : ℕ) (c : Fin k) :
    (tupleOptionEquiv k 1 (fun _ ↦ some c)).val = c.val + 1 := by
  have h : (fun _ : Fin 1 ↦ (some c : Option (Fin k))) =
      Fin.snoc (fun _ : Fin 0 ↦ none) (some c) :=
    funext fun i ↦ by rw [Subsingleton.elim i (Fin.last 0), Fin.snoc_last]
  rw [h]; exact tupleOptionEquiv_snoc_none_some k 0 c

private theorem option_isNone_iff_optionFinSuccEquiv_zero {k : ℕ} (o : Option (Fin k)) :
    o.isNone = decide ((optionFinSuccEquiv k o).val = 0) := by
  cases o <;> simp

/-- Invariant asserting that raw transition table `T` faithfully represents `M : FinDFA α`
under alphabet bijection `e : α ≃ Fin A`. -/
def TableMatches {α : Type*} {A : ℕ} (e : α ≃ Fin A) (M : FinDFA α)
    (T : RawTable) : Prop :=
  T.1 = M.stateCount ∧
  T.2.1.length = M.stateCount ∧
  (∀ q : Fin M.stateCount, (T.2.1.getD q.val []).length = A ∧
    ∀ j : Fin A, rawStep T q.val j.val = (M.step q (e.symm j)).val) ∧
  T.2.2.1 = M.start.val ∧
  T.2.2.2.length = M.stateCount ∧
  (∀ q : Fin M.stateCount, rawAcc T q.val = M.accept q)

/-- Reading a transition from a matching raw table recovers `M.step`. -/
theorem TableMatches.step_eq {α : Type*} {A : ℕ} {e : α ≃ Fin A} {M : FinDFA α}
    {T : RawTable} (hT : TableMatches e M T) (q : Fin M.stateCount) (a : α) :
    rawStep T q.val (e a).val = (M.step q a).val := by
  simpa using (hT.2.2.1 q).2 (e a)

/-- Reading the start-state acceptance bit from a matching raw table recovers `M.evalBool []`. -/
theorem TableMatches.evalBool_nil {α : Type*} {A : ℕ} {e : α ≃ Fin A} {M : FinDFA α}
    {T : RawTable} (hT : TableMatches e M T) :
    rawAcc T T.2.2.1 = M.evalBool [] := by
  rw [hT.2.2.2.1, hT.2.2.2.2.2 M.start, FinDFA.evalBool_nil]

/-- `FinDFA.equivTableCodeOfEquiv e M` produces a matching raw table. -/
theorem tableMatches_equivTableCodeOfEquiv {α : Type*} {A : ℕ} (e : α ≃ Fin A)
    (M : FinDFA α) : TableMatches e M (FinDFA.equivTableCodeOfEquiv e M).1 := by
  rw [FinDFA.equivTableCodeOfEquiv_val]
  refine ⟨rfl, by simp, fun q ↦ ⟨by simp [List.getD_eq_getElem?_getD, q.isLt], fun j ↦ ?_⟩,
    rfl, by simp, fun q ↦ by simp [rawAcc, List.getD_eq_getElem?_getD, q.isLt]⟩
  simp [rawStep, List.getD_eq_getElem?_getD, q.isLt, j.isLt]

/-- Raw 1-state rejecting table over an alphabet of size `A`. -/
def rawFalsum (A : ℕ) : RawTable :=
  (1, [(List.range A).map fun _ ↦ 0], 0, [false])

private theorem primrec_rawFalsum : Primrec rawFalsum :=
  (Primrec.const 1).pair
    ((Primrec.list_cons.comp
        (primrec_map_range Primrec.id (Primrec.const 0)) (Primrec.const [])).pair
      ((Primrec.const 0).pair (Primrec.const [false])))

/-- `rawFalsum` matches the 1-state rejecting `FinDFA`. -/
theorem tableMatches_rawFalsum (k n : ℕ) :
    TableMatches (tupleOptionEquiv k n)
      (⟨1, fun q _ ↦ q, 0, fun _ ↦ false⟩ : FinDFA (Fin n → Option (Fin k)))
      (rawFalsum ((k + 1) ^ n)) := by
  refine ⟨rfl, rfl, fun q ↦ ?_, rfl, rfl, fun q ↦ ?_⟩
  · have hq : q = 0 := Fin.ext (Nat.lt_one_iff.mp q.isLt)
    subst hq; exact ⟨by simp [rawFalsum], fun j ↦ by simp [rawFalsum, rawStep]⟩
  · have hq : q = 0 := Fin.ext (Nat.lt_one_iff.mp q.isLt)
    subst hq; rfl

/-- Raw product table combining two tables with Boolean acceptance operation `op`. -/
def rawProd (op : Bool → Bool → Bool) (A : ℕ) (T₁ T₂ : RawTable) : RawTable :=
  let N₁ := T₁.1; let N₂ := T₂.1
  (N₁ * N₂,
   (List.range (N₁ * N₂)).map fun q ↦
     (List.range A).map fun j ↦
       rawStep T₁ (q / N₂) j * N₂ + rawStep T₂ (q % N₂) j,
   T₁.2.2.1 * N₂ + T₂.2.2.1,
   (List.range (N₁ * N₂)).map fun q ↦ op (rawAcc T₁ (q / N₂)) (rawAcc T₂ (q % N₂)))

private theorem primrec_rawProd (op : Bool → Bool → Bool) :
    Primrec fun x : ℕ × RawTable × RawTable ↦ rawProd op x.1 x.2.1 x.2.2 := by
  let X := ℕ × RawTable × RawTable
  have hT1 : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hT2 : Primrec fun x : X ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have hN2 : Primrec fun x : X ↦ x.2.2.1 := Primrec.fst.comp hT2
  have hN : Primrec fun x : X ↦ x.2.1.1 * x.2.2.1 := Primrec.nat_mul.comp (Primrec.fst.comp hT1) hN2
  have hrows : Primrec fun x : X ↦
      (List.range (x.2.1.1 * x.2.2.1)).map fun q ↦ (List.range x.1).map fun j ↦
        rawStep x.2.1 (q / x.2.2.1) j * x.2.2.1 + rawStep x.2.2 (q % x.2.2.1) j := by
    refine primrec_map_range₂ hN Primrec.fst ?_
    have hx : Primrec fun y : (X × ℕ) × ℕ ↦ y.1.1 := Primrec.fst.comp Primrec.fst
    have hq : Primrec fun y : (X × ℕ) × ℕ ↦ y.1.2 := Primrec.snd.comp Primrec.fst
    have hN2' := hN2.comp hx
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (primrec_rawStep (hT1.comp hx) (Primrec.nat_div.comp hq hN2') Primrec.snd) hN2')
      (primrec_rawStep (hT2.comp hx) (Primrec.nat_mod.comp hq hN2') Primrec.snd)
  have hstart := Primrec.nat_add.comp (Primrec.nat_mul.comp (primrec_tStart hT1) hN2)
    (primrec_tStart hT2)
  have hacc : Primrec fun x : X ↦ (List.range (x.2.1.1 * x.2.2.1)).map fun q ↦
      op (rawAcc x.2.1 (q / x.2.2.1)) (rawAcc x.2.2 (q % x.2.2.1)) :=
    primrec_map_range hN ((Primrec.dom_bool₂ op).comp
      (primrec_rawAcc (hT1.comp Primrec.fst)
        (Primrec.nat_div.comp Primrec.snd (hN2.comp Primrec.fst)))
      (primrec_rawAcc (hT2.comp Primrec.fst)
        (Primrec.nat_mod.comp Primrec.snd (hN2.comp Primrec.fst))))
  exact hN.pair (hrows.pair (hstart.pair hacc))

/-- `rawProd` matches `FinDFA.prod`. -/
theorem tableMatches_rawProd {α : Type*} {A : ℕ} {e : α ≃ Fin A}
    {M₁ M₂ : FinDFA α} {T₁ T₂ : RawTable} (op : Bool → Bool → Bool)
    (h₁ : TableMatches e M₁ T₁) (h₂ : TableMatches e M₂ T₂) :
    TableMatches e (M₁.prod M₂ fun q₁ q₂ ↦ op (M₁.accept q₁) (M₂.accept q₂))
      (rawProd op A T₁ T₂) := by
  rcases h₁ with ⟨hN1, _, hstep1, hs1, _, hacc1⟩
  rcases h₂ with ⟨hN2, _, hstep2, hs2, _, hacc2⟩
  have hdiv : ∀ q : Fin (M₁.stateCount * M₂.stateCount),
      q.val < T₁.1 * T₂.1 ∧ q.val / M₂.stateCount < M₁.stateCount ∧
        q.val % M₂.stateCount < M₂.stateCount := fun q ↦
    ⟨by rw [hN1, hN2]; exact q.isLt,
      Nat.div_lt_of_lt_mul (Nat.mul_comm M₁.stateCount M₂.stateCount ▸ q.isLt),
      Nat.mod_lt _ M₂.stateCount_pos⟩
  rw [FinDFA.prod_def]
  refine ⟨by simp [rawProd, hN1, hN2], by simp [rawProd, hN1, hN2], fun q ↦ ?_, ?_,
    by simp [rawProd, hN1, hN2], fun q ↦ ?_⟩
  · obtain ⟨hq, hq1, hq2⟩ := hdiv q
    refine ⟨by dsimp only [rawProd]; rw [getD_map_range _ _ _ hq]; simp, fun j ↦ ?_⟩
    dsimp only [rawProd, rawStep]
    rw [getD_map_range _ _ _ hq, getD_map_range _ _ _ j.isLt, hN2]
    change rawStep T₁ (q.val / M₂.stateCount) j.val * M₂.stateCount +
      rawStep T₂ (q.val % M₂.stateCount) j.val = _
    rw [(hstep1 ⟨q.val / M₂.stateCount, hq1⟩).2 j,
      (hstep2 ⟨q.val % M₂.stateCount, hq2⟩).2 j, val_finProdFinEquiv]; rfl
  · dsimp only [rawProd]; rw [hs1, hs2, hN2, val_finProdFinEquiv]
  · obtain ⟨hq, hq1, hq2⟩ := hdiv q
    dsimp only [rawProd, rawAcc]; rw [getD_map_range _ _ _ hq, hN2]
    exact congrArg₂ op (hacc1 ⟨q.val / M₂.stateCount, hq1⟩)
      (hacc2 ⟨q.val % M₂.stateCount, hq2⟩)

/-- Raw coordinate pullback of a binary padded-pair automaton onto coordinates `(i, j)` of
an `n`-tuple alphabet. -/
def rawReindexPair (k n i j : ℕ) (T₂ : RawTable) : RawTable :=
  (T₂.1, (List.range T₂.1).map fun q ↦ (List.range ((k + 1) ^ n)).map fun c ↦
    let di := coordDigit k n c i; let dj := coordDigit k n c j
    if decide (di = 0) && decide (dj = 0) then q else rawStep T₂ q (di * (k + 1) + dj),
    T₂.2.2.1, T₂.2.2.2)

private theorem primrec_rawReindexPair :
    Primrec fun x : (ℕ × ℕ × ℕ × ℕ) × RawTable ↦
      rawReindexPair x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  let X := (ℕ × ℕ × ℕ × ℕ) × RawTable
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun x : X ↦ x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec fun x : X ↦ x.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hj : Primrec fun x : X ↦ x.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hN : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hA : Primrec fun x : X ↦ (x.1.1 + 1) ^ x.1.2.1 :=
    Primrec.nat_pow.comp (Primrec.succ.comp hk) hn
  have hrows : Primrec fun x : X ↦
      (List.range x.2.1).map fun q ↦ (List.range ((x.1.1 + 1) ^ x.1.2.1)).map fun c ↦
        let di := coordDigit x.1.1 x.1.2.1 c x.1.2.2.1
        let dj := coordDigit x.1.1 x.1.2.1 c x.1.2.2.2
        if decide (di = 0) && decide (dj = 0) then q
        else rawStep x.2 q (di * (x.1.1 + 1) + dj) := by
    refine primrec_map_range₂ hN hA ?_
    have hx : Primrec fun y : (X × ℕ) × ℕ ↦ y.1.1 := Primrec.fst.comp Primrec.fst
    have hq : Primrec fun y : (X × ℕ) × ℕ ↦ y.1.2 := Primrec.snd.comp Primrec.fst
    have hdi := primrec_coordDigit (hk.comp hx) (hn.comp hx) Primrec.snd (hi.comp hx)
    have hdj := primrec_coordDigit (hk.comp hx) (hn.comp hx) Primrec.snd (hj.comp hx)
    have hcond := (Primrec.dom_bool₂ (· && ·)).comp
      ((Primrec.eq.comp hdi (Primrec.const 0)).decide)
      ((Primrec.eq.comp hdj (Primrec.const 0)).decide)
    exact primrec_if_bool hcond hq (primrec_rawStep (Primrec.snd.comp hx) hq
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hdi (Primrec.succ.comp (hk.comp hx))) hdj))
  exact hN.pair (hrows.pair ((primrec_tStart Primrec.snd).pair (primrec_tAcc Primrec.snd)))

/-- `rawReindexPair` matches `reindexCoords ![i, j]` on a binary automaton. -/
theorem tableMatches_rawReindexPair {k n : ℕ} (i j : Fin n)
    {M₂ : FinDFA (Option (Fin k) × Option (Fin k))} {T₂ : RawTable}
    (hT₂ : TableMatches (pairOptionFinEquiv k) M₂ T₂) :
    TableMatches (tupleOptionEquiv k n)
      (reindexCoords ![i, j] (M₂.comap fun f ↦ (f 0, f 1)))
      (rawReindexPair k n i.val j.val T₂) := by
  rw [reindexCoords_def, FinDFA.comap_def]
  have hN := hT₂.1
  refine ⟨hN, by simp [rawReindexPair, hN], fun q ↦ ?_, hT₂.2.2.2.1,
    hT₂.2.2.2.2.1, hT₂.2.2.2.2.2⟩
  have hq : q.val < T₂.1 := hN.symm ▸ q.isLt
  refine ⟨by dsimp only [rawReindexPair]; rw [getD_map_range _ _ _ hq]; simp, fun c ↦ ?_⟩
  dsimp only [rawReindexPair, rawStep]
  rw [getD_map_range _ _ _ hq, getD_map_range _ _ _ c.isLt]
  let a : Fin n → Option (Fin k) := (tupleOptionEquiv k n).symm c
  have hdi : coordDigit k n c.val i.val = (optionFinSuccEquiv k (a i)).val :=
    (optionFinSuccEquiv_tupleOptionEquiv_symm k n c i).symm
  have hdj : coordDigit k n c.val j.val = (optionFinSuccEquiv k (a j)).val :=
    (optionFinSuccEquiv_tupleOptionEquiv_symm k n c j).symm
  have hall : ((List.finRange 2).all fun r ↦ (a (![i, j] r)).isNone) =
      (decide (coordDigit k n c.val i.val = 0) && decide (coordDigit k n c.val j.val = 0)) := by
    rw [List.finRange_succ, List.finRange_succ, List.finRange_zero]
    simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]
    rw [hdi, hdj, ← option_isNone_iff_optionFinSuccEquiv_zero,
      ← option_isNone_iff_optionFinSuccEquiv_zero]
    rfl
  change (if decide (coordDigit k n c.val i.val = 0) && decide (coordDigit k n c.val j.val = 0)
    then q.val
    else rawStep T₂ q.val (coordDigit k n c.val i.val * (k + 1) + coordDigit k n c.val j.val)) =
    (if ((List.finRange 2).all fun r ↦ (a (![i, j] r)).isNone) then q
      else M₂.step q (a i, a j)).val
  rw [hall]
  split_ifs with hcond
  · rfl
  · rw [hdi, hdj, ← val_pairOptionFinEquiv, hT₂.step_eq q (a i, a j)]

/-- Raw transition table for the synchronous convolution-word validator `convWordDFA`. -/
def rawConvWordDFA (k n : ℕ) : RawTable :=
  let N := 2 ^ n + 1
  let A := (k + 1) ^ n
  (N,
   (List.range N).map fun q ↦
     (List.range A).map fun c ↦
       if q = 0 then 0
       else
         let m := q - 1
         if decide (c = 0) ||
             ((List.range n).any fun i ↦ m.testBit i && !(decide (coordDigit k n c i = 0)))
         then 0
         else 1 + packBits ((List.range n).map fun i ↦
           m.testBit i || decide (coordDigit k n c i = 0)),
   1,
   (List.range N).map fun q ↦ !(decide (q = 0)))

private theorem primrec₂_rawConvWordDFA : Primrec₂ rawConvWordDFA := by
  let X := ℕ × ℕ
  have hk : Primrec fun x : X ↦ x.1 := Primrec.fst
  have hn : Primrec fun x : X ↦ x.2 := Primrec.snd
  have hN : Primrec fun x : X ↦ 2 ^ x.2 + 1 :=
    Primrec.succ.comp (Primrec.nat_pow.comp (Primrec.const 2) hn)
  have hA : Primrec fun x : X ↦ (x.1 + 1) ^ x.2 :=
    Primrec.nat_pow.comp (Primrec.succ.comp hk) hn
  have hrows : Primrec fun x : X ↦
      (List.range (2 ^ x.2 + 1)).map fun q ↦
        (List.range ((x.1 + 1) ^ x.2)).map fun c ↦
          if q = 0 then 0
          else
            let m := q - 1
            if decide (c = 0) ||
                ((List.range x.2).any fun i ↦
                  m.testBit i && !(decide (coordDigit x.1 x.2 c i = 0)))
            then 0
            else 1 + packBits ((List.range x.2).map fun i ↦
              m.testBit i || decide (coordDigit x.1 x.2 c i = 0)) := by
    refine primrec_map_range₂ hN hA ?_
    let Y := (X × ℕ) × ℕ
    have hx : Primrec fun y : Y ↦ y.1.1 := Primrec.fst.comp Primrec.fst
    have hk' : Primrec fun y : Y ↦ y.1.1.1 := hk.comp hx
    have hn' : Primrec fun y : Y ↦ y.1.1.2 := hn.comp hx
    have hq : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
    have hc : Primrec fun y : Y ↦ y.2 := Primrec.snd
    have hm : Primrec fun y : Y ↦ y.1.2 - 1 := Primrec.nat_sub.comp hq (Primrec.const 1)
    have hany : Primrec fun y : Y ↦
        (List.range y.1.1.2).any fun i ↦
          (y.1.2 - 1).testBit i && !(decide (coordDigit y.1.1.1 y.1.1.2 y.2 i = 0)) :=
      primrec_any_range hn' ((Primrec.dom_bool₂ (· && ·)).comp
        (Primrec.nat_testBit.comp (hm.comp Primrec.fst) Primrec.snd)
        ((Primrec.dom_bool (! ·)).comp
          ((Primrec.eq.comp (primrec_coordDigit (hk'.comp Primrec.fst) (hn'.comp Primrec.fst)
            (hc.comp Primrec.fst) Primrec.snd) (Primrec.const 0)).decide)))
    have hbad := (Primrec.dom_bool₂ (· || ·)).comp ((Primrec.eq.comp hc (Primrec.const 0)).decide)
      hany
    have hbits : Primrec fun y : Y ↦
        (List.range y.1.1.2).map fun i ↦
          (y.1.2 - 1).testBit i || decide (coordDigit y.1.1.1 y.1.1.2 y.2 i = 0) :=
      primrec_map_range hn' ((Primrec.dom_bool₂ (· || ·)).comp
        (Primrec.nat_testBit.comp (hm.comp Primrec.fst) Primrec.snd)
        ((Primrec.eq.comp (primrec_coordDigit (hk'.comp Primrec.fst) (hn'.comp Primrec.fst)
          (hc.comp Primrec.fst) Primrec.snd) (Primrec.const 0)).decide))
    have hnext := Primrec.nat_add.comp (Primrec.const 1) (primrec_packBits.comp hbits)
    exact Primrec.ite (Primrec.eq.comp hq (Primrec.const 0)) (Primrec.const 0)
      (primrec_if_bool hbad (Primrec.const 0) hnext)
  have hacc : Primrec fun x : X ↦ (List.range (2 ^ x.2 + 1)).map fun q ↦ !(decide (q = 0)) :=
    primrec_map_range hN ((Primrec.dom_bool (! ·)).comp
      ((Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide))
  exact hN.pair (hrows.pair ((Primrec.const 1).pair hacc))

private theorem val_boolFunEquivFin_false (n : ℕ) :
    (FinDFA.boolFunEquivFin n (fun _ ↦ false)).val = 0 := by
  rw [FinDFA.val_boolFunEquivFin]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, List.foldr_cons, ih]; rfl

/-- `rawConvWordDFA` matches `convWordDFA`. -/
theorem tableMatches_rawConvWordDFA (k n : ℕ) :
    TableMatches (tupleOptionEquiv k n) (convWordDFA (Fin k) n) (rawConvWordDFA k n) := by
  rw [convWordDFA_def, FinDFA.ofEquiv_def]
  have hnone : (FinDFA.boolFunEquivFin n).optionCongr.symm none = none := rfl
  have hsome : ∀ m : Fin (2 ^ n), (FinDFA.boolFunEquivFin n).optionCongr.symm (some m) =
      some ((FinDFA.boolFunEquivFin n).symm m) := fun _ ↦ rfl
  refine ⟨rfl, by simp [rawConvWordDFA], fun q ↦ ?_, ?_, by simp [rawConvWordDFA], fun q ↦ ?_⟩
  · refine ⟨by dsimp only [rawConvWordDFA]; rw [getD_map_range _ _ _ q.isLt]; simp, fun c ↦ ?_⟩
    dsimp only [rawConvWordDFA, rawStep]
    rw [getD_map_range _ _ _ q.isLt, getD_map_range _ _ _ c.isLt]
    refine Fin.cases ?_ (fun m ↦ ?_) q
    · simp only [Fin.val_zero, ↓reduceIte, Equiv.symm_trans_apply, optionFinSuccEquiv_symm_zero,
        hnone, convWordStep_none, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none,
        optionFinSuccEquiv_none]
    · simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      let a : Fin n → Option (Fin k) := (tupleOptionEquiv k n).symm c
      have hsymm : ((Equiv.optionCongr (FinDFA.boolFunEquivFin n)).trans
          (optionFinSuccEquiv (2 ^ n))).symm m.succ = some (fun i ↦ m.val.testBit i.val) := by
        simp only [Equiv.symm_trans_apply, optionFinSuccEquiv_symm_succ, hsome]
        congr 1; funext i; exact FinDFA.boolFunEquivFin_symm_apply n m i
      have hall : ((List.finRange n).all fun i ↦ (a i).isNone) = decide (c.val = 0) :=
        tupleOptionEquiv_symm_all_isNone k n c
      have hany : ((List.finRange n).any fun i ↦ m.val.testBit i.val && (a i).isSome) =
          ((List.range n).any fun i ↦
            m.val.testBit i && !(decide (coordDigit k n c.val i = 0))) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_finRange, List.mem_range, true_and,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · rintro ⟨i, ht, hs⟩
          refine ⟨i.val, i.isLt, ht, ?_⟩
          rw [← optionFinSuccEquiv_tupleOptionEquiv_symm k n c i]
          change ¬ (optionFinSuccEquiv k (a i)).val = 0
          cases ha : a i with
          | none => simp [ha] at hs
          | some _ => simp
        · rintro ⟨i, hi, ht, hne⟩
          refine ⟨⟨i, hi⟩, ht, ?_⟩
          rw [← optionFinSuccEquiv_tupleOptionEquiv_symm k n c ⟨i, hi⟩] at hne
          change ¬ (optionFinSuccEquiv k (a ⟨i, hi⟩)).val = 0 at hne
          cases ha : a ⟨i, hi⟩ with
          | none => simp [ha] at hne
          | some _ => rfl
      change (if decide (c.val = 0) ||
            ((List.range n).any fun i ↦
              m.val.testBit i && !(decide (coordDigit k n c.val i = 0)))
          then 0
          else 1 + packBits ((List.range n).map fun i ↦
            m.val.testBit i || decide (coordDigit k n c.val i = 0))) =
        (((Equiv.optionCongr (FinDFA.boolFunEquivFin n)).trans
          (optionFinSuccEquiv (2 ^ n)))
          (convWordStep (((Equiv.optionCongr (FinDFA.boolFunEquivFin n)).trans
            (optionFinSuccEquiv (2 ^ n))).symm m.succ) a)).val
      rw [hsymm, convWordStep_some, hall, hany]
      split_ifs with hbad
      · simp only [Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none,
          optionFinSuccEquiv_none, Fin.val_zero]
      · simp only [Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some,
          optionFinSuccEquiv_some, Fin.val_succ]
        rw [Nat.add_comm 1]
        congr 1
        refine packBits_map_range n _ _ fun i ↦ ?_
        rw [← optionFinSuccEquiv_tupleOptionEquiv_symm k n c i,
          ← option_isNone_iff_optionFinSuccEquiv_zero]
  · change 1 = (optionFinSuccEquiv (2 ^ n) (some (FinDFA.boolFunEquivFin n (fun _ ↦ false)))).val
    simp only [optionFinSuccEquiv_some, Fin.val_succ, val_boolFunEquivFin_false]
  · dsimp only [rawConvWordDFA, rawAcc]
    rw [getD_map_range _ _ _ q.isLt]
    refine Fin.cases ?_ (fun m ↦ ?_) q
    · simp only [Fin.val_zero, decide_true, Bool.not_true, Equiv.symm_trans_apply,
        optionFinSuccEquiv_symm_zero, hnone, Option.isSome_none]
    · simp only [Fin.val_succ, Nat.succ_ne_zero, decide_false, Bool.not_false,
        Equiv.symm_trans_apply, optionFinSuccEquiv_symm_succ, hsome, Option.isSome_some]

/-- Transition step of the raw length-lexicographic comparator automaton. -/
def rawLlexStep (k q c : ℕ) : ℕ :=
  let da := c / (k + 1)
  let db := c % (k + 1)
  if da = 0 then
    if db = 0 then 4 else if q < 4 then 3 else 4
  else if db = 0 then 4
  else if q = 0 then if da < db then 1 else if da = db then 0 else 2
  else if q = 1 then 1
  else if q = 2 then 2
  else 4

/-- Raw transition table for the length-lexicographic comparator `llexLtDFA`. -/
def rawLlexLtDFA (k : ℕ) : RawTable :=
  (5,
   (List.range 5).map fun q ↦ (List.range ((k + 1) * (k + 1))).map fun c ↦ rawLlexStep k q c,
   0,
   [false, true, false, true, false])

private theorem primrec_rawLlexLtDFA : Primrec rawLlexLtDFA := by
  have hrows : Primrec fun k : ℕ ↦
      (List.range 5).map fun q ↦
        (List.range ((k + 1) * (k + 1))).map fun c ↦ rawLlexStep k q c := by
    refine primrec_map_range₂ (Primrec.const 5)
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.id) (Primrec.succ.comp Primrec.id)) ?_
    dsimp only [rawLlexStep]
    let Y := (ℕ × ℕ) × ℕ
    have hk : Primrec fun y : Y ↦ y.1.1 := Primrec.fst.comp Primrec.fst
    have hq : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
    have hc : Primrec fun y : Y ↦ y.2 := Primrec.snd
    have hda : Primrec fun y : Y ↦ y.2 / (y.1.1 + 1) :=
      Primrec.nat_div.comp hc (Primrec.succ.comp hk)
    have hdb : Primrec fun y : Y ↦ y.2 % (y.1.1 + 1) :=
      Primrec.nat_mod.comp hc (Primrec.succ.comp hk)
    exact Primrec.ite (Primrec.eq.comp hda (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hdb (Primrec.const 0)) (Primrec.const 4)
        (Primrec.ite (Primrec.nat_lt.comp hq (Primrec.const 4))
          (Primrec.const 3) (Primrec.const 4)))
      (Primrec.ite (Primrec.eq.comp hdb (Primrec.const 0)) (Primrec.const 4)
        (Primrec.ite (Primrec.eq.comp hq (Primrec.const 0))
          (Primrec.ite (Primrec.nat_lt.comp hda hdb) (Primrec.const 1)
            (Primrec.ite (Primrec.eq.comp hda hdb) (Primrec.const 0) (Primrec.const 2)))
          (Primrec.ite (Primrec.eq.comp hq (Primrec.const 1)) (Primrec.const 1)
            (Primrec.ite (Primrec.eq.comp hq (Primrec.const 2))
              (Primrec.const 2) (Primrec.const 4)))))
  exact (Primrec.const 5).pair
    (hrows.pair ((Primrec.const 0).pair (Primrec.const [false, true, false, true, false])))

private theorem tableMatches_rawLlexLtDFA (k : ℕ) :
    TableMatches (pairOptionFinEquiv k) (llexLtDFA k) (rawLlexLtDFA k) := by
  rw [llexLtDFA_def]
  refine ⟨rfl, rfl, fun q ↦ ?_, rfl, rfl, fun ⟨qv, hqv⟩ ↦ by
    match qv, hqv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl⟩
  refine ⟨by dsimp only [rawLlexLtDFA]; rw [getD_map_range _ _ _ q.isLt]; simp, fun c ↦ ?_⟩
  dsimp only [rawLlexLtDFA, rawStep]
  rw [getD_map_range _ _ _ q.isLt, getD_map_range _ _ _ c.isLt]
  rcases hp : (pairOptionFinEquiv k).symm c with ⟨a, b⟩
  have hc : c = pairOptionFinEquiv k (a, b) := (pairOptionFinEquiv k).symm_apply_eq.mp hp
  have hval : c.val = (optionFinSuccEquiv k a).val * (k + 1) + (optionFinSuccEquiv k b).val :=
    hc ▸ val_pairOptionFinEquiv a b
  have hda : c.val / (k + 1) = (optionFinSuccEquiv k a).val := by
    rw [hval, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos k),
      Nat.div_eq_of_lt (optionFinSuccEquiv k b).isLt, Nat.add_zero]
  have hdb : c.val % (k + 1) = (optionFinSuccEquiv k b).val := by
    rw [hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (optionFinSuccEquiv k b).isLt]
  rw [llexStep_def]; simp only [rawLlexStep, hda, hdb]
  rcases q with ⟨qv, hqv⟩
  cases a with
  | none =>
    cases b with
    | none => match qv, hqv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp
    | some b => match qv, hqv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp
  | some a =>
    cases b with
    | none => match qv, hqv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp
    | some b =>
      match qv, hqv with
      | 0, _ =>
        simp only [optionFinSuccEquiv_some, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
          Nat.succ_lt_succ_iff, Nat.succ.injEq]
        by_cases hlt : a.val < b.val
        · have hlt' : a < b := hlt; simp [hlt, hlt']
        · by_cases heq : a.val = b.val
          · have heq' : a = b := Fin.ext heq; simp [heq']
          · have hne' : a ≠ b := fun h ↦ heq (congrArg Fin.val h)
            simp [hlt, heq, hne', show ¬ a < b from hlt]
      | 1, _ | 2, _ | 3, _ | 4, _ => simp

/-- Raw binary-coordinate swap table reversing the two tracks of a pair automaton. -/
def rawSwapPair (k : ℕ) (T : RawTable) : RawTable :=
  (T.1, (List.range T.1).map fun q ↦ (List.range ((k + 1) * (k + 1))).map fun c ↦
    rawStep T q ((c % (k + 1)) * (k + 1) + c / (k + 1)), T.2.2.1, T.2.2.2)

private theorem primrec₂_rawSwapPair : Primrec₂ rawSwapPair := by
  let X := ℕ × RawTable
  have hN : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hA : Primrec fun x : X ↦ (x.1 + 1) * (x.1 + 1) :=
    Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) (Primrec.succ.comp Primrec.fst)
  have hrows : Primrec fun x : X ↦
      (List.range x.2.1).map fun q ↦ (List.range ((x.1 + 1) * (x.1 + 1))).map fun c ↦
        rawStep x.2 q ((c % (x.1 + 1)) * (x.1 + 1) + c / (x.1 + 1)) := by
    refine primrec_map_range₂ hN hA ?_
    have hx : Primrec fun y : (X × ℕ) × ℕ ↦ y.1.1 := Primrec.fst.comp Primrec.fst
    have hk1 : Primrec fun y : (X × ℕ) × ℕ ↦ y.1.1.1 + 1 :=
      Primrec.succ.comp (Primrec.fst.comp hx)
    exact primrec_rawStep (Primrec.snd.comp hx) (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mod.comp Primrec.snd hk1) hk1)
        (Primrec.nat_div.comp Primrec.snd hk1))
  exact hN.pair (hrows.pair ((primrec_tStart Primrec.snd).pair (primrec_tAcc Primrec.snd)))

private theorem tableMatches_rawSwapPair {k : ℕ}
    {M : FinDFA (Option (Fin k) × Option (Fin k))} {T : RawTable}
    (hT : TableMatches (pairOptionFinEquiv k) M T) :
    TableMatches (tupleOptionEquiv k 2)
      (M.comap fun f : Fin 2 → Option (Fin k) ↦ (f 1, f 0))
      (rawSwapPair k T) := by
  rw [FinDFA.comap_def]
  have hN := hT.1
  have hsq : (k + 1) ^ 2 = (k + 1) * (k + 1) := Nat.pow_two (k + 1)
  refine ⟨hN, by simp [rawSwapPair, hN], fun q ↦ ?_, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2⟩
  have hq : q.val < T.1 := hN.symm ▸ q.isLt
  refine ⟨by dsimp only [rawSwapPair]; rw [getD_map_range _ _ _ hq]; simp [hsq], fun c ↦ ?_⟩
  have hc : c.val < (k + 1) * (k + 1) := hsq ▸ c.isLt
  dsimp only [rawSwapPair, rawStep]
  rw [getD_map_range _ _ _ hq, getD_map_range _ _ _ hc]
  let f : Fin 2 → Option (Fin k) := (tupleOptionEquiv k 2).symm c
  have h0 : coordDigit k 2 c.val 0 = (optionFinSuccEquiv k (f 0)).val :=
    (optionFinSuccEquiv_tupleOptionEquiv_symm k 2 c 0).symm
  have h1 : coordDigit k 2 c.val 1 = (optionFinSuccEquiv k (f 1)).val :=
    (optionFinSuccEquiv_tupleOptionEquiv_symm k 2 c 1).symm
  have hdiv : c.val / (k + 1) = (optionFinSuccEquiv k (f 0)).val := by
    have hlt : c.val / (k + 1) < k + 1 := Nat.div_lt_of_lt_mul hc
    rw [← Nat.mod_eq_of_lt hlt]; simpa [coordDigit] using h0
  have hmod : c.val % (k + 1) = (optionFinSuccEquiv k (f 1)).val := by simpa [coordDigit] using h1
  change rawStep T q.val ((c.val % (k + 1)) * (k + 1) + c.val / (k + 1)) = _
  rw [hdiv, hmod, ← val_pairOptionFinEquiv, hT.step_eq q (f 1, f 0)]

/-- Raw restriction of a 1-track `Option (Fin k)` automaton onto `some` letters over `Fin k`. -/
def rawComapSomeFin1 (k : ℕ) (T : RawTable) : RawTable :=
  (T.1, (List.range T.1).map fun q ↦ (List.range k).map fun c ↦ rawStep T q (c + 1),
    T.2.2.1, T.2.2.2)

private theorem primrec₂_rawComapSomeFin1 : Primrec₂ rawComapSomeFin1 := by
  let X := ℕ × RawTable
  have hN : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hrows : Primrec fun x : X ↦
      (List.range x.2.1).map fun q ↦ (List.range x.1).map fun c ↦ rawStep x.2 q (c + 1) :=
    primrec_map_range₂ hN Primrec.fst
      (primrec_rawStep (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
  exact hN.pair (hrows.pair ((primrec_tStart Primrec.snd).pair (primrec_tAcc Primrec.snd)))

private theorem tableMatches_rawComapSomeFin1 {k : ℕ}
    {M : FinDFA (Fin 1 → Option (Fin k))} {T : RawTable}
    (hT : TableMatches (tupleOptionEquiv k 1) M T) :
    TableMatches (Equiv.refl (Fin k)) (M.comap fun c _ ↦ some c) (rawComapSomeFin1 k T) := by
  rw [FinDFA.comap_def]
  have hN := hT.1
  refine ⟨hN, by simp [rawComapSomeFin1, hN], fun q ↦ ?_, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2⟩
  have hq : q.val < T.1 := hN.symm ▸ q.isLt
  refine ⟨by dsimp only [rawComapSomeFin1]; rw [getD_map_range _ _ _ hq]; simp, fun c ↦ ?_⟩
  dsimp only [rawComapSomeFin1, rawStep]
  rw [getD_map_range _ _ _ hq, getD_map_range _ _ _ c.isLt]
  change rawStep T q.val (c.val + 1) = (M.step q (fun _ ↦ some c)).val
  rw [← tupleOptionEquiv_one_some k c, hT.step_eq q (fun _ ↦ some c)]

/-- Raw lift of a unary automaton over `Fin k` onto the last coordinate of `Fin (n + 1)`. -/
def rawLiftLast (k n : ℕ) (T : RawTable) : RawTable :=
  (T.1,
   (List.range T.1).map fun q ↦
     (List.range ((k + 1) ^ (n + 1))).map fun c ↦
       let d := c % (k + 1)
       if d = 0 then q else rawStep T q (d - 1),
   T.2.2.1,
   T.2.2.2)

private theorem primrec_rawLiftLast :
    Primrec fun x : (ℕ × ℕ) × RawTable ↦ rawLiftLast x.1.1 x.1.2 x.2 := by
  let X := (ℕ × ℕ) × RawTable
  have hN : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hA : Primrec fun x : X ↦ (x.1.1 + 1) ^ (x.1.2 + 1) :=
    Primrec.nat_pow.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
  have hrows : Primrec fun x : X ↦
      (List.range x.2.1).map fun q ↦ (List.range ((x.1.1 + 1) ^ (x.1.2 + 1))).map fun c ↦
        let d := c % (x.1.1 + 1)
        if d = 0 then q else rawStep x.2 q (d - 1) := by
    refine primrec_map_range₂ hN hA ?_
    have hx : Primrec fun y : (X × ℕ) × ℕ ↦ y.1.1 := Primrec.fst.comp Primrec.fst
    have hq : Primrec fun y : (X × ℕ) × ℕ ↦ y.1.2 := Primrec.snd.comp Primrec.fst
    have hd : Primrec fun y : (X × ℕ) × ℕ ↦ y.2 % (y.1.1.1.1 + 1) :=
      Primrec.nat_mod.comp Primrec.snd (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp hx)))
    exact Primrec.ite (Primrec.eq.comp hd (Primrec.const 0)) hq
      (primrec_rawStep (Primrec.snd.comp hx) hq (Primrec.nat_sub.comp hd (Primrec.const 1)))
  exact hN.pair (hrows.pair ((primrec_tStart Primrec.snd).pair (primrec_tAcc Primrec.snd)))

/-- `rawLiftLast` matches `M.liftOption.comap (fun a ↦ a (Fin.last n))`. -/
theorem tableMatches_rawLiftLast {k n : ℕ} {M : FinDFA (Fin k)} {T : RawTable}
    (hT : TableMatches (Equiv.refl (Fin k)) M T) :
    TableMatches (tupleOptionEquiv k (n + 1))
      (M.liftOption.comap fun a : Fin (n + 1) → Option (Fin k) ↦ a (Fin.last n))
      (rawLiftLast k n T) := by
  rw [FinDFA.comap_def, FinDFA.liftOption_def]
  have hN := hT.1
  refine ⟨hN, by simp [rawLiftLast, hN], fun q ↦ ?_, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2⟩
  have hq : q.val < T.1 := hN.symm ▸ q.isLt
  refine ⟨by dsimp only [rawLiftLast]; rw [getD_map_range _ _ _ hq]; simp, fun c ↦ ?_⟩
  dsimp only [rawLiftLast, rawStep]
  rw [getD_map_range _ _ _ hq, getD_map_range _ _ _ c.isLt]
  have hd : c.val % (k + 1) =
      (optionFinSuccEquiv k ((tupleOptionEquiv k (n + 1)).symm c (Fin.last n))).val := by
    simpa [coordDigit] using
      (optionFinSuccEquiv_tupleOptionEquiv_symm k (n + 1) c (Fin.last n)).symm
  change (if c.val % (k + 1) = 0 then q.val else rawStep T q.val (c.val % (k + 1) - 1)) = _
  rw [hd]
  cases ho : (tupleOptionEquiv k (n + 1)).symm c (Fin.last n) with
  | none => simp
  | some a =>
    simp only [optionFinSuccEquiv_some, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]
    exact hT.step_eq q a

/-- One backward reachability step along unary last-coordinate tail transitions. -/
def rawTailPredStep (k : ℕ) (T' : RawTable) (acc : List Bool) : List Bool :=
  (List.range T'.1).map fun q ↦
    acc.getD q false || (List.range k).any fun c ↦ acc.getD (rawStep T' q (c + 1)) false

/-- Boolean table recording which states can reach an accepting state via unary tails. -/
def rawCanFinish (k : ℕ) (T' : RawTable) : List Bool :=
  (rawTailPredStep k T')^[T'.1] T'.2.2.2

private theorem primrec₂_rawCanFinish : Primrec₂ rawCanFinish := by
  let X := ℕ × RawTable
  change Primrec fun x : X ↦ (rawTailPredStep x.1 x.2)^[x.2.1] x.2.2.2.2
  have hk : Primrec fun x : X ↦ x.1 := Primrec.fst
  have hT : Primrec fun x : X ↦ x.2 := Primrec.snd
  have hN : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp hT
  have hinit : Primrec fun x : X ↦ x.2.2.2.2 :=
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp hT
  refine primrec_iterate hN hinit ?_
  dsimp only [rawTailPredStep]
  refine primrec_map_range (hN.comp Primrec.fst) ?_
  let Y := (X × List Bool) × ℕ
  have hx : Primrec fun y : Y ↦ y.1.1 := Primrec.fst.comp Primrec.fst
  have hacc : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hq : Primrec fun y : Y ↦ y.2 := Primrec.snd
  have hany : Primrec fun y : Y ↦
      (List.range y.1.1.1).any fun c ↦ y.1.2.getD (rawStep y.1.1.2 y.2 (c + 1)) false :=
    primrec_any_range (hk.comp hx) ((Primrec.list_getD false).comp
      (hacc.comp Primrec.fst) (primrec_rawStep ((hT.comp hx).comp Primrec.fst)
        (hq.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
  exact (Primrec.dom_bool₂ (· || ·)).comp ((Primrec.list_getD false).comp hacc hq) hany

private theorem getD_rawCanFinish {k n : ℕ}
    {M' : FinDFA (Fin (n + 1) → Option (Fin k))} {T' : RawTable}
    (hT' : TableMatches (tupleOptionEquiv k (n + 1)) M' T') (q : Fin M'.stateCount) :
    (rawCanFinish k T').getD q.val false = projCanFinish M' q := by
  have hiter : ∀ (m : ℕ) (r : Fin M'.stateCount),
      ((rawTailPredStep k T')^[m] T'.2.2.2).getD r.val false =
        ((projTailPredStep M')^[m] M'.accept) r := by
    intro m
    induction m with
    | zero => intro r; exact hT'.2.2.2.2.2 r
    | succ m ih =>
      intro r
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rawTailPredStep,
        getD_map_range _ _ _ (hT'.1.symm ▸ r.isLt), projTailPredStep_def, ih r,
        any_range_eq_decide_exists]
      congr 1; apply decide_eq_decide.mpr
      refine exists_congr fun c ↦ ?_
      rw [← tupleOptionEquiv_snoc_none_some k n c,
        hT'.step_eq r (Fin.snoc (fun _ ↦ none) (some c)), ih]
  rw [rawCanFinish, hT'.1, projCanFinish_def]
  exact hiter M'.stateCount q

/-- One backward matrix-vector step counting unary last-coordinate tail words. -/
def rawTailCountStep (k : ℕ) (T' : RawTable) (v : List ℕ) : List ℕ :=
  (List.range T'.1).map fun q ↦
    ((List.range k).map fun c ↦ v.getD (rawStep T' q (c + 1)) 0).sum

/-- Vector of counts of accepted unary last-coordinate tails of exact length `ℓ`. -/
def rawTailCountVec (k : ℕ) (T' : RawTable) (ℓ : ℕ) : List ℕ :=
  (rawTailCountStep k T')^[ℓ] (T'.2.2.2.map fun b ↦ if b then 1 else 0)

private theorem primrec_rawTailCountVec :
    Primrec fun x : (ℕ × RawTable) × ℕ ↦ rawTailCountVec x.1.1 x.1.2 x.2 := by
  let X := (ℕ × RawTable) × ℕ
  dsimp only [rawTailCountVec]
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hT : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hN : Primrec fun x : X ↦ x.1.2.1 := Primrec.fst.comp hT
  have hinit : Primrec fun x : X ↦ x.1.2.2.2.2.map fun b ↦ if b then 1 else 0 :=
    Primrec.list_map ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp hT)
      (Primrec.to₂ (primrec_if_bool Primrec.snd (Primrec.const 1) (Primrec.const 0)))
  refine primrec_iterate Primrec.snd hinit ?_
  dsimp only [rawTailCountStep]
  refine primrec_map_range (hN.comp Primrec.fst) ?_
  let Y := (X × List ℕ) × ℕ
  have hx : Primrec fun y : Y ↦ y.1.1 := Primrec.fst.comp Primrec.fst
  refine primrec_sum_range (hk.comp hx) ?_
  exact (Primrec.list_getD 0).comp ((Primrec.snd.comp Primrec.fst).comp Primrec.fst)
    (primrec_rawStep ((hT.comp hx).comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
      (Primrec.succ.comp Primrec.snd))

/-- Boolean table recording which states admit an accepted unary tail of length in `[N, 2N)`. -/
def rawHasInfTail (k : ℕ) (T' : RawTable) : List Bool :=
  (List.range T'.1).map fun q ↦
    (List.range T'.1).any fun d ↦ decide (0 < (rawTailCountVec k T' (T'.1 + d)).getD q 0)

private theorem primrec₂_rawHasInfTail : Primrec₂ rawHasInfTail := by
  let X := ℕ × RawTable
  change Primrec fun x : X ↦ rawHasInfTail x.1 x.2
  dsimp only [rawHasInfTail]
  have hN : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  refine primrec_map_range hN ?_
  refine primrec_any_range (hN.comp Primrec.fst) ?_
  let Y := (X × ℕ) × ℕ
  have hx : Primrec fun y : Y ↦ y.1.1 := Primrec.fst.comp Primrec.fst
  have hq : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hvec := primrec_rawTailCountVec.comp
    (hx.pair (Primrec.nat_add.comp (hN.comp hx) Primrec.snd))
  exact (Primrec.nat_lt.comp (Primrec.const 0) ((Primrec.list_getD 0).comp hvec hq)).decide

/-- Boolean table recording parity of the short-tail sum `∑_{ℓ < N} tailCount M' ℓ q`. -/
def rawShortTailSumOdd (k : ℕ) (T' : RawTable) : List Bool :=
  (List.range T'.1).map fun q ↦
    decide ((((List.range T'.1).map fun ℓ ↦ (rawTailCountVec k T' ℓ).getD q 0).sum) % 2 = 1)

private theorem primrec₂_rawShortTailSumOdd : Primrec₂ rawShortTailSumOdd := by
  let X := ℕ × RawTable
  change Primrec fun x : X ↦ rawShortTailSumOdd x.1 x.2
  dsimp only [rawShortTailSumOdd]
  have hN : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  refine primrec_map_range hN ?_
  have hsum : Primrec fun y : X × ℕ ↦
      ((List.range y.1.2.1).map fun ℓ ↦ (rawTailCountVec y.1.1 y.1.2 ℓ).getD y.2 0).sum :=
    primrec_sum_range (hN.comp Primrec.fst) ((Primrec.list_getD 0).comp
      (primrec_rawTailCountVec.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
      (Primrec.snd.comp Primrec.fst))
  exact (Primrec.eq.comp (Primrec.nat_mod.comp hsum (Primrec.const 2)) (Primrec.const 1)).decide

/-- Transition bit of the powerset-projection table `rawSubsetProj`. -/
def rawSubsetBit (k : ℕ) (T' : RawTable) (mask a q' : ℕ) : Bool :=
  (List.range T'.1).any fun q ↦
    mask.testBit q && (List.range (k + 1)).any fun b ↦ decide (rawStep T' q (a * (k + 1) + b) = q')

private theorem primrec_rawSubsetBit :
    Primrec fun x : (ℕ × RawTable) × (ℕ × ℕ × ℕ) ↦
      rawSubsetBit x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 := by
  let X := (ℕ × RawTable) × (ℕ × ℕ × ℕ)
  dsimp only [rawSubsetBit]
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hT : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hN : Primrec fun x : X ↦ x.1.2.1 := Primrec.fst.comp hT
  have hmask : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have ha : Primrec fun x : X ↦ x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq' : Primrec fun x : X ↦ x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine primrec_any_range hN ?_
  have hany_b : Primrec fun y : X × ℕ ↦
      (List.range (y.1.1.1 + 1)).any fun b ↦
        decide (rawStep y.1.1.2 y.2 (y.1.2.2.1 * (y.1.1.1 + 1) + b) = y.1.2.2.2) :=
    primrec_any_range (Primrec.succ.comp (hk.comp Primrec.fst)) ((Primrec.eq.comp
      (primrec_rawStep ((hT.comp Primrec.fst).comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp ((ha.comp Primrec.fst).comp Primrec.fst)
          (Primrec.succ.comp ((hk.comp Primrec.fst).comp Primrec.fst))) Primrec.snd))
      ((hq'.comp Primrec.fst).comp Primrec.fst)).decide)
  exact (Primrec.dom_bool₂ (· && ·)).comp
    (Primrec.nat_testBit.comp (hmask.comp Primrec.fst) Primrec.snd) hany_b

/-- Raw powerset-projection automaton intersected with `rawConvWordDFA`, accepting subsets that
hit the state predicate `pred`. -/
def rawSubsetProj (k n : ℕ) (T' : RawTable) (pred : List Bool) : RawTable :=
  let N := T'.1
  let A := (k + 1) ^ n
  let P : RawTable :=
    (2 ^ N,
     (List.range (2 ^ N)).map fun mask ↦
       (List.range A).map fun a ↦
         packBits ((List.range N).map fun q' ↦ rawSubsetBit k T' mask a q'),
     packBits ((List.range N).map fun q ↦ decide (q = T'.2.2.1)),
     (List.range (2 ^ N)).map fun mask ↦
       (List.range N).any fun q ↦ mask.testBit q && pred.getD q false)
  rawProd (· && ·) A (rawConvWordDFA k n) P

private theorem primrec_rawSubsetProj :
    Primrec fun x : (ℕ × ℕ) × RawTable × List Bool ↦
      rawSubsetProj x.1.1 x.1.2 x.2.1 x.2.2 := by
  let X := (ℕ × ℕ) × RawTable × List Bool
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hT : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hpred : Primrec fun x : X ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have hN : Primrec fun x : X ↦ x.2.1.1 := Primrec.fst.comp hT
  have h2N : Primrec fun x : X ↦ 2 ^ x.2.1.1 := Primrec.nat_pow.comp (Primrec.const 2) hN
  have hA : Primrec fun x : X ↦ (x.1.1 + 1) ^ x.1.2 :=
    Primrec.nat_pow.comp (Primrec.succ.comp hk) hn
  have hrows := (primrec_packBitRows primrec_rawSubsetBit).comp (Primrec.fst.pair hT)
  have hacc : Primrec fun x : X ↦ (List.range (2 ^ x.2.1.1)).map fun mask ↦
      (List.range x.2.1.1).any fun q ↦ mask.testBit q && x.2.2.getD q false := by
    refine primrec_map_range h2N ?_
    refine primrec_any_range (hN.comp Primrec.fst) ?_
    exact (Primrec.dom_bool₂ (· && ·)).comp
      (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD false).comp ((hpred.comp Primrec.fst).comp Primrec.fst) Primrec.snd)
  exact (primrec_rawProd (· && ·)).comp
    (hA.pair ((primrec₂_rawConvWordDFA.comp hk hn).pair
      (h2N.pair (hrows.pair ((primrec_startBitmask.comp hT).pair hacc)))))

/-- `rawSubsetProj` matches the powerset projection DFA for any state predicate `f`. -/
theorem tableMatches_rawSubsetProj {k n : ℕ}
    {M' : FinDFA (Fin (n + 1) → Option (Fin k))} {T' : RawTable}
    (hT' : TableMatches (tupleOptionEquiv k (n + 1)) M' T')
    (f : Fin M'.stateCount → Bool) (pred : List Bool)
    (hpred : ∀ q : Fin M'.stateCount, pred.getD q.val false = f q) :
    TableMatches (tupleOptionEquiv k n)
      ((convWordDFA (Fin k) n).prodInter
        (FinDFA.ofEquiv (FinDFA.boolFunEquivFin M'.stateCount)
          (projSubsetStep M') (fun q ↦ q == M'.start)
          (fun S ↦ decide (∃ q : Fin M'.stateCount, S q = true ∧ f q = true))))
      (rawSubsetProj k n T' pred) := by
  refine tableMatches_rawProd (· && ·) (tableMatches_rawConvWordDFA k n) ?_
  rw [FinDFA.ofEquiv_def]
  have hN := hT'.1
  refine ⟨by simp [hN], by simp [hN], fun mask ↦ ?_, ?_, by simp [hN], fun mask ↦ ?_⟩
  · have hmask : mask.val < 2 ^ T'.1 := hN.symm ▸ mask.isLt
    refine ⟨by dsimp only; rw [getD_map_range _ _ _ hmask]; simp, fun a ↦ ?_⟩
    dsimp only [rawStep]
    rw [getD_map_range _ _ _ hmask, getD_map_range _ _ _ a.isLt, hN]
    refine packBits_map_range M'.stateCount _ _ fun q' ↦ ?_
    rw [rawSubsetBit, hN, projSubsetStep_def, any_range_eq_decide_exists]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨q, hq⟩
      rw [Bool.and_eq_true, any_range_eq_decide_exists, decide_eq_true_eq] at hq
      obtain ⟨hbit, b, hb⟩ := hq
      refine ⟨(q, (optionFinSuccEquiv k).symm b), ?_, Fin.ext ?_⟩
      · rw [FinDFA.boolFunEquivFin_symm_apply]; exact hbit
      · have heq := of_decide_eq_true hb
        have hsnoc : a.val * (k + 1) + b.val =
            (tupleOptionEquiv k (n + 1)
              (Fin.snoc ((tupleOptionEquiv k n).symm a) ((optionFinSuccEquiv k).symm b))).val := by
          rw [tupleOptionEquiv_snoc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hsnoc, hT'.step_eq] at heq; exact heq
    · rintro ⟨⟨q, b⟩, hbit, hstep⟩
      rw [FinDFA.boolFunEquivFin_symm_apply] at hbit
      refine ⟨q, by
        rw [Bool.and_eq_true]
        refine ⟨hbit, ?_⟩
        rw [any_range_eq_decide_exists, decide_eq_true_eq]
        refine ⟨optionFinSuccEquiv k b, decide_eq_true ?_⟩
        have hsnoc : a.val * (k + 1) + (optionFinSuccEquiv k b).val =
            (tupleOptionEquiv k (n + 1) (Fin.snoc ((tupleOptionEquiv k n).symm a) b)).val := by
          rw [tupleOptionEquiv_snoc, Equiv.apply_symm_apply]
        rw [hsnoc, hT'.step_eq, hstep]⟩
  · dsimp only; rw [hN, hT'.2.2.2.1]
    exact packBits_map_range M'.stateCount _ _ fun q ↦ by simp [beq_eq_decide, Fin.ext_iff]
  · have hmask : mask.val < 2 ^ T'.1 := hN.symm ▸ mask.isLt
    dsimp only [rawAcc]
    rw [getD_map_range _ _ _ hmask, hN, any_range_eq_decide_exists]
    apply decide_eq_decide.mpr
    refine exists_congr fun q ↦ ?_
    rw [Bool.and_eq_true, hpred q, FinDFA.boolFunEquivFin_symm_apply]

private theorem primrec_rawConvInterSucc :
    Primrec fun x : (ℕ × ℕ) × RawTable ↦
      rawProd (· && ·) ((x.1.1 + 1) ^ (x.1.2 + 1)) (rawConvWordDFA x.1.1 (x.1.2 + 1)) x.2 :=
  (primrec_rawProd (· && ·)).comp
    ((Primrec.nat_pow.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).pair
      ((primrec₂_rawConvWordDFA.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd))

/-- Raw existential projection table matching `projLastDFA`. -/
def rawProjLastDFA (k n : ℕ) (T : RawTable) : RawTable :=
  let T' := rawProd (· && ·) ((k + 1) ^ (n + 1)) (rawConvWordDFA k (n + 1)) T
  rawSubsetProj k n T' (rawCanFinish k T')

private theorem primrec_rawProjLastDFA :
    Primrec fun x : (ℕ × ℕ) × RawTable ↦ rawProjLastDFA x.1.1 x.1.2 x.2 :=
  primrec_rawSubsetProj.comp (Primrec.fst.pair (primrec_rawConvInterSucc.pair
    (primrec₂_rawCanFinish.comp (Primrec.fst.comp Primrec.fst) primrec_rawConvInterSucc)))

/-- `rawProjLastDFA` matches `projLastDFA`. -/
theorem tableMatches_rawProjLastDFA {k n : ℕ}
    {M : FinDFA (Fin (n + 1) → Option (Fin k))} {T : RawTable}
    (hT : TableMatches (tupleOptionEquiv k (n + 1)) M T) :
    TableMatches (tupleOptionEquiv k n) (projLastDFA M) (rawProjLastDFA k n T) := by
  rw [projLastDFA_def]
  have hT' := tableMatches_rawProd (· && ·) (tableMatches_rawConvWordDFA k (n + 1)) hT
  exact tableMatches_rawSubsetProj hT' _ _ (getD_rawCanFinish hT')

/-- Raw infinity-quantifier projection table matching `projInfDFA`. -/
def rawProjInfDFA (k n : ℕ) (T : RawTable) : RawTable :=
  let T' := rawProd (· && ·) ((k + 1) ^ (n + 1)) (rawConvWordDFA k (n + 1)) T
  rawSubsetProj k n T' (rawHasInfTail k T')

private theorem primrec_rawProjInfDFA :
    Primrec fun x : (ℕ × ℕ) × RawTable ↦ rawProjInfDFA x.1.1 x.1.2 x.2 :=
  primrec_rawSubsetProj.comp (Primrec.fst.pair (primrec_rawConvInterSucc.pair
    (primrec₂_rawHasInfTail.comp (Primrec.fst.comp Primrec.fst) primrec_rawConvInterSucc)))

/-- Raw relative complement table matching `complRelDFA`. -/
def rawComplRelDFA (k n : ℕ) (T : RawTable) : RawTable :=
  rawProd (fun a b ↦ a && !b) ((k + 1) ^ n) (rawConvWordDFA k n) T

/-- Raw relative intersection table matching `interRelDFA`. -/
def rawInterRelDFA (k n : ℕ) (T₁ T₂ : RawTable) : RawTable :=
  rawProd (· && ·) ((k + 1) ^ n) (rawConvWordDFA k n)
    (rawProd (· && ·) ((k + 1) ^ n) T₁ T₂)

private theorem primrec_rawComplRelDFA :
    Primrec fun x : (ℕ × ℕ) × RawTable ↦ rawComplRelDFA x.1.1 x.1.2 x.2 :=
  (primrec_rawProd (fun a b ↦ a && !b)).comp
    ((Primrec.nat_pow.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)).pair
      ((primrec₂_rawConvWordDFA.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))

private theorem primrec_rawInterRelDFA :
    Primrec fun x : (ℕ × ℕ) × RawTable × RawTable ↦ rawInterRelDFA x.1.1 x.1.2 x.2.1 x.2.2 := by
  let X := (ℕ × ℕ) × RawTable × RawTable
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hA : Primrec fun x : X ↦ (x.1.1 + 1) ^ x.1.2 :=
    Primrec.nat_pow.comp (Primrec.succ.comp hk) hn
  exact (primrec_rawProd (· && ·)).comp
    (hA.pair ((primrec₂_rawConvWordDFA.comp hk hn).pair
      ((primrec_rawProd (· && ·)).comp (hA.pair Primrec.snd))))

/-- `rawComplRelDFA` matches `complRelDFA`. -/
theorem tableMatches_rawComplRelDFA {k n : ℕ}
    {M : FinDFA (Fin n → Option (Fin k))} {T : RawTable}
    (hT : TableMatches (tupleOptionEquiv k n) M T) :
    TableMatches (tupleOptionEquiv k n) (complRelDFA M) (rawComplRelDFA k n T) := by
  rw [complRelDFA_def]
  exact tableMatches_rawProd (fun a b ↦ a && !b) (tableMatches_rawConvWordDFA k n) hT

/-- `rawInterRelDFA` matches `interRelDFA`. -/
theorem tableMatches_rawInterRelDFA {k n : ℕ}
    {M₁ M₂ : FinDFA (Fin n → Option (Fin k))} {T₁ T₂ : RawTable}
    (h₁ : TableMatches (tupleOptionEquiv k n) M₁ T₁)
    (h₂ : TableMatches (tupleOptionEquiv k n) M₂ T₂) :
    TableMatches (tupleOptionEquiv k n) (interRelDFA M₁ M₂) (rawInterRelDFA k n T₁ T₂) := by
  rw [interRelDFA_def]
  exact tableMatches_rawProd (· && ·) (tableMatches_rawConvWordDFA k n)
    (tableMatches_rawProd (· && ·) h₁ h₂)

/-- Parity transition bit for `rawParityDFA`. -/
def rawParityBit (k : ℕ) (T' : RawTable) (mask a q' : ℕ) : Bool :=
  decide ((((List.range T'.1).map fun q ↦
    ((List.range (k + 1)).map fun b ↦
      if mask.testBit q && decide (rawStep T' q (a * (k + 1) + b) = q')
      then 1 else 0).sum).sum) % 2 = 1)

private theorem primrec_rawParityBit :
    Primrec fun x : (ℕ × RawTable) × (ℕ × ℕ × ℕ) ↦
      rawParityBit x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 := by
  let X := (ℕ × RawTable) × (ℕ × ℕ × ℕ)
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hT : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hN : Primrec fun x : X ↦ x.1.2.1 := Primrec.fst.comp hT
  have hmask : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have ha : Primrec fun x : X ↦ x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq' : Primrec fun x : X ↦ x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hsum : Primrec fun x : X ↦
      ((List.range x.1.2.1).map fun q ↦
        ((List.range (x.1.1 + 1)).map fun b ↦
          if x.2.1.testBit q && decide (rawStep x.1.2 q (x.2.2.1 * (x.1.1 + 1) + b) = x.2.2.2)
          then 1 else 0).sum).sum := by
    refine primrec_sum_range hN ?_
    refine primrec_sum_range (Primrec.succ.comp (hk.comp Primrec.fst)) ?_
    have hcond := (Primrec.dom_bool₂ (· && ·)).comp
      (Primrec.nat_testBit.comp ((hmask.comp Primrec.fst).comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst))
      ((Primrec.eq.comp
        (primrec_rawStep ((hT.comp Primrec.fst).comp Primrec.fst)
          (Primrec.snd.comp Primrec.fst)
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp ((ha.comp Primrec.fst).comp Primrec.fst)
              (Primrec.succ.comp ((hk.comp Primrec.fst).comp Primrec.fst)))
            Primrec.snd))
        ((hq'.comp Primrec.fst).comp Primrec.fst)).decide)
    exact primrec_if_bool hcond (Primrec.const 1) (Primrec.const 0)
  exact (Primrec.eq.comp (Primrec.nat_mod.comp hsum (Primrec.const 2)) (Primrec.const 1)).decide

/-- Raw modulo-2 parity automaton table over `2 ^ N` bitmask states. -/
def rawParityDFA (k n : ℕ) (T' : RawTable) (oddPred : List Bool) : RawTable :=
  let N := T'.1
  let A := (k + 1) ^ n
  (2 ^ N,
   (List.range (2 ^ N)).map fun mask ↦
     (List.range A).map fun a ↦
       packBits ((List.range N).map fun q' ↦ rawParityBit k T' mask a q'),
   packBits ((List.range N).map fun q ↦ decide (q = T'.2.2.1)),
   (List.range (2 ^ N)).map fun mask ↦
     decide ((((List.range N).map fun q ↦
       if mask.testBit q && oddPred.getD q false then 1 else 0).sum) % 2 = 1))

private theorem primrec_rawParityDFA :
    Primrec fun x : (ℕ × ℕ) × RawTable × List Bool ↦
      rawParityDFA x.1.1 x.1.2 x.2.1 x.2.2 := by
  let X := (ℕ × ℕ) × RawTable × List Bool
  have hT : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hpred : Primrec fun x : X ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have hN : Primrec fun x : X ↦ x.2.1.1 := Primrec.fst.comp hT
  have h2N : Primrec fun x : X ↦ 2 ^ x.2.1.1 := Primrec.nat_pow.comp (Primrec.const 2) hN
  have hrows := (primrec_packBitRows primrec_rawParityBit).comp (Primrec.fst.pair hT)
  have hacc : Primrec fun x : X ↦ (List.range (2 ^ x.2.1.1)).map fun mask ↦
      decide ((((List.range x.2.1.1).map fun q ↦
        if mask.testBit q && x.2.2.getD q false then 1 else 0).sum) % 2 = 1) := by
    refine primrec_map_range h2N ?_
    have haccSum : Primrec fun p : X × ℕ ↦ ((List.range p.1.2.1.1).map fun q ↦
        if p.2.testBit q && p.1.2.2.getD q false then 1 else 0).sum :=
      primrec_sum_range (hN.comp Primrec.fst) (primrec_if_bool
        ((Primrec.dom_bool₂ (· && ·)).comp
          (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          ((Primrec.list_getD false).comp ((hpred.comp Primrec.fst).comp Primrec.fst) Primrec.snd))
        (Primrec.const 1) (Primrec.const 0))
    exact (Primrec.eq.comp
      (Primrec.nat_mod.comp haccSum (Primrec.const 2)) (Primrec.const 1)).decide
  exact h2N.pair (hrows.pair ((primrec_startBitmask.comp hT).pair hacc))

/-- Raw odd-counting quantifier projection table matching `projOddDFA`. -/
def rawProjOddDFA (k n : ℕ) (T : RawTable) : RawTable :=
  let T' := rawProd (· && ·) ((k + 1) ^ (n + 1)) (rawConvWordDFA k (n + 1)) T
  rawInterRelDFA k n (rawComplRelDFA k n (rawProjInfDFA k n T))
    (rawParityDFA k n T' (rawShortTailSumOdd k T'))

private theorem primrec_rawProjOddDFA :
    Primrec fun x : (ℕ × ℕ) × RawTable ↦ rawProjOddDFA x.1.1 x.1.2 x.2 :=
  primrec_rawInterRelDFA.comp (Primrec.fst.pair
    ((primrec_rawComplRelDFA.comp (Primrec.fst.pair primrec_rawProjInfDFA)).pair
      (primrec_rawParityDFA.comp (Primrec.fst.pair (primrec_rawConvInterSucc.pair
        (primrec₂_rawShortTailSumOdd.comp (Primrec.fst.comp Primrec.fst)
          primrec_rawConvInterSucc))))))

/-- Raw even-counting quantifier projection table matching `projEvenDFA`. -/
def rawProjEvenDFA (k n : ℕ) (T : RawTable) : RawTable :=
  rawInterRelDFA k n (rawComplRelDFA k n (rawProjInfDFA k n T))
    (rawComplRelDFA k n (rawProjOddDFA k n T))

private theorem primrec_rawProjEvenDFA :
    Primrec fun x : (ℕ × ℕ) × RawTable ↦ rawProjEvenDFA x.1.1 x.1.2 x.2 :=
  primrec_rawInterRelDFA.comp (Primrec.fst.pair
    ((primrec_rawComplRelDFA.comp (Primrec.fst.pair primrec_rawProjInfDFA)).pair
      (primrec_rawComplRelDFA.comp (Primrec.fst.pair primrec_rawProjOddDFA))))

/-- Raw length-lexicographic canonical domain table matching `canonicalDomainDFA`. -/
def rawCanonicalDomainDFA (k : ℕ) (Tdom Teq : RawTable) : RawTable :=
  let T1 := rawProd (· && ·) ((k + 1) * (k + 1)) Teq (rawLlexLtDFA k)
  let T2 := rawSwapPair k T1
  let T3 := rawProjLastDFA k 1 T2
  let T4 := rawComapSomeFin1 k T3
  rawProd (fun a b ↦ a && !b) k Tdom T4

private theorem primrec_rawCanonicalDomainDFA :
    Primrec fun x : ℕ × RawTable × RawTable ↦ rawCanonicalDomainDFA x.1 x.2.1 x.2.2 := by
  let X := ℕ × RawTable × RawTable
  have hk : Primrec fun x : X ↦ x.1 := Primrec.fst
  have hTdom : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hTeq : Primrec fun x : X ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have hT1 := (primrec_rawProd (· && ·)).comp
    ((Primrec.nat_mul.comp (Primrec.succ.comp hk) (Primrec.succ.comp hk)).pair
      (hTeq.pair (primrec_rawLlexLtDFA.comp hk)))
  have hT2 := primrec₂_rawSwapPair.comp hk hT1
  have hT3 := primrec_rawProjLastDFA.comp ((hk.pair (Primrec.const 1)).pair hT2)
  have hT4 := primrec₂_rawComapSomeFin1.comp hk hT3
  exact (primrec_rawProd (fun a b ↦ a && !b)).comp (hk.pair (hTdom.pair hT4))

/-- `rawCanonicalDomainDFA` matches `canonicalDomainDFA`. -/
theorem tableMatches_rawCanonicalDomainDFA {k : ℕ} (P : AutomaticPresentationCode k)
    {Tdom Teq : RawTable}
    (hdom : TableMatches (Equiv.refl (Fin k)) P.domainDFA Tdom)
    (heq : TableMatches (pairOptionFinEquiv k) P.eqDFA Teq) :
    TableMatches (Equiv.refl (Fin k)) (canonicalDomainDFA P)
      (rawCanonicalDomainDFA k Tdom Teq) := by
  rw [canonicalDomainDFA_def]
  have h1 := tableMatches_rawProd (· && ·) heq (tableMatches_rawLlexLtDFA k)
  have h2 := tableMatches_rawSwapPair h1
  have h3 := tableMatches_rawProjLastDFA h2
  have h4 := tableMatches_rawComapSomeFin1 h3
  exact tableMatches_rawProd (fun a b ↦ a && !b) hdom h4

/-- One postfix-stack compilation step translating a formula token into a raw transition table. -/
def rawCompileStep (k : ℕ) (Tcan Teq Tadj : RawTable)
    (stk : List RawTable) (tok : ℕ × ℕ × ℕ × ℕ) : List RawTable :=
  let t := tok.1; let m := tok.2.1; let a := tok.2.2.1; let b := tok.2.2.2
  if t = 0 then rawFalsum ((k + 1) ^ m) :: stk
  else if t = 1 then rawReindexPair k m a b Teq :: stk
  else if t = 2 then rawReindexPair k m a b Tadj :: stk
  else if t = 3 then
    rawProd (fun x y ↦ !x || y) ((k + 1) ^ m) (stk.getD 1 (rawFalsum 1))
      (stk.getD 0 (rawFalsum 1)) :: stk.tail.tail
  else if t = 4 then
    rawProjLastDFA k m (rawProd (· && ·) ((k + 1) ^ (m + 1))
      (rawLiftLast k m Tcan) (stk.getD 0 (rawFalsum 1))) :: stk.tail
  else if t = 5 then
    rawProjInfDFA k m (rawProd (· && ·) ((k + 1) ^ (m + 1))
      (rawLiftLast k m Tcan) (stk.getD 0 (rawFalsum 1))) :: stk.tail
  else if t = 6 then
    rawProjEvenDFA k m (rawProd (· && ·) ((k + 1) ^ (m + 1))
      (rawLiftLast k m Tcan) (stk.getD 0 (rawFalsum 1))) :: stk.tail
  else if t = 7 then
    rawProjOddDFA k m (rawProd (· && ·) ((k + 1) ^ (m + 1))
      (rawLiftLast k m Tcan) (stk.getD 0 (rawFalsum 1))) :: stk.tail
  else stk

private theorem primrec₂_rawCompileStep :
    Primrec₂ fun (env : ℕ × RawTable × RawTable × RawTable)
      (st : List RawTable × (ℕ × ℕ × ℕ × ℕ)) ↦
      rawCompileStep env.1 env.2.1 env.2.2.1 env.2.2.2 st.1 st.2 := by
  let X := (ℕ × RawTable × RawTable × RawTable) × (List RawTable × (ℕ × ℕ × ℕ × ℕ))
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hTcan : Primrec fun x : X ↦ x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hTeq : Primrec fun x : X ↦ x.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hTadj : Primrec fun x : X ↦ x.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hstk : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have htok : Primrec fun x : X ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have ht : Primrec fun x : X ↦ x.2.2.1 := Primrec.fst.comp htok
  have hm : Primrec fun x : X ↦ x.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp htok)
  have ha : Primrec fun x : X ↦ x.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp htok))
  have hb : Primrec fun x : X ↦ x.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp htok))
  have hA := Primrec.nat_pow.comp (Primrec.succ.comp hk) hm
  have hA1 := Primrec.nat_pow.comp (Primrec.succ.comp hk) (Primrec.succ.comp hm)
  have hg0 := (Primrec.list_getD (rawFalsum 1)).comp hstk (Primrec.const 0)
  have hg1 := (Primrec.list_getD (rawFalsum 1)).comp hstk (Primrec.const 1)
  have htl1 := Primrec.list_tail.comp hstk
  have htl2 := Primrec.list_tail.comp htl1
  have hkm := hk.pair hm
  have hbody := (primrec_rawProd (· && ·)).comp
    (hA1.pair ((primrec_rawLiftLast.comp (hkm.pair hTcan)).pair hg0))
  have h0 := Primrec.list_cons.comp (primrec_rawFalsum.comp hA) hstk
  have h1 := Primrec.list_cons.comp
    (primrec_rawReindexPair.comp ((hk.pair (hm.pair (ha.pair hb))).pair hTeq)) hstk
  have h2 := Primrec.list_cons.comp
    (primrec_rawReindexPair.comp ((hk.pair (hm.pair (ha.pair hb))).pair hTadj)) hstk
  have h3 := Primrec.list_cons.comp
    ((primrec_rawProd (fun a b ↦ !a || b)).comp (hA.pair (hg1.pair hg0))) htl2
  have h4 := Primrec.list_cons.comp (primrec_rawProjLastDFA.comp (hkm.pair hbody)) htl1
  have h5 := Primrec.list_cons.comp (primrec_rawProjInfDFA.comp (hkm.pair hbody)) htl1
  have h6 := Primrec.list_cons.comp (primrec_rawProjEvenDFA.comp (hkm.pair hbody)) htl1
  have h7 := Primrec.list_cons.comp (primrec_rawProjOddDFA.comp (hkm.pair hbody)) htl1
  exact Primrec.to₂
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) h0
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) h1
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) h2
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) h3
            (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) h4
              (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) h5
                (Primrec.ite (Primrec.eq.comp ht (Primrec.const 6)) h6
                  (Primrec.ite (Primrec.eq.comp ht (Primrec.const 7)) h7 hstk))))))))

/-- Evaluates a postfix token stream against a raw presentation code `(k, Tdom, Teq, Tadj)` by
compiling it to a 0-ary transition table and reading its initial state's acceptance bit. -/
def rawDecide (p : ℕ × RawTable × RawTable × RawTable)
    (toks : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let k := p.1
  let Tcan := rawCanonicalDomainDFA k p.2.1 p.2.2.1
  let stk := toks.foldl (rawCompileStep k Tcan p.2.2.1 p.2.2.2) []
  let T := stk.getD 0 (rawFalsum 1)
  rawAcc T T.2.2.1

/-- `rawDecide` is uniformly primitive recursive. -/
theorem primrec₂_rawDecide : Primrec₂ rawDecide := by
  let X := (ℕ × RawTable × RawTable × RawTable) × List (ℕ × ℕ × ℕ × ℕ)
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hTdom : Primrec fun x : X ↦ x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hTeq : Primrec fun x : X ↦ x.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hTadj : Primrec fun x : X ↦ x.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hTcan := primrec_rawCanonicalDomainDFA.comp (hk.pair (hTdom.pair hTeq))
  have henv := hk.pair (hTcan.pair (hTeq.pair hTadj))
  have hstk := Primrec.list_foldl Primrec.snd (Primrec.const [])
    (Primrec.to₂ (primrec₂_rawCompileStep.comp (henv.comp Primrec.fst) Primrec.snd))
  have hT := (Primrec.list_getD (rawFalsum 1)).comp hstk (Primrec.const 0)
  exact Primrec.to₂ (primrec_rawAcc hT
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp hT))

end Computability.RawDFATable
