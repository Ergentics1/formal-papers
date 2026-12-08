module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Computability.Automata.MyhillNerode
public import PaperLib.Computability.AutomaticSequence.Basic
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import TauCeti.Computability.AutomaticSequence.Kernel

import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Computability.AutomaticSequence.BoundedDigits
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# State Complexity, Minimal Automata, and Partial Acceptors for Automatic Sequences

Develops minimal-automaton theory and state complexity for `k`-automatic sequences (MSD-first and
LSD-first) together with live-state minimization and partial DFAs (`PartialDFA`) for regular
languages:

1. **Base-`k` word valuations and canonical/padded representations**: `lsdVal`, `msdVal`,
   `lsdCanon`, `msdCanon`, and `msdPaddedWord`, with concatenation identities, zero-padding
   invariance, `< k ^ w.length` bounds, and `msdCanon k (q * k ^ e + r) = msdCanon k q ++
   msdPaddedWord k e r` (`2 ≤ k`, `1 ≤ q`, `r < k ^ e`).
2. **All-word MSD/LSD generation and intrinsic DFAO**: `DFAO.GeneratesMsd`, `DFAO.GeneratesLsd`,
   equivalences with `IsAutomatic k h` (`2 ≤ k`), `DFAO.intrinsic`, and `DFAO.msdCanonSeq`.
3. **Word-map Myhill–Nerode congruence and minimal DFAOs**: `WordCongruence`, `WordQuotient`,
   `wordNerodeDFAO`, reachable/total state minimality bounds, distinguishability lower bounds,
   `msdMinimalDFAO`, `lsdMinimalDFAO`, `msdStateComplexity`, `lsdStateComplexity`, `interiorSeq`,
   `WordQuotient (lsdWordMap k h) ≃ kernel k h` (`lsdStateComplexity k h = (kernel k h).ncard`),
   and `InfiniteWord.oneSidedComplexity_comp_le`.
4. **Dead states, live Nerode states, and partial DFAs**: `DFA.IsDeadState`, `DFA.IsLiveState`,
   `Language.subsingleton_isDeadNerodeClass`, `Language.LiveNerodeQuotient`,
   `Language.liveStateCount`, `AutomaticSequence.PartialDFA` (`none` dead sink in
   `PartialDFA.toDFA`), live-state minimality bounds, and distinguishability lower bounds.
5. **Non-vacuity and sharpness witnesses**: exact MSD/LSD state complexities for `thueMorse`
   (`2` and `2`) and binary parity (`2 < 3`), plus `evenFalsePartialDFA` (`liveStateCount = 2 < 3 =
   Nat.card NerodeQuotient`).

## Main declarations

- `AutomaticSequence.lsdVal`, `AutomaticSequence.msdVal`, `AutomaticSequence.lsdCanon`,
  `AutomaticSequence.msdCanon`, `AutomaticSequence.msdPaddedWord`,
  `AutomaticSequence.msdCanon_mul_pow_add`.
- `TauCeti.DFAO.GeneratesMsd`, `TauCeti.DFAO.GeneratesLsd`, `TauCeti.DFAO.intrinsic`,
  `TauCeti.DFAO.msdCanonSeq`.
- `AutomaticSequence.WordCongruence`, `AutomaticSequence.wordSetoid`,
  `AutomaticSequence.WordQuotient`, `AutomaticSequence.wordQuotientMk`,
  `AutomaticSequence.wordNerodeDFAO`,
  `AutomaticSequence.natCard_wordQuotient_le_of_output_eval_eq`,
  `AutomaticSequence.card_le_natCard_wordQuotient_of_distinguishable`.
- `AutomaticSequence.msdWordMap`, `AutomaticSequence.lsdWordMap`,
  `AutomaticSequence.msdMinimalDFAO`, `AutomaticSequence.lsdMinimalDFAO`,
  `AutomaticSequence.msdStateComplexity`, `AutomaticSequence.lsdStateComplexity`,
  `AutomaticSequence.interiorSeq`, `AutomaticSequence.lsdWordQuotientEquivKernel`,
  `AutomaticSequence.lsdStateComplexity_eq_ncard_kernel`,
  `InfiniteWord.oneSidedComplexity_comp_le`.
- `DFA.IsDeadState`, `DFA.IsLiveState`, `Language.IsDeadNerodeClass`,
  `Language.LiveNerodeQuotient`, `Language.liveStateCount`,
  `Language.natCard_liveNerodeQuotient_le_of_accepts_eq`, `AutomaticSequence.PartialDFA`,
  `Language.natCard_liveNerodeQuotient_le_of_partialDFA_accepts_eq`,
  `Language.card_le_liveStateCount_of_distinguishable`.
-/

@[expose] public section

namespace AutomaticSequence

open TauCeti

/-! ### 1. Base-`k` word valuations and canonical/padded representations -/

section WordValuations

/-- Least-significant-digit-first base-`k` valuation of a digit word `w : List (Fin k)`. -/
def lsdVal (k : ℕ) (w : List (Fin k)) : ℕ := Nat.ofDigits k (w.map Fin.val)

/-- Definitional unfolding of `TauCeti.lsdVal`. -/
theorem lsdVal_def (k : ℕ) (w : List (Fin k)) :
    lsdVal k w = Nat.ofDigits k (w.map Fin.val) := rfl

/-- Least-significant-digit-first valuation of the empty word is `0`. -/
@[simp, grind =] theorem lsdVal_nil (k : ℕ) : lsdVal k [] = 0 := rfl

/-- Cons recurrence for `TauCeti.lsdVal`. -/
@[simp, grind =] theorem lsdVal_cons (k : ℕ) (d : Fin k) (w : List (Fin k)) :
    lsdVal k (d :: w) = d.val + k * lsdVal k w := rfl

/-- Singleton evaluation for `TauCeti.lsdVal`. -/
theorem lsdVal_singleton (k : ℕ) (d : Fin k) : lsdVal k [d] = d.val := by simp

/-- A block of zero digits has least-significant-first valuation `0`. -/
@[simp, grind =] theorem lsdVal_replicate_zero (k : ℕ) [NeZero k] (m : ℕ) :
    lsdVal k (List.replicate m 0) = 0 := by simp [lsdVal_def]

/-- Concatenation formula for `TauCeti.lsdVal`. -/
@[simp, grind =] theorem lsdVal_append (k : ℕ) (u v : List (Fin k)) :
    lsdVal k (u ++ v) = lsdVal k u + k ^ u.length * lsdVal k v := by
  simp [lsdVal_def, Nat.ofDigits_append]

/-- Appending one digit on the right in `TauCeti.lsdVal`. -/
theorem lsdVal_append_singleton (k : ℕ) (w : List (Fin k)) (d : Fin k) :
    lsdVal k (w ++ [d]) = lsdVal k w + k ^ w.length * d.val := by simp

/-- Appending trailing zeros preserves `TauCeti.lsdVal`. -/
theorem lsdVal_append_replicate_zero (k : ℕ) [NeZero k] (w : List (Fin k)) (m : ℕ) :
    lsdVal k (w ++ List.replicate m 0) = lsdVal k w := by simp

/-- Strict power bound `lsdVal k w < k ^ w.length`. -/
theorem lsdVal_lt_pow (k : ℕ) (w : List (Fin k)) : lsdVal k w < k ^ w.length := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [lsdVal_cons, List.length_cons, pow_succ']
    have hd : d.val < k := d.isLt
    calc d.val + k * lsdVal k w < k + k * lsdVal k w := by omega
      _ = k * (lsdVal k w + 1) := by ring
      _ ≤ k * k ^ w.length := Nat.mul_le_mul_left k ih

/-- Most-significant-digit-first base-`k` valuation of a digit word `w : List (Fin k)`. -/
def msdVal (k : ℕ) (w : List (Fin k)) : ℕ := Nat.ofDigits k (w.map Fin.val).reverse

/-- Definitional unfolding of `TauCeti.msdVal`. -/
theorem msdVal_def (k : ℕ) (w : List (Fin k)) :
    msdVal k w = Nat.ofDigits k (w.map Fin.val).reverse := rfl

/-- Relating `msdVal` to `lsdVal` via word reversal. -/
theorem msdVal_eq_lsdVal_reverse (k : ℕ) (w : List (Fin k)) :
    msdVal k w = lsdVal k w.reverse := by simp [msdVal_def, lsdVal_def, List.map_reverse]

/-- Relating `lsdVal` to `msdVal` via word reversal. -/
theorem lsdVal_eq_msdVal_reverse (k : ℕ) (w : List (Fin k)) :
    lsdVal k w = msdVal k w.reverse := by simp [msdVal_eq_lsdVal_reverse]

/-- Most-significant-digit-first valuation of the empty word is `0`. -/
@[simp, grind =] theorem msdVal_nil (k : ℕ) : msdVal k [] = 0 := rfl

/-- Most-significant-digit-first valuation of a one-digit word `[d]` is `d.val`. -/
@[simp, grind =] theorem msdVal_singleton (k : ℕ) (d : Fin k) : msdVal k [d] = d.val := by
  simp [msdVal_def]

/-- Leading zero digits do not affect `TauCeti.msdVal`. -/
@[simp, grind =] theorem msdVal_cons_zero (k : ℕ) [NeZero k] (w : List (Fin k)) :
    msdVal k (0 :: w) = msdVal k w := by simp [msdVal_def, Nat.ofDigits_append]

/-- Any block of zero digits has most-significant-first valuation `0`. -/
@[simp, grind =] theorem msdVal_replicate_zero (k : ℕ) [NeZero k] (m : ℕ) :
    msdVal k (List.replicate m 0) = 0 := by simp [msdVal_eq_lsdVal_reverse]

/-- Concatenation formula for `TauCeti.msdVal`. -/
@[simp, grind =] theorem msdVal_append (k : ℕ) (u v : List (Fin k)) :
    msdVal k (u ++ v) = k ^ v.length * msdVal k u + msdVal k v := by
  rw [msdVal_eq_lsdVal_reverse, List.reverse_append, lsdVal_append, List.length_reverse,
    ← msdVal_eq_lsdVal_reverse, ← msdVal_eq_lsdVal_reverse, add_comm]

/-- Prepending a block of leading zero digits preserves `TauCeti.msdVal`. -/
theorem msdVal_replicate_zero_append (k : ℕ) [NeZero k] (m : ℕ) (w : List (Fin k)) :
    msdVal k (List.replicate m 0 ++ w) = msdVal k w := by simp

/-- Appending one digit on the right in `TauCeti.msdVal`:
`msdVal k (w ++ [d]) = k * msdVal k w + d.val`. -/
theorem msdVal_append_singleton (k : ℕ) (w : List (Fin k)) (d : Fin k) :
    msdVal k (w ++ [d]) = k * msdVal k w + d.val := by simp

/-- Strict power bound `msdVal k w < k ^ w.length`. -/
theorem msdVal_lt_pow (k : ℕ) (w : List (Fin k)) : msdVal k w < k ^ w.length := by
  rw [msdVal_eq_lsdVal_reverse, ← List.length_reverse]; exact lsdVal_lt_pow k w.reverse

/-- Canonical least-significant-digit-first base-`k` word representing `n : ℕ`. -/
def lsdCanon (k : ℕ) [NeZero k] (n : ℕ) : List (Fin k) := (Nat.digits k n).map (Fin.ofNat k)

/-- Definitional unfolding of `TauCeti.lsdCanon`. -/
theorem lsdCanon_def (k : ℕ) [NeZero k] (n : ℕ) :
    lsdCanon k n = (Nat.digits k n).map (Fin.ofNat k) := rfl

/-- Canonical LSD representation of `0` is the empty word. -/
@[simp, grind =] theorem lsdCanon_zero (k : ℕ) [NeZero k] : lsdCanon k 0 = [] := by
  simp [lsdCanon_def]

/-- Evaluating `lsdCanon k n` via `lsdVal k` recovers `n` for `2 ≤ k`. -/
@[simp, grind =] theorem lsdVal_lsdCanon {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) :
    lsdVal k (lsdCanon k n) = n := by
  rw [lsdVal_def, lsdCanon_def, Nat.map_val_map_ofNat_digits hk, Nat.ofDigits_digits]

/-- Canonical most-significant-digit-first base-`k` word representing `n : ℕ`. -/
def msdCanon (k : ℕ) [NeZero k] (n : ℕ) : List (Fin k) :=
  ((Nat.digits k n).map (Fin.ofNat k)).reverse

/-- Definitional unfolding of `TauCeti.msdCanon`. -/
theorem msdCanon_def (k : ℕ) [NeZero k] (n : ℕ) :
    msdCanon k n = ((Nat.digits k n).map (Fin.ofNat k)).reverse := rfl

/-- `msdCanon` is the reversal of `lsdCanon`. -/
theorem msdCanon_eq_reverse_lsdCanon (k : ℕ) [NeZero k] (n : ℕ) :
    msdCanon k n = (lsdCanon k n).reverse := rfl

/-- Canonical MSD representation of `0` is the empty word. -/
@[simp, grind =] theorem msdCanon_zero (k : ℕ) [NeZero k] : msdCanon k 0 = [] := by
  simp [msdCanon_def]

/-- For `k ≠ 0` and `n ≠ 0`, `msdCanon k n` is nonempty. -/
theorem msdCanon_ne_nil (k : ℕ) [NeZero k] {n : ℕ} (hn : n ≠ 0) : msdCanon k n ≠ [] := by
  simp [msdCanon_def, Nat.digits_ne_nil_iff_ne_zero, hn]

/-- Evaluating `msdCanon k n` via `msdVal k` recovers `n` for `2 ≤ k`. -/
@[simp, grind =] theorem msdVal_msdCanon {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) :
    msdVal k (msdCanon k n) = n := by
  rw [msdVal_eq_lsdVal_reverse, msdCanon_eq_reverse_lsdCanon, List.reverse_reverse]
  exact lsdVal_lsdCanon hk n

/-- Length bound `(msdCanon k r).length ≤ e` for `2 ≤ k` and `r < k ^ e`. -/
theorem length_msdCanon_le {k e r : ℕ} [NeZero k] (hk : 2 ≤ k) (hr : r < k ^ e) :
    (msdCanon k r).length ≤ e := by
  simpa [msdCanon_def] using (Nat.digits_length_le_iff hk r).mpr hr

/-- Zero-padded length-`e` most-significant-digit-first word for `r` in base `k`. -/
def msdPaddedWord (k e r : ℕ) [NeZero k] : List (Fin k) := (paddedDigitsWord k e r).reverse

/-- Definitional unfolding of `TauCeti.msdPaddedWord`. -/
theorem msdPaddedWord_def (k e r : ℕ) [NeZero k] :
    msdPaddedWord k e r = (paddedDigitsWord k e r).reverse := rfl

/-- Length of `msdPaddedWord k e r` is `e` whenever `2 ≤ k` and `r < k ^ e`. -/
@[simp, grind =] theorem length_msdPaddedWord {k e r : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hr : r < k ^ e) : (msdPaddedWord k e r).length = e := by
  simp [msdPaddedWord_def, length_paddedDigitsWord hk hr]

/-- Evaluating `msdPaddedWord k e r` via `msdVal k` recovers `r` for `2 ≤ k`. -/
@[simp, grind =] theorem msdVal_msdPaddedWord {k : ℕ} [NeZero k] (hk : 2 ≤ k) (e r : ℕ) :
    msdVal k (msdPaddedWord k e r) = r := by
  rw [msdVal_eq_lsdVal_reverse, msdPaddedWord_def, List.reverse_reverse, lsdVal_def]
  exact ofDigits_map_val_paddedDigitsWord hk e r

/-- Block decomposition `msdCanon k (q * k ^ e + r) = msdCanon k q ++ msdPaddedWord k e r` for
`2 ≤ k`, `1 ≤ q`, and `r < k ^ e`. -/
theorem msdCanon_mul_pow_add {k q e r : ℕ} [NeZero k] (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hr : r < k ^ e) :
    msdCanon k (q * k ^ e + r) = msdCanon k q ++ msdPaddedWord k e r := by
  have hdigits : Nat.digits k (q * k ^ e + r) =
      (Nat.digits k r ++ List.replicate (e - (Nat.digits k r).length) 0) ++ Nat.digits k q := by
    rw [mul_comm q (k ^ e), Nat.digits_append_zeroes_append_digits hk hq,
      Nat.add_sub_cancel' ((Nat.digits_length_le_iff hk r).mpr hr), add_comm]
  simp only [msdCanon_def, msdPaddedWord_def, paddedDigitsWord_def, hdigits, List.map_append,
    List.reverse_append]

end WordValuations

end AutomaticSequence

/-! ### 2. All-word MSD/LSD generation, intrinsic DFAO, and canonical MSD state sequence -/

section AllWordGeneration

namespace TauCeti.DFAO

open AutomaticSequence

/-- `M` computes `h : ℕ → Δ` most significant digit first on **every** word `w : List (Fin k)`. -/
def GeneratesMsd (k : ℕ) {σ Δ : Type*} (M : DFAO (Fin k) σ Δ) (h : ℕ → Δ) : Prop :=
  ∀ w : List (Fin k), M.output (M.eval w) = h (msdVal k w)

/-- Definitional unfolding of `TauCeti.DFAO.GeneratesMsd`. -/
theorem generatesMsd_def (k : ℕ) {σ Δ : Type*} (M : DFAO (Fin k) σ Δ) (h : ℕ → Δ) :
    M.GeneratesMsd k h = ∀ w : List (Fin k), M.output (M.eval w) = h (msdVal k w) := rfl

/-- Characterization of `TauCeti.DFAO.GeneratesMsd`. -/
@[simp, grind =] theorem generatesMsd_iff (k : ℕ) {σ Δ : Type*} (M : DFAO (Fin k) σ Δ)
    (h : ℕ → Δ) :
    M.GeneratesMsd k h ↔ ∀ w : List (Fin k), M.output (M.eval w) = h (msdVal k w) := Iff.rfl

/-- `M` computes `h : ℕ → Δ` least significant digit first on **every** word `w : List (Fin k)`. -/
def GeneratesLsd (k : ℕ) {σ Δ : Type*} (M : DFAO (Fin k) σ Δ) (h : ℕ → Δ) : Prop :=
  ∀ w : List (Fin k), M.output (M.eval w) = h (lsdVal k w)

/-- Definitional unfolding of `TauCeti.DFAO.GeneratesLsd`. -/
theorem generatesLsd_def (k : ℕ) {σ Δ : Type*} (M : DFAO (Fin k) σ Δ) (h : ℕ → Δ) :
    M.GeneratesLsd k h = ∀ w : List (Fin k), M.output (M.eval w) = h (lsdVal k w) := rfl

/-- Characterization of `TauCeti.DFAO.GeneratesLsd`. -/
@[simp, grind =] theorem generatesLsd_iff (k : ℕ) {σ Δ : Type*} (M : DFAO (Fin k) σ Δ)
    (h : ℕ → Δ) :
    M.GeneratesLsd k h ↔ ∀ w : List (Fin k), M.output (M.eval w) = h (lsdVal k w) := Iff.rfl

/-- A finite-state automaton generating `h` MSD-first on all words witnesses `IsAutomatic k h`
for `2 ≤ k`. -/
theorem GeneratesMsd.isAutomatic {k : ℕ} [NeZero k] {σ Δ : Type*} [Finite σ]
    {M : DFAO (Fin k) σ Δ} {h : ℕ → Δ} (hk : 2 ≤ k) (hM : M.GeneratesMsd k h) :
    IsAutomatic k h := by
  have : Finite (Set.range M.output) := Set.finite_range M.output
  convert M.reverse.isAutomatic with n
  rw [M.output_eval_reverse, hM]
  exact congrArg h (msdVal_msdCanon hk n).symm

/-- A finite-state automaton generating `h` LSD-first on all words witnesses `IsAutomatic k h`
for `2 ≤ k`. -/
theorem GeneratesLsd.isAutomatic {k : ℕ} [NeZero k] {σ Δ : Type*} [Finite σ]
    {M : DFAO (Fin k) σ Δ} {h : ℕ → Δ} (hk : 2 ≤ k) (hM : M.GeneratesLsd k h) :
    IsAutomatic k h := by
  convert M.isAutomatic with n
  rw [hM]
  exact congrArg h (lsdVal_lsdCanon hk n).symm

/-- The intrinsic DFAO associated with `M`, outputting the reached state directly. -/
def intrinsic {α σ Δ : Type*} (M : DFAO α σ Δ) : DFAO α σ σ where
  step := M.step
  start := M.start
  output := id

/-- Definitional unfolding of `TauCeti.DFAO.intrinsic`. -/
theorem intrinsic_def {α σ Δ : Type*} (M : DFAO α σ Δ) :
    M.intrinsic = { step := M.step, start := M.start, output := id } := rfl

/-- Transition function of `M.intrinsic` coincides with `M.step`. -/
@[simp, grind =] theorem intrinsic_step {α σ Δ : Type*} (M : DFAO α σ Δ) :
    M.intrinsic.step = M.step := rfl

/-- Initial state of `M.intrinsic` coincides with `M.start`. -/
@[simp, grind =] theorem intrinsic_start {α σ Δ : Type*} (M : DFAO α σ Δ) :
    M.intrinsic.start = M.start := rfl

/-- Output map of `M.intrinsic` is the identity on states. -/
@[simp, grind =] theorem intrinsic_output {α σ Δ : Type*} (M : DFAO α σ Δ) (q : σ) :
    M.intrinsic.output q = q := rfl

/-- Extended transition evaluation of `M.intrinsic` coincides with `M.evalFrom`. -/
@[simp, grind =] theorem evalFrom_intrinsic {α σ Δ : Type*} (M : DFAO α σ Δ) (q : σ)
    (w : List α) : M.intrinsic.evalFrom q w = M.evalFrom q w := by
  induction w generalizing q with
  | nil => simp [DFAO.evalFrom_nil]
  | cons a w ih => simp [DFAO.evalFrom_cons, ih]

/-- Word evaluation of `M.intrinsic` coincides with `M.eval`. -/
@[simp, grind =] theorem eval_intrinsic {α σ Δ : Type*} (M : DFAO α σ Δ) (w : List α) :
    M.intrinsic.eval w = M.eval w := by simp [DFAO.eval_eq_evalFrom]

/-- The canonical MSD state sequence `n ↦ M.eval (msdCanon k n)` of an automaton `M`. -/
def msdCanonSeq (k : ℕ) [NeZero k] {σ Δ : Type*} (M : DFAO (Fin k) σ Δ) (n : ℕ) : σ :=
  M.eval (msdCanon k n)

/-- Definitional unfolding of `TauCeti.DFAO.msdCanonSeq`. -/
theorem msdCanonSeq_def (k : ℕ) [NeZero k] {σ Δ : Type*} (M : DFAO (Fin k) σ Δ) (n : ℕ) :
    M.msdCanonSeq k n = M.eval (msdCanon k n) := rfl

/-- At `n = 0`, `M.msdCanonSeq k 0` equals `M.start`. -/
@[simp, grind =] theorem msdCanonSeq_zero (k : ℕ) [NeZero k] {σ Δ : Type*}
    (M : DFAO (Fin k) σ Δ) : M.msdCanonSeq k 0 = M.start := by simp [msdCanonSeq_def]

/-- When `M.GeneratesMsd k h` and `2 ≤ k`, `M.output (M.msdCanonSeq k n) = h n` for all `n`. -/
theorem output_msdCanonSeq_eq {k : ℕ} [NeZero k] {σ Δ : Type*} {M : DFAO (Fin k) σ Δ}
    {h : ℕ → Δ} (hk : 2 ≤ k) (hM : M.GeneratesMsd k h) (n : ℕ) :
    M.output (M.msdCanonSeq k n) = h n := by
  rw [msdCanonSeq_def, hM, msdVal_msdCanon hk n]

end TauCeti.DFAO

namespace TauCeti.IsAutomatic

open AutomaticSequence

/-- For `2 ≤ k`, every `k`-automatic sequence admits a finite-state DFAO generating it MSD-first
on all words. -/
theorem exists_dfao_generatesMsd {k : ℕ} [NeZero k] {Δ : Type*} {h : ℕ → Δ}
    (hk : 2 ≤ k) (ha : IsAutomatic k h) :
    ∃ (σ : Type) (_ : Fintype σ) (M : DFAO (Fin k) σ Δ), M.GeneratesMsd k h := by
  obtain ⟨σ, hfin, M, hM⟩ :=
    (isAutomatic_iff_exists_dfao_output_eval_eq_ofDigits_reverse (d := k - 1) hk
      (by omega)).mp ha
  refine ⟨σ, hfin, M.comap (Fin.cast (by omega)), fun w ↦ ?_⟩
  rw [DFAO.comap_output, DFAO.eval_comap, hM]
  simp [msdVal_def, Function.comp_def]

/-- For `2 ≤ k`, every `k`-automatic sequence admits a finite-state DFAO generating it LSD-first
on all words. -/
theorem exists_dfao_generatesLsd {k : ℕ} [NeZero k] {Δ : Type*} {h : ℕ → Δ}
    (hk : 2 ≤ k) (ha : IsAutomatic k h) :
    ∃ (σ : Type) (_ : Fintype σ) (M : DFAO (Fin k) σ Δ), M.GeneratesLsd k h := by
  obtain ⟨σ, hfin, M, hM⟩ := ha.exists_dfao_output_eval_eq_ofDigits hk (k - 1)
  refine ⟨σ, hfin, M.comap (Fin.cast (by omega)), fun w ↦ ?_⟩
  rw [DFAO.comap_output, DFAO.eval_comap, hM]
  simp [lsdVal_def, Function.comp_def]

end TauCeti.IsAutomatic

end AllWordGeneration

namespace AutomaticSequence

open TauCeti

/-! ### 3. Word-map Myhill–Nerode congruence, minimal DFAOs, and state complexity -/

section WordNerode

variable {α σ Δ : Type*}

/-- Right-invariant Myhill–Nerode congruence associated with a word map `f : List α → Δ`:
`u` and `v` are congruent when `f (u ++ w) = f (v ++ w)` for every suffix `w`. -/
def WordCongruence (f : List α → Δ) (u v : List α) : Prop := ∀ w : List α, f (u ++ w) = f (v ++ w)

/-- Definitional unfolding of `TauCeti.WordCongruence`. -/
theorem wordCongruence_def (f : List α → Δ) (u v : List α) :
    WordCongruence f u v = ∀ w : List α, f (u ++ w) = f (v ++ w) := rfl

/-- Characterization of `TauCeti.WordCongruence`. -/
@[simp, grind =] theorem wordCongruence_iff (f : List α → Δ) {u v : List α} :
    WordCongruence f u v ↔ ∀ w : List α, f (u ++ w) = f (v ++ w) := Iff.rfl

/-- Congruent words have the same image under `f`. -/
theorem WordCongruence.eq {f : List α → Δ} {u v : List α} (h : WordCongruence f u v) :
    f u = f v := by simpa using h []

/-- Reflexivity of `TauCeti.WordCongruence`. -/
@[refl] theorem WordCongruence.refl (f : List α → Δ) (u : List α) :
    WordCongruence f u u := fun _ ↦ rfl

/-- Symmetry of `TauCeti.WordCongruence`. -/
@[symm] theorem WordCongruence.symm {f : List α → Δ} {u v : List α}
    (h : WordCongruence f u v) : WordCongruence f v u := fun w ↦ (h w).symm

/-- Transitivity of `TauCeti.WordCongruence`. -/
@[trans] theorem WordCongruence.trans {f : List α → Δ} {u v w : List α}
    (huv : WordCongruence f u v) (hvw : WordCongruence f v w) : WordCongruence f u w :=
  fun z ↦ (huv z).trans (hvw z)

/-- `WordCongruence f` is an equivalence relation on `List α`. -/
theorem wordCongruence_equivalence (f : List α → Δ) : Equivalence (WordCongruence f) :=
  ⟨WordCongruence.refl f, WordCongruence.symm, WordCongruence.trans⟩

/-- Right-invariance of `WordCongruence` under appending a word `z`. -/
theorem WordCongruence.append_right {f : List α → Δ} {u v : List α}
    (h : WordCongruence f u v) (z : List α) : WordCongruence f (u ++ z) (v ++ z) :=
  fun w ↦ by simpa [List.append_assoc] using h (z ++ w)

/-- Right-invariance of `WordCongruence` under appending a single symbol `a`. -/
theorem WordCongruence.append_singleton {f : List α → Δ} {u v : List α}
    (h : WordCongruence f u v) (a : α) : WordCongruence f (u ++ [a]) (v ++ [a]) :=
  h.append_right [a]

/-- The setoid on `List α` induced by `WordCongruence f`. -/
def wordSetoid (f : List α → Δ) : Setoid (List α) where
  r := WordCongruence f
  iseqv := wordCongruence_equivalence f

/-- Definitional unfolding of `TauCeti.wordSetoid`. -/
theorem wordSetoid_def (f : List α → Δ) :
    wordSetoid f = ⟨WordCongruence f, wordCongruence_equivalence f⟩ := rfl

/-- Two words are related by `wordSetoid f` iff they satisfy `WordCongruence f`. -/
theorem wordSetoid_r (f : List α → Δ) (u v : List α) :
    (wordSetoid f).r u v ↔ WordCongruence f u v := Iff.rfl

/-- The Myhill–Nerode quotient state space of a word map `f : List α → Δ`. -/
def WordQuotient (f : List α → Δ) : Type _ := Quotient (wordSetoid f)

/-- Definitional unfolding of `TauCeti.WordQuotient`. -/
theorem wordQuotient_def (f : List α → Δ) : WordQuotient f = Quotient (wordSetoid f) := rfl

/-- The canonical quotient projection onto `WordQuotient f`. -/
def wordQuotientMk (f : List α → Δ) (u : List α) : WordQuotient f := Quotient.mk (wordSetoid f) u

/-- Definitional unfolding of `TauCeti.wordQuotientMk`. -/
theorem wordQuotientMk_def (f : List α → Δ) (u : List α) :
    wordQuotientMk f u = Quotient.mk (wordSetoid f) u := rfl

/-- Two quotient classes `wordQuotientMk f u` and `wordQuotientMk f v` agree iff
`WordCongruence f u v`. -/
@[simp, grind =] theorem wordQuotientMk_eq_iff (f : List α → Δ) {u v : List α} :
    wordQuotientMk f u = wordQuotientMk f v ↔ WordCongruence f u v := Quotient.eq

/-- Surjectivity of `wordQuotientMk f`. -/
theorem wordQuotientMk_surjective (f : List α → Δ) :
    Function.Surjective (wordQuotientMk f) := Quotient.mk_surjective

/-- Chosen representative word of a class `q : WordQuotient f`. -/
noncomputable def WordQuotient.out {f : List α → Δ} (q : WordQuotient f) : List α := Quotient.out q

/-- Definitional unfolding of `TauCeti.WordQuotient.out`. -/
theorem WordQuotient.out_def {f : List α → Δ} (q : WordQuotient f) : q.out = Quotient.out q := rfl

/-- Projecting `q.out` via `wordQuotientMk f` recovers `q`. -/
@[simp, grind =] theorem wordQuotientMk_out (f : List α → Δ) (q : WordQuotient f) :
    wordQuotientMk f q.out = q := Quotient.out_eq q

/-- The canonical minimal deterministic output automaton `wordNerodeDFAO f` computing
`f : List α → Δ`. -/
def wordNerodeDFAO (f : List α → Δ) : DFAO α (WordQuotient f) Δ where
  step q a := Quotient.liftOn q (fun u ↦ wordQuotientMk f (u ++ [a]))
    (fun _ _ huv ↦ Quotient.sound (huv.append_singleton a))
  start := wordQuotientMk f []
  output q := Quotient.liftOn q f (fun _ _ huv ↦ huv.eq)

/-- Definitional unfolding of `TauCeti.wordNerodeDFAO`. -/
theorem wordNerodeDFAO_def (f : List α → Δ) :
    wordNerodeDFAO f =
      { step := fun q a ↦ Quotient.liftOn q (fun u ↦ wordQuotientMk f (u ++ [a]))
          (fun _ _ huv ↦ Quotient.sound (huv.append_singleton a))
        start := wordQuotientMk f []
        output := fun q ↦ Quotient.liftOn q f (fun _ _ huv ↦ huv.eq) } := rfl

/-- The start state of `wordNerodeDFAO f` is `wordQuotientMk f []`. -/
@[simp, grind =] theorem wordNerodeDFAO_start (f : List α → Δ) :
    (wordNerodeDFAO f).start = wordQuotientMk f [] := rfl

/-- One-step transition of `wordNerodeDFAO f` on `wordQuotientMk f u`. -/
@[simp, grind =] theorem wordNerodeDFAO_step (f : List α → Δ) (u : List α) (a : α) :
    (wordNerodeDFAO f).step (wordQuotientMk f u) a = wordQuotientMk f (u ++ [a]) := rfl

/-- Output of `wordNerodeDFAO f` on `wordQuotientMk f u`. -/
@[simp, grind =] theorem wordNerodeDFAO_output (f : List α → Δ) (u : List α) :
    (wordNerodeDFAO f).output (wordQuotientMk f u) = f u := rfl

/-- Extended transition evaluation of `wordNerodeDFAO f` from `wordQuotientMk f u`. -/
@[simp, grind =] theorem evalFrom_wordNerodeDFAO (f : List α → Δ) (u w : List α) :
    (wordNerodeDFAO f).evalFrom (wordQuotientMk f u) w = wordQuotientMk f (u ++ w) := by
  induction w generalizing u with
  | nil => simp
  | cons a w ih =>
    simp only [DFAO.evalFrom_cons, wordNerodeDFAO_step, ih, List.append_assoc,
      List.singleton_append]

/-- Evaluating `wordNerodeDFAO f` from its start state reaches `wordQuotientMk f w`. -/
@[simp, grind =] theorem eval_wordNerodeDFAO (f : List α → Δ) (w : List α) :
    (wordNerodeDFAO f).eval w = wordQuotientMk f w := by simp [DFAO.eval_eq_evalFrom]

/-- `wordNerodeDFAO f` outputs `f w` on every word `w`. -/
theorem output_eval_wordNerodeDFAO (f : List α → Δ) (w : List α) :
    (wordNerodeDFAO f).output ((wordNerodeDFAO f).eval w) = f w := by simp

/-- Every state of `wordNerodeDFAO f` is reachable from the initial state. -/
theorem eval_wordNerodeDFAO_surjective (f : List α → Δ) :
    Function.Surjective (wordNerodeDFAO f).eval := fun q ↦ by
  obtain ⟨w, rfl⟩ := wordQuotientMk_surjective f q
  exact ⟨w, eval_wordNerodeDFAO f w⟩

/-- If `M` computes `f` on all words and reaches the same state on `u` and `v`, then
`WordCongruence f u v`. -/
theorem wordCongruence_of_output_eval_eq {M : DFAO α σ Δ} {f : List α → Δ}
    (hf : ∀ w : List α, M.output (M.eval w) = f w) {u v : List α}
    (huv : M.eval u = M.eval v) : WordCongruence f u v := fun w ↦ by
  rw [← hf (u ++ w), ← hf (v ++ w), DFAO.eval_append, DFAO.eval_append, huv]

/-- Canonical state map from `WordQuotient f` into the state space `σ` of `M`, sending `q` to
`M.eval q.out`. -/
noncomputable def wordQuotientToState (M : DFAO α σ Δ) (f : List α → Δ)
    (q : WordQuotient f) : σ := M.eval q.out

/-- Definitional unfolding of `TauCeti.wordQuotientToState`. -/
theorem wordQuotientToState_def (M : DFAO α σ Δ) (f : List α → Δ) (q : WordQuotient f) :
    wordQuotientToState M f q = M.eval q.out := rfl

/-- `wordQuotientToState M f` maps every class into `M.reachable`. -/
theorem wordQuotientToState_mem_reachable (M : DFAO α σ Δ) (f : List α → Δ)
    (q : WordQuotient f) : wordQuotientToState M f q ∈ M.reachable :=
  (M.mem_reachable_iff).mpr ⟨q.out, rfl⟩

/-- When `M` computes `f` on all words, `wordQuotientToState M f` is injective. -/
theorem wordQuotientToState_injective {M : DFAO α σ Δ} {f : List α → Δ}
    (hf : ∀ w : List α, M.output (M.eval w) = f w) :
    Function.Injective (wordQuotientToState M f) := fun q₁ q₂ h ↦ by
  rw [← wordQuotientMk_out f q₁, ← wordQuotientMk_out f q₂, wordQuotientMk_eq_iff]
  exact wordCongruence_of_output_eval_eq hf h

/-- An automaton with finitely many reachable states computing `f` forces `WordQuotient f` to be
finite. -/
theorem finite_wordQuotient_of_finite_reachable {M : DFAO α σ Δ} {f : List α → Δ}
    (hfin : M.reachable.Finite) (hf : ∀ w : List α, M.output (M.eval w) = f w) :
    Finite (WordQuotient f) := by
  have := hfin.to_subtype
  exact Finite.of_injective
    (fun q : WordQuotient f ↦
      (⟨wordQuotientToState M f q, wordQuotientToState_mem_reachable M f q⟩ : M.reachable))
    fun _ _ h ↦ wordQuotientToState_injective hf (congrArg Subtype.val h)

/-- A finite-state automaton computing `f` forces `WordQuotient f` to be finite. -/
theorem finite_wordQuotient_of_output_eval_eq {M : DFAO α σ Δ} {f : List α → Δ} [Finite σ]
    (hf : ∀ w : List α, M.output (M.eval w) = f w) : Finite (WordQuotient f) :=
  Finite.of_injective (wordQuotientToState M f) (wordQuotientToState_injective hf)

/-- Reachable-state minimality bound: `Nat.card (WordQuotient f) ≤ Nat.card M.reachable` whenever
`M` computes `f` on all words and `M.reachable` is finite. -/
theorem natCard_wordQuotient_le_reachable_of_output_eval_eq {M : DFAO α σ Δ} {f : List α → Δ}
    (hfin : M.reachable.Finite) (hf : ∀ w : List α, M.output (M.eval w) = f w) :
    Nat.card (WordQuotient f) ≤ Nat.card M.reachable := by
  have := hfin.to_subtype
  exact Nat.card_le_card_of_injective
    (fun q : WordQuotient f ↦
      (⟨wordQuotientToState M f q, wordQuotientToState_mem_reachable M f q⟩ : M.reachable))
    fun _ _ h ↦ wordQuotientToState_injective hf (congrArg Subtype.val h)

/-- Total-state minimality bound: `Nat.card (WordQuotient f) ≤ Nat.card σ` whenever `M` has finite
state space `σ` and computes `f` on all words. -/
theorem natCard_wordQuotient_le_of_output_eval_eq {M : DFAO α σ Δ} {f : List α → Δ} [Finite σ]
    (hf : ∀ w : List α, M.output (M.eval w) = f w) :
    Nat.card (WordQuotient f) ≤ Nat.card σ :=
  Nat.card_le_card_of_injective (wordQuotientToState M f) (wordQuotientToState_injective hf)

/-- Distinguishability lower bound for finite sets of words: if `WordQuotient f` is finite and
`S : Finset (List α)` consists of pairwise `WordCongruence f`-distinguishable words, then
`S.card ≤ Nat.card (WordQuotient f)`. -/
theorem card_le_natCard_wordQuotient_of_distinguishable {f : List α → Δ}
    [Finite (WordQuotient f)] (S : Finset (List α))
    (hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ WordCongruence f u v) :
    S.card ≤ Nat.card (WordQuotient f) := by
  have hinj : Function.Injective (fun u : S ↦ wordQuotientMk f u.1) := by
    intro u v huv
    by_contra hne
    exact hdist u.1 u.2 v.1 v.2 (fun h ↦ hne (Subtype.ext h))
      ((wordQuotientMk_eq_iff f).mp huv)
  simpa using Nat.card_le_card_of_injective _ hinj

/-- Distinguishability lower bound for `u : Fin n → List α`: if `WordQuotient f` is finite and
`u` is pairwise `WordCongruence f`-distinguishable, then `n ≤ Nat.card (WordQuotient f)`. -/
theorem le_natCard_wordQuotient_of_distinguishable {f : List α → Δ}
    [Finite (WordQuotient f)] {n : ℕ} (u : Fin n → List α)
    (hdist : ∀ i j : Fin n, i ≠ j → ¬ WordCongruence f (u i) (u j)) :
    n ≤ Nat.card (WordQuotient f) := by
  have hinj : Function.Injective (fun i : Fin n ↦ wordQuotientMk f (u i)) := by
    intro i j hij
    by_contra hne
    exact hdist i j hne ((wordQuotientMk_eq_iff f).mp hij)
  simpa using Nat.card_le_card_of_injective _ hinj

end WordNerode

/-! ### 4. Minimal MSD/LSD automata, state complexity, interior sequence, and kernel bridge -/

section AutomaticStateComplexity

variable {k : ℕ} {Δ : Type*}

/-- Word map `w ↦ h (msdVal k w)` associated with `h : ℕ → Δ` read most significant digit first. -/
def msdWordMap (k : ℕ) (h : ℕ → Δ) : List (Fin k) → Δ := fun w ↦ h (msdVal k w)

/-- Definitional unfolding of `TauCeti.msdWordMap`. -/
theorem msdWordMap_def (k : ℕ) (h : ℕ → Δ) : msdWordMap k h = fun w ↦ h (msdVal k w) := rfl

/-- Pointwise evaluation of `TauCeti.msdWordMap`. -/
@[simp, grind =] theorem msdWordMap_apply (k : ℕ) (h : ℕ → Δ) (w : List (Fin k)) :
    msdWordMap k h w = h (msdVal k w) := rfl

/-- Word map `w ↦ h (lsdVal k w)` associated with `h : ℕ → Δ` read least significant digit first. -/
def lsdWordMap (k : ℕ) (h : ℕ → Δ) : List (Fin k) → Δ := fun w ↦ h (lsdVal k w)

/-- Definitional unfolding of `TauCeti.lsdWordMap`. -/
theorem lsdWordMap_def (k : ℕ) (h : ℕ → Δ) : lsdWordMap k h = fun w ↦ h (lsdVal k w) := rfl

/-- Pointwise evaluation of `TauCeti.lsdWordMap`. -/
@[simp, grind =] theorem lsdWordMap_apply (k : ℕ) (h : ℕ → Δ) (w : List (Fin k)) :
    lsdWordMap k h w = h (lsdVal k w) := rfl

/-- The canonical minimal MSD output automaton for `h : ℕ → Δ` in base `k`. -/
def msdMinimalDFAO (k : ℕ) (h : ℕ → Δ) : DFAO (Fin k) (WordQuotient (msdWordMap k h)) Δ :=
  wordNerodeDFAO (msdWordMap k h)

/-- Definitional unfolding of `TauCeti.msdMinimalDFAO`. -/
theorem msdMinimalDFAO_def (k : ℕ) (h : ℕ → Δ) :
    msdMinimalDFAO k h = wordNerodeDFAO (msdWordMap k h) := rfl

/-- The canonical minimal LSD output automaton for `h : ℕ → Δ` in base `k`. -/
def lsdMinimalDFAO (k : ℕ) (h : ℕ → Δ) : DFAO (Fin k) (WordQuotient (lsdWordMap k h)) Δ :=
  wordNerodeDFAO (lsdWordMap k h)

/-- Definitional unfolding of `TauCeti.lsdMinimalDFAO`. -/
theorem lsdMinimalDFAO_def (k : ℕ) (h : ℕ → Δ) :
    lsdMinimalDFAO k h = wordNerodeDFAO (lsdWordMap k h) := rfl

/-- Most-significant-digit-first state complexity of `h : ℕ → Δ` in base `k`. -/
noncomputable def msdStateComplexity (k : ℕ) (h : ℕ → Δ) : ℕ :=
  Nat.card (WordQuotient (msdWordMap k h))

/-- Definitional unfolding of `TauCeti.msdStateComplexity`. -/
theorem msdStateComplexity_def (k : ℕ) (h : ℕ → Δ) :
    msdStateComplexity k h = Nat.card (WordQuotient (msdWordMap k h)) := rfl

/-- Least-significant-digit-first state complexity of `h : ℕ → Δ` in base `k`. -/
noncomputable def lsdStateComplexity (k : ℕ) (h : ℕ → Δ) : ℕ :=
  Nat.card (WordQuotient (lsdWordMap k h))

/-- Definitional unfolding of `TauCeti.lsdStateComplexity`. -/
theorem lsdStateComplexity_def (k : ℕ) (h : ℕ → Δ) :
    lsdStateComplexity k h = Nat.card (WordQuotient (lsdWordMap k h)) := rfl

/-- `msdMinimalDFAO k h` computes `h` most significant digit first on all words. -/
theorem generatesMsd_msdMinimalDFAO (k : ℕ) (h : ℕ → Δ) :
    (msdMinimalDFAO k h).GeneratesMsd k h := fun w ↦ output_eval_wordNerodeDFAO (msdWordMap k h) w

/-- `lsdMinimalDFAO k h` computes `h` least significant digit first on all words. -/
theorem generatesLsd_lsdMinimalDFAO (k : ℕ) (h : ℕ → Δ) :
    (lsdMinimalDFAO k h).GeneratesLsd k h := fun w ↦ output_eval_wordNerodeDFAO (lsdWordMap k h) w

/-- In `msdMinimalDFAO k h`, reading `0` from the start state stays at the start state. -/
@[simp, grind =] theorem msdMinimalDFAO_step_start_zero (k : ℕ) [NeZero k] (h : ℕ → Δ) :
    (msdMinimalDFAO k h).step (msdMinimalDFAO k h).start 0 = (msdMinimalDFAO k h).start := by
  change wordQuotientMk (msdWordMap k h) ([] ++ [0]) = wordQuotientMk (msdWordMap k h) []
  rw [wordQuotientMk_eq_iff]
  intro w
  simp [msdVal_cons_zero]

/-- The MSD interior sequence `i ↦ (msdMinimalDFAO k h).eval (msdCanon k i)` taking values in
the minimal state space `WordQuotient (msdWordMap k h)`. -/
def interiorSeq (k : ℕ) [NeZero k] (h : ℕ → Δ) (i : ℕ) : WordQuotient (msdWordMap k h) :=
  (msdMinimalDFAO k h).eval (msdCanon k i)

/-- Definitional unfolding of `TauCeti.interiorSeq`. -/
theorem interiorSeq_def (k : ℕ) [NeZero k] (h : ℕ → Δ) (i : ℕ) :
    interiorSeq k h i = (msdMinimalDFAO k h).eval (msdCanon k i) := rfl

/-- For `2 ≤ k`, evaluating `msdMinimalDFAO k h` on `w` reaches `interiorSeq k h (msdVal k w)`. -/
theorem msdMinimalDFAO_eval_eq_interiorSeq {k : ℕ} [NeZero k] (hk : 2 ≤ k) (h : ℕ → Δ)
    (w : List (Fin k)) : (msdMinimalDFAO k h).eval w = interiorSeq k h (msdVal k w) := by
  rw [interiorSeq_def, msdMinimalDFAO_def, eval_wordNerodeDFAO, eval_wordNerodeDFAO,
    wordQuotientMk_eq_iff]
  intro z
  simp [msdVal_append, msdVal_msdCanon hk]

/-- For `2 ≤ k`, `(msdMinimalDFAO k h).intrinsic` generates `interiorSeq k h` MSD-first on all
words. -/
theorem generatesMsd_intrinsic_msdMinimalDFAO {k : ℕ} [NeZero k] (hk : 2 ≤ k) (h : ℕ → Δ) :
    (msdMinimalDFAO k h).intrinsic.GeneratesMsd k (interiorSeq k h) := fun w ↦ by
  simp only [DFAO.intrinsic_output, DFAO.eval_intrinsic]
  exact msdMinimalDFAO_eval_eq_interiorSeq hk h w

/-- Output of `msdMinimalDFAO k h` at `interiorSeq k h i` is `h i` when `2 ≤ k`. -/
@[simp, grind =] theorem msdMinimalDFAO_output_interiorSeq {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (h : ℕ → Δ) (i : ℕ) : (msdMinimalDFAO k h).output (interiorSeq k h i) = h i := by
  rw [interiorSeq_def, generatesMsd_msdMinimalDFAO k h (msdCanon k i), msdVal_msdCanon hk i]

/-- For `2 ≤ k`, a `k`-automatic sequence has finite `WordQuotient (msdWordMap k h)`. -/
theorem finite_wordQuotient_msdWordMap_of_isAutomatic {k : ℕ} [NeZero k] {h : ℕ → Δ}
    (hk : 2 ≤ k) (ha : IsAutomatic k h) : Finite (WordQuotient (msdWordMap k h)) := by
  obtain ⟨σ, _, M, hM⟩ := ha.exists_dfao_generatesMsd hk
  exact finite_wordQuotient_of_output_eval_eq (M := M) hM

/-- For `2 ≤ k`, a `k`-automatic sequence has finite `WordQuotient (lsdWordMap k h)`. -/
theorem finite_wordQuotient_lsdWordMap_of_isAutomatic {k : ℕ} [NeZero k] {h : ℕ → Δ}
    (hk : 2 ≤ k) (ha : IsAutomatic k h) : Finite (WordQuotient (lsdWordMap k h)) := by
  obtain ⟨σ, _, M, hM⟩ := ha.exists_dfao_generatesLsd hk
  exact finite_wordQuotient_of_output_eval_eq (M := M) hM

/-- For `2 ≤ k`, `interiorSeq k h` of a `k`-automatic sequence is `k`-automatic. -/
theorem isAutomatic_interiorSeq {k : ℕ} [NeZero k] {h : ℕ → Δ} (hk : 2 ≤ k)
    (ha : IsAutomatic k h) : IsAutomatic k (interiorSeq k h) := by
  have := finite_wordQuotient_msdWordMap_of_isAutomatic hk ha
  exact (generatesMsd_intrinsic_msdMinimalDFAO hk h).isAutomatic hk

/-- Positivity of `msdStateComplexity k h` for a `k`-automatic sequence (`2 ≤ k`). -/
theorem msdStateComplexity_pos {k : ℕ} [NeZero k] {h : ℕ → Δ} (hk : 2 ≤ k)
    (ha : IsAutomatic k h) : 0 < msdStateComplexity k h := by
  have := finite_wordQuotient_msdWordMap_of_isAutomatic hk ha
  have : Nonempty (WordQuotient (msdWordMap k h)) := ⟨(msdMinimalDFAO k h).start⟩
  exact Nat.card_pos

/-- Positivity of `lsdStateComplexity k h` for a `k`-automatic sequence (`2 ≤ k`). -/
theorem lsdStateComplexity_pos {k : ℕ} [NeZero k] {h : ℕ → Δ} (hk : 2 ≤ k)
    (ha : IsAutomatic k h) : 0 < lsdStateComplexity k h := by
  have := finite_wordQuotient_lsdWordMap_of_isAutomatic hk ha
  have : Nonempty (WordQuotient (lsdWordMap k h)) := ⟨(lsdMinimalDFAO k h).start⟩
  exact Nat.card_pos

/-- Any finite-state DFAO generating `h` MSD-first has at least `msdStateComplexity k h` states. -/
theorem msdStateComplexity_le_card_of_generatesMsd {k : ℕ} {σ : Type*} [Finite σ]
    {M : DFAO (Fin k) σ Δ} {h : ℕ → Δ} (hM : M.GeneratesMsd k h) :
    msdStateComplexity k h ≤ Nat.card σ :=
  natCard_wordQuotient_le_of_output_eval_eq (M := M) hM

/-- Any finite-state DFAO generating `h` LSD-first has at least `lsdStateComplexity k h` states. -/
theorem lsdStateComplexity_le_card_of_generatesLsd {k : ℕ} {σ : Type*} [Finite σ]
    {M : DFAO (Fin k) σ Δ} {h : ℕ → Δ} (hM : M.GeneratesLsd k h) :
    lsdStateComplexity k h ≤ Nat.card σ :=
  natCard_wordQuotient_le_of_output_eval_eq (M := M) hM

/-- For `2 ≤ k`, the minimal LSD quotient `WordQuotient (lsdWordMap k h)` is canonically
equivalent to `kernel k h`, matching `wordQuotientMk (lsdWordMap k h) u` with
`n ↦ h (k ^ u.length * n + lsdVal k u)`. -/
noncomputable def lsdWordQuotientEquivKernel {k : ℕ} {Δ : Type*} (hk : 2 ≤ k) (h : ℕ → Δ) :
    WordQuotient (lsdWordMap k h) ≃ kernel k h :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn q
      (fun u ↦ (⟨fun n ↦ h (k ^ u.length * n + lsdVal k u),
        mem_kernel.mpr ⟨u.length, lsdVal k u, lsdVal_lt_pow k u, rfl⟩⟩ : kernel k h))
      fun u v huv ↦ by
        have : NeZero k := ⟨by omega⟩
        apply Subtype.ext; funext n
        have hmn := huv (lsdCanon k n)
        simp only [lsdWordMap_apply, lsdVal_append, lsdVal_lsdCanon hk n] at hmn
        simpa only [add_comm (lsdVal k u), add_comm (lsdVal k v)] using hmn)
    (by
      have : NeZero k := ⟨by omega⟩
      refine ⟨fun q₁ q₂ hq ↦ ?_, fun b ↦ ?_⟩
      · induction q₁ using Quotient.inductionOn with
        | h u =>
          induction q₂ using Quotient.inductionOn with
          | h v =>
            change wordQuotientMk (lsdWordMap k h) u = wordQuotientMk (lsdWordMap k h) v
            rw [wordQuotientMk_eq_iff]
            intro w
            have hfun := congrFun (congrArg Subtype.val hq) (lsdVal k w)
            simp only [Quotient.liftOn_mk] at hfun
            simpa only [lsdWordMap_apply, lsdVal_append,
              add_comm (lsdVal k u), add_comm (lsdVal k v)] using hfun
      · obtain ⟨e, r, hr, hb⟩ := mem_kernel.mp b.2
        refine ⟨wordQuotientMk (lsdWordMap k h) (paddedDigitsWord k e r), Subtype.ext ?_⟩
        change (fun n ↦ h (k ^ (paddedDigitsWord k e r).length * n +
            lsdVal k (paddedDigitsWord k e r))) = b.1
        rw [length_paddedDigitsWord hk hr]
        have hval : lsdVal k (paddedDigitsWord k e r) = r := by
          simpa [lsdVal_def] using ofDigits_map_val_paddedDigitsWord hk e r
        rw [hval, ← hb])

/-- Evaluating `lsdWordQuotientEquivKernel` on `wordQuotientMk (lsdWordMap k h) u`. -/
@[simp, grind =] theorem lsdWordQuotientEquivKernel_mk {k : ℕ} {Δ : Type*} (hk : 2 ≤ k)
    (h : ℕ → Δ) (u : List (Fin k)) :
    (lsdWordQuotientEquivKernel hk h (wordQuotientMk (lsdWordMap k h) u) : ℕ → Δ) =
      fun n ↦ h (k ^ u.length * n + lsdVal k u) := by
  simp [lsdWordQuotientEquivKernel, wordQuotientMk_def]

/-- For `2 ≤ k`, the least-significant-digit-first state complexity equals `(kernel k h).ncard`. -/
theorem lsdStateComplexity_eq_ncard_kernel {k : ℕ} {Δ : Type*} (hk : 2 ≤ k) (h : ℕ → Δ) :
    lsdStateComplexity k h = (kernel k h).ncard := by
  rw [lsdStateComplexity_def, Nat.card_congr (lsdWordQuotientEquivKernel hk h),
    Nat.card_coe_set_eq]

end AutomaticStateComplexity

end AutomaticSequence

/-! ### 5. Map monotonicity of one-sided subword complexity -/

namespace InfiniteWord

private lemma infSlice_comp {α β : Type*} (f : α → β) (w : ℕ → α) (i n : ℕ) :
    infSlice (f ∘ w) i n = (infSlice w i n).map f :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [List.getElem_map, getElem_infSlice, Function.comp_apply]

private lemma oneSidedLanguageOfLength_comp {α β : Type*} (f : α → β) (w : ℕ → α) (n : ℕ) :
    oneSidedLanguageOfLength (f ∘ w) n = List.map f '' oneSidedLanguageOfLength w n := by
  ext u
  simp only [mem_oneSidedLanguageOfLength_iff, Set.mem_image, infSlice_comp]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨infSlice w i n, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩

/-- Map monotonicity of one-sided subword complexity assuming finiteness of length-`n` factors. -/
theorem oneSidedComplexity_comp_le {α β : Type*} (f : α → β) (w : ℕ → α) {n : ℕ}
    (hfin : (oneSidedLanguageOfLength w n).Finite) :
    oneSidedComplexity (f ∘ w) n ≤ oneSidedComplexity w n := by
  rw [oneSidedComplexity_def, oneSidedComplexity_def, oneSidedLanguageOfLength_comp]
  exact Set.ncard_image_le hfin

/-- Map monotonicity of one-sided subword complexity over any finite source alphabet `α`. -/
theorem oneSidedComplexity_comp_le_of_finite {α β : Type*} [Finite α] (f : α → β) (w : ℕ → α)
    (n : ℕ) : oneSidedComplexity (f ∘ w) n ≤ oneSidedComplexity w n :=
  oneSidedComplexity_comp_le f w (oneSidedLanguageOfLength_finite w n)

end InfiniteWord

/-! ### 6. Dead states, live Nerode states, and `PartialDFA` -/

namespace DFA

variable {α σ : Type*}

/-- A state `q` of `M : DFA α σ` is **dead** if no word `w` leads from `q` to `M.accept`. -/
def IsDeadState (M : DFA α σ) (q : σ) : Prop := ∀ w : List α, M.evalFrom q w ∉ M.accept

/-- Definitional unfolding of `DFA.IsDeadState`. -/
theorem isDeadState_def (M : DFA α σ) (q : σ) :
    M.IsDeadState q = ∀ w : List α, M.evalFrom q w ∉ M.accept := rfl

/-- Characterization of `DFA.IsDeadState`. -/
@[simp, grind =] theorem isDeadState_iff (M : DFA α σ) {q : σ} :
    M.IsDeadState q ↔ ∀ w : List α, M.evalFrom q w ∉ M.accept := Iff.rfl

/-- A state `q` is dead iff `M.acceptsFrom q = 0` (the empty language). -/
theorem isDeadState_iff_acceptsFrom_eq_zero (M : DFA α σ) {q : σ} :
    M.IsDeadState q ↔ M.acceptsFrom q = 0 := by
  simp [IsDeadState, Language.ext_iff, DFA.mem_acceptsFrom]

/-- A state `q` of `M : DFA α σ` is **live** if some word `w` leads from `q` to `M.accept`. -/
def IsLiveState (M : DFA α σ) (q : σ) : Prop := ∃ w : List α, M.evalFrom q w ∈ M.accept

/-- Definitional unfolding of `DFA.IsLiveState`. -/
theorem isLiveState_def (M : DFA α σ) (q : σ) :
    M.IsLiveState q = ∃ w : List α, M.evalFrom q w ∈ M.accept := rfl

/-- Characterization of `DFA.IsLiveState`. -/
@[simp, grind =] theorem isLiveState_iff (M : DFA α σ) {q : σ} :
    M.IsLiveState q ↔ ∃ w : List α, M.evalFrom q w ∈ M.accept := Iff.rfl

/-- A state is live iff it is not dead. -/
theorem isLiveState_iff_not_isDeadState (M : DFA α σ) {q : σ} :
    M.IsLiveState q ↔ ¬ M.IsDeadState q := by simp [IsLiveState, IsDeadState]

/-- A state is dead iff it is not live. -/
theorem isDeadState_iff_not_isLiveState (M : DFA α σ) {q : σ} :
    M.IsDeadState q ↔ ¬ M.IsLiveState q := by simp [IsLiveState, IsDeadState]

/-- Dead states are closed under forward transitions. -/
theorem IsDeadState.evalFrom {M : DFA α σ} {q : σ} (hq : M.IsDeadState q) (w : List α) :
    M.IsDeadState (M.evalFrom q w) := fun z ↦ by
  simpa [DFA.evalFrom_of_append] using hq (w ++ z)

/-- If `M.evalFrom q w` is live, then `q` is live. -/
theorem IsLiveState.of_evalFrom {M : DFA α σ} {q : σ} {w : List α}
    (hq : M.IsLiveState (M.evalFrom q w)) : M.IsLiveState q := by
  obtain ⟨z, hz⟩ := hq
  exact ⟨w ++ z, by simpa [DFA.evalFrom_of_append] using hz⟩

end DFA

namespace Language

open PaperLib.Automata

variable {α σ : Type*}

/-- A Nerode class `q : NerodeQuotient L` is **dead** if it is dead in `L.nerodeDFA`. -/
def IsDeadNerodeClass (L : Language α) (q : NerodeQuotient L) : Prop := L.nerodeDFA.IsDeadState q

/-- Definitional unfolding of `Language.IsDeadNerodeClass`. -/
theorem isDeadNerodeClass_def (L : Language α) (q : NerodeQuotient L) :
    L.IsDeadNerodeClass q = L.nerodeDFA.IsDeadState q := rfl

/-- `L.nerodeQuotientMk u` is dead iff its left quotient `L.leftQuotient u` is `0` (`∅`). -/
@[simp, grind =] theorem isDeadNerodeClass_mk_iff (L : Language α) (u : List α) :
    L.IsDeadNerodeClass (L.nerodeQuotientMk u) ↔ L.leftQuotient u = 0 := by
  simp [IsDeadNerodeClass, DFA.isDeadState_iff, Language.ext_iff]

/-- `L.nerodeQuotientMk u` is dead iff `(L.leftQuotient u : Set (List α)) = ∅`. -/
theorem isDeadNerodeClass_mk_iff_empty (L : Language α) (u : List α) :
    L.IsDeadNerodeClass (L.nerodeQuotientMk u) ↔
      (L.leftQuotient u : Set (List α)) = (∅ : Set (List α)) := by
  rw [isDeadNerodeClass_mk_iff]
  rfl

/-- `L.nerodeQuotientMk u` is live iff `u` admits an accepting continuation in `L`. -/
theorem not_isDeadNerodeClass_mk_iff (L : Language α) (u : List α) :
    ¬ L.IsDeadNerodeClass (L.nerodeQuotientMk u) ↔ ∃ w : List α, u ++ w ∈ L := by
  simp [isDeadNerodeClass_mk_iff, Language.ext_iff]

/-- Any two dead Nerode classes of `L` coincide. -/
theorem eq_of_isDeadNerodeClass {L : Language α} {q₁ q₂ : NerodeQuotient L}
    (h₁ : L.IsDeadNerodeClass q₁) (h₂ : L.IsDeadNerodeClass q₂) : q₁ = q₂ := by
  obtain ⟨u₁, rfl⟩ := L.nerodeQuotientMk_surjective q₁
  obtain ⟨u₂, rfl⟩ := L.nerodeQuotientMk_surjective q₂
  rw [isDeadNerodeClass_mk_iff] at h₁ h₂
  rw [nerodeQuotientMk_eq_iff, nerodeCongruence_iff, h₁, h₂]

/-- A language has at most one dead Nerode equivalence class. -/
theorem subsingleton_isDeadNerodeClass (L : Language α) :
    Subsingleton {q : NerodeQuotient L // L.IsDeadNerodeClass q} :=
  ⟨fun q₁ q₂ ↦ Subtype.ext (eq_of_isDeadNerodeClass q₁.2 q₂.2)⟩

/-- The subtype of live (non-dead) Myhill–Nerode equivalence classes of `L`. -/
def LiveNerodeQuotient (L : Language α) : Type _ :=
  {q : NerodeQuotient L // ¬ L.IsDeadNerodeClass q}

/-- Definitional unfolding of `Language.LiveNerodeQuotient`. -/
theorem liveNerodeQuotient_def (L : Language α) :
    L.LiveNerodeQuotient = {q : NerodeQuotient L // ¬ L.IsDeadNerodeClass q} := rfl

/-- Number of live Myhill–Nerode equivalence classes of `L`. -/
noncomputable def liveStateCount (L : Language α) : ℕ := Nat.card L.LiveNerodeQuotient

/-- Definitional unfolding of `Language.liveStateCount`. -/
theorem liveStateCount_def (L : Language α) :
    L.liveStateCount = Nat.card L.LiveNerodeQuotient := rfl

/-- `L.LiveNerodeQuotient` is finite if and only if `NerodeQuotient L` is finite. -/
theorem finite_liveNerodeQuotient_iff_finite_nerodeQuotient (L : Language α) :
    Finite L.LiveNerodeQuotient ↔ Finite (NerodeQuotient L) := by
  classical
  constructor
  · intro hlive
    have : Subsingleton {q : NerodeQuotient L // L.IsDeadNerodeClass q} :=
      subsingleton_isDeadNerodeClass L
    let e : NerodeQuotient L →
        L.LiveNerodeQuotient ⊕ {q : NerodeQuotient L // L.IsDeadNerodeClass q} :=
      fun q ↦ if h : L.IsDeadNerodeClass q then Sum.inr ⟨q, h⟩ else Sum.inl ⟨q, h⟩
    refine Finite.of_injective e fun q₁ q₂ h ↦ ?_
    by_cases h₁ : L.IsDeadNerodeClass q₁ <;> by_cases h₂ : L.IsDeadNerodeClass q₂
    · exact eq_of_isDeadNerodeClass h₁ h₂
    · simp [e, h₁, h₂] at h
    · simp [e, h₁, h₂] at h
    · simpa [e, h₁, h₂, LiveNerodeQuotient] using h
  · intro _
    exact Subtype.finite

/-- A language is regular if and only if `L.LiveNerodeQuotient` is finite. -/
theorem isRegular_iff_finite_liveNerodeQuotient (L : Language α) :
    L.IsRegular ↔ Finite L.LiveNerodeQuotient :=
  (L.isRegular_iff_finite_nerodeQuotient).trans
    (L.finite_liveNerodeQuotient_iff_finite_nerodeQuotient).symm

/-- For every live Nerode class `q : L.LiveNerodeQuotient`, `M.eval q.1.out` is live in `M`. -/
theorem isLiveState_eval_out_of_mem_liveNerodeQuotient {M : DFA α σ} {L : Language α}
    (hM : M.accepts = L) (q : L.LiveNerodeQuotient) : M.IsLiveState (M.eval q.1.out) := by
  have hnot : ¬ L.IsDeadNerodeClass (L.nerodeQuotientMk q.1.out) := by
    simpa [nerodeQuotientMk_out] using q.2
  obtain ⟨w, hw⟩ := (not_isDeadNerodeClass_mk_iff L q.1.out).mp hnot
  have hacc : q.1.out ++ w ∈ M.accepts := hM ▸ hw
  rw [DFA.mem_accepts, DFA.eval_append] at hacc
  exact ⟨w, hacc⟩

/-- If `M` accepts `L` and has finitely many live states, then `L.LiveNerodeQuotient` is finite. -/
theorem finite_liveNerodeQuotient_of_accepts_eq {M : DFA α σ} {L : Language α}
    [Finite {q : σ // M.IsLiveState q}] (hM : M.accepts = L) : Finite L.LiveNerodeQuotient :=
  Finite.of_injective
    (fun q : L.LiveNerodeQuotient ↦
      (⟨nerodeQuotientToState M q.1, isLiveState_eval_out_of_mem_liveNerodeQuotient hM q⟩ :
        {q : σ // M.IsLiveState q}))
    fun _ _ h ↦ Subtype.ext (nerodeQuotientToState_injective hM (congrArg Subtype.val h))

/-- Live-state minimality bound: if `M` accepts `L` and has finitely many live states, then
`Nat.card L.LiveNerodeQuotient ≤ Nat.card {q : σ // M.IsLiveState q}`. -/
theorem natCard_liveNerodeQuotient_le_of_accepts_eq {M : DFA α σ} {L : Language α}
    [Finite {q : σ // M.IsLiveState q}] (hM : M.accepts = L) :
    Nat.card L.LiveNerodeQuotient ≤ Nat.card {q : σ // M.IsLiveState q} :=
  Nat.card_le_card_of_injective
    (fun q : L.LiveNerodeQuotient ↦
      (⟨nerodeQuotientToState M q.1, isLiveState_eval_out_of_mem_liveNerodeQuotient hM q⟩ :
        {q : σ // M.IsLiveState q}))
    fun _ _ h ↦ Subtype.ext (nerodeQuotientToState_injective hM (congrArg Subtype.val h))

/-- Distinguishability lower bound on `L.liveStateCount` for a finite set of pairwise
Nerode-distinguishable live prefixes. -/
theorem card_le_liveStateCount_of_distinguishable (L : Language α) [Finite L.LiveNerodeQuotient]
    (S : Finset (List α))
    (hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ NerodeCongruence L u v)
    (hlive : ∀ u ∈ S, ∃ w : List α, u ++ w ∈ L) : S.card ≤ L.liveStateCount := by
  let f : S → L.LiveNerodeQuotient :=
    fun u ↦ ⟨L.nerodeQuotientMk u.1, (not_isDeadNerodeClass_mk_iff L u.1).mpr (hlive u.1 u.2)⟩
  have hinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    have heq : L.nerodeQuotientMk u.1 = L.nerodeQuotientMk v.1 := congrArg Subtype.val huv
    exact hdist u.1 u.2 v.1 v.2 (fun h ↦ hne (Subtype.ext h)) (L.nerodeQuotientMk_eq_iff.mp heq)
  simpa [liveStateCount_def] using Nat.card_le_card_of_injective f hinj

/-- Distinguishability lower bound on `L.liveStateCount` for `u : Fin n → List α`. -/
theorem le_liveStateCount_of_distinguishable (L : Language α) [Finite L.LiveNerodeQuotient]
    {n : ℕ} (u : Fin n → List α)
    (hdist : ∀ i j : Fin n, i ≠ j → ¬ NerodeCongruence L (u i) (u j))
    (hlive : ∀ i : Fin n, ∃ w : List α, u i ++ w ∈ L) : n ≤ L.liveStateCount := by
  let f : Fin n → L.LiveNerodeQuotient :=
    fun i ↦ ⟨L.nerodeQuotientMk (u i), (not_isDeadNerodeClass_mk_iff L (u i)).mpr (hlive i)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have heq : L.nerodeQuotientMk (u i) = L.nerodeQuotientMk (u j) := congrArg Subtype.val hij
    exact hdist i j hne (L.nerodeQuotientMk_eq_iff.mp heq)
  simpa [liveStateCount_def] using Nat.card_le_card_of_injective f hinj

end Language

namespace AutomaticSequence

/-- A **partial deterministic finite automaton** (`PartialDFA`) with input alphabet `α` and state
space `σ`, whose transition `step : σ → α → Option σ` may abort into an implicit dead sink
`none`. -/
@[ext]
structure PartialDFA (α : Type*) (σ : Type*) where
  /-- Partial transition function returning `none` on undefined transitions. -/
  step : σ → α → Option σ
  /-- Initial state. -/
  start : σ
  /-- Accepting subset of defined states. -/
  accept : Set σ

namespace PartialDFA

variable {α σ : Type*}

/-- Completion of a `PartialDFA` to a total `DFA` on `Option σ` (`none` dead, `some q` live). -/
def toDFA (M : PartialDFA α σ) : DFA α (Option σ) where
  step q a := q.bind fun s ↦ M.step s a
  start := some M.start
  accept := Option.some '' M.accept

/-- Definitional unfolding of `AutomaticSequence.PartialDFA.toDFA`. -/
theorem toDFA_def (M : PartialDFA α σ) :
    M.toDFA =
      { step := fun q a ↦ q.bind fun s ↦ M.step s a
        start := some M.start
        accept := Option.some '' M.accept } := rfl

/-- Transition function of `M.toDFA`. -/
@[simp, grind =] theorem toDFA_step (M : PartialDFA α σ) (q : Option σ) (a : α) :
    M.toDFA.step q a = q.bind fun s ↦ M.step s a := rfl

/-- Start state of `M.toDFA` is `some M.start`. -/
@[simp, grind =] theorem toDFA_start (M : PartialDFA α σ) :
    M.toDFA.start = some M.start := rfl

/-- Accepting set of `M.toDFA` is `Option.some '' M.accept`. -/
@[simp, grind =] theorem toDFA_accept (M : PartialDFA α σ) :
    M.toDFA.accept = Option.some '' M.accept := rfl

/-- Extended transition evaluation of `M : PartialDFA α σ` starting from `q : Option σ`. -/
def evalFrom (M : PartialDFA α σ) (q : Option σ) (w : List α) : Option σ :=
  w.foldl (fun s a ↦ s.bind fun r ↦ M.step r a) q

/-- Definitional unfolding of `AutomaticSequence.PartialDFA.evalFrom`. -/
theorem evalFrom_def (M : PartialDFA α σ) (q : Option σ) (w : List α) :
    M.evalFrom q w = w.foldl (fun s a ↦ s.bind fun r ↦ M.step r a) q := rfl

/-- `M.evalFrom` coincides with `M.toDFA.evalFrom`. -/
theorem evalFrom_eq_toDFA (M : PartialDFA α σ) (q : Option σ) (w : List α) :
    M.evalFrom q w = M.toDFA.evalFrom q w := rfl

/-- Evaluating the empty word from `q` returns `q`. -/
@[simp, grind =] theorem evalFrom_nil (M : PartialDFA α σ) (q : Option σ) :
    M.evalFrom q [] = q := rfl

/-- Cons recurrence for `PartialDFA.evalFrom`. -/
@[simp, grind =] theorem evalFrom_cons (M : PartialDFA α σ) (q : Option σ) (a : α)
    (w : List α) : M.evalFrom q (a :: w) = M.evalFrom (q.bind fun r ↦ M.step r a) w := rfl

/-- Cons recurrence from a defined state `some s`. -/
theorem evalFrom_some_cons (M : PartialDFA α σ) (s : σ) (a : α) (w : List α) :
    M.evalFrom (some s) (a :: w) = M.evalFrom (M.step s a) w := rfl

/-- The sink `none` is absorbing under `PartialDFA.evalFrom`. -/
@[simp, grind =] theorem evalFrom_none (M : PartialDFA α σ) (w : List α) :
    M.evalFrom none w = none := by
  induction w with | nil => rfl | cons _ _ ih => simpa using ih

/-- Append formula for `PartialDFA.evalFrom`. -/
@[simp, grind =] theorem evalFrom_append (M : PartialDFA α σ) (q : Option σ) (u v : List α) :
    M.evalFrom q (u ++ v) = M.evalFrom (M.evalFrom q u) v := List.foldl_append

/-- Word evaluation of `M : PartialDFA α σ` from `some M.start`. -/
def eval (M : PartialDFA α σ) (w : List α) : Option σ := M.evalFrom (some M.start) w

/-- Definitional unfolding of `AutomaticSequence.PartialDFA.eval`. -/
theorem eval_def (M : PartialDFA α σ) (w : List α) :
    M.eval w = M.evalFrom (some M.start) w := rfl

/-- `M.eval` coincides with `M.toDFA.eval`. -/
theorem eval_eq_toDFA (M : PartialDFA α σ) (w : List α) : M.eval w = M.toDFA.eval w := rfl

/-- Evaluating the empty word returns `some M.start`. -/
@[simp, grind =] theorem eval_nil (M : PartialDFA α σ) : M.eval [] = some M.start := rfl

/-- Language accepted by a `PartialDFA`. -/
def accepts (M : PartialDFA α σ) : Language α := {w | ∃ s ∈ M.accept, M.eval w = some s}

/-- Definitional unfolding of `AutomaticSequence.PartialDFA.accepts`. -/
theorem accepts_def (M : PartialDFA α σ) :
    M.accepts = {w | ∃ s ∈ M.accept, M.eval w = some s} := rfl

/-- Membership characterization of `PartialDFA.accepts`. -/
@[simp, grind =] theorem mem_accepts_iff (M : PartialDFA α σ) (w : List α) :
    w ∈ M.accepts ↔ ∃ s ∈ M.accept, M.eval w = some s := Iff.rfl

/-- The language accepted by `M : PartialDFA α σ` equals `M.toDFA.accepts`. -/
theorem accepts_eq_toDFA_accepts (M : PartialDFA α σ) :
    M.accepts = M.toDFA.accepts := by
  ext w; simp [DFA.mem_accepts, eval_eq_toDFA, eq_comm]

/-- The sink state `none` in `M.toDFA` is always a dead state. -/
theorem toDFA_isDeadState_none (M : PartialDFA α σ) : M.toDFA.IsDeadState none := fun w ↦ by
  rw [← evalFrom_eq_toDFA, evalFrom_none]; simp

end PartialDFA

end AutomaticSequence

namespace Language

/-- Live-state minimality bound for partial DFAs: if `M : PartialDFA α σ` has finite state
space `σ` and `M.toDFA.accepts = L`, then `Nat.card L.LiveNerodeQuotient ≤ Nat.card σ`. -/
theorem natCard_liveNerodeQuotient_le_of_partialDFA_accepts_eq {α σ : Type*} [Finite σ]
    {M : AutomaticSequence.PartialDFA α σ} {L : Language α} (hM : M.toDFA.accepts = L) :
    Nat.card L.LiveNerodeQuotient ≤ Nat.card σ := by
  have hsome (q : {q : Option σ // M.toDFA.IsLiveState q}) : q.1.isSome := by
    rcases hq : q.1 with _ | s
    · exact False.elim
        (M.toDFA.isDeadState_iff_not_isLiveState.mp M.toDFA_isDeadState_none (hq ▸ q.2))
    · rfl
  let f : {q : Option σ // M.toDFA.IsLiveState q} → σ := fun q ↦ q.1.get (hsome q)
  have hinj : Function.Injective f := fun q₁ q₂ hf ↦ Subtype.ext <| by
    have h1 : q₁.1 = some (f q₁) := (Option.some_get (hsome q₁)).symm
    have h2 : q₂.1 = some (f q₂) := (Option.some_get (hsome q₂)).symm
    rw [h1, h2, hf]
  exact (natCard_liveNerodeQuotient_le_of_accepts_eq hM).trans
    (Nat.card_le_card_of_injective f hinj)

/-- Convenience form of `natCard_liveNerodeQuotient_le_of_partialDFA_accepts_eq` in terms of
`L.liveStateCount`. -/
theorem liveStateCount_le_of_partialDFA_accepts_eq {α σ : Type*} [Finite σ]
    {M : AutomaticSequence.PartialDFA α σ} {L : Language α} (hM : M.toDFA.accepts = L) :
    L.liveStateCount ≤ Nat.card σ :=
  natCard_liveNerodeQuotient_le_of_partialDFA_accepts_eq hM

end Language

/-! ### 7. Non-vacuity and sharpness witnesses -/

namespace AutomaticSequence

open TauCeti

section Witnesses

/-- Two-state DFAO computing `thueMorse` most significant digit first on all binary words. -/
def thueMorseMsdDFAO : DFAO (Fin 2) Bool Bool where
  step q d := if d = 0 then q else !q
  start := false
  output := id

/-- Definitional unfolding of `AutomaticSequence.thueMorseMsdDFAO`. -/
theorem thueMorseMsdDFAO_def :
    thueMorseMsdDFAO =
      { step := fun q d ↦ if d = 0 then q else !q, start := false, output := id } := rfl

/-- `thueMorseMsdDFAO` generates `thueMorse` most significant digit first on all binary words. -/
theorem generatesMsd_thueMorseMsdDFAO : thueMorseMsdDFAO.GeneratesMsd 2 thueMorse := by
  intro w
  induction w using List.reverseRecOn with
  | nil => simp [thueMorseMsdDFAO, thueMorse_zero]
  | append_singleton w d ih =>
    rw [DFAO.eval_append_singleton]
    fin_cases d
    · simpa [thueMorseMsdDFAO, msdVal_append_singleton] using ih
    · simpa [thueMorseMsdDFAO, msdVal_append_singleton] using congrArg not ih

/-- Exact MSD state complexity of `thueMorse` in base `2` is `2`. -/
theorem msdStateComplexity_thueMorse : msdStateComplexity 2 thueMorse = 2 := by
  have := finite_wordQuotient_msdWordMap_of_isAutomatic le_rfl isAutomatic_thueMorse
  have hle : msdStateComplexity 2 thueMorse ≤ 2 := by
    simpa using msdStateComplexity_le_card_of_generatesMsd generatesMsd_thueMorseMsdDFAO
  have hge : 2 ≤ msdStateComplexity 2 thueMorse := by
    let u : Fin 2 → List (Fin 2) := ![[], [1]]
    refine le_natCard_wordQuotient_of_distinguishable u fun i j hij hcong ↦ ?_
    have heq := hcong.eq
    fin_cases i <;> fin_cases j <;> simp_all [u, thueMorse_zero, thueMorse_one]
  omega

/-- Exact LSD state complexity of `thueMorse` in base `2` is `2`. -/
theorem lsdStateComplexity_thueMorse : lsdStateComplexity 2 thueMorse = 2 := by
  rw [lsdStateComplexity_eq_ncard_kernel le_rfl, ncard_kernel_thueMorse]

/-- Two-state DFAO computing `n ↦ n % 2` most significant digit first on all binary words. -/
def parityMsdDFAO : DFAO (Fin 2) Bool ℕ where
  step _ d := decide (d = 1)
  start := false
  output b := if b then 1 else 0

/-- Definitional unfolding of `AutomaticSequence.parityMsdDFAO`. -/
theorem parityMsdDFAO_def :
    parityMsdDFAO =
      { step := fun _ d ↦ decide (d = 1), start := false, output := fun b ↦ if b then 1 else 0 } :=
  rfl

/-- `parityMsdDFAO` generates `n ↦ n % 2` most significant digit first on all binary words. -/
theorem generatesMsd_parityMsdDFAO : parityMsdDFAO.GeneratesMsd 2 (fun n : ℕ ↦ n % 2) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => simp [parityMsdDFAO]
  | append_singleton w d _ =>
    rw [DFAO.eval_append_singleton, msdVal_append_singleton]
    fin_cases d <;> simp [parityMsdDFAO]

/-- Exact MSD state complexity of binary parity `n ↦ n % 2` is `2`. -/
theorem msdStateComplexity_parity : msdStateComplexity 2 (fun n : ℕ ↦ n % 2) = 2 := by
  have ha : IsAutomatic 2 (fun n : ℕ ↦ n % 2) := generatesMsd_parityMsdDFAO.isAutomatic le_rfl
  have := finite_wordQuotient_msdWordMap_of_isAutomatic le_rfl ha
  have hle : msdStateComplexity 2 (fun n : ℕ ↦ n % 2) ≤ 2 := by
    simpa using msdStateComplexity_le_card_of_generatesMsd generatesMsd_parityMsdDFAO
  have hge : 2 ≤ msdStateComplexity 2 (fun n : ℕ ↦ n % 2) := by
    let u : Fin 2 → List (Fin 2) := ![[], [1]]
    refine le_natCard_wordQuotient_of_distinguishable u fun i j hij hcong ↦ ?_
    have heq := hcong.eq
    fin_cases i <;> fin_cases j <;> simp_all [u]
  omega

/-- Exact LSD state complexity of binary parity `n ↦ n % 2` is `3`, separating MSD and LSD
state complexities. -/
theorem lsdStateComplexity_parity : lsdStateComplexity 2 (fun n : ℕ ↦ n % 2) = 3 := by
  rw [lsdStateComplexity_eq_ncard_kernel le_rfl]
  have hker : kernel 2 (fun n : ℕ ↦ n % 2) = {fun n ↦ n % 2, fun _ ↦ 0, fun _ ↦ 1} := by
    ext b; simp only [mem_kernel, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, r, hr, rfl⟩
      rcases e with _ | e
      · obtain rfl : r = 0 := by simpa using hr
        simp
      · have hmod (n : ℕ) : (2 ^ (e + 1) * n + r) % 2 = r % 2 := by
          simp [pow_succ', mul_assoc, Nat.add_mod]
        simp only [hmod]
        rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
        · simp [h0]
        · simp [h1]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, 0, by simp, by simp⟩
      · exact ⟨1, 0, by simp, funext fun n ↦ by simp⟩
      · exact ⟨1, 1, by simp, funext fun n ↦ by omega⟩
  rw [hker]
  have h01 : (fun _ : ℕ ↦ (0 : ℕ)) ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h 0; omega
  have hp0 : (fun n : ℕ ↦ n % 2) ≠ fun _ ↦ 0 := fun h ↦ by have := congrFun h 1; omega
  have hp1 : (fun n : ℕ ↦ n % 2) ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h 0; omega
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · exact h01
  · simp [hp0, hp1]

/-- Language of even-length binary words containing only `false` symbols. -/
def evenFalseLang : Language Bool := {w | Even w.length ∧ ∀ b ∈ w, b = false}

/-- Definitional unfolding of `AutomaticSequence.evenFalseLang`. -/
theorem evenFalseLang_def :
    evenFalseLang = {w : List Bool | Even w.length ∧ ∀ b ∈ w, b = false} := rfl

private theorem mem_evenFalseLang_iff {w : List Bool} :
    w ∈ evenFalseLang ↔ Even w.length ∧ true ∉ w := by
  change (Even w.length ∧ ∀ b ∈ w, b = false) ↔ Even w.length ∧ true ∉ w
  simp

/-- Two-state `PartialDFA` recognizing `evenFalseLang`, aborting to `none` upon reading `true`. -/
def evenFalsePartialDFA : PartialDFA Bool Bool where
  step q b := if b then none else some (!q)
  start := false
  accept := {false}

/-- Definitional unfolding of `AutomaticSequence.evenFalsePartialDFA`. -/
theorem evenFalsePartialDFA_def :
    evenFalsePartialDFA =
      { step := fun q b ↦ if b then none else some (!q), start := false, accept := {false} } :=
  rfl

private theorem evenFalsePartialDFA_eval_eq (w : List Bool) :
    evenFalsePartialDFA.eval w =
      if true ∈ w then none else some (decide (Odd w.length)) := by
  induction w using List.reverseRecOn with
  | nil => simp [evenFalsePartialDFA]
  | append_singleton w b ih =>
    rw [PartialDFA.eval_def, PartialDFA.evalFrom_append, ← PartialDFA.eval_def, ih]
    cases b with
    | true => by_cases hw : true ∈ w <;> simp [hw, evenFalsePartialDFA]
    | false =>
      by_cases hw : true ∈ w
      · simp [hw]
      · by_cases he : Even w.length
        · have ho : ¬ Odd w.length := Nat.not_odd_iff_even.mpr he
          have ho1 : Odd (w.length + 1) := Nat.odd_add_one.mpr ho
          simp [hw, evenFalsePartialDFA, ho, ho1]
        · have ho : Odd w.length := Nat.not_even_iff_odd.mp he
          have ho1 : ¬ Odd (w.length + 1) := Nat.not_odd_iff_even.mpr (Nat.even_add_one.mpr he)
          simp [hw, evenFalsePartialDFA, ho, ho1]

/-- `evenFalsePartialDFA` accepts `evenFalseLang`. -/
theorem evenFalsePartialDFA_accepts : evenFalsePartialDFA.accepts = evenFalseLang := by
  ext w
  rw [PartialDFA.mem_accepts_iff, evenFalsePartialDFA_eval_eq, mem_evenFalseLang_iff]
  by_cases hw : true ∈ w <;>
    simp [hw, evenFalsePartialDFA, Nat.not_odd_iff_even]

/-- `[true]` represents the unique dead Nerode class of `evenFalseLang`. -/
theorem isDeadNerodeClass_evenFalseLang :
    evenFalseLang.IsDeadNerodeClass (evenFalseLang.nerodeQuotientMk [true]) := by
  rw [Language.isDeadNerodeClass_mk_iff, Language.ext_iff]
  intro w
  simp [mem_evenFalseLang_iff]

/-- `evenFalseLang` has live state count `2`. -/
theorem liveStateCount_evenFalseLang : evenFalseLang.liveStateCount = 2 := by
  have hacc : evenFalsePartialDFA.toDFA.accepts = evenFalseLang :=
    evenFalsePartialDFA.accepts_eq_toDFA_accepts.symm.trans evenFalsePartialDFA_accepts
  have hreg : evenFalseLang.IsRegular :=
    Language.isRegular_iff.mpr ⟨Option Bool, inferInstance, evenFalsePartialDFA.toDFA, hacc⟩
  have := (evenFalseLang.isRegular_iff_finite_liveNerodeQuotient).mp hreg
  have hle : evenFalseLang.liveStateCount ≤ 2 := by
    simpa using Language.liveStateCount_le_of_partialDFA_accepts_eq hacc
  have hge : 2 ≤ evenFalseLang.liveStateCount := by
    let u : Fin 2 → List Bool := ![[], [false]]
    have h0mem : [] ∈ evenFalseLang := mem_evenFalseLang_iff.mpr ⟨Even.zero, by simp⟩
    have h2mem : [false, false] ∈ evenFalseLang :=
      mem_evenFalseLang_iff.mpr ⟨by decide, by simp⟩
    have h1not : [false] ∉ evenFalseLang := fun h ↦ by
      have := (mem_evenFalseLang_iff.mp h).1; revert this; decide
    refine Language.le_liveStateCount_of_distinguishable evenFalseLang u
      (fun i j hij hcong ↦ ?_) (fun i ↦ ?_)
    · have h0 := (evenFalseLang.nerodeCongruence_iff_forall).mp hcong []
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h1not (h0.mp (by simpa [u] using h0mem))
      · exact h1not (h0.mpr (by simpa [u] using h0mem))
      · exact absurd rfl hij
    · fin_cases i
      · exact ⟨[], h0mem⟩
      · exact ⟨[false], h2mem⟩
  omega

/-- The complete minimal DFA for `evenFalseLang` requires `3` states (`2` live + `1` dead). -/
theorem natCard_nerodeQuotient_evenFalseLang :
    Nat.card (PaperLib.Automata.NerodeQuotient evenFalseLang) = 3 := by
  have hacc : evenFalsePartialDFA.toDFA.accepts = evenFalseLang :=
    evenFalsePartialDFA.accepts_eq_toDFA_accepts.symm.trans evenFalsePartialDFA_accepts
  have hreg : evenFalseLang.IsRegular :=
    Language.isRegular_iff.mpr ⟨Option Bool, inferInstance, evenFalsePartialDFA.toDFA, hacc⟩
  have hle : Nat.card (PaperLib.Automata.NerodeQuotient evenFalseLang) ≤ 3 := by
    simpa using Language.natCard_nerodeQuotient_le_of_accepts_eq hacc
  have hge : 3 ≤ Nat.card (PaperLib.Automata.NerodeQuotient evenFalseLang) := by
    have := (evenFalseLang.isRegular_iff_finite_nerodeQuotient).mp hreg
    let u : Fin 3 → List Bool := ![[], [false], [true]]
    have h0mem : [] ∈ evenFalseLang := mem_evenFalseLang_iff.mpr ⟨Even.zero, by simp⟩
    have h2mem : [false, false] ∈ evenFalseLang :=
      mem_evenFalseLang_iff.mpr ⟨by decide, by simp⟩
    have h1not : [false] ∉ evenFalseLang := fun h ↦ by
      have := (mem_evenFalseLang_iff.mp h).1; revert this; decide
    have h2not : [true] ∉ evenFalseLang := fun h ↦ (mem_evenFalseLang_iff.mp h).2 (by simp)
    have h21not : [true, false] ∉ evenFalseLang := fun h ↦ (mem_evenFalseLang_iff.mp h).2 (by simp)
    have hinj : Function.Injective (fun i : Fin 3 ↦ evenFalseLang.nerodeQuotientMk (u i)) := by
      intro i j hij
      by_contra hne
      have hcong := (evenFalseLang.nerodeQuotientMk_eq_iff).mp hij
      have h0 := (evenFalseLang.nerodeCongruence_iff_forall).mp hcong []
      have h1 := (evenFalseLang.nerodeCongruence_iff_forall).mp hcong [false]
      fin_cases i <;> fin_cases j <;> simp [u] at h0 h1
      · exact hne rfl
      · exact h1not (h0.mp h0mem)
      · exact h2not (h0.mp h0mem)
      · exact h1not (h0.mpr h0mem)
      · exact hne rfl
      · exact h21not (h1.mp h2mem)
      · exact h2not (h0.mpr h0mem)
      · exact h21not (h1.mpr h2mem)
      · exact hne rfl
    simpa using Nat.card_le_card_of_injective _ hinj
  omega

end Witnesses

end AutomaticSequence
