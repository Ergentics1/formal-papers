/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.Recognisable
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Lex

/-!
# Synchronous Word Convolution and Automatic Relational Presentations

This module develops synchronous tuple word convolution, effective closure properties of regular
word relations via `FinDFA`, automatic relational presentations of graphs in the sense of
Khoussainov and Nerode, and canonical length-lexicographic section reduction:

1. **Alphabet pullback, padding lift, and explicit table coding on `FinDFA`**: `FinDFA.comap`,
   `FinDFA.liftOption`, `FinDFA.ofEquiv`, `FinDFA.boolFunEquivFin`, uniform primitive
   recursiveness `FinDFA.primrecRel_isTableCode`, and `FinDFA.equivTableCodeOfEquiv`.
2. **Synchronous `n`-tuple and binary word convolution**: `Computability.padTuple`, its injectivity
   and image characterization `Computability.IsConvWord`, `Computability.convSnocEquiv`,
   `Computability.padPair`, and `Computability.IsRegularRel`.
3. **Effective `FinDFA` closure on synchronous tuple relations**: `Computability.convWordDFA`,
   `Computability.reindexCoords`, `Computability.complRelDFA`, `Computability.interRelDFA`,
   `Computability.unionRelDFA`, and existential powerset projection `Computability.projLastDFA`.
4. **Automatic graph presentations and length-lexicographic canonical section**:
   `Computability.AutomaticPresentationCode` (with `Primcodable` instances for fixed `k` and
   bundled `Σ k, AutomaticPresentationCode k`), `Computability.IsAutomaticPresentation`,
   `Computability.IsAutomaticGraph`, `Computability.llexLtDFA`,
   `Computability.canonicalDomainDFA`, and `Computability.canonicalEquiv`, illustrated on
   `Computability.natRayGraph`.

## Main declarations

* `FinDFA.comap`, `FinDFA.liftOption`, `FinDFA.ofEquiv`, `FinDFA.boolFunEquivFin`,
  `FinDFA.primrecRel_isTableCode`, `FinDFA.equivTableCodeOfEquiv`.
* `Computability.padTuple`, `Computability.padTuple_injective`, `Computability.IsConvWord`,
  `Computability.mem_range_padTuple_iff`, `Computability.convSnocWord`,
  `Computability.convSnocEquiv`, `Computability.padPair`, `Computability.IsRegularRel`,
  `Computability.isRegularRel_iff_isRegular_image_padTuple`.
* `Computability.convWordDFA`, `Computability.reindexCoords`, `Computability.complRelDFA`,
  `Computability.interRelDFA`, `Computability.unionRelDFA`, `Computability.projLastDFA`,
  `Computability.evalBool_projLastDFA_padTuple`.
* `Computability.AutomaticPresentationCode`, `Computability.IsAutomaticPresentation`,
  `Computability.IsAutomaticGraph`, `Computability.llexLtDFA`,
  `Computability.canonicalDomainDFA`, `Computability.canonicalEquiv`,
  `Computability.natRayGraph`, `Computability.isAutomaticGraph_natRayGraph`.
-/

public section

universe u

namespace FinDFA

variable {α β : Type*}

/-- Pulls back a `FinDFA α` along an alphabet map `f : β → α`. -/
def comap (f : β → α) (M : FinDFA α) : FinDFA β :=
  ⟨M.stateCount, fun q b ↦ M.step q (f b), M.start, M.accept⟩

/-- Definitional unfolding of `FinDFA.comap`. -/
theorem comap_def (f : β → α) (M : FinDFA α) :
    M.comap f = ⟨M.stateCount, fun q b ↦ M.step q (f b), M.start, M.accept⟩ := (rfl)

@[simp, grind =]
theorem evalBool_comap (f : β → α) (M : FinDFA α) (w : List β) :
    (M.comap f).evalBool w = M.evalBool (w.map f) := by
  suffices ∀ (q : Fin M.stateCount) (u : List β),
      List.foldl (fun s b ↦ M.step s (f b)) q u = M.evalFrom q (u.map f) from
    congrArg M.accept (this M.start w)
  intro q u; induction u generalizing q <;> simp_all

/-- Lifts `M : FinDFA α` to `Option α` by stuttering (`q ↦ q`) on `none`. -/
def liftOption (M : FinDFA α) : FinDFA (Option α) :=
  ⟨M.stateCount, fun q o ↦ match o with | some a => M.step q a | none => q, M.start, M.accept⟩

/-- Definitional unfolding of `FinDFA.liftOption`. -/
theorem liftOption_def (M : FinDFA α) :
    M.liftOption = ⟨M.stateCount, fun q o ↦ match o with | some a => M.step q a | none => q,
      M.start, M.accept⟩ := (rfl)

@[simp, grind =]
theorem evalBool_liftOption (M : FinDFA α) (w : List (Option α)) :
    M.liftOption.evalBool w = M.evalBool (w.filterMap id) := by
  suffices ∀ (q : Fin M.stateCount) (u : List (Option α)),
      List.foldl (fun s o ↦ match o with | some a => M.step s a | none => s) q u =
        M.evalFrom q (u.filterMap id) from congrArg M.accept (this M.start w)
  intro q u; induction u generalizing q with | nil => rfl | cons o u ih => cases o <;> simp [ih]

/-- Constructs a `FinDFA α` from a concrete state space `Q` equipped with `e : Q ≃ Fin N`. -/
def ofEquiv {Q : Type*} {N : ℕ} (e : Q ≃ Fin N)
    (step : Q → α → Q) (start : Q) (accept : Q → Bool) : FinDFA α :=
  ⟨N, fun q a ↦ e (step (e.symm q) a), e start, fun q ↦ accept (e.symm q)⟩

/-- Definitional unfolding of `FinDFA.ofEquiv`. -/
theorem ofEquiv_def {Q : Type*} {N : ℕ} (e : Q ≃ Fin N)
    (step : Q → α → Q) (start : Q) (accept : Q → Bool) :
    ofEquiv e step start accept =
      ⟨N, fun q a ↦ e (step (e.symm q) a), e start, fun q ↦ accept (e.symm q)⟩ := (rfl)

@[simp, grind =]
theorem evalBool_ofEquiv {Q : Type*} {N : ℕ} (e : Q ≃ Fin N)
    (step : Q → α → Q) (start : Q) (accept : Q → Bool) (w : List α) :
    (ofEquiv e step start accept).evalBool w = accept (w.foldl step start) := by
  suffices ∀ (q : Q) (u : List α),
      List.foldl (fun s a ↦ e (step (e.symm s) a)) (e q) u = e (u.foldl step q) by
    change accept (e.symm (List.foldl (fun s a ↦ e (step (e.symm s) a)) (e start) w)) = _
    rw [this start w, Equiv.symm_apply_apply]
  intro q u; induction u generalizing q with | nil => rfl | cons a u ih => simp [ih]

private def boolFunToFin : (N : ℕ) → (Fin N → Bool) → Fin (2 ^ N)
  | 0, _ => ⟨0, Nat.one_pos⟩
  | N + 1, S =>
    ⟨(if S 0 then 1 else 0) + 2 * (boolFunToFin N (S ∘ Fin.succ)).val, by
      have h := (boolFunToFin N (S ∘ Fin.succ)).isLt
      rw [Nat.pow_succ]; cases S 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩

private theorem testBit_boolFunToFin : ∀ (N : ℕ) (S : Fin N → Bool) (q : Fin N),
    (boolFunToFin N S).val.testBit q.val = S q
  | 0, _, q => q.elim0
  | N + 1, S, q => Fin.cases
    (by
      change Nat.testBit ((if S 0 then 1 else 0) + 2 * (boolFunToFin N (S ∘ Fin.succ)).val) 0 = S 0
      cases S 0 <;> simp [Nat.testBit_zero, Nat.add_mul_mod_self_left])
    (fun j ↦ by
      change Nat.testBit ((if S 0 then 1 else 0) + 2 * (boolFunToFin N (S ∘ Fin.succ)).val)
        (j.val + 1) = S j.succ
      rw [Nat.testBit_succ]
      have hdiv : ((if S 0 then 1 else 0) + 2 * (boolFunToFin N (S ∘ Fin.succ)).val) / 2 =
          (boolFunToFin N (S ∘ Fin.succ)).val := by
        cases S 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [hdiv, testBit_boolFunToFin N (S ∘ Fin.succ) j]; rfl) q

private theorem boolFunToFin_testBit : ∀ (N : ℕ) (z : Fin (2 ^ N)),
    boolFunToFin N (fun q ↦ z.val.testBit q.val) = z
  | 0, ⟨z, hz⟩ => by apply Fin.ext; dsimp only [boolFunToFin]; omega
  | N + 1, ⟨z, hz⟩ => by
    apply Fin.ext; dsimp only [boolFunToFin]
    have hz' : z / 2 < 2 ^ N := by rw [Nat.pow_succ] at hz; omega
    have ih := congrArg Fin.val (boolFunToFin_testBit N ⟨z / 2, hz'⟩)
    have hfn : ((fun q : Fin (N + 1) ↦ z.testBit q.val) ∘ Fin.succ) =
        fun j : Fin N ↦ (z / 2).testBit j.val :=
      funext fun j ↦ by dsimp only [Function.comp_apply, Fin.val_succ]; rw [Nat.testBit_succ]
    rw [hfn, ih]; by_cases hm : z % 2 = 1 <;> simp [Nat.testBit_zero, hm] <;> omega

/-- Computable binary-bitmask equivalence `(Fin N → Bool) ≃ Fin (2 ^ N)` via `Nat.testBit`. -/
def boolFunEquivFin (N : ℕ) : (Fin N → Bool) ≃ Fin (2 ^ N) where
  toFun := boolFunToFin N
  invFun z q := z.val.testBit q.val
  left_inv S := funext (testBit_boolFunToFin N S)
  right_inv := boolFunToFin_testBit N

@[simp, grind =]
theorem boolFunEquivFin_symm_apply (N : ℕ) (z : Fin (2 ^ N)) (q : Fin N) :
    (boolFunEquivFin N).symm z q = z.val.testBit q.val := (rfl)

@[simp]
theorem val_boolFunEquivFin : ∀ (N : ℕ) (S : Fin N → Bool),
    (boolFunEquivFin N S).val =
      (List.ofFn S).foldr (fun b acc ↦ (if b then 1 else 0) + 2 * acc) 0
  | 0, _ => rfl
  | N + 1, S => by
    rw [List.ofFn_succ, List.foldr_cons]
    exact congrArg ((if S 0 then 1 else 0) + 2 * ·) (val_boolFunEquivFin N (S ∘ Fin.succ))

/-- Uniform primitive recursiveness of `FinDFA.IsTableCode` jointly in `(k, p)`. -/
theorem primrecRel_isTableCode :
    PrimrecRel fun (k : ℕ) (p : ℕ × List (List ℕ) × ℕ × List Bool) ↦ IsTableCode k p := by
  let Raw := ℕ × (ℕ × List (List ℕ) × ℕ × List Bool)
  have h1 : PrimrecPred fun x : Raw ↦ x.2.2.1.length = x.2.1 :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd)
  have hrow : PrimrecRel fun (r : List ℕ) (kn : ℕ × ℕ) ↦ r.length = kn.1 ∧ ∀ y ∈ r, y < kn.2 :=
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).and
      ((PrimrecRel.forall_mem_list Primrec.nat_lt).comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  have h2 : PrimrecPred fun x : Raw ↦ ∀ r ∈ x.2.2.1, r.length = x.1 ∧ ∀ y ∈ r, y < x.2.1 :=
    (PrimrecRel.forall_mem_list hrow).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
  have h3 : PrimrecPred fun x : Raw ↦ x.2.2.2.1 < x.2.1 :=
    Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd)
  have h4 : PrimrecPred fun x : Raw ↦ x.2.2.2.2.length = x.2.1 :=
    Primrec.eq.comp
      (Primrec.list_length.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp Primrec.snd)
  exact (h1.and (h2.and (h3.and h4))).of_eq fun _ ↦ Iff.rfl

/-- Computable equivalence between `FinDFA α` and transition-table codes wrt `e : α ≃ Fin k`. -/
def equivTableCodeOfEquiv {k : ℕ} (e : α ≃ Fin k) :
    FinDFA α ≃ { p : ℕ × List (List ℕ) × ℕ × List Bool // IsTableCode k p } where
  toFun M :=
    ⟨(M.stateCount,
      List.ofFn fun q : Fin M.stateCount ↦ List.ofFn fun j : Fin k ↦ (M.step q (e.symm j)).val,
      M.start.val, List.ofFn M.accept), by
      refine ⟨by simp, fun r hr ↦ ?_, M.start.isLt, by simp⟩
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hr
      exact ⟨by simp, fun x hx ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact Fin.isLt _⟩⟩
  invFun c :=
    { stateCount := c.1.1
      step := fun q a ↦
        have hq : q.val < c.1.2.1.length := c.2.1.symm ▸ q.isLt
        have hrow := c.2.2.1 _ (List.getElem_mem hq)
        have ha : (e a).val < c.1.2.1[q.val].length := hrow.1.symm ▸ (e a).isLt
        ⟨c.1.2.1[q.val][e a], hrow.2 _ (List.getElem_mem ha)⟩
      start := ⟨c.1.2.2.1, c.2.2.2.1⟩
      accept := fun q ↦ c.1.2.2.2[q.val]'(c.2.2.2.2.symm ▸ q.isLt) }
  left_inv M := by
    cases M; dsimp only; congr 1
    · funext q a; ext; simp [List.getElem_ofFn]
    · funext q; simp [List.getElem_ofFn]
  right_inv := by
    rintro ⟨⟨n, table, s, acc⟩, h1, h2, h3, h4⟩
    apply Subtype.ext; dsimp only
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · refine List.ext_getElem (by simp [h1]) fun i _ hi2 ↦ ?_
      rw [List.getElem_ofFn]
      exact List.ext_getElem (by simp [(h2 _ (List.getElem_mem hi2)).1]) fun j _ _ ↦ by simp
    · exact List.ext_getElem (by simp [h4]) fun i _ _ ↦ by simp

@[simp]
theorem equivTableCodeOfEquiv_val {k : ℕ} (e : α ≃ Fin k) (M : FinDFA α) :
    (equivTableCodeOfEquiv e M).1 =
      (M.stateCount,
        List.ofFn fun q : Fin M.stateCount ↦ List.ofFn fun j : Fin k ↦ (M.step q (e.symm j)).val,
        M.start.val, List.ofFn M.accept) := (rfl)

end FinDFA

section Convolution

namespace Computability

variable {α : Type*}

/-- Synchronous padded convolution of `u : Fin n → List α`, of length `⨆ i, (u i).length`. -/
def padTuple {n : ℕ} (u : Fin n → List α) : List (Fin n → Option α) :=
  List.ofFn fun t : Fin (Finset.univ.sup fun i : Fin n ↦ (u i).length) ↦ fun i ↦ (u i)[t.val]?

/-- Definitional unfolding of `Computability.padTuple`. -/
theorem padTuple_def {n : ℕ} (u : Fin n → List α) :
    padTuple u = List.ofFn fun t : Fin (Finset.univ.sup fun i : Fin n ↦ (u i).length) ↦
      fun i : Fin n ↦ (u i)[t.val]? := (rfl)

@[simp, grind =]
theorem length_padTuple {n : ℕ} (u : Fin n → List α) :
    (padTuple u).length = Finset.univ.sup fun i : Fin n ↦ (u i).length := by simp [padTuple]

@[simp, grind =]
theorem getElem_padTuple {n : ℕ} (u : Fin n → List α) (t : ℕ) (ht : t < (padTuple u).length) :
    (padTuple u)[t] = fun i : Fin n ↦ (u i)[t]? := by simp [padTuple]

@[simp, grind =]
theorem padTuple_zero (u : Fin 0 → List α) : padTuple u = [] := by simp [padTuple]

@[simp, grind =]
theorem padTuple_eq_nil_iff {n : ℕ} (u : Fin n → List α) :
    padTuple u = [] ↔ ∀ i : Fin n, u i = [] := by
  rw [← List.length_eq_zero_iff, length_padTuple, ← Nat.le_zero, Finset.sup_le_iff]; simp

/-- Single-coordinate specialization of `padTuple` on `Fin 1`. -/
theorem padTuple_fin_one (w : List α) :
    padTuple (![w] : Fin 1 → List α) = w.map (fun c _ ↦ some c) :=
  List.ext_getElem (by simp) fun t _ ht2 ↦ funext fun i ↦ by
    rw [Fin.eq_zero i, getElem_padTuple, List.getElem_map]
    simp [List.getElem?_eq_getElem (by simpa using ht2)]

private theorem filterMap_ofFn_getElem? : ∀ (L : ℕ) (l : List α), l.length ≤ L →
    (List.ofFn fun t : Fin L ↦ l[t.val]?).filterMap id = l
  | 0, l, hL => by cases List.length_eq_zero_iff.mp (Nat.le_zero.mp hL); rfl
  | L + 1, [], _ => by rw [List.ofFn_succ]; exact filterMap_ofFn_getElem? L [] (Nat.zero_le L)
  | L + 1, a :: l', hL => by
    rw [List.ofFn_succ]
    exact congrArg (a :: ·) (filterMap_ofFn_getElem? L l' (Nat.le_of_succ_le_succ hL))

private theorem filterMap_ofFn_apply {m : ℕ} {β γ : Type*} (f : Fin m → β) (g : β → Option γ) :
    (List.ofFn f).filterMap g = (List.ofFn fun t ↦ g (f t)).filterMap id := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ]; cases hg : g (f 0) <;> simp [hg, ih (fun t ↦ f t.succ)]

/-- Filtering `padTuple u` along coordinate `i` recovers `u i`. -/
@[simp]
theorem filterMap_padTuple {n : ℕ} (u : Fin n → List α) (i : Fin n) :
    (padTuple u).filterMap (fun a ↦ a i) = u i := by
  rw [padTuple_def, filterMap_ofFn_apply]
  exact filterMap_ofFn_getElem? _ (u i)
    (Finset.le_sup (f := fun j : Fin n ↦ (u j).length) (Finset.mem_univ i))

/-- Synchronous tuple convolution `padTuple` is injective. -/
theorem padTuple_injective {n : ℕ} : Function.Injective (@padTuple α n) :=
  fun u₁ u₂ h ↦ funext fun i ↦ by rw [← filterMap_padTuple u₁ i, ← filterMap_padTuple u₂ i, h]

@[simp, grind =]
theorem padTuple_eq_padTuple_iff {n : ℕ} (u₁ u₂ : Fin n → List α) :
    padTuple u₁ = padTuple u₂ ↔ u₁ = u₂ := padTuple_injective.eq_iff

/-- Range-characterization predicate for synchronous `n`-tuple convolution words. -/
@[mk_iff]
class IsConvWord {n : ℕ} (W : List (Fin n → Option α)) : Prop where
  /-- Once a coordinate reads `none`, all later positions also read `none`. -/
  mono_none : ∀ t₁ t₂ (h₁ : t₁ < W.length) (h₂ : t₂ < W.length),
    t₁ ≤ t₂ → ∀ i, W[t₁] i = none → W[t₂] i = none
  /-- No nonempty convolution word ends with the all-`none` symbol. -/
  getLast_ne_none : ∀ hne : W ≠ [], W.getLast hne ≠ fun _ ↦ none

attribute [simp, grind =] isConvWord_iff

theorem isConvWord_nil {n : ℕ} : IsConvWord ([] : List (Fin n → Option α)) :=
  ⟨fun _ _ h ↦ False.elim (Nat.not_lt_zero _ h), fun hne ↦ False.elim (hne rfl)⟩

/-- In a synchronous convolution word, no letter anywhere is the all-`none` tuple. -/
theorem IsConvWord.getElem_ne_none {n : ℕ} {W : List (Fin n → Option α)}
    (hW : IsConvWord W) {t : ℕ} (ht : t < W.length) : W[t] ≠ fun _ ↦ none := fun hall ↦
  hW.getLast_ne_none (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt ht)) (by
    rw [List.getLast_eq_getElem]; funext i
    exact hW.mono_none t (W.length - 1) ht (Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.one_pos)
      (Nat.le_sub_one_of_lt ht) i (congrFun hall i))

/-- Every `padTuple u` satisfies `IsConvWord`. -/
theorem isConvWord_padTuple {n : ℕ} (u : Fin n → List α) : IsConvWord (padTuple u) := by
  refine ⟨fun t₁ t₂ h₁ h₂ hle i hnone ↦ ?_, fun hne hall ↦ ?_⟩
  · rw [getElem_padTuple] at hnone ⊢; rw [List.getElem?_eq_none_iff] at hnone ⊢
    exact hnone.trans hle
  · have hpos : 0 < (padTuple u).length := List.length_pos_iff.mpr hne
    have hnot : ¬ Finset.univ.sup (fun i : Fin n ↦ (u i).length) ≤ (padTuple u).length - 1 := by
      rw [length_padTuple] at hpos ⊢; omega
    rw [Finset.sup_le_iff] at hnot; push Not at hnot; obtain ⟨i, _, hi⟩ := hnot
    have hlast := congrFun hall i
    rw [List.getLast_eq_getElem, getElem_padTuple] at hlast
    dsimp only at hlast; rw [List.getElem?_eq_getElem hi] at hlast; cases hlast

private theorem option_list_mono_none : ∀ (l : List (Option α)),
    (∀ t₁ t₂ (h₁ : t₁ < l.length) (h₂ : t₂ < l.length),
      t₁ ≤ t₂ → l[t₁] = none → l[t₂] = none) →
    (l.filterMap id).length ≤ l.length ∧ ∀ t (ht : t < l.length), l[t] = (l.filterMap id)[t]?
  | [], _ => ⟨le_rfl, fun _ ht ↦ False.elim (Nat.not_lt_zero _ ht)⟩
  | none :: l', hmono => by
    have hall : ∀ t (ht : t < l'.length), l'[t] = none := fun t ht ↦
      hmono 0 (t + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ ht) (Nat.zero_le _) rfl
    have hfm : l'.filterMap id = [] := List.filterMap_eq_nil_iff.mpr fun o ho ↦
      let ⟨t, ht, heq⟩ := List.getElem_of_mem ho; heq ▸ hall t ht
    refine ⟨by rw [List.filterMap_cons_none rfl, hfm]; exact Nat.zero_le _, fun t ht ↦ ?_⟩
    rw [List.filterMap_cons_none rfl, hfm, List.getElem?_nil]
    cases t with | zero => rfl | succ t' => exact hall t' (Nat.lt_of_succ_lt_succ ht)
  | some a :: l', hmono => by
    obtain ⟨hle, hget⟩ := option_list_mono_none l' fun t₁ t₂ h₁ h₂ hle ↦
      hmono (t₁ + 1) (t₂ + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂) (Nat.succ_le_succ hle)
    refine ⟨Nat.succ_le_succ hle, fun t ht ↦ ?_⟩
    cases t with | zero => rfl | succ t' => exact hget t' (Nat.lt_of_succ_lt_succ ht)

/-- Reconstructing a tuple by coordinatewise `filterMap` inverts `padTuple` on `IsConvWord`. -/
theorem padTuple_filterMap_of_isConvWord {n : ℕ} {W : List (Fin n → Option α)}
    (hW : IsConvWord W) : padTuple (fun i ↦ W.filterMap (fun a ↦ a i)) = W := by
  let u : Fin n → List α := fun i ↦ W.filterMap (fun a ↦ a i)
  have hcoord : ∀ i : Fin n, (u i).length ≤ W.length ∧
      ∀ t (ht : t < W.length), W[t] i = (u i)[t]? := fun i ↦ by
    simpa [u, List.filterMap_map] using option_list_mono_none (W.map fun a ↦ a i)
      (fun t₁ t₂ h₁ h₂ hle ↦ by
        simp only [List.length_map, List.getElem_map] at h₁ h₂ ⊢
        exact hW.mono_none t₁ t₂ h₁ h₂ hle i)
  have hlen : (padTuple u).length = W.length := by
    rw [length_padTuple]; refine le_antisymm (Finset.sup_le fun i _ ↦ (hcoord i).1) ?_
    by_cases hne : W = []
    · simp [hne]
    · have hpos : 0 < W.length := List.length_pos_iff.mpr hne
      have hex : ∃ i : Fin n, W[W.length - 1] i ≠ none := by
        by_contra! hall
        exact hW.getLast_ne_none hne (by rw [List.getLast_eq_getElem]; exact funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [(hcoord i).2 (W.length - 1) (Nat.sub_lt hpos Nat.one_pos)] at hi
      exact Nat.le_of_pred_lt (lt_of_lt_of_le
        (Nat.lt_of_not_le fun hge ↦ hi (List.getElem?_eq_none hge))
        (Finset.le_sup (f := fun j : Fin n ↦ (u j).length) (Finset.mem_univ i)))
  exact List.ext_getElem hlen fun t ht1 ht2 ↦ funext fun i ↦ by
    rw [getElem_padTuple u t ht1]; exact ((hcoord i).2 t ht2).symm

/-- A word lies in `Set.range padTuple` if and only if it satisfies `IsConvWord`. -/
theorem mem_range_padTuple_iff {n : ℕ} (W : List (Fin n → Option α)) :
    W ∈ Set.range (@padTuple α n) ↔ IsConvWord W :=
  ⟨by rintro ⟨u, rfl⟩; exact isConvWord_padTuple u,
   fun hW ↦ ⟨fun i ↦ W.filterMap (fun a ↦ a i), padTuple_filterMap_of_isConvWord hW⟩⟩

/-- Concatenates a synchronous prefix along `padTuple u` with a last-coordinate tail `z`. -/
def convSnocWord {n : ℕ} (u : Fin n → List α)
    (b : Fin (padTuple u).length → Option α) (z : List α) : List (Fin (n + 1) → Option α) :=
  (List.ofFn fun t : Fin (padTuple u).length ↦ Fin.snoc ((padTuple u)[t.val]) (b t)) ++
    z.map (fun c ↦ Fin.snoc (fun _ ↦ none) (some c))

/-- Definitional unfolding of `Computability.convSnocWord`. -/
theorem convSnocWord_def {n : ℕ} (u : Fin n → List α)
    (b : Fin (padTuple u).length → Option α) (z : List α) :
    convSnocWord u b z =
      (List.ofFn fun t : Fin (padTuple u).length ↦ Fin.snoc ((padTuple u)[t.val]) (b t)) ++
        z.map (fun c ↦ Fin.snoc (fun _ ↦ none) (some c)) := (rfl)

/-- Every `(n + 1)`-tuple convolution `padTuple (Fin.snoc u w)` decomposes as `convSnocWord`. -/
theorem padTuple_snoc_eq_convSnocWord {n : ℕ} (u : Fin n → List α) (w : List α) :
    padTuple (Fin.snoc u w) =
      convSnocWord u (fun t ↦ w[t.val]?) (w.drop (padTuple u).length) := by
  let f : Fin (n + 1) → ℕ := fun i ↦ (@Fin.snoc n (fun _ ↦ List α) u w i).length
  have hsup : Finset.univ.sup f = max (padTuple u).length w.length := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ Fin.lastCases (by simp [f]) (fun j ↦ ?_) i
      dsimp only [f]; rw [Fin.snoc_castSucc, length_padTuple]
      exact le_max_of_le_left (Finset.le_sup (f := fun r : Fin n ↦ (u r).length)
        (Finset.mem_univ j))
    · have hw : w.length ≤ Finset.univ.sup f := by
        simpa [f] using Finset.le_sup (f := f) (Finset.mem_univ (Fin.last n))
      refine max_le ?_ hw; rw [length_padTuple]
      exact Finset.sup_le fun j _ ↦ by
        simpa [f] using Finset.le_sup (f := f) (Finset.mem_univ j.castSucc)
  refine List.ext_getElem ?_ fun t _ ht2 ↦ ?_
  · rw [length_padTuple, hsup, convSnocWord_def, List.length_append, List.length_ofFn,
      List.length_map, List.length_drop]; omega
  · simp only [getElem_padTuple, convSnocWord_def]
    by_cases ht : t < (padTuple u).length
    · rw [List.getElem_append_left (by simpa using ht)]
      simp only [List.getElem_ofFn]
      exact funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
    · have ht' : (padTuple u).length ≤ t := Nat.le_of_not_lt ht
      rw [List.getElem_append_right (by simpa using ht')]
      simp only [List.length_ofFn, List.getElem_map, List.getElem_drop]
      refine funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        have htw : t < w.length := by
          rw [convSnocWord_def, List.length_append, List.length_ofFn, List.length_map,
            List.length_drop] at ht2
          omega
        rw [List.getElem?_eq_getElem htw]
        simp only [Nat.add_sub_of_le ht']
      · simp only [Fin.snoc_castSucc]
        exact List.getElem?_eq_none (le_trans
          (Finset.le_sup (f := fun r : Fin n ↦ (u r).length) (Finset.mem_univ j))
          (by simpa [length_padTuple] using ht'))

private theorem filterMap_convSnocWord {n : ℕ} (u : Fin n → List α)
    (b : Fin (padTuple u).length → Option α) (z : List α) :
    (fun i ↦ (convSnocWord u b z).filterMap (fun a ↦ a i)) =
      Fin.snoc u ((List.ofFn b).filterMap id ++ z) := by
  funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [convSnocWord_def, List.filterMap_append, filterMap_ofFn_apply]; simp [List.filterMap_map]
  · rw [convSnocWord_def, List.filterMap_append, filterMap_ofFn_apply]
    have h1 : (List.ofFn fun t : Fin (padTuple u).length ↦
        (@Fin.snoc n (fun _ ↦ Option α) ((padTuple u)[t.val]) (b t)) j.castSucc).filterMap id =
        u j := by
      simp only [Fin.snoc_castSucc]
      rw [← filterMap_ofFn_apply (fun t : Fin (padTuple u).length ↦ (padTuple u)[t.val])
        (fun a ↦ a j), List.ofFn_getElem, filterMap_padTuple]
    have h2 : (z.map fun c ↦ @Fin.snoc n (fun _ ↦ Option α) (fun _ ↦ none) (some c)).filterMap
        (fun a ↦ a j.castSucc) = [] := by simp [List.filterMap_map]
    rw [h1, h2, List.append_nil, Fin.snoc_castSucc]

/-- Bijection between last-coordinate words `w` and convolution `(prefix, tail)` pairs `(b, z)`
under any predicate `P` refining `IsConvWord`. -/
def convSnocEquiv {n : ℕ} (u : Fin n → List α)
    {P : List (Fin (n + 1) → Option α) → Prop} (hP : ∀ W, P W → IsConvWord W) :
    {w : List α // P (padTuple (Fin.snoc u w))} ≃
      {bz : (Fin (padTuple u).length → Option α) × List α // P (convSnocWord u bz.1 bz.2)} where
  toFun w := ⟨(fun t ↦ w.1[t.val]?, w.1.drop (padTuple u).length),
    padTuple_snoc_eq_convSnocWord u w.1 ▸ w.2⟩
  invFun bz := ⟨(List.ofFn bz.1.1).filterMap id ++ bz.1.2, by
    have heq := padTuple_filterMap_of_isConvWord (hP _ bz.2)
    rw [filterMap_convSnocWord] at heq; exact heq.symm ▸ bz.2⟩
  left_inv w := by
    apply Subtype.ext; dsimp only
    have htake : (List.ofFn fun t : Fin (padTuple u).length ↦ w.1[t.val]?).filterMap id =
        w.1.take (padTuple u).length := by
      by_cases hle : w.1.length ≤ (padTuple u).length
      · rw [filterMap_ofFn_getElem? _ w.1 hle, List.take_of_length_le hle]
      · have hfn : (fun t : Fin (padTuple u).length ↦ w.1[t.val]?) =
            fun t ↦ (w.1.take (padTuple u).length)[t.val]? :=
          funext fun t ↦ (List.getElem?_take_of_lt t.isLt).symm
        rw [hfn, filterMap_ofFn_getElem? _ _ (List.length_take_le _ _)]
    rw [htake, List.take_append_drop]
  right_inv := by
    rintro ⟨⟨b, z⟩, hbz⟩
    apply Subtype.ext
    have heq := padTuple_filterMap_of_isConvWord (hP _ hbz)
    dsimp only at heq
    rw [filterMap_convSnocWord, padTuple_snoc_eq_convSnocWord] at heq
    have hsplit := List.append_inj heq (by simp)
    refine Prod.ext (funext fun t ↦ ?_) ?_
    · dsimp only; simpa using congrFun (congrFun (List.ofFn_inj.mp hsplit.1) t) (Fin.last n)
    · dsimp only
      have hinj : Function.Injective
          (fun c : α ↦ @Fin.snoc n (fun _ ↦ Option α) (fun _ ↦ none) (some c)) :=
        fun _ _ hc ↦ Option.some.inj (by simpa using congrFun hc (Fin.last n))
      exact (List.map_injective_iff.mpr hinj) hsplit.2

/-- Synchronous binary word convolution over `Option α × Option α`. -/
def padPair (u v : List α) : List (Option α × Option α) :=
  List.ofFn fun t : Fin (max u.length v.length) ↦ (u[t.val]?, v[t.val]?)

/-- Definitional unfolding of `Computability.padPair`. -/
theorem padPair_def (u v : List α) :
    padPair u v = List.ofFn fun t : Fin (max u.length v.length) ↦ (u[t.val]?, v[t.val]?) := (rfl)

@[simp, grind =]
theorem length_padPair (u v : List α) : (padPair u v).length = max u.length v.length := by
  simp [padPair]

@[simp, grind =]
theorem getElem_padPair (u v : List α) (t : ℕ) (ht : t < (padPair u v).length) :
    (padPair u v)[t] = (u[t]?, v[t]?) := by simp [padPair]

@[simp, grind =]
theorem padPair_nil_nil : padPair ([] : List α) [] = [] := by simp [padPair]

@[simp, grind =]
theorem padPair_nil_cons (b : α) (v : List α) :
    padPair [] (b :: v) = (none, some b) :: padPair [] v :=
  List.ext_getElem (by simp) fun t _ _ ↦ by cases t <;> simp

@[simp, grind =]
theorem padPair_cons_nil (a : α) (u : List α) :
    padPair (a :: u) [] = (some a, none) :: padPair u [] :=
  List.ext_getElem (by simp) fun t _ _ ↦ by cases t <;> simp

@[simp, grind =]
theorem padPair_cons_cons (a b : α) (u v : List α) :
    padPair (a :: u) (b :: v) = (some a, some b) :: padPair u v :=
  List.ext_getElem (by simp [Nat.succ_max_succ]) fun t _ _ ↦ by cases t <;> simp

/-- Binary convolution `padPair u v` maps `padTuple ![u, v]` by `f ↦ (f 0, f 1)`. -/
theorem padPair_eq_map_padTuple (u v : List α) :
    padPair u v = (padTuple ![u, v]).map (fun f ↦ (f 0, f 1)) := by
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ (![u, v] i).length) = max u.length v.length :=
    le_antisymm
      (Finset.sup_le fun i _ ↦ Fin.cases (le_max_left _ _)
        (fun j ↦ Fin.cases (le_max_right _ _) (fun k ↦ nomatch k) j) i)
      (max_le (Finset.le_sup (f := fun i : Fin 2 ↦ (![u, v] i).length) (Finset.mem_univ 0))
        (Finset.le_sup (f := fun i : Fin 2 ↦ (![u, v] i).length) (Finset.mem_univ 1)))
  exact List.ext_getElem (by simp [hsup]) fun t _ _ ↦ by simp

/-- Conversely, `padTuple ![u, v]` is recovered from `padPair u v` via `p ↦ ![p.1, p.2]`. -/
theorem padTuple_fin_two (u v : List α) :
    padTuple ![u, v] = (padPair u v).map (fun p ↦ ![p.1, p.2]) := by
  rw [padPair_eq_map_padTuple, List.map_map]
  refine (List.map_id (padTuple ![u, v])).symm.trans (congrArg (List.map · _) (funext fun f ↦ ?_))
  exact funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ nomatch k) j) i

/-- Injectivity of `padPair` on pairs of words. -/
theorem padPair_injective : Function.Injective (Function.uncurry (@padPair α)) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ (h : padPair u₁ v₁ = padPair u₂ v₂)
  have hfn : (![u₁, v₁] : Fin 2 → List α) = ![u₂, v₂] :=
    padTuple_injective (by rw [padTuple_fin_two u₁ v₁, padTuple_fin_two u₂ v₂, h])
  exact Prod.ext (congrFun hfn 0) (congrFun hfn 1)

@[simp, grind =]
theorem padPair_eq_padPair_iff (u₁ v₁ u₂ v₂ : List α) :
    padPair u₁ v₁ = padPair u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ Prod.mk.inj (padPair_injective h), fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ rfl⟩

/-- An `n`-ary word relation `R` is synchronously regular if a `FinDFA` recognizes `padTuple u`. -/
def IsRegularRel {n : ℕ} (R : (Fin n → List α) → Prop) : Prop :=
  ∃ M : FinDFA (Fin n → Option α), ∀ u, M.evalBool (padTuple u) = true ↔ R u

/-- Definitional unfolding of `Computability.IsRegularRel`. -/
theorem isRegularRel_def {n : ℕ} (R : (Fin n → List α) → Prop) :
    IsRegularRel R = ∃ M : FinDFA (Fin n → Option α), ∀ u, M.evalBool (padTuple u) = true ↔ R u :=
  (rfl)

@[simp, grind =]
theorem isRegularRel_iff {n : ℕ} (R : (Fin n → List α) → Prop) :
    IsRegularRel R ↔ ∃ M : FinDFA (Fin n → Option α), ∀ u, M.evalBool (padTuple u) = true ↔ R u :=
  Iff.rfl

end Computability

end Convolution

section RelDFA

namespace Computability

variable {α : Type*}

/-- Canonical computable bijection `Option (Fin N) ≃ Fin (N + 1)`. -/
def optionFinSuccEquiv (N : ℕ) : Option (Fin N) ≃ Fin (N + 1) where
  toFun | none => 0 | some i => i.succ
  invFun j := Fin.cases none some j
  left_inv o := by cases o <;> simp
  right_inv j := Fin.cases (by simp) (fun i ↦ by simp) j

@[simp] theorem optionFinSuccEquiv_none (N : ℕ) : optionFinSuccEquiv N none = 0 := (rfl)

@[simp] theorem optionFinSuccEquiv_some (N : ℕ) (i : Fin N) :
    optionFinSuccEquiv N (some i) = i.succ := (rfl)

@[simp] theorem optionFinSuccEquiv_symm_zero (N : ℕ) :
    (optionFinSuccEquiv N).symm 0 = none := (rfl)

@[simp] theorem optionFinSuccEquiv_symm_succ (N : ℕ) (i : Fin N) :
    (optionFinSuccEquiv N).symm i.succ = some i := by simp [optionFinSuccEquiv]

/-- One-step transition of `convWordDFA` tracking seen-`none` coordinates or sink `none`. -/
def convWordStep {n : ℕ} :
    Option (Fin n → Bool) → (Fin n → Option α) → Option (Fin n → Bool)
  | none, _ => none
  | some mask, a =>
    if ((List.finRange n).all fun i ↦ (a i).isNone) ||
        ((List.finRange n).any fun i ↦ mask i && (a i).isSome) then none
    else some fun i ↦ mask i || (a i).isNone

@[simp] theorem convWordStep_none {n : ℕ} (a : Fin n → Option α) :
    convWordStep none a = none := (rfl)

@[simp] theorem convWordStep_some {n : ℕ} (mask : Fin n → Bool) (a : Fin n → Option α) :
    convWordStep (some mask) a =
      if ((List.finRange n).all fun i ↦ (a i).isNone) ||
          ((List.finRange n).any fun i ↦ mask i && (a i).isSome) then none
      else some fun i ↦ mask i || (a i).isNone := (rfl)

/-- Effective `FinDFA` with `2 ^ n + 1` states recognizing `IsConvWord`. -/
def convWordDFA (α : Type*) (n : ℕ) : FinDFA (Fin n → Option α) :=
  FinDFA.ofEquiv
    ((Equiv.optionCongr (FinDFA.boolFunEquivFin n)).trans (optionFinSuccEquiv (2 ^ n)))
    convWordStep (some fun _ ↦ false) Option.isSome

/-- Definitional unfolding of `Computability.convWordDFA`. -/
theorem convWordDFA_def (α : Type*) (n : ℕ) :
    convWordDFA α n =
      FinDFA.ofEquiv
        ((Equiv.optionCongr (FinDFA.boolFunEquivFin n)).trans (optionFinSuccEquiv (2 ^ n)))
        convWordStep (some fun _ ↦ false) Option.isSome := (rfl)

private theorem foldl_convWordStep_isSome_iff {n : ℕ} (mask : Fin n → Bool) :
    ∀ (W : List (Fin n → Option α)),
      (W.foldl convWordStep (some mask)).isSome = true ↔
        (∀ t (ht : t < W.length), W[t] ≠ fun _ ↦ none) ∧
        (∀ t (ht : t < W.length) (i : Fin n), mask i = true → W[t] i = none) ∧
        (∀ t₁ t₂ (h₁ : t₁ < W.length) (h₂ : t₂ < W.length),
          t₁ ≤ t₂ → ∀ i, W[t₁] i = none → W[t₂] i = none)
  | [] => by simp
  | a :: W => by
    simp only [List.foldl_cons, convWordStep]
    split_ifs with hbad
    · have hnone : W.foldl convWordStep none = none := by induction W <;> simp_all [convWordStep]
      rw [hnone]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro hall hmask _
      rw [Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at hbad
      rcases hbad with hallNone | ⟨i, _, hi⟩
      · exact hall 0 (Nat.zero_lt_succ _) (funext fun i ↦ Option.isNone_iff_eq_none.mp
          (hallNone i (List.mem_finRange i)))
      · rw [Bool.and_eq_true] at hi
        have h0 : a i = none := hmask 0 (Nat.zero_lt_succ _) i hi.1
        rw [h0] at hi; exact Bool.false_ne_true hi.2
    · rw [foldl_convWordStep_isSome_iff (fun i ↦ mask i || (a i).isNone) W]
      rw [Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at hbad; push Not at hbad
      obtain ⟨⟨i₀, _, hi₀⟩, hnoSome⟩ := hbad
      have ha_ne : a ≠ fun _ ↦ none := fun h ↦ by simp [h] at hi₀
      have ha_mask : ∀ i : Fin n, mask i = true → a i = none := fun i hmi ↦ by
        cases ha : a i with
        | none => rfl
        | some _ => exact False.elim (hnoSome i (List.mem_finRange i) (by simp [hmi, ha]))
      refine ⟨fun ⟨h1, h2, h3⟩ ↦
          ⟨fun t ht ↦ ?_, fun t ht i hmi ↦ ?_, fun t₁ t₂ h₁ h₂ hle i hn ↦ ?_⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨fun t ht ↦ h1 (t + 1) (Nat.succ_lt_succ ht), fun t ht i hmi ↦ ?_,
          fun t₁ t₂ h₁ h₂ hle i hn ↦ h3 (t₁ + 1) (t₂ + 1) (Nat.succ_lt_succ h₁)
            (Nat.succ_lt_succ h₂) (Nat.succ_le_succ hle) i hn⟩⟩
      · cases t with | zero => exact ha_ne | succ t' => exact h1 t' (Nat.lt_of_succ_lt_succ ht)
      · cases t with
        | zero => exact ha_mask i hmi
        | succ t' => exact h2 t' (Nat.lt_of_succ_lt_succ ht) i (by simp [hmi])
      · cases t₁ with
        | zero =>
          cases t₂ with
          | zero => exact hn
          | succ t₂' =>
            exact h2 t₂' (Nat.lt_of_succ_lt_succ h₂) i
              (Bool.or_eq_true_iff.mpr (Or.inr (Option.isNone_iff_eq_none.mpr hn)))
        | succ t₁' =>
          cases t₂ with
          | zero => omega
          | succ t₂' =>
            exact h3 t₁' t₂' (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)
              (Nat.le_of_succ_le_succ hle) i hn
      · rcases Bool.or_eq_true_iff.mp hmi with hm | han
        · exact h2 (t + 1) (Nat.succ_lt_succ ht) i hm
        · exact h3 0 (t + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ ht) (Nat.zero_le _) i
            (Option.isNone_iff_eq_none.mp han)

/-- `convWordDFA α n` accepts `W` if and only if `IsConvWord W`. -/
@[simp, grind =]
theorem evalBool_convWordDFA (n : ℕ) (W : List (Fin n → Option α)) :
    (convWordDFA α n).evalBool W = true ↔ IsConvWord W := by
  change (FinDFA.ofEquiv _ convWordStep (some fun _ ↦ false) Option.isSome).evalBool W = true ↔ _
  rw [FinDFA.evalBool_ofEquiv, foldl_convWordStep_isSome_iff]
  refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h3, fun hne ↦ ?_⟩,
    fun hW ↦ ⟨fun _ ht ↦ hW.getElem_ne_none ht, fun _ _ _ h ↦ False.elim (Bool.false_ne_true h),
      hW.mono_none⟩⟩
  rw [List.getLast_eq_getElem]
  exact h1 (W.length - 1) (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)

/-- Equivalence between `IsRegularRel R` and regularity of `padTuple '' {u | R u}`. -/
theorem isRegularRel_iff_isRegular_image_padTuple {n : ℕ} (R : (Fin n → List α) → Prop) :
    IsRegularRel R ↔ Language.IsRegular (padTuple '' {u | R u}) := by
  constructor
  · rintro ⟨M, hM⟩
    let M' := (convWordDFA α n).prodInter M
    have hacc : (M'.accepts : Set (List (Fin n → Option α))) = padTuple '' {u | R u} := by
      ext W
      simp only [FinDFA.mem_accepts_iff, FinDFA.evalBool_prodInter, Bool.and_eq_true,
        evalBool_convWordDFA, ← mem_range_padTuple_iff, Set.mem_range, M']
      exact ⟨fun ⟨⟨u, hu⟩, hw⟩ ↦ ⟨u, (hM u).mp (hu ▸ hw), hu⟩,
        fun ⟨u, hRu, hu⟩ ↦ ⟨⟨u, hu⟩, hu ▸ (hM u).mpr hRu⟩⟩
    rw [show (padTuple '' {u | R u} : Language (Fin n → Option α)) = M'.accepts from hacc.symm]
    exact M'.isRegular_accepts
  · intro hreg
    obtain ⟨Q, _, D, hD⟩ := Language.isRegular_iff.{_, 0}.mp hreg
    classical
    refine ⟨FinDFA.ofEquiv (Fintype.equivFin Q) D.step D.start (fun q ↦ decide (q ∈ D.accept)),
      fun u ↦ ?_⟩
    rw [FinDFA.evalBool_ofEquiv, decide_eq_true_eq]
    change padTuple u ∈ (D.accepts : Set (List (Fin n → Option α))) ↔ R u
    rw [hD]; exact ⟨fun ⟨v, hv, heq⟩ ↦ padTuple_injective heq ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩

/-- Pullback of an `m`-ary tuple `FinDFA` along `π : Fin m → Fin n`, stuttering on steps where
all `π`-selected coordinates are `none`. -/
def reindexCoords {m n : ℕ} (π : Fin m → Fin n)
    (M : FinDFA (Fin m → Option α)) : FinDFA (Fin n → Option α) where
  stateCount := M.stateCount
  step q a := if (List.finRange m).all fun r ↦ (a (π r)).isNone then q else M.step q (a ∘ π)
  start := M.start
  accept := M.accept

/-- Definitional unfolding of `Computability.reindexCoords`. -/
theorem reindexCoords_def {m n : ℕ} (π : Fin m → Fin n) (M : FinDFA (Fin m → Option α)) :
    reindexCoords π M =
      { stateCount := M.stateCount
        step := fun q a ↦
          if (List.finRange m).all fun r ↦ (a (π r)).isNone then q else M.step q (a ∘ π)
        start := M.start
        accept := M.accept } := (rfl)

@[simp, grind =]
theorem evalBool_reindexCoords_padTuple {m n : ℕ} (π : Fin m → Fin n)
    (M : FinDFA (Fin m → Option α)) (u : Fin n → List α) :
    (reindexCoords π M).evalBool (padTuple u) = M.evalBool (padTuple (u ∘ π)) := by
  let step' (q : Fin M.stateCount) (a : Fin n → Option α) : Fin M.stateCount :=
    if (List.finRange m).all fun r ↦ (a (π r)).isNone then q else M.step q (a ∘ π)
  suffices List.foldl step' M.start (padTuple u) = M.eval (padTuple (u ∘ π)) from
    congrArg M.accept this
  let Lπ := (padTuple (u ∘ π)).length
  have hle : Lπ ≤ (padTuple u).length := by
    simp only [Lπ, length_padTuple, Function.comp_apply]
    exact Finset.sup_le fun r _ ↦
      Finset.le_sup (f := fun j : Fin n ↦ (u j).length) (Finset.mem_univ (π r))
  rw [← List.take_append_drop Lπ (padTuple u), List.foldl_append]
  have htake : ∀ (v₁ : List (Fin n → Option α)) (v₂ : List (Fin m → Option α))
      (q : Fin M.stateCount), v₁.length = v₂.length →
      (∀ t (ht : t < v₁.length) (ht2 : t < v₂.length),
        v₁[t] ∘ π = v₂[t] ∧ v₂[t] ≠ fun _ ↦ none) →
      List.foldl step' q v₁ = M.evalFrom q v₂ := by
    intro v₁; induction v₁ with
    | nil => intro v₂ _ hlen _; cases List.length_eq_zero_iff.mp hlen.symm; rfl
    | cons a v₁ ih =>
      intro v₂ q hlen hprop; cases v₂ with
      | nil => simp at hlen
      | cons b v₂ =>
        obtain ⟨hab, hbne⟩ := hprop 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        have hall : ((List.finRange m).all fun r ↦ (a (π r)).isNone) = false :=
          Bool.eq_false_iff.mpr fun htrue ↦ hbne (hab ▸ funext fun r ↦
            Option.isNone_iff_eq_none.mp (List.all_eq_true.mp htrue r (List.mem_finRange r)))
        have hst : step' q a = M.step q b := by
          dsimp only [step']; rw [hall]; exact congrArg (M.step q) hab
        rw [List.foldl_cons, FinDFA.evalFrom_cons, hst]
        exact ih v₂ (M.step q b) (Nat.succ.inj hlen) fun t ht1 ht2 ↦
          hprop (t + 1) (Nat.succ_lt_succ ht1) (Nat.succ_lt_succ ht2)
  rw [htake _ _ M.start (by rw [List.length_take, min_eq_left hle]) fun t ht1 ht2 ↦
    ⟨by rw [List.getElem_take, getElem_padTuple, getElem_padTuple]; rfl,
     (isConvWord_padTuple (u ∘ π)).getElem_ne_none ht2⟩]
  suffices ∀ (v : List (Fin n → Option α)) (q : Fin M.stateCount),
      (∀ a ∈ v, ∀ r : Fin m, a (π r) = none) → List.foldl step' q v = q by
    refine this _ _ fun a ha r ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ha
    rw [List.length_drop] at ht; rw [List.getElem_drop, getElem_padTuple]
    have hlenr : (u (π r)).length ≤ Lπ := by
      rw [show Lπ = Finset.univ.sup fun s : Fin m ↦ (u (π s)).length from length_padTuple (u ∘ π)]
      exact Finset.le_sup (f := fun s : Fin m ↦ (u (π s)).length) (Finset.mem_univ r)
    exact List.getElem?_eq_none (by omega)
  intro v; induction v with
  | nil => intro _ _; rfl
  | cons a v ih =>
    intro q hall
    have htrue : ((List.finRange m).all fun r ↦ (a (π r)).isNone) = true :=
      List.all_eq_true.mpr fun r _ ↦ Option.isNone_iff_eq_none.mpr (hall a List.mem_cons_self r)
    simp only [List.foldl_cons, step', htrue, ↓reduceIte]
    exact ih q fun b hb r ↦ hall b (List.mem_cons_of_mem a hb) r

/-- Complement of a synchronous tuple relation `FinDFA`, restricted to convolution words. -/
def complRelDFA {n : ℕ} (M : FinDFA (Fin n → Option α)) : FinDFA (Fin n → Option α) :=
  (convWordDFA α n).sdiff M

/-- Definitional unfolding of `Computability.complRelDFA`. -/
theorem complRelDFA_def {n : ℕ} (M : FinDFA (Fin n → Option α)) :
    complRelDFA M = (convWordDFA α n).sdiff M := (rfl)

@[simp, grind =]
theorem evalBool_complRelDFA_padTuple {n : ℕ} (M : FinDFA (Fin n → Option α))
    (u : Fin n → List α) :
    (complRelDFA M).evalBool (padTuple u) = !(M.evalBool (padTuple u)) := by
  rw [complRelDFA_def, FinDFA.sdiff_def, FinDFA.evalBool_prod, ← FinDFA.evalBool_def,
    (evalBool_convWordDFA n (padTuple u)).mpr (isConvWord_padTuple u), Bool.true_and,
    FinDFA.evalBool_def]

/-- Intersection of two synchronous tuple relation `FinDFA`s on convolution words. -/
def interRelDFA {n : ℕ} (M₁ M₂ : FinDFA (Fin n → Option α)) : FinDFA (Fin n → Option α) :=
  (convWordDFA α n).prodInter (M₁.prodInter M₂)

/-- Definitional unfolding of `Computability.interRelDFA`. -/
theorem interRelDFA_def {n : ℕ} (M₁ M₂ : FinDFA (Fin n → Option α)) :
    interRelDFA M₁ M₂ = (convWordDFA α n).prodInter (M₁.prodInter M₂) := (rfl)

@[simp, grind =]
theorem evalBool_interRelDFA_padTuple {n : ℕ} (M₁ M₂ : FinDFA (Fin n → Option α))
    (u : Fin n → List α) :
    (interRelDFA M₁ M₂).evalBool (padTuple u) =
      (M₁.evalBool (padTuple u) && M₂.evalBool (padTuple u)) := by
  rw [interRelDFA_def, FinDFA.evalBool_prodInter, FinDFA.evalBool_prodInter,
    (evalBool_convWordDFA n (padTuple u)).mpr (isConvWord_padTuple u), Bool.true_and]

/-- Union of two synchronous tuple relation `FinDFA`s on convolution words. -/
def unionRelDFA {n : ℕ} (M₁ M₂ : FinDFA (Fin n → Option α)) : FinDFA (Fin n → Option α) :=
  (convWordDFA α n).prodInter (M₁.prodUnion M₂)

/-- Definitional unfolding of `Computability.unionRelDFA`. -/
theorem unionRelDFA_def {n : ℕ} (M₁ M₂ : FinDFA (Fin n → Option α)) :
    unionRelDFA M₁ M₂ = (convWordDFA α n).prodInter (M₁.prodUnion M₂) := (rfl)

@[simp, grind =]
theorem evalBool_unionRelDFA_padTuple {n : ℕ} (M₁ M₂ : FinDFA (Fin n → Option α))
    (u : Fin n → List α) :
    (unionRelDFA M₁ M₂).evalBool (padTuple u) =
      (M₁.evalBool (padTuple u) || M₂.evalBool (padTuple u)) := by
  rw [unionRelDFA_def, FinDFA.evalBool_prodInter, FinDFA.evalBool_prodUnion,
    (evalBool_convWordDFA n (padTuple u)).mpr (isConvWord_padTuple u), Bool.true_and]

/-- One-step unary-tail predecessor operator on state predicates of `M`. -/
def projTailPredStep [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (acc : Fin M.stateCount → Bool) (q : Fin M.stateCount) : Bool :=
  acc q || decide (∃ c : α, acc (M.step q (Fin.snoc (fun _ ↦ none) (some c))) = true)

/-- Definitional unfolding of `Computability.projTailPredStep`. -/
theorem projTailPredStep_def [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (acc : Fin M.stateCount → Bool) (q : Fin M.stateCount) :
    projTailPredStep M acc q =
      (acc q || decide (∃ c : α, acc (M.step q (Fin.snoc (fun _ ↦ none) (some c))) = true)) :=
  (rfl)

/-- `M.stateCount`-step unary-tail reachability predicate to `M.accept`. -/
def projCanFinish [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α)) :
    Fin M.stateCount → Bool :=
  (projTailPredStep M)^[M.stateCount] M.accept

/-- Definitional unfolding of `Computability.projCanFinish`. -/
theorem projCanFinish_def [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α)) :
    projCanFinish M = (projTailPredStep M)^[M.stateCount] M.accept := (rfl)

/-- One-step powerset transition along the first `n` coordinates of an `(n + 1)`-ary `FinDFA`. -/
def projSubsetStep [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (S : Fin M.stateCount → Bool) (a : Fin n → Option α) (q' : Fin M.stateCount) : Bool :=
  decide (∃ qb : Fin M.stateCount × Option α, S qb.1 = true ∧ M.step qb.1 (Fin.snoc a qb.2) = q')

/-- Definitional unfolding of `Computability.projSubsetStep`. -/
theorem projSubsetStep_def [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (S : Fin M.stateCount → Bool) (a : Fin n → Option α) (q' : Fin M.stateCount) :
    projSubsetStep M S a q' =
      decide (∃ qb : Fin M.stateCount × Option α,
        S qb.1 = true ∧ M.step qb.1 (Fin.snoc a qb.2) = q') := (rfl)

/-- Deterministic powerset `FinDFA` projecting out the last coordinate of an `(n + 1)`-ary
`FinDFA` over a finite alphabet `α`. -/
def projLastDFA [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α)) :
    FinDFA (Fin n → Option α) :=
  let M' := (convWordDFA α (n + 1)).prodInter M
  (convWordDFA α n).prodInter
    (FinDFA.ofEquiv (FinDFA.boolFunEquivFin M'.stateCount)
      (projSubsetStep M') (fun q ↦ q == M'.start)
      (fun S ↦ decide (∃ q : Fin M'.stateCount, S q = true ∧ projCanFinish M' q = true)))

/-- Definitional unfolding of `Computability.projLastDFA`. -/
theorem projLastDFA_def [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α)) :
    projLastDFA M =
      let M' := (convWordDFA α (n + 1)).prodInter M
      (convWordDFA α n).prodInter
        (FinDFA.ofEquiv (FinDFA.boolFunEquivFin M'.stateCount)
          (projSubsetStep M') (fun q ↦ q == M'.start)
          (fun S ↦ decide (∃ q : Fin M'.stateCount, S q = true ∧ projCanFinish M' q = true))) :=
  (rfl)

private theorem projTailPredStep_iter_iff [Fintype α] {n : ℕ}
    (M : FinDFA (Fin (n + 1) → Option α)) :
    ∀ (m : ℕ) (q : Fin M.stateCount),
      ((projTailPredStep M)^[m] M.accept) q = true ↔
        ∃ z : List α, z.length ≤ m ∧
          M.accept (M.evalFrom q (z.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) = true
  | 0, q => by
    simp only [Function.iterate_zero, id_eq, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨[], rfl, h⟩, fun ⟨z, hz, h⟩ ↦ by subst hz; exact h⟩
  | m + 1, q => by
    rw [Function.iterate_succ_apply', projTailPredStep, Bool.or_eq_true, decide_eq_true_eq]
    simp only [projTailPredStep_iter_iff M m]
    exact ⟨fun h ↦ h.elim (fun ⟨z, hz, ha⟩ ↦ ⟨z, Nat.le_succ_of_le hz, ha⟩)
        (fun ⟨c, z, hz, ha⟩ ↦ ⟨c :: z, Nat.succ_le_succ hz, ha⟩),
      fun ⟨z, hz, ha⟩ ↦ match z with
        | [] => Or.inl ⟨[], Nat.zero_le m, ha⟩
        | c :: z' => Or.inr ⟨c, z', Nat.le_of_succ_le_succ hz, ha⟩⟩

private theorem projCanFinish_iff [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (q : Fin M.stateCount) :
    projCanFinish M q = true ↔
      ∃ z : List α,
        M.accept (M.evalFrom q (z.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) = true := by
  rw [projCanFinish, projTailPredStep_iter_iff]; refine ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩, fun hex ↦ ?_⟩
  classical
  let tailEv (r : Fin M.stateCount) (y : List α) : Fin M.stateCount :=
    M.evalFrom r (y.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))
  have hexm : ∃ k : ℕ, ∃ z : List α, z.length = k ∧ M.accept (tailEv q z) = true :=
    let ⟨z, hz⟩ := hex; ⟨z.length, z, rfl, hz⟩
  let k₀ := Nat.find hexm
  obtain ⟨z₀, hlen₀, hacc₀⟩ := Nat.find_spec hexm
  by_cases hk : k₀ ≤ M.stateCount
  · exact ⟨z₀, hlen₀ ▸ hk, hacc₀⟩
  · exfalso
    let pref : Fin (M.stateCount + 1) → Fin M.stateCount := fun i ↦ tailEv q (z₀.take i.val)
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref (by simp)
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm heq.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (Fin.val_ne_of_ne hij.symm))
    let z' := z₀.take i.val ++ z₀.drop j.val
    have hev : tailEv q z' = tailEv q z₀ := by
      dsimp only [tailEv, z']; rw [List.map_append, FinDFA.evalFrom_append]
      change M.evalFrom (pref i) _ = _; rw [heq]; dsimp only [pref, tailEv]
      rw [← FinDFA.evalFrom_append, ← List.map_append, List.take_append_drop]
    have hlen' : z'.length < k₀ := by
      simp only [z', List.length_append, List.length_take, List.length_drop]; omega
    exact Nat.find_min hexm hlen' ⟨z', rfl, hev.symm ▸ hacc₀⟩

/-- Folding `projSubsetStep M` across `W` computes the exact subset of states reachable via
last-coordinate extensions `b : Fin W.length → Option α`. -/
theorem foldl_projSubsetStep_iff [Fintype α] {n : ℕ}
    (M : FinDFA (Fin (n + 1) → Option α)) (S₀ : Fin M.stateCount → Bool) :
    ∀ (W : List (Fin n → Option α)) (q' : Fin M.stateCount),
      (W.foldl (projSubsetStep M) S₀) q' = true ↔
        ∃ (q₀ : Fin M.stateCount) (b : Fin W.length → Option α),
          S₀ q₀ = true ∧
          M.evalFrom q₀ (List.ofFn fun t : Fin W.length ↦ Fin.snoc W[t.val] (b t)) = q'
  | [], q' => by
    simp only [List.foldl_nil, List.length_nil]
    exact ⟨fun h ↦ ⟨q', Fin.elim0, h, rfl⟩,
      fun ⟨q₀, _, hS, hev⟩ ↦ (by simpa using hev : q₀ = q') ▸ hS⟩
  | a :: W, q' => by
    rw [List.foldl_cons, foldl_projSubsetStep_iff M (projSubsetStep M S₀ a) W q']
    exact ⟨fun ⟨q₁, b, hq₁, hev⟩ ↦
        let ⟨⟨q₀, b₀⟩, hS₀, hst⟩ := of_decide_eq_true hq₁
        ⟨q₀, Fin.cons b₀ b, hS₀, by subst hst; rw [List.ofFn_succ]; simpa using hev⟩,
      fun ⟨q₀, b, hS₀, hev⟩ ↦ by
        rw [List.ofFn_succ] at hev
        exact ⟨M.step q₀ (Fin.snoc a (b 0)), Fin.tail b,
          decide_eq_true ⟨(q₀, b 0), hS₀, rfl⟩, by simpa [Fin.tail] using hev⟩⟩

/-- Exact specification of `projLastDFA`: on any `n`-tuple `u`, `projLastDFA M` accepts
`padTuple u` iff there exists `w : List α` such that `M` accepts `padTuple (Fin.snoc u w)`. -/
@[simp, grind =]
theorem evalBool_projLastDFA_padTuple [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (u : Fin n → List α) :
    (projLastDFA M).evalBool (padTuple u) = true ↔
      ∃ w : List α, M.evalBool (padTuple (Fin.snoc u w)) = true := by
  let M' := (convWordDFA α (n + 1)).prodInter M
  have hv : (convWordDFA α n).evalBool (padTuple u) = true :=
    (evalBool_convWordDFA n (padTuple u)).mpr (isConvWord_padTuple u)
  change ((convWordDFA α n).prodInter _).evalBool (padTuple u) = true ↔ _
  rw [FinDFA.evalBool_prodInter, hv, Bool.true_and, FinDFA.evalBool_ofEquiv, decide_eq_true_eq]
  simp only [foldl_projSubsetStep_iff, beq_iff_eq, projCanFinish_iff]
  have hM'valid : ∀ W, M'.evalBool W = true → IsConvWord W := fun W hW ↦ by
    rw [FinDFA.evalBool_prodInter, Bool.and_eq_true, evalBool_convWordDFA] at hW; exact hW.1
  let hequiv := convSnocEquiv u hM'valid
  have hM'_snoc : ∀ w : List α, M'.evalBool (padTuple (Fin.snoc u w)) = true ↔
      M.evalBool (padTuple (Fin.snoc u w)) = true := fun w ↦ by
    rw [FinDFA.evalBool_prodInter,
      (evalBool_convWordDFA (n + 1) _).mpr (isConvWord_padTuple _), Bool.true_and]
  constructor
  · rintro ⟨q, ⟨q₀, b, hq₀, hev⟩, ⟨z, hz⟩⟩
    subst hq₀; subst hev
    have hacc : M'.evalBool (convSnocWord u b z) = true := by
      rw [FinDFA.evalBool_def, convSnocWord_def, FinDFA.eval_append]; exact hz
    exact ⟨(hequiv.symm ⟨(b, z), hacc⟩).1, (hM'_snoc _).mp (hequiv.symm ⟨(b, z), hacc⟩).2⟩
  · rintro ⟨w, hw⟩
    let bz := hequiv ⟨w, (hM'_snoc w).mpr hw⟩
    have hacc : M'.evalBool (convSnocWord u bz.1.1 bz.1.2) = true := bz.2
    rw [FinDFA.evalBool_def, convSnocWord_def, FinDFA.eval_append] at hacc
    exact ⟨_, ⟨M'.start, bz.1.1, rfl, rfl⟩, ⟨bz.1.2, hacc⟩⟩

end Computability

end RelDFA

section AutomaticPresentation

namespace Computability

/-- Finite-automaton code for a relational presentation of a binary graph over `Fin k`. -/
structure AutomaticPresentationCode (k : ℕ) where
  /-- Domain recognizer over `Fin k`. -/
  domainDFA : FinDFA (Fin k)
  /-- Equivalence-relation recognizer on `padPair u v`. -/
  eqDFA : FinDFA (Option (Fin k) × Option (Fin k))
  /-- Adjacency recognizer on `padPair u v`. -/
  adjDFA : FinDFA (Option (Fin k) × Option (Fin k))

/-- Canonical computable numbering of `Option (Fin k) × Option (Fin k)`. -/
def pairOptionFinEquiv (k : ℕ) : Option (Fin k) × Option (Fin k) ≃ Fin ((k + 1) * (k + 1)) :=
  ((optionFinSuccEquiv k).prodCongr (optionFinSuccEquiv k)).trans finProdFinEquiv

/-- Definitional unfolding of `Computability.pairOptionFinEquiv`. -/
theorem pairOptionFinEquiv_def (k : ℕ) :
    pairOptionFinEquiv k =
      ((optionFinSuccEquiv k).prodCongr (optionFinSuccEquiv k)).trans finProdFinEquiv := (rfl)

/-- Raw tuple-table validity predicate for bundled `Σ k, AutomaticPresentationCode k`. -/
def IsPresentationTableCode
    (x : ℕ × (ℕ × List (List ℕ) × ℕ × List Bool) ×
      (ℕ × List (List ℕ) × ℕ × List Bool) × (ℕ × List (List ℕ) × ℕ × List Bool)) : Prop :=
  FinDFA.IsTableCode x.1 x.2.1 ∧
    FinDFA.IsTableCode ((x.1 + 1) * (x.1 + 1)) x.2.2.1 ∧
    FinDFA.IsTableCode ((x.1 + 1) * (x.1 + 1)) x.2.2.2

/-- Definitional unfolding of `Computability.IsPresentationTableCode`. -/
theorem isPresentationTableCode_def (x) :
    IsPresentationTableCode x =
      (FinDFA.IsTableCode x.1 x.2.1 ∧
        FinDFA.IsTableCode ((x.1 + 1) * (x.1 + 1)) x.2.2.1 ∧
        FinDFA.IsTableCode ((x.1 + 1) * (x.1 + 1)) x.2.2.2) := (rfl)

/-- Decidability of `IsPresentationTableCode`. -/
instance instDecidablePredIsPresentationTableCode : DecidablePred IsPresentationTableCode :=
  fun x ↦ inferInstanceAs (Decidable
    (FinDFA.IsTableCode x.1 x.2.1 ∧
      FinDFA.IsTableCode ((x.1 + 1) * (x.1 + 1)) x.2.2.1 ∧
      FinDFA.IsTableCode ((x.1 + 1) * (x.1 + 1)) x.2.2.2))

/-- `IsPresentationTableCode` is primitive recursive. -/
theorem primrecPred_isPresentationTableCode : PrimrecPred IsPresentationTableCode := by
  let T := ℕ × List (List ℕ) × ℕ × List Bool
  have hsnd : Primrec fun x : ℕ × T × T × T ↦ x.2 := Primrec.snd
  have hsnd2 : Primrec fun x : ℕ × T × T × T ↦ x.2.2 := Primrec.snd.comp hsnd
  have hk1 : Primrec fun x : ℕ × T × T × T ↦ (x.1 + 1) * (x.1 + 1) :=
    Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) (Primrec.succ.comp Primrec.fst)
  have h1 := FinDFA.primrecRel_isTableCode.comp Primrec.fst (Primrec.fst.comp hsnd)
  have h2 := FinDFA.primrecRel_isTableCode.comp hk1 (Primrec.fst.comp hsnd2)
  have h3 := FinDFA.primrecRel_isTableCode.comp hk1 (Primrec.snd.comp hsnd2)
  exact (h1.and (h2.and h3)).of_eq fun _ ↦ Iff.rfl

/-- Computable table equivalence for `AutomaticPresentationCode k`. -/
def equivPresentationTable (k : ℕ) :
    AutomaticPresentationCode k ≃
      { p // FinDFA.IsTableCode k p } ×
        { p // FinDFA.IsTableCode ((k + 1) * (k + 1)) p } ×
        { p // FinDFA.IsTableCode ((k + 1) * (k + 1)) p } where
  toFun P :=
    (FinDFA.equivTableCodeOfEquiv (Equiv.refl (Fin k)) P.domainDFA,
     FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv k) P.eqDFA,
     FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv k) P.adjDFA)
  invFun t :=
    ⟨(FinDFA.equivTableCodeOfEquiv (Equiv.refl (Fin k))).symm t.1,
     (FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv k)).symm t.2.1,
     (FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv k)).symm t.2.2⟩
  left_inv P := by cases P; simp
  right_inv := by rintro ⟨t₁, t₂, t₃⟩; simp

/-- `Primcodable` instance on `AutomaticPresentationCode k`. -/
instance instPrimcodableAutomaticPresentationCode (k : ℕ) :
    Primcodable (AutomaticPresentationCode k) :=
  Primcodable.ofEquiv
    ({ p // FinDFA.IsTableCode k p } ×
      { p // FinDFA.IsTableCode ((k + 1) * (k + 1)) p } ×
      { p // FinDFA.IsTableCode ((k + 1) * (k + 1)) p })
    (equivPresentationTable k)

/-- Computable equivalence between bundled `Σ k, AutomaticPresentationCode k` and validated
raw table codes. -/
def equivSigmaPresentationTable :
    (Σ k : ℕ, AutomaticPresentationCode k) ≃ { x // IsPresentationTableCode x } where
  toFun s :=
    let t := equivPresentationTable s.1 s.2
    ⟨(s.1, t.1.1, t.2.1.1, t.2.2.1), t.1.2, t.2.1.2, t.2.2.2⟩
  invFun c :=
    ⟨c.1.1, (equivPresentationTable c.1.1).symm
      (⟨c.1.2.1, c.2.1⟩, ⟨c.1.2.2.1, c.2.2.1⟩, ⟨c.1.2.2.2, c.2.2.2⟩)⟩
  left_inv := by rintro ⟨k, P⟩; simp
  right_inv := by rintro ⟨⟨k, t₁, t₂, t₃⟩, h₁, h₂, h₃⟩; simp

@[simp]
theorem equivSigmaPresentationTable_val (s : Σ k : ℕ, AutomaticPresentationCode k) :
    (equivSigmaPresentationTable s).1 =
      (s.1,
        (FinDFA.equivTableCodeOfEquiv (Equiv.refl (Fin s.1)) s.2.domainDFA).1,
        (FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv s.1) s.2.eqDFA).1,
        (FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv s.1) s.2.adjDFA).1) := (rfl)

/-- `Primcodable` instance on bundled `Σ k, AutomaticPresentationCode k`. -/
instance instPrimcodableSigmaAutomaticPresentationCode :
    Primcodable (Σ k : ℕ, AutomaticPresentationCode k) :=
  @Primcodable.ofEquiv { x // IsPresentationTableCode x } (Σ k : ℕ, AutomaticPresentationCode k)
    (Primcodable.subtype primrecPred_isPresentationTableCode) equivSigmaPresentationTable

/-- Extracting the validated raw table code from a bundled `AutomaticPresentationCode` is
primitive recursive. -/
theorem primrec_equivSigmaPresentationTable_val :
    Primrec fun s : Σ k : ℕ, AutomaticPresentationCode k ↦
      (equivSigmaPresentationTable s).1 := by
  let : Primcodable { x // IsPresentationTableCode x } :=
    Primcodable.subtype primrecPred_isPresentationTableCode
  exact Primrec.subtype_val.comp (Primrec.of_equiv (e := equivSigmaPresentationTable))

/-- An automatic presentation of a `SimpleGraph V` over `Fin k` consists of a surjection `h`
from `L(P.domainDFA)` onto `V` whose equality and adjacency fibers are recognized on `padPair`
by `P.eqDFA` and `P.adjDFA`. -/
structure IsAutomaticPresentation {V : Type u} (G : SimpleGraph V) {k : ℕ}
    (P : AutomaticPresentationCode k)
    (h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V) : Prop where
  /-- Every vertex of `V` has at least one representing word in `P.domainDFA`. -/
  surjective : Function.Surjective h
  /-- `P.eqDFA` accepts `padPair u v` iff `u, v ∈ L(P.domainDFA)` represent the same vertex. -/
  eq_iff : ∀ u v : List (Fin k),
    P.eqDFA.evalBool (padPair u v) = true ↔
      ∃ (hu : P.domainDFA.evalBool u = true) (hv : P.domainDFA.evalBool v = true),
        h ⟨u, hu⟩ = h ⟨v, hv⟩
  /-- `P.adjDFA` accepts `padPair u v` iff `u, v ∈ L(P.domainDFA)` represent adjacent vertices. -/
  adj_iff : ∀ u v : List (Fin k),
    P.adjDFA.evalBool (padPair u v) = true ↔
      ∃ (hu : P.domainDFA.evalBool u = true) (hv : P.domainDFA.evalBool v = true),
        G.Adj (h ⟨u, hu⟩) (h ⟨v, hv⟩)

/-- A simple graph `G : SimpleGraph V` is automatic if it admits an automatic presentation. -/
def IsAutomaticGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (P : AutomaticPresentationCode k)
    (h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V), IsAutomaticPresentation G P h

/-- Definitional unfolding of `Computability.IsAutomaticGraph`. -/
theorem isAutomaticGraph_def {V : Type u} (G : SimpleGraph V) :
    IsAutomaticGraph G = ∃ (k : ℕ) (P : AutomaticPresentationCode k)
      (h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V),
      IsAutomaticPresentation G P h := (rfl)

@[simp, grind =]
theorem isAutomaticGraph_iff {V : Type u} (G : SimpleGraph V) :
    IsAutomaticGraph G ↔ ∃ (k : ℕ) (P : AutomaticPresentationCode k)
      (h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V),
      IsAutomaticPresentation G P h := Iff.rfl

/-- Transition function of the 5-state length-lexicographic comparator `llexLtDFA`. -/
def llexStep (k : ℕ) (q : Fin 5) (ab : Option (Fin k) × Option (Fin k)) : Fin 5 :=
  match q.val, ab with
  | 0, (some a, some b) => if a < b then 1 else if a = b then 0 else 2
  | 0, (none, some _) | 1, (none, some _) | 2, (none, some _) | 3, (none, some _) => 3
  | 1, (some _, some _) => 1
  | 2, (some _, some _) => 2
  | _, _ => 4

/-- Definitional unfolding of `Computability.llexStep`. -/
theorem llexStep_def (k : ℕ) (q : Fin 5) (ab : Option (Fin k) × Option (Fin k)) :
    llexStep k q ab =
      match q.val, ab with
      | 0, (some a, some b) => if a < b then 1 else if a = b then 0 else 2
      | 0, (none, some _) | 1, (none, some _) | 2, (none, some _) | 3, (none, some _) => 3
      | 1, (some _, some _) => 1
      | 2, (some _, some _) => 2
      | _, _ => 4 := (rfl)

/-- Explicit 5-state `FinDFA` recognizing strict length-lexicographic order on `padPair u v`. -/
def llexLtDFA (k : ℕ) : FinDFA (Option (Fin k) × Option (Fin k)) :=
  ⟨5, llexStep k, 0, fun q ↦ q == 1 || q == 3⟩

/-- Definitional unfolding of `Computability.llexLtDFA`. -/
theorem llexLtDFA_def (k : ℕ) :
    llexLtDFA k = ⟨5, llexStep k, 0, fun q ↦ q == 1 || q == 3⟩ := (rfl)

private theorem llexStep_three {k : ℕ} : ∀ v : List (Fin k),
    ((List.foldl (llexStep k) 3 (padPair [] v)) == 1 ||
      (List.foldl (llexStep k) 3 (padPair [] v)) == 3) = true
  | [] => rfl
  | b :: v => by
    rw [padPair_nil_cons, List.foldl_cons, show llexStep k 3 (none, some b) = 3 from rfl]
    exact llexStep_three v

private theorem llexStep_four {k : ℕ} : ∀ w : List (Option (Fin k) × Option (Fin k)),
    ((List.foldl (llexStep k) 4 w) == 1 || (List.foldl (llexStep k) 4 w) == 3) = false
  | [] => rfl
  | ab :: w => by
    have h4 : llexStep k 4 ab = 4 := by rcases ab with ⟨_ | _, _ | _⟩ <;> rfl
    rw [List.foldl_cons, h4]; exact llexStep_four w

private theorem llexStep_one {k : ℕ} : ∀ u v : List (Fin k),
    ((List.foldl (llexStep k) 1 (padPair u v)) == 1 ||
      (List.foldl (llexStep k) 1 (padPair u v)) == 3) = true ↔ u.length ≤ v.length
  | [], [] => by simp
  | [], b :: v => by
    rw [padPair_nil_cons, List.foldl_cons, show llexStep k 1 (none, some b) = 3 from rfl]
    simp [llexStep_three v]
  | a :: u, [] => by
    rw [padPair_cons_nil, List.foldl_cons, show llexStep k 1 (some a, none) = 4 from rfl]
    simp [llexStep_four]
  | a :: u, b :: v => by
    rw [padPair_cons_cons, List.foldl_cons, show llexStep k 1 (some a, some b) = 1 from rfl]
    simp [llexStep_one u v]

private theorem llexStep_two {k : ℕ} : ∀ u v : List (Fin k),
    ((List.foldl (llexStep k) 2 (padPair u v)) == 1 ||
      (List.foldl (llexStep k) 2 (padPair u v)) == 3) = true ↔ u.length < v.length
  | [], [] => by simp
  | [], b :: v => by
    rw [padPair_nil_cons, List.foldl_cons, show llexStep k 2 (none, some b) = 3 from rfl]
    simp [llexStep_three v]
  | a :: u, [] => by
    rw [padPair_cons_nil, List.foldl_cons, show llexStep k 2 (some a, none) = 4 from rfl]
    simp [llexStep_four]
  | a :: u, b :: v => by
    rw [padPair_cons_cons, List.foldl_cons, show llexStep k 2 (some a, some b) = 2 from rfl]
    simp [llexStep_two u v]

/-- `llexLtDFA k` accepts `padPair u v` iff `u` strictly precedes `v` length-lexicographically. -/
@[simp, grind =]
theorem evalBool_llexLtDFA (k : ℕ) (u v : List (Fin k)) :
    (llexLtDFA k).evalBool (padPair u v) = true ↔
      u.length < v.length ∨ (u.length = v.length ∧ u < v) := by
  change ((List.foldl (llexStep k) 0 (padPair u v)) == 1 ||
    (List.foldl (llexStep k) 0 (padPair u v)) == 3) = true ↔ _
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [padPair_nil_cons, List.foldl_cons, show llexStep k 0 (none, some b) = 3 from rfl]
      simp [llexStep_three v]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [padPair_cons_nil, List.foldl_cons, show llexStep k 0 (some a, none) = 4 from rfl]
      simp [llexStep_four]
    | cons b v =>
      have hs : llexStep k 0 (some a, some b) =
          if a < b then 1 else if a = b then 0 else 2 := rfl
      rw [padPair_cons_cons, List.foldl_cons, hs]
      simp only [List.length_cons, Nat.succ_lt_succ_iff, Nat.succ.injEq]
      split_ifs with hab heq
      · rw [llexStep_one]; simp [show a :: u < b :: v from List.Lex.rel hab, Nat.le_iff_lt_or_eq]
      · subst heq; rw [ih v]
        have hlex : (a :: u < a :: v) ↔ u < v :=
          ⟨fun h ↦ by
            cases h with
            | rel hlt => exact False.elim (lt_irrefl a hlt)
            | cons h' => exact h',
           List.Lex.cons⟩
        rw [hlex]
      · rw [llexStep_two]
        have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm heq)
        have hnlex : ¬ (a :: u < b :: v) := fun h ↦ by
          cases h with | rel hlt => exact asymm hba hlt | cons _ => exact heq rfl
        simp [hnlex]

/-- Canonical section `FinDFA` accepting the length-lexicographically least representative of each
`P.eqDFA`-equivalence class inside `L(P.domainDFA)`. -/
def canonicalDomainDFA {k : ℕ} (P : AutomaticPresentationCode k) : FinDFA (Fin k) :=
  P.domainDFA.sdiff
    ((projLastDFA ((P.eqDFA.prodInter (llexLtDFA k)).comap
      fun f : Fin 2 → Option (Fin k) ↦ (f 1, f 0))).comap fun c _ ↦ some c)

/-- Definitional unfolding of `Computability.canonicalDomainDFA`. -/
theorem canonicalDomainDFA_def {k : ℕ} (P : AutomaticPresentationCode k) :
    canonicalDomainDFA P =
      P.domainDFA.sdiff
        ((projLastDFA ((P.eqDFA.prodInter (llexLtDFA k)).comap
          fun f : Fin 2 → Option (Fin k) ↦ (f 1, f 0))).comap fun c _ ↦ some c) := (rfl)

@[simp, grind =]
theorem evalBool_canonicalDomainDFA {k : ℕ} (P : AutomaticPresentationCode k) (v : List (Fin k)) :
    (canonicalDomainDFA P).evalBool v = true ↔
      P.domainDFA.evalBool v = true ∧
        ¬ ∃ u : List (Fin k),
            P.eqDFA.evalBool (padPair u v) = true ∧
              (llexLtDFA k).evalBool (padPair u v) = true := by
  rw [canonicalDomainDFA_def, ← FinDFA.mem_accepts_iff, FinDFA.accepts_sdiff, Language.mem_sub,
    FinDFA.mem_accepts_iff, FinDFA.mem_accepts_iff, FinDFA.evalBool_comap, ← padTuple_fin_one v,
    evalBool_projLastDFA_padTuple]
  refine and_congr_right' (not_congr (exists_congr fun u ↦ ?_))
  have hsnoc : Fin.snoc (![v] : Fin 1 → List (Fin k)) u = ![v, u] :=
    funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ nomatch k) j) i
  have hmap : (padTuple ![v, u]).map (fun f : Fin 2 → Option (Fin k) ↦ (f 1, f 0)) =
      padPair u v := by
    rw [padTuple_fin_two, List.map_map]
    exact List.ext_getElem (by simp [max_comm]) fun t _ _ ↦ by simp
  rw [hsnoc, FinDFA.evalBool_comap, hmap, FinDFA.evalBool_prodInter, Bool.and_eq_true]

/-- Every canonical representative belongs to `L(P.domainDFA)`. -/
theorem evalBool_domainDFA_of_canonicalDomainDFA {k : ℕ} {P : AutomaticPresentationCode k}
    {w : List (Fin k)} (hw : (canonicalDomainDFA P).evalBool w = true) :
    P.domainDFA.evalBool w = true := ((evalBool_canonicalDomainDFA P w).mp hw).1

private theorem exists_llex_min {k : ℕ} {S : Set (List (Fin k))} (hne : S.Nonempty) :
    ∃ u₀ ∈ S, ∀ u ∈ S, ¬ (u.length < u₀.length ∨ (u.length = u₀.length ∧ u < u₀)) := by
  classical
  have hexLen : ∃ m : ℕ, ∃ u ∈ S, u.length = m := let ⟨v, hv⟩ := hne; ⟨v.length, v, hv, rfl⟩
  let L₀ := Nat.find hexLen
  obtain ⟨v₀, hv₀S, hv₀L⟩ := Nat.find_spec hexLen
  have hfin : {u : List (Fin k) | u ∈ S ∧ u.length = L₀}.Finite :=
    Set.Finite.of_injOn (Set.mapsTo_univ (fun u : List (Fin k) ↦ fun t : Fin L₀ ↦ u[t.val]?) _)
      (fun u₁ hu₁ u₂ hu₂ hfn ↦ List.ext_getElem (hu₁.2.trans hu₂.2.symm) fun t ht1 ht2 ↦ by
        simpa [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] using
          congrFun hfn ⟨t, hu₁.2 ▸ ht1⟩) Set.finite_univ
  let F := hfin.toFinset
  have hFne : F.Nonempty := ⟨v₀, hfin.mem_toFinset.mpr ⟨hv₀S, hv₀L⟩⟩
  let u₀ := F.min' hFne
  have hu₀ : u₀ ∈ S ∧ u₀.length = L₀ := hfin.mem_toFinset.mp (Finset.min'_mem F hFne)
  refine ⟨u₀, hu₀.1, fun u huS hlt ↦ ?_⟩
  rcases hlt with hlen | ⟨hlen, hlex⟩
  · exact Nat.find_min hexLen (lt_of_lt_of_eq hlen hu₀.2) ⟨u, huS, rfl⟩
  · exact not_lt_of_ge (Finset.min'_le F u (hfin.mem_toFinset.mpr ⟨huS, hlen.trans hu₀.2⟩)) hlex

/-- Restricting `h` to `L(canonicalDomainDFA P)` yields a canonical bijection onto `V`. -/
noncomputable def canonicalEquiv {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {P : AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : IsAutomaticPresentation G P h) :
    {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true} ≃ V :=
  Equiv.ofBijective (fun w ↦ h ⟨w.1, evalBool_domainDFA_of_canonicalDomainDFA w.2⟩)
    ⟨fun w₁ w₂ heq ↦ by
      apply Subtype.ext
      have hw₁ := (evalBool_canonicalDomainDFA P w₁.1).mp w₁.2
      have hw₂ := (evalBool_canonicalDomainDFA P w₂.1).mp w₂.2
      have heq12 := (hP.eq_iff w₁.1 w₂.1).mpr ⟨hw₁.1, hw₂.1, heq⟩
      have heq21 := (hP.eq_iff w₂.1 w₁.1).mpr ⟨hw₂.1, hw₁.1, heq.symm⟩
      rcases lt_trichotomy w₁.1.length w₂.1.length with hlt | hlen | hgt
      · exact False.elim (hw₂.2 ⟨w₁.1, heq12, (evalBool_llexLtDFA k _ _).mpr (Or.inl hlt)⟩)
      · rcases lt_trichotomy w₁.1 w₂.1 with hlex | h | hlex'
        · exact False.elim (hw₂.2 ⟨w₁.1, heq12,
            (evalBool_llexLtDFA k _ _).mpr (Or.inr ⟨hlen, hlex⟩)⟩)
        · exact h
        · exact False.elim (hw₁.2 ⟨w₂.1, heq21,
            (evalBool_llexLtDFA k _ _).mpr (Or.inr ⟨hlen.symm, hlex'⟩)⟩)
      · exact False.elim (hw₁.2 ⟨w₂.1, heq21, (evalBool_llexLtDFA k _ _).mpr (Or.inl hgt)⟩),
     fun x ↦ by
      obtain ⟨⟨v, hv⟩, rfl⟩ := hP.surjective x
      obtain ⟨u₀, ⟨hu₀, hxu₀⟩, hmin⟩ := exists_llex_min
        (S := {u | ∃ hu : P.domainDFA.evalBool u = true, h ⟨u, hu⟩ = h ⟨v, hv⟩}) ⟨v, hv, rfl⟩
      refine ⟨⟨u₀, (evalBool_canonicalDomainDFA P u₀).mpr ⟨hu₀, fun ⟨u, heq, hlt⟩ ↦ ?_⟩⟩, hxu₀⟩
      obtain ⟨hu, _, huv⟩ := (hP.eq_iff u u₀).mp heq
      exact hmin u ⟨hu, huv.trans hxu₀⟩ ((evalBool_llexLtDFA k u u₀).mp hlt)⟩

@[simp, grind =]
theorem canonicalEquiv_apply {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {P : AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : IsAutomaticPresentation G P h)
    (w : {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true}) :
    canonicalEquiv hP w = h ⟨w.1, evalBool_domainDFA_of_canonicalDomainDFA w.2⟩ := (rfl)

/-- On canonical representatives, `P.eqDFA` agrees with literal equality `w₁ = w₂`. -/
theorem eqDFA_evalBool_padPair_canonical_iff {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {P : AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : IsAutomaticPresentation G P h)
    (w₁ w₂ : {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true}) :
    P.eqDFA.evalBool (padPair w₁.1 w₂.1) = true ↔ w₁ = w₂ := by
  rw [hP.eq_iff, ← (canonicalEquiv hP).injective.eq_iff]
  exact ⟨fun ⟨_, _, heq⟩ ↦ heq, fun heq ↦
    ⟨evalBool_domainDFA_of_canonicalDomainDFA w₁.2,
     evalBool_domainDFA_of_canonicalDomainDFA w₂.2, heq⟩⟩

/-- On canonical representatives, `P.adjDFA` agrees with adjacency under `canonicalEquiv`. -/
theorem adj_canonicalEquiv_iff {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {P : AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : IsAutomaticPresentation G P h)
    (w₁ w₂ : {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true}) :
    G.Adj (canonicalEquiv hP w₁) (canonicalEquiv hP w₂) ↔
      P.adjDFA.evalBool (padPair w₁.1 w₂.1) = true := by
  rw [hP.adj_iff]
  exact ⟨fun hadj ↦ ⟨evalBool_domainDFA_of_canonicalDomainDFA w₁.2,
      evalBool_domainDFA_of_canonicalDomainDFA w₂.2, hadj⟩, fun ⟨_, _, hadj⟩ ↦ hadj⟩

/-- The infinite one-way ray graph on `ℕ` with edges `{m, n}` for `|m - n| = 1`. -/
def natRayGraph : SimpleGraph ℕ where
  Adj m n := m + 1 = n ∨ n + 1 = m
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp, grind =]
theorem natRayGraph_adj_iff (m n : ℕ) : natRayGraph.Adj m n ↔ m + 1 = n ∨ n + 1 = m := Iff.rfl

private def natRayEqStep (q : Fin 2) (ab : Option (Fin 1) × Option (Fin 1)) : Fin 2 :=
  match q.val, ab with | 0, (some _, some _) => 0 | _, _ => 1

private def natRayAdjStep (q : Fin 3) (ab : Option (Fin 1) × Option (Fin 1)) : Fin 3 :=
  match q.val, ab with
  | 0, (some _, some _) => 0
  | 0, (none, some _) | 0, (some _, none) => 1
  | _, _ => 2

/-- Unary `AutomaticPresentationCode 1` for `natRayGraph` via `w ↦ w.length`. -/
def natRayPresentationCode : AutomaticPresentationCode 1 where
  domainDFA := ⟨1, fun q _ ↦ q, 0, fun _ ↦ true⟩
  eqDFA := ⟨2, natRayEqStep, 0, fun q ↦ q == 0⟩
  adjDFA := ⟨3, natRayAdjStep, 0, fun q ↦ q == 1⟩

private theorem natRayEq_one : ∀ w, List.foldl natRayEqStep 1 w = 1
  | [] => rfl
  | ab :: w => by
    rcases ab with ⟨_ | _, _ | _⟩ <;> exact natRayEq_one w

private theorem natRayEq_spec : ∀ u v : List (Fin 1),
    (List.foldl natRayEqStep 0 (padPair u v) == 0) = true ↔ u.length = v.length
  | [], [] => by simp
  | [], b :: v => by simp [natRayEqStep, natRayEq_one]
  | a :: u, [] => by simp [natRayEqStep, natRayEq_one]
  | a :: u, b :: v => by simp [natRayEqStep, natRayEq_spec u v]

private theorem natRayAdj_two : ∀ w, List.foldl natRayAdjStep 2 w = 2
  | [] => rfl
  | ab :: w => by
    rcases ab with ⟨_ | _, _ | _⟩ <;> exact natRayAdj_two w

private theorem natRayAdj_spec : ∀ u v : List (Fin 1),
    (List.foldl natRayAdjStep 0 (padPair u v) == 1) = true ↔
      u.length + 1 = v.length ∨ v.length + 1 = u.length
  | [], [] => by simp
  | [], [b] => by simp [natRayAdjStep]
  | [a], [] => by simp [natRayAdjStep]
  | [], b₁ :: b₂ :: v => by simp [natRayAdjStep, natRayAdj_two]
  | a₁ :: a₂ :: u, [] => by simp [natRayAdjStep, natRayAdj_two]
  | a :: u, b :: v => by simp [natRayAdjStep, natRayAdj_spec u v]

/-- Unary word length furnishes a valid automatic presentation of `natRayGraph`. -/
theorem isAutomaticPresentation_natRayGraph :
    IsAutomaticPresentation natRayGraph natRayPresentationCode (fun w ↦ w.1.length) where
  surjective n := ⟨⟨List.replicate n 0, rfl⟩, List.length_replicate⟩
  eq_iff u v := by
    have hdom : ∀ w, natRayPresentationCode.domainDFA.evalBool w = true := fun _ ↦ rfl
    change (List.foldl natRayEqStep 0 (padPair u v) == 0) = true ↔ _; simp [hdom, natRayEq_spec u v]
  adj_iff u v := by
    have hdom : ∀ w, natRayPresentationCode.domainDFA.evalBool w = true := fun _ ↦ rfl
    change (List.foldl natRayAdjStep 0 (padPair u v) == 1) = true ↔ _
    simp [hdom, natRayAdj_spec u v]

/-- The infinite ray graph `natRayGraph` on `ℕ` is an automatic graph. -/
theorem isAutomaticGraph_natRayGraph : IsAutomaticGraph natRayGraph :=
  ⟨1, natRayPresentationCode, _, isAutomaticPresentation_natRayGraph⟩

end Computability

end AutomaticPresentation
