module

public import PaperLib.Combinatorics.PermutationPattern.FerrersWilf
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Combinatorics.Young.YoungDiagram
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.RobinsonSchensted

import PaperLib.Combinatorics.Plactic.Greene
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Combinatorics.Young.LongestSubsequence
import TauCeti.Combinatorics.Young.Schensted.Shape

/-!
# Fomin Growth Diagrams and Longest Decreasing Subsequences

This module develops **Fomin growth diagrams** on `YoungDiagram`, longest strictly decreasing
subsequences, and Ferrers-board boundary predicates:

1. **Longest strictly decreasing subsequence (`List.lds`)**: extremal characterizations, recurrence,
   and `List.lds_eq_length_robinsonSchensted_fst` equating `w.lds` with
   `(TauCeti.robinsonSchensted w).1.length` via `Plactic.greeneInc_eq_sum_rowLen`.
2. **Fomin's forward and backward local rules (`YoungDiagram.fominForward`,
   `YoungDiagram.fominBackward`)**: containment, cardinality conservation, and exact mutual-inverse
   theorems on valid local squares.
3. **Growth diagrams (`Equiv.Perm.growthDiagram`)**: monotonicity, cell counts, boundary conditions,
   forward local rule (`Equiv.Perm.growthDiagram_succ_succ`), Ferrers-board vertex predicates
   (`Equiv.Perm.IsBoardVertex`, `Equiv.Perm.IsNEBoundaryVertex`), and northeast boundary extension
   (`Equiv.Perm.exists_isNEBoundaryVertex_ge`), plus concrete local-rule and `Fin 3` witnesses.

## References

* S. Fomin, *Schensted algorithms for dual graded graphs*, J. Algebraic Combin. 4 (1995), 5–45.
* C. Krattenthaler, *Growth diagrams, increasing and decreasing chains in fillings of Ferrers
  shapes, and a new proof of a theorem of Backelin, West, and Xin*, Adv. in Appl. Math. 37
  (2006), 404–431.
* W. Y. C. Chen, E. Y. P. Deng, R. R. X. Du, R. P. Stanley, and C. H. Yan, *Crossings and
  nestings of matchings and partitions*, Trans. Amer. Math. Soc. 359 (2007), 1555–1575.
-/

public section

/-! ### 1. Longest Strictly Decreasing Subsequence (`List.lds`) -/

namespace List

private lemma exists_strictMono_of_sublist {α : Type*} :
    ∀ {s w : List α}, s <+ w →
      ∃ f : Fin s.length → Fin w.length, StrictMono f ∧ ∀ k, w[(f k).1] = s[k.1]
  | _, _, .slnil => ⟨Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  | _, _ :: _, .cons _ h => by
    obtain ⟨f, hf, hval⟩ := exists_strictMono_of_sublist h
    exact ⟨fun k ↦ (f k).succ, fun _ _ hk ↦ Fin.succ_lt_succ_iff.mpr (hf hk),
      fun k ↦ by simpa using hval k⟩
  | _ :: _, _ :: _, .cons_cons _ h => by
    obtain ⟨f, hf, hval⟩ := exists_strictMono_of_sublist h
    refine ⟨Fin.cases 0 (fun k ↦ (f k).succ), Fin.cases
      (Fin.cases (fun hk ↦ absurd hk (lt_irrefl _)) fun _ _ ↦ Fin.succ_pos _)
      (fun _ ↦ Fin.cases (fun hk ↦ absurd hk (Fin.not_lt_zero _))
        fun _ hk ↦ Fin.succ_lt_succ_iff.mpr (hf (Fin.succ_lt_succ_iff.mp hk))),
      Fin.cases rfl fun j ↦ by simpa using hval j⟩

private lemma sublist_map_of_finset {α : Type*} {w : List α} (S : Finset (Fin w.length)) :
    (S.sort (· ≤ ·)).map (fun i ↦ w[i.1]) <+ w := by
  have hsub : S.sort (· ≤ ·) <+ finRange w.length :=
    sublist_of_subperm_of_sortedLE
      ((Finset.sort_nodup S (· ≤ ·)).subperm fun x _ ↦ mem_finRange x)
      (Finset.sortedLT_sort S).sortedLE (sortedLT_finRange w.length).sortedLE
  have hmap := hsub.map (fun i : Fin w.length ↦ w[i.1])
  rwa [← List.ofFn_eq_map, ofFn_getElem] at hmap

private lemma sublist_filter_of_forall {α : Type*} {s w : List α} (p : α → Bool) (hs : s <+ w)
    (hp : ∀ x ∈ s, p x = true) : s <+ w.filter p := by
  induction hs with
  | slnil => simp
  | cons a _ ih => rw [filter_cons]; split_ifs <;> [exact .cons a (ih hp); exact ih hp]
  | cons_cons a _ ih =>
    rw [filter_cons, hp a mem_cons_self]
    exact .cons_cons a (ih fun x hx ↦ hp x (mem_cons_of_mem a hx))

section Lds

variable {α : Type*} [LinearOrder α]

/-- Length of a longest strictly decreasing (`SortedGT`) subsequence of `w : List α`. -/
def lds (w : List α) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin w.length) ↦
    ∀ i ∈ S, ∀ j ∈ S, i < j → w[j.1] < w[i.1]).sup Finset.card

/-- Defining formula for `List.lds`. -/
theorem lds_def (w : List α) :
    w.lds = (Finset.univ.filter fun S : Finset (Fin w.length) ↦
      ∀ i ∈ S, ∀ j ∈ S, i < j → w[j.1] < w[i.1]).sup Finset.card := by rfl

private lemma sortedGT_sublist_iff_exists_decSet {w : List α} {m : ℕ} :
    (∃ s, s <+ w ∧ s.SortedGT ∧ m ≤ s.length) ↔
      ∃ S : Finset (Fin w.length),
        (∀ i ∈ S, ∀ j ∈ S, i < j → w[j.1] < w[i.1]) ∧ m ≤ S.card := by
  constructor
  · rintro ⟨s, hs, hgt, hm⟩
    obtain ⟨f, hf, hval⟩ := exists_strictMono_of_sublist hs
    refine ⟨Finset.univ.image f, fun i hi j hj hij ↦ ?_, ?_⟩
    · obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.mp hj
      rw [hval k₁, hval k₂]; exact hgt.getElem_gt_getElem_of_lt (hf.lt_iff_lt.mp hij)
    · rwa [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨S, hS, hm⟩
    have hgt : ((S.sort (· ≤ ·)).map (fun i ↦ w[i.1])).SortedGT := by
      rw [sortedGT_iff_pairwise, pairwise_map, pairwise_iff_getElem]
      have hp := pairwise_iff_getElem.mp (Finset.sortedLT_sort S).pairwise
      intro a b ha hb hab
      exact hS _ ((Finset.mem_sort (r := (· ≤ ·))).mp (getElem_mem ha)) _
        ((Finset.mem_sort (r := (· ≤ ·))).mp (getElem_mem hb)) (hp a b ha hb hab)
    exact ⟨_, sublist_map_of_finset S, hgt, by simpa [Finset.length_sort] using hm⟩

/-- Lower-bound characterization of `List.lds`. -/
theorem le_lds_iff {w : List α} {m : ℕ} :
    m ≤ w.lds ↔ ∃ s, s <+ w ∧ s.SortedGT ∧ m ≤ s.length := by
  rw [sortedGT_sublist_iff_exists_decSet]
  refine ⟨fun hm ↦ ?_, fun ⟨S, hS, hm⟩ ↦ ?_⟩
  · by_cases hm0 : m = 0
    · exact ⟨∅, fun _ hi ↦ absurd hi (Finset.notMem_empty _), by omega⟩
    · by_contra hno; push Not at hno
      have hsup : w.lds ≤ m - 1 := by
        rw [lds_def]
        exact Finset.sup_le fun S hS ↦ Nat.le_sub_one_of_lt (hno S (Finset.mem_filter.mp hS).2)
      omega
  · rw [lds_def]
    exact hm.trans
      (Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩))

/-- Any strictly decreasing sublist of `w` has length at most `w.lds`. -/
theorem sublist_length_le_lds {w s : List α} (hs : s <+ w) (hgt : s.SortedGT) :
    s.length ≤ w.lds :=
  le_lds_iff.mpr ⟨s, hs, hgt, le_rfl⟩

/-- Upper-bound characterization of `List.lds`. -/
theorem lds_le_iff {w : List α} {m : ℕ} :
    w.lds ≤ m ↔ ∀ s, s <+ w → s.SortedGT → s.length ≤ m := by
  refine ⟨fun h s hs hgt ↦ (sublist_length_le_lds hs hgt).trans h, fun h ↦ ?_⟩
  rw [lds_def]
  refine Finset.sup_le fun S hS ↦ ?_
  obtain ⟨s, hs, hgt, hlen⟩ :=
    sortedGT_sublist_iff_exists_decSet.mpr ⟨S, (Finset.mem_filter.mp hS).2, le_rfl⟩
  exact hlen.trans (h s hs hgt)

/-- Existence of a strictly decreasing sublist of exact length `m` iff `m ≤ w.lds`. -/
theorem exists_sortedGT_sublist_length_eq_iff_le_lds {w : List α} {m : ℕ} :
    (∃ s, s <+ w ∧ s.SortedGT ∧ s.length = m) ↔ m ≤ w.lds := by
  refine ⟨by rintro ⟨s, hs, hgt, rfl⟩; exact sublist_length_le_lds hs hgt, fun hm ↦ ?_⟩
  obtain ⟨s, hs, hgt, hslen⟩ := le_lds_iff.mp hm
  refine ⟨s.take m, (take_sublist m s).trans hs, ?_, by simp [hslen]⟩
  rw [sortedGT_iff_pairwise] at hgt ⊢; exact hgt.sublist (take_sublist m s)

/-- `List.lds` vanishes on the empty list. -/
@[simp] theorem lds_nil : ([] : List α).lds = 0 :=
  Nat.eq_zero_of_le_zero <| lds_le_iff.mpr fun _ hs _ ↦ by rw [eq_nil_of_sublist_nil hs]; simp

/-- A singleton list has `lds` equal to `1`. -/
@[simp] theorem lds_singleton (a : α) : [a].lds = 1 :=
  le_antisymm (lds_le_iff.mpr fun s hs _ ↦ by simpa using hs.length_le)
    (sublist_length_le_lds (Sublist.refl [a]) (by simp [sortedGT_iff_pairwise]))

/-- Recurrence for `List.lds` on `a :: w`. -/
theorem lds_cons (a : α) (w : List α) :
    (a :: w).lds = max w.lds ((w.filter fun b ↦ decide (b < a)).lds + 1) := by
  refine le_antisymm (lds_le_iff.mpr fun s hs hgt ↦ ?_) ?_
  · cases hs with
    | cons _ hsw => exact le_max_of_le_left (sublist_length_le_lds hsw hgt)
    | cons_cons _ hsw =>
      obtain ⟨hlt, hgt'⟩ := sortedGT_cons.mp hgt
      have hfilt := sublist_filter_of_forall (fun b ↦ decide (b < a)) hsw
        fun b hb ↦ decide_eq_true (hlt b hb)
      exact le_max_of_le_right (by simpa using Nat.succ_le_succ (sublist_length_le_lds hfilt hgt'))
  · refine max_le (lds_le_iff.mpr fun s hs hgt ↦ sublist_length_le_lds (.cons a hs) hgt) ?_
    obtain ⟨s, hs, hgt, hslen⟩ := exists_sortedGT_sublist_length_eq_iff_le_lds.mpr
      (le_refl (w.filter fun b ↦ decide (b < a)).lds)
    have hlt : ∀ b ∈ s, b < a := fun b hb ↦ by simpa using (mem_filter.mp (hs.subset hb)).2
    simpa [hslen] using sublist_length_le_lds (.cons_cons a (hs.trans filter_sublist))
      (sortedGT_cons.mpr ⟨hlt, hgt⟩)

/-- Dropping the head does not increase `List.lds`. -/
theorem le_lds_cons (a : α) (w : List α) : w.lds ≤ (a :: w).lds := by
  rw [lds_cons]; exact le_max_left _ _

/-- Adding a single element increases `List.lds` by at most `1`. -/
theorem lds_cons_le (a : α) (w : List α) : (a :: w).lds ≤ w.lds + 1 := by
  rw [lds_cons]; exact max_le (Nat.le_succ _) (Nat.succ_le_succ
    (lds_le_iff.mpr fun s hs hgt ↦ sublist_length_le_lds (hs.trans filter_sublist) hgt))

/-- `List.lds` is monotone under taking sublists. -/
theorem lds_mono_sublist {u v : List α} (h : u <+ v) : u.lds ≤ v.lds :=
  lds_le_iff.mpr fun _ hs hgt ↦ sublist_length_le_lds (hs.trans h) hgt

/-- `List.lds` is at most the length of the list. -/
theorem lds_le_length (w : List α) : w.lds ≤ w.length :=
  lds_le_iff.mpr fun _ hs _ ↦ hs.length_le

/-- `0 < w.lds` if and only if `w ≠ []`. -/
theorem lds_pos_iff {w : List α} : 0 < w.lds ↔ w ≠ [] := by
  cases w with
  | nil => simp
  | cons a w =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    rw [lds_cons]; exact lt_max_of_lt_right (Nat.succ_pos _)

private def endDecPosSet (w : List α) (i : Fin w.length) (S : Finset (Fin w.length)) : Prop :=
  i ∈ S ∧ (∀ a ∈ S, a ≤ i) ∧ (∀ a ∈ S, ∀ b ∈ S, a < b → w[b.1] < w[a.1])

private instance instDecidableEndDecPosSet (w : List α) (i : Fin w.length) :
    DecidablePred (endDecPosSet w i) :=
  fun S ↦ inferInstanceAs
    (Decidable (i ∈ S ∧ (∀ a ∈ S, a ≤ i) ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → w[b.1] < w[a.1]))

private def endLds (w : List α) (i : Fin w.length) : ℕ :=
  (Finset.univ.filter (endDecPosSet w i)).sup Finset.card

private lemma singleton_mem_endDecPosSet (w : List α) (i : Fin w.length) :
    {i} ∈ Finset.univ.filter (endDecPosSet w i) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i,
    fun _ ha ↦ (Finset.mem_singleton.mp ha).le, fun _ ha _ hb hab ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
      exact absurd hab (lt_irrefl _)⟩

private lemma one_le_endLds (w : List α) (i : Fin w.length) : 1 ≤ endLds w i := by
  have h : ({i} : Finset (Fin w.length)).card ≤ endLds w i :=
    Finset.le_sup (f := Finset.card) (singleton_mem_endDecPosSet w i)
  simpa using h

private lemma endLds_le_lds (w : List α) (i : Fin w.length) : endLds w i ≤ w.lds := by
  rw [lds_def]
  exact Finset.sup_le fun S hS ↦ Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2.2.2⟩)

/-- **Schensted's dual theorem (`lds` = tableau height)** via Greene's theorem and Mirsky
`lds`-coloring: the length of a longest strictly decreasing subsequence of `w` equals the number
of rows of the insertion tableau `(TauCeti.robinsonSchensted w).1`. -/
theorem lds_eq_length_robinsonSchensted_fst (w : List α) :
    w.lds = (TauCeti.robinsonSchensted w).1.length := by
  set T := (TauCeti.robinsonSchensted w).1
  have hT := TauCeti.isTableauRows_robinsonSchensted_fst w
  have hsum_full : ∑ r ∈ Finset.range T.length, (T.getD r []).length = w.length := by
    have hmap : ∀ L : List ℕ, ∑ r ∈ Finset.range L.length, L.getD r 0 = L.sum := fun L ↦ by
      induction L with
      | nil => simp
      | cons a l ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, Nat.add_comm a l.sum]
        exact congrArg (· + a) ih
    have h1 : ∑ r ∈ Finset.range T.length, (T.getD r []).length =
        ∑ r ∈ Finset.range (T.map length).length, (T.map length).getD r 0 := by
      rw [length_map]; exact Finset.sum_congr rfl fun r _ ↦ by
        cases h : T[r]? <;> simp [getD_eq_getElem?_getD, h]
    rw [h1, hmap, ← length_flatten, (TauCeti.flatten_robinsonSchensted_fst_perm w).length_eq]
  refine le_antisymm ?_ ?_
  · have hgreene : w.length ≤ Plactic.greeneInc w T.length := by
      rw [Plactic.greeneInc_eq_sum_rowLen]; exact hsum_full.ge
    obtain ⟨U, hU, hUcard⟩ := Plactic.le_greeneInc_iff.mp hgreene
    have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U
      (le_antisymm (by simpa using Finset.card_le_univ U) (by simpa using hUcard))
    obtain ⟨c, hc⟩ := (Plactic.isKIncreasingSubword_iff w T.length U).mp hU
    refine lds_le_iff.mpr fun s hs hgt ↦ ?_
    obtain ⟨S, hS, hScard⟩ := sortedGT_sublist_iff_exists_decSet.mp ⟨s, hs, hgt, le_rfl⟩
    let c' : Fin w.length → Fin T.length := fun i ↦ c ⟨i, hUuniv ▸ Finset.mem_univ i⟩
    have hinj : Set.InjOn c' S := fun a ha b hb hab ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt_ab
      · exact absurd (hc ⟨a, _⟩ ⟨b, _⟩ hlt hab) (not_le.mpr (hS a ha b hb hlt))
      · rfl
      · exact absurd (hc ⟨b, _⟩ ⟨a, _⟩ hgt_ab hab.symm) (not_le.mpr (hS b hb a ha hgt_ab))
    exact hScard.trans (by
      simpa using Finset.card_le_card_of_injOn c' (fun _ _ ↦ Finset.mem_univ _) hinj)
  · by_contra hlt
    have hlt' : w.lds < T.length := Nat.lt_of_not_ge hlt
    let col : Fin w.length → Fin w.lds := fun i ↦
      ⟨endLds w i - 1, by have h1 := one_le_endLds w i; have h2 := endLds_le_lds w i; omega⟩
    have hKinc : Plactic.IsKIncreasingSubword w w.lds Finset.univ := by
      refine (Plactic.isKIncreasingSubword_iff w w.lds Finset.univ).mpr ⟨fun i ↦ col i.1, ?_⟩
      intro i j hij hcol
      have hend : endLds w i.1 = endLds w j.1 := by
        have h1 := one_le_endLds w i.1; have h2 := one_le_endLds w j.1
        have hval := congrArg Fin.val hcol; dsimp [col] at hval; omega
      by_contra hnot; have hji : w[j.1.1] < w[i.1.1] := not_le.mp hnot
      obtain ⟨S, hSfilt, hSmax⟩ := (Finset.univ.filter (endDecPosSet w i.1)).exists_max_image
        Finset.card ⟨{i.1}, singleton_mem_endDecPosSet w i.1⟩
      have hScard : S.card = endLds w i.1 :=
        le_antisymm (Finset.le_sup (f := Finset.card) hSfilt) (Finset.sup_le hSmax)
      obtain ⟨hiS, hleS, hdecS⟩ := (Finset.mem_filter.mp hSfilt).2
      have hj_not : j.1 ∉ S := fun hjS ↦ (hleS j.1 hjS).not_gt hij
      have hj_filt : insert j.1 S ∈ Finset.univ.filter (endDecPosSet w j.1) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _,
          fun a ha ↦ (Finset.mem_insert.mp ha).elim (fun h ↦ h ▸ le_rfl)
            fun haS ↦ (hleS a haS).trans hij.le, fun a ha b hb hab ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | haS <;>
          rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact absurd hab (lt_irrefl _)
        · exact absurd ((hleS b hbS).trans_lt hij) (not_lt.mpr hab.le)
        · exact (eq_or_lt_of_le (hleS a haS)).elim (fun h ↦ h ▸ hji)
            fun hai ↦ hji.trans (hdecS a haS i.1 hiS hai)
        · exact hdecS a haS b hbS hab
      have hsup : (insert j.1 S).card ≤ endLds w j.1 := Finset.le_sup (f := Finset.card) hj_filt
      rw [Finset.card_insert_of_notMem hj_not] at hsup; omega
    have hgreene : w.length ≤ Plactic.greeneInc w w.lds := by
      simpa using Plactic.card_le_greeneInc hKinc
    rw [Plactic.greeneInc_eq_sum_rowLen] at hgreene
    change w.length ≤ ∑ i ∈ Finset.range w.lds, (T.getD i []).length at hgreene
    have hpos : 0 < (T.getD w.lds []).length := by
      rw [getD_eq_getElem T [] hlt']
      exact List.length_pos_iff.mpr fun hnil ↦ hT.nil_notMem (hnil ▸ getElem_mem hlt')
    have hsum_lt : ∑ r ∈ Finset.range w.lds, (T.getD r []).length <
        ∑ r ∈ Finset.range T.length, (T.getD r []).length :=
      (by rw [Finset.sum_range_succ]; exact Nat.lt_add_of_pos_right hpos :
          ∑ r ∈ Finset.range w.lds, (T.getD r []).length <
            ∑ r ∈ Finset.range (w.lds + 1), (T.getD r []).length).trans_le
        (Finset.sum_le_sum_of_subset (Finset.range_mono hlt'))
    omega

end Lds

end List

/-! ### 2. Fomin's Forward and Backward Local Rules on `YoungDiagram` -/

namespace YoungDiagram

private lemma cells_eq_iff (μ ν : YoungDiagram) : μ.cells = ν.cells ↔ μ = ν :=
  ⟨YoungDiagram.ext, fun h ↦ h ▸ rfl⟩

/-- Validity predicate for `(bl, br, tl, b)` in Fomin's forward local rule. -/
def IsFominForwardSquare (bl br tl : YoungDiagram) (b : Bool) : Prop :=
  (bl ≤ br ∧ br.card ≤ bl.card + 1) ∧
    (bl ≤ tl ∧ tl.card ≤ bl.card + 1) ∧ (b = true → bl = br ∧ bl = tl)

/-- Defining formula for `YoungDiagram.IsFominForwardSquare`. -/
theorem isFominForwardSquare_def (bl br tl : YoungDiagram) (b : Bool) :
    IsFominForwardSquare bl br tl b ↔
      (bl ≤ br ∧ br.card ≤ bl.card + 1) ∧
        (bl ≤ tl ∧ tl.card ≤ bl.card + 1) ∧ (b = true → bl = br ∧ bl = tl) := Iff.rfl

@[simp, grind =]
theorem isFominForwardSquare_iff (bl br tl : YoungDiagram) (b : Bool) :
    IsFominForwardSquare bl br tl b ↔
      (bl ≤ br ∧ br.card ≤ bl.card + 1) ∧
        (bl ≤ tl ∧ tl.card ≤ bl.card + 1) ∧ (b = true → bl = br ∧ bl = tl) := Iff.rfl

/-- Validity predicate for `(br, tl, tr)` in Fomin's backward local rule. -/
def IsFominBackwardSquare (br tl tr : YoungDiagram) : Prop :=
  (br ≤ tr ∧ tr.card ≤ br.card + 1) ∧ (tl ≤ tr ∧ tr.card ≤ tl.card + 1)

/-- Defining formula for `YoungDiagram.IsFominBackwardSquare`. -/
theorem isFominBackwardSquare_def (br tl tr : YoungDiagram) :
    IsFominBackwardSquare br tl tr ↔
      (br ≤ tr ∧ tr.card ≤ br.card + 1) ∧ (tl ≤ tr ∧ tr.card ≤ tl.card + 1) := Iff.rfl

@[simp, grind =]
theorem isFominBackwardSquare_iff (br tl tr : YoungDiagram) :
    IsFominBackwardSquare br tl tr ↔
      (br ≤ tr ∧ tr.card ≤ br.card + 1) ∧ (tl ≤ tr ∧ tr.card ≤ tl.card + 1) := Iff.rfl

/-- Covered-pair factorization on `YoungDiagram`: if `μ < ν` and `ν.card ≤ μ.card + 1`, then `ν`
is obtained from `μ` by adding a unique addable cell `c`. -/
theorem exists_isAddable_eq_addCell_of_le_card_le {μ ν : YoungDiagram} (hle : μ ≤ ν)
    (hcard : ν.card ≤ μ.card + 1) (hne : μ ≠ ν) :
    ∃ c : ℕ × ℕ, IsAddable μ c ∧ ν = μ.addCell c := by
  have hlt : μ.cells.card < ν.cells.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hle, fun h ↦ hne (YoungDiagram.ext h)⟩)
  have hdiff : (ν.cells \ μ.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hle]
    have h1 : ν.cells.card ≤ μ.cells.card + 1 := hcard; omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiff
  have hcν : c ∈ ν.cells := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).1
  have hcμ : c ∉ μ.cells := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).2
  have hins : ν.cells = insert c μ.cells := by
    ext d; simp only [Finset.mem_insert]
    exact ⟨fun hd ↦ by_cases (fun h : d ∈ μ.cells ↦ Or.inr h) fun h ↦
      Or.inl (by simpa [hc] using Finset.mem_sdiff.mpr ⟨hd, h⟩),
      fun hd ↦ hd.elim (fun h ↦ h ▸ hcν) fun h ↦ hle h⟩
  have hadd : IsAddable μ c :=
    isAddable_iff_isLowerSet.mpr ⟨hcμ, by rw [← Finset.coe_insert, ← hins]; exact ν.isLowerSet⟩
  exact ⟨c, hadd, YoungDiagram.ext (hins.trans hadd.cells_addCell_eq_insert.symm)⟩

/-- Unique row index where `ν.rowLen r = μ.rowLen r + 1` for a covered pair `μ < ν`. -/
theorem existsUnique_rowLen_succ_of_le_card_le {μ ν : YoungDiagram} (hle : μ ≤ ν)
    (hcard : ν.card ≤ μ.card + 1) (hne : μ ≠ ν) :
    ∃! r : ℕ, ν.rowLen r = μ.rowLen r + 1 := by
  obtain ⟨c, hadd, rfl⟩ := exists_isAddable_eq_addCell_of_le_card_le hle hcard hne
  refine ⟨c.1, by simp [hadd.rowLen_addCell], fun r hr ↦ ?_⟩
  have hr' : (μ.addCell c).rowLen r = μ.rowLen r + 1 := hr
  rw [hadd.rowLen_addCell] at hr'; split_ifs at hr' with hcr <;> [exact hcr.symm; omega]

private def diffRow (μ ν : YoungDiagram) : ℕ :=
  ((List.range (ν.colLen 0)).find? fun i ↦ decide (ν.rowLen i ≠ μ.rowLen i)).getD 0

private lemma diffRow_addCell {μ : YoungDiagram} {c : ℕ × ℕ} (hadd : IsAddable μ c) :
    diffRow μ (μ.addCell c) = c.1 := by
  have hc_lt : c.1 < (μ.addCell c).colLen 0 := lt_colLen_zero_of_mem (mem_addCell_self μ c)
  have hfind : (List.range ((μ.addCell c).colLen 0)).find?
      (fun i ↦ decide ((μ.addCell c).rowLen i ≠ μ.rowLen i)) = some c.1 := by
    rw [List.find?_eq_some_iff_getElem]
    exact ⟨by simp [hadd.rowLen_addCell], c.1, by simpa using hc_lt, by simp, fun j hj ↦ by
      simp [hadd.rowLen_addCell, show c.1 ≠ j by omega]⟩
  simp only [diffRow, hfind, Option.getD_some]

/-- Fomin's forward local rule on `YoungDiagram`: computes `tr` from `(bl, br, tl, b)`. -/
def fominForward (bl br tl : YoungDiagram) (b : Bool) : YoungDiagram :=
  if b then bl.addCell (0, bl.rowLen 0)
  else if br.cells ≠ tl.cells then br ⊔ tl
  else if bl.cells = br.cells then bl
  else let r := diffRow bl br; br.addCell (r + 1, br.rowLen (r + 1))

/-- Fomin's backward local rule on `YoungDiagram`: recovers `(bl, b)` from `(br, tl, tr)`. -/
def fominBackward (br tl tr : YoungDiagram) : YoungDiagram × Bool :=
  if br.cells ≠ tl.cells then (br ⊓ tl, false)
  else if tr.cells = br.cells then (br, false)
  else
    let r := diffRow br tr
    if r = 0 then (br, true) else (br.erase (r - 1, br.rowLen (r - 1) - 1), false)

/-- Defining formula for `YoungDiagram.fominForward`. -/
theorem fominForward_def (bl br tl : YoungDiagram) (b : Bool) :
    fominForward bl br tl b =
      if b then bl.addCell (0, bl.rowLen 0)
      else if br.cells ≠ tl.cells then br ⊔ tl
      else if bl.cells = br.cells then bl
      else let r := ((List.range (br.colLen 0)).find?
          fun i ↦ decide (br.rowLen i ≠ bl.rowLen i)).getD 0
        br.addCell (r + 1, br.rowLen (r + 1)) := by rfl

/-- Defining formula for `YoungDiagram.fominBackward`. -/
theorem fominBackward_def (br tl tr : YoungDiagram) :
    fominBackward br tl tr =
      if br.cells ≠ tl.cells then (br ⊓ tl, false)
      else if tr.cells = br.cells then (br, false)
      else let r := ((List.range (tr.colLen 0)).find?
          fun i ↦ decide (tr.rowLen i ≠ br.rowLen i)).getD 0
        if r = 0 then (br, true)
        else (br.erase (r - 1, br.rowLen (r - 1) - 1), false) := by rfl

private lemma isAddable_zero_rowLen (μ : YoungDiagram) : IsAddable μ (0, μ.rowLen 0) :=
  isAddable_iff_rowLen.mpr ⟨rfl, fun _ _ ↦ by omega⟩

private lemma isAddable_succ_diffRow {bl : YoungDiagram} {c : ℕ × ℕ} (hadd : IsAddable bl c) :
    IsAddable (bl.addCell c) (c.1 + 1, (bl.addCell c).rowLen (c.1 + 1)) := by
  refine isAddable_iff_rowLen.mpr ⟨rfl, fun i' hi' ↦ ?_⟩
  obtain rfl : i' = c.1 := by omega
  have hanti := bl.rowLen_anti c.1 (c.1 + 1) (Nat.le_succ _)
  simp [hadd.rowLen_addCell]; omega

private lemma isCorner_rowEnd {br : YoungDiagram} {c : ℕ × ℕ} (hadd : IsAddable br c)
    (hc0 : 0 < c.1) : IsCorner br (c.1 - 1, br.rowLen (c.1 - 1) - 1) := by
  have hlt : c.2 < br.rowLen (c.1 - 1) := (isAddable_iff_rowLen.mp hadd).2 (c.1 - 1) (by omega)
  refine (isCorner_def _ _).mpr ⟨mem_iff_lt_rowLen.mpr (by omega), ?_, ?_⟩
  · rw [show br.rowLen (c.1 - 1) - 1 + 1 = br.rowLen (c.1 - 1) by omega, mem_iff_lt_rowLen]
    exact lt_irrefl _
  · rw [show c.1 - 1 + 1 = c.1 by omega, mem_iff_lt_rowLen, ← hadd.snd_eq_rowLen]; omega

private lemma inf_eq_of_covered_ne {bl br tl : YoungDiagram}
    (hbr_le : bl ≤ br) (hbr_card : br.card ≤ bl.card + 1)
    (htl_le : bl ≤ tl) (htl_card : tl.card ≤ bl.card + 1) (hne : br ≠ tl) :
    br ⊓ tl = bl := by
  refine le_antisymm ?_ (le_inf hbr_le htl_le)
  by_contra hnot
  have hlt : bl.cells.card < (br ⊓ tl).cells.card := Finset.card_lt_card
    (cells_ssubset_iff.mpr (lt_of_le_of_ne (le_inf hbr_le htl_le) fun h ↦ hnot h.ge))
  have hle1 : (br ⊓ tl).cells.card ≤ br.cells.card := Finset.card_le_card inf_le_left
  have hle2 : (br ⊓ tl).cells.card ≤ tl.cells.card := Finset.card_le_card inf_le_right
  have hbc : br.cells.card ≤ bl.cells.card + 1 := hbr_card
  have htc : tl.cells.card ≤ bl.cells.card + 1 := htl_card
  have hbi : (br ⊓ tl).cells.card = br.cells.card := by omega
  have hti : (br ⊓ tl).cells.card = tl.cells.card := by omega
  exact hne ((YoungDiagram.ext (Finset.eq_of_subset_of_card_le
    (inf_le_left : (br ⊓ tl).cells ⊆ br.cells) hbi.ge)).symm.trans
    (YoungDiagram.ext (Finset.eq_of_subset_of_card_le
      (inf_le_right : (br ⊓ tl).cells ⊆ tl.cells) hti.ge)))

private lemma sup_eq_of_covered_ne {br tl tr : YoungDiagram}
    (hbr_le : br ≤ tr) (hbr_card : tr.card ≤ br.card + 1)
    (htl_le : tl ≤ tr) (htl_card : tr.card ≤ tl.card + 1) (hne : br ≠ tl) :
    br ⊔ tl = tr := by
  refine le_antisymm (sup_le hbr_le htl_le) ?_
  by_contra hnot
  have hlt : (br ⊔ tl).cells.card < tr.cells.card := Finset.card_lt_card
    (cells_ssubset_iff.mpr (lt_of_le_of_ne (sup_le hbr_le htl_le) fun h ↦ hnot h.ge))
  have hle1 : br.cells.card ≤ (br ⊔ tl).cells.card := Finset.card_le_card le_sup_left
  have hle2 : tl.cells.card ≤ (br ⊔ tl).cells.card := Finset.card_le_card le_sup_right
  have hbc : tr.cells.card ≤ br.cells.card + 1 := hbr_card
  have htc : tr.cells.card ≤ tl.cells.card + 1 := htl_card
  have hbu : (br ⊔ tl).cells.card = br.cells.card := by omega
  have htu : (br ⊔ tl).cells.card = tl.cells.card := by omega
  exact hne ((YoungDiagram.ext (Finset.eq_of_subset_of_card_le
    (le_sup_left : br.cells ⊆ (br ⊔ tl).cells) hbu.le)).trans
    (YoungDiagram.ext (Finset.eq_of_subset_of_card_le
      (le_sup_right : tl.cells ⊆ (br ⊔ tl).cells) htu.le)).symm)

private lemma fominBackward_eq_of_ne {br tl tr : YoungDiagram} (hne : br ≠ tl) :
    fominBackward br tl tr = (br ⊓ tl, false) := by
  have hc : br.cells ≠ tl.cells := fun h ↦ hne (YoungDiagram.ext h)
  simp [fominBackward, ne_eq, hc]

private lemma fominBackward_eq_self (br : YoungDiagram) : fominBackward br br br = (br, false) := by
  simp [fominBackward]

private lemma card_addCell_ne {br : YoungDiagram} {c : ℕ × ℕ} (hadd : IsAddable br c) :
    (br.addCell c).cells ≠ br.cells := fun heq ↦ by
  have h : (br.addCell c).card = br.card := congrArg Finset.card heq
  rw [hadd.card_addCell] at h; omega

private lemma fominBackward_eq_true_of_addCell {br : YoungDiagram} {c : ℕ × ℕ}
    (hadd : IsAddable br c) (hc0 : c.1 = 0) : fominBackward br br (br.addCell c) = (br, true) := by
  simp [fominBackward, card_addCell_ne hadd, diffRow_addCell hadd, hc0]

private lemma fominBackward_eq_erase_of_addCell {br : YoungDiagram} {c : ℕ × ℕ}
    (hadd : IsAddable br c) (hc0 : 0 < c.1) :
    fominBackward br br (br.addCell c) = (br.erase (c.1 - 1, br.rowLen (c.1 - 1) - 1), false) := by
  simp [fominBackward, card_addCell_ne hadd, diffRow_addCell hadd, Nat.ne_of_gt hc0]

/-- `fominForward` is symmetric in `br` and `tl`. -/
theorem fominForward_symm (bl br tl : YoungDiagram) (b : Bool) :
    fominForward bl br tl b = fominForward bl tl br b := by
  cases b
  · dsimp only [fominForward]
    by_cases h : br.cells = tl.cells
    · obtain rfl : br = tl := YoungDiagram.ext h; simp
    · have hrev : tl.cells ≠ br.cells := fun h' ↦ h h'.symm
      simp [ne_eq, h, hrev, sup_comm]
  · simp [fominForward]

/-- `fominBackward` is symmetric in `br` and `tl`. -/
theorem fominBackward_symm (br tl tr : YoungDiagram) :
    fominBackward br tl tr = fominBackward tl br tr := by
  dsimp only [fominBackward]
  by_cases h : br.cells = tl.cells
  · obtain rfl : br = tl := YoungDiagram.ext h; simp
  · have hrev : tl.cells ≠ br.cells := fun h' ↦ h h'.symm
    simp [ne_eq, h, hrev, inf_comm]

/-- When `b = true`, `fominForward` adds a cell to row `0` of `bl`. -/
theorem fominForward_true (bl br tl : YoungDiagram) :
    fominForward bl br tl true = bl.addCell (0, bl.rowLen 0) := by
  simp [fominForward]

/-- When `br ≠ tl` and `b = false`, `fominForward` returns `br ⊔ tl`. -/
theorem fominForward_of_ne (bl : YoungDiagram) {br tl : YoungDiagram} (hne : br ≠ tl) :
    fominForward bl br tl false = br ⊔ tl := by
  have hc : br.cells ≠ tl.cells := fun h ↦ hne (YoungDiagram.ext h)
  simp [fominForward, ne_eq, hc]

/-- When `br = bl ≤ tl` and `b = false`, `fominForward` returns `tl`. -/
theorem fominForward_eq_of_br_eq_bl {bl tl : YoungDiagram} (hle : bl ≤ tl) :
    fominForward bl bl tl false = tl := by
  by_cases h : bl = tl <;> [subst h; rw [fominForward_of_ne bl h, sup_eq_right.mpr hle]]
  simp [fominForward]

/-- When `tl = bl ≤ br` and `b = false`, `fominForward` returns `br`. -/
theorem fominForward_eq_of_tl_eq_bl {bl br : YoungDiagram} (hle : bl ≤ br) :
    fominForward bl br bl false = br := by
  rw [fominForward_symm]; exact fominForward_eq_of_br_eq_bl hle

/-- When `br = tl = bl.addCell c` for an addable cell `c`, `fominForward` adds a cell at row
`c.1 + 1`. -/
theorem fominForward_addCell {bl : YoungDiagram} {c : ℕ × ℕ} (hadd : IsAddable bl c) :
    fominForward bl (bl.addCell c) (bl.addCell c) false =
      (bl.addCell c).addCell (c.1 + 1, (bl.addCell c).rowLen (c.1 + 1)) := by
  have hne : bl.cells ≠ (bl.addCell c).cells := fun h ↦ card_addCell_ne hadd h.symm
  simp [fominForward, ne_eq, hne, diffRow_addCell hadd]

/-- On a valid forward square, `br ≤ fominForward bl br tl b`. -/
theorem br_le_fominForward {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) : br ≤ fominForward bl br tl b := by
  dsimp only [fominForward]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with _ heq
    · exact le_sup_left
    · exact ((cells_eq_iff bl br).mp heq).ge
    · exact le_addCell _ _
  · simp only [↓reduceIte]; rw [← (h.2.2 rfl).1]; exact le_addCell _ _

/-- On a valid forward square, `tl ≤ fominForward bl br tl b`. -/
theorem tl_le_fominForward {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) : tl ≤ fominForward bl br tl b := by
  rw [fominForward_symm]; exact br_le_fominForward ⟨h.2.1, h.1, fun hb ↦ (h.2.2 hb).symm⟩

/-- On a valid forward square, `bl ≤ fominForward bl br tl b`. -/
theorem bl_le_fominForward {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) : bl ≤ fominForward bl br tl b :=
  h.1.1.trans (br_le_fominForward h)

/-- Cell-count conservation for `fominForward` in additive form. -/
theorem card_fominForward_add {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) :
    (fominForward bl br tl b).card + bl.card = br.card + tl.card + if b then 1 else 0 := by
  obtain ⟨⟨hbr_le, hbr_card⟩, ⟨htl_le, htl_card⟩, hb⟩ := h
  dsimp only [fominForward]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    split_ifs with hne heq
    · have hinf : br.cells ∩ tl.cells = bl.cells := congrArg YoungDiagram.cells
        (inf_eq_of_covered_ne hbr_le hbr_card htl_le htl_card fun h' ↦
          hne (congrArg YoungDiagram.cells h'))
      have hunion : (br.cells ∪ tl.cells).card + (br.cells ∩ tl.cells).card =
          br.cells.card + tl.cells.card := Finset.card_union_add_card_inter br.cells tl.cells
      simpa [YoungDiagram.card, hinf] using hunion
    · obtain rfl : br = tl := YoungDiagram.ext (not_ne_iff.mp hne)
      obtain rfl : bl = br := YoungDiagram.ext heq; simp
    · obtain rfl : br = tl := YoungDiagram.ext (not_ne_iff.mp hne)
      obtain ⟨c, hadd, rfl⟩ := exists_isAddable_eq_addCell_of_le_card_le hbr_le hbr_card
        fun h' ↦ heq (congrArg YoungDiagram.cells h')
      rw [diffRow_addCell hadd, (isAddable_succ_diffRow hadd).card_addCell, hadd.card_addCell]
      omega
  · simp only [↓reduceIte]; obtain ⟨rfl, rfl⟩ := hb rfl
    rw [(isAddable_zero_rowLen bl).card_addCell]; omega

/-- Row-step cell-count conservation for `fominForward`. -/
theorem card_fominForward_sub {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) :
    (fominForward bl br tl b).card - br.card = (tl.card - bl.card) + if b then 1 else 0 := by
  have h1 := card_fominForward_add h
  have h2 : bl.card ≤ tl.card := Finset.card_le_card h.2.1.1
  have h3 : br.card ≤ (fominForward bl br tl b).card := Finset.card_le_card (br_le_fominForward h)
  omega

/-- Column-step cell-count conservation for `fominForward`. -/
theorem card_fominForward_sub_tl {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) :
    (fominForward bl br tl b).card - tl.card = (br.card - bl.card) + if b then 1 else 0 := by
  rw [fominForward_symm]; exact card_fominForward_sub ⟨h.2.1, h.1, fun hb ↦ (h.2.2 hb).symm⟩

/-- The output of `fominForward` on a valid forward square forms a valid backward square. -/
theorem isFominBackwardSquare_fominForward {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) :
    IsFominBackwardSquare br tl (fominForward bl br tl b) := by
  have hadd := card_fominForward_add h
  have h1 := h.2.1.2; have h2 := h.1.2
  have h3 : bl.card ≤ tl.card := Finset.card_le_card h.2.1.1
  have h4 : bl.card ≤ br.card := Finset.card_le_card h.1.1
  refine ⟨⟨br_le_fominForward h, ?_⟩, ⟨tl_le_fominForward h, ?_⟩⟩ <;>
    (cases b; · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hadd; omega
     · simp only [↓reduceIte] at hadd; obtain ⟨rfl, rfl⟩ := h.2.2 rfl; omega)

/-- On any backward triple, `(fominBackward br tl tr).1 ≤ br`. -/
theorem fominBackward_le_br (br tl tr : YoungDiagram) : (fominBackward br tl tr).1 ≤ br := by
  dsimp only [fominBackward]
  split_ifs <;> [exact inf_le_left; exact le_rfl; exact le_rfl; exact erase_le _ _]

/-- On any backward triple, `(fominBackward br tl tr).1 ≤ tl`. -/
theorem fominBackward_le_tl (br tl tr : YoungDiagram) : (fominBackward br tl tr).1 ≤ tl := by
  rw [fominBackward_symm]; exact fominBackward_le_br tl br tr

/-- On a valid backward square, `(fominBackward br tl tr).1 ≤ tr`. -/
theorem fominBackward_le_tr {br tl tr : YoungDiagram} (h : IsFominBackwardSquare br tl tr) :
    (fominBackward br tl tr).1 ≤ tr :=
  (fominBackward_le_br br tl tr).trans h.1.1

/-- Cell-count conservation for `fominBackward` in additive form. -/
theorem fominBackward_card_conservation {br tl tr : YoungDiagram}
    (h : IsFominBackwardSquare br tl tr) :
    tr.card + (fominBackward br tl tr).1.card =
      br.card + tl.card + if (fominBackward br tl tr).2 then 1 else 0 := by
  obtain ⟨⟨hbr_le, hbr_card⟩, ⟨htl_le, htl_card⟩⟩ := h
  by_cases hne : br = tl
  · subst hne
    by_cases htr : tr = br
    · subst htr; simp [fominBackward_eq_self]
    · obtain ⟨c, hadd, rfl⟩ :=
        exists_isAddable_eq_addCell_of_le_card_le hbr_le hbr_card (Ne.symm htr)
      by_cases hc0 : c.1 = 0
      · rw [fominBackward_eq_true_of_addCell hadd hc0]; simp [hadd.card_addCell]; omega
      · have hpos : 0 < c.1 := Nat.pos_of_ne_zero hc0
        rw [fominBackward_eq_erase_of_addCell hadd hpos]
        have her := (isCorner_rowEnd hadd hpos).card_erase; have hc := hadd.card_addCell
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
  · rw [fominBackward_eq_of_ne hne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hsup : br.cells ∪ tl.cells = tr.cells :=
      congrArg YoungDiagram.cells (sup_eq_of_covered_ne hbr_le hbr_card htl_le htl_card hne)
    simpa [YoungDiagram.card, hsup] using Finset.card_union_add_card_inter br.cells tl.cells

/-- Row-step cell-count conservation for `fominBackward`. -/
theorem fominBackward_card_sub_br {br tl tr : YoungDiagram}
    (h : IsFominBackwardSquare br tl tr) :
    tr.card - br.card =
      (tl.card - (fominBackward br tl tr).1.card) +
        if (fominBackward br tl tr).2 then 1 else 0 := by
  have h1 := fominBackward_card_conservation h
  have h2 : br.card ≤ tr.card := Finset.card_le_card h.1.1
  have h3 : (fominBackward br tl tr).1.card ≤ tl.card :=
    Finset.card_le_card (fominBackward_le_tl br tl tr)
  omega

/-- Column-step cell-count conservation for `fominBackward`. -/
theorem fominBackward_card_sub_tl {br tl tr : YoungDiagram}
    (h : IsFominBackwardSquare br tl tr) :
    tr.card - tl.card =
      (br.card - (fominBackward br tl tr).1.card) +
        if (fominBackward br tl tr).2 then 1 else 0 := by
  rw [fominBackward_symm]; exact fominBackward_card_sub_br ⟨h.2, h.1⟩

/-- The output of `fominBackward` on a valid backward square forms a valid forward square. -/
theorem isFominForwardSquare_fominBackward {br tl tr : YoungDiagram}
    (h : IsFominBackwardSquare br tl tr) :
    IsFominForwardSquare (fominBackward br tl tr).1 br tl (fominBackward br tl tr).2 := by
  have hadd := fominBackward_card_conservation h
  have h1 := h.1.2; have h2 := h.2.2
  have h3 : br.card ≤ tr.card := Finset.card_le_card h.1.1
  have h4 : tl.card ≤ tr.card := Finset.card_le_card h.2.1
  have hsub : (fominBackward br tl tr).2 = true →
      br = tl ∧ (fominBackward br tl tr).1 = br := fun hb ↦ by
    dsimp only [fominBackward] at hb ⊢; split_ifs at hb; simp_all [cells_eq_iff]
  refine ⟨⟨fominBackward_le_br br tl tr, ?_⟩, ⟨fominBackward_le_tl br tl tr, ?_⟩,
    fun hb ↦ let ⟨h1, h2⟩ := hsub hb; ⟨h2, h2.trans h1⟩⟩ <;>
    (by_cases hb : (fominBackward br tl tr).2 = true
     · obtain ⟨hbrtl, hfb⟩ := hsub hb
       have htlcard : tl.card = (fominBackward br tl tr).1.card := by rw [hfb, hbrtl]
       rw [hfb]; omega
     · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hadd
       omega)

/-- **Mutual inverse property (forward then backward)**: on every valid forward square,
`fominBackward` recovers `(bl, b)` from `(br, tl, fominForward bl br tl b)`. -/
theorem fominBackward_fominForward {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) :
    fominBackward br tl (fominForward bl br tl b) = (bl, b) := by
  obtain ⟨⟨hbr_le, hbr_card⟩, ⟨htl_le, htl_card⟩, hb⟩ := h
  cases b
  · dsimp only [fominForward]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hne : br ≠ tl
    · rw [fominBackward_eq_of_ne hne]
      exact Prod.ext (inf_eq_of_covered_ne hbr_le hbr_card htl_le htl_card hne) rfl
    · obtain rfl : br = tl := not_ne_iff.mp hne
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hbl : bl = br
      · subst hbl; simp [fominBackward_eq_self]
      · simp only [show bl.cells ≠ br.cells from fun h' ↦ hbl (YoungDiagram.ext h'), ↓reduceIte]
        obtain ⟨c, hadd, rfl⟩ := exists_isAddable_eq_addCell_of_le_card_le hbr_le hbr_card hbl
        rw [diffRow_addCell hadd,
          fominBackward_eq_erase_of_addCell (isAddable_succ_diffRow hadd) (Nat.succ_pos c.1)]
        have heq_row : (bl.addCell c).rowLen c.1 - 1 = c.2 := by
          simp [hadd.rowLen_addCell, hadd.snd_eq_rowLen]
        rw [Nat.add_sub_cancel, heq_row]; exact Prod.ext hadd.erase_addCell rfl
  · obtain ⟨rfl, rfl⟩ := hb rfl
    rw [fominForward_true, fominBackward_eq_true_of_addCell (isAddable_zero_rowLen bl) rfl]

/-- **Mutual inverse property (backward then forward)**: on every valid backward square,
`fominForward` recovers `tr` from `(fominBackward br tl tr).1`, `br`, `tl`, and
`(fominBackward br tl tr).2`. -/
theorem fominForward_fominBackward {br tl tr : YoungDiagram}
    (h : IsFominBackwardSquare br tl tr) :
    fominForward (fominBackward br tl tr).1 br tl (fominBackward br tl tr).2 = tr := by
  obtain ⟨⟨hbr_le, hbr_card⟩, ⟨htl_le, htl_card⟩⟩ := h
  by_cases hne : br ≠ tl
  · rw [fominBackward_eq_of_ne hne,
      fominForward_of_ne _ fun h' ↦ hne h']
    exact sup_eq_of_covered_ne hbr_le hbr_card htl_le htl_card hne
  · obtain rfl : br = tl := not_ne_iff.mp hne
    by_cases htr : tr = br
    · subst htr; simp [fominBackward_eq_self, fominForward]
    · obtain ⟨c, hadd, rfl⟩ :=
        exists_isAddable_eq_addCell_of_le_card_le hbr_le hbr_card (Ne.symm htr)
      by_cases hc0 : c.1 = 0
      · rw [fominBackward_eq_true_of_addCell hadd hc0, fominForward_true]
        rw [show c = (0, br.rowLen 0) from Prod.ext hc0 (hc0 ▸ hadd.snd_eq_rowLen)]
      · have hpos : 0 < c.1 := Nat.pos_of_ne_zero hc0
        rw [fominBackward_eq_erase_of_addCell hadd hpos]
        have hcorner := isCorner_rowEnd hadd hpos
        have hbl_ne : (br.erase (c.1 - 1, br.rowLen (c.1 - 1) - 1)).cells ≠ br.cells :=
          fun heqc ↦ by
            have h1 : (br.erase (c.1 - 1, br.rowLen (c.1 - 1) - 1)).card = br.card :=
              congrArg Finset.card heqc
            have her := hcorner.card_erase; omega
        have hdiff := diffRow_addCell hcorner.isAddable_erase
        rw [hcorner.addCell_erase] at hdiff
        simp only [fominForward, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, hbl_ne,
          hdiff, show c.1 - 1 + 1 = c.1 by omega, ← hadd.snd_eq_rowLen]

end YoungDiagram

/-! ### 3. Growth Diagrams of Permutations and Ferrers-Board Vertices -/

namespace Equiv.Perm

open List TauCeti

private def growthWord {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) : List (Fin n) :=
  ((List.ofFn ω).take i).filter fun x : Fin n ↦ decide ((x : ℕ) < k)

/-- The `(i, k)` Young diagram in Fomin's growth diagram of `ω : Equiv.Perm (Fin n)`: the shape of
the Robinson--Schensted insertion tableau of the first `i` values of `ω` that are strictly below
`k`. -/
def growthDiagram {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) : YoungDiagram :=
  List.tableauShape (TauCeti.robinsonSchensted (growthWord ω i k)).1
    (TauCeti.isTableauRows_robinsonSchensted_fst _)

/-- Defining row-length list formula for `Equiv.Perm.growthDiagram`. -/
theorem growthDiagram_def {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω i k).rowLens =
      (TauCeti.robinsonSchensted
        (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide ((x : ℕ) < k))).1.map
          List.length := by
  simp [growthDiagram, growthWord, List.rowLens_tableauShape]

/-- Row length `r` of `growthDiagram ω i k` equals the length of row `r` of the insertion
tableau of the filtered prefix word. -/
theorem rowLen_growthDiagram {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k r : ℕ) :
    (growthDiagram ω i k).rowLen r =
      ((TauCeti.robinsonSchensted
        (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide ((x : ℕ) < k))).1.getD r
          []).length := by
  have h : ∀ L : List (List (Fin n)), (L.map List.length).getD r 0 = (L.getD r []).length :=
    fun L ↦ by cases hL : L[r]? <;> simp [List.getD_eq_getElem?_getD, hL]
  rw [← YoungDiagram.getD_rowLens, growthDiagram_def, h]

private lemma rowLen_growthDiagram_word {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k r : ℕ) :
    (growthDiagram ω i k).rowLen r =
      ((TauCeti.robinsonSchensted (growthWord ω i k)).1.getD r []).length :=
  rowLen_growthDiagram ω i k r

private lemma growthDiagram_eq_of_rows_eq {n : ℕ} {ω : Equiv.Perm (Fin n)} {i₁ k₁ i₂ k₂ : ℕ}
    (h : (TauCeti.robinsonSchensted (growthWord ω i₁ k₁)).1 =
      (TauCeti.robinsonSchensted (growthWord ω i₂ k₂)).1) :
    growthDiagram ω i₁ k₁ = growthDiagram ω i₂ k₂ :=
  YoungDiagram.rowLen_injective (funext fun r ↦ by
    rw [rowLen_growthDiagram_word, rowLen_growthDiagram_word, h])

/-- Height `colLen 0` of `growthDiagram ω i k` equals `List.lds` of the filtered prefix word. -/
theorem colLen_zero_growthDiagram {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω i k).colLen 0 =
      (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide ((x : ℕ) < k)).lds := by
  rw [← YoungDiagram.length_rowLens, growthDiagram_def, List.length_map,
    ← List.lds_eq_length_robinsonSchensted_fst]

/-- Cell count of `growthDiagram ω i k`. -/
theorem card_growthDiagram {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω i k).card =
      (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide ((x : ℕ) < k)).length := by
  simp only [growthDiagram, growthWord, List.card_tableauShape]
  exact (TauCeti.flatten_robinsonSchensted_fst_perm _).length_eq

/-- Finset cell-count formula for `growthDiagram ω i k`. -/
theorem card_growthDiagram_eq_finset {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω i k).card =
      (Finset.univ.filter fun a : Fin n ↦ a.1 < i ∧ (ω a : ℕ) < k).card := by
  rw [card_growthDiagram]
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases hi : i < n
    · rw [show (List.ofFn ω).take (i + 1) = (List.ofFn ω).take i ++ [ω ⟨i, hi⟩] by
        simp [List.take_succ_eq_append_getElem, hi], List.filter_append, List.length_append, ih]
      simp only [Finset.card_filter]
      have hstep (a : Fin n) : (if a.1 < i + 1 ∧ (ω a : ℕ) < k then 1 else 0) =
          (if a.1 < i ∧ (ω a : ℕ) < k then 1 else 0) +
            if a = ⟨i, hi⟩ then (if (ω ⟨i, hi⟩ : ℕ) < k then 1 else 0) else 0 := by
        by_cases ha : a = ⟨i, hi⟩
        · subst ha; simp
        · have hne : a.1 ≠ i := fun h ↦ ha (Fin.ext h)
          simp [ha, le_iff_lt_or_eq, hne]
      simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hlt : (ω ⟨i, hi⟩ : ℕ) < k <;> simp [hlt]
    · rw [List.take_of_length_le (by simp; omega)] at ih
      rw [List.take_of_length_le (by simp; omega), ih]
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Left boundary of `growthDiagram`. -/
@[simp] theorem growthDiagram_zero_left {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : ℕ) :
    growthDiagram ω 0 k = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun r ↦ by simp [rowLen_growthDiagram_word, growthWord])

/-- Bottom boundary of `growthDiagram`. -/
@[simp] theorem growthDiagram_zero_right {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : ℕ) :
    growthDiagram ω i 0 = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun r ↦ by simp [rowLen_growthDiagram_word, growthWord])

/-- Full `(n, n)` diagram equals the RSK shape of `ω`. -/
theorem growthDiagram_n_n {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    growthDiagram ω n n = YoungDiagram.ofPartition (TauCeti.rsk n ω).1 := by
  have hrow : (growthDiagram ω n n).rowLens =
      (YoungDiagram.ofPartition (TauCeti.rsk n ω).1).rowLens := by
    rw [growthDiagram_def, Equiv.Perm.rowLens_ofPartition_rsk_apply,
      List.take_of_length_le (by simp),
      List.filter_eq_self.mpr fun x _ ↦ decide_eq_true x.isLt]
  exact YoungDiagram.rowLen_injective (funext fun r ↦ by
    rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens, hrow])

private lemma growthRows_succ_left {n : ℕ} (ω : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n)
    (k : ℕ) :
    (TauCeti.robinsonSchensted (growthWord ω (i + 1) k)).1 =
      if (ω ⟨i, hi⟩ : ℕ) < k then
        TauCeti.rowInsert (ω ⟨i, hi⟩) (TauCeti.robinsonSchensted (growthWord ω i k)).1
      else (TauCeti.robinsonSchensted (growthWord ω i k)).1 := by
  rw [growthWord, growthWord, show (List.ofFn ω).take (i + 1) = (List.ofFn ω).take i ++
    [ω ⟨i, hi⟩] by simp [List.take_succ_eq_append_getElem, hi], List.filter_append]
  split_ifs with h <;> simp [h]

private lemma forall_mem_flatten_growthRows_lt {n : ℕ} (ω : Equiv.Perm (Fin n))
    (i : ℕ) (k : Fin n) :
    ∀ z ∈ (TauCeti.robinsonSchensted (growthWord ω i k.1)).1.flatten, z < k := by
  intro z hz
  rw [(TauCeti.flatten_robinsonSchensted_fst_perm _).mem_iff, growthWord, List.mem_filter,
    decide_eq_true_iff] at hz
  exact Fin.lt_def.mpr hz.2

private lemma forall_mem_headD_growthRows_le {n : ℕ} (ω : Equiv.Perm (Fin n))
    (i : ℕ) (k : Fin n) :
    ∀ z ∈ (TauCeti.robinsonSchensted (growthWord ω i k.1)).1.headD [], z ≤ k := fun z hz ↦
  (forall_mem_flatten_growthRows_lt ω i k z (by
    cases h : (TauCeti.robinsonSchensted (growthWord ω i k.1)).1 <;> simp_all)).le

private lemma growthRows_succ_right {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : ℕ) (k : Fin n) :
    (k ∉ (List.ofFn ω).take i →
      (TauCeti.robinsonSchensted (growthWord ω i (k.1 + 1))).1 =
        (TauCeti.robinsonSchensted (growthWord ω i k.1)).1) ∧
    (k ∈ (List.ofFn ω).take i →
      ∃ s ≤ (TauCeti.robinsonSchensted (growthWord ω i k.1)).1.length,
        (TauCeti.robinsonSchensted (growthWord ω i (k.1 + 1))).1 =
          TauCeti.appendToRow k s (TauCeti.robinsonSchensted (growthWord ω i k.1)).1) := by
  have hw : (List.ofFn ω).Nodup := List.nodup_ofFn.mpr ω.injective
  induction i with
  | zero => simp [growthWord]
  | succ i ih =>
    by_cases hi : i < n
    · have htake : (List.ofFn ω).take (i + 1) = (List.ofFn ω).take i ++ [ω ⟨i, hi⟩] := by
        simp [List.take_succ_eq_append_getElem, hi]
      have hnot : ω ⟨i, hi⟩ ∉ (List.ofFn ω).take i := fun h ↦ List.disjoint_take_drop hw
        le_rfl h (List.mem_drop_iff_getElem.mpr ⟨0, by simp [hi], by simp⟩)
      have hA := forall_mem_flatten_growthRows_lt ω i k
      rw [growthRows_succ_left ω hi, growthRows_succ_left ω hi, htake]
      simp only [List.mem_append, List.mem_singleton]
      rcases lt_trichotomy (ω ⟨i, hi⟩ : ℕ) k.1 with hlt | heq | hgt
      · have hne : k ≠ ω ⟨i, hi⟩ := fun h ↦ by simp [h] at hlt
        simp only [hlt, show (ω ⟨i, hi⟩ : ℕ) < k.1 + 1 by omega, ↓reduceIte, hne, or_false]
        refine ⟨fun hk ↦ by rw [ih.1 hk], fun hk ↦ ?_⟩
        obtain ⟨s, hs, hrows⟩ := ih.2 hk
        exact ⟨if TauCeti.rowInsertIndex (ω ⟨i, hi⟩)
            (TauCeti.robinsonSchensted (growthWord ω i k.1)).1 = s then s + 1 else s,
          TauCeti.le_length_rowInsert _ hs,
          by rw [hrows]; exact TauCeti.rowInsert_appendToRow (Fin.lt_def.mpr hlt) hA⟩
      · have hk : ω ⟨i, hi⟩ = k := Fin.ext heq
        simp only [heq, lt_irrefl, show (k : ℕ) < k.1 + 1 by omega, ↓reduceIte]
        rw [hk] at hnot ⊢
        simp only [or_true, not_true_eq_false, IsEmpty.forall_iff, forall_const, true_and]
        exact ⟨0, Nat.zero_le _, by
          rw [ih.1 hnot]
          exact TauCeti.rowInsert_of_forall_le (forall_mem_headD_growthRows_le ω i k)⟩
      · have hne : k ≠ ω ⟨i, hi⟩ := fun h ↦ by simp [h] at hgt
        simp only [show ¬ (ω ⟨i, hi⟩ : ℕ) < k.1 by omega,
          show ¬ (ω ⟨i, hi⟩ : ℕ) < k.1 + 1 by omega, ↓reduceIte, hne, or_false]
        exact ih
    · have htake : (List.ofFn ω).take (i + 1) = (List.ofFn ω).take i := by
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
      simpa [growthWord, htake] using ih

/-- Horizontal monotonicity of `growthDiagram`. -/
theorem growthDiagram_mono_left {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    growthDiagram ω i k ≤ growthDiagram ω (i + 1) k := by
  by_cases hi : i < n
  · refine YoungDiagram.le_iff_forall_rowLen_le.mpr fun r ↦ ?_
    rw [rowLen_growthDiagram_word, rowLen_growthDiagram_word, growthRows_succ_left ω hi]
    split_ifs with hlt
    · rw [TauCeti.length_getD_rowInsert]; omega
    · exact le_rfl
  · exact (growthDiagram_eq_of_rows_eq (by
      simp only [growthWord, List.take_of_length_le (show (List.ofFn ω).length ≤ i by simp; omega),
        List.take_of_length_le (show (List.ofFn ω).length ≤ i + 1 by simp; omega)])).ge

/-- Vertical monotonicity of `growthDiagram`. -/
theorem growthDiagram_mono_right {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    growthDiagram ω i k ≤ growthDiagram ω i (k + 1) := by
  by_cases hk : k < n
  · refine YoungDiagram.le_iff_forall_rowLen_le.mpr fun r ↦ ?_
    rw [rowLen_growthDiagram_word, rowLen_growthDiagram_word]
    obtain ⟨h1, h2⟩ := growthRows_succ_right ω i ⟨k, hk⟩
    by_cases hmem : (⟨k, hk⟩ : Fin n) ∈ (List.ofFn ω).take i
    · obtain ⟨s, hs, hrows⟩ := h2 hmem
      rw [hrows, TauCeti.getD_appendToRow _ hs r]; split_ifs with h <;> [subst h; skip] <;> simp
    · rw [h1 hmem]
  · exact (growthDiagram_eq_of_rows_eq (congrArg (fun L ↦ (TauCeti.robinsonSchensted L).1) (by
      simp only [growthWord]; congr 1; ext x; simp only [decide_eq_decide]; omega))).ge

/-- Adding one column increases the size of `growthDiagram` by at most `1`. -/
theorem card_growthDiagram_succ_left_le {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω (i + 1) k).card ≤ (growthDiagram ω i k).card + 1 := by
  rw [card_growthDiagram_eq_finset, card_growthDiagram_eq_finset]
  by_cases hi : i < n
  · exact (Finset.card_le_card (Finset.subset_iff.mpr fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff] at ha ⊢; omega)).trans (Finset.card_insert_le ⟨i, hi⟩ _)
  · exact (Finset.card_le_card fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega).trans
      (Nat.le_succ _)

/-- Raising the value threshold by one increases the size of `growthDiagram` by at most `1`. -/
theorem card_growthDiagram_succ_right_le {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω i (k + 1)).card ≤ (growthDiagram ω i k).card + 1 := by
  rw [card_growthDiagram_eq_finset, card_growthDiagram_eq_finset]
  by_cases hk : k < n
  · refine (Finset.card_le_card fun a ha ↦ ?_).trans (Finset.card_insert_le (ω.symm ⟨k, hk⟩) _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at ha ⊢
    exact (Nat.lt_succ_iff_lt_or_eq.mp ha.2).elim (fun h1 ↦ Or.inr ⟨ha.1, h1⟩)
      fun h1 ↦ Or.inl (ω.eq_symm_apply.mpr (Fin.ext h1))
  · exact (Finset.card_le_card fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨ha.1, by omega⟩).trans (Nat.le_succ _)

/-- Every unit square `(i, k)` of `growthDiagram ω` is a valid forward square. -/
theorem isFominForwardSquare_growthDiagram {n : ℕ} (ω : Equiv.Perm (Fin n))
    {i k : ℕ} (hi : i < n) (hk : k < n) :
    YoungDiagram.IsFominForwardSquare (growthDiagram ω i k) (growthDiagram ω (i + 1) k)
      (growthDiagram ω i (k + 1)) (decide (ω ⟨i, hi⟩ = ⟨k, hk⟩)) := by
  refine ⟨⟨growthDiagram_mono_left ω i k, card_growthDiagram_succ_left_le ω i k⟩,
    ⟨growthDiagram_mono_right ω i k, card_growthDiagram_succ_right_le ω i k⟩, fun hb ↦ ?_⟩
  have hval : ω ⟨i, hi⟩ = ⟨k, hk⟩ := of_decide_eq_true hb
  have hw : (List.ofFn ω).Nodup := List.nodup_ofFn.mpr ω.injective
  have hnot : (⟨k, hk⟩ : Fin n) ∉ (List.ofFn ω).take i := fun h ↦ by
    rw [← hval] at h
    exact List.disjoint_take_drop hw le_rfl h
      (List.mem_drop_iff_getElem.mpr ⟨0, by simp [hi], by simp⟩)
  exact ⟨(growthDiagram_eq_of_rows_eq (by rw [growthRows_succ_left ω hi k]; simp [hval])).symm,
    (growthDiagram_eq_of_rows_eq ((growthRows_succ_right ω i ⟨k, hk⟩).1 hnot)).symm⟩

/-- **Fomin's forward local rule holds at every unit square of `Equiv.Perm.growthDiagram`.** -/
theorem growthDiagram_succ_succ {n : ℕ} (ω : Equiv.Perm (Fin n)) {i k : ℕ}
    (hi : i < n) (hk : k < n) :
    growthDiagram ω (i + 1) (k + 1) =
      YoungDiagram.fominForward (growthDiagram ω i k) (growthDiagram ω (i + 1) k)
        (growthDiagram ω i (k + 1)) (decide (ω ⟨i, hi⟩ = ⟨k, hk⟩)) := by
  set bl := growthDiagram ω i k; set br := growthDiagram ω (i + 1) k
  set tl := growthDiagram ω i (k + 1); set tr := growthDiagram ω (i + 1) (k + 1)
  have hw : (List.ofFn ω).Nodup := List.nodup_ofFn.mpr ω.injective
  have hnot : ω ⟨i, hi⟩ ∉ (List.ofFn ω).take i := fun h ↦
    List.disjoint_take_drop hw le_rfl h (List.mem_drop_iff_getElem.mpr ⟨0, by simp [hi], by simp⟩)
  rcases lt_trichotomy (ω ⟨i, hi⟩ : ℕ) k with hlt | heq | hgt
  · have hne : ω ⟨i, hi⟩ ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hlt
    rw [decide_eq_false hne]
    obtain ⟨G₁, G₂⟩ := growthRows_succ_right ω i ⟨k, hk⟩
    by_cases hkmem : (⟨k, hk⟩ : Fin n) ∈ (List.ofFn ω).take i
    · obtain ⟨s, hs, htl_rows⟩ := G₂ hkmem
      change (TauCeti.robinsonSchensted (growthWord ω i (k + 1))).1 =
        TauCeti.appendToRow ⟨k, hk⟩ s (TauCeti.robinsonSchensted (growthWord ω i k)).1 at htl_rows
      set Rbl := (TauCeti.robinsonSchensted (growthWord ω i k)).1
      set r₀ := TauCeti.rowInsertIndex (ω ⟨i, hi⟩) Rbl
      have hT_bl := TauCeti.isTableauRows_robinsonSchensted_fst (growthWord ω i k)
      have hbr_rows : (TauCeti.robinsonSchensted (growthWord ω (i + 1) k)).1 =
          TauCeti.rowInsert (ω ⟨i, hi⟩) Rbl := by
        simpa [Rbl, hlt] using growthRows_succ_left ω hi k
      have htr_rows : (TauCeti.robinsonSchensted (growthWord ω (i + 1) (k + 1))).1 =
          TauCeti.appendToRow ⟨k, hk⟩ (if r₀ = s then s + 1 else s)
            (TauCeti.rowInsert (ω ⟨i, hi⟩) Rbl) := by
        have h1 := growthRows_succ_left ω hi (k + 1)
        simp only [show (ω ⟨i, hi⟩ : ℕ) < k + 1 by omega, ↓reduceIte] at h1
        rw [h1, htl_rows]
        exact TauCeti.rowInsert_appendToRow (Fin.lt_def.mpr hlt)
          (forall_mem_flatten_growthRows_lt ω i ⟨k, hk⟩)
      have hbr_row (j : ℕ) : br.rowLen j = bl.rowLen j + if j = r₀ then 1 else 0 := by
        rw [rowLen_growthDiagram_word, rowLen_growthDiagram_word, hbr_rows,
          TauCeti.length_getD_rowInsert]
      have htl_row (j : ℕ) : tl.rowLen j = bl.rowLen j + if j = s then 1 else 0 := by
        rw [rowLen_growthDiagram_word, rowLen_growthDiagram_word, htl_rows,
          TauCeti.getD_appendToRow _ hs]
        split_ifs with h <;> [subst h; skip] <;> simp [Rbl]
      have htr_row (j : ℕ) : tr.rowLen j =
          br.rowLen j + if j = (if r₀ = s then s + 1 else s) then 1 else 0 := by
        rw [rowLen_growthDiagram_word, rowLen_growthDiagram_word, htr_rows, ← hbr_rows,
          TauCeti.getD_appendToRow _ (by
            simpa [hbr_rows] using TauCeti.le_length_rowInsert (ω ⟨i, hi⟩) hs)]
        by_cases hj : j = (if r₀ = s then s + 1 else s) <;> simp [hj, hbr_rows]
      by_cases hrs : r₀ = s
      · subst hrs
        have hbl_add : YoungDiagram.IsAddable bl (r₀, bl.rowLen r₀) := by
          refine YoungDiagram.isAddable_iff_rowLen.mpr ⟨rfl, fun i' hi' ↦ ?_⟩
          have heq_r : TauCeti.rowInsertIndex (ω ⟨i, hi⟩) Rbl = i' + 1 := hi'
          rw [rowLen_growthDiagram_word, rowLen_growthDiagram_word, show r₀ = i' + 1 from hi']
          exact TauCeti.length_getD_succ_lt_of_rowInsertIndex_eq_succ hT_bl heq_r
        have hbr_eq : br = bl.addCell (r₀, bl.rowLen r₀) :=
          YoungDiagram.rowLen_injective (funext fun j ↦ by
            rw [hbr_row, hbl_add.rowLen_addCell]; split_ifs with h1 h2 <;> simp_all [eq_comm])
        have htl_eq : tl = bl.addCell (r₀, bl.rowLen r₀) :=
          YoungDiagram.rowLen_injective (funext fun j ↦ by
            rw [htl_row, hbl_add.rowLen_addCell]; split_ifs with h1 h2 <;> simp_all [eq_comm])
        have htr_add : YoungDiagram.IsAddable br (r₀ + 1, br.rowLen (r₀ + 1)) := by
          refine YoungDiagram.isAddable_iff_rowLen.mpr ⟨rfl, fun i' hi' ↦ ?_⟩
          obtain rfl : i' = r₀ := by omega
          have hanti := bl.rowLen_anti r₀ (r₀ + 1) (Nat.le_succ _)
          rw [hbr_row r₀, hbr_row (r₀ + 1)]
          simp only [↓reduceIte, show ¬ (r₀ + 1 = r₀) by omega, Nat.add_zero]; omega
        have htr_eq : tr = br.addCell (r₀ + 1, br.rowLen (r₀ + 1)) :=
          YoungDiagram.rowLen_injective (funext fun j ↦ by
            rw [htr_row, htr_add.rowLen_addCell]; split_ifs with h1 h2 <;> simp_all [eq_comm])
        rw [hbr_eq, htl_eq, YoungDiagram.fominForward_addCell hbl_add, ← hbr_eq, htr_eq]
      · have hne_brtl : br ≠ tl := fun heq ↦ by
          have h := congrArg (·.rowLen r₀) heq; rw [hbr_row r₀, htl_row r₀] at h; simp [hrs] at h
        rw [YoungDiagram.fominForward_of_ne bl hne_brtl]
        have hle_sup : br ⊔ tl ≤ tr :=
          sup_le (growthDiagram_mono_right ω (i + 1) k) (growthDiagram_mono_left ω i (k + 1))
        have hlt_sup : br < br ⊔ tl := lt_of_le_of_ne le_sup_left fun heq ↦ by
          have hrow := YoungDiagram.rowLen_le_of_le (heq.symm ▸ le_sup_right) s
          rw [hbr_row s, htl_row s] at hrow; simp [Ne.symm hrs] at hrow
        have h1 : br.cells.card < (br ⊔ tl).cells.card :=
          Finset.card_lt_card (YoungDiagram.cells_ssubset_iff.mpr hlt_sup)
        have h2 : (br ⊔ tl).cells.card ≤ tr.cells.card := Finset.card_le_card hle_sup
        have h3 : tr.cells.card ≤ br.cells.card + 1 := card_growthDiagram_succ_right_le ω (i + 1) k
        exact (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle_sup (by omega))).symm
    · have htl_bl : tl = bl := growthDiagram_eq_of_rows_eq (G₁ hkmem)
      have hkmem' : (⟨k, hk⟩ : Fin n) ∉ (List.ofFn ω).take (i + 1) := by
        rw [show (List.ofFn ω).take (i + 1) = (List.ofFn ω).take i ++ [ω ⟨i, hi⟩] by
          simp [List.take_succ_eq_append_getElem, hi], List.mem_append, List.mem_singleton]
        exact fun h ↦ h.elim hkmem (fun h' ↦ hne h'.symm)
      have htr_br : tr = br := growthDiagram_eq_of_rows_eq
        ((growthRows_succ_right ω (i + 1) ⟨k, hk⟩).1 hkmem')
      rw [htl_bl, htr_br, YoungDiagram.fominForward_eq_of_tl_eq_bl (growthDiagram_mono_left ω i k)]
  · have hxk : ω ⟨i, hi⟩ = ⟨k, hk⟩ := Fin.ext heq
    rw [decide_eq_true hxk, YoungDiagram.fominForward_true]
    have htr_rows : (TauCeti.robinsonSchensted (growthWord ω (i + 1) (k + 1))).1 =
        TauCeti.appendToRow ⟨k, hk⟩ 0 (TauCeti.robinsonSchensted (growthWord ω i k)).1 := by
      have h1 := growthRows_succ_left ω hi (k + 1)
      simp only [show (ω ⟨i, hi⟩ : ℕ) < k + 1 by omega, ↓reduceIte] at h1
      rw [h1, hxk, (growthRows_succ_right ω i ⟨k, hk⟩).1 (by simpa [hxk] using hnot)]
      exact TauCeti.rowInsert_of_forall_le (forall_mem_headD_growthRows_le ω i ⟨k, hk⟩)
    have hadd0 : YoungDiagram.IsAddable bl (0, bl.rowLen 0) :=
      YoungDiagram.isAddable_iff_rowLen.mpr ⟨rfl, fun _ _ ↦ by omega⟩
    apply YoungDiagram.rowLen_injective; ext r
    rw [rowLen_growthDiagram_word, htr_rows, TauCeti.getD_appendToRow _ (Nat.zero_le _),
      hadd0.rowLen_addCell]
    split_ifs with h1 h2
    · simp [h1, bl, rowLen_growthDiagram_word]
    · omega
    · omega
    · simp [bl, rowLen_growthDiagram_word]
  · have hne : ω ⟨i, hi⟩ ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hgt
    have hbr_bl : br = bl := growthDiagram_eq_of_rows_eq
      ((growthRows_succ_left ω hi k).trans (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)))
    have htr_tl : tr = tl := growthDiagram_eq_of_rows_eq
      ((growthRows_succ_left ω hi (k + 1)).trans (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)))
    rw [decide_eq_false hne, hbr_bl, htr_tl,
      YoungDiagram.fominForward_eq_of_br_eq_bl (growthDiagram_mono_right ω i k)]

/-- A grid point `(i, k) : ℕ × ℕ` is a vertex of the Ferrers board `F : Fin n → Fin n → Prop`
when `i ≤ n`, `k ≤ n`, and every unit square `(a, b)` with `a < i` and `b < k` belongs to `F`. -/
def IsBoardVertex {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) : Prop :=
  i ≤ n ∧ k ≤ n ∧ ∀ a : Fin n, a.1 < i → ∀ b : Fin n, b.1 < k → F a b

/-- Defining formula for `Equiv.Perm.IsBoardVertex`. -/
theorem isBoardVertex_def {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) :
    IsBoardVertex F i k ↔ i ≤ n ∧ k ≤ n ∧ ∀ a : Fin n, a.1 < i → ∀ b : Fin n, b.1 < k → F a b :=
  Iff.rfl

@[simp, grind =]
theorem isBoardVertex_iff {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) :
    IsBoardVertex F i k ↔ i ≤ n ∧ k ≤ n ∧ ∀ a : Fin n, a.1 < i → ∀ b : Fin n, b.1 < k → F a b :=
  Iff.rfl

/-- A grid point `(i, k)` lies on the northeast boundary of `F` when it is a board vertex that
is not the bottom-left corner of any square in `F`. -/
def IsNEBoundaryVertex {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) : Prop :=
  IsBoardVertex F i k ∧ ¬ ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩

/-- Defining formula for `Equiv.Perm.IsNEBoundaryVertex`. -/
theorem isNEBoundaryVertex_def {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) :
    IsNEBoundaryVertex F i k ↔
      IsBoardVertex F i k ∧ ¬ ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩ :=
  Iff.rfl

@[simp, grind =]
theorem isNEBoundaryVertex_iff {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) :
    IsNEBoundaryVertex F i k ↔
      IsBoardVertex F i k ∧ ¬ ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩ :=
  Iff.rfl

private lemma isBoardVertex_succ_succ_of_mem {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) {i k : ℕ} (hi : i < n) (hk : k < n) (hFik : F ⟨i, hi⟩ ⟨k, hk⟩) :
    IsBoardVertex F (i + 1) (k + 1) :=
  ⟨hi, hk, fun a ha b hb ↦ hF (show a ≤ ⟨i, hi⟩ from Nat.lt_succ_iff.mp ha)
    (show b ≤ ⟨k, hk⟩ from Nat.lt_succ_iff.mp hb) hFik⟩

/-- Any board vertex `(i, k)` can be extended diagonally northeast to an `IsNEBoundaryVertex`
`(i', k')` with `growthDiagram ω i k ≤ growthDiagram ω i' k'`. -/
theorem exists_isNEBoundaryVertex_ge {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    (ω : Equiv.Perm (Fin n)) {i k : ℕ} (hik : IsBoardVertex F i k) :
    ∃ i' k', i ≤ i' ∧ k ≤ k' ∧ IsNEBoundaryVertex F i' k' ∧
      growthDiagram ω i k ≤ growthDiagram ω i' k' := by
  classical
  have aux : ∀ d' i k, (n - i) + (n - k) = d' → IsBoardVertex F i k →
      ∃ i' k', i ≤ i' ∧ k ≤ k' ∧ IsNEBoundaryVertex F i' k' ∧
        growthDiagram ω i k ≤ growthDiagram ω i' k' := fun d' ↦ by
    induction d' using Nat.strong_induction_on with
    | ind d' ih =>
      intro i k hd hik
      by_cases hmem : ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩
      · obtain ⟨hi, hk, hFik⟩ := hmem
        obtain ⟨i', k', hi', hk', hne, hle⟩ := ih ((n - (i + 1)) + (n - (k + 1)))
          (by omega) (i + 1) (k + 1) rfl (isBoardVertex_succ_succ_of_mem hF hi hk hFik)
        exact ⟨i', k', by omega, by omega, hne,
          ((growthDiagram_mono_left ω i k).trans (growthDiagram_mono_right ω (i + 1) k)).trans hle⟩
      · exact ⟨i, k, le_rfl, le_rfl, ⟨hik, hmem⟩, le_rfl⟩
  exact aux ((n - i) + (n - k)) i k rfl hik

/-- Concrete `Fin 3` witness verifying `growthDiagram` on `213` (`Equiv.swap 0 1`) at `(3, 3)`. -/
theorem growthDiagram_witness_fin3 :
    (growthDiagram (Equiv.swap (0 : Fin 3) 1) 3 3).card = 3 ∧
      (growthDiagram (Equiv.swap (0 : Fin 3) 1) 3 3).colLen 0 = 2 := by
  have hcard : (growthDiagram (Equiv.swap (0 : Fin 3) 1) 3 3).card = 3 := by
    rw [card_growthDiagram_eq_finset]
    decide
  refine ⟨hcard, ?_⟩
  rw [colLen_zero_growthDiagram]
  have hw : ((List.ofFn (Equiv.swap (0 : Fin 3) 1)).take 3).filter
      (fun x : Fin 3 ↦ decide ((x : ℕ) < 3)) = [1, 0, 2] := by
    decide
  rw [hw]
  refine le_antisymm (List.lds_le_iff.mpr fun s hs hgt ↦ ?_) ?_
  · by_contra hlt
    have hlen : s.length = 3 := by
      have := hs.length_le
      simp at this
      omega
    have hseq : s = [1, 0, 2] := hs.eq_of_length hlen
    subst hseq
    have hp := List.sortedGT_iff_pairwise.mp hgt
    simp at hp
  · refine List.sublist_length_le_lds (s := [(1 : Fin 3), 0]) (by decide) ?_
    simp [List.sortedGT_iff_pairwise]

end Equiv.Perm

namespace YoungDiagram

/-- Concrete witness for Fomin's forward/backward local rules on a nontrivial `2`-box square. -/
theorem fominForward_witness :
    let bl : YoungDiagram := ⊥
    let br : YoungDiagram := bl.addCell (0, 0)
    IsFominForwardSquare bl br br false ∧
      fominForward bl br br false = br.addCell (1, 0) ∧
      fominBackward br br (br.addCell (1, 0)) = (bl, false) := by
  intro bl br
  have hadd0 : IsAddable bl (0, 0) :=
    isAddable_iff_rowLen.mpr ⟨by simp [bl], fun _ hi' ↦ by omega⟩
  have hsq : IsFominForwardSquare bl br br false := by
    refine ⟨⟨le_addCell _ _, ?_⟩, ⟨le_addCell _ _, ?_⟩, fun h ↦ by cases h⟩ <;>
      simp [br, hadd0.card_addCell]
  have hrow1 : br.rowLen 1 = 0 := by
    simp [br, hadd0.rowLen_addCell, bl]
  have hfwd : fominForward bl br br false = br.addCell (1, 0) := by
    rw [show br = bl.addCell (0, 0) from rfl, fominForward_addCell hadd0, hrow1]
  refine ⟨hsq, hfwd, ?_⟩
  rw [← hfwd]
  exact fominBackward_fominForward hsq

end YoungDiagram
