module

public import PaperLib.SetTheory.Game.Short

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.SetTheory.Ordinal.Family

/-!
# Impartial Games, Nim Heaps, and the Sprague–Grundy and Bouton Theorems

This module develops the theory of *impartial* combinatorial pre-games, transfinite Nim heaps, the
bounded ordinal minimum-excluded-value (`Ordinal.mex`) Grundy function, the transfinite
Sprague–Grundy theorem, and Bouton's bitwise exclusive-or theorem for finite Nim sums:

- **Impartial pre-games (`SetTheory.PGame.IsImpartial`)**: inductive typeclass predicate,
  subposition descent, symmetric constructor `IsImpartial.of_symm`, algebraic closure, Two-Outcome
  Dichotomy (`x.Equiv 0 ∨ x.Fuzzy 0`), and Characteristic-2 Involution (`(x + x).Equiv 0`,
  `x.Equiv y ↔ (x + y).Equiv 0`).
- **Ordinal `mex`, Nim heaps, and Sprague–Grundy & Bouton Theorems**: bounded `Ordinal.mex` on
  `[Small.{u} s]` sets, transfinite Nim heaps `SetTheory.PGame.nim`, recursive Grundy value
  `SetTheory.PGame.grundy`, Conway classification of Nim heaps, `x.Equiv (nim x.grundy)` for all
  impartial `x`, and Bouton's XOR formula `(nim a + nim b).grundy = (a ^^^ b : ℕ)`.

## Main declarations

- `SetTheory.PGame.IsImpartial`, `SetTheory.PGame.isImpartial_iff`,
  `SetTheory.PGame.IsImpartial.of_symm`, `SetTheory.PGame.IsImpartial.equiv_zero_or_fuzzy_zero`,
  `SetTheory.PGame.IsImpartial.add_self_equiv_zero`,
  `SetTheory.PGame.IsImpartial.equiv_iff_add_equiv_zero`: impartial pre-games, dichotomy, and
  involution laws.
- `Ordinal.mex`, `Ordinal.mex_eq_iff`, `SetTheory.PGame.nim`, `SetTheory.PGame.grundy`,
  `SetTheory.PGame.nim_equiv_iff`, `SetTheory.PGame.nim_fuzzy_iff`: ordinal `mex`, Nim heaps,
  Grundy value, and Nim classification.
- `SetTheory.PGame.IsImpartial.equiv_nim_grundy`,
  `SetTheory.PGame.IsImpartial.existsUnique_equiv_nim`, `SetTheory.PGame.grundy_le_birthday`,
  `SetTheory.PGame.grundy_nim_add_nim`, `SetTheory.PGame.nim_add_nim_equiv`,
  `SetTheory.PGame.IsImpartial.grundy_add_of_natCast`,
  `SetTheory.PGame.IsImpartial.exists_nat_grundy_add_of_isShort`: Sprague–Grundy and Bouton
  theorems.
-/

@[expose] public noncomputable section

universe u

/-! ### 1. Impartial pre-games -/

namespace SetTheory.PGame

/-- A pre-game `x` is *impartial* if `(-x).Equiv x` and all Left and Right options are impartial. -/
@[class] inductive IsImpartial : PGame.{u} → Prop
  | mk {x : PGame.{u}} (hneg : (-x).Equiv x)
      (hL : ∀ i, IsImpartial (x.moveLeft i))
      (hR : ∀ j, IsImpartial (x.moveRight j)) : IsImpartial x

/-- `IsImpartial x` holds iff `(-x).Equiv x` and all Left and Right options of `x` are impartial. -/
theorem isImpartial_iff {x : PGame.{u}} :
    IsImpartial x ↔
      (-x).Equiv x ∧ (∀ i, IsImpartial (x.moveLeft i)) ∧ (∀ j, IsImpartial (x.moveRight j)) :=
  ⟨fun h ↦ by cases h with | mk hneg hL hR => exact ⟨hneg, hL, hR⟩,
    fun ⟨hneg, hL, hR⟩ ↦ IsImpartial.mk hneg hL hR⟩

/-- Constructor-level characterization of impartial pre-games on `PGame.mk xl xr xL xR`. -/
theorem isImpartial_mk_iff {xl xr : Type u} {xL : xl → PGame.{u}} {xR : xr → PGame.{u}} :
    IsImpartial (PGame.mk xl xr xL xR) ↔
      (-(PGame.mk xl xr xL xR)).Equiv (PGame.mk xl xr xL xR) ∧
        (∀ i, IsImpartial (xL i)) ∧ (∀ j, IsImpartial (xR j)) := by
  simpa only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk] using
    isImpartial_iff (x := PGame.mk xl xr xL xR)

/-- The negation of an impartial pre-game `x` is Conway-equivalent to `x`. -/
theorem IsImpartial.neg_equiv_self (x : PGame.{u}) [h : IsImpartial x] : (-x).Equiv x :=
  (isImpartial_iff.mp h).1

/-- An impartial pre-game `x` is Conway-equivalent to its negation `-x`. -/
theorem IsImpartial.equiv_neg_self (x : PGame.{u}) [IsImpartial x] : x.Equiv (-x) :=
  (IsImpartial.neg_equiv_self x).symm

/-- Every Left option of an impartial pre-game is impartial. -/
theorem IsImpartial.moveLeft (x : PGame.{u}) [h : IsImpartial x] (i : x.LeftMoves) :
    IsImpartial (x.moveLeft i) := (isImpartial_iff.mp h).2.1 i

/-- Typeclass instance propagating `IsImpartial` to every Left option `x.moveLeft i`. -/
instance instIsImpartialMoveLeft (x : PGame.{u}) [IsImpartial x] (i : x.LeftMoves) :
    IsImpartial (x.moveLeft i) := IsImpartial.moveLeft x i

/-- Every Right option of an impartial pre-game is impartial. -/
theorem IsImpartial.moveRight (x : PGame.{u}) [h : IsImpartial x] (j : x.RightMoves) :
    IsImpartial (x.moveRight j) := (isImpartial_iff.mp h).2.2 j

/-- Typeclass instance propagating `IsImpartial` to every Right option `x.moveRight j`. -/
instance instIsImpartialMoveRight (x : PGame.{u}) [IsImpartial x] (j : x.RightMoves) :
    IsImpartial (x.moveRight j) := IsImpartial.moveRight x j

/-- Every immediate option of an impartial pre-game is impartial. -/
theorem IsImpartial.of_isOption {x y : PGame.{u}} (h : IsOption x y) [IsImpartial y] :
    IsImpartial x := by
  rcases isOption_iff.mp h with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact IsImpartial.moveLeft y i
  · exact IsImpartial.moveRight y j

/-- Every subsequent subposition of an impartial pre-game is impartial. -/
theorem IsImpartial.of_subsequent {x y : PGame.{u}} (h : Subsequent x y) [hy : IsImpartial y] :
    IsImpartial x := by
  revert hy
  rw [subsequent_def] at h
  induction h with
  | single hxy => intro hy; exact @IsImpartial.of_isOption _ _ hxy hy
  | @tail z w _ hzw ih => intro hw; exact @ih (@IsImpartial.of_isOption z w hzw hw)

/-- Any pre-game `PGame.mk ι ι f f` with symmetric impartial options is impartial. -/
theorem IsImpartial.of_symm {ι : Type u} (f : ι → PGame.{u}) [hf : ∀ i, IsImpartial (f i)] :
    IsImpartial (PGame.mk ι ι f f) := by
  refine isImpartial_mk_iff.mpr ⟨equiv_iff_le_and_ge.mpr ⟨?_, ?_⟩, hf, hf⟩
  · rw [neg_mk]
    refine le_of_forall_lf (fun i ↦ ?_) (fun j ↦ ?_)
    · have := hf i
      exact lf_of_le_moveLeft (y := PGame.mk ι ι f f) (i := i) (neg_equiv_self (f i)).le
    · have := hf j
      exact lf_of_moveRight_le (x := PGame.mk ι ι (fun k ↦ -(f k)) (fun k ↦ -(f k))) (j := j)
        (neg_equiv_self (f j)).le
  · rw [neg_mk]
    refine le_of_forall_lf (fun i ↦ ?_) (fun j ↦ ?_)
    · have := hf i
      exact lf_of_le_moveLeft (y := PGame.mk ι ι (fun k ↦ -(f k)) (fun k ↦ -(f k))) (i := i)
        (equiv_neg_self (f i)).le
    · have := hf j
      exact lf_of_moveRight_le (x := PGame.mk ι ι f f) (j := j) (equiv_neg_self (f j)).le

/-! ### 2. Algebraic closure, Two-Outcome Dichotomy, and Characteristic-2 Involution -/

/-- The zero pre-game `0` is impartial. -/
instance instIsImpartialZero : IsImpartial (0 : PGame.{u}) :=
  IsImpartial.mk (by rw [neg_zero]) isEmptyElim isEmptyElim

/-- Conway's pre-game `star = {0 | 0}` is impartial. -/
instance instIsImpartialStar : IsImpartial (star : PGame.{u}) :=
  IsImpartial.mk (by rw [neg_star])
    (fun i ↦ by rw [star_moveLeft]; infer_instance)
    (fun j ↦ by rw [star_moveRight]; infer_instance)

/-- Negation preserves impartiality of pre-games. -/
instance instIsImpartialNeg (x : PGame.{u}) [hx : IsImpartial x] : IsImpartial (-x) := by
  induction hx with
  | @mk x hneg _ _ ihL ihR =>
    refine IsImpartial.mk (by rw [neg_neg]; exact hneg.symm) (fun j ↦ ?_) (fun i ↦ ?_)
    · rw [moveLeft_neg']; exact ihR (toLeftMovesNeg j)
    · rw [moveRight_neg']; exact ihL (toRightMovesNeg i)

/-- `-x` is impartial if and only if `x` is impartial. -/
@[simp, grind =]
theorem isImpartial_neg_iff {x : PGame.{u}} : IsImpartial (-x) ↔ IsImpartial x :=
  ⟨fun h ↦ by simpa only [neg_neg] using @instIsImpartialNeg (-x) h,
    fun h ↦ @instIsImpartialNeg x h⟩

/-- Disjunctive sum preserves impartiality of pre-games. -/
instance instIsImpartialAdd (x y : PGame.{u}) [hx : IsImpartial x] [hy : IsImpartial y] :
    IsImpartial (x + y) := by
  induction hx generalizing y with
  | @mk x hxneg hxL hxR ihxL ihxR =>
    induction hy with
    | @mk y hyneg hyL hyR ihyL ihyR =>
      have hy_imp : IsImpartial y := IsImpartial.mk hyneg hyL hyR
      refine IsImpartial.mk (by rw [neg_add]; exact hxneg.add_congr hyneg)
        (forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_⟩)
        (forall_rightMoves_add.mpr ⟨fun j ↦ ?_, fun j' ↦ ?_⟩)
      · rw [add_moveLeft_inl]; exact @ihxL i y hy_imp
      · rw [add_moveLeft_inr]; exact ihyL i'
      · rw [add_moveRight_inl]; exact @ihxR j y hy_imp
      · rw [add_moveRight_inr]; exact ihyR j'

/-- Subtraction `x - y` preserves impartiality of pre-games. -/
instance instIsImpartialSub (x y : PGame.{u}) [IsImpartial x] [IsImpartial y] :
    IsImpartial (x - y) := by
  rw [sub_eq_add_neg]; infer_instance

/-- Structural relabelling transports `IsImpartial` forward. -/
theorem Relabelling.isImpartial {x y : PGame.{u}} (r : Relabelling x y) [hx : IsImpartial x] :
    IsImpartial y := by
  induction hx generalizing y with
  | @mk x hneg _ _ ihL ihR =>
    exact IsImpartial.mk (r.negCongr.symm.equiv.trans (hneg.trans r.equiv))
      (fun i ↦ ihL (r.equivLeft.symm i) (r.moveLeftSymm i))
      (fun j ↦ ihR (r.equivRight.symm j) (r.moveRight j))

/-- Structurally relabelled pre-games are simultaneously impartial or non-impartial. -/
theorem Relabelling.isImpartial_iff {x y : PGame.{u}} (r : Relabelling x y) :
    IsImpartial x ↔ IsImpartial y :=
  ⟨fun h ↦ @r.isImpartial x y h, fun h ↦ @r.symm.isImpartial y x h⟩

/-- The unit pre-game `1` is not impartial. -/
theorem not_isImpartial_one : ¬ IsImpartial (1 : PGame.{u}) := fun h ↦
  not_equiv_of_lt (neg_one_lt_zero.trans zero_lt_one) (@IsImpartial.neg_equiv_self 1 h)

/-- Non-vacuity witness on nontrivial `PGame.{u}`: there exists an impartial pre-game. -/
theorem exists_isImpartial : ∃ x : PGame.{u}, IsImpartial x := ⟨star, inferInstance⟩

/-- Non-tautology witness on nontrivial `PGame.{u}`: there exists a non-impartial pre-game. -/
theorem exists_not_isImpartial : ∃ x : PGame.{u}, ¬ IsImpartial x := ⟨1, not_isImpartial_one⟩

/-- No impartial pre-game is strictly positive (`0 < x`). -/
theorem IsImpartial.not_zero_lt (x : PGame.{u}) [IsImpartial x] : ¬ 0 < x := by
  intro h
  have hneg : -x < 0 := by simpa only [neg_zero] using neg_lt_neg_iff.mpr h
  exact lt_asymm h (((neg_equiv_self x).lt_congr (Equiv.refl 0)).mp hneg)

/-- No impartial pre-game is strictly negative (`x < 0`). -/
theorem IsImpartial.not_lt_zero (x : PGame.{u}) [IsImpartial x] : ¬ x < 0 := by
  intro h
  have hpos : 0 < -x := by simpa only [neg_zero] using neg_lt_neg_iff.mpr h
  exact IsImpartial.not_zero_lt (-x) hpos

/-- **Two-Outcome Dichotomy.** Every impartial pre-game `x` satisfies `x.Equiv 0 ∨ x.Fuzzy 0`. -/
theorem IsImpartial.equiv_zero_or_fuzzy_zero (x : PGame.{u}) [IsImpartial x] :
    x.Equiv 0 ∨ x.Fuzzy 0 := by
  rcases zero_lt_or_lt_zero_or_equiv_zero_or_fuzzy_zero x with h | h | h | h
  · exact (not_zero_lt x h).elim
  · exact (not_lt_zero x h).elim
  · exact Or.inl h
  · exact Or.inr h

/-- An impartial pre-game is not fuzzy with `0` if and only if it is Conway-equivalent to `0`. -/
theorem IsImpartial.not_fuzzy_zero_iff_equiv_zero {x : PGame.{u}} [IsImpartial x] :
    ¬ x.Fuzzy 0 ↔ x.Equiv 0 :=
  ⟨fun h ↦ (equiv_zero_or_fuzzy_zero x).resolve_right h, not_fuzzy_of_equiv⟩

/-- An impartial pre-game is not Conway-equivalent to `0` if and only if it is fuzzy with `0`. -/
theorem IsImpartial.not_equiv_zero_iff_fuzzy_zero {x : PGame.{u}} [IsImpartial x] :
    ¬ x.Equiv 0 ↔ x.Fuzzy 0 :=
  ⟨fun h ↦ (equiv_zero_or_fuzzy_zero x).resolve_left h,
    fun h ↦ (outcome_disjoint_of_fuzzy_zero h).2.2⟩

private theorem le_zero_iff_equiv_zero_of_isImpartial {x : PGame.{u}} [IsImpartial x] :
    x ≤ 0 ↔ x.Equiv 0 := by
  refine ⟨fun h ↦ equiv_iff_le_and_ge.mpr ⟨h, ?_⟩, Equiv.le⟩
  have h0 : 0 ≤ -x := by simpa only [neg_zero] using neg_le_neg_iff.mpr h
  exact h0.trans (IsImpartial.neg_equiv_self x).le

private theorem zero_le_iff_equiv_zero_of_isImpartial {x : PGame.{u}} [IsImpartial x] :
    0 ≤ x ↔ x.Equiv 0 := by
  refine ⟨fun h ↦ equiv_iff_le_and_ge.mpr ⟨?_, h⟩, Equiv.ge⟩
  have h0 : -x ≤ 0 := by simpa only [neg_zero] using neg_le_neg_iff.mpr h
  exact (IsImpartial.equiv_neg_self x).le.trans h0

/-- An impartial pre-game `x` is Conway-equivalent to `0` if and only if every Left option of `x`
is fuzzy with `0`. -/
theorem IsImpartial.equiv_zero_iff_forall_moveLeft_fuzzy_zero {x : PGame.{u}} [IsImpartial x] :
    x.Equiv 0 ↔ ∀ i, (x.moveLeft i).Fuzzy 0 := by
  rw [← le_zero_iff_equiv_zero_of_isImpartial, le_zero_iff]
  exact forall_congr' fun _ ↦ by
    rw [lf_iff_not_ge, zero_le_iff_equiv_zero_of_isImpartial, not_equiv_zero_iff_fuzzy_zero]

/-- An impartial pre-game `x` is fuzzy with `0` if and only if some Left option of `x` is
Conway-equivalent to `0`. -/
theorem IsImpartial.fuzzy_zero_iff_exists_moveLeft_equiv_zero {x : PGame.{u}} [IsImpartial x] :
    x.Fuzzy 0 ↔ ∃ i, (x.moveLeft i).Equiv 0 := by
  rw [← not_equiv_zero_iff_fuzzy_zero, ← le_zero_iff_equiv_zero_of_isImpartial, not_le,
    zero_lf_iff]
  exact exists_congr fun _ ↦ zero_le_iff_equiv_zero_of_isImpartial

/-- An impartial pre-game `x` is Conway-equivalent to `0` if and only if every Right option of `x`
is fuzzy with `0`. -/
theorem IsImpartial.equiv_zero_iff_forall_moveRight_fuzzy_zero {x : PGame.{u}} [IsImpartial x] :
    x.Equiv 0 ↔ ∀ j, (x.moveRight j).Fuzzy 0 := by
  rw [← zero_le_iff_equiv_zero_of_isImpartial, zero_le_iff]
  exact forall_congr' fun _ ↦ by
    rw [lf_iff_not_ge, le_zero_iff_equiv_zero_of_isImpartial, not_equiv_zero_iff_fuzzy_zero]

/-- An impartial pre-game `x` is fuzzy with `0` if and only if some Right option of `x` is
Conway-equivalent to `0`. -/
theorem IsImpartial.fuzzy_zero_iff_exists_moveRight_equiv_zero {x : PGame.{u}} [IsImpartial x] :
    x.Fuzzy 0 ↔ ∃ j, (x.moveRight j).Equiv 0 := by
  rw [← not_equiv_zero_iff_fuzzy_zero, ← zero_le_iff_equiv_zero_of_isImpartial, not_le,
    lf_zero_iff]
  exact exists_congr fun _ ↦ le_zero_iff_equiv_zero_of_isImpartial

/-- **Characteristic-2 Involution.** Every impartial pre-game `x` satisfies `(x + x).Equiv 0`. -/
theorem IsImpartial.add_self_equiv_zero (x : PGame.{u}) [IsImpartial x] : (x + x).Equiv 0 :=
  ((equiv_neg_self x).add_congr (Equiv.refl x)).trans (neg_add_cancel_equiv x)

/-- For any impartial pre-game `x` and arbitrary pre-game `y`, `x.Equiv y` holds if and only if
`(x + y).Equiv 0`. -/
theorem IsImpartial.equiv_iff_add_equiv_zero {x y : PGame.{u}} [IsImpartial x] :
    x.Equiv y ↔ (x + y).Equiv 0 := by
  have hxy : (x + y).Equiv (y - x) := by
    rw [sub_eq_add_neg]
    exact ((equiv_neg_self x).add_congr (Equiv.refl y)).trans (add_comm_equiv (-x) y)
  exact ⟨fun h ↦ hxy.trans (equiv_iff_sub_equiv_zero.mp h.symm),
    fun h ↦ (equiv_iff_sub_equiv_zero.mpr (hxy.symm.trans h)).symm⟩

end SetTheory.PGame

/-! ### 3. Bounded ordinal `mex`, transfinite Nim heaps, and Grundy value -/

namespace Ordinal

/-- The *minimum excluded value* (`mex`) of a `u`-small set of ordinals `s : Set Ordinal.{u}`,
defined as the least ordinal in the complement `sᶜ` (bounded above by `⨆ b : Shrink s, ... + 1`). -/
noncomputable def mex (s : Set Ordinal.{u}) [Small.{u} s] : Ordinal.{u} :=
  min (sInf sᶜ) (⨆ i : Shrink.{u} s, ((equivShrink s).symm i).1 + 1)

/-- `Ordinal.mex s` equals `sInf sᶜ` since `⨆ i : Shrink s, ... + 1` belongs to `sᶜ`. -/
theorem mex_def (s : Set Ordinal.{u}) [Small.{u} s] : mex s = sInf sᶜ := by
  refine min_eq_left (csInf_le' fun hs ↦ ?_)
  let i : Shrink.{u} s := equivShrink s ⟨_, hs⟩
  have hle : ((equivShrink s).symm i).1 + 1 ≤ ⨆ j : Shrink.{u} s, ((equivShrink s).symm j).1 + 1 :=
    le_ciSup (f := fun j : Shrink.{u} s ↦ ((equivShrink s).symm j).1 + 1)
      Ordinal.bddAbove_of_small i
  rw [Equiv.symm_apply_apply] at hle
  exact lt_irrefl _ (Order.add_one_le_iff.mp hle)

/-- `Ordinal.mex s` never belongs to `s`. -/
theorem mex_notMem (s : Set Ordinal.{u}) [Small.{u} s] : mex s ∉ s := by
  rw [mex_def]
  have hne : sᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    Ordinal.not_bddAbove_compl_of_small s (h ▸ bddAbove_empty)
  exact csInf_mem hne

/-- Any ordinal `b ∉ s` is an upper bound for `Ordinal.mex s`. -/
theorem mex_le_of_notMem {s : Set Ordinal.{u}} [Small.{u} s] {b : Ordinal.{u}} (hb : b ∉ s) :
    mex s ≤ b := by
  rw [mex_def]
  exact csInf_le' hb

/-- Every ordinal strictly smaller than `Ordinal.mex s` belongs to `s`. -/
theorem of_lt_mex {s : Set Ordinal.{u}} [Small.{u} s] {b : Ordinal.{u}} (h : b < mex s) : b ∈ s :=
  by_contra fun hb ↦ h.not_ge (mex_le_of_notMem hb)

/-- `Ordinal.mex s = m` holds if and only if `m ∉ s` and every ordinal `b < m` belongs to `s`. -/
theorem mex_eq_iff {s : Set Ordinal.{u}} [Small.{u} s] {m : Ordinal.{u}} :
    mex s = m ↔ m ∉ s ∧ ∀ b < m, b ∈ s :=
  ⟨fun h ↦ h ▸ ⟨mex_notMem s, fun _ hb ↦ of_lt_mex hb⟩,
    fun ⟨hm, hlt⟩ ↦ le_antisymm (mex_le_of_notMem hm)
      (not_lt.mp fun h ↦ mex_notMem s (hlt (mex s) h))⟩

/-- For any `u`-small `s : Set Ordinal.{u}`, `mex s` is bounded above by `⨆ b : s, b.1 + 1`. -/
theorem mex_le_iSup_subtype_add_one (s : Set Ordinal.{u}) [Small.{u} s] :
    mex s ≤ ⨆ b : s, b.1 + 1 := by
  refine mex_le_of_notMem fun hs ↦ ?_
  let u₀ : s := ⟨⨆ b : s, b.1 + 1, hs⟩
  have hle : u₀.1 + 1 ≤ ⨆ b : s, b.1 + 1 :=
    le_ciSup (f := fun b : s ↦ b.1 + 1) Ordinal.bddAbove_of_small u₀
  exact lt_irrefl u₀.1 (Order.add_one_le_iff.mp hle)

/-- For any `u`-small `ι` and `f : ι → Ordinal.{u}`, `mex (Set.range f) ≤ ⨆ i, f i + 1`. -/
theorem mex_le_iSup_add_one {ι : Type*} [Small.{u} ι] (f : ι → Ordinal.{u}) :
    mex (Set.range f) ≤ ⨆ i, f i + 1 := by
  refine mex_le_of_notMem fun ⟨i, hi⟩ ↦ ?_
  have hle : f i + 1 ≤ ⨆ j, f j + 1 :=
    le_ciSup (f := fun j ↦ f j + 1) Ordinal.bddAbove_of_small i
  exact lt_irrefl (f i) (Order.add_one_le_iff.mp (hi ▸ hle))

/-- The minimum excluded value of the empty set of ordinals is `0`. -/
@[simp, grind =]
theorem mex_empty : mex (∅ : Set Ordinal.{u}) = 0 :=
  mex_eq_iff.mpr ⟨Set.notMem_empty 0, fun _ hb ↦ (hb.not_ge zero_le).elim⟩

/-- The minimum excluded value of the initial segment `Set.Iio o` is `o`. -/
@[simp, grind =]
theorem mex_Iio (o : Ordinal.{u}) : mex (Set.Iio o) = o :=
  mex_eq_iff.mpr ⟨lt_irrefl o, fun _ hb ↦ hb⟩

end Ordinal

namespace SetTheory.PGame

/-- The canonical *Nim heap* `nim o` (`*o`) of ordinal size `o`, defined by transfinite recursion
so that both Left and Right may move to `nim b` for any ordinal `b < o`. -/
noncomputable def nim (o : Ordinal.{u}) : PGame.{u} :=
  WellFoundedLT.fix (fun o ih ↦
    mk (Shrink.{u} (Set.Iio o)) (Shrink.{u} (Set.Iio o))
      (fun i ↦ ih ((equivShrink (Set.Iio o)).symm i).1 ((equivShrink (Set.Iio o)).symm i).2)
      (fun j ↦ ih ((equivShrink (Set.Iio o)).symm j).1 ((equivShrink (Set.Iio o)).symm j).2)) o

/-- Recursive unfolding equation for `SetTheory.PGame.nim`. -/
theorem nim_def (o : Ordinal.{u}) :
    nim o = mk (Shrink.{u} (Set.Iio o)) (Shrink.{u} (Set.Iio o))
      (fun i ↦ nim ((equivShrink (Set.Iio o)).symm i).1)
      (fun j ↦ nim ((equivShrink (Set.Iio o)).symm j).1) :=
  WellFoundedLT.fix_eq _ o

/-- The Left move index type of `nim o` is `Shrink.{u} (Set.Iio o)`. -/
@[simp, grind =]
theorem leftMoves_nim (o : Ordinal.{u}) : (nim o).LeftMoves = Shrink.{u} (Set.Iio o) := by
  rw [nim_def, leftMoves_mk]

/-- The Right move index type of `nim o` is `Shrink.{u} (Set.Iio o)`. -/
@[simp, grind =]
theorem rightMoves_nim (o : Ordinal.{u}) : (nim o).RightMoves = Shrink.{u} (Set.Iio o) := by
  rw [nim_def, rightMoves_mk]

/-- Canonical equivalence between the Left moves of `nim o` and ordinals strictly below `o`. -/
noncomputable def toLeftMovesNim (o : Ordinal.{u}) : (nim o).LeftMoves ≃ Set.Iio o :=
  (Equiv.cast (leftMoves_nim o)).trans (equivShrink (Set.Iio o)).symm

/-- Canonical equivalence between the Right moves of `nim o` and ordinals strictly below `o`. -/
noncomputable def toRightMovesNim (o : Ordinal.{u}) : (nim o).RightMoves ≃ Set.Iio o :=
  (Equiv.cast (rightMoves_nim o)).trans (equivShrink (Set.Iio o)).symm

/-- Left option projection for `nim o` indexed directly by `(nim o).LeftMoves`. -/
@[grind =]
theorem nim_moveLeft' {o : Ordinal.{u}} (i : (nim o).LeftMoves) :
    (nim o).moveLeft i = nim (toLeftMovesNim o i).1 :=
  moveLeft_of_eq_mk (nim_def o) (leftMoves_nim o) i

/-- Left option of `nim o` corresponding to `b : Set.Iio o` is `nim b.1`. -/
@[simp, grind =]
theorem nim_moveLeft {o : Ordinal.{u}} (b : Set.Iio o) :
    (nim o).moveLeft ((toLeftMovesNim o).symm b) = nim b.1 := by
  rw [nim_moveLeft', Equiv.apply_symm_apply]

/-- Right option projection for `nim o` indexed directly by `(nim o).RightMoves`. -/
@[grind =]
theorem nim_moveRight' {o : Ordinal.{u}} (j : (nim o).RightMoves) :
    (nim o).moveRight j = nim (toRightMovesNim o j).1 :=
  moveRight_of_eq_mk (nim_def o) (rightMoves_nim o) j

/-- Right option of `nim o` corresponding to `b : Set.Iio o` is `nim b.1`. -/
@[simp, grind =]
theorem nim_moveRight {o : Ordinal.{u}} (b : Set.Iio o) :
    (nim o).moveRight ((toRightMovesNim o).symm b) = nim b.1 := by
  rw [nim_moveRight', Equiv.apply_symm_apply]

/-- Universal quantification over Left moves of `nim o` reduces to ordinals below `o`. -/
theorem forall_leftMoves_nim {o : Ordinal.{u}} {P : (nim o).LeftMoves → Prop} :
    (∀ i : (nim o).LeftMoves, P i) ↔ ∀ b : Set.Iio o, P ((toLeftMovesNim o).symm b) :=
  (toLeftMovesNim o).symm.forall_congr_right.symm

/-- Existential quantification over Left moves of `nim o` reduces to ordinals below `o`. -/
theorem exists_leftMoves_nim {o : Ordinal.{u}} {P : (nim o).LeftMoves → Prop} :
    (∃ i : (nim o).LeftMoves, P i) ↔ ∃ b : Set.Iio o, P ((toLeftMovesNim o).symm b) :=
  (toLeftMovesNim o).symm.exists_congr_right.symm

/-- Universal quantification over Right moves of `nim o` reduces to ordinals below `o`. -/
theorem forall_rightMoves_nim {o : Ordinal.{u}} {P : (nim o).RightMoves → Prop} :
    (∀ j : (nim o).RightMoves, P j) ↔ ∀ b : Set.Iio o, P ((toRightMovesNim o).symm b) :=
  (toRightMovesNim o).symm.forall_congr_right.symm

/-- Existential quantification over Right moves of `nim o` reduces to ordinals below `o`. -/
theorem exists_rightMoves_nim {o : Ordinal.{u}} {P : (nim o).RightMoves → Prop} :
    (∃ j : (nim o).RightMoves, P j) ↔ ∃ b : Set.Iio o, P ((toRightMovesNim o).symm b) :=
  (toRightMovesNim o).symm.exists_congr_right.symm

/-- The (Left) *Grundy value* `x.grundy` of a pre-game `x`, recursively defined as the ordinal
minimum excluded value `Ordinal.mex` of the set of Grundy values of Left options of `x`. -/
noncomputable def grundy : PGame.{u} → Ordinal.{u}
  | mk xl _ xL _ => Ordinal.mex (Set.range fun i : xl ↦ (xL i).grundy)

/-- Constructor evaluation of `PGame.grundy` on `mk xl xr xL xR`. -/
@[simp, grind =]
theorem grundy_mk (xl xr : Type u) (xL : xl → PGame.{u}) (xR : xr → PGame.{u}) :
    (mk xl xr xL xR).grundy = Ordinal.mex (Set.range fun i : xl ↦ (xL i).grundy) := rfl

/-- Recursive formula for `PGame.grundy` in terms of `LeftMoves` and `moveLeft`. -/
theorem grundy_def (x : PGame.{u}) :
    x.grundy = Ordinal.mex (Set.range fun i : x.LeftMoves ↦ (x.moveLeft i).grundy) := by
  cases x; rfl

/-- No Left option of `x` has the same Grundy value as `x`. -/
theorem grundy_moveLeft_ne (x : PGame.{u}) (i : x.LeftMoves) :
    (x.moveLeft i).grundy ≠ x.grundy := by
  intro h
  rw [grundy_def x] at h
  exact Ordinal.mex_notMem (Set.range fun k : x.LeftMoves ↦ (x.moveLeft k).grundy) ⟨i, h⟩

/-- Every `b < x.grundy` is realized as `(x.moveLeft i).grundy` for some Left move `i` of `x`. -/
theorem exists_moveLeft_grundy_eq {x : PGame.{u}} {b : Ordinal.{u}} (hb : b < x.grundy) :
    ∃ i : x.LeftMoves, (x.moveLeft i).grundy = b := by
  rw [grundy_def] at hb
  exact Ordinal.of_lt_mex hb

/-- `x.grundy = m` holds iff no Left option has Grundy value `m` and every `b < m` is realized. -/
theorem grundy_eq_iff {x : PGame.{u}} {m : Ordinal.{u}} :
    x.grundy = m ↔
      (∀ i, (x.moveLeft i).grundy ≠ m) ∧ ∀ b < m, ∃ i, (x.moveLeft i).grundy = b := by
  rw [grundy_def, Ordinal.mex_eq_iff, Set.mem_range, not_exists]
  simp only [Set.mem_range]

/-- The zero pre-game `0` has Grundy value `0`. -/
@[simp, grind =]
theorem grundy_zero : (0 : PGame.{u}).grundy = 0 :=
  grundy_eq_iff.mpr ⟨isEmptyElim, fun _ hb ↦ (hb.not_ge zero_le).elim⟩

/-- Conway's pre-game `star = {0 | 0}` has Grundy value `1`. -/
@[simp, grind =]
theorem grundy_star : (star : PGame.{u}).grundy = 1 := by
  refine grundy_eq_iff.mpr ⟨fun i ↦ ?_, fun b hb ↦ ⟨default, ?_⟩⟩
  · rw [star_moveLeft, grundy_zero]; exact zero_ne_one
  · rw [star_moveLeft, grundy_zero, Order.lt_one_iff.mp hb]

/-! ### 4. Impartiality, birthday, Grundy value, and classification of Nim heaps -/

/-- Every Nim heap is strictly equal to its own negation as a pre-game tree. -/
@[simp, grind =]
theorem neg_nim (o : Ordinal.{u}) : -(nim o) = nim o := by
  refine WellFoundedLT.induction (motive := fun x : Ordinal.{u} ↦ -(nim x) = nim x) o fun a ih ↦ ?_
  rw [nim_def a, neg_mk]
  congr <;> funext i <;>
    exact ih ((equivShrink (Set.Iio a)).symm i).1 ((equivShrink (Set.Iio a)).symm i).2

/-- Every transfinite Nim heap `nim o` is impartial. -/
instance instIsImpartialNim (o : Ordinal.{u}) : IsImpartial (nim o) := by
  refine WellFoundedLT.induction (motive := fun x : Ordinal.{u} ↦ IsImpartial (nim x)) o
    fun a ih ↦ IsImpartial.mk (by rw [neg_nim]) (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [nim_moveLeft']; exact ih (toLeftMovesNim a i).1 (toLeftMovesNim a i).2
  · rw [nim_moveRight']; exact ih (toRightMovesNim a j).1 (toRightMovesNim a j).2

/-- The ordinal birthday of `nim o` is `o`. -/
@[simp, grind =]
theorem birthday_nim (o : Ordinal.{u}) : (nim o).birthday = o := by
  refine WellFoundedLT.induction (motive := fun x : Ordinal.{u} ↦ (nim x).birthday = x) o
    fun a ih ↦ le_antisymm (birthday_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩)
      (le_of_forall_lt fun b hb ↦ ?_)
  · rw [nim_moveLeft', ih (toLeftMovesNim a i).1 (toLeftMovesNim a i).2]
    exact (toLeftMovesNim a i).2
  · rw [nim_moveRight', ih (toRightMovesNim a j).1 (toRightMovesNim a j).2]
    exact (toRightMovesNim a j).2
  · have hlt := birthday_moveLeft_lt (nim a) ((toLeftMovesNim a).symm ⟨b, hb⟩)
    rwa [nim_moveLeft, ih b hb] at hlt

/-- The Grundy value of `nim o` is `o`. -/
@[simp, grind =]
theorem grundy_nim (o : Ordinal.{u}) : (nim o).grundy = o := by
  refine WellFoundedLT.induction (motive := fun x : Ordinal.{u} ↦ (nim x).grundy = x) o
    fun a ih ↦ grundy_eq_iff.mpr ⟨fun i ↦ ?_, fun b hb ↦ ⟨(toLeftMovesNim a).symm ⟨b, hb⟩, ?_⟩⟩
  · rw [nim_moveLeft', ih (toLeftMovesNim a i).1 (toLeftMovesNim a i).2]
    exact (toLeftMovesNim a i).2.ne
  · rw [nim_moveLeft, ih b hb]

/-- Left has no legal moves from `nim 0`. -/
instance instIsEmptyLeftMovesNimZero : IsEmpty (nim (0 : Ordinal.{u})).LeftMoves :=
  ⟨fun i ↦ ((Set.mem_Iio.mp (toLeftMovesNim 0 i).2).not_ge zero_le).elim⟩

/-- Right has no legal moves from `nim 0`. -/
instance instIsEmptyRightMovesNimZero : IsEmpty (nim (0 : Ordinal.{u})).RightMoves :=
  ⟨fun j ↦ ((Set.mem_Iio.mp (toRightMovesNim 0 j).2).not_ge zero_le).elim⟩

/-- Structural relabelling identifying `nim 0` with `(0 : PGame)`. -/
noncomputable def nimZeroRelabelling : Relabelling (nim (0 : Ordinal.{u})) 0 :=
  Relabelling.mk (Equiv.equivOfIsEmpty _ _) (Equiv.equivOfIsEmpty _ _) isEmptyElim isEmptyElim

/-- `nim 0` is Conway-equivalent to `(0 : PGame)`. -/
theorem nim_zero_equiv : (nim (0 : Ordinal.{u})).Equiv 0 := nimZeroRelabelling.equiv

/-- Left has a unique legal move from `nim 1`. -/
noncomputable instance instUniqueLeftMovesNimOne : Unique (nim (1 : Ordinal.{u})).LeftMoves :=
  (toLeftMovesNim 1).unique

/-- Right has a unique legal move from `nim 1`. -/
noncomputable instance instUniqueRightMovesNimOne : Unique (nim (1 : Ordinal.{u})).RightMoves :=
  (toRightMovesNim 1).unique

/-- Structural relabelling identifying `nim 1` with `star`. -/
noncomputable def nimOneRelabelling : Relabelling (nim (1 : Ordinal.{u})) star :=
  Relabelling.mk (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)
    (fun i ↦ by
      rw [nim_moveLeft', Order.lt_one_iff.mp (Set.mem_Iio.mp (toLeftMovesNim 1 i).2),
        star_moveLeft]
      exact nimZeroRelabelling)
    (fun j ↦ by
      rw [nim_moveRight', Order.lt_one_iff.mp (Set.mem_Iio.mp (toRightMovesNim 1 _).2),
        star_moveRight]
      exact nimZeroRelabelling)

/-- `nim 1` is Conway-equivalent to `star`. -/
theorem nim_one_equiv : (nim (1 : Ordinal.{u})).Equiv star := nimOneRelabelling.equiv

/-- For every natural number `n`, the finite Nim heap `nim (n : Ordinal)` is short. -/
instance instIsShortNimNatCast (n : ℕ) : IsShort (nim (n : Ordinal.{u})) := by
  refine Nat.strongRecOn n fun k ih ↦ ?_
  have : Finite (Set.Iio (k : Ordinal.{u})) :=
    Ordinal.finite_Iio_of_lt_omega0 (Ordinal.natCast_lt_omega0 k)
  have : Finite (nim (k : Ordinal.{u})).LeftMoves :=
    Finite.of_equiv (Set.Iio (k : Ordinal.{u})) (toLeftMovesNim (k : Ordinal.{u})).symm
  have : Finite (nim (k : Ordinal.{u})).RightMoves :=
    Finite.of_equiv (Set.Iio (k : Ordinal.{u})) (toRightMovesNim (k : Ordinal.{u})).symm
  refine IsShort.mk (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [nim_moveLeft']
    have hi := Set.mem_Iio.mp (toLeftMovesNim (k : Ordinal.{u}) i).2
    obtain ⟨m, hm⟩ := Ordinal.eq_natCast_of_le_natCast hi.le
    rw [hm] at hi ⊢; exact ih m (Nat.cast_lt.mp hi)
  · rw [nim_moveRight']
    have hj := Set.mem_Iio.mp (toRightMovesNim (k : Ordinal.{u}) j).2
    obtain ⟨m, hm⟩ := Ordinal.eq_natCast_of_le_natCast hj.le
    rw [hm] at hj ⊢; exact ih m (Nat.cast_lt.mp hj)

/-- A transfinite Nim heap `nim o` is short if and only if `o < Ordinal.omega0`. -/
@[simp, grind =]
theorem isShort_nim_iff {o : Ordinal.{u}} : IsShort (nim o) ↔ o < Ordinal.omega0 := by
  refine ⟨fun h ↦ by simpa only [birthday_nim] using @IsShort.birthday_lt_omega0 (nim o) h,
    fun h ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp h
  infer_instance

private theorem nim_fuzzy_of_lt {a b : Ordinal.{u}} (h : a < b) : (nim a).Fuzzy (nim b) :=
  fuzzy_iff_lf_and_lf.mpr
    ⟨lf_of_le_moveLeft (i := (toLeftMovesNim b).symm ⟨a, h⟩) (by rw [nim_moveLeft]),
      lf_of_moveRight_le (j := (toRightMovesNim b).symm ⟨a, h⟩) (by rw [nim_moveRight])⟩

/-- Two Nim heaps `nim a` and `nim b` are fuzzy if and only if `a ≠ b`. -/
@[simp, grind =]
theorem nim_fuzzy_iff {a b : Ordinal.{u}} : (nim a).Fuzzy (nim b) ↔ a ≠ b := by
  refine ⟨fun hf h ↦ fuzzy_irrefl (nim a) (h ▸ hf), fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact nim_fuzzy_of_lt h
  · exact (nim_fuzzy_of_lt h).symm

/-- Two Nim heaps `nim a` and `nim b` are Conway-equivalent if and only if `a = b`. -/
@[simp, grind =]
theorem nim_equiv_iff {a b : Ordinal.{u}} : (nim a).Equiv (nim b) ↔ a = b :=
  ⟨fun heq ↦ by_contra fun hne ↦ not_fuzzy_of_equiv heq (nim_fuzzy_iff.mpr hne),
    fun h ↦ h ▸ Equiv.refl _⟩

/-! ### 5. Transfinite Sprague–Grundy Theorem -/

/-- **Sprague–Grundy Theorem.** Every impartial pre-game `x` satisfies `x.Equiv (nim x.grundy)`. -/
theorem IsImpartial.equiv_nim_grundy (x : PGame.{u}) [hx : IsImpartial x] :
    x.Equiv (nim x.grundy) := by
  induction hx with
  | @mk x hneg hxL hxR ihL _ =>
    have : IsImpartial x := IsImpartial.mk hneg hxL hxR
    refine equiv_iff_add_equiv_zero.mpr (equiv_zero_iff_forall_moveLeft_fuzzy_zero.mpr ?_)
    refine forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · rw [add_moveLeft_inl]
      have : IsImpartial (x.moveLeft i) := hxL i
      refine not_equiv_zero_iff_fuzzy_zero.mp fun heq ↦ ?_
      have hni : (nim (x.moveLeft i).grundy).Equiv (nim x.grundy) :=
        (ihL i).symm.trans (equiv_iff_add_equiv_zero.mpr heq)
      exact grundy_moveLeft_ne x i (nim_equiv_iff.mp hni)
    · rw [add_moveLeft_inr, nim_moveLeft']
      obtain ⟨i₀, hi₀⟩ := exists_moveLeft_grundy_eq (toLeftMovesNim x.grundy k).2
      refine fuzzy_zero_iff_exists_moveLeft_equiv_zero.mpr
        ⟨toLeftMovesAdd.symm (Sum.inl i₀), ?_⟩
      rw [add_moveLeft_inl]
      have hi₀_eq : (x.moveLeft i₀).Equiv (nim (toLeftMovesNim x.grundy k).1) :=
        hi₀ ▸ ihL i₀
      exact (hi₀_eq.add_congr (Equiv.refl _)).trans
        (add_self_equiv_zero (nim (toLeftMovesNim x.grundy k).1))

/-- An impartial pre-game `x` is Conway-equivalent to `nim o` if and only if `x.grundy = o`. -/
theorem IsImpartial.equiv_nim_iff {x : PGame.{u}} [IsImpartial x] {o : Ordinal.{u}} :
    x.Equiv (nim o) ↔ x.grundy = o :=
  ⟨fun h ↦ nim_equiv_iff.mp ((equiv_nim_grundy x).symm.trans h),
    fun h ↦ h ▸ equiv_nim_grundy x⟩

/-- Every impartial pre-game `x` is Conway-equivalent to `nim o` for a unique ordinal `o`. -/
theorem IsImpartial.existsUnique_equiv_nim (x : PGame.{u}) [IsImpartial x] :
    ∃! o : Ordinal.{u}, x.Equiv (nim o) :=
  ⟨x.grundy, equiv_nim_grundy x, fun _ ho ↦ (equiv_nim_iff.mp ho).symm⟩

/-- Two impartial pre-games are Conway-equivalent iff they have equal Grundy values. -/
theorem IsImpartial.equiv_iff_grundy_eq {x y : PGame.{u}} [IsImpartial x] [IsImpartial y] :
    x.Equiv y ↔ x.grundy = y.grundy :=
  ⟨fun h ↦ equiv_nim_iff.mp (h.trans (equiv_nim_grundy y)),
    fun h ↦ (equiv_nim_grundy x).trans (h ▸ (equiv_nim_grundy y).symm)⟩

/-- An impartial pre-game `x` is Conway-equivalent to `0` if and only if `x.grundy = 0`. -/
theorem IsImpartial.equiv_zero_iff_grundy_eq_zero {x : PGame.{u}} [IsImpartial x] :
    x.Equiv 0 ↔ x.grundy = 0 := by
  rw [equiv_iff_grundy_eq, grundy_zero]

/-- An impartial pre-game `x` is fuzzy with `0` if and only if `0 < x.grundy`. -/
theorem IsImpartial.fuzzy_zero_iff_grundy_pos {x : PGame.{u}} [IsImpartial x] :
    x.Fuzzy 0 ↔ 0 < x.grundy := by
  rw [← not_equiv_zero_iff_fuzzy_zero, equiv_zero_iff_grundy_eq_zero, pos_iff_ne_zero]

/-- Negation preserves the Grundy value of an impartial pre-game. -/
theorem IsImpartial.grundy_neg (x : PGame.{u}) [IsImpartial x] : (-x).grundy = x.grundy :=
  equiv_iff_grundy_eq.mp (neg_equiv_self x)

/-- For every pre-game `x`, the Grundy value is bounded above by the birthday `x.birthday`. -/
theorem grundy_le_birthday (x : PGame.{u}) : x.grundy ≤ x.birthday := by
  induction x with
  | mk xl xr xL xR ihL _ =>
    rw [grundy_def]
    exact Ordinal.mex_le_of_notMem fun ⟨i, hi⟩ ↦
      ((ihL i).trans_lt (birthday_moveLeft_lt (mk xl xr xL xR) i)).ne hi

/-- Every short pre-game has Grundy value strictly smaller than `Ordinal.omega0`. -/
theorem IsShort.grundy_lt_omega0 (x : PGame.{u}) [IsShort x] : x.grundy < Ordinal.omega0 :=
  (grundy_le_birthday x).trans_lt (IsShort.birthday_lt_omega0 x)

/-- Every short pre-game has a natural-number Grundy value. -/
theorem IsShort.exists_nat_grundy (x : PGame.{u}) [IsShort x] : ∃ n : ℕ, x.grundy = n :=
  Ordinal.lt_omega0.mp (IsShort.grundy_lt_omega0 x)

/-! ### 6. Bouton's Nim-Sum Theorem -/

/-- **Bouton's Nim-Sum Theorem (Grundy formula).** For all natural numbers `a` and `b`, the Grundy
value of `nim a + nim b` equals the bitwise exclusive-or `(a ^^^ b : ℕ)`. -/
@[simp, grind =]
theorem grundy_nim_add_nim (a b : ℕ) :
    (nim (a : Ordinal.{u}) + nim (b : Ordinal.{u})).grundy = ((a ^^^ b : ℕ) : Ordinal.{u}) := by
  suffices ∀ n : ℕ, ∀ x y : ℕ, x + y = n →
      (nim (x : Ordinal.{u}) + nim (y : Ordinal.{u})).grundy = ((x ^^^ y : ℕ) : Ordinal.{u}) from
    this (a + b) a b rfl
  intro n
  refine Nat.strongRecOn n fun k ih x y hxy ↦ ?_
  refine grundy_eq_iff.mpr ⟨forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun c hc ↦ ?_⟩
  · rw [add_moveLeft_inl, nim_moveLeft']
    have hi := Set.mem_Iio.mp (toLeftMovesNim (x : Ordinal.{u}) i).2
    obtain ⟨x', hx'⟩ := Ordinal.eq_natCast_of_le_natCast hi.le
    rw [hx'] at hi ⊢
    have hx'lt : x' < x := Nat.cast_lt.mp hi
    rw [ih (x' + y) (hxy ▸ Nat.add_lt_add_right hx'lt y) x' y rfl, ne_eq, Nat.cast_inj]
    intro hxor
    exact hx'lt.ne (by simpa only [Nat.xor_xor_cancel_right] using congrArg (· ^^^ y) hxor)
  · rw [add_moveLeft_inr, nim_moveLeft']
    have hj := Set.mem_Iio.mp (toLeftMovesNim (y : Ordinal.{u}) j).2
    obtain ⟨y', hy'⟩ := Ordinal.eq_natCast_of_le_natCast hj.le
    rw [hy'] at hj ⊢
    have hy'lt : y' < y := Nat.cast_lt.mp hj
    rw [ih (x + y') (hxy ▸ Nat.add_lt_add_left hy'lt x) x y' rfl, ne_eq, Nat.cast_inj]
    intro hxor
    exact hy'lt.ne (by simpa only [Nat.xor_xor_cancel_left] using congrArg (x ^^^ ·) hxor)
  · obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hc.le
    rcases Nat.lt_xor_cases (Nat.cast_lt.mp hc) with hmx | hmy
    · have hmx_ord : ((m ^^^ y : ℕ) : Ordinal.{u}) < (x : Ordinal.{u}) := Nat.cast_lt.mpr hmx
      refine ⟨toLeftMovesAdd.symm (Sum.inl ((toLeftMovesNim (x : Ordinal.{u})).symm
        ⟨((m ^^^ y : ℕ) : Ordinal.{u}), hmx_ord⟩)), ?_⟩
      rw [add_moveLeft_inl, nim_moveLeft,
        ih ((m ^^^ y) + y) (hxy ▸ Nat.add_lt_add_right hmx y) (m ^^^ y) y rfl,
        Nat.xor_xor_cancel_right]
    · have hmy_ord : ((m ^^^ x : ℕ) : Ordinal.{u}) < (y : Ordinal.{u}) := Nat.cast_lt.mpr hmy
      refine ⟨toLeftMovesAdd.symm (Sum.inr ((toLeftMovesNim (y : Ordinal.{u})).symm
        ⟨((m ^^^ x : ℕ) : Ordinal.{u}), hmy_ord⟩)), ?_⟩
      rw [add_moveLeft_inr, nim_moveLeft,
        ih (x + (m ^^^ x)) (hxy ▸ Nat.add_lt_add_left hmy x) x (m ^^^ x) rfl,
        Nat.xor_comm m x, Nat.xor_xor_cancel_left]

/-- **Bouton's Nim-Sum Theorem.** For all `a b : ℕ`, `(nim a + nim b).Equiv (nim (a ^^^ b))`. -/
theorem nim_add_nim_equiv (a b : ℕ) :
    (nim (a : Ordinal.{u}) + nim (b : Ordinal.{u})).Equiv (nim ((a ^^^ b : ℕ) : Ordinal.{u})) :=
  IsImpartial.equiv_nim_iff.mpr (grundy_nim_add_nim a b)

/-- If `x` and `y` are impartial pre-games with finite Grundy values `x.grundy = a` and
`y.grundy = b`, then `(x + y).grundy = ((a ^^^ b : ℕ) : Ordinal)`. -/
theorem IsImpartial.grundy_add_of_natCast {x y : PGame.{u}} [IsImpartial x] [IsImpartial y]
    {a b : ℕ} (hx : x.grundy = a) (hy : y.grundy = b) :
    (x + y).grundy = ((a ^^^ b : ℕ) : Ordinal.{u}) :=
  equiv_nim_iff.mp (((equiv_nim_iff.mpr hx).add_congr (equiv_nim_iff.mpr hy)).trans
    (nim_add_nim_equiv a b))

/-- Every pair of short impartial pre-games `x` and `y` have natural-number Grundy values `a` and
`b` whose bitwise exclusive-or is the Grundy value of `x + y`. -/
theorem IsImpartial.exists_nat_grundy_add_of_isShort (x y : PGame.{u}) [IsImpartial x]
    [IsImpartial y] [IsShort x] [IsShort y] :
    ∃ a b : ℕ, x.grundy = a ∧ y.grundy = b ∧ (x + y).grundy = ((a ^^^ b : ℕ) : Ordinal.{u}) := by
  obtain ⟨a, ha⟩ := IsShort.exists_nat_grundy x
  obtain ⟨b, hb⟩ := IsShort.exists_nat_grundy y
  exact ⟨a, b, ha, hb, grundy_add_of_natCast ha hb⟩

end SetTheory.PGame
