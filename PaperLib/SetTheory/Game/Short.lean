module

public import PaperLib.SetTheory.Game.Basic
public import PaperLib.SetTheory.Game.Birthday

import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Canonical Ordinal Game Embedding and Short Pre-Games

This module descends Conway's canonical ordinal pre-game embedding to an order embedding into the
Conway game quotient `SetTheory.Game` and develops the theory of *short* (hereditarily finite)
combinatorial pre-games:

1. **Quotient order embedding `Ordinal.toGame`**: bundled order embedding
   `Ordinal.{u} ↪o SetTheory.Game.{u}` sending each ordinal `o` to `SetTheory.Game.mk o.toPGame`,
   together with `@[simp]` compatibility at `0` and `1`, order-reflection equivalences, and
   injectivity.
2. **Short (hereditarily finite) pre-games (`SetTheory.PGame.IsShort`)**: inductive typeclass
   predicate characterizing pre-games with finite Left and Right move index types and hereditarily
   short options, option/subposition inheritance along `IsOption` and `Subsequent`, and constructor
   equivalences.
3. **Algebraic closure, finite birthday bound, and `Ordinal.omega0.toPGame`**: closure of `IsShort`
   under `0`, `1`, `-1`, `star`, negation, disjunctive sum, subtraction, structural `Relabelling`,
   and natural-number ordinals `(n : Ordinal).toPGame`; the strict rank bound
   `x.birthday < Ordinal.omega0` and finite archimedean ordinal bounds
   `-(N : Ordinal).toPGame ≤ x ≤ (N : Ordinal).toPGame` for short pre-games; the exact
   characterization `IsShort o.toPGame ↔ o < Ordinal.omega0`; and non-shortness of
   `Ordinal.omega0.toPGame` despite all of its options being short.

## Main declarations

- `Ordinal.toGame`, `Ordinal.mk_toPGame`, `Ordinal.toGame_zero`, `Ordinal.toGame_one`,
  `Ordinal.toGame_le_iff`, `Ordinal.toGame_lt_iff`, `Ordinal.toGame_injective`,
  `Ordinal.toGame_inj`: canonical order embedding of ordinals into `SetTheory.Game`.
- `SetTheory.PGame.IsShort`, `SetTheory.PGame.isShort_iff`, `SetTheory.PGame.isShort_mk_iff`,
  `SetTheory.PGame.IsShort.finite_leftMoves`, `SetTheory.PGame.IsShort.finite_rightMoves`,
  `SetTheory.PGame.IsShort.moveLeft`, `SetTheory.PGame.IsShort.moveRight`,
  `SetTheory.PGame.IsShort.of_isOption`, `SetTheory.PGame.IsShort.of_subsequent`: short pre-games
  and subposition descent.
- `SetTheory.PGame.instIsShortZero`, `SetTheory.PGame.instIsShortOne`,
  `SetTheory.PGame.instIsShortStar`, `SetTheory.PGame.instIsShortNeg`,
  `SetTheory.PGame.isShort_neg_iff`, `SetTheory.PGame.isShort_neg_one`,
  `SetTheory.PGame.instIsShortAdd`, `SetTheory.PGame.instIsShortSub`,
  `SetTheory.PGame.Relabelling.isShort`, `SetTheory.PGame.Relabelling.isShort_iff`,
  `Ordinal.instIsShortNatCastToPGame`: algebraic and finite-ordinal closure of short pre-games.
- `SetTheory.PGame.IsShort.birthday_lt_omega0`, `SetTheory.PGame.IsShort.exists_nat_birthday`,
  `SetTheory.PGame.IsShort.exists_nat_toPGame_bounds`, `Ordinal.isShort_toPGame_iff`,
  `Ordinal.not_isShort_omega0_toPGame`, `Ordinal.isShort_moveLeft_omega0_toPGame`,
  `Ordinal.isShort_of_isOption_omega0_toPGame`, `SetTheory.PGame.exists_isShort`,
  `SetTheory.PGame.exists_not_isShort`: finite birthday bound, archimedean bounding by finite
  ordinals, non-shortness of `Ordinal.omega0.toPGame`, and non-vacuity witnesses.
-/

@[expose] public noncomputable section

universe u

/-! ### 1. Quotient order embedding `Ordinal.toGame` -/

namespace Ordinal

/-- Canonical order embedding of `Ordinal.{u}` into the Conway game quotient `SetTheory.Game.{u}`
sending each ordinal `o` to `SetTheory.Game.mk o.toPGame`. -/
noncomputable def toGame : Ordinal.{u} ↪o SetTheory.Game.{u} where
  toFun o := SetTheory.Game.mk o.toPGame
  inj' _ _ h := toPGame_equiv_iff.mp (SetTheory.Game.mk_eq_mk.mp h)
  map_rel_iff' := SetTheory.Game.mk_le_mk.trans toPGame_le_iff

/-- Definitional unfolding of `Ordinal.toGame` as the quotient class of `Ordinal.toPGame`. -/
theorem toGame_def (o : Ordinal.{u}) : toGame o = SetTheory.Game.mk o.toPGame := rfl

/-- Quotient projection of `o.toPGame` simplifies to `o.toGame`. -/
@[simp, grind =]
theorem mk_toPGame (o : Ordinal.{u}) : SetTheory.Game.mk o.toPGame = toGame o := rfl

/-- `Ordinal.toGame` maps `0` to `0` in `SetTheory.Game`. -/
@[simp, grind =]
theorem toGame_zero : toGame (0 : Ordinal.{u}) = 0 := by
  rw [toGame_def, ← SetTheory.Game.mk_zero, SetTheory.Game.mk_eq_mk]
  exact toPGame_zero_equiv

/-- `Ordinal.toGame` maps `1` to `1` in `SetTheory.Game`. -/
@[simp, grind =]
theorem toGame_one : toGame (1 : Ordinal.{u}) = 1 := by
  rw [toGame_def, ← SetTheory.Game.mk_one, SetTheory.Game.mk_eq_mk]
  exact toPGame_one_equiv

/-- `Ordinal.toGame` preserves and reflects `≤`. -/
@[grind =]
theorem toGame_le_iff {a b : Ordinal.{u}} : toGame a ≤ toGame b ↔ a ≤ b :=
  toGame.le_iff_le

/-- `Ordinal.toGame` preserves and reflects `<`. -/
@[grind =]
theorem toGame_lt_iff {a b : Ordinal.{u}} : toGame a < toGame b ↔ a < b :=
  toGame.lt_iff_lt

/-- `Ordinal.toGame` is injective. -/
theorem toGame_injective : Function.Injective (toGame : Ordinal.{u} → SetTheory.Game.{u}) :=
  toGame.injective

/-- Injectivity equivalence for `Ordinal.toGame`. -/
@[grind =]
theorem toGame_inj {a b : Ordinal.{u}} : toGame a = toGame b ↔ a = b :=
  toGame.eq_iff_eq

end Ordinal

/-! ### 2. Short (hereditarily finite) pre-games -/

namespace SetTheory.PGame

/-- A pre-game `x` is *short* (hereditarily finite) if both its Left and Right move index types
are finite and every Left option and Right option of `x` is short. -/
@[class] inductive IsShort : PGame.{u} → Prop
  | mk {x : PGame.{u}} [Finite x.LeftMoves] [Finite x.RightMoves]
      (hL : ∀ i, IsShort (x.moveLeft i)) (hR : ∀ j, IsShort (x.moveRight j)) : IsShort x

/-- Recursive characterization of short pre-games: `IsShort x` holds if and only if `x.LeftMoves`
and `x.RightMoves` are finite and every Left option and Right option of `x` is short. -/
theorem isShort_iff {x : PGame.{u}} :
    IsShort x ↔
      Finite x.LeftMoves ∧ Finite x.RightMoves ∧
        (∀ i, IsShort (x.moveLeft i)) ∧ (∀ j, IsShort (x.moveRight j)) :=
  ⟨fun h ↦ by cases h with | @mk _ hfinL hfinR hL hR => exact ⟨hfinL, hfinR, hL, hR⟩,
    fun ⟨hfinL, hfinR, hL, hR⟩ ↦ @IsShort.mk x hfinL hfinR hL hR⟩

/-- Constructor-level characterization of short pre-games on `PGame.mk xl xr xL xR`. -/
theorem isShort_mk_iff {xl xr : Type u} {xL : xl → PGame.{u}} {xR : xr → PGame.{u}} :
    IsShort (PGame.mk xl xr xL xR) ↔
      Finite xl ∧ Finite xr ∧ (∀ i, IsShort (xL i)) ∧ (∀ j, IsShort (xR j)) := by
  simpa only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk] using
    isShort_iff (x := PGame.mk xl xr xL xR)

/-- A short pre-game has finitely many Left moves. -/
theorem IsShort.finite_leftMoves (x : PGame.{u}) [h : IsShort x] : Finite x.LeftMoves :=
  (isShort_iff.mp h).1

/-- Finiteness instance on `x.LeftMoves` for a short pre-game `x`. -/
instance instFiniteLeftMoves (x : PGame.{u}) [IsShort x] : Finite x.LeftMoves :=
  IsShort.finite_leftMoves x

/-- A short pre-game has finitely many Right moves. -/
theorem IsShort.finite_rightMoves (x : PGame.{u}) [h : IsShort x] : Finite x.RightMoves :=
  (isShort_iff.mp h).2.1

/-- Finiteness instance on `x.RightMoves` for a short pre-game `x`. -/
instance instFiniteRightMoves (x : PGame.{u}) [IsShort x] : Finite x.RightMoves :=
  IsShort.finite_rightMoves x

/-- Every Left option of a short pre-game is short. -/
theorem IsShort.moveLeft (x : PGame.{u}) [h : IsShort x] (i : x.LeftMoves) :
    IsShort (x.moveLeft i) :=
  (isShort_iff.mp h).2.2.1 i

/-- Typeclass instance propagating `IsShort` to every Left option `x.moveLeft i`. -/
instance instIsShortMoveLeft (x : PGame.{u}) [IsShort x] (i : x.LeftMoves) :
    IsShort (x.moveLeft i) :=
  IsShort.moveLeft x i

/-- Every Right option of a short pre-game is short. -/
theorem IsShort.moveRight (x : PGame.{u}) [h : IsShort x] (j : x.RightMoves) :
    IsShort (x.moveRight j) :=
  (isShort_iff.mp h).2.2.2 j

/-- Typeclass instance propagating `IsShort` to every Right option `x.moveRight j`. -/
instance instIsShortMoveRight (x : PGame.{u}) [IsShort x] (j : x.RightMoves) :
    IsShort (x.moveRight j) :=
  IsShort.moveRight x j

/-- Every immediate option of a short pre-game is short. -/
theorem IsShort.of_isOption {x y : PGame.{u}} (h : IsOption x y) [IsShort y] : IsShort x := by
  rcases isOption_iff.mp h with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact IsShort.moveLeft y i
  · exact IsShort.moveRight y j

/-- Every subsequent subposition of a short pre-game is short. -/
theorem IsShort.of_subsequent {x y : PGame.{u}} (h : Subsequent x y) [hy : IsShort y] :
    IsShort x := by
  revert hy
  rw [subsequent_def] at h
  induction h with
  | single hxy =>
    intro hy
    exact @IsShort.of_isOption _ _ hxy hy
  | @tail z w _ hzw ih =>
    intro hw
    exact @ih (@IsShort.of_isOption z w hzw hw)

/-! ### 3. Algebraic closure and finite birthday bound for short pre-games -/

/-- The zero pre-game `0` is short. -/
instance instIsShortZero : IsShort (0 : PGame.{u}) :=
  IsShort.mk isEmptyElim isEmptyElim

/-- The unit pre-game `1` is short. -/
instance instIsShortOne : IsShort (1 : PGame.{u}) :=
  IsShort.mk (fun i ↦ by rw [one_moveLeft]; infer_instance) isEmptyElim

/-- Conway's impartial pre-game `star` is short. -/
instance instIsShortStar : IsShort (star : PGame.{u}) :=
  IsShort.mk
    (fun i ↦ by rw [star_moveLeft]; infer_instance)
    (fun j ↦ by rw [star_moveRight]; infer_instance)

/-- Negation preserves shortness of pre-games. -/
instance instIsShortNeg (x : PGame.{u}) [hx : IsShort x] : IsShort (-x) := by
  induction hx with
  | @mk x _ _ _ _ ihL ihR =>
    have : Finite (-x).LeftMoves := Finite.of_equiv x.RightMoves toLeftMovesNeg.symm
    have : Finite (-x).RightMoves := Finite.of_equiv x.LeftMoves toRightMovesNeg.symm
    refine IsShort.mk (fun j ↦ ?_) (fun i ↦ ?_)
    · rw [moveLeft_neg']
      exact ihR (toLeftMovesNeg j)
    · rw [moveRight_neg']
      exact ihL (toRightMovesNeg i)

/-- `-x` is short if and only if `x` is short. -/
@[simp, grind =]
theorem isShort_neg_iff {x : PGame.{u}} : IsShort (-x) ↔ IsShort x :=
  ⟨fun h ↦ by simpa only [neg_neg] using @instIsShortNeg (-x) h, fun h ↦ @instIsShortNeg x h⟩

/-- The pre-game `-1` is short. -/
theorem isShort_neg_one : IsShort (-1 : PGame.{u}) := inferInstance

/-- Disjunctive sum preserves shortness of pre-games. -/
instance instIsShortAdd (x y : PGame.{u}) [hx : IsShort x] [hy : IsShort y] :
    IsShort (x + y) := by
  induction hx generalizing y with
  | @mk x hfinxL hfinxR hxL hxR ihxL ihxR =>
    induction hy with
    | @mk y hfinyL hfinyR hyL hyR ihyL ihyR =>
      have hy_short : IsShort y := @IsShort.mk y hfinyL hfinyR hyL hyR
      have : Finite (x + y).LeftMoves :=
        Finite.of_equiv (x.LeftMoves ⊕ y.LeftMoves) toLeftMovesAdd.symm
      have : Finite (x + y).RightMoves :=
        Finite.of_equiv (x.RightMoves ⊕ y.RightMoves) toRightMovesAdd.symm
      refine IsShort.mk (forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_⟩)
        (forall_rightMoves_add.mpr ⟨fun j ↦ ?_, fun j' ↦ ?_⟩)
      · rw [add_moveLeft_inl]
        exact @ihxL i y hy_short
      · rw [add_moveLeft_inr]
        exact ihyL i'
      · rw [add_moveRight_inl]
        exact @ihxR j y hy_short
      · rw [add_moveRight_inr]
        exact ihyR j'

/-- Subtraction `x - y` preserves shortness of pre-games. -/
instance instIsShortSub (x y : PGame.{u}) [IsShort x] [IsShort y] : IsShort (x - y) := by
  rw [sub_eq_add_neg]
  infer_instance

/-- Structural relabelling transports `IsShort` forward. -/
theorem Relabelling.isShort {x y : PGame.{u}} (r : Relabelling x y) [hx : IsShort x] :
    IsShort y := by
  induction hx generalizing y with
  | @mk x _ _ _ _ ihL ihR =>
    have : Finite y.LeftMoves := Finite.of_equiv x.LeftMoves r.equivLeft
    have : Finite y.RightMoves := Finite.of_equiv x.RightMoves r.equivRight
    exact IsShort.mk
      (fun i ↦ ihL (r.equivLeft.symm i) (r.moveLeftSymm i))
      (fun j ↦ ihR (r.equivRight.symm j) (r.moveRight j))

/-- Structurally relabelled pre-games are simultaneously short or non-short. -/
theorem Relabelling.isShort_iff {x y : PGame.{u}} (r : Relabelling x y) :
    IsShort x ↔ IsShort y :=
  ⟨fun h ↦ @r.isShort x y h, fun h ↦ @r.symm.isShort y x h⟩

private theorem exists_nat_gt_of_finite {ι : Type*} [Finite ι] {f : ι → Ordinal.{u}}
    (hf : ∀ i, f i < Ordinal.omega0) : ∃ n : ℕ, ∀ i, f i < (n : Ordinal.{u}) := by
  have hfin : ∀ (k : ℕ) (g : Fin k → Ordinal.{u}),
      (∀ i, g i < Ordinal.omega0) → ∃ n : ℕ, ∀ i, g i < (n : Ordinal.{u}) := by
    intro k
    induction k with
    | zero => exact fun _ _ ↦ ⟨0, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro g hg
      obtain ⟨n₁, hn₁⟩ := ih (fun i ↦ g i.castSucc) (fun i ↦ hg i.castSucc)
      obtain ⟨n₂, hn₂⟩ := Ordinal.lt_omega0.mp (hg (Fin.last k))
      refine ⟨max n₁ (n₂ + 1), Fin.lastCases ?_ fun i ↦ ?_⟩
      · rw [hn₂]
        exact Nat.cast_lt.mpr ((Nat.lt_succ_self n₂).trans_le (le_max_right _ _))
      · exact (hn₁ i).trans_le (Nat.cast_le.mpr (le_max_left _ _))
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨n, hn⟩ := hfin k (fun i ↦ f (e.symm i)) (fun i ↦ hf (e.symm i))
  exact ⟨n, fun i ↦ by simpa only [Equiv.symm_apply_apply] using hn (e i)⟩

/-- Every short pre-game has ordinal birthday strictly smaller than `Ordinal.omega0`. -/
theorem IsShort.birthday_lt_omega0 (x : PGame.{u}) [hx : IsShort x] :
    x.birthday < Ordinal.omega0 := by
  induction hx with
  | @mk x _ _ _ _ ihL ihR =>
    obtain ⟨nL, hnL⟩ := exists_nat_gt_of_finite ihL
    obtain ⟨nR, hnR⟩ := exists_nat_gt_of_finite ihR
    refine (birthday_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩).trans_lt
      (Ordinal.natCast_lt_omega0 (max nL nR))
    · exact (hnL i).trans_le (Nat.cast_le.mpr (le_max_left nL nR))
    · exact (hnR j).trans_le (Nat.cast_le.mpr (le_max_right nL nR))

/-- Every short pre-game has a natural-number ordinal birthday. -/
theorem IsShort.exists_nat_birthday (x : PGame.{u}) [IsShort x] :
    ∃ n : ℕ, x.birthday = n :=
  Ordinal.lt_omega0.mp (IsShort.birthday_lt_omega0 x)

/-- Every short pre-game is bounded below and above by `-(N : Ordinal).toPGame` and
`(N : Ordinal).toPGame` for some natural number `N`. -/
theorem IsShort.exists_nat_toPGame_bounds (x : PGame.{u}) [IsShort x] :
    ∃ N : ℕ, -(N : Ordinal.{u}).toPGame ≤ x ∧ x ≤ (N : Ordinal.{u}).toPGame := by
  obtain ⟨N, hN⟩ := IsShort.exists_nat_birthday x
  exact ⟨N, neg_toPGame_le_of_birthday_le hN.le, le_toPGame_of_birthday_le hN.le⟩

end SetTheory.PGame

/-! ### 4. Finite ordinal pre-games and non-shortness of `Ordinal.omega0.toPGame` -/

namespace Ordinal

/-- For every natural number `n`, the canonical ordinal pre-game `(n : Ordinal).toPGame` is
short. -/
instance instIsShortNatCastToPGame (n : ℕ) :
    SetTheory.PGame.IsShort (n : Ordinal.{u}).toPGame := by
  refine Nat.strongRecOn n fun k ih ↦ ?_
  have : Finite (Set.Iio (k : Ordinal.{u})) :=
    finite_Iio_of_lt_omega0 (natCast_lt_omega0 k)
  have : Finite (k : Ordinal.{u}).toPGame.LeftMoves :=
    Finite.of_equiv (Set.Iio (k : Ordinal.{u})) (toLeftMovesToPGame (k : Ordinal.{u})).symm
  refine SetTheory.PGame.IsShort.mk (fun i ↦ ?_) isEmptyElim
  rw [toPGame_moveLeft']
  have hi : (toLeftMovesToPGame (k : Ordinal.{u}) i).1 < (k : Ordinal.{u}) :=
    (toLeftMovesToPGame (k : Ordinal.{u}) i).2
  obtain ⟨m, hm⟩ := eq_natCast_of_le_natCast hi.le
  rw [hm] at hi ⊢
  exact ih m (Nat.cast_lt.mp hi)

/-- A canonical ordinal pre-game `o.toPGame` is short if and only if `o < Ordinal.omega0`. -/
@[simp, grind =]
theorem isShort_toPGame_iff {o : Ordinal.{u}} :
    SetTheory.PGame.IsShort o.toPGame ↔ o < omega0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [birthday_toPGame] using
      @SetTheory.PGame.IsShort.birthday_lt_omega0 o.toPGame h
  · obtain ⟨n, rfl⟩ := lt_omega0.mp h
    infer_instance

/-- The canonical pre-game `Ordinal.omega0.toPGame` is not short. -/
theorem not_isShort_omega0_toPGame : ¬ SetTheory.PGame.IsShort omega0.{u}.toPGame :=
  mt isShort_toPGame_iff.mp (lt_irrefl _)

/-- Every Left option of `Ordinal.omega0.toPGame` is short, even though `Ordinal.omega0.toPGame`
itself is not short. -/
theorem isShort_moveLeft_omega0_toPGame (i : omega0.{u}.toPGame.LeftMoves) :
    SetTheory.PGame.IsShort (omega0.{u}.toPGame.moveLeft i) := by
  rw [toPGame_moveLeft']
  exact isShort_toPGame_iff.mpr (toLeftMovesToPGame omega0.{u} i).2

/-- Every immediate option of `Ordinal.omega0.toPGame` is short. -/
theorem isShort_of_isOption_omega0_toPGame {x : SetTheory.PGame.{u}}
    (h : SetTheory.PGame.IsOption x omega0.{u}.toPGame) : SetTheory.PGame.IsShort x := by
  rcases SetTheory.PGame.isOption_iff.mp h with ⟨i, rfl⟩ | hR
  · exact isShort_moveLeft_omega0_toPGame i
  · exact (not_exists.mpr isEmptyElim hR).elim

end Ordinal

namespace SetTheory.PGame

/-- Non-vacuity witness on nontrivial `PGame.{u}`: there exists a short pre-game. -/
theorem exists_isShort : ∃ x : PGame.{u}, IsShort x := ⟨1, inferInstance⟩

/-- Non-tautology witness on nontrivial `PGame.{u}`: there exists a pre-game that is not short. -/
theorem exists_not_isShort : ∃ x : PGame.{u}, ¬ IsShort x :=
  ⟨Ordinal.omega0.{u}.toPGame, Ordinal.not_isShort_omega0_toPGame⟩

end SetTheory.PGame
