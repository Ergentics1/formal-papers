module

public import PaperLib.SetTheory.Game.Short

/-!
# Surreal Pre-Games, Linearly Ordered Group Structure, and Conway's Simplicity Theorem

This module carves out Conway's *numeric* (or *surreal*) pre-games inside `SetTheory.PGame`,
constructs the linearly ordered abelian group `SetTheory.Surreal` (`No`) modulo Conway equivalence,
and establishes Conway's Simplicity Theorem together with the dyadic half `{0 | 1}`:

1. **Numeric pre-games (`SetTheory.PGame.IsNumeric`)**: hereditary cross-option cut condition
   `x.moveLeft i < x.moveRight j` with descent along `IsOption` and `Subsequent`.
2. **Total order and option sandwiching**: linear comparability `x ≤ y ∨ y ≤ x`, `LF ↔ <`, absence
   of `Fuzzy`, and strict option sandwiching `x.moveLeft i < x < x.moveRight j`.
3. **Algebraic closure and `SetTheory.Surreal`**: closure of `IsNumeric` under `0`, `1`, `-1`,
   `o.toPGame`, `-`, `+`, and `Relabelling`; the nontrivial linearly ordered abelian group
   `Surreal`; and order embeddings `Surreal.toGameOrderEmbedding` and `Ordinal.toSurreal`.
4. **Conway's Simplicity Theorem and the dyadic half**: option-betweenness `PGame.Fits`, simplicity
   and minimal-birthday criteria, and `PGame.half = {0 | 1}` with `(half + half).Equiv 1`.

## Main declarations

- `SetTheory.PGame.IsNumeric`, `SetTheory.PGame.isNumeric_iff`, `SetTheory.PGame.isNumeric_mk_iff`,
  `SetTheory.PGame.IsNumeric.moveLeft_lt_moveRight`, `SetTheory.PGame.IsNumeric.moveLeft`,
  `SetTheory.PGame.IsNumeric.moveRight`, `SetTheory.PGame.IsNumeric.of_isOption`,
  `SetTheory.PGame.IsNumeric.of_subsequent`: numeric pre-games and subposition inheritance.
- `SetTheory.PGame.IsNumeric.le_total`, `SetTheory.PGame.IsNumeric.lf_iff_lt`,
  `SetTheory.PGame.IsNumeric.not_le_iff_lt`, `SetTheory.PGame.IsNumeric.not_fuzzy`,
  `SetTheory.PGame.IsNumeric.le_iff_forall_lt`, `SetTheory.PGame.IsNumeric.moveLeft_lt`,
  `SetTheory.PGame.IsNumeric.lt_moveRight`: linear comparability and strict option sandwiching.
- `SetTheory.PGame.instIsNumericZero`, `SetTheory.PGame.instIsNumericOne`,
  `SetTheory.PGame.instIsNumericNeg`, `SetTheory.PGame.instIsNumericAdd`,
  `SetTheory.PGame.instIsNumericSub`, `Ordinal.instIsNumericToPGame`,
  `SetTheory.PGame.Relabelling.isNumeric`, `SetTheory.PGame.not_isNumeric_star`,
  `SetTheory.Surreal`, `SetTheory.Surreal.toGame`, `SetTheory.Surreal.toGameOrderEmbedding`,
  `SetTheory.Surreal.star_notMem_range_toGame`, `Ordinal.toSurreal`: closure of numeric pre-games,
  the linearly ordered group of surreal numbers, and embeddings into `Game` and from `Ordinal`.
- `SetTheory.PGame.Fits`, `SetTheory.PGame.IsNumeric.equiv_of_fits_of_not_fits`,
  `SetTheory.PGame.IsNumeric.equiv_of_fits_minimal_birthday`,
  `SetTheory.PGame.IsNumeric.exists_minimal_birthday_fits`, `SetTheory.PGame.half`,
  `SetTheory.PGame.birthday_half`, `SetTheory.PGame.half_add_half_equiv_one`,
  `SetTheory.Surreal.half`, `SetTheory.Surreal.half_add_half`: Conway's Simplicity Theorem and the
  dyadic half.
-/

@[expose] public noncomputable section

universe u

/-! ### 1. Numeric (surreal) pre-games -/

namespace SetTheory.PGame

/-- A pre-game `x` is *numeric* (or *surreal*) if every Left option of `x` is strictly less than
every Right option of `x` and all Left and Right options of `x` are hereditarily numeric. -/
@[class] inductive IsNumeric : PGame.{u} → Prop
  | mk {x : PGame.{u}} (hLR : ∀ i j, x.moveLeft i < x.moveRight j)
      (hL : ∀ i, IsNumeric (x.moveLeft i)) (hR : ∀ j, IsNumeric (x.moveRight j)) : IsNumeric x

/-- Recursive characterization of numeric pre-games: `IsNumeric x` holds if and only if every Left
option of `x` is strictly less than every Right option of `x` and every Left option and Right
option of `x` is numeric. -/
theorem isNumeric_iff {x : PGame.{u}} :
    IsNumeric x ↔
      (∀ i j, x.moveLeft i < x.moveRight j) ∧
        (∀ i, IsNumeric (x.moveLeft i)) ∧ (∀ j, IsNumeric (x.moveRight j)) :=
  ⟨fun h ↦ by cases h with | mk hLR hL hR => exact ⟨hLR, hL, hR⟩,
    fun ⟨hLR, hL, hR⟩ ↦ IsNumeric.mk hLR hL hR⟩

/-- Constructor-level characterization of numeric pre-games on `PGame.mk xl xr xL xR`. -/
theorem isNumeric_mk_iff {xl xr : Type u} {xL : xl → PGame.{u}} {xR : xr → PGame.{u}} :
    IsNumeric (PGame.mk xl xr xL xR) ↔
      (∀ i j, xL i < xR j) ∧ (∀ i, IsNumeric (xL i)) ∧ (∀ j, IsNumeric (xR j)) := by
  simpa only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk] using
    isNumeric_iff (x := PGame.mk xl xr xL xR)

/-- In a numeric pre-game `x`, every Left option is strictly less than every Right option. -/
theorem IsNumeric.moveLeft_lt_moveRight (x : PGame.{u}) [h : IsNumeric x] (i : x.LeftMoves)
    (j : x.RightMoves) : x.moveLeft i < x.moveRight j :=
  (isNumeric_iff.mp h).1 i j

/-- Every Left option of a numeric pre-game is numeric. -/
theorem IsNumeric.moveLeft (x : PGame.{u}) [h : IsNumeric x] (i : x.LeftMoves) :
    IsNumeric (x.moveLeft i) :=
  (isNumeric_iff.mp h).2.1 i

/-- Typeclass instance propagating `IsNumeric` to every Left option `x.moveLeft i`. -/
instance instIsNumericMoveLeft (x : PGame.{u}) [IsNumeric x] (i : x.LeftMoves) :
    IsNumeric (x.moveLeft i) :=
  IsNumeric.moveLeft x i

/-- Every Right option of a numeric pre-game is numeric. -/
theorem IsNumeric.moveRight (x : PGame.{u}) [h : IsNumeric x] (j : x.RightMoves) :
    IsNumeric (x.moveRight j) :=
  (isNumeric_iff.mp h).2.2 j

/-- Typeclass instance propagating `IsNumeric` to every Right option `x.moveRight j`. -/
instance instIsNumericMoveRight (x : PGame.{u}) [IsNumeric x] (j : x.RightMoves) :
    IsNumeric (x.moveRight j) :=
  IsNumeric.moveRight x j

/-- Every immediate option of a numeric pre-game is numeric. -/
theorem IsNumeric.of_isOption {x y : PGame.{u}} (h : IsOption x y) [IsNumeric y] : IsNumeric x := by
  rcases isOption_iff.mp h with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact IsNumeric.moveLeft y i
  · exact IsNumeric.moveRight y j

/-- Every subsequent subposition of a numeric pre-game is numeric. -/
theorem IsNumeric.of_subsequent {x y : PGame.{u}} (h : Subsequent x y) [hy : IsNumeric y] :
    IsNumeric x := by
  revert hy; rw [subsequent_def] at h
  induction h with
  | single hxy => intro hy; exact @IsNumeric.of_isOption _ _ hxy hy
  | @tail z w _ hzw ih => intro hw; exact @ih (@IsNumeric.of_isOption z w hzw hw)

/-! ### 2. Option sandwiching and total order on numeric pre-games -/

/-- **Total comparability of numeric pre-games.** For any two numeric pre-games `x` and `y`, either
`x ≤ y` or `y ≤ x`. -/
theorem IsNumeric.le_total (x y : PGame.{u}) [IsNumeric x] [IsNumeric y] : x ≤ y ∨ y ≤ x := by
  suffices ∀ a : PGame.{u}, IsNumeric a → ∀ b : PGame.{u}, IsNumeric b → a ≤ b ∨ b ≤ a from
    this x inferInstance y inferInstance
  intro a
  refine Subsequent.induction a fun x ihx hx b ↦ Subsequent.induction b fun y _ hy ↦ ?_
  by_cases hxy : x ≤ y
  · exact Or.inl hxy
  · refine Or.inr ?_
    rcases lf_iff_exists_le.mp (not_le.mp hxy) with ⟨i₀, hyxL⟩ | ⟨j₀, hyRx⟩
    · refine le_of_forall_lf (fun i' ↦ ?_) (fun j ↦ lf_of_le_of_lf hyxL
        (lt_iff_le_and_lf.mp (@IsNumeric.moveLeft_lt_moveRight x hx i₀ j)).2)
      have hlf : LF (y.moveLeft i') (x.moveLeft i₀) := lf_of_lf_of_le (moveLeft_lf y i') hyxL
      have htot := ihx (x.moveLeft i₀) (Subsequent.moveLeft x i₀)
        (@IsNumeric.moveLeft x hx i₀) (y.moveLeft i') (@IsNumeric.moveLeft y hy i')
      exact lf_of_le_moveLeft (htot.resolve_left (lf_iff_not_ge.mp hlf))
    · refine le_of_forall_lf (fun i' ↦ lf_of_lf_of_le
        (lt_iff_le_and_lf.mp (@IsNumeric.moveLeft_lt_moveRight y hy i' j₀)).2 hyRx) (fun j ↦ ?_)
      have hlf : LF (y.moveRight j₀) (x.moveRight j) := lf_of_le_of_lf hyRx (lf_moveRight x j)
      have htot := ihx (x.moveRight j) (Subsequent.moveRight x j)
        (@IsNumeric.moveRight x hx j) (y.moveRight j₀) (@IsNumeric.moveRight y hy j₀)
      exact lf_of_moveRight_le (htot.resolve_left (lf_iff_not_ge.mp hlf))

/-- On numeric pre-games, the less-or-fuzzy relation `LF` coincides with strict inequality `<`. -/
@[simp, grind =]
theorem IsNumeric.lf_iff_lt {x y : PGame.{u}} [IsNumeric x] [IsNumeric y] : LF x y ↔ x < y :=
  ⟨fun h ↦ lt_iff_le_and_lf.mpr ⟨(IsNumeric.le_total x y).resolve_right (lf_iff_not_ge.mp h), h⟩,
    fun h ↦ (lt_iff_le_and_lf.mp h).2⟩

/-- On numeric pre-games, `¬ x ≤ y` holds if and only if `y < x`. -/
@[grind =] theorem IsNumeric.not_le_iff_lt {x y : PGame.{u}} [IsNumeric x] [IsNumeric y] :
    ¬ x ≤ y ↔ y < x :=
  not_le.trans IsNumeric.lf_iff_lt

/-- No two numeric pre-games are fuzzy (incomparable). -/
@[simp]
theorem IsNumeric.not_fuzzy (x y : PGame.{u}) [IsNumeric x] [IsNumeric y] : ¬ x.Fuzzy y := by
  intro h
  rcases fuzzy_iff_not_le_and_not_ge.mp h with ⟨h₁, h₂⟩
  exact (IsNumeric.le_total x y).elim h₁ h₂

/-- For numeric pre-games `x` and `y`, `x ≤ y` holds if and only if every Left option of `x` is
strictly less than `y` and `x` is strictly less than every Right option of `y`. -/
theorem IsNumeric.le_iff_forall_lt {x y : PGame.{u}} [IsNumeric x] [IsNumeric y] :
    x ≤ y ↔ (∀ i, x.moveLeft i < y) ∧ (∀ j, x < y.moveRight j) := by
  rw [le_iff_forall_lf]
  exact and_congr (forall_congr' fun _ ↦ IsNumeric.lf_iff_lt)
    (forall_congr' fun _ ↦ IsNumeric.lf_iff_lt)

/-- **Strict option sandwiching (Left).** Every Left option of a numeric pre-game `x` is strictly
less than `x`. -/
theorem IsNumeric.moveLeft_lt (x : PGame.{u}) [IsNumeric x] (i : x.LeftMoves) :
    x.moveLeft i < x :=
  IsNumeric.lf_iff_lt.mp (moveLeft_lf x i)

/-- **Strict option sandwiching (Right).** Every numeric pre-game `x` is strictly less than each of
its Right options. -/
theorem IsNumeric.lt_moveRight (x : PGame.{u}) [IsNumeric x] (j : x.RightMoves) :
    x < x.moveRight j :=
  IsNumeric.lf_iff_lt.mp (lf_moveRight x j)

/-! ### 3. Algebraic closure of numeric pre-games and the surreal group `SetTheory.Surreal` -/

/-- The zero pre-game `0` is numeric. -/
instance instIsNumericZero : IsNumeric (0 : PGame.{u}) :=
  IsNumeric.mk (fun i ↦ i.elim) isEmptyElim isEmptyElim

/-- The unit pre-game `1` is numeric. -/
instance instIsNumericOne : IsNumeric (1 : PGame.{u}) :=
  IsNumeric.mk (fun _ j ↦ j.elim) (fun i ↦ by rw [one_moveLeft]; infer_instance) isEmptyElim

/-- Negation preserves numericity of pre-games. -/
instance instIsNumericNeg (x : PGame.{u}) [hx : IsNumeric x] : IsNumeric (-x) := by
  induction hx with
  | @mk x hLR _ _ ihL ihR =>
    refine IsNumeric.mk (fun j i ↦ ?_) (fun j ↦ ?_) (fun i ↦ ?_)
    · rw [moveLeft_neg', moveRight_neg', neg_lt_neg_iff]
      exact hLR (toRightMovesNeg i) (toLeftMovesNeg j)
    · rw [moveLeft_neg']; exact ihR (toLeftMovesNeg j)
    · rw [moveRight_neg']; exact ihL (toRightMovesNeg i)

/-- `-x` is numeric if and only if `x` is numeric. -/
@[simp, grind =] theorem isNumeric_neg_iff {x : PGame.{u}} : IsNumeric (-x) ↔ IsNumeric x :=
  ⟨fun h ↦ by simpa only [neg_neg] using @instIsNumericNeg (-x) h, fun h ↦ @instIsNumericNeg x h⟩

/-- The pre-game `-1` is numeric. -/
theorem isNumeric_neg_one : IsNumeric (-1 : PGame.{u}) := inferInstance

end SetTheory.PGame

namespace Ordinal

/-- Every canonical Conway ordinal pre-game `o.toPGame` is numeric. -/
instance instIsNumericToPGame (o : Ordinal.{u}) : SetTheory.PGame.IsNumeric o.toPGame := by
  refine WellFoundedLT.induction
    (motive := fun a : Ordinal.{u} ↦ SetTheory.PGame.IsNumeric a.toPGame) o fun a ih ↦
      SetTheory.PGame.IsNumeric.mk (fun _ j ↦ isEmptyElim j) (fun i ↦ ?_) isEmptyElim
  rw [toPGame_moveLeft']
  exact ih (toLeftMovesToPGame a i).1 (toLeftMovesToPGame a i).2

end Ordinal

namespace SetTheory.PGame

/-- Disjunctive sum preserves numericity of pre-games. -/
instance instIsNumericAdd (x y : PGame.{u}) [hx : IsNumeric x] [hy : IsNumeric y] :
    IsNumeric (x + y) := by
  induction hx generalizing y with
  | @mk x hxLR hxL hxR ihxL ihxR =>
    induction hy with
    | @mk y hyLR hyL hyR ihyL ihyR =>
      have hx_num : IsNumeric x := IsNumeric.mk hxLR hxL hxR
      have hy_num : IsNumeric y := IsNumeric.mk hyLR hyL hyR
      refine IsNumeric.mk
        (forall_leftMoves_add.mpr ⟨fun i ↦ forall_rightMoves_add.mpr ⟨fun j ↦ ?_, fun j' ↦ ?_⟩,
          fun i' ↦ forall_rightMoves_add.mpr ⟨fun j ↦ ?_, fun j' ↦ ?_⟩⟩)
        (forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_⟩)
        (forall_rightMoves_add.mpr ⟨fun j ↦ ?_, fun j' ↦ ?_⟩)
      · rw [add_moveLeft_inl, add_moveRight_inl, add_lt_add_iff_right]; exact hxLR i j
      · rw [add_moveLeft_inl, add_moveRight_inr]
        exact ((add_lt_add_iff_right y).mpr (@IsNumeric.moveLeft_lt x hx_num i)).trans
          ((add_lt_add_iff_left x).mpr (@IsNumeric.lt_moveRight y hy_num j'))
      · rw [add_moveLeft_inr, add_moveRight_inl]
        exact ((add_lt_add_iff_left x).mpr (@IsNumeric.moveLeft_lt y hy_num i')).trans
          ((add_lt_add_iff_right y).mpr (@IsNumeric.lt_moveRight x hx_num j))
      · rw [add_moveLeft_inr, add_moveRight_inr, add_lt_add_iff_left]; exact hyLR i' j'
      · rw [add_moveLeft_inl]; exact @ihxL i y hy_num
      · rw [add_moveLeft_inr]; exact ihyL i'
      · rw [add_moveRight_inl]; exact @ihxR j y hy_num
      · rw [add_moveRight_inr]; exact ihyR j'

/-- Subtraction `x - y` preserves numericity of pre-games. -/
instance instIsNumericSub (x y : PGame.{u}) [IsNumeric x] [IsNumeric y] : IsNumeric (x - y) := by
  rw [sub_eq_add_neg]; infer_instance

/-- Structural relabelling transports `IsNumeric` forward. -/
theorem Relabelling.isNumeric {x y : PGame.{u}} (r : Relabelling x y) [hx : IsNumeric x] :
    IsNumeric y := by
  induction hx generalizing y with
  | @mk x hLR _ _ ihL ihR =>
    exact IsNumeric.mk
      (fun i j ↦ ((r.moveLeftSymm i).equiv.lt_congr (r.moveRight j).equiv).mp
        (hLR (r.equivLeft.symm i) (r.equivRight.symm j)))
      (fun i ↦ ihL (r.equivLeft.symm i) (r.moveLeftSymm i))
      (fun j ↦ ihR (r.equivRight.symm j) (r.moveRight j))

/-- Structurally relabelled pre-games are simultaneously numeric or non-numeric. -/
theorem Relabelling.isNumeric_iff {x y : PGame.{u}} (r : Relabelling x y) :
    IsNumeric x ↔ IsNumeric y :=
  ⟨fun h ↦ @r.isNumeric x y h, fun h ↦ @r.symm.isNumeric y x h⟩

/-- Conway's first-player-win impartial pre-game `star = {0 | 0}` is not numeric. -/
theorem not_isNumeric_star : ¬ IsNumeric (star : PGame.{u}) :=
  fun h ↦ @IsNumeric.not_fuzzy star 0 h inferInstance fuzzy_star_zero

/-- Non-vacuity witness on nontrivial `PGame.{u}`: there exists a numeric pre-game. -/
theorem exists_isNumeric : ∃ x : PGame.{u}, IsNumeric x := ⟨1, inferInstance⟩

/-- Non-tautology witness on nontrivial `PGame.{u}`: there exists a pre-game that is not numeric. -/
theorem exists_not_isNumeric : ∃ x : PGame.{u}, ¬ IsNumeric x := ⟨star, not_isNumeric_star⟩

/-- The canonical setoid on numeric pre-games `{x : PGame.{u} // x.IsNumeric}` induced by Conway
equivalence `PGame.Equiv`. -/
def numericSetoid : Setoid {x : PGame.{u} // IsNumeric x} where
  r a b := a.1.Equiv b.1
  iseqv := ⟨fun a ↦ Equiv.refl a.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two numeric pre-game subtypes are related by `numericSetoid` iff their underlying pre-games are
Conway-equivalent. -/
@[simp, grind =] theorem numericSetoid_r {a b : {x : PGame.{u} // IsNumeric x}} :
    numericSetoid a b ↔ a.1.Equiv b.1 := Iff.rfl

end SetTheory.PGame

namespace SetTheory

/-- The type of surreal numbers in universe `u`, defined as the quotient of numeric pre-games
modulo Conway equivalence `PGame.numericSetoid`. -/
def Surreal : Type (u + 1) := Quotient PGame.numericSetoid.{u}

namespace Surreal

/-- Canonical quotient projection from a numeric pre-game `x` to its surreal number `[x]`. -/
def mk (x : PGame.{u}) [PGame.IsNumeric x] : Surreal.{u} :=
  Quotient.mk PGame.numericSetoid ⟨x, inferInstance⟩

/-- Definitional unfolding of `Surreal.mk` as `Quotient.mk PGame.numericSetoid`. -/
theorem mk_def (x : PGame.{u}) [hx : PGame.IsNumeric x] :
    mk x = Quotient.mk PGame.numericSetoid ⟨x, hx⟩ := rfl

/-- Quotient induction principle for `Surreal.{u}` along numeric pre-game representatives. -/
@[elab_as_elim]
theorem ind {C : Surreal.{u} → Prop} (h : ∀ (x : PGame.{u}) [PGame.IsNumeric x], C (mk x))
    (s : Surreal.{u}) : C s :=
  Quotient.ind (fun a ↦ @h a.1 a.2) s

/-- Two numeric pre-games represent equal surreal numbers iff they are Conway-equivalent. -/
@[simp, grind =] theorem mk_eq_mk {x y : PGame.{u}} [PGame.IsNumeric x] [PGame.IsNumeric y] :
    mk x = mk y ↔ x.Equiv y :=
  Quotient.eq.trans PGame.numericSetoid_r

/-- The zero surreal number `[0]`. -/
instance instZero : Zero Surreal.{u} := ⟨mk 0⟩

/-- The unit surreal number `[1]`. -/
instance instOne : One Surreal.{u} := ⟨mk 1⟩

/-- Default inhabitant `0` of `Surreal.{u}`. -/
instance instInhabited : Inhabited Surreal.{u} := ⟨0⟩

/-- Addition on `Surreal.{u}` descended from disjunctive sum of numeric pre-games. -/
instance instAdd : Add Surreal.{u} :=
  ⟨Quotient.lift₂ (fun a b ↦ @mk (a.1 + b.1) (@PGame.instIsNumericAdd a.1 b.1 a.2 b.2))
    fun _ _ _ _ hx hy ↦ Quotient.sound (PGame.numericSetoid_r.mpr (hx.add_congr hy))⟩

/-- Negation on `Surreal.{u}` descended from negation of numeric pre-games. -/
instance instNeg : Neg Surreal.{u} :=
  ⟨Quotient.lift (fun a ↦ @mk (-a.1) (@PGame.instIsNumericNeg a.1 a.2))
    fun _ _ hx ↦ Quotient.sound (PGame.numericSetoid_r.mpr hx.neg)⟩

/-- Subtraction `s - t := s + -t` on `Surreal.{u}`. -/
instance instSub : Sub Surreal.{u} := ⟨fun s t ↦ s + -t⟩

/-- Order relation `≤` on `Surreal.{u}` descended from Conway's inequality on numeric pre-games. -/
instance instLE : LE Surreal.{u} :=
  ⟨Quotient.lift₂ (fun a b ↦ a.1 ≤ b.1) fun _ _ _ _ hx hy ↦ propext (hx.le_congr hy)⟩

/-- `Surreal.mk` maps `(0 : PGame)` to `(0 : Surreal)`. -/
@[simp, grind =] theorem mk_zero : mk (0 : PGame.{u}) = (0 : Surreal.{u}) := rfl

/-- `Surreal.mk` maps `(1 : PGame)` to `(1 : Surreal)`. -/
@[simp, grind =] theorem mk_one : mk (1 : PGame.{u}) = (1 : Surreal.{u}) := rfl

/-- `Surreal.mk` commutes with addition on numeric pre-games. -/
@[simp, grind =] theorem mk_add (x y : PGame.{u}) [PGame.IsNumeric x] [PGame.IsNumeric y] :
    mk (x + y) = mk x + mk y := rfl

/-- `Surreal.mk` commutes with negation on numeric pre-games. -/
@[simp, grind =] theorem mk_neg (x : PGame.{u}) [PGame.IsNumeric x] : mk (-x) = -mk x := rfl

/-- `Surreal.mk` commutes with subtraction on numeric pre-games. -/
@[simp, grind =] theorem mk_sub (x y : PGame.{u}) [PGame.IsNumeric x] [PGame.IsNumeric y] :
    mk (x - y) = mk x - mk y := rfl

/-- `Surreal.mk` preserves and reflects `≤` on numeric pre-games. -/
@[simp, grind =] theorem mk_le_mk {x y : PGame.{u}} [PGame.IsNumeric x] [PGame.IsNumeric y] :
    mk x ≤ mk y ↔ x ≤ y := Iff.rfl

/-- `Surreal.{u}` forms an additive commutative group under descended disjunctive sum. -/
instance instAddCommGroup : AddCommGroup Surreal.{u} where
  add_assoc a b c := by
    induction a using ind with | h x => induction b using ind with | h y =>
    induction c using ind with | h z => exact mk_eq_mk.mpr (PGame.add_assoc_equiv x y z)
  zero_add a := by induction a using ind with | h x => exact mk_eq_mk.mpr (PGame.zero_add_equiv x)
  add_zero a := by induction a using ind with | h x => exact mk_eq_mk.mpr (PGame.add_zero_equiv x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using ind with | h x => exact mk_eq_mk.mpr (PGame.neg_add_cancel_equiv x)
  add_comm a b := by
    induction a using ind with | h x => induction b using ind with | h y =>
    exact mk_eq_mk.mpr (PGame.add_comm_equiv x y)

/-- Conway's inequality on numeric pre-games descends to a `LinearOrder` on `Surreal.{u}`. -/
instance instLinearOrder : LinearOrder Surreal.{u} where
  le_refl a := by induction a using ind with | h x => exact PGame.le_refl x
  le_trans a b c := by
    induction a using ind with | h x => induction b using ind with | h y =>
    induction c using ind with | h z => exact PGame.le_trans
  le_antisymm a b := by
    induction a using ind with | h x => induction b using ind with | h y =>
    exact fun hxy hyx ↦ mk_eq_mk.mpr (PGame.equiv_iff_le_and_ge.mpr ⟨hxy, hyx⟩)
  le_total a b := by
    induction a using ind with | h x => induction b using ind with | h y =>
    exact PGame.IsNumeric.le_total x y
  toDecidableLE := Classical.decRel _

/-- `Surreal.mk` preserves and reflects `<` on numeric pre-games. -/
@[simp, grind =] theorem mk_lt_mk {x y : PGame.{u}} [PGame.IsNumeric x] [PGame.IsNumeric y] :
    mk x < mk y ↔ x < y := Iff.rfl

/-- Addition on `Surreal.{u}` is translation-monotone with respect to `≤`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid Surreal.{u} where
  add_le_add_left a b hab c := by
    induction a using ind with | h x => induction b using ind with | h y =>
    induction c using ind with | h z => exact PGame.add_le_add_right hab z

/-- The unit surreal number `1` is strictly positive: `0 < 1`. -/
theorem zero_lt_one : (0 : Surreal.{u}) < 1 := by
  rw [← mk_zero, ← mk_one, mk_lt_mk]; exact PGame.zero_lt_one

/-- `0` and `1` are distinct elements of `Surreal.{u}`. -/
theorem zero_ne_one : (0 : Surreal.{u}) ≠ 1 := zero_lt_one.ne

/-- `Surreal.{u}` is nontrivial, witnessed by `0 ≠ 1`. -/
instance instNontrivial : Nontrivial Surreal.{u} := ⟨⟨0, 1, zero_ne_one⟩⟩

/-- Canonical additive group homomorphism embedding `Surreal.{u}` into `Game.{u}` by forgetting
the numeric restriction on representatives. -/
def toGame : Surreal.{u} →+ Game.{u} where
  toFun := Quotient.lift (fun a ↦ Game.mk a.1) fun _ _ hx ↦ Game.mk_eq_mk.mpr hx
  map_zero' := rfl
  map_add' a b := by
    induction a using ind with | h x => induction b using ind with | h y => rfl

/-- `Surreal.toGame` sends `Surreal.mk x` to `Game.mk x`. -/
@[simp, grind =]
theorem toGame_mk (x : PGame.{u}) [PGame.IsNumeric x] : toGame (mk x) = Game.mk x := rfl

/-- `Surreal.toGame` sends `1` to `1`. -/
@[simp, grind =] theorem toGame_one : toGame (1 : Surreal.{u}) = 1 := rfl

/-- `Surreal.toGame` preserves and reflects `≤`. -/
@[simp, grind =] theorem toGame_le_iff {u₁ u₂ : Surreal.{u}} : toGame u₁ ≤ toGame u₂ ↔ u₁ ≤ u₂ := by
  induction u₁ using ind with | h x => induction u₂ using ind with | h y => rfl

/-- `Surreal.toGame` preserves and reflects `<`. -/
@[simp, grind =] theorem toGame_lt_iff {u₁ u₂ : Surreal.{u}} : toGame u₁ < toGame u₂ ↔ u₁ < u₂ := by
  induction u₁ using ind with | h x => induction u₂ using ind with | h y => rfl

/-- The canonical homomorphism `Surreal.toGame` is injective. -/
theorem toGame_injective : Function.Injective (toGame : Surreal.{u} → Game.{u}) :=
  fun _ _ h ↦ le_antisymm (toGame_le_iff.mp h.le) (toGame_le_iff.mp h.ge)

/-- Injectivity equivalence for `Surreal.toGame`. -/
@[simp, grind =] theorem toGame_inj {u₁ u₂ : Surreal.{u}} : toGame u₁ = toGame u₂ ↔ u₁ = u₂ :=
  toGame_injective.eq_iff

/-- Canonical bundled order embedding `Surreal.{u} ↪o Game.{u}` underlying `Surreal.toGame`. -/
def toGameOrderEmbedding : Surreal.{u} ↪o Game.{u} where
  toFun := toGame
  inj' := toGame_injective
  map_rel_iff' := toGame_le_iff

/-- The underlying function of `Surreal.toGameOrderEmbedding` coincides with `Surreal.toGame`. -/
@[simp, grind =] theorem coe_toGameOrderEmbedding :
    (toGameOrderEmbedding : Surreal.{u} → Game.{u}) = toGame := rfl

/-- Pointwise evaluation of `Surreal.toGameOrderEmbedding` equals `Surreal.toGame`. -/
@[grind =]
theorem toGameOrderEmbedding_apply (s : Surreal.{u}) : toGameOrderEmbedding s = toGame s := rfl

/-- `Game.star` does not lie in the image of `Surreal.toGame`, witnessing that `Surreal.{u}` embeds
as a proper subgroup of `Game.{u}`. -/
theorem star_notMem_range_toGame : Game.star ∉ Set.range (toGame : Surreal.{u} → Game.{u}) := by
  rintro ⟨s, hs⟩
  rcases le_total s 0 with hs0 | h0s
  · have hle : toGame s ≤ toGame 0 := toGame_le_iff.mpr hs0
    rw [hs, map_zero] at hle; exact Game.not_star_le_zero hle
  · have hle : toGame 0 ≤ toGame s := toGame_le_iff.mpr h0s
    rw [hs, map_zero] at hle; exact Game.not_zero_le_star hle

end Surreal

end SetTheory

namespace Ordinal

/-- Canonical order embedding of `Ordinal.{u}` into `SetTheory.Surreal.{u}` sending each ordinal
`o` to `SetTheory.Surreal.mk o.toPGame`. -/
noncomputable def toSurreal : Ordinal.{u} ↪o SetTheory.Surreal.{u} where
  toFun o := SetTheory.Surreal.mk o.toPGame
  inj' _ _ h := toPGame_equiv_iff.mp (SetTheory.Surreal.mk_eq_mk.mp h)
  map_rel_iff' := SetTheory.Surreal.mk_le_mk.trans toPGame_le_iff

/-- Definitional unfolding of `Ordinal.toSurreal` as the surreal class of `Ordinal.toPGame`. -/
theorem toSurreal_def (o : Ordinal.{u}) : toSurreal o = SetTheory.Surreal.mk o.toPGame := rfl

/-- Surreal quotient projection of `o.toPGame` simplifies to `o.toSurreal`. -/
@[simp, grind =]
theorem surrealMk_toPGame (o : Ordinal.{u}) : SetTheory.Surreal.mk o.toPGame = toSurreal o := rfl

/-- `Ordinal.toSurreal` maps `0` to `0` in `SetTheory.Surreal`. -/
@[simp, grind =] theorem toSurreal_zero : toSurreal (0 : Ordinal.{u}) = 0 := by
  rw [toSurreal_def, ← SetTheory.Surreal.mk_zero, SetTheory.Surreal.mk_eq_mk]
  exact toPGame_zero_equiv

/-- `Ordinal.toSurreal` maps `1` to `1` in `SetTheory.Surreal`. -/
@[simp, grind =] theorem toSurreal_one : toSurreal (1 : Ordinal.{u}) = 1 := by
  rw [toSurreal_def, ← SetTheory.Surreal.mk_one, SetTheory.Surreal.mk_eq_mk]
  exact toPGame_one_equiv

/-- Embedding `Ordinal` into `SetTheory.Surreal` and then into `SetTheory.Game` agrees with
`Ordinal.toGame`. -/
@[simp, grind =] theorem toGame_toSurreal (o : Ordinal.{u}) :
    SetTheory.Surreal.toGame (toSurreal o) = toGame o := rfl

/-- `Ordinal.toSurreal` preserves and reflects `≤`. -/
@[grind =] theorem toSurreal_le_iff {a b : Ordinal.{u}} : toSurreal a ≤ toSurreal b ↔ a ≤ b :=
  toSurreal.le_iff_le

/-- `Ordinal.toSurreal` preserves and reflects `<`. -/
@[grind =] theorem toSurreal_lt_iff {a b : Ordinal.{u}} : toSurreal a < toSurreal b ↔ a < b :=
  toSurreal.lt_iff_lt

/-- `Ordinal.toSurreal` is injective. -/
theorem toSurreal_injective :
    Function.Injective (toSurreal : Ordinal.{u} → SetTheory.Surreal.{u}) :=
  toSurreal.injective

/-- Injectivity equivalence for `Ordinal.toSurreal`. -/
@[grind =] theorem toSurreal_inj {a b : Ordinal.{u}} : toSurreal a = toSurreal b ↔ a = b :=
  toSurreal.eq_iff_eq

end Ordinal

/-! ### 4. Conway's Simplicity Theorem and the dyadic half -/

namespace SetTheory.PGame

/-- A pre-game `z` *fits* a pre-game `x` (`z.Fits x`) if every Left option of `x` is strictly less
than `z` and `z` is strictly less than every Right option of `x`. -/
def Fits (z x : PGame.{u}) : Prop :=
  (∀ i, x.moveLeft i < z) ∧ (∀ j, z < x.moveRight j)

/-- Definitional unfolding of `PGame.Fits`. -/
theorem fits_def {z x : PGame.{u}} :
    z.Fits x = ((∀ i, x.moveLeft i < z) ∧ (∀ j, z < x.moveRight j)) := rfl

/-- Logical equivalence unfolding `z.Fits x` into strict Left and Right option bounds. -/
theorem fits_iff {z x : PGame.{u}} :
    z.Fits x ↔ (∀ i, x.moveLeft i < z) ∧ (∀ j, z < x.moveRight j) := Iff.rfl

/-- Constructor-level characterization of `z.Fits (mk xl xr xL xR)`. -/
@[simp, grind =] theorem fits_mk_iff {z : PGame.{u}} {xl xr : Type u} {xL : xl → PGame.{u}}
    {xR : xr → PGame.{u}} :
    z.Fits (mk xl xr xL xR) ↔ (∀ i, xL i < z) ∧ (∀ j, z < xR j) := Iff.rfl

/-- Every numeric pre-game fits itself by strict option sandwiching. -/
theorem IsNumeric.fits_self (x : PGame.{u}) [IsNumeric x] : x.Fits x :=
  ⟨IsNumeric.moveLeft_lt x, IsNumeric.lt_moveRight x⟩

/-- **Conway's Simplicity Theorem (option criterion).** If `x` and `z` are numeric pre-games such
that `z` fits `x` and no immediate Left or Right option of `z` fits `x`, then `z` is
Conway-equivalent to `x`. -/
theorem IsNumeric.equiv_of_fits_of_not_fits {x z : PGame.{u}} [IsNumeric x] [IsNumeric z]
    (hz : z.Fits x) (hL : ∀ i, ¬ (z.moveLeft i).Fits x)
    (hR : ∀ j, ¬ (z.moveRight j).Fits x) : z.Equiv x := by
  classical
  refine equiv_iff_le_and_ge.mpr
    ⟨IsNumeric.le_iff_forall_lt.mpr ⟨fun i' ↦ ?_, hz.2⟩,
      IsNumeric.le_iff_forall_lt.mpr ⟨hz.1, fun j' ↦ ?_⟩⟩
  · have hR' : ∀ j, z.moveLeft i' < x.moveRight j :=
      fun j ↦ (IsNumeric.moveLeft_lt z i').trans (hz.2 j)
    obtain ⟨i₀, hi₀⟩ := not_forall.mp (fun hL' ↦ hL i' (fits_iff.mpr ⟨hL', hR'⟩))
    exact (not_not.mp (mt IsNumeric.not_le_iff_lt.mp hi₀)).trans_lt (IsNumeric.moveLeft_lt x i₀)
  · have hL' : ∀ i, x.moveLeft i < z.moveRight j' :=
      fun i ↦ (hz.1 i).trans (IsNumeric.lt_moveRight z j')
    obtain ⟨j₀, hj₀⟩ := not_forall.mp (fun hR' ↦ hR j' (fits_iff.mpr ⟨hL', hR'⟩))
    exact (IsNumeric.lt_moveRight x j₀).trans_le (not_not.mp (mt IsNumeric.not_le_iff_lt.mp hj₀))

/-- **Conway's Simplicity Theorem (minimal-birthday formulation).** If `x` and `z` are numeric
pre-games such that `z` fits `x` and `z` minimizes `birthday` among all numeric pre-games fitting
`x`, then `z` is Conway-equivalent to `x`. -/
theorem IsNumeric.equiv_of_fits_minimal_birthday {x z : PGame.{u}} [IsNumeric x] [IsNumeric z]
    (hz : z.Fits x)
    (hmin : ∀ (w : PGame.{u}) [IsNumeric w], w.Fits x → z.birthday ≤ w.birthday) :
    z.Equiv x :=
  IsNumeric.equiv_of_fits_of_not_fits hz
    (fun i hi ↦ (birthday_moveLeft_lt z i).not_ge (hmin (z.moveLeft i) hi))
    (fun j hj ↦ (birthday_moveRight_lt z j).not_ge (hmin (z.moveRight j) hj))

/-- **Existence of the simplest numeric representative.** Every numeric pre-game `x` admits a
numeric pre-game `z` of minimal ordinal birthday among all numeric pre-games fitting `x`, and any
such `z` satisfies `z.Equiv x`. -/
theorem IsNumeric.exists_minimal_birthday_fits (x : PGame.{u}) [IsNumeric x] :
    ∃ z : PGame.{u}, ∃ _ : IsNumeric z, z.Fits x ∧
      (∀ (w : PGame.{u}) [IsNumeric w], w.Fits x → z.birthday ≤ w.birthday) ∧ z.Equiv x := by
  let S : Set Ordinal.{u} := {o | ∃ w : PGame.{u}, ∃ _ : IsNumeric w, w.Fits x ∧ w.birthday = o}
  have hne : S.Nonempty := ⟨x.birthday, x, inferInstance, IsNumeric.fits_self x, rfl⟩
  obtain ⟨z, hz_num, hz_fits, hz_bday⟩ := csInf_mem hne
  have hmin : ∀ (w : PGame.{u}) [IsNumeric w], w.Fits x → z.birthday ≤ w.birthday := by
    intro w hw hw_fits
    rw [hz_bday]
    exact csInf_le (OrderBot.bddBelow S) ⟨w, hw, hw_fits, rfl⟩
  exact ⟨z, hz_num, hz_fits, hmin, @IsNumeric.equiv_of_fits_minimal_birthday x z _ hz_num hz_fits
    hmin⟩

/-- The dyadic half pre-game `half = {0 | 1}`, in which Left has a unique move to `0` and Right
has a unique move to `1`. -/
def half : PGame.{u} := mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ 1)

/-- Definitional unfolding of `PGame.half` as `mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ 1)`. -/
theorem half_def : (half : PGame.{u}) = mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ 1) := rfl

/-- Left has a unique move from `PGame.half`. -/
instance instUniqueLeftMovesHalf : Unique (half : PGame.{u}).LeftMoves :=
  inferInstanceAs (Unique PUnit)

/-- Right has a unique move from `PGame.half`. -/
instance instUniqueRightMovesHalf : Unique (half : PGame.{u}).RightMoves :=
  inferInstanceAs (Unique PUnit)

/-- The Left move index type of `PGame.half` is `PUnit`. -/
@[simp, grind =] theorem leftMoves_half : (half : PGame.{u}).LeftMoves = PUnit := rfl

/-- The Right move index type of `PGame.half` is `PUnit`. -/
@[simp, grind =] theorem rightMoves_half : (half : PGame.{u}).RightMoves = PUnit := rfl

/-- Every Left move from `PGame.half` leads to `0`. -/
@[simp, grind =]
theorem half_moveLeft (i : (half : PGame.{u}).LeftMoves) : (half : PGame.{u}).moveLeft i = 0 := rfl

/-- Every Right move from `PGame.half` leads to `1`. -/
@[simp, grind =] theorem half_moveRight (j : (half : PGame.{u}).RightMoves) :
    (half : PGame.{u}).moveRight j = 1 := rfl

/-- The dyadic half pre-game `PGame.half` is short. -/
instance instIsShortHalf : IsShort (half : PGame.{u}) :=
  IsShort.mk
    (fun i ↦ by rw [half_moveLeft]; infer_instance)
    (fun j ↦ by rw [half_moveRight]; infer_instance)

/-- The dyadic half pre-game `PGame.half` is numeric. -/
instance instIsNumericHalf : IsNumeric (half : PGame.{u}) :=
  IsNumeric.mk
    (fun i j ↦ by rw [half_moveLeft, half_moveRight]; exact zero_lt_one)
    (fun i ↦ by rw [half_moveLeft]; infer_instance)
    (fun j ↦ by rw [half_moveRight]; infer_instance)

/-- The dyadic half pre-game `PGame.half = {0 | 1}` has ordinal birthday `2`. -/
@[simp, grind =] theorem birthday_half : (half : PGame.{u}).birthday = 2 := by
  refine le_antisymm (birthday_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩) ?_
  · rw [half_moveLeft, birthday_zero]; exact Order.lt_two_iff.mpr zero_le
  · rw [half_moveRight, birthday_one]; exact Order.lt_two_iff.mpr le_rfl
  · have hlt : (1 : Ordinal.{u}) < (half : PGame.{u}).birthday :=
      lt_birthday_iff.mpr (Or.inr ⟨default, by rw [half_moveRight, birthday_one]⟩)
    simpa only [one_add_one_eq_two] using Order.add_one_le_iff.mpr hlt

/-- `PGame.half` is strictly positive: `0 < half`. -/
theorem zero_lt_half : (0 : PGame.{u}) < half := by
  simpa only [half_moveLeft] using IsNumeric.moveLeft_lt (half : PGame.{u}) default

/-- `PGame.half` is strictly less than `1`: `half < 1`. -/
theorem half_lt_one : (half : PGame.{u}) < 1 := by
  simpa only [half_moveRight] using IsNumeric.lt_moveRight (half : PGame.{u}) default

/-- **Surreal halving identity on pre-games.** `half + half` is Conway-equivalent to `1`, proved
via Conway's Simplicity Theorem. -/
theorem half_add_half_equiv_one : (half + half : PGame.{u}).Equiv 1 := by
  refine (IsNumeric.equiv_of_fits_of_not_fits (x := half + half) (z := 1) ?_ ?_ isEmptyElim).symm
  · refine fits_iff.mpr ⟨forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_⟩,
      forall_rightMoves_add.mpr ⟨fun j ↦ ?_, fun j' ↦ ?_⟩⟩
    · rw [add_moveLeft_inl, half_moveLeft]
      exact ((zero_add_equiv half).lt_congr (Equiv.refl 1)).mpr half_lt_one
    · rw [add_moveLeft_inr, half_moveLeft]
      exact ((add_zero_equiv half).lt_congr (Equiv.refl 1)).mpr half_lt_one
    · rw [add_moveRight_inl, half_moveRight]
      exact ((add_zero_equiv 1).symm.lt_congr (Equiv.refl (1 + half))).mpr
        ((add_lt_add_iff_left 1).mpr zero_lt_half)
    · rw [add_moveRight_inr, half_moveRight]
      exact ((zero_add_equiv 1).symm.lt_congr (Equiv.refl (half + 1))).mpr
        ((add_lt_add_iff_right 1).mpr zero_lt_half)
  · intro i h0
    rw [one_moveLeft] at h0
    have hlt := (fits_iff.mp h0).1 (toLeftMovesAdd.symm (Sum.inl default))
    rw [add_moveLeft_inl, half_moveLeft] at hlt
    exact lt_asymm zero_lt_half (((zero_add_equiv half).lt_congr (Equiv.refl 0)).mp hlt)

end SetTheory.PGame

namespace SetTheory.Surreal

/-- The dyadic half surreal number `1 / 2 = [{0 | 1}]` in `Surreal.{u}`. -/
def half : Surreal.{u} := mk PGame.half

/-- Definitional unfolding of `Surreal.half` as `Surreal.mk PGame.half`. -/
theorem half_def : (half : Surreal.{u}) = mk PGame.half := rfl

/-- `Surreal.mk` sends `PGame.half` to `Surreal.half`. -/
@[simp, grind =] theorem mk_half : mk (PGame.half : PGame.{u}) = half := rfl

/-- `Surreal.toGame` sends `Surreal.half` to `Game.mk PGame.half`. -/
@[simp, grind =] theorem toGame_half : toGame (half : Surreal.{u}) = Game.mk PGame.half := rfl

/-- `Surreal.half` is strictly positive: `0 < Surreal.half`. -/
theorem zero_lt_half : (0 : Surreal.{u}) < half := by
  rw [← mk_zero, ← mk_half, mk_lt_mk]; exact PGame.zero_lt_half

/-- `Surreal.half` is strictly less than `1`: `Surreal.half < 1`. -/
theorem half_lt_one : (half : Surreal.{u}) < 1 := by
  rw [← mk_half, ← mk_one, mk_lt_mk]; exact PGame.half_lt_one

/-- Exact surreal halving identity in `Surreal.{u}`: `half + half = 1`. -/
@[simp, grind =] theorem half_add_half : (half : Surreal.{u}) + half = 1 := by
  rw [← mk_half, ← mk_add, ← mk_one, mk_eq_mk]; exact PGame.half_add_half_equiv_one

end SetTheory.Surreal
