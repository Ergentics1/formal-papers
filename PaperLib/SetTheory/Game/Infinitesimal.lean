module

public import PaperLib.SetTheory.Game.Dyadic
public import PaperLib.SetTheory.Game.Impartial
public import PaperLib.SetTheory.Game.Surreal

import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Dyadic Powers, Star Translation, and Conway Infinitesimals

This module develops finite-option quotient presentations, unit dyadic powers, Norton–Conway star
translation on surreal numbers, and Conway's partisan infinitesimals `up` (`↑`) and `down` (`↓`)
inside the partially ordered abelian group `SetTheory.Game`:

1. **Integer and natural casts on `SetTheory.Game` and `SetTheory.Surreal`**: canonical
   `AddCommGroupWithOne` instance extending the group and unit structures on `Game` without
   diamonds (alongside `SetTheory.Surreal.instAddCommGroupWithOne`), ordinal successor equivalence
   `Ordinal.toPGame_natCast_succ_equiv`, cast compatibility across `Ordinal.toGame`,
   `Ordinal.toSurreal`, and `Surreal.toGame`, and strict order-embedding and injectivity
   characterizations for `ℕ` and `ℤ` casts in `Game`.
2. **Quotient Nim heaps (`SetTheory.Game.nim`)**: quotient projection of transfinite Nim heaps
   `PGame.nim`, evaluations at `0` and `1`, characteristic-`2` self-inverse laws, injectivity and
   mutual incomparability of distinct Nim heaps, and Bouton's finite XOR addition law in `Game`.
3. **Finite-option quotient constructor (`SetTheory.Game.ofLists`)**: canonical quotient constructor
   `{L | R}` from finite lists of Left and Right option games, pre-game projection criterion
   `Game.mk_eq_ofLists`, membership extensionality, negation, recursive comparison
   `Game.ofLists_le_ofLists_iff`, Gift-Horse and dominated-option reductions directly in `Game`, and
   standard finite evaluations.
4. **Unit dyadic powers and Norton–Conway star translation**: inductive dyadic powers
   `PGame.powHalf` (`2⁻ⁿ`), shortness and numericity instances, antitone order characterizations,
   exact halving `powHalf (n + 1) + powHalf (n + 1) = powHalf n`, simplicity evaluations, strict
   dominance `star < z` for positive numeric games, and the star-translation identities
   `{s | s} = s + *` and `{s + * | s + *} = s` for all `s : Surreal`.
5. **Conway infinitesimals and Siegel's multiplicity identities**: pre-game and quotient
   constructions of `up` (`↑ = {0 | *}`), `down` (`↓ = {* | 0}`), and iterated star-cut families
   `upSum` and `downSum`, strict monotonicity, fuzziness with `star`, all-small infinitesimal bounds
   `k • up < powHalf r` and `k • up + star < powHalf r`, and Siegel's multiplicity identities for
   `{0 | n • up}`, `{0 | n • up + star}`, `{n • down | 0}`, and `{n • down + star | 0}` together
   with sharpness at `n = 0`.

## Main declarations

- `SetTheory.Game.instAddCommGroupWithOne`,
  `Ordinal.toPGame_natCast_succ_equiv`, `Ordinal.toGame_natCast`, `Ordinal.toSurreal_natCast`,
  `SetTheory.Surreal.toGame_intCast`, `SetTheory.Game.intCast_le_intCast_iff`,
  `SetTheory.Game.intCast_lt_intCast_iff`: `ℕ` and `ℤ` casts and order embeddings on `Game` and
  `Surreal`.
- `SetTheory.Game.nim`, `SetTheory.Game.nim_add_self`, `SetTheory.Game.nim_inj`,
  `SetTheory.Game.not_nim_le_nim_of_ne`, `SetTheory.Game.nim_add_nim_natCast`: quotient Nim heaps
  and Bouton's XOR sum formula in `Game`.
- `SetTheory.Game.ofLists`, `SetTheory.Game.mk_eq_ofLists`, `SetTheory.Game.ofLists_congr`,
  `SetTheory.Game.neg_ofLists`, `SetTheory.Game.ofLists_le_ofLists_iff`,
  `SetTheory.Game.ofLists_cons_left_eq_iff`, `SetTheory.Game.ofLists_cons_right_eq_iff`,
  `SetTheory.Game.ofLists_cons_left_of_le`, `SetTheory.Game.ofLists_cons_right_of_le`: finite-option
  quotient presentations and Gift-Horse / dominated-option reductions.
- `SetTheory.PGame.powHalf`, `SetTheory.Surreal.powHalf`, `SetTheory.Game.powHalf`,
  `SetTheory.Game.powHalf_lt_powHalf_iff`, `SetTheory.Game.powHalf_succ_add_powHalf_succ`,
  `SetTheory.PGame.IsNumeric.star_lt_of_pos`, `SetTheory.Surreal.ofLists_toGame_toGame`,
  `SetTheory.Surreal.ofLists_toGame_add_star`: unit dyadic powers and Norton–Conway star
  translation.
- `SetTheory.PGame.up`, `SetTheory.PGame.down`, `SetTheory.PGame.upSum`, `SetTheory.PGame.downSum`,
  `SetTheory.Game.up`, `SetTheory.Game.down`, `SetTheory.Game.upSum`, `SetTheory.Game.downSum`,
  `SetTheory.Game.nsmul_up_lt_powHalf`, `SetTheory.Game.ofLists_zero_nsmul_up`,
  `SetTheory.Game.ofLists_zero_nsmul_up_add_star`, `SetTheory.Game.ofLists_nsmul_down_zero`,
  `SetTheory.Game.ofLists_nsmul_down_add_star_zero`: Conway infinitesimals and Siegel's multiplicity
  identities.
-/

@[expose] public noncomputable section

universe u

/-! ### 1. Integer and natural casts on `Game` and `Surreal` -/

namespace SetTheory

namespace Game

/-- Canonical `AddCommGroupWithOne` structure on `Game.{u}` extending `Game.instAddCommGroup` and
`Game.instOne` with canonical `ℕ` and `ℤ` casts. -/
instance instAddCommGroupWithOne : AddCommGroupWithOne Game.{u} :=
  { Game.instAddCommGroup, Game.instOne with }

end Game

namespace Surreal

/-- `Surreal.toGame` commutes with natural-number casts. -/
@[simp, grind =] theorem toGame_natCast (n : ℕ) : toGame (n : Surreal.{u}) = (n : Game.{u}) :=
  map_natCast' toGame toGame_one n

/-- `Surreal.toGame` commutes with integer casts. -/
@[simp, grind =] theorem toGame_intCast (z : ℤ) : toGame (z : Surreal.{u}) = (z : Game.{u}) := by
  cases z <;> simp

end Surreal

end SetTheory

namespace Ordinal

/-- For every natural number `n`, the canonical ordinal pre-game of `n + 1` is Conway-equivalent to
`(n : Ordinal).toPGame + 1`. -/
theorem toPGame_natCast_succ_equiv (n : ℕ) :
    ((n + 1 : ℕ) : Ordinal.{u}).toPGame.Equiv ((n : Ordinal.{u}).toPGame + 1) := by
  refine Nat.strongRecOn n fun k ih ↦ SetTheory.PGame.equiv_iff_le_and_ge.mpr ⟨?_, ?_⟩
  · refine SetTheory.PGame.le_of_forall_lf (fun i ↦ ?_)
      (SetTheory.PGame.forall_rightMoves_add.mpr ⟨isEmptyElim, isEmptyElim⟩)
    rw [toPGame_moveLeft']
    have hi : (toLeftMovesToPGame ((k + 1 : ℕ) : Ordinal.{u}) i).1 < ((k + 1 : ℕ) : Ordinal.{u}) :=
      (toLeftMovesToPGame ((k + 1 : ℕ) : Ordinal.{u}) i).2
    obtain ⟨m, hm⟩ := Ordinal.eq_natCast_of_le_natCast hi.le
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hm ▸ hi))
    have hle : (m : Ordinal.{u}).toPGame ≤ (k : Ordinal.{u}).toPGame + 0 :=
      (toPGame_le_iff.mpr (Nat.cast_le.mpr hmk)).trans
        (SetTheory.PGame.add_zero_equiv (k : Ordinal.{u}).toPGame).symm.le
    refine SetTheory.PGame.lf_of_le_moveLeft
      (i := SetTheory.PGame.toLeftMovesAdd.symm (Sum.inr default)) ?_
    simpa only [hm, SetTheory.PGame.add_moveLeft_inr, SetTheory.PGame.one_moveLeft] using hle
  · refine SetTheory.PGame.le_of_forall_lf
      (SetTheory.PGame.forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_⟩) isEmptyElim
    · rw [SetTheory.PGame.add_moveLeft_inl, toPGame_moveLeft']
      have hi : (toLeftMovesToPGame (k : Ordinal.{u}) i).1 < (k : Ordinal.{u}) :=
        (toLeftMovesToPGame (k : Ordinal.{u}) i).2
      obtain ⟨m, hm⟩ := Ordinal.eq_natCast_of_le_natCast hi.le
      have hmk : m < k := Nat.cast_lt.mp (hm ▸ hi)
      have hm1 : ((m + 1 : ℕ) : Ordinal.{u}) < ((k + 1 : ℕ) : Ordinal.{u}) :=
        Nat.cast_lt.mpr (Nat.add_lt_add_right hmk 1)
      refine SetTheory.PGame.lf_of_le_moveLeft
        (i := (toLeftMovesToPGame ((k + 1 : ℕ) : Ordinal.{u})).symm ⟨_, hm1⟩) ?_
      rw [hm, toPGame_moveLeft]
      exact (ih m hmk).symm.le
    · rw [SetTheory.PGame.add_moveLeft_inr, SetTheory.PGame.one_moveLeft]
      have hk1 : (k : Ordinal.{u}) < ((k + 1 : ℕ) : Ordinal.{u}) :=
        Nat.cast_lt.mpr (Nat.lt_succ_self k)
      refine SetTheory.PGame.lf_of_le_moveLeft
        (i := (toLeftMovesToPGame ((k + 1 : ℕ) : Ordinal.{u})).symm ⟨_, hk1⟩) ?_
      rw [toPGame_moveLeft]
      exact (SetTheory.PGame.add_zero_equiv (k : Ordinal.{u}).toPGame).le

/-- `Ordinal.toGame` agrees with the canonical natural-number cast on `SetTheory.Game`. -/
@[simp, grind =]
theorem toGame_natCast (n : ℕ) : toGame (n : Ordinal.{u}) = (n : SetTheory.Game.{u}) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [toGame_def, SetTheory.Game.mk_eq_mk.mpr (toPGame_natCast_succ_equiv k),
      SetTheory.Game.mk_add, mk_toPGame, SetTheory.Game.mk_one, ih, Nat.cast_add, Nat.cast_one]

/-- `Ordinal.toSurreal` agrees with the canonical natural-number cast on `SetTheory.Surreal`. -/
@[simp, grind =]
theorem toSurreal_natCast (n : ℕ) : toSurreal (n : Ordinal.{u}) = (n : SetTheory.Surreal.{u}) := by
  apply SetTheory.Surreal.toGame_injective
  rw [toGame_toSurreal, toGame_natCast, SetTheory.Surreal.toGame_natCast]

end Ordinal

namespace SetTheory.Game

/-- Natural-number casts into `Game.{u}` preserve and reflect `≤`. -/
@[simp, grind =] theorem natCast_le_natCast_iff {m n : ℕ} :
    (m : Game.{u}) ≤ (n : Game.{u}) ↔ m ≤ n := by
  rw [← Ordinal.toGame_natCast, ← Ordinal.toGame_natCast, Ordinal.toGame_le_iff, Nat.cast_le]

/-- Natural-number casts into `Game.{u}` preserve and reflect `<`. -/
@[simp, grind =] theorem natCast_lt_natCast_iff {m n : ℕ} :
    (m : Game.{u}) < (n : Game.{u}) ↔ m < n := by
  rw [← Ordinal.toGame_natCast, ← Ordinal.toGame_natCast, Ordinal.toGame_lt_iff, Nat.cast_lt]

/-- Natural-number casts into `Game.{u}` are injective. -/
@[simp, grind =] theorem natCast_inj {m n : ℕ} : (m : Game.{u}) = (n : Game.{u}) ↔ m = n := by
  rw [← Ordinal.toGame_natCast, ← Ordinal.toGame_natCast, Ordinal.toGame_inj, Nat.cast_inj]

/-- Integer casts into `Game.{u}` preserve and reflect `≤`. -/
@[simp, grind =] theorem intCast_le_intCast_iff {a b : ℤ} :
    (a : Game.{u}) ≤ (b : Game.{u}) ↔ a ≤ b := by
  have hsub : (a : Game.{u}) ≤ (b : Game.{u}) ↔ (0 : Game.{u}) ≤ ((b - a : ℤ) : Game.{u}) := by
    rw [Int.cast_sub, sub_nonneg]
  have hsubZ : a ≤ b ↔ (0 : ℤ) ≤ b - a := by omega
  rw [hsub, hsubZ]
  generalize b - a = d
  cases d with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natCast_nonneg]
    exact iff_of_true (by simpa only [Nat.cast_zero] using
      (natCast_le_natCast_iff (m := 0) (n := n)).mpr (Nat.zero_le n)) trivial
  | negSucc n =>
    simp only [Int.cast_negSucc]
    have hpos : (0 : Game.{u}) < ((n + 1 : ℕ) : Game.{u}) := by
      simpa only [Nat.cast_zero] using
        (natCast_lt_natCast_iff (m := 0) (n := n + 1)).mpr (Nat.succ_pos n)
    exact iff_of_false (neg_lt_zero.mpr hpos).not_ge (by omega)

/-- Integer casts into `Game.{u}` preserve and reflect `<`. -/
@[simp, grind =] theorem intCast_lt_intCast_iff {a b : ℤ} :
    (a : Game.{u}) < (b : Game.{u}) ↔ a < b := by
  rw [lt_iff_le_not_ge, intCast_le_intCast_iff, intCast_le_intCast_iff, ← lt_iff_le_not_ge]

/-- Integer casts into `Game.{u}` are injective. -/
@[simp, grind =] theorem intCast_inj {a b : ℤ} : (a : Game.{u}) = (b : Game.{u}) ↔ a = b := by
  rw [le_antisymm_iff, intCast_le_intCast_iff, intCast_le_intCast_iff, ← le_antisymm_iff]

/-- Natural scalar multiple of `1 : Game.{u}` equals the natural-number cast. -/
theorem nsmul_one (n : ℕ) : n • (1 : Game.{u}) = (n : Game.{u}) := _root_.nsmul_one n

/-- Integer scalar multiple of `1 : Game.{u}` equals the integer cast. -/
theorem zsmul_one (z : ℤ) : z • (1 : Game.{u}) = (z : Game.{u}) := _root_.zsmul_one z

/-! ### 2. Quotient Nim heaps `SetTheory.Game.nim` -/

/-- The quotient Conway game `Game.nim o` (`[*o]`) associated to the ordinal Nim heap
`PGame.nim o`. -/
def nim (o : Ordinal.{u}) : Game.{u} := Game.mk (PGame.nim o)

/-- Definitional unfolding of `Game.nim` as `Game.mk (PGame.nim o)`. -/
theorem nim_def (o : Ordinal.{u}) : Game.nim o = Game.mk (PGame.nim o) := rfl

/-- Quotient projection of `PGame.nim o` simplifies to `Game.nim o`. -/
@[simp, grind =] theorem mk_nim (o : Ordinal.{u}) : Game.mk (PGame.nim o) = Game.nim o := rfl

/-- The quotient Nim heap of size `0` equals `0` in `Game.{u}`. -/
@[simp, grind =] theorem nim_zero : Game.nim (0 : Ordinal.{u}) = 0 := by
  rw [nim_def, ← mk_zero, mk_eq_mk]; exact PGame.nim_zero_equiv

/-- The quotient Nim heap of size `1` equals `Game.star` in `Game.{u}`. -/
@[simp, grind =] theorem nim_one : Game.nim (1 : Ordinal.{u}) = Game.star := by
  rw [nim_def, ← mk_star, mk_eq_mk]; exact PGame.nim_one_equiv

/-- Every quotient Nim heap is its own additive inverse. -/
@[simp, grind =] theorem neg_nim (o : Ordinal.{u}) : -Game.nim o = Game.nim o := by
  rw [nim_def, ← mk_neg, PGame.neg_nim]

/-- Every quotient Nim heap has characteristic `2`: `nim o + nim o = 0`. -/
@[simp, grind =] theorem nim_add_self (o : Ordinal.{u}) : Game.nim o + Game.nim o = 0 := by
  rw [nim_def, ← mk_add, ← mk_zero, mk_eq_mk]; exact PGame.IsImpartial.add_self_equiv_zero _

/-- Two quotient Nim heaps are equal in `Game.{u}` if and only if their ordinal sizes coincide. -/
@[simp, grind =] theorem nim_inj {a b : Ordinal.{u}} : Game.nim a = Game.nim b ↔ a = b := by
  rw [nim_def, nim_def, mk_eq_mk, PGame.nim_equiv_iff]

/-- Distinct quotient Nim heaps are mutually incomparable in `Game.{u}`. -/
theorem not_nim_le_nim_of_ne {a b : Ordinal.{u}} (h : a ≠ b) : ¬ Game.nim a ≤ Game.nim b := by
  rw [nim_def, nim_def, mk_le_mk]
  exact (PGame.fuzzy_iff_not_le_and_not_ge.mp (PGame.nim_fuzzy_iff.mpr h)).1

/-- **Bouton's Nim-Sum Theorem in `Game.{u}`.** The sum of two finite Nim heaps equals the Nim heap
of their bitwise exclusive-or. -/
@[simp, grind =] theorem nim_add_nim_natCast (a b : ℕ) :
    Game.nim (a : Ordinal.{u}) + Game.nim (b : Ordinal.{u}) =
      Game.nim ((a ^^^ b : ℕ) : Ordinal.{u}) := by
  rw [nim_def, nim_def, nim_def, ← mk_add, mk_eq_mk]; exact PGame.nim_add_nim_equiv a b

/-! ### 3. Finite-option quotient constructor `SetTheory.Game.ofLists` -/

private theorem mk_out (g : Game.{u}) : Game.mk (Quotient.out g) = g :=
  Quotient.out_eq g

/-- Construct a Conway game `{L | R}` in `Game.{u}` directly from finite lists `L` and `R` of Left
and Right option games via `ULift.{u} (Fin _)` move indices and `Quotient.out` representatives. -/
def ofLists (L R : List Game.{u}) : Game.{u} :=
  Game.mk (PGame.mk (ULift.{u} (Fin L.length)) (ULift.{u} (Fin R.length))
    (fun i ↦ (L[i.down]).out) (fun j ↦ (R[j.down]).out))

/-- Definitional unfolding of `Game.ofLists`. -/
theorem ofLists_def (L R : List Game.{u}) :
    Game.ofLists L R =
      Game.mk (PGame.mk (ULift.{u} (Fin L.length)) (ULift.{u} (Fin R.length))
        (fun i ↦ (L[i.down]).out) (fun j ↦ (R[j.down]).out)) := rfl

private theorem ofLists_le_mk_iff {L R : List Game.{u}} {y : PGame.{u}} :
    Game.ofLists L R ≤ Game.mk y ↔
      (∀ x ∈ L, ¬ Game.mk y ≤ x) ∧ (∀ j, ¬ Game.mk (y.moveRight j) ≤ Game.ofLists L R) := by
  rw [ofLists_def, mk_le_mk, PGame.le_iff_forall_lf]
  simp only [PGame.leftMoves_mk, PGame.moveLeft_mk, PGame.lf_iff_not_ge, ← mk_le_mk]
  refine and_congr ?_ Iff.rfl
  rw [ULift.forall, List.forall_mem_iff_forall_getElem]
  exact ⟨fun h i hi ↦ by simpa only [Fin.getElem_fin, mk_out] using h ⟨i, hi⟩,
    fun h ⟨i, hi⟩ ↦ by simpa only [Fin.getElem_fin, mk_out] using h i hi⟩

private theorem mk_le_ofLists_iff {x : PGame.{u}} {L R : List Game.{u}} :
    Game.mk x ≤ Game.ofLists L R ↔
      (∀ i, ¬ Game.ofLists L R ≤ Game.mk (x.moveLeft i)) ∧ (∀ y ∈ R, ¬ y ≤ Game.mk x) := by
  rw [ofLists_def, mk_le_mk, PGame.le_iff_forall_lf]
  simp only [PGame.rightMoves_mk, PGame.moveRight_mk, PGame.lf_iff_not_ge, ← mk_le_mk]
  refine and_congr Iff.rfl ?_
  rw [ULift.forall, List.forall_mem_iff_forall_getElem]
  exact ⟨fun h j hj ↦ by simpa only [Fin.getElem_fin, mk_out] using h ⟨j, hj⟩,
    fun h ⟨j, hj⟩ ↦ by simpa only [Fin.getElem_fin, mk_out] using h j hj⟩

/-- **Recursive comparison of `Game.ofLists`.** `ofLists L₁ R₁ ≤ ofLists L₂ R₂` holds if and only
if no Left option in `L₁` is `≥ ofLists L₂ R₂` and no Right option in `R₂` is `≤ ofLists L₁ R₁`. -/
theorem ofLists_le_ofLists_iff {L₁ R₁ L₂ R₂ : List Game.{u}} :
    Game.ofLists L₁ R₁ ≤ Game.ofLists L₂ R₂ ↔
      (∀ x ∈ L₁, ¬ Game.ofLists L₂ R₂ ≤ x) ∧ (∀ y ∈ R₂, ¬ y ≤ Game.ofLists L₁ R₁) := by
  rw [ofLists_def L₂ R₂, ofLists_le_mk_iff, ← ofLists_def L₂ R₂]
  refine and_congr Iff.rfl ?_
  simp only [PGame.rightMoves_mk, PGame.moveRight_mk]
  rw [ULift.forall, List.forall_mem_iff_forall_getElem]
  exact ⟨fun h j hj ↦ by simpa only [Fin.getElem_fin, mk_out] using h ⟨j, hj⟩,
    fun h ⟨j, hj⟩ ↦ by simpa only [Fin.getElem_fin, mk_out] using h j hj⟩

/-- `Game.ofLists L R` is never `≤` any of its Left options `x ∈ L`. -/
theorem not_ofLists_le_of_mem_left {L R : List Game.{u}} {x : Game.{u}} (hx : x ∈ L) :
    ¬ Game.ofLists L R ≤ x :=
  (ofLists_le_ofLists_iff.mp le_rfl).1 x hx

/-- No Right option `y ∈ R` is `≤ Game.ofLists L R`. -/
theorem not_le_ofLists_of_mem_right {L R : List Game.{u}} {y : Game.{u}} (hy : y ∈ R) :
    ¬ y ≤ Game.ofLists L R :=
  (ofLists_le_ofLists_iff.mp le_rfl).2 y hy

/-- Membership extensionality for `Game.ofLists`: `{L₁ | R₁} = {L₂ | R₂}` whenever `L₁, L₂` and
`R₁, R₂` have the same elements. -/
theorem ofLists_congr {L₁ L₂ R₁ R₂ : List Game.{u}} (hL : ∀ g, g ∈ L₁ ↔ g ∈ L₂)
    (hR : ∀ g, g ∈ R₁ ↔ g ∈ R₂) : Game.ofLists L₁ R₁ = Game.ofLists L₂ R₂ :=
  le_antisymm
    (ofLists_le_ofLists_iff.mpr
      ⟨fun _ hx ↦ not_ofLists_le_of_mem_left ((hL _).mp hx),
       fun _ hy ↦ not_le_ofLists_of_mem_right ((hR _).mpr hy)⟩)
    (ofLists_le_ofLists_iff.mpr
      ⟨fun _ hx ↦ not_ofLists_le_of_mem_left ((hL _).mpr hx),
       fun _ hy ↦ not_le_ofLists_of_mem_right ((hR _).mp hy)⟩)

/-- Any pre-game `x` whose Left and Right option classes in `Game.{u}` match the elements of `L`
and `R` satisfies `Game.mk x = Game.ofLists L R`. -/
theorem mk_eq_ofLists {x : PGame.{u}} {L R : List Game.{u}}
    (hL₁ : ∀ i, Game.mk (x.moveLeft i) ∈ L)
    (hL₂ : ∀ g ∈ L, ∃ i, Game.mk (x.moveLeft i) = g)
    (hR₁ : ∀ j, Game.mk (x.moveRight j) ∈ R)
    (hR₂ : ∀ g ∈ R, ∃ j, Game.mk (x.moveRight j) = g) :
    Game.mk x = Game.ofLists L R := by
  refine le_antisymm (mk_le_ofLists_iff.mpr ⟨fun i ↦ not_ofLists_le_of_mem_left (hL₁ i), ?_⟩)
    (ofLists_le_mk_iff.mpr ⟨?_, fun j ↦ not_le_ofLists_of_mem_right (hR₁ j)⟩)
  · intro y hy
    obtain ⟨j, rfl⟩ := hR₂ y hy
    exact PGame.lf_moveRight x j
  · intro g hg
    obtain ⟨i, rfl⟩ := hL₂ g hg
    exact PGame.moveLeft_lf x i

private theorem mk_mk_punit_eq_ofLists (a b : PGame.{u}) :
    Game.mk (PGame.mk PUnit PUnit (fun _ ↦ a) (fun _ ↦ b)) =
      Game.ofLists [Game.mk a] [Game.mk b] :=
  mk_eq_ofLists (fun _ ↦ List.mem_singleton.mpr rfl)
    (fun _ hg ↦ ⟨PUnit.unit, (List.mem_singleton.mp hg).symm⟩)
    (fun _ ↦ List.mem_singleton.mpr rfl)
    (fun _ hg ↦ ⟨PUnit.unit, (List.mem_singleton.mp hg).symm⟩)

/-- Negation of `Game.ofLists L R` swaps `L` and `R` and negates every option. -/
@[simp, grind =]
theorem neg_ofLists (L R : List Game.{u}) :
    -Game.ofLists L R = Game.ofLists (R.map (- ·)) (L.map (- ·)) := by
  rw [ofLists_def, ← mk_neg, PGame.neg_mk]
  refine mk_eq_ofLists (fun j ↦ ?_) (fun g hg ↦ ?_) (fun i ↦ ?_) (fun g hg ↦ ?_)
  · change -Game.mk (Quotient.out R[j.down.1]) ∈ R.map (- ·)
    rw [mk_out]
    exact List.mem_map_of_mem (List.getElem_mem j.down.2)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    refine ⟨ULift.up ⟨k, hk⟩, ?_⟩
    change -Game.mk (Quotient.out R[k]) = -R[k]
    rw [mk_out]
  · change -Game.mk (Quotient.out L[i.down.1]) ∈ L.map (- ·)
    rw [mk_out]
    exact List.mem_map_of_mem (List.getElem_mem i.down.2)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
    refine ⟨ULift.up ⟨k, hk⟩, ?_⟩
    change -Game.mk (Quotient.out L[k]) = -L[k]
    rw [mk_out]

/-- Adjoining a Left option `x'` to `Game.ofLists L R` can only increase its value. -/
theorem le_ofLists_cons_left (x' : Game.{u}) (L R : List Game.{u}) :
    Game.ofLists L R ≤ Game.ofLists (x' :: L) R :=
  ofLists_le_ofLists_iff.mpr
    ⟨fun _ hx ↦ not_ofLists_le_of_mem_left (List.mem_cons_of_mem x' hx),
     fun _ hy ↦ not_le_ofLists_of_mem_right hy⟩

/-- Adjoining a Right option `x''` to `Game.ofLists L R` can only decrease its value. -/
theorem ofLists_cons_right_le (x'' : Game.{u}) (L R : List Game.{u}) :
    Game.ofLists L (x'' :: R) ≤ Game.ofLists L R :=
  ofLists_le_ofLists_iff.mpr
    ⟨fun _ hx ↦ not_ofLists_le_of_mem_left hx,
     fun _ hy ↦ not_le_ofLists_of_mem_right (List.mem_cons_of_mem x'' hy)⟩

/-- **Left Gift-Horse Criterion in `Game`.** `ofLists (x' :: L) R ≤ ofLists L R` holds iff
`¬ ofLists L R ≤ x'`. -/
@[simp, grind =]
theorem ofLists_cons_left_le_iff {x' : Game.{u}} {L R : List Game.{u}} :
    Game.ofLists (x' :: L) R ≤ Game.ofLists L R ↔ ¬ Game.ofLists L R ≤ x' := by
  rw [ofLists_le_ofLists_iff, List.forall_mem_cons]
  exact ⟨fun h ↦ h.1.1,
    fun hx' ↦ ⟨⟨hx', fun _ hx ↦ not_ofLists_le_of_mem_left hx⟩,
      fun _ hy ↦ not_le_ofLists_of_mem_right hy⟩⟩

/-- **Right Gift-Horse Criterion in `Game`.** `ofLists L R ≤ ofLists L (x'' :: R)` holds iff
`¬ x'' ≤ ofLists L R`. -/
@[simp, grind =]
theorem le_ofLists_cons_right_iff {x'' : Game.{u}} {L R : List Game.{u}} :
    Game.ofLists L R ≤ Game.ofLists L (x'' :: R) ↔ ¬ x'' ≤ Game.ofLists L R := by
  rw [ofLists_le_ofLists_iff, List.forall_mem_cons]
  exact ⟨fun h ↦ h.2.1,
    fun hx'' ↦ ⟨fun _ hx ↦ not_ofLists_le_of_mem_left hx,
      ⟨hx'', fun _ hy ↦ not_le_ofLists_of_mem_right hy⟩⟩⟩

/-- **Left Gift-Horse Equality Criterion in `Game`.** Adjoining `x'` on the Left leaves
`Game.ofLists L R` unchanged iff `¬ Game.ofLists L R ≤ x'`. -/
theorem ofLists_cons_left_eq_iff {x' : Game.{u}} {L R : List Game.{u}} :
    Game.ofLists (x' :: L) R = Game.ofLists L R ↔ ¬ Game.ofLists L R ≤ x' := by
  rw [le_antisymm_iff, and_iff_left (le_ofLists_cons_left x' L R), ofLists_cons_left_le_iff]

/-- **Right Gift-Horse Equality Criterion in `Game`.** Adjoining `x''` on the Right leaves
`Game.ofLists L R` unchanged iff `¬ x'' ≤ Game.ofLists L R`. -/
theorem ofLists_cons_right_eq_iff {x'' : Game.{u}} {L R : List Game.{u}} :
    Game.ofLists L (x'' :: R) = Game.ofLists L R ↔ ¬ x'' ≤ Game.ofLists L R := by
  rw [le_antisymm_iff, and_iff_right (ofLists_cons_right_le x'' L R), le_ofLists_cons_right_iff]

/-- **Left Dominated-Option Elimination in `Game`.** If `x' ≤ x` for some `x ∈ L`, then
`ofLists (x' :: L) R = ofLists L R`. -/
theorem ofLists_cons_left_of_le {x' x : Game.{u}} {L R : List Game.{u}} (hx : x ∈ L)
    (hle : x' ≤ x) : Game.ofLists (x' :: L) R = Game.ofLists L R :=
  ofLists_cons_left_eq_iff.mpr fun h ↦ not_ofLists_le_of_mem_left hx (h.trans hle)

/-- **Right Dominated-Option Elimination in `Game`.** If `y ≤ x''` for some `y ∈ R`, then
`ofLists L (x'' :: R) = ofLists L R`. -/
theorem ofLists_cons_right_of_le {x'' y : Game.{u}} {L R : List Game.{u}} (hy : y ∈ R)
    (hle : y ≤ x'') : Game.ofLists L (x'' :: R) = Game.ofLists L R :=
  ofLists_cons_right_eq_iff.mpr fun h ↦ not_le_ofLists_of_mem_right hy (hle.trans h)

/-- `{ | } = 0` in `Game.{u}`. -/
@[simp, grind =] theorem ofLists_nil_nil : Game.ofLists ([] : List Game.{u}) [] = 0 :=
  (mk_eq_ofLists (x := 0) isEmptyElim (by simp) isEmptyElim (by simp)).symm

/-- `{0 | } = 1` in `Game.{u}`. -/
@[simp, grind =] theorem ofLists_zero_nil : Game.ofLists ([0] : List Game.{u}) [] = 1 :=
  (mk_eq_ofLists (x := 1) (by simp) (fun _ hg ↦ ⟨default, (List.mem_singleton.mp hg).symm⟩)
    isEmptyElim (by simp)).symm

/-- `{ | 0} = -1` in `Game.{u}`. -/
@[simp, grind =] theorem ofLists_nil_zero : Game.ofLists ([] : List Game.{u}) [0] = -1 := by
  simpa using (neg_ofLists ([0] : List Game.{u}) []).symm

/-- `{0 | 0} = star` in `Game.{u}`. -/
@[simp, grind =]
theorem ofLists_zero_zero : Game.ofLists ([0] : List Game.{u}) [0] = Game.star := by
  rw [star_def, PGame.star_def, mk_mk_punit_eq_ofLists, mk_zero]

/-- `{0, star | 0, star} = nim 2` in `Game.{u}`. -/
theorem ofLists_zero_star_zero_star :
    Game.ofLists ([0, Game.star] : List Game.{u}) [0, Game.star] = Game.nim 2 := by
  have hmem : ∀ b : Ordinal.{u}, b < 2 → Game.nim b ∈ ([0, Game.star] : List Game.{u}) := by
    intro b hb
    rcases lt_or_eq_of_le (Order.lt_two_iff.mp hb) with hb0 | rfl
    · rw [Order.lt_one_iff.mp hb0, nim_zero]; simp
    · rw [nim_one]; simp
  have h02 : (0 : Ordinal.{u}) < 2 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using
      (Nat.cast_lt (α := Ordinal.{u}) (m := 0) (n := 2)).mpr (by decide)
  have h12 : (1 : Ordinal.{u}) < 2 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (Nat.cast_lt (α := Ordinal.{u}) (m := 1) (n := 2)).mpr (by decide)
  refine (mk_eq_ofLists (x := PGame.nim 2)
    (fun i ↦ by rw [PGame.nim_moveLeft', mk_nim]; exact hmem _ (PGame.toLeftMovesNim 2 i).2)
    (fun g hg ↦ ?_)
    (fun j ↦ by rw [PGame.nim_moveRight', mk_nim]; exact hmem _ (PGame.toRightMovesNim 2 j).2)
    (fun g hg ↦ ?_)).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨(PGame.toLeftMovesNim 2).symm ⟨0, h02⟩, by simp⟩
    · exact ⟨(PGame.toLeftMovesNim 2).symm ⟨1, h12⟩, by simp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨(PGame.toRightMovesNim 2).symm ⟨0, h02⟩, by simp⟩
    · exact ⟨(PGame.toRightMovesNim 2).symm ⟨1, h12⟩, by simp⟩

/-- `{0, nim 2 | 0, nim 2} = star` in `Game.{u}`, proved via Gift-Horse reduction. -/
theorem ofLists_zero_nim_two_zero_nim_two :
    Game.ofLists ([0, Game.nim 2] : List Game.{u}) [0, Game.nim 2] = Game.star := by
  have h12 : (1 : Ordinal.{u}) ≠ 2 :=
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (Nat.cast_lt (α := Ordinal.{u}) (m := 1) (n := 2)).mpr (by decide) :
        (1 : Ordinal.{u}) < 2).ne
  have hcongr : Game.ofLists ([0, Game.nim 2] : List Game.{u}) [0, Game.nim 2] =
      Game.ofLists ([Game.nim 2, 0] : List Game.{u}) [Game.nim 2, 0] :=
    ofLists_congr (by simp [or_comm]) (by simp [or_comm])
  have hL : Game.ofLists ([Game.nim 2, 0] : List Game.{u}) [0] = Game.star := by
    rw [← ofLists_zero_zero]
    refine ofLists_cons_left_eq_iff.mpr ?_
    rw [ofLists_zero_zero, ← nim_one]
    exact not_nim_le_nim_of_ne h12
  rw [hcongr]
  refine (ofLists_cons_right_eq_iff.mpr ?_).trans hL
  rw [hL, ← nim_one]
  exact not_nim_le_nim_of_ne h12.symm

/-- `{n | } = n + 1` in `Game.{u}` for every natural number `n`. -/
theorem ofLists_natCast_nil (n : ℕ) :
    Game.ofLists ([(n : Game.{u})] : List Game.{u}) [] = ((n + 1 : ℕ) : Game.{u}) := by
  rw [← Ordinal.toGame_natCast (n + 1), Ordinal.toGame_def]
  refine le_antisymm (ofLists_le_mk_iff.mpr ⟨fun g hg ↦ ?_, isEmptyElim⟩)
    (mk_le_ofLists_iff.mpr ⟨fun i ↦ ?_, by simp⟩)
  · rw [List.mem_singleton.mp hg, Ordinal.mk_toPGame, Ordinal.toGame_natCast,
      natCast_le_natCast_iff]
    omega
  · rw [Ordinal.toPGame_moveLeft', Ordinal.mk_toPGame]
    have hi : (Ordinal.toLeftMovesToPGame ((n + 1 : ℕ) : Ordinal.{u}) i).1 <
        ((n + 1 : ℕ) : Ordinal.{u}) :=
      (Ordinal.toLeftMovesToPGame ((n + 1 : ℕ) : Ordinal.{u}) i).2
    obtain ⟨m, hm⟩ := Ordinal.eq_natCast_of_le_natCast hi.le
    have hmn : (m : Game.{u}) ≤ (n : Game.{u}) :=
      natCast_le_natCast_iff.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hm ▸ hi)))
    rw [hm, Ordinal.toGame_natCast]
    exact fun h ↦ not_ofLists_le_of_mem_left (List.mem_singleton.mpr rfl) (h.trans hmn)

/-- `{n | n + 2} = n + 1` in `Game.{u}` for every natural number `n`. -/
theorem ofLists_natCast_natCast_add_two (n : ℕ) :
    Game.ofLists ([(n : Game.{u})] : List Game.{u}) [((n + 2 : ℕ) : Game.{u})] =
      ((n + 1 : ℕ) : Game.{u}) := by
  refine (ofLists_cons_right_eq_iff.mpr ?_).trans (ofLists_natCast_nil n)
  rw [ofLists_natCast_nil, natCast_le_natCast_iff]
  omega

end SetTheory.Game

/-! ### 4. Unit dyadic powers (`powHalf`) and Norton–Conway star translation -/

namespace SetTheory.PGame

/-- The `n`-th unit dyadic power pre-game `powHalf n` (`2⁻ⁿ`), defined recursively by
`powHalf 0 = 1` and `powHalf (n + 1) = {0 | powHalf n}`. -/
def powHalf : ℕ → PGame.{u}
  | 0 => 1
  | n + 1 => mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ powHalf n)

/-- Base equation `powHalf 0 = 1` on `PGame.{u}`. -/
theorem powHalf_zero : powHalf 0 = (1 : PGame.{u}) := rfl

/-- Recursive unfolding `powHalf (n + 1) = {0 | powHalf n}` on `PGame.{u}`. -/
theorem powHalf_succ (n : ℕ) :
    powHalf (n + 1) = mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ powHalf n) := rfl

/-- `powHalf 1` coincides definitionally with `PGame.half = {0 | 1}`. -/
theorem powHalf_one : powHalf 1 = (half : PGame.{u}) := rfl

/-- Every unit dyadic power `PGame.powHalf n` is short. -/
instance instIsShortPowHalf (n : ℕ) : IsShort (powHalf n : PGame.{u}) := by
  induction n with
  | zero => exact instIsShortOne
  | succ k ih =>
    rw [powHalf_succ]
    exact isShort_mk_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦ instIsShortZero, fun _ ↦ ih⟩

private theorem isNumeric_and_pos_powHalf (n : ℕ) :
    IsNumeric (powHalf n : PGame.{u}) ∧ (0 : PGame.{u}) < powHalf n := by
  induction n with
  | zero => exact ⟨instIsNumericOne, zero_lt_one⟩
  | succ k ih =>
    have hnum : IsNumeric (powHalf (k + 1) : PGame.{u}) := by
      rw [powHalf_succ]
      exact isNumeric_mk_iff.mpr ⟨fun _ _ ↦ ih.2, fun _ ↦ instIsNumericZero, fun _ ↦ ih.1⟩
    exact ⟨hnum, @IsNumeric.moveLeft_lt (powHalf (k + 1)) hnum PUnit.unit⟩

/-- Every unit dyadic power `PGame.powHalf n` is numeric. -/
instance instIsNumericPowHalf (n : ℕ) : IsNumeric (powHalf n : PGame.{u}) :=
  (isNumeric_and_pos_powHalf n).1

/-- Every unit dyadic power `PGame.powHalf n` is strictly positive: `0 < powHalf n`. -/
theorem zero_lt_powHalf (n : ℕ) : (0 : PGame.{u}) < powHalf n :=
  (isNumeric_and_pos_powHalf n).2

/-- Successive unit dyadic powers strictly decrease: `powHalf (n + 1) < powHalf n`. -/
theorem powHalf_succ_lt_powHalf (n : ℕ) : (powHalf (n + 1) : PGame.{u}) < powHalf n :=
  IsNumeric.lt_moveRight (powHalf (n + 1) : PGame.{u}) PUnit.unit

/-- **Dyadic halving identity on pre-games.** For every `n : ℕ`, `powHalf (n + 1) + powHalf (n + 1)`
is Conway-equivalent to `powHalf n`. -/
theorem powHalf_succ_add_powHalf_succ_equiv (n : ℕ) :
    (powHalf (n + 1) + powHalf (n + 1) : PGame.{u}).Equiv (powHalf n) := by
  induction n with
  | zero => exact half_add_half_equiv_one
  | succ k ih =>
    refine (IsNumeric.equiv_of_fits_of_not_fits
      (x := powHalf (k + 2) + powHalf (k + 2)) (z := powHalf (k + 1)) ?_ ?_ ?_).symm
    · refine fits_iff.mpr ⟨forall_leftMoves_add.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩,
        forall_rightMoves_add.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
      · change 0 + powHalf (k + 2) < powHalf (k + 1)
        exact ((zero_add_equiv (powHalf (k + 2))).lt_congr (Equiv.refl _)).mpr
          (powHalf_succ_lt_powHalf (k + 1))
      · change powHalf (k + 2) + 0 < powHalf (k + 1)
        exact ((add_zero_equiv (powHalf (k + 2))).lt_congr (Equiv.refl _)).mpr
          (powHalf_succ_lt_powHalf (k + 1))
      · change powHalf (k + 1) < powHalf (k + 1) + powHalf (k + 2)
        exact ((add_zero_equiv (powHalf (k + 1))).symm.lt_congr (Equiv.refl _)).mpr
          ((add_lt_add_iff_left (powHalf (k + 1))).mpr (zero_lt_powHalf (k + 2)))
      · change powHalf (k + 1) < powHalf (k + 2) + powHalf (k + 1)
        exact ((zero_add_equiv (powHalf (k + 1))).symm.lt_congr (Equiv.refl _)).mpr
          ((add_lt_add_iff_right (powHalf (k + 1))).mpr (zero_lt_powHalf (k + 2)))
    · intro _ h0
      have hlt := (fits_iff.mp h0).1 (toLeftMovesAdd.symm (Sum.inl PUnit.unit))
      change 0 + powHalf (k + 2) < 0 at hlt
      exact lt_asymm (zero_lt_powHalf (k + 2))
        (((zero_add_equiv (powHalf (k + 2))).lt_congr (Equiv.refl 0)).mp hlt)
    · intro _ hR
      have hlt := (fits_iff.mp hR).2 (toRightMovesAdd.symm (Sum.inl PUnit.unit))
      change powHalf k < powHalf (k + 1) + powHalf (k + 2) at hlt
      have hgt : powHalf (k + 1) + powHalf (k + 2) < powHalf k :=
        ((Equiv.refl _).lt_congr ih).mp
          ((add_lt_add_iff_left (powHalf (k + 1))).mpr (powHalf_succ_lt_powHalf (k + 1)))
      exact lt_asymm hlt hgt

/-- Every strictly positive numeric pre-game strictly dominates `PGame.star`. -/
theorem IsNumeric.star_lt_of_pos {z : PGame.{u}} [IsNumeric z] (hz : 0 < z) :
    (star : PGame.{u}) < z := by
  have hnot0 : ¬ (0 : PGame.{u}) ≤ star := (fuzzy_iff_not_le_and_not_ge.mp fuzzy_star_zero).2
  refine lt_iff_le_not_ge.mpr ⟨le_of_forall_lf (fun i ↦ ?_) (fun j ↦ ?_),
    fun hzs ↦ hnot0 (hz.le.trans hzs)⟩
  · rw [star_moveLeft]
    exact (lt_iff_le_and_lf.mp hz).2
  · rw [lf_iff_not_ge]
    exact fun hzRs ↦ hnot0 ((hz.trans (IsNumeric.lt_moveRight z j)).le.trans hzRs)

end SetTheory.PGame

namespace SetTheory.Surreal

/-- The `n`-th unit dyadic surreal number `2⁻ⁿ = [PGame.powHalf n]` in `Surreal.{u}`. -/
def powHalf (n : ℕ) : Surreal.{u} := Surreal.mk (PGame.powHalf n)

/-- Definitional unfolding of `Surreal.powHalf`. -/
theorem powHalf_def (n : ℕ) : Surreal.powHalf n = Surreal.mk (PGame.powHalf n) := rfl

/-- `Surreal.mk` maps `PGame.powHalf n` to `Surreal.powHalf n`. -/
@[simp, grind =]
theorem mk_powHalf (n : ℕ) : Surreal.mk (PGame.powHalf n : PGame.{u}) = Surreal.powHalf n := rfl

end SetTheory.Surreal

namespace SetTheory.Game

/-- The `n`-th unit dyadic power `2⁻ⁿ = [PGame.powHalf n]` in `Game.{u}`. -/
def powHalf (n : ℕ) : Game.{u} := Game.mk (PGame.powHalf n)

/-- Definitional unfolding of `Game.powHalf`. -/
theorem powHalf_def (n : ℕ) : Game.powHalf n = Game.mk (PGame.powHalf n) := rfl

/-- `Game.mk` maps `PGame.powHalf n` to `Game.powHalf n`. -/
@[simp, grind =] theorem mk_powHalf (n : ℕ) : Game.mk (PGame.powHalf n) = Game.powHalf n := rfl

end SetTheory.Game

namespace SetTheory.Surreal

/-- `Surreal.toGame` sends `Surreal.powHalf n` to `Game.powHalf n`. -/
@[simp, grind =]
theorem toGame_powHalf (n : ℕ) : Surreal.toGame (Surreal.powHalf n) = Game.powHalf n := rfl

end SetTheory.Surreal

namespace SetTheory.Game

/-- Zeroth unit dyadic power: `Game.powHalf 0 = 1`. -/
@[simp, grind =] theorem powHalf_zero : Game.powHalf 0 = (1 : Game.{u}) := rfl

/-- First unit dyadic power: `Game.powHalf 1 = Surreal.toGame Surreal.half`. -/
theorem powHalf_one : Game.powHalf 1 = Surreal.toGame Surreal.half := rfl

/-- Quotient finite-option presentation `powHalf (n + 1) = {0 | powHalf n}`. -/
theorem powHalf_succ_eq_ofLists (n : ℕ) :
    Game.powHalf (n + 1) = Game.ofLists [0] [Game.powHalf n] := by
  rw [powHalf_def, PGame.powHalf_succ, mk_mk_punit_eq_ofLists, mk_zero, mk_powHalf]

/-- Every unit dyadic power in `Game.{u}` is strictly positive. -/
theorem zero_lt_powHalf (n : ℕ) : (0 : Game.{u}) < Game.powHalf n := by
  rw [← mk_zero, ← mk_powHalf, mk_lt_mk]; exact PGame.zero_lt_powHalf n

private theorem strictAnti_powHalf : StrictAnti (Game.powHalf : ℕ → Game.{u}) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    rw [← mk_powHalf, ← mk_powHalf, mk_lt_mk]; exact PGame.powHalf_succ_lt_powHalf n

/-- Strict comparison of unit dyadic powers reverses natural-number exponents:
`powHalf m < powHalf n ↔ n < m`. -/
@[simp, grind =] theorem powHalf_lt_powHalf_iff {m n : ℕ} :
    (Game.powHalf m : Game.{u}) < Game.powHalf n ↔ n < m :=
  strictAnti_powHalf.lt_iff_gt

/-- Weak comparison of unit dyadic powers reverses natural-number exponents:
`powHalf m ≤ powHalf n ↔ n ≤ m`. -/
@[simp, grind =] theorem powHalf_le_powHalf_iff {m n : ℕ} :
    (Game.powHalf m : Game.{u}) ≤ Game.powHalf n ↔ n ≤ m :=
  strictAnti_powHalf.le_iff_ge

/-- Exact dyadic halving law in `Game.{u}`: `powHalf (n + 1) + powHalf (n + 1) = powHalf n`. -/
@[simp, grind =] theorem powHalf_succ_add_powHalf_succ (n : ℕ) :
    (Game.powHalf (n + 1) : Game.{u}) + Game.powHalf (n + 1) = Game.powHalf n := by
  rw [← mk_powHalf, ← mk_add, ← mk_powHalf, mk_eq_mk]
  exact PGame.powHalf_succ_add_powHalf_succ_equiv n

private theorem ofLists_singleton_eq_of_fits {a b z : PGame.{u}} [PGame.IsNumeric a]
    [PGame.IsNumeric b] [PGame.IsNumeric z] (haz : a < z) (hzb : z < b)
    (hL : ∀ i, ¬ a < z.moveLeft i) (hR : ∀ j, ¬ z.moveRight j < b) :
    Game.ofLists [Game.mk a] [Game.mk b] = Game.mk z := by
  let w : PGame.{u} := PGame.mk PUnit PUnit (fun _ ↦ a) (fun _ ↦ b)
  have hnum : PGame.IsNumeric w :=
    PGame.isNumeric_mk_iff.mpr ⟨fun _ _ ↦ haz.trans hzb, fun _ ↦ inferInstance,
      fun _ ↦ inferInstance⟩
  have heq : z.Equiv w :=
    @PGame.IsNumeric.equiv_of_fits_of_not_fits w z hnum inferInstance ⟨fun _ ↦ haz, fun _ ↦ hzb⟩
      (fun i hi ↦ hL i (hi.1 PUnit.unit)) (fun j hj ↦ hR j (hj.2 PUnit.unit))
  rw [← mk_mk_punit_eq_ofLists, mk_eq_mk]
  exact heq.symm

/-- Simplicity evaluation `{1/2 | 2} = 1` in `Game.{u}`. -/
theorem ofLists_powHalf_one_two :
    Game.ofLists ([Game.powHalf 1] : List Game.{u}) [2] = 1 := by
  have h2 : (2 : Game.{u}) = Game.mk (((2 : ℕ) : Ordinal.{u}).toPGame) := by
    simpa using (Ordinal.toGame_natCast.{u} 2).symm
  have hlt : (1 : Ordinal.{u}) < ((2 : ℕ) : Ordinal.{u}) := by
    simpa only [Nat.cast_one] using
      (Nat.cast_lt (α := Ordinal.{u}) (m := 1) (n := 2)).mpr (by decide)
  have h12 : (1 : PGame.{u}) < ((2 : ℕ) : Ordinal.{u}).toPGame :=
    (Ordinal.toPGame_one_equiv.lt_congr (PGame.Equiv.refl _)).mp (Ordinal.toPGame_lt_iff.mpr hlt)
  rw [powHalf_def, h2, ← mk_one]
  exact ofLists_singleton_eq_of_fits (PGame.powHalf_succ_lt_powHalf 0) h12
    (fun i ↦ by rw [PGame.one_moveLeft]; exact (PGame.zero_lt_powHalf 1).not_gt) isEmptyElim

/-- Simplicity evaluation `{2⁻⁽ⁿ⁺²⁾ | 2⁻ⁿ} = 2⁻⁽ⁿ⁺¹⁾` in `Game.{u}`. -/
theorem ofLists_powHalf_add_two_powHalf (n : ℕ) :
    Game.ofLists ([Game.powHalf (n + 2)] : List Game.{u}) [Game.powHalf n] =
      Game.powHalf (n + 1) := by
  rw [powHalf_def, powHalf_def, powHalf_def]
  exact ofLists_singleton_eq_of_fits (PGame.powHalf_succ_lt_powHalf (n + 1))
    (PGame.powHalf_succ_lt_powHalf n) (fun _ ↦ (PGame.zero_lt_powHalf (n + 2)).not_gt)
    (fun _ ↦ lt_irrefl (PGame.powHalf n))

end SetTheory.Game

namespace SetTheory.Surreal

/-- Every strictly positive surreal number strictly dominates `Game.star` under `Surreal.toGame`. -/
theorem star_lt_toGame_of_pos {s : Surreal.{u}} (hs : 0 < s) : Game.star < Surreal.toGame s := by
  induction s using Surreal.ind with
  | h x =>
    rw [← mk_zero, mk_lt_mk] at hs
    rw [toGame_mk, ← Game.mk_star, Game.mk_lt_mk]
    exact PGame.IsNumeric.star_lt_of_pos hs

private theorem mk_add_star_le_of_lt {x y : PGame.{u}} [PGame.IsNumeric x] [PGame.IsNumeric y]
    (h : x < y) : Game.mk x + Game.star ≤ Game.mk y := by
  have hst : Game.star < Game.mk y - Game.mk x := by
    rw [← Game.mk_star, ← Game.mk_sub, Game.mk_lt_mk]
    exact PGame.IsNumeric.star_lt_of_pos (PGame.zero_lt_sub_iff.mpr h)
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    add_le_add_left hst.le (Game.mk x)

private theorem mk_le_add_star_of_lt {x y : PGame.{u}} [PGame.IsNumeric x] [PGame.IsNumeric y]
    (h : x < y) : Game.mk x ≤ Game.mk y + Game.star := by
  simpa only [add_assoc, Game.star_add_star, add_zero] using
    add_le_add_left (mk_add_star_le_of_lt h) Game.star

/-- **Norton–Conway Star Translation (`{s | s} = s + *`).** For every surreal number `s`, the
symmetric game `{toGame s | toGame s}` equals `toGame s + Game.star`. -/
theorem ofLists_toGame_toGame (s : Surreal.{u}) :
    Game.ofLists [Surreal.toGame s] [Surreal.toGame s] = Surreal.toGame s + Game.star := by
  induction s using Surreal.ind with
  | h x =>
    rw [toGame_mk, ← Game.mk_star, ← Game.mk_add]
    refine le_antisymm
      (Game.ofLists_le_mk_iff.mpr ⟨fun g hg ↦ ?_,
        PGame.forall_rightMoves_add.mpr ⟨fun j ↦ ?_, fun j' ↦ ?_⟩⟩)
      (Game.mk_le_ofLists_iff.mpr
        ⟨PGame.forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_⟩, fun g hg ↦ ?_⟩)
    · rw [List.mem_singleton.mp hg, Game.mk_add, Game.mk_star]
      exact fun h ↦ Game.not_star_le_zero (by simpa using add_le_add_left h (-Game.mk x))
    · rw [PGame.add_moveRight_inl, Game.mk_add, Game.mk_star]
      exact fun h ↦ Game.not_le_ofLists_of_mem_right (List.mem_singleton.mpr rfl)
        ((mk_le_add_star_of_lt (PGame.IsNumeric.lt_moveRight x j)).trans h)
    · rw [PGame.add_moveRight_inr, PGame.star_moveRight, Game.mk_add, Game.mk_zero, add_zero]
      exact Game.not_le_ofLists_of_mem_right (List.mem_singleton.mpr rfl)
    · rw [PGame.add_moveLeft_inl, Game.mk_add, Game.mk_star]
      exact fun h ↦ Game.not_ofLists_le_of_mem_left (List.mem_singleton.mpr rfl)
        (h.trans (mk_add_star_le_of_lt (PGame.IsNumeric.moveLeft_lt x i)))
    · rw [PGame.add_moveLeft_inr, PGame.star_moveLeft, Game.mk_add, Game.mk_zero, add_zero]
      exact Game.not_ofLists_le_of_mem_left (List.mem_singleton.mpr rfl)
    · rw [List.mem_singleton.mp hg, Game.mk_add, Game.mk_star]
      exact fun h ↦ Game.not_zero_le_star (by simpa using add_le_add_left h (-Game.mk x))

/-- **Inverse Star Translation (`{s + * | s + *} = s`).** For every surreal number `s`, the
symmetric game `{toGame s + star | toGame s + star}` equals `toGame s`. -/
theorem ofLists_toGame_add_star (s : Surreal.{u}) :
    Game.ofLists [Surreal.toGame s + Game.star] [Surreal.toGame s + Game.star] =
      Surreal.toGame s := by
  induction s using Surreal.ind with
  | h x =>
    rw [toGame_mk]
    refine le_antisymm
      (Game.ofLists_le_mk_iff.mpr ⟨fun g hg ↦ ?_, fun j ↦ ?_⟩)
      (Game.mk_le_ofLists_iff.mpr ⟨fun i ↦ ?_, fun g hg ↦ ?_⟩)
    · rw [List.mem_singleton.mp hg]
      exact fun h ↦ Game.not_zero_le_star (by simpa using add_le_add_left h (-Game.mk x))
    · exact fun h ↦ Game.not_le_ofLists_of_mem_right (List.mem_singleton.mpr rfl)
        ((mk_add_star_le_of_lt (PGame.IsNumeric.lt_moveRight x j)).trans h)
    · exact fun h ↦ Game.not_ofLists_le_of_mem_left (List.mem_singleton.mpr rfl)
        (h.trans (mk_le_add_star_of_lt (PGame.IsNumeric.moveLeft_lt x i)))
    · rw [List.mem_singleton.mp hg]
      exact fun h ↦ Game.not_star_le_zero (by simpa using add_le_add_left h (-Game.mk x))

end SetTheory.Surreal

/-! ### 5. Conway infinitesimals (`up`, `down`, `upSum`, `downSum`) and Siegel's identities -/

namespace SetTheory.PGame

/-- Conway's positive infinitesimal pre-game `up = {0 | star}` (`↑`). -/
def up : PGame.{u} := PGame.mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ PGame.star)

/-- Definitional unfolding of `PGame.up`. -/
theorem up_def : (up : PGame.{u}) = PGame.mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ PGame.star) := rfl

/-- Conway's negative infinitesimal pre-game `down = {star | 0}` (`↓`). -/
def down : PGame.{u} := PGame.mk PUnit PUnit (fun _ ↦ PGame.star) (fun _ ↦ 0)

/-- Definitional unfolding of `PGame.down`. -/
theorem down_def : (down : PGame.{u}) = PGame.mk PUnit PUnit (fun _ ↦ PGame.star) (fun _ ↦ 0) :=
  rfl

/-- Iterated positive star-cut pre-game family `upSum 0 = 0`, `upSum (n + 1) = {upSum n | star}`. -/
def upSum : ℕ → PGame.{u}
  | 0 => 0
  | n + 1 => PGame.mk PUnit PUnit (fun _ ↦ upSum n) (fun _ ↦ PGame.star)

/-- Base equation `upSum 0 = 0` on `PGame.{u}`. -/
theorem upSum_zero : upSum 0 = (0 : PGame.{u}) := rfl

/-- Recursive unfolding `upSum (n + 1) = {upSum n | star}` on `PGame.{u}`. -/
theorem upSum_succ (n : ℕ) :
    upSum (n + 1) = PGame.mk PUnit PUnit (fun _ ↦ upSum n) (fun _ ↦ PGame.star) := rfl

/-- Iterated negative star-cut pre-game family `downSum 0 = 0`,
`downSum (n + 1) = {star | downSum n}`. -/
def downSum : ℕ → PGame.{u}
  | 0 => 0
  | n + 1 => PGame.mk PUnit PUnit (fun _ ↦ PGame.star) (fun _ ↦ downSum n)

/-- Base equation `downSum 0 = 0` on `PGame.{u}`. -/
theorem downSum_zero : downSum 0 = (0 : PGame.{u}) := rfl

/-- Recursive unfolding `downSum (n + 1) = {star | downSum n}` on `PGame.{u}`. -/
theorem downSum_succ (n : ℕ) :
    downSum (n + 1) = PGame.mk PUnit PUnit (fun _ ↦ PGame.star) (fun _ ↦ downSum n) := rfl

/-- `PGame.up` is short. -/
instance instIsShortUp : IsShort (up : PGame.{u}) :=
  isShort_mk_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦ instIsShortZero,
    fun _ ↦ instIsShortStar⟩

/-- `PGame.down` is short. -/
instance instIsShortDown : IsShort (down : PGame.{u}) :=
  isShort_mk_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦ instIsShortStar,
    fun _ ↦ instIsShortZero⟩

/-- Every `PGame.upSum n` is short. -/
instance instIsShortUpSum (n : ℕ) : IsShort (upSum n : PGame.{u}) := by
  induction n with
  | zero => exact instIsShortZero
  | succ k ih =>
    rw [upSum_succ]
    exact isShort_mk_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦ ih, fun _ ↦ instIsShortStar⟩

/-- Every `PGame.downSum n` is short. -/
instance instIsShortDownSum (n : ℕ) : IsShort (downSum n : PGame.{u}) := by
  induction n with
  | zero => exact instIsShortZero
  | succ k ih =>
    rw [downSum_succ]
    exact isShort_mk_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦ instIsShortStar, fun _ ↦ ih⟩

/-- Exact tree negation `-up = down` on `PGame.{u}`. -/
@[simp, grind =] theorem neg_up : -(up : PGame.{u}) = down := by
  simp only [up_def, down_def, neg_mk, neg_zero, neg_star]

/-- Exact tree negation `-down = up` on `PGame.{u}`. -/
@[simp, grind =] theorem neg_down : -(down : PGame.{u}) = up := by
  simp only [up_def, down_def, neg_mk, neg_zero, neg_star]

/-- Exact tree negation `-(upSum n) = downSum n` on `PGame.{u}`. -/
@[simp, grind =] theorem neg_upSum (n : ℕ) : -(upSum n : PGame.{u}) = downSum n := by
  induction n with
  | zero => exact neg_zero
  | succ k ih => simp only [upSum_succ, downSum_succ, neg_mk, neg_star, ih]

/-- Exact tree negation `-(downSum n) = upSum n` on `PGame.{u}`. -/
@[simp, grind =] theorem neg_downSum (n : ℕ) : -(downSum n : PGame.{u}) = upSum n := by
  rw [← neg_upSum, neg_neg]

private theorem zero_le_upSum (n : ℕ) : (0 : PGame.{u}) ≤ upSum n := by
  induction n with
  | zero => exact le_rfl
  | succ k _ =>
    rw [upSum_succ]; exact zero_le_iff.mpr fun _ ↦ (fuzzy_iff_lf_and_lf.mp fuzzy_star_zero).2

private theorem zero_lt_upSum_succ (n : ℕ) : (0 : PGame.{u}) < upSum (n + 1) := by
  rw [upSum_succ]
  exact zero_lt_iff.mpr ⟨fun _ ↦ (fuzzy_iff_lf_and_lf.mp fuzzy_star_zero).2,
    ⟨PUnit.unit, zero_le_upSum n⟩⟩

/-- For every `n ≥ 1`, `PGame.upSum n` is fuzzy (incomparable) with `PGame.star`. -/
theorem upSum_fuzzy_star {n : ℕ} (hn : 1 ≤ n) : (upSum n : PGame.{u}).Fuzzy PGame.star := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact fuzzy_iff_lf_and_lf.mpr
    ⟨lf_of_moveRight_le (x := upSum (k + 1)) (y := star) (j := PUnit.unit) le_rfl,
     lf_of_moveRight_le (x := star) (y := upSum (k + 1)) (j := PUnit.unit)
       (zero_lt_upSum_succ k).le⟩

/-- For every `n ≥ 1`, `PGame.downSum n` is fuzzy (incomparable) with `PGame.star`. -/
theorem downSum_fuzzy_star {n : ℕ} (hn : 1 ≤ n) : (downSum n : PGame.{u}).Fuzzy PGame.star := by
  rw [← neg_upSum, ← neg_star, neg_fuzzy_neg_iff]; exact upSum_fuzzy_star hn

private theorem upSum_lt_upSum_succ (n : ℕ) : (upSum n : PGame.{u}) < upSum (n + 1) := by
  induction n with
  | zero => exact zero_lt_upSum_succ 0
  | succ k ih =>
    refine lt_iff_le_and_lf.mpr ⟨le_of_forall_lf (fun _ ↦ ?_) (fun _ ↦ ?_),
      lf_of_le_moveLeft (x := upSum (k + 1)) (y := upSum (k + 2)) (i := PUnit.unit) le_rfl⟩
    · exact lf_of_le_moveLeft (x := upSum k) (y := upSum (k + 2)) (i := PUnit.unit) ih.le
    · exact (fuzzy_iff_lf_and_lf.mp (upSum_fuzzy_star (Nat.succ_pos k))).1

private theorem up_lt_powHalf (r : ℕ) : (up : PGame.{u}) < powHalf r := by
  have hlf : ∀ s : ℕ, LF (up : PGame.{u}) (powHalf s) := fun s ↦
    lf_of_moveRight_le (x := up) (y := powHalf s) (j := PUnit.unit)
      (IsNumeric.star_lt_of_pos (zero_lt_powHalf s)).le
  refine lt_iff_le_and_lf.mpr ⟨le_of_forall_lf (fun _ ↦ (lt_iff_le_and_lf.mp
    (zero_lt_powHalf r)).2) ?_, hlf r⟩
  cases r with
  | zero => rw [powHalf_zero]; exact isEmptyElim
  | succ t => exact fun _ ↦ hlf t

end SetTheory.PGame

namespace SetTheory.Game

/-- Conway's positive infinitesimal `up = [{0 | star}]` (`↑`) in `Game.{u}`. -/
def up : Game.{u} := Game.mk PGame.up

/-- Definitional unfolding of `Game.up`. -/
theorem up_def : (up : Game.{u}) = Game.mk PGame.up := rfl

/-- Conway's negative infinitesimal `down = [{star | 0}]` (`↓`) in `Game.{u}`. -/
def down : Game.{u} := Game.mk PGame.down

/-- Definitional unfolding of `Game.down`. -/
theorem down_def : (down : Game.{u}) = Game.mk PGame.down := rfl

/-- Iterated positive star-cut family `Game.upSum n = [PGame.upSum n]` in `Game.{u}`. -/
def upSum (n : ℕ) : Game.{u} := Game.mk (PGame.upSum n)

/-- Definitional unfolding of `Game.upSum`. -/
theorem upSum_def (n : ℕ) : Game.upSum n = Game.mk (PGame.upSum n) := rfl

/-- Iterated negative star-cut family `Game.downSum n = [PGame.downSum n]` in `Game.{u}`. -/
def downSum (n : ℕ) : Game.{u} := Game.mk (PGame.downSum n)

/-- Definitional unfolding of `Game.downSum`. -/
theorem downSum_def (n : ℕ) : Game.downSum n = Game.mk (PGame.downSum n) := rfl

/-- `Game.mk` maps `PGame.up` to `Game.up`. -/
@[simp, grind =] theorem mk_up : Game.mk (PGame.up : PGame.{u}) = Game.up := rfl

/-- `Game.mk` maps `PGame.down` to `Game.down`. -/
@[simp, grind =] theorem mk_down : Game.mk (PGame.down : PGame.{u}) = Game.down := rfl

/-- `Game.mk` maps `PGame.upSum n` to `Game.upSum n`. -/
@[simp, grind =] theorem mk_upSum (n : ℕ) : Game.mk (PGame.upSum n : PGame.{u}) = Game.upSum n :=
  rfl

/-- `Game.mk` maps `PGame.downSum n` to `Game.downSum n`. -/
@[simp, grind =]
theorem mk_downSum (n : ℕ) : Game.mk (PGame.downSum n : PGame.{u}) = Game.downSum n := rfl

/-- `Game.upSum 0 = 0` in `Game.{u}`. -/
@[simp, grind =] theorem upSum_zero : Game.upSum 0 = (0 : Game.{u}) := rfl

/-- `Game.downSum 0 = 0` in `Game.{u}`. -/
@[simp, grind =] theorem downSum_zero : Game.downSum 0 = (0 : Game.{u}) := rfl

/-- `Game.upSum 1 = Game.up` in `Game.{u}`. -/
@[simp, grind =] theorem upSum_one : Game.upSum 1 = (Game.up : Game.{u}) := rfl

/-- `Game.downSum 1 = Game.down` in `Game.{u}`. -/
@[simp, grind =] theorem downSum_one : Game.downSum 1 = (Game.down : Game.{u}) := rfl

/-- `-Game.up = Game.down` in `Game.{u}`. -/
@[simp, grind =] theorem neg_up : -(Game.up : Game.{u}) = Game.down := by
  rw [← mk_up, ← mk_neg, PGame.neg_up, mk_down]

/-- `-Game.down = Game.up` in `Game.{u}`. -/
@[simp, grind =] theorem neg_down : -(Game.down : Game.{u}) = Game.up := by
  rw [← mk_down, ← mk_neg, PGame.neg_down, mk_up]

/-- `-Game.upSum n = Game.downSum n` in `Game.{u}`. -/
@[simp, grind =] theorem neg_upSum (n : ℕ) : -(Game.upSum n : Game.{u}) = Game.downSum n := by
  rw [← mk_upSum, ← mk_neg, PGame.neg_upSum, mk_downSum]

/-- `-Game.downSum n = Game.upSum n` in `Game.{u}`. -/
@[simp, grind =] theorem neg_downSum (n : ℕ) : -(Game.downSum n : Game.{u}) = Game.upSum n := by
  rw [← mk_downSum, ← mk_neg, PGame.neg_downSum, mk_upSum]

/-- Finite-option quotient presentation `up = {0 | star}` in `Game.{u}`. -/
theorem up_eq_ofLists : (Game.up : Game.{u}) = Game.ofLists [0] [Game.star] := by
  simpa only [up_def, PGame.up_def, mk_zero, mk_star] using mk_mk_punit_eq_ofLists 0 PGame.star

/-- Finite-option quotient presentation `down = {star | 0}` in `Game.{u}`. -/
theorem down_eq_ofLists : (Game.down : Game.{u}) = Game.ofLists [Game.star] [0] := by
  simpa only [down_def, PGame.down_def, mk_star, mk_zero] using mk_mk_punit_eq_ofLists PGame.star 0

/-- Finite-option quotient presentation `upSum (n + 1) = {upSum n | star}` in `Game.{u}`. -/
theorem upSum_succ_eq_ofLists (n : ℕ) :
    Game.upSum (n + 1) = Game.ofLists [Game.upSum n] [Game.star] := by
  rw [upSum_def, PGame.upSum_succ, mk_mk_punit_eq_ofLists, mk_upSum, mk_star]

/-- Finite-option quotient presentation `downSum (n + 1) = {star | downSum n}` in `Game.{u}`. -/
theorem downSum_succ_eq_ofLists (n : ℕ) :
    Game.downSum (n + 1) = Game.ofLists [Game.star] [Game.downSum n] := by
  rw [downSum_def, PGame.downSum_succ, mk_mk_punit_eq_ofLists, mk_star, mk_downSum]

/-- `Game.up` is strictly positive in `Game.{u}`: `0 < up`. -/
theorem zero_lt_up : (0 : Game.{u}) < Game.up := by
  rw [← mk_zero, ← upSum_one, ← mk_upSum, mk_lt_mk]; exact PGame.zero_lt_upSum_succ 0

/-- `Game.down` is strictly negative in `Game.{u}`: `down < 0`. -/
theorem down_lt_zero : (Game.down : Game.{u}) < 0 := by
  rw [← neg_up, neg_lt_zero]; exact zero_lt_up

private theorem strictMono_upSum : StrictMono (Game.upSum : ℕ → Game.{u}) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [← mk_upSum, ← mk_upSum, mk_lt_mk]; exact PGame.upSum_lt_upSum_succ n

/-- `Game.upSum` is strictly order-preserving: `upSum m < upSum n ↔ m < n`. -/
@[simp, grind =] theorem upSum_lt_upSum_iff {m n : ℕ} :
    (Game.upSum m : Game.{u}) < Game.upSum n ↔ m < n :=
  strictMono_upSum.lt_iff_lt

/-- `Game.upSum` preserves and reflects `≤`: `upSum m ≤ upSum n ↔ m ≤ n`. -/
@[simp, grind =] theorem upSum_le_upSum_iff {m n : ℕ} :
    (Game.upSum m : Game.{u}) ≤ Game.upSum n ↔ m ≤ n :=
  strictMono_upSum.le_iff_le

/-- `Game.downSum` is strictly antitone: `downSum m < downSum n ↔ n < m`. -/
@[simp, grind =] theorem downSum_lt_downSum_iff {m n : ℕ} :
    (Game.downSum m : Game.{u}) < Game.downSum n ↔ n < m := by
  rw [← neg_upSum, ← neg_upSum, neg_lt_neg_iff, upSum_lt_upSum_iff]

/-- `Game.downSum` reverses `≤`: `downSum m ≤ downSum n ↔ n ≤ m`. -/
@[simp, grind =] theorem downSum_le_downSum_iff {m n : ℕ} :
    (Game.downSum m : Game.{u}) ≤ Game.downSum n ↔ n ≤ m := by
  rw [← neg_upSum, ← neg_upSum, neg_le_neg_iff, upSum_le_upSum_iff]

/-- For every `n ≥ 1`, `Game.upSum n` is not `≤ Game.star`. -/
theorem not_upSum_le_star_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ¬ (Game.upSum n : Game.{u}) ≤ Game.star := by
  rw [← mk_upSum, ← mk_star, mk_le_mk]
  exact (PGame.fuzzy_iff_not_le_and_not_ge.mp (PGame.upSum_fuzzy_star hn)).1

/-- For every `n ≥ 1`, `Game.star` is not `≤ Game.upSum n`. -/
theorem not_star_le_upSum_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ¬ (Game.star : Game.{u}) ≤ Game.upSum n := by
  rw [← mk_star, ← mk_upSum, mk_le_mk]
  exact (PGame.fuzzy_iff_not_le_and_not_ge.mp (PGame.upSum_fuzzy_star hn)).2

private theorem add_lt_add_game {a b c d : Game.{u}} (hab : a < b) (hcd : c < d) :
    a + c < b + d := by
  induction a using Game.ind with | h xa =>
  induction b using Game.ind with | h xb =>
  induction c using Game.ind with | h xc =>
  induction d using Game.ind with | h xd =>
  rw [← mk_add, ← mk_add, mk_lt_mk]
  rw [mk_lt_mk] at hab hcd
  exact ((PGame.add_lt_add_iff_right xc).mpr hab).trans ((PGame.add_lt_add_iff_left xb).mpr hcd)

/-- **Conway Infinitesimal Property of `up`.** Every natural multiple `k • Game.up` is strictly
smaller than every unit dyadic power `Game.powHalf r`. -/
theorem nsmul_up_lt_powHalf (k r : ℕ) : k • (Game.up : Game.{u}) < Game.powHalf r := by
  induction k generalizing r with
  | zero => simpa only [zero_nsmul] using zero_lt_powHalf r
  | succ m ih =>
    have hup : (Game.up : Game.{u}) < Game.powHalf (r + 1) := by
      rw [← mk_up, ← mk_powHalf, mk_lt_mk]; exact PGame.up_lt_powHalf (r + 1)
    rw [succ_nsmul, ← powHalf_succ_add_powHalf_succ r]
    exact add_lt_add_game (ih (r + 1)) hup

/-- Every star-perturbed multiple `k • Game.up + Game.star` is strictly smaller than every unit
dyadic power `Game.powHalf r`. -/
theorem nsmul_up_add_star_lt_powHalf (k r : ℕ) :
    k • (Game.up : Game.{u}) + Game.star < Game.powHalf r := by
  have hst : (Game.star : Game.{u}) < Game.powHalf (r + 1) := by
    rw [← mk_star, ← mk_powHalf, mk_lt_mk]
    exact PGame.IsNumeric.star_lt_of_pos (PGame.zero_lt_powHalf (r + 1))
  rw [← powHalf_succ_add_powHalf_succ r]
  exact add_lt_add_game (nsmul_up_lt_powHalf k (r + 1)) hst

/-! ### 6. Siegel's multiplicity identities -/

private theorem nsmul_up_nonneg (n : ℕ) : (0 : Game.{u}) ≤ n • Game.up := by
  induction n with
  | zero => rw [zero_nsmul]
  | succ k ih => rw [succ_nsmul]; exact add_nonneg ih zero_lt_up.le

private theorem neg_nsmul_eq (n : ℕ) (g : Game.{u}) : -(n • g) = n • (-g) := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, neg_add_rev, ih, add_comm]

private def nsmulUpPGame : ℕ → PGame.{u}
  | 0 => 0
  | n + 1 => nsmulUpPGame n + PGame.up

private theorem nsmulUpPGame_zero : nsmulUpPGame 0 = (0 : PGame.{u}) := rfl

private theorem nsmulUpPGame_succ (n : ℕ) :
    nsmulUpPGame (n + 1) = (nsmulUpPGame n : PGame.{u}) + PGame.up := rfl

private theorem mk_nsmulUpPGame (n : ℕ) :
    Game.mk (nsmulUpPGame n : PGame.{u}) = n • (Game.up : Game.{u}) := by
  induction n with
  | zero => rw [nsmulUpPGame_zero, mk_zero, zero_nsmul]
  | succ k ih => rw [nsmulUpPGame_succ, mk_add, ih, mk_up, succ_nsmul]

private theorem nsmulUpPGame_moveLeft_mk :
    ∀ {n : ℕ} (i : (nsmulUpPGame (n + 1) : PGame.{u}).LeftMoves),
      Game.mk ((nsmulUpPGame (n + 1)).moveLeft i) = n • (Game.up : Game.{u})
  | 0 => by
    rw [nsmulUpPGame_succ, nsmulUpPGame_zero]
    refine PGame.forall_leftMoves_add.mpr ⟨isEmptyElim, fun i ↦ ?_⟩
    rw [PGame.add_moveLeft_inr]
    have hi : PGame.up.moveLeft i = (0 : PGame.{u}) := rfl
    rw [hi, mk_add, mk_zero, add_zero, zero_nsmul]
  | k + 1 => by
    rw [nsmulUpPGame_succ (k + 1)]
    refine PGame.forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [PGame.add_moveLeft_inl, mk_add, nsmulUpPGame_moveLeft_mk i, mk_up, succ_nsmul]
    · rw [PGame.add_moveLeft_inr]
      have hi : PGame.up.moveLeft i = (0 : PGame.{u}) := rfl
      rw [hi, mk_add, mk_nsmulUpPGame, mk_zero, add_zero]

private theorem nsmulUpPGame_moveRight_mk :
    ∀ {n : ℕ} (j : (nsmulUpPGame (n + 1) : PGame.{u}).RightMoves),
      Game.mk ((nsmulUpPGame (n + 1)).moveRight j) = n • (Game.up : Game.{u}) + Game.star
  | 0 => by
    rw [nsmulUpPGame_succ, nsmulUpPGame_zero]
    refine PGame.forall_rightMoves_add.mpr ⟨isEmptyElim, fun j ↦ ?_⟩
    rw [PGame.add_moveRight_inr]
    have hj : PGame.up.moveRight j = (PGame.star : PGame.{u}) := rfl
    rw [hj, mk_add, mk_zero, mk_star, zero_nsmul]
  | k + 1 => by
    rw [nsmulUpPGame_succ (k + 1)]
    refine PGame.forall_rightMoves_add.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [PGame.add_moveRight_inl, mk_add, nsmulUpPGame_moveRight_mk j, mk_up, succ_nsmul,
        add_right_comm]
    · rw [PGame.add_moveRight_inr]
      have hj : PGame.up.moveRight j = (PGame.star : PGame.{u}) := rfl
      rw [hj, mk_add, mk_nsmulUpPGame, mk_star]

private theorem succ_nsmul_up_eq_ofLists (n : ℕ) :
    (n + 1) • (Game.up : Game.{u}) =
      Game.ofLists [n • Game.up] [n • Game.up + Game.star] := by
  rw [← mk_nsmulUpPGame (n + 1)]
  have inrL : (nsmulUpPGame (n + 1) : PGame.{u}).LeftMoves :=
    PGame.toLeftMovesAdd.symm (Sum.inr PUnit.unit)
  have inrR : (nsmulUpPGame (n + 1) : PGame.{u}).RightMoves :=
    PGame.toRightMovesAdd.symm (Sum.inr PUnit.unit)
  refine mk_eq_ofLists
    (fun i ↦ by rw [nsmulUpPGame_moveLeft_mk i]; exact List.mem_singleton.mpr rfl)
    (fun g hg ↦ ⟨inrL, by rw [nsmulUpPGame_moveLeft_mk inrL, List.mem_singleton.mp hg]⟩)
    (fun j ↦ by rw [nsmulUpPGame_moveRight_mk j]; exact List.mem_singleton.mpr rfl)
    (fun g hg ↦ ⟨inrR, by rw [nsmulUpPGame_moveRight_mk inrR, List.mem_singleton.mp hg]⟩)

private theorem succ_nsmul_up_add_star_eq_ofLists (n : ℕ) :
    (n + 1) • (Game.up : Game.{u}) + Game.star =
      Game.ofLists [n • Game.up + Game.star, (n + 1) • Game.up]
        [n • Game.up, (n + 1) • Game.up] := by
  rw [← mk_nsmulUpPGame (n + 1), ← mk_star, ← mk_add]
  have inrL : (nsmulUpPGame (n + 1) : PGame.{u}).LeftMoves :=
    PGame.toLeftMovesAdd.symm (Sum.inr PUnit.unit)
  have inrR : (nsmulUpPGame (n + 1) : PGame.{u}).RightMoves :=
    PGame.toRightMovesAdd.symm (Sum.inr PUnit.unit)
  refine mk_eq_ofLists
    (PGame.forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun _ ↦ ?_⟩)
    (fun g hg ↦ ?_)
    (PGame.forall_rightMoves_add.mpr ⟨fun j ↦ ?_, fun _ ↦ ?_⟩)
    (fun g hg ↦ ?_)
  · rw [PGame.add_moveLeft_inl, mk_add, nsmulUpPGame_moveLeft_mk i, mk_star]; simp
  · rw [PGame.add_moveLeft_inr, PGame.star_moveLeft, mk_add, mk_nsmulUpPGame, mk_zero, add_zero]
    simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine ⟨PGame.toLeftMovesAdd.symm (Sum.inl inrL), ?_⟩
      rw [PGame.add_moveLeft_inl, mk_add, nsmulUpPGame_moveLeft_mk inrL, mk_star]
    · refine ⟨PGame.toLeftMovesAdd.symm (Sum.inr default), ?_⟩
      rw [PGame.add_moveLeft_inr, PGame.star_moveLeft, mk_add, mk_nsmulUpPGame, mk_zero, add_zero]
  · rw [PGame.add_moveRight_inl, mk_add, nsmulUpPGame_moveRight_mk j, mk_star, add_assoc,
      star_add_star, add_zero]
    simp
  · rw [PGame.add_moveRight_inr, PGame.star_moveRight, mk_add, mk_nsmulUpPGame, mk_zero, add_zero]
    simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine ⟨PGame.toRightMovesAdd.symm (Sum.inl inrR), ?_⟩
      rw [PGame.add_moveRight_inl, mk_add, nsmulUpPGame_moveRight_mk inrR, mk_star, add_assoc,
        star_add_star, add_zero]
    · refine ⟨PGame.toRightMovesAdd.symm (Sum.inr default), ?_⟩
      rw [PGame.add_moveRight_inr, PGame.star_moveRight, mk_add, mk_nsmulUpPGame, mk_zero, add_zero]

private theorem star_lt_two_nsmul_up : (Game.star : Game.{u}) < 2 • Game.up := by
  have hpos : (0 : Game.{u}) < 2 • Game.up + Game.star := by
    rw [succ_nsmul_up_add_star_eq_ofLists 1]
    have hle : (0 : Game.{u}) ≤ Game.ofLists [1 • Game.up + Game.star, 2 • Game.up]
        [1 • Game.up, 2 • Game.up] := by
      rw [← ofLists_nil_nil]
      refine ofLists_le_ofLists_iff.mpr ⟨by simp, fun y hy ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · rw [ofLists_nil_nil, one_nsmul]; exact zero_lt_up.not_ge
      · rw [ofLists_nil_nil, succ_nsmul, one_nsmul]
        exact (by simpa only [add_zero] using add_lt_add_game zero_lt_up zero_lt_up :
          (0 : Game.{u}) < Game.up + Game.up).not_ge
    exact lt_of_le_not_ge hle fun h ↦
      not_ofLists_le_of_mem_left (by simp) (h.trans (nsmul_up_nonneg 2))
  rw [← sub_pos, sub_eq_add_neg, neg_star]
  exact hpos

/-- **Siegel's Multiplicity Identity (`{0 | n • up + star} = (n + 1) • up`).** -/
theorem ofLists_zero_nsmul_up_add_star (n : ℕ) :
    Game.ofLists [0] [n • (Game.up : Game.{u}) + Game.star] = (n + 1) • Game.up := by
  induction n with
  | zero => simpa only [zero_nsmul, zero_add] using (succ_nsmul_up_eq_ofLists 0).symm
  | succ m ih =>
    have hle : Game.ofLists [0] [(m + 1) • (Game.up : Game.{u}) + Game.star] ≤
        (m + 2) • Game.up := by
      rw [succ_nsmul_up_eq_ofLists (m + 1),
        ← ofLists_cons_left_of_le (x' := 0) (List.mem_singleton.mpr rfl) (nsmul_up_nonneg (m + 1))]
      exact (le_ofLists_cons_left ((m + 1) • Game.up) [0] [(m + 1) • Game.up + Game.star]).trans
        (ofLists_congr (L₂ := [0, (m + 1) • Game.up]) (by simp [or_comm]) (fun _ ↦ Iff.rfl)).le
    refine le_antisymm hle ?_
    set W : Game.{u} := Game.ofLists [0] [(m + 1) • Game.up + Game.star]
    have hA : (m + 1) • Game.up ≤ W := by
      rw [← ih]
      refine ofLists_le_ofLists_iff.mpr ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
      · rw [List.mem_singleton.mp hg]; exact not_ofLists_le_of_mem_left (List.mem_singleton.mpr rfl)
      · rw [List.mem_singleton.mp hg, ih]
        exact fun h ↦ not_star_le_zero (by simpa using add_le_add_right h (-((m + 1) • Game.up)))
    have hB : m • Game.up + Game.star ≤ W := by
      cases m with
      | zero =>
        rw [zero_nsmul, zero_add, ← ofLists_zero_zero]
        refine ofLists_le_ofLists_iff.mpr ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
        · rw [List.mem_singleton.mp hg]
          exact not_ofLists_le_of_mem_left (List.mem_singleton.mpr rfl)
        · rw [List.mem_singleton.mp hg, ofLists_zero_zero, one_nsmul]
          exact fun h ↦ zero_lt_up.not_ge (by
            simpa [add_assoc, star_add_star] using add_le_add_left h Game.star)
      | succ k =>
        rw [succ_nsmul_up_add_star_eq_ofLists k]
        refine ofLists_le_ofLists_iff.mpr ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact fun hWk ↦ star_lt_two_nsmul_up.not_ge (by
              have hadd := add_le_add_left (hA.trans hWk) (-(k • Game.up))
              simpa [succ_nsmul, add_assoc, add_left_comm, add_comm] using hadd)
          · exact fun hWk1 ↦ zero_lt_up.not_ge
              (by simpa [succ_nsmul] using add_le_add_left (hA.trans hWk1) (-((k + 1) • Game.up)))
        · rw [List.mem_singleton.mp hg, ← succ_nsmul_up_add_star_eq_ofLists k]
          exact fun h ↦ zero_lt_up.not_ge (by
            have h1 := add_le_add_left h Game.star
            have h2 : (k + 2) • (Game.up : Game.{u}) ≤ (k + 1) • Game.up := by
              simpa only [add_assoc, star_add_star, add_zero] using h1
            simpa [succ_nsmul] using add_le_add_left h2 (-((k + 1) • Game.up)))
    rw [succ_nsmul_up_eq_ofLists (m + 1)]
    refine ofLists_le_ofLists_iff.mpr ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · rw [List.mem_singleton.mp hg]
      exact fun hW ↦ (ofLists_le_ofLists_iff.mp (hW.trans_eq ih.symm)).2 _
        (List.mem_singleton.mpr rfl) hB
    · rw [List.mem_singleton.mp hg]
      exact not_le_ofLists_of_mem_right (List.mem_singleton.mpr rfl)

private theorem ofLists_zero_succ_nsmul_up_eq_of_bounds (m : ℕ)
    (hmZ : m • (Game.up : Game.{u}) ≤ Game.ofLists [0] [(m + 1) • Game.up])
    (hmstZ : (m + 1) • (Game.up : Game.{u}) + Game.star ≤ Game.ofLists [0] [(m + 1) • Game.up]) :
    Game.ofLists [0] [(m + 1) • (Game.up : Game.{u})] = (m + 2) • Game.up + Game.star := by
  have hmon : (m + 1) • (Game.up : Game.{u}) ≤ (m + 2) • Game.up := by
    simpa [succ_nsmul] using add_le_add_left zero_lt_up.le ((m + 1) • Game.up)
  have hR : Game.ofLists [(m + 1) • (Game.up : Game.{u}) + Game.star, (m + 2) • Game.up]
      [(m + 1) • Game.up, (m + 2) • Game.up] =
      Game.ofLists [(m + 1) • Game.up + Game.star, (m + 2) • Game.up] [(m + 1) • Game.up] := by
    rw [ofLists_congr (fun _ ↦ Iff.rfl) (show ∀ g,
      g ∈ [(m + 1) • (Game.up : Game.{u}), (m + 2) • Game.up] ↔
        g ∈ [(m + 2) • Game.up, (m + 1) • Game.up] by simp [or_comm])]
    exact ofLists_cons_right_of_le (List.mem_singleton.mpr rfl) hmon
  have hle : Game.ofLists [0] [(m + 1) • (Game.up : Game.{u})] ≤
      (m + 2) • Game.up + Game.star := by
    have hmem : (m + 2) • (Game.up : Game.{u}) ∈
        ([(m + 1) • Game.up + Game.star, (m + 2) • Game.up] : List Game.{u}) :=
      List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
    rw [succ_nsmul_up_add_star_eq_ofLists (m + 1), hR,
      ← ofLists_cons_left_of_le (x' := 0) hmem (nsmul_up_nonneg (m + 2))]
    exact ofLists_le_ofLists_iff.mpr
      ⟨fun g hg ↦ not_ofLists_le_of_mem_left (List.mem_singleton.mp hg ▸ List.mem_cons_self),
       fun _ hy ↦ not_le_ofLists_of_mem_right hy⟩
  refine le_antisymm hle ?_
  rw [succ_nsmul_up_add_star_eq_ofLists (m + 1), hR]
  refine ofLists_le_ofLists_iff.mpr ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · rw [succ_nsmul_up_add_star_eq_ofLists m]
      exact fun h ↦ (ofLists_le_ofLists_iff.mp h).2 (m • Game.up) List.mem_cons_self hmZ
    · rw [← ofLists_zero_nsmul_up_add_star (m + 1)]
      exact fun h ↦ (ofLists_le_ofLists_iff.mp h).2 _ (List.mem_singleton.mpr rfl) hmstZ
  · rw [List.mem_singleton.mp hg]
    exact not_le_ofLists_of_mem_right (List.mem_singleton.mpr rfl)

/-- **Siegel's Multiplicity Identity (`{0 | n • up} = (n + 1) • up + star`, `1 ≤ n`).** -/
theorem ofLists_zero_nsmul_up {n : ℕ} (hn : 1 ≤ n) :
    Game.ofLists [0] [n • (Game.up : Game.{u})] = (n + 1) • Game.up + Game.star := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  suffices ∀ k : ℕ,
      Game.ofLists [0] [(k + 1) • (Game.up : Game.{u})] = (k + 2) • Game.up + Game.star from
    this m
  intro m
  induction m with
  | zero =>
    have h0Z : (0 : Game.{u}) ≤ Game.ofLists [0] [1 • Game.up] := by
      rw [← ofLists_nil_nil]
      refine ofLists_le_ofLists_iff.mpr ⟨by simp, fun g hg ↦ ?_⟩
      rw [List.mem_singleton.mp hg, ofLists_nil_nil, one_nsmul]; exact zero_lt_up.not_ge
    have hstZ : (Game.star : Game.{u}) ≤ Game.ofLists [0] [1 • Game.up] := by
      rw [← ofLists_zero_zero]
      refine ofLists_le_ofLists_iff.mpr ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
      · rw [List.mem_singleton.mp hg]; exact not_ofLists_le_of_mem_left (List.mem_singleton.mpr rfl)
      · rw [List.mem_singleton.mp hg, ofLists_zero_zero, one_nsmul, ← upSum_one]
        exact not_upSum_le_star_of_pos le_rfl
    refine ofLists_zero_succ_nsmul_up_eq_of_bounds 0 (by simpa only [zero_nsmul] using h0Z) ?_
    rw [succ_nsmul_up_add_star_eq_ofLists 0]
    refine ofLists_le_ofLists_iff.mpr ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · rw [zero_nsmul]
        exact fun h ↦ (ofLists_le_ofLists_iff.mp
          (h.trans_eq ((zero_add Game.star).trans ofLists_zero_zero.symm))).2 0
          (List.mem_singleton.mpr rfl) (by simpa only [Nat.zero_add] using h0Z)
      · rw [Nat.zero_add, one_nsmul]
        exact fun h ↦ (ofLists_le_ofLists_iff.mp (h.trans_eq up_eq_ofLists)).2 Game.star
          (List.mem_singleton.mpr rfl) (by simpa only [one_nsmul] using hstZ)
    · rw [List.mem_singleton.mp hg, ← succ_nsmul_up_add_star_eq_ofLists 0]
      exact fun h ↦ not_zero_le_star (by simpa using add_le_add_right h (-(1 • Game.up)))
  | succ k ih =>
    refine ofLists_zero_succ_nsmul_up_eq_of_bounds (k + 1) ?_ ?_
    · rw [← ofLists_zero_nsmul_up_add_star k]
      refine ofLists_le_ofLists_iff.mpr ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
      · rw [List.mem_singleton.mp hg]; exact not_ofLists_le_of_mem_left (List.mem_singleton.mpr rfl)
      · rw [List.mem_singleton.mp hg, ofLists_zero_nsmul_up_add_star k]
        exact fun h ↦ zero_lt_up.not_ge
          (by simpa [succ_nsmul] using add_le_add_left h (-((k + 1) • Game.up)))
    · rw [← ih]
      refine ofLists_le_ofLists_iff.mpr ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
      · rw [List.mem_singleton.mp hg]; exact not_ofLists_le_of_mem_left (List.mem_singleton.mpr rfl)
      · rw [List.mem_singleton.mp hg, ih]
        exact fun h ↦ not_zero_le_star (by simpa using add_le_add_left h (-((k + 2) • Game.up)))

/-- Sharpness witness for the `1 ≤ n` hypothesis of `ofLists_zero_nsmul_up`: at `n = 0`,
`{0 | 0 • up} = star ≠ 1 • up + star`. -/
theorem ofLists_zero_zero_nsmul_up_ne :
    Game.ofLists [0] [0 • (Game.up : Game.{u})] ≠ (0 + 1) • Game.up + Game.star := by
  rw [zero_nsmul, ofLists_zero_zero, Nat.zero_add, one_nsmul]
  intro h
  have h0 : (0 : Game.{u}) = Game.up := by
    have h' := congrArg (· + Game.star) h
    simpa only [star_add_star, add_assoc, add_zero] using h'
  exact zero_lt_up.ne h0

/-- **Siegel's Dual Multiplicity Identity (`{n • down | 0} = (n + 1) • down + star`, `1 ≤ n`).** -/
theorem ofLists_nsmul_down_zero {n : ℕ} (hn : 1 ≤ n) :
    Game.ofLists [n • (Game.down : Game.{u})] [0] = (n + 1) • Game.down + Game.star := by
  have h := congrArg (- ·) (ofLists_zero_nsmul_up.{u} hn)
  simpa only [neg_ofLists, List.map_cons, List.map_nil, neg_zero, neg_nsmul_eq, neg_up,
    neg_add_rev, neg_star, add_comm (Game.star : Game.{u})] using h

/-- **Siegel's Dual Multiplicity Identity (`{n • down + star | 0} = (n + 1) • down`).** -/
theorem ofLists_nsmul_down_add_star_zero (n : ℕ) :
    Game.ofLists [n • (Game.down : Game.{u}) + Game.star] [0] = (n + 1) • Game.down := by
  have h := congrArg (- ·) (ofLists_zero_nsmul_up_add_star.{u} n)
  simpa only [neg_ofLists, List.map_cons, List.map_nil, neg_zero, neg_add_rev, neg_star,
    neg_nsmul_eq, neg_up, add_comm (Game.star : Game.{u})] using h

end SetTheory.Game
