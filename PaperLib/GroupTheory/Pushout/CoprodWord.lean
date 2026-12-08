module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.ULift
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import TauCeti.GroupTheory.Coprod.Conj

import Mathlib.Algebra.Group.Int.Defs

/-!
# Reduced Words, Factor Lengths, and Alternating Normal Forms in Free Products

This module equips the binary free product `G ∗ H` (`Monoid.Coprod G H`) of two groups with a
canonical reduced-word representation, left/right factor word lengths, alternating normal forms, and
factor non-conjugacy witnesses:

1. **Indexed free-product equivalence and reduced words**: `BoolFactor G H` lifts `G` (at `true`)
   and `H` (at `false`) to `Type (max u v)` via `ULift`, yielding a universe-polymorphic
   multiplicative isomorphism
   `Monoid.Coprod.equivCoprodI : (G ∗ H) ≃* Monoid.CoprodI (BoolFactor G H)`
   and canonical reduced words
   `Monoid.Coprod.reducedWord w : Monoid.CoprodI.Word (BoolFactor G H)`.
2. **Factor word lengths**: `Monoid.Coprod.leftWordLength` and `Monoid.Coprod.rightWordLength` count
   the `G`-letters and `H`-letters in `reducedWord w`, satisfying generator formulas, subadditivity
   under multiplication, symmetry under `Monoid.Coprod.swap`, invariance under inversion, and range
   characterizations (`leftWordLength w = 0 ↔ w ∈ inr.range`,
   `rightWordLength w = 0 ↔ w ∈ inl.range`).
3. **Alternating normal forms**: `Monoid.Coprod.evalAltRight` evaluates
   $b_1 g_1 b_2 g_2 \cdots g_n b_{n+1}$ from `(b₁ : H)` and `[(g₁, b₂), ..., (gₙ, b_{n+1})]`
   (with symmetric `Monoid.Coprod.evalAltLeft`), achieving exactness of `leftWordLength` on reduced
   alternating sequences, existence, and uniqueness of alternating normal forms.
4. **Conjugacy non-overlap and witnesses**: `Monoid.Coprod.not_isConj_inl_inr` (via `TauCeti`'s
   factor conjugacy characterizations), together with concrete nontrivial witnesses on
   `Multiplicative ℤ ∗ Equiv.Perm (Fin 3)`.

## Main declarations

- `Monoid.Coprod.BoolFactor`, `Monoid.Coprod.instGroupBoolFactor`,
  `Monoid.Coprod.equivCoprodI`, `Monoid.Coprod.reducedWord`, `Monoid.Coprod.prod_reducedWord`:
  universe-polymorphic equivalence between `G ∗ H` and `Monoid.CoprodI (BoolFactor G H)` and
  canonical reduced words
- `Monoid.Coprod.leftWordLength`, `Monoid.Coprod.rightWordLength`,
  `Monoid.Coprod.leftWordLength_mul_le`, `Monoid.Coprod.rightWordLength_mul_le`,
  `Monoid.Coprod.leftWordLength_inv`, `Monoid.Coprod.rightWordLength_inv`,
  `Monoid.Coprod.leftWordLength_eq_zero_iff`, `Monoid.Coprod.rightWordLength_eq_zero_iff`:
  left and right factor word lengths, triangle inequalities, inversion invariance, and factor-range
  characterizations
- `Monoid.Coprod.evalAltRight`, `Monoid.Coprod.evalAltLeft`,
  `Monoid.Coprod.leftWordLength_evalAltRight_le`, `Monoid.Coprod.leftWordLength_evalAltRight`,
  `Monoid.Coprod.exists_evalAltRight`, `Monoid.Coprod.eq_of_evalAltRight_eq`,
  `Monoid.Coprod.rightWordLength_evalAltLeft_le`, `Monoid.Coprod.rightWordLength_evalAltLeft`,
  `Monoid.Coprod.exists_evalAltLeft`: alternating normal form evaluation, length exactness,
  existence, and uniqueness
- `Monoid.Coprod.not_isConj_inl_inr`: non-conjugacy between nontrivial elements of distinct factors
-/

@[expose] public section

open scoped Monoid.Coprod

namespace Monoid.Coprod

universe u v

section EquivCoprodI

/-- `Bool`-indexed group family lifting `G : Type u` at `true` and `H : Type v` at `false` into
the common universe `max u v` via `ULift`. -/
abbrev BoolFactor (G : Type u) (H : Type v) : Bool → Type (max u v)
  | true => ULift.{v, u} G
  | false => ULift.{u, v} H

/-- `Group` instance on `BoolFactor G H b` inherited from `ULift.group`. -/
instance instGroupBoolFactor {G : Type u} {H : Type v} [Group G] [Group H] :
    ∀ b : Bool, Group (BoolFactor G H b)
  | true => inferInstanceAs (Group (ULift.{v, u} G))
  | false => inferInstanceAs (Group (ULift.{u, v} H))

/-- Unfolding of `BoolFactor` at `true`. -/
lemma boolFactor_true (G : Type u) (H : Type v) :
    BoolFactor G H true = ULift.{v, u} G :=
  rfl

/-- Unfolding of `BoolFactor` at `false`. -/
lemma boolFactor_false (G : Type u) (H : Type v) :
    BoolFactor G H false = ULift.{u, v} H :=
  rfl

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Canonical group isomorphism between the binary free product `G ∗ H` and the `Bool`-indexed
free product `Monoid.CoprodI (BoolFactor G H)`. -/
def equivCoprodI : (G ∗ H) ≃* Monoid.CoprodI (BoolFactor G H) :=
  MonoidHom.toMulEquiv
    (lift
      { toFun := fun g ↦ Monoid.CoprodI.of (i := true) ⟨g⟩
        map_one' := Monoid.CoprodI.of.map_one
        map_mul' := fun _ _ ↦ Monoid.CoprodI.of.map_mul _ _ }
      { toFun := fun h ↦ Monoid.CoprodI.of (i := false) ⟨h⟩
        map_one' := Monoid.CoprodI.of.map_one
        map_mul' := fun _ _ ↦ Monoid.CoprodI.of.map_mul _ _ })
    (Monoid.CoprodI.lift fun b ↦ match b with
      | true => inl.comp (MulEquiv.ulift : ULift.{v, u} G ≃* G).toMonoidHom
      | false => inr.comp (MulEquiv.ulift : ULift.{u, v} H ≃* H).toMonoidHom)
    (by ext x <;> rfl)
    (by ext b x; cases b <;> rfl)

/-- Evaluation of `Monoid.Coprod.equivCoprodI` on a left factor element `inl g`. -/
@[simp, grind =]
theorem equivCoprodI_inl (g : G) :
    equivCoprodI (inl g : G ∗ H) = Monoid.CoprodI.of (i := true) ⟨g⟩ :=
  rfl

/-- Evaluation of `Monoid.Coprod.equivCoprodI` on a right factor element `inr h`. -/
@[simp, grind =]
theorem equivCoprodI_inr (h : H) :
    equivCoprodI (inr h : G ∗ H) = Monoid.CoprodI.of (i := false) ⟨h⟩ :=
  rfl

/-- Evaluation of `(Monoid.Coprod.equivCoprodI).symm` on a `true`-indexed generator. -/
@[grind =]
theorem equivCoprodI_symm_of_true (g : ULift.{v, u} G) :
    (equivCoprodI (G := G) (H := H)).symm (Monoid.CoprodI.of (i := true) g) = inl g.down :=
  rfl

/-- Evaluation of `(Monoid.Coprod.equivCoprodI).symm` on a `false`-indexed generator. -/
@[grind =]
theorem equivCoprodI_symm_of_false (h : ULift.{u, v} H) :
    (equivCoprodI (G := G) (H := H)).symm (Monoid.CoprodI.of (i := false) h) = inr h.down :=
  rfl

/-- Canonical reduced word in `Monoid.CoprodI.Word (BoolFactor G H)` representing `w : G ∗ H`. -/
noncomputable def reducedWord (w : G ∗ H) : Monoid.CoprodI.Word (BoolFactor G H) := by
  classical exact (equivCoprodI w) • .empty

private lemma word_prod_injective {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] :
    Function.Injective (Monoid.CoprodI.Word.prod (M := M)) := by
  classical
  intro w₁ w₂ h
  have h1 : Monoid.CoprodI.Word.equiv (w₁.prod) = w₁ :=
    Monoid.CoprodI.Word.equiv.right_inv w₁
  have h2 : Monoid.CoprodI.Word.equiv (w₂.prod) = w₂ :=
    Monoid.CoprodI.Word.equiv.right_inv w₂
  rw [← h1, ← h2, h]

/-- Multiplying the letters of `reducedWord w` in `Monoid.CoprodI (BoolFactor G H)` recovers
`equivCoprodI w`. -/
@[simp, grind =]
theorem prod_reducedWord (w : G ∗ H) : (reducedWord w).prod = equivCoprodI w := by
  classical
  change ((equivCoprodI w) • (Monoid.CoprodI.Word.empty :
    Monoid.CoprodI.Word (BoolFactor G H))).prod = equivCoprodI w
  rw [Monoid.CoprodI.Word.prod_smul, Monoid.CoprodI.Word.prod_empty, mul_one]

/-- Any reduced word `wd` whose product equals `equivCoprodI w` is `reducedWord w`. -/
theorem reducedWord_eq_of_prod_eq {w : G ∗ H}
    {wd : Monoid.CoprodI.Word (BoolFactor G H)} (h : wd.prod = equivCoprodI w) :
    reducedWord w = wd :=
  word_prod_injective ((prod_reducedWord w).trans h.symm)

/-- `reducedWord` is injective on `G ∗ H`. -/
theorem reducedWord_injective : Function.Injective (reducedWord (G := G) (H := H)) := by
  intro u v h
  apply equivCoprodI.injective
  rw [← prod_reducedWord u, ← prod_reducedWord v, h]

/-- Two elements of `G ∗ H` are equal if and only if they have the same `reducedWord`. -/
@[simp, grind =]
theorem reducedWord_eq_iff {u v : G ∗ H} : reducedWord u = reducedWord v ↔ u = v :=
  reducedWord_injective.eq_iff

/-- The canonical reduced word of `1 : G ∗ H` is the empty word. -/
@[simp, grind =]
theorem reducedWord_one : reducedWord (1 : G ∗ H) = .empty :=
  reducedWord_eq_of_prod_eq (by simp)

/-- An element of `G ∗ H` has empty `reducedWord` if and only if it equals `1`. -/
@[simp]
theorem reducedWord_eq_empty_iff {w : G ∗ H} : reducedWord w = .empty ↔ w = 1 := by
  rw [← reducedWord_one, reducedWord_eq_iff]

/-- Reduced word of a nontrivial left-factor element `inl g`. -/
theorem reducedWord_inl_of_ne {g : G} (hg : g ≠ 1) :
    reducedWord (inl g : G ∗ H) =
      Monoid.CoprodI.Word.cons (i := true) ⟨g⟩ .empty
        (by simp [Monoid.CoprodI.Word.fstIdx])
        (fun h ↦ hg (congrArg ULift.down h)) := by
  apply reducedWord_eq_of_prod_eq
  rw [Monoid.CoprodI.Word.prod_cons, Monoid.CoprodI.Word.prod_empty, mul_one, equivCoprodI_inl]

/-- Reduced word of a nontrivial right-factor element `inr h`. -/
theorem reducedWord_inr_of_ne {h : H} (hh : h ≠ 1) :
    reducedWord (inr h : G ∗ H) =
      Monoid.CoprodI.Word.cons (i := false) ⟨h⟩ .empty
        (by simp [Monoid.CoprodI.Word.fstIdx])
        (fun h' ↦ hh (congrArg ULift.down h')) := by
  apply reducedWord_eq_of_prod_eq
  rw [Monoid.CoprodI.Word.prod_cons, Monoid.CoprodI.Word.prod_empty, mul_one, equivCoprodI_inr]

/-- Reduced word of an arbitrary left-factor element `inl g`. -/
theorem reducedWord_inl [DecidableEq G] (g : G) :
    reducedWord (inl g : G ∗ H) =
      if hg : g = 1 then .empty
      else Monoid.CoprodI.Word.cons (i := true) ⟨g⟩ .empty
        (by simp [Monoid.CoprodI.Word.fstIdx])
        (fun h ↦ hg (congrArg ULift.down h)) := by
  split_ifs with hg
  · simp [hg]
  · exact reducedWord_inl_of_ne hg

/-- Reduced word of an arbitrary right-factor element `inr h`. -/
theorem reducedWord_inr [DecidableEq H] (h : H) :
    reducedWord (inr h : G ∗ H) =
      if hh : h = 1 then .empty
      else Monoid.CoprodI.Word.cons (i := false) ⟨h⟩ .empty
        (by simp [Monoid.CoprodI.Word.fstIdx])
        (fun h' ↦ hh (congrArg ULift.down h')) := by
  split_ifs with hh
  · simp [hh]
  · exact reducedWord_inr_of_ne hh

end EquivCoprodI

section WordLength

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Number of nontrivial `G`-letters in the canonical reduced word of `w : G ∗ H`. -/
noncomputable def leftWordLength (w : G ∗ H) : ℕ :=
  ((reducedWord w).toList.filter (fun p ↦ p.1 == true)).length

/-- Number of nontrivial `H`-letters in the canonical reduced word of `w : G ∗ H`. -/
noncomputable def rightWordLength (w : G ∗ H) : ℕ :=
  ((reducedWord w).toList.filter (fun p ↦ p.1 == false)).length

/-- Definitional unfolding of `Monoid.Coprod.leftWordLength`. -/
lemma leftWordLength_def (w : G ∗ H) :
    leftWordLength w = ((reducedWord w).toList.filter (fun p ↦ p.1 == true)).length :=
  rfl

/-- Definitional unfolding of `Monoid.Coprod.rightWordLength`. -/
lemma rightWordLength_def (w : G ∗ H) :
    rightWordLength w = ((reducedWord w).toList.filter (fun p ↦ p.1 == false)).length :=
  rfl

/-- The identity element `1 : G ∗ H` has left factor word length `0`. -/
@[simp, grind =]
theorem leftWordLength_one : leftWordLength (1 : G ∗ H) = 0 := by
  simp [leftWordLength_def]

/-- The identity element `1 : G ∗ H` has right factor word length `0`. -/
@[simp, grind =]
theorem rightWordLength_one : rightWordLength (1 : G ∗ H) = 0 := by
  simp [rightWordLength_def]

/-- Left factor word length of a nontrivial left generator `inl g` equals `1`. -/
theorem leftWordLength_inl_of_ne {g : G} (hg : g ≠ 1) :
    leftWordLength (inl g : G ∗ H) = 1 := by
  simp [leftWordLength_def, reducedWord_inl_of_ne hg]

/-- Left factor word length of `inl g` equals `0` if `g = 1` and `1` otherwise. -/
@[simp]
theorem leftWordLength_inl [DecidableEq G] (g : G) :
    leftWordLength (inl g : G ∗ H) = if g = 1 then 0 else 1 := by
  split_ifs with hg
  · simp [hg]
  · exact leftWordLength_inl_of_ne hg

/-- Every right-factor element `inr h` has left factor word length `0`. -/
@[simp, grind =]
theorem leftWordLength_inr (h : H) : leftWordLength (inr h : G ∗ H) = 0 := by
  by_cases hh : h = 1
  · simp [hh]
  · simp [leftWordLength_def, reducedWord_inr_of_ne hh]

/-- Right factor word length of a nontrivial right generator `inr h` equals `1`. -/
theorem rightWordLength_inr_of_ne {h : H} (hh : h ≠ 1) :
    rightWordLength (inr h : G ∗ H) = 1 := by
  simp [rightWordLength_def, reducedWord_inr_of_ne hh]

/-- Right factor word length of `inr h` equals `0` if `h = 1` and `1` otherwise. -/
@[simp]
theorem rightWordLength_inr [DecidableEq H] (h : H) :
    rightWordLength (inr h : G ∗ H) = if h = 1 then 0 else 1 := by
  split_ifs with hh
  · simp [hh]
  · exact rightWordLength_inr_of_ne hh

/-- Every left-factor element `inl g` has right factor word length `0`. -/
@[simp, grind =]
theorem rightWordLength_inl (g : G) : rightWordLength (inl g : G ∗ H) = 0 := by
  by_cases hg : g = 1
  · simp [hg]
  · simp [rightWordLength_def, reducedWord_inl_of_ne hg]

private lemma filter_length_rcons_le {ι : Type*} [DecidableEq ι]
    {M : ι → Type*} [∀ i, Monoid (M i)] [∀ i, DecidableEq (M i)]
    (i b : ι) (p : Monoid.CoprodI.Word.Pair M i) (x : M i) :
    ((Monoid.CoprodI.Word.rcons { p with head := x }).toList.filter (fun q ↦ q.1 == b)).length ≤
      (if i == b then 1 else 0) +
        ((Monoid.CoprodI.Word.rcons p).toList.filter (fun q ↦ q.1 == b)).length := by
  rcases p with ⟨h, tl, hfst⟩
  by_cases hh : h = 1 <;> by_cases hx : x = 1
  · simp [Monoid.CoprodI.Word.rcons, hh, hx]
  · simp only [Monoid.CoprodI.Word.rcons, hh, hx, ↓reduceDIte,
      Monoid.CoprodI.Word.cons_toList, List.filter_cons]
    split_ifs <;> simp [List.length_cons]; omega
  · simp only [Monoid.CoprodI.Word.rcons, hh, hx, ↓reduceDIte,
      Monoid.CoprodI.Word.cons_toList, List.filter_cons]
    split_ifs <;> simp [List.length_cons]; omega
  · simp only [Monoid.CoprodI.Word.rcons, hh, hx, ↓reduceDIte,
      Monoid.CoprodI.Word.cons_toList, List.filter_cons]
    split_ifs <;> simp [List.length_cons]

private lemma filter_length_of_smul_le {ι : Type*} [DecidableEq ι]
    {M : ι → Type*} [∀ i, Monoid (M i)] [∀ i, DecidableEq (M i)]
    (i b : ι) (m : M i) (w : Monoid.CoprodI.Word M) :
    ((Monoid.CoprodI.of m • w).toList.filter (fun p ↦ p.1 == b)).length ≤
      (if i == b then 1 else 0) + (w.toList.filter (fun p ↦ p.1 == b)).length := by
  have hw : Monoid.CoprodI.Word.rcons (Monoid.CoprodI.Word.equivPair i w) = w :=
    (Monoid.CoprodI.Word.equivPair i).symm_apply_apply w
  rw [Monoid.CoprodI.Word.of_smul_def]
  have hle := filter_length_rcons_le i b (Monoid.CoprodI.Word.equivPair i w)
    (m * (Monoid.CoprodI.Word.equivPair i w).head)
  rwa [hw] at hle

private lemma filter_length_prod_smul_le {ι : Type*} [DecidableEq ι]
    {M : ι → Type*} [∀ i, Monoid (M i)] [∀ i, DecidableEq (M i)]
    (b : ι) (w₁ w₂ : Monoid.CoprodI.Word M) :
    ((w₁.prod • w₂).toList.filter (fun p ↦ p.1 == b)).length ≤
      (w₁.toList.filter (fun p ↦ p.1 == b)).length +
        (w₂.toList.filter (fun p ↦ p.1 == b)).length := by
  induction w₁ using Monoid.CoprodI.Word.consRecOn with
  | empty => simp
  | cons i m w h1 h2 ih =>
    rw [Monoid.CoprodI.Word.prod_cons, mul_smul]
    have hstep := filter_length_of_smul_le i b m (w.prod • w₂)
    simp only [Monoid.CoprodI.Word.cons_toList, List.filter_cons]
    split_ifs with hb
    · simp only [hb, ↓reduceIte, List.length_cons] at hstep ⊢
      omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstep
      omega

private lemma filter_length_mul_le (b : Bool) (u v : G ∗ H) :
    ((reducedWord (u * v)).toList.filter (fun p ↦ p.1 == b)).length ≤
      ((reducedWord u).toList.filter (fun p ↦ p.1 == b)).length +
        ((reducedWord v).toList.filter (fun p ↦ p.1 == b)).length := by
  classical
  have hprod : ((reducedWord u).prod • (reducedWord v)).prod = equivCoprodI (u * v) := by
    rw [Monoid.CoprodI.Word.prod_smul, prod_reducedWord, prod_reducedWord, map_mul]
  rw [reducedWord_eq_of_prod_eq hprod]
  exact filter_length_prod_smul_le b (reducedWord u) (reducedWord v)

/-- Subadditivity (triangle inequality) of `leftWordLength` under multiplication in `G ∗ H`. -/
theorem leftWordLength_mul_le (u v : G ∗ H) :
    leftWordLength (u * v) ≤ leftWordLength u + leftWordLength v :=
  filter_length_mul_le true u v

/-- Subadditivity (triangle inequality) of `rightWordLength` under multiplication in `G ∗ H`. -/
theorem rightWordLength_mul_le (u v : G ∗ H) :
    rightWordLength (u * v) ≤ rightWordLength u + rightWordLength v :=
  filter_length_mul_le false u v

private def swapLetter :
    (Σ b : Bool, BoolFactor G H b) → (Σ b : Bool, BoolFactor H G b)
  | ⟨true, x⟩ => ⟨false, x⟩
  | ⟨false, x⟩ => ⟨true, x⟩

omit [Group G] [Group H] in
private lemma swapLetter_fst (p : Σ b : Bool, BoolFactor G H b) :
    (swapLetter p).1 = !p.1 := by
  rcases p with ⟨_ | _, _⟩ <;> rfl

omit [Group G] [Group H] in
private lemma list_isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {l : List α}, l.IsChain R → (l.map f).IsChain S
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨hf a b h.1, list_isChain_map f hf h.2⟩

private def swapWord (w : Monoid.CoprodI.Word (BoolFactor G H)) :
    Monoid.CoprodI.Word (BoolFactor H G) where
  toList := w.toList.map swapLetter
  ne_one := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨⟨b, x⟩, hx, rfl⟩
    cases b <;> exact w.ne_one _ hx
  chain_ne := by
    refine list_isChain_map swapLetter ?_ w.chain_ne
    intro a b hab
    rw [swapLetter_fst, swapLetter_fst]
    exact fun h ↦ hab (by cases a.1 <;> cases b.1 <;> simp_all)

private def swapCoprodI :
    Monoid.CoprodI (BoolFactor G H) →* Monoid.CoprodI (BoolFactor H G) :=
  Monoid.CoprodI.lift fun b ↦ match b with
    | true => (Monoid.CoprodI.of (i := false) : BoolFactor H G false →* _)
    | false => (Monoid.CoprodI.of (i := true) : BoolFactor H G true →* _)

private lemma swapCoprodI_equivCoprodI (u : G ∗ H) :
    swapCoprodI (equivCoprodI u) = equivCoprodI (swap G H u) := by
  induction u using Monoid.Coprod.induction_on with
  | inl g => simp [swapCoprodI]
  | inr h => simp [swapCoprodI]
  | mul x y hx hy => simp only [map_mul, hx, hy]

private lemma swapWord_prod_list (l : List (Σ b : Bool, BoolFactor G H b)) :
    ((l.map swapLetter).map fun p ↦ Monoid.CoprodI.of p.snd).prod =
      swapCoprodI (l.map fun p ↦ Monoid.CoprodI.of p.snd).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    congr 1
    rcases a with ⟨b, x⟩
    cases b <;> rfl

private lemma swapWord_prod (w : Monoid.CoprodI.Word (BoolFactor G H)) :
    (swapWord w).prod = swapCoprodI w.prod :=
  swapWord_prod_list w.toList

private lemma reducedWord_swap (u : G ∗ H) :
    reducedWord (swap G H u) = swapWord (reducedWord u) := by
  apply reducedWord_eq_of_prod_eq
  rw [swapWord_prod, prod_reducedWord, swapCoprodI_equivCoprodI]

private lemma filter_swapWord (w : Monoid.CoprodI.Word (BoolFactor G H)) (b : Bool) :
    ((swapWord w).toList.filter (fun p ↦ p.1 == b)).length =
      (w.toList.filter (fun p ↦ p.1 == !b)).length := by
  have hcomp : ((fun p : Σ i : Bool, BoolFactor H G i ↦ p.1 == b) ∘ swapLetter) =
      fun p : Σ i : Bool, BoolFactor G H i ↦ p.1 == !b := by
    ext p
    rcases p with ⟨_ | _, _⟩ <;> cases b <;> rfl
  simp only [swapWord, List.filter_map, List.length_map, hcomp]

/-- Swapping factors exchanges `leftWordLength` and `rightWordLength`:
`leftWordLength (swap G H u) = rightWordLength u`. -/
@[simp]
theorem leftWordLength_swap (u : G ∗ H) :
    leftWordLength (swap G H u) = rightWordLength u := by
  rw [leftWordLength_def, reducedWord_swap, filter_swapWord, rightWordLength_def]; rfl

/-- Swapping factors exchanges `rightWordLength` and `leftWordLength`:
`rightWordLength (swap G H u) = leftWordLength u`. -/
@[simp]
theorem rightWordLength_swap (u : G ∗ H) :
    rightWordLength (swap G H u) = leftWordLength u := by
  rw [rightWordLength_def, reducedWord_swap, filter_swapWord, leftWordLength_def]; rfl

private lemma eq_of_filter_true_eq_zero {w : Monoid.CoprodI.Word (BoolFactor G H)}
    (hfilter : (w.toList.filter (fun p ↦ p.1 == true)).length = 0) :
    w.prod ∈ (Monoid.CoprodI.of (i := false) : BoolFactor G H false →* _).range := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hfilter
  have hf : ∀ x ∈ w.toList, ¬(x.1 == true) = true := hfilter
  have hchain := w.chain_ne
  cases hl : w.toList with
  | nil => exact ⟨1, by simp [Monoid.CoprodI.Word.prod, hl]⟩
  | cons a l' =>
    cases l' with
    | nil =>
      rcases a with ⟨_ | _, x⟩
      · exact ⟨x, by simp [Monoid.CoprodI.Word.prod, hl]⟩
      · exact absurd (by simp : (⟨true, x⟩ : Σ b, BoolFactor G H b).1 == true)
          (hf _ (hl ▸ List.mem_cons_self))
    | cons b l'' =>
      rw [hl, List.isChain_cons_cons] at hchain
      have ha : a.1 = false := by
        cases h1 : a.1
        · rfl
        · exact absurd (by simp [h1]) (hf a (hl ▸ List.mem_cons_self))
      have hb : b.1 = false := by
        cases h1 : b.1
        · rfl
        · exact absurd (by simp [h1]) (hf b (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      exact absurd (ha.trans hb.symm) hchain.1

/-- An element `w : G ∗ H` has `leftWordLength w = 0` if and only if it belongs to the range of
`inr : H →* G ∗ H`. -/
@[simp, grind =]
theorem leftWordLength_eq_zero_iff {w : G ∗ H} :
    leftWordLength w = 0 ↔ w ∈ (inr : H →* G ∗ H).range := by
  constructor
  · intro hw
    obtain ⟨x, hx⟩ := eq_of_filter_true_eq_zero hw
    refine ⟨x.down, ?_⟩
    apply equivCoprodI.injective
    rw [equivCoprodI_inr, ← prod_reducedWord, ← hx]
  · rintro ⟨x, rfl⟩
    exact leftWordLength_inr x

/-- An element `w : G ∗ H` has `rightWordLength w = 0` if and only if it belongs to the range of
`inl : G →* G ∗ H`. -/
@[simp, grind =]
theorem rightWordLength_eq_zero_iff {w : G ∗ H} :
    rightWordLength w = 0 ↔ w ∈ (inl : G →* G ∗ H).range := by
  rw [← leftWordLength_swap, leftWordLength_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    apply swap_injective (M := G) (N := H)
    rw [swap_inl, hg]
  · rintro ⟨g, rfl⟩
    exact ⟨g, swap_inl g⟩

/-- Any element `w : G ∗ H` with positive `leftWordLength` is not `1`. -/
theorem ne_one_of_leftWordLength_pos {w : G ∗ H} (hw : 0 < leftWordLength w) : w ≠ 1 := by
  rintro rfl
  simp at hw

/-- Any element `w : G ∗ H` with positive `rightWordLength` is not `1`. -/
theorem ne_one_of_rightWordLength_pos {w : G ∗ H} (hw : 0 < rightWordLength w) : w ≠ 1 := by
  rintro rfl
  simp at hw

end WordLength

section AlternatingNormalForm

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Evaluate an alternating word $b_1 g_1 b_2 g_2 \cdots g_n b_{n+1}$ in `G ∗ H` from the initial
right-factor element $b_1 : H$ and list of pairs `[(g₁, b₂), ..., (gₙ, b_{n+1})]`. -/
def evalAltRight (bFirst : H) (pairs : List (G × H)) : G ∗ H :=
  inr bFirst * (pairs.map fun p ↦ inl p.1 * inr p.2).prod

/-- Definitional unfolding of `Monoid.Coprod.evalAltRight`. -/
lemma evalAltRight_def (bFirst : H) (pairs : List (G × H)) :
    evalAltRight bFirst pairs = inr bFirst * (pairs.map fun p ↦ inl p.1 * inr p.2).prod :=
  rfl

/-- Evaluating an empty alternating sequence recovers `inr bFirst`. -/
@[simp, grind =]
theorem evalAltRight_nil (bFirst : H) :
    evalAltRight bFirst ([] : List (G × H)) = inr bFirst := by
  simp [evalAltRight_def]

/-- Cons evaluation law for `Monoid.Coprod.evalAltRight`. -/
theorem evalAltRight_cons (b₁ : H) (g : G) (b₂ : H) (pairs : List (G × H)) :
    evalAltRight b₁ ((g, b₂) :: pairs) = inr b₁ * inl g * evalAltRight b₂ pairs := by
  simp only [evalAltRight_def, List.map_cons, List.prod_cons, mul_assoc]

/-- Append evaluation law for `Monoid.Coprod.evalAltRight`. -/
theorem evalAltRight_append (b₁ : H) (l₁ l₂ : List (G × H)) :
    evalAltRight b₁ (l₁ ++ l₂) = evalAltRight b₁ l₁ * evalAltRight 1 l₂ := by
  simp only [evalAltRight_def, List.map_append, List.prod_append, map_one, one_mul, mul_assoc]

/-- Evaluate an alternating word $g_1 b_1 g_2 b_2 \cdots b_n g_{n+1}$ in `G ∗ H` from the initial
left-factor element $g_1 : G$ and list of pairs `[(b₁, g₂), ..., (bₙ, g_{n+1})]`. -/
def evalAltLeft (aFirst : G) (pairs : List (H × G)) : G ∗ H :=
  inl aFirst * (pairs.map fun p ↦ inr p.1 * inl p.2).prod

/-- Definitional unfolding of `Monoid.Coprod.evalAltLeft`. -/
lemma evalAltLeft_def (aFirst : G) (pairs : List (H × G)) :
    evalAltLeft aFirst pairs = inl aFirst * (pairs.map fun p ↦ inr p.1 * inl p.2).prod :=
  rfl

/-- Evaluating an empty left-first alternating sequence recovers `inl aFirst`. -/
@[simp, grind =]
theorem evalAltLeft_nil (aFirst : G) :
    evalAltLeft aFirst ([] : List (H × G)) = inl aFirst := by
  simp [evalAltLeft_def]

/-- Cons evaluation law for `Monoid.Coprod.evalAltLeft`. -/
theorem evalAltLeft_cons (a₁ : G) (h : H) (a₂ : G) (pairs : List (H × G)) :
    evalAltLeft a₁ ((h, a₂) :: pairs) = inl a₁ * inr h * evalAltLeft a₂ pairs := by
  simp only [evalAltLeft_def, List.map_cons, List.prod_cons, mul_assoc]

/-- Append evaluation law for `Monoid.Coprod.evalAltLeft`. -/
theorem evalAltLeft_append (a₁ : G) (l₁ l₂ : List (H × G)) :
    evalAltLeft a₁ (l₁ ++ l₂) = evalAltLeft a₁ l₁ * evalAltLeft 1 l₂ := by
  simp only [evalAltLeft_def, List.map_append, List.prod_append, map_one, one_mul, mul_assoc]

/-- `swap` sends `evalAltLeft aFirst pairs` in `G ∗ H` to `evalAltRight aFirst pairs` in `H ∗ G`. -/
@[simp]
theorem swap_evalAltLeft (aFirst : G) (pairs : List (H × G)) :
    swap G H (evalAltLeft aFirst pairs) = evalAltRight aFirst pairs := by
  simp [evalAltLeft_def, evalAltRight_def, map_list_prod, Function.comp_def]

/-- `swap` sends `evalAltRight bFirst pairs` in `G ∗ H` to `evalAltLeft bFirst pairs` in `H ∗ G`. -/
@[simp]
theorem swap_evalAltRight (bFirst : H) (pairs : List (G × H)) :
    swap G H (evalAltRight bFirst pairs) = evalAltLeft bFirst pairs := by
  simp [evalAltRight_def, evalAltLeft_def, map_list_prod, Function.comp_def]

/-- Upper bound: `leftWordLength (evalAltRight bFirst pairs) ≤ pairs.length`. -/
theorem leftWordLength_evalAltRight_le (bFirst : H) (pairs : List (G × H)) :
    leftWordLength (evalAltRight bFirst pairs) ≤ pairs.length := by
  induction pairs generalizing bFirst with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨g, b₂⟩
    rw [evalAltRight_cons]
    have h1 := leftWordLength_mul_le (inr bFirst * inl g) (evalAltRight b₂ ps)
    have h2 := leftWordLength_mul_le (inr bFirst) (inl g : G ∗ H)
    have h3 : leftWordLength (inl g : G ∗ H) ≤ 1 := by
      classical
      rw [leftWordLength_inl]
      split_ifs <;> omega
    have h4 := ih b₂
    rw [leftWordLength_inr] at h2
    simp only [List.length_cons]
    omega

/-- Upper bound: `rightWordLength (evalAltLeft aFirst pairs) ≤ pairs.length`. -/
theorem rightWordLength_evalAltLeft_le (aFirst : G) (pairs : List (H × G)) :
    rightWordLength (evalAltLeft aFirst pairs) ≤ pairs.length := by
  rw [← leftWordLength_swap, swap_evalAltLeft]
  exact leftWordLength_evalAltRight_le aFirst pairs

private noncomputable def altTailList :
    List (G × H) → List (Σ b : Bool, BoolFactor G H b)
  | [] => []
  | [(g, b)] => by
    classical exact if b = 1 then [⟨true, ⟨g⟩⟩] else [⟨true, ⟨g⟩⟩, ⟨false, ⟨b⟩⟩]
  | (g, b) :: p :: ps => ⟨true, ⟨g⟩⟩ :: ⟨false, ⟨b⟩⟩ :: altTailList (p :: ps)

private noncomputable def altWordList (bFirst : H) (pairs : List (G × H)) :
    List (Σ b : Bool, BoolFactor G H b) := by
  classical exact if bFirst = 1 then altTailList pairs else ⟨false, ⟨bFirst⟩⟩ :: altTailList pairs

private lemma altTailList_ne_one (pairs : List (G × H))
    (hG : ∀ p ∈ pairs, p.1 ≠ 1) (hH : ∀ p ∈ pairs.dropLast, p.2 ≠ 1) :
    ∀ x ∈ altTailList pairs, x.2 ≠ 1 := by
  match pairs with
  | [] => intro x hx; simp [altTailList] at hx
  | [(g, b)] =>
    intro x hx
    classical
    dsimp [altTailList] at hx
    split_ifs at hx with hb
    · simp only [List.mem_singleton] at hx; rw [hx]
      exact fun h ↦ hG (g, b) List.mem_cons_self (congrArg ULift.down h)
    · simp only [List.mem_cons] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact fun h ↦ hG (g, b) List.mem_cons_self (congrArg ULift.down h)
      · rw [hx]; exact fun h ↦ hb (congrArg ULift.down h)
      · cases hx
  | (g, b) :: p :: ps =>
    intro x hx
    dsimp [altTailList] at hx
    simp only [List.mem_cons] at hx
    rcases hx with hx | hx | hx
    · rw [hx]; exact fun h ↦ hG (g, b) List.mem_cons_self (congrArg ULift.down h)
    · rw [hx]; exact fun h ↦ hH (g, b) (by simp [List.dropLast_cons_of_ne_nil])
        (congrArg ULift.down h)
    · refine altTailList_ne_one (p :: ps) (fun q hq ↦ hG q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hH q (by
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil p ps)]
          exact List.mem_cons_of_mem _ hq)) x hx

omit [Group G] in
private lemma altTailList_chain_and_head (pairs : List (G × H)) :
    (altTailList pairs).IsChain (fun a b ↦ a.1 ≠ b.1) ∧
      ∀ x ∈ (altTailList pairs).head?, x.1 = true := by
  match pairs with
  | [] => simp [altTailList]
  | [(g, b)] =>
    classical
    dsimp [altTailList]
    split_ifs <;> simp
  | (g, b) :: p :: ps =>
    have ih := altTailList_chain_and_head (p :: ps)
    dsimp [altTailList]
    refine ⟨?_, by simp⟩
    exact ih.1.cons (fun z hz ↦ by simp [ih.2 z hz]) |>.cons (by simp)

private lemma altTailList_prod (pairs : List (G × H)) :
    ((altTailList pairs).map fun l ↦ Monoid.CoprodI.of l.snd).prod =
      equivCoprodI (evalAltRight (1 : H) pairs) := by
  match pairs with
  | [] => simp [altTailList]
  | [(g, b)] =>
    classical
    dsimp [altTailList]
    split_ifs with hb
    · simp [evalAltRight_def, hb]
    · simp [evalAltRight_def]
  | (g, b) :: p :: ps =>
    have ih := altTailList_prod (p :: ps)
    dsimp [altTailList]
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih]
    simp [evalAltRight_def, mul_assoc]

omit [Group G] in
private lemma altTailList_filter_true_length (pairs : List (G × H)) :
    ((altTailList pairs).filter (fun p ↦ p.1 == true)).length = pairs.length := by
  match pairs with
  | [] => simp [altTailList]
  | [(g, b)] =>
    classical
    dsimp [altTailList]
    split_ifs <;> simp
  | (g, b) :: p :: ps =>
    have ih := altTailList_filter_true_length (p :: ps)
    dsimp [altTailList]
    rw [List.filter_cons, List.filter_cons]
    simp only [beq_self_eq_true, ↓reduceIte, Bool.false_beq, List.length_cons]
    rw [ite_eq_right_iff.mpr (by intro h; cases h)]
    change (List.filter (fun p ↦ p.1 == true) (altTailList (p :: ps))).length + 1 =
      (p :: ps).length + 1
    rw [ih]

private noncomputable def altWord (bFirst : H) (pairs : List (G × H))
    (hG : ∀ p ∈ pairs, p.1 ≠ 1) (hH : ∀ p ∈ pairs.dropLast, p.2 ≠ 1) :
    Monoid.CoprodI.Word (BoolFactor G H) where
  toList := altWordList bFirst pairs
  ne_one := by
    classical
    intro l hl
    dsimp [altWordList] at hl
    split_ifs at hl with hb
    · exact altTailList_ne_one pairs hG hH l hl
    · simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact fun h ↦ hb (congrArg ULift.down h)
      · exact altTailList_ne_one pairs hG hH l hl
  chain_ne := by
    classical
    dsimp [altWordList]
    have htc := altTailList_chain_and_head pairs
    split_ifs with hb
    · exact htc.1
    · exact htc.1.cons fun x hx ↦ by simp [htc.2 x hx]

private lemma altWord_prod (bFirst : H) (pairs : List (G × H))
    (hG : ∀ p ∈ pairs, p.1 ≠ 1) (hH : ∀ p ∈ pairs.dropLast, p.2 ≠ 1) :
    (altWord bFirst pairs hG hH).prod = equivCoprodI (evalAltRight bFirst pairs) := by
  classical
  dsimp [altWord, Monoid.CoprodI.Word.prod, altWordList]
  split_ifs with hb
  · rw [altTailList_prod, hb]
  · rw [List.map_cons, List.prod_cons, altTailList_prod]
    simp [evalAltRight_def]

private lemma reducedWord_evalAltRight (bFirst : H) (pairs : List (G × H))
    (hG : ∀ p ∈ pairs, p.1 ≠ 1) (hH : ∀ p ∈ pairs.dropLast, p.2 ≠ 1) :
    reducedWord (evalAltRight bFirst pairs) = altWord bFirst pairs hG hH :=
  reducedWord_eq_of_prod_eq (altWord_prod bFirst pairs hG hH)

/-- Exactness of `leftWordLength` on reduced alternating words: if all `G`-letters in `pairs` and
all interior `H`-letters in `pairs.dropLast` are nontrivial, then
`leftWordLength (evalAltRight bFirst pairs) = pairs.length`. -/
theorem leftWordLength_evalAltRight (bFirst : H) (pairs : List (G × H))
    (hG : ∀ p ∈ pairs, p.1 ≠ 1) (hH : ∀ p ∈ pairs.dropLast, p.2 ≠ 1) :
    leftWordLength (evalAltRight bFirst pairs) = pairs.length := by
  classical
  rw [leftWordLength_def, reducedWord_evalAltRight bFirst pairs hG hH]
  dsimp [altWord, altWordList]
  split_ifs
  · exact altTailList_filter_true_length pairs
  · rw [List.filter_cons, ite_eq_right_iff.mpr (by intro h; cases h)]
    exact altTailList_filter_true_length pairs

/-- Exactness of `rightWordLength` on reduced left-first alternating words: if all `H`-letters in
`pairs` and all interior `G`-letters in `pairs.dropLast` are nontrivial, then
`rightWordLength (evalAltLeft aFirst pairs) = pairs.length`. -/
theorem rightWordLength_evalAltLeft (aFirst : G) (pairs : List (H × G))
    (hH : ∀ p ∈ pairs, p.1 ≠ 1) (hG : ∀ p ∈ pairs.dropLast, p.2 ≠ 1) :
    rightWordLength (evalAltLeft aFirst pairs) = pairs.length := by
  rw [← leftWordLength_swap, swap_evalAltLeft]
  exact leftWordLength_evalAltRight aFirst pairs hH hG

private def parseAltTail : List (Σ b : Bool, BoolFactor G H b) → List (G × H)
  | [] => []
  | ⟨true, g⟩ :: [] => [(g.down, 1)]
  | ⟨true, g⟩ :: ⟨false, b⟩ :: rest => (g.down, b.down) :: parseAltTail rest
  | _ => []

omit [Group G] [Group H] in
private lemma head_true_of_isChain_after_false {a : Σ b : Bool, BoolFactor G H b}
    {rest : List (Σ b : Bool, BoolFactor G H b)} (ha : a.1 = false)
    (hchain : (a :: rest).IsChain (fun x y ↦ x.1 ≠ y.1)) :
    ∀ x ∈ rest.head?, x.1 = true := by
  intro x hx
  cases rest with
  | nil => simp at hx
  | cons y ys =>
    simp only [List.head?_cons, Option.mem_some_iff] at hx
    subst hx
    rw [List.isChain_cons_cons] at hchain
    cases hy : y.1
    · exact absurd (ha.trans hy.symm) hchain.1
    · rfl

omit [Group G] in
private lemma parseAltTail_length (l : List (Σ b : Bool, BoolFactor G H b))
    (hchain : l.IsChain (fun a b ↦ a.1 ≠ b.1)) (htop : ∀ x ∈ l.head?, x.1 = true) :
    (parseAltTail l).length = (l.filter (fun p ↦ p.1 == true)).length := by
  match l with
  | [] => simp [parseAltTail]
  | ⟨true, g⟩ :: [] => simp [parseAltTail]
  | ⟨false, b⟩ :: _ => exact absurd (htop ⟨false, b⟩ (by simp)) (by simp)
  | ⟨true, g⟩ :: ⟨true, g'⟩ :: _ =>
    rw [List.isChain_cons_cons] at hchain
    exact absurd rfl hchain.1
  | ⟨true, g⟩ :: ⟨false, b⟩ :: rest =>
    have ih := parseAltTail_length rest hchain.tail.tail
      (head_true_of_isChain_after_false rfl hchain.tail)
    dsimp [parseAltTail]
    rw [List.filter_cons, List.filter_cons]
    simp [ih]

private lemma parseAltTail_prod (l : List (Σ b : Bool, BoolFactor G H b))
    (hchain : l.IsChain (fun a b ↦ a.1 ≠ b.1)) (htop : ∀ x ∈ l.head?, x.1 = true) :
    equivCoprodI (evalAltRight (1 : H) (parseAltTail l)) =
      (l.map fun p ↦ Monoid.CoprodI.of p.snd).prod := by
  match l with
  | [] => simp [parseAltTail]
  | ⟨true, g⟩ :: [] =>
    rcases g with ⟨g⟩
    simp [parseAltTail, evalAltRight_def]
  | ⟨false, b⟩ :: _ => exact absurd (htop ⟨false, b⟩ (by simp)) (by simp)
  | ⟨true, g⟩ :: ⟨true, g'⟩ :: _ =>
    rw [List.isChain_cons_cons] at hchain
    exact absurd rfl hchain.1
  | ⟨true, g⟩ :: ⟨false, b⟩ :: rest =>
    rcases g with ⟨g⟩; rcases b with ⟨b⟩
    have ih := parseAltTail_prod rest hchain.tail.tail
      (head_true_of_isChain_after_false rfl hchain.tail)
    dsimp [parseAltTail]
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← ih]
    simp [evalAltRight_def, mul_assoc]

private lemma parseAltTail_fst_ne_one (l : List (Σ b : Bool, BoolFactor G H b))
    (hne : ∀ x ∈ l, x.2 ≠ 1)
    (hchain : l.IsChain (fun a b ↦ a.1 ≠ b.1)) (htop : ∀ x ∈ l.head?, x.1 = true) :
    ∀ p ∈ parseAltTail l, p.1 ≠ 1 := by
  match l with
  | [] => simp [parseAltTail]
  | ⟨true, g⟩ :: [] =>
    intro p hp
    simp only [parseAltTail, List.mem_singleton] at hp
    subst hp
    exact fun h ↦ hne ⟨true, g⟩ List.mem_cons_self (congrArg ULift.up h)
  | ⟨false, b⟩ :: _ => exact absurd (htop ⟨false, b⟩ (by simp)) (by simp)
  | ⟨true, g⟩ :: ⟨true, g'⟩ :: _ =>
    rw [List.isChain_cons_cons] at hchain
    exact absurd rfl hchain.1
  | ⟨true, g⟩ :: ⟨false, b⟩ :: rest =>
    have ih := parseAltTail_fst_ne_one rest
      (fun x hx ↦ hne x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      hchain.tail.tail (head_true_of_isChain_after_false rfl hchain.tail)
    intro p hp
    dsimp [parseAltTail] at hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact fun h ↦ hne ⟨true, g⟩ List.mem_cons_self (congrArg ULift.up h)
    · exact ih p hp

private lemma parseAltTail_dropLast_snd_ne_one (l : List (Σ b : Bool, BoolFactor G H b))
    (hne : ∀ x ∈ l, x.2 ≠ 1)
    (hchain : l.IsChain (fun a b ↦ a.1 ≠ b.1)) (htop : ∀ x ∈ l.head?, x.1 = true) :
    ∀ p ∈ (parseAltTail l).dropLast, p.2 ≠ 1 := by
  match l with
  | [] => simp [parseAltTail]
  | ⟨true, g⟩ :: [] => simp [parseAltTail]
  | ⟨false, b⟩ :: _ => exact absurd (htop ⟨false, b⟩ (by simp)) (by simp)
  | ⟨true, g⟩ :: ⟨true, g'⟩ :: _ =>
    rw [List.isChain_cons_cons] at hchain
    exact absurd rfl hchain.1
  | ⟨true, g⟩ :: ⟨false, b⟩ :: [] => simp [parseAltTail]
  | ⟨true, g⟩ :: ⟨false, b⟩ :: y :: ys =>
    have hy : y.1 = true :=
      head_true_of_isChain_after_false rfl hchain.tail y (by simp)
    have hrest_chain : (y :: ys).IsChain (fun a b ↦ a.1 ≠ b.1) := hchain.tail.tail
    have hrest_top : ∀ x ∈ (y :: ys).head?, x.1 = true :=
      head_true_of_isChain_after_false rfl hchain.tail
    have hne_nil : parseAltTail (y :: ys) ≠ [] := by
      rcases y with ⟨b', z⟩
      cases b'
      · exact absurd hy (by simp)
      · cases ys with
        | nil => simp [parseAltTail]
        | cons u us =>
          rcases u with ⟨b'', w⟩
          cases b''
          · simp [parseAltTail]
          · rw [List.isChain_cons_cons] at hrest_chain
            exact absurd rfl hrest_chain.1
    have ih := parseAltTail_dropLast_snd_ne_one (y :: ys)
      (fun x hx ↦ hne x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      hrest_chain hrest_top
    intro p hp
    dsimp [parseAltTail] at hp
    rw [List.dropLast_cons_of_ne_nil hne_nil, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact fun h ↦ hne ⟨false, b⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        (congrArg ULift.up h)
    · exact ih p hp

/-- Existence of a reduced alternating normal form `w = evalAltRight bFirst pairs` for every
element `w : G ∗ H`, with `pairs.length = leftWordLength w`. -/
theorem exists_evalAltRight (w : G ∗ H) :
    ∃ (bFirst : H) (pairs : List (G × H)),
      w = evalAltRight bFirst pairs ∧
      pairs.length = leftWordLength w ∧
      (∀ p ∈ pairs, p.1 ≠ 1) ∧
      (∀ p ∈ pairs.dropLast, p.2 ≠ 1) := by
  have hprod : ((reducedWord w).toList.map fun p ↦ Monoid.CoprodI.of p.snd).prod =
      equivCoprodI w := prod_reducedWord w
  have hne := (reducedWord w).ne_one
  have hchain := (reducedWord w).chain_ne
  cases hl : (reducedWord w).toList with
  | nil =>
    refine ⟨1, [], ?_, ?_, by simp, by simp⟩
    · apply equivCoprodI.injective
      rw [← hprod, hl]
      simp
    · simp [leftWordLength_def, hl]
  | cons a l' =>
    rcases a with ⟨b0, x⟩
    cases b0 with
    | true =>
      have htop : ∀ y ∈ (reducedWord w).toList.head?, y.1 = true := by
        intro y hy
        simp only [hl, List.head?_cons, Option.mem_some_iff] at hy
        subst hy
        rfl
      refine ⟨1, parseAltTail (reducedWord w).toList, ?_, ?_,
        parseAltTail_fst_ne_one _ hne hchain htop,
        parseAltTail_dropLast_snd_ne_one _ hne hchain htop⟩
      · apply equivCoprodI.injective
        rw [parseAltTail_prod _ hchain htop, hprod]
      · rw [leftWordLength_def, parseAltTail_length _ hchain htop]
    | false =>
      have hl'_ne : ∀ y ∈ l', y.2 ≠ 1 :=
        fun y hy ↦ hne y (hl ▸ List.mem_cons_of_mem _ hy)
      have hl'_chain : l'.IsChain (fun a b ↦ a.1 ≠ b.1) := (hl ▸ hchain).tail
      have hl'_top : ∀ y ∈ l'.head?, y.1 = true :=
        head_true_of_isChain_after_false rfl (hl ▸ hchain)
      refine ⟨x.down, parseAltTail l', ?_, ?_,
        parseAltTail_fst_ne_one _ hl'_ne hl'_chain hl'_top,
        parseAltTail_dropLast_snd_ne_one _ hl'_ne hl'_chain hl'_top⟩
      · apply equivCoprodI.injective
        rw [evalAltRight_def, map_mul, equivCoprodI_inr]
        have htail : equivCoprodI (List.map (fun p ↦ inl p.1 * inr p.2)
            (parseAltTail l')).prod =
            (l'.map fun p ↦ Monoid.CoprodI.of p.snd).prod := by
          simpa [evalAltRight_def] using parseAltTail_prod l' hl'_chain hl'_top
        rw [htail, ← hprod, hl, List.map_cons, List.prod_cons]
      · rw [leftWordLength_def, hl, List.filter_cons,
          parseAltTail_length _ hl'_chain hl'_top]
        simp

/-- Existence of a reduced left-first alternating normal form `w = evalAltLeft aFirst pairs` for
every element `w : G ∗ H`, with `pairs.length = rightWordLength w`. -/
theorem exists_evalAltLeft (w : G ∗ H) :
    ∃ (aFirst : G) (pairs : List (H × G)),
      w = evalAltLeft aFirst pairs ∧
      pairs.length = rightWordLength w ∧
      (∀ p ∈ pairs, p.1 ≠ 1) ∧
      (∀ p ∈ pairs.dropLast, p.2 ≠ 1) := by
  obtain ⟨aFirst, pairs, hw, hlen, hH, hG⟩ := exists_evalAltRight (swap G H w)
  refine ⟨aFirst, pairs, ?_, ?_, hH, hG⟩
  · apply swap_injective (M := G) (N := H)
    rw [hw, swap_evalAltLeft]
  · rw [hlen, leftWordLength_swap]

omit [Group G] [Group H] in
private lemma sigma_true_eq {g₁ g₂ : G}
    (h : (⟨true, ⟨g₁⟩⟩ : Σ b : Bool, BoolFactor G H b) = ⟨true, ⟨g₂⟩⟩) : g₁ = g₂ :=
  congrArg ULift.down (eq_of_heq (Sigma.mk.inj h).2)

omit [Group G] [Group H] in
private lemma sigma_false_eq {b₁ b₂ : H}
    (h : (⟨false, ⟨b₁⟩⟩ : Σ b : Bool, BoolFactor G H b) = ⟨false, ⟨b₂⟩⟩) : b₁ = b₂ :=
  congrArg ULift.down (eq_of_heq (Sigma.mk.inj h).2)

omit [Group G] in
private lemma altTailList_ne_nil_of_cons_cons {p : G × H} {ps : List (G × H)} :
    ∀ (x : G × H), altTailList (G := G) (H := H) (x :: p :: ps) ≠ []
  | (_, _) => by simp [altTailList]

private lemma altTailList_inj :
    ∀ {l₁ l₂ : List (G × H)},
      (∀ p ∈ l₁, p.1 ≠ 1) → (∀ p ∈ l₁.dropLast, p.2 ≠ 1) →
      (∀ p ∈ l₂, p.1 ≠ 1) → (∀ p ∈ l₂.dropLast, p.2 ≠ 1) →
      altTailList (G := G) (H := H) l₁ = altTailList l₂ → l₁ = l₂
  | [], [], _, _, _, _, _ => rfl
  | [], [(_, _)], _, _, _, _, h => by
    classical dsimp [altTailList] at h; split_ifs at h
  | [], (_, _) :: _ :: _, _, _, _, _, h => by cases h
  | [(_, _)], [], _, _, _, _, h => by
    classical dsimp [altTailList] at h; split_ifs at h
  | (_, _) :: _ :: _, [], _, _, _, _, h => by cases h
  | [(g₁, b₁)], [(g₂, b₂)], _, _, _, _, h => by
    classical
    dsimp [altTailList] at h
    split_ifs at h with hb₁ hb₂
    · simp only [List.cons.injEq, and_true] at h
      rw [sigma_true_eq h, hb₁, hb₂]
    · cases h
    · cases h
    · simp only [List.cons.injEq, and_true] at h
      rw [sigma_true_eq h.1, sigma_false_eq h.2]
  | [(g₁, b₁)], (g₂, b₂) :: p₂ :: ps₂, _, _, _, _, h => by
    classical
    dsimp [altTailList] at h
    split_ifs at h with hb₁
    · simp only [List.cons.injEq] at h
      exact absurd h.2 (by
        rcases p₂ with ⟨g', b'⟩
        cases ps₂ with
        | nil => dsimp [altTailList]; split_ifs <;> simp
        | cons q' qs' => simp [altTailList])
    · simp only [List.cons.injEq] at h
      exact absurd h.2.2 (by
        rcases p₂ with ⟨g', b'⟩
        cases ps₂ with
        | nil => dsimp [altTailList]; split_ifs <;> simp
        | cons q' qs' => simp [altTailList])
  | (g₁, b₁) :: p₁ :: ps₁, [(g₂, b₂)], _, _, _, _, h => by
    classical
    dsimp [altTailList] at h
    split_ifs at h with hb₂
    · simp only [List.cons.injEq] at h
      exact absurd h.2 (by
        rcases p₁ with ⟨g', b'⟩
        cases ps₁ with
        | nil => dsimp [altTailList]; split_ifs <;> simp
        | cons q' qs' => simp [altTailList])
    · simp only [List.cons.injEq] at h
      exact absurd h.2.2 (by
        rcases p₁ with ⟨g', b'⟩
        cases ps₁ with
        | nil => dsimp [altTailList]; split_ifs <;> simp
        | cons q' qs' => simp [altTailList])
  | (g₁, b₁) :: p₁ :: ps₁, (g₂, b₂) :: p₂ :: ps₂, hG₁, hH₁, hG₂, hH₂, h => by
    dsimp [altTailList] at h
    simp only [List.cons.injEq] at h
    rcases h with ⟨hg, hb, htail⟩
    have ih := altTailList_inj
      (fun q hq ↦ hG₁ q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hH₁ q (by
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil p₁ ps₁)]
        exact List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hG₂ q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hH₂ q (by
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil p₂ ps₂)]
        exact List.mem_cons_of_mem _ hq))
      htail
    rw [sigma_true_eq hg, sigma_false_eq hb, ih]

/-- Uniqueness of reduced alternating normal forms: if two reduced alternating representations
evaluate to the same element of `G ∗ H`, then their initial right-factor elements and pair lists
coincide. -/
theorem eq_of_evalAltRight_eq {b₁ b₂ : H} {pairs₁ pairs₂ : List (G × H)}
    (hG₁ : ∀ p ∈ pairs₁, p.1 ≠ 1) (hH₁ : ∀ p ∈ pairs₁.dropLast, p.2 ≠ 1)
    (hG₂ : ∀ p ∈ pairs₂, p.1 ≠ 1) (hH₂ : ∀ p ∈ pairs₂.dropLast, p.2 ≠ 1)
    (heq : evalAltRight b₁ pairs₁ = evalAltRight b₂ pairs₂) :
    b₁ = b₂ ∧ pairs₁ = pairs₂ := by
  classical
  have hword : altWordList (G := G) (H := H) b₁ pairs₁ = altWordList b₂ pairs₂ := by
    have hrw := congrArg reducedWord heq
    rw [reducedWord_evalAltRight b₁ pairs₁ hG₁ hH₁,
      reducedWord_evalAltRight b₂ pairs₂ hG₂ hH₂] at hrw
    exact congrArg Monoid.CoprodI.Word.toList hrw
  dsimp [altWordList] at hword
  have h1 := (altTailList_chain_and_head (G := G) (H := H) pairs₁).2
  have h2 := (altTailList_chain_and_head (G := G) (H := H) pairs₂).2
  split_ifs at hword with hb₁ hb₂
  · refine ⟨hb₁.trans hb₂.symm, altTailList_inj hG₁ hH₁ hG₂ hH₂ hword⟩
  · exfalso
    cases ht₁ : altTailList (G := G) (H := H) pairs₁ with
    | nil => rw [ht₁] at hword; cases hword
    | cons x xs =>
      rw [ht₁] at hword
      have hx : x.1 = true := h1 x (by simp [ht₁])
      cases hword
      simp at hx
  · exfalso
    cases ht₂ : altTailList (G := G) (H := H) pairs₂ with
    | nil => rw [ht₂] at hword; cases hword
    | cons x xs =>
      rw [ht₂] at hword
      have hx : x.1 = true := h2 x (by simp [ht₂])
      cases hword
      simp at hx
  · simp only [List.cons.injEq] at hword
    exact ⟨sigma_false_eq hword.1, altTailList_inj hG₁ hH₁ hG₂ hH₂ hword.2⟩

end AlternatingNormalForm

section WordLengthInv

variable {G : Type u} {H : Type v} [Group G] [Group H]

private def invPairsAux : H → List (G × H) → H × List (G × H)
  | b, [] => (b⁻¹, [])
  | b, (g, b') :: rest =>
    let res := invPairsAux b' rest
    (res.1, res.2 ++ [(g⁻¹, b⁻¹)])

private lemma invPairsAux_length (b : H) (pairs : List (G × H)) :
    (invPairsAux b pairs).2.length = pairs.length := by
  induction pairs generalizing b with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨g, b'⟩
    simp [invPairsAux, ih b']

private lemma evalAltRight_invPairsAux (b : H) (pairs : List (G × H)) :
    (evalAltRight b pairs)⁻¹ = evalAltRight (invPairsAux b pairs).1 (invPairsAux b pairs).2 := by
  induction pairs generalizing b with
  | nil => simp [invPairsAux, map_inv]
  | cons p ps ih =>
    rcases p with ⟨g, b'⟩
    rw [evalAltRight_cons, mul_inv_rev, mul_inv_rev, ← map_inv, ← map_inv]
    rw [ih b', invPairsAux, evalAltRight_append]
    simp [evalAltRight_def, mul_assoc]

private lemma leftWordLength_inv_le (u : G ∗ H) : leftWordLength u⁻¹ ≤ leftWordLength u := by
  obtain ⟨b, pairs, hu, hlen, -, -⟩ := exists_evalAltRight u
  nth_rw 1 [hu]
  rw [evalAltRight_invPairsAux]
  exact (leftWordLength_evalAltRight_le _ _).trans (by rw [invPairsAux_length, hlen])

/-- Inversion in `G ∗ H` preserves `leftWordLength`. -/
@[simp]
theorem leftWordLength_inv (u : G ∗ H) : leftWordLength u⁻¹ = leftWordLength u :=
  le_antisymm (leftWordLength_inv_le u) (by simpa using leftWordLength_inv_le u⁻¹)

/-- Inversion in `G ∗ H` preserves `rightWordLength`. -/
@[simp]
theorem rightWordLength_inv (u : G ∗ H) : rightWordLength u⁻¹ = rightWordLength u := by
  rw [← leftWordLength_swap, map_inv, leftWordLength_inv, leftWordLength_swap]

end WordLengthInv

section ConjugacyAndWitnesses

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Whenever at least one of `g : G` or `h : H` is nontrivial, `inl g` and `inr h` are not
conjugate in `G ∗ H`. -/
theorem not_isConj_inl_inr {g : G} {h : H} (hgh : g ≠ 1 ∨ h ≠ 1) :
    ¬ IsConj (inl g : G ∗ H) (inr h) := by
  rw [isConj_inl_inr_iff]
  rintro ⟨rfl, rfl⟩
  exact hgh.elim (· rfl) (· rfl)

/-- Concrete non-vacuity witness on `Multiplicative ℤ ∗ Equiv.Perm (Fin 3)`: there exists a
nontrivial element with `leftWordLength w = 2` and `rightWordLength w = 2`. -/
theorem exists_nontrivial_leftWordLength_eq_two :
    ∃ w : Multiplicative ℤ ∗ Equiv.Perm (Fin 3),
      w ≠ 1 ∧ leftWordLength w = 2 ∧ rightWordLength w = 2 := by
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
  let g₂ : Multiplicative ℤ := Multiplicative.ofAdd (-1)
  let h₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let h₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hg₁ : g₁ ≠ 1 := by decide
  have hg₂ : g₂ ≠ 1 := by decide
  have hh₁ : h₁ ≠ 1 := fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h) (by decide)
  have hh₂ : h₂ ≠ 1 := fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 1) h) (by decide)
  let pairs : List (Multiplicative ℤ × Equiv.Perm (Fin 3)) := [(g₁, h₂), (g₂, 1)]
  let w := evalAltRight h₁ pairs
  have hw_left : leftWordLength w = 2 := by
    refine leftWordLength_evalAltRight h₁ pairs ?_ ?_
    · intro p hp
      simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hg₁
      · exact hg₂
    · intro p hp
      simp only [pairs, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.dropLast_singleton, List.mem_singleton] at hp
      subst hp
      exact hh₂
  have hw_right : rightWordLength w = 2 := by
    have hw_alt : w = evalAltLeft (1 : Multiplicative ℤ) [(h₁, g₁), (h₂, g₂)] := by
      simp [w, evalAltRight_def, evalAltLeft_def, pairs, mul_assoc]
    rw [hw_alt]
    refine rightWordLength_evalAltLeft (1 : Multiplicative ℤ) [(h₁, g₁), (h₂, g₂)] ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hh₁
      · exact hh₂
    · intro p hp
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.dropLast_singleton, List.mem_singleton] at hp
      subst hp
      exact hg₁
  exact ⟨w, ne_one_of_leftWordLength_pos (by omega), hw_left, hw_right⟩

/-- Strict triangle inequality witness on `Multiplicative ℤ ∗ Equiv.Perm (Fin 3)`: cancelling a
nontrivial left generator with its inverse yields `leftWordLength (u * v) < leftWordLength u +
leftWordLength v`. -/
theorem exists_nontrivial_leftWordLength_mul_lt :
    ∃ u v : Multiplicative ℤ ∗ Equiv.Perm (Fin 3),
      leftWordLength (u * v) < leftWordLength u + leftWordLength v := by
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hg : g ≠ 1 := by decide
  refine ⟨inl g, inl g⁻¹, ?_⟩
  rw [← map_mul, mul_inv_cancel, map_one, leftWordLength_one, leftWordLength_inl_of_ne hg,
    leftWordLength_inl_of_ne (inv_ne_one.mpr hg)]
  omega

/-- Concrete non-conjugacy witness on `Multiplicative ℤ ∗ Equiv.Perm (Fin 3)`: nontrivial elements
from distinct factors are not conjugate in the free product. -/
theorem exists_nontrivial_not_isConj_inl_inr :
    ∃ (g : Multiplicative ℤ) (h : Equiv.Perm (Fin 3)),
      g ≠ 1 ∧ h ≠ 1 ∧ ¬ IsConj (inl g : Multiplicative ℤ ∗ Equiv.Perm (Fin 3)) (inr h) := by
  have hg : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by decide
  have hh : Equiv.swap (0 : Fin 3) 1 ≠ 1 :=
    fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h) (by decide)
  exact ⟨Multiplicative.ofAdd 1, Equiv.swap 0 1, hg, hh, not_isConj_inl_inr (Or.inl hg)⟩

end ConjugacyAndWitnesses

end Monoid.Coprod
