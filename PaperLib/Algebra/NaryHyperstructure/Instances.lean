module

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import PaperLib.Algebra.NaryHyperstructure.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Instances and Binary Bridges for Krasner `(m, n)`-Hyperrings

This module constructs the canonical examples, binary-to-`(m, n)`-ary bridges, and direct
products of canonical `m`-ary hypergroups, `n`-ary semigroups, `n`-ary monoids with zero, and
commutative Krasner `(m, n)`-hyperrings:

1. **Discrete Krasner `(m, n)`-hyperrings (`DiscreteHyper`)**: equips `DiscreteHyper α` with
   `NaryHyperAdd` (`{⟨(List.ofFn (fun i ↦ (v i).val)).sum⟩}`), `NaryMul`
   (`⟨(List.ofFn (fun i ↦ (v i).val)).prod⟩`), `CanonicalNaryHypergroup`, `NarySemigroup`,
   `CommNarySemigroup`, `NaryMonoidWithZero`, and `CommKrasnerMnHyperring`, together with
   `@[simp, grind =]` reductions for `nmulBin`, `nmulPow`, and `iterNmul`.
2. **Binary-to-`(m, n)`-ary and `(m, n)`-ary-to-binary bridges**:
   - `CommKrasnerHyperring.toCommKrasnerMnHyperring`: lifts any ordinary `CommKrasnerHyperring R`
     to a `NaryHyper.CommKrasnerMnHyperring R m n` for `2 ≤ m, n` via `haddList (List.ofFn v)`
     and `(List.ofFn v).foldr (· * ·) 1`, recovering `*` as `nmulBin`
     (`CommKrasnerHyperring.toCommKrasnerMnHyperring_nmulBin_eq`).
   - `NaryHyper.CommKrasnerMnHyperring.toCommKrasnerHyperring`: extracts the derived binary
     `CommKrasnerHyperring G` via `hadd x y := haddN (pairPad 0 x y)` and `mul := nmulBin`.
   - `NaryHyper.exists_commKrasnerMnHyperring`: nontrivial `(2, 3)`-hyperring witness via
     `DiscreteHyper ℤ`.
3. **Direct products (`Prod`)**: componentwise `NaryHyper.NaryHyperAdd`, `NaryHyper.NaryMul`,
   `NaryHyper.CanonicalNaryHypergroup`, `NaryHyper.NarySemigroup`,
   `NaryHyper.CommNarySemigroup`, `NaryHyper.NaryMonoidWithZero`, and
   `NaryHyper.CommKrasnerMnHyperring` instances on `G × H`, together with componentwise evaluation
   lemmas for `haddN`, `nmul`, `nmulBin`, `nmulPow`, and `iterNmul`.

## Main declarations
- `DiscreteHyper.instNaryHyperAdd`, `DiscreteHyper.haddN_eq`, `DiscreteHyper.instNaryMul`,
  `DiscreteHyper.nmul_eq`, `DiscreteHyper.instCanonicalNaryHypergroup`,
  `DiscreteHyper.instNarySemigroup`, `DiscreteHyper.instCommNarySemigroup`,
  `DiscreteHyper.instNaryMonoidWithZero`, `DiscreteHyper.instCommKrasnerMnHyperring`,
  `DiscreteHyper.nmulBin_eq`, `DiscreteHyper.nmulPow_eq`, `DiscreteHyper.iterNmul_eq`
- `CommKrasnerHyperring.toCommKrasnerMnHyperring`,
  `CommKrasnerHyperring.toCommKrasnerMnHyperring_nmulBin_eq`,
  `CommKrasnerHyperring.toCommKrasnerMnHyperring_haddN_pairPad_eq`,
  `NaryHyper.CommKrasnerMnHyperring.toCommKrasnerHyperring`,
  `NaryHyper.exists_commKrasnerMnHyperring`
- `Prod.instNaryHyperAdd`, `Prod.mem_haddN_iff`, `Prod.haddN_eq`, `Prod.instNaryMul`,
  `Prod.nmul_eq`, `Prod.instCanonicalNaryHypergroup`, `Prod.instNarySemigroup`,
  `Prod.instCommNarySemigroup`, `Prod.instNaryMonoidWithZero`, `Prod.instCommKrasnerMnHyperring`,
  `Prod.nmulBin_eq`, `Prod.nmulPow_eq`, `Prod.iterNmul_eq`
-/

@[expose] public section

/-! ### Private `List.ofFn` and Tuple Composition Helpers -/

section Helpers

private lemma comp_singlePad' {α β : Type*} {n : ℕ} (f : α → β) (e a : α) :
    (fun j ↦ f (NaryHyper.singlePad (n := n) e a j)) = NaryHyper.singlePad (f e) (f a) :=
  NaryHyper.comp_singlePad f e a

private lemma comp_pairPad' {α β : Type*} {n : ℕ} (f : α → β) (e a b : α) :
    (fun j ↦ f (NaryHyper.pairPad (n := n) e a b j)) = NaryHyper.pairPad (f e) (f a) (f b) :=
  NaryHyper.comp_pairPad f e a b

private lemma comp_innerSlice' {α β : Type*} (n : ℕ) (i : Fin n) (f : α → β)
    (v : Fin (n + (n - 1)) → α) :
    (fun j ↦ f (NaryHyper.innerSlice n i v j)) = NaryHyper.innerSlice n i (fun r ↦ f (v r)) :=
  NaryHyper.comp_innerSlice n i f v

private lemma comp_outerSlice' {α β : Type*} (n : ℕ) (i : Fin n) (f : α → β) (y : α)
    (v : Fin (n + (n - 1)) → α) :
    (fun k ↦ f (NaryHyper.outerSlice n i y v k)) =
      NaryHyper.outerSlice n i (f y) (fun r ↦ f (v r)) :=
  NaryHyper.comp_outerSlice n i f y v

private lemma comp_revVec' {α β : Type*} {n : ℕ} (f : α → β) (i : Fin n) (x : α)
    (v : Fin n → α) :
    (fun j ↦ f (NaryHyper.revVec i x v j)) = NaryHyper.revVec i (f x) (fun j ↦ f (v j)) :=
  NaryHyper.comp_revVec f i x v

private lemma list_ofFn_innerSlice {α : Type*} {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (v : Fin (n + (n - 1)) → α) :
    List.ofFn (NaryHyper.innerSlice n i v) = ((List.ofFn v).drop i.val).take n := by
  have hi := i.isLt
  refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
  have hkn : k < n := by simpa using hk1
  simp [List.getElem_ofFn, List.getElem_take, List.getElem_drop, NaryHyper.innerSlice_apply]

private lemma list_ofFn_outerSlice {α : Type*} {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (y : α)
    (v : Fin (n + (n - 1)) → α) :
    List.ofFn (NaryHyper.outerSlice n i y v) =
      (List.ofFn v).take i.val ++ [y] ++ (List.ofFn v).drop (i.val + n) := by
  have hi := i.isLt
  refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
  have hkn : k < n := by simpa using hk1
  have hlt1 : ((List.ofFn v).take i.val).length = i.val := by simp; omega
  have hlt2 : ((List.ofFn v).take i.val ++ [y]).length = i.val + 1 := by simp [hlt1]
  rw [List.getElem_ofFn, NaryHyper.outerSlice_apply]
  rcases lt_trichotomy k i.val with hlt | heq | hgt
  · simp [hlt, hlt1]
  · simp [heq, hlt1]
  · have h1 : ¬ k < i.val := by omega
    have h2 : k ≠ i.val := by omega
    have h3 : ¬ k < i.val + 1 := by omega
    simp only [h1, h2, ↓reduceIte, List.getElem_append, hlt2, h3, ↓reduceDIte, List.getElem_drop,
      List.getElem_ofFn]
    congr 1; ext; dsimp; omega

@[to_additive]
private lemma list_prod_outerSlice_innerSlice {M : Type*} [Monoid M] {n : ℕ} (hn : 1 ≤ n)
    (i : Fin n) (v : Fin (n + (n - 1)) → M) :
    (List.ofFn (NaryHyper.outerSlice n i
      (List.ofFn (NaryHyper.innerSlice n i v)).prod v)).prod = (List.ofFn v).prod := by
  rw [list_ofFn_outerSlice hn, list_ofFn_innerSlice hn]
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  rw [← List.prod_append, ← List.take_add, ← List.prod_append, List.take_append_drop]

private lemma list_ofFn_singlePad {α : Type*} {n : ℕ} (hn : 1 ≤ n) (e a : α) :
    List.ofFn (NaryHyper.singlePad (n := n) e a) = a :: List.replicate (n - 1) e := by
  refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
  have hkn : k < n := by simpa using hk1
  rcases k with _ | k
  · simp
  · simp [NaryHyper.singlePad_apply]

private lemma list_ofFn_pairPad {α : Type*} {n : ℕ} (hn : 2 ≤ n) (e a b : α) :
    List.ofFn (NaryHyper.pairPad (n := n) e a b) = a :: b :: List.replicate (n - 2) e := by
  refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
  have hkn : k < n := by simpa using hk1
  rcases k with _ | _ | k
  · simp
  · simp
  · simp [NaryHyper.pairPad_apply]

private lemma list_ofFn_revVec {α : Type*} {n : ℕ} (i : Fin n) (x : α) (v : Fin n → α) :
    List.ofFn (NaryHyper.revVec i x v) = x :: (List.ofFn v).eraseIdx i.val := by
  have hi := i.isLt
  have hlen : ((List.ofFn v).eraseIdx i.val).length = n - 1 := by
    rw [List.length_eraseIdx_of_lt (by simp [hi]), List.length_ofFn]
  refine List.ext_getElem (by simp [hlen]; omega) fun k hk1 _ ↦ ?_
  have hkn : k < n := by simpa using hk1
  rcases k with _ | k
  · simp
  · simp only [List.getElem_ofFn, NaryHyper.revVec_apply, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, List.getElem_cons_succ, List.getElem_eraseIdx]
    split_ifs with h1 h2 <;> first | omega | simp

private lemma list_ofFn_update_zero {α : Type*} {n : ℕ} (hn : 1 ≤ n) (v : Fin n → α) (x : α) :
    List.ofFn (Function.update v ⟨0, hn⟩ x) = x :: (List.ofFn v).tail := by
  refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
  have hkn : k < n := by simpa using hk1
  rcases k with _ | k
  · simp
  · have hne : (⟨k + 1, hkn⟩ : Fin n) ≠ ⟨0, hn⟩ := by
      intro h; exact Nat.succ_ne_zero k (congrArg Fin.val h)
    simp [List.getElem_tail, hne]

private lemma list_ofFn_update_const {α : Type*} {n : ℕ} (i : Fin n) (e a : α) :
    List.ofFn (Function.update (fun _ : Fin n ↦ e) i a) =
      List.replicate i.val e ++ a :: List.replicate (n - 1 - i.val) e := by
  have hi := i.isLt
  refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
  have hkn : k < n := by simpa using hk1
  rw [List.getElem_ofFn, List.getElem_append]
  by_cases hlt : k < i.val
  · have hne : (⟨k, hkn⟩ : Fin n) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [hlt, hne]
  · simp only [List.length_replicate, hlt, ↓reduceDIte]
    by_cases heq : k = i.val
    · simp [heq]
    · have hne : (⟨k, hkn⟩ : Fin n) ≠ i := fun h ↦ heq (congrArg Fin.val h)
      simp [hne, List.getElem_cons, show k - i.val ≠ 0 by omega]

end Helpers

/-! ### Section 1: Discrete Krasner `(m, n)`-Hyperrings (`DiscreteHyper`) -/

namespace DiscreteHyper
open NaryHyper

section HyperAdd
variable {G : Type*} [Add G] [Zero G] {m : ℕ}

/-- Canonical `m`-ary singleton hyperaddition on `DiscreteHyper G` given by the list sum. -/
instance instNaryHyperAdd : NaryHyperAdd (DiscreteHyper G) m where
  haddN v := {⟨(List.ofFn (fun i ↦ (v i).val)).sum⟩}

/-- Evaluation of `m`-ary hyperaddition on `DiscreteHyper G`. -/
@[simp, grind =] theorem haddN_eq (v : Fin m → DiscreteHyper G) :
    NaryHyperAdd.haddN v = {⟨(List.ofFn (fun i ↦ (v i).val)).sum⟩} := rfl

end HyperAdd

section Mul
variable {M : Type*} [Mul M] [One M] {n : ℕ}

/-- Canonical `n`-ary multiplication on `DiscreteHyper M` given by the list product. -/
instance instNaryMul : NaryMul (DiscreteHyper M) n where
  nmul v := ⟨(List.ofFn (fun i ↦ (v i).val)).prod⟩

/-- Evaluation of `n`-ary multiplication on `DiscreteHyper M`. -/
@[simp, grind =] theorem nmul_eq (v : Fin n → DiscreteHyper M) :
    NaryMul.nmul v = ⟨(List.ofFn (fun i ↦ (v i).val)).prod⟩ := rfl

end Mul

/-- Every `AddCommGroup` induces a `CanonicalNaryHypergroup` on `DiscreteHyper G` for `2 ≤ m`. -/
instance instCanonicalNaryHypergroup {G : Type*} [AddCommGroup G] {m : ℕ} [m.AtLeastTwo] :
    CanonicalNaryHypergroup (DiscreteHyper G) m where
  two_le_m := Nat.AtLeastTwo.prop
  haddN_nonempty v := ⟨_, Set.mem_singleton _⟩
  haddN_assoc i j v := by
    have hm : 1 ≤ m := Nat.le_trans (by decide) (Nat.AtLeastTwo.prop (n := m))
    simp only [haddN_eq, Set.biUnion_singleton]
    have hside : ∀ k : Fin m,
        (List.ofFn (fun r ↦ (NaryHyper.outerSlice m k
          ⟨(List.ofFn (fun s ↦ (NaryHyper.innerSlice m k v s).val)).sum⟩ v r).val)).sum =
        (List.ofFn (fun r ↦ (v r).val)).sum := fun k ↦ by
      rw [comp_innerSlice', comp_outerSlice']
      exact list_sum_outerSlice_innerSlice hm k (fun r ↦ (v r).val)
    rw [hside i, hside j]
  haddN_zero a := by
    have hm : 1 ≤ m := Nat.le_trans (by decide) (Nat.AtLeastTwo.prop (n := m))
    rw [haddN_eq, comp_singlePad' DiscreteHyper.val]
    simp only [val_zero, list_ofFn_singlePad hm, List.sum_cons, List.sum_replicate,
      nsmul_zero, add_zero]
  zero_mem_haddN_neg a := by
    have hm : 2 ≤ m := Nat.AtLeastTwo.prop
    rw [haddN_eq, comp_pairPad' DiscreteHyper.val]
    simp only [val_zero, val_neg, list_ofFn_pairPad hm, List.sum_cons, List.sum_replicate,
      nsmul_zero, add_zero, add_neg_cancel, mk_zero, Set.mem_singleton_iff]
  neg_zero := DiscreteHyper.ext neg_zero
  mem_haddN_rev {v z} hz i := by
    rw [haddN_eq, Set.mem_singleton_iff] at hz
    have hsum : (List.ofFn (fun j ↦ (v j).val)).sum = z.val :=
      congrArg DiscreteHyper.val hz.symm
    rw [haddN_eq, Set.mem_singleton_iff, comp_revVec' DiscreteHyper.val]
    apply DiscreteHyper.ext
    rw [list_ofFn_revVec, List.sum_cons]
    have hlen : i.val < (List.ofFn (fun j ↦ (-v j).val)).length := by simp [i.isLt]
    have hperm : List.Perm
        ((List.ofFn (fun j ↦ (-v j).val))[i.val]'hlen ::
          (List.ofFn (fun j ↦ (-v j).val)).eraseIdx i.val)
        (List.ofFn (fun j ↦ (-v j).val)) :=
      List.getElem_cons_eraseIdx_perm hlen
    have herase := hperm.sum_eq
    rw [List.sum_cons] at herase
    have hget : (List.ofFn (fun j ↦ (-v j).val))[i.val]'hlen = -(v i).val := by simp
    have hmap : (List.ofFn (fun j ↦ (-v j).val)).sum =
        -(List.ofFn (fun j ↦ (v j).val)).sum := by
      rw [Fin.sum_ofFn, Fin.sum_ofFn, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ val_neg (v j)
    rw [hget, hmap, hsum] at herase
    rw [eq_sub_of_add_eq' herase]
    dsimp only
    rw [sub_neg_eq_add, add_neg_cancel_left]

/-- Every `Monoid` induces an `NarySemigroup` on `DiscreteHyper M`. -/
instance instNarySemigroup {M : Type*} [Monoid M] {n : ℕ} :
    NarySemigroup (DiscreteHyper M) n where
  nmul_assoc i j v := by
    rcases n with _ | n'
    · exact i.elim0
    · simp only [nmul_eq]
      congr 1
      have hside : ∀ k : Fin (n' + 1),
          (List.ofFn (fun r ↦ (NaryHyper.outerSlice (n' + 1) k
            ⟨(List.ofFn (fun s ↦ (NaryHyper.innerSlice (n' + 1) k v s).val)).prod⟩ v r).val)).prod
            = (List.ofFn (fun r ↦ (v r).val)).prod := fun k ↦ by
        rw [comp_innerSlice', comp_outerSlice']
        exact list_prod_outerSlice_innerSlice (Nat.succ_pos n') k (fun r ↦ (v r).val)
      rw [hside i, hside j]

/-- Every `CommMonoid` induces a `CommNarySemigroup` on `DiscreteHyper M`. -/
instance instCommNarySemigroup {M : Type*} [CommMonoid M] {n : ℕ} :
    CommNarySemigroup (DiscreteHyper M) n where
  nmul_perm v σ := by
    rw [nmul_eq, nmul_eq]
    congr 1
    rw [Fin.prod_ofFn, Fin.prod_ofFn]
    exact Equiv.prod_comp σ (fun i ↦ (v i).val)

/-- Every `MonoidWithZero` induces an `NaryMonoidWithZero` on `DiscreteHyper M` for `2 ≤ n`. -/
instance instNaryMonoidWithZero {M : Type*} [MonoidWithZero M] {n : ℕ} [n.AtLeastTwo] :
    NaryMonoidWithZero (DiscreteHyper M) n where
  two_le_n := Nat.AtLeastTwo.prop
  nmul_one i a := by
    rw [nmul_eq]
    apply DiscreteHyper.ext
    have hfn : (fun j : Fin n ↦ (Function.update (fun _ ↦ (1 : DiscreteHyper M)) i a j).val) =
        Function.update (fun _ : Fin n ↦ (1 : M)) i a.val := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [hfn, list_ofFn_update_const, List.prod_append, List.prod_cons, List.prod_replicate,
      List.prod_replicate, one_pow, one_pow, one_mul, mul_one]
  nmul_eq_zero_of_eq_zero {v i} hi := by
    rw [nmul_eq]
    apply DiscreteHyper.ext
    rw [val_zero]
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by simp [hi]⟩)

/-- Every `CommRing` induces a `CommKrasnerMnHyperring` on `DiscreteHyper R` for `2 ≤ m, n`. -/
instance instCommKrasnerMnHyperring {R : Type*} [CommRing R] {m n : ℕ}
    [m.AtLeastTwo] [n.AtLeastTwo] :
    CommKrasnerMnHyperring (DiscreteHyper R) m n where
  nmul_haddN v u := by
    have hn : 1 ≤ n := Nat.le_trans (by decide) (Nat.AtLeastTwo.prop (n := n))
    let P : R := (List.ofFn (fun i ↦ (v i).val)).tail.prod
    have hmul : ∀ x : DiscreteHyper R,
        NaryMul.nmul (Function.update v ⟨0, Nat.lt_of_lt_of_le (by decide)
          (Nat.AtLeastTwo.prop (n := n))⟩ x) = ⟨x.val * P⟩ := fun x ↦ by
      rw [nmul_eq]
      congr 1
      have hfn : (fun i : Fin n ↦ (Function.update v ⟨0, hn⟩ x i).val) =
          Function.update (fun i : Fin n ↦ (v i).val) ⟨0, hn⟩ x.val := by
        ext i; by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      rw [hfn, list_ofFn_update_zero hn, List.prod_cons]
    simp only [hmul, haddN_eq, Set.image_singleton]
    congr 1
    apply DiscreteHyper.ext
    have hmap : List.ofFn (fun j ↦ (⟨(u j).val * P⟩ : DiscreteHyper R).val) =
        (List.ofFn (fun j ↦ (u j).val)).map (· * P) := by
      dsimp only; rw [← List.ofFn_comp' (fun j ↦ (u j).val) (· * P)]
    rw [hmap, List.sum_map_mul_right, List.map_id']

section BinaryCalculus
variable {M : Type*} [Monoid M] {n : ℕ} [n.AtLeastTwo]

/-- In `DiscreteHyper M`, the derived binary product `nmulBin` agrees with `*`. -/
@[simp, grind =] theorem nmulBin_eq (x y : DiscreteHyper M) :
    CommKrasnerMnHyperring.nmulBin (n := n) x y = x * y := by
  have hn : 2 ≤ n := Nat.AtLeastTwo.prop
  rw [CommKrasnerMnHyperring.nmulBin_def, nmul_eq, comp_pairPad' DiscreteHyper.val,
    val_one, list_ofFn_pairPad hn, List.prod_cons, List.prod_cons, List.prod_replicate, one_pow,
    mul_one]
  rfl

/-- In `DiscreteHyper M`, the `n`-ary power `nmulPow a r` equals `a ^ r`. -/
@[simp, grind =] theorem nmulPow_eq (a : DiscreteHyper M) (r : ℕ) :
    CommKrasnerMnHyperring.nmulPow (n := n) a r = a ^ r := by
  induction r with
  | zero => simp
  | succ r ih => simp [ih, pow_succ]

/-- In `DiscreteHyper M`, the `l`-fold iterated `n`-ary product `iterNmul l v` equals the list
product `⟨(List.ofFn (fun i ↦ (v i).val)).prod⟩`. -/
@[simp, grind =] theorem iterNmul_eq :
    ∀ (l : ℕ) (v : Fin (l * (n - 1) + 1) → DiscreteHyper M),
      CommKrasnerMnHyperring.iterNmul (n := n) l v =
        ⟨(List.ofFn (fun i ↦ (v i).val)).prod⟩
  | 0, v => by
    have hof : List.ofFn (fun i : Fin (0 * (n - 1) + 1) ↦ (v i).val) = [(v 0).val] := by
      rw [List.ofFn_congr (by omega : 0 * (n - 1) + 1 = 1), List.ofFn_succ, List.ofFn_zero]; rfl
    rw [CommKrasnerMnHyperring.iterNmul_zero, hof, List.prod_cons, List.prod_nil, mul_one]
  | l + 1, v => by
    have hn : 2 ≤ n := Nat.AtLeastTwo.prop
    let pref : Fin (l * (n - 1) + 1) → DiscreteHyper M := fun i ↦ v ⟨i.val,
      Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ l)) 1)⟩
    have htail_lt : ∀ j : Fin (n - 1), l * (n - 1) + 1 + j.val < (l + 1) * (n - 1) + 1 :=
      fun j ↦ by have := j.isLt; rw [Nat.succ_mul]; omega
    let tail : Fin (n - 1) → M := fun j ↦ (v ⟨l * (n - 1) + 1 + j.val, htail_lt j⟩).val
    have ih := iterNmul_eq l pref
    rw [CommKrasnerMnHyperring.iterNmul_succ, nmul_eq]
    congr 1
    let w : Fin n → M := fun j ↦ if j.val = 0 then (List.ofFn (fun i ↦ (pref i).val)).prod
      else (v ⟨l * (n - 1) + j.val, by have := j.isLt; rw [Nat.succ_mul]; omega⟩).val
    have hw_eq : (fun j : Fin n ↦ (if j.val = 0 then CommKrasnerMnHyperring.iterNmul (n := n) l pref
        else v ⟨l * (n - 1) + j.val, by have := j.isLt; rw [Nat.succ_mul]; omega⟩).val) = w := by
      ext j; by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte, w, ih]
      · simp only [hj0, ↓reduceIte, w]
    have hw_cons : List.ofFn w = (List.ofFn (fun i ↦ (pref i).val)).prod :: List.ofFn tail := by
      rw [List.ofFn_congr (by omega : n = (n - 1) + 1) w, List.ofFn_succ]
      refine congrArg₂ List.cons (by simp [w]) (congrArg List.ofFn (funext fun j ↦ ?_))
      have hj := j.isLt
      simp [w, tail, Nat.add_comm 1 j.val, Nat.add_assoc]
    have hv_app : List.ofFn (fun i ↦ (v i).val) =
        List.ofFn (fun i ↦ (pref i).val) ++ List.ofFn tail := by
      have hlen : (l + 1) * (n - 1) + 1 = (l * (n - 1) + 1) + (n - 1) := by
        rw [Nat.succ_mul]; omega
      rw [List.ofFn_congr hlen (fun i ↦ (v i).val), ← List.ofFn_fin_append]
      refine congrArg List.ofFn (funext fun r ↦ ?_); have := r.isLt
      rcases lt_or_ge r.val (l * (n - 1) + 1) with hlt | hge
      · have hr : r = Fin.castAdd (n - 1) ⟨r.val, hlt⟩ := Fin.ext rfl
        rw [hr, Fin.append_left]; rfl
      · have hr : r = Fin.natAdd (l * (n - 1) + 1) ⟨r.val - (l * (n - 1) + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hr, Fin.append_right]; congr 1
    rw [hw_eq, hw_cons, List.prod_cons, hv_app, List.prod_append]

end BinaryCalculus

end DiscreteHyper

/-! ### Section 2: Binary-to-`(m, n)`-ary and `(m, n)`-ary-to-Binary Bridges -/

section HaddListBridgeHelpers

private lemma haddLeft_zero_eq {H : Type*} [Polygroup H] (S : Set H) :
    haddLeft (0 : H) S = S := by
  ext z; simp only [mem_haddLeft_iff, Polygroup.zero_hadd, Set.mem_singleton_iff]
  exact ⟨fun ⟨b, hb, hzb⟩ ↦ hzb ▸ hb, fun hz ↦ ⟨z, hz, rfl⟩⟩

private lemma haddList_nonempty {H : Type*} [Polygroup H] :
    ∀ l : List H, (haddList l).Nonempty
  | [] => ⟨0, by simp⟩
  | x :: xs => by
    obtain ⟨y, hy⟩ := haddList_nonempty xs
    obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x y
    exact ⟨z, by rw [Polygroup.haddList_cons]; exact mem_haddLeft_iff.mpr ⟨y, hy, hz⟩⟩

private lemma haddList_append {H : Type*} [Polygroup H] :
    ∀ l₁ l₂ : List H, haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂)
  | [], l₂ => by simp [haddLeft_zero_eq]
  | x :: xs, l₂ => by
    rw [List.cons_append, Polygroup.haddList_cons, haddList_append xs l₂,
      ← haddSet_singleton_left, ← AddMartyHypergroup.haddSet_assoc,
      haddSet_singleton_left, ← Polygroup.haddList_cons]

private lemma haddList_perm {H : Type*} [AddCanonicalHypergroup H] {l₁ l₂ : List H}
    (h : List.Perm l₁ l₂) : haddList l₁ = haddList l₂ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [Polygroup.haddList_cons, Polygroup.haddList_cons, ih]
  | swap x y l =>
    rw [Polygroup.haddList_cons, Polygroup.haddList_cons, Polygroup.haddList_cons,
      Polygroup.haddList_cons, ← haddSet_singleton_left y, ← haddSet_singleton_left x,
      ← haddSet_singleton_left x, ← haddSet_singleton_left y,
      ← AddMartyHypergroup.haddSet_assoc, AddCanonicalHypergroup.haddSet_comm {y} {x},
      AddMartyHypergroup.haddSet_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma haddList_replicate_zero {H : Type*} [Polygroup H] :
    ∀ k : ℕ, haddList (List.replicate k (0 : H)) = {0}
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, Polygroup.haddList_cons, haddList_replicate_zero k,
      haddLeft_zero_eq]

private lemma iUnion_haddSet_singleton {H : Type*} [HyperAdd H] (A S B : Set H) :
    (⋃ x ∈ S, haddSet (haddSet A {x}) B) = haddSet (haddSet A S) B := by
  ext z; simp only [Set.mem_iUnion, exists_prop, mem_haddSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, u, ⟨a, ha, y, hy, huy⟩, b, hb, hzub⟩
    exact ⟨u, ⟨a, ha, x, hx, hy ▸ huy⟩, b, hb, hzub⟩
  · rintro ⟨u, ⟨a, ha, x, hx, hux⟩, b, hb, hzub⟩
    exact ⟨x, hx, u, ⟨a, ha, x, rfl, hux⟩, b, hb, hzub⟩

private lemma haddList_outerSlice_innerSlice {H : Type*} [Polygroup H] {m : ℕ} (hm : 1 ≤ m)
    (i : Fin m) (v : Fin (m + (m - 1)) → H) :
    (⋃ x ∈ haddList (List.ofFn (NaryHyper.innerSlice m i v)),
        haddList (List.ofFn (NaryHyper.outerSlice m i x v))) = haddList (List.ofFn v) := by
  have houter : ∀ x : H, haddList (List.ofFn (NaryHyper.outerSlice m i x v)) =
      haddSet (haddSet (haddList ((List.ofFn v).take i.val)) {x})
        (haddList ((List.ofFn v).drop (i.val + m))) := fun x ↦ by
    rw [list_ofFn_outerSlice hm, haddList_append, haddList_append, haddList_singleton]
  simp_rw [houter]
  rw [iUnion_haddSet_singleton, ← haddList_append, list_ofFn_innerSlice hm, ← List.take_add,
    ← haddList_append, List.take_append_drop]

end HaddListBridgeHelpers

namespace CommKrasnerHyperring
open NaryHyper

/-- Every ordinary `CommKrasnerHyperring R` induces a `CommKrasnerMnHyperring R m n` for `2 ≤ m, n`
via `haddN v := haddList (List.ofFn v)` and `nmul v := (List.ofFn v).foldr (· * ·) 1`. -/
@[instance_reducible] def toCommKrasnerMnHyperring (R : Type*) [CommKrasnerHyperring R]
    (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] : CommKrasnerMnHyperring R m n where
  toZero := inferInstance
  toNeg := inferInstance
  toOne := inferInstance
  haddN v := haddList (List.ofFn v)
  two_le_m := Nat.AtLeastTwo.prop
  haddN_nonempty v := by exact haddList_nonempty (List.ofFn v)
  haddN_assoc i j v := by
    have hm : 1 ≤ m := Nat.le_trans (by decide) (Nat.AtLeastTwo.prop (n := m))
    rw [haddList_outerSlice_innerSlice hm i v, haddList_outerSlice_innerSlice hm j v]
  haddN_zero a := by
    have hm : 1 ≤ m := Nat.le_trans (by decide) (Nat.AtLeastTwo.prop (n := m))
    rw [list_ofFn_singlePad hm, Polygroup.haddList_cons, haddList_replicate_zero,
      haddLeft_singleton, Polygroup.hadd_zero]
  zero_mem_haddN_neg a := by
    have hm : 2 ≤ m := Nat.AtLeastTwo.prop
    rw [list_ofFn_pairPad hm, Polygroup.haddList_cons, Polygroup.haddList_cons,
      haddList_replicate_zero, haddLeft_singleton, Polygroup.hadd_zero, haddLeft_singleton]
    exact Polygroup.zero_mem_hadd_neg a
  neg_zero := Polygroup.neg_zero
  mem_haddN_rev {v z} hz i := by
    have hi_len : i.val < (List.ofFn v).length := by simp [i.isLt]
    have hperm : List.Perm (List.ofFn v) (v i :: (List.ofFn v).eraseIdx i.val) := by
      have h0 := (List.getElem_cons_eraseIdx_perm hi_len).symm
      rwa [List.getElem_ofFn] at h0
    have hmem : z ∈ haddList (v i :: (List.ofFn v).eraseIdx i.val) := by
      rwa [← haddList_perm hperm]
    rw [Polygroup.haddList_cons, mem_haddLeft_iff] at hmem
    rcases hmem with ⟨u, hu, hzu⟩
    have hrev := (Polygroup.mem_hadd_rev hzu).1
    have hneg_u : -u ∈ haddList ((List.ofFn (fun j ↦ -v j)).eraseIdx i.val) := by
      have hmap : ((List.ofFn v).eraseIdx i.val).map (- ·) =
          (List.ofFn (fun j ↦ -v j)).eraseIdx i.val := by
        rw [List.ofFn_comp' v (- ·), List.eraseIdx_map]
      rw [← hmap, ← AddCanonicalHypergroup.image_neg_haddList]
      exact ⟨u, hu, rfl⟩
    rw [list_ofFn_revVec, Polygroup.haddList_cons, mem_haddLeft_iff]
    exact ⟨-u, hneg_u, hrev⟩
  nmul v := (List.ofFn v).foldr (· * ·) 1
  nmul_assoc i j v := by
    rcases n with _ | n'
    · exact i.elim0
    · simp only [← List.prod_eq_foldr]
      rw [list_prod_outerSlice_innerSlice (Nat.succ_pos n') i v,
        list_prod_outerSlice_innerSlice (Nat.succ_pos n') j v]
  nmul_perm v σ := by
    simp only [← List.prod_eq_foldr, Fin.prod_ofFn]
    exact Equiv.prod_comp σ v
  two_le_n := Nat.AtLeastTwo.prop
  nmul_one i a := by
    simp only [← List.prod_eq_foldr, list_ofFn_update_const, List.prod_append, List.prod_cons,
      List.prod_replicate, one_pow, one_mul, mul_one]
  nmul_eq_zero_of_eq_zero {v i} hi := by
    simp only [← List.prod_eq_foldr]
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, hi⟩)
  nmul_haddN v u := by
    have hn : 1 ≤ n := Nat.le_trans (by decide) (Nat.AtLeastTwo.prop (n := n))
    let P : R := (List.ofFn v).tail.prod
    have hmul : ∀ x : R,
        (List.ofFn (Function.update v ⟨0, Nat.lt_of_lt_of_le (by decide)
          (Nat.AtLeastTwo.prop (n := n))⟩ x)).foldr (· * ·) 1 = x * P :=
      fun x ↦ by rw [← List.prod_eq_foldr, list_ofFn_update_zero hn, List.prod_cons]
    simp only [hmul, NonUnitalKrasnerHyperring.image_mul_right_haddList]
    congr 1
    rw [← List.ofFn_comp' u (· * P)]

/-- The derived binary multiplication of `CommKrasnerHyperring.toCommKrasnerMnHyperring` recovers
the original multiplication `*` on `R`. -/
@[simp] theorem toCommKrasnerMnHyperring_nmulBin_eq (R : Type*) [CommKrasnerHyperring R]
    (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] (x y : R) :
    @CommKrasnerMnHyperring.nmulBin R n
      (toCommKrasnerMnHyperring R m n).toNaryMul
      (toCommKrasnerMnHyperring R m n).toOne x y = x * y := by
  have hn : 2 ≤ n := Nat.AtLeastTwo.prop
  let instMn := toCommKrasnerMnHyperring R m n
  rw [@CommKrasnerMnHyperring.nmulBin_def R n instMn.toNaryMul instMn.toOne x y]
  change (List.ofFn (NaryHyper.pairPad (n := n) (1 : R) x y)).foldr (· * ·) 1 = x * y
  rw [← List.prod_eq_foldr, list_ofFn_pairPad hn, List.prod_cons, List.prod_cons,
    List.prod_replicate, one_pow, mul_one]

/-- The derived binary hyperaddition `haddN (pairPad 0 x y)` of
`CommKrasnerHyperring.toCommKrasnerMnHyperring` recovers `HyperAdd.hadd x y` on `R`. -/
@[simp] theorem toCommKrasnerMnHyperring_haddN_pairPad_eq (R : Type*) [CommKrasnerHyperring R]
    (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] (x y : R) :
    @NaryHyperAdd.haddN R m (toCommKrasnerMnHyperring R m n).toNaryHyperAdd
      (NaryHyper.pairPad (n := m) 0 x y) = HyperAdd.hadd x y := by
  have hm : 2 ≤ m := Nat.AtLeastTwo.prop
  change haddList (List.ofFn (NaryHyper.pairPad (n := m) (0 : R) x y)) = HyperAdd.hadd x y
  rw [list_ofFn_pairPad hm, Polygroup.haddList_cons, Polygroup.haddList_cons,
    haddList_replicate_zero, haddLeft_singleton, Polygroup.hadd_zero, haddLeft_singleton]

end CommKrasnerHyperring

namespace NaryHyper
namespace CommKrasnerMnHyperring

/-- Every commutative Krasner `(m, n)`-hyperring induces a derived binary `CommKrasnerHyperring`
via `hadd x y := haddN (pairPad 0 x y)` and `mul := nmulBin`. -/
@[instance_reducible] def toCommKrasnerHyperring (G : Type*) (m n : ℕ)
    [CommKrasnerMnHyperring G m n] : CommKrasnerHyperring G where
  hadd x y := NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x y)
  toZero := inferInstance
  toNeg := inferInstance
  toOne := inferInstance
  mul := nmulBin (n := n)
  npow r x := nmulPow (n := n) x r
  npow_zero := nmulPow_zero
  npow_succ r x := nmulPow_succ x r
  hadd_nonempty x y := CanonicalNaryHypergroup.haddN_nonempty _
  hadd_assoc a b c := by
    have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
    let v : Fin (m + (m - 1)) → G := fun r ↦
      if r.val = 0 then a else if r.val = 1 then b else if r.val = m then c else 0
    have hin0 : NaryHyper.innerSlice m ⟨0, by omega⟩ v = NaryHyper.pairPad 0 a b := by
      ext j; have := j.isLt; simp only [NaryHyper.innerSlice_apply, Nat.zero_add,
        NaryHyper.pairPad_apply, v]; split_ifs <;> first | rfl | omega
    have hout0 : ∀ u : G,
        NaryHyper.outerSlice m ⟨0, by omega⟩ u v = NaryHyper.pairPad (n := m) 0 u c := fun u ↦ by
      ext k; have := k.isLt; simp only [NaryHyper.outerSlice_apply, NaryHyper.pairPad_apply, v]
      split_ifs <;> first | rfl | omega
    have hin1 : NaryHyper.innerSlice m ⟨1, by omega⟩ v =
        NaryHyper.pairPad 0 b c ∘ Equiv.swap ⟨1, by omega⟩ ⟨m - 1, by omega⟩ := by
      ext j; have := j.isLt
      simp only [NaryHyper.innerSlice_apply, Function.comp_apply, NaryHyper.pairPad_apply, v]
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hne01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        have hne0m : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [hj_eq, Equiv.swap_apply_of_ne_of_ne hne01 hne0m]; simp
      · rcases eq_or_ne j.val (m - 1) with hjm | hjm
        · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext hjm
          rw [hj_eq, Equiv.swap_apply_right]
          simp [show 1 + (m - 1) = m by omega, show ¬ m = 0 by omega, show ¬ m = 1 by omega]
        · rcases eq_or_ne j.val 1 with hj1 | hj1
          · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
            have hge3 : 3 ≤ m := by omega
            rw [hj_eq, Equiv.swap_apply_left]
            simp [show ¬ m - 1 = 0 by omega, show ¬ m - 1 = 1 by omega,
              show ¬ (1 + 1 : ℕ) = m by omega]
          · have hne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hj1 (congrArg Fin.val h)
            have hnem : j ≠ ⟨m - 1, by omega⟩ := fun h ↦ hjm (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hnem]
            simp [hj0, hj1, show ¬ 1 + j.val = m by omega]
    have hout1 : ∀ w : G,
        NaryHyper.outerSlice m ⟨1, by omega⟩ w v = NaryHyper.pairPad (n := m) 0 a w := fun w ↦ by
      ext k; have := k.isLt; simp only [NaryHyper.outerSlice_apply, NaryHyper.pairPad_apply, v]
      split_ifs <;> first | rfl | omega
    have hassoc := CanonicalNaryHypergroup.haddN_assoc ⟨0, by omega⟩ ⟨1, by omega⟩ v
    rw [hin0, hin1, CanonicalNaryHypergroup.haddN_perm] at hassoc
    have hL : (⋃ u ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a b),
          NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 u c)) =
        ⋃ u ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a b),
          NaryHyperAdd.haddN (NaryHyper.outerSlice m ⟨0, by omega⟩ u v) := by
      simp_rw [hout0]
    have hR : (⋃ w ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 b c),
          NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a w)) =
        ⋃ w ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 b c),
          NaryHyperAdd.haddN (NaryHyper.outerSlice m ⟨1, by omega⟩ w v) := by
      simp_rw [hout1]
    change (⋃ u ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a b),
        NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 u c)) =
      ⋃ w ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 b c),
        NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a w)
    rw [hL, hR, hassoc]
  zero_hadd x := by
    have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
    have hupd : NaryHyper.pairPad (n := m) 0 0 x =
        Function.update (fun _ ↦ (0 : G)) ⟨1, by omega⟩ x := by
      ext j; rcases j with ⟨_ | _ | j, _⟩ <;> simp
    rw [hupd, CanonicalNaryHypergroup.haddN_zero_at]
  hadd_zero x := by
    rw [NaryHyper.pairPad_right_eq, CanonicalNaryHypergroup.haddN_zero]
  mem_hadd_rev {x y z} hz := by
    have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
    refine ⟨?_, ?_⟩
    · have h0 := CanonicalNaryHypergroup.mem_haddN_rev hz ⟨0, by omega⟩
      have hvec : NaryHyper.revVec ⟨0, by omega⟩ z
            (fun j ↦ -(NaryHyper.pairPad (n := m) 0 x y j)) =
          NaryHyper.pairPad 0 z (-y) := by
        ext k; rcases k with ⟨_ | _ | k, _⟩ <;> simp
      have hp0 : NaryHyper.pairPad (n := m) 0 x y ⟨0, by omega⟩ = x := by simp
      rwa [hp0, hvec] at h0
    · have h1 := CanonicalNaryHypergroup.mem_haddN_rev hz ⟨1, by omega⟩
      have hvec : NaryHyper.revVec ⟨1, by omega⟩ z
            (fun j ↦ -(NaryHyper.pairPad (n := m) 0 x y j)) =
          NaryHyper.pairPad 0 z (-x) := by
        ext k; rcases k with ⟨_ | _ | k, _⟩ <;> simp
      have hp1 : NaryHyper.pairPad (n := m) 0 x y ⟨1, by omega⟩ = y := by simp
      rwa [hp1, hvec, ← NaryHyper.pairPad_comp_swap_zero_one hm 0 (-x) z,
        CanonicalNaryHypergroup.haddN_perm] at h1
  hadd_comm x y := by
    have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
    rw [← NaryHyper.pairPad_comp_swap_zero_one hm, CanonicalNaryHypergroup.haddN_perm]
  mul_assoc := nmulBin_assoc
  mul_comm := nmulBin_comm
  one_mul := one_nmulBin
  mul_one := nmulBin_one
  zero_mul := zero_nmulBin
  mul_zero := nmulBin_zero
  mul_hadd x y z := by
    change (nmulBin (n := n) x ·) '' NaryHyperAdd.haddN (NaryHyper.pairPad 0 y z) =
      NaryHyperAdd.haddN (NaryHyper.pairPad 0 (nmulBin (n := n) x y) (nmulBin (n := n) x z))
    rw [nmulBin_haddN, comp_pairPad' (nmulBin (n := n) x), nmulBin_zero]
  hadd_mul x y z := by
    change (nmulBin (n := n) · z) '' NaryHyperAdd.haddN (NaryHyper.pairPad 0 x y) =
      NaryHyperAdd.haddN (NaryHyper.pairPad 0 (nmulBin (n := n) x z) (nmulBin (n := n) y z))
    rw [haddN_nmulBin, comp_pairPad' (nmulBin (n := n) · z), zero_nmulBin]

end CommKrasnerMnHyperring

/-- Nontrivial commutative Krasner `(2, 3)`-hyperring witness via `DiscreteHyper ℤ`. -/
theorem exists_commKrasnerMnHyperring :
    ∃ R : Type, Nontrivial R ∧ Nonempty (CommKrasnerMnHyperring R 2 3) :=
  ⟨DiscreteHyper ℤ, inferInstance, ⟨inferInstance⟩⟩

end NaryHyper

/-! ### Section 3: Direct Products of `(m, n)`-Hyperstructures (`Prod`) -/

namespace Prod
open NaryHyper

section HyperAdd
variable {G H : Type*} {m : ℕ} [NaryHyperAdd G m] [NaryHyperAdd H m]

/-- Componentwise `m`-ary hyperaddition on `G × H`. -/
instance instNaryHyperAdd : NaryHyperAdd (G × H) m where
  haddN v := NaryHyperAdd.haddN (fun i ↦ (v i).1) ×ˢ NaryHyperAdd.haddN (fun i ↦ (v i).2)

/-- Membership characterization for `m`-ary hyperaddition on `G × H`. -/
@[simp, grind =] theorem mem_haddN_iff {v : Fin m → G × H} {z : G × H} :
    z ∈ NaryHyperAdd.haddN v ↔
      z.1 ∈ NaryHyperAdd.haddN (fun i ↦ (v i).1) ∧
        z.2 ∈ NaryHyperAdd.haddN (fun i ↦ (v i).2) := Iff.rfl

/-- Characterization of `m`-ary hyperaddition on `G × H` as a Cartesian product `×ˢ`. -/
theorem haddN_eq (v : Fin m → G × H) :
    NaryHyperAdd.haddN v =
      NaryHyperAdd.haddN (fun i ↦ (v i).1) ×ˢ NaryHyperAdd.haddN (fun i ↦ (v i).2) := rfl

end HyperAdd

section Mul
variable {G H : Type*} {n : ℕ}

/-- Componentwise `n`-ary multiplication on `G × H`. -/
instance instNaryMul [NaryMul G n] [NaryMul H n] : NaryMul (G × H) n where
  nmul v := (NaryMul.nmul (fun i ↦ (v i).1), NaryMul.nmul (fun i ↦ (v i).2))

/-- Evaluation of `n`-ary multiplication on `G × H`. -/
@[simp, grind =] theorem nmul_eq [NaryMul G n] [NaryMul H n] (v : Fin n → G × H) :
    NaryMul.nmul v = (NaryMul.nmul (fun i ↦ (v i).1), NaryMul.nmul (fun i ↦ (v i).2)) := rfl

end Mul

private lemma mem_iUnion_haddN_prod {G H : Type*} {m : ℕ}
    [NaryHyperAdd G m] [NaryHyperAdd H m]
    (i : Fin m) (v : Fin (m + (m - 1)) → G × H) (z : G × H) :
    z ∈ (⋃ x ∈ NaryHyperAdd.haddN (NaryHyper.innerSlice m i v),
        NaryHyperAdd.haddN (NaryHyper.outerSlice m i x v)) ↔
      z.1 ∈ (⋃ x₁ ∈ NaryHyperAdd.haddN (NaryHyper.innerSlice m i (fun r ↦ (v r).1)),
          NaryHyperAdd.haddN (NaryHyper.outerSlice m i x₁ (fun r ↦ (v r).1))) ∧
        z.2 ∈ (⋃ x₂ ∈ NaryHyperAdd.haddN (NaryHyper.innerSlice m i (fun r ↦ (v r).2)),
          NaryHyperAdd.haddN (NaryHyper.outerSlice m i x₂ (fun r ↦ (v r).2))) := by
  simp only [Set.mem_iUnion, exists_prop, mem_haddN_iff, comp_innerSlice', comp_outerSlice']
  constructor
  · rintro ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hz₁, hz₂⟩
    exact ⟨⟨x₁, hx₁, hz₁⟩, ⟨x₂, hx₂, hz₂⟩⟩
  · rintro ⟨⟨x₁, hx₁, hz₁⟩, ⟨x₂, hx₂, hz₂⟩⟩
    exact ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, hz₁, hz₂⟩

/-- Direct product of canonical `m`-ary hypergroups. -/
instance instCanonicalNaryHypergroup {G H : Type*} {m : ℕ}
    [CanonicalNaryHypergroup G m] [CanonicalNaryHypergroup H m] :
    CanonicalNaryHypergroup (G × H) m where
  two_le_m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  haddN_nonempty v := by
    obtain ⟨a, ha⟩ := CanonicalNaryHypergroup.haddN_nonempty (fun i ↦ (v i).1)
    obtain ⟨b, hb⟩ := CanonicalNaryHypergroup.haddN_nonempty (fun i ↦ (v i).2)
    exact ⟨(a, b), ha, hb⟩
  haddN_assoc i j v := by
    ext z
    rw [mem_iUnion_haddN_prod, mem_iUnion_haddN_prod,
      CanonicalNaryHypergroup.haddN_assoc i j (fun r ↦ (v r).1),
      CanonicalNaryHypergroup.haddN_assoc i j (fun r ↦ (v r).2)]
  haddN_zero a := by
    ext z
    simp only [mem_haddN_iff, Set.mem_singleton_iff, Prod.ext_iff, comp_singlePad', Prod.fst_zero,
      Prod.snd_zero, CanonicalNaryHypergroup.haddN_zero]
  zero_mem_haddN_neg a := by
    rw [mem_haddN_iff, comp_pairPad' Prod.fst, comp_pairPad' Prod.snd, Prod.fst_zero,
      Prod.snd_zero, Prod.fst_neg, Prod.snd_neg]
    exact ⟨CanonicalNaryHypergroup.zero_mem_haddN_neg a.1,
      CanonicalNaryHypergroup.zero_mem_haddN_neg a.2⟩
  neg_zero := Prod.ext CanonicalNaryHypergroup.neg_zero CanonicalNaryHypergroup.neg_zero
  mem_haddN_rev {v z} hz i := by
    rw [mem_haddN_iff] at hz ⊢
    rw [comp_revVec' Prod.fst, comp_revVec' Prod.snd]
    exact ⟨CanonicalNaryHypergroup.mem_haddN_rev hz.1 i,
      CanonicalNaryHypergroup.mem_haddN_rev hz.2 i⟩

/-- Direct product of `n`-ary semigroups. -/
instance instNarySemigroup {G H : Type*} {n : ℕ} [NarySemigroup G n] [NarySemigroup H n] :
    NarySemigroup (G × H) n where
  nmul_assoc i j v := by
    apply Prod.ext <;> simp only [nmul_eq, comp_innerSlice', comp_outerSlice']
    · exact NarySemigroup.nmul_assoc i j (fun r ↦ (v r).1)
    · exact NarySemigroup.nmul_assoc i j (fun r ↦ (v r).2)

/-- Direct product of commutative `n`-ary semigroups. -/
instance instCommNarySemigroup {G H : Type*} {n : ℕ}
    [NarySemigroup G n] [CommNarySemigroup G n]
    [NarySemigroup H n] [CommNarySemigroup H n] :
    CommNarySemigroup (G × H) n where
  nmul_perm v σ := Prod.ext
    (CommNarySemigroup.nmul_perm (fun i ↦ (v i).1) σ)
    (CommNarySemigroup.nmul_perm (fun i ↦ (v i).2) σ)

/-- Direct product of `n`-ary monoids with zero. -/
instance instNaryMonoidWithZero {G H : Type*} {n : ℕ}
    [Zero G] [NaryMonoidWithZero G n] [Zero H] [NaryMonoidWithZero H n] :
    NaryMonoidWithZero (G × H) n where
  two_le_n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  nmul_one i a := by
    apply Prod.ext
    · have h1 : (fun k : Fin n ↦ (Function.update (fun _ ↦ (1 : G × H)) i a k).1) =
          Function.update (fun _ ↦ (1 : G)) i a.1 := by
        ext k; by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      rw [nmul_eq, h1, NaryMonoidWithZero.nmul_one]
    · have h2 : (fun k : Fin n ↦ (Function.update (fun _ ↦ (1 : G × H)) i a k).2) =
          Function.update (fun _ ↦ (1 : H)) i a.2 := by
        ext k; by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      rw [nmul_eq, h2, NaryMonoidWithZero.nmul_one]
  nmul_eq_zero_of_eq_zero {v i} hi := Prod.ext
    (NaryMonoidWithZero.nmul_eq_zero_of_eq_zero (congrArg Prod.fst hi))
    (NaryMonoidWithZero.nmul_eq_zero_of_eq_zero (congrArg Prod.snd hi))

/-- Direct product of commutative Krasner `(m, n)`-hyperrings. -/
instance instCommKrasnerMnHyperring {G H : Type*} {m n : ℕ}
    [CommKrasnerMnHyperring G m n] [CommKrasnerMnHyperring H m n] :
    CommKrasnerMnHyperring (G × H) m n where
  nmul_haddN v u := by
    have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
    let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
    have hupd1 : ∀ x : G × H,
        (fun k : Fin n ↦ (Function.update v i₀ x k).1) =
          Function.update (fun k ↦ (v k).1) i₀ x.1 := fun x ↦ by
      ext k; by_cases hk : k = i₀
      · subst hk; simp
      · simp [hk]
    have hupd2 : ∀ x : G × H,
        (fun k : Fin n ↦ (Function.update v i₀ x k).2) =
          Function.update (fun k ↦ (v k).2) i₀ x.2 := fun x ↦ by
      ext k; by_cases hk : k = i₀
      · subst hk; simp
      · simp [hk]
    have hdist1 := CommKrasnerMnHyperring.nmul_haddN (fun k ↦ (v k).1) (fun j ↦ (u j).1)
    have hdist2 := CommKrasnerMnHyperring.nmul_haddN (fun k ↦ (v k).2) (fun j ↦ (u j).2)
    ext z
    simp only [Set.mem_image, mem_haddN_iff, nmul_eq]
    constructor
    · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 : (fun i ↦ (Function.update v i₀ x i).1) =
            Function.update (fun k ↦ (v k).1) i₀ x.1 := hupd1 x
        have h2 : (fun j ↦ NaryMul.nmul (fun i ↦ (Function.update v i₀ (u j) i).1)) =
            (fun j ↦ NaryMul.nmul (Function.update (fun k ↦ (v k).1) i₀ (u j).1)) := by
          ext j; rw [hupd1 (u j)]
        change NaryMul.nmul (fun i ↦ (Function.update v i₀ x i).1) ∈
          NaryHyperAdd.haddN (fun j ↦ NaryMul.nmul (fun i ↦ (Function.update v i₀ (u j) i).1))
        rw [h1, h2, ← hdist1]
        exact ⟨x.1, hx₁, rfl⟩
      · have h1 : (fun i ↦ (Function.update v i₀ x i).2) =
            Function.update (fun k ↦ (v k).2) i₀ x.2 := hupd2 x
        have h2 : (fun j ↦ NaryMul.nmul (fun i ↦ (Function.update v i₀ (u j) i).2)) =
            (fun j ↦ NaryMul.nmul (Function.update (fun k ↦ (v k).2) i₀ (u j).2)) := by
          ext j; rw [hupd2 (u j)]
        change NaryMul.nmul (fun i ↦ (Function.update v i₀ x i).2) ∈
          NaryHyperAdd.haddN (fun j ↦ NaryMul.nmul (fun i ↦ (Function.update v i₀ (u j) i).2))
        rw [h1, h2, ← hdist2]
        exact ⟨x.2, hx₂, rfl⟩
    · rintro ⟨hz₁, hz₂⟩
      have h2₁ : (fun j ↦ NaryMul.nmul (fun i ↦ (Function.update v i₀ (u j) i).1)) =
          (fun j ↦ NaryMul.nmul (Function.update (fun k ↦ (v k).1) i₀ (u j).1)) := by
        ext j; rw [hupd1 (u j)]
      have h2₂ : (fun j ↦ NaryMul.nmul (fun i ↦ (Function.update v i₀ (u j) i).2)) =
          (fun j ↦ NaryMul.nmul (Function.update (fun k ↦ (v k).2) i₀ (u j).2)) := by
        ext j; rw [hupd2 (u j)]
      change z.1 ∈ NaryHyperAdd.haddN
        (fun j ↦ NaryMul.nmul (fun i ↦ (Function.update v i₀ (u j) i).1)) at hz₁
      change z.2 ∈ NaryHyperAdd.haddN
        (fun j ↦ NaryMul.nmul (fun i ↦ (Function.update v i₀ (u j) i).2)) at hz₂
      rw [h2₁, ← hdist1] at hz₁
      rw [h2₂, ← hdist2] at hz₂
      rcases hz₁ with ⟨x₁, hx₁, hzx₁⟩
      rcases hz₂ with ⟨x₂, hx₂, hzx₂⟩
      refine ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, Prod.ext ?_ ?_⟩
      · rw [hupd1 (x₁, x₂)]; exact hzx₁
      · rw [hupd2 (x₁, x₂)]; exact hzx₂

section BinaryCalculus
variable {G H : Type*} {n : ℕ}

/-- Componentwise formula for `nmulBin` on a direct product `G × H`. -/
@[simp, grind =] theorem nmulBin_eq [NaryMul G n] [One G] [NaryMul H n] [One H]
    (p q : G × H) :
    CommKrasnerMnHyperring.nmulBin (n := n) p q =
      (CommKrasnerMnHyperring.nmulBin (n := n) p.1 q.1,
        CommKrasnerMnHyperring.nmulBin (n := n) p.2 q.2) := by
  apply Prod.ext <;> simp only [CommKrasnerMnHyperring.nmulBin_def, nmul_eq]
  · rw [comp_pairPad' Prod.fst]; rfl
  · rw [comp_pairPad' Prod.snd]; rfl

/-- Componentwise formula for `nmulPow` on a direct product `G × H`. -/
@[simp, grind =] theorem nmulPow_eq [NaryMul G n] [One G] [NaryMul H n] [One H]
    (p : G × H) (r : ℕ) :
    CommKrasnerMnHyperring.nmulPow (n := n) p r =
      (CommKrasnerMnHyperring.nmulPow (n := n) p.1 r,
        CommKrasnerMnHyperring.nmulPow (n := n) p.2 r) := by
  induction r with
  | zero => simp; rfl
  | succ r ih => simp [ih]

/-- Componentwise formula for `iterNmul` on a direct product `G × H`. -/
@[simp, grind =] theorem iterNmul_eq [NaryMul G n] [NaryMul H n] :
    ∀ (l : ℕ) (v : Fin (l * (n - 1) + 1) → G × H),
      CommKrasnerMnHyperring.iterNmul (n := n) l v =
        (CommKrasnerMnHyperring.iterNmul (n := n) l (fun i ↦ (v i).1),
          CommKrasnerMnHyperring.iterNmul (n := n) l (fun i ↦ (v i).2))
  | 0, v => rfl
  | l + 1, v => by
    have ih := fun u ↦ iterNmul_eq l u
    apply Prod.ext <;> simp only [CommKrasnerMnHyperring.iterNmul_succ, nmul_eq]
    · congr 1; ext j; split_ifs <;> simp [ih]
    · congr 1; ext j; split_ifs <;> simp [ih]

end BinaryCalculus

end Prod

end
