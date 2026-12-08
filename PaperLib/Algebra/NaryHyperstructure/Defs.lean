module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.GroupTheory.Perm.Fin

/-!
# `(m, n)`-ary Hyperoperations, Canonical `m`-ary Hypergroups, and Krasner `(m, n)`-Hyperrings

This module develops foundational algebraic infrastructure for `(m, n)`-ary hyperstructures:

1. **Tuple and setwise lifting helpers (`NaryHyper`)**: padded tuples `singlePad` and `pairPad`,
   associativity slices `innerSlice` and `outerSlice`, reversibility vector `revVec`, and
   setwise liftings `setEvalN` and `mulSetN` with `@[simp, grind =]` / `@[simp]` evaluation APIs.
2. **Canonical `m`-ary hypergroups (`NaryHyperAdd`, `haddNSet`, `CanonicalNaryHypergroup`)**:
   `m`-ary hyperaddition (`2 ≤ m`) with scalar identity `0`, unique inverses, and reversibility,
   deriving full permutation invariance (`haddN_perm`), all-slot scalar neutrality
   (`haddN_zero_at`), involutive negation (`instInvolutiveNeg`, `neg_neg`), pair-pad inverse
   uniqueness (`zero_mem_haddN_pairPad_iff`), reproduction (`haddN_reprod`), setwise associativity
   and permutation invariance (`haddNSet_assoc`, `haddNSet_perm`), and negation distributivity
   (`image_neg_haddN`).
3. **`n`-ary multiplication (`NaryMul`, `nmulSet`, `NarySemigroup`, `CommNarySemigroup`,
   `NaryMonoidWithZero`)**: associative and commutative `n`-ary multiplication with identity `1`
   and absorbing `0`.
4. **Commutative Krasner `(m, n)`-hyperrings (`CommKrasnerMnHyperring`)**: all-slot distributivity
   (`nmul_haddN_at`), sign absorption (`nmul_neg_at`), induced binary multiplication `nmulBin`
   with `CommMonoidWithZero`-style and distributive calculus, `List.ofFn`-fold decomposition
   (`nmul_eq_list_foldr`), iterated products `iterNmul`, and `n`-ary powers `nmulPow`.

## Main declarations
- `NaryHyper.singlePad`, `NaryHyper.pairPad`, `NaryHyper.innerSlice`, `NaryHyper.outerSlice`,
  `NaryHyper.revVec`, `NaryHyper.setEvalN`, `NaryHyper.mulSetN`
- `NaryHyper.NaryHyperAdd`, `NaryHyper.haddNSet`, `NaryHyper.CanonicalNaryHypergroup`,
  `NaryHyper.CanonicalNaryHypergroup.haddN_perm`,
  `NaryHyper.CanonicalNaryHypergroup.haddN_zero_at`,
  `NaryHyper.CanonicalNaryHypergroup.instInvolutiveNeg`,
  `NaryHyper.CanonicalNaryHypergroup.neg_neg`,
  `NaryHyper.CanonicalNaryHypergroup.zero_mem_haddN_pairPad_iff`,
  `NaryHyper.CanonicalNaryHypergroup.haddN_reprod`,
  `NaryHyper.CanonicalNaryHypergroup.haddNSet_assoc`,
  `NaryHyper.CanonicalNaryHypergroup.haddNSet_perm`,
  `NaryHyper.CanonicalNaryHypergroup.image_neg_haddN`
- `NaryHyper.NaryMul`, `NaryHyper.nmulSet`, `NaryHyper.NarySemigroup`,
  `NaryHyper.CommNarySemigroup`, `NaryHyper.NaryMonoidWithZero`
- `NaryHyper.CommKrasnerMnHyperring`, `NaryHyper.CommKrasnerMnHyperring.nmul_haddN_at`,
  `NaryHyper.CommKrasnerMnHyperring.nmul_neg_at`, `NaryHyper.CommKrasnerMnHyperring.nmulBin`,
  `NaryHyper.CommKrasnerMnHyperring.nmul_eq_list_foldr`,
  `NaryHyper.CommKrasnerMnHyperring.iterNmul`, `NaryHyper.CommKrasnerMnHyperring.nmulPow`
-/

@[expose] public section

/-! ### Section 1: Tuple Helpers and Setwise Liftings (`NaryHyper`) -/

namespace NaryHyper

section Tuples
variable {α β : Type*} {n : ℕ}

/-- The `n`-tuple `(a, e, ..., e)` placing `a` at index `0` and padding remaining slots with `e`. -/
def singlePad (e a : α) : Fin n → α := fun j ↦ if j.val = 0 then a else e

/-- Pointwise evaluation of `NaryHyper.singlePad`. -/
@[simp, grind =] lemma singlePad_apply (e a : α) (j : Fin n) :
    singlePad e a j = if j.val = 0 then a else e := rfl

/-- Padding `e` with `e` yields the constant `e` tuple. -/
@[simp, grind =] lemma singlePad_self (e : α) :
    singlePad (n := n) e e = fun _ ↦ e := by ext j; simp

/-- Composition commutes with `NaryHyper.singlePad`. -/
lemma comp_singlePad (f : α → β) (e a : α) :
    f ∘ singlePad (n := n) e a = singlePad (f e) (f a) := by
  ext j; simp only [Function.comp_apply, singlePad_apply]; split_ifs <;> rfl

/-- The `n`-tuple `(a, b, e, ..., e)` placing `a` at `0`, `b` at `1`, and `e` elsewhere. -/
def pairPad (e a b : α) : Fin n → α :=
  fun j ↦ if j.val = 0 then a else if j.val = 1 then b else e

/-- Pointwise evaluation of `NaryHyper.pairPad`. -/
@[simp, grind =] lemma pairPad_apply (e a b : α) (j : Fin n) :
    pairPad e a b j = if j.val = 0 then a else if j.val = 1 then b else e := rfl

/-- Setting the second entry of `pairPad` equal to the padding value recovers `singlePad`. -/
@[simp, grind =] lemma pairPad_right_eq (e a : α) :
    pairPad (n := n) e a e = singlePad e a := by
  ext j; simp only [pairPad_apply, singlePad_apply]; split_ifs <;> rfl

/-- When `2 ≤ n`, `pairPad e a b` updates slot `1` of `singlePad e a` to `b`. -/
lemma pairPad_eq_update_singlePad (hn : 2 ≤ n) (e a b : α) :
    pairPad (n := n) e a b = Function.update (singlePad e a) ⟨1, by omega⟩ b := by
  ext j; simp only [pairPad_apply, Function.update_apply, singlePad_apply, Fin.ext_iff]
  split_ifs <;> simp_all

/-- Swapping slots `0` and `1` in `pairPad e a b` yields `pairPad e b a`. -/
lemma pairPad_comp_swap_zero_one (hn : 2 ≤ n) (e a b : α) :
    pairPad (n := n) e a b ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ = pairPad e b a := by
  ext j; simp only [Function.comp_apply, pairPad_apply, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all

/-- Composition commutes with `NaryHyper.pairPad`. -/
lemma comp_pairPad (f : α → β) (e a b : α) :
    f ∘ pairPad (n := n) e a b = pairPad (f e) (f a) (f b) := by
  ext j; simp only [Function.comp_apply, pairPad_apply]; split_ifs <;> rfl

/-- Inner `n`-tuple `(v i, ..., v (i + n - 1))` extracted from `v : Fin (n + (n - 1)) → α`. -/
def innerSlice (n : ℕ) (i : Fin n) (v : Fin (n + (n - 1)) → α) : Fin n → α :=
  fun j ↦ v ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

/-- Pointwise evaluation of `NaryHyper.innerSlice`. -/
@[simp, grind =] lemma innerSlice_apply (n : ℕ) (i : Fin n) (v : Fin (n + (n - 1)) → α)
    (j : Fin n) :
    innerSlice n i v j = v ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ := rfl

/-- Composition commutes with `NaryHyper.innerSlice`. -/
lemma comp_innerSlice (n : ℕ) (i : Fin n) (f : α → β) (v : Fin (n + (n - 1)) → α) :
    f ∘ innerSlice n i v = innerSlice n i (f ∘ v) := rfl

/-- Outer `n`-tuple collapsing the `n`-element block at `i` in `v : Fin (n + (n - 1)) → α`
to `y : α`. -/
def outerSlice (n : ℕ) (i : Fin n) (y : α) (v : Fin (n + (n - 1)) → α) : Fin n → α :=
  fun k ↦
    if k.val < i.val then v ⟨k.val, by have := i.isLt; omega⟩
    else if k.val = i.val then y
    else v ⟨k.val + (n - 1), by have := i.isLt; have := k.isLt; omega⟩

/-- Pointwise evaluation of `NaryHyper.outerSlice`. -/
@[simp, grind =] lemma outerSlice_apply (n : ℕ) (i : Fin n) (y : α)
    (v : Fin (n + (n - 1)) → α) (k : Fin n) :
    outerSlice n i y v k =
      if k.val < i.val then v ⟨k.val, by have := i.isLt; omega⟩
      else if k.val = i.val then y
      else v ⟨k.val + (n - 1), by have := i.isLt; have := k.isLt; omega⟩ := rfl

/-- Evaluation of `NaryHyper.outerSlice` strictly before `i`. -/
lemma outerSlice_of_lt {n : ℕ} {i k : Fin n} (y : α) (v : Fin (n + (n - 1)) → α)
    (hk : k.val < i.val) :
    outerSlice n i y v k = v ⟨k.val, by have := i.isLt; omega⟩ := by simp [hk]

/-- Evaluation of `NaryHyper.outerSlice` at the collapsed slot `i`. -/
lemma outerSlice_self (n : ℕ) (i : Fin n) (y : α) (v : Fin (n + (n - 1)) → α) :
    outerSlice n i y v i = y := by simp

/-- Evaluation of `NaryHyper.outerSlice` strictly after `i`. -/
lemma outerSlice_of_gt {n : ℕ} {i k : Fin n} (y : α) (v : Fin (n + (n - 1)) → α)
    (hk : i.val < k.val) :
    outerSlice n i y v k = v ⟨k.val + (n - 1), by have := i.isLt; have := k.isLt; omega⟩ := by
  have h1 : ¬ k.val < i.val := by omega
  have h2 : k.val ≠ i.val := by omega
  simp [h1, h2]

/-- Updating slot `i` of `outerSlice n i y v` to `z` produces `outerSlice n i z v`. -/
@[simp, grind =] lemma update_outerSlice (n : ℕ) (i : Fin n) (y z : α)
    (v : Fin (n + (n - 1)) → α) :
    Function.update (outerSlice n i y v) i z = outerSlice n i z v := by
  ext k; by_cases hki : k = i
  · subst hki; simp
  · simp [Function.update_of_ne hki, Fin.val_ne_iff.mpr hki]

/-- Composition commutes with `NaryHyper.outerSlice`. -/
lemma comp_outerSlice (n : ℕ) (i : Fin n) (f : α → β) (y : α)
    (v : Fin (n + (n - 1)) → α) :
    f ∘ outerSlice n i y v = outerSlice n i (f y) (f ∘ v) := by
  ext k; simp only [Function.comp_apply, outerSlice_apply]; split_ifs <;> rfl

/-- Reversibility `n`-tuple `(x, v 0, ..., v (i - 1), v (i + 1), ..., v (n - 1))`. -/
def revVec (i : Fin n) (x : α) (v : Fin n → α) : Fin n → α :=
  fun j ↦
    if j.val = 0 then x
    else if j.val ≤ i.val then v ⟨j.val - 1, by have := i.isLt; omega⟩
    else v j

/-- Pointwise evaluation of `NaryHyper.revVec`. -/
@[simp, grind =] lemma revVec_apply (i : Fin n) (x : α) (v : Fin n → α) (j : Fin n) :
    revVec i x v j =
      if j.val = 0 then x
      else if j.val ≤ i.val then v ⟨j.val - 1, by have := i.isLt; omega⟩
      else v j := rfl

/-- At slot `i` with `i.val = 0`, `revVec i x v` equals `Function.update v i x`. -/
lemma revVec_slot_zero {i : Fin n} (hi : i.val = 0) (x : α) (v : Fin n → α) :
    revVec i x v = Function.update v i x := by
  ext j; by_cases hj : j.val = 0
  · have hji : j = i := Fin.ext (hj.trans hi.symm); subst hji; simp [hj]
  · have hji : j ≠ i := fun h ↦ hj (by rw [h, hi])
    simp [hj, show ¬ j.val ≤ i.val by omega, Function.update_of_ne hji]

/-- When `2 ≤ n`, moving slot `1` to the front swaps slots `0` and `1`. -/
lemma revVec_one_self (hn : 2 ≤ n) (v : Fin n → α) :
    revVec ⟨1, by omega⟩ (v ⟨1, by omega⟩) v =
      v ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  ext j; rcases j with ⟨_ | _ | j, hj⟩ <;> simp [Equiv.swap_apply_def, Fin.ext_iff]

/-- When `1 ≤ n`, moving the last slot to the front equals rotating `v` right by one. -/
lemma revVec_last_self (hn : 1 ≤ n) (v : Fin n → α) :
    revVec ⟨n - 1, by omega⟩ (v ⟨n - 1, by omega⟩) v = v ∘ ⇑(finRotate n).symm := by
  rcases n with _ | n'; · omega
  ext j; rw [Function.comp_apply, finRotate_symm_apply]; by_cases hj : j = 0
  · subst hj; simp only [revVec_apply, Fin.val_zero, ↓reduceIte]
    have h01 : (0 - 1 : Fin (n' + 1)) = ⟨n', Nat.lt_succ_self n'⟩ := by
      ext; simp only [zero_sub, Fin.coe_neg_one]
    rw [h01]; rfl
  · have hj0 : j.val ≠ 0 := Fin.val_ne_zero_iff.mpr hj
    have hji : j.val ≤ n' := Nat.lt_succ_iff.mp j.isLt
    simp only [revVec_apply, hj0, ↓reduceIte, Nat.add_sub_cancel, hji]
    congr 1; ext; exact (Fin.val_sub_one_of_ne_zero hj).symm

/-- Composition commutes with `NaryHyper.revVec`. -/
lemma comp_revVec (f : α → β) (i : Fin n) (x : α) (v : Fin n → α) :
    f ∘ revVec i x v = revVec i (f x) (f ∘ v) := by
  ext j; simp only [Function.comp_apply, revVec_apply]; split_ifs <;> rfl

end Tuples

section SetLiftings
variable {α β γ : Type*} {n : ℕ}

/-- Setwise evaluation of `f : (Fin n → α) → Set β` on `S : Fin n → Set α`. -/
def setEvalN (f : (Fin n → α) → Set β) (S : Fin n → Set α) : Set β :=
  { z | ∃ v : Fin n → α, (∀ i, v i ∈ S i) ∧ z ∈ f v }

/-- Membership characterization for `NaryHyper.setEvalN`. -/
@[simp, grind =] lemma mem_setEvalN_iff {f : (Fin n → α) → Set β} {S : Fin n → Set α}
    {z : β} : z ∈ setEvalN f S ↔ ∃ v : Fin n → α, (∀ i, v i ∈ S i) ∧ z ∈ f v := Iff.rfl

/-- Evaluating `setEvalN` on singletons recovers `f v`. -/
@[simp] lemma setEvalN_singleton (f : (Fin n → α) → Set β) (v : Fin n → α) :
    setEvalN f (fun i ↦ {v i}) = f v := by
  ext z; simp only [mem_setEvalN_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨w, hw, hzw⟩ ↦ funext hw ▸ hzw, fun hz ↦ ⟨v, fun _ ↦ rfl, hz⟩⟩

/-- If any input subset `S i` is empty, `setEvalN f S` is empty. -/
lemma setEvalN_eq_empty_of_eq_empty {f : (Fin n → α) → Set β} {S : Fin n → Set α}
    {i : Fin n} (h : S i = ∅) : setEvalN f S = ∅ := by
  ext z; simp only [mem_setEvalN_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro v hv _; exact absurd (h ▸ hv i) (Set.notMem_empty _)

/-- Monotonicity of `NaryHyper.setEvalN` in the subset family. -/
lemma setEvalN_mono {f : (Fin n → α) → Set β} {S₁ S₂ : Fin n → Set α}
    (h : ∀ i, S₁ i ⊆ S₂ i) : setEvalN f S₁ ⊆ setEvalN f S₂ :=
  fun _ ⟨v, hv, hzv⟩ ↦ ⟨v, fun i ↦ h i (hv i), hzv⟩

/-- Direct image commutes with `NaryHyper.setEvalN`. -/
@[simp, grind =] lemma image_setEvalN (h : β → γ) (f : (Fin n → α) → Set β)
    (S : Fin n → Set α) :
    h '' setEvalN f S = setEvalN (fun v ↦ h '' f v) S := by
  ext w; simp only [Set.mem_image, mem_setEvalN_iff]
  exact ⟨fun ⟨z, ⟨v, hv, hzv⟩, hzw⟩ ↦ ⟨v, hv, z, hzv, hzw⟩,
    fun ⟨v, hv, z, hzv, hzw⟩ ↦ ⟨z, ⟨v, hv, hzv⟩, hzw⟩⟩

/-- Permutation invariance of `f` lifts to `setEvalN`. -/
lemma setEvalN_comp_perm {f : (Fin n → α) → Set β}
    (hperm : ∀ (v : Fin n → α) (σ : Equiv.Perm (Fin n)), f (v ∘ σ) = f v)
    (S : Fin n → Set α) (σ : Equiv.Perm (Fin n)) :
    setEvalN f (S ∘ σ) = setEvalN f S := by
  ext z; simp only [mem_setEvalN_iff]; constructor
  · rintro ⟨v, hv, hzv⟩
    exact ⟨v ∘ ⇑σ.symm, fun i ↦ by simpa using hv (σ.symm i), by simpa [hperm] using hzv⟩
  · rintro ⟨v, hv, hzv⟩
    exact ⟨v ∘ σ, fun i ↦ hv (σ i), (hperm v σ).symm ▸ hzv⟩

/-- Pointwise `n`-ary associativity lifts to full setwise associativity of `setEvalN`. -/
theorem setEvalN_assoc {f : (Fin n → α) → Set α}
    (hassoc : ∀ (i j : Fin n) (v : Fin (n + (n - 1)) → α),
      (⋃ x ∈ f (innerSlice n i v), f (outerSlice n i x v)) =
        ⋃ y ∈ f (innerSlice n j v), f (outerSlice n j y v))
    (i j : Fin n) (V : Fin (n + (n - 1)) → Set α) :
    setEvalN f (outerSlice n i (setEvalN f (innerSlice n i V)) V) =
      setEvalN f (outerSlice n j (setEvalN f (innerSlice n j V)) V) := by
  suffices hsub : ∀ a b : Fin n,
      setEvalN f (outerSlice n a (setEvalN f (innerSlice n a V)) V) ⊆
        setEvalN f (outerSlice n b (setEvalN f (innerSlice n b V)) V) from
    Set.Subset.antisymm (hsub i j) (hsub j i)
  intro a b z ⟨u, hu, hzu⟩
  have hua : u a ∈ setEvalN f (innerSlice n a V) := by simpa using hu a
  rcases hua with ⟨w, hw, huw⟩
  rcases n with _ | n'; · exact a.elim0
  let v : Fin (n' + 1 + n') → α := fun r ↦
    if hr1 : r.val < a.val then u ⟨r.val, by have := a.isLt; omega⟩
    else if hr2 : r.val < a.val + (n' + 1) then w ⟨r.val - a.val, by omega⟩
    else u ⟨r.val - n', by have := r.isLt; omega⟩
  have hv_mem : ∀ r : Fin (n' + 1 + n'), v r ∈ V r := fun r ↦ by
    have ha := a.isLt; have hr := r.isLt; dsimp only [v]; split_ifs with hr1 hr2
    · have hk := hu ⟨r.val, by omega⟩
      rwa [outerSlice_of_lt (n := n' + 1) _ _ hr1] at hk
    · have hidx : (⟨a.val + (r.val - a.val), by omega⟩ : Fin (n' + 1 + n')) = r :=
        Fin.ext (by dsimp; omega)
      simpa [innerSlice_apply, hidx] using hw ⟨r.val - a.val, by omega⟩
    · have hk := hu ⟨r.val - n', by omega⟩
      have hgt : a.val < (⟨r.val - n', by omega⟩ : Fin (n' + 1)).val := by dsimp; omega
      have hk' : outerSlice (n' + 1) a (setEvalN f (innerSlice (n' + 1) a V)) V
          ⟨r.val - n', by omega⟩ = V r := by
        rw [outerSlice_of_gt (n := n' + 1) _ _ hgt]
        congr 1; ext; dsimp; omega
      rwa [hk'] at hk
  have hinner : innerSlice (n' + 1) a v = w := by
    ext l; have := l.isLt; simp [innerSlice_apply, v, show ¬ a.val + l.val < a.val by omega,
      show a.val + l.val < a.val + (n' + 1) by omega]
  have houter : outerSlice (n' + 1) a (u a) v = u := by
    ext k; have := a.isLt; have := k.isLt; simp only [outerSlice_apply]
    split_ifs with hlt heq
    · simp [v, hlt]
    · exact (Fin.ext heq).symm ▸ rfl
    · simp [v, show ¬ k.val + n' < a.val by omega, show ¬ k.val + n' < a.val + (n' + 1) by omega]
  have hz_union : z ∈ ⋃ x ∈ f (innerSlice (n' + 1) a v), f (outerSlice (n' + 1) a x v) :=
    Set.mem_iUnion₂.mpr ⟨u a, hinner.symm ▸ huw, houter.symm ▸ hzu⟩
  rw [hassoc a b v, Set.mem_iUnion₂] at hz_union
  rcases hz_union with ⟨y, hy, hzy⟩
  refine ⟨outerSlice (n' + 1) b y v, fun k ↦ ?_, hzy⟩
  simp only [outerSlice_apply]; split_ifs
  · exact hv_mem _
  · exact ⟨innerSlice (n' + 1) b v, fun _ ↦ hv_mem _, hy⟩
  · exact hv_mem _

/-- Setwise evaluation of `g : (Fin n → α) → β` on `S : Fin n → Set α`. -/
def mulSetN (g : (Fin n → α) → β) (S : Fin n → Set α) : Set β :=
  { z | ∃ v : Fin n → α, (∀ i, v i ∈ S i) ∧ g v = z }

/-- Membership characterization for `NaryHyper.mulSetN`. -/
@[simp, grind =] lemma mem_mulSetN_iff {g : (Fin n → α) → β} {S : Fin n → Set α} {z : β} :
    z ∈ mulSetN g S ↔ ∃ v : Fin n → α, (∀ i, v i ∈ S i) ∧ g v = z := Iff.rfl

/-- Evaluating `mulSetN` on singletons recovers `{g v}`. -/
@[simp] lemma mulSetN_singleton (g : (Fin n → α) → β) (v : Fin n → α) :
    mulSetN g (fun i ↦ {v i}) = {g v} := by
  ext z; simp only [mem_mulSetN_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨w, hw, hzw⟩ ↦ hzw.symm.trans (congrArg g (funext hw)),
    fun hz ↦ ⟨v, fun _ ↦ rfl, hz.symm⟩⟩

/-- If any input subset `S i` is empty, `mulSetN g S` is empty. -/
lemma mulSetN_eq_empty_of_eq_empty {g : (Fin n → α) → β} {S : Fin n → Set α}
    {i : Fin n} (h : S i = ∅) : mulSetN g S = ∅ := by
  ext z; simp only [mem_mulSetN_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro v hv _; exact absurd (h ▸ hv i) (Set.notMem_empty _)

/-- Monotonicity of `NaryHyper.mulSetN` in the subset family. -/
lemma mulSetN_mono {g : (Fin n → α) → β} {S₁ S₂ : Fin n → Set α}
    (h : ∀ i, S₁ i ⊆ S₂ i) : mulSetN g S₁ ⊆ mulSetN g S₂ :=
  fun _ ⟨v, hv, hzv⟩ ↦ ⟨v, fun i ↦ h i (hv i), hzv⟩

/-- `mulSetN g S` agrees with `setEvalN` on the singleton-valued map `v ↦ {g v}`. -/
lemma mulSetN_eq_setEvalN (g : (Fin n → α) → β) (S : Fin n → Set α) :
    mulSetN g S = setEvalN (fun v ↦ {g v}) S := by
  ext z; simp only [mem_mulSetN_iff, mem_setEvalN_iff, Set.mem_singleton_iff, eq_comm]

/-- Direct image commutes with `NaryHyper.mulSetN`. -/
@[simp, grind =] lemma image_mulSetN (h : β → γ) (g : (Fin n → α) → β) (S : Fin n → Set α) :
    h '' mulSetN g S = mulSetN (fun v ↦ h (g v)) S := by
  rw [mulSetN_eq_setEvalN, mulSetN_eq_setEvalN, image_setEvalN]; simp only [Set.image_singleton]

/-- Permutation invariance of `g` lifts to `mulSetN`. -/
lemma mulSetN_comp_perm {g : (Fin n → α) → β}
    (hperm : ∀ (v : Fin n → α) (σ : Equiv.Perm (Fin n)), g (v ∘ σ) = g v)
    (S : Fin n → Set α) (σ : Equiv.Perm (Fin n)) :
    mulSetN g (S ∘ σ) = mulSetN g S := by
  simp only [mulSetN_eq_setEvalN]
  exact setEvalN_comp_perm (fun v τ ↦ by rw [hperm v τ]) S σ

/-- Pointwise `n`-ary associativity of `g` lifts to setwise associativity of `mulSetN`. -/
theorem mulSetN_assoc {g : (Fin n → α) → α}
    (hassoc : ∀ (i j : Fin n) (v : Fin (n + (n - 1)) → α),
      g (outerSlice n i (g (innerSlice n i v)) v) =
        g (outerSlice n j (g (innerSlice n j v)) v))
    (i j : Fin n) (V : Fin (n + (n - 1)) → Set α) :
    mulSetN g (outerSlice n i (mulSetN g (innerSlice n i V)) V) =
      mulSetN g (outerSlice n j (mulSetN g (innerSlice n j V)) V) := by
  simp only [mulSetN_eq_setEvalN]
  refine setEvalN_assoc (fun a b v ↦ ?_) i j V
  simp only [Set.biUnion_singleton, hassoc a b v]

end SetLiftings

section PeelHelper

private def peelVec {α : Type*} (n : ℕ) (e : α) (u : Fin n → α) (k : ℕ) (hkn : k < n) :
    Fin (n + (n - 1)) → α := fun r ↦
  if hr : r.val < k then u ⟨r.val, by omega⟩ else if r.val = n then u ⟨k, hkn⟩ else e

private lemma innerSlice_zero_peelVec {α : Type*} {n : ℕ} (e : α) (u : Fin n → α) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k < n) (hsupp : ∀ j : Fin n, k < j.val → u j = e) :
    innerSlice n ⟨0, by omega⟩ (peelVec n e u k hkn) = Function.update u ⟨k, hkn⟩ e := by
  rcases n with _ | n'; · omega
  ext j; have := j.isLt
  simp only [innerSlice_apply, Nat.zero_add, peelVec, Function.update_apply, Fin.ext_iff]
  by_cases hlt : j.val < k
  · have hne : j.val ≠ k := by omega
    simp [hlt, hne]
  · by_cases heq : j.val = k
    · simp [heq, show k ≠ n' + 1 by omega]
    · have hgt : k < j.val := by omega
      simp [hlt, heq, show j.val ≠ n' + 1 by omega, hsupp j hgt]

private lemma outerSlice_zero_peelVec {α : Type*} {n : ℕ} (e : α) (u : Fin n → α) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k < n) (x : α) :
    outerSlice n ⟨0, by omega⟩ x (peelVec n e u k hkn) = pairPad e x (u ⟨k, hkn⟩) := by
  rcases n with _ | n'; · omega
  ext j; have := j.isLt; simp only [outerSlice_apply, peelVec, pairPad_apply]
  split_ifs <;> first | rfl | omega

private lemma innerSlice_k_peelVec {α : Type*} {n : ℕ} (e : α) (u : Fin n → α) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    innerSlice n ⟨k, hkn⟩ (peelVec n e u k hkn) =
      Function.update (fun _ ↦ e) ⟨n - k, by omega⟩ (u ⟨k, hkn⟩) := by
  rcases n with _ | n'; · omega
  ext j; have := j.isLt; simp only [innerSlice_apply, peelVec, Function.update_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

private lemma outerSlice_k_peelVec {α : Type*} {n : ℕ} (e : α) (u : Fin n → α) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k < n) (hsupp : ∀ j : Fin n, k < j.val → u j = e) :
    outerSlice n ⟨k, hkn⟩ (u ⟨k, hkn⟩) (peelVec n e u k hkn) = u := by
  rcases n with _ | n'; · omega
  ext j; have := j.isLt
  by_cases h1 : j.val < k
  · simp [outerSlice_apply, peelVec, h1]
  · by_cases h2 : j.val = k
    · rw [show j = ⟨k, hkn⟩ from Fin.ext h2, outerSlice_self]
    · have hgt : (⟨k, hkn⟩ : Fin (n' + 1)).val < j.val := by dsimp; omega
      rw [outerSlice_of_gt (n := n' + 1) _ _ hgt]
      simp [peelVec, show ¬ j.val + n' < k by omega, show j.val + n' ≠ n' + 1 by omega,
        (hsupp j (by omega)).symm]

end PeelHelper

/-! ### Section 2: `NaryHyperAdd`, `haddNSet`, and `CanonicalNaryHypergroup` -/

/-- Typeclass equipping `G` with an `m`-ary set-valued hyperaddition `(Fin m → G) → Set G`. -/
class NaryHyperAdd (G : Type*) (m : ℕ) where
  /-- The `m`-ary hyperaddition on `G`. -/
  haddN : (Fin m → G) → Set G

section HaddNSet
variable {G : Type*} {m : ℕ} [NaryHyperAdd G m]

/-- Setwise `m`-ary hyperaddition `haddNSet S` evaluating `haddN` across a tuple of subsets. -/
def haddNSet (S : Fin m → Set G) : Set G := NaryHyper.setEvalN NaryHyperAdd.haddN S

/-- Membership characterization for `haddNSet`. -/
@[simp, grind =] lemma mem_haddNSet_iff {S : Fin m → Set G} {z : G} :
    z ∈ haddNSet S ↔ ∃ v : Fin m → G, (∀ i, v i ∈ S i) ∧ z ∈ NaryHyperAdd.haddN v :=
  NaryHyper.mem_setEvalN_iff

/-- Evaluating `haddNSet` on singletons recovers `NaryHyperAdd.haddN`. -/
@[simp] lemma haddNSet_singleton (v : Fin m → G) :
    haddNSet (fun i ↦ {v i}) = NaryHyperAdd.haddN v :=
  NaryHyper.setEvalN_singleton NaryHyperAdd.haddN v

/-- If any input subset `S i` is empty, `haddNSet S` is empty. -/
lemma haddNSet_eq_empty_of_eq_empty {S : Fin m → Set G} {i : Fin m} (h : S i = ∅) :
    haddNSet S = ∅ := NaryHyper.setEvalN_eq_empty_of_eq_empty h

/-- Monotonicity of `haddNSet` in the subset family. -/
lemma haddNSet_mono {S₁ S₂ : Fin m → Set G} (h : ∀ i, S₁ i ⊆ S₂ i) :
    haddNSet S₁ ⊆ haddNSet S₂ := NaryHyper.setEvalN_mono h

end HaddNSet

/-- A canonical `m`-ary hypergroup (`2 ≤ m`): an `m`-ary additive hyperstructure with scalar zero
`0` and unary negation `-` satisfying nonemptiness, `m`-ary associativity, scalar neutrality
`haddN (a, 0, ..., 0) = {a}`, `0 ∈ haddN (a, -a, 0, ..., 0)`, `-0 = 0`, and reversibility. -/
class CanonicalNaryHypergroup (G : Type*) (m : ℕ) extends NaryHyperAdd G m, Zero G, Neg G where
  /-- Arity at least two (`2 ≤ m`). -/
  two_le_m : 2 ≤ m
  /-- Every `m`-ary hyperaddition `haddN v` is nonempty. -/
  haddN_nonempty : ∀ v : Fin m → G, (haddN v).Nonempty
  /-- `m`-ary associativity across all inner/outer split positions `i, j : Fin m`. -/
  haddN_assoc : ∀ (i j : Fin m) (v : Fin (m + (m - 1)) → G),
    (⋃ x ∈ haddN (NaryHyper.innerSlice m i v), haddN (NaryHyper.outerSlice m i x v)) =
      ⋃ y ∈ haddN (NaryHyper.innerSlice m j v), haddN (NaryHyper.outerSlice m j y v)
  /-- Right-padded scalar identity law `haddN (a, 0, ..., 0) = {a}`. -/
  haddN_zero : ∀ a : G, haddN (NaryHyper.singlePad 0 a) = {a}
  /-- Additive inverse law `0 ∈ haddN (a, -a, 0, ..., 0)`. -/
  zero_mem_haddN_neg : ∀ a : G, (0 : G) ∈ haddN (NaryHyper.pairPad 0 a (-a))
  /-- Negation fixes the scalar zero (`-0 = 0`). -/
  neg_zero : -(0 : G) = 0
  /-- `m`-ary reversibility: `z ∈ haddN v` implies `v i ∈ haddN (revVec i z (-v))`. -/
  mem_haddN_rev : ∀ {v : Fin m → G} {z : G}, z ∈ haddN v →
    ∀ i : Fin m, v i ∈ haddN (NaryHyper.revVec i z (fun j ↦ -v j))

attribute [simp] CanonicalNaryHypergroup.haddN_zero CanonicalNaryHypergroup.neg_zero

namespace CanonicalNaryHypergroup
variable {G : Type*} {m : ℕ} [CanonicalNaryHypergroup G m]

/-- The scalar identity `0` is neutral in every slot `i : Fin m`. -/
@[simp] theorem haddN_zero_at (i : Fin m) (a : G) :
    NaryHyperAdd.haddN (Function.update (fun _ ↦ (0 : G)) i a) = {a} := by
  let v : Fin m → G := Function.update (fun _ ↦ (0 : G)) i a
  have hsingle : ∀ z ∈ NaryHyperAdd.haddN v, z = a := fun z hz ↦ by
    have hrev := CanonicalNaryHypergroup.mem_haddN_rev hz i
    have hpad : NaryHyper.revVec i z (fun j ↦ -v j) = NaryHyper.singlePad (0 : G) z := by
      ext k; have := k.isLt; have := i.isLt
      simp only [NaryHyper.revVec_apply, NaryHyper.singlePad_apply]
      split_ifs with hk0 hki
      · rfl
      · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ i := by
          intro h; apply absurd (congrArg Fin.val h); dsimp; omega
        simp [v, Function.update_of_ne hne]
      · have hne : k ≠ i := fun h ↦ by apply absurd (congrArg Fin.val h); omega
        simp [v, Function.update_of_ne hne]
    rw [hpad, CanonicalNaryHypergroup.haddN_zero, Set.mem_singleton_iff] at hrev
    have hvi : v i = a := Function.update_self i a (fun _ ↦ (0 : G))
    exact hrev.symm.trans hvi
  obtain ⟨z₀, hz₀⟩ := CanonicalNaryHypergroup.haddN_nonempty v
  have hza : z₀ = a := hsingle z₀ hz₀
  ext z; refine ⟨fun hz ↦ Set.mem_singleton_iff.mpr (hsingle z hz), fun hz ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hz]
  exact Eq.subst (motive := fun t ↦ t ∈ NaryHyperAdd.haddN v) hza hz₀

/-- Negation in a canonical `m`-ary hypergroup is involutive (`-(-a) = a`). -/
theorem neg_neg (a : G) : -(-a) = a := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have h0 : (0 : G) ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a (-a)) :=
    CanonicalNaryHypergroup.zero_mem_haddN_neg a
  have hrev := CanonicalNaryHypergroup.mem_haddN_rev h0 i₀
  have hupd : NaryHyper.revVec i₀ (0 : G) (fun j ↦ -(NaryHyper.pairPad (n := m) 0 a (-a) j)) =
      Function.update (fun _ ↦ (0 : G)) i₁ (-(-a)) := by
    ext k; rcases k with ⟨_ | _ | _, _⟩ <;> simp [i₀, i₁]
  have hp0 : NaryHyper.pairPad (n := m) 0 a (-a) i₀ = a := by simp [i₀]
  rw [hp0, hupd, haddN_zero_at, Set.mem_singleton_iff] at hrev
  exact hrev.symm

/-- Constructive `InvolutiveNeg` structure derived from `CanonicalNaryHypergroup.neg_neg`. -/
@[instance_reducible] def instInvolutiveNeg : InvolutiveNeg G where neg_neg := neg_neg

private lemma haddN_subset_revVec (v : Fin m → G) (i : Fin m) :
    NaryHyperAdd.haddN v ⊆ NaryHyperAdd.haddN (NaryHyper.revVec i (v i) v) := by
  intro z hz
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  have h1 := CanonicalNaryHypergroup.mem_haddN_rev hz i
  have h2 := CanonicalNaryHypergroup.mem_haddN_rev h1 ⟨0, by omega⟩
  have hvec : NaryHyper.revVec ⟨0, by omega⟩ (v i)
        (fun k ↦ -(NaryHyper.revVec i z (fun j ↦ -v j) k)) =
      NaryHyper.revVec i (v i) v := by
    rw [NaryHyper.revVec_slot_zero rfl]
    ext k; by_cases hk : k = ⟨0, by omega⟩
    · subst hk; simp
    · have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      rw [Function.update_of_ne hk]
      simp only [NaryHyper.revVec_apply, hk0, ↓reduceIte]
      split_ifs <;> simp [neg_neg]
  have hhead : NaryHyper.revVec i z (fun j ↦ -v j) ⟨0, by omega⟩ = z := by simp
  rwa [hhead, hvec] at h2

omit G [CanonicalNaryHypergroup G m] in
private lemma finRotate_pow_apply (hm : 2 ≤ m) (k : ℕ) (x : Fin m) :
    (((finRotate m) ^ k) x).val = (x.val + k) % m := by
  have : NeZero m := ⟨by omega⟩
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
    have h1 : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
    rw [h1, Nat.mod_add_mod, ← Nat.add_assoc]

/-- Every canonical `m`-ary hypergroup is automatically invariant under all permutations
`σ : Equiv.Perm (Fin m)` of its summands. -/
theorem haddN_perm (v : Fin m → G) (σ : Equiv.Perm (Fin m)) :
    NaryHyperAdd.haddN (v ∘ σ) = NaryHyperAdd.haddN v := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  let P : Equiv.Perm (Fin m) → Prop := fun τ ↦ ∀ u : Fin m → G,
    NaryHyperAdd.haddN (u ∘ τ) = NaryHyperAdd.haddN u
  have hP_one : P 1 := fun _ ↦ rfl
  have hP_mul : ∀ {a b : Equiv.Perm (Fin m)}, P a → P b → P (a * b) := fun {a b} h1 h2 u ↦ by
    change NaryHyperAdd.haddN ((u ∘ a) ∘ b) = NaryHyperAdd.haddN u; rw [h2, h1]
  have hP_inv : ∀ {τ}, P τ → P τ⁻¹ := fun {τ} h u ↦ by
    have hu := h (u ∘ ⇑τ⁻¹)
    rw [show (u ∘ ⇑τ⁻¹) ∘ ⇑τ = u from by ext k; simp] at hu; exact hu.symm
  have hP_pow : ∀ {τ}, P τ → ∀ k : ℕ, P (τ ^ k) := fun h k ↦ by
    induction k with
    | zero => simpa using hP_one
    | succ k ih => rw [pow_succ]; exact hP_mul ih h
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hswap01_sub : ∀ u : Fin m → G,
      NaryHyperAdd.haddN u ⊆ NaryHyperAdd.haddN (u ∘ Equiv.swap i₀ i₁) := fun u ↦ by
    have h := haddN_subset_revVec u i₁; rwa [NaryHyper.revVec_one_self hm u] at h
  have hP_swap01 : P (Equiv.swap i₀ i₁) := fun u ↦ by
    refine Set.Subset.antisymm ?_ (hswap01_sub u)
    have h := hswap01_sub (u ∘ Equiv.swap i₀ i₁)
    rwa [show (u ∘ Equiv.swap i₀ i₁) ∘ Equiv.swap i₀ i₁ = u from by ext k; simp] at h
  have hrot_inv_sub : ∀ u : Fin m → G,
      NaryHyperAdd.haddN u ⊆ NaryHyperAdd.haddN (u ∘ ⇑(finRotate m).symm) := fun u ↦ by
    have h := haddN_subset_revVec u ⟨m - 1, by omega⟩
    rwa [NaryHyper.revVec_last_self (by omega) u] at h
  have hrot_inv_pow_sub : ∀ (k : ℕ) (u : Fin m → G),
      NaryHyperAdd.haddN u ⊆ NaryHyperAdd.haddN (u ∘ ⇑((finRotate m)⁻¹ ^ k)) := fun k ↦ by
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u; rw [pow_succ]; exact (ih u).trans (hrot_inv_sub (u ∘ ⇑((finRotate m)⁻¹ ^ k)))
  have hP_rot_inv : P (finRotate m)⁻¹ := fun u ↦ by
    refine Set.Subset.antisymm ?_ (hrot_inv_sub u)
    have hpow := hrot_inv_pow_sub (m - 1) (u ∘ ⇑(finRotate m)⁻¹)
    have hpow_m : (finRotate m) ^ m = 1 := by
      ext x; simp [finRotate_pow_apply hm, Nat.mod_eq_of_lt x.isLt]
    have hm_eq : (finRotate m)⁻¹ * (finRotate m)⁻¹ ^ (m - 1) = 1 := by
      rw [← pow_succ', show m - 1 + 1 = m from by omega, inv_pow, hpow_m, inv_one]
    change NaryHyperAdd.haddN (u ∘ ⇑(finRotate m)⁻¹) ⊆
      NaryHyperAdd.haddN (u ∘ ⇑((finRotate m)⁻¹ * (finRotate m)⁻¹ ^ (m - 1))) at hpow
    rwa [hm_eq, Equiv.Perm.coe_one, Function.comp_id] at hpow
  have hP_rot : P (finRotate m) := by simpa using hP_inv hP_rot_inv
  have hP_adj : ∀ k : ℕ, (hk : k + 1 < m) →
      P (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) := fun k hk ↦ by
    let π := (finRotate m) ^ k
    have hπ0 : π i₀ = ⟨k, by omega⟩ := by
      ext; simp [π, i₀, finRotate_pow_apply hm, Nat.mod_eq_of_lt (by omega : k < m)]
    have hπ1 : π i₁ = ⟨k + 1, hk⟩ := by
      ext; simp [π, i₁, finRotate_pow_apply hm, Nat.add_comm, Nat.mod_eq_of_lt hk]
    have hconj : π * Equiv.swap i₀ i₁ * π⁻¹ = Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      ext x; simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
      by_cases hx0 : x = ⟨k, by omega⟩
      · subst hx0; rw [← hπ0, π.symm_apply_apply, Equiv.swap_apply_left, Equiv.swap_apply_left,
          hπ1]
      · by_cases hx1 : x = ⟨k + 1, hk⟩
        · subst hx1; rw [← hπ1, π.symm_apply_apply, Equiv.swap_apply_right, Equiv.swap_apply_right,
            hπ0]
        · have hne0 : π.symm x ≠ i₀ := fun h ↦ hx0 (hπ0 ▸ h ▸ (π.apply_symm_apply x).symm)
          have hne1 : π.symm x ≠ i₁ := fun h ↦ hx1 (hπ1 ▸ h ▸ (π.apply_symm_apply x).symm)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, π.apply_symm_apply,
            Equiv.swap_apply_of_ne_of_ne hx0 hx1]
    rw [← hconj]
    exact hP_mul (hP_mul (hP_pow hP_rot k) hP_swap01) (hP_inv (hP_pow hP_rot k))
  have hP_swap_lt : ∀ d : ℕ, ∀ a b : Fin m, a.val < b.val → b.val - a.val = d →
      P (Equiv.swap a b) := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b hab hdiff; have ha_lt := a.isLt; have hb_lt := b.isLt
      rcases eq_or_ne d 1 with rfl | hd
      · have ha : a = ⟨a.val, a.isLt⟩ := rfl
        have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ha, hb]; exact hP_adj a.val (by omega)
      · let c : Fin m := ⟨b.val - 1, by omega⟩
        have hPac : P (Equiv.swap a c) := ih (c.val - a.val) (by dsimp [c]; omega) a c
          (by dsimp [c]; omega) rfl
        have hPcb : P (Equiv.swap c b) := ih 1 (by omega) c b (by dsimp [c]; omega)
          (by dsimp [c]; omega)
        have hne_ac : a ≠ c := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [c]; omega)
        have hne_cb : c ≠ b := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [c]; omega)
        have hne_ab : a ≠ b := Fin.ne_of_lt hab
        have hcomp : Equiv.swap c b * Equiv.swap a c * Equiv.swap c b = Equiv.swap a b := by
          ext x; simp only [Equiv.Perm.mul_apply]
          by_cases hxc : x = c
          · subst hxc
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_ab.symm hne_cb.symm,
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_ac.symm hne_cb]
          · by_cases hxb : x = b
            · subst hxb; rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hne_ac hne_ab, Equiv.swap_apply_right]
            · by_cases hxa : x = a
              · subst hxa; rw [Equiv.swap_apply_of_ne_of_ne hne_ac hne_ab, Equiv.swap_apply_left,
                  Equiv.swap_apply_left, Equiv.swap_apply_left]
              · rw [Equiv.swap_apply_of_ne_of_ne hxc hxb, Equiv.swap_apply_of_ne_of_ne hxa hxc,
                  Equiv.swap_apply_of_ne_of_ne hxc hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        rw [← hcomp]; exact hP_mul (hP_mul hPcb hPac) hPcb
  have hP_swap : ∀ a b : Fin m, P (Equiv.swap a b) := fun a b ↦ by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact hP_swap_lt _ a b hlt rfl
    · rw [Fin.ext heq, Equiv.swap_self]; exact hP_one
    · rw [Equiv.swap_comm]; exact hP_swap_lt _ b a hgt rfl
  have hP_all : ∀ τ : Equiv.Perm (Fin m), P τ := fun τ ↦ by
    induction τ using Equiv.Perm.swap_induction_on with
    | one => exact hP_one
    | swap_mul π x y _ hπ => exact hP_mul (hP_swap x y) hπ
  exact hP_all σ v

/-- Uniqueness of additive inverses on the right in `pairPad 0 a b`. -/
@[simp] theorem zero_mem_haddN_pairPad_iff {a b : G} :
    (0 : G) ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a b) ↔ b = -a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ CanonicalNaryHypergroup.zero_mem_haddN_neg a⟩
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  let i₁ : Fin m := ⟨1, by omega⟩
  have hrev := CanonicalNaryHypergroup.mem_haddN_rev h i₁
  have hvec : NaryHyper.revVec i₁ (0 : G) (fun j ↦ -(NaryHyper.pairPad (n := m) 0 a b j)) =
      Function.update (fun _ ↦ (0 : G)) i₁ (-a) := by
    ext k; rcases k with ⟨_ | _ | k, hk⟩ <;> simp [i₁]
  have hp1 : NaryHyper.pairPad (n := m) 0 a b i₁ = b := by simp [i₁]
  rw [hp1, hvec, haddN_zero_at, Set.mem_singleton_iff] at hrev
  exact hrev

/-- Uniqueness of additive inverses on the left in `pairPad 0 a b`. -/
theorem zero_mem_haddN_pairPad_iff_left {a b : G} :
    (0 : G) ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a b) ↔ a = -b := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  rw [← haddN_perm (NaryHyper.pairPad (n := m) 0 a b) (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩),
    NaryHyper.pairPad_comp_swap_zero_one hm, zero_mem_haddN_pairPad_iff]

private def moveFrontPerm {m : ℕ} (i : Fin m) : Equiv.Perm (Fin m) where
  toFun k :=
    if hk0 : k.val = 0 then i
    else if hki : k.val ≤ i.val then ⟨k.val - 1, by have := i.isLt; omega⟩
    else k
  invFun k :=
    if hki : k = i then ⟨0, by have := i.isLt; omega⟩
    else if hklt : k.val < i.val then ⟨k.val + 1, by have := i.isLt; omega⟩
    else k
  left_inv k := by
    have := i.isLt; have := k.isLt; dsimp only
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte, Fin.ext_iff]
    · by_cases hki : k.val ≤ i.val
      · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ i := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        have hlt : (⟨k.val - 1, by omega⟩ : Fin m).val < i.val := by dsimp; omega
        simp only [hk0, ↓reduceDIte, hki, hne, hlt, Fin.ext_iff]; omega
      · have hne : k ≠ i := fun h ↦ hki (by rw [h])
        have hnlt : ¬ k.val < i.val := by omega
        simp only [hk0, ↓reduceDIte, hki, hne, hnlt]
  right_inv k := by
    have := i.isLt; have := k.isLt; dsimp only
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hklt : k.val < i.val
      · have hne0 : (⟨k.val + 1, by omega⟩ : Fin m).val ≠ 0 := by dsimp; omega
        have hle : (⟨k.val + 1, by omega⟩ : Fin m).val ≤ i.val := by dsimp; omega
        simp only [hki, ↓reduceDIte, hklt, hne0, hle, Fin.ext_iff]; omega
      · have hne0 : k.val ≠ 0 := fun h ↦ by
          rcases eq_or_ne i.val 0 with hi0 | hi0
          · exact hki (Fin.ext (h.trans hi0.symm))
          · omega
        have hnle : ¬ k.val ≤ i.val := by
          have := Fin.val_ne_iff.mpr hki; omega
        simp only [hki, ↓reduceDIte, hklt, hne0, hnle]

/-- Elementwise solvability of `m`-ary hyperaddition in every slot `i : Fin m`. -/
theorem exists_mem_haddN_update (v : Fin m → G) (i : Fin m) (a : G) :
    ∃ x : G, a ∈ NaryHyperAdd.haddN (Function.update v i x) := by
  let w : Fin m → G := Function.update (fun j ↦ -v j) i a
  obtain ⟨x, hx⟩ := CanonicalNaryHypergroup.haddN_nonempty w
  refine ⟨x, ?_⟩
  have hrev := CanonicalNaryHypergroup.mem_haddN_rev hx i
  have hwi : w i = a := Function.update_self i a (fun j ↦ -v j)
  have hvec : NaryHyper.revVec i x (fun j ↦ -w j) =
      Function.update v i x ∘ ⇑(moveFrontPerm i) := by
    ext k; have := k.isLt; have := i.isLt
    simp only [NaryHyper.revVec_apply, Function.comp_apply, moveFrontPerm, Equiv.coe_fn_mk]
    split_ifs with hk0 hki
    · simp
    · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [w, Function.update_of_ne hne, neg_neg]
    · have hne : k ≠ i := fun h ↦ by apply absurd (congrArg Fin.val h); omega
      simp [w, Function.update_of_ne hne, neg_neg]
  rwa [hwi, hvec, haddN_perm] at hrev

/-- `m`-ary reproduction law: varying any single slot over `G` covers `G`. -/
theorem haddN_reprod (v : Fin m → G) (i : Fin m) :
    (⋃ x : G, NaryHyperAdd.haddN (Function.update v i x)) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun a ↦ Set.mem_iUnion.mpr (exists_mem_haddN_update v i a)

/-- Full setwise `m`-ary associativity for `haddNSet`. -/
theorem haddNSet_assoc (i j : Fin m) (V : Fin (m + (m - 1)) → Set G) :
    haddNSet (NaryHyper.outerSlice m i (haddNSet (NaryHyper.innerSlice m i V)) V) =
      haddNSet (NaryHyper.outerSlice m j (haddNSet (NaryHyper.innerSlice m j V)) V) :=
  NaryHyper.setEvalN_assoc CanonicalNaryHypergroup.haddN_assoc i j V

/-- Full permutation invariance of setwise `m`-ary hyperaddition `haddNSet`. -/
theorem haddNSet_perm (V : Fin m → Set G) (σ : Equiv.Perm (Fin m)) :
    haddNSet (V ∘ σ) = haddNSet V :=
  NaryHyper.setEvalN_comp_perm haddN_perm V σ

private lemma neg_mem_haddN_pairPad {a b z : G}
    (hz : z ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a b)) :
    -z ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 (-a) (-b)) := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have h1 := CanonicalNaryHypergroup.mem_haddN_rev hz i₀
  have hv1 : NaryHyper.revVec i₀ z (fun j ↦ -(NaryHyper.pairPad 0 a b j)) =
      NaryHyper.pairPad 0 z (-b) := by
    ext k; rcases k with ⟨_ | _ | k, _⟩ <;> simp [i₀]
  have hp0 : NaryHyper.pairPad (n := m) 0 a b i₀ = a := by simp [i₀]
  rw [hp0, hv1] at h1
  have h2 := CanonicalNaryHypergroup.mem_haddN_rev h1 i₁
  have hv2 : NaryHyper.revVec i₁ a (fun j ↦ -(NaryHyper.pairPad 0 z (-b) j)) =
      NaryHyper.pairPad 0 a (-z) := by
    ext k; rcases k with ⟨_ | _ | k, _⟩ <;> simp [i₁]
  have hp1 : NaryHyper.pairPad (n := m) 0 z (-b) i₁ = -b := by simp [i₁]
  rw [hp1, hv2] at h2
  have h3 := CanonicalNaryHypergroup.mem_haddN_rev h2 i₁
  have hv3 : NaryHyper.revVec i₁ (-b) (fun j ↦ -(NaryHyper.pairPad 0 a (-z) j)) =
      NaryHyper.pairPad 0 (-b) (-a) := by
    ext k; rcases k with ⟨_ | _ | k, _⟩ <;> simp [i₁]
  have hp2 : NaryHyper.pairPad (n := m) 0 a (-z) i₁ = -z := by simp [i₁]
  rw [hp2, hv3, ← NaryHyper.pairPad_comp_swap_zero_one hm 0 (-a) (-b), haddN_perm] at h3
  exact h3

private lemma haddN_split_at (u : Fin m → G) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m)
    (hsupp : ∀ j : Fin m, k < j.val → u j = 0) :
    NaryHyperAdd.haddN u =
      ⋃ x ∈ NaryHyperAdd.haddN (Function.update u ⟨k, hkm⟩ 0),
        NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x (u ⟨k, hkm⟩)) := by
  have hassoc := CanonicalNaryHypergroup.haddN_assoc ⟨0, by omega⟩ ⟨k, hkm⟩
    (NaryHyper.peelVec m 0 u k hkm)
  rw [NaryHyper.innerSlice_zero_peelVec 0 u k hk1 hkm hsupp,
    NaryHyper.innerSlice_k_peelVec 0 u k hk1 hkm, haddN_zero_at, Set.biUnion_singleton,
    NaryHyper.outerSlice_k_peelVec 0 u k hk1 hkm hsupp] at hassoc
  simpa only [NaryHyper.outerSlice_zero_peelVec 0 u k hk1 hkm] using hassoc.symm

private lemma neg_mem_haddN_of_supp :
    ∀ k : ℕ, k ≤ m → ∀ u : Fin m → G, (∀ j : Fin m, k ≤ j.val → u j = 0) →
      ∀ z ∈ NaryHyperAdd.haddN u, -z ∈ NaryHyperAdd.haddN (fun j ↦ -u j) := by
  intro k hk
  induction k with
  | zero =>
    intro u hsupp z hz
    have hu0 : u = NaryHyper.singlePad 0 0 := by ext j; simp [hsupp j (Nat.zero_le _)]
    have hu0' : (fun j ↦ -u j) = NaryHyper.singlePad 0 0 := by
      ext j; simp [hsupp j (Nat.zero_le _)]
    rw [hu0, CanonicalNaryHypergroup.haddN_zero, Set.mem_singleton_iff] at hz
    rw [hz, hu0', CanonicalNaryHypergroup.haddN_zero, CanonicalNaryHypergroup.neg_zero]
    exact Set.mem_singleton _
  | succ k ih =>
    intro u hsupp z hz
    have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
    rcases eq_or_ne k 0 with rfl | hk0
    · have hu0 : u = NaryHyper.singlePad 0 (u ⟨0, by omega⟩) := by
        ext j; rcases j with ⟨_ | j, hj⟩ <;> simp [hsupp]
      have hu0' : (fun j ↦ -u j) = NaryHyper.singlePad 0 (-u ⟨0, by omega⟩) := by
        ext j; rcases j with ⟨_ | j, hj⟩ <;> simp [hsupp]
      rw [hu0, CanonicalNaryHypergroup.haddN_zero, Set.mem_singleton_iff] at hz
      rw [hz, hu0', CanonicalNaryHypergroup.haddN_zero]; exact Set.mem_singleton _
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [haddN_split_at u k hk1 hk (fun j hj ↦ hsupp j (by omega)), Set.mem_iUnion₂] at hz
      rcases hz with ⟨x, hx, hzx⟩
      have hneg_x := ih (Nat.le_of_lt hk) (Function.update u ⟨k, hk⟩ 0) (fun j hj ↦ by
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp
        · rw [Function.update_of_ne hjk]
          exact hsupp j (by have : j.val ≠ k := fun h ↦ hjk (Fin.ext h); omega)) x hx
      have hupd_neg : (fun j ↦ -(Function.update u ⟨k, hk⟩ 0 j)) =
          Function.update (fun j ↦ -u j) ⟨k, hk⟩ 0 := by
        ext j; by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp
        · simp [Function.update_of_ne hjk]
      rw [hupd_neg] at hneg_x
      rw [haddN_split_at (fun j ↦ -u j) k hk1 hk (fun j hj ↦ by simp [hsupp j (by omega)]),
        Set.mem_iUnion₂]
      exact ⟨-x, hneg_x, neg_mem_haddN_pairPad hzx⟩

/-- Negation distributes over `m`-ary hyperaddition: `(- ·) '' haddN v = haddN (fun j ↦ -v j)`. -/
theorem image_neg_haddN (v : Fin m → G) :
    (- ·) '' NaryHyperAdd.haddN v = NaryHyperAdd.haddN (fun j ↦ -v j) := by
  ext w; simp only [Set.mem_image]; constructor
  · rintro ⟨z, hz, rfl⟩
    exact neg_mem_haddN_of_supp m le_rfl v (fun j hj ↦ absurd j.isLt (by omega)) z hz
  · intro hw
    have h := neg_mem_haddN_of_supp m le_rfl (fun j ↦ -v j)
      (fun j hj ↦ absurd j.isLt (by omega)) w hw
    rw [show (fun j ↦ -(-v j)) = v from funext fun j ↦ neg_neg (v j)] at h
    exact ⟨-w, h, neg_neg w⟩

/-- Negation distributes over setwise `m`-ary hyperaddition `haddNSet`. -/
theorem image_neg_haddNSet (S : Fin m → Set G) :
    (- ·) '' haddNSet S = haddNSet (fun j ↦ (- ·) '' S j) := by
  ext w; simp only [Set.mem_image, mem_haddNSet_iff]; constructor
  · rintro ⟨z, ⟨v, hv, hzv⟩, rfl⟩
    exact ⟨fun j ↦ -v j, fun j ↦ ⟨v j, hv j, rfl⟩, image_neg_haddN v ▸ ⟨z, hzv, rfl⟩⟩
  · rintro ⟨v, hv, hw⟩
    choose u hu hvu using hv
    have hvu' : v = fun j ↦ -u j := funext fun j ↦ (hvu j).symm
    rw [hvu', ← image_neg_haddN u] at hw
    rcases hw with ⟨z, hzu, rfl⟩; exact ⟨z, ⟨u, hu, hzu⟩, rfl⟩

end CanonicalNaryHypergroup

/-! ### Section 3: `NaryMul`, `NarySemigroup`, `CommNarySemigroup`, and `NaryMonoidWithZero` -/

/-- Typeclass equipping `G` with an `n`-ary single-valued multiplication `(Fin n → G) → G`. -/
class NaryMul (G : Type*) (n : ℕ) where
  /-- The `n`-ary multiplication on `G`. -/
  nmul : (Fin n → G) → G

section NmulSet
variable {G : Type*} {n : ℕ} [NaryMul G n]

/-- Setwise `n`-ary multiplication `nmulSet S` evaluating `nmul` across a tuple of subsets. -/
def nmulSet (S : Fin n → Set G) : Set G := NaryHyper.mulSetN NaryMul.nmul S

/-- Membership characterization for `nmulSet`. -/
@[simp, grind =] lemma mem_nmulSet_iff {S : Fin n → Set G} {z : G} :
    z ∈ nmulSet S ↔ ∃ v : Fin n → G, (∀ i, v i ∈ S i) ∧ NaryMul.nmul v = z :=
  NaryHyper.mem_mulSetN_iff

/-- Evaluating `nmulSet` on singletons recovers `{NaryMul.nmul v}`. -/
@[simp] lemma nmulSet_singleton (v : Fin n → G) :
    nmulSet (fun i ↦ {v i}) = {NaryMul.nmul v} :=
  NaryHyper.mulSetN_singleton NaryMul.nmul v

/-- If any input subset `S i` is empty, `nmulSet S` is empty. -/
lemma nmulSet_eq_empty_of_eq_empty {S : Fin n → Set G} {i : Fin n} (h : S i = ∅) :
    nmulSet S = ∅ := NaryHyper.mulSetN_eq_empty_of_eq_empty h

/-- Monotonicity of `nmulSet` in the subset family. -/
lemma nmulSet_mono {S₁ S₂ : Fin n → Set G} (h : ∀ i, S₁ i ⊆ S₂ i) :
    nmulSet S₁ ⊆ nmulSet S₂ := NaryHyper.mulSetN_mono h

end NmulSet

/-- An `n`-ary semigroup: an `n`-ary multiplication satisfying `n`-ary associativity. -/
class NarySemigroup (G : Type*) (n : ℕ) extends NaryMul G n where
  /-- `n`-ary associativity across all split positions `i, j : Fin n`. -/
  nmul_assoc : ∀ (i j : Fin n) (v : Fin (n + (n - 1)) → G),
    nmul (NaryHyper.outerSlice n i (nmul (NaryHyper.innerSlice n i v)) v) =
      nmul (NaryHyper.outerSlice n j (nmul (NaryHyper.innerSlice n j v)) v)

namespace NarySemigroup
variable {G : Type*} {n : ℕ} [NarySemigroup G n]

/-- Setwise `n`-ary associativity for `nmulSet`. -/
theorem nmulSet_assoc (i j : Fin n) (V : Fin (n + (n - 1)) → Set G) :
    nmulSet (NaryHyper.outerSlice n i (nmulSet (NaryHyper.innerSlice n i V)) V) =
      nmulSet (NaryHyper.outerSlice n j (nmulSet (NaryHyper.innerSlice n j V)) V) :=
  NaryHyper.mulSetN_assoc NarySemigroup.nmul_assoc i j V

end NarySemigroup

/-- A commutative `n`-ary semigroup: a `Prop` mixin asserting `nmul (v ∘ σ) = nmul v`. -/
class CommNarySemigroup (G : Type*) (n : ℕ) [NarySemigroup G n] : Prop where
  /-- Permutation invariance `nmul (v ∘ σ) = nmul v`. -/
  nmul_perm : ∀ (v : Fin n → G) (σ : Equiv.Perm (Fin n)),
    NaryMul.nmul (v ∘ σ) = NaryMul.nmul v

namespace CommNarySemigroup
variable {G : Type*} {n : ℕ} [NarySemigroup G n] [CommNarySemigroup G n]

/-- Setwise permutation invariance for `nmulSet`. -/
theorem nmulSet_perm (V : Fin n → Set G) (σ : Equiv.Perm (Fin n)) :
    nmulSet (V ∘ σ) = nmulSet V :=
  NaryHyper.mulSetN_comp_perm CommNarySemigroup.nmul_perm V σ

/-- Swapping two arguments preserves `NaryMul.nmul`. -/
theorem nmul_swap (v : Fin n → G) (i j : Fin n) :
    NaryMul.nmul (v ∘ Equiv.swap i j) = NaryMul.nmul v :=
  CommNarySemigroup.nmul_perm v (Equiv.swap i j)

end CommNarySemigroup

/-- An `n`-ary monoid with zero (`2 ≤ n`): an `n`-ary semigroup with all-slot scalar identity `1`
and absorbing zero `0`. -/
class NaryMonoidWithZero (G : Type*) (n : ℕ) [Zero G] extends NarySemigroup G n, One G where
  /-- Arity at least two (`2 ≤ n`). -/
  two_le_n : 2 ≤ n
  /-- Scalar identity law in every slot `i : Fin n`: `nmul (1, ..., 1, a, 1, ..., 1) = a`. -/
  nmul_one : ∀ (i : Fin n) (a : G), nmul (Function.update (fun _ ↦ 1) i a) = a
  /-- Zero absorption in every slot `i : Fin n`. -/
  nmul_eq_zero_of_eq_zero : ∀ {v : Fin n → G} {i : Fin n}, v i = 0 → nmul v = 0

attribute [simp] NaryMonoidWithZero.nmul_one

namespace NaryMonoidWithZero
variable {G : Type*} {n : ℕ} [Zero G] [NaryMonoidWithZero G n]

/-- Scalar identity law in slot `0`: `nmul (a, 1, ..., 1) = a`. -/
@[simp] theorem nmul_one_pad (a : G) :
    NaryMul.nmul (NaryHyper.singlePad (n := n) 1 a) = a := by
  have hn : 0 < n := by have := NaryMonoidWithZero.two_le_n (G := G) (n := n); omega
  have hpad : NaryHyper.singlePad (n := n) (1 : G) a =
      Function.update (fun _ ↦ (1 : G)) ⟨0, hn⟩ a := by
    ext k; simp only [NaryHyper.singlePad_apply, Function.update_apply, Fin.ext_iff]
  rw [hpad, NaryMonoidWithZero.nmul_one]

/-- Updating any slot `i : Fin n` of a tuple to `0` produces `0` under `nmul`. -/
@[simp] theorem nmul_update_zero (v : Fin n → G) (i : Fin n) :
    NaryMul.nmul (Function.update v i 0) = 0 :=
  NaryMonoidWithZero.nmul_eq_zero_of_eq_zero (Function.update_self i 0 v)

/-- Multiplying the all-zero tuple yields `0`. -/
@[simp] theorem nmul_const_zero :
    NaryMul.nmul (fun _ : Fin n ↦ (0 : G)) = 0 :=
  have hn : 0 < n := by have := NaryMonoidWithZero.two_le_n (G := G) (n := n); omega
  NaryMonoidWithZero.nmul_eq_zero_of_eq_zero (i := ⟨0, hn⟩) rfl

/-- Multiplying the all-one tuple yields `1`. -/
@[simp] theorem nmul_const_one :
    NaryMul.nmul (fun _ : Fin n ↦ (1 : G)) = 1 := by
  rw [← NaryHyper.singlePad_self (n := n) (1 : G), NaryMonoidWithZero.nmul_one_pad]

end NaryMonoidWithZero

/-! ### Section 4: Commutative Krasner `(m, n)`-Hyperrings, `nmulBin`, `iterNmul`, and `nmulPow` -/

/-- A commutative Krasner `(m, n)`-hyperring: a canonical `m`-ary hypergroup `(G, haddN, 0, -)`
equipped with a commutative `n`-ary monoid-with-zero multiplication distributing over `haddN`. -/
class CommKrasnerMnHyperring (G : Type*) (m n : ℕ) extends
    CanonicalNaryHypergroup G m, NaryMonoidWithZero G n, CommNarySemigroup G n where
  /-- Distributivity of `nmul` over `haddN` in slot `0`. -/
  nmul_haddN : ∀ (v : Fin n → G) (u : Fin m → G),
    (fun x ↦ nmul (Function.update v ⟨0, Nat.lt_of_lt_of_le (by decide) two_le_n⟩ x)) ''
        haddN u =
      haddN (fun j ↦ nmul (Function.update v ⟨0, Nat.lt_of_lt_of_le (by decide) two_le_n⟩ (u j)))

namespace CommKrasnerMnHyperring

section Basic
variable {G : Type*} {n : ℕ} [Zero G] [NaryMonoidWithZero G n]

/-- Scalar identity `1` is neutral in every slot `i : Fin n`. -/
theorem nmul_one_at (i : Fin n) (a : G) :
    NaryMul.nmul (Function.update (fun _ ↦ (1 : G)) i a) = a :=
  NaryMonoidWithZero.nmul_one i a

end Basic

section HyperringBasic
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Distributivity of `nmul` over `haddN` in every slot `i : Fin n`. -/
theorem nmul_haddN_at (i : Fin n) (v : Fin n → G) (u : Fin m → G) :
    (fun x ↦ NaryMul.nmul (Function.update v i x)) '' NaryHyperAdd.haddN u =
      NaryHyperAdd.haddN (fun j ↦ NaryMul.nmul (Function.update v i (u j))) := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin n := ⟨0, by omega⟩
  let σ := Equiv.swap i₀ i
  have hperm : ∀ x : G, NaryMul.nmul (Function.update v i x) =
      NaryMul.nmul (Function.update (v ∘ σ) i₀ x) := fun x ↦ by
    have hcomp : Function.update v i x ∘ σ = Function.update (v ∘ σ) i₀ x := by
      ext k; by_cases hk : k = i₀
      · subst hk; simp [σ]
      · have hne : σ k ≠ i := fun h ↦ hk (σ.injective (by simpa [σ] using h))
        simp [Function.update_of_ne hk, Function.update_of_ne hne]
    rw [← CommNarySemigroup.nmul_perm _ σ, hcomp]
  simp_rw [hperm]
  exact CommKrasnerMnHyperring.nmul_haddN (v ∘ σ) u

/-- Sign absorption in every slot `i : Fin n`: negating one argument negates the product. -/
theorem nmul_neg_at (i : Fin n) (v : Fin n → G) :
    NaryMul.nmul (Function.update v i (-v i)) = -NaryMul.nmul v := by
  have h0 : (0 : G) ∈ (fun x ↦ NaryMul.nmul (Function.update v i x)) ''
      NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 (v i) (-v i)) :=
    ⟨0, CanonicalNaryHypergroup.zero_mem_haddN_neg (v i),
      NaryMonoidWithZero.nmul_update_zero v i⟩
  rw [nmul_haddN_at i v (NaryHyper.pairPad (n := m) 0 (v i) (-v i))] at h0
  have hpad : (fun j ↦ NaryMul.nmul (Function.update v i
        (NaryHyper.pairPad (n := m) 0 (v i) (-v i) j))) =
      NaryHyper.pairPad (n := m) 0 (NaryMul.nmul v)
        (NaryMul.nmul (Function.update v i (-v i))) := by
    ext j; simp only [NaryHyper.pairPad_apply]; split_ifs <;> simp
  rw [hpad, CanonicalNaryHypergroup.zero_mem_haddN_pairPad_iff] at h0
  exact h0

end HyperringBasic

section BinaryMul

/-- Induced binary multiplication `x · y := nmul (x, y, 1, ..., 1)` (kept as a `def` rather than
a global `Mul` instance to avoid diamonds). -/
def nmulBin {G : Type*} {n : ℕ} [NaryMul G n] [One G] (x y : G) : G :=
  NaryMul.nmul (NaryHyper.pairPad (n := n) 1 x y)

/-- Definitional unfolding of `CommKrasnerMnHyperring.nmulBin`. -/
lemma nmulBin_def {G : Type*} {n : ℕ} [NaryMul G n] [One G] (x y : G) :
    nmulBin (n := n) x y = NaryMul.nmul (NaryHyper.pairPad (n := n) 1 x y) := rfl

section BinaryMonoid
variable {G : Type*} {n : ℕ} [Zero G] [NaryMonoidWithZero G n] [CommNarySemigroup G n]

/-- Commutativity of `nmulBin`. -/
theorem nmulBin_comm (x y : G) : nmulBin (n := n) x y = nmulBin (n := n) y x := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  rw [nmulBin_def, nmulBin_def, ← NaryHyper.pairPad_comp_swap_zero_one hn,
    CommNarySemigroup.nmul_swap]

/-- Associativity of `nmulBin`. -/
theorem nmulBin_assoc (x y z : G) :
    nmulBin (n := n) (nmulBin (n := n) x y) z = nmulBin (n := n) x (nmulBin (n := n) y z) := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let v : Fin (n + (n - 1)) → G := fun r ↦
    if r.val = 0 then x else if r.val = 1 then y else if r.val = n then z else 1
  have hin0 : NaryHyper.innerSlice n ⟨0, by omega⟩ v = NaryHyper.pairPad 1 x y := by
    ext j; have := j.isLt; simp only [NaryHyper.innerSlice_apply, Nat.zero_add,
      NaryHyper.pairPad_apply, v]; split_ifs <;> first | rfl | omega
  have hout0 : NaryHyper.outerSlice n ⟨0, by omega⟩ (nmulBin (n := n) x y) v =
      NaryHyper.pairPad 1 (nmulBin (n := n) x y) z := by
    ext k; have := k.isLt; simp only [NaryHyper.outerSlice_apply, NaryHyper.pairPad_apply, v]
    split_ifs <;> first | rfl | omega
  have hin1 : NaryHyper.innerSlice n ⟨1, by omega⟩ v =
      NaryHyper.pairPad 1 y z ∘ Equiv.swap ⟨1, by omega⟩ ⟨n - 1, by omega⟩ := by
    ext j; have := j.isLt
    simp only [NaryHyper.innerSlice_apply, Function.comp_apply, NaryHyper.pairPad_apply, v]
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hne0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [hj_eq, Equiv.swap_apply_of_ne_of_ne hne01 hne0n]; simp
    · rcases eq_or_ne j.val (n - 1) with hjn | hjn
      · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext hjn
        rw [hj_eq, Equiv.swap_apply_right]
        simp [show 1 + (n - 1) = n by omega, show ¬ n = 0 by omega, show ¬ n = 1 by omega]
      · rcases eq_or_ne j.val 1 with hj1 | hj1
        · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
          have hge3 : 3 ≤ n := by omega
          rw [hj_eq, Equiv.swap_apply_left]
          simp [show ¬ n - 1 = 0 by omega, show ¬ n - 1 = 1 by omega,
            show ¬ (1 + 1 : ℕ) = n by omega]
        · have hne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hj1 (congrArg Fin.val h)
          have hnen : j ≠ ⟨n - 1, by omega⟩ := fun h ↦ hjn (congrArg Fin.val h)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hnen]
          simp [hj0, hj1, show ¬ 1 + j.val = n by omega]
  have hout1 : NaryHyper.outerSlice n ⟨1, by omega⟩ (nmulBin (n := n) y z) v =
      NaryHyper.pairPad 1 x (nmulBin (n := n) y z) := by
    ext k; have := k.isLt; simp only [NaryHyper.outerSlice_apply, NaryHyper.pairPad_apply, v]
    split_ifs <;> first | rfl | omega
  have hassoc := NarySemigroup.nmul_assoc ⟨0, by omega⟩ ⟨1, by omega⟩ v
  rw [hin0, ← nmulBin_def x y, hout0, hin1, CommNarySemigroup.nmul_swap, ← nmulBin_def y z,
    hout1] at hassoc
  exact hassoc

omit [CommNarySemigroup G n] in
/-- Right scalar identity for `nmulBin`: `nmulBin x 1 = x`. -/
@[simp] theorem nmulBin_one (x : G) : nmulBin (n := n) x 1 = x := by
  rw [nmulBin_def, NaryHyper.pairPad_right_eq, NaryMonoidWithZero.nmul_one_pad]

/-- Left scalar identity for `nmulBin`: `nmulBin 1 x = x`. -/
@[simp] theorem one_nmulBin (x : G) : nmulBin (n := n) 1 x = x := by
  rw [nmulBin_comm, nmulBin_one]

omit [CommNarySemigroup G n] in
/-- Right zero absorption for `nmulBin`: `nmulBin x 0 = 0`. -/
@[simp] theorem nmulBin_zero (x : G) : nmulBin (n := n) x 0 = 0 := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  exact NaryMonoidWithZero.nmul_eq_zero_of_eq_zero (i := ⟨1, by omega⟩) (by simp)

/-- Left zero absorption for `nmulBin`: `nmulBin 0 x = 0`. -/
@[simp] theorem zero_nmulBin (x : G) : nmulBin (n := n) 0 x = 0 := by
  rw [nmulBin_comm, nmulBin_zero]

private lemma list_foldr_nmulBin_concat (l : List G) (a : G) :
    (l ++ [a]).foldr (nmulBin (n := n)) 1 =
      nmulBin (n := n) (l.foldr (nmulBin (n := n)) 1) a := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih, nmulBin_assoc]

private lemma list_foldr_nmulBin_append (l₁ l₂ : List G) :
    (l₁ ++ l₂).foldr (nmulBin (n := n)) 1 =
      nmulBin (n := n) (l₁.foldr (nmulBin (n := n)) 1) (l₂.foldr (nmulBin (n := n)) 1) := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih, nmulBin_assoc]

/-- Decomposition of `nmul v` as a `List.foldr` over `nmulBin`. -/
theorem nmul_eq_list_foldr (v : Fin n → G) :
    NaryMul.nmul v = (List.ofFn v).foldr (nmulBin (n := n)) 1 := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  suffices h : ∀ (k : ℕ) (hk : k ≤ n) (u : Fin n → G),
      (∀ j : Fin n, k ≤ j.val → u j = 1) →
      NaryMul.nmul u = (List.ofFn (fun i : Fin k ↦ u ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)).foldr
        (nmulBin (n := n)) 1 from
    h n le_rfl v (fun j hj ↦ absurd j.isLt (by omega))
  intro k hk; induction k with
  | zero =>
    intro u hsupp; rw [show u = fun _ ↦ 1 from funext fun j ↦ hsupp j (Nat.zero_le _),
      NaryMonoidWithZero.nmul_const_one, List.ofFn_zero, List.foldr_nil]
  | succ k ih =>
    intro u hsupp; rcases eq_or_ne k 0 with rfl | hk0
    · have hu : u = NaryHyper.singlePad 1 (u ⟨0, by omega⟩) := by
        ext j; rcases j with ⟨_ | j, hj⟩ <;> simp [hsupp]
      rw [hu, NaryMonoidWithZero.nmul_one_pad, List.ofFn_succ, List.ofFn_zero,
        List.foldr_cons, List.foldr_nil, nmulBin_one]; rfl
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hassoc := NarySemigroup.nmul_assoc ⟨0, by omega⟩ ⟨k, hk⟩
        (NaryHyper.peelVec n 1 u k hk)
      rw [NaryHyper.innerSlice_zero_peelVec 1 u k hk1 hk (fun j hj ↦ hsupp j (by omega)),
        NaryHyper.outerSlice_zero_peelVec 1 u k hk1 hk, ← nmulBin_def,
        NaryHyper.innerSlice_k_peelVec 1 u k hk1 hk, nmul_one_at,
        NaryHyper.outerSlice_k_peelVec 1 u k hk1 hk (fun j hj ↦ hsupp j (by omega))] at hassoc
      have hih := ih (Nat.le_of_lt hk) (Function.update u ⟨k, hk⟩ 1) fun j hj ↦ by
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp
        · rw [Function.update_of_ne hjk]
          exact hsupp j (by have : j.val ≠ k := fun h ↦ hjk (Fin.ext h); omega)
      have hofFn : List.ofFn (fun i : Fin (k + 1) ↦ u ⟨i.val, by omega⟩) =
          List.ofFn (fun i : Fin k ↦ u ⟨i.val, by omega⟩) ++ [u ⟨k, hk⟩] := by
        rw [List.ofFn_succ', List.concat_eq_append]; rfl
      have hupd_eq : (fun i : Fin k ↦ Function.update u ⟨k, hk⟩ 1 ⟨i.val, by omega⟩) =
          fun i : Fin k ↦ u ⟨i.val, by omega⟩ := by
        ext i; rw [Function.update_of_ne (fun h ↦ by
          have hv := congrArg Fin.val h; have := i.isLt; dsimp at hv; omega)]
      rw [← hassoc, hih, hupd_eq, hofFn, list_foldr_nmulBin_concat]

end BinaryMonoid

section BinaryHyperring
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Right sign law for `nmulBin`: `nmulBin x (-y) = -nmulBin x y`. -/
theorem nmulBin_neg (x y : G) :
    nmulBin (n := n) x (-y) = -nmulBin (n := n) x y := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₁ : Fin n := ⟨1, by omega⟩
  have h1 : NaryHyper.pairPad (n := n) 1 x (-y) =
      Function.update (NaryHyper.pairPad (n := n) 1 x y) i₁
        (-(NaryHyper.pairPad (n := n) 1 x y i₁)) := by
    ext j; simp only [NaryHyper.pairPad_apply, Function.update_apply, Fin.ext_iff, i₁]
    split_ifs <;> simp_all
  rw [nmulBin_def, h1, nmul_neg_at, nmulBin_def]

/-- Left sign law for `nmulBin`: `nmulBin (-x) y = -nmulBin x y`. -/
theorem neg_nmulBin (x y : G) : nmulBin (n := n) (-x) y = -nmulBin (n := n) x y := by
  rw [nmulBin_comm, nmulBin_neg, nmulBin_comm]

/-- Left distributivity of `nmulBin` over `m`-ary hyperaddition `haddN`. -/
theorem nmulBin_haddN (x : G) (u : Fin m → G) :
    (nmulBin (n := n) x ·) '' NaryHyperAdd.haddN u =
      NaryHyperAdd.haddN (fun j ↦ nmulBin (n := n) x (u j)) := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₁ : Fin n := ⟨1, by omega⟩
  have hfun : ∀ y : G, nmulBin (n := n) x y =
      NaryMul.nmul (Function.update (NaryHyper.singlePad (n := n) 1 x) i₁ y) := fun y ↦ by
    rw [nmulBin_def, NaryHyper.pairPad_eq_update_singlePad hn]
  simp_rw [hfun]; exact nmul_haddN_at i₁ (NaryHyper.singlePad 1 x) u

/-- Right distributivity of `nmulBin` over `m`-ary hyperaddition `haddN`. -/
theorem haddN_nmulBin (u : Fin m → G) (y : G) :
    (nmulBin (n := n) · y) '' NaryHyperAdd.haddN u =
      NaryHyperAdd.haddN (fun j ↦ nmulBin (n := n) (u j) y) := by
  simp_rw [nmulBin_comm (n := n) _ y]; exact nmulBin_haddN y u

end BinaryHyperring
end BinaryMul

section IterNmul
variable {G : Type*} {n : ℕ}

/-- The `l`-fold iterated `n`-ary product `g_{(l)}` on tuples of length `l * (n - 1) + 1`. -/
def iterNmul [NaryMul G n] : (l : ℕ) → (Fin (l * (n - 1) + 1) → G) → G
  | 0, v => v 0
  | l + 1, v =>
    NaryMul.nmul fun j : Fin n ↦
      if j.val = 0 then
        iterNmul l fun i : Fin (l * (n - 1) + 1) ↦
          v ⟨i.val, Nat.lt_of_lt_of_le i.isLt
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ l)) 1)⟩
      else
        v ⟨l * (n - 1) + j.val, by
          have := j.isLt; have h1 : l * (n - 1) + j.val ≤ l * (n - 1) + (n - 1) := by omega
          have h2 : l * (n - 1) + (n - 1) = (l + 1) * (n - 1) := by rw [Nat.succ_mul]
          omega⟩

/-- Base case `l = 0` of `iterNmul`: `iterNmul 0 v = v 0`. -/
@[simp, grind =] theorem iterNmul_zero [NaryMul G n] (v : Fin (0 * (n - 1) + 1) → G) :
    iterNmul (n := n) 0 v = v 0 := rfl

/-- Step equation for `iterNmul (l + 1) v`. -/
theorem iterNmul_succ [NaryMul G n] (l : ℕ) (v : Fin ((l + 1) * (n - 1) + 1) → G) :
    iterNmul (n := n) (l + 1) v = NaryMul.nmul fun j : Fin n ↦
      if j.val = 0 then
        iterNmul (n := n) l fun i : Fin (l * (n - 1) + 1) ↦
          v ⟨i.val, Nat.lt_of_lt_of_le i.isLt
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ l)) 1)⟩
      else
        v ⟨l * (n - 1) + j.val, by
          have := j.isLt; have h1 : l * (n - 1) + j.val ≤ l * (n - 1) + (n - 1) := by omega
          have h2 : l * (n - 1) + (n - 1) = (l + 1) * (n - 1) := by rw [Nat.succ_mul]
          omega⟩ := rfl

/-- At `l = 1`, `iterNmul 1 v` recovers `nmul`. -/
theorem iterNmul_one [Zero G] [NaryMonoidWithZero G n] (v : Fin (1 * (n - 1) + 1) → G) :
    iterNmul (n := n) 1 v =
      NaryMul.nmul (fun j : Fin n ↦ v ⟨j.val, by
        have := j.isLt; have hn := NaryMonoidWithZero.two_le_n (G := G) (n := n); omega⟩) := by
  rw [iterNmul_succ]; congr 1; ext j
  split_ifs with hj0
  · rw [iterNmul_zero]; congr 1; exact Fin.ext hj0.symm
  · simp

/-- Decomposition of the iterated product `iterNmul l v` as a `List.foldr` over `nmulBin`. -/
theorem iterNmul_eq_list_foldr [Zero G] [NaryMonoidWithZero G n] [CommNarySemigroup G n] :
    ∀ (l : ℕ) (v : Fin (l * (n - 1) + 1) → G),
      iterNmul (n := n) l v = (List.ofFn v).foldr (nmulBin (n := n)) 1
  | 0, v => by
    have hof : List.ofFn v = [v 0] := by
      rw [List.ofFn_congr (by omega : 0 * (n - 1) + 1 = 1) v, List.ofFn_succ, List.ofFn_zero]; rfl
    rw [iterNmul_zero, hof, List.foldr_cons, List.foldr_nil, nmulBin_one]
  | l + 1, v => by
    have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
    let pref : Fin (l * (n - 1) + 1) → G := fun i ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ l)) 1)⟩
    have htail_lt : ∀ j : Fin (n - 1), l * (n - 1) + 1 + j.val < (l + 1) * (n - 1) + 1 :=
      fun j ↦ by have := j.isLt; rw [Nat.succ_mul]; omega
    let tail : Fin (n - 1) → G := fun j ↦ v ⟨l * (n - 1) + 1 + j.val, htail_lt j⟩
    have ih := iterNmul_eq_list_foldr l pref
    rw [iterNmul_succ, nmul_eq_list_foldr]
    let w : Fin n → G := fun j ↦ if j.val = 0 then iterNmul (n := n) l pref
      else v ⟨l * (n - 1) + j.val, by have := j.isLt; rw [Nat.succ_mul]; omega⟩
    have hw_cons : List.ofFn w = iterNmul (n := n) l pref :: List.ofFn tail := by
      rw [List.ofFn_congr (by omega : n = (n - 1) + 1) w, List.ofFn_succ]
      refine congrArg₂ List.cons (by simp [w]) (congrArg List.ofFn (funext fun j ↦ ?_))
      have hj := j.isLt
      simp [w, tail, Nat.add_comm 1 j.val, Nat.add_assoc]
    have hv_app : List.ofFn v = List.ofFn pref ++ List.ofFn tail := by
      have hlen : (l + 1) * (n - 1) + 1 = (l * (n - 1) + 1) + (n - 1) := by
        rw [Nat.succ_mul]; omega
      rw [List.ofFn_congr hlen v, ← List.ofFn_fin_append]
      refine congrArg List.ofFn (funext fun r ↦ ?_); have := r.isLt
      rcases lt_or_ge r.val (l * (n - 1) + 1) with hlt | hge
      · have hr : r = Fin.castAdd (n - 1) ⟨r.val, hlt⟩ := Fin.ext rfl
        rw [hr, Fin.append_left]; rfl
      · have hr : r = Fin.natAdd (l * (n - 1) + 1) ⟨r.val - (l * (n - 1) + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hr, Fin.append_right]; congr 1
    change (List.ofFn w).foldr (nmulBin (n := n)) 1 = (List.ofFn v).foldr (nmulBin (n := n)) 1
    rw [hw_cons, List.foldr_cons, ih, hv_app, list_foldr_nmulBin_append]

end IterNmul

section NmulPow
variable {G : Type*} {n : ℕ}

/-- Binary-iterated `n`-ary power `nmulPow a r` defined by `1` at `0` and
`nmulBin (nmulPow a r) a`. -/
def nmulPow [NaryMul G n] [One G] (a : G) : ℕ → G
  | 0 => 1
  | r + 1 => nmulBin (n := n) (nmulPow a r) a

/-- Zero exponent `nmulPow a 0 = 1`. -/
@[simp, grind =] theorem nmulPow_zero [NaryMul G n] [One G] (a : G) :
    nmulPow (n := n) a 0 = 1 := rfl

/-- Successor exponent `nmulPow a (r + 1) = nmulBin (nmulPow a r) a`. -/
@[simp, grind =] theorem nmulPow_succ [NaryMul G n] [One G] (a : G) (r : ℕ) :
    nmulPow (n := n) a (r + 1) = nmulBin (n := n) (nmulPow (n := n) a r) a := rfl

section PowLaws
variable [Zero G] [NaryMonoidWithZero G n] [CommNarySemigroup G n]

/-- Exponent `1` recovers `a`: `nmulPow a 1 = a`. -/
theorem nmulPow_one (a : G) : nmulPow (n := n) a 1 = a := by
  rw [nmulPow_succ, nmulPow_zero, one_nmulBin]

/-- Exponent addition law `nmulPow a (r + s) = nmulBin (nmulPow a r) (nmulPow a s)`. -/
theorem nmulPow_add (a : G) (r s : ℕ) :
    nmulPow (n := n) a (r + s) =
      nmulBin (n := n) (nmulPow (n := n) a r) (nmulPow (n := n) a s) := by
  induction s with
  | zero => simp
  | succ s ih => rw [← Nat.add_assoc, nmulPow_succ, ih, nmulPow_succ, nmulBin_assoc]

private lemma nmulBin_list_foldr_zipWith :
    ∀ (k : ℕ) (u v : Fin k → G),
      nmulBin (n := n) ((List.ofFn u).foldr (nmulBin (n := n)) 1)
          ((List.ofFn v).foldr (nmulBin (n := n)) 1) =
        (List.ofFn (fun i ↦ nmulBin (n := n) (u i) (v i))).foldr (nmulBin (n := n)) 1
  | 0, _, _ => by simp
  | k + 1, u, v => by
    have ih := nmulBin_list_foldr_zipWith k (Fin.tail u) (Fin.tail v)
    simp only [List.ofFn_succ, List.foldr_cons]
    have htail_u : (fun i : Fin k ↦ u i.succ) = Fin.tail u := rfl
    have htail_v : (fun i : Fin k ↦ v i.succ) = Fin.tail v := rfl
    have htail_uv : (fun i : Fin k ↦ nmulBin (n := n) (u i.succ) (v i.succ)) =
        fun i : Fin k ↦ nmulBin (n := n) (Fin.tail u i) (Fin.tail v i) := rfl
    rw [htail_u, htail_v, htail_uv, ← ih]
    set A := (List.ofFn (Fin.tail u)).foldr (nmulBin (n := n)) 1
    set B := (List.ofFn (Fin.tail v)).foldr (nmulBin (n := n)) 1
    simp only [nmulBin_assoc]; congr 1
    rw [← nmulBin_assoc A (v 0) B, nmulBin_comm A (v 0), nmulBin_assoc]

private lemma nmulBin_nmul (u v : Fin n → G) :
    nmulBin (n := n) (NaryMul.nmul u) (NaryMul.nmul v) =
      NaryMul.nmul (fun i ↦ nmulBin (n := n) (u i) (v i)) := by
  rw [nmul_eq_list_foldr, nmul_eq_list_foldr, nmul_eq_list_foldr]
  exact nmulBin_list_foldr_zipWith n u v

/-- Powers commute with `n`-ary multiplication:
`nmulPow (nmul v) r = nmul (fun i ↦ nmulPow (v i) r)`. -/
theorem nmulPow_nmul (v : Fin n → G) (r : ℕ) :
    nmulPow (n := n) (NaryMul.nmul v) r = NaryMul.nmul (fun i ↦ nmulPow (n := n) (v i) r) := by
  induction r with
  | zero => simp
  | succ r ih => simp only [nmulPow_succ, ih, nmulBin_nmul]

private lemma list_replicate_foldr_nmulBin (a : G) (r : ℕ) :
    (List.replicate r a).foldr (nmulBin (n := n)) 1 = nmulPow (n := n) a r := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.replicate_succ, List.foldr_cons, ih, nmulPow_succ, nmulBin_comm]

/-- For `r ≤ n`, `nmulPow a r` equals the `1`-padded `n`-ary product with `r` copies of `a`. -/
theorem nmulPow_eq_nmul_pad (a : G) {r : ℕ} (hrn : r ≤ n) :
    nmulPow (n := n) a r = NaryMul.nmul (fun i : Fin n ↦ if i.val < r then a else 1) := by
  rw [nmul_eq_list_foldr]
  have hof : List.ofFn (fun i : Fin n ↦ if i.val < r then a else (1 : G)) =
      List.replicate r a ++ List.replicate (n - r) 1 := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 _
      simp only [List.getElem_ofFn, List.getElem_append, List.length_replicate]
      split_ifs <;> simp
  have hones : ∀ t : ℕ, (List.replicate t (1 : G)).foldr (nmulBin (n := n)) 1 = 1 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => simp [List.replicate_succ, ih]
  rw [hof, list_foldr_nmulBin_append, hones, nmulBin_one, list_replicate_foldr_nmulBin]

/-- On lengths `l * (n - 1) + 1`, `nmulPow a (l * (n - 1) + 1)` equals `iterNmul l (fun _ ↦ a)`. -/
theorem nmulPow_eq_iterNmul (a : G) (l : ℕ) :
    nmulPow (n := n) a (l * (n - 1) + 1) = iterNmul (n := n) l (fun _ ↦ a) := by
  rw [iterNmul_eq_list_foldr, List.ofFn_const, list_replicate_foldr_nmulBin]

end PowLaws
end NmulPow
end CommKrasnerMnHyperring
end NaryHyper

end
