module

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import PaperLib.Algebra.NaryHyperstructure.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Multivalued Commutative Krasner `(m, n)`-Hyperring Models

This module constructs and verifies two genuine multivalued families of commutative Krasner
`(m, n)`-hyperrings on real intervals:

1. **Upper-ray models `NaryHyper.IciOrZero α`** (`[α, ∞) ∪ {0}` for `1 ≤ α`):
   equipped with self-inverse negation `-x = x`, ordinary real multiplication, and multivalued
   hyperaddition `x + y = [x, ∞) ∪ {0}` when `x = y ≠ 0`, `{y}` / `{x}` for zero summands, and
   `{min x y}` otherwise. For every `1 ≤ α`, `IciOrZero α` forms a non-unital commutative Krasner
   hyperring with no zero divisors; at `α = 1`, it becomes a unital commutative Krasner
   `(m, n)`-hyperring and `n`-ary hyperintegral domain (`CommKrasnerMnHyperring (IciOrZero 1) m n`),
   whereas for `1 < α` no multiplicative identity exists (`IciOrZero.not_exists_one_of_one_lt`).
2. **Unit-interval models `NaryHyper.IccUnit a`** (`[0, a]` for `0 < a ≤ 1`):
   equipped with self-inverse negation `-p = p`, ordinary real multiplication, and multivalued
   hyperaddition `p + q = [0, p]` when `p = q` and `{max p q}` when `p ≠ q`. For every
   `0 < a ≤ 1`, `IccUnit a` forms a non-unital commutative Krasner hyperring with no zero
   divisors; at `a = 1`, it becomes a unital commutative Krasner `(m, n)`-hyperring and `n`-ary
   hyperintegral domain (`CommKrasnerMnHyperring (IccUnit 1) m n`), whereas for `0 < a < 1` no
   multiplicative identity exists (`IccUnit.not_exists_one_of_lt_one`).

## Main declarations
- `NaryHyper.IciOrZero`, `NaryHyper.IciOrZero.val`, `NaryHyper.IciOrZero.property`,
  `NaryHyper.IciOrZero.ofReal`, `NaryHyper.IciOrZero.instAddCanonicalHypergroup`,
  `NaryHyper.IciOrZero.instNonUnitalKrasnerHyperring`,
  `NaryHyper.IciOrZero.instCommKrasnerHyperring`,
  `NaryHyper.IciOrZero.instCommKrasnerMnHyperring`, `NaryHyper.IciOrZero.not_exists_one_of_one_lt`:
  the upper-ray Krasner `(m, n)`-hyperring family.
- `NaryHyper.IccUnit`, `NaryHyper.IccUnit.val`, `NaryHyper.IccUnit.nonneg`,
  `NaryHyper.IccUnit.le_bound`, `NaryHyper.IccUnit.ofReal`,
  `NaryHyper.IccUnit.instAddCanonicalHypergroup`,
  `NaryHyper.IccUnit.instNonUnitalKrasnerHyperring`, `NaryHyper.IccUnit.instCommKrasnerHyperring`,
  `NaryHyper.IccUnit.instCommKrasnerMnHyperring`, `NaryHyper.IccUnit.not_exists_one_of_lt_one`:
  the unit-interval Krasner `(m, n)`-hyperring family.
- `NaryHyper.exists_multivalued_commKrasnerMnHyperring`,
  `NaryHyper.exists_proper_multivalued_commKrasnerMnHyperring`,
  `NaryHyper.exists_nonunital_krasnerHyperring_not_unital`: non-vacuity and separation
  witnesses for all `m, n ≥ 2`.
-/

@[expose] public section

namespace NaryHyper

/-! ### Section 1: Private `(m, n)`-ary Lifting Helpers -/

section PrivateHelpers

private lemma haddLeft_zero_eq {H : Type*} [Polygroup H] (S : Set H) :
    haddLeft (0 : H) S = S := by
  ext z; simp only [mem_haddLeft_iff, Polygroup.zero_hadd, Set.mem_singleton_iff]
  exact ⟨fun ⟨b, hb, hzb⟩ ↦ hzb ▸ hb, fun hz ↦ ⟨z, hz, rfl⟩⟩

private lemma haddList_nonempty {H : Type*} [Polygroup H] (l : List H) :
    (haddList l).Nonempty := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    rw [Polygroup.haddList_cons]; obtain ⟨b, hb⟩ := ih
    obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x b; exact ⟨z, mem_haddLeft_iff.mpr ⟨b, hb, hz⟩⟩

private lemma haddList_append {H : Type*} [AddCanonicalHypergroup H] (l₁ l₂ : List H) :
    haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂) := by
  induction l₁ with
  | nil => rw [List.nil_append, haddList_nil, haddSet_singleton_left, haddLeft_zero_eq]
  | cons x xs ih =>
    rw [List.cons_append, Polygroup.haddList_cons, Polygroup.haddList_cons, ih,
      ← haddSet_singleton_left, ← haddSet_singleton_left, AddMartyHypergroup.haddSet_assoc]

private lemma haddList_replicate_zero {H : Type*} [Polygroup H] (k : ℕ) :
    haddList (List.replicate k (0 : H)) = {0} := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Polygroup.haddList_cons, ih, haddLeft_singleton, Polygroup.zero_hadd]

private lemma biUnion_haddList_middle {H : Type*} [AddCanonicalHypergroup H]
    (l₁ l₂ : List H) (S : Set H) :
    (⋃ x ∈ S, haddList (l₁ ++ x :: l₂)) = haddSet (haddList l₁) (haddSet S (haddList l₂)) := by
  ext z; simp only [Set.mem_iUnion, exists_prop, haddList_append, Polygroup.haddList_cons,
    ← haddSet_singleton_left, mem_haddSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, hx, a, ha, b, ⟨_, rfl, v, hv, hbu⟩, hza⟩ ↦ ⟨a, ha, b, ⟨x, hx, v, hv, hbu⟩, hza⟩,
    fun ⟨a, ha, b, ⟨x, hx, v, hv, hbx⟩, hza⟩ ↦ ⟨x, hx, a, ha, b, ⟨x, rfl, v, hv, hbx⟩, hza⟩⟩

private lemma list_ofFn_split {α : Type*} {m : ℕ} (v : Fin m → α) (i : Fin m) :
    List.ofFn v =
      List.ofFn (fun k : Fin i.val ↦ v ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩) ++ v i ::
        List.ofFn (fun k : Fin (m - 1 - i.val) ↦
          v ⟨i.val + 1 + k.val, by have := i.isLt; have := k.isLt; omega⟩) := by
  have hi := i.isLt; apply List.ext_getElem; · simp; omega
  intro r hr1 _; simp only [List.length_ofFn] at hr1
  rw [List.getElem_ofFn]; simp only [List.getElem_append, List.length_ofFn]
  split_ifs
  · rw [List.getElem_ofFn]
  · simp only [List.getElem_cons]; split_ifs
    · congr 1; exact Fin.ext (by dsimp; omega)
    · rw [List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)

private lemma list_ofFn_inner_outer {α : Type*} {n : ℕ} (i : Fin n)
    (x : α) (v : Fin (n + (n - 1)) → α) :
    let pref := List.ofFn (fun k : Fin i.val ↦ v ⟨k.val, by have := i.isLt; omega⟩)
    let suff := List.ofFn (fun k : Fin (n - 1 - i.val) ↦
      v ⟨i.val + n + k.val, by have := i.isLt; have := k.isLt; omega⟩)
    List.ofFn (NaryHyper.outerSlice n i x v) = pref ++ x :: suff ∧
      List.ofFn v = pref ++ List.ofFn (NaryHyper.innerSlice n i v) ++ suff := by
  intro pref suff; have hi := i.isLt; constructor
  · apply List.ext_getElem; · simp [pref, suff]; omega
    intro r hr1 _; simp only [List.length_ofFn] at hr1
    rw [List.getElem_ofFn, NaryHyper.outerSlice_apply]
    simp only [List.getElem_append, List.length_ofFn, pref, suff]
    split_ifs with h1 h2
    · rw [List.getElem_ofFn]
    · simp only [List.getElem_cons, h2, Nat.sub_self, ↓reduceDIte]
    · simp only [List.getElem_cons, show r - i.val ≠ 0 by omega, ↓reduceDIte]
      rw [List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
  · apply List.ext_getElem; · simp [pref, suff]; omega
    intro r hr1 _; simp only [List.length_ofFn] at hr1
    rw [List.getElem_ofFn]
    simp only [List.getElem_append, List.length_append, List.length_ofFn, pref, suff]
    split_ifs
    · rw [List.getElem_ofFn]
    · rw [List.getElem_ofFn, NaryHyper.innerSlice_apply]; congr 1; exact Fin.ext (by dsimp; omega)
    · rw [List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)

private lemma list_ofFn_singlePad_zero {α : Type*} {m : ℕ} (hm : 2 ≤ m) (z a : α) :
    List.ofFn (NaryHyper.singlePad (n := m) z a) = a :: List.replicate (m - 1) z := by
  apply List.ext_getElem; · simp; omega
  intro r hr1 _; simp only [List.length_ofFn] at hr1
  rw [List.getElem_ofFn, NaryHyper.singlePad_apply]; rcases r with _ | r' <;> simp

private lemma list_ofFn_pairPad_zero {α : Type*} {m : ℕ} (hm : 2 ≤ m) (z a b : α) :
    List.ofFn (NaryHyper.pairPad (n := m) z a b) = a :: b :: List.replicate (m - 2) z := by
  apply List.ext_getElem; · simp; omega
  intro r hr1 _; simp only [List.length_ofFn] at hr1
  rw [List.getElem_ofFn, NaryHyper.pairPad_apply]; rcases r with _ | _ | r' <;> simp

private lemma list_ofFn_revVec {α : Type*} {m : ℕ} (i : Fin m) (z : α) (f : Fin m → α) :
    List.ofFn (NaryHyper.revVec i z f) = z ::
      (List.ofFn (fun k : Fin i.val ↦ f ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩) ++
        List.ofFn (fun k : Fin (m - 1 - i.val) ↦
          f ⟨i.val + 1 + k.val, by have := i.isLt; have := k.isLt; omega⟩)) := by
  have hi := i.isLt; apply List.ext_getElem; · simp; omega
  intro r hr1 _; simp only [List.length_ofFn] at hr1
  rw [List.getElem_ofFn, NaryHyper.revVec_apply]; rcases r with _ | r'
  · simp
  · simp only [List.getElem_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      List.getElem_append, List.length_ofFn, Nat.add_sub_cancel, ↓reduceDIte]
    by_cases hle : r' + 1 ≤ i.val
    · simp only [hle, ↓reduceIte, show r' < i.val by omega, ↓reduceDIte]; rw [List.getElem_ofFn]
    · simp only [hle, ↓reduceIte, show ¬ r' < i.val by omega, ↓reduceDIte]
      rw [List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)

private lemma haddList_ofFn_assoc {H : Type*} [AddCanonicalHypergroup H] {m : ℕ}
    (i j : Fin m) (v : Fin (m + (m - 1)) → H) :
    (⋃ x ∈ haddList (List.ofFn (NaryHyper.innerSlice m i v)),
        haddList (List.ofFn (NaryHyper.outerSlice m i x v))) =
      ⋃ y ∈ haddList (List.ofFn (NaryHyper.innerSlice m j v)),
        haddList (List.ofFn (NaryHyper.outerSlice m j y v)) := by
  have key : ∀ k : Fin m,
      (⋃ x ∈ haddList (List.ofFn (NaryHyper.innerSlice m k v)),
          haddList (List.ofFn (NaryHyper.outerSlice m k x v))) =
        haddList (List.ofFn v) := fun k ↦ by
    have hsplit := fun x ↦ list_ofFn_inner_outer k x v
    simp_rw [fun x ↦ (hsplit x).1]
    rw [biUnion_haddList_middle, ← haddList_append, ← haddList_append, ← List.append_assoc,
      ← (hsplit 0).2]
  exact (key i).trans (key j).symm

private lemma haddList_ofFn_singlePad {H : Type*} [Polygroup H] {m : ℕ} (hm : 2 ≤ m) (a : H) :
    haddList (List.ofFn (NaryHyper.singlePad (n := m) 0 a)) = {a} := by
  rw [list_ofFn_singlePad_zero hm, Polygroup.haddList_cons, haddList_replicate_zero,
    haddLeft_singleton, Polygroup.hadd_zero]

private lemma zero_mem_haddList_ofFn_pairPad {H : Type*} [Polygroup H] {m : ℕ} (hm : 2 ≤ m)
    (a : H) : (0 : H) ∈ haddList (List.ofFn (NaryHyper.pairPad (n := m) 0 a (-a))) := by
  rw [list_ofFn_pairPad_zero hm, Polygroup.haddList_cons, Polygroup.haddList_cons,
    haddList_replicate_zero, haddLeft_singleton, Polygroup.hadd_zero, haddLeft_singleton]
  exact Polygroup.zero_mem_hadd_neg a

private lemma mem_haddList_ofFn_rev {H : Type*} [AddCanonicalHypergroup H] {m : ℕ}
    {v : Fin m → H} {z : H} (hz : z ∈ haddList (List.ofFn v)) (i : Fin m) :
    v i ∈ haddList (List.ofFn (NaryHyper.revVec i z (fun j ↦ -v j))) := by
  let l₁ := List.ofFn (fun k : Fin i.val ↦ v ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩)
  let l₂ := List.ofFn (fun k : Fin (m - 1 - i.val) ↦
    v ⟨i.val + 1 + k.val, by have := i.isLt; have := k.isLt; omega⟩)
  change z ∈ haddList (List.ofFn v) at hz; rw [list_ofFn_split v i] at hz
  change z ∈ haddList (l₁ ++ v i :: l₂) at hz
  rw [haddList_append, Polygroup.haddList_cons, ← haddSet_singleton_left,
    ← AddMartyHypergroup.haddSet_assoc, AddCanonicalHypergroup.haddSet_comm (haddList l₁) {v i},
    AddMartyHypergroup.haddSet_assoc, haddSet_singleton_left, ← haddList_append] at hz
  rcases mem_haddLeft_iff.mp hz with ⟨w, hw, hzw⟩
  have hneg : -w ∈ haddList ((l₁ ++ l₂).map (- ·)) := by
    rw [← AddCanonicalHypergroup.image_neg_haddList]; exact ⟨w, hw, rfl⟩
  rw [list_ofFn_revVec i z (fun j ↦ -v j), Polygroup.haddList_cons]
  rw [List.map_append, List.map_ofFn, List.map_ofFn] at hneg
  exact mem_haddLeft_iff.mpr ⟨-w, hneg, (Polygroup.mem_hadd_rev hzw).1⟩

private lemma prod_fin_assoc {n : ℕ} (i j : Fin n) (v : Fin (n + (n - 1)) → ℝ) :
    (∏ k : Fin n, NaryHyper.outerSlice n i (∏ r : Fin n, NaryHyper.innerSlice n i v r) v k) =
      ∏ k : Fin n, NaryHyper.outerSlice n j (∏ r : Fin n, NaryHyper.innerSlice n j v r) v k := by
  have key : ∀ k : Fin n,
      (∏ r : Fin n, NaryHyper.outerSlice n k (∏ s : Fin n, NaryHyper.innerSlice n k v s) v r) =
        ∏ r : Fin (n + (n - 1)), v r := fun k ↦ by
    have hsplit := list_ofFn_inner_outer k (∏ s : Fin n, NaryHyper.innerSlice n k v s) v
    rw [← Fin.prod_ofFn, hsplit.1, List.prod_append, List.prod_cons, ← Fin.prod_ofFn,
      ← mul_assoc, ← List.prod_append, ← List.prod_append, ← hsplit.2, Fin.prod_ofFn]
  exact (key i).trans (key j).symm

private lemma prod_singlePad_real {n : ℕ} (hn : 1 ≤ n) (e a : ℝ) :
    (∏ i : Fin n, NaryHyper.singlePad (n := n) e a i) = a * e ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ NaryHyper.singlePad e a i)
    (Finset.mem_univ i₀)]
  have h0 : NaryHyper.singlePad (n := n) e a i₀ = a := by simp [i₀]
  have hrest : ∏ i ∈ Finset.univ.erase i₀, NaryHyper.singlePad (n := n) e a i = e ^ (n - 1) := by
    have hc : ∀ i ∈ Finset.univ.erase i₀, NaryHyper.singlePad (n := n) e a i = e := fun i hi ↦ by
      simp [show i.val ≠ 0 from fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)]
    rw [Finset.prod_congr rfl hc, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  rw [h0, hrest]

private lemma prod_pairPad_real {n : ℕ} (hn : 2 ≤ n) (x y : ℝ) :
    (∏ i : Fin n, NaryHyper.pairPad (n := n) 1 x y i) = x * y := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hne01 : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
      (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ i₁⟩)]
  have h0 : NaryHyper.pairPad (n := n) 1 x y i₀ = x := by simp [i₀]
  have h1 : NaryHyper.pairPad (n := n) 1 x y i₁ = y := by simp [i₁]
  have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase i₁, NaryHyper.pairPad (n := n) 1 x y i = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h),
        show i.val ≠ 1 from fun h ↦ hi1 (Fin.ext h)]
  rw [h0, h1, hrest, mul_one]

private lemma prod_update_zero_real {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) (x : ℝ) :
    (∏ i : Fin n, Function.update v ⟨0, hn⟩ x i) =
      x * ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, v i := by
  let i₀ : Fin n := ⟨0, hn⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Function.update v i₀ x i)
    (Finset.mem_univ i₀), Function.update_self]
  exact congrArg (x * ·) (Finset.prod_congr rfl fun i hi ↦
    Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _)

private lemma singlePad_prod_eq_self_eq_one {n : ℕ} (hn : 2 ≤ n) {e a : ℝ}
    (he0 : 0 ≤ e) (ha0 : a ≠ 0) (h : (∏ i : Fin n, NaryHyper.singlePad (n := n) e a i) = a) :
    e = 1 := by
  rw [prod_singlePad_real (by omega)] at h
  exact (pow_eq_one_iff_of_nonneg he0 (by omega)).mp
    (mul_left_cancel₀ ha0 (h.trans (mul_one a).symm))

private lemma haddList_const_one_eq_univ {H : Type*} [AddCanonicalHypergroup H] [One H]
    (h11 : HyperAdd.hadd (1 : H) 1 = Set.univ) :
    ∀ {m : ℕ}, 2 ≤ m → haddList (List.ofFn (fun _ : Fin m ↦ (1 : H))) = Set.univ := by
  have hmem : ∀ k : ℕ, (1 : H) ∈ haddList (List.replicate (k + 1) (1 : H)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, Polygroup.haddList_cons]
      exact mem_haddLeft_iff.mpr ⟨1, ih, h11 ▸ Set.mem_univ 1⟩
  intro m hm; rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  rw [List.ofFn_const, List.replicate_succ, Polygroup.haddList_cons]
  refine Set.eq_univ_iff_forall.mpr fun z ↦ mem_haddLeft_iff.mpr ⟨1, hmem k, ?_⟩
  rw [h11]; exact Set.mem_univ z

end PrivateHelpers

/-! ### Section 2: Upper-Ray Model `IciOrZero α` (`[α, ∞) ∪ {0}`) -/

/-- The upper-ray carrier `[α, ∞) ∪ {0} ⊆ ℝ` wrapped as a distinct type to avoid typeclass
diamonds with `ℝ` and stored via a subtype so the structure carries no bare `Prop` fields. -/
structure IciOrZero (α : ℝ) where
  /-- Underlying subtype in `{x : ℝ // x = 0 ∨ α ≤ x}`. -/
  toSubtype : {x : ℝ // x = 0 ∨ α ≤ x}

namespace IciOrZero

section Core
variable {α : ℝ}

/-- Underlying real number of an element of `IciOrZero α`. -/
def val (x : IciOrZero α) : ℝ := x.toSubtype.1

/-- Membership invariant `x.val = 0 ∨ α ≤ x.val` for every `x : IciOrZero α`. -/
theorem property (x : IciOrZero α) : x.val = 0 ∨ α ≤ x.val := x.toSubtype.2

/-- Construct an element of `IciOrZero α` from `x : ℝ` satisfying `x = 0 ∨ α ≤ x`. -/
def ofReal (α : ℝ) (x : ℝ) (hx : x = 0 ∨ α ≤ x) : IciOrZero α := ⟨⟨x, hx⟩⟩

/-- Underlying real number of `IciOrZero.ofReal α x hx`. -/
@[simp, grind =] theorem val_ofReal (x : ℝ) (hx : x = 0 ∨ α ≤ x) :
    (ofReal α x hx).val = x := rfl

/-- Two elements of `IciOrZero α` are equal if and only if their real values coincide. -/
@[ext] theorem ext {x y : IciOrZero α} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg IciOrZero.mk (Subtype.ext h)

/-- Injectivity of `IciOrZero.val`. -/
theorem val_injective : Function.Injective (val (α := α)) := fun _ _ h ↦ ext h

/-- Equality of `val` projections characterizes equality in `IciOrZero α`. -/
@[simp, grind =] theorem val_inj {x y : IciOrZero α} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff

/-- Scalar zero `0` in `IciOrZero α`. -/
instance instZero : Zero (IciOrZero α) := ⟨⟨⟨0, Or.inl rfl⟩⟩⟩

/-- Underlying real number of `0 : IciOrZero α`. -/
@[simp, grind =] theorem val_zero : (0 : IciOrZero α).val = 0 := rfl

/-- `x.val = 0` characterizes `x = 0` in `IciOrZero α`. -/
@[simp, grind =] theorem val_eq_zero_iff {x : IciOrZero α} : x.val = 0 ↔ x = 0 := by
  rw [← val_zero, val_inj]

/-- Self-inverse additive negation `-x = x` on `IciOrZero α`. -/
instance instNeg : Neg (IciOrZero α) := ⟨fun x ↦ x⟩

/-- Negation on `IciOrZero α` is the identity map. -/
@[simp, grind =] theorem neg_eq_self (x : IciOrZero α) : -x = x := rfl

/-- Additive negation on `IciOrZero α` is involutive. -/
instance instInvolutiveNeg : InvolutiveNeg (IciOrZero α) := ⟨fun _ ↦ rfl⟩

/-- Upper-ray hyperaddition on `IciOrZero α`: `0` is scalar neutral, `x + x = [x, ∞) ∪ {0}` for
`x ≠ 0`, and `x + y = {min x y}` for distinct nonzero `x, y`. -/
noncomputable instance instHyperAdd : HyperAdd (IciOrZero α) where
  hadd x y := by
    classical
    exact
      if x = 0 then {y}
      else if y = 0 then {x}
      else if x = y then {z : IciOrZero α | z.val = 0 ∨ x.val ≤ z.val}
      else {if x.val ≤ y.val then x else y}

/-- Membership characterization for `HyperAdd.hadd` on `IciOrZero α`. -/
theorem mem_hadd_iff {x y z : IciOrZero α} :
    z ∈ HyperAdd.hadd x y ↔
      (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨
      (x ≠ 0 ∧ x = y ∧ (z = 0 ∨ x.val ≤ z.val)) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ ((x.val ≤ y.val ∧ z = x) ∨ (y.val < x.val ∧ z = y))) := by
  classical
  change z ∈ (if x = 0 then {y} else if y = 0 then {x}
    else if x = y then {w : IciOrZero α | w.val = 0 ∨ x.val ≤ w.val}
    else {if x.val ≤ y.val then x else y}) ↔ _
  by_cases hx : x = 0
  · subst hx; by_cases hy : y = 0 <;> simp [hy, Ne.symm]
  · by_cases hy : y = 0
    · subst hy; simp [hx]
    · by_cases hxy : x = y
      · subst hxy; simp [hx]
      · by_cases hle : x.val ≤ y.val
        · simp [hx, hy, hxy, hle, not_lt.mpr hle]
        · simp [hx, hy, hxy, hle, lt_of_not_ge hle]

/-- Left scalar zero law `0 + y = {y}` in `IciOrZero α`. -/
theorem hadd_zero_left (y : IciOrZero α) : HyperAdd.hadd (0 : IciOrZero α) y = {y} := by
  ext z; rw [mem_hadd_iff]; by_cases hy : y = 0 <;> simp [hy, Ne.symm]

/-- Right scalar zero law `x + 0 = {x}` in `IciOrZero α`. -/
theorem hadd_zero_right (x : IciOrZero α) : HyperAdd.hadd x (0 : IciOrZero α) = {x} := by
  ext z; rw [mem_hadd_iff]; by_cases hx : x = 0 <;> simp [hx]

/-- Self-hyperaddition `x + x = {z | z.val = 0 ∨ x.val ≤ z.val}` for nonzero `x : IciOrZero α`. -/
@[simp] theorem hadd_self_of_ne_zero {x : IciOrZero α} (hx : x ≠ 0) :
    HyperAdd.hadd x x = {z : IciOrZero α | z.val = 0 ∨ x.val ≤ z.val} := by
  ext z; simp [mem_hadd_iff, hx]

/-- Hyperaddition `x + y = {x}` when `x ≠ 0` and `x.val < y.val`. -/
@[simp] theorem hadd_of_ne_zero_of_lt {x y : IciOrZero α} (hx : x ≠ 0) (hxy : x.val < y.val) :
    HyperAdd.hadd x y = {x} := by
  ext z; by_cases hy : y = 0
  · subst hy; rw [hadd_zero_right]
  · have hne : x ≠ y := fun h ↦ lt_irrefl _ (h ▸ hxy)
    simp [mem_hadd_iff, hx, hy, hne, hxy.le, not_lt.mpr hxy.le]

/-- Hyperaddition `x + y = {y}` when `y ≠ 0` and `y.val < x.val`. -/
@[simp] theorem hadd_of_ne_zero_of_gt {x y : IciOrZero α} (hy : y ≠ 0) (hyx : y.val < x.val) :
    HyperAdd.hadd x y = {y} := by
  ext z; by_cases hx : x = 0
  · subst hx; rw [hadd_zero_left]
  · have hne : x ≠ y := fun h ↦ lt_irrefl _ (h ▸ hyx)
    simp [mem_hadd_iff, hx, hy, hne, hyx, not_le.mpr hyx]

/-- Every nonzero element of `IciOrZero α` is at least `α`. -/
theorem le_of_ne_zero {x : IciOrZero α} (hx : x ≠ 0) : α ≤ x.val :=
  (x.property).resolve_left (mt val_eq_zero_iff.mp hx)

/-- Commutativity of hyperaddition on `IciOrZero α`. -/
theorem hadd_comm (x y : IciOrZero α) : HyperAdd.hadd x y = HyperAdd.hadd y x := by
  by_cases hx : x = 0
  · subst hx; rw [hadd_zero_left, hadd_zero_right]
  · by_cases hy : y = 0
    · subst hy; rw [hadd_zero_right, hadd_zero_left]
    · rcases lt_trichotomy x.val y.val with hlt | heq | hgt
      · rw [hadd_of_ne_zero_of_lt hx hlt, hadd_of_ne_zero_of_gt hx hlt]
      · obtain rfl := ext heq; rfl
      · rw [hadd_of_ne_zero_of_gt hy hgt, hadd_of_ne_zero_of_lt hy hgt]

private lemma haddLeft_eq_haddRight (x : IciOrZero α) (S : Set (IciOrZero α)) :
    haddLeft x S = haddRight S x := by
  ext z; simp only [mem_haddLeft_iff, mem_haddRight_iff, hadd_comm x]

private lemma haddRight_ray_lt {u c : IciOrZero α} (hc : c ≠ 0) (hcu : c.val < u.val) :
    haddRight {z : IciOrZero α | z.val = 0 ∨ u.val ≤ z.val} c = {c} := by
  ext w; simp only [mem_haddRight_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
  · rintro ⟨z, hz0 | huz, hw⟩
    · rw [val_eq_zero_iff.mp hz0, hadd_zero_left, Set.mem_singleton_iff] at hw; exact hw
    · rw [hadd_of_ne_zero_of_gt hc (lt_of_lt_of_le hcu huz), Set.mem_singleton_iff] at hw
      exact hw
  · intro hw; subst hw; exact ⟨0, Or.inl rfl, by rw [hadd_zero_left]; exact Set.mem_singleton w⟩

/-- `m`-ary hyperaddition on `IciOrZero α` via finite-list hypersums `haddList (List.ofFn v)`. -/
noncomputable instance instNaryHyperAdd {m : ℕ} : NaryHyperAdd (IciOrZero α) m where
  haddN v := haddList (List.ofFn v)

/-- Evaluation of `NaryHyperAdd.haddN` on `IciOrZero α`. -/
@[simp] theorem haddN_eq {m : ℕ} (v : Fin m → IciOrZero α) :
    NaryHyperAdd.haddN v = haddList (List.ofFn v) := rfl

end Core

section FactOneLe
variable {α : ℝ} [Fact (1 ≤ α)]

private lemma one_le_alpha : 1 ≤ α := Fact.out

/-- Every element of `IciOrZero α` (`1 ≤ α`) is nonnegative. -/
theorem nonneg (x : IciOrZero α) : 0 ≤ x.val :=
  (x.property).elim (fun h ↦ h ▸ le_rfl) fun ha ↦ le_trans (le_trans zero_le_one one_le_alpha) ha

/-- Every nonzero element of `IciOrZero α` (`1 ≤ α`) is at least `1`. -/
theorem one_le_of_ne_zero {x : IciOrZero α} (hx : x ≠ 0) : 1 ≤ x.val :=
  le_trans one_le_alpha (le_of_ne_zero hx)

/-- Every nonzero element of `IciOrZero α` (`1 ≤ α`) is strictly positive. -/
theorem pos_of_ne_zero {x : IciOrZero α} (hx : x ≠ 0) : 0 < x.val :=
  lt_of_lt_of_le zero_lt_one (one_le_of_ne_zero hx)

/-- `IciOrZero α` (`1 ≤ α`) is nontrivial (`0 ≠ ofReal α α`). -/
instance instNontrivial : Nontrivial (IciOrZero α) :=
  ⟨0, ofReal α α (Or.inr le_rfl), fun h ↦ by
    have : (0 : ℝ) = α := congrArg val h; linarith [one_le_alpha (α := α)]⟩

private lemma haddRight_ray_ge {u c : IciOrZero α} (hu : u ≠ 0) (hc : c ≠ 0)
    (huc : u.val ≤ c.val) :
    haddRight {z : IciOrZero α | z.val = 0 ∨ u.val ≤ z.val} c =
      {w : IciOrZero α | w.val = 0 ∨ u.val ≤ w.val} := by
  ext w; simp only [mem_haddRight_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨z, hz0 | huz, hw⟩
    · rw [val_eq_zero_iff.mp hz0, hadd_zero_left, Set.mem_singleton_iff] at hw
      exact hw ▸ Or.inr huc
    · have hz : z ≠ 0 := fun h ↦ by linarith [val_eq_zero_iff.mpr h, pos_of_ne_zero hu]
      rcases lt_trichotomy z.val c.val with hzc | hzc | hzc
      · rw [hadd_of_ne_zero_of_lt hz hzc, Set.mem_singleton_iff] at hw; exact hw ▸ Or.inr huz
      · obtain rfl := ext hzc; rw [hadd_self_of_ne_zero hz, Set.mem_ofPred_eq] at hw
        exact hw.elim Or.inl fun hzw ↦ Or.inr (le_trans huz hzw)
      · rw [hadd_of_ne_zero_of_gt hc hzc, Set.mem_singleton_iff] at hw; exact hw ▸ Or.inr huc
  · rintro (hw0 | huw)
    · exact ⟨c, Or.inr huc, by rw [hadd_self_of_ne_zero hc, Set.mem_ofPred_eq]; exact Or.inl hw0⟩
    · by_cases hwc : c.val ≤ w.val
      · exact ⟨c, Or.inr huc, by rw [hadd_self_of_ne_zero hc, Set.mem_ofPred_eq]; exact Or.inr hwc⟩
      · have hw0 : w ≠ 0 := fun h ↦ by linarith [val_eq_zero_iff.mpr h, pos_of_ne_zero hu]
        exact ⟨w, Or.inr huw, by
          rw [hadd_of_ne_zero_of_lt hw0 (lt_of_not_ge hwc)]; exact Set.mem_singleton w⟩

/-- Associativity of hyperaddition on `IciOrZero α` (`1 ≤ α`). -/
theorem hadd_assoc (a b c : IciOrZero α) :
    haddRight (HyperAdd.hadd a b) c = haddLeft a (HyperAdd.hadd b c) := by
  by_cases ha : a = 0
  · subst ha; rw [hadd_zero_left, haddRight_singleton]
    ext z; simp only [mem_haddLeft_iff, hadd_zero_left, Set.mem_singleton_iff]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w, hw, hzw⟩ ↦ hzw ▸ hw⟩
  · by_cases hb : b = 0
    · subst hb; rw [hadd_zero_right, hadd_zero_left, haddRight_singleton, haddLeft_singleton]
    · by_cases hc : c = 0
      · subst hc; rw [hadd_zero_right, haddLeft_singleton]
        ext z; simp only [mem_haddRight_iff, hadd_zero_right, Set.mem_singleton_iff]
        exact ⟨fun ⟨w, hw, hzw⟩ ↦ hzw ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
      · rcases lt_trichotomy a.val b.val with hab | hab | hba
        · rw [hadd_of_ne_zero_of_lt ha hab, haddRight_singleton]
          rcases lt_trichotomy b.val c.val with hbc | hbc | hcb
          · rw [hadd_of_ne_zero_of_lt hb hbc, haddLeft_singleton,
              hadd_of_ne_zero_of_lt ha (lt_trans hab hbc), hadd_of_ne_zero_of_lt ha hab]
          · obtain rfl := ext hbc; rw [hadd_self_of_ne_zero hb, haddLeft_eq_haddRight,
              haddRight_ray_lt ha hab, hadd_of_ne_zero_of_lt ha hab]
          · rw [hadd_of_ne_zero_of_gt hc hcb, haddLeft_singleton]
        · obtain rfl := ext hab; rw [hadd_self_of_ne_zero ha]
          rcases lt_trichotomy a.val c.val with hac | hac | hca
          · rw [haddRight_ray_ge ha hc hac.le, hadd_of_ne_zero_of_lt ha hac,
              haddLeft_singleton, hadd_self_of_ne_zero ha]
          · obtain rfl := ext hac
            rw [hadd_self_of_ne_zero ha, haddLeft_eq_haddRight, haddRight_ray_ge ha ha le_rfl]
          · rw [haddRight_ray_lt hc hca, hadd_of_ne_zero_of_gt hc hca, haddLeft_singleton,
              hadd_of_ne_zero_of_gt hc hca]
        · rw [hadd_of_ne_zero_of_gt hb hba, haddRight_singleton]
          rcases lt_trichotomy b.val c.val with hbc | hbc | hcb
          · rw [hadd_of_ne_zero_of_lt hb hbc, haddLeft_singleton, hadd_of_ne_zero_of_gt hb hba]
          · obtain rfl := ext hbc
            rw [hadd_self_of_ne_zero hb, haddLeft_eq_haddRight, haddRight_ray_ge hb ha hba.le]
          · rw [hadd_of_ne_zero_of_gt hc hcb, haddLeft_singleton,
              hadd_of_ne_zero_of_gt hc (lt_trans hcb hba)]

/-- `AddCanonicalHypergroup` instance on the upper-ray carrier `IciOrZero α` (`1 ≤ α`). -/
noncomputable instance instAddCanonicalHypergroup : AddCanonicalHypergroup (IciOrZero α) where
  hadd_nonempty x y := by
    by_cases hx : x = 0
    · subst hx; exact ⟨y, by rw [hadd_zero_left]; exact Set.mem_singleton y⟩
    · by_cases hy : y = 0
      · subst hy; exact ⟨x, by rw [hadd_zero_right]; exact Set.mem_singleton x⟩
      · rcases lt_trichotomy x.val y.val with hlt | heq | hgt
        · exact ⟨x, by rw [hadd_of_ne_zero_of_lt hx hlt]; exact Set.mem_singleton x⟩
        · obtain rfl := ext heq; exact ⟨x, by rw [hadd_self_of_ne_zero hx]; exact Or.inr le_rfl⟩
        · exact ⟨y, by rw [hadd_of_ne_zero_of_gt hy hgt]; exact Set.mem_singleton y⟩
  hadd_assoc := hadd_assoc
  zero_hadd := hadd_zero_left
  hadd_zero := hadd_zero_right
  mem_hadd_rev {x y z} hz := by
    suffices h : ∀ u v w : IciOrZero α, w ∈ HyperAdd.hadd u v → u ∈ HyperAdd.hadd w v by
      exact ⟨h x y z hz, by rw [hadd_comm]; exact h y x z (hadd_comm x y ▸ hz)⟩
    intro u v w hw; by_cases hu : u = 0
    · subst hu; rw [hadd_zero_left, Set.mem_singleton_iff] at hw; rw [hw]
      by_cases hv : v = 0
      · subst hv; rw [hadd_zero_left]; exact Set.mem_singleton 0
      · rw [hadd_self_of_ne_zero hv]; exact Or.inl rfl
    · by_cases hv : v = 0
      · subst hv; rw [hadd_zero_right, Set.mem_singleton_iff] at hw
        rw [hw, hadd_zero_right]; exact Set.mem_singleton u
      · rcases lt_trichotomy u.val v.val with huv | huv | huv
        · rw [hadd_of_ne_zero_of_lt hu huv, Set.mem_singleton_iff] at hw
          rw [hw, hadd_of_ne_zero_of_lt hu huv]; exact Set.mem_singleton u
        · obtain rfl := ext huv; rw [hadd_self_of_ne_zero hu, Set.mem_ofPred_eq] at hw
          rcases hw with hw0 | huw
          · rw [val_eq_zero_iff.mp hw0, hadd_zero_left]; exact Set.mem_singleton u
          · by_cases hw_eq : w = u
            · rw [hw_eq, hadd_self_of_ne_zero hu]; exact Or.inr le_rfl
            · rw [hadd_of_ne_zero_of_gt hu (lt_of_le_of_ne huw (fun h ↦ hw_eq (ext h.symm)))]
              exact Set.mem_singleton u
        · rw [hadd_of_ne_zero_of_gt hv huv, Set.mem_singleton_iff] at hw
          rw [hw, hadd_self_of_ne_zero hv]; exact Or.inr huv.le
  hadd_comm := hadd_comm

/-- Multiplication on `IciOrZero α` (`1 ≤ α`) inherited from `ℝ`. -/
noncomputable instance instMul : Mul (IciOrZero α) where
  mul x y := ⟨⟨x.val * y.val, by
    by_cases hx : x = 0; · left; simp [hx]
    · by_cases hy : y = 0; · left; simp [hy]
      · right; nlinarith [le_of_ne_zero hx, le_of_ne_zero hy, one_le_alpha (α := α)]⟩⟩

/-- Underlying real value of a product in `IciOrZero α` (`1 ≤ α`). -/
@[simp, grind =] theorem val_mul (x y : IciOrZero α) : (x * y).val = x.val * y.val := rfl

/-- `Semigroup` instance on `IciOrZero α` (`1 ≤ α`). -/
noncomputable instance instSemigroup : Semigroup (IciOrZero α) where
  mul_assoc a b c := ext (mul_assoc a.val b.val c.val)

/-- `CommSemigroup` instance on `IciOrZero α` (`1 ≤ α`). -/
noncomputable instance instCommSemigroup : CommSemigroup (IciOrZero α) where
  mul_comm a b := ext (mul_comm a.val b.val)

/-- `MulZeroClass` instance on `IciOrZero α` (`1 ≤ α`). -/
noncomputable instance instMulZeroClass : MulZeroClass (IciOrZero α) where
  zero_mul a := ext (zero_mul a.val); mul_zero a := ext (mul_zero a.val)

/-- `SemigroupWithZero` instance on `IciOrZero α` (`1 ≤ α`). -/
noncomputable instance instSemigroupWithZero : SemigroupWithZero (IciOrZero α) :=
  { instSemigroup, instMulZeroClass with }

/-- `IciOrZero α` (`1 ≤ α`) has no zero divisors. -/
instance instNoZeroDivisors : NoZeroDivisors (IciOrZero α) where
  eq_zero_or_eq_zero_of_mul_eq_zero h :=
    (mul_eq_zero.mp (congrArg val h)).imp val_eq_zero_iff.mp val_eq_zero_iff.mp

/-- Left distributivity of multiplication over hyperaddition in `IciOrZero α` (`1 ≤ α`). -/
theorem mul_hadd (x y z : IciOrZero α) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  by_cases hx : x = 0
  · subst hx; obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty y z
    ext u; simp only [Set.mem_image, zero_mul, Polygroup.zero_hadd, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hu⟩ ↦ hu.symm, fun hu ↦ ⟨w, hw, hu.symm⟩⟩
  · have hxpos : 0 < x.val := pos_of_ne_zero hx
    by_cases hy : y = 0; · subst hy; simp [mul_zero]
    · by_cases hz : z = 0; · subst hz; simp [mul_zero]
      · have hxy0 : x * y ≠ 0 := mul_ne_zero hx hy; have hxz0 : x * z ≠ 0 := mul_ne_zero hx hz
        rcases lt_trichotomy y.val z.val with hyz | hyz | hyz
        · rw [hadd_of_ne_zero_of_lt hy hyz, Set.image_singleton,
            hadd_of_ne_zero_of_lt hxy0
              (show (x * y).val < (x * z).val from mul_lt_mul_of_pos_left hyz hxpos)]
        · obtain rfl := ext hyz; rw [hadd_self_of_ne_zero hy, hadd_self_of_ne_zero hxy0]
          ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
          · rintro ⟨u, hu0 | hyu, rfl⟩
            · left; simp [hu0]
            · right; exact mul_le_mul_of_nonneg_left hyu hxpos.le
          · rintro (hw0 | hxyw)
            · exact ⟨0, Or.inl rfl, ext (by simp [hw0])⟩
            · have hy_le : y.val ≤ w.val / x.val :=
                (le_div_iff₀ hxpos).mpr (by simpa [mul_comm] using hxyw)
              exact ⟨ofReal α (w.val / x.val) (Or.inr (le_trans (le_of_ne_zero hy) hy_le)),
                Or.inr hy_le, ext (by simp [mul_div_cancel₀ _ hxpos.ne'])⟩
        · rw [hadd_of_ne_zero_of_gt hz hyz, Set.image_singleton,
            hadd_of_ne_zero_of_gt hxz0
              (show (x * z).val < (x * y).val from mul_lt_mul_of_pos_left hyz hxpos)]

/-- Right distributivity of multiplication over hyperaddition in `IciOrZero α` (`1 ≤ α`). -/
theorem hadd_mul (x y z : IciOrZero α) :
    (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z) := by
  have hm : (· * z) = (z * ·) := funext fun u ↦ mul_comm u z
  rw [hm, mul_hadd z x y, mul_comm z x, mul_comm z y]

/-- Non-unital commutative Krasner hyperring structure on `IciOrZero α` (`1 ≤ α`). -/
noncomputable instance instNonUnitalKrasnerHyperring :
    NonUnitalKrasnerHyperring (IciOrZero α) where
  mul_hadd := mul_hadd; hadd_mul := hadd_mul

/-- Nonemptiness of `m`-ary hyperaddition in `IciOrZero α` (`1 ≤ α`). -/
theorem haddN_nonempty {m : ℕ} (v : Fin m → IciOrZero α) :
    (NaryHyperAdd.haddN v).Nonempty := haddList_nonempty (List.ofFn v)

/-- `m`-ary associativity of hyperaddition in `IciOrZero α` (`1 ≤ α`). -/
theorem haddN_assoc {m : ℕ} (i j : Fin m) (v : Fin (m + (m - 1)) → IciOrZero α) :
    (⋃ x ∈ NaryHyperAdd.haddN (NaryHyper.innerSlice m i v),
        NaryHyperAdd.haddN (NaryHyper.outerSlice m i x v)) =
      ⋃ y ∈ NaryHyperAdd.haddN (NaryHyper.innerSlice m j v),
        NaryHyperAdd.haddN (NaryHyper.outerSlice m j y v) :=
  haddList_ofFn_assoc i j v

/-- Scalar neutrality of `0` in `m`-ary hyperaddition on `IciOrZero α` (`1 ≤ α`, `m ≥ 2`). -/
theorem haddN_zero {m : ℕ} [m.AtLeastTwo] (a : IciOrZero α) :
    NaryHyperAdd.haddN (NaryHyper.singlePad (n := m) 0 a) = {a} :=
  haddList_ofFn_singlePad Nat.AtLeastTwo.prop a

/-- Additive inverse law in `m`-ary hyperaddition on `IciOrZero α` (`1 ≤ α`, `m ≥ 2`). -/
theorem zero_mem_haddN_neg {m : ℕ} [m.AtLeastTwo] (a : IciOrZero α) :
    (0 : IciOrZero α) ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a (-a)) :=
  zero_mem_haddList_ofFn_pairPad Nat.AtLeastTwo.prop a

/-- `m`-ary reversibility on `IciOrZero α` (`1 ≤ α`). -/
theorem mem_haddN_rev {m : ℕ} {v : Fin m → IciOrZero α} {z : IciOrZero α}
    (hz : z ∈ NaryHyperAdd.haddN v) (i : Fin m) :
    v i ∈ NaryHyperAdd.haddN (NaryHyper.revVec i z (fun j ↦ -v j)) :=
  mem_haddList_ofFn_rev hz i

/-- Canonical `m`-ary hypergroup structure on `IciOrZero α` (`1 ≤ α`, `m ≥ 2`). -/
noncomputable instance instCanonicalNaryHypergroup {m : ℕ} [m.AtLeastTwo] :
    CanonicalNaryHypergroup (IciOrZero α) m where
  two_le_m := Nat.AtLeastTwo.prop; haddN_nonempty := haddN_nonempty; haddN_assoc := haddN_assoc
  haddN_zero := haddN_zero; zero_mem_haddN_neg := zero_mem_haddN_neg; neg_zero := rfl
  mem_haddN_rev := mem_haddN_rev

/-- `n`-ary multiplication on `IciOrZero α` (`1 ≤ α`, `n ≠ 0`) given by the product in `ℝ`. -/
noncomputable instance instNaryMul {n : ℕ} [NeZero n] : NaryMul (IciOrZero α) n where
  nmul v := ⟨⟨∏ i : Fin n, (v i).val, by
    by_cases h0 : ∃ i : Fin n, (v i).val = 0
    · obtain ⟨i, hi⟩ := h0; left; exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    · push Not at h0; right
      have hall : ∀ i : Fin n, α ≤ (v i).val :=
        fun i ↦ le_of_ne_zero (mt val_eq_zero_iff.mpr (h0 i))
      let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      have hprod_ge : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, (v i).val :=
        Finset.one_le_prod₀ fun i _ ↦ le_trans (one_le_alpha (α := α)) (hall i)
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (v i).val) (Finset.mem_univ i₀)]
      nlinarith [hall i₀, le_trans zero_le_one (one_le_alpha (α := α))]⟩⟩

/-- Underlying real value of an `n`-ary product in `IciOrZero α` (`1 ≤ α`). -/
@[simp, grind =] theorem val_nmul {n : ℕ} [NeZero n] (v : Fin n → IciOrZero α) :
    (NaryMul.nmul v).val = ∏ i : Fin n, (v i).val := rfl

/-- Zero-product characterization showing `IciOrZero α` (`1 ≤ α`) has no `n`-ary zero divisors.
-/
@[simp, grind =] theorem nmul_eq_zero_iff {n : ℕ} [NeZero n] (v : Fin n → IciOrZero α) :
    NaryMul.nmul v = 0 ↔ ∃ i : Fin n, v i = 0 := by
  rw [← val_eq_zero_iff, val_nmul, Finset.prod_eq_zero_iff]; simp

/-- `n`-ary associativity of multiplication on `IciOrZero α` (`1 ≤ α`, `n ≥ 2`). -/
theorem nmul_assoc {n : ℕ} [n.AtLeastTwo] (i j : Fin n) (v : Fin (n + (n - 1)) → IciOrZero α) :
    NaryMul.nmul (NaryHyper.outerSlice n i (NaryMul.nmul (NaryHyper.innerSlice n i v)) v) =
      NaryMul.nmul (NaryHyper.outerSlice n j (NaryMul.nmul (NaryHyper.innerSlice n j v)) v) :=
  ext (by
    simp only [val_nmul]
    have hcomp : ∀ k : Fin n,
        (fun r ↦ (NaryHyper.outerSlice n k (NaryMul.nmul (NaryHyper.innerSlice n k v)) v r).val) =
          NaryHyper.outerSlice n k (∏ r : Fin n, NaryHyper.innerSlice n k (fun s ↦ (v s).val) r)
            (fun s ↦ (v s).val) := fun k ↦ by
      ext r; simp only [NaryHyper.outerSlice_apply]; split_ifs <;> simp
    rw [hcomp i, hcomp j]
    exact prod_fin_assoc i j (fun r ↦ (v r).val))

/-- `n`-ary semigroup instance on `IciOrZero α` (`1 ≤ α`, `n ≥ 2`). -/
noncomputable instance instNarySemigroup {n : ℕ} [n.AtLeastTwo] :
    NarySemigroup (IciOrZero α) n where
  nmul_assoc := nmul_assoc

/-- Commutativity of `n`-ary multiplication on `IciOrZero α` (`1 ≤ α`, `n ≥ 2`). -/
instance instCommNarySemigroup {n : ℕ} [n.AtLeastTwo] : CommNarySemigroup (IciOrZero α) n where
  nmul_perm v σ := ext (by
    simp only [val_nmul, Function.comp_apply]; exact Fintype.prod_equiv σ _ _ (fun _ ↦ rfl))

end FactOneLe

section UnitalOne

/-- Multiplicative identity `1` in `IciOrZero 1`. -/
instance instOne : One (IciOrZero 1) := ⟨⟨⟨1, Or.inr le_rfl⟩⟩⟩

/-- Underlying real number of `1 : IciOrZero 1`. -/
@[simp, grind =] theorem val_one : (1 : IciOrZero 1).val = 1 := rfl

/-- `0 ≠ 1` in `IciOrZero 1`. -/
theorem zero_ne_one : (0 : IciOrZero 1) ≠ 1 := fun h ↦ zero_ne_one' ℝ (congrArg val h)

/-- `CommMonoidWithZero` instance on `IciOrZero 1`. -/
noncomputable instance instCommMonoidWithZero : CommMonoidWithZero (IciOrZero 1) where
  mul := (@instMul 1 ⟨le_rfl⟩).mul
  mul_assoc := (@instSemigroup 1 ⟨le_rfl⟩).mul_assoc
  mul_comm := (@instCommSemigroup 1 ⟨le_rfl⟩).mul_comm
  one := instOne.one; one_mul a := ext (one_mul a.val); mul_one a := ext (mul_one a.val)
  zero := instZero.zero; zero_mul a := ext (zero_mul a.val); mul_zero a := ext (mul_zero a.val)
  npow n a := ⟨⟨a.val ^ n, by
    rcases eq_or_ne a 0 with rfl | ha
    · rcases n with _ | n <;> simp
    · right; exact one_le_pow₀ (@one_le_of_ne_zero 1 ⟨le_rfl⟩ a ha)⟩⟩
  npow_zero a := ext (pow_zero a.val); npow_succ n a := ext (pow_succ a.val n)

/-- Underlying real value of a binary product in `IciOrZero 1`. -/
@[simp, grind =] theorem val_mul_one (x y : IciOrZero 1) : (x * y).val = x.val * y.val := rfl

/-- Unital `KrasnerHyperring` instance on `IciOrZero 1`. -/
noncomputable instance instKrasnerHyperring : KrasnerHyperring (IciOrZero 1) :=
  { @instNonUnitalKrasnerHyperring 1 ⟨le_rfl⟩, instCommMonoidWithZero.toMonoidWithZero with }

/-- Commutative unital `CommKrasnerHyperring` instance on `IciOrZero 1`. -/
noncomputable instance instCommKrasnerHyperring : CommKrasnerHyperring (IciOrZero 1) :=
  { instKrasnerHyperring, instCommMonoidWithZero with }

/-- `NaryMonoidWithZero` instance on `IciOrZero 1` for every `n ≥ 2`. -/
noncomputable instance instNaryMonoidWithZero {n : ℕ} [n.AtLeastTwo] :
    NaryMonoidWithZero (IciOrZero 1) n where
  toNarySemigroup := @instNarySemigroup 1 ⟨le_rfl⟩ n _; two_le_n := Nat.AtLeastTwo.prop
  nmul_one i a := ext (by
    change ∏ j : Fin n, (Function.update (fun _ ↦ (1 : IciOrZero 1)) i a j).val = a.val
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Function.update_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi)
  nmul_eq_zero_of_eq_zero {v i} hi := ext (by
    change ∏ j : Fin n, (v j).val = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg val hi))

/-- Underlying real value of an `n`-ary product in `IciOrZero 1`. -/
@[simp, grind =] theorem val_nmul_one {n : ℕ} [n.AtLeastTwo] (v : Fin n → IciOrZero 1) :
    (NaryMul.nmul v).val = ∏ i : Fin n, (v i).val := rfl

/-- Zero-product characterization showing `IciOrZero 1` is an `n`-ary hyperintegral domain. -/
theorem nmul_one_eq_zero_iff {n : ℕ} [n.AtLeastTwo] (v : Fin n → IciOrZero 1) :
    NaryMul.nmul v = 0 ↔ ∃ i : Fin n, v i = 0 :=
  @nmul_eq_zero_iff 1 ⟨le_rfl⟩ n _ v

/-- Induced binary multiplication `CommKrasnerMnHyperring.nmulBin` on `IciOrZero 1` coincides
with `*`. -/
@[simp, grind =] theorem nmulBin_eq {n : ℕ} [n.AtLeastTwo] (x y : IciOrZero 1) :
    CommKrasnerMnHyperring.nmulBin (n := n) x y = x * y := by
  rw [CommKrasnerMnHyperring.nmulBin_def]; apply ext; rw [val_nmul_one, val_mul_one]
  have hc : (fun i ↦ (NaryHyper.pairPad (n := n) (1 : IciOrZero 1) x y i).val) =
      NaryHyper.pairPad (n := n) 1 x.val y.val := by
    ext i; simp only [NaryHyper.pairPad_apply]; split_ifs <;> simp
  rw [hc]; exact prod_pairPad_real Nat.AtLeastTwo.prop x.val y.val

/-- Commutative Krasner `(m, n)`-hyperring structure on `IciOrZero 1` for all `m, n ≥ 2`. -/
noncomputable instance instCommKrasnerMnHyperring {m n : ℕ} [m.AtLeastTwo] [n.AtLeastTwo] :
    CommKrasnerMnHyperring (IciOrZero 1) m n where
  toCanonicalNaryHypergroup := @instCanonicalNaryHypergroup 1 ⟨le_rfl⟩ m _
  toNaryMonoidWithZero := instNaryMonoidWithZero
  toCommNarySemigroup := @instCommNarySemigroup 1 ⟨le_rfl⟩ n _
  nmul_haddN v u := by
    let hn1 : 1 ≤ n := by have := Nat.AtLeastTwo.prop (n := n); omega
    let i₀ : Fin n := ⟨0, hn1⟩
    let P : IciOrZero 1 :=
      ⟨⟨∏ i ∈ Finset.univ.erase i₀, (v i).val, by
        by_cases h0 : ∃ i ∈ Finset.univ.erase i₀, (v i).val = 0
        · obtain ⟨i, hi, hiv⟩ := h0; left; exact Finset.prod_eq_zero hi hiv
        · push Not at h0; right
          exact Finset.one_le_prod₀ fun i hi ↦
            @one_le_of_ne_zero 1 ⟨le_rfl⟩ (v i) (mt val_eq_zero_iff.mpr (h0 i hi))⟩⟩
    have hprod : ∀ x : IciOrZero 1, NaryMul.nmul (Function.update v i₀ x) = x * P := fun x ↦
      ext (by
        change (∏ i : Fin n, (Function.update v i₀ x i).val) = x.val * P.val
        have hu : (fun i ↦ (Function.update v i₀ x i).val) =
            Function.update (fun i ↦ (v i).val) i₀ x.val := by
          ext i; by_cases h : i = i₀ <;> simp [h]
        rw [hu]; exact prod_update_zero_real hn1 (fun i ↦ (v i).val) x.val)
    change (fun x ↦ NaryMul.nmul (Function.update v i₀ x)) '' NaryHyperAdd.haddN u =
      NaryHyperAdd.haddN (fun j ↦ NaryMul.nmul (Function.update v i₀ (u j)))
    simp_rw [hprod]
    change (· * P) '' haddList (List.ofFn u) = haddList (List.ofFn (fun j ↦ u j * P))
    rw [@NonUnitalKrasnerHyperring.image_mul_right_haddList (IciOrZero 1)
      instCommKrasnerHyperring.toNonUnitalKrasnerHyperring (List.ofFn u) P, List.map_ofFn]; rfl

/-- In `IciOrZero 1`, the binary sum `1 + 1` is the whole space `Set.univ`. -/
theorem hadd_one_one : HyperAdd.hadd (1 : IciOrZero 1) 1 = Set.univ := by
  rw [hadd_self_of_ne_zero zero_ne_one.symm]; exact Set.eq_univ_iff_forall.mpr fun z ↦ z.property

/-- `1 ∈ 1 + 1` in `IciOrZero 1`. -/
theorem one_mem_hadd_one_one : (1 : IciOrZero 1) ∈ HyperAdd.hadd (1 : IciOrZero 1) 1 := by
  rw [hadd_one_one]; exact Set.mem_univ 1

/-- `2 ∈ 1 + 1` in `IciOrZero 1`. -/
theorem two_mem_hadd_one_one :
    ofReal 1 2 (Or.inr (by norm_num)) ∈ HyperAdd.hadd (1 : IciOrZero 1) 1 := by
  rw [hadd_one_one]; exact Set.mem_univ _

/-- `1 + 1` in `IciOrZero 1` is genuinely multivalued (contains distinct elements `1` and `2`). -/
theorem nontrivial_hadd_one_one : (HyperAdd.hadd (1 : IciOrZero 1) 1).Nontrivial :=
  ⟨1, one_mem_hadd_one_one, ofReal 1 2 (Or.inr (by norm_num)), two_mem_hadd_one_one,
    fun h ↦ by have := congrArg val h; norm_num at this⟩

/-- For every `m ≥ 2`, the `m`-ary hypersum `1 + ⋯ + 1` in `IciOrZero 1` is `Set.univ`. -/
theorem haddN_const_one {m : ℕ} [m.AtLeastTwo] :
    NaryHyperAdd.haddN (fun _ : Fin m ↦ (1 : IciOrZero 1)) = Set.univ := by
  rw [haddN_eq]
  exact haddList_const_one_eq_univ (H := IciOrZero 1) hadd_one_one Nat.AtLeastTwo.prop

/-- For every `m ≥ 2`, the `m`-ary hypersum `1 + ⋯ + 1` in `IciOrZero 1` is nontrivial. -/
theorem nontrivial_haddN_const_one {m : ℕ} [m.AtLeastTwo] :
    (NaryHyperAdd.haddN (fun _ : Fin m ↦ (1 : IciOrZero 1))).Nontrivial := by
  rw [haddN_const_one]; exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, zero_ne_one⟩

/-- In `IciOrZero 1`, `2 + 2` is properly multivalued (`Nontrivial` and `≠ Set.univ`). -/
theorem nontrivial_hadd_two_two :
    (HyperAdd.hadd (ofReal 1 2 (Or.inr (by norm_num)))
      (ofReal 1 2 (Or.inr (by norm_num)))).Nontrivial := by
  have h2 : ofReal 1 2 (Or.inr (by norm_num)) ≠ 0 := fun h ↦ by
    have := congrArg val h; norm_num at this
  rw [hadd_self_of_ne_zero h2]
  exact ⟨0, Or.inl rfl, ofReal 1 2 (Or.inr (by norm_num)), Or.inr le_rfl, h2.symm⟩

/-- In `IciOrZero 1`, `2 + 2 ≠ Set.univ` since `1 ∉ 2 + 2`. -/
theorem hadd_two_two_ne_univ :
    HyperAdd.hadd (ofReal 1 2 (Or.inr (by norm_num)))
      (ofReal 1 2 (Or.inr (by norm_num))) ≠ Set.univ := by
  have h2 : ofReal 1 2 (Or.inr (by norm_num)) ≠ 0 := fun h ↦ by
    have := congrArg val h; norm_num at this
  intro h
  have h1 : (1 : IciOrZero 1) ∈ HyperAdd.hadd (ofReal 1 2 (Or.inr (by norm_num)))
      (ofReal 1 2 (Or.inr (by norm_num))) := h ▸ Set.mem_univ 1
  rw [hadd_self_of_ne_zero h2, Set.mem_ofPred_eq] at h1; rcases h1 with h0 | hle <;> norm_num at *

end UnitalOne

section NonUnitalSharpness

/-- For `1 < α`, `IciOrZero α` admits no multiplicative identity (`1 ∉ [α, ∞) ∪ {0}`). -/
theorem not_exists_one_of_one_lt {α : ℝ} (hα : 1 < α) :
    ¬ ∃ e : IciOrZero α, ∀ x : IciOrZero α, e.val * x.val = x.val := by
  rintro ⟨e, he⟩
  have ha : e.val * α = α := he (ofReal α α (Or.inr le_rfl))
  have he1 : e.val = 1 := mul_right_cancel₀ (by linarith) (ha.trans (one_mul α).symm)
  rcases e.property with he0 | hea <;> linarith

/-- For `1 < α`, `IciOrZero α` has no multiplicative identity for its binary multiplication `*`. -/
theorem not_exists_mul_one_of_one_lt {α : ℝ} [Fact (1 ≤ α)] (hα : 1 < α) :
    ¬ ∃ e : IciOrZero α, ∀ x : IciOrZero α, e * x = x := by
  rintro ⟨e, he⟩; exact not_exists_one_of_one_lt hα ⟨e, fun x ↦ congrArg val (he x)⟩

/-- For `1 < α` and `n ≥ 2`, `IciOrZero α` has no scalar identity for its `n`-ary
multiplication `nmul`. -/
theorem not_exists_nary_one_of_one_lt {α : ℝ} [Fact (1 ≤ α)] {n : ℕ} [n.AtLeastTwo]
    (hα : 1 < α) :
    ¬ ∃ e : IciOrZero α,
      ∀ x : IciOrZero α, NaryMul.nmul (NaryHyper.singlePad (n := n) e x) = x := by
  rintro ⟨e, he⟩
  have ha := congrArg val (he (ofReal α α (Or.inr le_rfl)))
  have hc : (fun i ↦ (NaryHyper.singlePad (n := n) e (ofReal α α (Or.inr le_rfl)) i).val) =
      NaryHyper.singlePad (n := n) e.val α := by
    ext i; simp only [NaryHyper.singlePad_apply]; split_ifs <;> simp
  rw [val_nmul, hc] at ha
  have he1 := singlePad_prod_eq_self_eq_one Nat.AtLeastTwo.prop (nonneg e) (by linarith) ha
  rcases e.property with he0 | hea <;> linarith

end NonUnitalSharpness
end IciOrZero

/-! ### Section 3: Unit-Interval Model `IccUnit a` (`[0, a]`) -/

/-- The unit-interval carrier `[0, a] ⊆ ℝ` wrapped as a distinct type to avoid typeclass diamonds
with `ℝ` and stored via `Set.Icc (0 : ℝ) a` so the structure carries no bare `Prop` fields. -/
structure IccUnit (a : ℝ) where
  /-- Underlying subtype in `Set.Icc (0 : ℝ) a`. -/
  toSubtype : Set.Icc (0 : ℝ) a

namespace IccUnit

section Core
variable {a : ℝ}

/-- Underlying real number of an element of `IccUnit a`. -/
def val (p : IccUnit a) : ℝ := p.toSubtype.1

/-- Nonnegativity invariant `0 ≤ p.val` for every `p : IccUnit a`. -/
theorem nonneg (p : IccUnit a) : 0 ≤ p.val := p.toSubtype.2.1

/-- Upper bound invariant `p.val ≤ a` for every `p : IccUnit a`. -/
theorem le_bound (p : IccUnit a) : p.val ≤ a := p.toSubtype.2.2

/-- Construct an element of `IccUnit a` from `p : ℝ` satisfying `0 ≤ p` and `p ≤ a`. -/
def ofReal (a : ℝ) (p : ℝ) (hp0 : 0 ≤ p) (hpa : p ≤ a) : IccUnit a := ⟨⟨p, hp0, hpa⟩⟩

/-- Underlying real number of `IccUnit.ofReal a p hp0 hpa`. -/
@[simp, grind =] theorem val_ofReal (p : ℝ) (hp0 : 0 ≤ p) (hpa : p ≤ a) :
    (ofReal a p hp0 hpa).val = p := rfl

/-- Two elements of `IccUnit a` are equal if and only if their real values coincide. -/
@[ext] theorem ext {p q : IccUnit a} (h : p.val = q.val) : p = q := by
  cases p; cases q; exact congrArg IccUnit.mk (Subtype.ext h)

/-- Injectivity of `IccUnit.val`. -/
theorem val_injective : Function.Injective (val (a := a)) := fun _ _ h ↦ ext h

/-- Equality of `val` projections characterizes equality in `IccUnit a`. -/
@[simp, grind =] theorem val_inj {p q : IccUnit a} : p.val = q.val ↔ p = q :=
  val_injective.eq_iff

/-- Self-inverse additive negation `-p = p` on `IccUnit a`. -/
instance instNeg : Neg (IccUnit a) := ⟨fun p ↦ p⟩

/-- Negation on `IccUnit a` is the identity map. -/
@[simp, grind =] theorem neg_eq_self (p : IccUnit a) : -p = p := rfl

/-- Additive negation on `IccUnit a` is involutive. -/
instance instInvolutiveNeg : InvolutiveNeg (IccUnit a) := ⟨fun _ ↦ rfl⟩

/-- Lower-interval hyperaddition on `IccUnit a`: `p + p = [0, p]` and `p + q = {max p q}` for
`p ≠ q`. -/
noncomputable instance instHyperAdd : HyperAdd (IccUnit a) where
  hadd p q := by
    classical
    exact if p = q then {r : IccUnit a | r.val ≤ p.val} else {if p.val ≤ q.val then q else p}

/-- Membership characterization for `HyperAdd.hadd` on `IccUnit a`. -/
theorem mem_hadd_iff {p q r : IccUnit a} :
    r ∈ HyperAdd.hadd p q ↔
      (p = q ∧ r.val ≤ p.val) ∨
      (p ≠ q ∧ ((p.val ≤ q.val ∧ r = q) ∨ (q.val < p.val ∧ r = p))) := by
  classical
  change r ∈ (if p = q then {s : IccUnit a | s.val ≤ p.val}
    else {if p.val ≤ q.val then q else p}) ↔ _
  by_cases hpq : p = q
  · subst hpq; simp
  · by_cases hle : p.val ≤ q.val
    · simp [hpq, hle, not_lt.mpr hle]
    · simp [hpq, hle, lt_of_not_ge hle]

/-- Self-hyperaddition `p + p = {r | r.val ≤ p.val}` in `IccUnit a`. -/
@[simp] theorem hadd_self (p : IccUnit a) :
    HyperAdd.hadd p p = {r : IccUnit a | r.val ≤ p.val} := by
  ext r; simp [mem_hadd_iff]

/-- Hyperaddition `p + q = {q}` when `p.val < q.val`. -/
@[simp] theorem hadd_of_lt {p q : IccUnit a} (hpq : p.val < q.val) :
    HyperAdd.hadd p q = {q} := by
  have hne : p ≠ q := fun h ↦ lt_irrefl _ (h ▸ hpq)
  ext r; simp [mem_hadd_iff, hne, hpq.le, not_lt.mpr hpq.le]

/-- Hyperaddition `p + q = {p}` when `q.val < p.val`. -/
@[simp] theorem hadd_of_gt {p q : IccUnit a} (hqp : q.val < p.val) :
    HyperAdd.hadd p q = {p} := by
  have hne : p ≠ q := fun h ↦ lt_irrefl _ (h ▸ hqp)
  ext r; simp [mem_hadd_iff, hne, hqp, not_le.mpr hqp]

/-- Commutativity of hyperaddition on `IccUnit a`. -/
theorem hadd_comm (p q : IccUnit a) : HyperAdd.hadd p q = HyperAdd.hadd q p := by
  rcases lt_trichotomy p.val q.val with hlt | heq | hgt
  · rw [hadd_of_lt hlt, hadd_of_gt hlt]
  · obtain rfl := ext heq; rfl
  · rw [hadd_of_gt hgt, hadd_of_lt hgt]

private lemma haddLeft_eq_haddRight (p : IccUnit a) (S : Set (IccUnit a)) :
    haddLeft p S = haddRight S p := by
  ext w; simp only [mem_haddLeft_iff, mem_haddRight_iff, hadd_comm p]

private lemma haddRight_Iic_lt {u r : IccUnit a} (hur : u.val < r.val) :
    haddRight {x : IccUnit a | x.val ≤ u.val} r = {r} := by
  ext w; simp only [mem_haddRight_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
  · rintro ⟨x, hxu, hw⟩
    rw [hadd_of_lt (lt_of_le_of_lt hxu hur), Set.mem_singleton_iff] at hw; exact hw
  · intro hw; subst hw; exact ⟨u, le_rfl, by rw [hadd_of_lt hur]; exact Set.mem_singleton w⟩

private lemma haddRight_Iic_ge {u r : IccUnit a} (hru : r.val ≤ u.val) :
    haddRight {x : IccUnit a | x.val ≤ u.val} r = {w : IccUnit a | w.val ≤ u.val} := by
  ext w; simp only [mem_haddRight_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, hxu, hw⟩
    rcases lt_trichotomy x.val r.val with hxr | hxr | hxr
    · rw [hadd_of_lt hxr, Set.mem_singleton_iff] at hw; exact hw ▸ hru
    · obtain rfl := ext hxr; rw [hadd_self, Set.mem_ofPred_eq] at hw; exact le_trans hw hru
    · rw [hadd_of_gt hxr, Set.mem_singleton_iff] at hw; exact hw ▸ hxu
  · intro hwu; by_cases hwr : w.val ≤ r.val
    · exact ⟨r, hru, by rw [hadd_self, Set.mem_ofPred_eq]; exact hwr⟩
    · exact ⟨w, hwu, by rw [hadd_of_gt (lt_of_not_ge hwr)]; exact Set.mem_singleton w⟩

/-- Associativity of hyperaddition on `IccUnit a`. -/
theorem hadd_assoc (p q r : IccUnit a) :
    haddRight (HyperAdd.hadd p q) r = haddLeft p (HyperAdd.hadd q r) := by
  rcases lt_trichotomy p.val q.val with hpq | hpq | hqp
  · rw [hadd_of_lt hpq, haddRight_singleton]
    rcases lt_trichotomy q.val r.val with hqr | hqr | hrq
    · rw [hadd_of_lt hqr, haddLeft_singleton, hadd_of_lt (lt_trans hpq hqr)]
    · obtain rfl := ext hqr; rw [hadd_self, haddLeft_eq_haddRight, haddRight_Iic_ge hpq.le]
    · rw [hadd_of_gt hrq, haddLeft_singleton, hadd_of_lt hpq]
  · obtain rfl := ext hpq; rw [hadd_self]
    rcases lt_trichotomy p.val r.val with hpr | hpr | hrp
    · rw [haddRight_Iic_lt hpr, hadd_of_lt hpr, haddLeft_singleton, hadd_of_lt hpr]
    · obtain rfl := ext hpr
      rw [hadd_self, haddRight_Iic_ge le_rfl, haddLeft_eq_haddRight, haddRight_Iic_ge le_rfl]
    · rw [haddRight_Iic_ge hrp.le, hadd_of_gt hrp, haddLeft_singleton, hadd_self]
  · rw [hadd_of_gt hqp, haddRight_singleton]
    rcases lt_trichotomy q.val r.val with hqr | hqr | hrq
    · rw [hadd_of_lt hqr, haddLeft_singleton]
    · obtain rfl := ext hqr
      rw [hadd_self, haddLeft_eq_haddRight, haddRight_Iic_lt hqp, hadd_of_gt hqp]
    · rw [hadd_of_gt hrq, haddLeft_singleton, hadd_of_gt hqp, hadd_of_gt (lt_trans hrq hqp)]

/-- `m`-ary hyperaddition on `IccUnit a` via finite-list hypersums `haddList (List.ofFn v)`. -/
noncomputable instance instNaryHyperAdd {m : ℕ} [Zero (IccUnit a)] :
    NaryHyperAdd (IccUnit a) m where
  haddN v := haddList (List.ofFn v)

/-- Evaluation of `NaryHyperAdd.haddN` on `IccUnit a`. -/
@[simp] theorem haddN_eq {m : ℕ} [Zero (IccUnit a)] (v : Fin m → IccUnit a) :
    NaryHyperAdd.haddN v = haddList (List.ofFn v) := rfl

end Core

section FactZeroLt
variable {a : ℝ} [Fact (0 < a)]

/-- Scalar zero `0` in `IccUnit a` (`0 < a`). -/
instance instZero : Zero (IccUnit a) := ⟨⟨⟨0, le_rfl, (Fact.out : 0 < a).le⟩⟩⟩

/-- Underlying real number of `0 : IccUnit a` (`0 < a`). -/
@[simp, grind =] theorem val_zero : (0 : IccUnit a).val = 0 := rfl

/-- `p.val = 0` characterizes `p = 0` in `IccUnit a` (`0 < a`). -/
@[simp, grind =] theorem val_eq_zero_iff {p : IccUnit a} : p.val = 0 ↔ p = 0 := by
  rw [← val_zero (a := a), val_inj]

/-- `IccUnit a` (`0 < a`) is nontrivial (`0 ≠ ofReal a a`). -/
instance instNontrivial : Nontrivial (IccUnit a) :=
  ⟨0, ofReal a a (Fact.out : 0 < a).le le_rfl, fun h ↦ by
    have : (0 : ℝ) = a := congrArg val h; linarith [(Fact.out : 0 < a)]⟩

/-- Left scalar zero law `0 + q = {q}` in `IccUnit a` (`0 < a`). -/
theorem hadd_zero_left (q : IccUnit a) : HyperAdd.hadd (0 : IccUnit a) q = {q} := by
  by_cases hq : q = 0
  · subst hq; ext r; simp only [hadd_self, Set.mem_ofPred_eq, val_zero, Set.mem_singleton_iff]
    exact ⟨fun hr ↦ val_eq_zero_iff.mp (le_antisymm hr (nonneg r)), fun hr ↦ by simp [hr]⟩
  · exact hadd_of_lt (lt_of_le_of_ne (nonneg q) (Ne.symm (mt val_eq_zero_iff.mp hq)))

/-- Right scalar zero law `p + 0 = {p}` in `IccUnit a` (`0 < a`). -/
theorem hadd_zero_right (p : IccUnit a) : HyperAdd.hadd p (0 : IccUnit a) = {p} := by
  rw [hadd_comm, hadd_zero_left]

/-- `AddCanonicalHypergroup` instance on the unit-interval carrier `IccUnit a` (`0 < a`). -/
noncomputable instance instAddCanonicalHypergroup : AddCanonicalHypergroup (IccUnit a) where
  hadd_nonempty p q := by
    rcases lt_trichotomy p.val q.val with hpq | hpq | hqp
    · exact ⟨q, by rw [hadd_of_lt hpq]; exact Set.mem_singleton q⟩
    · obtain rfl := ext hpq; exact ⟨p, by rw [hadd_self]; change p.val ≤ p.val; exact le_rfl⟩
    · exact ⟨p, by rw [hadd_of_gt hqp]; exact Set.mem_singleton p⟩
  hadd_assoc := hadd_assoc; zero_hadd := hadd_zero_left; hadd_zero := hadd_zero_right
  mem_hadd_rev {p q r} hr := by
    suffices h : ∀ u v w : IccUnit a, w ∈ HyperAdd.hadd u v → u ∈ HyperAdd.hadd w v by
      exact ⟨h p q r hr, by rw [hadd_comm]; exact h q p r (hadd_comm p q ▸ hr)⟩
    intro u v w hw; rcases lt_trichotomy u.val v.val with huv | huv | hvu
    · rw [hadd_of_lt huv, Set.mem_singleton_iff] at hw
      rw [hw, hadd_self]; change u.val ≤ v.val; exact huv.le
    · obtain rfl := ext huv; rw [hadd_self, Set.mem_ofPred_eq] at hw
      rcases eq_or_lt_of_le hw with hwu | hwu
      · rw [ext hwu, hadd_self]; change u.val ≤ u.val; exact le_rfl
      · rw [hadd_of_lt hwu]; exact Set.mem_singleton u
    · rw [hadd_of_gt hvu, Set.mem_singleton_iff] at hw
      rw [hw, hadd_of_gt hvu]; exact Set.mem_singleton u
  hadd_comm := hadd_comm

/-- Nonemptiness of `m`-ary hyperaddition in `IccUnit a` (`0 < a`). -/
theorem haddN_nonempty {m : ℕ} (v : Fin m → IccUnit a) :
    (NaryHyperAdd.haddN v).Nonempty := haddList_nonempty (List.ofFn v)

/-- `m`-ary associativity of hyperaddition in `IccUnit a` (`0 < a`). -/
theorem haddN_assoc {m : ℕ} (i j : Fin m) (v : Fin (m + (m - 1)) → IccUnit a) :
    (⋃ x ∈ NaryHyperAdd.haddN (NaryHyper.innerSlice m i v),
        NaryHyperAdd.haddN (NaryHyper.outerSlice m i x v)) =
      ⋃ y ∈ NaryHyperAdd.haddN (NaryHyper.innerSlice m j v),
        NaryHyperAdd.haddN (NaryHyper.outerSlice m j y v) :=
  haddList_ofFn_assoc i j v

/-- Scalar neutrality of `0` in `m`-ary hyperaddition on `IccUnit a` (`0 < a`, `m ≥ 2`). -/
theorem haddN_zero {m : ℕ} [m.AtLeastTwo] (p : IccUnit a) :
    NaryHyperAdd.haddN (NaryHyper.singlePad (n := m) 0 p) = {p} :=
  haddList_ofFn_singlePad Nat.AtLeastTwo.prop p

/-- Additive inverse law in `m`-ary hyperaddition on `IccUnit a` (`0 < a`, `m ≥ 2`). -/
theorem zero_mem_haddN_neg {m : ℕ} [m.AtLeastTwo] (p : IccUnit a) :
    (0 : IccUnit a) ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 p (-p)) :=
  zero_mem_haddList_ofFn_pairPad Nat.AtLeastTwo.prop p

/-- `m`-ary reversibility on `IccUnit a` (`0 < a`). -/
theorem mem_haddN_rev {m : ℕ} {v : Fin m → IccUnit a} {z : IccUnit a}
    (hz : z ∈ NaryHyperAdd.haddN v) (i : Fin m) :
    v i ∈ NaryHyperAdd.haddN (NaryHyper.revVec i z (fun j ↦ -v j)) :=
  mem_haddList_ofFn_rev hz i

/-- Canonical `m`-ary hypergroup structure on `IccUnit a` (`0 < a`, `m ≥ 2`). -/
noncomputable instance instCanonicalNaryHypergroup {m : ℕ} [m.AtLeastTwo] :
    CanonicalNaryHypergroup (IccUnit a) m where
  two_le_m := Nat.AtLeastTwo.prop; haddN_nonempty := haddN_nonempty; haddN_assoc := haddN_assoc
  haddN_zero := haddN_zero; zero_mem_haddN_neg := zero_mem_haddN_neg; neg_zero := rfl
  mem_haddN_rev := mem_haddN_rev

end FactZeroLt

section FactLeOne
variable {a : ℝ} [Fact (a ≤ 1)]

/-- Multiplication on `IccUnit a` (`a ≤ 1`) inherited from `ℝ`. -/
noncomputable instance instMul : Mul (IccUnit a) where
  mul p q := ⟨⟨p.val * q.val, mul_nonneg p.nonneg q.nonneg, by
    have hq1 : q.val ≤ 1 := le_trans q.le_bound (Fact.out : a ≤ 1)
    nlinarith [p.nonneg, p.le_bound, q.nonneg]⟩⟩

/-- Underlying real value of a product in `IccUnit a` (`a ≤ 1`). -/
@[simp, grind =] theorem val_mul (p q : IccUnit a) : (p * q).val = p.val * q.val := rfl

/-- `Semigroup` instance on `IccUnit a` (`a ≤ 1`). -/
noncomputable instance instSemigroup : Semigroup (IccUnit a) where
  mul_assoc p q r := ext (mul_assoc p.val q.val r.val)

/-- `CommSemigroup` instance on `IccUnit a` (`a ≤ 1`). -/
noncomputable instance instCommSemigroup : CommSemigroup (IccUnit a) where
  mul_comm p q := ext (mul_comm p.val q.val)

/-- `n`-ary multiplication on `IccUnit a` (`a ≤ 1`, `n ≠ 0`) given by the product in `ℝ`. -/
noncomputable instance instNaryMul {n : ℕ} [NeZero n] : NaryMul (IccUnit a) n where
  nmul v := ⟨⟨∏ i : Fin n, (v i).val, Finset.prod_nonneg fun i _ ↦ (v i).nonneg, by
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hrest : ∏ i ∈ Finset.univ.erase i₀, (v i).val ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (v i).nonneg)
        fun i _ ↦ le_trans (v i).le_bound (Fact.out : a ≤ 1)
    have hrest_nonneg : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, (v i).val :=
      Finset.prod_nonneg fun i _ ↦ (v i).nonneg
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (v i).val) (Finset.mem_univ i₀)]
    nlinarith [(v i₀).nonneg, (v i₀).le_bound]⟩⟩

/-- Underlying real value of an `n`-ary product in `IccUnit a` (`a ≤ 1`). -/
@[simp, grind =] theorem val_nmul {n : ℕ} [NeZero n] (v : Fin n → IccUnit a) :
    (NaryMul.nmul v).val = ∏ i : Fin n, (v i).val := rfl

/-- `n`-ary associativity of multiplication on `IccUnit a` (`a ≤ 1`, `n ≥ 2`). -/
theorem nmul_assoc {n : ℕ} [n.AtLeastTwo] (i j : Fin n) (v : Fin (n + (n - 1)) → IccUnit a) :
    NaryMul.nmul (NaryHyper.outerSlice n i (NaryMul.nmul (NaryHyper.innerSlice n i v)) v) =
      NaryMul.nmul (NaryHyper.outerSlice n j (NaryMul.nmul (NaryHyper.innerSlice n j v)) v) :=
  ext (by
    simp only [val_nmul]
    have hcomp : ∀ k : Fin n,
        (fun r ↦ (NaryHyper.outerSlice n k (NaryMul.nmul (NaryHyper.innerSlice n k v)) v r).val) =
          NaryHyper.outerSlice n k (∏ r : Fin n, NaryHyper.innerSlice n k (fun s ↦ (v s).val) r)
            (fun s ↦ (v s).val) := fun k ↦ by
      ext r; simp only [NaryHyper.outerSlice_apply]; split_ifs <;> simp
    rw [hcomp i, hcomp j]
    exact prod_fin_assoc i j (fun r ↦ (v r).val))

/-- `n`-ary semigroup instance on `IccUnit a` (`a ≤ 1`, `n ≥ 2`). -/
noncomputable instance instNarySemigroup {n : ℕ} [n.AtLeastTwo] :
    NarySemigroup (IccUnit a) n where
  nmul_assoc := nmul_assoc

/-- Commutativity of `n`-ary multiplication on `IccUnit a` (`a ≤ 1`, `n ≥ 2`). -/
instance instCommNarySemigroup {n : ℕ} [n.AtLeastTwo] : CommNarySemigroup (IccUnit a) n where
  nmul_perm v σ := ext (by
    simp only [val_nmul, Function.comp_apply]; exact Fintype.prod_equiv σ _ _ (fun _ ↦ rfl))

end FactLeOne

section FactBounds
variable {a : ℝ} [Fact (0 < a)] [Fact (a ≤ 1)]

/-- `MulZeroClass` instance on `IccUnit a` (`0 < a ≤ 1`). -/
noncomputable instance instMulZeroClass : MulZeroClass (IccUnit a) where
  zero_mul p := ext (zero_mul p.val); mul_zero p := ext (mul_zero p.val)

/-- `SemigroupWithZero` instance on `IccUnit a` (`0 < a ≤ 1`). -/
noncomputable instance instSemigroupWithZero : SemigroupWithZero (IccUnit a) :=
  { instSemigroup, instMulZeroClass with }

/-- `IccUnit a` (`0 < a ≤ 1`) has no zero divisors. -/
instance instNoZeroDivisors : NoZeroDivisors (IccUnit a) where
  eq_zero_or_eq_zero_of_mul_eq_zero h :=
    (mul_eq_zero.mp (congrArg val h)).imp val_eq_zero_iff.mp val_eq_zero_iff.mp

/-- Left distributivity of multiplication over hyperaddition in `IccUnit a` (`0 < a ≤ 1`). -/
theorem mul_hadd (x p q : IccUnit a) :
    (x * ·) '' HyperAdd.hadd p q = HyperAdd.hadd (x * p) (x * q) := by
  by_cases hx : x = 0
  · subst hx; obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty p q
    ext r; simp only [Set.mem_image, zero_mul, Polygroup.zero_hadd, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨w, hw, hr.symm⟩⟩
  · have hxpos : 0 < x.val := lt_of_le_of_ne (nonneg x) (Ne.symm (mt val_eq_zero_iff.mp hx))
    rcases lt_trichotomy p.val q.val with hpq | hpq | hqp
    · rw [hadd_of_lt hpq, Set.image_singleton,
        hadd_of_lt (show (x * p).val < (x * q).val from mul_lt_mul_of_pos_left hpq hxpos)]
    · obtain rfl := ext hpq; rw [hadd_self, hadd_self]
      ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
      · rintro ⟨r, hrp, rfl⟩; exact mul_le_mul_of_nonneg_left hrp hxpos.le
      · intro hwxp; rw [val_mul] at hwxp
        have hle_p : w.val / x.val ≤ p.val :=
          (div_le_iff₀ hxpos).mpr (by simpa [mul_comm] using hwxp)
        refine ⟨ofReal a (w.val / x.val) (div_nonneg w.nonneg hxpos.le)
          (le_trans hle_p p.le_bound), hle_p, ext ?_⟩
        rw [val_mul, val_ofReal, mul_div_cancel₀ _ hxpos.ne']
    · rw [hadd_of_gt hqp, Set.image_singleton,
        hadd_of_gt (show (x * q).val < (x * p).val from mul_lt_mul_of_pos_left hqp hxpos)]

/-- Right distributivity of multiplication over hyperaddition in `IccUnit a` (`0 < a ≤ 1`). -/
theorem hadd_mul (p q z : IccUnit a) :
    (· * z) '' HyperAdd.hadd p q = HyperAdd.hadd (p * z) (q * z) := by
  have hm : (· * z) = (z * ·) := funext fun u ↦ mul_comm u z
  rw [hm, mul_hadd z p q, mul_comm z p, mul_comm z q]

/-- Non-unital commutative Krasner hyperring structure on `IccUnit a` (`0 < a ≤ 1`). -/
noncomputable instance instNonUnitalKrasnerHyperring :
    NonUnitalKrasnerHyperring (IccUnit a) where
  mul_hadd := mul_hadd; hadd_mul := hadd_mul

/-- Zero-product characterization showing `IccUnit a` (`0 < a ≤ 1`) has no `n`-ary zero
divisors. -/
@[simp, grind =] theorem nmul_eq_zero_iff {n : ℕ} [NeZero n] (v : Fin n → IccUnit a) :
    NaryMul.nmul v = 0 ↔ ∃ i : Fin n, v i = 0 := by
  rw [← val_eq_zero_iff, val_nmul, Finset.prod_eq_zero_iff]; simp

end FactBounds

section UnitalOne

/-- Multiplicative identity `1` in `IccUnit 1`. -/
instance instOne : One (IccUnit 1) := ⟨⟨⟨1, zero_le_one, le_rfl⟩⟩⟩

/-- Underlying real number of `1 : IccUnit 1`. -/
@[simp, grind =] theorem val_one : (1 : IccUnit 1).val = 1 := rfl

/-- Underlying real number of `0 : IccUnit 1`. -/
@[simp, grind =] theorem val_zero_one : (0 : IccUnit 1).val = 0 := rfl

/-- `p.val = 0` characterizes `p = 0` in `IccUnit 1`. -/
theorem val_eq_zero_iff_one {p : IccUnit 1} : p.val = 0 ↔ p = 0 := by
  rw [← val_zero_one, val_inj]

/-- `0 ≠ 1` in `IccUnit 1`. -/
theorem zero_ne_one : (0 : IccUnit 1) ≠ 1 := fun h ↦ zero_ne_one' ℝ (congrArg val h)

/-- `CommMonoidWithZero` instance on `IccUnit 1`. -/
noncomputable instance instCommMonoidWithZero : CommMonoidWithZero (IccUnit 1) where
  mul := (@instMul 1 ⟨le_rfl⟩).mul
  mul_assoc := (@instSemigroup 1 ⟨le_rfl⟩).mul_assoc
  mul_comm := (@instCommSemigroup 1 ⟨le_rfl⟩).mul_comm
  one := instOne.one; one_mul p := ext (one_mul p.val); mul_one p := ext (mul_one p.val)
  zero := (@instZero 1 ⟨zero_lt_one⟩).zero
  zero_mul p := ext (zero_mul p.val); mul_zero p := ext (mul_zero p.val)
  npow n p := ⟨⟨p.val ^ n, pow_nonneg p.nonneg n, pow_le_one₀ p.nonneg p.le_bound⟩⟩
  npow_zero p := ext (pow_zero p.val); npow_succ n p := ext (pow_succ p.val n)

/-- Underlying real value of a binary product in `IccUnit 1`. -/
@[simp, grind =] theorem val_mul_one (p q : IccUnit 1) : (p * q).val = p.val * q.val := rfl

/-- Unital `KrasnerHyperring` instance on `IccUnit 1`. -/
noncomputable instance instKrasnerHyperring : KrasnerHyperring (IccUnit 1) :=
  { @instNonUnitalKrasnerHyperring 1 ⟨zero_lt_one⟩ ⟨le_rfl⟩,
    instCommMonoidWithZero.toMonoidWithZero with }

/-- Commutative unital `CommKrasnerHyperring` instance on `IccUnit 1`. -/
noncomputable instance instCommKrasnerHyperring : CommKrasnerHyperring (IccUnit 1) :=
  { instKrasnerHyperring, instCommMonoidWithZero with }

/-- `NaryMonoidWithZero` instance on `IccUnit 1` for every `n ≥ 2`. -/
noncomputable instance instNaryMonoidWithZero {n : ℕ} [n.AtLeastTwo] :
    NaryMonoidWithZero (IccUnit 1) n where
  toNarySemigroup := @instNarySemigroup 1 ⟨le_rfl⟩ n _; two_le_n := Nat.AtLeastTwo.prop
  nmul_one i p := ext (by
    change ∏ j : Fin n, (Function.update (fun _ ↦ (1 : IccUnit 1)) i p j).val = p.val
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Function.update_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi)
  nmul_eq_zero_of_eq_zero {v i} hi := ext (by
    change ∏ j : Fin n, (v j).val = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg val hi))

/-- Underlying real value of an `n`-ary product in `IccUnit 1`. -/
@[simp, grind =] theorem val_nmul_one {n : ℕ} [n.AtLeastTwo] (v : Fin n → IccUnit 1) :
    (NaryMul.nmul v).val = ∏ i : Fin n, (v i).val := rfl

/-- Zero-product characterization showing `IccUnit 1` is an `n`-ary hyperintegral domain. -/
theorem nmul_one_eq_zero_iff {n : ℕ} [n.AtLeastTwo] (v : Fin n → IccUnit 1) :
    NaryMul.nmul v = 0 ↔ ∃ i : Fin n, v i = 0 :=
  @nmul_eq_zero_iff 1 ⟨zero_lt_one⟩ ⟨le_rfl⟩ n _ v

/-- Induced binary multiplication `CommKrasnerMnHyperring.nmulBin` on `IccUnit 1` coincides
with `*`. -/
@[simp, grind =] theorem nmulBin_eq {n : ℕ} [n.AtLeastTwo] (p q : IccUnit 1) :
    CommKrasnerMnHyperring.nmulBin (n := n) p q = p * q := by
  rw [CommKrasnerMnHyperring.nmulBin_def]; apply ext; rw [val_nmul_one, val_mul_one]
  have hc : (fun i ↦ (NaryHyper.pairPad (n := n) (1 : IccUnit 1) p q i).val) =
      NaryHyper.pairPad (n := n) 1 p.val q.val := by
    ext i; simp only [NaryHyper.pairPad_apply]; split_ifs <;> simp
  rw [hc]; exact prod_pairPad_real Nat.AtLeastTwo.prop p.val q.val

/-- Commutative Krasner `(m, n)`-hyperring structure on `IccUnit 1` for all `m, n ≥ 2`. -/
noncomputable instance instCommKrasnerMnHyperring {m n : ℕ} [m.AtLeastTwo] [n.AtLeastTwo] :
    CommKrasnerMnHyperring (IccUnit 1) m n where
  toCanonicalNaryHypergroup := @instCanonicalNaryHypergroup 1 ⟨zero_lt_one⟩ m _
  toNaryMonoidWithZero := instNaryMonoidWithZero
  toCommNarySemigroup := @instCommNarySemigroup 1 ⟨le_rfl⟩ n _
  nmul_haddN v u := by
    let hn1 : 1 ≤ n := by have := Nat.AtLeastTwo.prop (n := n); omega
    let i₀ : Fin n := ⟨0, hn1⟩
    let P : IccUnit 1 :=
      ⟨⟨∏ i ∈ Finset.univ.erase i₀, (v i).val,
        Finset.prod_nonneg fun i _ ↦ (v i).nonneg,
        Finset.prod_le_one₀ (fun i _ ↦ (v i).nonneg) fun i _ ↦ (v i).le_bound⟩⟩
    have hprod : ∀ p : IccUnit 1, NaryMul.nmul (Function.update v i₀ p) = p * P := fun p ↦
      ext (by
        change (∏ i : Fin n, (Function.update v i₀ p i).val) = p.val * P.val
        have hu : (fun i ↦ (Function.update v i₀ p i).val) =
            Function.update (fun i ↦ (v i).val) i₀ p.val := by
          ext i; by_cases h : i = i₀ <;> simp [h]
        rw [hu]; exact prod_update_zero_real hn1 (fun i ↦ (v i).val) p.val)
    change (fun p ↦ NaryMul.nmul (Function.update v i₀ p)) '' NaryHyperAdd.haddN u =
      NaryHyperAdd.haddN (fun j ↦ NaryMul.nmul (Function.update v i₀ (u j)))
    simp_rw [hprod]
    change (· * P) '' haddList (List.ofFn u) = haddList (List.ofFn (fun j ↦ u j * P))
    rw [@NonUnitalKrasnerHyperring.image_mul_right_haddList (IccUnit 1)
      instCommKrasnerHyperring.toNonUnitalKrasnerHyperring (List.ofFn u) P, List.map_ofFn]; rfl

/-- In `IccUnit 1`, the binary sum `1 + 1` is the whole unit interval `Set.univ`. -/
theorem hadd_one_one : HyperAdd.hadd (1 : IccUnit 1) 1 = Set.univ := by
  rw [hadd_self]; exact Set.eq_univ_iff_forall.mpr fun r ↦ r.le_bound

/-- `1 + 1` in `IccUnit 1` is genuinely multivalued (contains distinct elements `0` and `1`). -/
theorem nontrivial_hadd_one_one : (HyperAdd.hadd (1 : IccUnit 1) 1).Nontrivial := by
  rw [hadd_one_one]; exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, zero_ne_one⟩

/-- For every `m ≥ 2`, the `m`-ary hypersum `1 + ⋯ + 1` in `IccUnit 1` is `Set.univ`. -/
theorem haddN_const_one {m : ℕ} [m.AtLeastTwo] :
    NaryHyperAdd.haddN (fun _ : Fin m ↦ (1 : IccUnit 1)) = Set.univ := by
  rw [@haddN_eq 1 m instCommKrasnerHyperring.toZero]
  exact haddList_const_one_eq_univ (H := IccUnit 1) hadd_one_one Nat.AtLeastTwo.prop

/-- For every `m ≥ 2`, the `m`-ary hypersum `1 + ⋯ + 1` in `IccUnit 1` is nontrivial. -/
theorem nontrivial_haddN_const_one {m : ℕ} [m.AtLeastTwo] :
    (NaryHyperAdd.haddN (fun _ : Fin m ↦ (1 : IccUnit 1))).Nontrivial := by
  rw [haddN_const_one]; exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, zero_ne_one⟩

/-- In `IccUnit 1`, `(1/2) + (1/2)` is properly multivalued (`Nontrivial` and `≠ Set.univ`). -/
theorem nontrivial_hadd_half_half :
    (HyperAdd.hadd (ofReal 1 (1 / 2) (by norm_num) (by norm_num))
      (ofReal 1 (1 / 2) (by norm_num) (by norm_num))).Nontrivial := by
  rw [hadd_self]
  exact ⟨0, by simp, ofReal 1 (1 / 2) (by norm_num) (by norm_num), by simp,
    fun h ↦ by have := congrArg val h; norm_num at this⟩

/-- In `IccUnit 1`, `(1/2) + (1/2) ≠ Set.univ` since `1 ∉ (1/2) + (1/2)`. -/
theorem hadd_half_half_ne_univ :
    HyperAdd.hadd (ofReal 1 (1 / 2) (by norm_num) (by norm_num))
      (ofReal 1 (1 / 2) (by norm_num) (by norm_num)) ≠ Set.univ := by
  intro h
  have h1 : (1 : IccUnit 1) ∈ HyperAdd.hadd (ofReal 1 (1 / 2) (by norm_num) (by norm_num))
      (ofReal 1 (1 / 2) (by norm_num) (by norm_num)) := h ▸ Set.mem_univ 1
  rw [hadd_self, Set.mem_ofPred_eq] at h1; norm_num at h1

end UnitalOne

section NonUnitalSharpness

/-- For `0 < a < 1`, `IccUnit a` admits no multiplicative identity (`1 ∉ [0, a]`). -/
theorem not_exists_one_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ ∃ e : IccUnit a, ∀ p : IccUnit a, e.val * p.val = p.val := by
  rintro ⟨e, he⟩
  have ha : e.val * a = a := he (ofReal a a ha0.le le_rfl)
  have he1 : e.val = 1 := mul_right_cancel₀ ha0.ne' (ha.trans (one_mul a).symm)
  have hea : e.val ≤ a := e.le_bound; linarith

/-- For `0 < a < 1`, `IccUnit a` has no multiplicative identity for `*`. -/
theorem not_exists_mul_one_of_lt_one {a : ℝ} [Fact (0 < a)] [Fact (a ≤ 1)] (ha1 : a < 1) :
    ¬ ∃ e : IccUnit a, ∀ p : IccUnit a, e * p = p := by
  rintro ⟨e, he⟩
  exact not_exists_one_of_lt_one (Fact.out : 0 < a) ha1 ⟨e, fun p ↦ congrArg val (he p)⟩

/-- For `0 < a < 1` and `n ≥ 2`, `IccUnit a` has no scalar identity for its `n`-ary
multiplication `nmul`. -/
theorem not_exists_nary_one_of_lt_one {a : ℝ} [Fact (0 < a)] [Fact (a ≤ 1)]
    {n : ℕ} [n.AtLeastTwo] (ha1 : a < 1) :
    ¬ ∃ e : IccUnit a,
      ∀ p : IccUnit a, NaryMul.nmul (NaryHyper.singlePad (n := n) e p) = p := by
  rintro ⟨e, he⟩
  have ha := congrArg val (he (ofReal a a (Fact.out : 0 < a).le le_rfl))
  have hc : (fun i ↦ (NaryHyper.singlePad (n := n) e
      (ofReal a a (Fact.out : 0 < a).le le_rfl) i).val) =
      NaryHyper.singlePad (n := n) e.val a := by
    ext i; simp only [NaryHyper.singlePad_apply]; split_ifs <;> simp
  rw [val_nmul, hc] at ha
  have he1 := singlePad_prod_eq_self_eq_one Nat.AtLeastTwo.prop e.nonneg (Fact.out : 0 < a).ne' ha
  have hea : e.val ≤ a := e.le_bound; linarith

end NonUnitalSharpness
end IccUnit

/-! ### Section 4: Nontrivial Multivalued and Non-Unital Witnesses -/

/-- For all `m, n ≥ 2`, there exists a nontrivial commutative Krasner `(m, n)`-hyperring and
`n`-ary hyperintegral domain whose `m`-ary hyperaddition is genuinely multivalued (`IciOrZero 1`).
-/
theorem exists_multivalued_commKrasnerMnHyperring (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (hG : CommKrasnerMnHyperring G m n),
      Nontrivial G ∧
      (∀ v : Fin n → G, NaryMul.nmul v = 0 ↔ ∃ i : Fin n, v i = 0) ∧
      (@NaryHyperAdd.haddN G m hG.toNaryHyperAdd (fun _ : Fin m ↦ 1)).Nontrivial :=
  ⟨IciOrZero 1, inferInstance, ⟨0, 1, IciOrZero.zero_ne_one⟩,
    IciOrZero.nmul_one_eq_zero_iff, IciOrZero.nontrivial_haddN_const_one⟩

/-- For all `m, n ≥ 2`, `IccUnit 1` provides a proper multivalued commutative Krasner
`(m, n)`-hyperring and `n`-ary hyperintegral domain in which `(1/2) + (1/2)` is nontrivial and
proper. -/
theorem exists_proper_multivalued_commKrasnerMnHyperring (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (hG : CommKrasnerMnHyperring G m n) (hB : AddCanonicalHypergroup G),
      Nontrivial G ∧
      (∀ v : Fin n → G, NaryMul.nmul v = 0 ↔ ∃ i : Fin n, v i = 0) ∧
      (@NaryHyperAdd.haddN G m hG.toNaryHyperAdd (fun _ : Fin m ↦ 1)).Nontrivial ∧
      ∃ x y : G, (@HyperAdd.hadd G hB.toHyperAdd x y).Nontrivial ∧
        @HyperAdd.hadd G hB.toHyperAdd x y ≠ Set.univ :=
  ⟨IccUnit 1, inferInstance, inferInstance, ⟨0, 1, IccUnit.zero_ne_one⟩,
    IccUnit.nmul_one_eq_zero_iff, IccUnit.nontrivial_haddN_const_one,
    IccUnit.ofReal 1 (1 / 2) (by norm_num) (by norm_num),
    IccUnit.ofReal 1 (1 / 2) (by norm_num) (by norm_num),
    IccUnit.nontrivial_hadd_half_half, IccUnit.hadd_half_half_ne_univ⟩

/-- There exists a nontrivial non-unital commutative Krasner hyperring (`IciOrZero 2`) admitting
no multiplicative identity. -/
theorem exists_nonunital_krasnerHyperring_not_unital :
    ∃ (R : Type) (_ : NonUnitalKrasnerHyperring R),
      Nontrivial R ∧ ¬ ∃ e : R, ∀ x : R, e * x = x := by
  let _ : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
  exact ⟨IciOrZero 2, inferInstance, inferInstance,
    IciOrZero.not_exists_mul_one_of_one_lt (by norm_num)⟩

end NaryHyper

end
