module

public import PaperLib.Algebra.Hyperstructure.Basic
public import PaperLib.Algebra.Hyperstructure.Nary.Morphism
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Basic

/-!
# Discrete, Binary-Product, and Dependent-Product $(m,n)$-Hyperrings

This module equips `DiscreteHyper R` (from `PaperLib.Algebra.Hyperstructure.Basic`), binary
products `R₁ × R₂`, and dependent products `∀ k : ι, R k` with canonical $(m,n)$-hyperring
instances on top of `PaperLib.Algebra.Hyperstructure.Nary.Morphism`:

1. **Discrete Krasner $(m,n)$-hyperrings (`DiscreteHyper R`)**: equips any commutative ring `R`
   and arities `m, n` with `[m.AtLeastTwo] [n.AtLeastTwo]` with singleton $m$-ary hyperaddition
   `hadd v = {⟨∑ i, (v i).val⟩}` and single-valued $n$-ary product `nmul x = ⟨∏ i, (x i).val⟩`,
   together with `RingHom.toKrasnerMNHom` and the nontrivial infinite witness
   `Hyperstructure.Nary.exists_unitalCommKrasnerMNHyperring` on `DiscreteHyper ℤ`.
2. **Binary products (`R₁ × R₂`)**: equips the Cartesian product of two Krasner $(m,n)$-hyperrings
   with coordinatewise hyperaddition and multiplication, together with canonical projections.
3. **Dependent products (`∀ k : ι, R k`)**: equips any nonempty indexed family of Krasner
   $(m,n)$-hyperrings with coordinatewise hyperaddition and multiplication.

## Main declarations

- `PaperLib.Hyperstructure.Nary.DiscreteHyper.instNaryHyperAdd`,
  `PaperLib.Hyperstructure.Nary.DiscreteHyper.instNaryMul`,
  `PaperLib.Hyperstructure.Nary.DiscreteHyper.instCanonicalNaryHypergroup`,
  `PaperLib.Hyperstructure.Nary.DiscreteHyper.instCommNarySemigroup`,
  `DiscreteHyper.instUnitalCommKrasnerMNHyperring`: discrete $(m,n)$-hyperring instances on
  `DiscreteHyper R`.
- `DiscreteHyper.nhadd_def`, `DiscreteHyper.mem_nhadd_iff`, `DiscreteHyper.val_nmul`,
  `DiscreteHyper.val_binMul`, `DiscreteHyper.val_binPow`, `DiscreteHyper.mem_binHadd_iff`:
  evaluation and binary reduction lemmas on `DiscreteHyper R`.
- `RingHom.toKrasnerMNHom`, `RingHom.toKrasnerMNHom_apply`, `RingHom.toKrasnerMNHom_one`:
  functorial lift of ring homomorphisms to `DiscreteHyper`.
- `Hyperstructure.Nary.exists_unitalCommKrasnerMNHyperring`: nontrivial infinite $(2,3)$-hyperring
  witness on `DiscreteHyper ℤ`.
- `Prod.instUnitalCommKrasnerMNHyperring`, `Prod.fstKrasnerMNHom`, `Prod.sndKrasnerMNHom`:
  binary product $(m,n)$-hyperring structure and coordinate projections.
- `Pi.instUnitalCommKrasnerMNHyperring`, `Pi.evalKrasnerMNHom`:
  dependent product $(m,n)$-hyperring structure and coordinate evaluations.
-/

@[expose] public section

/-! ### Section 1: Associativity Helpers and Discrete Krasner $(m,n)$-Hyperrings -/

section SpliceSlice
open Hyperstructure.Nary
variable {M : Type*} [CommMonoid M]

@[to_additive]
private lemma prod_splice_slice (k : ℕ) (hk : 1 ≤ k) (i : Fin k) (v : Fin (k + (k - 1)) → M) :
    (∏ t : Fin k, NaryHyperop.splice k i v (∏ s : Fin k, NaryHyperop.slice k i v s) t) =
      ∏ j : Fin (k + (k - 1)), v j := by
  have hi := i.isLt
  let y : M := ∏ s : Fin k, NaryHyperop.slice k i v s
  have hsplit : (∏ t : Fin k, NaryHyperop.splice k i v y t) =
      y * ∏ t ∈ Finset.univ.erase i, NaryHyperop.splice k i v y t := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), NaryHyperop.splice_self]
  let A : Finset (Fin k) := (Finset.univ.erase i).filter (fun t ↦ t.1 < i.1)
  let B : Finset (Fin k) := (Finset.univ.erase i).filter (fun t ↦ ¬(t.1 < i.1))
  have hAB : ∏ t ∈ Finset.univ.erase i, NaryHyperop.splice k i v y t =
      (∏ t ∈ A, NaryHyperop.splice k i v y t) * (∏ t ∈ B, NaryHyperop.splice k i v y t) := by
    simpa only [A, B] using
      (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (fun t : Fin k ↦ t.1 < i.1)
        (NaryHyperop.splice k i v y)).symm
  let S₁ : Finset (Fin (k + (k - 1))) := Finset.univ.filter (fun j ↦ j.1 < i.1)
  let S₂ : Finset (Fin (k + (k - 1))) :=
    Finset.univ.filter (fun j ↦ i.1 ≤ j.1 ∧ j.1 < i.1 + k)
  let S₃ : Finset (Fin (k + (k - 1))) := Finset.univ.filter (fun j ↦ i.1 + k ≤ j.1)
  have hA : (∏ t ∈ A, NaryHyperop.splice k i v y t) = ∏ j ∈ S₁, v j := by
    refine Finset.prod_bij (fun t _ ↦ ⟨t.1, by have := t.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro t ht; simp only [A, Finset.mem_filter] at ht
      simp [S₁, ht.2]
    · intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
    · intro j hj; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, by omega⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩, Fin.lt_def.mpr hj⟩
    · intro t ht; simp only [A, Finset.mem_filter] at ht
      simp [NaryHyperop.splice_def, ht.2]
  have hy : y = ∏ j ∈ S₂, v j := by
    refine Finset.prod_bij (fun s _ ↦ ⟨i.1 + s.1, by have := s.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro s _; simp [S₂, s.isLt]
    · intro a _ b _ h; exact Fin.ext (by simp [Fin.ext_iff] at h; omega)
    · intro j hj; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1 - i.1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    · intro s _; simp [NaryHyperop.slice_apply]
  have hB : (∏ t ∈ B, NaryHyperop.splice k i v y t) = ∏ j ∈ S₃, v j := by
    refine Finset.prod_bij (fun t _ ↦ ⟨t.1 + (k - 1), by have := t.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [B, Finset.mem_filter, Finset.mem_erase] at ht
      have hne : t.1 ≠ i.1 := fun h ↦ ht.1.1 (Fin.ext h)
      simp [S₃]; omega
    · intro a _ b _ h; exact Fin.ext (by simp [Fin.ext_iff] at h; omega)
    · intro j hj
      have hjlt := j.isLt
      simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 - (k - 1), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro t ht
      simp only [B, Finset.mem_filter, Finset.mem_erase] at ht
      have hne : t.1 ≠ i.1 := fun h ↦ ht.1.1 (Fin.ext h)
      simp [NaryHyperop.splice_def, ht.2, hne]
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]; intro j h12 h3
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter] at h12 h3; omega
  have hun : S₁ ∪ S₂ ∪ S₃ = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S₁, S₂, S₃, Finset.mem_filter,
      true_and]
    omega
  rw [hsplit, hAB, hA, hB, hy, mul_left_comm, ← mul_assoc, ← Finset.prod_union hd12,
    ← Finset.prod_union hd123, hun]

end SpliceSlice

namespace DiscreteHyper
open Hyperstructure.Nary

section Basic
variable {R : Type*} {m n : ℕ}

/-- Singleton $m$-ary hyperaddition `hadd v = {⟨∑ i, (v i).val⟩}` on `DiscreteHyper R`. -/
instance _root_.PaperLib.Hyperstructure.Nary.DiscreteHyper.instNaryHyperAdd
    [AddCommMonoid R] : NaryHyperAdd (DiscreteHyper R) m :=
  ⟨fun v ↦ {⟨∑ i : Fin m, (v i).val⟩}⟩

/-- Single-valued $n$-ary multiplication `nmul x = ⟨∏ i, (x i).val⟩` on `DiscreteHyper R`. -/
instance _root_.PaperLib.Hyperstructure.Nary.DiscreteHyper.instNaryMul
    [CommMonoid R] : NaryMul (DiscreteHyper R) n :=
  ⟨fun x ↦ ⟨∏ i : Fin n, (x i).val⟩⟩

/-- Definitional formula for $m$-ary `hadd` on `DiscreteHyper R`. -/
lemma nhadd_def [AddCommMonoid R] (v : Fin m → DiscreteHyper R) :
    NaryHyperAdd.hadd v = ({⟨∑ i : Fin m, (v i).val⟩} : Set (DiscreteHyper R)) := rfl

/-- Membership characterization for $m$-ary `hadd` on `DiscreteHyper R`. -/
@[simp, grind =] theorem mem_nhadd_iff [AddCommMonoid R] {v : Fin m → DiscreteHyper R}
    {z : DiscreteHyper R} :
    z ∈ NaryHyperAdd.hadd v ↔ z.val = ∑ i : Fin m, (v i).val := by
  rw [nhadd_def, Set.mem_singleton_iff, DiscreteHyper.ext_iff]

/-- Definitional formula for $n$-ary `nmul` on `DiscreteHyper R`. -/
@[simp, grind =] theorem val_nmul [CommMonoid R] (x : Fin n → DiscreteHyper R) :
    (NaryMul.nmul x).val = ∏ i : Fin n, (x i).val := rfl

end Basic

section Instances
variable {R : Type*} {m n : ℕ}

/-- Canonical $m$-ary hypergroup instance on `DiscreteHyper R` for an additive commutative
group `R` and `2 ≤ m`. -/
instance _root_.PaperLib.Hyperstructure.Nary.DiscreteHyper.instCanonicalNaryHypergroup
    [AddCommGroup R] [hm : m.AtLeastTwo] :
    CanonicalNaryHypergroup (DiscreteHyper R) m where
  hadd_total v := ⟨⟨∑ i : Fin m, (v i).val⟩, rfl⟩
  hadd_assoc i j v := by
    have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) hm.prop
    have hnest : ∀ (k : Fin m) (z : DiscreteHyper R),
        z ∈ NaryHyperop.nestAt (NaryHyperAdd.hadd (H := DiscreteHyper R)) k v ↔
          z.val = ∑ t : Fin (m + (m - 1)), (v t).val := fun k z ↦ by
      simp only [NaryHyperop.mem_nestAt_iff, mem_nhadd_iff]
      constructor
      · rintro ⟨y, hy, hz⟩
        have hsp : (fun t ↦ (NaryHyperop.splice m k v y t).val) =
            NaryHyperop.splice m k (fun s ↦ (v s).val) y.val := by
          ext t; simp only [NaryHyperop.splice_def]; split_ifs <;> rfl
        rw [hz, hsp, hy]
        exact sum_splice_slice m hm1 k (fun s ↦ (v s).val)
      · intro hz
        refine ⟨⟨∑ s : Fin m, (NaryHyperop.slice m k v s).val⟩, rfl, ?_⟩
        have hsp : (fun t ↦ (NaryHyperop.splice m k v
            ⟨∑ s : Fin m, (NaryHyperop.slice m k v s).val⟩ t).val) =
            NaryHyperop.splice m k (fun s ↦ (v s).val)
              (∑ s : Fin m, NaryHyperop.slice m k (fun s ↦ (v s).val) s) := by
          ext t; simp only [NaryHyperop.splice_def]; split_ifs <;> rfl
        rw [hsp, sum_splice_slice m hm1 k (fun s ↦ (v s).val), hz]
    ext z; exact (hnest i z).trans (hnest j z).symm
  hadd_quasi a b i := by
    refine ⟨⟨b.val - ∑ j ∈ Finset.univ.erase i, (a j).val⟩, ?_⟩
    rw [mem_nhadd_iff, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    have hsum : (∑ j ∈ Finset.univ.erase i, (Function.update a i
        ⟨b.val - ∑ j ∈ Finset.univ.erase i, (a j).val⟩ j).val) =
        ∑ j ∈ Finset.univ.erase i, (a j).val := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hsum]
    exact (sub_add_cancel _ _).symm
  two_le_m := hm.prop
  hadd_comm σ v := by
    ext z; simp only [mem_nhadd_iff, Function.comp_apply]
    rw [Fintype.sum_equiv σ _ (fun i ↦ (v i).val) fun _ ↦ rfl]
  zero_scalar i x := by
    ext z
    simp only [mem_nhadd_iff, Set.mem_singleton_iff, DiscreteHyper.ext_iff]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), constWith_self]
    have h0 : (∑ j ∈ Finset.univ.erase i, (constWith m (0 : DiscreteHyper R) i x j).val) =
        0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [constWith_of_ne _ (Finset.mem_erase.mp hj).1]; rfl
    rw [h0, add_zero]
  zero_mem_hadd_neg x := by
    have hm2 : 2 ≤ m := hm.prop
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, hm2⟩
    have hne : i₁ ≠ i₀ := fun h ↦ by simp [Fin.ext_iff, i₀, i₁] at h
    rw [mem_nhadd_iff, val_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
    have h0 : (pairConst m x (-x) 0 i₀).val = x.val := by simp [pairConst_apply, i₀]
    have h1 : (pairConst m x (-x) 0 i₁).val = -x.val := by simp [pairConst_apply, i₁]
    have hrest : (∑ j ∈ (Finset.univ.erase i₀).erase i₁,
        (pairConst m x (-x) 0 j).val) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
      simp [pairConst_apply, hj0, hj1]
    rw [h0, h1, hrest, add_zero, add_neg_cancel]
  neg_unique x y hy := by
    have hm2 : 2 ≤ m := hm.prop
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, hm2⟩
    have hne : i₁ ≠ i₀ := fun h ↦ by simp [Fin.ext_iff, i₀, i₁] at h
    rw [mem_nhadd_iff, val_zero] at hy
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)] at hy
    have h0 : (pairConst m x y 0 i₀).val = x.val := by simp [pairConst_apply, i₀]
    have h1 : (pairConst m x y 0 i₁).val = y.val := by simp [pairConst_apply, i₁]
    have hrest : (∑ j ∈ (Finset.univ.erase i₀).erase i₁,
        (pairConst m x y 0 j).val) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
      simp [pairConst_apply, hj0, hj1]
    rw [h0, h1, hrest, add_zero] at hy
    exact DiscreteHyper.ext (eq_neg_of_add_eq_zero_right hy.symm)
  hadd_rev x v i hx := by
    rw [mem_nhadd_iff] at hx ⊢
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have hrest : (∑ j ∈ Finset.univ.erase i,
        (Function.update (fun k ↦ -(v k)) i x j).val) =
        -∑ j ∈ Finset.univ.erase i, (v j).val := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]; rfl
    rw [hrest, hx, ← Finset.add_sum_erase Finset.univ (fun j ↦ (v j).val) (Finset.mem_univ i)]
    exact (add_neg_cancel_right _ _).symm

/-- Commutative $n$-ary semigroup instance on `DiscreteHyper R` for a commutative monoid `R`
and `2 ≤ n`. -/
instance _root_.PaperLib.Hyperstructure.Nary.DiscreteHyper.instCommNarySemigroup
    [CommMonoid R] [hn : n.AtLeastTwo] :
    CommNarySemigroup (DiscreteHyper R) n where
  nmul_assoc i j v := by
    have hn1 : 1 ≤ n := Nat.le_trans (by decide : 1 ≤ 2) hn.prop
    ext
    simp only [NaryMulop.nestAt_def, val_nmul]
    have hsp : ∀ (k : Fin n),
        (fun t ↦ (NaryHyperop.splice n k v (NaryMul.nmul (NaryHyperop.slice n k v)) t).val) =
          NaryHyperop.splice n k (fun s ↦ (v s).val)
            (∏ s : Fin n, NaryHyperop.slice n k (fun s ↦ (v s).val) s) := by
      intro k; ext t; simp only [NaryHyperop.splice_def]; split_ifs <;> rfl
    rw [hsp i, hsp j, prod_splice_slice n hn1 i, prod_splice_slice n hn1 j]
  nmul_comm σ x := by
    ext; simp only [val_nmul, Function.comp_apply]
    exact Fintype.prod_equiv σ _ (fun i ↦ (x i).val) fun _ ↦ rfl

/-- Unital commutative Krasner $(m,n)$-hyperring instance on `DiscreteHyper R` for a commutative
ring `R` and `2 ≤ m`, `2 ≤ n`. -/
instance instUnitalCommKrasnerMNHyperring [CommRing R] [hm : m.AtLeastTwo] [hn : n.AtLeastTwo] :
    UnitalCommKrasnerMNHyperring (DiscreteHyper R) m n where
  one_le_n := Nat.le_trans (by decide : 1 ≤ 2) hn.prop
  two_le_n := hn.prop
  nmul_hadd a i x := by
    ext z
    simp only [NaryMulop.mem_nmulAt_iff, mem_nhadd_iff, DiscreteHyper.ext_iff, val_nmul]
    have hsplit : ∀ y : DiscreteHyper R,
        (∏ j : Fin n, (Function.update a i y j).val) =
          y.val * ∏ j ∈ Finset.univ.erase i, (a j).val := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [hsplit]
    constructor
    · rintro ⟨y, hy, hzy⟩
      rw [← hzy, hy, Finset.sum_mul]
    · intro hz
      refine ⟨⟨∑ j : Fin m, (x j).val⟩, rfl, ?_⟩
      change (∑ j : Fin m, (x j).val) * ∏ j ∈ Finset.univ.erase i, (a j).val = z.val
      rw [Finset.sum_mul, hz]
  zero_nmul x i := by
    ext
    rw [val_nmul, val_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  nmul_one i x := by
    ext
    rw [val_nmul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), constWith_self]
    have h1 : (∏ j ∈ Finset.univ.erase i, (constWith n (1 : DiscreteHyper R) i x j).val) =
        1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rw [constWith_of_ne _ (Finset.mem_erase.mp hj).1]; rfl
    rw [h1, mul_one]

/-- In `DiscreteHyper R`, induced `binMul` reduces to multiplication in `R`. -/
@[simp] theorem val_binMul [CommMonoid R] [hn : n.AtLeastTwo]
    (x y : DiscreteHyper R) : (NaryMul.binMul n x y).val = x.val * y.val := by
  have hn2 : 2 ≤ n := hn.prop
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := fun h ↦ by simp [Fin.ext_iff, i₀, i₁] at h
  rw [NaryMul.binMul_def, val_nmul,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
  have h0 : (pairConst n x y 1 i₀).val = x.val := by simp [pairConst_apply, i₀]
  have h1 : (pairConst n x y 1 i₁).val = y.val := by simp [pairConst_apply, i₁]
  have hrest : (∏ j ∈ (Finset.univ.erase i₀).erase i₁, (pairConst n x y 1 j).val) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hj1 : j.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
    simp [pairConst_apply, hj0, hj1]
  rw [h0, h1, hrest, mul_one]

/-- In `DiscreteHyper R`, induced binary power `binPow` reduces to powers in `R`. -/
@[simp] theorem val_binPow [CommMonoid R] [hn : n.AtLeastTwo]
    (x : DiscreteHyper R) (k : ℕ) : (NaryMul.binPow n x k).val = x.val ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [NaryMul.binPow_succ, ih, pow_succ]

/-- In `DiscreteHyper R`, induced binary hyperaddition `binHadd` reduces to addition in `R`. -/
@[simp] theorem mem_binHadd_iff [AddCommMonoid R] [hm : m.AtLeastTwo]
    {x y z : DiscreteHyper R} :
    z ∈ NaryHyperAdd.binHadd m x y ↔ z.val = x.val + y.val := by
  have hm2 : 2 ≤ m := hm.prop
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm2⟩
  have hne : i₁ ≠ i₀ := fun h ↦ by simp [Fin.ext_iff, i₀, i₁] at h
  rw [NaryHyperAdd.binHadd_def, mem_nhadd_iff,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
  have h0 : (pairConst m x y 0 i₀).val = x.val := by simp [pairConst_apply, i₀]
  have h1 : (pairConst m x y 0 i₁).val = y.val := by simp [pairConst_apply, i₁]
  have hrest : (∑ j ∈ (Finset.univ.erase i₀).erase i₁, (pairConst m x y 0 j).val) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
    simp [pairConst_apply, hj0, hj1]
  rw [h0, h1, hrest, add_zero]

end Instances
end DiscreteHyper

/-- Functorial lift of a ring homomorphism `φ : R →+* S` to discrete Krasner $(m,n)$-hyperrings. -/
def RingHom.toKrasnerMNHom {R S : Type*} (m n : ℕ) [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) :
    Hyperstructure.Nary.KrasnerMNHom (DiscreteHyper R) (DiscreteHyper S) m n where
  toFun x := ⟨φ x.val⟩
  map_zero' := DiscreteHyper.ext φ.map_zero
  image_hadd' x := by
    ext z
    simp only [Set.mem_image, DiscreteHyper.mem_nhadd_iff, Function.comp_apply,
      DiscreteHyper.ext_iff]
    constructor
    · rintro ⟨w, hw, hzw⟩
      rw [← hzw, hw, map_sum]
    · intro hz
      refine ⟨⟨∑ i : Fin m, (x i).val⟩, rfl, ?_⟩
      change φ (∑ i : Fin m, (x i).val) = z.val
      rw [hz, map_sum]
  map_nmul' x := DiscreteHyper.ext (by simp [map_prod])

/-- Evaluation of `RingHom.toKrasnerMNHom`. -/
@[simp, grind =] theorem RingHom.toKrasnerMNHom_apply {R S : Type*} (m n : ℕ) [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (x : DiscreteHyper R) :
    φ.toKrasnerMNHom m n x = ⟨φ x.val⟩ := rfl

/-- `RingHom.toKrasnerMNHom` preserves `1`. -/
theorem RingHom.toKrasnerMNHom_one {R S : Type*} (m n : ℕ) [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) : φ.toKrasnerMNHom m n 1 = 1 :=
  DiscreteHyper.ext φ.map_one

namespace Hyperstructure.Nary

/-- Nontrivial infinite unital commutative Krasner $(2,3)$-hyperring witness
`DiscreteHyper ℤ`. -/
theorem exists_unitalCommKrasnerMNHyperring :
    ∃ R : Type, Nontrivial R ∧ ∃ (_ : CanonicalNaryHypergroup R 2)
      (_ : CommNarySemigroup R 3) (_ : One R), UnitalCommKrasnerMNHyperring R 2 3 :=
  ⟨DiscreteHyper ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end Hyperstructure.Nary

/-! ### Section 2: Binary Product Krasner $(m,n)$-Hyperrings (`R₁ × R₂`) -/

namespace Prod
open Hyperstructure.Nary

section Ops
variable {R₁ R₂ : Type*} {m n : ℕ}

instance _root_.PaperLib.Hyperstructure.Nary.Prod.instNaryHyperAdd
    [NaryHyperAdd R₁ m] [NaryHyperAdd R₂ m] : NaryHyperAdd (R₁ × R₂) m where
  hadd v := NaryHyperAdd.hadd (Prod.fst ∘ v) ×ˢ NaryHyperAdd.hadd (Prod.snd ∘ v)

instance _root_.PaperLib.Hyperstructure.Nary.Prod.instNaryMul
    [NaryMul R₁ n] [NaryMul R₂ n] : NaryMul (R₁ × R₂) n where
  nmul x := (NaryMul.nmul (Prod.fst ∘ x), NaryMul.nmul (Prod.snd ∘ x))

/-- Membership characterization for $m$-ary `hadd` on `R₁ × R₂`. -/
@[simp, grind =] theorem mem_nhadd_iff [NaryHyperAdd R₁ m] [NaryHyperAdd R₂ m]
    {v : Fin m → R₁ × R₂} {z : R₁ × R₂} :
    z ∈ NaryHyperAdd.hadd v ↔
      z.1 ∈ NaryHyperAdd.hadd (Prod.fst ∘ v) ∧ z.2 ∈ NaryHyperAdd.hadd (Prod.snd ∘ v) :=
  Set.mem_prod

/-- First coordinate of `nmul` on `R₁ × R₂`. -/
@[simp, grind =] theorem nmul_fst [NaryMul R₁ n] [NaryMul R₂ n] (x : Fin n → R₁ × R₂) :
    (NaryMul.nmul x).1 = NaryMul.nmul (Prod.fst ∘ x) := rfl

/-- Second coordinate of `nmul` on `R₁ × R₂`. -/
@[simp, grind =] theorem nmul_snd [NaryMul R₁ n] [NaryMul R₂ n] (x : Fin n → R₁ × R₂) :
    (NaryMul.nmul x).2 = NaryMul.nmul (Prod.snd ∘ x) := rfl

end Ops

section Helpers
variable {R₁ R₂ : Type*}

private lemma fst_comp_splice (k : ℕ) (i : Fin k) (v : Fin (k + (k - 1)) → R₁ × R₂)
    (y : R₁ × R₂) :
    Prod.fst ∘ NaryHyperop.splice k i v y = NaryHyperop.splice k i (Prod.fst ∘ v) y.1 := by
  ext t; simp only [Function.comp_apply, NaryHyperop.splice_def]; split_ifs <;> rfl

private lemma snd_comp_splice (k : ℕ) (i : Fin k) (v : Fin (k + (k - 1)) → R₁ × R₂)
    (y : R₁ × R₂) :
    Prod.snd ∘ NaryHyperop.splice k i v y = NaryHyperop.splice k i (Prod.snd ∘ v) y.2 := by
  ext t; simp only [Function.comp_apply, NaryHyperop.splice_def]; split_ifs <;> rfl

private lemma fst_comp_update {k : ℕ} (a : Fin k → R₁ × R₂) (i : Fin k) (y : R₁ × R₂) :
    Prod.fst ∘ Function.update a i y = Function.update (Prod.fst ∘ a) i y.1 := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma snd_comp_update {k : ℕ} (a : Fin k → R₁ × R₂) (i : Fin k) (y : R₁ × R₂) :
    Prod.snd ∘ Function.update a i y = Function.update (Prod.snd ∘ a) i y.2 := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma fst_comp_constWith (k : ℕ) (e : R₁ × R₂) (i : Fin k) (x : R₁ × R₂) :
    Prod.fst ∘ constWith k e i x = constWith k e.1 i x.1 := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma snd_comp_constWith (k : ℕ) (e : R₁ × R₂) (i : Fin k) (x : R₁ × R₂) :
    Prod.snd ∘ constWith k e i x = constWith k e.2 i x.2 := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma fst_comp_pairConst (k : ℕ) (a b e : R₁ × R₂) :
    Prod.fst ∘ pairConst k a b e = pairConst k a.1 b.1 e.1 := by
  ext j; simp only [Function.comp_apply, pairConst_apply]; split_ifs <;> rfl

private lemma snd_comp_pairConst (k : ℕ) (a b e : R₁ × R₂) :
    Prod.snd ∘ pairConst k a b e = pairConst k a.2 b.2 e.2 := by
  ext j; simp only [Function.comp_apply, pairConst_apply]; split_ifs <;> rfl

end Helpers

section Instances
variable {R₁ R₂ : Type*} {m n : ℕ}

instance _root_.PaperLib.Hyperstructure.Nary.Prod.instCanonicalNaryHypergroup
    [CanonicalNaryHypergroup R₁ m] [CanonicalNaryHypergroup R₂ m] :
    CanonicalNaryHypergroup (R₁ × R₂) m where
  hadd_total v :=
    (CanonicalNaryHypergroup.hadd_nonempty (Prod.fst ∘ v)).prod
      (CanonicalNaryHypergroup.hadd_nonempty (Prod.snd ∘ v))
  hadd_assoc i j v := by
    ext z
    · simp only [NaryHyperop.mem_nestAt_iff, mem_nhadd_iff, fst_comp_splice, snd_comp_splice]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, hz1, hz2⟩
        have h1 : z.1 ∈ NaryHyperop.nestAt NaryHyperAdd.hadd j (Prod.fst ∘ v) := by
          rw [← NarySemihypergroup.hadd_assoc (H := R₁) i j (Prod.fst ∘ v)]
          exact NaryHyperop.mem_nestAt_iff.mpr ⟨y.1, hy1, hz1⟩
        have h2 : z.2 ∈ NaryHyperop.nestAt NaryHyperAdd.hadd j (Prod.snd ∘ v) := by
          rw [← NarySemihypergroup.hadd_assoc (H := R₂) i j (Prod.snd ∘ v)]
          exact NaryHyperop.mem_nestAt_iff.mpr ⟨y.2, hy2, hz2⟩
        rcases NaryHyperop.mem_nestAt_iff.mp h1 with ⟨u1, hu1, hzu1⟩
        rcases NaryHyperop.mem_nestAt_iff.mp h2 with ⟨u2, hu2, hzu2⟩
        exact ⟨(u1, u2), ⟨hu1, hu2⟩, hzu1, hzu2⟩
      · rintro ⟨y, ⟨hy1, hy2⟩, hz1, hz2⟩
        have h1 : z.1 ∈ NaryHyperop.nestAt NaryHyperAdd.hadd i (Prod.fst ∘ v) := by
          rw [NarySemihypergroup.hadd_assoc (H := R₁) i j (Prod.fst ∘ v)]
          exact NaryHyperop.mem_nestAt_iff.mpr ⟨y.1, hy1, hz1⟩
        have h2 : z.2 ∈ NaryHyperop.nestAt NaryHyperAdd.hadd i (Prod.snd ∘ v) := by
          rw [NarySemihypergroup.hadd_assoc (H := R₂) i j (Prod.snd ∘ v)]
          exact NaryHyperop.mem_nestAt_iff.mpr ⟨y.2, hy2, hz2⟩
        rcases NaryHyperop.mem_nestAt_iff.mp h1 with ⟨u1, hu1, hzu1⟩
        rcases NaryHyperop.mem_nestAt_iff.mp h2 with ⟨u2, hu2, hzu2⟩
        exact ⟨(u1, u2), ⟨hu1, hu2⟩, hzu1, hzu2⟩
  hadd_quasi a b i := by
    rcases NaryHypergroup.hadd_quasi (Prod.fst ∘ a) b.1 i with ⟨x1, hx1⟩
    rcases NaryHypergroup.hadd_quasi (Prod.snd ∘ a) b.2 i with ⟨x2, hx2⟩
    refine ⟨(x1, x2), ?_⟩
    rw [mem_nhadd_iff, fst_comp_update, snd_comp_update]
    exact ⟨hx1, hx2⟩
  two_le_m := CanonicalNaryHypergroup.two_le_m (H := R₁) (m := m)
  hadd_comm σ v := by
    ext z; simp only [mem_nhadd_iff]
    change z.1 ∈ NaryHyperAdd.hadd ((Prod.fst ∘ v) ∘ σ) ∧
      z.2 ∈ NaryHyperAdd.hadd ((Prod.snd ∘ v) ∘ σ) ↔ _
    rw [CanonicalNaryHypergroup.hadd_perm, CanonicalNaryHypergroup.hadd_perm]
  zero_scalar i x := by
    ext z
    simp only [mem_nhadd_iff, Set.mem_singleton_iff, Prod.ext_iff, fst_comp_constWith,
      snd_comp_constWith, Prod.fst_zero, Prod.snd_zero]
    rw [CanonicalNaryHypergroup.hadd_constWith_zero, CanonicalNaryHypergroup.hadd_constWith_zero]
    simp
  zero_mem_hadd_neg x := by
    rw [mem_nhadd_iff, fst_comp_pairConst, snd_comp_pairConst]
    exact ⟨CanonicalNaryHypergroup.zero_mem_hadd_neg x.1,
      CanonicalNaryHypergroup.zero_mem_hadd_neg x.2⟩
  neg_unique x y hy := by
    rw [mem_nhadd_iff, fst_comp_pairConst, snd_comp_pairConst] at hy
    exact Prod.ext (CanonicalNaryHypergroup.neg_unique x.1 y.1 hy.1)
      (CanonicalNaryHypergroup.neg_unique x.2 y.2 hy.2)
  hadd_rev x v i hx := by
    rw [mem_nhadd_iff] at hx
    rw [mem_nhadd_iff, fst_comp_update, snd_comp_update]
    exact ⟨CanonicalNaryHypergroup.hadd_rev x.1 (Prod.fst ∘ v) i hx.1,
      CanonicalNaryHypergroup.hadd_rev x.2 (Prod.snd ∘ v) i hx.2⟩

instance _root_.PaperLib.Hyperstructure.Nary.Prod.instCommNarySemigroup
    [CommNarySemigroup R₁ n] [CommNarySemigroup R₂ n] :
    CommNarySemigroup (R₁ × R₂) n where
  nmul_assoc i j v := by
    ext
    · simp only [NaryMulop.nestAt_def, nmul_fst, fst_comp_splice]
      exact NarySemigroup.nmul_assoc (R := R₁) i j (Prod.fst ∘ v)
    · simp only [NaryMulop.nestAt_def, nmul_snd, snd_comp_splice]
      exact NarySemigroup.nmul_assoc (R := R₂) i j (Prod.snd ∘ v)
  nmul_comm σ x := by
    ext
    · exact CommNarySemigroup.nmul_comm (R := R₁) σ (Prod.fst ∘ x)
    · exact CommNarySemigroup.nmul_comm (R := R₂) σ (Prod.snd ∘ x)

instance instUnitalCommKrasnerMNHyperring
    [CanonicalNaryHypergroup R₁ m] [CommNarySemigroup R₁ n] [One R₁]
    [UnitalCommKrasnerMNHyperring R₁ m n]
    [CanonicalNaryHypergroup R₂ m] [CommNarySemigroup R₂ n] [One R₂]
    [UnitalCommKrasnerMNHyperring R₂ m n] :
    UnitalCommKrasnerMNHyperring (R₁ × R₂) m n where
  one_le_n := KrasnerMNHyperring.one_le_n (R := R₁) (m := m) (n := n)
  two_le_n := UnitalCommKrasnerMNHyperring.two_le_n (R := R₁) (m := m) (n := n)
  nmul_hadd a i x := by
    ext z
    simp only [NaryMulop.mem_nmulAt_iff, mem_nhadd_iff]
    have hfst : (Prod.fst ∘ fun j ↦ NaryMul.nmul (Function.update a i (x j))) =
        fun j ↦ NaryMul.nmul (Function.update (Prod.fst ∘ a) i ((Prod.fst ∘ x) j)) := by
      ext j; simp [fst_comp_update]
    have hsnd : (Prod.snd ∘ fun j ↦ NaryMul.nmul (Function.update a i (x j))) =
        fun j ↦ NaryMul.nmul (Function.update (Prod.snd ∘ a) i ((Prod.snd ∘ x) j)) := by
      ext j; simp [snd_comp_update]
    have d1 := KrasnerMNHyperring.nmul_hadd (R := R₁) (m := m) (n := n)
      (Prod.fst ∘ a) i (Prod.fst ∘ x)
    have d2 := KrasnerMNHyperring.nmul_hadd (R := R₂) (m := m) (n := n)
      (Prod.snd ∘ a) i (Prod.snd ∘ x)
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      rw [hfst, hsnd, ← d1, ← d2]
      refine ⟨?_, ?_⟩
      · exact ⟨y.1, hy1, by simp [fst_comp_update]⟩
      · exact ⟨y.2, hy2, by simp [snd_comp_update]⟩
    · rintro ⟨hz1, hz2⟩
      rw [hfst, ← d1] at hz1
      rw [hsnd, ← d2] at hz2
      rcases hz1 with ⟨y1, hy1, hzy1⟩
      rcases hz2 with ⟨y2, hy2, hzy2⟩
      refine ⟨(y1, y2), ⟨hy1, hy2⟩, Prod.ext ?_ ?_⟩
      · simp [fst_comp_update, hzy1]
      · simp [snd_comp_update, hzy2]
  zero_nmul x i := by
    ext
    · rw [nmul_fst, fst_comp_update]
      exact KrasnerMNHyperring.zero_nmul (R := R₁) (m := m) (n := n) (Prod.fst ∘ x) i
    · rw [nmul_snd, snd_comp_update]
      exact KrasnerMNHyperring.zero_nmul (R := R₂) (m := m) (n := n) (Prod.snd ∘ x) i
  nmul_one i x := by
    ext
    · rw [nmul_fst, fst_comp_constWith]
      exact UnitalCommKrasnerMNHyperring.nmul_one (R := R₁) (m := m) (n := n) i x.1
    · rw [nmul_snd, snd_comp_constWith]
      exact UnitalCommKrasnerMNHyperring.nmul_one (R := R₂) (m := m) (n := n) i x.2

/-- Induced binary product on `R₁ × R₂` computes coordinatewise. -/
@[simp] theorem binMul_eq [NaryMul R₁ n] [One R₁] [NaryMul R₂ n] [One R₂]
    (a b : R₁ × R₂) :
    NaryMul.binMul n a b = (NaryMul.binMul n a.1 b.1, NaryMul.binMul n a.2 b.2) := by
  ext <;> simp [NaryMul.binMul_def, fst_comp_pairConst, snd_comp_pairConst]

/-- First coordinate projection as a `KrasnerMNHom`. -/
def fstKrasnerMNHom (R₁ R₂ : Type*) (m n : ℕ) [CanonicalNaryHypergroup R₁ m] [NaryMul R₁ n]
    [CanonicalNaryHypergroup R₂ m] [NaryMul R₂ n] : KrasnerMNHom (R₁ × R₂) R₁ m n where
  toFun := Prod.fst
  map_zero' := rfl
  image_hadd' x := by
    ext z; simp only [Set.mem_image, mem_nhadd_iff]
    constructor
    · rintro ⟨w, ⟨hw1, _⟩, rfl⟩; exact hw1
    · intro hz
      obtain ⟨y, hy⟩ := CanonicalNaryHypergroup.hadd_nonempty (Prod.snd ∘ x)
      exact ⟨(z, y), ⟨hz, hy⟩, rfl⟩
  map_nmul' _ := rfl

/-- Second coordinate projection as a `KrasnerMNHom`. -/
def sndKrasnerMNHom (R₁ R₂ : Type*) (m n : ℕ) [CanonicalNaryHypergroup R₁ m] [NaryMul R₁ n]
    [CanonicalNaryHypergroup R₂ m] [NaryMul R₂ n] : KrasnerMNHom (R₁ × R₂) R₂ m n where
  toFun := Prod.snd
  map_zero' := rfl
  image_hadd' x := by
    ext z; simp only [Set.mem_image, mem_nhadd_iff]
    constructor
    · rintro ⟨w, ⟨_, hw2⟩, rfl⟩; exact hw2
    · intro hz
      obtain ⟨y, hy⟩ := CanonicalNaryHypergroup.hadd_nonempty (Prod.fst ∘ x)
      exact ⟨(y, z), ⟨hy, hz⟩, rfl⟩
  map_nmul' _ := rfl

end Instances
end Prod

/-! ### Section 3: Dependent Product Krasner $(m,n)$-Hyperrings (`∀ k : ι, R k`) -/

namespace Pi
open Hyperstructure.Nary

section Ops
variable {ι : Type*} {R : ι → Type*} {m n : ℕ}

instance instNaryHyperAdd [∀ k, NaryHyperAdd (R k) m] : NaryHyperAdd (∀ k, R k) m where
  hadd v := Set.univ.pi fun k ↦ NaryHyperAdd.hadd (fun j ↦ v j k)

instance instNaryMul [∀ k, NaryMul (R k) n] : NaryMul (∀ k, R k) n where
  nmul x k := NaryMul.nmul (fun j ↦ x j k)

/-- Membership characterization for $m$-ary `hadd` on `∀ k, R k`. -/
@[simp, grind =] theorem mem_nhadd_iff [∀ k, NaryHyperAdd (R k) m]
    {v : Fin m → ∀ k, R k} {z : ∀ k, R k} :
    z ∈ NaryHyperAdd.hadd v ↔ ∀ k, z k ∈ NaryHyperAdd.hadd (fun j ↦ v j k) := by
  change z ∈ Set.univ.pi (fun k ↦ NaryHyperAdd.hadd (fun j ↦ v j k)) ↔ _
  simp

/-- Coordinate evaluation of `nmul` on `∀ k, R k`. -/
@[simp, grind =] theorem nmul_apply [∀ k, NaryMul (R k) n] (x : Fin n → ∀ k, R k) (k : ι) :
    NaryMul.nmul x k = NaryMul.nmul (fun j ↦ x j k) := rfl

end Ops

section Helpers
variable {ι : Type*} {R : ι → Type*}

private lemma eval_comp_splice (d : ℕ) (i : Fin d) (v : Fin (d + (d - 1)) → ∀ k, R k)
    (y : ∀ k, R k) (k : ι) :
    (fun t ↦ NaryHyperop.splice d i v y t k) =
      NaryHyperop.splice d i (fun t ↦ v t k) (y k) := by
  ext t; simp only [NaryHyperop.splice_def]; split_ifs <;> rfl

private lemma eval_comp_update {d : ℕ} (a : Fin d → ∀ k, R k) (i : Fin d) (y : ∀ k, R k)
    (k : ι) :
    (fun j ↦ Function.update a i y j k) = Function.update (fun j ↦ a j k) i (y k) := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma eval_comp_constWith (d : ℕ) (e : ∀ k, R k) (i : Fin d) (x : ∀ k, R k) (k : ι) :
    (fun j ↦ constWith d e i x j k) = constWith d (e k) i (x k) := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma eval_comp_pairConst (d : ℕ) (a b e : ∀ k, R k) (k : ι) :
    (fun j ↦ pairConst d a b e j k) = pairConst d (a k) (b k) (e k) := by
  ext j; simp only [pairConst_apply]; split_ifs <;> rfl

end Helpers

section Instances
variable {ι : Type*} {R : ι → Type*} {m n : ℕ}

instance instCanonicalNaryHypergroup [Nonempty ι] [∀ k, CanonicalNaryHypergroup (R k) m] :
    CanonicalNaryHypergroup (∀ k, R k) m where
  hadd_total v := by
    choose f hf using fun k ↦ CanonicalNaryHypergroup.hadd_nonempty (fun j ↦ v j k)
    exact ⟨f, mem_nhadd_iff.mpr hf⟩
  hadd_assoc i j v := by
    ext z
    simp only [NaryHyperop.mem_nestAt_iff, mem_nhadd_iff]
    constructor
    · rintro ⟨y, hy, hz⟩
      have hcoord : ∀ k, z k ∈ NaryHyperop.nestAt NaryHyperAdd.hadd j (fun t ↦ v t k) := by
        intro k
        rw [← NarySemihypergroup.hadd_assoc (H := R k) i j (fun t ↦ v t k)]
        refine NaryHyperop.mem_nestAt_iff.mpr ⟨y k, hy k, ?_⟩
        rw [← eval_comp_splice]
        exact hz k
      choose u hu using fun k ↦ NaryHyperop.mem_nestAt_iff.mp (hcoord k)
      exact ⟨u, fun k ↦ (hu k).1, fun k ↦ (eval_comp_splice m j v u k).symm ▸ (hu k).2⟩
    · rintro ⟨y, hy, hz⟩
      have hcoord : ∀ k, z k ∈ NaryHyperop.nestAt NaryHyperAdd.hadd i (fun t ↦ v t k) := by
        intro k
        rw [NarySemihypergroup.hadd_assoc (H := R k) i j (fun t ↦ v t k)]
        refine NaryHyperop.mem_nestAt_iff.mpr ⟨y k, hy k, ?_⟩
        rw [← eval_comp_splice]
        exact hz k
      choose u hu using fun k ↦ NaryHyperop.mem_nestAt_iff.mp (hcoord k)
      exact ⟨u, fun k ↦ (hu k).1, fun k ↦ (eval_comp_splice m i v u k).symm ▸ (hu k).2⟩
  hadd_quasi a b i := by
    choose f hf using fun k ↦ NaryHypergroup.hadd_quasi (fun j ↦ a j k) (b k) i
    refine ⟨f, mem_nhadd_iff.mpr fun k ↦ ?_⟩
    rw [eval_comp_update]
    exact hf k
  two_le_m := CanonicalNaryHypergroup.two_le_m (H := R (Classical.arbitrary ι)) (m := m)
  hadd_comm σ v := by
    ext z; simp only [mem_nhadd_iff, Function.comp_apply]
    exact forall_congr' fun k ↦ by
      rw [← CanonicalNaryHypergroup.hadd_perm σ (fun j ↦ v j k)]; rfl
  zero_scalar i x := by
    ext z; simp only [mem_nhadd_iff, Set.mem_singleton_iff, funext_iff]
    exact forall_congr' fun k ↦ by
      rw [eval_comp_constWith]
      change z k ∈ NaryHyperAdd.hadd (constWith m (0 : R k) i (x k)) ↔ _
      rw [CanonicalNaryHypergroup.hadd_constWith_zero, Set.mem_singleton_iff]
  zero_mem_hadd_neg x := by
    rw [mem_nhadd_iff]
    intro k
    rw [eval_comp_pairConst]
    exact CanonicalNaryHypergroup.zero_mem_hadd_neg (x k)
  neg_unique x y hy := by
    rw [mem_nhadd_iff] at hy
    ext k
    have hk := hy k
    rw [eval_comp_pairConst] at hk
    exact CanonicalNaryHypergroup.neg_unique (x k) (y k) hk
  hadd_rev x v i hx := by
    rw [mem_nhadd_iff] at hx ⊢
    intro k
    rw [eval_comp_update]
    exact CanonicalNaryHypergroup.hadd_rev (x k) (fun j ↦ v j k) i (hx k)

instance instCommNarySemigroup [∀ k, CommNarySemigroup (R k) n] :
    CommNarySemigroup (∀ k, R k) n where
  nmul_assoc i j v := by
    ext k
    simp only [NaryMulop.nestAt_def, nmul_apply, eval_comp_splice]
    exact NarySemigroup.nmul_assoc (R := R k) i j (fun t ↦ v t k)
  nmul_comm σ x := by
    ext k
    exact CommNarySemigroup.nmul_comm (R := R k) σ (fun t ↦ x t k)

instance instUnitalCommKrasnerMNHyperring [Nonempty ι]
    [∀ k, CanonicalNaryHypergroup (R k) m] [∀ k, CommNarySemigroup (R k) n] [∀ k, One (R k)]
    [∀ k, UnitalCommKrasnerMNHyperring (R k) m n] :
    UnitalCommKrasnerMNHyperring (∀ k, R k) m n where
  one_le_n := KrasnerMNHyperring.one_le_n (R := R (Classical.arbitrary ι)) (m := m) (n := n)
  two_le_n :=
    UnitalCommKrasnerMNHyperring.two_le_n (R := R (Classical.arbitrary ι)) (m := m) (n := n)
  nmul_hadd a i x := by
    ext z
    simp only [NaryMulop.mem_nmulAt_iff, mem_nhadd_iff]
    have hcoord_fn : ∀ k,
        (fun j ↦ NaryMul.nmul (Function.update a i (x j)) k) =
          fun j ↦ NaryMul.nmul (Function.update (fun t ↦ a t k) i (x j k)) := by
      intro k; ext j; rw [nmul_apply, eval_comp_update]
    constructor
    · rintro ⟨y, hy, rfl⟩ k
      have dk := KrasnerMNHyperring.nmul_hadd (R := R k) (m := m) (n := n)
        (fun j ↦ a j k) i (fun j ↦ x j k)
      rw [hcoord_fn k, ← dk]
      exact ⟨y k, hy k, by rw [nmul_apply, eval_comp_update]⟩
    · intro hz
      have hcoord : ∀ k, ∃ yk ∈ NaryHyperAdd.hadd (fun j ↦ x j k),
          NaryMul.nmul (Function.update (fun j ↦ a j k) i yk) = z k := fun k ↦ by
        have dk := KrasnerMNHyperring.nmul_hadd (R := R k) (m := m) (n := n)
          (fun j ↦ a j k) i (fun j ↦ x j k)
        have hzk := hz k
        rw [hcoord_fn k, ← dk] at hzk
        exact hzk
      choose y hy using hcoord
      refine ⟨y, fun k ↦ (hy k).1, funext fun k ↦ ?_⟩
      rw [nmul_apply, eval_comp_update]
      exact (hy k).2
  zero_nmul x i := by
    ext k
    rw [nmul_apply, eval_comp_update]
    exact KrasnerMNHyperring.zero_nmul (R := R k) (m := m) (n := n) (fun j ↦ x j k) i
  nmul_one i x := by
    ext k
    rw [nmul_apply, eval_comp_constWith]
    exact UnitalCommKrasnerMNHyperring.nmul_one (R := R k) (m := m) (n := n) i (x k)

/-- Induced binary product on `∀ k, R k` computes coordinatewise. -/
@[simp] theorem binMul_apply [∀ k, NaryMul (R k) n] [∀ k, One (R k)]
    (a b : ∀ k, R k) (k : ι) :
    NaryMul.binMul n a b k = NaryMul.binMul n (a k) (b k) := by
  simp [NaryMul.binMul_def, eval_comp_pairConst]

/-- Coordinate projection `eval k` as a `KrasnerMNHom`. -/
def evalKrasnerMNHom {ι : Type*} (R : ι → Type*) (m n : ℕ)
    [∀ k, CanonicalNaryHypergroup (R k) m] [∀ k, NaryMul (R k) n] (k : ι) :
    KrasnerMNHom (∀ j, R j) (R k) m n where
  toFun f := f k
  map_zero' := rfl
  image_hadd' x := by
    ext z; simp only [Set.mem_image, mem_nhadd_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw k
    · intro hz
      classical
      choose g hg using fun t ↦ CanonicalNaryHypergroup.hadd_nonempty (fun j ↦ x j t)
      refine ⟨Function.update g k z, fun t ↦ ?_, Function.update_self k z g⟩
      by_cases ht : t = k
      · subst ht; rw [Function.update_self]; exact hz
      · rw [Function.update_of_ne ht]; exact hg t
  map_nmul' _ := rfl

end Instances
end Pi

end
