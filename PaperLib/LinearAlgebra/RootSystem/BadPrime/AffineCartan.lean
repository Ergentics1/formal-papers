module

public import Mathlib.Logic.Relation
public import PaperLib.RepresentationTheory.GeometricSatake.BadPrime
public import TauCeti.LinearAlgebra.RootSystem.Duality

/-!
# Untwisted Affine Cartan Matrices, Marks, and Borel--de Siebenthal Steps

This module defines the marks (`affineMarks`) and untwisted affine (extended) Cartan matrices
(`extendedCartanMatrix`) of irreducible Cartan--Killing Dynkin types, proves the null-vector
identity `affineMarks_vecMul_extendedCartanMatrix` and the mark characterization of
Springer--Steinberg bad primes (`isBadPrime_iff_exists_dvd_affineMarks`), and defines the
non-circular Borel--de Siebenthal closed-subsystem relations `IsOneStepCentralizerFactor` and
`IsAdmissibleCentralizerFactor`.
-/

@[expose] public section

namespace TauCeti.DynkinType

open scoped _root_.Matrix

/-! ### 4b. Extended (untwisted affine) Cartan matrices and marks -/

/-- The marks of the untwisted affine (extended) Dynkin diagram of `t`: `1` at the affine node
`none` (`α₀ = -θ`) and the coefficients of the highest root `θ = ∑ mᵢ αᵢ` at the
Bourbaki-numbered
simple roots `some i`. -/
def affineMarks : (t : DynkinType) → Option (Fin t.rank) → ℤ
  | _, none => 1
  | .A _, some _ => 1
  | .B _, some i => if (i : ℕ) = 0 then 1 else 2
  | .C n, some i => if (i : ℕ) = n - 1 then 1 else 2
  | .D n, some i =>
      if (i : ℕ) = 0 ∨ (i : ℕ) = n - 2 ∨ (i : ℕ) = n - 1 then 1 else 2
  | .E6, some i => ![1, 2, 2, 3, 2, 1] i
  | .E7, some i => ![2, 2, 3, 4, 3, 2, 1] i
  | .E8, some i => ![2, 3, 4, 6, 5, 4, 3, 2] i
  | .F4, some i => ![2, 3, 4, 2] i
  | .G2, some i => ![3, 2] i

/-- The mark at the affine node `none` is `1`. -/
@[simp, grind =]
theorem affineMarks_none (t : DynkinType) : t.affineMarks none = 1 := rfl

/-- Every mark of the extended Dynkin diagram is strictly positive. -/
theorem affineMarks_pos (t : DynkinType) (k : Option (Fin t.rank)) : 0 < t.affineMarks k := by
  rcases k with _ | i
  · simp
  · cases t with
    | A _ => simp [affineMarks]
    | B _ | C _ | D _ => simp only [affineMarks]; split_ifs <;> omega
    | E6 | E7 | E8 | F4 | G2 => fin_cases i <;> decide

/-- **Springer--Steinberg mark characterization of bad primes**: for every valid Dynkin type `t`
and prime `p`, `p` is a bad prime of `t` if and only if `p` divides some mark of the extended
Dynkin diagram (equivalently, some coefficient of the highest root). -/
theorem isBadPrime_iff_exists_dvd_affineMarks {t : DynkinType} (ht : t.Valid) {p : ℕ}
    (hp : p.Prime) :
    t.IsBadPrime p ↔ ∃ k : Option (Fin t.rank), (p : ℤ) ∣ t.affineMarks k := by
  have hp2 : 2 ≤ p := hp.two_le
  cases t with
  | A n =>
    simp only [not_isBadPrime_A, false_iff, not_exists]
    intro k hdvd
    have h1 : (A n).affineMarks k = 1 := by rcases k with _ | i <;> rfl
    rw [h1] at hdvd
    have := Int.le_of_dvd (by omega) hdvd
    omega
  | B n =>
    have hn : 2 ≤ n := valid_B.mp ht
    rw [isBadPrime_B]
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine ⟨some ⟨1, show 1 < n by omega⟩, ?_⟩
      simp [affineMarks]
    · rintro ⟨k, hdvd⟩
      rcases k with _ | i
      · simp only [affineMarks_none] at hdvd
        have := Int.le_of_dvd (by omega) hdvd
        omega
      · simp only [affineMarks] at hdvd
        split_ifs at hdvd
        · have := Int.le_of_dvd (by omega) hdvd
          omega
        · have := Int.le_of_dvd (by omega) hdvd
          omega
  | C n =>
    have hn : 3 ≤ n := valid_C.mp ht
    rw [isBadPrime_C]
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine ⟨some ⟨0, show 0 < n by omega⟩, ?_⟩
      simp [affineMarks, show 0 ≠ n - 1 by omega]
    · rintro ⟨k, hdvd⟩
      rcases k with _ | i
      · simp only [affineMarks_none] at hdvd
        have := Int.le_of_dvd (by omega) hdvd
        omega
      · simp only [affineMarks] at hdvd
        split_ifs at hdvd
        · have := Int.le_of_dvd (by omega) hdvd
          omega
        · have := Int.le_of_dvd (by omega) hdvd
          omega
  | D n =>
    have hn : 4 ≤ n := valid_D.mp ht
    rw [isBadPrime_D]
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine ⟨some ⟨1, show 1 < n by omega⟩, ?_⟩
      simp [affineMarks, show 1 ≠ n - 2 by omega, show 1 ≠ n - 1 by omega]
    · rintro ⟨k, hdvd⟩
      rcases k with _ | i
      · simp only [affineMarks_none] at hdvd
        have := Int.le_of_dvd (by omega) hdvd
        omega
      · simp only [affineMarks] at hdvd
        split_ifs at hdvd
        · have := Int.le_of_dvd (by omega) hdvd
          omega
        · have := Int.le_of_dvd (by omega) hdvd
          omega
  | E6 =>
    rw [isBadPrime_E6]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact ⟨some (1 : Fin 6), by decide⟩
      · exact ⟨some (3 : Fin 6), by decide⟩
    · rintro ⟨k, hdvd⟩
      have hpos : 0 < E6.affineMarks k := affineMarks_pos E6 k
      have hle : E6.affineMarks k ≤ 3 := by
        rcases k with _ | i <;> [decide; fin_cases i <;> decide]
      have hple : (p : ℤ) ≤ 3 := (Int.le_of_dvd hpos hdvd).trans hle
      omega
  | E7 =>
    rw [isBadPrime_E7]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact ⟨some (0 : Fin 7), by decide⟩
      · exact ⟨some (2 : Fin 7), by decide⟩
    · rintro ⟨k, hdvd⟩
      have hpos : 0 < E7.affineMarks k := affineMarks_pos E7 k
      have hle : E7.affineMarks k ≤ 4 := by
        rcases k with _ | i <;> [decide; fin_cases i <;> decide]
      have hple : (p : ℤ) ≤ 4 := (Int.le_of_dvd hpos hdvd).trans hle
      have hp4 : p ≠ 4 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 4) hp
      omega
  | F4 =>
    rw [isBadPrime_F4]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact ⟨some (0 : Fin 4), by decide⟩
      · exact ⟨some (1 : Fin 4), by decide⟩
    · rintro ⟨k, hdvd⟩
      have hpos : 0 < F4.affineMarks k := affineMarks_pos F4 k
      have hle : F4.affineMarks k ≤ 4 := by
        rcases k with _ | i <;> [decide; fin_cases i <;> decide]
      have hple : (p : ℤ) ≤ 4 := (Int.le_of_dvd hpos hdvd).trans hle
      have hp4 : p ≠ 4 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 4) hp
      omega
  | G2 =>
    rw [isBadPrime_G2]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact ⟨some (1 : Fin 2), by decide⟩
      · exact ⟨some (0 : Fin 2), by decide⟩
    · rintro ⟨k, hdvd⟩
      have hpos : 0 < G2.affineMarks k := affineMarks_pos G2 k
      have hle : G2.affineMarks k ≤ 3 := by
        rcases k with _ | i <;> [decide; fin_cases i <;> decide]
      have hple : (p : ℤ) ≤ 3 := (Int.le_of_dvd hpos hdvd).trans hle
      omega
  | E8 =>
    rw [isBadPrime_E8]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨some (0 : Fin 8), by decide⟩
      · exact ⟨some (1 : Fin 8), by decide⟩
      · exact ⟨some (4 : Fin 8), by decide⟩
    · rintro ⟨k, hdvd⟩
      have hpos : 0 < E8.affineMarks k := affineMarks_pos E8 k
      have hle : E8.affineMarks k ≤ 6 := by
        rcases k with _ | i <;> [decide; fin_cases i <;> decide]
      have hple : (p : ℤ) ≤ 6 := (Int.le_of_dvd hpos hdvd).trans hle
      have hp4 : p ≠ 4 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 4) hp
      have hp6 : p ≠ 6 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 6) hp
      omega

/-- The untwisted affine (extended) Cartan matrix of a Dynkin type `t`, indexed by
`Option (Fin t.rank)` with the affine simple root `α₀ = -θ` at `none` and the Bourbaki-numbered
simple roots at `some i`. Deleting `none` recovers `t.cartanMatrix`, and `t.affineMarks` is a left
null vector (`TauCeti.DynkinType.affineMarks_vecMul_extendedCartanMatrix`). -/
def extendedCartanMatrix : (t : DynkinType) →
    Matrix (Option (Fin t.rank)) (Option (Fin t.rank)) ℤ
  | .A _, none, none => 2
  | .A n, some i, some j => CartanMatrix.A n i j
  | .A n, none, some j =>
      if n = 1 then -2 else if (j : ℕ) = 0 ∨ (j : ℕ) = n - 1 then -1 else 0
  | .A n, some i, none =>
      if n = 1 then -2 else if (i : ℕ) = 0 ∨ (i : ℕ) = n - 1 then -1 else 0
  | .B _, none, none => 2
  | .B n, some i, some j => CartanMatrix.B n i j
  | .B n, none, some j =>
      if n = 2 then (if (j : ℕ) = 1 then -2 else 0) else if (j : ℕ) = 1 then -1 else 0
  | .B _, some i, none => if (i : ℕ) = 1 then -1 else 0
  | .C _, none, none => 2
  | .C n, some i, some j => CartanMatrix.C n i j
  | .C _, none, some j => if (j : ℕ) = 0 then -2 else 0
  | .C _, some i, none => if (i : ℕ) = 0 then -1 else 0
  | .D _, none, none => 2
  | .D n, some i, some j => CartanMatrix.D n i j
  | .D _, none, some j => if (j : ℕ) = 1 then -1 else 0
  | .D _, some i, none => if (i : ℕ) = 1 then -1 else 0
  | .E6, none, none => 2
  | .E6, some i, some j => CartanMatrix.E 6 i j
  | .E6, none, some j => if (j : ℕ) = 1 then -1 else 0
  | .E6, some i, none => if (i : ℕ) = 1 then -1 else 0
  | .E7, none, none => 2
  | .E7, some i, some j => CartanMatrix.E 7 i j
  | .E7, none, some j => if (j : ℕ) = 0 then -1 else 0
  | .E7, some i, none => if (i : ℕ) = 0 then -1 else 0
  | .E8, none, none => 2
  | .E8, some i, some j => CartanMatrix.E 8 i j
  | .E8, none, some j => if (j : ℕ) = 7 then -1 else 0
  | .E8, some i, none => if (i : ℕ) = 7 then -1 else 0
  | .F4, none, none => 2
  | .F4, some i, some j => CartanMatrix.F₄ i j
  | .F4, none, some j => if (j : ℕ) = 0 then -1 else 0
  | .F4, some i, none => if (i : ℕ) = 0 then -1 else 0
  | .G2, none, none => 2
  | .G2, some i, some j => CartanMatrix.G₂ᵀ i j
  | .G2, none, some j => if (j : ℕ) = 1 then -1 else 0
  | .G2, some i, none => if (i : ℕ) = 1 then -1 else 0

/-- Deleting the affine node `none` from `t.extendedCartanMatrix` recovers `t.cartanMatrix`. -/
@[simp]
theorem submatrix_extendedCartanMatrix_some (t : DynkinType) :
    t.extendedCartanMatrix.submatrix some some = t.cartanMatrix := by
  cases t <;>
    (ext i j
     simp only [cartanMatrix_A, cartanMatrix_B, cartanMatrix_C, cartanMatrix_D,
       cartanMatrix_E6, cartanMatrix_E7, cartanMatrix_E8, cartanMatrix_F4, cartanMatrix_G2]
     rfl)

/-- Every diagonal entry of `t.extendedCartanMatrix` equals `2`. -/
@[simp]
theorem extendedCartanMatrix_apply_same (t : DynkinType) (u : Option (Fin t.rank)) :
    t.extendedCartanMatrix u u = 2 := by
  rcases u with _ | i
  · cases t <;> rfl
  · have h := congrFun (congrFun (submatrix_extendedCartanMatrix_some t) i) i
    simpa only [Matrix.submatrix_apply, t.cartanMatrix_apply_same i] using h

/-- The zero pattern of `t.extendedCartanMatrix` is symmetric. -/
theorem extendedCartanMatrix_apply_eq_zero_iff_symm (t : DynkinType)
    (u v : Option (Fin t.rank)) :
    t.extendedCartanMatrix u v = 0 ↔ t.extendedCartanMatrix v u = 0 := by
  rcases u with _ | i <;> rcases v with _ | j
  · rfl
  · cases t <;> simp only [extendedCartanMatrix] <;> split_ifs <;> simp
  · cases t <;> simp only [extendedCartanMatrix] <;> split_ifs <;> simp
  · have h1 : t.extendedCartanMatrix (some i) (some j) = t.cartanMatrix i j := by
      simpa only [Matrix.submatrix_apply] using
        congrFun (congrFun (submatrix_extendedCartanMatrix_some t) i) j
    have h2 : t.extendedCartanMatrix (some j) (some i) = t.cartanMatrix j i := by
      simpa only [Matrix.submatrix_apply] using
        congrFun (congrFun (submatrix_extendedCartanMatrix_some t) j) i
    rw [h1, h2]
    exact t.cartanMatrix_apply_eq_zero_iff_symm i j

private lemma sum_fin_eq_of_support_one {n : ℕ} {f : Fin n → ℤ} {a : Fin n}
    (hf : ∀ i, i ≠ a → f i = 0) : ∑ i : Fin n, f i = f a :=
  Finset.sum_eq_single a (fun i _ hi ↦ hf i hi) (fun h ↦ absurd (Finset.mem_univ a) h)

private lemma sum_fin_eq_of_support_two {n : ℕ} {f : Fin n → ℤ} {a b : Fin n} (hab : a ≠ b)
    (hf : ∀ i, i ≠ a → i ≠ b → f i = 0) : ∑ i : Fin n, f i = f a + f b := by
  have hsub : ∑ i ∈ ({a, b} : Finset (Fin n)), f i = ∑ i : Fin n, f i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hf i hi.1 hi.2
  rw [← hsub, Finset.sum_pair hab]

private lemma sum_fin_eq_of_support_three {n : ℕ} {f : Fin n → ℤ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : ∀ i, i ≠ a → i ≠ b → i ≠ c → f i = 0) :
    ∑ i : Fin n, f i = f a + f b + f c := by
  have hsub : ∑ i ∈ ({a, b, c} : Finset (Fin n)), f i = ∑ i : Fin n, f i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hf i hi.1 hi.2.1 hi.2.2
  rw [← hsub, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

private lemma sum_fin_eq_of_support_four {n : ℕ} {f : Fin n → ℤ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hf : ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → f i = 0) :
    ∑ i : Fin n, f i = f a + f b + f c + f d := by
  have hsub : ∑ i ∈ ({a, b, c, d} : Finset (Fin n)), f i = ∑ i : Fin n, f i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hf i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  rw [← hsub, Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]
  ring

/-- **Null-root relation**: for every valid Dynkin type `t`, the marks vector `t.affineMarks` is a
left null vector of the untwisted affine Cartan matrix `t.extendedCartanMatrix`. -/
theorem affineMarks_vecMul_extendedCartanMatrix {t : DynkinType} (ht : t.Valid) :
    t.affineMarks ᵥ* t.extendedCartanMatrix = 0 := by
  cases t with
  | E6 => ext v; rcases v with _ | j <;> [decide; fin_cases j <;> decide]
  | E7 => ext v; rcases v with _ | j <;> [decide; fin_cases j <;> decide]
  | E8 => ext v; rcases v with _ | j <;> [decide; fin_cases j <;> decide]
  | F4 => ext v; rcases v with _ | j <;> [decide; fin_cases j <;> decide]
  | G2 => ext v; rcases v with _ | j <;> [decide; fin_cases j <;> decide]
  | A n =>
    have hn : 1 ≤ n := valid_A.mp ht
    let M : Option (Fin n) → Option (Fin n) → ℤ := (A n).extendedCartanMatrix
    funext (v : Option (Fin n))
    change (∑ k : Option (Fin n), (A n).affineMarks k * M k v) = 0
    rw [Fintype.sum_option]; dsimp only [affineMarks]; rw [one_mul]
    rcases v with _ | j
    · rcases eq_or_lt_of_le hn with rfl | hlt
      · rw [sum_fin_eq_of_support_one (a := (0 : Fin 1))
          (fun i hi ↦ by fin_cases i; exact absurd rfl hi)]
        decide
      · rw [sum_fin_eq_of_support_two (a := ⟨0, by omega⟩) (b := ⟨n - 1, by omega⟩)
          (by simp only [ne_eq, Fin.ext_iff]; omega)]
        · have h0 : M none none = 2 := rfl
          have h1 : M (some ⟨0, by omega⟩) none = -1 := by
            dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
          have h2 : M (some ⟨n - 1, by omega⟩) none = -1 := by
            dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
          rw [h0, h1, h2]; omega
        · intro i h0 h1
          have hi0 : (i : ℕ) ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hi1 : (i : ℕ) ≠ n - 1 := fun h ↦ h1 (Fin.ext h)
          have hm : M (some i) none = 0 := by
            dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
          rw [hm, mul_zero]
    · rcases eq_or_lt_of_le hn with rfl | hlt
      · fin_cases j; decide
      · by_cases hj0 : (j : ℕ) = 0
        · rw [sum_fin_eq_of_support_two (a := j) (b := ⟨1, by omega⟩)
            (by simp only [ne_eq, Fin.ext_iff]; omega)]
          · have h0 : M none (some j) = -1 := by
              dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
            have h1 : M (some j) (some j) = 2 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]; simp
            have h2 : M (some ⟨1, by omega⟩) (some j) = -1 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            rw [h0, h1, h2]; omega
          · intro i hia hib
            have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hia (Fin.ext (by omega))
            have hi1 : (i : ℕ) ≠ 1 := fun h ↦ hib (Fin.ext h)
            have hm : M (some i) (some j) = 0 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            rw [hm, mul_zero]
        · by_cases hjn : (j : ℕ) = n - 1
          · rw [sum_fin_eq_of_support_two (a := ⟨n - 2, by omega⟩) (b := j)
              (by simp only [ne_eq, Fin.ext_iff]; omega)]
            · have h0 : M none (some j) = -1 := by
                dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
              have h1 : M (some ⟨n - 2, by omega⟩) (some j) = -1 := by
                dsimp only [M, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]
                simp only [Fin.ext_iff]; split_ifs <;> omega
              have h2 : M (some j) (some j) = 2 := by
                dsimp only [M, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]; simp
              rw [h0, h1, h2]; omega
            · intro i hia hib
              have h1 : (i : ℕ) ≠ n - 2 := fun h ↦ hia (Fin.ext h)
              have h2 : (i : ℕ) ≠ n - 1 := fun h ↦ hib (Fin.ext (by omega))
              have hm : M (some i) (some j) = 0 := by
                dsimp only [M, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]
                simp only [Fin.ext_iff]; split_ifs <;> omega
              rw [hm, mul_zero]
          · rw [sum_fin_eq_of_support_three (a := ⟨(j : ℕ) - 1, by omega⟩) (b := j)
              (c := ⟨(j : ℕ) + 1, by omega⟩)
              (by simp only [ne_eq, Fin.ext_iff]; omega)
              (by simp only [ne_eq, Fin.ext_iff]; omega)
              (by simp only [ne_eq, Fin.ext_iff]; omega)]
            · have h0 : M none (some j) = 0 := by
                dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
              have h1 : M (some ⟨(j : ℕ) - 1, by omega⟩) (some j) = -1 := by
                dsimp only [M, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]
                simp only [Fin.ext_iff]; split_ifs <;> omega
              have h2 : M (some j) (some j) = 2 := by
                dsimp only [M, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]; simp
              have h3 : M (some ⟨(j : ℕ) + 1, by omega⟩) (some j) = -1 := by
                dsimp only [M, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]
                simp only [Fin.ext_iff, or_true, ↓reduceIte]; split_ifs <;> omega
              rw [h0, h1, h2, h3]; omega
            · intro i hia hib hic
              have h1 : (i : ℕ) ≠ (j : ℕ) - 1 := fun h ↦ hia (Fin.ext h)
              have h2 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hib (Fin.ext h)
              have h3 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hic (Fin.ext h)
              have hm : M (some i) (some j) = 0 := by
                dsimp only [M, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]
                simp only [Fin.ext_iff]; split_ifs <;> omega
              rw [hm, mul_zero]
  | B n =>
    have hn : 2 ≤ n := valid_B.mp ht
    let M : Option (Fin n) → Option (Fin n) → ℤ := (B n).extendedCartanMatrix
    funext (v : Option (Fin n))
    change (∑ k : Option (Fin n), (B n).affineMarks k * M k v) = 0
    rw [Fintype.sum_option]; dsimp only [affineMarks]; rw [one_mul]
    rcases v with _ | j
    · rw [sum_fin_eq_of_support_one (a := ⟨1, by omega⟩)]
      · have h0 : M none none = 2 := rfl
        have h1 : M (some ⟨1, by omega⟩) none = -1 := by
          dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
        rw [h0, h1]; dsimp only; simp only [one_ne_zero, ↓reduceIte]; omega
      · intro i hi
        have hi1 : (i : ℕ) ≠ 1 := fun h ↦ hi (Fin.ext h)
        have hm : M (some i) none = 0 := by
          dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
        rw [hm, mul_zero]
    · by_cases hj0 : (j : ℕ) = 0
      · rw [sum_fin_eq_of_support_two (a := j) (b := ⟨1, by omega⟩)
          (by simp only [ne_eq, Fin.ext_iff]; omega)]
        · have h0 : M none (some j) = 0 := by
            dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
          have h1 : M (some j) (some j) = 2 := by
            dsimp only [M, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]; simp
          have h2 : M (some ⟨1, by omega⟩) (some j) = -1 := by
            dsimp only [M, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
            simp only [Fin.ext_iff]; split_ifs <;> omega
          rw [h0, h1, h2]; dsimp only; simp only [hj0, one_ne_zero, ↓reduceIte]; omega
        · intro i hia hib
          have h1 : (i : ℕ) ≠ 0 := fun h ↦ hia (Fin.ext (by omega))
          have h2 : (i : ℕ) ≠ 1 := fun h ↦ hib (Fin.ext h)
          have h0 : M (some i) (some j) = 0 := by
            dsimp only [M, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
            simp only [Fin.ext_iff]; split_ifs <;> omega
          rw [h0, mul_zero]
      · by_cases hjn : (j : ℕ) = n - 1
        · rw [sum_fin_eq_of_support_two (a := ⟨n - 2, by omega⟩) (b := j)
            (by simp only [ne_eq, Fin.ext_iff]; omega)]
          · have h0 : M none (some j) = if n = 2 then -2 else 0 := by
              dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
            have h1 : M (some ⟨n - 2, by omega⟩) (some j) = -2 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            have h2 : M (some j) (some j) = 2 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]; simp
            rw [h0, h1, h2]; dsimp only; split_ifs <;> omega
          · intro i hia hib
            have h1 : (i : ℕ) ≠ n - 2 := fun h ↦ hia (Fin.ext h)
            have h2 : (i : ℕ) ≠ n - 1 := fun h ↦ hib (Fin.ext (by omega))
            have h0 : M (some i) (some j) = 0 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            rw [h0, mul_zero]
        · rw [sum_fin_eq_of_support_three (a := ⟨(j : ℕ) - 1, by omega⟩) (b := j)
            (c := ⟨(j : ℕ) + 1, by omega⟩)
            (by simp only [ne_eq, Fin.ext_iff]; omega)
            (by simp only [ne_eq, Fin.ext_iff]; omega)
            (by simp only [ne_eq, Fin.ext_iff]; omega)]
          · have h0 : M none (some j) = if (j : ℕ) = 1 then -1 else 0 := by
              dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
            have h1 : M (some ⟨(j : ℕ) - 1, by omega⟩) (some j) = -1 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            have h2 : M (some j) (some j) = 2 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]; simp
            have h3 : M (some ⟨(j : ℕ) + 1, by omega⟩) (some j) = -1 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            rw [h0, h1, h2, h3]; dsimp only
            simp only [hj0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            split_ifs <;> omega
          · intro i hia hib hic
            have h1 : (i : ℕ) ≠ (j : ℕ) - 1 := fun h ↦ hia (Fin.ext h)
            have h2 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hib (Fin.ext h)
            have h3 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hic (Fin.ext h)
            have h0 : M (some i) (some j) = 0 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            rw [h0, mul_zero]
  | C n =>
    have hn : 3 ≤ n := valid_C.mp ht
    let M : Option (Fin n) → Option (Fin n) → ℤ := (C n).extendedCartanMatrix
    funext (v : Option (Fin n))
    change (∑ k : Option (Fin n), (C n).affineMarks k * M k v) = 0
    rw [Fintype.sum_option]; dsimp only [affineMarks]; rw [one_mul]
    rcases v with _ | j
    · rw [sum_fin_eq_of_support_one (a := ⟨0, by omega⟩)]
      · have h0 : M none none = 2 := rfl
        have h1 : M (some ⟨0, by omega⟩) none = -1 := by
          dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
        rw [h0, h1]; dsimp only; split_ifs <;> omega
      · intro i hi
        have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hm : M (some i) none = 0 := by
          dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
        rw [hm, mul_zero]
    · by_cases hj0 : (j : ℕ) = 0
      · rw [sum_fin_eq_of_support_two (a := j) (b := ⟨1, by omega⟩)
          (by simp only [ne_eq, Fin.ext_iff]; omega)]
        · have h0 : M none (some j) = -2 := by
            dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
          have h1 : M (some j) (some j) = 2 := by
            dsimp only [M, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]; simp
          have h2 : M (some ⟨1, by omega⟩) (some j) = -1 := by
            dsimp only [M, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]
            simp only [Fin.ext_iff]; split_ifs <;> omega
          rw [h0, h1, h2]; dsimp only; split_ifs <;> omega
        · intro i hia hib
          have h1 : (i : ℕ) ≠ 0 := fun h ↦ hia (Fin.ext (by omega))
          have h2 : (i : ℕ) ≠ 1 := fun h ↦ hib (Fin.ext h)
          have h0 : M (some i) (some j) = 0 := by
            dsimp only [M, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]
            simp only [Fin.ext_iff]; split_ifs <;> omega
          rw [h0, mul_zero]
      · by_cases hjn : (j : ℕ) = n - 1
        · rw [sum_fin_eq_of_support_two (a := ⟨n - 2, by omega⟩) (b := j)
            (by simp only [ne_eq, Fin.ext_iff]; omega)]
          · have h0 : M none (some j) = 0 := by
              dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
            have h1 : M (some ⟨n - 2, by omega⟩) (some j) = -1 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            have h2 : M (some j) (some j) = 2 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]; simp
            rw [h0, h1, h2]; dsimp only; split_ifs <;> omega
          · intro i hia hib
            have h1 : (i : ℕ) ≠ n - 2 := fun h ↦ hia (Fin.ext h)
            have h2 : (i : ℕ) ≠ n - 1 := fun h ↦ hib (Fin.ext (by omega))
            have h0 : M (some i) (some j) = 0 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            rw [h0, mul_zero]
        · rw [sum_fin_eq_of_support_three (a := ⟨(j : ℕ) - 1, by omega⟩) (b := j)
            (c := ⟨(j : ℕ) + 1, by omega⟩)
            (by simp only [ne_eq, Fin.ext_iff]; omega)
            (by simp only [ne_eq, Fin.ext_iff]; omega)
            (by simp only [ne_eq, Fin.ext_iff]; omega)]
          · have h0 : M none (some j) = 0 := by
              dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
            have h1 : M (some ⟨(j : ℕ) - 1, by omega⟩) (some j) = -1 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            have h2 : M (some j) (some j) = 2 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]; simp
            have h3 : M (some ⟨(j : ℕ) + 1, by omega⟩) (some j) =
                if (j : ℕ) = n - 2 then -2 else -1 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            rw [h0, h1, h2, h3]; dsimp only; split_ifs <;> omega
          · intro i hia hib hic
            have h1 : (i : ℕ) ≠ (j : ℕ) - 1 := fun h ↦ hia (Fin.ext h)
            have h2 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hib (Fin.ext h)
            have h3 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hic (Fin.ext h)
            have h0 : M (some i) (some j) = 0 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            rw [h0, mul_zero]
  | D n =>
    have hn : 4 ≤ n := valid_D.mp ht
    let M : Option (Fin n) → Option (Fin n) → ℤ := (D n).extendedCartanMatrix
    funext (v : Option (Fin n))
    change (∑ k : Option (Fin n), (D n).affineMarks k * M k v) = 0
    rw [Fintype.sum_option]; dsimp only [affineMarks]; rw [one_mul]
    rcases v with _ | j
    · rw [sum_fin_eq_of_support_one (a := ⟨1, by omega⟩)]
      · have h0 : M none none = 2 := rfl
        have h1 : M (some ⟨1, by omega⟩) none = -1 := by
          dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
        rw [h0, h1]; dsimp only; simp only [one_ne_zero, false_or]; split_ifs <;> omega
      · intro i hi
        have hi1 : (i : ℕ) ≠ 1 := fun h ↦ hi (Fin.ext h)
        have hm : M (some i) none = 0 := by
          dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
        rw [hm, mul_zero]
    · by_cases hj0 : (j : ℕ) = 0
      · rw [sum_fin_eq_of_support_two (a := j) (b := ⟨1, by omega⟩)
          (by simp only [ne_eq, Fin.ext_iff]; omega)]
        · have h0 : M none (some j) = 0 := by
            dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
          have h1 : M (some j) (some j) = 2 := by
            dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]; simp
          have h2 : M (some ⟨1, by omega⟩) (some j) = -1 := by
            dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
            simp only [Fin.ext_iff]; split_ifs <;> omega
          rw [h0, h1, h2]; dsimp only
          simp only [hj0, true_or, one_ne_zero, false_or, ↓reduceIte]
          split_ifs <;> omega
        · intro i hia hib
          have h1 : (i : ℕ) ≠ 0 := fun h ↦ hia (Fin.ext (by omega))
          have h2 : (i : ℕ) ≠ 1 := fun h ↦ hib (Fin.ext h)
          have h0 : M (some i) (some j) = 0 := by
            dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
            simp only [Fin.ext_iff]; split_ifs <;> omega
          rw [h0, mul_zero]
      · by_cases hj2 : (j : ℕ) = n - 2
        · rw [sum_fin_eq_of_support_two (a := ⟨n - 3, by omega⟩) (b := j)
            (by simp only [ne_eq, Fin.ext_iff]; omega)]
          · have h0 : M none (some j) = 0 := by
              dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
            have h1 : M (some ⟨n - 3, by omega⟩) (some j) = -1 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            have h2 : M (some j) (some j) = 2 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]; simp
            rw [h0, h1, h2]; dsimp only; split_ifs <;> omega
          · intro i hia hib
            have h1 : (i : ℕ) ≠ n - 3 := fun h ↦ hia (Fin.ext h)
            have h2 : (i : ℕ) ≠ n - 2 := fun h ↦ hib (Fin.ext (by omega))
            have h0 : M (some i) (some j) = 0 := by
              dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
              simp only [Fin.ext_iff]; split_ifs <;> omega
            rw [h0, mul_zero]
        · by_cases hj1 : (j : ℕ) = n - 1
          · rw [sum_fin_eq_of_support_two (a := ⟨n - 3, by omega⟩) (b := j)
              (by simp only [ne_eq, Fin.ext_iff]; omega)]
            · have h0 : M none (some j) = 0 := by
                dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
              have h1 : M (some ⟨n - 3, by omega⟩) (some j) = -1 := by
                dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
                simp only [Fin.ext_iff]; split_ifs <;> omega
              have h2 : M (some j) (some j) = 2 := by
                dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]; simp
              rw [h0, h1, h2]; dsimp only; split_ifs <;> omega
            · intro i hia hib
              have h1 : (i : ℕ) ≠ n - 3 := fun h ↦ hia (Fin.ext h)
              have h2 : (i : ℕ) ≠ n - 1 := fun h ↦ hib (Fin.ext (by omega))
              have h0 : M (some i) (some j) = 0 := by
                dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
                simp only [Fin.ext_iff]; split_ifs <;> omega
              rw [h0, mul_zero]
          · by_cases hj3 : (j : ℕ) = n - 3
            · rw [sum_fin_eq_of_support_four (a := ⟨n - 4, by omega⟩) (b := j)
                (c := ⟨n - 2, by omega⟩) (d := ⟨n - 1, by omega⟩)
                (by simp only [ne_eq, Fin.ext_iff]; omega)
                (by simp only [ne_eq, Fin.ext_iff]; omega)
                (by simp only [ne_eq, Fin.ext_iff]; omega)
                (by simp only [ne_eq, Fin.ext_iff]; omega)
                (by simp only [ne_eq, Fin.ext_iff]; omega)
                (by simp only [ne_eq, Fin.ext_iff]; omega)]
              · have h0 : M none (some j) = if n = 4 then -1 else 0 := by
                  dsimp only [M, extendedCartanMatrix]; split_ifs <;> omega
                have h1 : M (some ⟨n - 4, by omega⟩) (some j) = -1 := by
                  dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
                  simp only [Fin.ext_iff]; split_ifs <;> omega
                have h2 : M (some j) (some j) = 2 := by
                  dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]; simp
                have h3 : M (some ⟨n - 2, by omega⟩) (some j) = -1 := by
                  dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
                  simp only [Fin.ext_iff]; split_ifs <;> omega
                have h4 : M (some ⟨n - 1, by omega⟩) (some j) = -1 := by
                  dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
                  simp only [Fin.ext_iff]; split_ifs <;> omega
                rw [h0, h1, h2, h3, h4]; dsimp only; split_ifs <;> omega
              · intro i hia hib hic hid
                have h1 : (i : ℕ) ≠ n - 4 := fun h ↦ hia (Fin.ext h)
                have h2 : (i : ℕ) ≠ n - 3 := fun h ↦ hib (Fin.ext (by omega))
                have h3 : (i : ℕ) ≠ n - 2 := fun h ↦ hic (Fin.ext h)
                have h4 : (i : ℕ) ≠ n - 1 := fun h ↦ hid (Fin.ext h)
                have h0 : M (some i) (some j) = 0 := by
                  dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
                  simp only [Fin.ext_iff]; split_ifs <;> omega
                rw [h0, mul_zero]
            · rw [sum_fin_eq_of_support_three (a := ⟨(j : ℕ) - 1, by omega⟩) (b := j)
                (c := ⟨(j : ℕ) + 1, by omega⟩)
                (by simp only [ne_eq, Fin.ext_iff]; omega)
                (by simp only [ne_eq, Fin.ext_iff]; omega)
                (by simp only [ne_eq, Fin.ext_iff]; omega)]
              · have hjlt : (j : ℕ) < n := j.isLt
                have h0 : M none (some j) = if (j : ℕ) = 1 then -1 else 0 := rfl
                have h1 : M (some ⟨(j : ℕ) - 1, by omega⟩) (some j) = -1 := by
                  dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
                  simp only [Fin.ext_iff]; split_ifs <;> omega
                have h2 : M (some j) (some j) = 2 := by
                  dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]; simp
                have h3 : M (some ⟨(j : ℕ) + 1, by omega⟩) (some j) = -1 := by
                  dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
                  simp only [Fin.ext_iff, true_and]; split_ifs <;> omega
                rw [h0, h1, h2, h3]; dsimp only
                simp only [hj0, hj2, hj1, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  false_or, or_false, ↓reduceIte]
                split_ifs <;> omega
              · intro i hia hib hic
                have h1 : (i : ℕ) ≠ (j : ℕ) - 1 := fun h ↦ hia (Fin.ext h)
                have h2 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hib (Fin.ext h)
                have h3 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hic (Fin.ext h)
                have h0 : M (some i) (some j) = 0 := by
                  dsimp only [M, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
                  simp only [Fin.ext_iff]; split_ifs <;> omega
                rw [h0, mul_zero]

/-! ### 4c. Borel--de Siebenthal centralizer factors and exact classification -/

/-- One step of the Borel--de Siebenthal algorithm: `child` is a valid irreducible factor of a
proper subdiagram of the untwisted affine (extended) Dynkin diagram of a valid `parent`, i.e.,
`child.cartanMatrix` embeds as a proper principal submatrix of `parent.extendedCartanMatrix`. -/
def IsOneStepCentralizerFactor (parent child : DynkinType) : Prop :=
  parent.Valid ∧ child.Valid ∧
    ∃ f : Fin child.rank ↪ Option (Fin parent.rank),
      (∃ x, x ∉ Set.range f) ∧
        ∀ i j, parent.extendedCartanMatrix (f i) (f j) = child.cartanMatrix i j

/-- **Borel--de Siebenthal / Springer centralizer admissibility**: `child` is an admissible simple
factor of a closed root subsystem (or centralizer / maximal-rank closed reductive subgroup) in
`parent` if `child` is obtained from `parent` by finitely many iterations of deleting a nonempty
set of nodes from the extended Dynkin diagram (`IsOneStepCentralizerFactor`). -/
def IsAdmissibleCentralizerFactor (parent child : DynkinType) : Prop :=
  Relation.ReflTransGen IsOneStepCentralizerFactor parent child

/-- Definitional unfolding of `TauCeti.DynkinType.IsAdmissibleCentralizerFactor`. -/
theorem isAdmissibleCentralizerFactor_def (parent child : DynkinType) :
    IsAdmissibleCentralizerFactor parent child =
      Relation.ReflTransGen IsOneStepCentralizerFactor parent child :=
  rfl

/-- Reflexivity of `IsAdmissibleCentralizerFactor`. -/
theorem IsAdmissibleCentralizerFactor.refl (t : DynkinType) :
    IsAdmissibleCentralizerFactor t t :=
  Relation.ReflTransGen.refl

/-- Transitivity of `IsAdmissibleCentralizerFactor`. -/
theorem IsAdmissibleCentralizerFactor.trans {t₁ t₂ t₃ : DynkinType}
    (h₁₂ : IsAdmissibleCentralizerFactor t₁ t₂)
    (h₂₃ : IsAdmissibleCentralizerFactor t₂ t₃) :
    IsAdmissibleCentralizerFactor t₁ t₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Single Borel--de Siebenthal step implies `IsAdmissibleCentralizerFactor`. -/
theorem IsOneStepCentralizerFactor.toAdmissible {parent child : DynkinType}
    (h : IsOneStepCentralizerFactor parent child) :
    IsAdmissibleCentralizerFactor parent child :=
  Relation.ReflTransGen.single h


end TauCeti.DynkinType
