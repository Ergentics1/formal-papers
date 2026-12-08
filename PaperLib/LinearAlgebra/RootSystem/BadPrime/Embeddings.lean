module

public import PaperLib.LinearAlgebra.RootSystem.BadPrime.AffineCartan
public import PaperLib.LinearAlgebra.RootSystem.BadPrime.BorelDeSiebenthal

/-!
# Explicit Borel--de Siebenthal Diagram Embeddings

This internal helper module constructs explicit proper subdiagram embeddings into untwisted
affine Cartan matrices for every pair in the Borel--de Siebenthal hierarchy, proving
`TauCeti.DynkinType.BorelDeSiebenthal.isAdmissibleCentralizerFactor_of_class`.
-/

@[expose] public section

namespace TauCeti.DynkinType.BorelDeSiebenthal

open TauCeti.DynkinType

private def extMatA (n : ℕ) : Option (Fin n) → Option (Fin n) → ℤ :=
  (A n).extendedCartanMatrix
private def extMatB (n : ℕ) : Option (Fin n) → Option (Fin n) → ℤ :=
  (B n).extendedCartanMatrix
private def extMatC (n : ℕ) : Option (Fin n) → Option (Fin n) → ℤ :=
  (C n).extendedCartanMatrix
private def extMatD (n : ℕ) : Option (Fin n) → Option (Fin n) → ℤ :=
  (D n).extendedCartanMatrix
private def extMatE6 : Option (Fin 6) → Option (Fin 6) → ℤ := E6.extendedCartanMatrix
private def extMatE7 : Option (Fin 7) → Option (Fin 7) → ℤ := E7.extendedCartanMatrix
private def extMatE8 : Option (Fin 8) → Option (Fin 8) → ℤ := E8.extendedCartanMatrix
private def extMatF4 : Option (Fin 4) → Option (Fin 4) → ℤ := F4.extendedCartanMatrix
private def extMatG2 : Option (Fin 2) → Option (Fin 2) → ℤ := G2.extendedCartanMatrix
private def cMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℤ := M i j

private lemma oneStep_A_A {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsOneStepCentralizerFactor (.A n) (.A m) := by
  let f : Fin m → Option (Fin n) := fun i ↦ some ⟨i.1, by omega⟩
  have hfinj : Function.Injective f := fun i j h ↦ by
    dsimp only [f] at h
    have := congrArg Fin.val (Option.some.inj h); exact Fin.ext this
  have hmiss : (none : Option (Fin n)) ∉ Set.range f := by rintro ⟨i, hi⟩; simp [f] at hi
  have hf : ∀ i j : Fin m, extMatA n (f i) (f j) = CartanMatrix.A m i j := fun i j ↦ by
    dsimp only [f, extMatA, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]
    simp only [Fin.ext_iff]
  exact ⟨valid_A.mpr (by omega), valid_A.mpr hm, ⟨f, hfinj⟩,
    ⟨(none : Option (Fin n)), hmiss⟩, fun i j ↦ by rw [cartanMatrix_A]; exact hf i j⟩

private lemma oneStep_B_A_of_lt {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    IsOneStepCentralizerFactor (.B n) (.A m) := by
  let f : Fin m → Option (Fin n) := fun i ↦ some ⟨i.1, by omega⟩
  have hfinj : Function.Injective f := fun i j h ↦ by
    dsimp only [f] at h
    have := congrArg Fin.val (Option.some.inj h); exact Fin.ext this
  have hmiss : (none : Option (Fin n)) ∉ Set.range f := by rintro ⟨i, hi⟩; simp [f] at hi
  have hf : ∀ i j : Fin m, extMatB n (f i) (f j) = CartanMatrix.A m i j := fun i j ↦ by
    dsimp only [f, extMatB, extendedCartanMatrix, CartanMatrix.B, CartanMatrix.A, Matrix.of_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  exact ⟨valid_B.mpr hn, valid_A.mpr hm, ⟨f, hfinj⟩, ⟨(none : Option (Fin n)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_A]; exact hf i j⟩

private lemma oneStep_B3_A3 : IsOneStepCentralizerFactor (.B 3) (.A 3) := by
  let f : Fin 3 → Option (Fin 3) := ![some 0, some 1, none]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (some (2 : Fin 3) : Option (Fin 3)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 3, extMatB 3 (f i) (f j) = cMat (CartanMatrix.A 3) i j := by
    dsimp only [f]; decide
  exact ⟨by simp, by simp, ⟨f, hfinj⟩, ⟨(some (2 : Fin 3) : Option (Fin 3)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_A]; exact hf i j⟩

private lemma oneStep_B_B {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IsOneStepCentralizerFactor (.B n) (.B m) := by
  let f : Fin m → Option (Fin n) := fun i ↦ some ⟨n - m + i.1, by omega⟩
  have hfinj : Function.Injective f := fun i j h ↦ by
    dsimp only [f] at h
    have := congrArg Fin.val (Option.some.inj h); dsimp at this; exact Fin.ext (by omega)
  have hmiss : (none : Option (Fin n)) ∉ Set.range f := by rintro ⟨i, hi⟩; simp [f] at hi
  have hf : ∀ i j : Fin m, extMatB n (f i) (f j) = CartanMatrix.B m i j := fun i j ↦ by
    dsimp only [f, extMatB, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  exact ⟨valid_B.mpr (by omega), valid_B.mpr hm, ⟨f, hfinj⟩,
    ⟨(none : Option (Fin n)), hmiss⟩, fun i j ↦ by rw [cartanMatrix_B]; exact hf i j⟩

private lemma oneStep_B_D {n m : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n) :
    IsOneStepCentralizerFactor (.B n) (.D m) := by
  let f : Fin m → Option (Fin n) := fun i ↦
    if (i : ℕ) < m - 2 then some ⟨m - 2 - (i : ℕ), by omega⟩
    else if (i : ℕ) = m - 2 then some ⟨0, by omega⟩
    else none
  have hfinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi1 : (i : ℕ) < m - 2 <;> by_cases hj1 : (j : ℕ) < m - 2
    · simp only [hi1, hj1, ↓reduceIte] at hij
      have := congrArg Fin.val (Option.some.inj hij); dsimp at this; exact Fin.ext (by omega)
    · simp only [hi1, hj1, ↓reduceIte] at hij
      by_cases hj2 : (j : ℕ) = m - 2
      · simp only [hj2, ↓reduceIte] at hij
        have := congrArg Fin.val (Option.some.inj hij); dsimp at this; omega
      · simp only [hj2, ↓reduceIte] at hij; exact absurd hij (by simp)
    · simp only [hi1, hj1, ↓reduceIte] at hij
      by_cases hi2 : (i : ℕ) = m - 2
      · simp only [hi2, ↓reduceIte] at hij
        have := congrArg Fin.val (Option.some.inj hij); dsimp at this; omega
      · simp only [hi2, ↓reduceIte] at hij; exact absurd hij (by simp)
    · simp only [hi1, hj1, ↓reduceIte] at hij
      by_cases hi2 : (i : ℕ) = m - 2 <;> by_cases hj2 : (j : ℕ) = m - 2
      · exact Fin.ext (by omega)
      · simp only [hi2, hj2, ↓reduceIte] at hij; exact absurd hij (by simp)
      · simp only [hi2, hj2, ↓reduceIte] at hij; exact absurd hij (by simp)
      · exact Fin.ext (by omega)
  have hmiss : (some ⟨n - 1, by omega⟩ : Option (Fin n)) ∉ Set.range f := by
    rintro ⟨i, hi⟩
    dsimp only [f] at hi
    split_ifs at hi
    · have := congrArg Fin.val (Option.some.inj hi); dsimp at this; omega
    · have := congrArg Fin.val (Option.some.inj hi); dsimp at this; omega
  have hf : ∀ i j : Fin m, extMatB n (f i) (f j) = CartanMatrix.D m i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      dsimp only [f]
      split_ifs <;>
        (dsimp only [extMatB, extendedCartanMatrix, CartanMatrix.B, CartanMatrix.D,
          Matrix.of_apply]; simp)
    · have hijv : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      by_cases hi1 : (i : ℕ) < m - 2 <;> by_cases hj1 : (j : ℕ) < m - 2
      · have hL : extMatB n (f i) (f j) =
            if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0 := by
          dsimp only [f]; simp only [hi1, hj1, ↓reduceIte]
          dsimp only [extMatB, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
          simp only [Fin.ext_iff]; split_ifs <;> omega
        have hR : CartanMatrix.D m i j =
            if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0 := by
          dsimp only [CartanMatrix.D, Matrix.of_apply]
          simp only [Fin.ext_iff]; split_ifs <;> omega
        rw [hL, hR]
      · have hR : CartanMatrix.D m i j = if (i : ℕ) = m - 3 then -1 else 0 := by
          dsimp only [CartanMatrix.D, Matrix.of_apply]
          simp only [Fin.ext_iff]; split_ifs <;> omega
        have hL : extMatB n (f i) (f j) = if (i : ℕ) = m - 3 then -1 else 0 := by
          dsimp only [f]; simp only [hi1, hj1, ↓reduceIte]
          by_cases hj2 : (j : ℕ) = m - 2
          · simp only [hj2, ↓reduceIte]
            dsimp only [extMatB, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
            simp only [Fin.ext_iff]; split_ifs <;> omega
          · simp only [hj2, ↓reduceIte]
            dsimp only [extMatB, extendedCartanMatrix]
            split_ifs <;> omega
        rw [hL, hR]
      · have hR : CartanMatrix.D m i j = if (j : ℕ) = m - 3 then -1 else 0 := by
          dsimp only [CartanMatrix.D, Matrix.of_apply]
          simp only [Fin.ext_iff]; split_ifs <;> omega
        have hL : extMatB n (f i) (f j) = if (j : ℕ) = m - 3 then -1 else 0 := by
          dsimp only [f]; simp only [hi1, hj1, ↓reduceIte]
          by_cases hi2 : (i : ℕ) = m - 2
          · simp only [hi2, ↓reduceIte]
            dsimp only [extMatB, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
            simp only [Fin.ext_iff]; split_ifs <;> omega
          · simp only [hi2, ↓reduceIte]
            dsimp only [extMatB, extendedCartanMatrix]
            split_ifs <;> omega
        rw [hL, hR]
      · have hR : CartanMatrix.D m i j = 0 := by
          dsimp only [CartanMatrix.D, Matrix.of_apply]
          simp only [Fin.ext_iff]; split_ifs <;> omega
        have hL : extMatB n (f i) (f j) = 0 := by
          dsimp only [f]; simp only [hi1, hj1, ↓reduceIte]
          by_cases hi2 : (i : ℕ) = m - 2 <;> by_cases hj2 : (j : ℕ) = m - 2
          · omega
          · simp only [hi2, hj2, ↓reduceIte]
            dsimp only [extMatB, extendedCartanMatrix]; simp
          · simp only [hi2, hj2, ↓reduceIte]
            dsimp only [extMatB, extendedCartanMatrix]; split_ifs <;> omega
          · omega
        rw [hL, hR]
  exact ⟨valid_B.mpr (by omega), valid_D.mpr hm, ⟨f, hfinj⟩,
    ⟨(some ⟨n - 1, by omega⟩ : Option (Fin n)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_D]; exact hf i j⟩

private lemma oneStep_C_A_of_lt {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    IsOneStepCentralizerFactor (.C n) (.A m) := by
  let f : Fin m → Option (Fin n) := fun i ↦ some ⟨i.1, by omega⟩
  have hfinj : Function.Injective f := fun i j h ↦ by
    dsimp only [f] at h
    have := congrArg Fin.val (Option.some.inj h); exact Fin.ext this
  have hmiss : (none : Option (Fin n)) ∉ Set.range f := by rintro ⟨i, hi⟩; simp [f] at hi
  have hf : ∀ i j : Fin m, extMatC n (f i) (f j) = CartanMatrix.A m i j := fun i j ↦ by
    dsimp only [f, extMatC, extendedCartanMatrix, CartanMatrix.C, CartanMatrix.A, Matrix.of_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  exact ⟨valid_C.mpr hn, valid_A.mpr hm, ⟨f, hfinj⟩, ⟨(none : Option (Fin n)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_A]; exact hf i j⟩

private lemma oneStep_C_B2 {n : ℕ} (hn : 3 ≤ n) :
    IsOneStepCentralizerFactor (.C n) (.B 2) := by
  let f : Fin 2 → Option (Fin n) := fun i ↦
    if (i : ℕ) = 0 then some ⟨n - 1, by omega⟩ else some ⟨n - 2, by omega⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · dsimp only [f] at hij; simp only [↓reduceIte, one_ne_zero] at hij
      have := congrArg Fin.val (Option.some.inj hij); dsimp at this; omega
    · dsimp only [f] at hij; simp only [↓reduceIte, one_ne_zero] at hij
      have := congrArg Fin.val (Option.some.inj hij); dsimp at this; omega
    · rfl
  have hmiss : (none : Option (Fin n)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 2, extMatC n (f i) (f j) = CartanMatrix.B 2 i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [f]
       simp only [↓reduceIte, one_ne_zero]
       dsimp only [extMatC, extendedCartanMatrix, CartanMatrix.C, CartanMatrix.B, Matrix.of_apply]
       simp only [Fin.ext_iff]
       split_ifs <;> omega)
  exact ⟨valid_C.mpr hn, by simp, ⟨f, hfinj⟩, ⟨(none : Option (Fin n)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_B]; exact hf i j⟩

private lemma oneStep_C_C {n m : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    IsOneStepCentralizerFactor (.C n) (.C m) := by
  let f : Fin m → Option (Fin n) := fun i ↦ some ⟨n - m + i.1, by omega⟩
  have hfinj : Function.Injective f := fun i j h ↦ by
    dsimp only [f] at h
    have := congrArg Fin.val (Option.some.inj h); dsimp at this; exact Fin.ext (by omega)
  have hmiss : (none : Option (Fin n)) ∉ Set.range f := by rintro ⟨i, hi⟩; simp [f] at hi
  have hf : ∀ i j : Fin m, extMatC n (f i) (f j) = CartanMatrix.C m i j := fun i j ↦ by
    dsimp only [f, extMatC, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  exact ⟨valid_C.mpr (by omega), valid_C.mpr hm, ⟨f, hfinj⟩,
    ⟨(none : Option (Fin n)), hmiss⟩, fun i j ↦ by rw [cartanMatrix_C]; exact hf i j⟩

private lemma oneStep_D_A_of_lt {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    IsOneStepCentralizerFactor (.D n) (.A m) := by
  let f : Fin m → Option (Fin n) := fun i ↦ some ⟨i.1, by omega⟩
  have hfinj : Function.Injective f := fun i j h ↦ by
    dsimp only [f] at h
    have := congrArg Fin.val (Option.some.inj h); exact Fin.ext this
  have hmiss : (none : Option (Fin n)) ∉ Set.range f := by rintro ⟨i, hi⟩; simp [f] at hi
  have hf : ∀ i j : Fin m, extMatD n (f i) (f j) = CartanMatrix.A m i j := fun i j ↦ by
    dsimp only [f, extMatD, extendedCartanMatrix, CartanMatrix.D, CartanMatrix.A, Matrix.of_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  exact ⟨valid_D.mpr hn, valid_A.mpr hm, ⟨f, hfinj⟩, ⟨(none : Option (Fin n)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_A]; exact hf i j⟩

private lemma oneStep_D_D {n m : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n) :
    IsOneStepCentralizerFactor (.D n) (.D m) := by
  let f : Fin m → Option (Fin n) := fun i ↦ some ⟨n - m + i.1, by omega⟩
  have hfinj : Function.Injective f := fun i j h ↦ by
    dsimp only [f] at h
    have := congrArg Fin.val (Option.some.inj h); dsimp at this; exact Fin.ext (by omega)
  have hmiss : (none : Option (Fin n)) ∉ Set.range f := by rintro ⟨i, hi⟩; simp [f] at hi
  have hf : ∀ i j : Fin m, extMatD n (f i) (f j) = CartanMatrix.D m i j := fun i j ↦ by
    dsimp only [f, extMatD, extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  exact ⟨valid_D.mpr (by omega), valid_D.mpr hm, ⟨f, hfinj⟩,
    ⟨(none : Option (Fin n)), hmiss⟩, fun i j ↦ by rw [cartanMatrix_D]; exact hf i j⟩

private lemma oneStep_E6_D5 : IsOneStepCentralizerFactor .E6 (.D 5) := by
  let f : Fin 5 → Option (Fin 6) := ![some 5, some 4, some 3, some 2, some 1]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (none : Option (Fin 6)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 5, extMatE6 (f i) (f j) = cMat (CartanMatrix.D 5) i j := by
    dsimp only [f]; decide
  exact ⟨valid_E6, by simp, ⟨f, hfinj⟩, ⟨(none : Option (Fin 6)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_D]; exact hf i j⟩

private lemma oneStep_E6_A5 : IsOneStepCentralizerFactor .E6 (.A 5) := by
  let f : Fin 5 → Option (Fin 6) := ![some 0, some 2, some 3, some 4, some 5]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (none : Option (Fin 6)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 5, extMatE6 (f i) (f j) = cMat (CartanMatrix.A 5) i j := by
    dsimp only [f]; decide
  exact ⟨valid_E6, by simp, ⟨f, hfinj⟩, ⟨(none : Option (Fin 6)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_A]; exact hf i j⟩

private lemma oneStep_E7_E6 : IsOneStepCentralizerFactor .E7 .E6 := by
  let f : Fin 6 → Option (Fin 7) := ![some 0, some 1, some 2, some 3, some 4, some 5]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (none : Option (Fin 7)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 6, extMatE7 (f i) (f j) = cMat (CartanMatrix.E 6) i j := by
    dsimp only [f]; decide
  exact ⟨valid_E7, valid_E6, ⟨f, hfinj⟩, ⟨(none : Option (Fin 7)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_E6]; exact hf i j⟩

private lemma oneStep_E7_D6 : IsOneStepCentralizerFactor .E7 (.D 6) := by
  let f : Fin 6 → Option (Fin 7) := ![some 6, some 5, some 4, some 3, some 2, some 1]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (none : Option (Fin 7)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 6, extMatE7 (f i) (f j) = cMat (CartanMatrix.D 6) i j := by
    dsimp only [f]; decide
  exact ⟨valid_E7, by simp, ⟨f, hfinj⟩, ⟨(none : Option (Fin 7)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_D]; exact hf i j⟩

private lemma oneStep_E7_A7 : IsOneStepCentralizerFactor .E7 (.A 7) := by
  let f : Fin 7 → Option (Fin 7) := ![none, some 0, some 2, some 3, some 4, some 5, some 6]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (some (1 : Fin 7) : Option (Fin 7)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 7, extMatE7 (f i) (f j) = cMat (CartanMatrix.A 7) i j := by
    dsimp only [f]; decide
  exact ⟨valid_E7, by simp, ⟨f, hfinj⟩, ⟨(some (1 : Fin 7) : Option (Fin 7)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_A]; exact hf i j⟩

private lemma oneStep_E8_E7 : IsOneStepCentralizerFactor .E8 .E7 := by
  let f : Fin 7 → Option (Fin 8) := ![some 0, some 1, some 2, some 3, some 4, some 5, some 6]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (none : Option (Fin 8)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 7, extMatE8 (f i) (f j) = cMat (CartanMatrix.E 7) i j := by
    dsimp only [f]; decide
  exact ⟨valid_E8, valid_E7, ⟨f, hfinj⟩, ⟨(none : Option (Fin 8)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_E7]; exact hf i j⟩

private lemma oneStep_E8_D8 : IsOneStepCentralizerFactor .E8 (.D 8) := by
  let f : Fin 8 → Option (Fin 8) :=
    ![none, some 7, some 6, some 5, some 4, some 3, some 2, some 1]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (some (0 : Fin 8) : Option (Fin 8)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 8, extMatE8 (f i) (f j) = cMat (CartanMatrix.D 8) i j := by
    dsimp only [f]; decide
  exact ⟨valid_E8, by simp, ⟨f, hfinj⟩, ⟨(some (0 : Fin 8) : Option (Fin 8)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_D]; exact hf i j⟩

private lemma oneStep_E8_A8 : IsOneStepCentralizerFactor .E8 (.A 8) := by
  let f : Fin 8 → Option (Fin 8) :=
    ![some 0, some 2, some 3, some 4, some 5, some 6, some 7, none]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (some (1 : Fin 8) : Option (Fin 8)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 8, extMatE8 (f i) (f j) = cMat (CartanMatrix.A 8) i j := by
    dsimp only [f]; decide
  exact ⟨valid_E8, by simp, ⟨f, hfinj⟩, ⟨(some (1 : Fin 8) : Option (Fin 8)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_A]; exact hf i j⟩

private lemma oneStep_F4_B4 : IsOneStepCentralizerFactor .F4 (.B 4) := by
  let f : Fin 4 → Option (Fin 4) := ![none, some 0, some 1, some 2]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (some (3 : Fin 4) : Option (Fin 4)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 4, extMatF4 (f i) (f j) = cMat (CartanMatrix.B 4) i j := by
    dsimp only [f]; decide
  exact ⟨valid_F4, by simp, ⟨f, hfinj⟩, ⟨(some (3 : Fin 4) : Option (Fin 4)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_B]; exact hf i j⟩

private lemma oneStep_F4_C3 : IsOneStepCentralizerFactor .F4 (.C 3) := by
  let f : Fin 3 → Option (Fin 4) := ![some 3, some 2, some 1]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (none : Option (Fin 4)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 3, extMatF4 (f i) (f j) = cMat (CartanMatrix.C 3) i j := by
    dsimp only [f]; decide
  exact ⟨valid_F4, by simp, ⟨f, hfinj⟩, ⟨(none : Option (Fin 4)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_C]; exact hf i j⟩

private lemma oneStep_G2_A2 : IsOneStepCentralizerFactor .G2 (.A 2) := by
  let f : Fin 2 → Option (Fin 2) := ![none, some 1]
  have hfinj : Function.Injective f := by dsimp only [f]; decide
  have hmiss : (some (0 : Fin 2) : Option (Fin 2)) ∉ Set.range f := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi
  have hf : ∀ i j : Fin 2, extMatG2 (f i) (f j) = cMat (CartanMatrix.A 2) i j := by
    dsimp only [f]; decide
  exact ⟨valid_G2, by simp, ⟨f, hfinj⟩, ⟨(some (0 : Fin 2) : Option (Fin 2)), hmiss⟩,
    fun i j ↦ by rw [cartanMatrix_A]; exact hf i j⟩


/-- Every pair in the explicit Borel--de Siebenthal hierarchy
`IsBorelDeSiebenthalClass` is realized by finitely many Borel--de Siebenthal steps. -/
theorem isAdmissibleCentralizerFactor_of_class {parent child : DynkinType}
    (h : IsBorelDeSiebenthalClass parent child) :
    IsAdmissibleCentralizerFactor parent child := by
  rcases h with rfl | ⟨hpv, hcv, hrel⟩
  · exact .refl _
  · cases parent with
    | A n =>
      cases child with
      | A m => exact (oneStep_A_A (valid_A.mp hcv) hrel).toAdmissible
      | _ => exact hrel.elim
    | B n =>
      have hn := valid_B.mp hpv
      cases child with
      | A m =>
        rcases hrel with hlt | ⟨rfl, rfl⟩
        · exact (oneStep_B_A_of_lt hn (valid_A.mp hcv) hlt).toAdmissible
        · exact oneStep_B3_A3.toAdmissible
      | B m => exact (oneStep_B_B (valid_B.mp hcv) hrel).toAdmissible
      | D m => exact (oneStep_B_D (valid_D.mp hcv) hrel).toAdmissible
      | _ => exact hrel.elim
    | C n =>
      have hn := valid_C.mp hpv
      cases child with
      | A m => exact (oneStep_C_A_of_lt hn (valid_A.mp hcv) hrel).toAdmissible
      | B m =>
        subst hrel
        exact (oneStep_C_B2 hn).toAdmissible
      | C m => exact (oneStep_C_C (valid_C.mp hcv) hrel).toAdmissible
      | _ => exact hrel.elim
    | D n =>
      have hn := valid_D.mp hpv
      cases child with
      | A m => exact (oneStep_D_A_of_lt hn (valid_A.mp hcv) hrel).toAdmissible
      | D m => exact (oneStep_D_D (valid_D.mp hcv) hrel).toAdmissible
      | _ => exact hrel.elim
    | E6 =>
      cases child with
      | A m =>
        exact oneStep_E6_A5.toAdmissible.trans (oneStep_A_A (valid_A.mp hcv) hrel).toAdmissible
      | D m =>
        exact oneStep_E6_D5.toAdmissible.trans (oneStep_D_D (valid_D.mp hcv) hrel).toAdmissible
      | E6 => exact .refl _
      | _ => exact hrel.elim
    | E7 =>
      cases child with
      | A m =>
        exact oneStep_E7_A7.toAdmissible.trans (oneStep_A_A (valid_A.mp hcv) hrel).toAdmissible
      | D m =>
        exact oneStep_E7_D6.toAdmissible.trans (oneStep_D_D (valid_D.mp hcv) hrel).toAdmissible
      | E6 => exact oneStep_E7_E6.toAdmissible
      | E7 => exact .refl _
      | _ => exact hrel.elim
    | E8 =>
      cases child with
      | A m =>
        exact oneStep_E8_A8.toAdmissible.trans (oneStep_A_A (valid_A.mp hcv) hrel).toAdmissible
      | D m =>
        exact oneStep_E8_D8.toAdmissible.trans (oneStep_D_D (valid_D.mp hcv) hrel).toAdmissible
      | E6 => exact oneStep_E8_E7.toAdmissible.trans oneStep_E7_E6.toAdmissible
      | E7 => exact oneStep_E8_E7.toAdmissible
      | E8 => exact .refl _
      | _ => exact hrel.elim
    | F4 =>
      cases child with
      | A m =>
        exact oneStep_F4_B4.toAdmissible.trans
          (oneStep_B_A_of_lt (by decide) (valid_A.mp hcv) (by omega)).toAdmissible
      | B m =>
        exact oneStep_F4_B4.toAdmissible.trans (oneStep_B_B (valid_B.mp hcv) hrel).toAdmissible
      | C m =>
        subst hrel
        exact oneStep_F4_C3.toAdmissible
      | D m =>
        subst hrel
        exact oneStep_F4_B4.toAdmissible.trans (oneStep_B_D (by decide) (by decide)).toAdmissible
      | F4 => exact .refl _
      | _ => exact hrel.elim
    | G2 =>
      cases child with
      | A m =>
        exact oneStep_G2_A2.toAdmissible.trans (oneStep_A_A (valid_A.mp hcv) hrel).toAdmissible
      | G2 => exact .refl _
      | _ => exact hrel.elim


end TauCeti.DynkinType.BorelDeSiebenthal
