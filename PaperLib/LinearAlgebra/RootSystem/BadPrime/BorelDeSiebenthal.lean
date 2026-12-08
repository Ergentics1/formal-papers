module

public import PaperLib.LinearAlgebra.RootSystem.BadPrime.AffineCartan

/-!
# Borel--de Siebenthal Obstructions and Forward Classification

This internal helper module proves the necessary conditions for one-step Borel--de Siebenthal
embeddings `IsOneStepCentralizerFactor parent child`, culminating in
`TauCeti.DynkinType.BorelDeSiebenthal.isBorelDeSiebenthalClass_of_oneStep` and
`TauCeti.DynkinType.BorelDeSiebenthal.isBorelDeSiebenthalClass_trans`.
-/

@[expose] public section

namespace TauCeti.DynkinType.BorelDeSiebenthal

open TauCeti.DynkinType

/-! #### Private matrix invariants for the Borel--de Siebenthal classification -/

private def matDeg {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (u : α) : ℕ :=
  (Finset.univ.filter fun v ↦ v ≠ u ∧ M u v ≠ 0).card

private lemma matDeg_le_of_embed {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {M : Matrix α α ℤ} {N : Matrix β β ℤ} (f : α ↪ β)
    (hf : ∀ i j, N (f i) (f j) = M i j) (i : α) :
    matDeg M i ≤ matDeg N (f i) := by
  unfold matDeg
  rw [← Finset.card_image_of_injective _ f.injective]
  refine Finset.card_le_card fun v hv ↦ ?_
  rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
  rcases Finset.mem_filter.mp hj with ⟨_, hji, hne⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective.ne hji, by rw [hf]; exact hne⟩

private def matDegTwoNeighbors {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℤ)
    (u : α) : ℕ :=
  (Finset.univ.filter fun v ↦ v ≠ u ∧ M u v ≠ 0 ∧ 2 ≤ matDeg M v).card

private lemma matDegTwoNeighbors_le_of_embed {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α]
    [DecidableEq β] {M : Matrix α α ℤ} {N : Matrix β β ℤ} (f : α ↪ β)
    (hf : ∀ i j, N (f i) (f j) = M i j) (i : α) :
    matDegTwoNeighbors M i ≤ matDegTwoNeighbors N (f i) := by
  unfold matDegTwoNeighbors
  rw [← Finset.card_image_of_injective _ f.injective]
  refine Finset.card_le_card fun v hv ↦ ?_
  rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
  rcases Finset.mem_filter.mp hj with ⟨_, hji, hne, hdeg⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, f.injective.ne hji, by rw [hf]; exact hne,
      hdeg.trans (matDeg_le_of_embed f hf j)⟩

private lemma matDeg_le_of_subset {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℤ}
    {u : α} {s : Finset α} (hs : ∀ v, v ≠ u → M u v ≠ 0 → v ∈ s) :
    matDeg M u ≤ s.card :=
  Finset.card_le_card fun v hv ↦ by
    rcases Finset.mem_filter.mp hv with ⟨_, hvu, hnz⟩
    exact hs v hvu hnz

private lemma card_le_matDeg_of_subset {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℤ}
    {u : α} {s : Finset α} (hs : ∀ v ∈ s, v ≠ u ∧ M u v ≠ 0) :
    s.card ≤ matDeg M u :=
  Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs v hv⟩

private lemma matDegTwoNeighbors_le_of_subset {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℤ} {u : α} {s : Finset α}
    (hs : ∀ v, v ≠ u → M u v ≠ 0 → 2 ≤ matDeg M v → v ∈ s) :
    matDegTwoNeighbors M u ≤ s.card :=
  Finset.card_le_card fun v hv ↦ by
    rcases Finset.mem_filter.mp hv with ⟨_, hvu, hnz, hdeg⟩
    exact hs v hvu hnz hdeg

/-- Every one-step Borel--de Siebenthal centralizer factor satisfies
`child.rank ≤ parent.rank`. -/
theorem rank_le_of_oneStep {parent child : DynkinType}
    (h : IsOneStepCentralizerFactor parent child) : child.rank ≤ parent.rank := by
  rcases h with ⟨_, _, f, ⟨x, hx⟩, _⟩
  have hsub : Finset.univ.image f ⊆ Finset.univ.erase x := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hx ⟨i, heq⟩, Finset.mem_univ _⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_option,
    Fintype.card_fin] at hcard
  omega

private lemma extendedCartanMatrix_ne_neg_three {t : DynkinType} (ht : t ≠ .G2)
    (u v : Option (Fin t.rank)) : t.extendedCartanMatrix u v ≠ -3 := by
  rcases u with _ | i <;> rcases v with _ | j
  · rw [extendedCartanMatrix_apply_same]; omega
  · cases t with
    | G2 => exact absurd rfl ht
    | _ => dsimp only [extendedCartanMatrix]; split_ifs <;> omega
  · cases t with
    | G2 => exact absurd rfl ht
    | _ => dsimp only [extendedCartanMatrix]; split_ifs <;> omega
  · cases t with
    | G2 => exact absurd rfl ht
    | A n =>
      dsimp only [rank] at i j
      dsimp only [extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply]; split_ifs <;> omega
    | B n =>
      dsimp only [rank] at i j
      dsimp only [extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]; split_ifs <;> omega
    | C n =>
      dsimp only [rank] at i j
      dsimp only [extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply]; split_ifs <;> omega
    | D n =>
      dsimp only [rank] at i j
      dsimp only [extendedCartanMatrix, CartanMatrix.D, Matrix.of_apply]; split_ifs <;> omega
    | E6 => fin_cases i <;> fin_cases j <;> decide
    | E7 => fin_cases i <;> fin_cases j <;> decide
    | E8 => fin_cases i <;> fin_cases j <;> decide
    | F4 => fin_cases i <;> fin_cases j <;> decide

private lemma not_oneStep_G2_of_ne {parent : DynkinType} (hp : parent ≠ .G2) :
    ¬ IsOneStepCentralizerFactor parent .G2 := by
  rintro ⟨_, _, f, _, hf⟩
  have h := hf (1 : Fin 2) (0 : Fin 2)
  have hg : G2.cartanMatrix (1 : Fin 2) (0 : Fin 2) = -3 := by
    simp only [cartanMatrix_G2]; decide
  rw [hg] at h
  exact extendedCartanMatrix_ne_neg_three hp (f (1 : Fin 2)) (f (0 : Fin 2)) h

/-- Every one-step Borel--de Siebenthal centralizer factor of a simply-laced parent is
simply laced. -/
theorem isSimplyLaced_of_oneStep {parent child : DynkinType}
    (h : IsOneStepCentralizerFactor parent child) (hsl : parent.IsSimplyLaced) :
    child.IsSimplyLaced := by
  rcases h with ⟨hpv, hcv, f, hx, hf⟩
  have hrank : child.rank ≤ parent.rank := rank_le_of_oneStep ⟨hpv, hcv, f, hx, hf⟩
  by_cases hA1 : parent = .A 1
  · subst hA1
    cases child with
    | A _ => exact isSimplyLaced_A _
    | B n => have := valid_B.mp hcv; simp only [rank_B, rank_A] at hrank; omega
    | C n => have := valid_C.mp hcv; simp only [rank_C, rank_A] at hrank; omega
    | D _ => exact isSimplyLaced_D _
    | E6 | E7 | E8 => simp
    | F4 | G2 => simp only [rank_F4, rank_G2, rank_A] at hrank; omega
  · rw [← isSimplyLaced_cartanMatrix_iff_of_valid hcv]
    intro i j hij
    rw [← hf i j]
    have hfij : f i ≠ f j := f.injective.ne hij
    cases parent with
    | B _ | C _ | F4 | G2 => exact absurd hsl (by simp)
    | A n =>
      have hn2 : 2 ≤ n := by
        have := valid_A.mp hpv
        have : n ≠ 1 := fun h1 ↦ hA1 (by rw [h1])
        omega
      rcases hfi : f i with _ | a <;> rcases hfj : f j with _ | b
      · exact absurd (hfi.trans hfj.symm) hfij
      · dsimp only [extendedCartanMatrix]; split_ifs <;> omega
      · dsimp only [extendedCartanMatrix]; split_ifs <;> omega
      · have hab : a ≠ b := fun h ↦ hfij (by rw [hfi, hfj, h])
        exact CartanMatrix.isSimplyLaced_A n hab
    | D n =>
      rcases hfi : f i with _ | a <;> rcases hfj : f j with _ | b
      · exact absurd (hfi.trans hfj.symm) hfij
      · dsimp only [extendedCartanMatrix]; split_ifs <;> omega
      · dsimp only [extendedCartanMatrix]; split_ifs <;> omega
      · have hab : a ≠ b := fun h ↦ hfij (by rw [hfi, hfj, h])
        exact CartanMatrix.isSimplyLaced_D n hab
    | E6 =>
      rcases hfi : f i with _ | a <;> rcases hfj : f j with _ | b
      · exact absurd (hfi.trans hfj.symm) hfij
      · fin_cases b <;> decide
      · fin_cases a <;> decide
      · have hab : a ≠ b := fun h ↦ hfij (by rw [hfi, hfj, h])
        exact CartanMatrix.isSimplyLaced_E 6 hab
    | E7 =>
      rcases hfi : f i with _ | a <;> rcases hfj : f j with _ | b
      · exact absurd (hfi.trans hfj.symm) hfij
      · fin_cases b <;> decide
      · fin_cases a <;> decide
      · have hab : a ≠ b := fun h ↦ hfij (by rw [hfi, hfj, h])
        exact CartanMatrix.isSimplyLaced_E 7 hab
    | E8 =>
      rcases hfi : f i with _ | a <;> rcases hfj : f j with _ | b
      · exact absurd (hfi.trans hfj.symm) hfij
      · fin_cases b <;> decide
      · fin_cases a <;> decide
      · have hab : a ≠ b := fun h ↦ hfij (by rw [hfi, hfj, h])
        exact CartanMatrix.isSimplyLaced_E 8 hab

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

private lemma cartanMatrix_B_ne_zero {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    (hnz : CartanMatrix.B n i j ≠ 0) :
    (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by
  dsimp only [CartanMatrix.B, Matrix.of_apply] at hnz
  split_ifs at hnz <;> simp_all

private lemma cartanMatrix_C_ne_zero {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    (hnz : CartanMatrix.C n i j ≠ 0) :
    (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by
  dsimp only [CartanMatrix.C, Matrix.of_apply] at hnz
  split_ifs at hnz <;> simp_all

private lemma cartanMatrix_D_ne_zero {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    (hnz : CartanMatrix.D n i j ≠ 0) :
    ((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) + 1 < n) ∨
      ((j : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) + 1 < n) ∨
      ((i : ℕ) + 3 = n ∧ ((j : ℕ) + 2 = n ∨ (j : ℕ) + 1 = n)) ∨
      ((j : ℕ) + 3 = n ∧ ((i : ℕ) + 2 = n ∨ (i : ℕ) + 1 = n)) := by
  dsimp only [CartanMatrix.D, Matrix.of_apply] at hnz
  split_ifs at hnz <;> simp_all <;> omega

private lemma matDeg_A_le_two (n : ℕ) (i : Fin n) : matDeg (CartanMatrix.A n) i ≤ 2 := by
  refine (matDeg_le_of_subset
    (s := ({⟨(i : ℕ) - 1, by omega⟩, ⟨min ((i : ℕ) + 1) (n - 1), by omega⟩} :
      Finset (Fin n))) ?_).trans Finset.card_le_two
  intro j hji hne
  have hval : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by
    dsimp only [CartanMatrix.A, Matrix.of_apply] at hne
    split_ifs at hne with h1 h2
    · exact absurd h1.symm hji
    · exact h2
    · exact absurd rfl hne
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hval with h | h
  · exact Or.inr (Fin.ext (by dsimp; omega))
  · exact Or.inl (Fin.ext (by dsimp; omega))

private lemma matDeg_A_interior_eq_two {n : ℕ} (i : Fin n) (h0 : 0 < (i : ℕ))
    (h1 : (i : ℕ) + 1 < n) : 2 ≤ matDeg (CartanMatrix.A n) i := by
  let a : Fin n := ⟨(i : ℕ) - 1, by omega⟩
  let b : Fin n := ⟨(i : ℕ) + 1, by omega⟩
  have hab : a ≠ b := by simp only [ne_eq, Fin.ext_iff, a, b]; omega
  calc 2 = ({a, b} : Finset (Fin n)).card := (Finset.card_pair hab).symm
    _ ≤ matDeg (CartanMatrix.A n) i := card_le_matDeg_of_subset fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · refine ⟨by simp [Fin.ext_iff, a]; omega, ?_⟩
        dsimp only [CartanMatrix.A, Matrix.of_apply, a]
        simp only [Fin.ext_iff]; split_ifs <;> omega
      · refine ⟨by simp [Fin.ext_iff, b], ?_⟩
        dsimp only [CartanMatrix.A, Matrix.of_apply, b]
        simp only [Fin.ext_iff, true_or, ↓reduceIte]; split_ifs <;> omega

private lemma matDeg_D_branch_ge_three {m : ℕ} (hm : 4 ≤ m) :
    3 ≤ matDeg (CartanMatrix.D m) ⟨m - 3, by omega⟩ := by
  let u : Fin m := ⟨m - 3, by omega⟩
  let a : Fin m := ⟨m - 4, by omega⟩
  let b : Fin m := ⟨m - 2, by omega⟩
  let c : Fin m := ⟨m - 1, by omega⟩
  have hab : a ≠ b := by simp [Fin.ext_iff, a, b]; omega
  have hac : a ≠ c := by simp [Fin.ext_iff, a, c]; omega
  have hbc : b ≠ c := by simp [Fin.ext_iff, b, c]; omega
  have hcard : ({a, b, c} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩),
      Finset.card_pair hbc]
  calc 3 = ({a, b, c} : Finset (Fin m)).card := hcard.symm
    _ ≤ matDeg (CartanMatrix.D m) u := card_le_matDeg_of_subset fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · refine ⟨by simp [Fin.ext_iff, a, u]; omega, ?_⟩
        dsimp only [CartanMatrix.D, Matrix.of_apply, u, a]
        simp only [Fin.ext_iff]; split_ifs <;> omega
      · refine ⟨by simp [Fin.ext_iff, b, u]; omega, ?_⟩
        dsimp only [CartanMatrix.D, Matrix.of_apply, u, b]
        simp only [Fin.ext_iff]; split_ifs <;> omega
      · refine ⟨by simp [Fin.ext_iff, c, u]; omega, ?_⟩
        dsimp only [CartanMatrix.D, Matrix.of_apply, u, c]
        simp only [Fin.ext_iff]; split_ifs <;> omega

private lemma matDeg_extA_le_two {n : ℕ} (hn : 2 ≤ n) (u : Option (Fin n)) :
    matDeg (extMatA n) u ≤ 2 := by
  rcases u with _ | i
  · refine (matDeg_le_of_subset
      (s := ({some ⟨0, by omega⟩, some ⟨n - 1, by omega⟩} :
        Finset (Option (Fin n)))) ?_).trans Finset.card_le_two
    intro v hne0 hnz
    rcases v with _ | j
    · exact absurd rfl hne0
    · dsimp only [extMatA, extendedCartanMatrix] at hnz
      split_ifs at hnz with h1 h2
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h2 with h | h
        · exact Or.inl (congrArg some (Fin.ext h))
        · exact Or.inr (congrArg some (Fin.ext h))
      · exact absurd rfl hnz
  · by_cases hi0 : (i : ℕ) = 0
    · refine (matDeg_le_of_subset
        (s := ({none, some ⟨1, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
        Finset.card_le_two
      intro v hne hnz
      rcases v with _ | j
      · exact Finset.mem_insert_self _ _
      · dsimp only [extMatA, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply] at hnz
        split_ifs at hnz with h1 h2
        · exact absurd (congrArg some h1.symm) hne
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg some
            (Fin.ext (by dsimp; omega))))
        · exact absurd rfl hnz
    · by_cases hin : (i : ℕ) = n - 1
      · refine (matDeg_le_of_subset
          (s := ({none, some ⟨n - 2, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
          Finset.card_le_two
        intro v hne hnz
        rcases v with _ | j
        · exact Finset.mem_insert_self _ _
        · dsimp only [extMatA, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply] at hnz
          split_ifs at hnz with h1 h2
          · exact absurd (congrArg some h1.symm) hne
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg some
              (Fin.ext (by dsimp; omega))))
          · exact absurd rfl hnz
      · refine (matDeg_le_of_subset
          (s := ({some ⟨(i : ℕ) - 1, by omega⟩, some ⟨(i : ℕ) + 1, by omega⟩} :
            Finset (Option (Fin n)))) ?_).trans Finset.card_le_two
        intro v hne hnz
        rcases v with _ | j
        · dsimp only [extMatA, extendedCartanMatrix] at hnz
          split_ifs at hnz <;> omega
        · dsimp only [extMatA, extendedCartanMatrix, CartanMatrix.A, Matrix.of_apply] at hnz
          split_ifs at hnz with h1 h2
          · exact absurd (congrArg some h1.symm) hne
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases h2 with h | h
            · exact Or.inr (congrArg some (Fin.ext (by dsimp; omega)))
            · exact Or.inl (congrArg some (Fin.ext (by dsimp; omega)))
          · exact absurd rfl hnz

private lemma matDeg_extC_le_two {n : ℕ} (hn : 3 ≤ n) (u : Option (Fin n)) :
    matDeg (extMatC n) u ≤ 2 := by
  rcases u with _ | i
  · refine (matDeg_le_of_subset
      (s := ({some ⟨0, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton]; omega)
    intro v hne0 hnz
    rcases v with _ | j
    · exact absurd rfl hne0
    · dsimp only [extMatC, extendedCartanMatrix] at hnz
      split_ifs at hnz with h1
      · exact Finset.mem_singleton.mpr (congrArg some (Fin.ext h1))
      · exact absurd rfl hnz
  · by_cases hi0 : (i : ℕ) = 0
    · refine (matDeg_le_of_subset
        (s := ({none, some ⟨1, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
        Finset.card_le_two
      intro v hne hnz
      rcases v with _ | j
      · exact Finset.mem_insert_self _ _
      · have hval := cartanMatrix_C_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg some
          (Fin.ext (by dsimp; omega))))
    · refine (matDeg_le_of_subset
        (s := ({some ⟨(i : ℕ) - 1, by omega⟩,
          some ⟨min ((i : ℕ) + 1) (n - 1), by omega⟩} :
          Finset (Option (Fin n)))) ?_).trans Finset.card_le_two
      intro v hne hnz
      rcases v with _ | j
      · dsimp only [extMatC, extendedCartanMatrix] at hnz
        split_ifs at hnz <;> omega
      · have hval := cartanMatrix_C_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hval with h | h
        · exact Or.inr (congrArg some (Fin.ext (by dsimp; omega)))
        · exact Or.inl (congrArg some (Fin.ext (by dsimp; omega)))

private lemma matDeg_extC_eq_one_of_neg_two {n : ℕ} (hn : 3 ≤ n) {u v : Option (Fin n)}
    (huv : extMatC n u v = -2) :
    matDeg (extMatC n) u ≤ 1 := by
  rcases u with _ | i
  · refine (matDeg_le_of_subset
      (s := ({some ⟨0, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton])
    intro w hne0 hnz
    rcases w with _ | j
    · exact absurd rfl hne0
    · dsimp only [extMatC, extendedCartanMatrix] at hnz
      split_ifs at hnz with h1
      · exact Finset.mem_singleton.mpr (congrArg some (Fin.ext h1))
      · exact absurd rfl hnz
  · have hin : (i : ℕ) = n - 1 := by
      rcases v with _ | j
      · dsimp only [extMatC, extendedCartanMatrix] at huv
        split_ifs at huv; omega
      · dsimp only [extMatC, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply] at huv
        split_ifs at huv <;> omega
    refine (matDeg_le_of_subset
      (s := ({some ⟨n - 2, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton])
    intro w hne hnz
    rcases w with _ | j
    · dsimp only [extMatC, extendedCartanMatrix] at hnz
      split_ifs at hnz <;> omega
    · have hval := cartanMatrix_C_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
      exact Finset.mem_singleton.mpr (congrArg some (Fin.ext (by dsimp; omega)))

private lemma matDeg_extB_eq_one_of_neg_two {n : ℕ} (hn : 3 ≤ n) {u v : Option (Fin n)}
    (huv : extMatB n u v = -2) :
    matDeg (extMatB n) v ≤ 1 := by
  rcases v with _ | j
  · rcases u with _ | i
    · dsimp only [extMatB, extendedCartanMatrix] at huv; omega
    · dsimp only [extMatB, extendedCartanMatrix] at huv; split_ifs at huv; omega
  · have hjn : (j : ℕ) = n - 1 := by
      rcases u with _ | i
      · dsimp only [extMatB, extendedCartanMatrix] at huv
        split_ifs at huv <;> omega
      · dsimp only [extMatB, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply] at huv
        split_ifs at huv <;> omega
    refine (matDeg_le_of_subset
      (s := ({some ⟨n - 2, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton])
    intro w hne hnz
    rcases w with _ | k
    · dsimp only [extMatB, extendedCartanMatrix] at hnz
      split_ifs at hnz <;> omega
    · have hval := cartanMatrix_B_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
      exact Finset.mem_singleton.mpr (congrArg some (Fin.ext (by dsimp; omega)))

private lemma matDeg_B_long_double_ge_two {m : ℕ} (hm : 3 ≤ m) :
    2 ≤ matDeg (CartanMatrix.B m) ⟨m - 2, by omega⟩ := by
  let u : Fin m := ⟨m - 2, by omega⟩
  let a : Fin m := ⟨m - 3, by omega⟩
  let b : Fin m := ⟨m - 1, by omega⟩
  have hab : a ≠ b := by simp [Fin.ext_iff, a, b]; omega
  calc 2 = ({a, b} : Finset (Fin m)).card := (Finset.card_pair hab).symm
    _ ≤ matDeg (CartanMatrix.B m) u := card_le_matDeg_of_subset fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · refine ⟨by simp [Fin.ext_iff, a, u]; omega, ?_⟩
        dsimp only [CartanMatrix.B, Matrix.of_apply, u, a]
        simp only [Fin.ext_iff]; split_ifs <;> omega
      · refine ⟨by simp [Fin.ext_iff, b, u]; omega, ?_⟩
        dsimp only [CartanMatrix.B, Matrix.of_apply, u, b]
        simp only [Fin.ext_iff]; split_ifs <;> omega

private lemma matDeg_C_short_double_ge_two {m : ℕ} (hm : 3 ≤ m) :
    2 ≤ matDeg (CartanMatrix.C m) ⟨m - 2, by omega⟩ := by
  let u : Fin m := ⟨m - 2, by omega⟩
  let a : Fin m := ⟨m - 3, by omega⟩
  let b : Fin m := ⟨m - 1, by omega⟩
  have hab : a ≠ b := by simp [Fin.ext_iff, a, b]; omega
  calc 2 = ({a, b} : Finset (Fin m)).card := (Finset.card_pair hab).symm
    _ ≤ matDeg (CartanMatrix.C m) u := card_le_matDeg_of_subset fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · refine ⟨by simp [Fin.ext_iff, a, u]; omega, ?_⟩
        dsimp only [CartanMatrix.C, Matrix.of_apply, u, a]
        simp only [Fin.ext_iff]; split_ifs <;> omega
      · refine ⟨by simp [Fin.ext_iff, b, u]; omega, ?_⟩
        dsimp only [CartanMatrix.C, Matrix.of_apply, u, b]
        simp only [Fin.ext_iff]; split_ifs <;> omega

private lemma matDeg_extB_leaf_le_one {n : ℕ} (hn : 3 ≤ n) (u : Option (Fin n))
    (hu : u = none ∨ u = some ⟨0, by omega⟩) :
    matDeg (extMatB n) u ≤ 1 := by
  rcases hu with rfl | rfl
  · refine (matDeg_le_of_subset
      (s := ({some ⟨1, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton])
    intro v hne0 hnz
    rcases v with _ | j
    · exact absurd rfl hne0
    · dsimp only [extMatB, extendedCartanMatrix] at hnz
      have hj1 : (j : ℕ) = 1 := by split_ifs at hnz <;> omega
      exact Finset.mem_singleton.mpr (congrArg some (Fin.ext hj1))
  · refine (matDeg_le_of_subset
      (s := ({some ⟨1, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton])
    intro v hne hnz
    rcases v with _ | j
    · dsimp only [extMatB, extendedCartanMatrix] at hnz
      simp at hnz
    · have hval := cartanMatrix_B_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
      exact Finset.mem_singleton.mpr (congrArg some (Fin.ext (by dsimp at hval ⊢; omega)))

private lemma matDegTwoNeighbors_extB_le_one {n : ℕ} (hn : 3 ≤ n) (u : Option (Fin n))
    (hdeg : 3 ≤ matDeg (extMatB n) u) :
    matDegTwoNeighbors (extMatB n) u ≤ 1 := by
  have hu : u = some ⟨1, by omega⟩ := by
    by_contra hne1
    have hle2 : matDeg (extMatB n) u ≤ 2 := by
      rcases u with _ | i
      · exact (matDeg_extB_leaf_le_one hn none (Or.inl rfl)).trans (by omega)
      · have hi1 : (i : ℕ) ≠ 1 := fun h ↦ hne1 (congrArg some (Fin.ext h))
        by_cases hi0 : (i : ℕ) = 0
        · exact (matDeg_extB_leaf_le_one hn (some i)
            (Or.inr (congrArg some (Fin.ext hi0)))).trans (by omega)
        · refine (matDeg_le_of_subset
            (s := ({some ⟨(i : ℕ) - 1, by omega⟩,
              some ⟨min ((i : ℕ) + 1) (n - 1), by omega⟩} :
              Finset (Option (Fin n)))) ?_).trans Finset.card_le_two
          intro v hne hnz
          rcases v with _ | j
          · dsimp only [extMatB, extendedCartanMatrix] at hnz
            split_ifs at hnz <;> omega
          · have hval := cartanMatrix_B_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hval with h | h
            · exact Or.inr (congrArg some (Fin.ext (by dsimp; omega)))
            · exact Or.inl (congrArg some (Fin.ext (by dsimp; omega)))
    omega
  rw [hu]
  refine (matDegTwoNeighbors_le_of_subset
    (s := ({some ⟨2, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
    (by rw [Finset.card_singleton])
  intro v hne hnz hvdeg
  rcases v with _ | j
  · have := matDeg_extB_leaf_le_one hn none (Or.inl rfl); omega
  · have hval := cartanMatrix_B_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
    dsimp at hval
    rcases hval with h | h
    · exact Finset.mem_singleton.mpr (congrArg some (Fin.ext (by dsimp; omega)))
    · have hj0 : some j = some ⟨0, by omega⟩ := congrArg some (Fin.ext (by dsimp; omega))
      have := matDeg_extB_leaf_le_one hn (some j) (Or.inr hj0)
      omega

private lemma matDeg_extD_leaf_le_one {n : ℕ} (hn : 4 ≤ n) (u : Option (Fin n))
    (hu : u = none ∨ u = some ⟨0, by omega⟩ ∨ u = some ⟨n - 2, by omega⟩ ∨
      u = some ⟨n - 1, by omega⟩) :
    matDeg (extMatD n) u ≤ 1 := by
  rcases hu with rfl | rfl | rfl | rfl
  · refine (matDeg_le_of_subset
      (s := ({some ⟨1, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton])
    intro v hne0 hnz
    rcases v with _ | j
    · exact absurd rfl hne0
    · dsimp only [extMatD, extendedCartanMatrix] at hnz
      split_ifs at hnz with h1
      · exact Finset.mem_singleton.mpr (congrArg some (Fin.ext h1))
      · exact absurd rfl hnz
  · refine (matDeg_le_of_subset
      (s := ({some ⟨1, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton])
    intro v hne hnz
    rcases v with _ | j
    · dsimp only [extMatD, extendedCartanMatrix] at hnz
      simp at hnz
    · have hval := cartanMatrix_D_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
      exact Finset.mem_singleton.mpr (congrArg some (Fin.ext (by dsimp at hval ⊢; omega)))
  · refine (matDeg_le_of_subset
      (s := ({some ⟨n - 3, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton])
    intro v hne hnz
    rcases v with _ | j
    · dsimp only [extMatD, extendedCartanMatrix] at hnz
      split_ifs at hnz <;> omega
    · have hval := cartanMatrix_D_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
      exact Finset.mem_singleton.mpr (congrArg some (Fin.ext (by dsimp at hval ⊢; omega)))
  · refine (matDeg_le_of_subset
      (s := ({some ⟨n - 3, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton])
    intro v hne hnz
    rcases v with _ | j
    · dsimp only [extMatD, extendedCartanMatrix] at hnz
      split_ifs at hnz <;> omega
    · have hval := cartanMatrix_D_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
      exact Finset.mem_singleton.mpr (congrArg some (Fin.ext (by dsimp at hval ⊢; omega)))

private lemma matDegTwoNeighbors_extD_le_one {n : ℕ} (hn : 4 ≤ n) (u : Option (Fin n))
    (hdeg : 3 ≤ matDeg (extMatD n) u) :
    matDegTwoNeighbors (extMatD n) u ≤ 1 := by
  have hu : u = some ⟨1, by omega⟩ ∨ u = some ⟨n - 3, by omega⟩ := by
    by_contra hne
    push Not at hne
    have hle2 : matDeg (extMatD n) u ≤ 2 := by
      rcases u with _ | i
      · exact (matDeg_extD_leaf_le_one hn none (Or.inl rfl)).trans (by omega)
      · have hi1 : (i : ℕ) ≠ 1 := fun h ↦ hne.1 (congrArg some (Fin.ext h))
        have hi3 : (i : ℕ) ≠ n - 3 := fun h ↦ hne.2 (congrArg some (Fin.ext h))
        by_cases hleaf : (i : ℕ) = 0 ∨ (i : ℕ) = n - 2 ∨ (i : ℕ) = n - 1
        · rcases hleaf with h | h | h
          · exact (matDeg_extD_leaf_le_one hn _
              (Or.inr (Or.inl (congrArg some (Fin.ext h))))).trans (by omega)
          · exact (matDeg_extD_leaf_le_one hn _
              (Or.inr (Or.inr (Or.inl (congrArg some (Fin.ext h)))))).trans (by omega)
          · exact (matDeg_extD_leaf_le_one hn _
              (Or.inr (Or.inr (Or.inr (congrArg some (Fin.ext h)))))).trans (by omega)
        · refine (matDeg_le_of_subset
            (s := ({some ⟨(i : ℕ) - 1, by omega⟩, some ⟨(i : ℕ) + 1, by omega⟩} :
              Finset (Option (Fin n)))) ?_).trans Finset.card_le_two
          intro v hne' hnz
          rcases v with _ | j
          · dsimp only [extMatD, extendedCartanMatrix] at hnz
            split_ifs at hnz <;> omega
          · have hval := cartanMatrix_D_ne_zero (fun h ↦ hne' (congrArg some h.symm)) hnz
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hval with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact Or.inr (congrArg some (Fin.ext (by dsimp; omega)))
            · exact Or.inl (congrArg some (Fin.ext (by dsimp; omega)))
            · omega
            · omega
    omega
  rcases hu with hu | hu <;> rw [hu]
  · refine (matDegTwoNeighbors_le_of_subset
      (s := ({some ⟨2, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton])
    intro v hne hnz hvdeg
    rcases v with _ | j
    · have := matDeg_extD_leaf_le_one hn none (Or.inl rfl); omega
    · have hval := cartanMatrix_D_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
      dsimp at hval
      rcases hval with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hj | hj⟩ | ⟨h, _⟩
      · exact Finset.mem_singleton.mpr (congrArg some (Fin.ext (by dsimp; omega)))
      · have := matDeg_extD_leaf_le_one hn (some j)
          (Or.inr (Or.inl (congrArg some (Fin.ext (by dsimp; omega)))))
        omega
      · have := matDeg_extD_leaf_le_one hn (some j)
          (Or.inr (Or.inr (Or.inl (congrArg some (Fin.ext (by dsimp; omega))))))
        omega
      · have := matDeg_extD_leaf_le_one hn (some j)
          (Or.inr (Or.inr (Or.inr (congrArg some (Fin.ext (by dsimp; omega))))))
        omega
      · omega
  · refine (matDegTwoNeighbors_le_of_subset
      (s := ({some ⟨n - 4, by omega⟩} : Finset (Option (Fin n)))) ?_).trans
      (by rw [Finset.card_singleton])
    intro v hne hnz hvdeg
    rcases v with _ | j
    · have := matDeg_extD_leaf_le_one hn none (Or.inl rfl); omega
    · have hval := cartanMatrix_D_ne_zero (fun h ↦ hne (congrArg some h.symm)) hnz
      dsimp at hval
      rcases hval with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hj | hj⟩ | ⟨h, _⟩
      · have := matDeg_extD_leaf_le_one hn (some j)
          (Or.inr (Or.inr (Or.inl (congrArg some (Fin.ext (by dsimp; omega))))))
        omega
      · exact Finset.mem_singleton.mpr (congrArg some (Fin.ext (by dsimp; omega)))
      · have := matDeg_extD_leaf_le_one hn (some j)
          (Or.inr (Or.inr (Or.inl (congrArg some (Fin.ext (by dsimp; omega))))))
        omega
      · have := matDeg_extD_leaf_le_one hn (some j)
          (Or.inr (Or.inr (Or.inr (congrArg some (Fin.ext (by dsimp; omega))))))
        omega
      · omega

private lemma not_embed_E_of_degTwoNeighbors_le_one {β : Type*} [Fintype β] [DecidableEq β]
    {N : Matrix β β ℤ} {k : ℕ} (hk : k = 6 ∨ k = 7 ∨ k = 8)
    (hbound : ∀ u : β, 3 ≤ matDeg N u → matDegTwoNeighbors N u ≤ 1)
    (g : Fin k ↪ β) (hg : ∀ i j : Fin k, N (g i) (g j) = CartanMatrix.E k i j) : False := by
  rcases hk with rfl | rfl | rfl
  · have h3 : 3 ≤ matDeg (CartanMatrix.E 6) 3 := by decide
    have h2 : 2 ≤ matDegTwoNeighbors (CartanMatrix.E 6) 3 := by decide
    have h1 := hbound (g 3) (h3.trans (matDeg_le_of_embed g hg 3))
    have h4 := h2.trans (matDegTwoNeighbors_le_of_embed g hg 3)
    omega
  · have h3 : 3 ≤ matDeg (CartanMatrix.E 7) 3 := by decide
    have h2 : 2 ≤ matDegTwoNeighbors (CartanMatrix.E 7) 3 := by decide
    have h1 := hbound (g 3) (h3.trans (matDeg_le_of_embed g hg 3))
    have h4 := h2.trans (matDegTwoNeighbors_le_of_embed g hg 3)
    omega
  · have h3 : 3 ≤ matDeg (CartanMatrix.E 8) 3 := by decide
    have h2 : 2 ≤ matDegTwoNeighbors (CartanMatrix.E 8) 3 := by decide
    have h1 := hbound (g 3) (h3.trans (matDeg_le_of_embed g hg 3))
    have h4 := h2.trans (matDegTwoNeighbors_le_of_embed g hg 3)
    omega

private lemma exists_single_edge_A {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    ∃ j : Fin m, CartanMatrix.A m i j = -1 ∧ CartanMatrix.A m j i = -1 := by
  by_cases hi0 : (i : ℕ) = 0
  · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
    · dsimp only [CartanMatrix.A, Matrix.of_apply]
      simp only [Fin.ext_iff]; split_ifs <;> omega
    · dsimp only [CartanMatrix.A, Matrix.of_apply]
      simp only [Fin.ext_iff]; split_ifs <;> omega
  · refine ⟨⟨(i : ℕ) - 1, by omega⟩, ?_, ?_⟩
    · dsimp only [CartanMatrix.A, Matrix.of_apply]
      simp only [Fin.ext_iff]; split_ifs <;> omega
    · dsimp only [CartanMatrix.A, Matrix.of_apply]
      simp only [Fin.ext_iff]; split_ifs <;> omega

private lemma not_oneStep_B_A_eq {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsOneStepCentralizerFactor (.B n) (.A n) := by
  rintro ⟨_, _, f, _, hf⟩
  let g : Fin n ↪ Option (Fin n) := f
  have hg : ∀ i j : Fin n, extMatB n (g i) (g j) = CartanMatrix.A n i j :=
    fun i j ↦ by rw [← cartanMatrix_A]; exact hf i j
  let last : Option (Fin n) := some ⟨n - 1, by omega⟩
  have hlast : last ∉ Set.range g := by
    rintro ⟨i, hi⟩
    obtain ⟨j, hij, hji⟩ := exists_single_edge_A (by omega : 2 ≤ n) i
    rw [← hg i j, hi] at hij
    rw [← hg j i, hi] at hji
    rcases hgj : g j with _ | k
    · rw [hgj] at hij
      dsimp only [last, extMatB, extendedCartanMatrix] at hij
      split_ifs at hij; omega
    · rw [hgj] at hij hji
      dsimp only [last, extMatB, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply] at hij hji
      split_ifs at hij hji <;> omega
  have hsub : Finset.univ.image g ⊆ Finset.univ.erase last := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hlast ⟨i, heq⟩, Finset.mem_univ _⟩
  have hcard : (Finset.univ.image g).card = (Finset.univ.erase last).card := by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_option,
      Fintype.card_fin]
    omega
  have heq : Finset.univ.image g = Finset.univ.erase last := Finset.eq_of_subset_of_card_le hsub
    (le_of_eq hcard.symm)
  have hmem : ∀ y : Option (Fin n), y ≠ last → ∃ i : Fin n, g i = y := fun y hy ↦ by
    have : y ∈ Finset.univ.image g := heq ▸ Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
    rcases Finset.mem_image.mp this with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  obtain ⟨i1, hi1⟩ := hmem (some ⟨1, by omega⟩) (by simp [last, Fin.ext_iff]; omega)
  obtain ⟨j0, hj0⟩ := hmem none (by simp [last])
  obtain ⟨j1, hj1⟩ := hmem (some ⟨0, by omega⟩) (by simp [last, Fin.ext_iff]; omega)
  obtain ⟨j2, hj2⟩ := hmem (some ⟨2, by omega⟩) (by simp [last, Fin.ext_iff]; omega)
  have hne01 : j0 ≠ j1 := fun h ↦ by rw [h, hj1] at hj0; simp at hj0
  have hne02 : j0 ≠ j2 := fun h ↦ by rw [h, hj2] at hj0; simp at hj0
  have hne12 : j1 ≠ j2 := fun h ↦ by
    rw [h, hj2] at hj1; have := congrArg Fin.val (Option.some.inj hj1); dsimp at this; omega
  have h3 : 3 ≤ matDeg (CartanMatrix.A n) i1 := by
    have hcard3 : ({j0, j1, j2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩),
        Finset.card_pair hne12]
    calc 3 = ({j0, j1, j2} : Finset (Fin n)).card := hcard3.symm
      _ ≤ matDeg (CartanMatrix.A n) i1 := card_le_matDeg_of_subset fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj | hj
        · rw [hj]
          refine ⟨fun h ↦ by rw [h, hi1] at hj0; simp at hj0, ?_⟩
          rw [← hg i1 j0, hi1, hj0]
          dsimp only [extMatB, extendedCartanMatrix]
          simp
        · rw [hj]
          refine ⟨fun h ↦ by
            rw [h, hi1] at hj1
            have := congrArg Fin.val (Option.some.inj hj1); dsimp at this; omega, ?_⟩
          rw [← hg i1 j1, hi1, hj1]
          dsimp only [extMatB, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
          simp only [Fin.ext_iff]; split_ifs <;> omega
        · rw [hj]
          refine ⟨fun h ↦ by
            rw [h, hi1] at hj2
            have := congrArg Fin.val (Option.some.inj hj2); dsimp at this; omega, ?_⟩
          rw [← hg i1 j2, hi1, hj2]
          dsimp only [extMatB, extendedCartanMatrix, CartanMatrix.B, Matrix.of_apply]
          simp only [Fin.ext_iff]; split_ifs <;> omega
  have h2 := matDeg_A_le_two n i1
  omega

private lemma not_oneStep_C_A_eq {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsOneStepCentralizerFactor (.C n) (.A n) := by
  rintro ⟨_, _, f, _, hf⟩
  let g : Fin n ↪ Option (Fin n) := f
  have hg : ∀ i j : Fin n, extMatC n (g i) (g j) = CartanMatrix.A n i j :=
    fun i j ↦ by rw [← cartanMatrix_A]; exact hf i j
  let bad : Finset (Option (Fin n)) := {none, some ⟨n - 1, by omega⟩}
  have hbad_card : bad.card = 2 := Finset.card_pair (by simp)
  have hdisj : Disjoint (Finset.univ.image g) bad := by
    rw [Finset.disjoint_left]
    intro y hy hby
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    obtain ⟨j, hij, hji⟩ := exists_single_edge_A (by omega : 2 ≤ n) i
    rw [← hg i j] at hij
    rw [← hg j i] at hji
    simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hby
    rcases hby with hgi | hgi
    · rw [hgi] at hij
      rcases hgj : g j with _ | k
      · rw [hgj] at hij; dsimp only [extMatC, extendedCartanMatrix] at hij; omega
      · rw [hgj] at hij; dsimp only [extMatC, extendedCartanMatrix] at hij
        split_ifs at hij; omega
    · rw [hgi] at hij hji
      rcases hgj : g j with _ | k
      · rw [hgj] at hij; dsimp only [extMatC, extendedCartanMatrix] at hij
        split_ifs at hij; omega
      · rw [hgj] at hij hji
        dsimp only [extMatC, extendedCartanMatrix, CartanMatrix.C, Matrix.of_apply] at hij hji
        split_ifs at hij hji <;> omega
  have hcard := Finset.card_le_univ (Finset.univ.image g ∪ bad)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ g.injective,
    Finset.card_univ, Fintype.card_fin, hbad_card, Fintype.card_option, Fintype.card_fin] at hcard
  omega

private lemma not_oneStep_D_A_eq {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsOneStepCentralizerFactor (.D n) (.A n) := by
  rintro ⟨_, _, f, _, hf⟩
  let g : Fin n ↪ Option (Fin n) := f
  have hg : ∀ i j : Fin n, extMatD n (g i) (g j) = CartanMatrix.A n i j :=
    fun i j ↦ by rw [← cartanMatrix_A]; exact hf i j
  let leaves : Finset (Option (Fin n)) :=
    {none, some ⟨0, by omega⟩, some ⟨n - 2, by omega⟩, some ⟨n - 1, by omega⟩}
  have hleaves_card : leaves.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_pair (by simp [Fin.ext_iff]; omega)]
  have hsub : (Finset.univ.image g ∩ leaves) ⊆
      ({g ⟨0, by omega⟩, g ⟨n - 1, by omega⟩} : Finset (Option (Fin n))) := by
    intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hyg, hyl⟩
    rcases Finset.mem_image.mp hyg with ⟨i, _, rfl⟩
    have hdeg1 : matDeg (extMatD n) (g i) ≤ 1 := by
      simp only [leaves, Finset.mem_insert, Finset.mem_singleton] at hyl
      exact matDeg_extD_leaf_le_one hn (g i) hyl
    have hdi : matDeg (CartanMatrix.A n) i ≤ 1 := (matDeg_le_of_embed g hg i).trans hdeg1
    by_cases hi0 : (i : ℕ) = 0
    · exact Finset.mem_insert.mpr (Or.inl (congrArg g (Fin.ext hi0)))
    · by_cases hin : (i : ℕ) = n - 1
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg g (Fin.ext hin)))
      · have := matDeg_A_interior_eq_two i (by omega) (by omega)
        omega
  have hinter : (Finset.univ.image g ∩ leaves).card ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  have hunion := Finset.card_union_add_card_inter (Finset.univ.image g) leaves
  have hle := Finset.card_le_univ (Finset.univ.image g ∪ leaves)
  rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin,
    hleaves_card] at hunion
  rw [Fintype.card_option, Fintype.card_fin] at hle
  omega

private lemma not_oneStep_F4_A4 : ¬ IsOneStepCentralizerFactor .F4 (.A 4) := by
  rintro ⟨_, _, f, _, hf⟩
  let g : Fin 4 ↪ Option (Fin 4) := f
  have hg : ∀ i j : Fin 4, extMatF4 (g i) (g j) = CartanMatrix.A 4 i j :=
    fun i j ↦ by rw [← cartanMatrix_A]; exact hf i j
  let side : Option (Fin 4) → Bool
    | none | some 0 | some 1 => true
    | some 2 | some 3 => false
  have hside : ∀ u v : Option (Fin 4),
      extMatF4 u v = -1 → extMatF4 v u = -1 → side u = side v := by decide
  have h01 : side (g 0) = side (g 1) := hside _ _ (by rw [hg]; decide) (by rw [hg]; decide)
  have h12 : side (g 1) = side (g 2) := hside _ _ (by rw [hg]; decide) (by rw [hg]; decide)
  have h23 : side (g 2) = side (g 3) := hside _ _ (by rw [hg]; decide) (by rw [hg]; decide)
  have hall : ∀ i : Fin 4, side (g i) = side (g 0) := fun i ↦ by
    fin_cases i
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
    · exact ((h01.trans h12).trans h23).symm
  have hsub : Finset.univ.image g ⊆ Finset.univ.filter (fun u ↦ side u = side (g 0)) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin] at hcard
  have hbound : ∀ b : Bool,
      (Finset.univ.filter (fun u : Option (Fin 4) ↦ side u = b)).card ≤ 3 := by decide
  have := hbound (side (g 0))
  omega

private lemma not_oneStep_F4_C4 : ¬ IsOneStepCentralizerFactor .F4 (.C 4) := by
  rintro ⟨_, _, f, _, hf⟩
  let g : Fin 4 ↪ Option (Fin 4) := f
  have hg : ∀ i j : Fin 4, extMatF4 (g i) (g j) = CartanMatrix.C 4 i j :=
    fun i j ↦ by rw [← cartanMatrix_C]; exact hf i j
  have huniq : ∀ u v : Option (Fin 4), extMatF4 u v = -2 → u = some 1 ∧ v = some 2 := by
    decide
  have h32 : extMatF4 (g 3) (g 2) = -2 := by rw [hg]; decide
  obtain ⟨hg3, hg2⟩ := huniq _ _ h32
  have h21 : extMatF4 (some 2) (g 1) = -1 := by rw [← hg2, hg]; decide
  have hne13 : g 1 ≠ some 1 := by rw [← hg3]; exact g.injective.ne (by decide)
  have hstep1 : ∀ w : Option (Fin 4), w ≠ some 1 → extMatF4 (some 2) w = -1 →
      w = some 3 := by
    decide
  have hg1 : g 1 = some 3 := hstep1 (g 1) hne13 h21
  have h10 : extMatF4 (some 3) (g 0) = -1 := by rw [← hg1, hg]; decide
  have hne02 : g 0 ≠ some 2 := by rw [← hg2]; exact g.injective.ne (by decide)
  have hstep0 : ∀ w : Option (Fin 4), w ≠ some 2 → extMatF4 (some 3) w ≠ -1 := by decide
  exact hstep0 (g 0) hne02 h10

private lemma not_oneStep_E6_A6 : ¬ IsOneStepCentralizerFactor .E6 (.A 6) := by
  rintro ⟨_, _, f, ⟨x, hx⟩, hf⟩
  let g : Fin 6 ↪ Option (Fin 6) := f
  let x' : Option (Fin 6) := x
  have hx' : x' ∉ Set.range g := hx
  have hg : ∀ i j : Fin 6, extMatE6 (g i) (g j) = CartanMatrix.A 6 i j :=
    fun i j ↦ by rw [← cartanMatrix_A]; exact hf i j
  have hcase_leaf : x' = none ∨ x' = some 0 ∨ x' = some 5 → False := fun hxleaf ↦ by
    have hsub : Finset.univ.image g ⊆ Finset.univ.erase x' := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ hx' ⟨i, h⟩, Finset.mem_univ _⟩
    have heq : Finset.univ.image g = Finset.univ.erase x' := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ x'), Finset.card_univ, Fintype.card_option,
        Fintype.card_fin]
    have hhit : ∀ y : Option (Fin 6), y ≠ x' → ∃ i : Fin 6, g i = y := fun y hy ↦ by
      have : y ∈ Finset.univ.image g := heq ▸ Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩
      rcases Finset.mem_image.mp this with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    obtain ⟨i3, hi3⟩ := hhit (some 3) (by rcases hxleaf with rfl | rfl | rfl <;> decide)
    obtain ⟨j1, hj1⟩ := hhit (some 1) (by rcases hxleaf with rfl | rfl | rfl <;> decide)
    obtain ⟨j2, hj2⟩ := hhit (some 2) (by rcases hxleaf with rfl | rfl | rfl <;> decide)
    obtain ⟨j4, hj4⟩ := hhit (some 4) (by rcases hxleaf with rfl | rfl | rfl <;> decide)
    have hne12 : j1 ≠ j2 := fun h ↦ by
      rw [h, hj2] at hj1; exact (by decide : some (1 : Fin 6) ≠ some 2) hj1.symm
    have hne14 : j1 ≠ j4 := fun h ↦ by
      rw [h, hj4] at hj1; exact (by decide : some (1 : Fin 6) ≠ some 4) hj1.symm
    have hne24 : j2 ≠ j4 := fun h ↦ by
      rw [h, hj4] at hj2; exact (by decide : some (2 : Fin 6) ≠ some 4) hj2.symm
    have h3 : 3 ≤ matDeg (CartanMatrix.A 6) i3 := by
      have hc : ({j1, j2, j4} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne14⟩),
          Finset.card_pair hne24]
      calc 3 = ({j1, j2, j4} : Finset (Fin 6)).card := hc.symm
        _ ≤ matDeg (CartanMatrix.A 6) i3 := card_le_matDeg_of_subset fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj | hj | hj
          · rw [hj]
            exact ⟨fun h ↦ by
              rw [h, hi3] at hj1; exact (by decide : some (1 : Fin 6) ≠ some 3) hj1.symm,
              by rw [← hg i3 j1, hi3, hj1]; decide⟩
          · rw [hj]
            exact ⟨fun h ↦ by
              rw [h, hi3] at hj2; exact (by decide : some (2 : Fin 6) ≠ some 3) hj2.symm,
              by rw [← hg i3 j2, hi3, hj2]; decide⟩
          · rw [hj]
            exact ⟨fun h ↦ by
              rw [h, hi3] at hj4; exact (by decide : some (4 : Fin 6) ≠ some 3) hj4.symm,
              by rw [← hg i3 j4, hi3, hj4]; decide⟩
    have h2 := matDeg_A_le_two 6 i3
    omega
  have hcase_mid : ∀ y : Option (Fin 6), y ≠ x' →
      (∀ w : Option (Fin 6), w ≠ x' → extMatE6 y w = -1 → False) → False := by
    intro y hy hno
    have hyr : y ∉ Set.range g := by
      rintro ⟨i, rfl⟩
      obtain ⟨j, hij, _⟩ := exists_single_edge_A (by decide : 2 ≤ 6) i
      rw [← hg i j] at hij
      exact hno (g j) (fun h ↦ hx' ⟨j, h⟩) hij
    have hsub : Finset.univ.image g ⊆ (Finset.univ.erase x').erase y := fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ hyr ⟨i, h⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ hx' ⟨i, h⟩, Finset.mem_univ _⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x'), Finset.card_univ, Fintype.card_option,
      Fintype.card_fin] at hcard
    omega
  rcases x' with _ | a
  · exact hcase_leaf (Or.inl rfl)
  · fin_cases a
    · exact hcase_leaf (Or.inr (Or.inl rfl))
    · exact hcase_mid none (by decide) (by decide)
    · exact hcase_mid (some 0) (by decide) (by decide)
    · have h01 : extMatE6 (g 1) (g 0) = -1 := by rw [hg]; decide
      have h12 : extMatE6 (g 1) (g 2) = -1 := by rw [hg]; decide
      have hne02 : g 0 ≠ g 2 := g.injective.ne (by decide)
      have hno3 : ∀ u v w : Option (Fin 6),
          u ≠ some 3 → v ≠ some 3 → w ≠ some 3 → v ≠ w →
          extMatE6 u v = -1 → extMatE6 u w ≠ -1 := by decide
      exact hno3 (g 1) (g 0) (g 2)
        (fun h ↦ hx' ⟨1, h⟩) (fun h ↦ hx' ⟨0, h⟩) (fun h ↦ hx' ⟨2, h⟩)
        hne02 h01 h12
    · exact hcase_mid (some 5) (by decide) (by decide)
    · exact hcase_leaf (Or.inr (Or.inr rfl))

private lemma not_oneStep_E6_D6 : ¬ IsOneStepCentralizerFactor .E6 (.D 6) := by
  rintro ⟨_, _, f, _, hf⟩
  let g : Fin 6 ↪ Option (Fin 6) := f
  have hg : ∀ i j : Fin 6, extMatE6 (g i) (g j) = CartanMatrix.D 6 i j :=
    fun i j ↦ by rw [← cartanMatrix_D]; exact hf i j
  have hdeg3 : 3 ≤ matDeg extMatE6 (g 3) :=
    (matDeg_D_branch_ge_three (by decide : 4 ≤ 6)).trans (matDeg_le_of_embed g hg 3)
  have huniq : ∀ u : Option (Fin 6), 3 ≤ matDeg extMatE6 u → u = some 3 := by decide
  have hg3 : g 3 = some 3 := huniq (g 3) hdeg3
  let depth : Option (Fin 6) → ℕ
    | some 3 => 0
    | some 1 | some 2 | some 4 => 1
    | none | some 0 | some 5 => 2
  have hstep : ∀ p u v : Option (Fin 6), v ≠ p →
      extMatE6 p u = -1 → extMatE6 u v = -1 → depth p < depth u →
        depth u < depth v := by decide
  have hd2 : 0 < depth (g 2) := by
    have h0 : ∀ v : Option (Fin 6), extMatE6 (some 3) v = -1 → 0 < depth v := by decide
    exact h0 (g 2) (by rw [← hg3, hg]; decide)
  have hd1 : depth (g 2) < depth (g 1) :=
    hstep (g 3) (g 2) (g 1) (g.injective.ne (by decide))
      (by rw [hg]; decide) (by rw [hg]; decide) (by rw [hg3]; exact hd2)
  have hd0 : depth (g 1) < depth (g 0) :=
    hstep (g 2) (g 1) (g 0) (g.injective.ne (by decide))
      (by rw [hg]; decide) (by rw [hg]; decide) hd1
  have hmax : ∀ u : Option (Fin 6), depth u ≤ 2 := by decide
  have := hmax (g 0)
  omega

private lemma not_oneStep_E7_D7 : ¬ IsOneStepCentralizerFactor .E7 (.D 7) := by
  rintro ⟨_, _, f, _, hf⟩
  let g : Fin 7 ↪ Option (Fin 7) := f
  have hg : ∀ i j : Fin 7, extMatE7 (g i) (g j) = CartanMatrix.D 7 i j :=
    fun i j ↦ by rw [← cartanMatrix_D]; exact hf i j
  have hdeg3 : 3 ≤ matDeg extMatE7 (g 4) :=
    (matDeg_D_branch_ge_three (by decide : 4 ≤ 7)).trans (matDeg_le_of_embed g hg 4)
  have huniq : ∀ u : Option (Fin 7), 3 ≤ matDeg extMatE7 u → u = some 3 := by decide
  have hg4 : g 4 = some 3 := huniq (g 4) hdeg3
  let depth : Option (Fin 7) → ℕ
    | some 3 => 0
    | some 1 | some 2 | some 4 => 1
    | some 0 | some 5 => 2
    | none | some 6 => 3
  have hstep : ∀ p u v : Option (Fin 7), v ≠ p →
      extMatE7 p u = -1 → extMatE7 u v = -1 → depth p < depth u →
        depth u < depth v := by decide
  have hd3 : 0 < depth (g 3) := by
    have h0 : ∀ v : Option (Fin 7), extMatE7 (some 3) v = -1 → 0 < depth v := by decide
    exact h0 (g 3) (by rw [← hg4, hg]; decide)
  have hd2 : depth (g 3) < depth (g 2) :=
    hstep (g 4) (g 3) (g 2) (g.injective.ne (by decide))
      (by rw [hg]; decide) (by rw [hg]; decide) (by rw [hg4]; exact hd3)
  have hd1 : depth (g 2) < depth (g 1) :=
    hstep (g 3) (g 2) (g 1) (g.injective.ne (by decide))
      (by rw [hg]; decide) (by rw [hg]; decide) hd2
  have hd0 : depth (g 1) < depth (g 0) :=
    hstep (g 2) (g 1) (g 0) (g.injective.ne (by decide))
      (by rw [hg]; decide) (by rw [hg]; decide) hd1
  have hmax : ∀ u : Option (Fin 7), depth u ≤ 3 := by decide
  have := hmax (g 0)
  omega

/-- Closed-form Borel--de Siebenthal classification predicate matching
`TauCeti.DynkinType.IsAdmissibleCentralizerFactor`. -/
def IsBorelDeSiebenthalClass (parent child : DynkinType) : Prop :=
  parent = child ∨
    (parent.Valid ∧ child.Valid ∧
      match parent, child with
      | .A n, .A m => m ≤ n
      | .B n, .A m => m + 1 ≤ n ∨ (n = 3 ∧ m = 3)
      | .B n, .B m => m ≤ n
      | .B n, .D m => m ≤ n
      | .C n, .A m => m + 1 ≤ n
      | .C _, .B m => m = 2
      | .C n, .C m => m ≤ n
      | .D n, .A m => m + 1 ≤ n
      | .D n, .D m => m ≤ n
      | .E6, .A m => m ≤ 5
      | .E6, .D m => m ≤ 5
      | .E6, .E6 => True
      | .E7, .A m => m ≤ 7
      | .E7, .D m => m ≤ 6
      | .E7, .E6 | .E7, .E7 => True
      | .E8, .A m => m ≤ 8
      | .E8, .D m => m ≤ 8
      | .E8, .E6 | .E8, .E7 | .E8, .E8 => True
      | .F4, .A m => m ≤ 3
      | .F4, .B m => m ≤ 4
      | .F4, .C m => m = 3
      | .F4, .D m => m = 4
      | .F4, .F4 => True
      | .G2, .A m => m ≤ 2
      | .G2, .G2 => True
      | _, _ => False)

/-- Transitivity of the explicit Borel--de Siebenthal hierarchy
`IsBorelDeSiebenthalClass`. -/
theorem isBorelDeSiebenthalClass_trans {t₁ t₂ t₃ : DynkinType}
    (h₁₂ : IsBorelDeSiebenthalClass t₁ t₂) (h₂₃ : IsBorelDeSiebenthalClass t₂ t₃) :
    IsBorelDeSiebenthalClass t₁ t₃ := by
  rcases h₁₂ with rfl | ⟨hv₁, hv₂, h₁₂⟩
  · exact h₂₃
  · rcases h₂₃ with rfl | ⟨_, hv₃, h₂₃⟩
    · exact Or.inr ⟨hv₁, hv₂, h₁₂⟩
    · refine Or.inr ⟨hv₁, hv₃, ?_⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> simp_all <;> omega

/-- Every one-step Borel--de Siebenthal centralizer factor lies in
`IsBorelDeSiebenthalClass`. -/
theorem isBorelDeSiebenthalClass_of_oneStep {parent child : DynkinType}
    (h : IsOneStepCentralizerFactor parent child) :
    IsBorelDeSiebenthalClass parent child := by
  have hpv : parent.Valid := h.1
  have hcv : child.Valid := h.2.1
  have hrank : child.rank ≤ parent.rank := rank_le_of_oneStep h
  refine Or.inr ⟨hpv, hcv, ?_⟩
  cases parent with
  | A n =>
    have hsl := isSimplyLaced_of_oneStep h (isSimplyLaced_A n)
    have hn : 1 ≤ n := valid_A.mp hpv
    cases child with
    | A m => simpa [rank_A] using hrank
    | B _ | C _ | F4 | G2 => exact absurd hsl (by simp)
    | D m =>
      have hm : 4 ≤ m := valid_D.mp hcv
      have hn2 : 2 ≤ n := by simp only [rank_D, rank_A] at hrank; omega
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin m ↪ Option (Fin n) := f
      have hg : ∀ i j : Fin m, extMatA n (g i) (g j) = CartanMatrix.D m i j :=
        fun i j ↦ by rw [← cartanMatrix_D]; exact hf i j
      have h3 := (matDeg_D_branch_ge_three hm).trans (matDeg_le_of_embed g hg ⟨m - 3, by omega⟩)
      have h2 := matDeg_extA_le_two hn2 (g ⟨m - 3, by omega⟩)
      omega
    | E6 =>
      have hn2 : 2 ≤ n := by simp only [rank_E6, rank_A] at hrank; omega
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin 6 ↪ Option (Fin n) := f
      have hg : ∀ i j : Fin 6, extMatA n (g i) (g j) = CartanMatrix.E 6 i j :=
        fun i j ↦ by rw [← cartanMatrix_E6]; exact hf i j
      have h3 : 3 ≤ matDeg (CartanMatrix.E 6) 3 := by decide
      have h2 := matDeg_extA_le_two hn2 (g 3)
      have := h3.trans (matDeg_le_of_embed g hg 3)
      omega
    | E7 =>
      have hn2 : 2 ≤ n := by simp only [rank_E7, rank_A] at hrank; omega
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin 7 ↪ Option (Fin n) := f
      have hg : ∀ i j : Fin 7, extMatA n (g i) (g j) = CartanMatrix.E 7 i j :=
        fun i j ↦ by rw [← cartanMatrix_E7]; exact hf i j
      have h3 : 3 ≤ matDeg (CartanMatrix.E 7) 3 := by decide
      have h2 := matDeg_extA_le_two hn2 (g 3)
      have := h3.trans (matDeg_le_of_embed g hg 3)
      omega
    | E8 =>
      have hn2 : 2 ≤ n := by simp only [rank_E8, rank_A] at hrank; omega
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin 8 ↪ Option (Fin n) := f
      have hg : ∀ i j : Fin 8, extMatA n (g i) (g j) = CartanMatrix.E 8 i j :=
        fun i j ↦ by rw [← cartanMatrix_E8]; exact hf i j
      have h3 : 3 ≤ matDeg (CartanMatrix.E 8) 3 := by decide
      have h2 := matDeg_extA_le_two hn2 (g 3)
      have := h3.trans (matDeg_le_of_embed g hg 3)
      omega
  | B n =>
    have hn : 2 ≤ n := valid_B.mp hpv
    cases child with
    | A m =>
      have hm : 1 ≤ m := valid_A.mp hcv
      simp only [rank_A, rank_B] at hrank
      rcases eq_or_lt_of_le hrank with rfl | hlt
      · rcases eq_or_lt_of_le hn with rfl | hn3
        · rcases h with ⟨_, _, f, _, hf⟩
          let g : Fin 2 ↪ Option (Fin 2) := f
          have hg : ∀ i j : Fin 2, extMatB 2 (g i) (g j) = CartanMatrix.A 2 i j :=
            fun i j ↦ by rw [← cartanMatrix_A]; exact hf i j
          have h01 : extMatB 2 (g 0) (g 1) = -1 := by rw [hg]; decide
          have h10 : extMatB 2 (g 1) (g 0) = -1 := by rw [hg]; decide
          have hno : ∀ u v : Option (Fin 2),
              extMatB 2 u v = -1 → extMatB 2 v u ≠ -1 := by decide
          exact absurd h10 (hno _ _ h01)
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd h (not_oneStep_B_A_eq hn4)
      · exact Or.inl (by omega)
    | B m => simpa [rank_B] using hrank
    | D m => simpa [rank_D, rank_B] using hrank
    | G2 => exact absurd h (not_oneStep_G2_of_ne (by simp))
    | C m =>
      have hm : 3 ≤ m := valid_C.mp hcv
      have hn3 : 3 ≤ n := by simp only [rank_C, rank_B] at hrank; omega
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin m ↪ Option (Fin n) := f
      have hg : ∀ i j : Fin m, extMatB n (g i) (g j) = CartanMatrix.C m i j :=
        fun i j ↦ by rw [← cartanMatrix_C]; exact hf i j
      have hneg : extMatB n (g ⟨m - 1, by omega⟩) (g ⟨m - 2, by omega⟩) = -2 := by
        rw [hg]
        dsimp only [CartanMatrix.C, Matrix.of_apply]; split_ifs <;> simp_all <;> omega
      have h1 := matDeg_extB_eq_one_of_neg_two hn3 hneg
      have h2 :=
        (matDeg_C_short_double_ge_two hm).trans (matDeg_le_of_embed g hg ⟨m - 2, by omega⟩)
      omega
    | F4 =>
      have hn3 : 3 ≤ n := by simp only [rank_F4, rank_B] at hrank; omega
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin 4 ↪ Option (Fin n) := f
      have hg : ∀ i j : Fin 4, extMatB n (g i) (g j) = CartanMatrix.F₄ i j :=
        fun i j ↦ by rw [← cartanMatrix_F4]; exact hf i j
      have hneg : extMatB n (g 1) (g 2) = -2 := by rw [hg]; decide
      have h1 := matDeg_extB_eq_one_of_neg_two hn3 hneg
      have h2 : 2 ≤ matDeg CartanMatrix.F₄ 2 := by decide
      have := h2.trans (matDeg_le_of_embed g hg 2)
      omega
    | E6 =>
      have hn3 : 3 ≤ n := by simp only [rank_E6, rank_B] at hrank; omega
      rcases h with ⟨_, _, f, _, hf⟩
      exact not_embed_E_of_degTwoNeighbors_le_one (Or.inl rfl)
        (matDegTwoNeighbors_extB_le_one hn3) (f : Fin 6 ↪ Option (Fin n))
        (fun i j ↦ by rw [← cartanMatrix_E6]; exact hf i j)
    | E7 =>
      have hn3 : 3 ≤ n := by simp only [rank_E7, rank_B] at hrank; omega
      rcases h with ⟨_, _, f, _, hf⟩
      exact not_embed_E_of_degTwoNeighbors_le_one (Or.inr (Or.inl rfl))
        (matDegTwoNeighbors_extB_le_one hn3) (f : Fin 7 ↪ Option (Fin n))
        (fun i j ↦ by rw [← cartanMatrix_E7]; exact hf i j)
    | E8 =>
      have hn3 : 3 ≤ n := by simp only [rank_E8, rank_B] at hrank; omega
      rcases h with ⟨_, _, f, _, hf⟩
      exact not_embed_E_of_degTwoNeighbors_le_one (Or.inr (Or.inr rfl))
        (matDegTwoNeighbors_extB_le_one hn3) (f : Fin 8 ↪ Option (Fin n))
        (fun i j ↦ by rw [← cartanMatrix_E8]; exact hf i j)
  | C n =>
    have hn : 3 ≤ n := valid_C.mp hpv
    cases child with
    | A m =>
      simp only [rank_A, rank_C] at hrank
      rcases eq_or_lt_of_le hrank with rfl | hlt
      · exact absurd h (not_oneStep_C_A_eq hn)
      · omega
    | C m => simpa [rank_C] using hrank
    | G2 => exact absurd h (not_oneStep_G2_of_ne (by simp))
    | B m =>
      have hm : 2 ≤ m := valid_B.mp hcv
      rcases eq_or_lt_of_le hm with rfl | hm3
      · rfl
      · rcases h with ⟨_, _, f, _, hf⟩
        let g : Fin m ↪ Option (Fin n) := f
        have hg : ∀ i j : Fin m, extMatC n (g i) (g j) = CartanMatrix.B m i j :=
          fun i j ↦ by rw [← cartanMatrix_B]; exact hf i j
        have hneg : extMatC n (g ⟨m - 2, by omega⟩) (g ⟨m - 1, by omega⟩) = -2 := by
          rw [hg]
          dsimp only [CartanMatrix.B, Matrix.of_apply]; split_ifs <;> simp_all <;> omega
        have h1 := matDeg_extC_eq_one_of_neg_two hn hneg
        have h2 := (matDeg_B_long_double_ge_two hm3).trans
          (matDeg_le_of_embed g hg ⟨m - 2, by omega⟩)
        omega
    | F4 =>
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin 4 ↪ Option (Fin n) := f
      have hg : ∀ i j : Fin 4, extMatC n (g i) (g j) = CartanMatrix.F₄ i j :=
        fun i j ↦ by rw [← cartanMatrix_F4]; exact hf i j
      have hneg : extMatC n (g 1) (g 2) = -2 := by rw [hg]; decide
      have h1 := matDeg_extC_eq_one_of_neg_two hn hneg
      have h2 : 2 ≤ matDeg CartanMatrix.F₄ 1 := by decide
      have := h2.trans (matDeg_le_of_embed g hg 1)
      omega
    | D m =>
      have hm : 4 ≤ m := valid_D.mp hcv
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin m ↪ Option (Fin n) := f
      have hg : ∀ i j : Fin m, extMatC n (g i) (g j) = CartanMatrix.D m i j :=
        fun i j ↦ by rw [← cartanMatrix_D]; exact hf i j
      have h3 := (matDeg_D_branch_ge_three hm).trans (matDeg_le_of_embed g hg ⟨m - 3, by omega⟩)
      have h2 := matDeg_extC_le_two hn (g ⟨m - 3, by omega⟩)
      omega
    | E6 =>
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin 6 ↪ Option (Fin n) := f
      have hg : ∀ i j : Fin 6, extMatC n (g i) (g j) = CartanMatrix.E 6 i j :=
        fun i j ↦ by rw [← cartanMatrix_E6]; exact hf i j
      have h3 : 3 ≤ matDeg (CartanMatrix.E 6) 3 := by decide
      have := h3.trans (matDeg_le_of_embed g hg 3)
      have h2 := matDeg_extC_le_two hn (g 3)
      omega
    | E7 =>
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin 7 ↪ Option (Fin n) := f
      have hg : ∀ i j : Fin 7, extMatC n (g i) (g j) = CartanMatrix.E 7 i j :=
        fun i j ↦ by rw [← cartanMatrix_E7]; exact hf i j
      have h3 : 3 ≤ matDeg (CartanMatrix.E 7) 3 := by decide
      have := h3.trans (matDeg_le_of_embed g hg 3)
      have h2 := matDeg_extC_le_two hn (g 3)
      omega
    | E8 =>
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin 8 ↪ Option (Fin n) := f
      have hg : ∀ i j : Fin 8, extMatC n (g i) (g j) = CartanMatrix.E 8 i j :=
        fun i j ↦ by rw [← cartanMatrix_E8]; exact hf i j
      have h3 : 3 ≤ matDeg (CartanMatrix.E 8) 3 := by decide
      have := h3.trans (matDeg_le_of_embed g hg 3)
      have h2 := matDeg_extC_le_two hn (g 3)
      omega
  | D n =>
    have hn : 4 ≤ n := valid_D.mp hpv
    have hsl := isSimplyLaced_of_oneStep h (isSimplyLaced_D n)
    cases child with
    | A m =>
      simp only [rank_A, rank_D] at hrank
      rcases eq_or_lt_of_le hrank with rfl | hlt
      · exact absurd h (not_oneStep_D_A_eq hn)
      · omega
    | D m => simpa [rank_D] using hrank
    | B _ | C _ | F4 | G2 => exact absurd hsl (by simp)
    | E6 =>
      rcases h with ⟨_, _, f, _, hf⟩
      exact not_embed_E_of_degTwoNeighbors_le_one (Or.inl rfl)
        (matDegTwoNeighbors_extD_le_one hn) (f : Fin 6 ↪ Option (Fin n))
        (fun i j ↦ by rw [← cartanMatrix_E6]; exact hf i j)
    | E7 =>
      rcases h with ⟨_, _, f, _, hf⟩
      exact not_embed_E_of_degTwoNeighbors_le_one (Or.inr (Or.inl rfl))
        (matDegTwoNeighbors_extD_le_one hn) (f : Fin 7 ↪ Option (Fin n))
        (fun i j ↦ by rw [← cartanMatrix_E7]; exact hf i j)
    | E8 =>
      rcases h with ⟨_, _, f, _, hf⟩
      exact not_embed_E_of_degTwoNeighbors_le_one (Or.inr (Or.inr rfl))
        (matDegTwoNeighbors_extD_le_one hn) (f : Fin 8 ↪ Option (Fin n))
        (fun i j ↦ by rw [← cartanMatrix_E8]; exact hf i j)
  | E6 =>
    have hsl := isSimplyLaced_of_oneStep h isSimplyLaced_E6
    cases child with
    | A m =>
      simp only [rank_A, rank_E6] at hrank
      rcases eq_or_lt_of_le hrank with rfl | hlt
      · exact absurd h not_oneStep_E6_A6
      · omega
    | D m =>
      simp only [rank_D, rank_E6] at hrank
      rcases eq_or_lt_of_le hrank with rfl | hlt
      · exact absurd h not_oneStep_E6_D6
      · omega
    | E6 => trivial
    | E7 | E8 => simp only [rank_E6, rank_E7, rank_E8] at hrank; omega
    | B _ | C _ | F4 | G2 => exact absurd hsl (by simp)
  | E7 =>
    have hsl := isSimplyLaced_of_oneStep h isSimplyLaced_E7
    cases child with
    | A m => simpa [rank_A, rank_E7] using hrank
    | D m =>
      simp only [rank_D, rank_E7] at hrank
      rcases eq_or_lt_of_le hrank with rfl | hlt
      · exact absurd h not_oneStep_E7_D7
      · omega
    | E6 | E7 => trivial
    | E8 => simp only [rank_E7, rank_E8] at hrank; omega
    | B _ | C _ | F4 | G2 => exact absurd hsl (by simp)
  | E8 =>
    have hsl := isSimplyLaced_of_oneStep h isSimplyLaced_E8
    cases child with
    | A m => simpa [rank_A, rank_E8] using hrank
    | D m => simpa [rank_D, rank_E8] using hrank
    | E6 | E7 | E8 => trivial
    | B _ | C _ | F4 | G2 => exact absurd hsl (by simp)
  | F4 =>
    cases child with
    | A m =>
      simp only [rank_A, rank_F4] at hrank
      rcases eq_or_lt_of_le hrank with rfl | hlt
      · exact absurd h not_oneStep_F4_A4
      · omega
    | B m => simpa [rank_B, rank_F4] using hrank
    | C m =>
      have hm : 3 ≤ m := valid_C.mp hcv
      simp only [rank_C, rank_F4] at hrank
      rcases eq_or_lt_of_le hrank with rfl | hlt
      · exact absurd h not_oneStep_F4_C4
      · omega
    | D m =>
      have hm : 4 ≤ m := valid_D.mp hcv
      simp only [rank_D, rank_F4] at hrank
      omega
    | F4 => trivial
    | G2 => exact absurd h (not_oneStep_G2_of_ne (by simp))
    | E6 | E7 | E8 => simp only [rank_F4, rank_E6, rank_E7, rank_E8] at hrank; omega
  | G2 =>
    cases child with
    | A m => simpa [rank_A, rank_G2] using hrank
    | G2 => trivial
    | B m =>
      have hm : 2 ≤ m := valid_B.mp hcv
      simp only [rank_B, rank_G2] at hrank
      have hm2 : m = 2 := by omega
      subst hm2
      rcases h with ⟨_, _, f, _, hf⟩
      let g : Fin 2 ↪ Option (Fin 2) := f
      have hg : ∀ i j : Fin 2, extMatG2 (g i) (g j) = CartanMatrix.B 2 i j :=
        fun i j ↦ by rw [← cartanMatrix_B]; exact hf i j
      have h01 : extMatG2 (g 0) (g 1) = -2 := by rw [hg]; decide
      have hno : ∀ u v : Option (Fin 2), extMatG2 u v ≠ -2 := by decide
      exact hno _ _ h01
    | C m => have := valid_C.mp hcv; simp only [rank_C, rank_G2] at hrank; omega
    | D m => have := valid_D.mp hcv; simp only [rank_D, rank_G2] at hrank; omega
    | E6 | E7 | E8 | F4 =>
      simp only [rank_G2, rank_E6, rank_E7, rank_E8, rank_F4] at hrank; omega

/-! #### Explicit Borel--de Siebenthal embeddings (`⇐` direction) -/


end TauCeti.DynkinType.BorelDeSiebenthal
