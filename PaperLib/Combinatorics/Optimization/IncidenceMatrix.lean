module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import PaperLib.Combinatorics.Graph.Bipartite

/-!
# Incidence Matrices, Total Unimodularity Criteria, and Bipartite Matching Polytopes

This module develops combinatorial criteria for total unimodularity, oriented incidence matrices of
directed graphs and their Laplacian factorization, the König–Hoffman–Kruskal characterization of
bipartite simple graphs via total unimodularity of unoriented incidence matrices (over arbitrary,
possibly infinite vertex types), and integrality of fractional matching polytopes:

- **Combinatorial total unimodularity criteria**: Poincaré–Veblen–Alexander signed columns and
  Heller–Tompkins row bipartitions.
- **Directed incidence matrices and Laplacians**: `Digraph.incMatrix`, zero column sums, coboundary
  evaluation, universal total unimodularity, and `D.incMatrix R * (D.incMatrix R)ᵀ = G.lapMatrix R`.
- **König odd-cycle theorem and bipartite incidence unimodularity**: equivalence on arbitrary
  vertex types between `G.IsBipartite`, even simple cycles, and total unimodularity of
  `G.incMatrix R` over every commutative ring `R`, `ℤ`, and `ℝ`.
- **Fractional matching polytopes**: `SimpleGraph.fractionalMatchingPolytope`, bipartite vertex
  integrality and integer-hull exactness, and `K₃` sharpness via `SimpleGraph.k3HalfMatching`.

## Main declarations
- `Matrix.isTotallyUnimodular_of_col_signed`, `Matrix.isTotallyUnimodular_of_row_bipartition`:
  Poincaré–Veblen–Alexander signed-column criterion and Heller–Tompkins row-bipartition criterion.
- `Digraph.incMatrix`, `Digraph.sum_incMatrix_col`, `Digraph.incMatrix_transpose_mulVec_apply`,
  `Digraph.isTotallyUnimodular_incMatrix`,
  `Digraph.IsOrientationOf.incMatrix_mul_transpose_eq_lapMatrix`: oriented incidence matrix and
  graph Laplacian factorization.
- `SimpleGraph.IsBipartite.isTotallyUnimodular_incMatrix`,
  `SimpleGraph.isTotallyUnimodular_incMatrix_int_iff`,
  `SimpleGraph.isTotallyUnimodular_incMatrix_real_iff`, `SimpleGraph.bipartite_incMatrix_tfae`:
  bipartite incidence total unimodularity and König–Hoffman–Kruskal equivalence.
- `SimpleGraph.fractionalMatchingPolytope`,
  `SimpleGraph.IsBipartite.extremePoints_fractionalMatchingPolytope_subset_intPoints`,
  `SimpleGraph.IsBipartite.integerHull_fractionalMatchingPolytope_eq`, `SimpleGraph.k3HalfMatching`:
  fractional matching polytope integrality and `K₃` sharpness.
-/

@[expose] public section

open scoped Matrix

/-! ### Total unimodularity criteria: Poincaré–Veblen–Alexander, Heller–Tompkins -/

namespace Matrix
section Criteria

private lemma eq_one_or_eq_neg_one_of_mem_range_signType_cast {z : ℤ}
    (hs : z ∈ Set.range SignType.cast) (hne : z ≠ 0) : z = 1 ∨ z = -1 := by
  obtain ⟨s, rfl⟩ := hs; cases s; exacts [False.elim (hne rfl), .inr rfl, .inl rfl]

/-- **Poincaré–Veblen–Alexander total unimodularity criterion.** An integer matrix `A` with entries
in `{-1, 0, 1}` such that each column contains at most one `+1` and at most one `-1` is totally
unimodular. -/
theorem isTotallyUnimodular_of_col_signed {m n : Type*} {A : Matrix m n ℤ}
    (hsign : ∀ i j, A i j ∈ Set.range SignType.cast)
    (hpos : ∀ j i₁ i₂, A i₁ j = 1 → A i₂ j = 1 → i₁ = i₂)
    (hneg : ∀ j i₁ i₂, A i₁ j = -1 → A i₂ j = -1 → i₁ = i₂) :
    A.IsTotallyUnimodular := by
  intro k f g hf hg
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := A.submatrix f g
    change B.det ∈ Set.range SignType.cast
    by_cases hex : ∃ j : Fin (k + 1), ∀ i₁ i₂ : Fin (k + 1), B i₁ j ≠ 0 → B i₂ j ≠ 0 → i₁ = i₂
    · obtain ⟨j, hj⟩ := hex
      by_cases hall0 : ∀ i : Fin (k + 1), B i j = 0
      · exact ⟨0, by simp [det_eq_zero_of_column_eq_zero j hall0]⟩
      · push Not at hall0; obtain ⟨i₀, hi₀⟩ := hall0
        rw [det_succ_column B j, Finset.sum_eq_single i₀]
        · change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
          have hneg1 : (-1 : ℤ) ∈ MonoidHom.mrange SignType.castHom.toMonoidHom := ⟨-1, rfl⟩
          refine mul_mem (mul_mem (pow_mem hneg1 _) (hsign (f i₀) (g j))) ?_
          exact ih (f ∘ i₀.succAbove) (g ∘ j.succAbove)
            (hf.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective)
        · intro i _ hne
          have hBi0 : B i j = 0 := by by_contra hBi; exact hne (hj i i₀ hBi hi₀)
          simp [hBi0]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))
    · push Not at hex
      have hsum0 : Bᵀ *ᵥ (1 : Fin (k + 1) → ℤ) = 0 := by
        ext j
        obtain ⟨i₁, i₂, hi₁, hi₂, hne12⟩ := hex j
        have hB1 := eq_one_or_eq_neg_one_of_mem_range_signType_cast (hsign (f i₁) (g j)) hi₁
        have hB2 := eq_one_or_eq_neg_one_of_mem_range_signType_cast (hsign (f i₂) (g j)) hi₂
        have hopp : (B i₁ j = 1 ∧ B i₂ j = -1) ∨ (B i₁ j = -1 ∧ B i₂ j = 1) := by
          rcases hB1 with h1 | h1 <;> rcases hB2 with h2 | h2
          exacts [False.elim (hne12 (hf (hpos (g j) (f i₁) (f i₂) h1 h2))), .inl ⟨h1, h2⟩,
            .inr ⟨h1, h2⟩, False.elim (hne12 (hf (hneg (g j) (f i₁) (f i₂) h1 h2)))]
        have hother (i : Fin (k + 1)) (hi1 : i ≠ i₁) (hi2 : i ≠ i₂) : B i j = 0 := by
          by_contra hBi
          have hBi' := eq_one_or_eq_neg_one_of_mem_range_signType_cast (hsign (f i) (g j)) hBi
          rcases hopp with ⟨hp, hn⟩ | ⟨hn, hp⟩ <;> rcases hBi' with h | h
          exacts [hi1 (hf (hpos (g j) (f i) (f i₁) h hp)), hi2 (hf (hneg (g j) (f i) (f i₂) h hn)),
            hi2 (hf (hpos (g j) (f i) (f i₂) h hp)), hi1 (hf (hneg (g j) (f i) (f i₁) h hn))]
        simp only [mulVec, dotProduct, transpose_apply, Pi.one_apply, mul_one, Pi.zero_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i₂⟩),
          Finset.sum_eq_zero]
        · rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · intro i hi
          rcases Finset.mem_erase.mp hi with ⟨hi2, hi'⟩
          exact hother i (Finset.mem_erase.mp hi').1 hi2
      have hdetT : Bᵀ.det = 0 :=
        det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hsum0 (i := 0) (by simp)
      rw [det_transpose] at hdetT; exact ⟨0, by simp [hdetT]⟩

/-- Casting an integer matrix satisfying the Poincaré–Veblen–Alexander criterion into any
commutative ring `R` yields a totally unimodular matrix over `R`. -/
theorem isTotallyUnimodular_map_intCast_of_col_signed (R : Type*) [CommRing R] {m n : Type*}
    {A : Matrix m n ℤ} (hsign : ∀ i j, A i j ∈ Set.range SignType.cast)
    (hpos : ∀ j i₁ i₂, A i₁ j = 1 → A i₂ j = 1 → i₁ = i₂)
    (hneg : ∀ j i₁ i₂, A i₁ j = -1 → A i₂ j = -1 → i₁ = i₂) :
    (A.map (Int.castRingHom R)).IsTotallyUnimodular :=
  (isTotallyUnimodular_of_col_signed hsign hpos hneg).map (Int.castRingHom R)

private lemma row_eq_of_scaled_eq {m n : Type*} {A : Matrix m n ℤ}
    (hsign : ∀ i j, A i j ∈ Set.range SignType.cast)
    (hcol : ∀ j i₁ i₂ i₃, A i₁ j ≠ 0 → A i₂ j ≠ 0 → A i₃ j ≠ 0 →
      i₁ = i₂ ∨ i₁ = i₃ ∨ i₂ = i₃)
    (S : Set m) [DecidablePred (· ∈ S)]
    (hsame : ∀ j i₁ i₂, i₁ ≠ i₂ → A i₁ j ≠ 0 → A i₁ j = A i₂ j → (i₁ ∈ S ↔ i₂ ∉ S))
    (hopp : ∀ j i₁ i₂, i₁ ≠ i₂ → A i₁ j ≠ 0 → A i₁ j = -A i₂ j → (i₁ ∈ S ↔ i₂ ∈ S))
    {c : ℤ} (hc : c = 1 ∨ c = -1) {j : n} {i₁ i₂ : m}
    (h1 : ((if i₁ ∈ S then (1 : SignType) else -1 : SignType) : ℤ) * A i₁ j = c)
    (h2 : ((if i₂ ∈ S then (1 : SignType) else -1 : SignType) : ℤ) * A i₂ j = c) :
    i₁ = i₂ := by
  by_contra hne
  have hAi1_ne : A i₁ j ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; rcases hc with rfl | rfl <;> norm_num at h1
  have hAi2_ne : A i₂ j ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h2; rcases hc with rfl | rfl <;> norm_num at h2
  have h3 := hcol j i₁ i₂ i₂ hAi1_ne hAi2_ne hAi2_ne
  have h1_or := eq_one_or_eq_neg_one_of_mem_range_signType_cast (hsign i₁ j) hAi1_ne
  have h2_or := eq_one_or_eq_neg_one_of_mem_range_signType_cast (hsign i₂ j) hAi2_ne
  have hrel : A i₁ j = A i₂ j ∨ A i₁ j = -A i₂ j := by
    rcases h1_or with ha | ha <;> rcases h2_or with hb | hb <;> omega
  by_cases hi1 : i₁ ∈ S <;> by_cases hi2 : i₂ ∈ S
  · simp only [hi1, hi2, ↓reduceIte, SignType.coe_one, one_mul] at h1 h2
    exact (hsame j i₁ i₂ hne hAi1_ne (h1.trans h2.symm)).mp hi1
      ((h3.resolve_left hne |>.resolve_left hne) ▸ hi2)
  · simp only [hi1, hi2, ↓reduceIte, SignType.coe_one, SignType.coe_neg, one_mul,
      neg_one_mul] at h1 h2
    exact hi2 ((hopp j i₁ i₂ hne hAi1_ne (hrel.resolve_left (by omega))).mp hi1)
  · simp only [hi1, hi2, ↓reduceIte, SignType.coe_one, SignType.coe_neg, one_mul,
      neg_one_mul] at h1 h2
    exact hi1 ((hopp j i₁ i₂ hne hAi1_ne (hrel.resolve_left (by omega))).mpr hi2)
  · simp only [hi1, hi2, ↓reduceIte, SignType.coe_neg, SignType.coe_one, neg_one_mul] at h1 h2
    exact hi1 ((hsame j i₁ i₂ hne hAi1_ne (hrel.resolve_right (by omega))).mpr hi2)

/-- **Heller–Tompkins row-bipartition criterion.** An integer matrix `A` with entries in
`{-1, 0, 1}`, at most two nonzero entries per column, and a row subset `S : Set m` placing equal
nonzero entries of any column on opposite sides of `(S, Sᶜ)` and opposite nonzero entries on the
same side is totally unimodular. -/
theorem isTotallyUnimodular_of_row_bipartition {m n : Type*} {A : Matrix m n ℤ}
    (hsign : ∀ i j, A i j ∈ Set.range SignType.cast)
    (hcol : ∀ j i₁ i₂ i₃, A i₁ j ≠ 0 → A i₂ j ≠ 0 → A i₃ j ≠ 0 →
      i₁ = i₂ ∨ i₁ = i₃ ∨ i₂ = i₃)
    (S : Set m)
    (hsame : ∀ j i₁ i₂, i₁ ≠ i₂ → A i₁ j ≠ 0 → A i₁ j = A i₂ j → (i₁ ∈ S ↔ i₂ ∉ S))
    (hopp : ∀ j i₁ i₂, i₁ ≠ i₂ → A i₁ j ≠ 0 → A i₁ j = -A i₂ j → (i₁ ∈ S ↔ i₂ ∈ S)) :
    A.IsTotallyUnimodular := by
  classical
  let s : m → SignType := fun i ↦ if i ∈ S then 1 else -1
  let A' : Matrix m n ℤ := of fun i j ↦ (s i : ℤ) * A i j
  have hA_recover : A = of fun i j ↦ (s i : ℤ) * A' i j := by
    ext i j; by_cases hi : i ∈ S <;> simp [A', s, hi]
  have hA'_tu : A'.IsTotallyUnimodular := by
    refine isTotallyUnimodular_of_col_signed (fun i j ↦ ?_)
      (fun j i₁ i₂ h1 h2 ↦ row_eq_of_scaled_eq hsign hcol S hsame hopp (.inl rfl) h1 h2)
      (fun j i₁ i₂ h1 h2 ↦ row_eq_of_scaled_eq hsign hcol S hsame hopp (.inr rfl) h1 h2)
    obtain ⟨t, ht⟩ := hsign i j
    exact ⟨s i * t, by simp [A', ← ht]⟩
  rw [hA_recover]; exact hA'_tu.mul_row_sign s

/-- Casting an integer matrix satisfying the Heller–Tompkins criterion into any commutative ring `R`
yields a totally unimodular matrix over `R`. -/
theorem isTotallyUnimodular_map_intCast_of_row_bipartition (R : Type*) [CommRing R] {m n : Type*}
    {A : Matrix m n ℤ} (hsign : ∀ i j, A i j ∈ Set.range SignType.cast)
    (hcol : ∀ j i₁ i₂ i₃, A i₁ j ≠ 0 → A i₂ j ≠ 0 → A i₃ j ≠ 0 → i₁ = i₂ ∨ i₁ = i₃ ∨ i₂ = i₃)
    (S : Set m) (hsame : ∀ j i₁ i₂, i₁ ≠ i₂ → A i₁ j ≠ 0 → A i₁ j = A i₂ j → (i₁ ∈ S ↔ i₂ ∉ S))
    (hopp : ∀ j i₁ i₂, i₁ ≠ i₂ → A i₁ j ≠ 0 → A i₁ j = -A i₂ j → (i₁ ∈ S ↔ i₂ ∈ S)) :
    (A.map (Int.castRingHom R)).IsTotallyUnimodular :=
  (isTotallyUnimodular_of_row_bipartition hsign hcol S hsame hopp).map (Int.castRingHom R)

end Criteria
end Matrix

/-! ### Oriented incidence matrix of a digraph, total unimodularity, and graph Laplacians -/

namespace Digraph
section IncMatrix
variable {V : Type*}

/-- The oriented vertex-arc incidence matrix of a digraph `D : Digraph V` over a ring `R`, indexed
by `V × (V × V)`: for each non-loop arc `e = (u, v)` (`D.Adj u v ∧ u ≠ v`), the column `e` has `+1`
at head `w = v`, `-1` at tail `w = u`, and `0` elsewhere; non-arcs and loops give zero columns. -/
def incMatrix (R : Type*) [Ring R] (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] :
    Matrix V (V × V) R :=
  Matrix.of fun w e ↦
    if D.Adj e.1 e.2 ∧ e.1 ≠ e.2 then (if w = e.2 then 1 else if w = e.1 then -1 else 0) else 0

/-- Definitional equality for `Digraph.incMatrix`. -/
lemma incMatrix_def (R : Type*) [Ring R] (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] :
    D.incMatrix R = Matrix.of fun w e ↦
      if D.Adj e.1 e.2 ∧ e.1 ≠ e.2 then
        (if w = e.2 then 1 else if w = e.1 then -1 else 0) else 0 := rfl

/-- Entrywise evaluation of `Digraph.incMatrix`. -/
@[simp, grind =] theorem incMatrix_apply (R : Type*) [Ring R] (D : Digraph V) [DecidableEq V]
    [DecidableRel D.Adj] (w : V) (e : V × V) :
    D.incMatrix R w e =
      if D.Adj e.1 e.2 ∧ e.1 ≠ e.2 then
        (if w = e.2 then 1 else if w = e.1 then -1 else 0) else 0 := rfl

/-- Mapping `D.incMatrix ℤ` along `Int.castRingHom R` recovers `D.incMatrix R`. -/
theorem map_intCast_incMatrix (R : Type*) [Ring R] (D : Digraph V) [DecidableEq V]
    [DecidableRel D.Adj] :
    (D.incMatrix ℤ).map (Int.castRingHom R) = D.incMatrix R := by
  ext w e
  by_cases he : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
  · by_cases hw2 : w = e.2
    · simp [he, hw2]
    · by_cases hw1 : w = e.1 <;> simp [he, hw2, hw1]
  · simp [he]

/-- Every column of `D.incMatrix R` over a finite vertex type sums to `0`. -/
theorem sum_incMatrix_col [Fintype V] (R : Type*) [Ring R] (D : Digraph V)
    [DecidableEq V] [DecidableRel D.Adj] (e : V × V) :
    ∑ w : V, D.incMatrix R w e = 0 := by
  by_cases he : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.2),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he.2, Finset.mem_univ e.1⟩),
      Finset.sum_eq_zero]
    · simp [he]
    · intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hw1, hw'⟩
      simp [he, hw1, (Finset.mem_erase.mp hw').1]
  · simp [he]

/-- The transpose `(D.incMatrix R)ᵀ` acts as the discrete coboundary operator sending a vertex
potential `x : V → R` to `x e.2 - x e.1` on each non-loop arc `e` and `0` elsewhere. -/
theorem incMatrix_transpose_mulVec_apply [Fintype V] (R : Type*) [Ring R] (D : Digraph V)
    [DecidableEq V] [DecidableRel D.Adj] (x : V → R) (e : V × V) :
    ((D.incMatrix R)ᵀ *ᵥ x) e = if D.Adj e.1 e.2 ∧ e.1 ≠ e.2 then x e.2 - x e.1 else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  by_cases he : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.2),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he.2, Finset.mem_univ e.1⟩),
      Finset.sum_eq_zero]
    · simp [he, sub_eq_add_neg]
    · intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hw1, hw'⟩
      simp [he, hw1, (Finset.mem_erase.mp hw').1]
  · simp [he]

/-- **Poincaré's theorem on directed incidence matrices.** For any digraph `D` on an arbitrary
(possibly infinite) vertex type `V` and any commutative ring `R`, the oriented incidence matrix
`D.incMatrix R` is totally unimodular. -/
theorem isTotallyUnimodular_incMatrix (R : Type*) [CommRing R] (D : Digraph V)
    [DecidableEq V] [DecidableRel D.Adj] :
    (D.incMatrix R).IsTotallyUnimodular := by
  have head_eq {e : V × V} {w : V} (h : D.incMatrix ℤ w e = 1) : w = e.2 := by
    by_contra hne
    by_cases he : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
    · by_cases hw1 : w = e.1 <;> simp [he, hne, hw1] at h
    · simp [he] at h
  have tail_eq {e : V × V} {w : V} (h : D.incMatrix ℤ w e = -1) : w = e.1 := by
    by_contra hne
    by_cases he : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
    · by_cases hw2 : w = e.2 <;> simp [he, hne, hw2] at h
    · simp [he] at h
  rw [← D.map_intCast_incMatrix R]
  refine Matrix.isTotallyUnimodular_map_intCast_of_col_signed R ?_
    (fun _ _ _ h1 h2 ↦ (head_eq h1).trans (head_eq h2).symm)
    (fun _ _ _ h1 h2 ↦ (tail_eq h1).trans (tail_eq h2).symm)
  intro w e; by_cases he : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
  · by_cases hw2 : w = e.2
    · exact ⟨1, by simp [he, hw2]⟩
    · by_cases hw1 : w = e.1
      exacts [⟨-1, by simp [he, hw1]⟩, ⟨0, by simp [he, hw2, hw1]⟩]
  · exact ⟨0, by simp [he]⟩

private lemma sum_incMatrix_mul_of_adj [Fintype V] [DecidableEq V] (R : Type*) [CommRing R]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {u v : V} (huv : u ≠ v) (hadj : D.Adj u v) :
    ∑ e : V × V, D.incMatrix R u e * D.incMatrix R v e = -1 := by
  rw [Finset.sum_eq_single (u, v)]
  · simp [hadj, huv]
  · intro e _ hne
    by_cases he : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
    · by_cases hu2 : u = e.2
      · by_cases hv2 : v = e.2
        · exact False.elim (huv (hu2.trans hv2.symm))
        · by_cases hv1 : v = e.1
          · exact False.elim (hD.isOriented.not_adj_symm hadj (hv1 ▸ hu2 ▸ he.1))
          · simp [he, hu2, hv2, hv1]
      · by_cases hu1 : u = e.1
        · by_cases hv2 : v = e.2
          · exact False.elim (hne (Prod.ext hu1.symm hv2.symm))
          · by_cases hv1 : v = e.1
            · exact False.elim (huv (hu1.trans hv1.symm))
            · simp [he, hu1, hv2, hv1]
        · simp [he, hu2, hu1]
    · simp [he]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- **Oriented incidence factorization of the graph Laplacian.** For any orientation `D` of a finite
simple graph `G` (`D.IsOrientationOf G`) and any commutative ring `R`, the Gram product
`D.incMatrix R * (D.incMatrix R)ᵀ` equals `G.lapMatrix R`. -/
theorem IsOrientationOf.incMatrix_mul_transpose_eq_lapMatrix [Fintype V] [DecidableEq V]
    (R : Type*) [CommRing R] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G) :
    D.incMatrix R * (D.incMatrix R)ᵀ = G.lapMatrix R := by
  ext u v
  rw [Matrix.mul_apply, SimpleGraph.lapMatrix]
  rcases eq_or_ne u v with rfl | huv
  · simp only [Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply_eq,
      SimpleGraph.adjMatrix_apply, G.loopless.irrefl u, ↓reduceIte, sub_zero,
      Matrix.transpose_apply]
    have hsq (e : V × V) :
        D.incMatrix R u e * D.incMatrix R u e =
          if D.Adj e.1 e.2 ∧ (u = e.2 ∨ u = e.1) then 1 else 0 := by
      by_cases hadj : D.Adj e.1 e.2
      · have hne : e.1 ≠ e.2 := hD.isLoopless.ne_of_adj hadj
        by_cases hu2 : u = e.2
        · simp [hadj, hne, hu2]
        · by_cases hu1 : u = e.1 <;> simp [hadj, hne, hu2, hu1]
      · simp [hadj]
    simp_rw [hsq, Finset.sum_boole, SimpleGraph.degree_eq_sum_if_adj (G := G) (R := R) u,
      Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun (e : V × V) _ ↦ if u = e.2 then e.1 else e.2)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun w hw ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rcases he with ⟨hadj, rfl | rfl⟩
      · simp only [↓reduceIte]; exact (hD.adj_of_adj hadj).symm
      · simp [hD.isLoopless.ne_of_adj hadj, hD.adj_of_adj hadj]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      rcases he₁ with ⟨hadj₁, hu₁2 | hu₁1⟩ <;> rcases he₂ with ⟨hadj₂, hu₂2 | hu₂1⟩
      · have h1 : (if u = e₁.2 then e₁.1 else e₁.2) = e₁.1 := by simp [hu₁2]
        have h2 : (if u = e₂.2 then e₂.1 else e₂.2) = e₂.1 := by simp [hu₂2]
        exact Prod.ext (h1 ▸ h2 ▸ heq) (hu₁2.symm.trans hu₂2)
      · have h1 : (if u = e₁.2 then e₁.1 else e₁.2) = e₁.1 := by simp [hu₁2]
        have h2 : (if u = e₂.2 then e₂.1 else e₂.2) = e₂.2 := by
          simp [hu₂1, hD.isLoopless.ne_of_adj hadj₂]
        exact False.elim (hD.isOriented.not_adj_symm hadj₁ (hu₁2 ▸ (h1 ▸ h2 ▸ heq) ▸ hu₂1 ▸ hadj₂))
      · have h1 : (if u = e₁.2 then e₁.1 else e₁.2) = e₁.2 := by
          simp [hu₁1, hD.isLoopless.ne_of_adj hadj₁]
        have h2 : (if u = e₂.2 then e₂.1 else e₂.2) = e₂.1 := by simp [hu₂2]
        exact False.elim (hD.isOriented.not_adj_symm hadj₁ (hu₁1 ▸ (h1 ▸ h2 ▸ heq) ▸ hu₂2 ▸ hadj₂))
      · have h1 : (if u = e₁.2 then e₁.1 else e₁.2) = e₁.2 := by
          simp [hu₁1, hD.isLoopless.ne_of_adj hadj₁]
        have h2 : (if u = e₂.2 then e₂.1 else e₂.2) = e₂.2 := by
          simp [hu₂1, hD.isLoopless.ne_of_adj hadj₂]
        exact Prod.ext (hu₁1.symm.trans hu₂1) (h1 ▸ h2 ▸ heq)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hD.adj_or_adj_of_adj hw with hadj | hadj
      · exact ⟨(u, w), ⟨hadj, .inr rfl⟩, by simp [hD.isLoopless.ne_of_adj hadj]⟩
      · exact ⟨(w, u), ⟨hadj, .inl rfl⟩, by simp⟩
  · simp only [Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ huv, zero_sub,
      SimpleGraph.adjMatrix_apply, Matrix.transpose_apply]
    by_cases hadjG : G.Adj u v
    · simp only [hadjG, ↓reduceIte]
      rcases hD.adj_or_adj_of_adj hadjG with hadj | hadj
      · exact sum_incMatrix_mul_of_adj R hD huv hadj
      · rw [Finset.sum_congr rfl fun e _ ↦ mul_comm (D.incMatrix R u e) (D.incMatrix R v e)]
        exact sum_incMatrix_mul_of_adj R hD huv.symm hadj
    · simp only [hadjG, ↓reduceIte, neg_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases he : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
      · have hadj_e : G.Adj e.1 e.2 := hD.adj_of_adj he.1
        by_cases hu : u = e.2 ∨ u = e.1
        · by_cases hv : v = e.2 ∨ v = e.1
          · exfalso
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            exacts [huv rfl, hadjG hadj_e.symm, hadjG hadj_e, huv rfl]
          · rcases not_or.mp hv with ⟨hv2, hv1⟩; simp [he, hv2, hv1]
        · rcases not_or.mp hu with ⟨hu2, hu1⟩; simp [he, hu2, hu1]
      · simp [he]

end IncMatrix
end Digraph

/-! ### König's odd-cycle theorem and bipartite incidence matrix total unimodularity -/

namespace SimpleGraph
section BipartiteIncMatrix
variable {V : Type*}

/-- Mapping `G.incMatrix ℤ` along `Int.castRingHom R` recovers `G.incMatrix R`. -/
theorem map_intCast_incMatrix (R : Type*) [Ring R] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    (G.incMatrix ℤ).map (Int.castRingHom R) = G.incMatrix R := by
  ext v e; by_cases he : e ∈ G.incidenceSet v <;> simp [incMatrix_apply', he]

/-- For any bipartite simple graph `G` on an arbitrary vertex type `V` and any commutative ring `R`,
the unoriented incidence matrix `G.incMatrix R` is totally unimodular. -/
theorem IsBipartite.isTotallyUnimodular_incMatrix {G : SimpleGraph V} (R : Type*) [CommRing R]
    [DecidableEq V] [DecidableRel G.Adj] (hG : G.IsBipartite) :
    (G.incMatrix R).IsTotallyUnimodular := by
  obtain ⟨S, T, hST⟩ := hG.exists_isBipartiteWith
  rw [← G.map_intCast_incMatrix R]
  refine Matrix.isTotallyUnimodular_map_intCast_of_row_bipartition R ?_ ?_ S ?_ ?_
  · intro v e; by_cases he : e ∈ G.incidenceSet v
    exacts [⟨1, by simp [incMatrix_apply', he]⟩, ⟨0, by simp [incMatrix_apply', he]⟩]
  · intro e v₁ v₂ v₃ hv₁ hv₂ hv₃
    rw [ne_eq, incMatrix_apply_eq_zero_iff, not_not] at hv₁ hv₂ hv₃
    induction e with
    | h a b =>
      have hm₁ : v₁ = a ∨ v₁ = b := by simpa using hv₁.2
      have hm₂ : v₂ = a ∨ v₂ = b := by simpa using hv₂.2
      have hm₃ : v₃ = a ∨ v₃ = b := by simpa using hv₃.2
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
        rcases hm₃ with rfl | rfl <;> tauto
  · intro e v₁ v₂ hne hv₁ heq
    have hv₂ : G.incMatrix ℤ v₂ e ≠ 0 := heq ▸ hv₁
    rw [ne_eq, incMatrix_apply_eq_zero_iff, not_not] at hv₁ hv₂
    have hadj : G.Adj v₁ v₂ := by
      induction e with
      | h a b =>
        have hab : G.Adj a b := (G.mem_edgeSet).mp hv₁.1
        have hm₁ : v₁ = a ∨ v₁ = b := by simpa using hv₁.2
        have hm₂ : v₂ = a ∨ v₂ = b := by simpa using hv₂.2
        rcases hm₁ with h1 | h1 <;> rcases hm₂ with h2 | h2
        exacts [False.elim (hne (h1.trans h2.symm)), h1 ▸ h2 ▸ hab,
          h1 ▸ h2 ▸ hab.symm, False.elim (hne (h1.trans h2.symm))]
    refine ⟨fun hv₁S hv₂S ↦ Set.disjoint_left.mp hST.disjoint hv₂S (hST.mem_of_mem_adj hv₁S hadj),
      fun hv₂nS ↦ ?_⟩
    rcases hST.mem_of_adj hadj with ⟨hv₁S, _⟩ | ⟨_, hv₂S⟩
    exacts [hv₁S, False.elim (hv₂nS hv₂S)]
  · intro e v₁ v₂ _ hv₁ hopp
    have hv₁_eq : G.incMatrix ℤ v₁ e = 1 := by
      rw [ne_eq, incMatrix_apply_eq_zero_iff, not_not] at hv₁
      exact G.incMatrix_of_mem_incidenceSet hv₁
    have hv₂_nonneg : 0 ≤ G.incMatrix ℤ v₂ e := by
      by_cases he : e ∈ G.incidenceSet v₂ <;> simp [incMatrix_apply', he]
    omega

private lemma det_odd_cycle_model {m : ℕ} (hm : 1 ≤ m) :
    (Matrix.of fun i j : Fin (2 * m + 1) ↦
      if i = j ∨ i = finRotate (2 * m + 1) j then (1 : ℤ) else 0).det = 2 := by
  have hrot_ne_self (x : Fin (2 * m + 1)) : finRotate (2 * m + 1) x ≠ x := by
    intro heq
    by_cases hlt : x.val < 2 * m
    · have hr : finRotate (2 * m + 1) x = ⟨x.val + 1, by omega⟩ := finRotate_of_lt hlt
      have hval := congrArg Fin.val heq; rw [hr] at hval; dsimp at hval; omega
    · have hx_last : x = Fin.last (2 * m) := Fin.ext (by simp; omega)
      rw [hx_last, finRotate_last] at heq; have hval := congrArg Fin.val heq; simp at hval; omega
  have hrot_ne_one : finRotate (2 * m + 1) ≠ (1 : Equiv.Perm (Fin (2 * m + 1))) := fun h ↦
    hrot_ne_self ⟨0, by omega⟩ (by rw [h]; rfl)
  have hperm (σ : Equiv.Perm (Fin (2 * m + 1)))
      (hσ : ∀ j : Fin (2 * m + 1), σ j = j ∨ σ j = finRotate (2 * m + 1) j) :
      σ = 1 ∨ σ = finRotate (2 * m + 1) := by
    by_cases hex : ∃ j₀ : Fin (2 * m + 1), σ j₀ = j₀
    · refine .inl (Equiv.ext fun j ↦ ?_)
      obtain ⟨j₀, hj₀⟩ := hex
      have hstep : ∀ x : Fin (2 * m + 1),
          σ (finRotate (2 * m + 1) x) = finRotate (2 * m + 1) x → σ x = x := fun x hfx ↦
        (hσ x).elim id fun hx ↦ False.elim (hrot_ne_self x (σ.injective (hx.trans hfx.symm)).symm)
      have hfwd : ∀ x : Fin (2 * m + 1),
          σ x = x → σ (finRotate (2 * m + 1) x) = finRotate (2 * m + 1) x := by
        intro x hx; obtain ⟨z, hz⟩ := σ.surjective (finRotate (2 * m + 1) x)
        rcases hσ z with hz1 | hz2
        · exact (hz1.symm.trans hz) ▸ hz
        · have hzx : z = x := (finRotate (2 * m + 1)).injective (hz2.symm.trans hz)
          exact False.elim (hrot_ne_self x ((hzx ▸ hz).symm.trans hx))
      have hdown : ∀ d : ℕ, (hd : d ≤ j₀.val) →
          σ ⟨j₀.val - d, by omega⟩ = ⟨j₀.val - d, by omega⟩ := by
        intro d; induction d with
        | zero => intro _; simpa using hj₀
        | succ d ih =>
          intro hd; apply hstep; rw [finRotate_of_lt (by omega : j₀.val - (d + 1) < 2 * m)]
          have heq :
              (⟨j₀.val - (d + 1) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨j₀.val - d, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact ih (by omega)
      have hup : ∀ k : ℕ, (hk : k < 2 * m + 1) → σ ⟨k, hk⟩ = ⟨k, hk⟩ := by
        intro k; induction k with
        | zero => intro _; simpa using hdown j₀.val le_rfl
        | succ k ih =>
          intro hk; rw [← finRotate_of_lt (by omega : k < 2 * m)]; exact hfwd _ (ih (by omega))
      exact hup j.val j.isLt
    · push Not at hex; exact .inr (Equiv.ext fun j ↦ (hσ j).resolve_left (hex j))
  rw [Matrix.det_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin (2 * m + 1)))),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hrot_ne_one, Finset.mem_univ (finRotate (2 * m + 1))⟩),
    Finset.sum_eq_zero]
  · have hterm1 :
        Equiv.Perm.sign (1 : Equiv.Perm (Fin (2 * m + 1))) •
          ∏ i : Fin (2 * m + 1),
            (Matrix.of fun r c : Fin (2 * m + 1) ↦
              if r = c ∨ r = finRotate (2 * m + 1) c then (1 : ℤ) else 0)
              ((1 : Equiv.Perm (Fin (2 * m + 1))) i) i = 1 := by simp
    have hsign_rot : Equiv.Perm.sign (finRotate (2 * m + 1)) = 1 := by
      rw [sign_finRotate, show 2 * m + 1 - 1 = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
    have hterm2 :
        Equiv.Perm.sign (finRotate (2 * m + 1)) •
          ∏ i : Fin (2 * m + 1),
            (Matrix.of fun r c : Fin (2 * m + 1) ↦
              if r = c ∨ r = finRotate (2 * m + 1) c then (1 : ℤ) else 0)
              (finRotate (2 * m + 1) i) i = 1 := by
      rw [hsign_rot, one_smul]; exact Finset.prod_eq_one fun i _ ↦ by simp
    rw [hterm1, hterm2]; norm_num
  · intro σ hσ_mem
    rcases Finset.mem_erase.mp hσ_mem with ⟨hσ_ne_rot, hσ_mem'⟩
    have hnot : ¬ ∀ j : Fin (2 * m + 1), σ j = j ∨ σ j = finRotate (2 * m + 1) j := fun hall ↦
      (hperm σ hall).elim (Finset.mem_erase.mp hσ_mem').1 hσ_ne_rot
    push Not at hnot; obtain ⟨j, hj1, hj2⟩ := hnot
    have hprod0 :
        (∏ i : Fin (2 * m + 1),
          (Matrix.of fun r c : Fin (2 * m + 1) ↦
            if r = c ∨ r = finRotate (2 * m + 1) c then (1 : ℤ) else 0) (σ i) i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [Matrix.of_apply, ite_eq_right_iff]
      rintro (h | h); exacts [False.elim (hj1 h), False.elim (hj2 h)]
    rw [hprod0, smul_zero]

/-- For any odd simple cycle `c : G.Walk u u` of length `2 * m + 1`, the square submatrix of
`G.incMatrix ℤ` indexed by the cycle vertices `i ↦ c.getVert i.val` and cycle edges
`j ↦ s(c.getVert j.val, c.getVert (j.val + 1))` has determinant `2`. -/
theorem det_incMatrix_odd_cycle_submatrix [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} {c : G.Walk u u} (hc : c.IsCycle) {m : ℕ}
    (hlen : c.length = 2 * m + 1) :
    ((G.incMatrix ℤ).submatrix (fun i : Fin (2 * m + 1) ↦ c.getVert i.val)
      (fun j : Fin (2 * m + 1) ↦ s(c.getVert j.val, c.getVert (j.val + 1)))).det = 2 := by
  have hm : 1 ≤ m := by have h3 := hc.three_le_length; omega
  have hf_inj : Function.Injective (fun i : Fin (2 * m + 1) ↦ c.getVert i.val) := fun i₁ i₂ heq ↦
    Fin.ext (hc.getVert_injOn' (by simp [hlen]; omega) (by simp [hlen]; omega) heq)
  have hrot_vert (j : Fin (2 * m + 1)) :
      c.getVert (j.val + 1) = c.getVert (finRotate (2 * m + 1) j).val := by
    by_cases hlt : j.val < 2 * m
    · have hr : finRotate (2 * m + 1) ⟨j.val, j.isLt⟩ = ⟨j.val + 1, by omega⟩ :=
        finRotate_of_lt hlt
      simpa using congrArg (fun x : Fin (2 * m + 1) ↦ c.getVert x.val) hr.symm
    · have hj_last : j = Fin.last (2 * m) := Fin.ext (by simp; omega)
      rw [hj_last, finRotate_last]; simp only [Fin.val_last, Fin.val_zero]
      rw [show 2 * m + 1 = c.length from hlen.symm, c.getVert_length, c.getVert_zero]
  have hsub :
      (G.incMatrix ℤ).submatrix (fun i : Fin (2 * m + 1) ↦ c.getVert i.val)
        (fun j : Fin (2 * m + 1) ↦ s(c.getVert j.val, c.getVert (j.val + 1))) =
        Matrix.of fun i j : Fin (2 * m + 1) ↦
          if i = j ∨ i = finRotate (2 * m + 1) j then (1 : ℤ) else 0 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, incMatrix_apply', mk'_mem_incidenceSet_iff]
    have hadj : G.Adj (c.getVert j.val) (c.getVert (j.val + 1)) := c.adj_getVert_succ (by omega)
    rw [hrot_vert j] at hadj ⊢; simp only [hadj, true_and, hf_inj.eq_iff]
  rw [hsub]; exact det_odd_cycle_model hm

/-- Over `ℤ`, the unoriented incidence matrix `G.incMatrix ℤ` is totally unimodular if and only if
`G` is bipartite. -/
theorem isTotallyUnimodular_incMatrix_int_iff (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    (G.incMatrix ℤ).IsTotallyUnimodular ↔ G.IsBipartite := by
  refine ⟨fun htu ↦ isBipartite_iff_forall_isCycle_even.mpr fun ⦃u⦄ c hc ↦ ?_,
    fun hG ↦ hG.isTotallyUnimodular_incMatrix ℤ⟩
  by_contra hnot_even
  obtain ⟨m, hlen⟩ := Nat.not_even_iff_odd.mp hnot_even
  obtain ⟨s, hs⟩ :=
    (Matrix.isTotallyUnimodular_iff (G.incMatrix ℤ)).mp htu (2 * m + 1)
      (fun i ↦ c.getVert i.val) (fun j ↦ s(c.getVert j.val, c.getVert (j.val + 1)))
  rw [det_incMatrix_odd_cycle_submatrix hc hlen] at hs
  cases s <;> revert hs <;> decide

/-- Over `ℝ`, the unoriented incidence matrix `G.incMatrix ℝ` is totally unimodular if and only if
`G` is bipartite. -/
theorem isTotallyUnimodular_incMatrix_real_iff (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    (G.incMatrix ℝ).IsTotallyUnimodular ↔ G.IsBipartite := by
  refine ⟨fun htu ↦ isBipartite_iff_forall_isCycle_even.mpr fun ⦃u⦄ c hc ↦ ?_,
    fun hG ↦ hG.isTotallyUnimodular_incMatrix ℝ⟩
  by_contra hnot_even
  obtain ⟨m, hlen⟩ := Nat.not_even_iff_odd.mp hnot_even
  obtain ⟨s, hs⟩ :=
    (Matrix.isTotallyUnimodular_iff (G.incMatrix ℝ)).mp htu (2 * m + 1)
      (fun i ↦ c.getVert i.val) (fun j ↦ s(c.getVert j.val, c.getVert (j.val + 1)))
  have hdet_real :
      ((G.incMatrix ℝ).submatrix (fun i : Fin (2 * m + 1) ↦ c.getVert i.val)
        (fun j : Fin (2 * m + 1) ↦ s(c.getVert j.val, c.getVert (j.val + 1)))).det = 2 := by
    rw [← G.map_intCast_incMatrix ℝ]
    have hmap :
        (((G.incMatrix ℤ).map (Int.castRingHom ℝ)).submatrix
          (fun i : Fin (2 * m + 1) ↦ c.getVert i.val)
          (fun j : Fin (2 * m + 1) ↦ s(c.getVert j.val, c.getVert (j.val + 1)))).det =
        (Int.castRingHom ℝ)
          ((G.incMatrix ℤ).submatrix (fun i : Fin (2 * m + 1) ↦ c.getVert i.val)
            (fun j : Fin (2 * m + 1) ↦ s(c.getVert j.val, c.getVert (j.val + 1)))).det :=
      ((Int.castRingHom ℝ).map_det _).symm
    rw [hmap, det_incMatrix_odd_cycle_submatrix hc hlen]; norm_num
  rw [hdet_real] at hs; cases s <;> norm_num at hs

/-- **Six-way characterization of bipartite simple graphs and incidence total unimodularity.** For
any simple graph `G` on an arbitrary (possibly infinite) vertex type `V`, bipartiteness, evenness
of closed walks, evenness of simple cycles, and total unimodularity of `G.incMatrix` over all
commutative rings, over `ℤ`, and over `ℝ` are equivalent. -/
theorem bipartite_incMatrix_tfae (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    List.TFAE
      [G.IsBipartite,
       ∀ u (w : G.Walk u u), Even w.length,
       ∀ u (c : G.Walk u u), c.IsCycle → Even c.length,
       ∀ (R : Type) [CommRing R], (G.incMatrix R).IsTotallyUnimodular,
       (G.incMatrix ℤ).IsTotallyUnimodular,
       (G.incMatrix ℝ).IsTotallyUnimodular] := by
  tfae_have 1 ↔ 2 := (G.tfae_isBipartite.out 1 2).trans
    ⟨fun h u w ↦ h w, fun h ⦃u⦄ w ↦ h u w⟩
  tfae_have 1 ↔ 3 := isBipartite_iff_forall_isCycle_even.trans
    ⟨fun h u c hc ↦ h c hc, fun h ⦃u⦄ c hc ↦ h u c hc⟩
  tfae_have 1 → 4 := fun hG R _ ↦ hG.isTotallyUnimodular_incMatrix R
  tfae_have 4 → 5 := fun h ↦ h ℤ
  tfae_have 5 → 1 := (G.isTotallyUnimodular_incMatrix_int_iff).mp
  tfae_have 4 → 6 := fun h ↦ h ℝ
  tfae_have 6 → 1 := (G.isTotallyUnimodular_incMatrix_real_iff).mp
  tfae_finish

end BipartiteIncMatrix

/-! ### Fractional matching polytope, bipartite integrality, and `K₃` sharpness -/

section MatchingPolytope

/-- The fractional matching polytope of a finite simple graph `G : SimpleGraph V`, consisting of
real edge-weight vectors `x : Sym2 V → ℝ` satisfying `0 ≤ x ≤ 1` and `G.incMatrix ℝ *ᵥ x ≤ 1`. -/
def fractionalMatchingPolytope {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Set (Sym2 V → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧ G.incMatrix ℝ *ᵥ x ≤ 1}

/-- Definitional equality for `SimpleGraph.fractionalMatchingPolytope`. -/
lemma fractionalMatchingPolytope_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : G.fractionalMatchingPolytope =
      {x | (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧ G.incMatrix ℝ *ᵥ x ≤ 1} := rfl

/-- Membership characterization for `SimpleGraph.fractionalMatchingPolytope`. -/
@[simp, grind =] theorem mem_fractionalMatchingPolytope_iff {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {x : Sym2 V → ℝ} :
    x ∈ G.fractionalMatchingPolytope ↔
      (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧ G.incMatrix ℝ *ᵥ x ≤ 1 := Iff.rfl

/-- Applying `G.incMatrix R` to an edge vector `x : Sym2 V → R` sums `x` over `G.incidenceFinset v`
at each vertex `v`. -/
theorem incMatrix_mulVec_apply {V R : Type*} [NonAssocSemiring R] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → R) (v : V) :
    (G.incMatrix R *ᵥ x) v = ∑ e ∈ G.incidenceFinset v, x e := by
  simp only [Matrix.mulVec, dotProduct, incMatrix_apply', one_mul, zero_mul, ite_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]; congr 1; ext e; simp

/-- Equivalence between membership in `G.fractionalMatchingPolytope` and explicit edge box bounds
together with `∑ e ∈ G.incidenceFinset v, x e ≤ 1` at every vertex `v`. -/
theorem mem_fractionalMatchingPolytope_iff_sum_incidenceFinset {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {x : Sym2 V → ℝ} :
    x ∈ G.fractionalMatchingPolytope ↔
      (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧ ∀ v, ∑ e ∈ G.incidenceFinset v, x e ≤ 1 := by
  simp [Pi.le_def, incMatrix_mulVec_apply]

private lemma fractionalMatchingPolytope_eq_box_inter {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    G.fractionalMatchingPolytope =
      {x : Sym2 V → ℝ |
        (fun _ : Sym2 V ↦ ((0 : ℤ) : ℝ)) ≤ x ∧
        x ≤ (fun _ : Sym2 V ↦ ((1 : ℤ) : ℝ)) ∧
        (fun _ : V ↦ ((0 : ℤ) : ℝ)) ≤ (G.incMatrix ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        (G.incMatrix ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun _ : V ↦ ((1 : ℤ) : ℝ))} := by
  have hmap : (G.incMatrix ℤ).map (Int.cast : ℤ → ℝ) = G.incMatrix ℝ := G.map_intCast_incMatrix ℝ
  ext x
  rw [mem_fractionalMatchingPolytope_iff, Set.mem_ofPred_eq, hmap]
  simp only [Int.cast_zero, Int.cast_one, Pi.le_def]
  refine ⟨fun ⟨h0, h1, hinc⟩ ↦ ⟨h0, h1, fun v ↦ ?_, hinc⟩,
    fun ⟨h0, h1, _, hinc⟩ ↦ ⟨h0, h1, hinc⟩⟩
  rw [incMatrix_mulVec_apply]; exact Finset.sum_nonneg fun e _ ↦ h0 e

/-- **Extreme-point integrality of the bipartite fractional matching polytope.** For any finite
bipartite simple graph `G`, every extreme point of `G.fractionalMatchingPolytope` is an integer
vector in `intPoints (Sym2 V)`. -/
theorem IsBipartite.extremePoints_fractionalMatchingPolytope_subset_intPoints {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    Set.extremePoints ℝ G.fractionalMatchingPolytope ⊆ intPoints (Sym2 V) := by
  rw [G.fractionalMatchingPolytope_eq_box_inter]
  exact (hG.isTotallyUnimodular_incMatrix ℤ).extremePoints_box_inter_subset_intPoints
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)

/-- **Integer-hull exactness of the bipartite fractional matching polytope.** For any finite
bipartite simple graph `G`, the integer hull of `G.fractionalMatchingPolytope` equals
`G.fractionalMatchingPolytope`. -/
theorem IsBipartite.integerHull_fractionalMatchingPolytope_eq {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    integerHull G.fractionalMatchingPolytope = G.fractionalMatchingPolytope := by
  rw [G.fractionalMatchingPolytope_eq_box_inter]
  exact (hG.isTotallyUnimodular_incMatrix ℤ).integerHull_box_inter_eq
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)

/-- The integer incidence matrix of `K₃ = (⊤ : SimpleGraph (Fin 3))` is not totally unimodular. -/
theorem not_isTotallyUnimodular_incMatrix_top_fin_three :
    ¬ ((⊤ : SimpleGraph (Fin 3)).incMatrix ℤ).IsTotallyUnimodular :=
  mt (isTotallyUnimodular_incMatrix_int_iff _).mp not_isBipartite_top_fin_three

/-- The half-integral edge vector on `Fin 3` assigning `1 / 2` to each non-diagonal pair
(`¬ e.IsDiag`, i.e., each edge of `K₃`) and `0` to each diagonal pair (`e.IsDiag`). -/
noncomputable def k3HalfMatching : Sym2 (Fin 3) → ℝ :=
  fun e ↦ if e.IsDiag then 0 else 1 / 2

/-- Definitional equality for `SimpleGraph.k3HalfMatching`. -/
lemma k3HalfMatching_def : k3HalfMatching = fun e ↦ if e.IsDiag then 0 else 1 / 2 := rfl

/-- Pointwise evaluation of `SimpleGraph.k3HalfMatching`. -/
@[simp, grind =] theorem k3HalfMatching_apply (e : Sym2 (Fin 3)) :
    k3HalfMatching e = if e.IsDiag then 0 else 1 / 2 := rfl

private lemma sum_incidenceFinset_top_fin_three (v : Fin 3) (f : Sym2 (Fin 3) → ℝ) :
    ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).incidenceFinset v, f e =
      match v with
      | 0 => f s(0, 1) + f s(0, 2)
      | 1 => f s(0, 1) + f s(1, 2)
      | 2 => f s(0, 2) + f s(1, 2) := by
  fin_cases v
  · have h : (⊤ : SimpleGraph (Fin 3)).incidenceFinset 0 = {s(0, 1), s(0, 2)} := by decide
    dsimp; rw [h, Finset.sum_pair (by decide : (s(0, 1) : Sym2 (Fin 3)) ≠ s(0, 2))]
  · have h : (⊤ : SimpleGraph (Fin 3)).incidenceFinset 1 = {s(0, 1), s(1, 2)} := by decide
    dsimp; rw [h, Finset.sum_pair (by decide : (s(0, 1) : Sym2 (Fin 3)) ≠ s(1, 2))]
  · have h : (⊤ : SimpleGraph (Fin 3)).incidenceFinset 2 = {s(0, 2), s(1, 2)} := by decide
    dsimp; rw [h, Finset.sum_pair (by decide : (s(0, 2) : Sym2 (Fin 3)) ≠ s(1, 2))]

/-- On `K₃ = (⊤ : SimpleGraph (Fin 3))`, the half-integral vector `k3HalfMatching` is an extreme
point of `(⊤ : SimpleGraph (Fin 3)).fractionalMatchingPolytope`. -/
theorem k3HalfMatching_mem_extremePoints_fractionalMatchingPolytope :
    k3HalfMatching ∈
      Set.extremePoints ℝ (⊤ : SimpleGraph (Fin 3)).fractionalMatchingPolytope := by
  have hmem : k3HalfMatching ∈ (⊤ : SimpleGraph (Fin 3)).fractionalMatchingPolytope := by
    rw [mem_fractionalMatchingPolytope_iff_sum_incidenceFinset]
    refine ⟨fun e ↦ by rw [k3HalfMatching_apply]; split_ifs <;> norm_num,
      fun e ↦ by rw [k3HalfMatching_apply]; split_ifs <;> norm_num, fun v ↦ ?_⟩
    rw [sum_incidenceFinset_top_fin_three]; fin_cases v <;> norm_num
  rw [mem_extremePoints_iff_left]
  refine ⟨hmem, fun x hx y hy hseg ↦ ?_⟩
  rw [openSegment_eq_image] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, htxy⟩ := hseg
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hcomb (e : Sym2 (Fin 3)) : (1 - t) * x e + t * y e = k3HalfMatching e := by
    simpa [AffineMap.lineMap_apply_module] using congrFun htxy e
  rcases mem_fractionalMatchingPolytope_iff_sum_incidenceFinset.mp hx with ⟨hx0, _, hx_deg⟩
  rcases mem_fractionalMatchingPolytope_iff_sum_incidenceFinset.mp hy with ⟨hy0, _, hy_deg⟩
  have hdiag (a : Fin 3) : x s(a, a) = 0 := by
    have hc := hcomb s(a, a); simp only [k3HalfMatching_apply, Sym2.mk_isDiag_iff, ↓reduceIte] at hc
    nlinarith [hx0 s(a, a), hy0 s(a, a)]
  have hdx0 := hx_deg 0; have hdx1 := hx_deg 1; have hdx2 := hx_deg 2
  have hdy0 := hy_deg 0; have hdy1 := hy_deg 1; have hdy2 := hy_deg 2
  rw [sum_incidenceFinset_top_fin_three] at hdx0 hdx1 hdx2 hdy0 hdy1 hdy2
  have hc01 := hcomb s(0, 1); have hc02 := hcomb s(0, 2); have hc12 := hcomb s(1, 2)
  simp only [k3HalfMatching_apply, Sym2.mk_isDiag_iff, Fin.reduceEq, ↓reduceIte] at hc01 hc02 hc12
  have hx01 : x s(0, 1) = 1 / 2 := by dsimp at hdx0 hdx1 hdx2 hdy0 hdy1 hdy2; nlinarith
  have hx02 : x s(0, 2) = 1 / 2 := by dsimp at hdx0 hdx1 hdx2 hdy0 hdy1 hdy2; nlinarith
  have hx12 : x s(1, 2) = 1 / 2 := by dsimp at hdx0 hdx1 hdx2 hdy0 hdy1 hdy2; nlinarith
  ext e; refine Sym2.ind (fun a b ↦ ?_) e; fin_cases a <;> fin_cases b <;> dsimp
  exacts [by simpa using hdiag 0, by simpa using hx01, by simpa using hx02,
    by rw [Sym2.eq_swap]; simpa using hx01, by simpa using hdiag 1, by simpa using hx12,
    by rw [Sym2.eq_swap]; simpa using hx02, by rw [Sym2.eq_swap]; simpa using hx12,
    by simpa using hdiag 2]

/-- The half-integral vector `k3HalfMatching` does not belong to `intPoints (Sym2 (Fin 3))`. -/
theorem k3HalfMatching_notMem_intPoints : k3HalfMatching ∉ intPoints (Sym2 (Fin 3)) := by
  intro h; obtain ⟨z, hz⟩ := mem_intPoints_iff.mp h s(0, 1)
  have hval : (z : ℝ) = 1 / 2 := by simpa [k3HalfMatching_apply] using hz
  have htwo : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have heq : 2 * z = 1 := Int.cast_injective htwo; omega

/-- On `K₃ = (⊤ : SimpleGraph (Fin 3))`, the integer hull of the fractional matching polytope is a
strict subset of the fractional matching polytope. -/
theorem integerHull_fractionalMatchingPolytope_top_fin_three_ne :
    integerHull (⊤ : SimpleGraph (Fin 3)).fractionalMatchingPolytope ≠
      (⊤ : SimpleGraph (Fin 3)).fractionalMatchingPolytope := by
  let P := (⊤ : SimpleGraph (Fin 3)).fractionalMatchingPolytope
  intro heq
  have hsum_int : ∀ x ∈ P ∩ intPoints (Sym2 (Fin 3)),
      x s(0, 1) + x s(0, 2) + x s(1, 2) ≤ 1 := by
    rintro x ⟨hxP, hxZ⟩
    rcases mem_fractionalMatchingPolytope_iff_sum_incidenceFinset.mp hxP with ⟨_, _, hx_deg⟩
    obtain ⟨z01, hz01⟩ := mem_intPoints_iff.mp hxZ s(0, 1)
    obtain ⟨z02, hz02⟩ := mem_intPoints_iff.mp hxZ s(0, 2)
    obtain ⟨z12, hz12⟩ := mem_intPoints_iff.mp hxZ s(1, 2)
    have h0 := hx_deg 0; have h1 := hx_deg 1; have h2 := hx_deg 2
    rw [sum_incidenceFinset_top_fin_three] at h0 h1 h2; dsimp at h0 h1 h2
    have h2sum : ((2 * (z01 + z02 + z12) : ℤ) : ℝ) ≤ ((3 : ℤ) : ℝ) := by push_cast; linarith
    have hz2 : 2 * (z01 + z02 + z12) ≤ 3 := Int.cast_le.mp h2sum
    have hz1 : ((z01 + z02 + z12 : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : z01 + z02 + z12 ≤ 1)
    push_cast at hz1; linarith
  let H : Set (Sym2 (Fin 3) → ℝ) := {x | x s(0, 1) + x s(0, 2) + x s(1, 2) ≤ 1}
  have hconvH : Convex ℝ H := fun x hx y hy a b ha hb _ ↦ by
    simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith
  have hhull_sub : integerHull P ⊆ H := integerHull_def P ▸ convexHull_min hsum_int hconvH
  have hmemP : k3HalfMatching ∈ integerHull P :=
    heq ▸ extremePoints_subset k3HalfMatching_mem_extremePoints_fractionalMatchingPolytope
  have hle1 : k3HalfMatching s(0, 1) + k3HalfMatching s(0, 2) + k3HalfMatching s(1, 2) ≤ 1 :=
    hhull_sub hmemP
  norm_num [k3HalfMatching_apply] at hle1

/-! ### Nontrivial positive and negative separation witnesses -/

/-- Nontrivial positive witness on `Fin 2`: `K₂ = (⊤ : SimpleGraph (Fin 2))` is a non-empty-edge
bipartite graph whose incidence matrix is totally unimodular and whose fractional matching polytope
equals its integer hull. -/
theorem exists_nontrivial_isBipartite_incMatrix_tu :
    ∃ (V : Type) (hV : Fintype V) (hd : DecidableEq V) (G : SimpleGraph V)
      (hG : DecidableRel G.Adj),
      Nontrivial V ∧ G ≠ ⊥ ∧ G.IsBipartite ∧
        (@incMatrix ℤ V G _ _ hd hG).IsTotallyUnimodular ∧
        Set.extremePoints ℝ (@fractionalMatchingPolytope V G hV hd hG) ⊆ intPoints (Sym2 V) ∧
        integerHull (@fractionalMatchingPolytope V G hV hd hG) =
          @fractionalMatchingPolytope V G hV hd hG := by
  have hb : (⊤ : SimpleGraph (Fin 2)).IsBipartite := ⟨⟨fun v ↦ v, fun hadj ↦ hadj⟩⟩
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := Fin.zero_ne_one; rw [h] at hadj; exact hadj
  exact ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance, inferInstance, hne, hb,
    hb.isTotallyUnimodular_incMatrix ℤ,
    hb.extremePoints_fractionalMatchingPolytope_subset_intPoints,
    hb.integerHull_fractionalMatchingPolytope_eq⟩

/-- Nontrivial negative witness on `Fin 3`: `K₃ = (⊤ : SimpleGraph (Fin 3))` is not bipartite, its
integer incidence matrix is not totally unimodular, and its fractional matching polytope has a
fractional extreme point outside `intPoints` with strict integer-hull inclusion. -/
theorem exists_nontrivial_not_isBipartite_incMatrix_tu :
    ∃ (V : Type) (hV : Fintype V) (hd : DecidableEq V) (G : SimpleGraph V)
      (hG : DecidableRel G.Adj),
      Nontrivial V ∧ ¬ G.IsBipartite ∧
        ¬ (@incMatrix ℤ V G _ _ hd hG).IsTotallyUnimodular ∧
        (∃ x ∈ Set.extremePoints ℝ (@fractionalMatchingPolytope V G hV hd hG),
          x ∉ intPoints (Sym2 V)) ∧
        integerHull (@fractionalMatchingPolytope V G hV hd hG) ≠
          @fractionalMatchingPolytope V G hV hd hG :=
  ⟨Fin 3, inferInstance, inferInstance, ⊤, inferInstance, inferInstance,
    not_isBipartite_top_fin_three, not_isTotallyUnimodular_incMatrix_top_fin_three,
    ⟨k3HalfMatching, k3HalfMatching_mem_extremePoints_fractionalMatchingPolytope,
      k3HalfMatching_notMem_intPoints⟩,
    integerHull_fractionalMatchingPolytope_top_fin_three_ne⟩

end MatchingPolytope
end SimpleGraph
