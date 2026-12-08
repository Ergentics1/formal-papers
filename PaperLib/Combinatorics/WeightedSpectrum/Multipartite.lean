/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import PaperLib.Combinatorics.WeightedSpectrum.Equitable
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

/-!
# Degree-Weighted Spectra, Energy, and Integrality of Complete, Multipartite, and Crown Graphs

This module computes exact degree-based weighted adjacency matrices, characteristic polynomials,
root multisets, weighted graph energies, weighted spectral radii, and weighted spectral integrality
characterizations for four canonical families of graphs:

1. Complete graphs $K_n$ (`⊤ : SimpleGraph (Fin n)`),
2. Complete multipartite graphs $K_{p_1,\dots,p_t}$ (`SimpleGraph.completeMultipartiteGraphFin p`),
   including their nonsymmetric and symmetrized quotient matrices and complete bipartite
   specialization $K_{a,b}$,
3. Complete equipartite graphs $K_{p,\dots,p}$ (`SimpleGraph.completeEquipartiteGraph t p`), and
4. Crown multipartite graphs $C_{p,\dots,p}$ (`SimpleGraph.crownMultipartiteGraph t p`) and
   bipartite crown graphs $C_{p,p}$ (`SimpleGraph.crownGraph p`).

## Main declarations

- **Complete graphs $K_n$**: `SimpleGraph.adjMatrix_top_eq_onesSubOne`,
  `SimpleGraph.weightedAdjMatrix_top_eq_smul_onesSubOne`,
  `SimpleGraph.charpoly_weightedAdjMatrix_top`, `SimpleGraph.roots_charpoly_weightedAdjMatrix_top`,
  `SimpleGraph.degreeWeightedEnergy_top`, `SimpleGraph.weightedEnergy_top_of_nonneg`,
  `SimpleGraph.energy_top`, `SimpleGraph.weightedSpectralRadius_top`,
  `SimpleGraph.isWeightedIntegral_top_iff`.
- **Complete multipartite graphs $K_{p_1,\dots,p_t}$**:
  `SimpleGraph.completeMultipartitePartDegree`, `SimpleGraph.completeMultipartiteWeightMatrix`,
  `SimpleGraph.completeMultipartiteQuotientMatrix`,
  `SimpleGraph.symmCompleteMultipartiteQuotientMatrix` (with `_def`, `_apply`, symmetry lemmas),
  `SimpleGraph.weightedAdjMatrix_completeMultipartiteGraphFin_eq_blockEquitableMatrix`,
  `SimpleGraph.completeMultipartiteQuotientMatrix_eq_blockEquitableQuotient`,
  `SimpleGraph.diagonal_mul_completeMultipartiteQuotientMatrix_mul_diagonal`,
  `SimpleGraph.charpoly_completeMultipartiteQuotientMatrix_eq_symm`,
  `SimpleGraph.charpoly_weightedAdjMatrix_completeMultipartiteGraphFin`,
  `SimpleGraph.roots_charpoly_weightedAdjMatrix_completeMultipartiteGraphFin`,
  `SimpleGraph.weightedEnergy_completeMultipartiteGraphFin`,
  `SimpleGraph.isWeightedIntegral_completeMultipartiteGraphFin_iff`,
  `SimpleGraph.charpoly_weightedAdjMatrix_completeBipartiteFin`,
  `SimpleGraph.weightedEnergy_completeBipartiteFin`.
- **Complete equipartite graphs $K_{p,\dots,p}$**:
  `SimpleGraph.completeMultipartiteQuotientMatrix_const`,
  `SimpleGraph.charpoly_weightedAdjMatrix_completeEquipartiteGraph`,
  `SimpleGraph.roots_charpoly_weightedAdjMatrix_completeEquipartiteGraph`,
  `SimpleGraph.weightedEnergy_completeEquipartiteGraph`,
  `SimpleGraph.weightedEnergy_completeEquipartiteGraph_of_nonneg`,
  `SimpleGraph.energy_completeEquipartiteGraph`,
  `SimpleGraph.isWeightedIntegral_completeEquipartiteGraph_iff`,
  `SimpleGraph.isWeightedIntegral_completeEquipartiteGraph_of_int`.
- **Crown multipartite graphs $C_{p,\dots,p}$ and crown graphs $C_{p,p}$**:
  `SimpleGraph.adjMatrix_crownMultipartiteGraph`,
  `SimpleGraph.weightedAdjMatrix_crownMultipartiteGraph`,
  `SimpleGraph.charpoly_weightedAdjMatrix_crownMultipartiteGraph`,
  `SimpleGraph.roots_charpoly_weightedAdjMatrix_crownMultipartiteGraph`,
  `SimpleGraph.weightedEnergy_crownMultipartiteGraph`,
  `SimpleGraph.weightedEnergy_crownMultipartiteGraph_of_nonneg`,
  `SimpleGraph.energy_crownMultipartiteGraph`,
  `SimpleGraph.isWeightedIntegral_crownMultipartiteGraph_iff`,
  `SimpleGraph.isWeightedIntegral_crownMultipartiteGraph_of_int`,
  `SimpleGraph.charpoly_weightedAdjMatrix_crownGraph`, `SimpleGraph.weightedEnergy_crownGraph`,
  `SimpleGraph.energy_crownGraph`, `SimpleGraph.isWeightedIntegral_crownGraph_iff`.
-/

@[expose] public section

open scoped Polynomial Kronecker

namespace SimpleGraph

/-! ### Private Spectral Helpers -/

private lemma roots_X_add_C_pow (c : ℝ) (k : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ k).roots = Multiset.replicate k (-c) := by
  have h : Polynomial.X + Polynomial.C c = Polynomial.X - Polynomial.C (-c) := by
    rw [map_neg, sub_neg_eq_add]
  rw [h, Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma roots_X_sub_C_pow (c : ℝ) (k : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ k).roots = Multiset.replicate k c := by
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma isWeightedIntegral_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ → ℝ) :
    G.IsWeightedIntegral φ := by
  rw [isWeightedIntegral_iff]
  intro r hr
  have hdeg : (G.degreeWeightedAdjMatrix φ).charpoly.natDegree = 0 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_eq_zero]
  have hone : (G.degreeWeightedAdjMatrix φ).charpoly = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero (G.degreeWeightedAdjMatrix φ).charpoly_monic hdeg
  rw [hone, Polynomial.roots_one] at hr
  exact absurd hr (Multiset.notMem_zero r)

private def completeEquipartiteIsoMultipartiteFin (t p : ℕ) :
    completeEquipartiteGraph t p ≃g completeMultipartiteGraphFin (fun _ : Fin t ↦ p) where
  toEquiv := (Equiv.sigmaEquivProd (Fin t) (Fin p)).symm
  map_rel_iff' := by simp

/-! ### 1. Complete Graphs $K_n$ -/

section CompleteGraph

/-- The real adjacency matrix of the complete graph `⊤ : SimpleGraph (Fin n)` equals
`Matrix.onesSubOne (Fin n) ℝ`. -/
theorem adjMatrix_top_eq_onesSubOne (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ = Matrix.onesSubOne (Fin n) ℝ := by
  ext i j
  by_cases h : i = j <;> simp [adjMatrix_apply, h]

/-- The degree-weighted adjacency matrix of `⊤ : SimpleGraph (Fin n)` is the scalar multiple
`φ (n - 1) (n - 1) • Matrix.onesSubOne (Fin n) ℝ`. -/
theorem weightedAdjMatrix_top_eq_smul_onesSubOne (n : ℕ) (φ : ℝ → ℝ → ℝ) :
    (⊤ : SimpleGraph (Fin n)).degreeWeightedAdjMatrix φ =
      φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ) • Matrix.onesSubOne (Fin n) ℝ := by
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    simpa only [Fintype.card_fin] using (IsRegularOfDegree.top (V := Fin n))
  rw [(⊤ : SimpleGraph (Fin n)).weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree φ hreg,
    adjMatrix_top_eq_onesSubOne]

/-- For `1 ≤ n`, the characteristic polynomial of
`(⊤ : SimpleGraph (Fin n)).degreeWeightedAdjMatrix φ` factors as
`(X - C ((n - 1) * φ (n - 1) (n - 1))) * (X + C (φ (n - 1) (n - 1))) ^ (n - 1)`. -/
theorem charpoly_weightedAdjMatrix_top {n : ℕ} (hn : 1 ≤ n) (φ : ℝ → ℝ → ℝ) :
    ((⊤ : SimpleGraph (Fin n)).degreeWeightedAdjMatrix φ).charpoly =
      (Polynomial.X - Polynomial.C (((n - 1 : ℕ) : ℝ) *
        φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ))) *
        (Polynomial.X + Polynomial.C (φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ))) ^ (n - 1) := by
  rw [weightedAdjMatrix_top_eq_smul_onesSubOne, Matrix.charpoly_smul_onesSubOne hn]

/-- For `1 ≤ n`, the multiset of real eigenvalues of
`(⊤ : SimpleGraph (Fin n)).degreeWeightedAdjMatrix φ` consists of `(n - 1) * φ (n - 1) (n - 1)`
with multiplicity `1` and `-φ (n - 1) (n - 1)` with multiplicity `n - 1`. -/
theorem roots_charpoly_weightedAdjMatrix_top {n : ℕ} (hn : 1 ≤ n) (φ : ℝ → ℝ → ℝ) :
    ((⊤ : SimpleGraph (Fin n)).degreeWeightedAdjMatrix φ).charpoly.roots =
      {((n - 1 : ℕ) : ℝ) * φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ)} +
        Multiset.replicate (n - 1) (-φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ)) := by
  rw [charpoly_weightedAdjMatrix_top hn φ]
  have h1 : Polynomial.X - Polynomial.C (((n - 1 : ℕ) : ℝ) *
      φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X + Polynomial.C (φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ))) ^ (n - 1) ≠ 0 :=
    ((Polynomial.monic_X_add_C _).pow (n - 1)).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C, roots_X_add_C_pow]

/-- For `1 ≤ n`, the degree-weighted energy of `⊤ : SimpleGraph (Fin n)` equals
`2 * (n - 1) * |φ (n - 1) (n - 1)|`. -/
theorem degreeWeightedEnergy_top {n : ℕ} (hn : 1 ≤ n) (φ : ℝ → ℝ → ℝ) :
    (⊤ : SimpleGraph (Fin n)).degreeWeightedEnergy φ =
      2 * ((n - 1 : ℕ) : ℝ) * |φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ)| := by
  rw [degreeWeightedEnergy_def, weightedAdjMatrix_top_eq_smul_onesSubOne,
    Matrix.charpolyEnergy_smul_onesSubOne hn]

/-- For `1 ≤ n` and `0 ≤ φ (n - 1) (n - 1)`, the degree-weighted energy of `⊤ : SimpleGraph (Fin n)`
equals `2 * (n - 1) * φ (n - 1) (n - 1)`. -/
theorem weightedEnergy_top_of_nonneg {n : ℕ} (hn : 1 ≤ n) (φ : ℝ → ℝ → ℝ)
    (hnn : 0 ≤ φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ)) :
    (⊤ : SimpleGraph (Fin n)).degreeWeightedEnergy φ =
      2 * ((n - 1 : ℕ) : ℝ) * φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ) := by
  rw [degreeWeightedEnergy_top hn, abs_of_nonneg hnn]

/-- For `1 ≤ n`, the ordinary graph energy of the complete graph `⊤ : SimpleGraph (Fin n)` is
`2 * (n - 1)`. -/
theorem energy_top {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).energy = 2 * ((n - 1 : ℕ) : ℝ) := by
  rw [← (⊤ : SimpleGraph (Fin n)).weightedEnergy_adjWeight_eq_energy, degreeWeightedEnergy_top hn,
    adjWeight_self, abs_one, mul_one]

/-- For a nonzero `n` (`1 ≤ n`), a symmetric degree weight `φ`, and `0 ≤ φ (n - 1) (n - 1)`, the
weighted spectral radius of `⊤ : SimpleGraph (Fin n)` equals `(n - 1) * φ (n - 1) (n - 1)`. -/
theorem weightedSpectralRadius_top {n : ℕ} [NeZero n] (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ x y, φ x y = φ y x) (hnn : 0 ≤ φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ)) :
    (⊤ : SimpleGraph (Fin n)).weightedSpectralRadius φ hφ =
      ((n - 1 : ℕ) : ℝ) * φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  apply le_antisymm
  · have hmem : (⊤ : SimpleGraph (Fin n)).weightedSpectralRadius φ hφ ∈
        ((⊤ : SimpleGraph (Fin n)).degreeWeightedAdjMatrix φ).charpoly.roots := by
      rw [(⊤ : SimpleGraph (Fin n)).roots_charpoly_weightedAdjMatrix φ hφ,
        weightedSpectralRadius_def]
      exact Multiset.mem_map.mpr
        ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [roots_charpoly_weightedAdjMatrix_top hn φ, Multiset.mem_add, Multiset.mem_singleton,
      Multiset.mem_replicate] at hmem
    rcases hmem with h | ⟨-, h⟩
    · exact h.le
    · have h0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) hnn
      linarith
  · have hmem : ((n - 1 : ℕ) : ℝ) * φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ) ∈
        ((⊤ : SimpleGraph (Fin n)).degreeWeightedAdjMatrix φ).charpoly.roots := by
      rw [roots_charpoly_weightedAdjMatrix_top hn φ]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
    rw [(⊤ : SimpleGraph (Fin n)).roots_charpoly_weightedAdjMatrix φ hφ] at hmem
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
    rw [← hi]
    exact (⊤ : SimpleGraph (Fin n)).weightedAdjEigenvalues_le_weightedSpectralRadius φ hφ i

/-- For `2 ≤ n`, the complete graph `⊤ : SimpleGraph (Fin n)` is `φ`-integral if and only if
`φ (n - 1) (n - 1)` is an integer. -/
theorem isWeightedIntegral_top_iff {n : ℕ} (hn : 2 ≤ n) (φ : ℝ → ℝ → ℝ) :
    (⊤ : SimpleGraph (Fin n)).IsWeightedIntegral φ ↔
      ∃ k : ℤ, φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ) = (k : ℝ) := by
  let c : ℝ := φ ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ)
  rw [isWeightedIntegral_iff, roots_charpoly_weightedAdjMatrix_top (by omega) φ]
  constructor
  · intro h
    have hmem : -c ∈ {((n - 1 : ℕ) : ℝ) * c} + Multiset.replicate (n - 1) (-c) :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    obtain ⟨k, hk⟩ := h _ hmem
    exact ⟨-k, by rw [Int.cast_neg]; linarith⟩
  · rintro ⟨k, hk⟩ r hr
    rw [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hr
    rcases hr with rfl | ⟨-, rfl⟩
    · exact ⟨((n - 1 : ℕ) : ℤ) * k, by rw [hk]; push_cast; rfl⟩
    · exact ⟨-k, by rw [hk, Int.cast_neg]⟩

end CompleteGraph

/-! ### 2. Complete Multipartite Graphs $K_{p_1,\dots,p_t}$ -/

section CompleteMultipartite

/-- The common degree `(∑ j, p j) - p i` of every vertex in part `i` of the complete multipartite
graph `completeMultipartiteGraphFin p`. -/
def completeMultipartitePartDegree {t : ℕ} (p : Fin t → ℕ) (i : Fin t) : ℕ :=
  (∑ j : Fin t, p j) - p i

/-- Definitional expansion of `SimpleGraph.completeMultipartitePartDegree`. -/
theorem completeMultipartitePartDegree_def {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    completeMultipartitePartDegree p i = (∑ j : Fin t, p j) - p i :=
  rfl

/-- For constant part sizes `fun _ : Fin t ↦ p`, every part degree equals `(t - 1) * p`. -/
@[simp]
theorem completeMultipartitePartDegree_const {t : ℕ} (p : ℕ) (i : Fin t) :
    completeMultipartitePartDegree (fun _ : Fin t ↦ p) i = (t - 1) * p := by
  rw [completeMultipartitePartDegree_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.sub_mul, one_mul]

/-- The `t × t` inter-part weight matrix of `completeMultipartiteGraphFin p` for degree weight `φ`,
having `0` on the diagonal and `φ (dᵢ) (dⱼ)` off the diagonal, where
`dᵢ = completeMultipartitePartDegree p i`. -/
def completeMultipartiteWeightMatrix {t : ℕ} (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ) :
    Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else φ (completeMultipartitePartDegree p i) (completeMultipartitePartDegree p j)

/-- Definitional expansion of `SimpleGraph.completeMultipartiteWeightMatrix`. -/
theorem completeMultipartiteWeightMatrix_def {t : ℕ} (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ) :
    completeMultipartiteWeightMatrix p φ =
      Matrix.of fun i j ↦
        if i = j then 0
        else φ (completeMultipartitePartDegree p i) (completeMultipartitePartDegree p j) :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.completeMultipartiteWeightMatrix`. -/
@[simp, grind =]
theorem completeMultipartiteWeightMatrix_apply {t : ℕ} (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ)
    (i j : Fin t) :
    completeMultipartiteWeightMatrix p φ i j =
      if i = j then 0
      else φ (completeMultipartitePartDegree p i) (completeMultipartitePartDegree p j) :=
  rfl

/-- If `φ` is symmetric, then `completeMultipartiteWeightMatrix p φ` is symmetric. -/
theorem isSymm_completeMultipartiteWeightMatrix {t : ℕ} (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ x y, φ x y = φ y x) :
    (completeMultipartiteWeightMatrix p φ).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, hφ]

/-- The `t × t` quotient matrix of `completeMultipartiteGraphFin p` for degree weight `φ`, having
`0` on the diagonal and `p j * φ (dᵢ) (dⱼ)` for `i ≠ j`. -/
def completeMultipartiteQuotientMatrix {t : ℕ} (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ) :
    Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else (p j : ℝ) * φ (completeMultipartitePartDegree p i) (completeMultipartitePartDegree p j)

/-- Definitional expansion of `SimpleGraph.completeMultipartiteQuotientMatrix`. -/
theorem completeMultipartiteQuotientMatrix_def {t : ℕ} (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ) :
    completeMultipartiteQuotientMatrix p φ =
      Matrix.of fun i j ↦
        if i = j then 0
        else (p j : ℝ) *
          φ (completeMultipartitePartDegree p i) (completeMultipartitePartDegree p j) :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.completeMultipartiteQuotientMatrix`. -/
@[simp, grind =]
theorem completeMultipartiteQuotientMatrix_apply {t : ℕ} (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ)
    (i j : Fin t) :
    completeMultipartiteQuotientMatrix p φ i j =
      if i = j then 0
      else (p j : ℝ) *
        φ (completeMultipartitePartDegree p i) (completeMultipartitePartDegree p j) :=
  rfl

/-- The `t × t` symmetrized quotient matrix of `completeMultipartiteGraphFin p` for degree weight
`φ`, having `0` on the diagonal and `√(p i * p j) * φ (dᵢ) (dⱼ)` for `i ≠ j`. -/
noncomputable def symmCompleteMultipartiteQuotientMatrix {t : ℕ} (p : Fin t → ℕ)
    (φ : ℝ → ℝ → ℝ) : Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else Real.sqrt ((p i : ℝ) * (p j : ℝ)) *
      φ (completeMultipartitePartDegree p i) (completeMultipartitePartDegree p j)

/-- Definitional expansion of `SimpleGraph.symmCompleteMultipartiteQuotientMatrix`. -/
theorem symmCompleteMultipartiteQuotientMatrix_def {t : ℕ} (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ) :
    symmCompleteMultipartiteQuotientMatrix p φ =
      Matrix.of fun i j ↦
        if i = j then 0
        else Real.sqrt ((p i : ℝ) * (p j : ℝ)) *
          φ (completeMultipartitePartDegree p i) (completeMultipartitePartDegree p j) :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.symmCompleteMultipartiteQuotientMatrix`. -/
@[simp, grind =]
theorem symmCompleteMultipartiteQuotientMatrix_apply {t : ℕ} (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ)
    (i j : Fin t) :
    symmCompleteMultipartiteQuotientMatrix p φ i j =
      if i = j then 0
      else Real.sqrt ((p i : ℝ) * (p j : ℝ)) *
        φ (completeMultipartitePartDegree p i) (completeMultipartitePartDegree p j) :=
  rfl

/-- If `φ` is symmetric, then `symmCompleteMultipartiteQuotientMatrix p φ` is symmetric. -/
theorem isSymm_symmCompleteMultipartiteQuotientMatrix {t : ℕ} (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ x y, φ x y = φ y x) :
    (symmCompleteMultipartiteQuotientMatrix p φ).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, mul_comm (p j : ℝ), hφ]

/-- If `φ` is symmetric, then `symmCompleteMultipartiteQuotientMatrix p φ` is real Hermitian. -/
theorem isHermitian_symmCompleteMultipartiteQuotientMatrix {t : ℕ} (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ x y, φ x y = φ y x) :
    (symmCompleteMultipartiteQuotientMatrix p φ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmCompleteMultipartiteQuotientMatrix p φ hφ)

/-- The degree-weighted adjacency matrix of `completeMultipartiteGraphFin p` is a block-equitable
matrix with zero intra-block weights and inter-block matrix `completeMultipartiteWeightMatrix p φ`.
-/
theorem weightedAdjMatrix_completeMultipartiteGraphFin_eq_blockEquitableMatrix {t : ℕ}
    (p : Fin t → ℕ) (φ : ℝ → ℝ → ℝ) :
    (completeMultipartiteGraphFin p).degreeWeightedAdjMatrix φ =
      Matrix.blockEquitableMatrix p 0 (completeMultipartiteWeightMatrix p φ) := by
  ext u v
  rw [degreeWeightedAdjMatrix_apply, Matrix.blockEquitableMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases h1 : u.1 = v.1
    · simp [huv, h1]
    · simp [huv, h1, degree_completeMultipartiteGraphFin, completeMultipartitePartDegree_def]

/-- The quotient matrix `completeMultipartiteQuotientMatrix p φ` coincides with
`Matrix.blockEquitableQuotient p 0 (completeMultipartiteWeightMatrix p φ)`. -/
theorem completeMultipartiteQuotientMatrix_eq_blockEquitableQuotient {t : ℕ} (p : Fin t → ℕ)
    (φ : ℝ → ℝ → ℝ) :
    completeMultipartiteQuotientMatrix p φ =
      Matrix.blockEquitableQuotient p 0 (completeMultipartiteWeightMatrix p φ) := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Diagonal similarity between `completeMultipartiteQuotientMatrix p φ` and
`symmCompleteMultipartiteQuotientMatrix p φ` via `D = diagonal (fun i ↦ √(p i))` when every part is
nonempty (`∀ i, 1 ≤ p i`). -/
theorem diagonal_mul_completeMultipartiteQuotientMatrix_mul_diagonal {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 1 ≤ p i) (φ : ℝ → ℝ → ℝ) :
    Matrix.diagonal (fun i : Fin t ↦ Real.sqrt (p i : ℝ)) *
        completeMultipartiteQuotientMatrix p φ *
        Matrix.diagonal (fun i : Fin t ↦ (Real.sqrt (p i : ℝ))⁻¹) =
      symmCompleteMultipartiteQuotientMatrix p φ := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, completeMultipartiteQuotientMatrix_apply,
    symmCompleteMultipartiteQuotientMatrix_apply]
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hpj : (0 : ℝ) < (p j : ℝ) := Nat.cast_pos.mpr (hp j)
    have hmul : (p j : ℝ) * (Real.sqrt (p j : ℝ))⁻¹ = Real.sqrt (p j : ℝ) := by
      conv_lhs => arg 1; rw [← Real.mul_self_sqrt hpj.le]
      exact mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hpj).ne' _
    conv_rhs => rw [Real.sqrt_mul (Nat.cast_nonneg (p i)), ← hmul]
    ring

/-- When all parts are nonempty (`∀ i, 1 ≤ p i`), the nonsymmetric and symmetrized multipartite
quotient matrices have identical characteristic polynomials. -/
theorem charpoly_completeMultipartiteQuotientMatrix_eq_symm {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 1 ≤ p i) (φ : ℝ → ℝ → ℝ) :
    (completeMultipartiteQuotientMatrix p φ).charpoly =
      (symmCompleteMultipartiteQuotientMatrix p φ).charpoly := by
  let D : Matrix (Fin t) (Fin t) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (p i : ℝ)
  let Dinv : Matrix (Fin t) (Fin t) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (p i : ℝ))⁻¹
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i : Fin t ↦ (Real.sqrt (p i : ℝ))⁻¹ * Real.sqrt (p i : ℝ)) = fun _ ↦ 1 :=
      funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hp i))).ne'
    rw [hfun, Matrix.diagonal_one]
  rw [← diagonal_mul_completeMultipartiteQuotientMatrix_mul_diagonal hp φ,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDinvD, Matrix.one_mul]

/-- **Complete multipartite spectral factorization**: when all parts are nonempty (`∀ i, 1 ≤ p i`),
the characteristic polynomial of `(completeMultipartiteGraphFin p).degreeWeightedAdjMatrix φ` equals
`(completeMultipartiteQuotientMatrix p φ).charpoly * X ^ ((∑ i, p i) - t)`. -/
theorem charpoly_weightedAdjMatrix_completeMultipartiteGraphFin {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 1 ≤ p i) (φ : ℝ → ℝ → ℝ) :
    ((completeMultipartiteGraphFin p).degreeWeightedAdjMatrix φ).charpoly =
      (completeMultipartiteQuotientMatrix p φ).charpoly *
        Polynomial.X ^ ((∑ i : Fin t, p i) - t) := by
  rw [weightedAdjMatrix_completeMultipartiteGraphFin_eq_blockEquitableMatrix,
    Matrix.charpoly_blockEquitableMatrix p hp 0 _,
    ← completeMultipartiteQuotientMatrix_eq_blockEquitableQuotient]
  congr 1
  have hprod :
      (∏ i : Fin t, (Polynomial.X + Polynomial.C ((0 : Fin t → ℝ) i)) ^ (p i - 1)) =
        Polynomial.X ^ (∑ i : Fin t, (p i - 1)) := by
    simp only [Pi.zero_apply, map_zero, add_zero, Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ i : Fin t, (p i - 1) = (∑ i : Fin t, p i) - t := by
    apply Nat.eq_sub_of_add_eq
    calc
      (∑ i : Fin t, (p i - 1)) + t
          = (∑ i : Fin t, (p i - 1)) + ∑ _i : Fin t, 1 := by simp
      _ = ∑ i : Fin t, (p i - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin t, p i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hp i)
  rw [hprod, hsum]

/-- When all parts are nonempty (`∀ i, 1 ≤ p i`), the root multiset of
`((completeMultipartiteGraphFin p).degreeWeightedAdjMatrix φ).charpoly` is the root multiset of
`(completeMultipartiteQuotientMatrix p φ).charpoly` together with `(∑ i, p i) - t` copies of `0`. -/
theorem roots_charpoly_weightedAdjMatrix_completeMultipartiteGraphFin {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 1 ≤ p i) (φ : ℝ → ℝ → ℝ) :
    ((completeMultipartiteGraphFin p).degreeWeightedAdjMatrix φ).charpoly.roots =
      (completeMultipartiteQuotientMatrix p φ).charpoly.roots +
        Multiset.replicate ((∑ i : Fin t, p i) - t) 0 := by
  rw [charpoly_weightedAdjMatrix_completeMultipartiteGraphFin hp φ]
  have hq : (completeMultipartiteQuotientMatrix p φ).charpoly ≠ 0 :=
    (completeMultipartiteQuotientMatrix p φ).charpoly_monic.ne_zero
  have hx : (Polynomial.X : ℝ[X]) ^ ((∑ i : Fin t, p i) - t) ≠ 0 :=
    (Polynomial.monic_X_pow _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hq hx), Polynomial.roots_X_pow, Multiset.nsmul_singleton]

/-- When all parts are nonempty (`∀ i, 1 ≤ p i`), the degree-weighted energy of
`completeMultipartiteGraphFin p` equals the characteristic-polynomial energy of its quotient matrix
`completeMultipartiteQuotientMatrix p φ`. -/
theorem weightedEnergy_completeMultipartiteGraphFin {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 1 ≤ p i) (φ : ℝ → ℝ → ℝ) :
    (completeMultipartiteGraphFin p).degreeWeightedEnergy φ =
      (completeMultipartiteQuotientMatrix p φ).charpolyEnergy := by
  rw [degreeWeightedEnergy_def,
    weightedAdjMatrix_completeMultipartiteGraphFin_eq_blockEquitableMatrix,
    Matrix.charpolyEnergy_blockEquitableMatrix p hp 0 _,
    ← completeMultipartiteQuotientMatrix_eq_blockEquitableQuotient]
  simp

/-- When all parts are nonempty (`∀ i, 1 ≤ p i`), `completeMultipartiteGraphFin p` is `φ`-integral
if and only if its quotient matrix `completeMultipartiteQuotientMatrix p φ` has integral spectrum.
-/
theorem isWeightedIntegral_completeMultipartiteGraphFin_iff {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 1 ≤ p i) (φ : ℝ → ℝ → ℝ) :
    (completeMultipartiteGraphFin p).IsWeightedIntegral φ ↔
      (completeMultipartiteQuotientMatrix p φ).HasIntegralSpectrum := by
  rw [isWeightedIntegral_iff, Matrix.hasIntegralSpectrum_iff,
    roots_charpoly_weightedAdjMatrix_completeMultipartiteGraphFin hp φ]
  constructor
  · intro h r hr
    exact h r (Multiset.mem_add.mpr (Or.inl hr))
  · intro h r hr
    rw [Multiset.mem_add, Multiset.mem_replicate] at hr
    rcases hr with hr | ⟨-, rfl⟩
    · exact h r hr
    · exact ⟨0, by norm_num⟩

/-- **Complete bipartite specialization $K_{a,b}$**: for `1 ≤ a`, `1 ≤ b`, and a symmetric degree
weight `φ`, the characteristic polynomial of `(completeMultipartiteGraphFin ![a, b])`'s
degree-weighted adjacency matrix is `(X - C (√(a * b) * φ b a)) * (X + C (√(a * b) * φ b a)) *
X ^ (a + b - 2)`. -/
theorem charpoly_weightedAdjMatrix_completeBipartiteFin {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    ((completeMultipartiteGraphFin ![a, b]).degreeWeightedAdjMatrix φ).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt ((a : ℝ) * (b : ℝ)) * φ b a)) *
        (Polynomial.X + Polynomial.C (Real.sqrt ((a : ℝ) * (b : ℝ)) * φ b a)) *
        Polynomial.X ^ (a + b - 2) := by
  have hp : ∀ i : Fin 2, 1 ≤ (![a, b] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  rw [charpoly_weightedAdjMatrix_completeMultipartiteGraphFin hp φ,
    charpoly_completeMultipartiteQuotientMatrix_eq_symm hp φ]
  have hsum : (∑ i : Fin 2, (![a, b] : Fin 2 → ℕ) i) = a + b := by simp [Fin.sum_univ_two]
  have hd0 : completeMultipartitePartDegree (![a, b] : Fin 2 → ℕ) 0 = b := by
    simp [completeMultipartitePartDegree_def, Fin.sum_univ_two]
  have hd1 : completeMultipartitePartDegree (![a, b] : Fin 2 → ℕ) 1 = a := by
    simp [completeMultipartitePartDegree_def, Fin.sum_univ_two]
  let c : ℝ := Real.sqrt ((a : ℝ) * (b : ℝ)) * φ b a
  have hmat :
      symmCompleteMultipartiteQuotientMatrix (![a, b] : Fin 2 → ℕ) φ =
        Matrix.twoByTwoZeroDiag c c 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c, hd0, hd1, mul_comm (b : ℝ) (a : ℝ), hφ]
  rw [hsum, hmat, Matrix.charpoly_twoByTwoZeroDiag]
  congr 1
  simp only [c, map_zero, zero_mul, sub_zero, map_mul]
  ring

/-- For `1 ≤ a`, `1 ≤ b`, and a symmetric degree weight `φ`, the degree-weighted energy of the
complete bipartite graph `completeMultipartiteGraphFin ![a, b]` equals `2 * √(a * b) * |φ b a|`. -/
theorem weightedEnergy_completeBipartiteFin {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    (completeMultipartiteGraphFin ![a, b]).degreeWeightedEnergy φ =
      2 * Real.sqrt ((a : ℝ) * (b : ℝ)) * |φ b a| := by
  let c : ℝ := Real.sqrt ((a : ℝ) * (b : ℝ)) * φ b a
  have hcp := charpoly_weightedAdjMatrix_completeBipartiteFin ha hb φ hφ
  have h1 : Polynomial.X - Polynomial.C c ≠ 0 := Polynomial.X_sub_C_ne_zero c
  have h2 : Polynomial.X + Polynomial.C c ≠ 0 := (Polynomial.monic_X_add_C c).ne_zero
  have h3 : (Polynomial.X : ℝ[X]) ^ (a + b - 2) ≠ 0 := (Polynomial.monic_X_pow _).ne_zero
  rw [degreeWeightedEnergy_def,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul (mul_ne_zero h1 h2) h3 hcp,
    Matrix.sum_abs_roots_mul h1 h2, Polynomial.roots_X_sub_C,
    show Polynomial.X + Polynomial.C c = (Polynomial.X + Polynomial.C c) ^ 1 by rw [pow_one],
    Matrix.sum_map_abs_roots_X_add_C_pow, Polynomial.roots_X_pow]
  simp only [Multiset.map_singleton, Multiset.sum_singleton, Nat.cast_one, one_mul,
    Multiset.map_nsmul, Multiset.sum_nsmul, abs_zero, smul_zero, add_zero, c, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

end CompleteMultipartite

/-! ### 3. Complete Equipartite Graphs $K_{p,\dots,p}$ -/

section CompleteEquipartite

/-- For constant part sizes `p`, the multipartite quotient matrix equals
`(p * φ ((t - 1) * p) ((t - 1) * p)) • Matrix.onesSubOne (Fin t) ℝ`. -/
theorem completeMultipartiteQuotientMatrix_const (t p : ℕ) (φ : ℝ → ℝ → ℝ) :
    completeMultipartiteQuotientMatrix (fun _ : Fin t ↦ p) φ =
      ((p : ℝ) * φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)) •
        Matrix.onesSubOne (Fin t) ℝ := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- For `1 ≤ t` and `1 ≤ p`, the characteristic polynomial of
`(completeEquipartiteGraph t p).degreeWeightedAdjMatrix φ` factors into three linear-power factors
with eigenvalues `(t - 1) * p * φ d d`, `-p * φ d d`, and `0` (where `d = (t - 1) * p`). -/
theorem charpoly_weightedAdjMatrix_completeEquipartiteGraph {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p)
    (φ : ℝ → ℝ → ℝ) :
    ((completeEquipartiteGraph t p).degreeWeightedAdjMatrix φ).charpoly =
      (Polynomial.X - Polynomial.C (((t - 1 : ℕ) : ℝ) * (p : ℝ) *
        φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))) *
        (Polynomial.X + Polynomial.C ((p : ℝ) *
          φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))) ^ (t - 1) *
        Polynomial.X ^ (t * p - t) := by
  rw [(completeEquipartiteIsoMultipartiteFin t p).charpoly_weightedAdjMatrix_eq φ,
    charpoly_weightedAdjMatrix_completeMultipartiteGraphFin (fun _ ↦ hp) φ,
    completeMultipartiteQuotientMatrix_const, Matrix.charpoly_smul_onesSubOne ht]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- For `1 ≤ t` and `1 ≤ p`, the root multiset of
`((completeEquipartiteGraph t p).degreeWeightedAdjMatrix φ).charpoly` consists of
`(t - 1) * p * φ d d` once, `-p * φ d d` with multiplicity `t - 1`, and `0` with multiplicity
`t * p - t`. -/
theorem roots_charpoly_weightedAdjMatrix_completeEquipartiteGraph {t p : ℕ} (ht : 1 ≤ t)
    (hp : 1 ≤ p) (φ : ℝ → ℝ → ℝ) :
    ((completeEquipartiteGraph t p).degreeWeightedAdjMatrix φ).charpoly.roots =
      {((t - 1 : ℕ) : ℝ) * (p : ℝ) * φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)} +
        Multiset.replicate (t - 1)
          (-((p : ℝ) * φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))) +
        Multiset.replicate (t * p - t) 0 := by
  let c : ℝ := φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)
  rw [charpoly_weightedAdjMatrix_completeEquipartiteGraph ht hp φ]
  have h1 : Polynomial.X - Polynomial.C (((t - 1 : ℕ) : ℝ) * (p : ℝ) * c) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X + Polynomial.C ((p : ℝ) * c)) ^ (t - 1) ≠ 0 :=
    ((Polynomial.monic_X_add_C _).pow (t - 1)).ne_zero
  have h3 : (Polynomial.X : ℝ[X]) ^ (t * p - t) ≠ 0 := (Polynomial.monic_X_pow _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C, roots_X_add_C_pow,
    Polynomial.roots_X_pow, Multiset.nsmul_singleton]

/-- For `1 ≤ t` and `1 ≤ p`, the degree-weighted energy of `completeEquipartiteGraph t p` equals
`2 * (t - 1) * p * |φ ((t - 1) * p) ((t - 1) * p)|`. -/
theorem weightedEnergy_completeEquipartiteGraph {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p)
    (φ : ℝ → ℝ → ℝ) :
    (completeEquipartiteGraph t p).degreeWeightedEnergy φ =
      2 * ((t - 1 : ℕ) : ℝ) * (p : ℝ) *
        |φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)| := by
  rw [(completeEquipartiteIsoMultipartiteFin t p).weightedEnergy_eq φ,
    weightedEnergy_completeMultipartiteGraphFin (fun _ ↦ hp) φ,
    completeMultipartiteQuotientMatrix_const, Matrix.charpolyEnergy_smul_onesSubOne ht,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
  ring

/-- For `1 ≤ t`, `1 ≤ p`, and `0 ≤ φ ((t - 1) * p) ((t - 1) * p)`, the degree-weighted energy of
`completeEquipartiteGraph t p` equals `2 * (t - 1) * p * φ ((t - 1) * p) ((t - 1) * p)`. -/
theorem weightedEnergy_completeEquipartiteGraph_of_nonneg {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p)
    (φ : ℝ → ℝ → ℝ) (hnn : 0 ≤ φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)) :
    (completeEquipartiteGraph t p).degreeWeightedEnergy φ =
      2 * ((t - 1 : ℕ) : ℝ) * (p : ℝ) *
        φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ) := by
  rw [weightedEnergy_completeEquipartiteGraph ht hp, abs_of_nonneg hnn]

/-- For `1 ≤ t` and `1 ≤ p`, the ordinary graph energy of `completeEquipartiteGraph t p` is
`2 * (t - 1) * p`. -/
theorem energy_completeEquipartiteGraph {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p) :
    (completeEquipartiteGraph t p).energy = 2 * ((t - 1 : ℕ) : ℝ) * (p : ℝ) := by
  rw [← (completeEquipartiteGraph t p).weightedEnergy_adjWeight_eq_energy,
    weightedEnergy_completeEquipartiteGraph ht hp, adjWeight_self, abs_one, mul_one]

/-- For `2 ≤ t` and `1 ≤ p`, `completeEquipartiteGraph t p` is `φ`-integral if and only if
`p * φ ((t - 1) * p) ((t - 1) * p)` is an integer. -/
theorem isWeightedIntegral_completeEquipartiteGraph_iff {t p : ℕ} (ht : 2 ≤ t) (hp : 1 ≤ p)
    (φ : ℝ → ℝ → ℝ) :
    (completeEquipartiteGraph t p).IsWeightedIntegral φ ↔
      ∃ k : ℤ, (p : ℝ) * φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ) = (k : ℝ) := by
  let c : ℝ := φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)
  rw [isWeightedIntegral_iff,
    roots_charpoly_weightedAdjMatrix_completeEquipartiteGraph (by omega) hp φ]
  constructor
  · intro h
    have hmem :
        -((p : ℝ) * c) ∈
          {((t - 1 : ℕ) : ℝ) * (p : ℝ) * c} + Multiset.replicate (t - 1) (-((p : ℝ) * c)) +
            Multiset.replicate (t * p - t) 0 :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
        (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
    obtain ⟨k, hk⟩ := h _ hmem
    exact ⟨-k, by rw [Int.cast_neg]; linarith⟩
  · rintro ⟨k, hk⟩ r hr
    rw [Multiset.mem_add, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate,
      Multiset.mem_replicate] at hr
    rcases hr with (rfl | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact ⟨((t - 1 : ℕ) : ℤ) * k, by rw [mul_assoc, hk]; push_cast; rfl⟩
    · exact ⟨-k, by rw [hk, Int.cast_neg]⟩
    · exact ⟨0, by norm_num⟩

/-- For all `t, p : ℕ`, if `φ ((t - 1) * p) ((t - 1) * p)` is an integer, then
`completeEquipartiteGraph t p` is `φ`-integral. -/
theorem isWeightedIntegral_completeEquipartiteGraph_of_int (t p : ℕ) (φ : ℝ → ℝ → ℝ)
    (h : ∃ k : ℤ, φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ) = (k : ℝ)) :
    (completeEquipartiteGraph t p).IsWeightedIntegral φ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact isWeightedIntegral_of_isEmpty (completeEquipartiteGraph 0 p) φ
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact isWeightedIntegral_of_isEmpty (completeEquipartiteGraph t 0) φ
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with rfl | h2
      · rw [isWeightedIntegral_iff,
          roots_charpoly_weightedAdjMatrix_completeEquipartiteGraph le_rfl (Nat.succ_le_of_lt hp) φ]
        intro r hr
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Multiset.replicate_zero, add_zero,
          Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hr
        rcases hr with rfl | ⟨-, rfl⟩ <;> exact ⟨0, by norm_num⟩
      · obtain ⟨k, hk⟩ := h
        exact (isWeightedIntegral_completeEquipartiteGraph_iff h2 (Nat.succ_le_of_lt hp) φ).mpr
          ⟨(p : ℤ) * k, by rw [hk]; push_cast; rfl⟩

end CompleteEquipartite

/-! ### 4. Crown Multipartite Graphs $C_{p,\dots,p}$ and Crown Graphs $C_{p,p}$ -/

section CrownMultipartite

/-- The real adjacency matrix of `crownMultipartiteGraph t p` is the Kronecker product
`Matrix.onesSubOne (Fin t) ℝ ⊗ₖ Matrix.onesSubOne (Fin p) ℝ`. -/
theorem adjMatrix_crownMultipartiteGraph (t p : ℕ) :
    (crownMultipartiteGraph t p).adjMatrix ℝ =
      Matrix.onesSubOne (Fin t) ℝ ⊗ₖ Matrix.onesSubOne (Fin p) ℝ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i = j <;> by_cases ha : a = b <;> simp [adjMatrix_apply, hi, ha]

/-- The degree-weighted adjacency matrix of `crownMultipartiteGraph t p` is the scalar multiple
`φ ((t - 1) * (p - 1)) ((t - 1) * (p - 1)) • (onesSubOne (Fin t) ℝ ⊗ₖ onesSubOne (Fin p) ℝ)`. -/
theorem weightedAdjMatrix_crownMultipartiteGraph (t p : ℕ) (φ : ℝ → ℝ → ℝ) :
    (crownMultipartiteGraph t p).degreeWeightedAdjMatrix φ =
      φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ) •
        (Matrix.onesSubOne (Fin t) ℝ ⊗ₖ Matrix.onesSubOne (Fin p) ℝ) := by
  rw [(crownMultipartiteGraph t p).weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree φ
      (isRegularOfDegree_crownMultipartiteGraph t p),
    adjMatrix_crownMultipartiteGraph]

/-- For `1 ≤ t` and `1 ≤ p`, the characteristic polynomial of
`(crownMultipartiteGraph t p).degreeWeightedAdjMatrix φ` factors into four linear-power factors with
eigenvalues `(t - 1) * (p - 1) * φ d d`, `-(p - 1) * φ d d`, `-(t - 1) * φ d d`, and `φ d d`
(where `d = (t - 1) * (p - 1)`). -/
theorem charpoly_weightedAdjMatrix_crownMultipartiteGraph {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p)
    (φ : ℝ → ℝ → ℝ) :
    ((crownMultipartiteGraph t p).degreeWeightedAdjMatrix φ).charpoly =
      (Polynomial.X - Polynomial.C ((((t - 1) * (p - 1) : ℕ) : ℝ) *
        φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ))) *
        (Polynomial.X + Polynomial.C (((p - 1 : ℕ) : ℝ) *
          φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ))) ^ (t - 1) *
        (Polynomial.X + Polynomial.C (((t - 1 : ℕ) : ℝ) *
          φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ))) ^ (p - 1) *
        (Polynomial.X - Polynomial.C
          (φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ))) ^
          ((t - 1) * (p - 1)) := by
  rw [weightedAdjMatrix_crownMultipartiteGraph, Matrix.charpoly_smul_onesSubOne_kronecker ht hp]

/-- For `1 ≤ t` and `1 ≤ p`, the root multiset of
`((crownMultipartiteGraph t p).degreeWeightedAdjMatrix φ).charpoly`. -/
theorem roots_charpoly_weightedAdjMatrix_crownMultipartiteGraph {t p : ℕ} (ht : 1 ≤ t)
    (hp : 1 ≤ p) (φ : ℝ → ℝ → ℝ) :
    ((crownMultipartiteGraph t p).degreeWeightedAdjMatrix φ).charpoly.roots =
      {((((t - 1) * (p - 1) : ℕ) : ℝ) *
          φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ))} +
        Multiset.replicate (t - 1)
          (-(((p - 1 : ℕ) : ℝ) *
            φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ))) +
        Multiset.replicate (p - 1)
          (-(((t - 1 : ℕ) : ℝ) *
            φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ))) +
        Multiset.replicate ((t - 1) * (p - 1))
          (φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ)) := by
  let c : ℝ := φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ)
  rw [charpoly_weightedAdjMatrix_crownMultipartiteGraph ht hp φ]
  have h1 : Polynomial.X - Polynomial.C ((((t - 1) * (p - 1) : ℕ) : ℝ) * c) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X + Polynomial.C (((p - 1 : ℕ) : ℝ) * c)) ^ (t - 1) ≠ 0 :=
    ((Polynomial.monic_X_add_C _).pow (t - 1)).ne_zero
  have h3 : (Polynomial.X + Polynomial.C (((t - 1 : ℕ) : ℝ) * c)) ^ (p - 1) ≠ 0 :=
    ((Polynomial.monic_X_add_C _).pow (p - 1)).ne_zero
  have h4 : (Polynomial.X - Polynomial.C c) ^ ((t - 1) * (p - 1)) ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow ((t - 1) * (p - 1))).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C, roots_X_add_C_pow, roots_X_add_C_pow, roots_X_sub_C_pow]

/-- For `1 ≤ t` and `1 ≤ p`, the degree-weighted energy of `crownMultipartiteGraph t p` equals
`4 * (t - 1) * (p - 1) * |φ ((t - 1) * (p - 1)) ((t - 1) * (p - 1))|`. -/
theorem weightedEnergy_crownMultipartiteGraph {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p)
    (φ : ℝ → ℝ → ℝ) :
    (crownMultipartiteGraph t p).degreeWeightedEnergy φ =
      4 * ((t - 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) *
        |φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ)| := by
  rw [degreeWeightedEnergy_def, weightedAdjMatrix_crownMultipartiteGraph,
    Matrix.charpolyEnergy_smul_onesSubOne_kronecker ht hp]

/-- For `1 ≤ t`, `1 ≤ p`, and `0 ≤ φ ((t - 1) * (p - 1)) ((t - 1) * (p - 1))`, the degree-weighted
energy of `crownMultipartiteGraph t p` equals
`4 * (t - 1) * (p - 1) * φ ((t - 1) * (p - 1)) ((t - 1) * (p - 1))`. -/
theorem weightedEnergy_crownMultipartiteGraph_of_nonneg {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p)
    (φ : ℝ → ℝ → ℝ)
    (hnn : 0 ≤ φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ)) :
    (crownMultipartiteGraph t p).degreeWeightedEnergy φ =
      4 * ((t - 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) *
        φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ) := by
  rw [weightedEnergy_crownMultipartiteGraph ht hp, abs_of_nonneg hnn]

/-- For `1 ≤ t` and `1 ≤ p`, the ordinary graph energy of `crownMultipartiteGraph t p` is
`4 * (t - 1) * (p - 1)`. -/
theorem energy_crownMultipartiteGraph {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p) :
    (crownMultipartiteGraph t p).energy = 4 * ((t - 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) := by
  rw [← (crownMultipartiteGraph t p).weightedEnergy_adjWeight_eq_energy,
    weightedEnergy_crownMultipartiteGraph ht hp, adjWeight_self, abs_one, mul_one]

/-- For all `1 ≤ t` and `1 ≤ p`, if `φ ((t - 1) * (p - 1)) ((t - 1) * (p - 1))` is an integer, then
`crownMultipartiteGraph t p` is `φ`-integral. -/
theorem isWeightedIntegral_crownMultipartiteGraph_of_int {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p)
    (φ : ℝ → ℝ → ℝ)
    (h : ∃ k : ℤ, φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ) = (k : ℝ)) :
    (crownMultipartiteGraph t p).IsWeightedIntegral φ := by
  obtain ⟨k, hk⟩ := h
  rw [isWeightedIntegral_iff, roots_charpoly_weightedAdjMatrix_crownMultipartiteGraph ht hp φ]
  intro r hr
  rw [Multiset.mem_add, Multiset.mem_add, Multiset.mem_add, Multiset.mem_singleton,
    Multiset.mem_replicate, Multiset.mem_replicate, Multiset.mem_replicate] at hr
  rcases hr with ((rfl | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · exact ⟨(((t - 1) * (p - 1) : ℕ) : ℤ) * k, by rw [hk]; push_cast; rfl⟩
  · exact ⟨-(((p - 1 : ℕ) : ℤ) * k), by rw [hk]; push_cast; rfl⟩
  · exact ⟨-(((t - 1 : ℕ) : ℤ) * k), by rw [hk]; push_cast; rfl⟩
  · exact ⟨k, hk⟩

/-- For `2 ≤ t` and `2 ≤ p`, `crownMultipartiteGraph t p` is `φ`-integral if and only if
`φ ((t - 1) * (p - 1)) ((t - 1) * (p - 1))` is an integer. -/
theorem isWeightedIntegral_crownMultipartiteGraph_iff {t p : ℕ} (ht : 2 ≤ t) (hp : 2 ≤ p)
    (φ : ℝ → ℝ → ℝ) :
    (crownMultipartiteGraph t p).IsWeightedIntegral φ ↔
      ∃ k : ℤ, φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ) = (k : ℝ) := by
  refine ⟨fun h ↦ ?_, isWeightedIntegral_crownMultipartiteGraph_of_int (by omega) (by omega) φ⟩
  let c : ℝ := φ (((t - 1) * (p - 1) : ℕ) : ℝ) (((t - 1) * (p - 1) : ℕ) : ℝ)
  rw [isWeightedIntegral_iff,
    roots_charpoly_weightedAdjMatrix_crownMultipartiteGraph (by omega) (by omega) φ] at h
  have hne : (t - 1) * (p - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  exact h c (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hne, rfl⟩)))

/-- For `1 ≤ p`, the characteristic polynomial of `(crownGraph p).degreeWeightedAdjMatrix φ`
factors as `(X - C ((p - 1) * c)) * (X + C ((p - 1) * c)) * (X + C c) ^ (p - 1) *
(X - C c) ^ (p - 1)` where `c = φ (p - 1) (p - 1)`. -/
theorem charpoly_weightedAdjMatrix_crownGraph {p : ℕ} (hp : 1 ≤ p) (φ : ℝ → ℝ → ℝ) :
    ((crownGraph p).degreeWeightedAdjMatrix φ).charpoly =
      (Polynomial.X - Polynomial.C (((p - 1 : ℕ) : ℝ) * φ ((p - 1 : ℕ) : ℝ) ((p - 1 : ℕ) : ℝ))) *
        (Polynomial.X +
          Polynomial.C (((p - 1 : ℕ) : ℝ) * φ ((p - 1 : ℕ) : ℝ) ((p - 1 : ℕ) : ℝ))) *
        (Polynomial.X + Polynomial.C (φ ((p - 1 : ℕ) : ℝ) ((p - 1 : ℕ) : ℝ))) ^ (p - 1) *
        (Polynomial.X - Polynomial.C (φ ((p - 1 : ℕ) : ℝ) ((p - 1 : ℕ) : ℝ))) ^ (p - 1) := by
  simpa using charpoly_weightedAdjMatrix_crownMultipartiteGraph (t := 2) (by omega) hp φ

/-- For `1 ≤ p`, the degree-weighted energy of `crownGraph p` equals
`4 * (p - 1) * |φ (p - 1) (p - 1)|`. -/
theorem weightedEnergy_crownGraph {p : ℕ} (hp : 1 ≤ p) (φ : ℝ → ℝ → ℝ) :
    (crownGraph p).degreeWeightedEnergy φ =
      4 * ((p - 1 : ℕ) : ℝ) * |φ ((p - 1 : ℕ) : ℝ) ((p - 1 : ℕ) : ℝ)| := by
  simpa using weightedEnergy_crownMultipartiteGraph (t := 2) (by omega) hp φ

/-- For `1 ≤ p`, the ordinary graph energy of `crownGraph p` equals `4 * (p - 1)`. -/
theorem energy_crownGraph {p : ℕ} (hp : 1 ≤ p) :
    (crownGraph p).energy = 4 * ((p - 1 : ℕ) : ℝ) := by
  simpa using energy_crownMultipartiteGraph (t := 2) (by omega) hp

/-- For `2 ≤ p`, `crownGraph p` is `φ`-integral if and only if `φ (p - 1) (p - 1)` is an integer.
-/
theorem isWeightedIntegral_crownGraph_iff {p : ℕ} (hp : 2 ≤ p) (φ : ℝ → ℝ → ℝ) :
    (crownGraph p).IsWeightedIntegral φ ↔
      ∃ k : ℤ, φ ((p - 1 : ℕ) : ℝ) ((p - 1 : ℕ) : ℝ) = (k : ℝ) := by
  simpa using isWeightedIntegral_crownMultipartiteGraph_iff (t := 2) le_rfl hp φ

end CrownMultipartite

end SimpleGraph
