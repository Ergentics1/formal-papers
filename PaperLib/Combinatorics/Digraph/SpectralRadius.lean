module

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import PaperLib.LinearAlgebra.Matrix.ComplementaritySpectrum
import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Adjacency Spectral Radius of Finite Directed Graphs

This module develops the adjacency spectral radius `Digraph.spectralRadius` of finite directed
graphs (`Digraph V`, permitting self-loops) via `Matrix.perronRoot (adjMatrix D ℝ)`, together
with nonnegative Perron root monotonicity and nilpotency criteria, strong-connectivity bridges to
matrix irreducibility, Perron–Frobenius positivity and uniqueness, directed acyclicity and the
`[0, 1)` spectral gap, degree bounds, regular digraphs, canonical families, and sharp witnesses:

1. **Nonnegative matrix Perron root tools (`Matrix`)**:
   Collatz–Wielandt upper bound (`Matrix.perronRoot_le_of_mulVec_le_smul`), row-sum and column-sum
   bounds (`Matrix.perronRoot_le_of_rowSum_le`, `Matrix.perronRoot_le_of_colSum_le`,
   `Matrix.le_perronRoot_of_le_colSum`), entrywise monotonicity (`Matrix.perronRoot_le_of_le`),
   strict monotonicity under irreducibility (`Matrix.perronRoot_lt_of_lt_of_isIrreducible_right`,
   `Matrix.perronRoot_lt_of_lt_of_isIrreducible_left`), and vanishing under nilpotency
   (`Matrix.perronRoot_eq_zero_of_pow_eq_zero`).
2. **Digraph spectral radius and basic invariances (`Digraph.spectralRadius`)**:
   nonnegativity, empty-type and empty-digraph vanishing, `1 × 1` evaluation, converse invariance
   (`Digraph.spectralRadius_reverse`), isomorphism invariance (`Digraph.Iso.spectralRadius_eq`),
   and Perron eigenvector existence and recognition.
3. **Strong connectivity and matrix irreducibility**:
   exact support-digraph identification `(adjMatrix D ℝ).supportDigraph = D`, irreducibility
   characterizations (`Digraph.isIrreducible_adjMatrix_iff`,
   `Digraph.isIrreducible_adjMatrix_iff_isStronglyConnected` under `[Nontrivial V]`), and Perron
   eigenvector positivity and spectral-radius uniqueness for strongly connected digraphs.
4. **Monotonicity and strict monotonicity**:
   spanning-subdigraph monotonicity (`Digraph.spectralRadius_mono`), strict increase under strong
   connectivity and `[Nontrivial V]` (`Digraph.IsStronglyConnected.spectralRadius_lt_of_lt_right`,
   `Digraph.IsStronglyConnected.spectralRadius_lt_of_lt_left`), and induced-subdigraph bounds
   (`Digraph.spectralRadius_induce_le`, `Digraph.IsStronglyConnected.spectralRadius_induce_lt`).
5. **Directed acyclicity, nilpotency, and the `[0, 1)` spectral gap**:
   exact topological-numbering nilpotency `(adjMatrix D R) ^ (Fintype.card V) = 0`, the lower
   bound `1 ≤ D.spectralRadius` for non-acyclic digraphs, the dichotomy
   `D.spectralRadius = 0 ∨ 1 ≤ D.spectralRadius`, and equivalences between `D.IsAcyclic`,
   `D.spectralRadius = 0`, and nilpotency of `adjMatrix D ℝ`.
6. **Degree bounds, regularity, canonical families, and concrete witnesses**:
   sandwiching between `minOutDegree`/`maxOutDegree` and `minInDegree`/`maxInDegree`, strict degree
   inequalities for non-regular strongly connected digraphs, exact spectral radii of out-regular,
   in-regular, `d`-regular, complete (`⊤` and `⊤.loopless`), and directed-cycle
   (`Digraph.directedCycle`) digraphs, together with sharpness witnesses on `Fin 1` and `Fin 3`.

## Main declarations

- `Matrix.perronRoot_le_of_mulVec_le_smul`, `Matrix.perronRoot_le_of_rowSum_le`,
  `Matrix.perronRoot_le_of_colSum_le`, `Matrix.le_perronRoot_of_le_colSum`,
  `Matrix.perronRoot_le_of_le`, `Matrix.perronRoot_lt_of_lt_of_isIrreducible_right`,
  `Matrix.perronRoot_lt_of_lt_of_isIrreducible_left`, `Matrix.perronRoot_eq_zero_of_pow_eq_zero`
- `Digraph.spectralRadius`, `Digraph.spectralRadius_def`, `Digraph.spectralRadius_nonneg`,
  `Digraph.spectralRadius_isEmpty`, `Digraph.spectralRadius_bot`, `Digraph.spectralRadius_reverse`,
  `Digraph.Iso.adjMatrix_submatrix`, `Digraph.Iso.spectralRadius_eq`,
  `Digraph.spectralRadius_eq_of_pos_mulVec`, `Digraph.exists_nonneg_eigenvector_spectralRadius`,
  `Digraph.spectralRadius_singleton`, `Digraph.spectralRadius_singleton_loopless`
- `Digraph.isIrreducible_adjMatrix_iff`,
  `Digraph.IsStronglyConnected.isIrreducible_adjMatrix`,
  `Digraph.isIrreducible_adjMatrix_iff_isStronglyConnected`,
  `Digraph.IsStronglyConnected.spectralRadius_pos`,
  `Digraph.IsStronglyConnected.pos_of_adjMatrix_mulVec_eq_smul`,
  `Digraph.IsStronglyConnected.eq_spectralRadius_of_nonneg_mulVec_eq_smul`,
  `Digraph.IsStronglyConnected.exists_pos_eigenvector_spectralRadius`,
  `Digraph.IsStronglyConnected.exists_pos_left_eigenvector_spectralRadius`
- `Digraph.spectralRadius_mono`, `Digraph.IsStronglyConnected.spectralRadius_lt_of_lt_right`,
  `Digraph.IsStronglyConnected.spectralRadius_lt_of_lt_left`,
  `Digraph.IsStronglyConnected.spectralRadius_eq_iff_eq_of_le_right`,
  `Digraph.IsStronglyConnected.spectralRadius_eq_iff_eq_of_le_left`,
  `Digraph.spectralRadius_induce_le`, `Digraph.IsStronglyConnected.spectralRadius_induce_lt`
- `Digraph.IsAcyclic.adjMatrix_pow_card_eq_zero`, `Digraph.IsAcyclic.spectralRadius_eq_zero`,
  `Digraph.one_le_spectralRadius_of_not_isAcyclic`, `Digraph.spectralRadius_eq_zero_or_one_le`,
  `Digraph.isAcyclic_iff_spectralRadius_eq_zero`,
  `Digraph.not_isAcyclic_iff_one_le_spectralRadius`,
  `Digraph.not_isAcyclic_iff_spectralRadius_pos`,
  `Digraph.isAcyclic_iff_adjMatrix_pow_card_eq_zero`,
  `Digraph.isAcyclic_iff_exists_adjMatrix_pow_eq_zero`
- `Digraph.minOutDegree_le_spectralRadius`, `Digraph.spectralRadius_le_maxOutDegree`,
  `Digraph.minInDegree_le_spectralRadius`, `Digraph.spectralRadius_le_maxInDegree`,
  `Digraph.spectralRadius_eq_of_forall_outDegree_eq`,
  `Digraph.spectralRadius_eq_of_forall_inDegree_eq`, `Digraph.IsRegularOfDegree.spectralRadius_eq`,
  `Digraph.IsStronglyConnected.minOutDegree_lt_spectralRadius`,
  `Digraph.IsStronglyConnected.spectralRadius_lt_maxOutDegree`,
  `Digraph.IsStronglyConnected.minInDegree_lt_spectralRadius`,
  `Digraph.IsStronglyConnected.spectralRadius_lt_maxInDegree`,
  `Digraph.IsStronglyConnected.spectralRadius_eq_maxOutDegree_iff`,
  `Digraph.IsStronglyConnected.spectralRadius_eq_minOutDegree_iff`,
  `Digraph.IsStronglyConnected.spectralRadius_eq_maxInDegree_iff`,
  `Digraph.IsStronglyConnected.spectralRadius_eq_minInDegree_iff`,
  `Digraph.spectralRadius_top`, `Digraph.spectralRadius_top_loopless`,
  `Digraph.outDegree_directedCycle`, `Digraph.inDegree_directedCycle`,
  `Digraph.isRegularOfDegree_directedCycle`, `Digraph.spectralRadius_directedCycle`,
  `Digraph.spectralRadius_directedCycle_zero`
- `Digraph.exists_fin_three_isAcyclic_spectralRadius_zero`,
  `Digraph.exists_fin_three_cycle_chord_strict_bounds`,
  `Digraph.exists_fin_three_loopless_lt_spectralRadius_eq`,
  `Digraph.fin_one_bot_stronglyConnected_not_isIrreducible`
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

/-! ### 1. Nonnegative Matrix Perron Root Bounds, Monotonicity, and Nilpotency -/

namespace Matrix

section PerronBoundsAndMono

variable {ι : Type*} [Fintype ι]

/-- **Collatz–Wielandt upper bound**: if an entrywise nonnegative real matrix `A` on a nonempty
finite index type satisfies `A *ᵥ v ≤ r • v` entrywise for a strictly positive vector `v`, then
`perronRoot A ≤ r`. -/
theorem perronRoot_le_of_mulVec_le_smul [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v ≤ r • v) :
    perronRoot A ≤ r := by
  obtain ⟨t, ht, hspec, y, hy, hy0, hAy⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have ht_eq : perronRoot A = t := by
    rw [perronRoot_def, hspec, ENNReal.toReal_ofReal ht]
  rw [ht_eq]
  exact le_of_smul_le_mulVec hA hv hAv hy hy0 hAy.ge

/-- If every row sum of an entrywise nonnegative real matrix `A` on a nonempty finite index type is
at most `c`, then `perronRoot A ≤ c`. -/
theorem perronRoot_le_of_rowSum_le [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {c : ℝ} (hrow : ∀ i, ∑ j, A i j ≤ c) : perronRoot A ≤ c := by
  refine perronRoot_le_of_mulVec_le_smul hA (v := fun _ ↦ 1) (fun _ ↦ one_pos) fun i ↦ ?_
  simpa [mulVec, dotProduct] using hrow i

/-- If every column sum of an entrywise nonnegative real matrix `A` on a nonempty finite index type
is at most `c`, then `perronRoot A ≤ c`. -/
theorem perronRoot_le_of_colSum_le [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {c : ℝ} (hcol : ∀ j, ∑ i, A i j ≤ c) : perronRoot A ≤ c := by
  rw [← perronRoot_transpose]
  refine perronRoot_le_of_rowSum_le (fun i j ↦ hA j i) fun j ↦ ?_
  simpa only [transpose_apply] using hcol j

/-- If every column sum of an entrywise nonnegative real matrix `A` on a nonempty finite index type
is at least `c ≥ 0`, then `c ≤ perronRoot A`. -/
theorem le_perronRoot_of_le_colSum [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {c : ℝ} (hc : 0 ≤ c) (hcol : ∀ j, c ≤ ∑ i, A i j) : c ≤ perronRoot A := by
  rw [← perronRoot_transpose]
  refine le_perronRoot_of_le_rowSum (fun i j ↦ hA j i) hc fun j ↦ ?_
  simpa only [transpose_apply] using hcol j

/-- **Entrywise monotonicity of `Matrix.perronRoot`**: if `0 ≤ A i j ≤ B i j` for all `i, j`,
then `perronRoot A ≤ perronRoot B`. -/
theorem perronRoot_le_of_le {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) : perronRoot A ≤ perronRoot B := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [perronRoot_eq_zero_of_isEmpty, perronRoot_eq_zero_of_isEmpty]
  · obtain ⟨r, hr, hspec, v, hv, hv0, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
    have hr_eq : perronRoot A = r := by
      rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
    have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hAB i j)
    have hBv : r • v ≤ B *ᵥ v := fun i ↦ by
      calc (r • v) i = (A *ᵥ v) i := (congrFun hAv i).symm
        _ ≤ (B *ᵥ v) i := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hv j)
    have hle := ofReal_le_spectralRadius_of_smul_le_mulVec hB_nn hv hv0 hBv
    have hspecB : spectralRadius ℂ (B.map (↑) : Matrix ι ι ℂ) = ENNReal.ofReal (perronRoot B) :=
      (spectralRadius_map_ofReal_eq_ofReal_perronRoot B).symm
    rw [hspecB] at hle
    exact hr_eq ▸ (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg B)).mp hle

/-- **Strict entrywise monotonicity (irreducible upper matrix)**: if `0 ≤ A i j ≤ B i j` for all
`i, j`, `A ≠ B`, and `B` is irreducible, then `perronRoot A < perronRoot B`. -/
theorem perronRoot_lt_of_lt_of_isIrreducible_right {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) (hne : A ≠ B) (hB : B.IsIrreducible) :
    perronRoot A < perronRoot B := by
  obtain ⟨i₀, j₀, hne_entry⟩ : ∃ i j, A i j ≠ B i j := by
    by_contra hall
    push Not at hall
    exact hne (Matrix.ext hall)
  have hlt_entry : A i₀ j₀ < B i₀ j₀ := lt_of_le_of_ne (hAB i₀ j₀) hne_entry
  have _ : Nonempty ι := ⟨i₀⟩
  refine lt_of_le_of_ne (perronRoot_le_of_le hA hAB) fun heq ↦ ?_
  obtain ⟨rA, hrA0, hspecA, v, hv0, hvne, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hrA_eq : perronRoot A = rA := by
    rw [perronRoot_def, hspecA, ENNReal.toReal_ofReal hrA0]
  obtain ⟨rB, hrBpos, u, hu, hBu⟩ := hB.exists_mulVec_eq_smul
  have hrB_eq : perronRoot B = rB := perronRoot_eq_of_isIrreducible_mulVec hB hrBpos.le hu hBu
  have hr_eq : rA = rB := hrA_eq.symm.trans (heq.trans hrB_eq)
  have hBv_ge : rB • v ≤ B *ᵥ v := fun i ↦ by
    calc (rB • v) i = (rA • v) i := by rw [hr_eq]
      _ = (A *ᵥ v) i := (congrFun hAv i).symm
      _ ≤ (B *ᵥ v) i := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hv0 j)
  have hBv : B *ᵥ v = rB • v := hB.mulVec_eq_smul_of_smul_le_mulVec hu hBu hBv_ge
  have hv_pos : ∀ j, 0 < v j := hB.pos_of_mulVec_eq_smul hv0 hvne hBv
  have hstrict : (A *ᵥ v) i₀ < (B *ᵥ v) i₀ :=
    Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i₀ j) (hv0 j))
      ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_right hlt_entry (hv_pos j₀)⟩
  have hAv_eq_Bv : (A *ᵥ v) i₀ = (B *ᵥ v) i₀ := by
    rw [congrFun hAv i₀, congrFun hBv i₀, hr_eq]
  exact hstrict.ne hAv_eq_Bv

/-- **Strict entrywise monotonicity (irreducible lower matrix)**: if `A` is irreducible,
`A i j ≤ B i j` for all `i, j`, and `A ≠ B`, then `perronRoot A < perronRoot B`. -/
theorem perronRoot_lt_of_lt_of_isIrreducible_left {A B : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hAB : ∀ i j, A i j ≤ B i j) (hne : A ≠ B) : perronRoot A < perronRoot B := by
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA.nonneg i j).trans (hAB i j)
  have hB : B.IsIrreducible := by
    rw [isIrreducible_iff_forall_transGen hB_nn]
    intro i j
    have htr := (isIrreducible_iff_forall_transGen hA.nonneg).mp hA i j
    exact Relation.TransGen.mono (fun a b hab ↦ lt_of_lt_of_le hab (hAB a b)) _ _ htr
  exact perronRoot_lt_of_lt_of_isIrreducible_right hA.nonneg hAB hne hB

/-- Every nilpotent real square matrix has Perron root `0`. -/
theorem perronRoot_eq_zero_of_pow_eq_zero [DecidableEq ι] {A : Matrix ι ι ℝ} {k : ℕ}
    (hk : A ^ k = 0) : perronRoot A = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have h10 : (1 : Matrix ι ι ℝ) = 0 := by simpa using hk
    have _ : IsEmpty ι := ⟨fun i ↦ by
      have h := congrFun₂ h10 i i
      simp at h⟩
    exact perronRoot_eq_zero_of_isEmpty A
  · have hpow_map : ∀ m : ℕ, (A.map Complex.ofReal) ^ m = (A ^ m).map Complex.ofReal := by
      intro m
      induction m with
      | zero =>
        ext i j
        by_cases hij : i = j <;> simp [hij]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih]
        ext i j
        simp [Matrix.mul_apply]
    have hpow_zero : (A.map Complex.ofReal) ^ k = 0 := by
      rw [hpow_map k, hk]
      ext i j
      simp
    have hle := spectrum.spectralRadius_pow_le (𝕜 := ℂ) (A.map Complex.ofReal) k hk0
    rw [hpow_zero, spectrum.spectralRadius_zero (𝕜 := ℂ), nonpos_iff_eq_zero] at hle
    have hspec0 : spectralRadius ℂ (A.map Complex.ofReal) = 0 := by
      by_contra hne
      exact pow_ne_zero k hne hle
    rw [perronRoot_def, hspec0, ENNReal.toReal_zero]

end PerronBoundsAndMono

end Matrix

/-! ### 2. Digraph Spectral Radius and Basic Invariances -/

namespace Digraph

section BasicSpectralRadius

variable {V W : Type*}

/-- The adjacency spectral radius of a finite directed graph `D`, defined as `Matrix.perronRoot`
of its real `(0, 1)`-adjacency matrix `adjMatrix D ℝ`. -/
noncomputable def spectralRadius [Fintype V] (D : Digraph V) : ℝ :=
  Matrix.perronRoot (adjMatrix D ℝ)

lemma spectralRadius_def [Fintype V] (D : Digraph V) :
    D.spectralRadius = Matrix.perronRoot (adjMatrix D ℝ) := rfl

/-- Nonnegativity of `Digraph.spectralRadius`. -/
theorem spectralRadius_nonneg [Fintype V] (D : Digraph V) : 0 ≤ D.spectralRadius :=
  Matrix.perronRoot_nonneg (adjMatrix D ℝ)

/-- On an empty vertex type, the adjacency spectral radius of any digraph is `0`. -/
@[simp] theorem spectralRadius_isEmpty [Fintype V] [IsEmpty V] (D : Digraph V) :
    D.spectralRadius = 0 :=
  Matrix.perronRoot_eq_zero_of_isEmpty (adjMatrix D ℝ)

/-- The empty digraph `⊥` on any finite vertex type has adjacency spectral radius `0`. -/
@[simp] theorem spectralRadius_bot [Fintype V] : (⊥ : Digraph V).spectralRadius = 0 := by
  classical
  rw [spectralRadius_def, adjMatrix_bot]
  exact Matrix.perronRoot_eq_zero_of_pow_eq_zero (pow_one (0 : Matrix V V ℝ))

/-- Arc reversal preserves the adjacency spectral radius: `D.reverse.spectralRadius =
D.spectralRadius`. -/
@[simp, grind =] theorem spectralRadius_reverse [Fintype V] (D : Digraph V) :
    D.reverse.spectralRadius = D.spectralRadius := by
  rw [spectralRadius_def, spectralRadius_def, ← adjMatrix_transpose, Matrix.perronRoot_transpose]

/-- Simultaneously reindexing the real adjacency matrix of `E` along a digraph isomorphism
`φ : D.Iso E` recovers the real adjacency matrix of `D`. -/
theorem Iso.adjMatrix_submatrix {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    (adjMatrix E ℝ).submatrix φ φ = adjMatrix D ℝ := by
  classical
  ext u v
  simp only [Matrix.submatrix_apply, adjMatrix_apply, φ.map_rel_iff]

/-- Isomorphic finite digraphs have equal adjacency spectral radii. -/
theorem Iso.spectralRadius_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.spectralRadius = E.spectralRadius := by
  rw [spectralRadius_def, spectralRadius_def, ← φ.adjMatrix_submatrix]
  exact Matrix.perronRoot_reindex φ.toEquiv (adjMatrix E ℝ)

private lemma adjMatrix_nonneg (D : Digraph V) (i j : V) : 0 ≤ adjMatrix D ℝ i j := by
  classical
  simp only [adjMatrix_apply]
  split_ifs <;> norm_num

/-- On a nonempty finite vertex type, the eigenvalue `r` of any strictly positive eigenvector of
`adjMatrix D ℝ` equals `D.spectralRadius`. -/
theorem spectralRadius_eq_of_pos_mulVec [Fintype V] [Nonempty V] {D : Digraph V} {r : ℝ}
    {v : V → ℝ} (hv : ∀ i, 0 < v i) (hDv : adjMatrix D ℝ *ᵥ v = r • v) :
    D.spectralRadius = r :=
  Matrix.perronRoot_eq_of_pos_mulVec D.adjMatrix_nonneg hv hDv

/-- Every finite digraph on a nonempty vertex type admits a nonzero nonnegative eigenvector for
`D.spectralRadius`. -/
theorem exists_nonneg_eigenvector_spectralRadius [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ adjMatrix D ℝ *ᵥ v = D.spectralRadius • v := by
  obtain ⟨r, hr, hspec, v, hv, hv0, hDv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg D.adjMatrix_nonneg
  have hr_eq : D.spectralRadius = r := by
    rw [spectralRadius_def, Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
  exact ⟨v, hv, hv0, hr_eq ▸ hDv⟩

/-- On a single-vertex type (`Unique V`), `D.spectralRadius` is `1` if `D` has a self-loop and
`0` otherwise. -/
theorem spectralRadius_singleton [Fintype V] [Unique V] (D : Digraph V) :
    D.spectralRadius = by classical exact if D.Adj default default then 1 else 0 := by
  classical
  rw [spectralRadius_def, Matrix.perronRoot_singleton _ (D.adjMatrix_nonneg default default),
    adjMatrix_apply]

/-- Every loopless digraph on a single-vertex type has adjacency spectral radius `0`. -/
theorem spectralRadius_singleton_loopless [Fintype V] [Unique V] {D : Digraph V}
    (hD : D.IsLoopless) : D.spectralRadius = 0 := by
  classical
  simp [spectralRadius_singleton, hD.not_adj_self default]

end BasicSpectralRadius

/-! ### 3. Strong Connectivity, Matrix Irreducibility, and Perron Eigenvectors -/

section StrongConnectivityPerron

variable {V : Type*}

private lemma supportDigraph_adjMatrix (D : Digraph V) :
    (adjMatrix D ℝ).supportDigraph = D := by
  classical
  ext u v
  simp only [Matrix.supportDigraph_adj, adjMatrix_apply]
  split_ifs with h <;> simp [h]

/-- Exact irreducibility criterion for `D.adjMatrix ℝ`: irreducibility holds iff `D` is strongly
connected and every vertex has at least one out-neighbor. -/
theorem isIrreducible_adjMatrix_iff (D : Digraph V) :
    (adjMatrix D ℝ).IsIrreducible ↔ D.IsStronglyConnected ∧ ∀ u : V, ∃ v : V, D.Adj u v := by
  rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos D.adjMatrix_nonneg,
    supportDigraph_adjMatrix]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ exists_congr fun v ↦ ?_
  classical
  rw [adjMatrix_apply]
  by_cases hadj : D.Adj u v <;> simp [hadj]

/-- On a nontrivial vertex type (`|V| ≥ 2`), strong connectivity implies irreducibility of
`adjMatrix D ℝ`. -/
theorem IsStronglyConnected.isIrreducible_adjMatrix [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : (adjMatrix D ℝ).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph D.adjMatrix_nonneg,
    supportDigraph_adjMatrix]
  exact hD

/-- On a nontrivial vertex type (`|V| ≥ 2`), `D.adjMatrix ℝ` is irreducible if and only if `D`
is strongly connected. -/
theorem isIrreducible_adjMatrix_iff_isStronglyConnected [Nontrivial V] (D : Digraph V) :
    (adjMatrix D ℝ).IsIrreducible ↔ D.IsStronglyConnected := by
  rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph D.adjMatrix_nonneg,
    supportDigraph_adjMatrix]

/-- Every strongly connected finite digraph on at least two vertices has strictly positive spectral
radius. -/
theorem IsStronglyConnected.spectralRadius_pos [Fintype V] [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : 0 < D.spectralRadius :=
  Matrix.perronRoot_pos_of_isIrreducible hD.isIrreducible_adjMatrix

/-- Every nonzero nonnegative eigenvector of `D.adjMatrix ℝ` for a strongly connected finite
digraph has strictly positive entries. -/
theorem IsStronglyConnected.pos_of_adjMatrix_mulVec_eq_smul [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {r : ℝ}
    (hDw : adjMatrix D ℝ *ᵥ w = r • w) (i : V) : 0 < w i := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    exact Subsingleton.elim i j ▸ (hw j).lt_of_ne' hj
  · exact hD.isIrreducible_adjMatrix.pos_of_mulVec_eq_smul hw hw0 hDw i

/-- Every nonzero nonnegative eigenvector of `D.adjMatrix ℝ` for a strongly connected finite
digraph has eigenvalue equal to `D.spectralRadius`. -/
theorem IsStronglyConnected.eq_spectralRadius_of_nonneg_mulVec_eq_smul [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {r : ℝ}
    (hDw : adjMatrix D ℝ *ᵥ w = r • w) : r = D.spectralRadius := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hw0
  have _ : Nonempty V := ⟨i₀⟩
  exact (spectralRadius_eq_of_pos_mulVec
    (hD.pos_of_adjMatrix_mulVec_eq_smul hw hw0 hDw) hDw).symm

/-- Every strongly connected finite digraph on a nonempty vertex type admits a strictly positive
right eigenvector for `D.spectralRadius`. -/
theorem IsStronglyConnected.exists_pos_eigenvector_spectralRadius [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ adjMatrix D ℝ *ᵥ v = D.spectralRadius • v := by
  obtain ⟨v, hv_nn, hv0, hDv⟩ := D.exists_nonneg_eigenvector_spectralRadius
  exact ⟨v, hD.pos_of_adjMatrix_mulVec_eq_smul hv_nn hv0 hDv, hDv⟩

/-- Every strongly connected finite digraph on a nonempty vertex type admits a strictly positive
left eigenvector for `D.spectralRadius`. -/
theorem IsStronglyConnected.exists_pos_left_eigenvector_spectralRadius [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    ∃ u : V → ℝ, (∀ i, 0 < u i) ∧ u ᵥ* adjMatrix D ℝ = D.spectralRadius • u := by
  obtain ⟨u, hu, hrev⟩ := hD.reverse.exists_pos_eigenvector_spectralRadius
  refine ⟨u, hu, ?_⟩
  rwa [← adjMatrix_transpose, Matrix.mulVec_transpose, spectralRadius_reverse] at hrev

end StrongConnectivityPerron

/-! ### 4. Subdigraph Monotonicity and Strict Monotonicity -/

section Monotonicity

variable {V : Type*}

private lemma adjMatrix_le_of_le {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (i j : V) :
    adjMatrix D₁ ℝ i j ≤ adjMatrix D₂ ℝ i j := by
  classical
  simp only [adjMatrix_apply]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hD h1) h2
  · exact zero_le_one
  · exact le_rfl

private lemma adjMatrix_ne_of_ne {D₁ D₂ : Digraph V} (hne : D₁ ≠ D₂) :
    adjMatrix D₁ ℝ ≠ adjMatrix D₂ ℝ := by
  classical
  intro hmat
  apply hne
  ext u v
  have h := congrFun₂ hmat u v
  simp only [adjMatrix_apply] at h
  by_cases h1 : D₁.Adj u v <;> by_cases h2 : D₂.Adj u v <;> simp [h1, h2] at h ⊢

/-- **Spanning-subdigraph monotonicity**: if `D₁ ≤ D₂`, then
`D₁.spectralRadius ≤ D₂.spectralRadius`. -/
@[gcongr, mono] theorem spectralRadius_mono [Fintype V] {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) :
    D₁.spectralRadius ≤ D₂.spectralRadius :=
  Matrix.perronRoot_le_of_le D₁.adjMatrix_nonneg (adjMatrix_le_of_le hD)

/-- **Strict subdigraph monotonicity (strongly connected superdigraph)**: on a vertex type with at
least two vertices, if `D₁ < D₂` and `D₂` is strongly connected, then
`D₁.spectralRadius < D₂.spectralRadius`. -/
theorem IsStronglyConnected.spectralRadius_lt_of_lt_right [Fintype V] [Nontrivial V]
    {D₁ D₂ : Digraph V} (hD₂ : D₂.IsStronglyConnected) (hlt : D₁ < D₂) :
    D₁.spectralRadius < D₂.spectralRadius :=
  Matrix.perronRoot_lt_of_lt_of_isIrreducible_right D₁.adjMatrix_nonneg
    (adjMatrix_le_of_le hlt.le) (adjMatrix_ne_of_ne hlt.ne) hD₂.isIrreducible_adjMatrix

/-- **Strict subdigraph monotonicity (strongly connected subdigraph)**: on a vertex type with at
least two vertices, if `D₁ < D₂` and `D₁` is strongly connected, then
`D₁.spectralRadius < D₂.spectralRadius`. -/
theorem IsStronglyConnected.spectralRadius_lt_of_lt_left [Fintype V] [Nontrivial V]
    {D₁ D₂ : Digraph V} (hD₁ : D₁.IsStronglyConnected) (hlt : D₁ < D₂) :
    D₁.spectralRadius < D₂.spectralRadius :=
  (hD₁.mono hlt.le).spectralRadius_lt_of_lt_right hlt

/-- If `D₁ ≤ D₂` and `D₂` is strongly connected on at least two vertices, then
`D₁.spectralRadius = D₂.spectralRadius ↔ D₁ = D₂`. -/
theorem IsStronglyConnected.spectralRadius_eq_iff_eq_of_le_right [Fintype V] [Nontrivial V]
    {D₁ D₂ : Digraph V} (hD₂ : D₂.IsStronglyConnected) (hle : D₁ ≤ D₂) :
    D₁.spectralRadius = D₂.spectralRadius ↔ D₁ = D₂ :=
  ⟨fun heq ↦ by
    by_contra hne
    exact heq.not_lt (hD₂.spectralRadius_lt_of_lt_right (lt_of_le_of_ne hle hne)),
   fun heq ↦ congrArg spectralRadius heq⟩

/-- If `D₁ ≤ D₂` and `D₁` is strongly connected on at least two vertices, then
`D₁.spectralRadius = D₂.spectralRadius ↔ D₁ = D₂`. -/
theorem IsStronglyConnected.spectralRadius_eq_iff_eq_of_le_left [Fintype V] [Nontrivial V]
    {D₁ D₂ : Digraph V} (hD₁ : D₁.IsStronglyConnected) (hle : D₁ ≤ D₂) :
    D₁.spectralRadius = D₂.spectralRadius ↔ D₁ = D₂ :=
  (hD₁.mono hle).spectralRadius_eq_iff_eq_of_le_right hle

/-- **Induced-subdigraph monotonicity**: for every vertex subset `S : Set V`,
`(D.induce S).spectralRadius ≤ D.spectralRadius`. -/
theorem spectralRadius_induce_le [Fintype V] (D : Digraph V) (S : Set V) [Fintype S] :
    (D.induce S).spectralRadius ≤ D.spectralRadius := by
  have hsub : adjMatrix (D.induce S) ℝ = Matrix.submatrixClass (adjMatrix D ℝ) S := by
    classical
    ext u v
    simp [Matrix.submatrixClass_apply, adjMatrix_apply]
  rw [spectralRadius_def, hsub, spectralRadius_def]
  exact Matrix.perronRoot_submatrixClass_le D.adjMatrix_nonneg S

/-- For a strongly connected finite digraph on at least two vertices, every proper induced
subdigraph (`S ≠ Finset.univ`) has strictly smaller spectral radius. -/
theorem IsStronglyConnected.spectralRadius_induce_lt [Fintype V] [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) {S : Finset V} (hS : S ≠ Finset.univ) :
    (D.induce (S : Set V)).spectralRadius < D.spectralRadius := by
  have hsub : adjMatrix (D.induce (S : Set V)) ℝ =
      Matrix.submatrixClass (adjMatrix D ℝ) (S : Set V) := by
    classical
    ext u v
    simp [Matrix.submatrixClass_apply, adjMatrix_apply]
  rw [spectralRadius_def, hsub, spectralRadius_def]
  exact Matrix.perronRoot_submatrixClass_lt_of_isIrreducible hD.isIrreducible_adjMatrix hS

end Monotonicity

/-! ### 5. Directed Acyclicity, Nilpotency, and the `[0, 1)` Spectral Gap -/

section AcyclicityAndSpectralGap

variable {V : Type*}

/-- **Nilpotent adjacency matrix of a finite DAG**: if `D` is acyclic, then
`(adjMatrix D R) ^ (Fintype.card V) = 0` over any semiring `R`. -/
theorem IsAcyclic.adjMatrix_pow_card_eq_zero [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) (R : Type*) [Semiring R] :
    (adjMatrix D R) ^ (Fintype.card V) = 0 := by
  classical
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hD
  have hstep : ∀ (k : ℕ) (u v : V),
      ((adjMatrix D R) ^ k) u v ≠ 0 → (σ u).val + k ≤ (σ v).val := by
    intro k
    induction k with
    | zero =>
      intro u v hne
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv] at hne
    | succ k ih =>
      intro u v hne
      rw [pow_succ, Matrix.mul_apply] at hne
      have hex : ∃ w : V, ((adjMatrix D R) ^ k) u w * adjMatrix D R w v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (Finset.sum_eq_zero fun w _ ↦ hall w)
      obtain ⟨w, hw⟩ := hex
      have h1 : ((adjMatrix D R) ^ k) u w ≠ 0 := fun h0 ↦ hw (by rw [h0, zero_mul])
      have h2 : adjMatrix D R w v ≠ 0 := fun h0 ↦ hw (by rw [h0, mul_zero])
      have hadj : D.Adj w v := by
        by_contra hn
        exact h2 (adjMatrix_apply_of_not_adj hn)
      have hlt : (σ w).val < (σ v).val := hσ hadj
      have hle := ih u w h1
      omega
  ext u v
  rw [Matrix.zero_apply]
  by_contra hne
  have hbound := hstep (Fintype.card V) u v hne
  have hlt : (σ v).val < Fintype.card V := (σ v).isLt
  omega

/-- Every finite acyclic digraph has adjacency spectral radius `0`. -/
theorem IsAcyclic.spectralRadius_eq_zero [Fintype V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.spectralRadius = 0 := by
  classical
  exact Matrix.perronRoot_eq_zero_of_pow_eq_zero (hD.adjMatrix_pow_card_eq_zero ℝ)

private lemma one_le_spectralRadius_of_subset_closed [Fintype V] {D : Digraph V} (S : Set V)
    [Nonempty S] (hclosed : ∀ u : S, ∃ w : S, D.Adj u.1 w.1) :
    1 ≤ D.spectralRadius := by
  have _ : Fintype S := Fintype.ofFinite S
  have hrow : ∀ u : S, (1 : ℝ) ≤ ∑ w : S, Matrix.submatrixClass (adjMatrix D ℝ) S u w := by
    intro u
    obtain ⟨w, huw⟩ := hclosed u
    have hterm : Matrix.submatrixClass (adjMatrix D ℝ) S u w = 1 := by
      rw [Matrix.submatrixClass_apply]
      exact adjMatrix_apply_of_adj huw
    calc (1 : ℝ) = Matrix.submatrixClass (adjMatrix D ℝ) S u w := hterm.symm
      _ ≤ ∑ y : S, Matrix.submatrixClass (adjMatrix D ℝ) S u y :=
        Finset.single_le_sum (fun y _ ↦ D.adjMatrix_nonneg u.1 y.1) (Finset.mem_univ w)
  have hsub_ge : 1 ≤ Matrix.perronRoot (Matrix.submatrixClass (adjMatrix D ℝ) S) :=
    Matrix.le_perronRoot_of_le_rowSum (A := Matrix.submatrixClass (adjMatrix D ℝ) S)
      (fun a b ↦ D.adjMatrix_nonneg a.1 b.1) zero_le_one hrow
  exact hsub_ge.trans (Matrix.perronRoot_submatrixClass_le D.adjMatrix_nonneg S)

/-- Every non-acyclic finite digraph has adjacency spectral radius at least `1`. -/
theorem one_le_spectralRadius_of_not_isAcyclic [Fintype V] {D : Digraph V} (hD : ¬ D.IsAcyclic) :
    1 ≤ D.spectralRadius := by
  classical
  have htrans : ∃ v : V, TransGen D.Adj v v := by
    by_contra hno
    push Not at hno
    exact hD hno
  obtain ⟨v, hv⟩ := htrans
  let S : Set V := {w : V | ReflTransGen D.Adj v w ∧ ReflTransGen D.Adj w v}
  have _ : Nonempty S := ⟨⟨v, .refl, .refl⟩⟩
  refine one_le_spectralRadius_of_subset_closed S fun u ↦ ?_
  have hu_trans : TransGen D.Adj u.1 u.1 := (TransGen.trans_right u.2.2 hv).trans_left u.2.1
  obtain ⟨w, huw, hwu⟩ := TransGen.head'_iff.mp hu_trans
  exact ⟨⟨w, u.2.1.trans (.single huw), hwu.trans u.2.2⟩, huw⟩

/-- **The `[0, 1)` spectral gap for finite digraphs**: every finite digraph has adjacency spectral
radius either equal to `0` or at least `1`. -/
theorem spectralRadius_eq_zero_or_one_le [Fintype V] (D : Digraph V) :
    D.spectralRadius = 0 ∨ 1 ≤ D.spectralRadius := by
  by_cases hD : D.IsAcyclic
  · exact Or.inl hD.spectralRadius_eq_zero
  · exact Or.inr (one_le_spectralRadius_of_not_isAcyclic hD)

/-- A finite digraph is acyclic if and only if its adjacency spectral radius is `0`. -/
theorem isAcyclic_iff_spectralRadius_eq_zero [Fintype V] {D : Digraph V} :
    D.IsAcyclic ↔ D.spectralRadius = 0 := by
  refine ⟨IsAcyclic.spectralRadius_eq_zero, fun h0 ↦ ?_⟩
  by_contra hnot
  linarith [one_le_spectralRadius_of_not_isAcyclic hnot]

/-- A finite digraph is not acyclic if and only if its adjacency spectral radius is at least `1`. -/
theorem not_isAcyclic_iff_one_le_spectralRadius [Fintype V] {D : Digraph V} :
    ¬ D.IsAcyclic ↔ 1 ≤ D.spectralRadius :=
  ⟨one_le_spectralRadius_of_not_isAcyclic, fun h1 hD ↦ by linarith [hD.spectralRadius_eq_zero]⟩

/-- A finite digraph is not acyclic if and only if its adjacency spectral radius is strictly
positive. -/
theorem not_isAcyclic_iff_spectralRadius_pos [Fintype V] {D : Digraph V} :
    ¬ D.IsAcyclic ↔ 0 < D.spectralRadius := by
  rw [← not_iff_not, not_not, isAcyclic_iff_spectralRadius_eq_zero]
  exact ⟨fun h ↦ by linarith [D.spectralRadius_nonneg],
    fun h ↦ le_antisymm (not_lt.mp h) D.spectralRadius_nonneg⟩

/-- A finite digraph is acyclic if and only if `(D.adjMatrix ℝ) ^ (Fintype.card V) = 0`. -/
theorem isAcyclic_iff_adjMatrix_pow_card_eq_zero [Fintype V] [DecidableEq V] {D : Digraph V} :
    D.IsAcyclic ↔ (adjMatrix D ℝ) ^ (Fintype.card V) = 0 :=
  ⟨fun hD ↦ hD.adjMatrix_pow_card_eq_zero ℝ, fun hpow ↦
    isAcyclic_iff_spectralRadius_eq_zero.mpr (Matrix.perronRoot_eq_zero_of_pow_eq_zero hpow)⟩

/-- A finite digraph is acyclic if and only if its real adjacency matrix is nilpotent. -/
theorem isAcyclic_iff_exists_adjMatrix_pow_eq_zero [Fintype V] [DecidableEq V] {D : Digraph V} :
    D.IsAcyclic ↔ ∃ k : ℕ, (adjMatrix D ℝ) ^ k = 0 :=
  ⟨fun hD ↦ ⟨Fintype.card V, hD.adjMatrix_pow_card_eq_zero ℝ⟩, fun ⟨_, hk⟩ ↦
    isAcyclic_iff_spectralRadius_eq_zero.mpr (Matrix.perronRoot_eq_zero_of_pow_eq_zero hk)⟩

end AcyclicityAndSpectralGap

/-! ### 6. Degree Bounds, Regularity, and Canonical Digraph Families -/

section DegreeBoundsAndFamilies

variable {V : Type*}

/-- Minimum outdegree lower bound: `(D.minOutDegree : ℝ) ≤ D.spectralRadius` on any nonempty
finite vertex type. -/
theorem minOutDegree_le_spectralRadius [Fintype V] [Nonempty V] (D : Digraph V) :
    (D.minOutDegree : ℝ) ≤ D.spectralRadius := by
  refine Matrix.le_perronRoot_of_le_rowSum D.adjMatrix_nonneg (Nat.cast_nonneg _) fun u ↦ ?_
  rw [sum_adjMatrix_row]
  exact Nat.cast_le.mpr (D.minOutDegree_le u)

/-- Maximum outdegree upper bound: `D.spectralRadius ≤ (D.maxOutDegree : ℝ)` on any nonempty
finite vertex type. -/
theorem spectralRadius_le_maxOutDegree [Fintype V] [Nonempty V] (D : Digraph V) :
    D.spectralRadius ≤ (D.maxOutDegree : ℝ) := by
  refine Matrix.perronRoot_le_of_rowSum_le D.adjMatrix_nonneg fun u ↦ ?_
  rw [sum_adjMatrix_row]
  exact Nat.cast_le.mpr (D.outDegree_le_maxOutDegree u)

/-- Minimum indegree lower bound: `(D.minInDegree : ℝ) ≤ D.spectralRadius` on any nonempty finite
vertex type. -/
theorem minInDegree_le_spectralRadius [Fintype V] [Nonempty V] (D : Digraph V) :
    (D.minInDegree : ℝ) ≤ D.spectralRadius := by
  simpa only [minOutDegree_reverse, spectralRadius_reverse] using
    D.reverse.minOutDegree_le_spectralRadius

/-- Maximum indegree upper bound: `D.spectralRadius ≤ (D.maxInDegree : ℝ)` on any nonempty finite
vertex type. -/
theorem spectralRadius_le_maxInDegree [Fintype V] [Nonempty V] (D : Digraph V) :
    D.spectralRadius ≤ (D.maxInDegree : ℝ) := by
  simpa only [maxOutDegree_reverse, spectralRadius_reverse] using
    D.reverse.spectralRadius_le_maxOutDegree

/-- Any finite digraph on a nonempty vertex type with constant outdegree `d` has spectral radius
`d`. -/
theorem spectralRadius_eq_of_forall_outDegree_eq [Fintype V] [Nonempty V] {D : Digraph V} {d : ℕ}
    (h : ∀ v : V, D.outDegree v = d) : D.spectralRadius = d := by
  refine spectralRadius_eq_of_pos_mulVec (v := fun _ ↦ 1) (fun _ ↦ one_pos) ?_
  ext u
  simp only [Matrix.mulVec, dotProduct, mul_one, sum_adjMatrix_row, Pi.smul_apply, smul_eq_mul,
    h u]

/-- Any finite digraph on a nonempty vertex type with constant indegree `d` has spectral radius
`d`. -/
theorem spectralRadius_eq_of_forall_inDegree_eq [Fintype V] [Nonempty V] {D : Digraph V} {d : ℕ}
    (h : ∀ v : V, D.inDegree v = d) : D.spectralRadius = d := by
  rw [← spectralRadius_reverse]
  exact spectralRadius_eq_of_forall_outDegree_eq fun v ↦ by simpa only [outDegree_reverse] using h v

/-- Every `d`-regular finite digraph on a nonempty vertex type has spectral radius `d`. -/
theorem IsRegularOfDegree.spectralRadius_eq [Fintype V] [Nonempty V] {D : Digraph V} {d : ℕ}
    (h : D.IsRegularOfDegree d) : D.spectralRadius = d :=
  spectralRadius_eq_of_forall_outDegree_eq fun v ↦ (h v).1

/-- For a strongly connected finite digraph on a nonempty vertex type that is not out-regular,
`(D.minOutDegree : ℝ) < D.spectralRadius`. -/
theorem IsStronglyConnected.minOutDegree_lt_spectralRadius [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (hne : ∃ u v : V, D.outDegree u ≠ D.outDegree v) :
    (D.minOutDegree : ℝ) < D.spectralRadius := by
  obtain ⟨u, v, huv⟩ := hne
  have _ : Nontrivial V := ⟨⟨u, v, fun heq ↦ huv (congrArg D.outDegree heq)⟩⟩
  have hlt : ∃ w : V, D.minOutDegree < D.outDegree w := by
    by_contra hno
    push Not at hno
    have heq_u : D.outDegree u = D.minOutDegree := le_antisymm (hno u) (D.minOutDegree_le u)
    have heq_v : D.outDegree v = D.minOutDegree := le_antisymm (hno v) (D.minOutDegree_le v)
    exact huv (heq_u.trans heq_v.symm)
  obtain ⟨w, hw⟩ := hlt
  refine hD.isIrreducible_adjMatrix.lt_perronRoot_of_le_rowSum_of_exists_lt (fun x ↦ ?_) ?_
  · rw [sum_adjMatrix_row]
    exact Nat.cast_le.mpr (D.minOutDegree_le x)
  · refine ⟨w, ?_⟩
    rw [sum_adjMatrix_row]
    exact Nat.cast_lt.mpr hw

/-- For a strongly connected finite digraph on a nonempty vertex type that is not out-regular,
`D.spectralRadius < (D.maxOutDegree : ℝ)`. -/
theorem IsStronglyConnected.spectralRadius_lt_maxOutDegree [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (hne : ∃ u v : V, D.outDegree u ≠ D.outDegree v) :
    D.spectralRadius < (D.maxOutDegree : ℝ) := by
  obtain ⟨u, v, huv⟩ := hne
  have _ : Nontrivial V := ⟨⟨u, v, fun heq ↦ huv (congrArg D.outDegree heq)⟩⟩
  have hlt : ∃ w : V, D.outDegree w < D.maxOutDegree := by
    by_contra hno
    push Not at hno
    have heq_u : D.outDegree u = D.maxOutDegree :=
      le_antisymm (D.outDegree_le_maxOutDegree u) (hno u)
    have heq_v : D.outDegree v = D.maxOutDegree :=
      le_antisymm (D.outDegree_le_maxOutDegree v) (hno v)
    exact huv (heq_u.trans heq_v.symm)
  obtain ⟨w, hw⟩ := hlt
  refine hD.isIrreducible_adjMatrix.perronRoot_lt_of_rowSum_le_of_exists_lt (fun x ↦ ?_) ?_
  · rw [sum_adjMatrix_row]
    exact Nat.cast_le.mpr (D.outDegree_le_maxOutDegree x)
  · refine ⟨w, ?_⟩
    rw [sum_adjMatrix_row]
    exact Nat.cast_lt.mpr hw

/-- For a strongly connected finite digraph on a nonempty vertex type that is not in-regular,
`(D.minInDegree : ℝ) < D.spectralRadius`. -/
theorem IsStronglyConnected.minInDegree_lt_spectralRadius [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (hne : ∃ u v : V, D.inDegree u ≠ D.inDegree v) :
    (D.minInDegree : ℝ) < D.spectralRadius := by
  simpa only [minOutDegree_reverse, spectralRadius_reverse] using
    hD.reverse.minOutDegree_lt_spectralRadius (by simpa only [outDegree_reverse] using hne)

/-- For a strongly connected finite digraph on a nonempty vertex type that is not in-regular,
`D.spectralRadius < (D.maxInDegree : ℝ)`. -/
theorem IsStronglyConnected.spectralRadius_lt_maxInDegree [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (hne : ∃ u v : V, D.inDegree u ≠ D.inDegree v) :
    D.spectralRadius < (D.maxInDegree : ℝ) := by
  simpa only [maxOutDegree_reverse, spectralRadius_reverse] using
    hD.reverse.spectralRadius_lt_maxOutDegree (by simpa only [outDegree_reverse] using hne)

/-- A strongly connected finite digraph on a nonempty vertex type attains `D.spectralRadius =
D.maxOutDegree` if and only if it is out-regular. -/
theorem IsStronglyConnected.spectralRadius_eq_maxOutDegree_iff [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    D.spectralRadius = (D.maxOutDegree : ℝ) ↔ ∀ v : V, D.outDegree v = D.maxOutDegree := by
  refine ⟨fun heq ↦ ?_, fun hreg ↦ spectralRadius_eq_of_forall_outDegree_eq hreg⟩
  by_contra hno
  push Not at hno
  obtain ⟨u, hu⟩ := hno
  have hlt : D.outDegree u < D.maxOutDegree :=
    lt_of_le_of_ne (D.outDegree_le_maxOutDegree u) hu
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty D.outDegree
  have hne : D.outDegree u ≠ D.outDegree w := by
    have hmax : D.maxOutDegree = D.outDegree w := by
      rw [maxOutDegree_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
      exact hw
    omega
  exact heq.not_lt (hD.spectralRadius_lt_maxOutDegree ⟨u, w, hne⟩)

/-- A strongly connected finite digraph on a nonempty vertex type attains `D.spectralRadius =
D.minOutDegree` if and only if it is out-regular. -/
theorem IsStronglyConnected.spectralRadius_eq_minOutDegree_iff [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    D.spectralRadius = (D.minOutDegree : ℝ) ↔ ∀ v : V, D.outDegree v = D.minOutDegree := by
  refine ⟨fun heq ↦ ?_, fun hreg ↦ spectralRadius_eq_of_forall_outDegree_eq hreg⟩
  by_contra hno
  push Not at hno
  obtain ⟨u, hu⟩ := hno
  obtain ⟨w, hw⟩ := Nat.sInf_mem (Set.range_nonempty D.outDegree)
  have hmin : D.minOutDegree = D.outDegree w := by rw [minOutDegree_def, ← hw]
  have hne : D.outDegree u ≠ D.outDegree w := by rw [← hmin]; exact hu
  exact heq.symm.not_lt (hD.minOutDegree_lt_spectralRadius ⟨u, w, hne⟩)

/-- A strongly connected finite digraph on a nonempty vertex type attains `D.spectralRadius =
D.maxInDegree` if and only if it is in-regular. -/
theorem IsStronglyConnected.spectralRadius_eq_maxInDegree_iff [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    D.spectralRadius = (D.maxInDegree : ℝ) ↔ ∀ v : V, D.inDegree v = D.maxInDegree := by
  simpa only [spectralRadius_reverse, maxOutDegree_reverse, outDegree_reverse] using
    hD.reverse.spectralRadius_eq_maxOutDegree_iff

/-- A strongly connected finite digraph on a nonempty vertex type attains `D.spectralRadius =
D.minInDegree` if and only if it is in-regular. -/
theorem IsStronglyConnected.spectralRadius_eq_minInDegree_iff [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    D.spectralRadius = (D.minInDegree : ℝ) ↔ ∀ v : V, D.inDegree v = D.minInDegree := by
  simpa only [spectralRadius_reverse, minOutDegree_reverse, outDegree_reverse] using
    hD.reverse.spectralRadius_eq_minOutDegree_iff

/-- The complete digraph `⊤ : Digraph V` on a nonempty finite vertex type has spectral radius
`Fintype.card V`. -/
theorem spectralRadius_top [Fintype V] [Nonempty V] :
    (⊤ : Digraph V).spectralRadius = Fintype.card V :=
  spectralRadius_eq_of_forall_outDegree_eq outDegree_top

/-- The complete loopless digraph `(⊤ : Digraph V).loopless` on a nonempty finite vertex type has
spectral radius `Fintype.card V - 1`. -/
theorem spectralRadius_top_loopless [Fintype V] [Nonempty V] :
    ((⊤ : Digraph V).loopless).spectralRadius = (Fintype.card V : ℝ) - 1 := by
  have hdeg : ∀ v : V, ((⊤ : Digraph V).loopless).outDegree v = Fintype.card V - 1 := by
    intro v
    classical
    rw [outDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun w : V ↦ ((⊤ : Digraph V).loopless).Adj v w) =
        Finset.univ.erase v := by
      ext w
      simp [loopless_adj, eq_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [spectralRadius_eq_of_forall_outDegree_eq hdeg, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Every vertex in `directedCycle n` (`1 ≤ n`) has outdegree `1`. -/
theorem outDegree_directedCycle {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (directedCycle n).outDegree i = 1 := by
  classical
  rw [outDegree_eq_card_filter]
  let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  have hfilt : (Finset.univ.filter fun w : Fin n ↦ (directedCycle n).Adj i w) = {j} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      directedCycle_adj, Fin.ext_iff, j]
    exact eq_comm
  rw [hfilt, Finset.card_singleton]

/-- Every vertex in `directedCycle n` (`1 ≤ n`) has indegree `1`. -/
theorem inDegree_directedCycle {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (directedCycle n).inDegree i = 1 := by
  classical
  rw [inDegree_eq_card_filter]
  let j : Fin n := ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ hn⟩
  have hfilt : (Finset.univ.filter fun w : Fin n ↦ (directedCycle n).Adj w i) = {j} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      directedCycle_adj, Fin.ext_iff, j]
    constructor
    · intro h
      have hmod : (w.val + 1 + (n - 1)) % n = (i.val + (n - 1)) % n :=
        calc (w.val + 1 + (n - 1)) % n
            = ((w.val + 1) % n + (n - 1) % n) % n := Nat.add_mod _ _ _
          _ = (i.val % n + (n - 1) % n) % n := by rw [h, Nat.mod_eq_of_lt i.isLt]
          _ = (i.val + (n - 1)) % n := (Nat.add_mod _ _ _).symm
      have hw : (w.val + 1 + (n - 1)) % n = w.val := by
        rw [show w.val + 1 + (n - 1) = w.val + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt w.isLt]
      omega
    · intro h
      rw [h, Nat.add_mod ((i.val + (n - 1)) % n), Nat.mod_mod, ← Nat.add_mod,
        show i.val + (n - 1) + 1 = i.val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
  rw [hfilt, Finset.card_singleton]

/-- For `1 ≤ n`, `directedCycle n` is `1`-regular. -/
theorem isRegularOfDegree_directedCycle {n : ℕ} (hn : 1 ≤ n) :
    (directedCycle n).IsRegularOfDegree 1 :=
  fun i ↦ ⟨outDegree_directedCycle hn i, inDegree_directedCycle hn i⟩

/-- For `1 ≤ n`, `directedCycle n` has adjacency spectral radius `1`. -/
theorem spectralRadius_directedCycle {n : ℕ} (hn : 1 ≤ n) :
    (directedCycle n).spectralRadius = 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using (isRegularOfDegree_directedCycle hn).spectralRadius_eq

/-- On `Fin 0`, `directedCycle 0` has adjacency spectral radius `0`. -/
theorem spectralRadius_directedCycle_zero : (directedCycle 0).spectralRadius = 0 :=
  spectralRadius_isEmpty (directedCycle 0)

end DegreeBoundsAndFamilies

/-! ### 7. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial acyclic witness on `Fin 3`: the directed path `0 → 1 → 2` is nonzero, acyclic, has
nilpotent adjacency matrix `(A ^ 3 = 0)`, and has spectral radius `0`. -/
theorem exists_fin_three_isAcyclic_spectralRadius_zero :
    ∃ D : Digraph (Fin 3), D ≠ ⊥ ∧ D.IsAcyclic ∧
      (adjMatrix D ℝ) ^ 3 = 0 ∧ D.spectralRadius = 0 := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ u.val + 1 = v.val⟩
  have hne : D ≠ ⊥ := fun h ↦ by
    have hadj : D.Adj 0 1 := rfl
    rw [h] at hadj
    exact hadj
  have hacyc : D.IsAcyclic :=
    isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ Fin.lt_def.mpr (by omega)⟩
  refine ⟨D, hne, hacyc, ?_, hacyc.spectralRadius_eq_zero⟩
  simpa only [Fintype.card_fin] using hacyc.adjMatrix_pow_card_eq_zero ℝ

/-- Strict subdigraph monotonicity and strict degree-inequality witness on `Fin 3`: adding the
chord `0 → 2` to `directedCycle 3` preserves strong connectivity and forces
`1 < spectralRadius < 2`. -/
theorem exists_fin_three_cycle_chord_strict_bounds :
    ∃ D : Digraph (Fin 3),
      directedCycle 3 < D ∧ D.IsStronglyConnected ∧
      D.minOutDegree = 1 ∧ D.maxOutDegree = 2 ∧
      (directedCycle 3).spectralRadius = 1 ∧
      1 < D.spectralRadius ∧ D.spectralRadius < 2 := by
  let D : Digraph (Fin 3) := directedCycle 3 ⊔ ofArcSet {(0, 2)}
  have hle : directedCycle 3 ≤ D := le_sup_left
  have hne : directedCycle 3 ≠ D := fun heq ↦ by
    have hadj : D.Adj 0 2 := Or.inr rfl
    rw [← heq] at hadj
    simp [directedCycle_adj] at hadj
  have hlt : directedCycle 3 < D := lt_of_le_of_ne hle hne
  have hC_sc : (directedCycle 3).IsStronglyConnected :=
    Digraph.isStronglyConnected_iff.mp
      (hasDirectedHamiltonCycle_cycle (by decide : 1 ≤ 3)).isStronglyConnected
  have hD_sc : D.IsStronglyConnected := hC_sc.mono hle
  have hdeg0 : D.outDegree 0 = 2 := by
    classical
    rw [outDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun w : Fin 3 ↦ D.Adj 0 w) = {1, 2} := by
      ext w
      fin_cases w <;> simp [D, directedCycle_adj]
    rw [hfilt]
    decide
  have hdeg1 : D.outDegree 1 = 1 := by
    classical
    rw [outDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun w : Fin 3 ↦ D.Adj 1 w) = {2} := by
      ext w
      fin_cases w <;> simp [D, directedCycle_adj]
    rw [hfilt]
    decide
  have hdeg2 : D.outDegree 2 = 1 := by
    classical
    rw [outDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun w : Fin 3 ↦ D.Adj 2 w) = {0} := by
      ext w
      fin_cases w <;> simp [D, directedCycle_adj]
    rw [hfilt]
    decide
  have hmin : D.minOutDegree = 1 := by
    refine le_antisymm ?_ (le_minOutDegree_iff.mpr fun w ↦ ?_)
    · rw [← hdeg1]; exact D.minOutDegree_le 1
    · fin_cases w
      · change 1 ≤ D.outDegree 0; omega
      · change 1 ≤ D.outDegree 1; omega
      · change 1 ≤ D.outDegree 2; omega
  have hmax : D.maxOutDegree = 2 := by
    refine le_antisymm (maxOutDegree_le_iff.mpr fun w ↦ ?_) ?_
    · fin_cases w
      · change D.outDegree 0 ≤ 2; omega
      · change D.outDegree 1 ≤ 2; omega
      · change D.outDegree 2 ≤ 2; omega
    · rw [← hdeg0]; exact D.outDegree_le_maxOutDegree 0
  have hC_rad : (directedCycle 3).spectralRadius = 1 := spectralRadius_directedCycle (by decide)
  have hgt : 1 < D.spectralRadius := hC_rad ▸ hD_sc.spectralRadius_lt_of_lt_right hlt
  have hlt2 : D.spectralRadius < 2 := by
    have hmaxR : (D.maxOutDegree : ℝ) = 2 := by exact_mod_cast hmax
    rw [← hmaxR]
    exact hD_sc.spectralRadius_lt_maxOutDegree ⟨0, 1, by rw [hdeg0, hdeg1]; decide⟩
  exact ⟨D, hlt, hD_sc, hmin, hmax, hC_rad, hgt, hlt2⟩

/-- Sharpness witness against omitting strong connectivity from strict subdigraph monotonicity:
on `Fin 3`, adding the arc `0 → 2` to the loopless 2-cycle `0 ↔ 1` yields a strictly larger
loopless non-strongly-connected digraph with the same spectral radius `1`. -/
theorem exists_fin_three_loopless_lt_spectralRadius_eq :
    ∃ D₁ D₂ : Digraph (Fin 3),
      D₁.IsLoopless ∧ D₂.IsLoopless ∧ D₁ < D₂ ∧ ¬ D₂.IsStronglyConnected ∧
      D₁.spectralRadius = 1 ∧ D₂.spectralRadius = 1 := by
  let D₁ : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 0)}
  let D₂ : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 0), (0, 2)}
  have hL₁ : D₁.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [D₁] at hv
  have hL₂ : D₂.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [D₂] at hv
  have hle : D₁ ≤ D₂ := fun u v huv ↦ by
    simp only [D₁, D₂, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at huv ⊢
    rcases huv with h | h <;> simp [h]
  have hne : D₁ ≠ D₂ := fun heq ↦ by
    have hadj : D₂.Adj 0 2 := Or.inr (Or.inr rfl)
    rw [← heq] at hadj
    simp [D₁] at hadj
  have hlt : D₁ < D₂ := lt_of_le_of_ne hle hne
  have hnot_sc : ¬ D₂.IsStronglyConnected := fun hsc ↦ by
    rcases Relation.ReflTransGen.cases_head (hsc 2 0) with h20 | ⟨x, h2x, _⟩
    · exact absurd h20 (by decide)
    · simp [D₂] at h2x
  have hin0 : D₂.inDegree 0 = 1 := by
    classical
    rw [inDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun u : Fin 3 ↦ D₂.Adj u 0) = {1} := by
      ext u; fin_cases u <;> simp [D₂]
    rw [hfilt]; decide
  have hin1 : D₂.inDegree 1 = 1 := by
    classical
    rw [inDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun u : Fin 3 ↦ D₂.Adj u 1) = {0} := by
      ext u; fin_cases u <;> simp [D₂]
    rw [hfilt]; decide
  have hin2 : D₂.inDegree 2 = 1 := by
    classical
    rw [inDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun u : Fin 3 ↦ D₂.Adj u 2) = {0} := by
      ext u; fin_cases u <;> simp [D₂]
    rw [hfilt]; decide
  have hin : ∀ v : Fin 3, D₂.inDegree v = 1 := fun v ↦ by
    fin_cases v
    · exact hin0
    · exact hin1
    · exact hin2
  have hrad₂ : D₂.spectralRadius = 1 := by
    simpa using spectralRadius_eq_of_forall_inDegree_eq hin
  have hnot_acyc₁ : ¬ D₁.IsAcyclic := fun hacyc ↦ by
    have h01 : D₁.Adj 0 1 := Or.inl rfl
    have h10 : D₁.Adj 1 0 := Or.inr rfl
    exact hacyc 0 ((TransGen.single h01).tail h10)
  have hrad₁_ge : 1 ≤ D₁.spectralRadius := one_le_spectralRadius_of_not_isAcyclic hnot_acyc₁
  have hrad₁_le : D₁.spectralRadius ≤ 1 := hrad₂ ▸ spectralRadius_mono hle
  exact ⟨D₁, D₂, hL₁, hL₂, hlt, hnot_sc, le_antisymm hrad₁_le hrad₁_ge, hrad₂⟩

/-- Boundary witness on `Fin 1`: `(⊥ : Digraph (Fin 1))` is strongly connected, loopless, and
acyclic, yet has spectral radius `0` and non-irreducible adjacency matrix, showing `[Nontrivial V]`
is sharp in `Digraph.IsStronglyConnected.isIrreducible_adjMatrix` and
`Digraph.IsStronglyConnected.spectralRadius_pos`. -/
theorem fin_one_bot_stronglyConnected_not_isIrreducible :
    (⊥ : Digraph (Fin 1)).IsStronglyConnected ∧
      (⊥ : Digraph (Fin 1)).IsLoopless ∧
      (⊥ : Digraph (Fin 1)).IsAcyclic ∧
      (adjMatrix (⊥ : Digraph (Fin 1)) ℝ) ^ 1 = 0 ∧
      (⊥ : Digraph (Fin 1)).spectralRadius = 0 ∧
      ¬ (adjMatrix (⊥ : Digraph (Fin 1)) ℝ).IsIrreducible := by
  refine ⟨isStronglyConnected_of_subsingleton ⊥, isLoopless_bot, isAcyclic_bot, ?_,
    spectralRadius_bot, ?_⟩
  · simp [adjMatrix_bot]
  · rw [isIrreducible_adjMatrix_iff]
    rintro ⟨_, hex⟩
    obtain ⟨v, hv⟩ := hex 0
    exact hv

end Witnesses

end Digraph
