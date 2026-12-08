module

public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import PaperLib.Analysis.Matrix.PencilInertia
public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.SetFamily.FranklRodl
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import PaperLib.Probability.Percolation.GraphPercolation

import TauCeti.Analysis.InnerProductSpace.BasisSpan

/-!
# Hermitian Inertia Calculus, Quantum Independence Number, and Walsh–Hadamard Separation

This module develops `Matrix.IsHermitian.nonnegInertia` (`n_{≥ 0}(A)`) and its applications to
spectral graph theory and quantum independence:

1. **Hermitian non-negative inertia `n_{≥ 0}(A)`**: definition, Sylvester congruence (`Z * A * Zᴴ`,
   `Zᴴ * A * Z`), principal submatrix monotonicity, block additivity, and subspace criterion.
2. **Hermitian weighted adjacency space `SimpleGraph.hermitianWeightedAdjSet`**: Hermitian weighted
   adjacency matrices, real embedding, submatrix closure, and Hermitian Cvetković bound.
3. **Quantum independent sets `SimpleGraph.IsQuantumIndepSet` and `SimpleGraph.quantumIndepNum`**:
   projective measurement independence number `α_q(G)`, `α(G) ≤ α_q(G)`, Wocjan–Elphick–Abiad
   inertia bound `α_q(G) ≤ n_{≥ 0}(A)`, and Lovász–Hoffman bounds.
4. **Walsh–Hadamard separation**: `2 ^ (2 ^ k) / 2 ^ k ≤ α_q(orthogonalityGraph (2 ^ k))`.
5. **Open inertia conjectures (`conj:alpha 2`, `conj:random`) and non-vacuity witnesses**.

## Main declarations

- `Matrix.IsHermitian.nonnegInertia` (`_def`, `_congr`, `_le_card`, `_zero`,
  `_map_algebraMap_real`, `_diagonal`, `_eq_card_sub_negInertia`, `_mul_mul_conjTranspose`,
  `_conjTranspose_mul_mul`, `_submatrix_le`, `_fromBlocks_zero`, `_fromBlocks_three_zero`),
  `finrank_le_nonnegInertia_euclideanSpace`, `finrank_le_nonnegInertia_of_nonneg`.
- `SimpleGraph.hermitianWeightedAdjSet` (`_def`, `mem_hermitianWeightedAdjSet_iff`,
  `zero_mem_hermitianWeightedAdjSet`, `weightedAdjSet_map_subset_hermitianWeightedAdjSet`,
  `hermitianWeightedAdjSet_submatrix`, `indepNum_le_nonnegInertia_of_mem_hermitianWeightedAdjSet`).
- `SimpleGraph.IsQuantumIndepSet` (`_def`, `_iff`, `.of_isNIndepSet`, `.le_nonnegInertia`,
  `.le_card`, `.le_lovaszTheta`), `SimpleGraph.quantumIndepNum` (`_def`,
  `bddAbove_isQuantumIndepSet`, `quantumIndepNum_le_nonnegInertia`, `quantumIndepNum_le_card`,
  `indepNum_le_quantumIndepNum`, `quantumIndepNum_le_lovaszTheta`,
  `quantumIndepNum_le_hoffman_ratio`).
- `SimpleGraph.two_pow_div_le_quantumIndepNum_orthogonalityGraph`,
  `SimpleGraph.InertiaUnboundedOnAlphaTwoConjecture`, `SimpleGraph.InertiaRandomGraphConjecture`,
  `exists_hermitianWeightedAdjSet_fin_two_witness`, `exists_nonnegInertia_fin_three_witness`,
  `exists_quantumIndepNum_orthogonalityGraph_witness`.

## Source correspondence (`QuantumIndependence.tex`)

- `\label{def:specgraph-nonneg-inertia}`, `\label{lem:sylvester}`, `\label{lem:monotone}`,
  `\label{prop:specgraph-nonneg-inertia-calc}`: `nonnegInertia` API.
- `\label{def:specgraph-hermitian-weighted-adj}`, `\label{thm:specgraph-hermitian-cvetkovic}`:
  `hermitianWeightedAdjSet` and Hermitian Cvetković bound.
- `\label{def:specgraph-quantum-indep}`, `\label{thm:specgraph-wea-quantum-inertia}`,
  `\label{thm:specgraph-quantum-lovasz-hoffman}`: `IsQuantumIndepSet`, `quantumIndepNum`, bounds.
- `\label{thm:specgraph-walsh-hadamard-quantum}`: Walsh–Hadamard bound.
- `\label{conj:alpha 2}`, `\label{conj:random}`: `InertiaUnboundedOnAlphaTwoConjecture`,
  `InertiaRandomGraphConjecture`.
- `\label{prop:specgraph-quantum-witnesses}`: finite non-vacuity witnesses.
-/

@[expose] public section

open scoped Finset InnerProductSpace Kronecker Matrix

namespace Matrix

/-! ### 1. Hermitian Non-Negative Eigenvalue Count `n_{≥ 0}(A)` -/

section NonnegInertia

variable {𝕜 k l m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The number `n_{≥ 0}(A)` of non-negative eigenvalues (counted with multiplicity) of a
Hermitian matrix `A`. -/
noncomputable def IsHermitian.nonnegInertia {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℕ :=
  #{i : n | 0 ≤ hA.eigenvalues i}

/-- Definitional unfolding of `Matrix.IsHermitian.nonnegInertia`. -/
theorem IsHermitian.nonnegInertia_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.nonnegInertia = #{i : n | 0 ≤ hA.eigenvalues i} := rfl

/-- `IsHermitian.nonnegInertia` depends only on the matrix, not on the proof of Hermiticity. -/
theorem IsHermitian.nonnegInertia_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.nonnegInertia = hB.nonnegInertia := by
  subst h; rfl

/-- `IsHermitian.nonnegInertia` never exceeds the ambient matrix size `Fintype.card n`. -/
theorem IsHermitian.nonnegInertia_le_card {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.nonnegInertia ≤ Fintype.card n := by
  rw [nonnegInertia_def, ← Finset.card_univ]; exact Finset.card_filter_le _ _

/-- `IsHermitian.nonnegInertia` equals `Fintype.card n - hA.negInertia`. -/
theorem IsHermitian.nonnegInertia_eq_card_sub_negInertia {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.nonnegInertia = Fintype.card n - hA.negInertia := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
    (p := fun i ↦ 0 ≤ hA.eigenvalues i)
  have hnot : #{i : n | ¬ 0 ≤ hA.eigenvalues i} = hA.negInertia := by
    rw [hA.negInertia_def]; congr 1; ext i; simp [not_le]
  rw [← hA.nonnegInertia_def, hnot, Finset.card_univ] at hpart; omega

/-- The zero matrix has all `Fintype.card n` eigenvalues non-negative. -/
@[simp, grind =]
theorem IsHermitian.nonnegInertia_zero :
    (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian).nonnegInertia = Fintype.card n := by
  rw [nonnegInertia_eq_card_sub_negInertia, IsHermitian.negInertia_zero, Nat.sub_zero]

/-- Casting a real symmetric matrix to an `RCLike` field `𝕜` preserves `nonnegInertia`. -/
@[grind =]
theorem IsHermitian.nonnegInertia_map_algebraMap_real {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.map_algebraMap_real (𝕜 := 𝕜)).nonnegInertia = hA.nonnegInertia := by
  rw [nonnegInertia_def, nonnegInertia_def, hA.card_eigenvalues_map_algebraMap_real_ge 0]

/-- The non-negative inertia of a real diagonal Hermitian matrix counts entries `≥ 0`. -/
@[simp]
theorem IsHermitian.nonnegInertia_diagonal {d : n → ℝ} :
    (isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : 𝕜))
      (by ext i; simp)).nonnegInertia = #{i : n | 0 ≤ d i} := by
  rw [nonnegInertia_eq_card_sub_negInertia, IsHermitian.negInertia_diagonal]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
    (p := fun i ↦ 0 ≤ d i)
  have hnot : #{i : n | ¬ 0 ≤ d i} = #{i : n | d i < 0} := by
    congr 1; ext i; simp [not_le]
  rw [hnot, Finset.card_univ] at hpart; omega

/-- **Sylvester's law of inertia (`Z * A * Zᴴ`)**: invertible congruence preserves
`nonnegInertia`. -/
theorem IsHermitian.nonnegInertia_mul_mul_conjTranspose {A Z : Matrix n n 𝕜} (hZ : IsUnit Z.det)
    (hA : A.IsHermitian) :
    (isHermitian_mul_mul_conjTranspose Z hA).nonnegInertia = hA.nonnegInertia := by
  rw [nonnegInertia_eq_card_sub_negInertia, nonnegInertia_eq_card_sub_negInertia,
    hA.negInertia_congr hZ]

/-- **Sylvester's law of inertia (`Zᴴ * A * Z`)**: invertible right `*`-congruence preserves
`nonnegInertia`. -/
theorem IsHermitian.nonnegInertia_conjTranspose_mul_mul {A Z : Matrix n n 𝕜} (hZ : IsUnit Z.det)
    (hA : A.IsHermitian) :
    (isHermitian_conjTranspose_mul_mul Z hA).nonnegInertia = hA.nonnegInertia := by
  rw [nonnegInertia_eq_card_sub_negInertia, nonnegInertia_eq_card_sub_negInertia,
    hA.negInertia_conjTranspose_mul_mul hZ]

/-- **Principal submatrix monotonicity**: any principal submatrix `A.submatrix f f` satisfies
`n_{≥ 0}(A.submatrix f f) ≤ n_{≥ 0}(A)`. -/
theorem IsHermitian.nonnegInertia_submatrix_le [Fintype m] [DecidableEq m] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (f : m ↪ n) :
    (hA.submatrix f).nonnegInertia ≤ hA.nonnegInertia :=
  (Interlaces.submatrix hA f).card_eigenvalues_ge_le 0

/-- Block direct sums act additively on `nonnegInertia`. -/
@[simp, grind =]
theorem IsHermitian.nonnegInertia_fromBlocks_zero [Fintype m] [DecidableEq m]
    {A₁ : Matrix n n 𝕜} {A₂ : Matrix m m 𝕜} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    (hA₁.fromBlocks conjTranspose_zero hA₂).nonnegInertia =
      hA₁.nonnegInertia + hA₂.nonnegInertia := by
  rw [nonnegInertia_eq_card_sub_negInertia, nonnegInertia_eq_card_sub_negInertia,
    nonnegInertia_eq_card_sub_negInertia, Fintype.card_sum,
    IsHermitian.negInertia_fromBlocks_zero hA₁ hA₂]
  have h1 := hA₁.posInertia_add_negInertia_add_nullity
  have h2 := hA₂.posInertia_add_negInertia_add_nullity; omega

/-- Three-block direct sums `A₁ ⊕ 0_k ⊕ A₂` add `Fintype.card k` to `nonnegInertia`. -/
theorem IsHermitian.nonnegInertia_fromBlocks_three_zero [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] {A₁ : Matrix n n 𝕜} {A₂ : Matrix m m 𝕜}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    (hA₁.fromBlocks conjTranspose_zero
      ((isHermitian_zero (n := k) (α := 𝕜)).fromBlocks conjTranspose_zero hA₂)).nonnegInertia =
      hA₁.nonnegInertia + Fintype.card k + hA₂.nonnegInertia := by
  rw [IsHermitian.nonnegInertia_fromBlocks_zero hA₁
      (isHermitian_zero.fromBlocks conjTranspose_zero hA₂),
    IsHermitian.nonnegInertia_fromBlocks_zero isHermitian_zero hA₂,
    IsHermitian.nonnegInertia_zero, add_assoc]

/-- **Subspace non-negative inertia criterion (`EuclideanSpace`)**: if `A` has non-negative
quadratic form on a subspace `U ≤ EuclideanSpace 𝕜 n`, then `finrank 𝕜 U ≤ hA.nonnegInertia`. -/
theorem IsHermitian.finrank_le_nonnegInertia_euclideanSpace {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (U : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    (hU : ∀ v ∈ U, 0 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜) :
    Module.finrank 𝕜 U ≤ hA.nonnegInertia := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let s : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter fun i ↦ hA.eigenvalues₀ i < 0
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 n) := b.spanIndices (s : Set (Fin (Fintype.card n)))
  have hdisj : Disjoint U W := by
    rw [Submodule.disjoint_def]; intro x hxU hxW; by_contra hx0
    have hge : 0 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := hU x hxU
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (Fintype.card n), b.repr x i₀ ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hx0 (b.repr.injective (PiLp.ext fun i ↦ by simpa using hnone i))
    have hi₀_mem : i₀ ∈ s := by
      by_contra hi₀_not; exact hi₀ (b.repr_eq_zero_of_mem_spanIndices hxW hi₀_not)
    have hneg_eig : hA.eigenvalues₀ i₀ < 0 := by simpa [s] using hi₀_mem
    have hre : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 =
        ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖b.repr x i‖ ^ 2 := by
      have hinner_eq : ⟪x, A.toEuclideanLin x⟫_𝕜 =
          ((∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖b.repr x i‖ ^ 2 : ℝ) : 𝕜) := by
        rw [← b.repr.inner_map_map x (A.toEuclideanLin x), PiLp.inner_apply]; push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hbi : A.toEuclideanLin (b i) = (hA.eigenvalues₀ i : 𝕜) • b i :=
          hT.apply_eigenvectorBasis finrank_euclideanSpace i
        have hcoord : b.repr (A.toEuclideanLin x) i = (hA.eigenvalues₀ i : 𝕜) * b.repr x i := by
          rw [b.repr_apply_apply, (hT (b i) x).symm, hbi, inner_smul_left, RCLike.conj_ofReal,
            ← b.repr_apply_apply]
        rw [RCLike.inner_apply', hcoord, ← mul_assoc, mul_comm (starRingEnd 𝕜 (b.repr x i)),
          mul_assoc, RCLike.conj_mul]
      rw [hinner_eq, RCLike.ofReal_re]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, hA.eigenvalues₀ i * ‖b.repr x i‖ ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      by_cases hi : i ∈ s
      · exact mul_nonpos_of_nonpos_of_nonneg (by simpa [s] using hi : hA.eigenvalues₀ i < 0).le
          (sq_nonneg _)
      · rw [b.repr_eq_zero_of_mem_spanIndices hxW hi, norm_zero, sq, mul_zero, mul_zero]
    have hi₀_lt : hA.eigenvalues₀ i₀ * ‖b.repr x i₀‖ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hneg_eig (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hre; linarith
  have hsum_le : Module.finrank 𝕜 U + Module.finrank 𝕜 W ≤ Fintype.card n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    have hle : Module.finrank 𝕜 ↥(U ⊔ W) ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) :=
      Submodule.finrank_le (U ⊔ W)
    rw [finrank_euclideanSpace] at hle; omega
  have hW_card : Module.finrank 𝕜 W = hA.negInertia := by
    rw [b.finrank_spanIndices s, hA.negInertia_def]
    refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective h) (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
    · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [IsHermitian.eigenvalues, e] using hi
    · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [IsHermitian.eigenvalues, e] using hj
  rw [hA.nonnegInertia_eq_card_sub_negInertia]; omega

/-- **Subspace non-negative inertia criterion (`n → 𝕜`)**: if `RCLike.re (star v ⬝ᵥ A *ᵥ v) ≥ 0`
on a subspace `U ≤ (n → 𝕜)`, then `finrank 𝕜 U ≤ hA.nonnegInertia`. -/
theorem IsHermitian.finrank_le_nonnegInertia_of_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (U : Submodule 𝕜 (n → 𝕜))
    (hU : ∀ v ∈ U, 0 ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v))) :
    Module.finrank 𝕜 U ≤ hA.nonnegInertia := by
  let L := (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm
  have hfin : Module.finrank 𝕜 U = Module.finrank 𝕜 (U.map L.toLinearMap) :=
    (Submodule.equivMapOfInjective L.toLinearMap L.injective U).finrank_eq
  rw [hfin]
  refine hA.finrank_le_nonnegInertia_euclideanSpace (U.map L.toLinearMap) ?_
  rintro w ⟨v, hv, rfl⟩
  have hinner : ⟪L v, A.toEuclideanLin (L v)⟫_𝕜 = star v ⬝ᵥ (A *ᵥ v) := by
    simp only [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simpa [hinner] using hU v hv

end NonnegInertia

end Matrix

namespace SimpleGraph

open PaperLib.SimpleGraph (lovaszTheta)

/-! ### 2. Hermitian Weighted Adjacency Space and Cvetković Inertia Bound -/

section HermitianWeightedAdj

variable {V W : Type*}

/-- The complex Hermitian weighted adjacency space of a simple graph `G`: Hermitian `V × V`
complex matrices with zero diagonal whose off-diagonal entries vanish on non-edges of `G`. -/
def hermitianWeightedAdjSet (G : SimpleGraph V) : Set (Matrix V V ℂ) :=
  {A : Matrix V V ℂ |
    A.IsHermitian ∧ (∀ u, A u u = 0) ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → A u v = 0}

/-- Definitional unfolding of `SimpleGraph.hermitianWeightedAdjSet`. -/
theorem hermitianWeightedAdjSet_def (G : SimpleGraph V) :
    G.hermitianWeightedAdjSet =
      {A : Matrix V V ℂ |
        A.IsHermitian ∧ (∀ u, A u u = 0) ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → A u v = 0} :=
  rfl

/-- Membership characterization for `SimpleGraph.hermitianWeightedAdjSet`. -/
@[simp, grind =]
theorem mem_hermitianWeightedAdjSet_iff {G : SimpleGraph V} {A : Matrix V V ℂ} :
    A ∈ G.hermitianWeightedAdjSet ↔
      A.IsHermitian ∧ (∀ u, A u u = 0) ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → A u v = 0 :=
  Iff.rfl

/-- The zero matrix belongs to `G.hermitianWeightedAdjSet`. -/
theorem zero_mem_hermitianWeightedAdjSet (G : SimpleGraph V) :
    (0 : Matrix V V ℂ) ∈ G.hermitianWeightedAdjSet :=
  ⟨Matrix.isHermitian_zero, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Every real symmetric weighted adjacency matrix maps into `G.hermitianWeightedAdjSet`. -/
theorem weightedAdjSet_map_subset_hermitianWeightedAdjSet (G : SimpleGraph V) :
    (fun M : Matrix V V ℝ ↦ M.map (algebraMap ℝ ℂ)) '' G.weightedAdjSet ⊆
      G.hermitianWeightedAdjSet := by
  rintro _ ⟨M, hM, rfl⟩
  rw [mem_weightedAdjSet_iff] at hM
  exact ⟨hM.1.isHermitian.map_algebraMap_real, fun u ↦ by simp [hM.2.1 u],
    fun u v huv hna ↦ by simp [hM.2.2 u v huv hna]⟩

/-- Principal submatrices of Hermitian weighted adjacency matrices remain Hermitian weighted
adjacency matrices for the pullback graph `G.comap f`. -/
theorem hermitianWeightedAdjSet_submatrix {G : SimpleGraph V} {A : Matrix V V ℂ}
    (hA : A ∈ G.hermitianWeightedAdjSet) (f : W ↪ V) :
    A.submatrix f f ∈ (G.comap f).hermitianWeightedAdjSet := by
  rw [mem_hermitianWeightedAdjSet_iff] at hA ⊢
  exact ⟨hA.1.submatrix f, fun u ↦ hA.2.1 (f u),
    fun u v huv hna ↦ hA.2.2 (f u) (f v) (fun h ↦ huv (f.injective h)) hna⟩

/-- **Hermitian Cvetković inertia bound**: for any finite simple graph `G` and any Hermitian
weighted adjacency matrix `A ∈ G.hermitianWeightedAdjSet`, `G.indepNum ≤ hA.nonnegInertia`. -/
theorem indepNum_le_nonnegInertia_of_mem_hermitianWeightedAdjSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (hmem : A ∈ G.hermitianWeightedAdjSet) : G.indepNum ≤ hA.nonnegInertia := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  let emb : s ↪ V := Function.Embedding.subtype fun u ↦ u ∈ s
  have hsub : A.submatrix emb emb = 0 := by
    rw [mem_hermitianWeightedAdjSet_iff] at hmem
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Matrix.submatrix_apply, Matrix.zero_apply, emb, Function.Embedding.subtype_apply]
    by_cases huv : u = v
    · exact huv ▸ hmem.2.1 u
    · exact hmem.2.2 u v huv (hs.isIndepSet hu hv huv)
  have hle := hA.nonnegInertia_submatrix_le emb
  rw [Matrix.IsHermitian.nonnegInertia_congr hsub (hA.submatrix emb) Matrix.isHermitian_zero,
    Matrix.IsHermitian.nonnegInertia_zero, Fintype.card_coe] at hle
  exact hs.card_eq ▸ hle

end HermitianWeightedAdj

/-! ### 3. Quantum Independent Sets and `α_q(G)` -/

section QuantumIndep

variable {V : Type*}

/-- A `(d, m)`-quantum independent set of a simple graph `G`: a family of `m` complete orthogonal
projection-valued measurements `P i : V → M_d(ℂ)` (`d > 0`) such that projections at distinct
measurement indices and adjacent or equal vertices are orthogonal (`P i u * P j v = 0`). -/
def IsQuantumIndepSet (G : SimpleGraph V) [Fintype V] (d m : ℕ)
    (P : Fin m → V → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  0 < d ∧ (∀ i u, IsStarProjection (P i u)) ∧ (∀ i, ∑ u : V, P i u = 1) ∧
    (∀ i j u v, i ≠ j → (u = v ∨ G.Adj u v) → P i u * P j v = 0)

/-- Definitional unfolding of `SimpleGraph.IsQuantumIndepSet`. -/
theorem isQuantumIndepSet_def (G : SimpleGraph V) [Fintype V] (d m : ℕ)
    (P : Fin m → V → Matrix (Fin d) (Fin d) ℂ) :
    G.IsQuantumIndepSet d m P ↔ 0 < d ∧ (∀ i u, IsStarProjection (P i u)) ∧
      (∀ i, ∑ u : V, P i u = 1) ∧
      (∀ i j u v, i ≠ j → (u = v ∨ G.Adj u v) → P i u * P j v = 0) := Iff.rfl

/-- Characterization of `SimpleGraph.IsQuantumIndepSet`. -/
theorem isQuantumIndepSet_iff {G : SimpleGraph V} [Fintype V] {d m : ℕ}
    {P : Fin m → V → Matrix (Fin d) (Fin d) ℂ} :
    G.IsQuantumIndepSet d m P ↔ 0 < d ∧ (∀ i u, IsStarProjection (P i u)) ∧
      (∀ i, ∑ u : V, P i u = 1) ∧
      (∀ i j u v, i ≠ j → (u = v ∨ G.Adj u v) → P i u * P j v = 0) := Iff.rfl

/-- Every classical `m`-element independent set induces a `(1, m)`-quantum independent set. -/
theorem IsQuantumIndepSet.of_isNIndepSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {s : Finset V} (hs : G.IsNIndepSet m s) :
    let e := (Fintype.equivOfCardEq (by simp [hs.card_eq]) : Fin m ≃ s)
    G.IsQuantumIndepSet 1 m fun i u ↦ if u = (e i).1 then 1 else 0 := by
  classical
  intro e
  refine ⟨Nat.one_pos, fun i u ↦ ?_, fun i ↦ by simp [Finset.sum_ite_eq'],
    fun i j u v hij huv ↦ ?_⟩
  · by_cases h : u = (e i).1
    · simp only [h, ↓reduceIte]; exact ⟨one_mul _, star_one _⟩
    · simp only [h, ↓reduceIte]; exact ⟨zero_mul _, star_zero _⟩
  · by_cases hu : u = (e i).1 <;> by_cases hv : v = (e j).1
    · exfalso
      have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
      rcases huv with rfl | hadj
      · exact hne (hu.symm.trans hv)
      · exact hs.isIndepSet (e i).2 (e j).2 hne (hu ▸ hv ▸ hadj)
    · simp [hu, hv]
    · simp [hu]
    · simp [hu]

/-- The **quantum independence number** `α_q(G)` of a finite simple graph `G`. -/
noncomputable def quantumIndepNum (G : SimpleGraph V) [Fintype V] : ℕ :=
  sSup {m : ℕ | ∃ d P, G.IsQuantumIndepSet d m P}

/-- Definitional unfolding of `SimpleGraph.quantumIndepNum`. -/
theorem quantumIndepNum_def (G : SimpleGraph V) [Fintype V] :
    G.quantumIndepNum = sSup {m : ℕ | ∃ d P, G.IsQuantumIndepSet d m P} :=
  rfl

section QuantumBounds

variable [Fintype V]

/-- **Wocjan–Elphick–Abiad quantum inertia bound**: for any `(d, m)`-quantum independent set on
`G` and any `A ∈ G.hermitianWeightedAdjSet`, `m ≤ hA.nonnegInertia`. -/
theorem IsQuantumIndepSet.le_nonnegInertia [DecidableEq V] {G : SimpleGraph V}
    {d m : ℕ} {P : Fin m → V → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumIndepSet d m P)
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (hmem : A ∈ G.hermitianWeightedAdjSet) :
    m ≤ hA.nonnegInertia := by
  rw [isQuantumIndepSet_iff] at hP
  rcases hP with ⟨hd, hproj, hsum, hdisj⟩
  rw [mem_hermitianWeightedAdjSet_iff] at hmem
  have hca : ∀ i u a c, star (P i u c a) = P i u a c := fun i u a c ↦ by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (hproj i u).isHermitian.eq a) c
  let U : Matrix (V × Fin d) (Fin m × Fin d) ℂ := Matrix.of fun (u, a) (i, b) ↦ P i u a b
  have hUU : Uᴴ * U = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, U,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff]
    have hterm : ∀ u : V, (∑ c : Fin d, star (P i u c a) * P j u c b) = (P i u * P j u) a b :=
      fun u ↦ by rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun c _ ↦ by rw [hca]
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij
      have hidem : ∀ u : V, P i u * P i u = P i u := fun u ↦ (hproj i u).isIdempotentElem.eq
      simp_rw [hidem]
      simpa [Matrix.sum_apply, Matrix.one_apply] using congrFun (congrFun (hsum i) a) b
    · have hzero : ∀ u : V, (P i u * P j u) a b = 0 := fun u ↦ by
        rw [hdisj i j u u hij (Or.inl rfl), Matrix.zero_apply]
      simp [hzero, hij]
  have hUAU : Uᴴ * (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * U =
      Matrix.diagonal fun _ : Fin m × Fin d ↦ ((0 : ℝ) : ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩; rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, U,
      Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one,
      mul_zero, zero_mul, Matrix.diagonal_apply, Complex.ofReal_zero, ite_self, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hinner : ∀ u : V, (∑ c : Fin d, star (P i u c a) *
        ∑ v : V, A u v * P j v c b) = ∑ v : V, A u v * (P i u * P j v) a b := fun u ↦ by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [hca]; ring
    simp_rw [hinner]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [hmem.2.1 u]
    · by_cases hadj : G.Adj u v
      · by_cases hij : i = j
        · subst hij
          rw [Matrix.mul_eq_zero_of_sum_isStarProjection_eq_one (fun w ↦ hproj i w) (hsum i) huv,
            Matrix.zero_apply, mul_zero]
        · rw [hdisj i j u v hij (Or.inr hadj), Matrix.zero_apply, mul_zero]
      · simp [hmem.2.2 u v huv hadj]
  have hcomp := (hA.kronecker_one (m := Fin d)).card_le_card_eigenvalues_ge_of_conjTranspose_mul_mul
    hUU hUAU (c := 0) (fun _ ↦ le_rfl)
  rw [hA.card_eigenvalues_kronecker_one_ge 0, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, ← hA.nonnegInertia_def, mul_comm d] at hcomp
  exact Nat.le_of_mul_le_mul_right hcomp hd

/-- Every `(d, m)`-quantum independent set satisfies `m ≤ Fintype.card V`. -/
theorem IsQuantumIndepSet.le_card {G : SimpleGraph V} {d m : ℕ}
    {P : Fin m → V → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumIndepSet d m P) :
    m ≤ Fintype.card V := by
  classical
  have h := hP.le_nonnegInertia Matrix.isHermitian_zero G.zero_mem_hermitianWeightedAdjSet
  rwa [Matrix.IsHermitian.nonnegInertia_zero] at h

/-- The set of achievable quantum independent set sizes `{m | ∃ d P, G.IsQuantumIndepSet d m P}`
is bounded above by `Fintype.card V`. -/
theorem bddAbove_isQuantumIndepSet (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ d P, G.IsQuantumIndepSet d m P} :=
  ⟨Fintype.card V, by rintro m ⟨d, P, hP⟩; exact hP.le_card⟩

/-- **Wocjan–Elphick–Abiad quantum inertia bound**: `G.quantumIndepNum ≤ hA.nonnegInertia` for
every Hermitian weighted adjacency matrix `A ∈ G.hermitianWeightedAdjSet`. -/
theorem quantumIndepNum_le_nonnegInertia [DecidableEq V] (G : SimpleGraph V) {A : Matrix V V ℂ}
    (hA : A.IsHermitian) (hmem : A ∈ G.hermitianWeightedAdjSet) :
    G.quantumIndepNum ≤ hA.nonnegInertia := by
  rw [quantumIndepNum_def]
  by_cases hne : {m : ℕ | ∃ d P, G.IsQuantumIndepSet d m P}.Nonempty
  · exact csSup_le hne fun m ⟨d, P, hP⟩ ↦ hP.le_nonnegInertia hA hmem
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- The quantum independence number never exceeds the vertex cardinality `Fintype.card V`. -/
theorem quantumIndepNum_le_card (G : SimpleGraph V) :
    G.quantumIndepNum ≤ Fintype.card V := by
  classical
  have h := G.quantumIndepNum_le_nonnegInertia Matrix.isHermitian_zero
    G.zero_mem_hermitianWeightedAdjSet
  rwa [Matrix.IsHermitian.nonnegInertia_zero] at h

/-- Classical independence number is at most quantum independence number: `α(G) ≤ α_q(G)`. -/
theorem indepNum_le_quantumIndepNum (G : SimpleGraph V) :
    G.indepNum ≤ G.quantumIndepNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [quantumIndepNum_def]
  exact le_csSup G.bddAbove_isQuantumIndepSet ⟨1, _, IsQuantumIndepSet.of_isNIndepSet hs⟩

private lemma lovaszTheta_eq_zero_of_isEmpty (G : SimpleGraph V) [IsEmpty V] :
    lovaszTheta G = 0 := by
  have hempty : G.lovaszThetaSet = ∅ := by
    ext B; simp only [mem_lovaszThetaSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, htr, _⟩; simp [Matrix.trace] at htr
  simp [lovaszTheta_def, hempty]

/-- **Quantum Lovász sandwich bound**: every `(d, m)`-quantum independent set satisfies
`(m : ℝ) ≤ lovaszTheta G`. -/
theorem IsQuantumIndepSet.le_lovaszTheta {G : SimpleGraph V} {d m : ℕ}
    {P : Fin m → V → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumIndepSet d m P) :
    (m : ℝ) ≤ lovaszTheta G := by
  classical
  rw [isQuantumIndepSet_iff] at hP
  rcases hP with ⟨hd, hproj, hsum, hdisj⟩
  by_cases hm : m = 0
  · subst hm; simp only [Nat.cast_zero]
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.lovaszTheta_eq_zero_of_isEmpty]
    · exact zero_le_one.trans G.one_le_lovaszTheta
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let Q : V → Matrix (Fin d) (Fin d) ℂ := fun u ↦ ∑ i : Fin m, P i u
    have hQ_proj : ∀ u, IsStarProjection (Q u) := fun u ↦
      Matrix.isStarProjection_sum_of_pairwise_mul_eq_zero (fun i _ ↦ hproj i u)
        fun i _ j _ hij ↦ hdisj i j u u hij (Or.inl rfl)
    have hQ_sum : ∑ u : V, Q u = (m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      calc ∑ u : V, Q u = ∑ i : Fin m, ∑ u : V, P i u := Finset.sum_comm
        _ = ∑ _i : Fin m, (1 : Matrix (Fin d) (Fin d) ℂ) := Finset.sum_congr rfl fun i _ ↦ hsum i
        _ = (m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    let c : ℝ := (m : ℝ) * (d : ℝ)
    have hc_pos : 0 < c := mul_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hd)
    have hc_ne : c ≠ 0 := hc_pos.ne'
    let M : Matrix V V ℝ := Matrix.of fun u v ↦ c⁻¹ * Complex.re (Q u * Q v).trace
    have hM_mem : M ∈ G.lovaszThetaSet := by
      rw [mem_lovaszThetaSet_iff]
      have hM_herm : M.IsHermitian := by
        ext u v; simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
        rw [Matrix.trace_mul_comm]
      refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_, ?_, ?_⟩
      · let S : Matrix (Fin d) (Fin d) ℂ := ∑ u : V, (x u : ℂ) • Q u
        have hS_herm : Sᴴ = S := by
          simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
          exact Finset.sum_congr rfl fun u _ ↦ by simp [(hQ_proj u).isHermitian.eq]
        have hquad : star x ⬝ᵥ (M *ᵥ x) = c⁻¹ * Complex.re (Sᴴ * S).trace := by
          rw [hS_herm]
          simp only [S, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, star_trivial, dotProduct,
            Matrix.mulVec, M, Matrix.of_apply, Finset.mul_sum, Complex.re_sum,
            ← Complex.ofReal_mul, Complex.re_ofReal_mul]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Matrix.trace_mul_comm (Q v) (Q u)]; ring
        rw [hquad]; refine mul_nonneg (inv_nonneg.mpr hc_pos.le) ?_
        change 0 ≤ RCLike.re (Sᴴ * S).trace
        open scoped Matrix.Norms.Frobenius in
        rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
        exact sq_nonneg _
      · calc M.trace = ∑ u : V, c⁻¹ * Complex.re (Q u * Q u).trace := by simp [Matrix.trace, M]
          _ = ∑ u : V, c⁻¹ * Complex.re (Q u).trace :=
              Finset.sum_congr rfl fun u _ ↦ by rw [(hQ_proj u).isIdempotentElem.eq]
          _ = c⁻¹ * Complex.re ((∑ u : V, Q u).trace) := by
              rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]
          _ = 1 := by
              rw [hQ_sum]
              simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
                ← Nat.cast_mul, Complex.natCast_re]
              push_cast; exact inv_mul_cancel₀ hc_ne
      · intro u v huv
        have hQuv : Q u * Q v = 0 := by
          simp only [Q, Finset.sum_mul]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hij : i = j
          · subst hij; exact Matrix.mul_eq_zero_of_sum_isStarProjection_eq_one
              (fun w ↦ hproj i w) (hsum i) (G.ne_of_adj huv)
          · exact hdisj i j u v hij (Or.inr huv)
        simp [M, hQuv]
    have hsum_M : (∑ u : V, ∑ v : V, M u v) = (m : ℝ) := by
      have hQQ : (∑ u : V, Q u) * (∑ v : V, Q v) =
          ((m * m : ℕ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        rw [hQ_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        congr 1; push_cast; ring
      calc (∑ u : V, ∑ v : V, M u v)
          = c⁻¹ * Complex.re (((∑ u : V, Q u) * (∑ v : V, Q v)).trace) := by
            simp only [M, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
              Complex.re_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Matrix.trace_mul_comm (Q u) (Q v)]
        _ = c⁻¹ * ((m : ℝ) * c) := by
            rw [hQQ]; simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
              smul_eq_mul, ← Nat.cast_mul, Complex.natCast_re]
            push_cast; dsimp [c]; ring
        _ = (m : ℝ) := by rw [mul_left_comm, inv_mul_cancel₀ hc_ne, mul_one]
    exact hsum_M ▸ sum_le_lovaszTheta hM_mem

/-- **Quantum Lovász sandwich bound**: `(G.quantumIndepNum : ℝ) ≤ lovaszTheta G`. -/
theorem quantumIndepNum_le_lovaszTheta (G : SimpleGraph V) :
    (G.quantumIndepNum : ℝ) ≤ lovaszTheta G := by
  rw [quantumIndepNum_def]
  by_cases hne : {m : ℕ | ∃ d P, G.IsQuantumIndepSet d m P}.Nonempty
  · obtain ⟨d, P, hP⟩ := Nat.sSup_mem hne G.bddAbove_isQuantumIndepSet; exact hP.le_lovaszTheta
  · simp only [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.lovaszTheta_eq_zero_of_isEmpty]
    · exact zero_le_one.trans G.one_le_lovaszTheta

/-- **Quantum Hoffman ratio bound**: on any nonempty `k`-regular graph (`1 ≤ k`), `α_q(G)` is at
most the Hoffman ratio bound `-|V| * μ / (k - μ)`. -/
theorem quantumIndepNum_le_hoffman_ratio [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (G.quantumIndepNum : ℝ) ≤ -(Fintype.card V : ℝ) * μ / ((k : ℝ) - μ) :=
  G.quantumIndepNum_le_lovaszTheta.trans (G.lovaszTheta_le_hoffman_ratio hreg hk)

end QuantumBounds

end QuantumIndep

/-! ### 4. Walsh–Hadamard Quantum Independent Set on `orthogonalityGraph (2 ^ k)` -/

section WalshHadamard

private def boolZModEquiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma bool_sign_mul_bool_sign (x y : ZMod 2) :
    (if boolZModEquiv.symm x then (1 : ℝ) else -1) *
      (if boolZModEquiv.symm y then (1 : ℝ) else -1) = if x + y = 0 then 1 else -1 := by
  have hdz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hdz x with rfl | rfl <;> rcases hdz y with rfl | rfl
  · simp [show boolZModEquiv.symm 0 = false from rfl]
  · simp [show boolZModEquiv.symm 0 = false from rfl, show boolZModEquiv.symm 1 = true from rfl]
  · simp [show boolZModEquiv.symm 0 = false from rfl, show boolZModEquiv.symm 1 = true from rfl]
  · simp [show boolZModEquiv.symm 1 = true from rfl, show (1 : ZMod 2) + 1 = 0 from rfl]

private lemma zmod2_sign_add_one (x : ZMod 2) :
    (if x + 1 = 0 then (1 : ℝ) else -1) = -(if x = 0 then 1 else -1) := by
  have hdz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hdz x with rfl | rfl
  · simp
  · simp [show (1 : ZMod 2) + 1 = 0 from rfl, show (1 : ZMod 2) ≠ 0 from by decide]

private def walshHom (k : ℕ) (eD : Fin (2 ^ k) ≃ (Fin k → Bool)) :
    (Fin k → ZMod 2) →+ (Fin (2 ^ k) → ZMod 2) where
  toFun a i := ∑ r : Fin k, if eD i r then a r else 0
  map_zero' := by ext i; simp
  map_add' a b := by
    ext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp

private lemma walshHom_injective (k : ℕ) (eD : Fin (2 ^ k) ≃ (Fin k → Bool)) :
    Function.Injective (walshHom k eD) := by
  rw [injective_iff_map_eq_zero]; intro a ha; ext r
  simpa [walshHom] using congrFun ha (eD.symm fun j ↦ decide (j = r))

private noncomputable def walshVec (N : ℕ) (u : Fin N → Bool) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i ↦ (((Real.sqrt N)⁻¹ * (if u i then (1 : ℝ) else -1) : ℝ) : ℂ)

private lemma norm_walshVec {N : ℕ} (hN : 0 < N) (u : Fin N → Bool) : ‖walshVec N u‖ = 1 := by
  have hsq : ‖walshVec N u‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [walshVec, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), ite_pow, one_pow, even_two, Even.neg_pow,
      ite_self, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
  nlinarith [norm_nonneg (walshVec N u)]

private lemma inner_walshVec_eq {N : ℕ} (u v : Fin N → Bool) :
    ⟪walshVec N u, walshVec N v⟫_ℂ =
      ((((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹) *
        ∑ j : Fin N, (if u j then (1 : ℝ) else -1) * (if v j then (1 : ℝ) else -1) : ℝ) : ℂ) := by
  simp only [walshVec, PiLp.inner_apply, RCLike.inner_apply, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isStarProjection_walshVec {N : ℕ} (hN : 0 < N) (u : Fin N → Bool) :
    IsStarProjection (Matrix.vecMulVec (walshVec N u).ofLp (star (walshVec N u).ofLp)) := by
  have ho : Orthonormal ℂ (fun _ : Fin 1 ↦ walshVec N u) := orthonormal_iff_ite.mpr fun a b ↦ by
    cases Subsingleton.elim a b; simp [inner_self_eq_norm_sq_to_K, norm_walshVec hN u]
  simpa using Matrix.isStarProjection_sum_vecMulVec ho

/-- **Walsh–Hadamard quantum independent set**: for every `k : ℕ`, the Boolean orthogonality
graph `orthogonalityGraph (2 ^ k)` satisfies `2 ^ (2 ^ k) / 2 ^ k ≤ α_q`. -/
theorem two_pow_div_le_quantumIndepNum_orthogonalityGraph (k : ℕ) :
    2 ^ (2 ^ k) / 2 ^ k ≤ (orthogonalityGraph (2 ^ k)).quantumIndepNum := by
  classical
  set N := 2 ^ k
  have hN_pos : 0 < N := Nat.two_pow_pos k
  let eD : Fin N ≃ (Fin k → Bool) := Fintype.equivOfCardEq (by simp [N])
  let φH := walshHom k eD
  have hφH_inj : Function.Injective φH := walshHom_injective k eD
  let H : AddSubgroup (Fin N → ZMod 2) := φH.range
  have hcard_H : Nat.card H = N := by
    have heqv : (Fin k → ZMod 2) ≃ H :=
      { toFun := fun a ↦ ⟨φH a, a, rfl⟩, invFun := fun y ↦ y.2.choose
        left_inv := fun a ↦ hφH_inj (⟨φH a, a, rfl⟩ : H).2.choose_spec
        right_inv := fun y ↦ Subtype.ext y.2.choose_spec }
    rw [← Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      ZMod.card]
  have hprod := H.card_mul_index
  have hcard_G : Nat.card (Fin N → ZMod 2) = 2 ^ N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hcard_H, hcard_G, AddSubgroup.index_eq_card, Nat.card_eq_fintype_card] at hprod
  let m := 2 ^ N / N
  have hm_eq : Fintype.card ((Fin N → ZMod 2) ⧸ H) = m := by
    dsimp [m]; rw [← hprod, Nat.mul_div_cancel_left _ hN_pos]
  let eQ : Fin m ≃ (Fin N → ZMod 2) ⧸ H := Fintype.equivOfCardEq (by simp [hm_eq])
  let eV : (Fin N → Bool) ≃ (Fin N → ZMod 2) := Equiv.piCongrRight fun _ ↦ boolZModEquiv
  let P : Fin m → (Fin N → Bool) → Matrix (Fin N) (Fin N) ℂ := fun i u ↦
    if QuotientAddGroup.mk (eV u) = eQ i then
      Matrix.vecMulVec (walshVec N u).ofLp (star (walshVec N u).ofLp)
    else 0
  have hP_proj : ∀ i u, IsStarProjection (P i u) := fun i u ↦ by
    dsimp only [P]; split_ifs
    · exact isStarProjection_walshVec hN_pos u
    · exact ⟨zero_mul _, star_zero _⟩
  have hP_sum : ∀ i, ∑ u : Fin N → Bool, P i u = 1 := fun i ↦ by
    obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (eQ i)
    let emb : (Fin k → ZMod 2) → (Fin N → Bool) := fun a ↦ eV.symm (g + φH a)
    have hemb_inj : Function.Injective emb :=
      fun a b h ↦ hφH_inj (add_left_cancel (eV.symm.injective h))
    have hcoset : ∀ u : Fin N → Bool,
        QuotientAddGroup.mk (eV u) = eQ i ↔ ∃ a, emb a = u := fun u ↦ by
      rw [← hg, QuotientAddGroup.eq, AddMonoidHom.mem_range]
      constructor
      · rintro ⟨a, ha⟩; refine ⟨-a, eV.injective ?_⟩
        simp only [emb, Equiv.apply_symm_apply, map_neg]; rw [ha]; abel
      · rintro ⟨a, rfl⟩; refine ⟨-a, ?_⟩
        simp only [emb, Equiv.apply_symm_apply, map_neg]; abel
    let ψ : (Fin k → ZMod 2) → EuclideanSpace ℂ (Fin N) := fun a ↦ walshVec N (emb a)
    have hψ_ortho : Orthonormal ℂ ψ := by
      rw [orthonormal_iff_ite]; intro a b
      by_cases hab : a = b
      · subst hab; simp [ψ, inner_self_eq_norm_sq_to_K, norm_walshVec hN_pos]
      · simp only [hab, ↓reduceIte]
        have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
        obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin k, (a - b) r₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        have hr₀_one : (a - b) r₀ = 1 := by
          generalize hx : (a - b) r₀ = x at hr₀ ⊢; fin_cases x
          · exact (hr₀ rfl).elim
          · rfl
        let σ : Fin N ≃ Fin N :=
          { toFun := fun j ↦ eD.symm (fun r ↦ if r = r₀ then !(eD j r) else eD j r)
            invFun := fun j ↦ eD.symm (fun r ↦ if r = r₀ then !(eD j r) else eD j r)
            left_inv := fun j ↦ eD.injective (by ext r; simp; split_ifs <;> simp)
            right_inv := fun j ↦ eD.injective (by ext r; simp; split_ifs <;> simp) }
        have h2z : ∀ x : ZMod 2, x + x = 0 := by decide
        have hsubz : ∀ x y : ZMod 2, x + y = x - y := by decide
        have hinner_real : (∑ j : Fin N, (if emb a j then (1 : ℝ) else -1) *
            (if emb b j then (1 : ℝ) else -1)) = 0 := by
          let S : ℝ := ∑ j : Fin N, if φH (a - b) j = 0 then 1 else -1
          have hprod_eq : ∀ j : Fin N, (if emb a j then (1 : ℝ) else -1) *
              (if emb b j then (1 : ℝ) else -1) = if φH (a - b) j = 0 then 1 else -1 := fun j ↦ by
            change (if boolZModEquiv.symm (g j + φH a j) then (1 : ℝ) else -1) *
              (if boolZModEquiv.symm (g j + φH b j) then (1 : ℝ) else -1) = _
            rw [bool_sign_mul_bool_sign, show (g j + φH a j) + (g j + φH b j) = φH (a - b) j by
              rw [map_sub, Pi.sub_apply]
              calc (g j + φH a j) + (g j + φH b j) = (g j + g j) + (φH a j + φH b j) := by ring
                _ = φH a j - φH b j := by rw [h2z, zero_add, hsubz]]
          have hσ_shift : ∀ j : Fin N, φH (a - b) (σ j) = φH (a - b) j + 1 := fun j ↦ by
            have hterm : ∀ r : Fin k, (if eD (σ j) r then (a - b) r else 0) =
                (if eD j r then (a - b) r else 0) + (if r = r₀ then 1 else 0) := fun r ↦ by
              dsimp only [σ, Equiv.coe_fn_mk]; simp only [eD.apply_symm_apply]
              by_cases hr : r = r₀
              · subst hr; cases eD j r <;> simp [hr₀_one, show (1 + 1 : ZMod 2) = 0 from rfl]
              · simp [hr]
            simp only [φH, walshHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hterm,
              Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hS_neg : S = -S := by
            calc S = ∑ j : Fin N, if φH (a - b) (σ j) = 0 then 1 else -1 :=
                  (Equiv.sum_comp σ fun j ↦ if φH (a - b) j = 0 then (1 : ℝ) else -1).symm
              _ = ∑ j : Fin N, if φH (a - b) j + 1 = 0 then 1 else -1 := by simp_rw [hσ_shift]
              _ = ∑ j : Fin N, -(if φH (a - b) j = 0 then (1 : ℝ) else -1) :=
                  Finset.sum_congr rfl fun j _ ↦ zmod2_sign_add_one _
              _ = -S := by dsimp only [S]; rw [Finset.sum_neg_distrib]
          simp_rw [hprod_eq]; change S = 0; linarith
        dsimp only [ψ]; rw [inner_walshVec_eq, hinner_real, mul_zero, Complex.ofReal_zero]
    let Q := ∑ a : Fin k → ZMod 2, Matrix.vecMulVec (ψ a).ofLp (star (ψ a).ofLp)
    have hsum_eq : ∑ u : Fin N → Bool, P i u = Q := by
      rw [show ∑ u : Fin N → Bool, P i u =
          ∑ u ∈ Finset.univ.filter (fun u ↦ QuotientAddGroup.mk (eV u) = eQ i),
            Matrix.vecMulVec (walshVec N u).ofLp (star (walshVec N u).ofLp) from by
          rw [Finset.sum_filter]]
      refine (Finset.sum_bij (fun a _ ↦ emb a) (fun a _ ↦ ?_) (fun a b _ _ h ↦ hemb_inj h)
        (fun u hu ↦ ?_) (fun a _ ↦ rfl)).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hcoset (emb a)).mpr ⟨a, rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨a, ha⟩ := (hcoset u).mp hu; exact ⟨a, Finset.mem_univ a, ha⟩
    rw [hsum_eq]
    have hQ : IsStarProjection Q := Matrix.isStarProjection_sum_vecMulVec hψ_ortho
    have h1Q : IsStarProjection (1 - Q) := ⟨by
      change (1 - Q) * (1 - Q) = 1 - Q
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        hQ.isIdempotentElem.eq]; abel,
      by change (1 - Q)ᴴ = 1 - Q
         rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.isHermitian.eq]⟩
    have hQ_tr : Q.trace = (N : ℂ) := by
      have htr1 : ∀ a : Fin k → ZMod 2,
          (Matrix.vecMulVec (ψ a).ofLp (star (ψ a).ofLp)).trace = 1 := fun a ↦ by
        rw [Matrix.trace_vecMulVec, dotProduct_comm]
        have hinner : star (ψ a).ofLp ⬝ᵥ (ψ a).ofLp = ⟪ψ a, ψ a⟫_ℂ := by
          rw [PiLp.inner_apply]; simp only [dotProduct, RCLike.inner_apply, mul_comm]; rfl
        rw [hinner, inner_self_eq_norm_sq_to_K, norm_walshVec hN_pos]; simp
      simp [Q, Matrix.trace_sum, htr1, N]
    have hrk : (1 - Q).rank = 0 := by
      have h := Matrix.isStarProjection_re_trace_eq_rank h1Q
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hQ_tr, sub_self, map_zero] at h
      simpa using h.symm
    have h1Q_zero : 1 - Q = 0 := by
      have hbot : LinearMap.range (1 - Q).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp (by simpa [Matrix.rank] using hrk)
      ext r c; let ec : Fin N → ℂ := fun j ↦ if j = c then 1 else 0
      have hv : (1 - Q).mulVecLin ec ∈ (⊥ : Submodule ℂ (Fin N → ℂ)) :=
        hbot ▸ LinearMap.mem_range_self _ _
      rw [Submodule.mem_bot] at hv
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ec, Matrix.one_apply]
        using congrFun hv r
    exact (sub_eq_zero.mp h1Q_zero).symm
  have hP_disj : ∀ i j u v, i ≠ j → (u = v ∨ (orthogonalityGraph N).Adj u v) →
      P i u * P j v = 0 := fun i j u v hij huv ↦ by
    dsimp only [P]
    by_cases hi : QuotientAddGroup.mk (eV u) = eQ i
    · by_cases hj : QuotientAddGroup.mk (eV v) = eQ j
      · simp only [hi, ↓reduceIte, hj]
        have huv_ne : u ≠ v := by rintro rfl; exact hij (eQ.injective (hi.symm.trans hj))
        have hinner : ⟪walshVec N u, walshVec N v⟫_ℂ = 0 := by
          have hcast : (∑ r : Fin N, (if u r then (1 : ℝ) else -1) *
              (if v r then (1 : ℝ) else -1)) = 0 := by exact_mod_cast
            (orthogonalityGraph_adj_iff_sum_sign_eq_zero huv_ne).mp (huv.resolve_left huv_ne)
          rw [inner_walshVec_eq, hcast, mul_zero, Complex.ofReal_zero]
        have htr : ((Matrix.vecMulVec (walshVec N u).ofLp (star (walshVec N u).ofLp))ᴴ *
            Matrix.vecMulVec (walshVec N v).ofLp (star (walshVec N v).ofLp)).trace = 0 := by
          simpa using (Matrix.trace_conjTranspose_mul_eq_zero_iff_forall_inner_eq_zero
            (ψ := fun _ : Fin 1 ↦ walshVec N u) (φ := fun _ : Fin 1 ↦ walshVec N v)
            rfl rfl).mpr (fun _ _ ↦ hinner)
        have hsp_u := hP_proj i u; have hsp_v := hP_proj j v
        simp only [P, hi, ↓reduceIte, hj] at hsp_u hsp_v
        exact (Matrix.trace_conjTranspose_mul_eq_zero_iff_mul_eq_zero_of_isStarProjection
          hsp_u hsp_v).mp htr
      · simp [hj]
    · simp [hi]
  rw [quantumIndepNum_def]
  exact le_csSup (orthogonalityGraph N).bddAbove_isQuantumIndepSet
    ⟨N, P, ⟨hN_pos, hP_proj, hP_sum, hP_disj⟩⟩

end WalshHadamard

/-! ### 5. Open Conjectures and Non-Vacuity Witnesses -/

section Conjectures

/-- **Unbounded Inertia Gap at `α(G) = 2` (`conj:alpha 2`)**: for every `k : ℕ`, there exists a
finite simple graph `G` with `G.indepNum = 2` such that every real symmetric weighted adjacency
matrix `W ∈ G.weightedAdjSet` has at least `k` non-negative eigenvalues. -/
def InertiaUnboundedOnAlphaTwoConjecture : Prop :=
  ∀ k : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum = 2 ∧
    ∀ (W : Matrix (Fin n) (Fin n) ℝ) (hW : W ∈ G.weightedAdjSet),
      k ≤ (mem_weightedAdjSet_iff.mp hW).1.isHermitian.nonnegInertia

/-- Definitional unfolding of `SimpleGraph.InertiaUnboundedOnAlphaTwoConjecture`. -/
theorem inertiaUnboundedOnAlphaTwoConjecture_def :
    InertiaUnboundedOnAlphaTwoConjecture ↔
      ∀ k : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum = 2 ∧
        ∀ (W : Matrix (Fin n) (Fin n) ℝ) (hW : W ∈ G.weightedAdjSet),
          k ≤ (mem_weightedAdjSet_iff.mp hW).1.isHermitian.nonnegInertia := Iff.rfl

/-- **Random-Graph Inertia Bound Conjecture (`conj:random`)**: asymptotically almost surely under
homogeneous `G(n, 1/2)` (`SimpleGraph.bondMeasure` on `⊤ : SimpleGraph (Fin n)` with `p = 1/2`),
every real symmetric weighted adjacency matrix `W` has `n_{≥ 0}(W) ≥ c * (n / log n)`. -/
def InertiaRandomGraphConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun n : ℕ ↦
    ((⊤ : SimpleGraph (Fin n)).bondMeasure ⟨1 / 2, by norm_num, by norm_num⟩).real
      {ω | ∀ (W : Matrix (Fin n) (Fin n) ℝ)
        (hW : W ∈ ((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).weightedAdjSet),
          c * ((n : ℝ) / Real.log (n : ℝ)) ≤
            ((mem_weightedAdjSet_iff.mp hW).1.isHermitian.nonnegInertia : ℝ)})
    Filter.atTop (nhds 1)

/-- Definitional unfolding of `SimpleGraph.InertiaRandomGraphConjecture`. -/
theorem inertiaRandomGraphConjecture_def :
    InertiaRandomGraphConjecture ↔
      ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun n : ℕ ↦
        ((⊤ : SimpleGraph (Fin n)).bondMeasure ⟨1 / 2, by norm_num, by norm_num⟩).real
          {ω | ∀ (W : Matrix (Fin n) (Fin n) ℝ)
            (hW : W ∈ ((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).weightedAdjSet),
              c * ((n : ℝ) / Real.log (n : ℝ)) ≤
                ((mem_weightedAdjSet_iff.mp hW).1.isHermitian.nonnegInertia : ℝ)})
        Filter.atTop (nhds 1) := Iff.rfl

end Conjectures

section Witnesses

private lemma nonnegInertia_eq_card_of_congr_diag {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A Z : Matrix n n 𝕜} (hA : A.IsHermitian) (hZ : IsUnit Z.det)
    {d : n → ℝ} (hZAZ : Z * A * Zᴴ = Matrix.diagonal fun i ↦ (d i : 𝕜))
    (s : Finset n) (hs : ∀ i, 0 ≤ d i ↔ i ∈ s) : hA.nonnegInertia = s.card := by
  rw [← hA.nonnegInertia_mul_mul_conjTranspose hZ, Matrix.IsHermitian.nonnegInertia_congr hZAZ _
    (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)),
    Matrix.IsHermitian.nonnegInertia_diagonal]
  congr 1; ext i; simpa using hs i

/-- Non-vacuity witness on `K_2` (`Fin 2`): a strictly complex Hermitian weighted adjacency matrix
with off-diagonal entry `I`, `nonnegInertia = 1`, and `quantumIndepNum = 1`. -/
theorem exists_hermitianWeightedAdjSet_fin_two_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian),
      A ∈ (⊤ : SimpleGraph (Fin 2)).hermitianWeightedAdjSet ∧
      A 0 1 = Complex.I ∧ hA.nonnegInertia = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).quantumIndepNum = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then Complex.I else -Complex.I
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hmem : A ∈ (⊤ : SimpleGraph (Fin 2)).hermitianWeightedAdjSet :=
    ⟨hA, fun u ↦ by fin_cases u <;> simp [A], fun u v huv hna ↦ False.elim (hna huv)⟩
  let Z : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then Complex.I else -Complex.I
  have hZ : IsUnit Z.det := by
    have hdet : Z.det = -2 * Complex.I := by rw [Matrix.det_fin_two]; simp [Z]; ring
    rw [hdet]; exact isUnit_iff_ne_zero.mpr (by simp [Complex.I_ne_zero])
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -2
  have hZAZ : Z * A * Zᴴ = Matrix.diagonal fun i ↦ (d i : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z, A, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> ring
  have hnonneg : hA.nonnegInertia = 1 := by
    refine (nonnegInertia_eq_card_of_congr_diag hA hZ hZAZ {0} fun i ↦ ?_).trans
      (Finset.card_singleton 0)
    by_cases hi0 : i = 0
    · subst hi0; exact iff_of_true (by change (0 : ℝ) ≤ 2; norm_num) (by decide)
    · have hi1 : i = 1 := by fin_cases i <;> simp_all
      subst hi1; exact iff_of_false (by change ¬ (0 : ℝ) ≤ -2; norm_num) (by decide)
  have hq : (⊤ : SimpleGraph (Fin 2)).quantumIndepNum = 1 := by
    apply le_antisymm
    · simpa [hnonneg] using (⊤ : SimpleGraph (Fin 2)).quantumIndepNum_le_nonnegInertia hA hmem
    · have h1 : (⊤ : SimpleGraph (Fin 2)).IsIndepSet ({0} : Finset (Fin 2)) := by
        intro x hx y hy hne
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact (hne (hx.trans hy.symm)).elim
      exact (by simpa using h1.card_le_indepNum : 1 ≤ (⊤ : SimpleGraph (Fin 2)).indepNum).trans
        (⊤ : SimpleGraph (Fin 2)).indepNum_le_quantumIndepNum
  exact ⟨A, hA, hmem, by simp [A], hnonneg, hq⟩

/-- Non-vacuity witness on `K_3` (`Fin 3`): the adjacency matrix `A` has `nonnegInertia = 1`,
while `-A` has `nonnegInertia = 2` (illustrating asymmetry of `nonnegInertia`). -/
theorem exists_nonnegInertia_fin_three_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian),
      A ∈ (⊤ : SimpleGraph (Fin 3)).weightedAdjSet ∧
      hA.nonnegInertia = 1 ∧ hA.neg.nonnegInertia = 2 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hmem : A ∈ (⊤ : SimpleGraph (Fin 3)).weightedAdjSet :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
      fun u ↦ by simp [A], fun u v huv hna ↦ False.elim (hna huv)⟩
  let Z : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 then 1 else if i = 1 then (if j = 0 then 1 else if j = 1 then -1 else 0)
    else (if j = 2 then -2 else 1)
  have hZ : IsUnit Z.det := by
    have hdet : Z.det = 6 := by rw [Matrix.det_fin_three]; norm_num [Z]
    rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  let d : Fin 3 → ℝ := fun i ↦ if i = 0 then 6 else if i = 1 then -2 else -6
  have hZAZ : Z * A * Zᴴ = Matrix.diagonal d := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Z, A, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hpos1 : hA.nonnegInertia = 1 := by
    refine (nonnegInertia_eq_card_of_congr_diag hA hZ hZAZ {0} fun i ↦ ?_).trans
      (Finset.card_singleton 0)
    by_cases hi0 : i = 0
    · subst hi0; exact iff_of_true (by change (0 : ℝ) ≤ 6; norm_num) (by decide)
    · by_cases hi1 : i = 1
      · subst hi1; exact iff_of_false (by change ¬ (0 : ℝ) ≤ -2; norm_num) (by decide)
      · have hi2 : i = 2 := by fin_cases i <;> simp_all
        subst hi2; exact iff_of_false (by change ¬ (0 : ℝ) ≤ -6; norm_num) (by decide)
  let dneg : Fin 3 → ℝ := fun i ↦ if i = 0 then -6 else if i = 1 then 2 else 6
  have hZneg : Z * (-A) * Zᴴ = Matrix.diagonal dneg := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hZAZ]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq, d, dneg]
      split_ifs <;> norm_num
    · simp [hij]
  have hpos2 : hA.neg.nonnegInertia = 2 := by
    refine (nonnegInertia_eq_card_of_congr_diag hA.neg hZ hZneg {1, 2} fun i ↦ ?_).trans
      (by decide)
    by_cases hi0 : i = 0
    · subst hi0; exact iff_of_false (by change ¬ (0 : ℝ) ≤ -6; norm_num) (by decide)
    · by_cases hi1 : i = 1
      · subst hi1; exact iff_of_true (by change (0 : ℝ) ≤ 2; norm_num) (by decide)
      · have hi2 : i = 2 := by fin_cases i <;> simp_all
        subst hi2; exact iff_of_true (by change (0 : ℝ) ≤ 6; norm_num) (by decide)
  exact ⟨A, hA, hmem, hpos1, hpos2⟩

/-- Non-vacuity witness for the Walsh–Hadamard quantum independent set bound:
`4 ≤ α_q(orthogonalityGraph 4)` and `α_q(orthogonalityGraph 4) ≤ 16`. -/
theorem exists_quantumIndepNum_orthogonalityGraph_witness :
    4 ≤ (orthogonalityGraph 4).quantumIndepNum ∧
      (orthogonalityGraph 4).quantumIndepNum ≤ 16 := by
  have hlo := two_pow_div_le_quantumIndepNum_orthogonalityGraph 2
  have hhi := (orthogonalityGraph 4).quantumIndepNum_le_card
  norm_num at hlo hhi; exact ⟨hlo, hhi⟩

end Witnesses

end SimpleGraph
