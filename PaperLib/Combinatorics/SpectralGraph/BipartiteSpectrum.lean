/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.BlockPerturbation
public import PaperLib.Combinatorics.SpectralGraph.Nosal
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Weyl Loewner Trace Bounds, Bipartite Spectral Symmetry, and Connected Subgraph Rigidity

This module develops three reusable spectral tools in matrix analysis and spectral graph theory:

1. **Weyl Loewner monotonicity & positive-part trace bound**:
   `Matrix.IsHermitian.eigenvalues₀_mono` proves Loewner monotonicity `λᵢ(A) ≤ λᵢ(B)` for
   Hermitian matrices `A ≤ B` over `RCLike 𝕜` (via `TauCeti`'s lower Weyl additive inequality),
   and `Matrix.IsHermitian.sum_max_zero_eigenvalues₀_sub_le_trace_sub` (together with its
   `PosSemidef` form) proves the Weyl positive-part trace bound
   `∑ i, max (λᵢ(X) - λᵢ(Y)) 0 ≤ tr M - tr Y` whenever `X ≤ M` and `Y ≤ M`. We also prove
   `±1`-diagonal orthogonal conjugation invariance
   `Matrix.IsHermitian.eigenvalues₀_conj_diagonal_sign` (and its negated counterpart, using
   `Matrix.IsHermitian.eigenvalues₀_neg` from `PaperLib.Analysis.Matrix.BlockPerturbation`).
2. **Perron–Frobenius spectral characterization of bipartiteness**:
   `SimpleGraph.abs_adjEigenvalues_le_adjSpectralRadius` (with lower/upper bounds),
   `SimpleGraph.IsBipartite.adjEigenvalues_rev` for arbitrary finite bipartite graphs, and the
   connected Perron–Frobenius equivalence
   `SimpleGraph.Connected.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite`
   (`λₙ(G) = -ρ(G) ↔ G.IsBipartite`), along with
   `SimpleGraph.Connected.neg_adjSpectralRadius_lt_adjEigenvalues_last`,
   `SimpleGraph.Connected.neg_adjSpectralRadius_lt_adjEigenvalues`, and
   `SimpleGraph.Connected.adjEigenvalues_symm_iff_isBipartite`.
3. **Strict spectral-radius monotonicity for arbitrary proper subgraphs of connected graphs**:
   for an injective homomorphism `f : H →g G` into a connected finite graph `G` with `[Nonempty W]`,
   `SimpleGraph.Connected.adjSpectralRadius_eq_iff_bijective_and_adj_iff` proves
   `H.adjSpectralRadius = G.adjSpectralRadius ↔ Function.Bijective f ∧`
   `(∀ u v, H.Adj u v ↔ G.Adj (f u) (f v))`,
   and `SimpleGraph.Connected.adjSpectralRadius_lt_of_hom_injective_of_not_iso` proves strict
   inequality `H.adjSpectralRadius < G.adjSpectralRadius` whenever `H` is not isomorphic to `G`
   (or via `SimpleGraph.Connected.adjSpectralRadius_coe_lt_of_ne_top` for `H : G.Subgraph`).
4. **Concrete `[Nontrivial]` witnesses**:
   `completeGraph (Fin 3)` (connected non-bipartite witness with `-ρ(K₃) < λₙ(K₃)`),
   `cycleGraph 4` and `completeGraph (Fin 2)` (connected bipartite witnesses with `λₙ = -ρ`),
   and sharpness witnesses for `[Nonempty W]` (`|V| = 1`, `W = Empty`) and connectedness
   (`disconnected` supergraph with proper subgraph of equal spectral radius).

## Main declarations

- **Weyl Loewner monotonicity & conjugation (`Matrix.IsHermitian`)**:
  `Matrix.IsHermitian.eigenvalues₀_mono`,
  `Matrix.IsHermitian.eigenvalues₀_le_of_posSemidef_sub`,
  `Matrix.IsHermitian.sum_max_zero_eigenvalues₀_sub_le_trace_sub`,
  `Matrix.IsHermitian.sum_max_zero_eigenvalues₀_sub_le_trace_sub_of_posSemidef`,
  `Matrix.IsHermitian.conj_diagonal`,
  `Matrix.IsHermitian.eigenvalues₀_conj_diagonal_sign`,
  `Matrix.IsHermitian.eigenvalues₀_neg_conj_diagonal_sign`.
- **Bipartite spectral symmetry & Perron–Frobenius characterization (`SimpleGraph`)**:
  `SimpleGraph.abs_adjEigenvalues_le_adjSpectralRadius`,
  `SimpleGraph.neg_adjSpectralRadius_le_adjEigenvalues`,
  `SimpleGraph.adjEigenvalues_le_adjSpectralRadius`,
  `SimpleGraph.IsBipartite.adjEigenvalues_rev`,
  `SimpleGraph.Connected.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite`,
  `SimpleGraph.Connected.adjEigenvalues_rev_zero_eq_neg_adjSpectralRadius_iff_isBipartite`,
  `SimpleGraph.Connected.neg_adjSpectralRadius_lt_adjEigenvalues_last`,
  `SimpleGraph.Connected.neg_adjSpectralRadius_lt_adjEigenvalues`,
  `SimpleGraph.Connected.adjEigenvalues_symm_iff_isBipartite`.
- **Proper-subgraph strict spectral monotonicity (`SimpleGraph`)**:
  `SimpleGraph.Connected.adjSpectralRadius_eq_iff_bijective_and_adj_iff`,
  `SimpleGraph.Connected.adjSpectralRadius_eq_iff_nonempty_iso_of_hom_injective`,
  `SimpleGraph.Connected.adjSpectralRadius_lt_of_hom_injective_of_not_iso`,
  `SimpleGraph.Connected.adjSpectralRadius_coe_lt_of_ne_top`.
- **Concrete `[Nontrivial]` and sharpness witnesses (`SimpleGraph`)**:
  `SimpleGraph.neg_adjSpectralRadius_lt_adjEigenvalues_last_completeGraph_fin_three`,
  `SimpleGraph.adjEigenvalues_last_cycleGraph_four`,
  `SimpleGraph.adjEigenvalues_last_completeGraph_fin_two`,
  `SimpleGraph.exists_empty_hom_injective_adjSpectralRadius_eq`,
  `SimpleGraph.exists_not_connected_hom_injective_not_iso_adjSpectralRadius_eq`.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder

/-! ### 1. Weyl Loewner Monotonicity, Positive-Part Trace Bound, and Sign Conjugation -/

namespace Matrix

section WeylLoewner

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma sum_eigenvalues₀_eq_re_trace {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card ι), hA.eigenvalues₀ i = RCLike.re A.trace := by
  have htr : RCLike.re A.trace = ∑ v : ι, hA.eigenvalues v := by
    rw [hA.trace_eq_sum_eigenvalues, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp
  rw [htr]
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
    rw [hA.eigenvalues_apply_equivOfCardEq]

/-- **Weyl Loewner monotonicity (PosSemidef form)**: if `A` and `B` are Hermitian matrices and
`B - A` is positive semidefinite, then `hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i` for every index
`i`. -/
theorem IsHermitian.eigenvalues₀_le_of_posSemidef_sub {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef)
    (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  have hadd : A + (B - A) = B := add_sub_cancel A B
  have hC : (B - A).IsHermitian := hBA.isHermitian
  let lastIdx : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt i.pos Nat.one_pos⟩
  have hle_sum : (i : ℕ) + Fintype.card ι ≤ (i : ℕ) + (lastIdx : ℕ) + 1 := by
    dsimp [lastIdx]
    omega
  have hweyl := hA.le_eigenvalues₀_add hC hle_sum
  have hnn : 0 ≤ hC.eigenvalues₀ lastIdx := hBA.eigenvalues₀_nonneg lastIdx
  have heq : (hA.add hC).eigenvalues₀ i = hB.eigenvalues₀ i := by
    congr 2
  linarith

/-- **Weyl Loewner monotonicity**: if `A` and `B` are Hermitian matrices with `A ≤ B` in the
Loewner order, then `hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i` for every index `i`. -/
theorem IsHermitian.eigenvalues₀_mono {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hle : A ≤ B) (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i :=
  hA.eigenvalues₀_le_of_posSemidef_sub hB (Matrix.le_iff.mp hle) i

/-- **Weyl positive-part trace bound (PosSemidef form)**: for Hermitian matrices `X`, `Y`, `M`
such that `M - X` and `M - Y` are positive semidefinite,
`∑ i, max (hX.eigenvalues₀ i - hY.eigenvalues₀ i) 0 ≤ RCLike.re (M.trace - Y.trace)`. -/
theorem IsHermitian.sum_max_zero_eigenvalues₀_sub_le_trace_sub_of_posSemidef
    {X Y M : Matrix ι ι 𝕜} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hM : M.IsHermitian)
    (hMX : (M - X).PosSemidef) (hMY : (M - Y).PosSemidef) :
    ∑ i : Fin (Fintype.card ι), max (hX.eigenvalues₀ i - hY.eigenvalues₀ i) 0 ≤
      RCLike.re (M.trace - Y.trace) := by
  have hle : ∀ i : Fin (Fintype.card ι),
      max (hX.eigenvalues₀ i - hY.eigenvalues₀ i) 0 ≤ hM.eigenvalues₀ i - hY.eigenvalues₀ i := by
    intro i
    have hx := hX.eigenvalues₀_le_of_posSemidef_sub hM hMX i
    have hy := hY.eigenvalues₀_le_of_posSemidef_sub hM hMY i
    exact max_le (sub_le_sub_right hx _) (sub_nonneg.mpr hy)
  calc
    ∑ i : Fin (Fintype.card ι), max (hX.eigenvalues₀ i - hY.eigenvalues₀ i) 0
        ≤ ∑ i : Fin (Fintype.card ι), (hM.eigenvalues₀ i - hY.eigenvalues₀ i) :=
          Finset.sum_le_sum fun i _ ↦ hle i
    _ = ∑ i : Fin (Fintype.card ι), hM.eigenvalues₀ i -
          ∑ i : Fin (Fintype.card ι), hY.eigenvalues₀ i := by rw [Finset.sum_sub_distrib]
    _ = RCLike.re M.trace - RCLike.re Y.trace := by
          rw [sum_eigenvalues₀_eq_re_trace hM, sum_eigenvalues₀_eq_re_trace hY]
    _ = RCLike.re (M.trace - Y.trace) := (map_sub RCLike.re M.trace Y.trace).symm

/-- **Weyl positive-part trace bound**: for real symmetric/Hermitian matrices `X`, `Y`, `M :
Matrix ι ι ℝ` with `X ≤ M` and `Y ≤ M` in the Loewner order,
`∑ i, max (hX.eigenvalues₀ i - hY.eigenvalues₀ i) 0 ≤ M.trace - Y.trace`. -/
theorem IsHermitian.sum_max_zero_eigenvalues₀_sub_le_trace_sub {X Y M : Matrix ι ι ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hM : M.IsHermitian)
    (hXM : X ≤ M) (hYM : Y ≤ M) :
    ∑ i : Fin (Fintype.card ι), max (hX.eigenvalues₀ i - hY.eigenvalues₀ i) 0 ≤
      M.trace - Y.trace := by
  simpa only [RCLike.re_to_real] using
    hX.sum_max_zero_eigenvalues₀_sub_le_trace_sub_of_posSemidef hY hM
      (Matrix.le_iff.mp hXM) (Matrix.le_iff.mp hYM)

end WeylLoewner

section NegationAndSignConjugation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugating a real symmetric matrix `A` by a diagonal matrix `Matrix.diagonal s` preserves
symmetry (`IsHermitian`). -/
theorem IsHermitian.conj_diagonal {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (s : ι → ℝ) :
    (Matrix.diagonal s * A * Matrix.diagonal s).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    (Matrix.conjTranspose_eq_transpose_of_trivial (A := A)).symm.trans hA.eq, Matrix.mul_assoc]

/-- Conjugating a real symmetric matrix `A` by a `±1`-diagonal matrix `D = diagonal s`
(`∀ v, s v = 1 ∨ s v = -1`) preserves its Hermitian property and every sorted eigenvalue
`eigenvalues₀`. -/
theorem IsHermitian.eigenvalues₀_conj_diagonal_sign {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {s : ι → ℝ} (hs : ∀ v, s v = 1 ∨ s v = -1) (i : Fin (Fintype.card ι)) :
    (hA.conj_diagonal s).eigenvalues₀ i = hA.eigenvalues₀ i := by
  let D : Matrix ι ι ℝ := Matrix.diagonal s
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext v
    rcases hs v with hv | hv <;> simp [hv]
  have hchar : (D * A * D).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
  have heq : (hA.conj_diagonal s).eigenvalues = hA.eigenvalues :=
    ((hA.conj_diagonal s).eigenvalues_eq_eigenvalues_iff hA).mpr hchar
  rw [← (hA.conj_diagonal s).eigenvalues_apply_equivOfCardEq, ← hA.eigenvalues_apply_equivOfCardEq]
  exact congrFun heq _

/-- Negating a `±1`-diagonal conjugate `-(D * A * D)` of a real symmetric matrix `A` gives the
negated reversed eigenvalues `-hA.eigenvalues₀ (Fin.rev i)`. -/
theorem IsHermitian.eigenvalues₀_neg_conj_diagonal_sign {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {s : ι → ℝ} (hs : ∀ v, s v = 1 ∨ s v = -1) (i : Fin (Fintype.card ι)) :
    (hA.conj_diagonal s).neg.eigenvalues₀ i = -hA.eigenvalues₀ (Fin.rev i) := by
  rw [(hA.conj_diagonal s).eigenvalues₀_neg i,
    hA.eigenvalues₀_conj_diagonal_sign hs (Fin.rev i)]

end NegationAndSignConjugation

end Matrix

/-! ### 2. Perron–Frobenius Spectral Characterization of Bipartiteness -/

namespace SimpleGraph

section SpectralBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every real adjacency eigenvalue of a finite simple graph `G` satisfies
`|G.adjEigenvalues i| ≤ G.adjSpectralRadius`. -/
theorem abs_adjEigenvalues_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ G.adjSpectralRadius := by
  rw [adjSpectralRadius_def, adjEigenvalues_def,
    ← G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq]
  exact (G.isSymm_adjMatrix (α := ℝ)).abs_eigenvalue_le_realSpectralRadius _

/-- Every real adjacency eigenvalue of a finite simple graph `G` satisfies
`-G.adjSpectralRadius ≤ G.adjEigenvalues i`. -/
theorem neg_adjSpectralRadius_le_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    -G.adjSpectralRadius ≤ G.adjEigenvalues i :=
  neg_le.mp ((neg_le_abs _).trans (G.abs_adjEigenvalues_le_adjSpectralRadius i))

/-- Every real adjacency eigenvalue of a finite simple graph `G` satisfies
`G.adjEigenvalues i ≤ G.adjSpectralRadius`. -/
theorem adjEigenvalues_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ≤ G.adjSpectralRadius :=
  (le_abs_self _).trans (G.abs_adjEigenvalues_le_adjSpectralRadius i)

end SpectralBounds

section BipartiteSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

private def coloringSign {G : SimpleGraph V} (c : G.Coloring (Fin 2)) (v : V) : ℝ :=
  if c v = 0 then 1 else -1

omit [Fintype V] [DecidableEq V] in
private lemma coloringSign_dichotomy {G : SimpleGraph V} (c : G.Coloring (Fin 2)) (v : V) :
    coloringSign c v = 1 ∨ coloringSign c v = -1 := by
  dsimp [coloringSign]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
private lemma coloringSign_mul_of_adj {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (hadj : G.Adj u v) :
    coloringSign c u * coloringSign c v = -1 := by
  have hne : c u ≠ c v := c.valid hadj
  dsimp [coloringSign]
  rcases eq_or_ne (c u) 0 with h1 | h1 <;> rcases eq_or_ne (c v) 0 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (by omega : c u = c v) hne

private lemma diagonal_coloringSign_conj_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) :
    Matrix.diagonal (coloringSign c) * G.adjMatrix ℝ * Matrix.diagonal (coloringSign c) =
      -G.adjMatrix ℝ := by
  ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : G.Adj u v
  · simp [adjMatrix_apply, huv, coloringSign_mul_of_adj c huv]
  · simp [adjMatrix_apply, huv]

/-- For any finite bipartite simple graph `G` (connected or not), the ordered adjacency spectrum is
symmetric about zero: `G.adjEigenvalues (Fin.rev i) = -G.adjEigenvalues i` for all `i`. -/
theorem IsBipartite.adjEigenvalues_rev {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) (i : Fin (Fintype.card V)) :
    G.adjEigenvalues (Fin.rev i) = -G.adjEigenvalues i := by
  obtain ⟨c⟩ := hG
  have hneg := G.isHermitian_adjMatrix_real.eigenvalues₀_neg_conj_diagonal_sign
    (coloringSign_dichotomy c) (Fin.rev i)
  have hmat :
      -(Matrix.diagonal (coloringSign c) * G.adjMatrix ℝ * Matrix.diagonal (coloringSign c)) =
        G.adjMatrix ℝ := by
    rw [diagonal_coloringSign_conj_adjMatrix c, neg_neg]
  have heq :
      (G.isHermitian_adjMatrix_real.conj_diagonal (coloringSign c)).neg.eigenvalues₀
        (Fin.rev i) = G.adjEigenvalues (Fin.rev i) := by
    rw [adjEigenvalues_def]
    congr 1
  rw [← heq, hneg, Fin.rev_rev, adjEigenvalues_def]

/-- For a connected finite simple graph `G`, the smallest adjacency eigenvalue
`G.adjEigenvalues ⟨Fintype.card V - 1, ...⟩` equals `-G.adjSpectralRadius` if and only if `G` is
bipartite. -/
theorem Connected.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjEigenvalues
        ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hG.nonempty) Nat.one_pos⟩ =
      -G.adjSpectralRadius ↔ G.IsBipartite := by
  have : Nonempty V := hG.nonempty
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hlast_eq : (⟨Fintype.card V - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin (Fintype.card V)) =
      Fin.rev ⟨0, hn⟩ := by
    ext
    simp [Fin.rev]
  constructor
  · intro heig
    let k : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hn Nat.one_pos⟩
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let y : V → ℝ := ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis (e k))
    have hy_ne : y ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2
        (G.isHermitian_adjMatrix_real.eigenvectorBasis.orthonormal.ne_zero (e k))
    have hy_eig : G.adjMatrix ℝ *ᵥ y = (-G.adjSpectralRadius) • y := by
      have h := G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e k)
      rwa [G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq, ← adjEigenvalues_def,
        heig] at h
    let absy : V → ℝ := fun v ↦ |y v|
    have habsy_nn : ∀ v, 0 ≤ absy v := fun v ↦ abs_nonneg (y v)
    have habsy_ne : absy ≠ 0 := by
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hy_ne
      exact Function.ne_iff.mpr ⟨v, abs_ne_zero.mpr hv⟩
    have habsy_dot : absy ⬝ᵥ absy = y ⬝ᵥ y := by
      simp only [dotProduct, absy]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (y v))]
    have hy_ray : -(y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) = G.adjSpectralRadius * (absy ⬝ᵥ absy) := by
      rw [hy_eig, dotProduct_smul, smul_eq_mul, habsy_dot]
      ring
    have hle_sum :
        -(y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) ≤ absy ⬝ᵥ (G.adjMatrix ℝ *ᵥ absy) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases huv : G.Adj u v
      · simp only [adjMatrix_apply, huv, ↓reduceIte, one_mul, absy]
        have htri : -(y u * y v) ≤ |y u| * |y v| := by
          rw [← abs_mul]
          exact neg_le_abs (y u * y v)
        linarith
      · simp [adjMatrix_apply, huv]
    have hG_ray : absy ⬝ᵥ (G.adjMatrix ℝ *ᵥ absy) ≤ G.adjSpectralRadius * (absy ⬝ᵥ absy) :=
      G.adjSpectralRadius_dotProduct_mulVec_le absy
    have hatt : absy ⬝ᵥ (G.adjMatrix ℝ *ᵥ absy) =
        (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (absy ⬝ᵥ absy) := by
      rw [← G.adjSpectralRadius_eq_maxEigenvalue]
      exact le_antisymm hG_ray (hy_ray ▸ hle_sum)
    have habsy_eig : G.adjMatrix ℝ *ᵥ absy = G.adjSpectralRadius • absy := by
      rw [G.adjSpectralRadius_eq_maxEigenvalue]
      exact (G.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hatt
    have habsy_pos : ∀ v, 0 < absy v :=
      hG.pos_of_adjMatrix_mulVec_eq_smul habsy_nn habsy_ne habsy_eig
    have heq_sum : absy ⬝ᵥ (G.adjMatrix ℝ *ᵥ absy) + y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 0 := by
      have h1 : absy ⬝ᵥ (G.adjMatrix ℝ *ᵥ absy) = G.adjSpectralRadius * (absy ⬝ᵥ absy) := by
        rw [habsy_eig, dotProduct_smul, smul_eq_mul]
      linarith [hy_ray]
    have hterm_zero : ∀ u ∈ (Finset.univ : Finset V), ∀ v ∈ (Finset.univ : Finset V),
        G.adjMatrix ℝ u v * (|y u| * |y v| + y u * y v) = 0 := by
      have hsum0 : ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (|y u| * |y v| + y u * y v) = 0 := by
        have hrew :
            ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (|y u| * |y v| + y u * y v) =
              absy ⬝ᵥ (G.adjMatrix ℝ *ᵥ absy) + y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
          simp only [dotProduct, Matrix.mulVec, absy, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          ring
        rwa [hrew]
      have hnn_u : ∀ u ∈ (Finset.univ : Finset V),
          0 ≤ ∑ v : V, G.adjMatrix ℝ u v * (|y u| * |y v| + y u * y v) := fun u _ ↦
        Finset.sum_nonneg fun v _ ↦ by
          have hA : 0 ≤ G.adjMatrix ℝ u v := by
            simp only [adjMatrix_apply]
            split_ifs <;> norm_num
          have hxy : 0 ≤ |y u| * |y v| + y u * y v := by
            have hle : -(y u * y v) ≤ |y u| * |y v| := by
              rw [← abs_mul]
              exact neg_le_abs (y u * y v)
            linarith
          exact mul_nonneg hA hxy
      intro u hu v hv
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_u).mp hsum0 u hu
      exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by
        have hA : 0 ≤ G.adjMatrix ℝ u w := by
          simp only [adjMatrix_apply]
          split_ifs <;> norm_num
        have hxy : 0 ≤ |y u| * |y w| + y u * y w := by
          have hle : -(y u * y w) ≤ |y u| * |y w| := by
            rw [← abs_mul]
            exact neg_le_abs (y u * y w)
          linarith
        exact mul_nonneg hA hxy).mp hu0 v hv
    refine ⟨Coloring.mk (fun v ↦ if 0 < y v then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hprod := hterm_zero u (Finset.mem_univ u) v (Finset.mem_univ v)
    simp only [adjMatrix_apply, huv, ↓reduceIte, one_mul] at hprod
    have hyu_ne : y u ≠ 0 := abs_ne_zero.mp (habsy_pos u).ne'
    have hyv_ne : y v ≠ 0 := abs_ne_zero.mp (habsy_pos v).ne'
    rcases lt_or_gt_of_ne hyu_ne with hu_neg | hu_pos <;>
      rcases lt_or_gt_of_ne hyv_ne with hv_neg | hv_pos
    · have : 0 < |y u| * |y v| + y u * y v := by
        rw [abs_of_neg hu_neg, abs_of_neg hv_neg]
        nlinarith
      linarith
    · simp [not_lt.mpr hu_neg.le, hv_pos]
    · simp [hu_pos, not_lt.mpr hv_neg.le]
    · have : 0 < |y u| * |y v| + y u * y v := by
        rw [abs_of_pos hu_pos, abs_of_pos hv_pos]
        nlinarith
      linarith
  · intro hbip
    rw [hlast_eq, hbip.adjEigenvalues_rev ⟨0, hn⟩, G.adjSpectralRadius_eq_adjEigenvalues_zero]

/-- Equivalent `Fin.rev 0` formulation of
`SimpleGraph.Connected.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite`. -/
theorem Connected.adjEigenvalues_rev_zero_eq_neg_adjSpectralRadius_iff_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjEigenvalues (Fin.rev ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩) = -G.adjSpectralRadius ↔
      G.IsBipartite := by
  have : Nonempty V := hG.nonempty
  have hlast : Fin.rev ⟨0, Fintype.card_pos⟩ =
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    ext
    simp [Fin.rev]
  rw [hlast]
  exact hG.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite

/-- For a connected non-bipartite finite simple graph `G`, its smallest adjacency eigenvalue
satisfies `-G.adjSpectralRadius < G.adjEigenvalues ⟨Fintype.card V - 1, ...⟩`. -/
theorem Connected.neg_adjSpectralRadius_lt_adjEigenvalues_last
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hnb : ¬ G.IsBipartite) :
    -G.adjSpectralRadius <
      G.adjEigenvalues
        ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hG.nonempty) Nat.one_pos⟩ := by
  refine (G.neg_adjSpectralRadius_le_adjEigenvalues _).lt_of_ne' ?_
  exact mt hG.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite.mp hnb

/-- For a connected non-bipartite finite simple graph `G`, every adjacency eigenvalue satisfies
`-G.adjSpectralRadius < G.adjEigenvalues i`. -/
theorem Connected.neg_adjSpectralRadius_lt_adjEigenvalues
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hnb : ¬ G.IsBipartite)
    (i : Fin (Fintype.card V)) :
    -G.adjSpectralRadius < G.adjEigenvalues i := by
  have : Nonempty V := hG.nonempty
  have hlast : G.adjEigenvalues
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ G.adjEigenvalues i :=
    G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)
  exact (hG.neg_adjSpectralRadius_lt_adjEigenvalues_last hnb).trans_le hlast

/-- For a connected finite simple graph `G`, the ordered adjacency spectrum is symmetric about
zero (`∀ i, G.adjEigenvalues (Fin.rev i) = -G.adjEigenvalues i`) if and only if `G` is
bipartite. -/
theorem Connected.adjEigenvalues_symm_iff_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (∀ i : Fin (Fintype.card V), G.adjEigenvalues (Fin.rev i) = -G.adjEigenvalues i) ↔
      G.IsBipartite := by
  refine ⟨fun hsymm ↦ ?_, fun hbip ↦ hbip.adjEigenvalues_rev⟩
  have : Nonempty V := hG.nonempty
  have h0 := hsymm ⟨0, Fintype.card_pos⟩
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero] at h0
  exact hG.adjEigenvalues_rev_zero_eq_neg_adjSpectralRadius_iff_isBipartite.mp h0

end BipartiteSpectrum

/-! ### 3. Strict Spectral-Radius Monotonicity for Proper Subgraphs of Connected Graphs -/

section ProperSubgraph

private lemma adjSpectralRadius_map_of_injective {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {f : W → V} (hf : Function.Injective f)
    [DecidableRel (H.map f).Adj] :
    (H.map f).adjSpectralRadius = H.adjSpectralRadius := by
  classical
  let fEmb : W ↪ V := ⟨f, hf⟩
  rcases isEmpty_or_nonempty W with hW | hW
  · have hbot : H.map f = ⊥ := by
      ext x y
      simp only [bot_adj, iff_false]
      rintro ⟨_, u, _, _, _, _⟩
      exact isEmptyElim u
    rw [H.adjSpectralRadius_isEmpty]
    have hmat : (H.map f).adjMatrix ℝ = 0 := by
      ext i j
      simp [adjMatrix_apply, hbot]
    rw [adjSpectralRadius_def, hmat, Matrix.realSpectralRadius_zero]
  · have hH_le : H.adjSpectralRadius ≤ (H.map f).adjSpectralRadius :=
      Hom.adjSpectralRadius_le_of_injective
        ⟨f, fun {u v} huv ↦ (map_adj' f H (f u) (f v)).mpr ⟨hf.ne huv.ne, u, v, huv, rfl, rfl⟩⟩
        hf
    refine le_antisymm ?_ hH_le
    have : Nonempty V := hW.map f
    obtain ⟨w, hw_nn, hw1, heig⟩ := (H.map f).exists_unit_nonneg_eigenvector_adjSpectralRadius
    let v : W → ℝ := fun u ↦ w (f u)
    have hdot_le : v ⬝ᵥ v ≤ w ⬝ᵥ w := by
      have hsub : Finset.univ.map fEmb ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
      calc
        v ⬝ᵥ v = ∑ u : W, w (fEmb u) * w (fEmb u) := rfl
        _ = ∑ x ∈ Finset.univ.map fEmb, w x * w x :=
              (Finset.sum_map Finset.univ fEmb (fun x ↦ w x * w x)).symm
        _ ≤ ∑ x : V, w x * w x :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ mul_self_nonneg (w x)
        _ = w ⬝ᵥ w := rfl
    have hquad_eq : w ⬝ᵥ ((H.map f).adjMatrix ℝ *ᵥ w) = v ⬝ᵥ (H.adjMatrix ℝ *ᵥ v) := by
      have hadj_iff : ∀ u u' : W, (H.map f).Adj (f u) (f u') ↔ H.Adj u u' := fun u u' ↦
        ⟨fun h ↦ by
          obtain ⟨_, a, b, hab, ha, hb⟩ := (map_adj' f H (f u) (f u')).mp h
          rw [← hf ha, ← hf hb]
          exact hab,
         fun h ↦ (map_adj' f H (f u) (f u')).mpr ⟨hf.ne h.ne, u, u', h, rfl, rfl⟩⟩
      simp only [dotProduct, Matrix.mulVec]
      have houtside : ∀ x : V, x ∉ Set.range f →
          w x * ∑ y : V, (H.map f).adjMatrix ℝ x y * w y = 0 := by
        intro x hx
        have hzero : ∀ y : V, (H.map f).adjMatrix ℝ x y = 0 := fun y ↦ by
          simp only [adjMatrix_apply]
          split_ifs with hadj
          · obtain ⟨_, u, _, _, rfl, _⟩ := (map_adj' f H x y).mp hadj
            exact absurd ⟨u, rfl⟩ hx
          · rfl
        simp_rw [hzero, zero_mul, Finset.sum_const_zero, mul_zero]
      have hfilt_eq : Finset.univ.filter (· ∈ Set.range f) = Finset.univ.map fEmb := by
        ext x
        simp [fEmb, Finset.mem_map, Finset.mem_filter, eq_comm]
      calc
        ∑ x : V, w x * ∑ y : V, (H.map f).adjMatrix ℝ x y * w y
            = ∑ x ∈ Finset.univ.filter (· ∈ Set.range f),
                w x * ∑ y : V, (H.map f).adjMatrix ℝ x y * w y := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range f)]
              have h0 : ∑ x ∈ Finset.univ.filter (· ∉ Set.range f),
                  w x * ∑ y : V, (H.map f).adjMatrix ℝ x y * w y = 0 :=
                Finset.sum_eq_zero fun x hx ↦ houtside x (Finset.mem_filter.mp hx).2
              rw [h0, add_zero]
        _ = ∑ u : W, w (fEmb u) * ∑ y : V, (H.map f).adjMatrix ℝ (fEmb u) y * w y := by
              rw [hfilt_eq, Finset.sum_map]
        _ = ∑ u : W, v u * ∑ u' : W, H.adjMatrix ℝ u u' * v u' := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              congr 1
              have h0y : ∀ y : V, y ∉ Set.range f →
                  (H.map f).adjMatrix ℝ (fEmb u) y * w y = 0 := by
                intro y hy
                simp only [adjMatrix_apply]
                split_ifs with hadj
                · obtain ⟨_, _, u', _, _, rfl⟩ := (map_adj' f H (fEmb u) y).mp hadj
                  exact absurd ⟨u', rfl⟩ hy
                · simp
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range f)]
              have h0sum : ∑ y ∈ Finset.univ.filter (· ∉ Set.range f),
                  (H.map f).adjMatrix ℝ (fEmb u) y * w y = 0 :=
                Finset.sum_eq_zero fun y hy ↦ h0y y (Finset.mem_filter.mp hy).2
              rw [h0sum, add_zero, hfilt_eq, Finset.sum_map]
              refine Finset.sum_congr rfl fun u' _ ↦ ?_
              simp only [fEmb, Function.Embedding.coeFn_mk, adjMatrix_apply, hadj_iff u u']
              rfl
    have hray : (H.map f).adjSpectralRadius = w ⬝ᵥ ((H.map f).adjMatrix ℝ *ᵥ w) := by
      rw [heig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
    have hH_ray : v ⬝ᵥ (H.adjMatrix ℝ *ᵥ v) ≤ H.adjSpectralRadius * (v ⬝ᵥ v) :=
      H.adjSpectralRadius_dotProduct_mulVec_le v
    have hmul : H.adjSpectralRadius * (v ⬝ᵥ v) ≤ H.adjSpectralRadius * (w ⬝ᵥ w) :=
      mul_le_mul_of_nonneg_left hdot_le H.adjSpectralRadius_nonneg
    rw [hw1, mul_one] at hmul
    linarith

/-- For an injective graph homomorphism `f : H →g G` from a nonempty finite graph `H` into a
connected finite graph `G`, `H.adjSpectralRadius = G.adjSpectralRadius` if and only if `f` is
bijective and preserves non-adjacency as well as adjacency (`∀ u v, H.Adj u v ↔ G.Adj (f u) (f v)`).
-/
theorem Connected.adjSpectralRadius_eq_iff_bijective_and_adj_iff
    {W V : Type*} [Fintype W] [Fintype V] [Nonempty W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hG : G.Connected) (f : H →g G) (hf : Function.Injective f) :
    H.adjSpectralRadius = G.adjSpectralRadius ↔
      Function.Bijective f ∧ ∀ u v : W, H.Adj u v ↔ G.Adj (f u) (f v) := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨hbij, hadj⟩ ↦ ?_⟩
  · have hle : H.map f ≤ G := by
      intro x y hxy
      obtain ⟨_, u, v, huv, rfl, rfl⟩ := (map_adj' f H x y).mp hxy
      exact f.map_adj huv
    have hmap_eq : H.map f = G := by
      rw [← hG.adjSpectralRadius_eq_iff_eq_of_le_right hle, adjSpectralRadius_map_of_injective hf]
      exact heq
    have hsurj : Function.Surjective f := by
      intro x
      rcases subsingleton_or_nontrivial V with hsub | hnt
      · obtain ⟨w₀⟩ := ‹Nonempty W›
        exact ⟨w₀, Subsingleton.elim _ _⟩
      · obtain ⟨z, hzx⟩ := exists_ne x
        have hadj_x : ∃ y, G.Adj x y := by
          obtain ⟨w⟩ := hG x z
          cases w with
          | nil => exact absurd rfl hzx
          | cons hadj _ => exact ⟨_, hadj⟩
        obtain ⟨y, hy⟩ := hadj_x
        have hy' : (H.map f).Adj x y := hmap_eq.symm ▸ hy
        obtain ⟨_, u, _, _, rfl, _⟩ := (map_adj' f H x y).mp hy'
        exact ⟨u, rfl⟩
    refine ⟨⟨hf, hsurj⟩, fun u v ↦ ⟨fun huv ↦ f.map_adj huv, fun huv ↦ ?_⟩⟩
    have huv' : (H.map f).Adj (f u) (f v) := hmap_eq.symm ▸ huv
    obtain ⟨_, u', v', hu'v', hu', hv'⟩ := (map_adj' f H (f u) (f v)).mp huv'
    rw [← hf hu', ← hf hv']
    exact hu'v'
  · let e : H ≃g G :=
      { toEquiv := Equiv.ofBijective f hbij
        map_rel_iff' := fun {a b} ↦ (hadj a b).symm }
    exact e.adjSpectralRadius_eq

/-- Equivalent isomorphism characterization of spectral-radius equality for an injective
homomorphism `f : H →g G` from a nonempty finite graph `H` into a connected finite graph `G`:
`H.adjSpectralRadius = G.adjSpectralRadius ↔ Nonempty (H ≃g G)`. -/
theorem Connected.adjSpectralRadius_eq_iff_nonempty_iso_of_hom_injective
    {W V : Type*} [Fintype W] [Fintype V] [Nonempty W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hG : G.Connected) (f : H →g G) (hf : Function.Injective f) :
    H.adjSpectralRadius = G.adjSpectralRadius ↔ Nonempty (H ≃g G) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.adjSpectralRadius_eq⟩
  obtain ⟨hbij, hadj⟩ :=
    (hG.adjSpectralRadius_eq_iff_bijective_and_adj_iff f hf).mp heq
  exact ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {a b} ↦ (hadj a b).symm }⟩

/-- **Strict spectral-radius monotonicity for proper subgraphs (P4)**: if `f : H →g G` is an
injective graph homomorphism from a nonempty finite graph `H` into a connected finite graph `G`
that is not a graph isomorphism (`¬ (Function.Bijective f ∧ ∀ u v, H.Adj u v ↔ G.Adj (f u) (f v))`),
then `H.adjSpectralRadius < G.adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_lt_of_hom_injective_of_not_iso
    {W V : Type*} [Fintype W] [Fintype V] [Nonempty W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hG : G.Connected) (f : H →g G) (hf : Function.Injective f)
    (hnot : ¬ (Function.Bijective f ∧ ∀ u v : W, H.Adj u v ↔ G.Adj (f u) (f v))) :
    H.adjSpectralRadius < G.adjSpectralRadius :=
  (f.adjSpectralRadius_le_of_injective hf).lt_of_ne
    (mt (hG.adjSpectralRadius_eq_iff_bijective_and_adj_iff f hf).mp hnot)

/-- Strict spectral-radius monotonicity for `SimpleGraph.Subgraph`: if `H : G.Subgraph` has
nonempty vertex set (`Nonempty H.verts`) and `H ≠ ⊤` in a connected finite simple graph `G`, then
`H.coe.adjSpectralRadius < G.adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_coe_lt_of_ne_top
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {H : G.Subgraph} [Fintype H.verts] [DecidableRel H.coe.Adj]
    [Nonempty H.verts] (hne : H ≠ ⊤) :
    H.coe.adjSpectralRadius < G.adjSpectralRadius := by
  refine hG.adjSpectralRadius_lt_of_hom_injective_of_not_iso H.hom Subgraph.hom_injective ?_
  rintro ⟨hbij, hadj⟩
  apply hne
  ext x y
  · constructor
    · intro _
      exact Set.mem_univ x
    · intro _
      obtain ⟨⟨u, hu⟩, hux⟩ := hbij.2 x
      change u = x at hux
      rwa [← hux]
  · constructor
    · intro hxy
      exact H.adj_sub hxy
    · intro hxy
      obtain ⟨⟨u, hu⟩, rfl⟩ := hbij.2 x
      obtain ⟨⟨v, hv⟩, rfl⟩ := hbij.2 y
      exact (hadj ⟨u, hu⟩ ⟨v, hv⟩).mpr hxy

end ProperSubgraph

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Positive non-bipartite witness on `Fin 3`: `K₃ = completeGraph (Fin 3)` satisfies
`-ρ(K₃) < λₙ(K₃)` (`-2 < -1`). -/
theorem neg_adjSpectralRadius_lt_adjEigenvalues_last_completeGraph_fin_three :
    -(completeGraph (Fin 3)).adjSpectralRadius <
      (completeGraph (Fin 3)).adjEigenvalues
        ⟨Fintype.card (Fin 3) - 1, by simp⟩ := by
  refine (connected_top (V := Fin 3)).neg_adjSpectralRadius_lt_adjEigenvalues_last ?_
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  omega

/-- Positive bipartite witness on `Fin 4`: the `4`-cycle `cycleGraph 4` satisfies
`λₙ(C₄) = -ρ(C₄)`. -/
theorem adjEigenvalues_last_cycleGraph_four :
    (cycleGraph 4).adjEigenvalues ⟨Fintype.card (Fin 4) - 1, by simp⟩ =
      -(cycleGraph 4).adjSpectralRadius := by
  have hconn : (cycleGraph 4).Connected := by
    rw [show (4 : ℕ) = 3 + 1 from rfl]
    exact connected_cycleGraph_add_one
  have hbip : (cycleGraph 4).IsBipartite :=
    IsBipartite.cycleGraph_of_even (by decide : Even 4)
  exact hconn.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite.mpr hbip

/-- Positive bipartite witness on `Fin 2`: `K₂ = completeGraph (Fin 2)` satisfies
`λₙ(K₂) = -ρ(K₂)`. -/
theorem adjEigenvalues_last_completeGraph_fin_two :
    (completeGraph (Fin 2)).adjEigenvalues ⟨Fintype.card (Fin 2) - 1, by simp⟩ =
      -(completeGraph (Fin 2)).adjSpectralRadius :=
  (connected_top (V := Fin 2)).adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite.mpr
    ⟨Coloring.mk id fun h ↦ h⟩

/-- Sharpness witness for `[Nonempty W]` in strict subgraph monotonicity: when `|V| = 1`, the
connected graph `G = ⊥` on `Fin 1` has spectral radius `0`, which equals the spectral radius of the
empty graph on `Empty` embedded into `G`, even though the embedding is not surjective. -/
theorem exists_empty_hom_injective_adjSpectralRadius_eq :
    ∃ (f : (⊥ : SimpleGraph Empty) →g (⊥ : SimpleGraph (Fin 1))),
      Function.Injective f ∧ ¬ Function.Surjective f ∧
        (⊥ : SimpleGraph Empty).adjSpectralRadius = (⊥ : SimpleGraph (Fin 1)).adjSpectralRadius :=
  ⟨{ toFun := Empty.elim, map_rel' := fun {a} ↦ Empty.elim a },
    fun a ↦ Empty.elim a,
    fun hsurj ↦ Empty.elim (hsurj 0).choose,
    by rw [adjSpectralRadius_isEmpty, adjSpectralRadius_bot]⟩

/-- Sharpness witness for connectedness in strict subgraph monotonicity: on `Fin 4`, `H < G` gives
a proper injective homomorphism with equal spectral radius `1` when `G` is disconnected. -/
theorem exists_not_connected_hom_injective_not_iso_adjSpectralRadius_eq :
    ∃ (H G : SimpleGraph (Fin 4)) (dH : DecidableRel H.Adj) (dG : DecidableRel G.Adj)
      (f : H →g G), Function.Injective f ∧ ¬ (∀ u v, H.Adj u v ↔ G.Adj (f u) (f v)) ∧
        @adjSpectralRadius _ _ H dH = @adjSpectralRadius _ _ G dG := by
  obtain ⟨H, G, dH, dG, hlt, heq⟩ := exists_lt_adjSpectralRadius_eq_of_not_connected
  let f : H →g G := { toFun := id, map_rel' := fun h ↦ hlt.le h }
  refine ⟨H, G, dH, dG, f, Function.injective_id, fun hadj ↦ hlt.ne ?_, heq⟩
  ext u v
  exact hadj u v

end Witnesses

end SimpleGraph
