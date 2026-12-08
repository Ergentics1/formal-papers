/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Combinatorics.SpectralGraph.BlockIncidence
public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.InformationTheory.Coding.GraphIncidence
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Incidence Matrix Rank, Block Replication, and Normalized Laplacian Bipartite Symmetry

Real rank and nullity formulas for oriented and unoriented graph incidence matrices, `k`-fold
horizontal block replication, and normalized Laplacian spectral symmetry on bipartite graphs:

1. **Horizontal block replication (`Matrix.horizReplicate`)**: for `B : Matrix m n R` and finite
   nonempty `α` (e.g. `Fin k`, `0 < k`), `LinearMap.range B.horizReplicate.mulVecLin =
   LinearMap.range B.mulVecLin`, `B.horizReplicate.rank = B.rank`, and over a field `K`,
   `Module.finrank K (LinearMap.ker B.horizReplicate.mulVecLin) = |α| * |n| - B.rank`, with
   `k = 0` sharpness.
2. **Oriented incidence rank, nullity, and range**: `(G.lapMatrix ℝ).rank = |V| - c(G)` where
   `c(G) = Fintype.card G.ConnectedComponent`; active-arc restriction `Digraph.arcIncMatrix` and
   `PaperLib.SimpleGraph.orientedIncMatrix` / `blockIncidenceLinearMap` yield rank `|V| - c(G)`
   (`|V| - 1` when connected), nullity `|E| - (|V| - c(G))`, and connected range
   `{x : V → ℝ | ∑ v, x v = 0}`.
3. **Unoriented incidence rank, nullity, and signless Laplacian rank**: via
   `SimpleGraph.edgeIncMatrix`,
   `ker (G.incMatrix ℝ)ᵀ.mulVecLin = ker (G.edgeIncMatrix ℝ)ᵀ.mulVecLin` has dimension `b(G)`
   (bipartite connected components), giving
   `(G.incMatrix ℝ).rank = (G.edgeIncMatrix ℝ).rank = (G.signlessLapMatrix ℝ).rank = |V| - b(G)`
   and connected bipartite/non-bipartite dichotomies (`vecMul` injectivity, surjectivity,
   bipartite range `{x | ∑ v, (-1)^{c v} x v = 0}`).
4. **Normalized Laplacian bipartite spectral symmetry**: under `G.IsBipartite` and
   `∀ v, 0 < G.degree v`, `±1`-diagonal conjugation gives `D_± M(G) D_± = -M(G)` and
   `D_± ℒ(G) D_± = 2I - ℒ(G)`, hence `λ_{n-1-i}(ℒ) = 2 - λ_i(ℒ)` and multiplicity symmetry
   around `1`; for connected `G` (`2 ≤ |V|`), `λ₀(ℒ) = 2 ↔ G.IsBipartite` and `2` has
   multiplicity `1` if `G.IsBipartite` else `0`.
5. **Witnesses**: `K₂`, `K₃`, `C₄ = cycleGraph 4`, `k = 2` vs `k = 0` replication, and
   isolated-vertex sharpness (`K₁`, `K₂ ⊔ K₁`).

## Main declarations

- `Matrix.horizReplicate` (`_def`, `_apply`, `_mulVec`), `Matrix.range_mulVecLin_horizReplicate`,
  `Matrix.rank_horizReplicate`, `Matrix.finrank_ker_mulVecLin_horizReplicate`,
  `Matrix.rank_of_prod_fin`, `Matrix.finrank_ker_mulVecLin_of_prod_fin`,
  `Matrix.rank_horizReplicate_of_isEmpty`.
- `Digraph.arcIncMatrix` (`_def`, `_apply`), `Digraph.IsOrientationOf.rank_incMatrix`,
  `Digraph.IsOrientationOf.rank_arcIncMatrix`,
  `Digraph.IsOrientationOf.finrank_ker_arcIncMatrix_mulVecLin`,
  `Digraph.IsOrientationOf.mem_range_arcIncMatrix_mulVecLin_iff_of_connected`.
- `PaperLib.SimpleGraph.orientedIncMatrix`, `PaperLib.SimpleGraph.orientedIncMatrix_apply`,
  `SimpleGraph.orientedIncMatrix_def`, `SimpleGraph.orientedIncMatrix_mulVec_eq_blockIncidence`,
  `SimpleGraph.IsGraphOrientation.orientedIncMatrix_mul_transpose_eq_lapMatrix`,
  `SimpleGraph.IsGraphOrientation.rank_orientedIncMatrix`,
  `SimpleGraph.IsGraphOrientation.finrank_range_blockIncidenceLinearMap`,
  `SimpleGraph.IsGraphOrientation.finrank_ker_blockIncidenceLinearMap`,
  `SimpleGraph.IsGraphOrientation.mem_range_blockIncidenceLinearMap_iff_of_connected`,
  `SimpleGraph.IsGraphOrientation.finrank_ker_blockIncidenceTransposeLinearMap`,
  `SimpleGraph.rank_lapMatrix_real`, `SimpleGraph.Connected.rank_lapMatrix_real`.
- `SimpleGraph.edgeIncMatrix_mul_transpose_eq_signlessLapMatrix` (extending
  `SimpleGraph.edgeIncMatrix` from `PaperLib.InformationTheory.Coding.GraphIncidence`),
  `SimpleGraph.finrank_ker_incMatrix_transpose_mulVecLin`, `SimpleGraph.rank_incMatrix_real`,
  `SimpleGraph.rank_edgeIncMatrix_real`, `SimpleGraph.rank_signlessLapMatrix_real`,
  `SimpleGraph.Connected.vecMul_incMatrix_injective_iff`,
  `SimpleGraph.Connected.vecMul_edgeIncMatrix_injective_iff`,
  `SimpleGraph.Connected.rank_edgeIncMatrix_real_of_isBipartite`,
  `SimpleGraph.Connected.rank_edgeIncMatrix_real_of_not_isBipartite`,
  `SimpleGraph.Connected.mem_range_edgeIncMatrix_mulVecLin_iff_of_isBipartite`.
- `SimpleGraph.IsBipartite.diagonal_conj_normSymmAdjMatrix`,
  `SimpleGraph.IsBipartite.diagonal_conj_normLapMatrix`,
  `SimpleGraph.IsBipartite.normAdjEigenvalue_rev`,
  `SimpleGraph.IsBipartite.eigenvalues₀_normLapMatrix_rev`,
  `SimpleGraph.IsBipartite.card_filter_eigenvalues₀_normLapMatrix_eq`,
  `SimpleGraph.card_filter_eigenvalues₀_normLapMatrix_eq_zero`,
  `SimpleGraph.eigenvalues₀_normLapMatrix_last_eq_zero`,
  `SimpleGraph.Connected.eigenvalues₀_normLapMatrix_zero_eq_two_iff_isBipartite`,
  `SimpleGraph.Connected.eigenvalues₀_normLapMatrix_symm_iff_isBipartite`,
  `SimpleGraph.Connected.card_filter_eigenvalues₀_normLapMatrix_eq_two_eq`,
  `SimpleGraph.incidenceRank_top_fin_two_witness`,
  `SimpleGraph.incidenceRank_top_fin_three_witness`,
  `SimpleGraph.incidenceRank_cycleGraph_four_witness`,
  `SimpleGraph.normLapMatrix_bipartite_symm_isolated_sharpness`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

/-! ### 1. Horizontal `k`-Fold Block Replication -/

namespace Matrix

section HorizReplicate

variable {m n α R K : Type*}

/-- The `α`-fold horizontal block replication of `B : Matrix m n R`, indexing columns by
`α × n` with entry `B i p.2` at `(i, p)`. -/
def horizReplicate (B : Matrix m n R) : Matrix m (α × n) R :=
  Matrix.of fun i p ↦ B i p.2

/-- Definitional expansion of `Matrix.horizReplicate`. -/
theorem horizReplicate_def (B : Matrix m n R) :
    B.horizReplicate (α := α) = Matrix.of fun i p ↦ B i p.2 := rfl

/-- Coordinate evaluation of `Matrix.horizReplicate`. -/
@[simp, grind =]
theorem horizReplicate_apply (B : Matrix m n R) (i : m) (p : α × n) :
    B.horizReplicate i p = B i p.2 := rfl

/-- `Matrix.horizReplicate` coincides definitionally with `B.submatrix id Prod.snd`. -/
theorem horizReplicate_eq_submatrix (B : Matrix m n R) :
    B.horizReplicate (α := α) = B.submatrix id Prod.snd := rfl

/-- Multiplying `B.horizReplicate` by `x : α × n → R` equals `B *ᵥ fun j ↦ ∑ a, x (a, j)`. -/
theorem horizReplicate_mulVec [Fintype n] [Fintype α] [Semiring R]
    (B : Matrix m n R) (x : α × n → R) :
    B.horizReplicate *ᵥ x = B *ᵥ fun j : n ↦ ∑ a : α, x (a, j) := by
  ext i; simp only [Matrix.mulVec, dotProduct, horizReplicate_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]

/-- For finite nonempty `α`, `B.horizReplicate` has the exact same column space as `B`. -/
theorem range_mulVecLin_horizReplicate [CommSemiring R] [Fintype n] [Fintype α] [Nonempty α]
    (B : Matrix m n R) :
    LinearMap.range (B.horizReplicate (α := α)).mulVecLin = LinearMap.range B.mulVecLin := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨fun j ↦ ∑ a : α, x (a, j), (B.horizReplicate_mulVec x).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨a₀⟩ := ‹Nonempty α›
    let x : α × n → R := fun p ↦ if p.1 = a₀ then y p.2 else 0
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply, B.horizReplicate_mulVec x]; congr 1; ext j; simp [x]

/-- For finite nonempty `α`, `(B.horizReplicate (α := α)).rank = B.rank`. -/
theorem rank_horizReplicate [CommSemiring R] [Fintype n] [Fintype α] [Nonempty α]
    (B : Matrix m n R) :
    (B.horizReplicate (α := α)).rank = B.rank := by
  rw [Matrix.rank, Matrix.rank, B.range_mulVecLin_horizReplicate (α := α)]

/-- Over a field `K`, for finite nonempty `α`, the kernel dimension of `B.horizReplicate` equals
`Fintype.card α * Fintype.card n - B.rank`. -/
theorem finrank_ker_mulVecLin_horizReplicate [Field K] [Fintype n] [Fintype α] [Nonempty α]
    (B : Matrix m n K) :
    Module.finrank K (LinearMap.ker (B.horizReplicate (α := α)).mulVecLin) =
      Fintype.card α * Fintype.card n - B.rank := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (B.horizReplicate (α := α)).mulVecLin
  have hdom : Module.finrank K (α × n → K) = Fintype.card α * Fintype.card n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod]
  have hrank : Module.finrank K (LinearMap.range (B.horizReplicate (α := α)).mulVecLin) = B.rank :=
    B.rank_horizReplicate (α := α)
  omega

/-- For `k > 0`, `(Matrix.of fun i (p : Fin k × n) ↦ B i p.2).rank = B.rank`. -/
theorem rank_of_prod_fin [CommSemiring R] [Fintype n] {k : ℕ} (hk : 0 < k)
    (B : Matrix m n R) :
    (Matrix.of fun i (p : Fin k × n) ↦ B i p.2).rank = B.rank := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; exact B.rank_horizReplicate (α := Fin k)

/-- Over any field `K` and `k > 0`, the kernel dimension of `Matrix.of fun i (p : Fin k × n) ↦
B i p.2` equals `k * Fintype.card n - B.rank`. -/
theorem finrank_ker_mulVecLin_of_prod_fin [Field K] [Fintype n] {k : ℕ} (hk : 0 < k)
    (B : Matrix m n K) :
    Module.finrank K (LinearMap.ker (Matrix.of fun i (p : Fin k × n) ↦ B i p.2).mulVecLin) =
      k * Fintype.card n - B.rank := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  change Module.finrank K (LinearMap.ker (B.horizReplicate (α := Fin k)).mulVecLin) = _
  simpa [Fintype.card_fin] using B.finrank_ker_mulVecLin_horizReplicate (K := K) (α := Fin k)

/-- Sharpness at `k = 0`: when `α` is empty, `B.horizReplicate (α := α)` has rank `0`. -/
@[simp]
theorem rank_horizReplicate_of_isEmpty [CommSemiring R] [Nontrivial R] [Fintype n] [Fintype α]
    [IsEmpty α] (B : Matrix m n R) :
    (B.horizReplicate (α := α)).rank = 0 := by
  have hbot : LinearMap.range (B.horizReplicate (α := α)).mulVecLin = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩
    have hx : x = 0 := funext fun p ↦ IsEmpty.elim ‹IsEmpty α› p.1
    rw [hx, map_zero, Submodule.mem_bot]
  rw [Matrix.rank, hbot, finrank_bot]

end HorizReplicate

end Matrix

/-! ### 2. Oriented Incidence Rank, Nullity, and Flow-Conservation Range -/

section SharedHelpers

private lemma card_cc_of_connected {V : Type*} {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] (hconn : G.Connected) :
    Fintype.card G.ConnectedComponent = 1 := by
  rw [← Nat.card_eq_fintype_card, G.card_connectedComponent_eq_one_iff.mpr hconn]

private lemma rank_lapMatrix_real_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).rank = Fintype.card V - Fintype.card G.ConnectedComponent := by
  have hlin : (G.lapMatrix ℝ).mulVecLin = (G.lapMatrix ℝ).toLin' := by ext; rfl
  have hsum := LinearMap.finrank_range_add_finrank_ker (G.lapMatrix ℝ).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hsum
  have hker : Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).mulVecLin) =
      Fintype.card G.ConnectedComponent := by
    rw [hlin, G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  change (G.lapMatrix ℝ).rank + Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).mulVecLin) =
    Fintype.card V at hsum
  omega

private noncomputable def weightedSumLin {V : Type*} [Fintype V] (s : V → ℝ) :
    (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ v : V, s v * x v
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring

private lemma mem_range_eq_ker_weightedSum {V : Type*} [Fintype V] [Nonempty V]
    (T : Submodule ℝ (V → ℝ)) {s : V → ℝ} (hs : ∀ v, s v * s v = 1)
    (hle : T ≤ LinearMap.ker (weightedSumLin s))
    (hrank : Module.finrank ℝ T = Fintype.card V - 1) (x : V → ℝ) :
    x ∈ T ↔ ∑ v : V, s v * x v = 0 := by
  classical
  have hrange : LinearMap.range (weightedSumLin s) = ⊤ := by
    rw [eq_top_iff]; intro r _; obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨(Pi.single v₀ (s v₀ * r) : V → ℝ), ?_⟩
    change ∑ v : V, s v * (Pi.single v₀ (s v₀ * r) : V → ℝ) v = r
    rw [Finset.sum_eq_single v₀]
    · simp [← mul_assoc, hs v₀]
    · intro v _ hv; simp [hv]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hsum := LinearMap.finrank_range_add_finrank_ker (weightedSumLin s)
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card] at hsum
  have h1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hker : Module.finrank ℝ (LinearMap.ker (weightedSumLin s)) = Fintype.card V - 1 := by omega
  rw [Submodule.eq_of_le_of_finrank_eq hle (hrank.trans hker.symm)]; rfl

end SharedHelpers

namespace Digraph

section ArcIncMatrix

variable {V : Type*}

/-- The active-arc oriented incidence matrix of a digraph `D`, obtained by restricting
`D.incMatrix R` to active arc columns `{e : V × V // D.Adj e.1 e.2}`. -/
def arcIncMatrix (R : Type*) [Ring R] (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] :
    Matrix V {e : V × V // D.Adj e.1 e.2} R :=
  (D.incMatrix R).submatrix id Subtype.val

/-- Definitional expansion of `Digraph.arcIncMatrix`. -/
theorem arcIncMatrix_def (R : Type*) [Ring R] (D : Digraph V) [DecidableEq V]
    [DecidableRel D.Adj] :
    D.arcIncMatrix R = (D.incMatrix R).submatrix id Subtype.val := rfl

/-- Coordinate evaluation of `Digraph.arcIncMatrix`. -/
@[simp, grind =]
theorem arcIncMatrix_apply (R : Type*) [Ring R] (D : Digraph V) [DecidableEq V]
    [DecidableRel D.Adj] (w : V) (e : {e : V × V // D.Adj e.1 e.2}) :
    D.arcIncMatrix R w e = D.incMatrix R w e.1 := rfl

/-- Every column of `D.arcIncMatrix R` sums to zero over finite `V`. -/
theorem sum_arcIncMatrix_col [Fintype V] (R : Type*) [Ring R] (D : Digraph V) [DecidableEq V]
    [DecidableRel D.Adj] (e : {e : V × V // D.Adj e.1 e.2}) :
    ∑ w : V, D.arcIncMatrix R w e = 0 :=
  D.sum_incMatrix_col R e.1

/-- For any orientation `D` of `G`, `Fintype.card {e : V × V // D.Adj e.1 e.2} = G.edgeFinset.card`.
-/
theorem IsOrientationOf.card_arc_subtype_eq_card_edgeFinset [Fintype V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G) :
    Fintype.card {e : V × V // D.Adj e.1 e.2} = G.edgeFinset.card := by
  rw [← hD.arcCount_eq_card_edgeFinset, D.arcCount_eq_card_filter, Fintype.card_subtype]

/-- Dropping non-arc zero columns leaves the Gram matrix unchanged. -/
theorem arcIncMatrix_mul_transpose_eq_incMatrix_mul_transpose [Fintype V] (R : Type*) [CommRing R]
    (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] :
    D.arcIncMatrix R * (D.arcIncMatrix R)ᵀ = D.incMatrix R * (D.incMatrix R)ᵀ := by
  classical
  ext u v; simp only [Matrix.mul_apply, Matrix.transpose_apply, arcIncMatrix_apply]
  have hsub : (∑ e : {e : V × V // D.Adj e.1 e.2}, D.incMatrix R u e.1 * D.incMatrix R v e.1) =
      ∑ e ∈ Finset.univ.filter fun e : V × V ↦ D.Adj e.1 e.2,
        D.incMatrix R u e * D.incMatrix R v e :=
    (Finset.sum_subtype (Finset.univ.filter fun e : V × V ↦ D.Adj e.1 e.2)
      (fun _ ↦ by simp) (fun e : V × V ↦ D.incMatrix R u e * D.incMatrix R v e)).symm
  rw [hsub]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
  have hna : ¬ D.Adj e.1 e.2 := by simpa using he
  simp [incMatrix_apply, hna]

/-- Oriented Laplacian factorization for `D.arcIncMatrix R`. -/
theorem IsOrientationOf.arcIncMatrix_mul_transpose_eq_lapMatrix [Fintype V] [DecidableEq V]
    (R : Type*) [CommRing R] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G) :
    D.arcIncMatrix R * (D.arcIncMatrix R)ᵀ = G.lapMatrix R := by
  rw [D.arcIncMatrix_mul_transpose_eq_incMatrix_mul_transpose R,
    hD.incMatrix_mul_transpose_eq_lapMatrix R]

/-- Real rank of `D.incMatrix ℝ`: `Fintype.card V - Fintype.card G.ConnectedComponent`. -/
theorem IsOrientationOf.rank_incMatrix [Fintype V] [DecidableEq V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G) :
    (D.incMatrix ℝ).rank = Fintype.card V - Fintype.card G.ConnectedComponent := by
  rw [← Matrix.rank_self_mul_transpose (D.incMatrix ℝ),
    hD.incMatrix_mul_transpose_eq_lapMatrix ℝ, rank_lapMatrix_real_aux G]

/-- Real rank of `D.incMatrix ℝ` for an orientation `D` of connected `G`: `Fintype.card V - 1`. -/
theorem IsOrientationOf.rank_incMatrix_of_connected [Fintype V] [DecidableEq V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G) (hconn : G.Connected) :
    (D.incMatrix ℝ).rank = Fintype.card V - 1 := by
  classical
  rw [hD.rank_incMatrix, card_cc_of_connected hconn]

/-- Real rank of `D.arcIncMatrix ℝ`: `Fintype.card V - Fintype.card G.ConnectedComponent`. -/
theorem IsOrientationOf.rank_arcIncMatrix [Fintype V] [DecidableEq V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G) :
    (D.arcIncMatrix ℝ).rank = Fintype.card V - Fintype.card G.ConnectedComponent := by
  rw [← Matrix.rank_self_mul_transpose (D.arcIncMatrix ℝ),
    hD.arcIncMatrix_mul_transpose_eq_lapMatrix ℝ, rank_lapMatrix_real_aux G]

/-- Real rank of `D.arcIncMatrix ℝ` for connected `G`: `Fintype.card V - 1`. -/
theorem IsOrientationOf.rank_arcIncMatrix_of_connected [Fintype V] [DecidableEq V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G) (hconn : G.Connected) :
    (D.arcIncMatrix ℝ).rank = Fintype.card V - 1 := by
  classical
  rw [hD.rank_arcIncMatrix, card_cc_of_connected hconn]

/-- Nullity of `D.arcIncMatrix ℝ`:
`G.edgeFinset.card - (Fintype.card V - Fintype.card G.ConnectedComponent)`. -/
theorem IsOrientationOf.finrank_ker_arcIncMatrix_mulVecLin [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) :
    Module.finrank ℝ (LinearMap.ker (D.arcIncMatrix ℝ).mulVecLin) =
      G.edgeFinset.card - (Fintype.card V - Fintype.card G.ConnectedComponent) := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (D.arcIncMatrix ℝ).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, hD.card_arc_subtype_eq_card_edgeFinset] at hsum
  change (D.arcIncMatrix ℝ).rank + _ = G.edgeFinset.card at hsum
  rw [hD.rank_arcIncMatrix] at hsum; omega

/-- Nullity of `D.arcIncMatrix ℝ` for connected `G`: `G.edgeFinset.card - (Fintype.card V - 1)`. -/
theorem IsOrientationOf.finrank_ker_arcIncMatrix_mulVecLin_of_connected [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (hconn : G.Connected) :
    Module.finrank ℝ (LinearMap.ker (D.arcIncMatrix ℝ).mulVecLin) =
      G.edgeFinset.card - (Fintype.card V - 1) := by
  rw [hD.finrank_ker_arcIncMatrix_mulVecLin, card_cc_of_connected hconn]

/-- Exact range characterization for `D.arcIncMatrix ℝ` when `G` is connected. -/
theorem IsOrientationOf.mem_range_arcIncMatrix_mulVecLin_iff_of_connected [Fintype V]
    [DecidableEq V] {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hconn : G.Connected) (x : V → ℝ) :
    x ∈ LinearMap.range (D.arcIncMatrix ℝ).mulVecLin ↔ ∑ v : V, x v = 0 := by
  have : Nonempty V := hconn.nonempty
  have hiff := mem_range_eq_ker_weightedSum (LinearMap.range (D.arcIncMatrix ℝ).mulVecLin)
    (s := fun _ ↦ 1) (fun _ ↦ one_mul 1)
    (by
      rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      change ∑ v : V, (1 : ℝ) * (D.arcIncMatrix ℝ *ᵥ y) v = 0
      simp only [one_mul, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun e _ ↦ by
        rw [← Finset.sum_mul, D.sum_arcIncMatrix_col ℝ e, zero_mul])
    (by change (D.arcIncMatrix ℝ).rank = _; exact hD.rank_arcIncMatrix_of_connected hconn) x
  simpa using hiff

/-- Exact range characterization for `D.incMatrix ℝ` when `G` is connected. -/
theorem IsOrientationOf.mem_range_incMatrix_mulVecLin_iff_of_connected [Fintype V]
    [DecidableEq V] {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hconn : G.Connected) (x : V → ℝ) :
    x ∈ LinearMap.range (D.incMatrix ℝ).mulVecLin ↔ ∑ v : V, x v = 0 := by
  have : Nonempty V := hconn.nonempty
  have hiff := mem_range_eq_ker_weightedSum (LinearMap.range (D.incMatrix ℝ).mulVecLin)
    (s := fun _ ↦ 1) (fun _ ↦ one_mul 1)
    (by
      rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      change ∑ v : V, (1 : ℝ) * (D.incMatrix ℝ *ᵥ y) v = 0
      simp only [one_mul, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun e _ ↦ by
        rw [← Finset.sum_mul, D.sum_incMatrix_col ℝ e, zero_mul])
    (by change (D.incMatrix ℝ).rank = _; exact hD.rank_incMatrix_of_connected hconn) x
  simpa using hiff

end ArcIncMatrix

end Digraph

namespace PaperLib.SimpleGraph

section OrientedIncMatrix

variable {V E : Type*}

/-- The oriented incidence matrix `Matrix V E R` associated to endpoint maps `src tgt : E → V`. -/
def orientedIncMatrix (R : Type*) [Ring R] [DecidableEq V] (src tgt : E → V) : Matrix V E R :=
  Matrix.of fun v e ↦ (if v = src e then 1 else 0) - (if v = tgt e then 1 else 0)

/-- Coordinate evaluation of `PaperLib.SimpleGraph.orientedIncMatrix`. -/
@[simp, grind =]
theorem orientedIncMatrix_apply (R : Type*) [Ring R] [DecidableEq V] (src tgt : E → V)
    (v : V) (e : E) :
    orientedIncMatrix R src tgt v e =
      (if v = src e then (1 : R) else 0) - (if v = tgt e then 1 else 0) := rfl

end OrientedIncMatrix

end PaperLib.SimpleGraph

open PaperLib.SimpleGraph (orientedIncMatrix orientedIncMatrix_apply)

namespace SimpleGraph

section LapAndBlockOriented

variable {V E : Type*}

/-- Real rank of `G.lapMatrix ℝ`: `Fintype.card V - Fintype.card G.ConnectedComponent`. -/
theorem rank_lapMatrix_real [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).rank = Fintype.card V - Fintype.card G.ConnectedComponent :=
  rank_lapMatrix_real_aux G

/-- Real rank of `G.lapMatrix ℝ` for connected `G`: `Fintype.card V - 1`. -/
theorem Connected.rank_lapMatrix_real [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.lapMatrix ℝ).rank = Fintype.card V - 1 := by
  rw [rank_lapMatrix_real_aux G, card_cc_of_connected hconn]

/-- Definitional expansion of `PaperLib.SimpleGraph.orientedIncMatrix`. -/
theorem orientedIncMatrix_def (R : Type*) [Ring R] [DecidableEq V] (src tgt : E → V) :
    orientedIncMatrix R src tgt =
      Matrix.of fun v e ↦ (if v = src e then 1 else 0) - (if v = tgt e then 1 else 0) := rfl

/-- Every column of `orientedIncMatrix R src tgt` sums to zero over finite `V`. -/
theorem sum_orientedIncMatrix_col [Fintype V] (R : Type*) [Ring R] [DecidableEq V]
    (src tgt : E → V) (e : E) :
    ∑ v : V, orientedIncMatrix R src tgt v e = 0 := by
  simp [orientedIncMatrix_apply, Finset.sum_sub_distrib]

/-- Multiplication by `orientedIncMatrix R src tgt` agrees with `blockIncidence src tgt`. -/
theorem orientedIncMatrix_mulVec_eq_blockIncidence [Fintype E] (R : Type*) [Ring R] [DecidableEq V]
    (src tgt : E → V) (y : E → R) :
    orientedIncMatrix R src tgt *ᵥ y = blockIncidence src tgt y := by
  ext v
  simp only [Matrix.mulVec, dotProduct, orientedIncMatrix_apply, blockIncidence_apply, sub_mul]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

/-- As linear maps, `(orientedIncMatrix R src tgt).mulVecLin` equals
`blockIncidenceLinearMap (R := R) (H := R) src tgt`. -/
theorem orientedIncMatrix_mulVecLin_eq_blockIncidenceLinearMap [Fintype E] (R : Type*) [CommRing R]
    [DecidableEq V] (src tgt : E → V) :
    (orientedIncMatrix R src tgt).mulVecLin =
      blockIncidenceLinearMap (R := R) (H := R) src tgt := by
  ext y v; rw [Matrix.mulVecLin_apply, orientedIncMatrix_mulVec_eq_blockIncidence,
    blockIncidenceLinearMap_apply]

/-- Multiplication by `(orientedIncMatrix R src tgt)ᵀ` agrees with `blockIncidenceTranspose`. -/
theorem orientedIncMatrix_transpose_mulVec_eq_blockIncidenceTranspose [Fintype V] (R : Type*)
    [Ring R] [DecidableEq V] (src tgt : E → V) (x : V → R) :
    (orientedIncMatrix R src tgt)ᵀ *ᵥ x = blockIncidenceTranspose src tgt x := by
  ext e; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, orientedIncMatrix_apply,
    blockIncidenceTranspose_apply, sub_mul]
  rw [Finset.sum_sub_distrib]; simp

/-- For any finite orientation `(src, tgt : E → V)` of `G`, `Fintype.card E = G.edgeFinset.card`.
-/
theorem IsGraphOrientation.card_eq_card_edgeFinset [Fintype V] [Fintype E] {G : SimpleGraph V}
    [DecidableRel G.Adj] {src tgt : E → V} (h : IsGraphOrientation G src tgt) :
    Fintype.card E = G.edgeFinset.card := by
  refine Finset.card_bij (fun e _ ↦ s(src e, tgt e)) (fun e _ ↦ G.mem_edgeFinset.mpr (h.adj e))
    (fun _ _ _ _ heq ↦ h.inj heq) fun s hs ↦ ?_
  cases s using Sym2.ind with | _ u v =>
    obtain ⟨e, he, _⟩ := h.existsUnique_edge (G.mem_edgeFinset.mp hs)
    exact ⟨e, Finset.mem_univ e, he⟩

/-- Gram factorization of `G.lapMatrix R` along any finite graph orientation. -/
theorem IsGraphOrientation.orientedIncMatrix_mul_transpose_eq_lapMatrix [Fintype V] [Fintype E]
    (R : Type*) [CommRing R] {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {src tgt : E → V} (h : IsGraphOrientation G src tgt) :
    orientedIncMatrix R src tgt * (orientedIncMatrix R src tgt)ᵀ = G.lapMatrix R := by
  ext u v; rw [Matrix.mul_apply, SimpleGraph.lapMatrix]
  rcases eq_or_ne u v with rfl | huv
  · simp only [Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply_eq,
      SimpleGraph.adjMatrix_apply, G.loopless.irrefl u, ↓reduceIte, sub_zero,
      Matrix.transpose_apply, orientedIncMatrix_apply]
    have hterm : ∀ e : E,
        ((if u = src e then (1 : R) else 0) - (if u = tgt e then 1 else 0)) *
          ((if u = src e then 1 else 0) - (if u = tgt e then 1 else 0)) =
          if u ∈ s(src e, tgt e) then 1 else 0 := fun e ↦ by
      by_cases hs : u = src e <;> by_cases ht : u = tgt e
      · exact False.elim (h.src_ne_tgt e (hs.symm.trans ht))
      · subst hs; simp [ht]
      · subst ht; simp [hs]
      · simp [hs, ht]
    simp_rw [hterm, Finset.sum_boole, SimpleGraph.degree_eq_sum_if_adj (G := G) (R := R) u,
      Finset.sum_boole]; congr 1
    have hpair : ∀ e : E, u ∈ s(src e, tgt e) →
        s(u, if u = src e then tgt e else src e) = s(src e, tgt e) := fun e he ↦ by
      rcases Sym2.mem_iff.mp he with rfl | rfl
      · simp
      · simp [(h.src_ne_tgt e).symm, Sym2.eq_swap]
    refine Finset.card_bij (fun e _ ↦ if u = src e then tgt e else src e)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun w hw ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at he ⊢
      rcases he with rfl | rfl
      · simp [h.adj e]
      · simp [(h.src_ne_tgt e).symm, (h.adj e).symm]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      exact h.inj ((hpair e₁ he₁).symm.trans ((congrArg (s(u, ·)) heq).trans (hpair e₂ he₂)))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      obtain ⟨e, he | he⟩ := h.2.2 u w hw
      · exact ⟨e, by simp [he.1], by simp [he.1, he.2]⟩
      · exact ⟨e, by simp [he.2], by simp [he.1, he.2]⟩
  · simp only [Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ huv, zero_sub,
      SimpleGraph.adjMatrix_apply, Matrix.transpose_apply, orientedIncMatrix_apply]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      obtain ⟨e₀, he₀, huniq⟩ := h.existsUnique_edge hadj; rw [Finset.sum_eq_single e₀]
      · rcases Sym2.eq_iff.mp he₀ with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, huv, huv.symm]
      · intro e _ hne
        have hcases : ¬ ((u = src e ∨ u = tgt e) ∧ (v = src e ∨ v = tgt e)) := by
          rintro ⟨hu, hv⟩; apply hne (huniq e ?_)
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          exacts [False.elim (huv rfl), rfl, Sym2.eq_swap, False.elim (huv rfl)]
        rcases not_and_or.mp hcases with hu | hv
        · obtain ⟨h1, h2⟩ := not_or.mp hu; simp [h1, h2]
        · obtain ⟨h1, h2⟩ := not_or.mp hv; simp [h1, h2]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · simp only [hadj, ↓reduceIte, neg_zero]; refine Finset.sum_eq_zero fun e _ ↦ ?_
      have he_adj : G.Adj (src e) (tgt e) := h.adj e
      have hcases : ¬ ((u = src e ∨ u = tgt e) ∧ (v = src e ∨ v = tgt e)) := by
        rintro ⟨hu, hv⟩; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        exacts [huv rfl, hadj he_adj, hadj he_adj.symm, huv rfl]
      rcases not_and_or.mp hcases with hu | hv
      · obtain ⟨h1, h2⟩ := not_or.mp hu; simp [h1, h2]
      · obtain ⟨h1, h2⟩ := not_or.mp hv; simp [h1, h2]

/-- Real rank of `orientedIncMatrix ℝ src tgt`:
`Fintype.card V - Fintype.card G.ConnectedComponent`. -/
theorem IsGraphOrientation.rank_orientedIncMatrix [Fintype V] [Fintype E] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] {src tgt : E → V} (h : IsGraphOrientation G src tgt) :
    (orientedIncMatrix ℝ src tgt).rank = Fintype.card V - Fintype.card G.ConnectedComponent := by
  rw [← Matrix.rank_self_mul_transpose (orientedIncMatrix ℝ src tgt),
    h.orientedIncMatrix_mul_transpose_eq_lapMatrix ℝ, rank_lapMatrix_real_aux G]

/-- Real rank of `orientedIncMatrix ℝ src tgt` for connected `G`: `Fintype.card V - 1`. -/
theorem IsGraphOrientation.rank_orientedIncMatrix_of_connected [Fintype V] [Fintype E]
    {G : SimpleGraph V} [DecidableEq V] {src tgt : E → V}
    (h : IsGraphOrientation G src tgt) (hconn : G.Connected) :
    (orientedIncMatrix ℝ src tgt).rank = Fintype.card V - 1 := by
  classical
  rw [h.rank_orientedIncMatrix, card_cc_of_connected hconn]

/-- Range dimension of `blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt`. -/
theorem IsGraphOrientation.finrank_range_blockIncidenceLinearMap [Fintype V] [Fintype E]
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {src tgt : E → V}
    (h : IsGraphOrientation G src tgt) :
    Module.finrank ℝ (LinearMap.range (blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt)) =
      Fintype.card V - Fintype.card G.ConnectedComponent := by
  rw [← orientedIncMatrix_mulVecLin_eq_blockIncidenceLinearMap]; exact h.rank_orientedIncMatrix

/-- Range dimension of `blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt` for connected `G`. -/
theorem IsGraphOrientation.finrank_range_blockIncidenceLinearMap_of_connected [Fintype V]
    [Fintype E] {G : SimpleGraph V} [DecidableEq V] {src tgt : E → V}
    (h : IsGraphOrientation G src tgt) (hconn : G.Connected) :
    Module.finrank ℝ (LinearMap.range (blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt)) =
      Fintype.card V - 1 := by
  rw [← orientedIncMatrix_mulVecLin_eq_blockIncidenceLinearMap]
  exact h.rank_orientedIncMatrix_of_connected hconn

/-- Kernel dimension of `blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt`. -/
theorem IsGraphOrientation.finrank_ker_blockIncidenceLinearMap [Fintype V] [Fintype E]
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {src tgt : E → V}
    (h : IsGraphOrientation G src tgt) :
    Module.finrank ℝ (LinearMap.ker (blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt)) =
      Fintype.card E - (Fintype.card V - Fintype.card G.ConnectedComponent) := by
  have hsum := LinearMap.finrank_range_add_finrank_ker
    (blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt)
  rw [Module.finrank_fintype_fun_eq_card, h.finrank_range_blockIncidenceLinearMap] at hsum; omega

/-- Kernel dimension of `blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt` for connected `G`. -/
theorem IsGraphOrientation.finrank_ker_blockIncidenceLinearMap_of_connected [Fintype V]
    [Fintype E] {G : SimpleGraph V} [DecidableEq V] {src tgt : E → V}
    (h : IsGraphOrientation G src tgt) (hconn : G.Connected) :
    Module.finrank ℝ (LinearMap.ker (blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt)) =
      Fintype.card E - (Fintype.card V - 1) := by
  classical
  rw [h.finrank_ker_blockIncidenceLinearMap, card_cc_of_connected hconn]

/-- Exact range characterization of `blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt` for
connected `G`: `x ∈ LinearMap.range ... ↔ ∑ v : V, x v = 0`. -/
theorem IsGraphOrientation.mem_range_blockIncidenceLinearMap_iff_of_connected [Fintype V]
    [Fintype E] {G : SimpleGraph V} [DecidableEq V] {src tgt : E → V}
    (h : IsGraphOrientation G src tgt) (hconn : G.Connected) (x : V → ℝ) :
    x ∈ LinearMap.range (blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt) ↔
      ∑ v : V, x v = 0 := by
  have : Nonempty V := hconn.nonempty
  have hiff := mem_range_eq_ker_weightedSum
    (LinearMap.range (blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt))
    (s := fun _ ↦ 1) (fun _ ↦ one_mul 1)
    (by
      rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker, blockIncidenceLinearMap_apply]
      simpa [weightedSumLin] using sum_blockIncidence src tgt y)
    (h.finrank_range_blockIncidenceLinearMap_of_connected hconn) x
  simpa using hiff

/-- Kernel dimension of `blockIncidenceTransposeLinearMap (R := ℝ) (H := ℝ) src tgt`:
equals `Fintype.card G.ConnectedComponent`. -/
theorem IsGraphOrientation.finrank_ker_blockIncidenceTransposeLinearMap [Fintype V]
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {src tgt : E → V}
    (h : IsGraphOrientation G src tgt) :
    Module.finrank ℝ
      (LinearMap.ker (blockIncidenceTransposeLinearMap (R := ℝ) (H := ℝ) src tgt)) =
      Fintype.card G.ConnectedComponent := by
  classical
  have hfinE : Finite E := Finite.of_injective (fun e ↦ s(src e, tgt e)) fun _ _ heq ↦ h.inj heq
  let _ : Fintype E := Fintype.ofFinite E
  have heq : blockIncidenceTransposeLinearMap (R := ℝ) (H := ℝ) src tgt =
      (orientedIncMatrix ℝ src tgt)ᵀ.mulVecLin := by
    refine LinearMap.ext fun x ↦ funext fun e ↦ ?_
    rw [blockIncidenceTransposeLinearMap_apply, Matrix.mulVecLin_apply,
      orientedIncMatrix_transpose_mulVec_eq_blockIncidenceTranspose]
  have hsum := LinearMap.finrank_range_add_finrank_ker (orientedIncMatrix ℝ src tgt)ᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hsum
  change (orientedIncMatrix ℝ src tgt)ᵀ.rank + _ = Fintype.card V at hsum
  rw [Matrix.rank_transpose, h.rank_orientedIncMatrix] at hsum
  have hcc : Fintype.card G.ConnectedComponent ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective G.connectedComponentMk Quot.exists_rep
  rw [heq]; omega

end LapAndBlockOriented

end SimpleGraph

/-! ### 3. Unoriented Incidence Rank, Nullity, and Signless Laplacian Rank -/

namespace SimpleGraph

section UnorientedIncMatrix

variable {V : Type*}

/-- Over finite `V`, `Fintype.card G.edgeSet = G.edgeFinset.card`. -/
theorem card_edgeSet_eq_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card G.edgeSet = G.edgeFinset.card :=
  (G.edgeFinset_card).symm

/-- Action of `(G.incMatrix R)ᵀ` on `x : V → R` at `s(u, v)`. -/
theorem incMatrix_transpose_mulVec_mk [Fintype V] {R : Type*} [NonAssocSemiring R]
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (x : V → R) (u v : V) :
    ((G.incMatrix R)ᵀ *ᵥ x) s(u, v) = if G.Adj u v then x u + x v else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incMatrix_apply']
  by_cases hadj : G.Adj u v
  · simp only [hadj, ↓reduceIte, mk'_mem_incidenceSet_iff, true_and]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ v⟩),
      Finset.sum_eq_zero]
    · simp
    · intro w hw; rcases Finset.mem_erase.mp hw with ⟨hwv, hw'⟩
      simp [(Finset.mem_erase.mp hw').1, hwv]
  · simp [hadj, mk'_mem_incidenceSet_iff]

/-- Action of `(G.edgeIncMatrix R)ᵀ` on `x : V → R` at `⟨s(u, v), _⟩` equals `x u + x v`. -/
theorem edgeIncMatrix_transpose_mulVec_mk [Fintype V] {R : Type*} [Semiring R]
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (x : V → R) {u v : V}
    (hadj : G.Adj u v) :
    ((G.edgeIncMatrix R)ᵀ *ᵥ x) ⟨s(u, v), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)⟩ =
      x u + x v := by
  have hcomm :
      ((G.edgeIncMatrix R)ᵀ *ᵥ x) ⟨s(u, v), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)⟩ =
        (x ᵥ* G.edgeIncMatrix R) ⟨s(u, v), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)⟩ := by
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      edgeIncMatrix_apply]
    exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
  rw [hcomm]
  exact vecMul_edgeIncMatrix_apply R G x (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj))

/-- Dropping non-edge zero columns preserves the Gram matrix of `G.incMatrix R`. -/
theorem edgeIncMatrix_mul_transpose_eq_incMatrix_mul_transpose [Fintype V] (R : Type*) [Semiring R]
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    G.edgeIncMatrix R * (G.edgeIncMatrix R)ᵀ = G.incMatrix R * (G.incMatrix R)ᵀ := by
  classical
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeIncMatrix_apply, incMatrix_apply']
  have hsub' :
      (∑ e : G.edgeFinset,
        (if u ∈ (e : Sym2 V) then (1 : R) else 0) *
          (if v ∈ (e : Sym2 V) then 1 else 0)) =
        ∑ e ∈ G.edgeFinset,
          (if e ∈ G.incidenceSet u then (1 : R) else 0) *
            (if e ∈ G.incidenceSet v then 1 else 0) := by
    rw [← Finset.sum_coe_sort G.edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have he : (e : Sym2 V) ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
    simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq, he, true_and]
  rw [hsub']
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  have hnu : e ∉ G.incidenceSet u := fun hmem ↦ he (G.mem_edgeFinset.mpr hmem.1)
  simp [hnu]

/-- Gram factorization of `G.signlessLapMatrix R` along `G.incMatrix R`. -/
theorem incMatrix_mul_transpose_eq_signlessLapMatrix [Fintype V] (R : Type*) [Semiring R]
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    G.incMatrix R * (G.incMatrix R)ᵀ = G.signlessLapMatrix R := by
  classical
  rw [G.incMatrix_mul_transpose (R := R)]; ext u v
  by_cases huv : u = v
  · subst huv; simp [signlessLapMatrix_apply_eq]
  · simp [huv, signlessLapMatrix_apply_ne]

/-- Gram factorization of `G.signlessLapMatrix R` along `G.edgeIncMatrix R`. -/
theorem edgeIncMatrix_mul_transpose_eq_signlessLapMatrix [Fintype V] (R : Type*) [Semiring R]
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    G.edgeIncMatrix R * (G.edgeIncMatrix R)ᵀ = G.signlessLapMatrix R := by
  rw [G.edgeIncMatrix_mul_transpose_eq_incMatrix_mul_transpose R,
    G.incMatrix_mul_transpose_eq_signlessLapMatrix R]

/-- Left-kernel characterization for `G.incMatrix R`. -/
theorem mem_ker_incMatrix_transpose_mulVecLin_iff [Fintype V] {R : Type*} [CommRing R]
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (x : V → R) :
    x ∈ LinearMap.ker (G.incMatrix R)ᵀ.mulVecLin ↔ ∀ u v : V, G.Adj u v → x u + x v = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  refine ⟨fun h u v hadj ↦ ?_, fun h e ↦ ?_⟩
  · have hs := h s(u, v)
    simpa [G.incMatrix_transpose_mulVec_mk x u v, hadj] using hs
  · cases e using Sym2.ind with | _ u v =>
      rw [G.incMatrix_transpose_mulVec_mk x u v, Pi.zero_apply]
      split_ifs with hadj
      · exact h u v hadj
      · rfl

/-- Left-kernel characterization for `G.edgeIncMatrix R`. -/
theorem mem_ker_edgeIncMatrix_transpose_mulVecLin_iff [Fintype V] {R : Type*} [CommRing R]
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (x : V → R) :
    x ∈ LinearMap.ker (G.edgeIncMatrix R)ᵀ.mulVecLin ↔ ∀ u v : V, G.Adj u v → x u + x v = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  refine ⟨fun h u v hadj ↦ ?_, fun h ⟨e, he⟩ ↦ ?_⟩
  · have hs := h ⟨s(u, v), G.mem_edgeFinset.mpr hadj⟩
    rwa [G.edgeIncMatrix_transpose_mulVec_mk x hadj, Pi.zero_apply] at hs
  · cases e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      rw [G.edgeIncMatrix_transpose_mulVec_mk x hadj, Pi.zero_apply]; exact h u v hadj

/-- The left kernels of `G.incMatrix ℝ` and `G.edgeIncMatrix ℝ` are identical. -/
theorem ker_edgeIncMatrix_transpose_mulVecLin_eq [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] :
    LinearMap.ker (G.edgeIncMatrix ℝ)ᵀ.mulVecLin =
      LinearMap.ker (G.incMatrix ℝ)ᵀ.mulVecLin := by
  ext x; rw [G.mem_ker_edgeIncMatrix_transpose_mulVecLin_iff,
    G.mem_ker_incMatrix_transpose_mulVecLin_iff]

private lemma eq_zero_on_nonBipartite_component {G : SimpleGraph V}
    {x : V → ℝ} (hx : ∀ u v : V, G.Adj u v → x u + x v = 0)
    {C : G.ConnectedComponent} (hnb : ¬ (G.induce C.supp).IsBipartite) :
    ∀ v ∈ C.supp, x v = 0 := by
  intro v hv; by_contra hne
  have haltern : ∀ {a b : V}, G.Walk a b → |x b| = |x a| := @fun a b w ↦ by
    induction w with
    | nil => rfl
    | @cons u m _ hadj _ ih =>
      rw [ih, show x u = -x m from eq_neg_of_add_eq_zero_left (hx u m hadj), abs_neg]
  have hcol : (G.induce C.supp).IsBipartite := by
    refine ⟨Coloring.mk (fun u ↦ if 0 < x u.1 then (0 : Fin 2) else 1) ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
    obtain ⟨w⟩ := ConnectedComponent.exact (ha.trans hv.symm)
    have ha_ne : x a ≠ 0 := abs_ne_zero.mp ((haltern w) ▸ abs_ne_zero.mpr hne)
    have hb_eq : x b = -x a := eq_neg_of_add_eq_zero_left (hx b a hadj.symm)
    rcases lt_or_gt_of_ne ha_ne with hneg | hpos
    · simp [not_lt.mpr hneg.le, show (0 : ℝ) < x b by linarith]
    · simp [hpos, not_lt.mpr (show x b < 0 by linarith).le]
  exact hnb hcol

private noncomputable def bipComponentBasisVec (G : SimpleGraph V)
    (C : {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite}) : V → ℝ := by
  classical
  let c : (G.induce C.1.supp).Coloring (Fin 2) := Classical.choice C.2
  exact fun v ↦ if hv : v ∈ C.1.supp then (if c ⟨v, hv⟩ = 0 then 1 else -1) else 0

private lemma bipComponentBasisVec_adj_eq_neg (G : SimpleGraph V)
    (C : {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite})
    {u v : V} (hadj : G.Adj u v) :
    bipComponentBasisVec G C u = -bipComponentBasisVec G C v := by
  classical
  have hc_iff : u ∈ C.1.supp ↔ v ∈ C.1.supp := ConnectedComponent.mem_supp_congr_adj C.1 hadj
  dsimp only [bipComponentBasisVec]
  by_cases hu : u ∈ C.1.supp
  · have hv : v ∈ C.1.supp := hc_iff.mp hu
    simp only [hu, hv, ↓reduceDIte]
    let c := Classical.choice C.2; have hvalid : c ⟨u, hu⟩ ≠ c ⟨v, hv⟩ := c.valid hadj
    change (if c ⟨u, hu⟩ = 0 then (1 : ℝ) else -1) = -(if c ⟨v, hv⟩ = 0 then 1 else -1)
    have h01 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t ↦ by fin_cases t <;> simp
    rcases h01 (c ⟨u, hu⟩) with hcu | hcu <;> rcases h01 (c ⟨v, hv⟩) with hcv | hcv <;>
      simp [hcu, hcv] at hvalid ⊢
  · have hv : v ∉ C.1.supp := fun h ↦ hu (hc_iff.mpr h); simp [hu, hv]

private lemma bipComponentBasisVec_mem_ker [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj]
    (C : {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite}) :
    bipComponentBasisVec G C ∈ LinearMap.ker (G.incMatrix ℝ)ᵀ.mulVecLin := by
  rw [G.mem_ker_incMatrix_transpose_mulVecLin_iff]
  intro u v hadj; rw [bipComponentBasisVec_adj_eq_neg G C hadj, neg_add_cancel]

private lemma bipComponentBasisVec_apply_notMem (G : SimpleGraph V)
    (C : {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite})
    {v : V} (hv : v ∉ C.1.supp) : bipComponentBasisVec G C v = 0 := by
  simp [bipComponentBasisVec, hv]

private lemma bipComponentBasisVec_sq_eq_one (G : SimpleGraph V)
    (C : {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite})
    {v : V} (hv : v ∈ C.1.supp) : bipComponentBasisVec G C v * bipComponentBasisVec G C v = 1 := by
  simp only [bipComponentBasisVec, hv, ↓reduceDIte]; split_ifs <;> norm_num

/-- Exact dimension of `ker (G.incMatrix ℝ)ᵀ.mulVecLin`: the number of bipartite connected
components of `G`. -/
theorem finrank_ker_incMatrix_transpose_mulVecLin [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] :
    Module.finrank ℝ (LinearMap.ker (G.incMatrix ℝ)ᵀ.mulVecLin) =
      Nat.card {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite} := by
  classical
  let ι := {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite}
  let _ : Fintype ι := Fintype.ofFinite ι
  let bvec : ι → LinearMap.ker (G.incMatrix ℝ)ᵀ.mulVecLin :=
    fun C ↦ ⟨bipComponentBasisVec G C, bipComponentBasisVec_mem_ker G C⟩
  have hli : LinearIndependent ℝ bvec := by
    rw [Fintype.linearIndependent_iff]; intro g hg C
    obtain ⟨v₀, hv₀⟩ := C.1.nonempty_supp
    have hv : (∑ C' : ι, g C' • (bvec C').1) v₀ = 0 := by
      have h0 := congrArg Subtype.val hg; simpa using congrFun h0 v₀
    rw [Finset.sum_apply, Finset.sum_eq_single C] at hv
    · simp only [Pi.smul_apply, smul_eq_mul, bvec] at hv
      have h1 := congrArg (· * bipComponentBasisVec G C v₀) hv
      rw [mul_assoc, bipComponentBasisVec_sq_eq_one G C hv₀, mul_one, zero_mul] at h1; exact h1
    · intro C' _ hne
      have hv' : v₀ ∉ C'.1.supp := fun hmem ↦ hne (Subtype.ext (hmem.symm.trans hv₀))
      simp [bvec, bipComponentBasisVec_apply_notMem G C' hv']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range bvec) := by
    intro x _; rw [Submodule.mem_span_range_iff_exists_fun]
    have hx_adj : ∀ u v : V, G.Adj u v → x.1 u + x.1 v = 0 :=
      (G.mem_ker_incMatrix_transpose_mulVecLin_iff x.1).mp x.2
    let rep : G.ConnectedComponent → V := fun C ↦ C.nonempty_supp.some
    have hrep_mem : ∀ C : G.ConnectedComponent, rep C ∈ C.supp := fun C ↦ C.nonempty_supp.some_mem
    refine ⟨fun C ↦ bipComponentBasisVec G C (rep C.1) * x.1 (rep C.1), Subtype.ext ?_⟩
    ext v; rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bvec]
    let Cv : G.ConnectedComponent := G.connectedComponentMk v
    have hvCv : v ∈ Cv.supp := rfl
    by_cases hbip : (G.induce Cv.supp).IsBipartite
    · let Cv' : ι := ⟨Cv, hbip⟩
      rw [Finset.sum_eq_single Cv']
      · have hwalk : ∀ {a b : V}, G.Walk a b →
            bipComponentBasisVec G Cv' a * x.1 a = bipComponentBasisVec G Cv' b * x.1 b :=
          @fun a b w ↦ by
            induction w with
            | nil => rfl
            | @cons u m _ hadj _ ih =>
              rw [← ih, bipComponentBasisVec_adj_eq_neg G Cv' hadj,
                show x.1 u = -x.1 m from eq_neg_of_add_eq_zero_left (hx_adj u m hadj),
                neg_mul_neg]
        obtain ⟨w⟩ := ConnectedComponent.exact (hrep_mem Cv).symm
        calc (bipComponentBasisVec G Cv' (rep Cv) * x.1 (rep Cv)) *
              bipComponentBasisVec G Cv' v
            = (bipComponentBasisVec G Cv' v * x.1 v) * bipComponentBasisVec G Cv' v := by
              rw [hwalk w]
          _ = (bipComponentBasisVec G Cv' v * bipComponentBasisVec G Cv' v) * x.1 v := by ring
          _ = x.1 v := by rw [bipComponentBasisVec_sq_eq_one G Cv' hvCv, one_mul]
      · intro C' _ hne
        have hv' : v ∉ C'.1.supp := fun hmem ↦ hne (Subtype.ext (hmem.symm.trans hvCv))
        rw [bipComponentBasisVec_apply_notMem G C' hv', mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [eq_zero_on_nonBipartite_component hx_adj hbip v hvCv]
      exact Finset.sum_eq_zero fun C' _ ↦ by
        have hv' : v ∉ C'.1.supp := fun hmem ↦ hbip ((hmem.symm.trans hvCv) ▸ C'.2)
        rw [bipComponentBasisVec_apply_notMem G C' hv', mul_zero]
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan), Nat.card_eq_fintype_card]

/-- Exact dimension of `ker (G.edgeIncMatrix ℝ)ᵀ.mulVecLin`: number of bipartite components. -/
theorem finrank_ker_edgeIncMatrix_transpose_mulVecLin [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] :
    Module.finrank ℝ (LinearMap.ker (G.edgeIncMatrix ℝ)ᵀ.mulVecLin) =
      Nat.card {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite} := by
  rw [G.ker_edgeIncMatrix_transpose_mulVecLin_eq, G.finrank_ker_incMatrix_transpose_mulVecLin]

private lemma rank_of_finrank_ker_transpose {W : Type*} [Fintype V] [Fintype W]
    (A : Matrix V W ℝ) {k : ℕ}
    (hker : Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = k) :
    A.rank = Fintype.card V - k := by
  have hsum := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, hker] at hsum
  change Aᵀ.rank + k = Fintype.card V at hsum
  rw [Matrix.rank_transpose] at hsum; omega

/-- Real rank of `G.incMatrix ℝ` (Van Nuffelen / Grossman–Kulkarni–Schochetman):
`(G.incMatrix ℝ).rank = Fintype.card V - Nat.card {C | (G.induce C.supp).IsBipartite}`. -/
theorem rank_incMatrix_real [Fintype V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    (G.incMatrix ℝ).rank =
      Fintype.card V - Nat.card {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite} :=
  rank_of_finrank_ker_transpose (G.incMatrix ℝ) G.finrank_ker_incMatrix_transpose_mulVecLin

/-- Real rank of `G.edgeIncMatrix ℝ`:
`(G.edgeIncMatrix ℝ).rank = Fintype.card V - Nat.card {C | (G.induce C.supp).IsBipartite}`. -/
theorem rank_edgeIncMatrix_real [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    (G.edgeIncMatrix ℝ).rank =
      Fintype.card V - Nat.card {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite} :=
  rank_of_finrank_ker_transpose (G.edgeIncMatrix ℝ)
    G.finrank_ker_edgeIncMatrix_transpose_mulVecLin

/-- Real rank of `G.signlessLapMatrix ℝ`:
`Fintype.card V - Nat.card {C | (G.induce C.supp).IsBipartite}`. -/
theorem rank_signlessLapMatrix_real [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    (G.signlessLapMatrix ℝ).rank =
      Fintype.card V - Nat.card {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite} := by
  rw [← G.incMatrix_mul_transpose_eq_signlessLapMatrix ℝ,
    Matrix.rank_self_mul_transpose (G.incMatrix ℝ), G.rank_incMatrix_real]

/-- Nullity of `G.edgeIncMatrix ℝ`: `G.edgeFinset.card - (G.edgeIncMatrix ℝ).rank`. -/
theorem finrank_ker_edgeIncMatrix_mulVecLin [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] :
    Module.finrank ℝ (LinearMap.ker (G.edgeIncMatrix ℝ).mulVecLin) =
      G.edgeFinset.card -
        (Fintype.card V -
          Nat.card {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite}) := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (G.edgeIncMatrix ℝ).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hsum
  change (G.edgeIncMatrix ℝ).rank + _ = G.edgeFinset.card at hsum
  rw [G.rank_edgeIncMatrix_real] at hsum; omega

private lemma card_bipComponents_of_connected_of_isBipartite {G : SimpleGraph V}
    (hconn : G.Connected) (hb : G.IsBipartite) :
    Nat.card {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite} = 1 := by
  obtain ⟨v₀⟩ := hconn.nonempty; let C₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  have _ : Subsingleton G.ConnectedComponent := hconn.preconnected.subsingleton_connectedComponent
  obtain ⟨c⟩ := hb
  have _ : Unique {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite} :=
    { default := ⟨C₀, ⟨c.comp ⟨Subtype.val, fun h ↦ h⟩⟩⟩
      uniq := fun C ↦ Subtype.ext (Subsingleton.elim C.1 C₀) }
  exact Nat.card_unique

private lemma card_bipComponents_of_connected_of_not_isBipartite {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    Nat.card {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite} = 0 := by
  obtain ⟨v₀⟩ := hconn.nonempty; let C₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  have _ : Subsingleton G.ConnectedComponent := hconn.preconnected.subsingleton_connectedComponent
  have hsupp : ∀ v : V, v ∈ C₀.supp := fun v ↦ Subsingleton.elim _ _
  have _ : IsEmpty {C : G.ConnectedComponent // (G.induce C.supp).IsBipartite} :=
    ⟨fun C ↦ by
      obtain ⟨c⟩ := (Subsingleton.elim C.1 C₀) ▸ C.2
      exact hnb ⟨c.comp ⟨fun v ↦ ⟨v, hsupp v⟩, fun h ↦ h⟩⟩⟩
  simp

/-- On connected `G`, `(G.incMatrix ℝ).vecMul` is injective if and only if `¬ G.IsBipartite`. -/
theorem Connected.vecMul_incMatrix_injective_iff [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) :
    Function.Injective (G.incMatrix ℝ).vecMul ↔ ¬ G.IsBipartite := by
  have heq : LinearMap.ker (G.incMatrix ℝ)ᵀ.mulVecLin = ⊥ ↔
      Function.Injective (G.incMatrix ℝ).vecMul := by
    rw [LinearMap.ker_eq_bot]; simp_rw [Function.Injective, Matrix.mulVecLin_apply,
      Matrix.mulVec_transpose]
  rw [← heq, ← Submodule.finrank_eq_zero, G.finrank_ker_incMatrix_transpose_mulVecLin]
  by_cases hb : G.IsBipartite
  · simp [hb, card_bipComponents_of_connected_of_isBipartite hconn hb]
  · simp [hb, card_bipComponents_of_connected_of_not_isBipartite hconn hb]

/-- On connected `G`, `(G.edgeIncMatrix ℝ).vecMul` is injective if and only if `¬ G.IsBipartite`.
-/
theorem Connected.vecMul_edgeIncMatrix_injective_iff [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) :
    Function.Injective (G.edgeIncMatrix ℝ).vecMul ↔ ¬ G.IsBipartite := by
  have heq : LinearMap.ker (G.edgeIncMatrix ℝ)ᵀ.mulVecLin = ⊥ ↔
      Function.Injective (G.edgeIncMatrix ℝ).vecMul := by
    rw [LinearMap.ker_eq_bot]; simp_rw [Function.Injective, Matrix.mulVecLin_apply,
      Matrix.mulVec_transpose]
  rw [← heq, ← Submodule.finrank_eq_zero, G.finrank_ker_edgeIncMatrix_transpose_mulVecLin]
  by_cases hb : G.IsBipartite
  · simp [hb, card_bipComponents_of_connected_of_isBipartite hconn hb]
  · simp [hb, card_bipComponents_of_connected_of_not_isBipartite hconn hb]

/-- Real rank of `G.incMatrix ℝ` on connected bipartite `G`: `Fintype.card V - 1`. -/
theorem Connected.rank_incMatrix_real_of_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) (hb : G.IsBipartite) :
    (G.incMatrix ℝ).rank = Fintype.card V - 1 := by
  rw [G.rank_incMatrix_real, card_bipComponents_of_connected_of_isBipartite hconn hb]

/-- Real rank of `G.edgeIncMatrix ℝ` on connected bipartite `G`: `Fintype.card V - 1`. -/
theorem Connected.rank_edgeIncMatrix_real_of_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) (hb : G.IsBipartite) :
    (G.edgeIncMatrix ℝ).rank = Fintype.card V - 1 := by
  rw [G.rank_edgeIncMatrix_real, card_bipComponents_of_connected_of_isBipartite hconn hb]

/-- Nullity of `G.edgeIncMatrix ℝ` on connected bipartite `G`:
`G.edgeFinset.card - (Fintype.card V - 1)`. -/
theorem Connected.finrank_ker_edgeIncMatrix_mulVecLin_of_isBipartite [Fintype V]
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hb : G.IsBipartite) :
    Module.finrank ℝ (LinearMap.ker (G.edgeIncMatrix ℝ).mulVecLin) =
      G.edgeFinset.card - (Fintype.card V - 1) := by
  rw [G.finrank_ker_edgeIncMatrix_mulVecLin,
    card_bipComponents_of_connected_of_isBipartite hconn hb]

/-- Real rank of `G.incMatrix ℝ` on connected non-bipartite `G`: `Fintype.card V`. -/
theorem Connected.rank_incMatrix_real_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    (G.incMatrix ℝ).rank = Fintype.card V := by
  rw [G.rank_incMatrix_real, card_bipComponents_of_connected_of_not_isBipartite hconn hnb,
    Nat.sub_zero]

/-- Real rank of `G.edgeIncMatrix ℝ` on connected non-bipartite `G`: `Fintype.card V`. -/
theorem Connected.rank_edgeIncMatrix_real_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    (G.edgeIncMatrix ℝ).rank = Fintype.card V := by
  rw [G.rank_edgeIncMatrix_real, card_bipComponents_of_connected_of_not_isBipartite hconn hnb,
    Nat.sub_zero]

/-- On connected non-bipartite `G`, `Fintype.card V ≤ G.edgeFinset.card`. -/
theorem Connected.card_le_card_edgeFinset_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    Fintype.card V ≤ G.edgeFinset.card := by
  classical
  have hle := (G.edgeIncMatrix ℝ).rank_le_card_width
  rw [hconn.rank_edgeIncMatrix_real_of_not_isBipartite hnb, Fintype.card_coe] at hle
  exact hle

/-- Nullity of `G.edgeIncMatrix ℝ` on connected non-bipartite `G`:
`G.edgeFinset.card - Fintype.card V`. -/
theorem Connected.finrank_ker_edgeIncMatrix_mulVecLin_of_not_isBipartite [Fintype V]
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hnb : ¬ G.IsBipartite) :
    Module.finrank ℝ (LinearMap.ker (G.edgeIncMatrix ℝ).mulVecLin) =
      G.edgeFinset.card - Fintype.card V := by
  rw [G.finrank_ker_edgeIncMatrix_mulVecLin,
    card_bipComponents_of_connected_of_not_isBipartite hconn hnb, Nat.sub_zero]

/-- On connected non-bipartite `G`, `(G.edgeIncMatrix ℝ).mulVec` is surjective. -/
theorem Connected.mulVec_surjective_edgeIncMatrix_of_not_isBipartite [Fintype V]
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hnb : ¬ G.IsBipartite) :
    (G.edgeIncMatrix ℝ).mulVec.Surjective :=
  Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (hconn.rank_edgeIncMatrix_real_of_not_isBipartite hnb)

/-- On connected non-bipartite `G`, `(G.incMatrix ℝ).mulVec` is surjective. -/
theorem Connected.mulVec_surjective_incMatrix_of_not_isBipartite [Fintype V]
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hnb : ¬ G.IsBipartite) :
    (G.incMatrix ℝ).mulVec.Surjective :=
  Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (hconn.rank_incMatrix_real_of_not_isBipartite hnb)

/-- Exact range characterization of `G.edgeIncMatrix ℝ` on a connected bipartite graph with
proper `2`-coloring `c : G.Coloring (Fin 2)`. -/
theorem Connected.mem_range_edgeIncMatrix_mulVecLin_iff_of_isBipartite [Fintype V]
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (c : G.Coloring (Fin 2)) (x : V → ℝ) :
    x ∈ LinearMap.range (G.edgeIncMatrix ℝ).mulVecLin ↔
      ∑ v : V, (if c v = 0 then (1 : ℝ) else -1) * x v = 0 := by
  have : Nonempty V := hconn.nonempty
  let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  refine mem_range_eq_ker_weightedSum (LinearMap.range (G.edgeIncMatrix ℝ).mulVecLin)
    (s := s) (fun v ↦ by dsimp [s]; split_ifs <;> norm_num) ?_ ?_ x
  · rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    change ∑ v : V, s v * (G.edgeIncMatrix ℝ *ᵥ y) v = 0
    have hcomm : ∑ v : V, s v * (G.edgeIncMatrix ℝ *ᵥ y) v =
        ∑ e : G.edgeFinset, ((G.edgeIncMatrix ℝ)ᵀ *ᵥ s) e * y e := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hcomm]; refine Finset.sum_eq_zero fun ⟨e, he⟩ _ ↦ ?_
    cases e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      rw [G.edgeIncMatrix_transpose_mulVec_mk s hadj]
      have hvalid : c u ≠ c v := c.valid hadj
      have h01 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t ↦ by fin_cases t <;> simp
      have hsum0 : s u + s v = 0 := by
        dsimp only [s]; rcases h01 (c u) with hu | hu <;> rcases h01 (c v) with hv | hv <;>
          simp [hu, hv] at hvalid ⊢
      rw [hsum0, zero_mul]
  · change (G.edgeIncMatrix ℝ).rank = _; exact hconn.rank_edgeIncMatrix_real_of_isBipartite ⟨c⟩

end UnorientedIncMatrix

end SimpleGraph

/-! ### 4. Normalized Laplacian Bipartite Spectral Symmetry and Multiplicity of `2` -/

namespace SimpleGraph

section NormLapBipartiteSymmetry

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under a proper `2`-coloring `c : G.Coloring (Fin 2)` and `∀ v, 0 < G.degree v`,
`±1`-diagonal conjugation negates `G.normSymmAdjMatrix`. -/
theorem IsBipartite.diagonal_conj_normSymmAdjMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (c : G.Coloring (Fin 2)) :
    let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
    Matrix.diagonal s * G.normSymmAdjMatrix * Matrix.diagonal s = -G.normSymmAdjMatrix := by
  intro s; ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
  by_cases huv : u = v
  · subst huv; simp [(hdeg u).ne']
  · by_cases hadj : G.Adj u v
    · have hvalid : c u ≠ c v := c.valid hadj
      have h01 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t ↦ by fin_cases t <;> simp
      have hprod : s u * s v = -1 := by
        dsimp only [s]; rcases h01 (c u) with hu | hu <;> rcases h01 (c v) with hv | hv <;>
          simp [hu, hv] at hvalid ⊢
      calc s u * G.normSymmAdjMatrix u v * s v
          = (s u * s v) * G.normSymmAdjMatrix u v := by ring
        _ = -G.normSymmAdjMatrix u v := by rw [hprod, neg_one_mul]
    · rw [G.normSymmAdjMatrix_apply_of_ne_not_adj huv hadj, mul_zero, zero_mul, neg_zero]

/-- Under a proper `2`-coloring `c : G.Coloring (Fin 2)` and `∀ v, 0 < G.degree v`,
`D_± * G.normLapMatrix * D_± = 2 • 1 - G.normLapMatrix`. -/
theorem IsBipartite.diagonal_conj_normLapMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (c : G.Coloring (Fin 2)) :
    let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
    Matrix.diagonal s * G.normLapMatrix * Matrix.diagonal s =
      (2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix := by
  intro s
  have hss : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext v; dsimp only [s]; split_ifs <;> norm_num
  have hM := IsBipartite.diagonal_conj_normSymmAdjMatrix hdeg c; dsimp only at hM
  rw [G.normLapMatrix_eq_one_sub_normSymmAdjMatrix, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hss, hM]
  simp only [two_smul, sub_neg_eq_add]; abel

/-- On any bipartite graph with `∀ v, 0 < G.degree v`,
`G.normAdjEigenvalue (Fin.rev i) = -G.normAdjEigenvalue i`. -/
theorem IsBipartite.normAdjEigenvalue_rev {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hdeg : ∀ v : V, 0 < G.degree v) (i : Fin (Fintype.card V)) :
    G.normAdjEigenvalue (Fin.rev i) = -G.normAdjEigenvalue i := by
  obtain ⟨c⟩ := hbip
  let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  have hs : ∀ v : V, s v = 1 ∨ s v = -1 := fun v ↦ by dsimp only [s]; split_ifs <;> simp
  have hconj : -(Matrix.diagonal s * G.normSymmAdjMatrix * Matrix.diagonal s) =
      G.normSymmAdjMatrix := by
    rw [IsBipartite.diagonal_conj_normSymmAdjMatrix hdeg c, neg_neg]
  have hneg := G.isHermitian_normSymmAdjMatrix.eigenvalues₀_neg_conj_diagonal_sign hs (Fin.rev i)
  have heq : (G.isHermitian_normSymmAdjMatrix.conj_diagonal s).neg.eigenvalues₀ (Fin.rev i) =
      G.normAdjEigenvalue (Fin.rev i) := by rw [normAdjEigenvalue_def]; congr 2
  rw [heq, Fin.rev_rev] at hneg; exact hneg

/-- **Bipartite normalized Laplacian spectral symmetry**: on any bipartite graph with
`∀ v, 0 < G.degree v`, `λ_{n-1-i}(ℒ) = 2 - λ_i(ℒ)`. -/
theorem IsBipartite.eigenvalues₀_normLapMatrix_rev {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hdeg : ∀ v : V, 0 < G.degree v) (i : Fin (Fintype.card V)) :
    G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev i) =
      2 - G.isHermitian_normLapMatrix.eigenvalues₀ i := by
  have hrev := hbip.normAdjEigenvalue_rev hdeg i
  have h1 := G.normAdjEigenvalue_eq_one_sub_normLapMatrix (Fin.rev i)
  have h2 := G.normAdjEigenvalue_eq_one_sub_normLapMatrix i
  rw [Fin.rev_rev] at h1; linarith

/-- On any bipartite graph with `∀ v, 0 < G.degree v`, eigenvalue multiplicities of
`G.normLapMatrix` are symmetric around `1`. -/
theorem IsBipartite.card_filter_eigenvalues₀_normLapMatrix_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (hdeg : ∀ v : V, 0 < G.degree v) (r : ℝ) :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = r).card =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = 2 - r).card := by
  refine Finset.card_equiv Fin.revPerm fun i ↦ ?_
  simp only [Fin.revPerm_apply, Finset.mem_filter, Finset.mem_univ, true_and,
    hbip.eigenvalues₀_normLapMatrix_rev hdeg i]
  constructor <;> intro h <;> linarith

/-- Unconditionally, the multiplicity of eigenvalue `0` in `G.normLapMatrix` equals
`Fintype.card G.ConnectedComponent`. -/
theorem card_filter_eigenvalues₀_normLapMatrix_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = 0).card =
      Fintype.card G.ConnectedComponent := by
  rw [← G.card_filter_normAdjEigenvalue_eq_one]
  refine Finset.card_equiv Fin.revPerm fun i ↦ ?_
  simp only [Fin.revPerm_apply, Finset.mem_filter, Finset.mem_univ, true_and,
    G.normAdjEigenvalue_eq_one_sub_normLapMatrix, Fin.rev_rev]
  constructor <;> intro h <;> linarith

/-- On any nonempty finite simple graph `G`, the smallest eigenvalue of `G.normLapMatrix` is `0`.
-/
theorem eigenvalues₀_normLapMatrix_last_eq_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.isHermitian_normLapMatrix.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0 := by
  have h0 := G.normAdjEigenvalue_zero_eq_one
  rw [G.normAdjEigenvalue_eq_one_sub_normLapMatrix] at h0
  have hrev : Fin.rev ⟨0, Fintype.card_pos⟩ =
      (⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : Fin (Fintype.card V)) := by
    ext; simp [Fin.rev]
  rw [hrev] at h0; linarith

/-- On a connected graph with `2 ≤ Fintype.card V`, `0 < λ_{n-2}(ℒ)`. -/
theorem Connected.eigenvalues₀_normLapMatrix_pos_second_last {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < G.isHermitian_normLapMatrix.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ := by
  have hlt := hconn.normAdjEigenvalue_one_lt_one hcard
  rw [G.normAdjEigenvalue_eq_one_sub_normLapMatrix] at hlt
  have hrev : Fin.rev ⟨1, hcard⟩ =
      (⟨Fintype.card V - 2, by omega⟩ : Fin (Fintype.card V)) := by ext; simp [Fin.rev]
  rw [hrev] at hlt; linarith

/-- On a connected graph with `2 ≤ Fintype.card V`, `λ₀(ℒ) = 2 ↔ G.IsBipartite`. -/
theorem Connected.eigenvalues₀_normLapMatrix_zero_eq_two_iff_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.isHermitian_normLapMatrix.eigenvalues₀ ⟨0, by omega⟩ = 2 ↔ G.IsBipartite := by
  rw [← hconn.normAdjEigenvalue_last_eq_neg_one_iff hcard,
    G.normAdjEigenvalue_eq_one_sub_normLapMatrix]
  have hrev : Fin.rev (⟨Fintype.card V - 1, by omega⟩ : Fin (Fintype.card V)) =
      ⟨0, by omega⟩ := by ext; simp [Fin.rev]; omega
  rw [hrev]; constructor <;> intro h <;> linarith

/-- On connected `G` with `2 ≤ Fintype.card V`, `λ_{n-1-i}(ℒ) = 2 - λ_i(ℒ) ↔ G.IsBipartite`. -/
theorem Connected.eigenvalues₀_normLapMatrix_symm_iff_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (∀ i : Fin (Fintype.card V),
        G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev i) =
          2 - G.isHermitian_normLapMatrix.eigenvalues₀ i) ↔
      G.IsBipartite := by
  constructor
  · intro hsymm; let _ : Nonempty V := hconn.nonempty
    let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    have h0 := hsymm last
    have hrev : Fin.rev last = (⟨0, by omega⟩ : Fin (Fintype.card V)) := by
      ext; simp [Fin.rev, last]; omega
    rw [hrev, G.eigenvalues₀_normLapMatrix_last_eq_zero] at h0
    exact (hconn.eigenvalues₀_normLapMatrix_zero_eq_two_iff_isBipartite hcard).mp (by linarith)
  · intro hbip i
    let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact hbip.eigenvalues₀_normLapMatrix_rev
      (fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v) i

/-- On connected bipartite `G` (`2 ≤ Fintype.card V`), eigenvalue `2` has multiplicity `1`. -/
theorem Connected.card_filter_eigenvalues₀_normLapMatrix_eq_two_of_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hbip : G.IsBipartite) :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = 2).card = 1 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ v : V, 0 < G.degree v :=
    fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v
  rw [hbip.card_filter_eigenvalues₀_normLapMatrix_eq hdeg 2,
    show (2 - 2 : ℝ) = 0 by norm_num, G.card_filter_eigenvalues₀_normLapMatrix_eq_zero,
    card_cc_of_connected hconn]

/-- On connected non-bipartite `G` (`2 ≤ Fintype.card V`), eigenvalue `2` has multiplicity `0`. -/
theorem Connected.card_filter_eigenvalues₀_normLapMatrix_eq_two_of_not_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hnb : ¬ G.IsBipartite) :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = 2).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ heq
  have hlt : G.isHermitian_normLapMatrix.eigenvalues₀ ⟨0, by omega⟩ < 2 :=
    (G.eigenvalues₀_normLapMatrix_le_two ⟨0, by omega⟩).lt_of_ne
      (mt (hconn.eigenvalues₀_normLapMatrix_zero_eq_two_iff_isBipartite hcard).mp hnb)
  have hle : G.isHermitian_normLapMatrix.eigenvalues₀ i ≤
      G.isHermitian_normLapMatrix.eigenvalues₀ ⟨0, by omega⟩ :=
    G.isHermitian_normLapMatrix.eigenvalues₀_antitone (Nat.zero_le i.val)
  linarith

/-- On connected `G` (`2 ≤ Fintype.card V`), multiplicity of `2` is
`if G.IsBipartite then 1 else 0`. -/
theorem Connected.card_filter_eigenvalues₀_normLapMatrix_eq_two_eq (G : SimpleGraph V)
    [DecidableRel G.Adj] [Decidable G.IsBipartite] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = 2).card =
      if G.IsBipartite then 1 else 0 := by
  by_cases hb : G.IsBipartite
  · simp [hb, hconn.card_filter_eigenvalues₀_normLapMatrix_eq_two_of_isBipartite hcard hb]
  · simp [hb, hconn.card_filter_eigenvalues₀_normLapMatrix_eq_two_of_not_isBipartite hcard hb]

end NormLapBipartiteSymmetry

/-! ### 5. Concrete Witnesses (`K₂`, `K₃`, `C₄`) and Sharpness Counterexamples -/

section Witnesses

private lemma isGraphOrientation_top_fin_three :
    IsGraphOrientation (⊤ : SimpleGraph (Fin 3)) ![0, 1, 2] ![1, 2, 0] := by
  refine ⟨fun e ↦ by fin_cases e <;> decide, fun e₁ e₂ he ↦ ?_, fun u v huv ↦ ?_⟩
  · fin_cases e₁ <;> fin_cases e₂ <;> simp at he ⊢
  · fin_cases u <;> fin_cases v <;> first
      | exact absurd huv (by decide)
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

private lemma isGraphOrientation_cycleGraph_four :
    IsGraphOrientation (cycleGraph 4) (fun e : Fin 4 ↦ e) (fun e : Fin 4 ↦ e + 1) := by
  refine ⟨fun e ↦ by fin_cases e <;> decide, fun e₁ e₂ he ↦ ?_, fun u v huv ↦ ?_⟩
  · fin_cases e₁ <;> fin_cases e₂ <;> simp at he ⊢
  · fin_cases u <;> fin_cases v <;> first
      | exact absurd huv (by decide)
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩

private lemma eigenvalues₀_normLapMatrix_of_normAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    G.isHermitian_normLapMatrix.eigenvalues₀ i = 1 - G.normAdjEigenvalue (Fin.rev i) := by
  have h := G.normAdjEigenvalue_eq_one_sub_normLapMatrix (Fin.rev i)
  rw [Fin.rev_rev] at h; linarith

/-- Concrete bipartite witness on `K₂ = ⊤ : SimpleGraph (Fin 2)`. -/
theorem incidenceRank_top_fin_two_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let src : Fin 1 → Fin 2 := fun _ ↦ 0
    let tgt : Fin 1 → Fin 2 := fun _ ↦ 1
    (orientedIncMatrix ℝ src tgt).rank = 1 ∧
      Module.finrank ℝ (LinearMap.ker (blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt)) = 0 ∧
      (G.incMatrix ℝ).rank = 1 ∧ (G.edgeIncMatrix ℝ).rank = 1 ∧
      Module.finrank ℝ (LinearMap.ker (G.edgeIncMatrix ℝ).mulVecLin) = 0 ∧
      G.isHermitian_normLapMatrix.eigenvalues₀ = ![2, 0] ∧
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin 2)) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = 2).card = 1 := by
  intro G src tgt
  have hconn : G.Connected := connected_top
  have hbip : G.IsBipartite := ⟨Coloring.mk id fun h ↦ h⟩
  have hor := isGraphOrientation_top_fin_two
  have hspec : G.isHermitian_normLapMatrix.eigenvalues₀ = ![2, 0] := by
    ext i; rw [eigenvalues₀_normLapMatrix_of_normAdj G i]
    fin_cases i
    · change 1 - G.normAdjEigenvalue 1 = 2; rw [normAdjEigenvalue_top_fin_two]; norm_num
    · change 1 - G.normAdjEigenvalue 0 = 0; rw [normAdjEigenvalue_top_fin_two]; norm_num
  have hcardE : G.edgeFinset.card = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, hspec, ?_⟩
  · simpa using hor.rank_orientedIncMatrix_of_connected hconn
  · simpa using hor.finrank_ker_blockIncidenceLinearMap_of_connected hconn
  · simpa using hconn.rank_incMatrix_real_of_isBipartite hbip
  · simpa using hconn.rank_edgeIncMatrix_real_of_isBipartite hbip
  · simp [hconn.finrank_ker_edgeIncMatrix_mulVecLin_of_isBipartite hbip, hcardE]
  · simpa using hconn.card_filter_eigenvalues₀_normLapMatrix_eq_two_of_isBipartite (by simp) hbip

/-- Concrete non-bipartite witness on `K₃ = ⊤ : SimpleGraph (Fin 3)` together with `2`-fold vs
`0`-fold horizontal block replication. -/
theorem incidenceRank_top_fin_three_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let src : Fin 3 → Fin 3 := ![0, 1, 2]
    let tgt : Fin 3 → Fin 3 := ![1, 2, 0]
    (orientedIncMatrix ℝ src tgt).rank = 2 ∧
      Module.finrank ℝ (LinearMap.ker (blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt)) = 1 ∧
      (G.incMatrix ℝ).rank = 3 ∧ (G.edgeIncMatrix ℝ).rank = 3 ∧
      Module.finrank ℝ (LinearMap.ker (G.edgeIncMatrix ℝ).mulVecLin) = 0 ∧
      (G.edgeIncMatrix ℝ).mulVec.Surjective ∧
      G.isHermitian_normLapMatrix.eigenvalues₀ = ![3 / 2, 3 / 2, 0] ∧
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = 2).card = 0 ∧
      (Matrix.of fun i (p : Fin 2 × G.edgeFinset) ↦ G.edgeIncMatrix ℝ i p.2).rank = 3 ∧
      Module.finrank ℝ (LinearMap.ker
        (Matrix.of fun i (p : Fin 2 × G.edgeFinset) ↦ G.edgeIncMatrix ℝ i p.2).mulVecLin) = 3 ∧
      (Matrix.of fun i (p : Fin 0 × G.edgeFinset) ↦ G.edgeIncMatrix ℝ i p.2).rank = 0 := by
  intro G src tgt
  have hconn : G.Connected := connected_top
  have hnb : ¬ G.IsBipartite := fun ⟨c⟩ ↦ by
    have h01 : c 0 ≠ c 1 := c.valid (by decide : G.Adj 0 1)
    have h12 : c 1 ≠ c 2 := c.valid (by decide : G.Adj 1 2)
    have h20 : c 2 ≠ c 0 := c.valid (by decide : G.Adj 2 0)
    omega
  have hor := isGraphOrientation_top_fin_three
  have hcardE : G.edgeFinset.card = 3 := by decide
  have hrank_edge : (G.edgeIncMatrix ℝ).rank = 3 := by
    simpa using hconn.rank_edgeIncMatrix_real_of_not_isBipartite hnb
  have hspec : G.isHermitian_normLapMatrix.eigenvalues₀ = ![3 / 2, 3 / 2, 0] := by
    ext i; rw [eigenvalues₀_normLapMatrix_of_normAdj G i]
    fin_cases i
    · change 1 - G.normAdjEigenvalue 2 = 3 / 2; rw [normAdjEigenvalue_top_fin_three]; norm_num
    · change 1 - G.normAdjEigenvalue 1 = 3 / 2; rw [normAdjEigenvalue_top_fin_three]; norm_num
    · change 1 - G.normAdjEigenvalue 0 = 0; rw [normAdjEigenvalue_top_fin_three]; norm_num
  refine ⟨?_, ?_, ?_, hrank_edge, ?_, ?_, hspec, ?_, ?_, ?_, ?_⟩
  · simpa using hor.rank_orientedIncMatrix_of_connected hconn
  · simpa using hor.finrank_ker_blockIncidenceLinearMap_of_connected hconn
  · simpa using hconn.rank_incMatrix_real_of_not_isBipartite hnb
  · simp [hconn.finrank_ker_edgeIncMatrix_mulVecLin_of_not_isBipartite hnb, hcardE]
  · exact hconn.mulVec_surjective_edgeIncMatrix_of_not_isBipartite hnb
  · simpa using
      hconn.card_filter_eigenvalues₀_normLapMatrix_eq_two_of_not_isBipartite (by simp) hnb
  · rw [Matrix.rank_of_prod_fin (by decide) (G.edgeIncMatrix ℝ), hrank_edge]
  · rw [Matrix.finrank_ker_mulVecLin_of_prod_fin (by decide) (G.edgeIncMatrix ℝ), hrank_edge,
      Fintype.card_coe, hcardE]
  · exact (G.edgeIncMatrix ℝ).rank_horizReplicate_of_isEmpty (α := Fin 0)

/-- Concrete non-complete bipartite witness on `C₄ = cycleGraph 4`. -/
theorem incidenceRank_cycleGraph_four_witness :
    let G := cycleGraph 4
    let src : Fin 4 → Fin 4 := fun e ↦ e
    let tgt : Fin 4 → Fin 4 := fun e ↦ e + 1
    (orientedIncMatrix ℝ src tgt).rank = 3 ∧
      Module.finrank ℝ (LinearMap.ker (blockIncidenceLinearMap (R := ℝ) (H := ℝ) src tgt)) = 1 ∧
      (G.incMatrix ℝ).rank = 3 ∧ (G.edgeIncMatrix ℝ).rank = 3 ∧
      Module.finrank ℝ (LinearMap.ker (G.edgeIncMatrix ℝ).mulVecLin) = 1 ∧
      G.isHermitian_normLapMatrix.eigenvalues₀ = ![2, 1, 1, 0] ∧
      (∀ i : Fin (Fintype.card (Fin 4)),
        G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev i) =
          2 - G.isHermitian_normLapMatrix.eigenvalues₀ i) ∧
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = 2).card = 1 := by
  intro G src tgt
  have hconn : G.Connected := connected_cycleGraph_add_one (n := 3)
  have hbip : G.IsBipartite := IsBipartite.cycleGraph_of_even (by decide : Even 4)
  have hreg : G.IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 1)
  have hor := isGraphOrientation_cycleGraph_four
  have hcardE : G.edgeFinset.card = 4 := by decide
  have hmu : G.normAdjEigenvalue = ![1, 0, 0, -1] := by
    ext i; rw [G.normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg (by norm_num) i,
      eigenvalues₀_normAdjMatrix_cycleGraph_four]
  have hspec : G.isHermitian_normLapMatrix.eigenvalues₀ = ![2, 1, 1, 0] := by
    ext i; rw [eigenvalues₀_normLapMatrix_of_normAdj G i, hmu]
    fin_cases i
    · change 1 - (![1, 0, 0, -1] : Fin 4 → ℝ) 3 = 2; norm_num
    · change 1 - (![1, 0, 0, -1] : Fin 4 → ℝ) 2 = 1; norm_num
    · change 1 - (![1, 0, 0, -1] : Fin 4 → ℝ) 1 = 1; norm_num
    · change 1 - (![1, 0, 0, -1] : Fin 4 → ℝ) 0 = 0; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, hspec, ?_, ?_⟩
  · simpa using hor.rank_orientedIncMatrix_of_connected hconn
  · simpa using hor.finrank_ker_blockIncidenceLinearMap_of_connected hconn
  · simpa using hconn.rank_incMatrix_real_of_isBipartite hbip
  · simpa using hconn.rank_edgeIncMatrix_real_of_isBipartite hbip
  · simp [hconn.finrank_ker_edgeIncMatrix_mulVecLin_of_isBipartite hbip, hcardE]
  · exact (hconn.eigenvalues₀_normLapMatrix_symm_iff_isBipartite (by simp)).mpr hbip
  · simpa using hconn.card_filter_eigenvalues₀_normLapMatrix_eq_two_of_isBipartite (by simp) hbip

/-- Isolated-vertex sharpness witness for normalized Laplacian bipartite spectral symmetry: both
`K₁` and `K₂ ⊔ K₁` violate `λ_{n-1-i}(ℒ) = 2 - λ_i(ℒ)`. -/
theorem normLapMatrix_bipartite_symm_isolated_sharpness :
    let K1 : SimpleGraph (Fin 1) := ⊥
    let G : SimpleGraph (Fin 2 ⊕ Fin 1) :=
      (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))
    K1.Connected ∧ K1.IsBipartite ∧
      K1.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev 0) ≠
        2 - K1.isHermitian_normLapMatrix.eigenvalues₀ 0 ∧
      ∀ [DecidableRel G.Adj], G.IsBipartite ∧
        ∃ i : Fin (Fintype.card (Fin 2 ⊕ Fin 1)),
          G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev i) ≠
            2 - G.isHermitian_normLapMatrix.eigenvalues₀ i := by
  intro K1 G
  have hK1_conn : K1.Connected := ⟨fun u v ↦ by rw [Fin.eq_zero u, Fin.eq_zero v]⟩
  have hK1_0 : K1.isHermitian_normLapMatrix.eigenvalues₀ 0 = 0 := by
    simpa [K1] using K1.eigenvalues₀_normLapMatrix_last_eq_zero
  refine ⟨hK1_conn, IsBipartite.bot _, ?_, ?_⟩
  · rw [show (Fin.rev (0 : Fin (Fintype.card (Fin 1)))) = 0 from by ext; simp, hK1_0]; norm_num
  · intro _
    have hG_bip : G.IsBipartite := by
      refine ⟨Coloring.mk (fun x ↦ match x with | .inl a => a | .inr _ => 0) ?_⟩
      rintro (a | a) (b | b) hadj
      · exact fun h ↦ by fin_cases a <;> fin_cases b <;> simp_all [G]
      all_goals simp [G] at hadj
    have hrev1 : Fin.rev (⟨1, by simp⟩ : Fin (Fintype.card (Fin 2 ⊕ Fin 1))) = ⟨1, by simp⟩ := by
      ext; simp [Fin.rev]
    have hlam1 : G.isHermitian_normLapMatrix.eigenvalues₀ ⟨1, by simp⟩ = 0 := by
      rw [eigenvalues₀_normLapMatrix_of_normAdj G ⟨1, by simp⟩, hrev1,
        (normAdjEigenvalue_k2_disjoint_k1).1]; norm_num
    refine ⟨hG_bip, ⟨1, by simp⟩, ?_⟩
    rw [hrev1, hlam1]; norm_num

end Witnesses

end SimpleGraph
