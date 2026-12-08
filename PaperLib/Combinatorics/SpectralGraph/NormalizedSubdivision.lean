/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SpectralGraph.NormalizedContraction
public import PaperLib.Combinatorics.SpectralGraph.NormalizedSignlessLaplacian
public import PaperLib.Combinatorics.WeightedSpectrum.Multipartite

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.LinearAlgebra.Charpoly.Algebraic

/-!
# Normalized Spectra of Simple Contractions, Pendant Graphs, and 1-Subdivisions

Spectral contraction, auxiliary-graph, and `1`-subdivision tools for Fan Chung's normalized
Laplacian `SimpleGraph.normLapMatrix` (`ℒ(G)`) and normalized signless Laplacian
`SimpleGraph.normSignlessLapMatrix` (`Q̃(G)`): block Schur identity & root shifts (`Matrix`),
signless contraction interlacing & `2 - λ` reflection, Randi\'{c} bridges & auxiliary spectra
(`K_r`, `K_{p,q}`, $\widehat{K}_r$), map-indexed pendant attachment `SimpleGraph.attachPendantsBy`
(distinct from `SimpleGraph.attachPendants` in `PendantPruning`) & `pendantCompleteBipartite`,
`1`-subdivision spectra & isospectrality transfer, and concrete witnesses.

## Main declarations

- Matrix block Schur & shifts (`pow_card_mul_det_fromBlocks_scalar`, `charpoly_one_add`,
  `charpoly_one_sub`, `IsHermitian.multiset_ofFn_eigenvaluesInc_eq_roots_charpoly`,
  `IsHermitian.roots_charpoly_one_add`, `IsHermitian.roots_charpoly_one_sub`).
- Contractions & reflections (`dotProduct_normSignlessLapMatrix_mulVec_contractionPullbackLM`,
  `interlaces_normSignlessLapMatrix`, `spectralLe_normLapMatrix*`,
  `spectralLe_normSignlessLapMatrix*`, `roots_charpoly_normSignlessLapMatrix_eq_map_two_sub`).
- Randi\'{c} bridges & auxiliary spectra (`normLapMatrix_eq_one_sub_weightedAdjMatrix_randicWeight`,
  `normSignlessLapMatrix_eq_one_add_weightedAdjMatrix_randicWeight`, `charpoly_*_top`,
  `roots_*_top`, `charpoly_*_completeBipartiteFin`, `roots_*_completeBipartiteFin`,
  `charpoly_*_corona_top_bot`, `roots_*_corona_top_bot`).
- Pendants & `1`-subdivisions (`attachPendantsBy`, `pendantCompleteBipartite`,
  `charpoly_*_pendantCompleteBipartite`, `roots_*_pendantCompleteBipartite`,
  `degree_oneSubdivision_inl`/`inr`, `X_pow_card_mul_charpoly_weightedAdjMatrix_oneSubdivision`,
  `roots_charpoly_*_oneSubdivision*`, `charpoly_*_oneSubdivision_eq`, concrete witnesses).
-/

@[expose] public section

open Finset Matrix
open scoped Polynomial

namespace Matrix

/-! ### 1. Commutative Block Schur Identity and Shift-Polynomial Root Formulas -/

section BlockSchurAndShifts

/-- **Commutative block Schur identity for scalar diagonal blocks**: over any commutative ring `R`
without invertibility hypotheses on `s`,
`s ^ |V| * det [A, B; C, s • 1] = s ^ |W| * det (s • A - B * C)`. -/
theorem pow_card_mul_det_fromBlocks_scalar {V W R : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [CommRing R] (s : R)
    (A : Matrix V V R) (B : Matrix V W R) (C : Matrix W V R) :
    s ^ Fintype.card V * (Matrix.fromBlocks A B C (s • 1)).det =
      s ^ Fintype.card W * (s • A - B * C).det := by
  let L : Matrix (V ⊕ W) (V ⊕ W) R := Matrix.fromBlocks A B C (s • 1)
  let M : Matrix (V ⊕ W) (V ⊕ W) R := Matrix.fromBlocks (s • 1) 0 (-C) 1
  have hprod : L * M = Matrix.fromBlocks (s • A - B * C) B 0 (s • 1) := by
    simp only [L, M, Matrix.fromBlocks_multiply, Matrix.mul_zero, zero_add, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg, ← sub_eq_add_neg, sub_self]
  have hM : M.det = s ^ Fintype.card V := by simp [M]
  have hLM := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one,
    mul_one] at hLM
  exact (mul_comm _ _).trans (hLM.trans (mul_comm _ _))

/-- Characteristic polynomial of `1 + A` over any commutative ring `R`:
`(1 + A).charpoly = A.charpoly.comp (X - 1)`. -/
theorem charpoly_one_add {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) : (1 + A).charpoly = A.charpoly.comp (Polynomial.X - 1) := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - 1)
  have hφ : ∀ p : R[X], φ p = p.comp (Polynomial.X - 1) := fun _ ↦ rfl
  rw [← hφ, Matrix.charpoly, Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp [φ]; ring
  · simp [φ, hij]

/-- Characteristic polynomial of `1 - A` over any commutative ring `R`:
`(1 - A).charpoly = (-1) ^ |V| * A.charpoly.comp (1 - X)`. -/
theorem charpoly_one_sub {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) :
    (1 - A).charpoly = (-1 : R[X]) ^ Fintype.card V * A.charpoly.comp (1 - Polynomial.X) := by
  let ψ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (1 - Polynomial.X)
  have hψ : ∀ p : R[X], ψ p = p.comp (1 - Polynomial.X) := fun _ ↦ rfl
  have hmat : (1 - A).charmatrix = -(A.charmatrix.map ψ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [ψ]; ring
    · simp [ψ, hij]
  rw [Matrix.charpoly, hmat, Matrix.det_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← Matrix.charpoly, hψ]

private lemma multiset_ofFn_comp_rev {N : ℕ} (f : Fin N → ℝ) :
    (List.ofFn (fun i : Fin N ↦ f i.rev) : Multiset ℝ) = (List.ofFn f : Multiset ℝ) := by
  have hs : (Finset.univ.map Fin.revPerm.toEmbedding : Finset (Fin N)) = Finset.univ :=
    Finset.eq_univ_of_forall fun i ↦ Finset.mem_map.mpr ⟨i.rev, Finset.mem_univ _, Fin.rev_rev i⟩
  have hval : Multiset.map Fin.rev (Finset.univ : Finset (Fin N)).val =
      (Finset.univ : Finset (Fin N)).val := congrArg Finset.val hs
  have hl : (List.ofFn (fun i : Fin N ↦ f i.rev) : Multiset ℝ) =
      Multiset.map f (Multiset.map Fin.rev (Finset.univ : Finset (Fin N)).val) := by
    rw [Finset.val_univ_fin, Multiset.map_coe, Multiset.map_coe, List.map_map, List.ofFn_eq_map]
    rfl
  rw [hl, hval, Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map]

/-- The ascending eigenvalue multiset `(List.ofFn hA.eigenvaluesInc : Multiset ℝ)` of a real
Hermitian matrix `A` coincides with `A.charpoly.roots`. -/
theorem IsHermitian.multiset_ofFn_eigenvaluesInc_eq_roots_charpoly {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (List.ofFn hA.eigenvaluesInc : Multiset ℝ) = A.charpoly.roots := by
  have hroots : A.charpoly.roots = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map]; exact multiset_ofFn_comp_rev hA.eigenvalues₀

private lemma roots_charpoly_one_add_sub_aux {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (1 + A).charpoly.roots = A.charpoly.roots.map (1 + ·) ∧
      (1 - A).charpoly.roots = A.charpoly.roots.map (1 - ·) := by
  have h1 : (1 + A).charpoly = ((Finset.univ.val.map fun i : V ↦ 1 + hA.eigenvalues i).map
      fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [Matrix.charpoly_one_add, hA.charpoly_eq, Polynomial.prod_comp]
    change ∏ x : V, (Polynomial.X - Polynomial.C (hA.eigenvalues x : ℝ)).comp (Polynomial.X - 1) =
      ((Finset.univ.val.map fun i : V ↦ 1 + hA.eigenvalues i).map
        fun a ↦ Polynomial.X - Polynomial.C a).prod
    rw [Multiset.map_map]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      map_add, map_one]; ring
  have h2 : (1 - A).charpoly = ((Finset.univ.val.map fun i : V ↦ 1 - hA.eigenvalues i).map
      fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [Matrix.charpoly_one_sub, hA.charpoly_eq, Polynomial.prod_comp,
      show (-1 : ℝ[X]) ^ Fintype.card V = ∏ _i : V, (-1 : ℝ[X]) by simp, ← Finset.prod_mul_distrib]
    change ∏ x : V, (-1 : ℝ[X]) *
        (Polynomial.X - Polynomial.C (hA.eigenvalues x : ℝ)).comp (1 - Polynomial.X) =
      ((Finset.univ.val.map fun i : V ↦ 1 - hA.eigenvalues i).map
        fun a ↦ Polynomial.X - Polynomial.C a).prod
    rw [Multiset.map_map]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      map_sub, map_one]; ring
  refine ⟨?_, ?_⟩ <;> [rw [h1]; rw [h2]] <;>
    rw [Polynomial.roots_multiset_prod_X_sub_C, hA.roots_charpoly_eq_eigenvalues] <;>
    · simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.map_map]; rfl

/-- Adding the identity to a real Hermitian matrix shifts all characteristic roots by `1 + ·`. -/
theorem IsHermitian.roots_charpoly_one_add {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (1 + A).charpoly.roots = A.charpoly.roots.map (1 + ·) := (roots_charpoly_one_add_sub_aux hA).1

/-- Subtracting a real Hermitian matrix from the identity shifts all characteristic roots by
`1 - ·`. -/
theorem IsHermitian.roots_charpoly_one_sub {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (1 - A).charpoly.roots = A.charpoly.roots.map (1 - ·) := (roots_charpoly_one_add_sub_aux hA).2

end BlockSchurAndShifts

end Matrix

namespace SimpleGraph

/-! ### 2. Signless Contraction Interlacing and Spectral Preorder Corollaries -/

section SignlessContraction

variable {V : Type*}

private lemma contractionPullbackLM_add_of_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Setoid V) [Fintype (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (y : Quotient r → ℝ) {u v : V} (huv : G.Adj u v) :
    G.contractionPullbackLM r y u / Real.sqrt (G.degree u) +
      G.contractionPullbackLM r y v / Real.sqrt (G.degree v) =
      y (Quotient.mk r u) / Real.sqrt ((G.contractVertices r).degree (Quotient.mk r u)) +
        y (Quotient.mk r v) / Real.sqrt ((G.contractVertices r).degree (Quotient.mk r v)) := by
  rw [contractionPullbackLM_div_sqrt_degree G r y huv.degree_pos_left,
    contractionPullbackLM_div_sqrt_degree G r y huv.degree_pos_right]

/-- Unconditional quadratic-form identity: for a simple contraction,
`SimpleGraph.contractionPullbackLM` pulls back the normalized signless Laplacian quadratic form of
`G` to that of `G.contractVertices r`. -/
theorem IsSimpleContraction.dotProduct_normSignlessLapMatrix_mulVec_contractionPullbackLM
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : Setoid V}
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (y : Quotient r → ℝ) : dotProduct (G.contractionPullbackLM r y)
        (G.normSignlessLapMatrix *ᵥ G.contractionPullbackLM r y) =
      dotProduct y ((G.contractVertices r).normSignlessLapMatrix *ᵥ y) := by
  rw [G.dotProduct_normSignlessLapMatrix_mulVec_eq_sum_edgeFinset,
    (G.contractVertices r).dotProduct_normSignlessLapMatrix_mulVec_eq_sum_edgeFinset]
  refine Finset.sum_bij (fun e _ ↦ e.map (Quotient.mk r)) ?_ ?_ ?_ ?_
  · intro e he; rw [mem_edgeFinset] at he ⊢; exact hr.map_quotientMk_mem_edgeSet he
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_edgeFinset] at he₁ he₂; exact hr.map_quotientMk_injOn_edgeSet he₁ he₂ heq
  · intro e' he'; rw [mem_edgeFinset] at he'; induction e' using Sym2.ind with | _ q₁ q₂ =>
      obtain ⟨_, u, v, rfl, rfl, hadj⟩ := (G.contractVertices r).mem_edgeSet.mp he'
      exact ⟨s(u, v), G.mem_edgeFinset.mpr hadj, rfl⟩
  · intro e he; rw [mem_edgeFinset] at he; induction e using Sym2.ind with | _ u v =>
      simp only [Sym2.map_mk, Sym2.lift_mk]
      rw [contractionPullbackLM_add_of_adj G r y (G.mem_edgeSet.mp he)]

/-- **Normalized signless Laplacian contraction interlacing**: for any simple contraction `(G, r)`
of a finite simple graph without isolated vertices, the normalized signless Laplacian eigenvalues of
`G.contractVertices r` interlace those of `G`. -/
theorem IsSimpleContraction.interlaces_normSignlessLapMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : Setoid V}
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (hdeg : ∀ v, 0 < G.degree v) :
    Matrix.Interlaces (G.contractVertices r).isHermitian_normSignlessLapMatrix
      G.isHermitian_normSignlessLapMatrix :=
  hr.interlaces_of_dotProduct_eq (hr.degree_pos_contractVertices hdeg)
    (G.contractVertices r).isHermitian_normSignlessLapMatrix G.isHermitian_normSignlessLapMatrix
    hr.dotProduct_normSignlessLapMatrix_mulVec_contractionPullbackLM

/-- Lower spectral preorder bound `ℒ(G) ⪯_0 ℒ(G / r)` for any simple contraction of a graph
without isolated vertices. -/
theorem IsSimpleContraction.spectralLe_normLapMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : Setoid V}
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (hdeg : ∀ v, 0 < G.degree v) :
    Matrix.SpectralLe G.isHermitian_normLapMatrix
      (G.contractVertices r).isHermitian_normLapMatrix 0 :=
  ((Matrix.interlaces_iff_spectralLe _ _).mp (hr.interlaces_normLapMatrix hdeg)).1

/-- Shifted upper spectral preorder bound `ℒ(G / r) ⪯_{|V| - |V/r|} ℒ(G)` for any simple
contraction of a graph without isolated vertices. -/
theorem IsSimpleContraction.spectralLe_normLapMatrix_shift [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : Setoid V}
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (hdeg : ∀ v, 0 < G.degree v) :
    Matrix.SpectralLe (G.contractVertices r).isHermitian_normLapMatrix
      G.isHermitian_normLapMatrix (Fintype.card V - Fintype.card (Quotient r)) :=
  ((Matrix.interlaces_iff_spectralLe _ _).mp (hr.interlaces_normLapMatrix hdeg)).2

/-- Lower spectral preorder bound `Q̃(G) ⪯_0 Q̃(G / r)` for any simple contraction of a graph
without isolated vertices. -/
theorem IsSimpleContraction.spectralLe_normSignlessLapMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : Setoid V}
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (hdeg : ∀ v, 0 < G.degree v) :
    Matrix.SpectralLe G.isHermitian_normSignlessLapMatrix
      (G.contractVertices r).isHermitian_normSignlessLapMatrix 0 :=
  ((Matrix.interlaces_iff_spectralLe _ _).mp (hr.interlaces_normSignlessLapMatrix hdeg)).1

/-- Shifted upper spectral preorder bound `Q̃(G / r) ⪯_{|V| - |V/r|} Q̃(G)` for any simple
contraction of a graph without isolated vertices. -/
theorem IsSimpleContraction.spectralLe_normSignlessLapMatrix_shift [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : Setoid V}
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (hdeg : ∀ v, 0 < G.degree v) :
    Matrix.SpectralLe (G.contractVertices r).isHermitian_normSignlessLapMatrix
      G.isHermitian_normSignlessLapMatrix (Fintype.card V - Fintype.card (Quotient r)) :=
  ((Matrix.interlaces_iff_spectralLe _ _).mp (hr.interlaces_normSignlessLapMatrix hdeg)).2

/-- When every vertex of `G` has positive degree, the ascending eigenvalue multiset of
`G.normSignlessLapMatrix` equals that of `G.normLapMatrix` mapped under `λ ↦ 2 - λ`. -/
theorem multiset_eigenvaluesInc_normSignlessLapMatrix_eq_map_two_sub [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    (List.ofFn G.isHermitian_normSignlessLapMatrix.eigenvaluesInc : Multiset ℝ) =
      (List.ofFn G.isHermitian_normLapMatrix.eigenvaluesInc : Multiset ℝ).map (2 - ·) := by
  have heig : G.isHermitian_normSignlessLapMatrix.eigenvaluesInc =
      fun i ↦ 2 - G.isHermitian_normLapMatrix.eigenvaluesInc i.rev :=
    funext (G.eigenvaluesInc_normSignlessLapMatrix_eq_two_sub_rev hdeg)
  rw [heig, Multiset.map_coe, ← List.ofFn_comp']
  exact Matrix.multiset_ofFn_comp_rev (fun i ↦ 2 - G.isHermitian_normLapMatrix.eigenvaluesInc i)

/-- When every vertex of `G` has positive degree, the characteristic polynomial root multiset of
`G.normSignlessLapMatrix` equals `(G.normLapMatrix.charpoly.roots).map (2 - ·)`. -/
theorem roots_charpoly_normSignlessLapMatrix_eq_map_two_sub [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    G.normSignlessLapMatrix.charpoly.roots = G.normLapMatrix.charpoly.roots.map (2 - ·) := by
  rw [← G.isHermitian_normSignlessLapMatrix.multiset_ofFn_eigenvaluesInc_eq_roots_charpoly,
    ← G.isHermitian_normLapMatrix.multiset_ofFn_eigenvaluesInc_eq_roots_charpoly,
    G.multiset_eigenvaluesInc_normSignlessLapMatrix_eq_map_two_sub hdeg]

end SignlessContraction

/-! ### 3. Randić-Weight Bridges and Auxiliary Graph Spectra (`K_r`, `K_{p,q}`, $\widehat{K}_r$) -/

section RandicAndAuxiliary

private lemma isHermitian_weightedAdjMatrix_randicWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.degreeWeightedAdjMatrix randicWeight).IsHermitian :=
  G.isHermitian_weightedAdjMatrix randicWeight randicWeight_comm

private lemma roots_X_sub_C_pow_local (c : ℝ) (k : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ k).roots = Multiset.replicate k c := by
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma roots_mul_ne_zero {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).roots = p.roots + q.roots := Polynomial.roots_mul (mul_ne_zero hp hq)

private lemma poly_factor_mul (r₁ r₂ : ℝ) :
    (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) =
      Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X + Polynomial.C (r₁ * r₂) := by
  rw [map_add, map_mul]; ring

private lemma poly_quadratic_factor_add (a b : ℝ) (hb : 0 ≤ a ^ 2 - 4 * b) :
    Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b =
      (Polynomial.X - Polynomial.C ((a - Real.sqrt (a ^ 2 - 4 * b)) / 2)) *
        (Polynomial.X - Polynomial.C ((a + Real.sqrt (a ^ 2 - 4 * b)) / 2)) := by
  have hsq : Real.sqrt (a ^ 2 - 4 * b) ^ 2 = a ^ 2 - 4 * b := Real.sq_sqrt hb
  rw [poly_factor_mul, show (a - Real.sqrt (a ^ 2 - 4 * b)) / 2 +
      (a + Real.sqrt (a ^ 2 - 4 * b)) / 2 = a by ring,
    show (a - Real.sqrt (a ^ 2 - 4 * b)) / 2 * ((a + Real.sqrt (a ^ 2 - 4 * b)) / 2) = b by
      linarith [show (a - Real.sqrt (a ^ 2 - 4 * b)) * (a + Real.sqrt (a ^ 2 - 4 * b)) =
        a ^ 2 - Real.sqrt (a ^ 2 - 4 * b) ^ 2 by ring]]

private lemma poly_X_sq_sub_C_factor {c : ℝ} (hc : 0 ≤ c) :
    Polynomial.X ^ 2 - Polynomial.C c = (Polynomial.X - Polynomial.C (Real.sqrt c)) *
      (Polynomial.X - Polynomial.C (-Real.sqrt c)) := by
  rw [poly_factor_mul, add_neg_cancel, map_zero, zero_mul, sub_zero, mul_neg,
    Real.mul_self_sqrt hc, map_neg, sub_eq_add_neg]

private lemma charpoly_submatrix_equiv {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (M : Matrix n n R) (e : m ≃ n) :
    M.charpoly = (M.submatrix e e).charpoly := by
  have hre : Matrix.reindex e.symm e.symm M = M.submatrix e e := by
    ext i j; simp [Matrix.reindex_apply]
  rw [← hre, Matrix.charpoly_reindex]

/-- When every vertex of `G` has positive degree, `ℒ(G) = 1 - weightedAdjMatrix randicWeight`. -/
theorem normLapMatrix_eq_one_sub_weightedAdjMatrix_randicWeight {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    G.normLapMatrix = (1 : Matrix V V ℝ) - G.degreeWeightedAdjMatrix randicWeight := by
  ext u v; rw [Matrix.sub_apply, degreeWeightedAdjMatrix_apply]; by_cases huv : u = v
  · subst huv; rw [G.normLapMatrix_apply_self_of_degree_pos (hdeg u)]; simp
  · by_cases hadj : G.Adj u v
    · rw [G.normLapMatrix_apply_of_adj hadj]
      simp [Matrix.one_apply_ne huv, hadj, randicWeight_def, one_div]
    · rw [G.normLapMatrix_apply_of_ne_not_adj huv hadj]; simp [Matrix.one_apply_ne huv, hadj]

/-- When every vertex of `G` has positive degree, `Q̃(G) = 1 + weightedAdjMatrix randicWeight`. -/
theorem normSignlessLapMatrix_eq_one_add_weightedAdjMatrix_randicWeight {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    G.normSignlessLapMatrix = (1 : Matrix V V ℝ) + G.degreeWeightedAdjMatrix randicWeight := by
  rw [G.normSignlessLapMatrix_eq_two_smul_one_sub_normLapMatrix hdeg,
    G.normLapMatrix_eq_one_sub_weightedAdjMatrix_randicWeight hdeg]
  ext u v; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma degree_pos_top {r : ℕ} (hr : 2 ≤ r) (v : Fin r) :
    0 < (⊤ : SimpleGraph (Fin r)).degree v := by
  have hdeg : (⊤ : SimpleGraph (Fin r)).degree v = r - 1 := by
    simpa only [Fintype.card_fin] using (IsRegularOfDegree.top (V := Fin r)).degree_eq v
  rw [hdeg]; omega

/-- For `2 ≤ r`, the normalized Laplacian characteristic polynomial of the complete graph `K_r`
equals `X * (X - C (1 + 1 / (r - 1))) ^ (r - 1)`. -/
theorem charpoly_normLapMatrix_top {r : ℕ} (hr : 2 ≤ r) :
    (⊤ : SimpleGraph (Fin r)).normLapMatrix.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (1 + 1 / ((r : ℝ) - 1))) ^ (r - 1) := by
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr]
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hval : randicWeight ((r - 1 : ℕ) : ℝ) ((r - 1 : ℕ) : ℝ) = 1 / ((r : ℝ) - 1) := by
    rw [hcast, randicWeight_self hrm1.le]
  have hsign : (-1 : ℝ[X]) ^ r = (-1 : ℝ[X]) * (-1) ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by omega]; rw [pow_add, pow_one]
  rw [normLapMatrix_eq_one_sub_weightedAdjMatrix_randicWeight _ (degree_pos_top hr),
    Matrix.charpoly_one_sub, charpoly_weightedAdjMatrix_top (by omega : 1 ≤ r) randicWeight,
    Fintype.card_fin, hval, hcast, mul_one_div_cancel hrm1.ne', map_one, hsign, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.C_comp, Polynomial.one_comp, mul_assoc]
  have hpow : (-1 : ℝ[X]) ^ (r - 1) * (1 - Polynomial.X + Polynomial.C (1 / ((r : ℝ) - 1))) ^
      (r - 1) = (Polynomial.X - Polynomial.C (1 + 1 / ((r : ℝ) - 1))) ^ (r - 1) := by
    rw [← mul_pow]; congr 1; simp only [map_add, map_one]; ring
  linear_combination (norm := ring) (-1 * (1 - Polynomial.X - 1)) * hpow

/-- For `2 ≤ r`, the normalized Laplacian eigenvalues of `K_r` are `0` (multiplicity `1`) and
`1 + 1 / (r - 1)` (multiplicity `r - 1`). -/
theorem roots_charpoly_normLapMatrix_top {r : ℕ} (hr : 2 ≤ r) :
    (⊤ : SimpleGraph (Fin r)).normLapMatrix.charpoly.roots =
      {(0 : ℝ)} + Multiset.replicate (r - 1) (1 + 1 / ((r : ℝ) - 1)) := by
  rw [charpoly_normLapMatrix_top hr, roots_mul_ne_zero Polynomial.X_ne_zero
    ((Polynomial.monic_X_sub_C _).pow _).ne_zero, Polynomial.roots_X, roots_X_sub_C_pow_local]

/-- For `2 ≤ r`, the normalized signless Laplacian characteristic polynomial of `K_r` equals
`(X - C 2) * (X - C (1 - 1 / (r - 1))) ^ (r - 1)`. -/
theorem charpoly_normSignlessLapMatrix_top {r : ℕ} (hr : 2 ≤ r) :
    (⊤ : SimpleGraph (Fin r)).normSignlessLapMatrix.charpoly = (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X - Polynomial.C (1 - 1 / ((r : ℝ) - 1))) ^ (r - 1) := by
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr]
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hval : randicWeight ((r - 1 : ℕ) : ℝ) ((r - 1 : ℕ) : ℝ) = 1 / ((r : ℝ) - 1) := by
    rw [hcast, randicWeight_self hrm1.le]
  rw [normSignlessLapMatrix_eq_one_add_weightedAdjMatrix_randicWeight _ (degree_pos_top hr),
    Matrix.charpoly_one_add, charpoly_weightedAdjMatrix_top (by omega : 1 ≤ r) randicWeight,
    hval, hcast, mul_one_div_cancel hrm1.ne', map_one, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.one_comp, show (Polynomial.X - 1 - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 2 by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring]
  congr 1; simp only [map_sub, map_one]; congr 1; ring

/-- For `2 ≤ r`, the normalized signless Laplacian eigenvalues of `K_r` are `2` (multiplicity `1`)
and `1 - 1 / (r - 1)` (multiplicity `r - 1`). -/
theorem roots_charpoly_normSignlessLapMatrix_top {r : ℕ} (hr : 2 ≤ r) :
    (⊤ : SimpleGraph (Fin r)).normSignlessLapMatrix.charpoly.roots =
      {(2 : ℝ)} + Multiset.replicate (r - 1) (1 - 1 / ((r : ℝ) - 1)) := by
  rw [charpoly_normSignlessLapMatrix_top hr, roots_mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    ((Polynomial.monic_X_sub_C _).pow _).ne_zero, Polynomial.roots_X_sub_C,
    roots_X_sub_C_pow_local]

private lemma degree_pos_completeBipartiteFin {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (v : Σ i : Fin 2, Fin (![p, q] i)) : 0 < (completeMultipartiteGraphFin ![p, q]).degree v := by
  rw [degree_completeMultipartiteGraphFin, Fin.sum_univ_two]; rcases v with ⟨i, _⟩
  fin_cases i <;> dsimp <;> omega

private lemma isBipartite_completeBipartiteFin (p q : ℕ) :
    (completeMultipartiteGraphFin ![p, q]).IsBipartite := ⟨Coloring.mk (fun v ↦ v.1) (fun h ↦ h)⟩

private lemma charpoly_weightedAdjMatrix_completeBipartite_randic {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) :
    ((completeMultipartiteGraphFin ![p, q]).degreeWeightedAdjMatrix randicWeight).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 1) * Polynomial.X ^ (p + q - 2) := by
  rw [charpoly_weightedAdjMatrix_completeBipartiteFin hp hq randicWeight randicWeight_comm,
    show Real.sqrt ((p : ℝ) * (q : ℝ)) * randicWeight (q : ℝ) (p : ℝ) = 1 by
      rw [randicWeight_def, mul_comm (q : ℝ) (p : ℝ), mul_one_div_cancel (Real.sqrt_pos.mpr
        (mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq))).ne'], map_one]

/-- For `1 ≤ p` and `1 ≤ q`, the normalized Laplacian characteristic polynomial of `K_{p,q}`
equals `X * (X - C 2) * (X - 1) ^ (p + q - 2)`. -/
theorem charpoly_normLapMatrix_completeBipartiteFin {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (completeMultipartiteGraphFin ![p, q]).normLapMatrix.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ (p + q - 2) := by
  have hsign : (-1 : ℝ[X]) ^ (p + q) = (-1 : ℝ[X]) * (-1) * (-1) ^ (p + q - 2) := by
    conv_lhs => rw [show p + q = 1 + 1 + (p + q - 2) by omega]; rw [pow_add, pow_add, pow_one]
  rw [normLapMatrix_eq_one_sub_weightedAdjMatrix_randicWeight _
      (degree_pos_completeBipartiteFin hp hq), Matrix.charpoly_one_sub,
    charpoly_weightedAdjMatrix_completeBipartite_randic hp hq,
    show Fintype.card (Σ i : Fin 2, Fin (![p, q] i)) = p + q by simp [Fin.sum_univ_two],
    hsign, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
  have hpow : (-1 : ℝ[X]) ^ (p + q - 2) * (1 - Polynomial.X) ^ (p + q - 2) =
      (Polynomial.X - 1) ^ (p + q - 2) := by rw [← mul_pow]; congr 1; ring
  have h2 : (-1 : ℝ[X]) * (1 - Polynomial.X + 1) = Polynomial.X - Polynomial.C 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
  linear_combination (norm := ring) (-1 * (1 - Polynomial.X - 1)) * (hpow * ((-1 : ℝ[X]) *
    (1 - Polynomial.X + 1))) + (-1 * (1 - Polynomial.X - 1)) * (Polynomial.X - 1) ^ (p + q - 2) *
    h2

/-- For `1 ≤ p` and `1 ≤ q`, the normalized Laplacian eigenvalues of `K_{p,q}` are `0`, `2`
(each of multiplicity `1`) and `1` (multiplicity `p + q - 2`). -/
theorem roots_charpoly_normLapMatrix_completeBipartiteFin {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (completeMultipartiteGraphFin ![p, q]).normLapMatrix.charpoly.roots =
      {(0 : ℝ), 2} + Multiset.replicate (p + q - 2) 1 := by
  rw [charpoly_normLapMatrix_completeBipartiteFin hp hq,
    show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
    roots_mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _))
      ((Polynomial.monic_X_sub_C (1 : ℝ)).pow _).ne_zero,
    roots_mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _),
    Polynomial.roots_X, Polynomial.roots_X_sub_C, roots_X_sub_C_pow_local]; rfl

/-- For `1 ≤ p` and `1 ≤ q`, the normalized signless Laplacian characteristic polynomial of
`K_{p,q}` equals `X * (X - C 2) * (X - 1) ^ (p + q - 2)`. -/
theorem charpoly_normSignlessLapMatrix_completeBipartiteFin {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (completeMultipartiteGraphFin ![p, q]).normSignlessLapMatrix.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ (p + q - 2) := by
  rw [(isBipartite_completeBipartiteFin p q).charpoly_normSignlessLapMatrix_eq,
    charpoly_normLapMatrix_completeBipartiteFin hp hq]

/-- For `1 ≤ p` and `1 ≤ q`, the normalized signless Laplacian eigenvalues of `K_{p,q}` are `0`,
`2` (each of multiplicity `1`) and `1` (multiplicity `p + q - 2`). -/
theorem roots_charpoly_normSignlessLapMatrix_completeBipartiteFin {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) : (completeMultipartiteGraphFin ![p, q]).normSignlessLapMatrix.charpoly.roots =
      {(0 : ℝ), 2} + Multiset.replicate (p + q - 2) 1 := by
  rw [charpoly_normSignlessLapMatrix_completeBipartiteFin hp hq,
    ← charpoly_normLapMatrix_completeBipartiteFin hp hq,
    roots_charpoly_normLapMatrix_completeBipartiteFin hp hq]

/-- Every base vertex `Sum.inl i` of the pendant corona
`(⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)` has degree `r`. -/
theorem degree_corona_top_bot_inl {r : ℕ} (i : Fin r) :
    ((⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)).degree (Sum.inl i) = r := by
  classical
  let s₁ : Finset (Fin r ⊕ (Fin r × Unit)) :=
    (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩
  let s₂ : Finset (Fin r ⊕ (Fin r × Unit)) := {Sum.inr (i, ())}
  have hnf : ((⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)).neighborFinset
      (Sum.inl i) = s₁ ∪ s₂ := by ext (j | ⟨j, ⟨⟩⟩) <;> simp [s₁, s₂, mem_neighborFinset, eq_comm]
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [s₁, Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁
    obtain ⟨_, _, rfl⟩ := hx₁; simp only [s₂, Finset.mem_singleton] at hx₂; cases hx₂
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton]; have hi := i.isLt; omega

/-- Every pendant vertex `Sum.inr p` of the pendant corona
`(⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)` has degree `1`. -/
theorem degree_corona_top_bot_inr {r : ℕ} (p : Fin r × Unit) :
    ((⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)).degree (Sum.inr p) = 1 := by
  classical
  have hnf : ((⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)).neighborFinset
      (Sum.inr p) = {Sum.inl p.1} := by ext (j | ⟨j, ⟨⟩⟩) <;> simp [mem_neighborFinset, eq_comm]
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

private lemma degree_pos_corona_top_bot {r : ℕ} (hr : 1 ≤ r) (v : Fin r ⊕ (Fin r × Unit)) :
    0 < ((⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)).degree v := by
  rcases v with i | p <;> [exact hr.trans_eq (degree_corona_top_bot_inl i).symm;
    exact Nat.one_pos.trans_eq (degree_corona_top_bot_inr p).symm]

/-- Characteristic polynomial of the Randi\'{c}-weighted adjacency matrix of the pendant corona
`(⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)` for `2 ≤ r`. -/
theorem charpoly_weightedAdjMatrix_corona_top_bot {r : ℕ} (hr : 2 ≤ r) :
    (((⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)).degreeWeightedAdjMatrix
        randicWeight).charpoly = (Polynomial.X - 1) * (Polynomial.X + Polynomial.C (1 / (r : ℝ))) *
        (Polynomial.X ^ 2 + Polynomial.C (1 / (r : ℝ)) * Polynomial.X -
          Polynomial.C (1 / (r : ℝ))) ^ (r - 1) := by
  let G := (⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)
  let A_R := G.degreeWeightedAdjMatrix randicWeight
  let e : (Fin r ⊕ Fin r) ≃ (Fin r ⊕ (Fin r × Unit)) :=
    (Equiv.refl (Fin r)).sumCongr (Equiv.prodPUnit (Fin r)).symm
  have hre : A_R.charpoly = (A_R.submatrix e e).charpoly := charpoly_submatrix_equiv A_R e
  let M₁ : Matrix (Fin r) (Fin r) ℝ[X] := (Polynomial.X : ℝ[X]) •
    (1 : Matrix (Fin r) (Fin r) ℝ[X]) -
      (((1 / (r : ℝ)) • Matrix.onesSubOne (Fin r) ℝ)).map Polynomial.C
  let B₁ : Matrix (Fin r) (Fin r) ℝ[X] :=
    -(((1 / Real.sqrt r) • (1 : Matrix (Fin r) (Fin r) ℝ)).map Polynomial.C)
  have hcm : (A_R.submatrix e e).charmatrix =
      Matrix.fromBlocks M₁ B₁ B₁ ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin r) (Fin r) ℝ[X])) := by
    refine Matrix.ext fun x y ↦ ?_; rcases x with i | i <;> rcases y with j | j
    · by_cases hij : i = j
      · subst hij; simp [M₁, A_R, G, e]
      · simp [M₁, A_R, G, e, hij, degree_corona_top_bot_inl, randicWeight_self, Nat.cast_nonneg]
    · by_cases hij : i = j
      · subst hij; simp [B₁, A_R, G, e, degree_corona_top_bot_inl, degree_corona_top_bot_inr,
          randicWeight_def]
      · simp [B₁, A_R, G, e, hij]
    · by_cases hij : i = j
      · subst hij; simp [B₁, A_R, G, e, degree_corona_top_bot_inl, degree_corona_top_bot_inr,
          randicWeight_def]
      · simp [B₁, A_R, G, e, hij]
    · by_cases hij : i = j <;> simp [A_R, G, e, hij]
  have hschur := Matrix.pow_card_mul_det_fromBlocks_scalar (Polynomial.X : ℝ[X]) M₁ B₁ B₁
  rw [← hcm, ← Matrix.charpoly, ← hre] at hschur
  let d : ℝ[X] :=
    Polynomial.X ^ 2 + Polynomial.C (1 / (r : ℝ)) * Polynomial.X - Polynomial.C (1 / (r : ℝ))
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hrpos.le
  have hBB₁ : B₁ * B₁ = Matrix.diagonal (fun _ : Fin r ↦ Polynomial.C (1 / (r : ℝ))) := by
    refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply]; by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i]
      · simp only [B₁, Matrix.neg_apply, neg_mul_neg, Matrix.map_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.diagonal_apply_eq, ← map_mul,
          one_div_mul_one_div, hsq]
      · intro k _ hk; simp [B₁, hk.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · rw [Matrix.diagonal_apply_ne _ hij]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : i = k
      · subst hk; simp [B₁, Matrix.one_apply_ne hij]
      · simp [B₁, hk]
  have hmat : (Polynomial.X : ℝ[X]) • M₁ - B₁ * B₁ = Matrix.diagonal (fun _ : Fin r ↦ d) -
        Matrix.vecMulVec (fun _ ↦ Polynomial.C (1 / (r : ℝ)) * Polynomial.X) (fun _ ↦ 1) := by
    rw [hBB₁]; refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, M₁, Matrix.map_apply,
        Matrix.onesSubOne_apply, ↓reduceIte, Matrix.one_apply_eq, mul_zero, map_zero, sub_zero,
        mul_one, Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply, d]; ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, M₁, Matrix.map_apply,
        Matrix.onesSubOne_apply, hij, ↓reduceIte, Matrix.one_apply_ne hij, mul_one, zero_sub,
        Matrix.diagonal_apply_ne _ hij, Matrix.vecMulVec_apply, sub_zero]; ring
  have hdet : ((Polynomial.X : ℝ[X]) • M₁ - B₁ * B₁).det = d ^ (r - 1) * (d - Polynomial.X) := by
    rw [hmat, Matrix.det_diagonal_sub_vecMulVec]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.sum_const, nsmul_eq_mul]
    have hdr : d ^ r = d * d ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by omega]; rw [pow_add, pow_one]
    rw [hdr, show ((r : ℕ) : ℝ[X]) = Polynomial.C (r : ℝ) by simp, ← mul_assoc, ← mul_assoc,
      ← map_mul, mul_one_div_cancel hrpos.ne', map_one, one_mul]; ring
  have hfac : d - Polynomial.X =
      (Polynomial.X - 1) * (Polynomial.X + Polynomial.C (1 / (r : ℝ))) := by dsimp [d]; ring
  rw [hdet, hfac, Fintype.card_fin] at hschur
  exact mul_left_cancel₀ (pow_ne_zero r Polynomial.X_ne_zero) (by rw [hschur]; ring)

private lemma roots_charpoly_corona_aux {r : ℕ} (hr : 2 ≤ r) :
    (Polynomial.X ^ 2 - Polynomial.C ((2 * (r : ℝ) + 1) / r) * Polynomial.X + 1 : ℝ[X]) =
      (Polynomial.X - Polynomial.C ((2 * (r : ℝ) + 1 - Real.sqrt (4 * r + 1)) / (2 * r))) *
        (Polynomial.X - Polynomial.C ((2 * (r : ℝ) + 1 + Real.sqrt (4 * r + 1)) / (2 * r))) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdisc : 0 ≤ (((2 * (r : ℝ) + 1) / r) ^ 2 - 4 * 1) := by
    rw [show (((2 * (r : ℝ) + 1) / r) ^ 2 - 4 * 1) = (4 * (r : ℝ) + 1) / r ^ 2 by
      field_simp [hrpos.ne']; ring]; positivity
  rw [show (1 : ℝ[X]) = Polynomial.C 1 by simp,
    poly_quadratic_factor_add ((2 * (r : ℝ) + 1) / r) 1 hdisc,
    show (((2 * (r : ℝ) + 1) / r) ^ 2 - 4 * 1) = (4 * (r : ℝ) + 1) / r ^ 2 by
      field_simp [hrpos.ne']; ring, Real.sqrt_div (by positivity), Real.sqrt_sq hrpos.le]
  congr 2 <;> congr 1 <;> [field_simp [hrpos.ne']; field_simp [hrpos.ne']]

/-- For `2 ≤ r`, the normalized Laplacian characteristic polynomial of the pendant corona
`(⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)` equals
`X * (X - C ((r + 1) / r)) * (X ^ 2 - C ((2 * r + 1) / r) * X + 1) ^ (r - 1)`. -/
theorem charpoly_normLapMatrix_corona_top_bot {r : ℕ} (hr : 2 ≤ r) :
    ((⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)).normLapMatrix.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (((r : ℝ) + 1) / r)) *
        (Polynomial.X ^ 2 - Polynomial.C ((2 * (r : ℝ) + 1) / r) * Polynomial.X + 1) ^
          (r - 1) := by
  have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [normLapMatrix_eq_one_sub_weightedAdjMatrix_randicWeight _
      (degree_pos_corona_top_bot (by omega)), Matrix.charpoly_one_sub,
    charpoly_weightedAdjMatrix_corona_top_bot hr, show Fintype.card (Fin r ⊕ (Fin r × Unit)) =
      2 * r by simp; ring, pow_mul, neg_one_sq, one_pow, one_mul,
    Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.add_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp,
    show ((r : ℝ) + 1) / r = 1 + 1 / (r : ℝ) by field_simp [hrpos],
    show (2 * (r : ℝ) + 1) / r = (1 + 1) + 1 / (r : ℝ) by field_simp [hrpos]; ring]
  simp only [map_add, map_one]; ring

/-- For `2 ≤ r`, the normalized Laplacian eigenvalues of
`(⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)` are `0` and `(r + 1) / r` with
multiplicity `1`, and `(2 * r + 1 ± √(4 * r + 1)) / (2 * r)` each with multiplicity `r - 1`. -/
theorem roots_charpoly_normLapMatrix_corona_top_bot {r : ℕ} (hr : 2 ≤ r) :
    ((⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)).normLapMatrix.charpoly.roots =
      {(0 : ℝ), ((r : ℝ) + 1) / r} +
        Multiset.replicate (r - 1) ((2 * (r : ℝ) + 1 - Real.sqrt (4 * r + 1)) / (2 * r)) +
        Multiset.replicate (r - 1) ((2 * (r : ℝ) + 1 + Real.sqrt (4 * r + 1)) / (2 * r)) := by
  rw [charpoly_normLapMatrix_corona_top_bot hr, roots_charpoly_corona_aux hr, mul_pow,
    roots_mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _))
      (mul_ne_zero ((Polynomial.monic_X_sub_C _).pow _).ne_zero
        ((Polynomial.monic_X_sub_C _).pow _).ne_zero),
    roots_mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _),
    roots_mul_ne_zero ((Polynomial.monic_X_sub_C _).pow _).ne_zero
      ((Polynomial.monic_X_sub_C _).pow _).ne_zero,
    Polynomial.roots_X, Polynomial.roots_X_sub_C, roots_X_sub_C_pow_local,
    roots_X_sub_C_pow_local, ← add_assoc]; rfl

/-- For `2 ≤ r`, the normalized signless Laplacian characteristic polynomial of
`(⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)` equals
`(X - C 2) * (X - C ((r - 1) / r)) *`
`(X ^ 2 - C ((2 * r - 1) / r) * X + C ((r - 2) / r)) ^ (r - 1)`. -/
theorem charpoly_normSignlessLapMatrix_corona_top_bot {r : ℕ} (hr : 2 ≤ r) :
    ((⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)).normSignlessLapMatrix.charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (((r : ℝ) - 1) / r)) *
        (Polynomial.X ^ 2 - Polynomial.C ((2 * (r : ℝ) - 1) / r) * Polynomial.X +
          Polynomial.C (((r : ℝ) - 2) / r)) ^ (r - 1) := by
  have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [normSignlessLapMatrix_eq_one_add_weightedAdjMatrix_randicWeight _
      (degree_pos_corona_top_bot (by omega)), Matrix.charpoly_one_add,
    charpoly_weightedAdjMatrix_corona_top_bot hr, Polynomial.mul_comp, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.sub_comp,
    Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.C_comp, Polynomial.one_comp,
    show ((r : ℝ) - 1) / r = 1 - 1 / (r : ℝ) by field_simp [hrpos],
    show (2 * (r : ℝ) - 1) / r = (1 + 1) - 1 / (r : ℝ) by field_simp [hrpos]; ring,
    show ((r : ℝ) - 2) / r = 1 - 1 / (r : ℝ) - 1 / (r : ℝ) by field_simp [hrpos]; ring,
    show (2 : ℝ) = 1 + 1 by norm_num]
  simp only [map_sub, map_add, map_one]; ring

/-- For `2 ≤ r`, the normalized signless Laplacian eigenvalues of
`(⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)` are `2` and `(r - 1) / r` with
multiplicity `1`, and `(2 * r - 1 ± √(4 * r + 1)) / (2 * r)` each with multiplicity `r - 1`. -/
theorem roots_charpoly_normSignlessLapMatrix_corona_top_bot {r : ℕ} (hr : 2 ≤ r) :
    ((⊤ : SimpleGraph (Fin r)).corona
        (⊥ : SimpleGraph Unit)).normSignlessLapMatrix.charpoly.roots =
      {(2 : ℝ), ((r : ℝ) - 1) / r} +
        Multiset.replicate (r - 1) ((2 * (r : ℝ) - 1 - Real.sqrt (4 * r + 1)) / (2 * r)) +
        Multiset.replicate (r - 1) ((2 * (r : ℝ) - 1 + Real.sqrt (4 * r + 1)) / (2 * r)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [roots_charpoly_normSignlessLapMatrix_eq_map_two_sub _
      (degree_pos_corona_top_bot (by omega : 1 ≤ r)),
    roots_charpoly_normLapMatrix_corona_top_bot hr,
    show ({(0 : ℝ), ((r : ℝ) + 1) / r} : Multiset ℝ) = {0} + {((r : ℝ) + 1) / r} from rfl,
    show ({(2 : ℝ), ((r : ℝ) - 1) / r} : Multiset ℝ) = {2} + {((r : ℝ) - 1) / r} from rfl]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate, sub_zero,
    show 2 - (((r : ℝ) + 1) / r) = ((r : ℝ) - 1) / r by field_simp [hrpos.ne']; ring,
    show 2 - ((2 * (r : ℝ) + 1 - Real.sqrt (4 * r + 1)) / (2 * r)) =
      (2 * (r : ℝ) - 1 + Real.sqrt (4 * r + 1)) / (2 * r) by field_simp [hrpos.ne']; ring,
    show 2 - ((2 * (r : ℝ) + 1 + Real.sqrt (4 * r + 1)) / (2 * r)) =
      (2 * (r : ℝ) - 1 - Real.sqrt (4 * r + 1)) / (2 * r) by field_simp [hrpos.ne']; ring]
  abel

end RandicAndAuxiliary

/-! ### 4. Map-Indexed Pendant Attachment and Partial Pendant Complete Bipartite Graphs -/

section PendantAttachment

variable {V P : Type*}

/-- Attach a set of degree-`1` pendant vertices `P` to a base graph `G` on `V` along an attachment
map `f : P → V`: each `i : P` is joined exclusively to `Sum.inl (f i)`. -/
def attachPendantsBy (G : SimpleGraph V) (f : P → V) : SimpleGraph (V ⊕ P) where
  Adj | .inl u, .inl v => G.Adj u v | .inl u, .inr i => u = f i
      | .inr i, .inl u => f i = u | .inr _, .inr _ => False
  symm.symm | .inl _, .inl _ => G.adj_symm | .inl _, .inr _ => Eq.symm
            | .inr _, .inl _ => Eq.symm | .inr _, .inr _ => id
  loopless.irrefl | .inl u => G.loopless.irrefl u | .inr _ => id

/-- Definitional expansion of `SimpleGraph.attachPendantsBy`. -/
theorem attachPendantsBy_def (G : SimpleGraph V) (f : P → V) :
    (G.attachPendantsBy f).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v | .inl u, .inr i => u = f i
      | .inr i, .inl u => f i = u | .inr _, .inr _ => False := rfl

@[simp, grind =] theorem attachPendantsBy_adj_inl_inl {G : SimpleGraph V} {f : P → V} {u v : V} :
    (G.attachPendantsBy f).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =] theorem attachPendantsBy_adj_inl_inr {G : SimpleGraph V} {f : P → V} {u : V}
    {i : P} : (G.attachPendantsBy f).Adj (Sum.inl u) (Sum.inr i) ↔ u = f i := Iff.rfl

@[simp, grind =] theorem attachPendantsBy_adj_inr_inl {G : SimpleGraph V} {f : P → V} {i : P}
    {u : V} : (G.attachPendantsBy f).Adj (Sum.inr i) (Sum.inl u) ↔ f i = u := Iff.rfl

@[simp] theorem attachPendantsBy_adj_inr_inr {G : SimpleGraph V} {f : P → V} {i j : P} :
    ¬ (G.attachPendantsBy f).Adj (Sum.inr i) (Sum.inr j) := id

/-- Decidable adjacency instance for `SimpleGraph.attachPendantsBy`. -/
instance instDecidableRelAttachPendantsByAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : P → V) : DecidableRel (G.attachPendantsBy f).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v | .inl u, .inr i => ‹DecidableEq V› u (f i)
  | .inr i, .inl u => ‹DecidableEq V› (f i) u | .inr _, .inr _ => isFalse id

/-- Every attached vertex `Sum.inr i` in `G.attachPendantsBy f` has degree `1`. -/
theorem degree_attachPendantsBy_inr [Fintype V] [Fintype P] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : P → V) (i : P) :
    (G.attachPendantsBy f).degree (Sum.inr i) = 1 := by
  classical
  have hnf : (G.attachPendantsBy f).neighborFinset (Sum.inr i) = {Sum.inl (f i)} := by
    ext (u | j) <;> simp [mem_neighborFinset, eq_comm]
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

/-- Every base vertex `Sum.inl v` in `G.attachPendantsBy f` has degree
`G.degree v + #{i : P | f i = v}`. -/
theorem degree_attachPendantsBy_inl [Fintype V] [Fintype P] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : P → V) (v : V) :
    (G.attachPendantsBy f).degree (Sum.inl v) = G.degree v + #{i : P | f i = v} := by
  classical
  let s₁ : Finset (V ⊕ P) := (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩
  let s₂ : Finset (V ⊕ P) :=
    (Finset.univ.filter fun i : P ↦ f i = v).map ⟨Sum.inr, Sum.inr_injective⟩
  have hnf : (G.attachPendantsBy f).neighborFinset (Sum.inl v) = s₁ ∪ s₂ := by
    ext (u | j) <;> simp [s₁, s₂, mem_neighborFinset, eq_comm]
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [s₁, Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁
    simp only [s₂, Finset.mem_map, Function.Embedding.coeFn_mk] at hx₂
    obtain ⟨_, _, rfl⟩ := hx₁; obtain ⟨_, _, h⟩ := hx₂; cases h
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_map, card_neighborFinset_eq_degree]

/-- Attaching `P` pendants increases the edge count by `Fintype.card P`. -/
theorem card_edgeFinset_attachPendantsBy [Fintype V] [Fintype P] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : P → V) :
    #(G.attachPendantsBy f).edgeFinset = #G.edgeFinset + Fintype.card P := by
  classical
  have hhand := (G.attachPendantsBy f).sum_degrees_eq_twice_card_edges
  have hhandG := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hhand
  simp_rw [degree_attachPendantsBy_inl, degree_attachPendantsBy_inr] at hhand
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hhand
  have hfib : ∑ v : V, #{i : P | f i = v} = Fintype.card P := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp
  rw [hfib, hhandG] at hhand; omega

/-- Attaching pendants preserves connectedness. -/
protected theorem Connected.attachPendantsBy {G : SimpleGraph V} (hG : G.Connected) (f : P → V) :
    (G.attachPendantsBy f).Connected := by
  have hne : Nonempty (V ⊕ P) := ⟨Sum.inl hG.nonempty.some⟩
  have hbase : ∀ u v : V, (G.attachPendantsBy f).Reachable (Sum.inl u) (Sum.inl v) :=
    fun u v ↦ (hG u v).map ⟨Sum.inl, id⟩
  refine ⟨fun x y ↦ ?_⟩; rcases x with u | i <;> rcases y with v | j
  · exact hbase u v
  · exact (hbase u (f j)).trans (Adj.reachable rfl)
  · exact (Adj.reachable rfl).trans (hbase (f i) v)
  · exact ((Adj.reachable rfl).trans (hbase (f i) (f j))).trans (Adj.reachable rfl)

/-- Attaching pendants preserves bipartiteness. -/
protected theorem IsBipartite.attachPendantsBy {G : SimpleGraph V} (hG : G.IsBipartite)
    (f : P → V) : (G.attachPendantsBy f).IsBipartite := by
  obtain ⟨c⟩ := hG; refine ⟨Coloring.mk (Sum.elim c (fun i ↦ 1 - c (f i))) ?_⟩
  intro x y hadj; rcases x with u | i <;> rcases y with v | j
  · exact c.valid hadj
  · rw [attachPendantsBy_adj_inl_inr] at hadj; subst hadj; change c (f j) ≠ 1 - c (f j); omega
  · rw [attachPendantsBy_adj_inr_inl] at hadj; subst hadj; change 1 - c (f i) ≠ c (f i); omega
  · exact False.elim hadj

/-- The **partially pendant-decorated complete bipartite graph** `K̂_{p,r}`, obtained from
`completeMultipartiteGraphFin ![p, r]` by attaching one degree-`1` pendant to each vertex of the
`r`-part. -/
abbrev pendantCompleteBipartite (p r : ℕ) :
    SimpleGraph ((Σ i : Fin 2, Fin (![p, r] i)) ⊕ Fin r) :=
  (completeMultipartiteGraphFin ![p, r]).attachPendantsBy (fun j : Fin r ↦ ⟨1, j⟩)

/-- `SimpleGraph.pendantCompleteBipartite p r` is bipartite. -/
theorem isBipartite_pendantCompleteBipartite (p r : ℕ) :
    (pendantCompleteBipartite p r).IsBipartite :=
  (isBipartite_completeBipartiteFin p r).attachPendantsBy _

/-- Every vertex in the `p`-part of `pendantCompleteBipartite p r` has degree `r`. -/
theorem degree_pendantCompleteBipartite_inl_zero (p r : ℕ) (i : Fin p) :
    (pendantCompleteBipartite p r).degree
        (Sum.inl (⟨0, i⟩ : Σ k : Fin 2, Fin (![p, r] k))) = r := by
  classical
  let v₀ : Σ k : Fin 2, Fin (![p, r] k) := ⟨0, i⟩
  let f : Fin r → Σ k : Fin 2, Fin (![p, r] k) := fun j ↦ ⟨1, j⟩
  change ((completeMultipartiteGraphFin ![p, r]).attachPendantsBy f).degree (Sum.inl v₀) = r
  rw [degree_attachPendantsBy_inl, degree_completeMultipartiteGraphFin, Fin.sum_univ_two]
  have hzero : #{j : Fin r | f j = v₀} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; exact Fin.zero_ne_one (congrArg Sigma.fst h).symm
  rw [hzero]; simp [v₀]

/-- Every vertex in the `r`-part of `pendantCompleteBipartite p r` has degree `p + 1`. -/
theorem degree_pendantCompleteBipartite_inl_one (p r : ℕ) (j : Fin r) :
    (pendantCompleteBipartite p r).degree
        (Sum.inl (⟨1, j⟩ : Σ k : Fin 2, Fin (![p, r] k))) = p + 1 := by
  classical
  let v₁ : Σ k : Fin 2, Fin (![p, r] k) := ⟨1, j⟩
  let f : Fin r → Σ k : Fin 2, Fin (![p, r] k) := fun k ↦ ⟨1, k⟩
  change ((completeMultipartiteGraphFin ![p, r]).attachPendantsBy f).degree (Sum.inl v₁) = p + 1
  rw [degree_attachPendantsBy_inl, degree_completeMultipartiteGraphFin, Fin.sum_univ_two]
  have hfilt : (Finset.univ.filter fun k : Fin r ↦ f k = v₁) = {j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f, v₁]
    exact ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2, fun h ↦ h ▸ rfl⟩
  rw [hfilt, Finset.card_singleton]; dsimp [v₁]; omega

/-- Every pendant vertex of `pendantCompleteBipartite p r` has degree `1`. -/
theorem degree_pendantCompleteBipartite_inr (p r : ℕ) (j : Fin r) :
    (pendantCompleteBipartite p r).degree (Sum.inr j) = 1 := degree_attachPendantsBy_inr _ _ j

private lemma degree_pos_pendantCompleteBipartite {p r : ℕ} (hr : 1 ≤ r)
    (v : (Σ i : Fin 2, Fin (![p, r] i)) ⊕ Fin r) :
    0 < (pendantCompleteBipartite p r).degree v := by
  rcases v with ⟨⟨i, hi⟩, k⟩ | j
  · rcases i with _ | i
    · exact hr.trans_eq (degree_pendantCompleteBipartite_inl_zero p r k).symm
    · rcases i with _ | i
      · exact (Nat.succ_pos p).trans_eq (degree_pendantCompleteBipartite_inl_one p r k).symm
      · omega
  · rw [degree_pendantCompleteBipartite_inr]; exact Nat.one_pos

private def pendantBipartiteReindex (p r : ℕ) :
    (Fin r ⊕ (Fin p ⊕ Fin r)) ≃ ((Σ i : Fin 2, Fin (![p, r] i)) ⊕ Fin r) where
  toFun | .inl j => .inl ⟨1, j⟩ | .inr (.inl i) => .inl ⟨0, i⟩ | .inr (.inr j) => .inr j
  invFun | .inl ⟨⟨0, _⟩, i⟩ => .inr (.inl i) | .inl ⟨⟨1, _⟩, j⟩ => .inl j | .inr j => .inr (.inr j)
  left_inv x := by rcases x with j | (i | j) <;> rfl
  right_inv y := by rcases y with ⟨⟨_ | _ | _, _⟩, _⟩ | _ <;> [rfl; rfl; omega; rfl]

/-- Characteristic polynomial of the Randi\'{c}-weighted adjacency matrix of
`pendantCompleteBipartite p r` for `1 ≤ p` and `1 ≤ r`:
`X ^ p * (X ^ 2 - C (1 / (p + 1))) ^ (r - 1) * (X ^ 2 - 1)`. -/
theorem charpoly_weightedAdjMatrix_pendantCompleteBipartite {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ((pendantCompleteBipartite p r).degreeWeightedAdjMatrix randicWeight).charpoly =
      Polynomial.X ^ p * (Polynomial.X ^ 2 - Polynomial.C (1 / ((p : ℝ) + 1))) ^ (r - 1) *
        (Polynomial.X ^ 2 - 1) := by
  let G := pendantCompleteBipartite p r
  let A_R := G.degreeWeightedAdjMatrix randicWeight
  let e := pendantBipartiteReindex p r
  have hre : A_R.charpoly = (A_R.submatrix e e).charpoly := charpoly_submatrix_equiv A_R e
  let a : ℝ := (Real.sqrt ((r : ℝ) * ((p : ℝ) + 1)))⁻¹
  let b : ℝ := (Real.sqrt ((p : ℝ) + 1))⁻¹
  let M : Matrix (Fin r) (Fin p ⊕ Fin r) ℝ[X] := Matrix.of fun j x ↦ match x with
    | .inl _ => -Polynomial.C a
    | .inr k => if j = k then -Polynomial.C b else 0
  have hd0 := degree_pendantCompleteBipartite_inl_zero p r
  have hd1 := degree_pendantCompleteBipartite_inl_one p r
  have hcm : (A_R.submatrix e e).charmatrix =
      Matrix.fromBlocks ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin r) (Fin r) ℝ[X])) M Mᵀ
        ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ[X])) := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with j₁ | (i₁ | k₁) <;> rcases y with j₂ | (i₂ | k₂)
    · by_cases hj : j₁ = j₂ <;> simp [A_R, G, e, pendantBipartiteReindex, hj]
    · rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inl_ne_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.submatrix_apply]
      change -Polynomial.C (A_R (Sum.inl ⟨1, j₁⟩) (Sum.inl ⟨0, i₂⟩)) = -Polynomial.C a
      have hadj : G.Adj (Sum.inl ⟨1, j₁⟩) (Sum.inl ⟨0, i₂⟩) := fun h ↦ by cases h
      simp only [A_R, degreeWeightedAdjMatrix_apply, hadj, ↓reduceIte, randicWeight_def, one_div, a]
      rw [hd1 j₁, hd0 i₂, Nat.cast_add, Nat.cast_one, mul_comm ((p : ℝ) + 1) (r : ℝ)]
    · rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inl_ne_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.submatrix_apply]
      by_cases hjk : j₁ = k₂
      · subst hjk; simp [M, A_R, G, e, pendantBipartiteReindex, hd1,
          degree_pendantCompleteBipartite_inr, randicWeight_def, b]
      · simp [M, A_R, G, e, pendantBipartiteReindex, hjk,
          show (⟨1, j₁⟩ : Σ m : Fin 2, Fin (![p, r] m)) ≠ ⟨1, k₂⟩ from
            fun h ↦ hjk (eq_of_heq (Sigma.mk.inj h).2)]
    · rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inr_ne_inl, Matrix.fromBlocks_apply₂₁,
        Matrix.transpose_apply, Matrix.submatrix_apply]
      change -Polynomial.C (A_R (Sum.inl ⟨0, i₁⟩) (Sum.inl ⟨1, j₂⟩)) = -Polynomial.C a
      have hadj : G.Adj (Sum.inl ⟨0, i₁⟩) (Sum.inl ⟨1, j₂⟩) := fun h ↦ by cases h
      simp only [A_R, degreeWeightedAdjMatrix_apply, hadj, ↓reduceIte, randicWeight_def, one_div, a]
      rw [hd0 i₁, hd1 j₂, Nat.cast_add, Nat.cast_one]
    · by_cases hi : i₁ = i₂ <;> simp [A_R, G, e, pendantBipartiteReindex, hi]
    · simp [A_R, G, e, pendantBipartiteReindex,
        show (⟨0, i₁⟩ : Σ m : Fin 2, Fin (![p, r] m)) ≠ ⟨1, k₂⟩ from fun h ↦ by cases h]
    · rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inr_ne_inl, Matrix.fromBlocks_apply₂₁,
        Matrix.transpose_apply, Matrix.submatrix_apply]
      by_cases hkj : k₁ = j₂
      · subst hkj; simp [M, A_R, G, e, pendantBipartiteReindex, hd1,
          degree_pendantCompleteBipartite_inr, randicWeight_def, b]
      · simp [M, A_R, G, e, pendantBipartiteReindex, Ne.symm hkj,
          show (⟨1, k₁⟩ : Σ m : Fin 2, Fin (![p, r] m)) ≠ ⟨1, j₂⟩ from
            fun h ↦ hkj (eq_of_heq (Sigma.mk.inj h).2)]
    · simp [A_R, G, e, pendantBipartiteReindex,
        show (⟨1, k₁⟩ : Σ m : Fin 2, Fin (![p, r] m)) ≠ ⟨0, i₂⟩ from fun h ↦ by cases h]
    · by_cases hk : k₁ = k₂ <;> simp [A_R, G, e, pendantBipartiteReindex, hk]
  have hschur := Matrix.pow_card_mul_det_fromBlocks_scalar (Polynomial.X : ℝ[X])
    ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin r) (Fin r) ℝ[X])) M Mᵀ
  rw [← hcm, ← Matrix.charpoly, ← hre] at hschur
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have ha2 : a * a = 1 / ((r : ℝ) * ((p : ℝ) + 1)) := by
    dsimp [a]; rw [← mul_inv, Real.mul_self_sqrt (mul_nonneg hrpos.le hp1.le), one_div]
  have hb2 : b * b = 1 / ((p : ℝ) + 1) := by
    dsimp [b]; rw [← mul_inv, Real.mul_self_sqrt hp1.le, one_div]
  have hmat : (Polynomial.X : ℝ[X]) •
        ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin r) (Fin r) ℝ[X])) - M * Mᵀ =
      Matrix.diagonal (fun _ : Fin r ↦ Polynomial.X ^ 2 - Polynomial.C (1 / ((p : ℝ) + 1))) -
        Matrix.vecMulVec (fun _ ↦ Polynomial.C ((p : ℝ) / (r * (p + 1)))) (fun _ ↦ 1) := by
    refine Matrix.ext fun j₁ j₂ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.vecMulVec_apply]
    have h1 : ∑ _x : Fin p, (-Polynomial.C a) * (-Polynomial.C a) =
        Polynomial.C ((p : ℝ) / ((r : ℝ) * ((p : ℝ) + 1))) := by
      simp only [neg_mul_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← map_mul, ha2, ← map_natCast Polynomial.C p, ← map_mul]; congr 1; ring
    have h2 : ∑ k : Fin r, (if j₁ = k then -Polynomial.C b else 0) *
        (if j₂ = k then -Polynomial.C b else 0) =
        if j₁ = j₂ then Polynomial.C (1 / ((p : ℝ) + 1)) else 0 := by
      by_cases hj : j₁ = j₂
      · subst hj; simp only [↓reduceIte]; rw [Finset.sum_eq_single j₁]
        · simp [← map_mul, hb2]
        · intro k _ hk; simp [hk.symm]
        · intro hmem; exact absurd (Finset.mem_univ j₁) hmem
      · simp only [hj, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk₁ : j₁ = k
        · subst hk₁; simp [Ne.symm hj]
        · simp [hk₁]
    rw [h1, h2]; by_cases hj : j₁ = j₂
    · subst hj; simp; ring
    · simp [hj]
  have hdet : ((Polynomial.X : ℝ[X]) •
        ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin r) (Fin r) ℝ[X])) - M * Mᵀ).det =
      (Polynomial.X ^ 2 - Polynomial.C (1 / ((p : ℝ) + 1))) ^ (r - 1) * (Polynomial.X ^ 2 - 1) := by
    rw [hmat, Matrix.det_diagonal_sub_vecMulVec]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.sum_const, nsmul_eq_mul]
    have hpow_r : (Polynomial.X ^ 2 - Polynomial.C (1 / ((p : ℝ) + 1))) ^ r =
        (Polynomial.X ^ 2 - Polynomial.C (1 / ((p : ℝ) + 1))) *
          (Polynomial.X ^ 2 - Polynomial.C (1 / ((p : ℝ) + 1))) ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by omega]; rw [pow_add, pow_one]
    have hdiff : (Polynomial.X ^ 2 - Polynomial.C (1 / ((p : ℝ) + 1))) -
        Polynomial.C ((p : ℝ) / ((p : ℝ) + 1)) = Polynomial.X ^ 2 - 1 := by
      rw [sub_sub, ← map_add, show 1 / ((p : ℝ) + 1) + (p : ℝ) / ((p : ℝ) + 1) = 1 by
        field_simp [hp1.ne']; ring, map_one]
    rw [hpow_r, show ((r : ℕ) : ℝ[X]) = Polynomial.C (r : ℝ) by simp, ← mul_assoc, ← map_mul,
      show (r : ℝ) * ((p : ℝ) / ((r : ℝ) * ((p : ℝ) + 1))) = (p : ℝ) / ((p : ℝ) + 1) by
        field_simp [hrpos.ne'], ← hdiff]; ring
  simp only [Fintype.card_sum, Fintype.card_fin] at hschur; rw [hdet] at hschur
  exact mul_left_cancel₀ (pow_ne_zero r Polynomial.X_ne_zero) (by rw [hschur, pow_add]; ring)

/-- For `1 ≤ p` and `1 ≤ r`, the normalized Laplacian characteristic polynomial of
`pendantCompleteBipartite p r` factors completely over `ℝ`. -/
theorem charpoly_normLapMatrix_pendantCompleteBipartite {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    (pendantCompleteBipartite p r).normLapMatrix.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ p *
        (Polynomial.X - Polynomial.C (1 - 1 / Real.sqrt ((p : ℝ) + 1))) ^ (r - 1) *
        (Polynomial.X - Polynomial.C (1 + 1 / Real.sqrt ((p : ℝ) + 1))) ^ (r - 1) := by
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hsq : (1 / Real.sqrt ((p : ℝ) + 1)) ^ 2 = 1 / ((p : ℝ) + 1) := by
    rw [div_pow, one_pow, Real.sq_sqrt hp1.le]
  rw [normLapMatrix_eq_one_sub_weightedAdjMatrix_randicWeight _
      (degree_pos_pendantCompleteBipartite (p := p) hr), Matrix.charpoly_one_sub,
    charpoly_weightedAdjMatrix_pendantCompleteBipartite hp hr,
    show Fintype.card ((Σ i : Fin 2, Fin (![p, r] i)) ⊕ Fin r) = p + 2 * r by
      simp [Fin.sum_univ_two]; ring,
    Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp,
    Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.C_comp, Polynomial.one_comp, show (-1 : ℝ[X]) ^ (p + 2 * r) =
      (-1 : ℝ[X]) ^ p * ((-1 : ℝ[X]) ^ 2) ^ r by rw [pow_add, pow_mul],
    neg_one_sq, one_pow, mul_one]
  have hpowP : (-1 : ℝ[X]) ^ p * (1 - Polynomial.X) ^ p = (Polynomial.X - 1) ^ p := by
    rw [← mul_pow]; congr 1; ring
  have hquad1 : ((1 - Polynomial.X) ^ 2 - Polynomial.C (1 / ((p : ℝ) + 1)) : ℝ[X]) =
      (Polynomial.X - Polynomial.C (1 - 1 / Real.sqrt ((p : ℝ) + 1))) *
        (Polynomial.X - Polynomial.C (1 + 1 / Real.sqrt ((p : ℝ) + 1))) := by
    rw [poly_factor_mul, show (1 - 1 / Real.sqrt ((p : ℝ) + 1)) +
        (1 + 1 / Real.sqrt ((p : ℝ) + 1)) = 1 + 1 by ring,
      show (1 - 1 / Real.sqrt ((p : ℝ) + 1)) * (1 + 1 / Real.sqrt ((p : ℝ) + 1)) =
        1 - 1 / ((p : ℝ) + 1) by linarith [show (1 - 1 / Real.sqrt ((p : ℝ) + 1)) *
          (1 + 1 / Real.sqrt ((p : ℝ) + 1)) = 1 - (1 / Real.sqrt ((p : ℝ) + 1)) ^ 2 by ring],
      map_add, map_sub, map_one]; ring
  rw [hquad1, show ((1 - Polynomial.X) ^ 2 - 1 : ℝ[X]) = Polynomial.X * (Polynomial.X -
    Polynomial.C 2) by rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring, mul_pow]
  linear_combination (norm := ring) hpowP * (Polynomial.X * (Polynomial.X - Polynomial.C 2) *
    (Polynomial.X - Polynomial.C (1 - 1 / Real.sqrt ((p : ℝ) + 1))) ^ (r - 1) *
    (Polynomial.X - Polynomial.C (1 + 1 / Real.sqrt ((p : ℝ) + 1))) ^ (r - 1))

/-- For `1 ≤ p` and `1 ≤ r`, the normalized Laplacian eigenvalues of `pendantCompleteBipartite p r`
are `0`, `2` (each mult `1`), `1` (mult `p`), and `1 ± 1 / √(p + 1)` (each mult `r - 1`). -/
theorem roots_charpoly_normLapMatrix_pendantCompleteBipartite {p r : ℕ} (hp : 1 ≤ p)
    (hr : 1 ≤ r) :
    (pendantCompleteBipartite p r).normLapMatrix.charpoly.roots =
      {(0 : ℝ), 2} + Multiset.replicate p 1 +
        Multiset.replicate (r - 1) (1 - 1 / Real.sqrt ((p : ℝ) + 1)) +
        Multiset.replicate (r - 1) (1 + 1 / Real.sqrt ((p : ℝ) + 1)) := by
  have hne : ∀ c : ℝ, (Polynomial.X - Polynomial.C c) ^ (r - 1) ≠ 0 :=
    fun _ ↦ ((Polynomial.monic_X_sub_C _).pow _).ne_zero
  rw [charpoly_normLapMatrix_pendantCompleteBipartite hp hr,
    show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
    roots_mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero
      (Polynomial.X_sub_C_ne_zero _)) ((Polynomial.monic_X_sub_C (1 : ℝ)).pow _).ne_zero)
      (hne _)) (hne _),
    roots_mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero
      (Polynomial.X_sub_C_ne_zero _)) ((Polynomial.monic_X_sub_C (1 : ℝ)).pow _).ne_zero) (hne _),
    roots_mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _))
      ((Polynomial.monic_X_sub_C (1 : ℝ)).pow _).ne_zero,
    roots_mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _),
    Polynomial.roots_X, Polynomial.roots_X_sub_C,
    roots_X_sub_C_pow_local, roots_X_sub_C_pow_local, roots_X_sub_C_pow_local]; rfl

/-- For `1 ≤ p` and `1 ≤ r`, the normalized signless Laplacian characteristic polynomial of
`pendantCompleteBipartite p r` coincides with that of its normalized Laplacian. -/
theorem charpoly_normSignlessLapMatrix_pendantCompleteBipartite {p r : ℕ} (hp : 1 ≤ p)
    (hr : 1 ≤ r) : (pendantCompleteBipartite p r).normSignlessLapMatrix.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ p *
        (Polynomial.X - Polynomial.C (1 - 1 / Real.sqrt ((p : ℝ) + 1))) ^ (r - 1) *
        (Polynomial.X - Polynomial.C (1 + 1 / Real.sqrt ((p : ℝ) + 1))) ^ (r - 1) := by
  rw [(isBipartite_pendantCompleteBipartite p r).charpoly_normSignlessLapMatrix_eq,
    charpoly_normLapMatrix_pendantCompleteBipartite hp hr]

/-- For `1 ≤ p` and `1 ≤ r`, the normalized signless Laplacian eigenvalues of
`pendantCompleteBipartite p r` match those of its normalized Laplacian. -/
theorem roots_charpoly_normSignlessLapMatrix_pendantCompleteBipartite {p r : ℕ} (hp : 1 ≤ p)
    (hr : 1 ≤ r) : (pendantCompleteBipartite p r).normSignlessLapMatrix.charpoly.roots =
      {(0 : ℝ), 2} + Multiset.replicate p 1 +
        Multiset.replicate (r - 1) (1 - 1 / Real.sqrt ((p : ℝ) + 1)) +
        Multiset.replicate (r - 1) (1 + 1 / Real.sqrt ((p : ℝ) + 1)) := by
  rw [charpoly_normSignlessLapMatrix_pendantCompleteBipartite hp hr,
    ← charpoly_normLapMatrix_pendantCompleteBipartite hp hr,
    roots_charpoly_normLapMatrix_pendantCompleteBipartite hp hr]

end PendantAttachment

/-! ### 5. Normalized Spectrum of the 1-Subdivision `G.oneSubdivision` -/

section OneSubdivisionSpectrum

private lemma mem_edgeSet_and_mem_iff {V : Type*} {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (e : {e : Sym2 V // e ∈ G.edgeSet}) : u ∈ e.1 ∧ v ∈ e.1 ↔ e.1 = s(u, v) := by
  rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff, Sym2.eq_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl huv, fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩

section OneSubdivV

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_filter_mem_edgeSet_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : #{e : {e : Sym2 V // e ∈ G.edgeSet} | v ∈ e.1} = G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree]; symm
  refine Finset.card_bij
    (fun w hw ↦ ⟨s(v, w), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w).mp hw)⟩) ?_ ?_ ?_
  · intro w hw; simp
  · intro w₁ _ w₂ hw₂ heq; have h2 := G.ne_of_adj ((G.mem_neighborFinset v w₂).mp hw₂)
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, rfl⟩ | ⟨hv2, rfl⟩
    · rfl
    · exact absurd hv2 h2
  · rintro ⟨e, he⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp he
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact ⟨b, (G.mem_neighborFinset v b).mpr hab, rfl⟩
      · exact ⟨a, (G.mem_neighborFinset v a).mpr hab.symm, Subtype.ext Sym2.eq_swap⟩

/-- Every original vertex `Sum.inl v` in `G.oneSubdivision` has degree `G.degree v`. -/
theorem degree_oneSubdivision_inl (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.oneSubdivision.degree (Sum.inl v) = G.degree v := by
  classical
  have hnf : G.oneSubdivision.neighborFinset (Sum.inl v) =
      (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeSet} ↦ v ∈ e.1).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by ext (u | e) <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_map, card_filter_mem_edgeSet_eq_degree]

/-- Every edge-midpoint vertex `Sum.inr e` in `G.oneSubdivision` has degree `2`. -/
theorem degree_oneSubdivision_inr (G : SimpleGraph V) (e : {e : Sym2 V // e ∈ G.edgeSet}) :
    G.oneSubdivision.degree (Sum.inr e) = 2 := by
  classical
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with | _ u v =>
    have hne : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp he₀)
    have hnf : G.oneSubdivision.neighborFinset (Sum.inr ⟨s(u, v), he₀⟩) =
        {Sum.inl u, Sum.inl v} := by ext (w | e') <;> simp [mem_neighborFinset, Sym2.mem_iff]
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_pair (fun h ↦ hne (Sum.inl.inj h))]

/-- When every vertex of `G` has positive degree, every vertex of `G.oneSubdivision` has positive
degree. -/
theorem degree_pos_oneSubdivision (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (x : OneSubdivVertex G) : 0 < G.oneSubdivision.degree x := by
  rcases x with v | e
  · exact (hdeg v).trans_eq (degree_oneSubdivision_inl G v).symm
  · exact zero_lt_two.trans_eq (degree_oneSubdivision_inr G e).symm

private lemma det_X_sq_smul_one_sub_map {R : Type*} [CommRing R] (M : Matrix V V R) :
    ((Polynomial.X : R[X]) ^ 2 • (1 : Matrix V V R[X]) - M.map Polynomial.C).det =
      M.charpoly.comp (Polynomial.X ^ 2) := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)
  have hφ : ∀ p : R[X], φ p = p.comp (Polynomial.X ^ 2) := fun _ ↦ rfl
  rw [← hφ, Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1; ext i j; by_cases hij : i = j <;> simp [φ, hij]

/-- **1-Subdivision Randi\'{c} characteristic polynomial formula**: when `∀ v, 0 < G.degree v`,
`X ^ |V| * (G.oneSubdivision.degreeWeightedAdjMatrix randicWeight).charpoly =`
`X ^ #G.edgeFinset * (((1 / 2 : ℝ) • G.normSignlessLapMatrix).charpoly.comp (X ^ 2))`. -/
theorem X_pow_card_mul_charpoly_weightedAdjMatrix_oneSubdivision (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    Polynomial.X ^ Fintype.card V *
      (G.oneSubdivision.degreeWeightedAdjMatrix randicWeight).charpoly =
      Polynomial.X ^ #G.edgeFinset *
        (((1 / 2 : ℝ) • G.normSignlessLapMatrix).charpoly.comp (Polynomial.X ^ 2)) := by
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  let eSub : E ≃ {e : Sym2 V // e ∈ G.edgeSet} := Equiv.subtypeEquivRight fun _ ↦ G.mem_edgeFinset
  let eTot : (V ⊕ E) ≃ OneSubdivVertex G := (Equiv.refl V).sumCongr eSub
  let A_R := G.oneSubdivision.degreeWeightedAdjMatrix randicWeight
  have hre : A_R.charpoly = (A_R.submatrix eTot eTot).charpoly := by
    classical exact charpoly_submatrix_equiv A_R eTot
  let w : V → ℝ := fun v ↦ (Real.sqrt (2 * (G.degree v : ℝ)))⁻¹
  let B : Matrix V E ℝ[X] := Matrix.of fun v e ↦ if v ∈ e.1 then -Polynomial.C (w v) else 0
  have hcm : (A_R.submatrix eTot eTot).charmatrix =
      Matrix.fromBlocks ((Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X])) B Bᵀ
        ((Polynomial.X : ℝ[X]) • (1 : Matrix E E ℝ[X])) := by
    refine Matrix.ext fun x y ↦ ?_; rcases x with u | e₁ <;> rcases y with v | e₂
    · by_cases huv : u = v <;> simp [A_R, eTot, huv]
    · rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inl_ne_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.submatrix_apply]
      have hval : (eSub e₂).1 = e₂.1 := rfl
      by_cases hu : u ∈ e₂.1 <;> simp [B, A_R, eTot, hval, hu, degree_oneSubdivision_inl,
        degree_oneSubdivision_inr, randicWeight_def, mul_comm (G.degree u : ℝ) 2, w]
    · rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inr_ne_inl, Matrix.fromBlocks_apply₂₁,
        Matrix.transpose_apply, Matrix.submatrix_apply]
      have hval : (eSub e₁).1 = e₁.1 := rfl
      by_cases hv : v ∈ e₁.1 <;> simp [B, A_R, eTot, hval, hv, degree_oneSubdivision_inl,
        degree_oneSubdivision_inr, randicWeight_def, w]
    · by_cases he : e₁ = e₂ <;> simp [A_R, eTot, eSub, he]
  have hschur := Matrix.pow_card_mul_det_fromBlocks_scalar (Polynomial.X : ℝ[X])
    ((Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X])) B Bᵀ
  rw [← hcm, ← Matrix.charpoly, ← hre] at hschur
  have hBB : (Polynomial.X : ℝ[X]) • ((Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X])) - B * Bᵀ =
      (Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix V V ℝ[X]) -
        ((1 / 2 : ℝ) • G.normSignlessLapMatrix).map Polynomial.C := by
    refine Matrix.ext fun u v ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, B, Matrix.of_apply]
    have hprod_sum : (∑ e : E, (if u ∈ e.1 then -Polynomial.C (w u) else 0) *
          (if v ∈ e.1 then -Polynomial.C (w v) else 0)) =
        Polynomial.C ((1 / 2 : ℝ) * G.normSignlessLapMatrix u v) := by
      by_cases huv : u = v
      · subst huv; have hu_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
        have hsum_ite : (∑ e : E, (if u ∈ e.1 then -Polynomial.C (w u) else 0) *
            (if u ∈ e.1 then -Polynomial.C (w u) else 0)) =
            ∑ _e ∈ Finset.univ.filter (fun e : E ↦ u ∈ e.1), Polynomial.C (w u * w u) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases hu : u ∈ e.1 <;> simp [hu, ← map_mul]
        have hcard_u : #{e : E | u ∈ e.1} = G.degree u := by
          classical
          rw [← card_filter_mem_edgeSet_eq_degree G u]
          refine Finset.card_bij (fun e _ ↦ eSub e) ?_ (fun _ _ _ _ h ↦ eSub.injective h) ?_
          · intro e he; rw [Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, he.2⟩
          · intro e' he'; rw [Finset.mem_filter] at he'
            exact ⟨eSub.symm e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩,
              eSub.apply_symm_apply e'⟩
        have hww : w u * w u = (2 * (G.degree u : ℝ))⁻¹ := by
          dsimp [w]; rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
        rw [hsum_ite, Finset.sum_const, hcard_u, nsmul_eq_mul, hww, ← map_natCast Polynomial.C,
          ← map_mul, G.normSignlessLapMatrix_apply_self_of_degree_pos (hdeg u), mul_one]
        congr 1; field_simp [hu_pos.ne']
      · by_cases hadj : G.Adj u v
        · let e₀ : E := ⟨s(u, v), G.mem_edgeFinset.mpr hadj⟩
          have hsingle : (∑ e : E, (if u ∈ e.1 then -Polynomial.C (w u) else 0) *
                (if v ∈ e.1 then -Polynomial.C (w v) else 0)) = Polynomial.C (w u * w v) := by
            rw [Finset.sum_eq_single e₀]
            · simp [e₀, Sym2.mem_iff, ← map_mul]
            · intro e _ hene; by_cases hu : u ∈ e.1
              · by_cases hv : v ∈ e.1
                · exact absurd (Subtype.ext ((mem_edgeSet_and_mem_iff huv (eSub e)).mp ⟨hu, hv⟩))
                    hene
                · simp [hv]
              · simp [hu]
            · intro hmem; exact absurd (Finset.mem_univ e₀) hmem
          rw [hsingle, G.normSignlessLapMatrix_apply_of_adj hadj]; congr 1; dsimp [w]
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_inv, mul_inv]
          have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          rw [show ((Real.sqrt 2)⁻¹ * (Real.sqrt (G.degree u))⁻¹) *
                ((Real.sqrt 2)⁻¹ * (Real.sqrt (G.degree v))⁻¹) =
              (Real.sqrt 2 * Real.sqrt 2)⁻¹ *
                ((Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree v))⁻¹) by rw [mul_inv]; ring,
            hs2, one_div]
        · have hzero : (∑ e : E, (if u ∈ e.1 then -Polynomial.C (w u) else 0) *
                (if v ∈ e.1 then -Polynomial.C (w v) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun e _ ↦ ?_; by_cases hu : u ∈ e.1
            · by_cases hv : v ∈ e.1
              · exact absurd (G.mem_edgeFinset.mp (((mem_edgeSet_and_mem_iff huv (eSub e)).mp
                  ⟨hu, hv⟩) ▸ e.2)) hadj
              · simp [hv]
            · simp [hu]
          rw [hzero, G.normSignlessLapMatrix_apply_of_ne_not_adj huv hadj, mul_zero, map_zero]
    rw [hprod_sum]; by_cases huv : u = v
    · subst huv; simp [sq]
    · simp [huv]
  rw [hBB, det_X_sq_smul_one_sub_map, Fintype.card_coe] at hschur; exact hschur

private lemma prod_X_sub_C_scaleRoots {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).scaleRoots c =
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (c * f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Polynomial.mul_scaleRoots_of_noZeroDivisors,
      Polynomial.X_sub_C_scaleRoots, ih, mul_comm (f i) c]

private lemma roots_charpoly_half_comp_X_sq {G : SimpleGraph V} [DecidableRel G.Adj] :
    (((1 / 2 : ℝ) • G.normSignlessLapMatrix).charpoly.comp (Polynomial.X ^ 2)).roots =
      G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ Real.sqrt (μ / 2)) +
        G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ -Real.sqrt (μ / 2)) := by
  let hQ := G.isHermitian_normSignlessLapMatrix
  let f₁ : V → ℝ := fun i ↦ Real.sqrt (hQ.eigenvalues i / 2)
  let f₂ : V → ℝ := fun i ↦ -Real.sqrt (hQ.eigenvalues i / 2)
  have hcp : ((1 / 2 : ℝ) • G.normSignlessLapMatrix).charpoly.comp (Polynomial.X ^ 2) =
      ((Finset.univ.val.map f₁).map fun a ↦ Polynomial.X - Polynomial.C a).prod *
      ((Finset.univ.val.map f₂).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [Matrix.charpoly_smul, hQ.charpoly_eq,
      show (∏ i : V, (Polynomial.X - Polynomial.C (RCLike.ofReal (hQ.eigenvalues i)))) =
        ∏ i : V, (Polynomial.X - Polynomial.C (hQ.eigenvalues i)) from rfl,
      prod_X_sub_C_scaleRoots, Polynomial.prod_comp, Multiset.map_map, Multiset.map_map]
    change ∏ i : V, (Polynomial.X - Polynomial.C ((1 / 2 : ℝ) * hQ.eigenvalues i)).comp
        (Polynomial.X ^ 2) = (∏ i : V, (Polynomial.X - Polynomial.C (f₁ i))) *
        (∏ i : V, (Polynomial.X - Polynomial.C (f₂ i)))
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hnn : 0 ≤ hQ.eigenvalues i / 2 :=
      div_nonneg (G.posSemidef_normSignlessLapMatrix.eigenvalues_nonneg i) (by norm_num)
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, f₁, f₂]
    rw [show (1 / 2 : ℝ) * hQ.eigenvalues i = hQ.eigenvalues i / 2 by ring]
    exact poly_X_sq_sub_C_factor hnn
  have hne : ∀ f : V → ℝ,
      ((Finset.univ.val.map f).map fun a ↦ Polynomial.X - Polynomial.C a).prod ≠ 0 :=
    fun _ ↦ (Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦
      Polynomial.monic_X_sub_C _).ne_zero
  rw [hcp, roots_mul_ne_zero (hne f₁) (hne f₂), Polynomial.roots_multiset_prod_X_sub_C,
    Polynomial.roots_multiset_prod_X_sub_C, hQ.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.map_map]; rfl

/-- Additive multiset relation for the Randi\'{c}-weighted adjacency eigenvalues of
`G.oneSubdivision` when `∀ v, 0 < G.degree v`. -/
theorem add_roots_charpoly_weightedAdjMatrix_oneSubdivision (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    Multiset.replicate (Fintype.card V) (0 : ℝ) +
        (G.oneSubdivision.degreeWeightedAdjMatrix randicWeight).charpoly.roots =
      Multiset.replicate #G.edgeFinset (0 : ℝ) +
        G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ Real.sqrt (μ / 2)) +
        G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ -Real.sqrt (μ / 2)) := by
  have hcp := G.X_pow_card_mul_charpoly_weightedAdjMatrix_oneSubdivision hdeg
  have hroots := congrArg Polynomial.roots hcp
  have hlhs1 : (Polynomial.X : ℝ[X]) ^ Fintype.card V ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hlhs2 : (G.oneSubdivision.degreeWeightedAdjMatrix randicWeight).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hrhs1 : (Polynomial.X : ℝ[X]) ^ #G.edgeFinset ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hrhs2 : (((1 / 2 : ℝ) • G.normSignlessLapMatrix).charpoly.comp (Polynomial.X ^ 2)) ≠ 0 := by
    intro h0; have hlhs_ne := mul_ne_zero hlhs1 hlhs2
    rw [hcp, h0, mul_zero] at hlhs_ne; exact hlhs_ne rfl
  rw [roots_mul_ne_zero hlhs1 hlhs2, roots_mul_ne_zero hrhs1 hrhs2, Polynomial.roots_X_pow,
    Polynomial.roots_X_pow, Multiset.nsmul_singleton, Multiset.nsmul_singleton,
    roots_charpoly_half_comp_X_sq, ← add_assoc] at hroots; exact hroots

/-- Normalized Laplacian root multiset formula for `G.oneSubdivision` when `∀ v, 0 < G.degree v`. -/
theorem roots_charpoly_normLapMatrix_oneSubdivision (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    G.oneSubdivision.normLapMatrix.charpoly.roots = (Multiset.replicate #G.edgeFinset (1 : ℝ) +
          G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 - Real.sqrt (μ / 2)) +
          G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 + Real.sqrt (μ / 2))) -
        Multiset.replicate (Fintype.card V) (1 : ℝ) := by
  have hadd := congrArg (Multiset.map (fun x : ℝ ↦ 1 - x))
    (G.add_roots_charpoly_weightedAdjMatrix_oneSubdivision hdeg)
  simp only [Multiset.map_add, Multiset.map_replicate, sub_zero, Multiset.map_map] at hadd
  rw [← (isHermitian_weightedAdjMatrix_randicWeight G.oneSubdivision).roots_charpoly_one_sub,
    ← G.oneSubdivision.normLapMatrix_eq_one_sub_weightedAdjMatrix_randicWeight
      (G.degree_pos_oneSubdivision hdeg),
    add_comm (Multiset.replicate (Fintype.card V) (1 : ℝ))] at hadd
  have hsub := congrArg (· - Multiset.replicate (Fintype.card V) (1 : ℝ)) hadd
  rw [Multiset.add_sub_cancel_right] at hsub
  have hf1 : ((fun x : ℝ ↦ 1 - x) ∘ fun μ : ℝ ↦ Real.sqrt (μ / 2)) =
      fun μ ↦ 1 - Real.sqrt (μ / 2) := rfl
  have hf2 : ((fun x : ℝ ↦ 1 - x) ∘ fun μ : ℝ ↦ -Real.sqrt (μ / 2)) =
      fun μ ↦ 1 + Real.sqrt (μ / 2) := by funext μ; simp [Function.comp_apply]
  rw [hf1, hf2] at hsub; exact hsub

/-- Subtraction-free normalized Laplacian root multiset formula for `G.oneSubdivision` when
`∀ v, 0 < G.degree v` and `Fintype.card V ≤ #G.edgeFinset`. -/
theorem roots_charpoly_normLapMatrix_oneSubdivision_of_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (hle : Fintype.card V ≤ #G.edgeFinset) :
    G.oneSubdivision.normLapMatrix.charpoly.roots =
      Multiset.replicate (#G.edgeFinset - Fintype.card V) (1 : ℝ) +
        G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 - Real.sqrt (μ / 2)) +
        G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 + Real.sqrt (μ / 2)) := by
  rw [G.roots_charpoly_normLapMatrix_oneSubdivision hdeg,
    show Multiset.replicate #G.edgeFinset (1 : ℝ) =
      Multiset.replicate (#G.edgeFinset - Fintype.card V) (1 : ℝ) +
        Multiset.replicate (Fintype.card V) (1 : ℝ) by
      rw [← Multiset.replicate_add, Nat.sub_add_cancel hle]]
  have hcomm : Multiset.replicate (#G.edgeFinset - Fintype.card V) (1 : ℝ) +
        Multiset.replicate (Fintype.card V) (1 : ℝ) +
        G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 - Real.sqrt (μ / 2)) +
        G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 + Real.sqrt (μ / 2)) =
      (Multiset.replicate (#G.edgeFinset - Fintype.card V) (1 : ℝ) +
        G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 - Real.sqrt (μ / 2)) +
        G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 + Real.sqrt (μ / 2))) +
        Multiset.replicate (Fintype.card V) (1 : ℝ) := by abel
  rw [hcomm, Multiset.add_sub_cancel_right]

/-- Normalized signless Laplacian root multiset formula for `G.oneSubdivision` when
`∀ v, 0 < G.degree v`. -/
theorem roots_charpoly_normSignlessLapMatrix_oneSubdivision (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    G.oneSubdivision.normSignlessLapMatrix.charpoly.roots =
      (Multiset.replicate #G.edgeFinset (1 : ℝ) +
          G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 - Real.sqrt (μ / 2)) +
          G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 + Real.sqrt (μ / 2))) -
        Multiset.replicate (Fintype.card V) (1 : ℝ) := by
  rw [(isBipartite_oneSubdivision G).charpoly_normSignlessLapMatrix_eq,
    G.roots_charpoly_normLapMatrix_oneSubdivision hdeg]

/-- Subtraction-free normalized signless Laplacian root multiset formula for `G.oneSubdivision`
when `∀ v, 0 < G.degree v` and `Fintype.card V ≤ #G.edgeFinset`. -/
theorem roots_charpoly_normSignlessLapMatrix_oneSubdivision_of_le (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (hle : Fintype.card V ≤ #G.edgeFinset) :
    G.oneSubdivision.normSignlessLapMatrix.charpoly.roots =
      Multiset.replicate (#G.edgeFinset - Fintype.card V) (1 : ℝ) +
        G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 - Real.sqrt (μ / 2)) +
        G.normSignlessLapMatrix.charpoly.roots.map (fun μ ↦ 1 + Real.sqrt (μ / 2)) := by
  rw [(isBipartite_oneSubdivision G).charpoly_normSignlessLapMatrix_eq,
    G.roots_charpoly_normLapMatrix_oneSubdivision_of_le hdeg hle]

end OneSubdivV

/-- **Isospectrality transfer to `1`-subdivisions**: if two graphs without isolated vertices have
equal normalized signless Laplacian characteristic polynomials and equal edge counts, then their
`1`-subdivisions have equal normalized Laplacian characteristic polynomials. -/
theorem charpoly_normLapMatrix_oneSubdivision_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdeg₁ : ∀ v : V₁, 0 < G₁.degree v) (hdeg₂ : ∀ v : V₂, 0 < G₂.degree v)
    (hchar : G₁.normSignlessLapMatrix.charpoly = G₂.normSignlessLapMatrix.charpoly)
    (hedges : #G₁.edgeFinset = #G₂.edgeFinset) :
    G₁.oneSubdivision.normLapMatrix.charpoly = G₂.oneSubdivision.normLapMatrix.charpoly := by
  have hcardV : Fintype.card V₁ = Fintype.card V₂ := by
    rw [← Matrix.charpoly_natDegree_eq_dim G₁.normSignlessLapMatrix,
      ← Matrix.charpoly_natDegree_eq_dim G₂.normSignlessLapMatrix, hchar]
  have hA : (G₁.oneSubdivision.degreeWeightedAdjMatrix randicWeight).charpoly =
      (G₂.oneSubdivision.degreeWeightedAdjMatrix randicWeight).charpoly := by
    apply mul_left_cancel₀ (pow_ne_zero (Fintype.card V₂) Polynomial.X_ne_zero)
    rw [← hcardV, G₁.X_pow_card_mul_charpoly_weightedAdjMatrix_oneSubdivision hdeg₁, hcardV,
      hedges, Matrix.charpoly_smul, hchar, ← Matrix.charpoly_smul,
      ← G₂.X_pow_card_mul_charpoly_weightedAdjMatrix_oneSubdivision hdeg₂]
  let e₁ : (V₁ ⊕ {e : Sym2 V₁ // e ∈ G₁.edgeFinset}) ≃ OneSubdivVertex G₁ :=
    (Equiv.refl V₁).sumCongr (Equiv.subtypeEquivRight fun _ ↦ G₁.mem_edgeFinset)
  let e₂ : (V₂ ⊕ {e : Sym2 V₂ // e ∈ G₂.edgeFinset}) ≃ OneSubdivVertex G₂ :=
    (Equiv.refl V₂).sumCongr (Equiv.subtypeEquivRight fun _ ↦ G₂.mem_edgeFinset)
  have hcardS : Fintype.card (OneSubdivVertex G₁) = Fintype.card (OneSubdivVertex G₂) := by
    rw [← Fintype.card_congr e₁, ← Fintype.card_congr e₂, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_coe, hcardV, hedges]
  rw [G₁.oneSubdivision.normLapMatrix_eq_one_sub_weightedAdjMatrix_randicWeight
      (G₁.degree_pos_oneSubdivision hdeg₁),
    G₂.oneSubdivision.normLapMatrix_eq_one_sub_weightedAdjMatrix_randicWeight
      (G₂.degree_pos_oneSubdivision hdeg₂),
    Matrix.charpoly_one_sub, Matrix.charpoly_one_sub, hA, hcardS]

/-- Isospectrality transfer to `1`-subdivisions for the normalized signless Laplacian. -/
theorem charpoly_normSignlessLapMatrix_oneSubdivision_eq {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdeg₁ : ∀ v : V₁, 0 < G₁.degree v) (hdeg₂ : ∀ v : V₂, 0 < G₂.degree v)
    (hchar : G₁.normSignlessLapMatrix.charpoly = G₂.normSignlessLapMatrix.charpoly)
    (hedges : #G₁.edgeFinset = #G₂.edgeFinset) :
    G₁.oneSubdivision.normSignlessLapMatrix.charpoly =
      G₂.oneSubdivision.normSignlessLapMatrix.charpoly := by
  rw [(isBipartite_oneSubdivision G₁).charpoly_normSignlessLapMatrix_eq,
    (isBipartite_oneSubdivision G₂).charpoly_normSignlessLapMatrix_eq]
  exact charpoly_normLapMatrix_oneSubdivision_eq hdeg₁ hdeg₂ hchar hedges

end OneSubdivisionSpectrum

/-! ### 6. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

private lemma one_sub_inv_sqrt_three_bounds :
    0 < 1 - 1 / Real.sqrt 3 ∧ 1 - 1 / Real.sqrt 3 < 1 / 2 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt2 : Real.sqrt 3 < 2 := by rw [← h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith [(div_lt_one hs3).mpr hgt1], by linarith [one_div_lt_one_div_of_lt hs3 hlt2]⟩

/-- Positive `[Nontrivial]` multiplicity witness: in `pendantCompleteBipartite 2 5` (`K̂_{2,5}`),
the eigenvalue `1 - 1 / √3` occurs with exact multiplicity `4`. -/
theorem count_roots_charpoly_normLapMatrix_pendantCompleteBipartite_two_five :
    Multiset.count (1 - 1 / Real.sqrt 3)
        (pendantCompleteBipartite 2 5).normLapMatrix.charpoly.roots = 4 := by
  obtain ⟨hgt0, hlt_half⟩ := one_sub_inv_sqrt_three_bounds
  rw [roots_charpoly_normLapMatrix_pendantCompleteBipartite (by decide) (by decide),
    show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
  have hc0 : Multiset.count (1 - 1 / Real.sqrt 3) ({(0 : ℝ), 2} : Multiset ℝ) = 0 :=
    Multiset.count_eq_zero.mpr fun h ↦ by
      rw [show ({(0 : ℝ), 2} : Multiset ℝ) = {0} + {2} from rfl, Multiset.mem_add,
        Multiset.mem_singleton, Multiset.mem_singleton] at h; rcases h with h | h <;> linarith
  have hc1 : Multiset.count (1 - 1 / Real.sqrt 3) (Multiset.replicate 2 (1 : ℝ)) = 0 :=
    Multiset.count_eq_zero.mpr (by rw [Multiset.mem_replicate]; rintro ⟨_, h⟩; linarith)
  have hc2 : Multiset.count (1 - 1 / Real.sqrt 3)
      (Multiset.replicate (5 - 1) (1 - 1 / Real.sqrt 3)) = 4 := Multiset.count_replicate_self _ _
  have hc3 : Multiset.count (1 - 1 / Real.sqrt 3)
      (Multiset.replicate (5 - 1) (1 + 1 / Real.sqrt 3)) = 0 :=
    Multiset.count_eq_zero.mpr (by rw [Multiset.mem_replicate]; rintro ⟨_, h⟩; linarith)
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_add, hc0, hc1, hc2, hc3]

/-- Sharpness witness correcting the `1/2` slip for `K̂_{2,5}`: `1 / 2` is not an eigenvalue of
`(pendantCompleteBipartite 2 5).normLapMatrix`. -/
theorem not_half_mem_roots_charpoly_normLapMatrix_pendantCompleteBipartite_two_five :
    (1 / 2 : ℝ) ∉ (pendantCompleteBipartite 2 5).normLapMatrix.charpoly.roots := by
  obtain ⟨hgt0, hlt_half⟩ := one_sub_inv_sqrt_three_bounds
  rw [roots_charpoly_normLapMatrix_pendantCompleteBipartite (by decide) (by decide),
    show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num,
    show ({(0 : ℝ), 2} : Multiset ℝ) = {0} + {2} from rfl,
    Multiset.mem_add, Multiset.mem_add, Multiset.mem_add, Multiset.mem_add]
  rintro ((((h0 | h2) | h1) | hm) | hp)
  · rw [Multiset.mem_singleton] at h0; linarith
  · rw [Multiset.mem_singleton] at h2; linarith
  · obtain ⟨_, h⟩ := Multiset.mem_replicate.mp h1; linarith
  · obtain ⟨_, h⟩ := Multiset.mem_replicate.mp hm; linarith
  · obtain ⟨_, h⟩ := Multiset.mem_replicate.mp hp; linarith

/-- Concrete `1`-subdivision spectrum on `K₂` (`2` vertices, `1` edge):
`(⊤ : SimpleGraph (Fin 2)).oneSubdivision.normLapMatrix` has roots `{0, 1, 2}`. -/
theorem roots_charpoly_normLapMatrix_oneSubdivision_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).oneSubdivision.normLapMatrix.charpoly.roots = {(0 : ℝ), 1, 2} := by
  classical
  have hedge : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
  rw [roots_charpoly_normLapMatrix_oneSubdivision _ (degree_pos_top (by decide)), hedge,
    roots_charpoly_normSignlessLapMatrix_top (by decide : 2 ≤ 2), Fintype.card_fin,
    show (1 - 1 / (((2 : ℕ) : ℝ) - 1)) = 0 by norm_num, show (2 - 1 : ℕ) = 1 from rfl,
    show Multiset.replicate 1 (1 : ℝ) = {1} from rfl,
    show Multiset.replicate 1 (0 : ℝ) = {0} from rfl,
    show Multiset.replicate 2 (1 : ℝ) = {1} + {1} from rfl]
  simp only [Multiset.map_add, Multiset.map_singleton,
    show (1 - Real.sqrt (0 / 2) : ℝ) = 1 by norm_num,
    show (1 + Real.sqrt (0 / 2) : ℝ) = 1 by norm_num,
    show (1 - Real.sqrt (2 / 2) : ℝ) = 0 by norm_num,
    show (1 + Real.sqrt (2 / 2) : ℝ) = 2 by norm_num,
    show ({(1 : ℝ)} + ({(0 : ℝ)} + {1}) + ({(2 : ℝ)} + {1}) : Multiset ℝ) =
      ({(0 : ℝ), 1, 2} : Multiset ℝ) + ({1} + {1}) by
      rw [show ({(0 : ℝ), 1, 2} : Multiset ℝ) = {0} + ({1} + {2}) from rfl]; abel,
    Multiset.add_sub_cancel_right]

/-- Concrete `1`-subdivision spectrum on `K₃` (`3` vertices, `3` edges, i.e., `C₆`):
`(⊤ : SimpleGraph (Fin 3)).oneSubdivision.normLapMatrix` has roots `{0, 1/2, 1/2, 3/2, 3/2, 2}`. -/
theorem roots_charpoly_normLapMatrix_oneSubdivision_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).oneSubdivision.normLapMatrix.charpoly.roots =
      {(0 : ℝ), 1 / 2, 1 / 2, 3 / 2, 3 / 2, 2} := by
  classical
  have hedge : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by decide
  rw [roots_charpoly_normLapMatrix_oneSubdivision_of_le _ (degree_pos_top (by decide))
      (by rw [hedge]; decide), hedge,
    roots_charpoly_normSignlessLapMatrix_top (by decide : 2 ≤ 3), Fintype.card_fin,
    show (1 - 1 / (((3 : ℕ) : ℝ) - 1)) = 1 / 2 by norm_num, Nat.sub_self, Multiset.replicate_zero,
    zero_add, show (3 - 1 : ℕ) = 2 from rfl,
    show Multiset.replicate 2 (1 / 2 : ℝ) = {1 / 2} + {1 / 2} from rfl,
    show ({(0 : ℝ), 1 / 2, 1 / 2, 3 / 2, 3 / 2, 2} : Multiset ℝ) =
      {0} + ({1 / 2} + ({1 / 2} + ({3 / 2} + ({3 / 2} + {2})))) from rfl]
  simp only [Multiset.map_add, Multiset.map_singleton,
    show (1 - Real.sqrt ((1 / 2 : ℝ) / 2)) = 1 / 2 by
      rw [show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num,
    show (1 + Real.sqrt ((1 / 2 : ℝ) / 2)) = 3 / 2 by
      rw [show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num,
    show (1 - Real.sqrt ((2 : ℝ) / 2)) = 0 by norm_num,
    show (1 + Real.sqrt ((2 : ℝ) / 2)) = 2 by norm_num]; abel

end Witnesses

end SimpleGraph
