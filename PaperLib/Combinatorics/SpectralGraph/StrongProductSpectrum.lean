/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral

/-!
# Adjacency Spectrum and Cospectrality of Strong Graph Products

This module develops the real spectral theory of the strong product `G ⊠ H` of finite simple
graphs via the shifted Kronecker matrix identity and real unitary diagonalization of Hermitian
matrices:

1. **Shifted Kronecker adjacency identity**: over any semiring `R`,
   `(G ⊠ H).adjMatrix R + 1 = (G.adjMatrix R + 1) ⊗ₖ (H.adjMatrix R + 1)`, and over any ring `R`,
   `(G ⊠ H).adjMatrix R = (G.adjMatrix R + 1) ⊗ₖ (H.adjMatrix R + 1) - 1`.
2. **Hermitian shifted-Kronecker characteristic polynomials**: for real Hermitian matrices `A` and
   `B`, conjugating `(A + a • 1) ⊗ₖ (B + b • 1) + c • 1` by the unitary Kronecker product
   `U_A ⊗ₖ U_B` yields the exact linear factorization of its characteristic polynomial in terms of
   `hA.eigenvalues₀` and `hB.eigenvalues₀`, specializing to both `A ⊗ₖ B` and
   `(A + 1) ⊗ₖ (B + 1) - 1`.
3. **Strong product spectrum and cospectrality**: the real characteristic polynomial, spectrum
   multiset, spectral membership criterion, distinct-eigenvalue finset, and determinant of `G ⊠ H`
   are expressed directly in terms of the factor spectra via `(λ, μ) ↦ (λ + 1)(μ + 1) - 1`,
   implying that cospectrality is preserved under strong products.
4. **Concrete nontrivial witnesses**: `pathGraph 2 ⊠ pathGraph 2` has spectrum multiset
   `{3, -1, -1, -1}`, is cospectral with `completeGraph (Fin 4)` and not cospectral with
   `⊥ : SimpleGraph (Fin 4)`, admits explicit membership/non-membership witnesses `3`, `-1`, `0`,
   and the classical cospectral pair `(K_{1,4}, C_4 ⊕g K_1)` yields a cospectral strong-product
   pair upon taking strong products with `pathGraph 2`.

## Main declarations

- **Hermitian Kronecker characteristic polynomials**:
  `Matrix.IsHermitian.charpoly_kronecker_add_smul_one`, `Matrix.IsHermitian.charpoly_kronecker`,
  `Matrix.IsHermitian.charpoly_kronecker_add_one_sub_one`.
- **Shifted Kronecker adjacency identities**: `SimpleGraph.adjMatrix_strongProd_add_one`,
  `SimpleGraph.adjMatrix_strongProd_eq_kronecker_add_one_sub_one`.
- **Strong product spectrum**: `SimpleGraph.charpoly_adjMatrix_strongProd_real`,
  `SimpleGraph.spectrumMultiset_strongProd`, `SimpleGraph.mem_spectrumMultiset_strongProd_iff`,
  `SimpleGraph.toFinset_spectrumMultiset_strongProd`, `SimpleGraph.det_adjMatrix_strongProd_real`.
- **Cospectrality preservation**: `SimpleGraph.AreCospectral.strongProd`,
  `SimpleGraph.AreCospectral.strongProd_left`, `SimpleGraph.AreCospectral.strongProd_right`.
- **Concrete witnesses**: `SimpleGraph.spectrumMultiset_pathGraph_two_strongProd`,
  `SimpleGraph.areCospectral_pathGraph_two_strongProd_completeGraph_fin_four`,
  `SimpleGraph.not_areCospectral_pathGraph_two_strongProd_bot_fin_four`,
  `SimpleGraph.three_mem_spectrumMultiset_pathGraph_two_strongProd`,
  `SimpleGraph.neg_one_mem_spectrumMultiset_pathGraph_two_strongProd`,
  `SimpleGraph.zero_notMem_spectrumMultiset_pathGraph_two_strongProd`,
  `SimpleGraph.areCospectral_completeBipartiteGraph_one_four_strongProd_pathGraph_two`.
-/

@[expose] public section

open scoped Matrix Kronecker Polynomial

/-! ### 1. Characteristic Polynomials of Shifted Kronecker Products of Real Hermitian Matrices -/

namespace Matrix.IsHermitian

section RealKronecker

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- For real Hermitian matrices `A` and `B` and scalars `a, b, c : ℝ`, the characteristic
polynomial of `(A + a • 1) ⊗ₖ (B + b • 1) + c • 1` factors over `ℝ` into linear factors indexed
by all pairs of eigenvalues `(λᵢ + a) * (μⱼ + b) + c`. -/
theorem charpoly_kronecker_add_smul_one {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (a b c : ℝ) :
    ((A + a • (1 : Matrix V V ℝ)) ⊗ₖ (B + b • (1 : Matrix W W ℝ)) +
      c • (1 : Matrix (V × W) (V × W) ℝ)).charpoly =
      ∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
        (Polynomial.X - Polynomial.C ((hA.eigenvalues₀ i + a) * (hB.eigenvalues₀ j + b) + c)) := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let U' : Matrix V V ℝ := star U
  let Q : Matrix W W ℝ := hB.eigenvectorUnitary
  let Q' : Matrix W W ℝ := star Q
  have hU_mul : U * U' = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU'_mul : U' * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hQ_mul : Q * Q' = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hQ'_mul : Q' * Q = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hA_shift :
      A + a • (1 : Matrix V V ℝ) =
        U * Matrix.diagonal (fun v ↦ hA.eigenvalues v + a) * U' := by
    have hdiag :
        Matrix.diagonal (fun v ↦ hA.eigenvalues v + a) =
          Matrix.diagonal hA.eigenvalues + a • (1 : Matrix V V ℝ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU_mul]
    congr 1
    simpa [U, U', Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hB_shift :
      B + b • (1 : Matrix W W ℝ) =
        Q * Matrix.diagonal (fun w ↦ hB.eigenvalues w + b) * Q' := by
    have hdiag :
        Matrix.diagonal (fun w ↦ hB.eigenvalues w + b) =
          Matrix.diagonal hB.eigenvalues + b • (1 : Matrix W W ℝ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hQ_mul]
    congr 1
    simpa [Q, Q', Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hconj :
      (A + a • (1 : Matrix V V ℝ)) ⊗ₖ (B + b • (1 : Matrix W W ℝ)) +
        c • (1 : Matrix (V × W) (V × W) ℝ) =
        (U ⊗ₖ Q) *
          Matrix.diagonal (fun p : V × W ↦
            (hA.eigenvalues p.1 + a) * (hB.eigenvalues p.2 + b) + c) *
          (U' ⊗ₖ Q') := by
    have hdiag :
        Matrix.diagonal (fun p : V × W ↦
          (hA.eigenvalues p.1 + a) * (hB.eigenvalues p.2 + b) + c) =
          Matrix.diagonal (fun v ↦ hA.eigenvalues v + a) ⊗ₖ
            Matrix.diagonal (fun w ↦ hB.eigenvalues w + b) +
            c • (1 : Matrix (V × W) (V × W) ℝ) := by
      rw [Matrix.diagonal_kronecker_diagonal]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases h : (i₁, i₂) = (j₁, j₂) <;> simp [h]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hU_mul, hQ_mul, Matrix.one_kronecker_one, ← hA_shift, ← hB_shift]
  rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    hU'_mul, hQ'_mul, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.charpoly_diagonal,
    Fintype.prod_prod_type]
  let eV : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let eW : W ≃ Fin (Fintype.card W) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  refine Fintype.prod_equiv eV _ _ fun v ↦ ?_
  exact Fintype.prod_equiv eW _ _ fun w ↦ rfl

/-- The characteristic polynomial of the Kronecker product `A ⊗ₖ B` of real Hermitian matrices `A`
and `B` factors over `ℝ` into linear factors indexed by all eigenvalue products
`hA.eigenvalues₀ i * hB.eigenvalues₀ j`. -/
theorem charpoly_kronecker {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly =
      ∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
        (Polynomial.X - Polynomial.C (hA.eigenvalues₀ i * hB.eigenvalues₀ j)) := by
  simpa using hA.charpoly_kronecker_add_smul_one hB 0 0 0

/-- The characteristic polynomial of `(A + 1) ⊗ₖ (B + 1) - 1` for real Hermitian matrices `A` and
`B` factors over `ℝ` into linear factors indexed by `(hA.eigenvalues₀ i + 1) *
(hB.eigenvalues₀ j + 1) - 1`. -/
theorem charpoly_kronecker_add_one_sub_one {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A + 1) ⊗ₖ (B + 1) - 1).charpoly =
      ∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
        (Polynomial.X - Polynomial.C ((hA.eigenvalues₀ i + 1) * (hB.eigenvalues₀ j + 1) - 1)) := by
  simpa [sub_eq_add_neg] using hA.charpoly_kronecker_add_smul_one hB 1 1 (-1)

end RealKronecker

end Matrix.IsHermitian

namespace SimpleGraph

open PaperLib.GrundyDomination (strongProd_adj)

/-! ### 2. Shifted Kronecker Adjacency Matrix Identity for Strong Products -/

section ShiftedKronecker

variable {V W : Type*}

/-- Over any semiring `R`, adding the identity matrix to `(G ⊠ H).adjMatrix R` factors as the
Kronecker product `(G.adjMatrix R + 1) ⊗ₖ (H.adjMatrix R + 1)`. -/
theorem adjMatrix_strongProd_add_one [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).adjMatrix R + 1 = (G.adjMatrix R + 1) ⊗ₖ (H.adjMatrix R + 1) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply, adjMatrix_apply,
    strongProd_adj, Prod.ext_iff]
  by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
  · subst hu hv; simp
  · subst hu; by_cases hH : H.Adj v₁ v₂ <;> simp [hv, hH]
  · subst hv; by_cases hG : G.Adj u₁ u₂ <;> simp [hu, hG]
  · by_cases hG : G.Adj u₁ u₂ <;> by_cases hH : H.Adj v₁ v₂ <;> simp [hu, hv, hG, hH]

/-- Over any ring `R`, the adjacency matrix of the strong product `G ⊠ H` equals
`(G.adjMatrix R + 1) ⊗ₖ (H.adjMatrix R + 1) - 1`. -/
theorem adjMatrix_strongProd_eq_kronecker_add_one_sub_one [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*) [Ring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).adjMatrix R = (G.adjMatrix R + 1) ⊗ₖ (H.adjMatrix R + 1) - 1 := by
  rw [← adjMatrix_strongProd_add_one, add_sub_cancel_right]

end ShiftedKronecker

/-! ### 3. Spectrum of the Strong Product of Finite Simple Graphs -/

section StrongProdSpectrum

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Linear factorization of the real adjacency characteristic polynomial of `G ⊠ H` in terms of
`G.adjEigenvalues` and `H.adjEigenvalues`. -/
theorem charpoly_adjMatrix_strongProd_real (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((G ⊠ H).adjMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
        (Polynomial.X -
          Polynomial.C ((G.adjEigenvalues i + 1) * (H.adjEigenvalues j + 1) - 1)) := by
  rw [adjMatrix_strongProd_eq_kronecker_add_one_sub_one]
  simpa only [adjEigenvalues_def] using
    G.isHermitian_adjMatrix_real.charpoly_kronecker_add_one_sub_one H.isHermitian_adjMatrix_real

/-- The real spectrum multiset of `G ⊠ H` is the image of the multiset product
`G.spectrumMultiset ×ˢ H.spectrumMultiset` under `(λ, μ) ↦ (λ + 1) * (μ + 1) - 1`. -/
theorem spectrumMultiset_strongProd (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).spectrumMultiset =
      (G.spectrumMultiset ×ˢ H.spectrumMultiset).map
        (fun p : ℝ × ℝ ↦ (p.1 + 1) * (p.2 + 1) - 1) := by
  have hchar : ((G ⊠ H).adjMatrix ℝ).charpoly =
      ∏ p : Fin (Fintype.card V) × Fin (Fintype.card W),
        (Polynomial.X -
          Polynomial.C ((G.adjEigenvalues p.1 + 1) * (H.adjEigenvalues p.2 + 1) - 1)) := by
    rw [charpoly_adjMatrix_strongProd_real, Fintype.prod_prod_type]
  rw [spectrumMultiset_def, hchar,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [G.spectrumMultiset_eq_map_adjEigenvalues, H.spectrumMultiset_eq_map_adjEigenvalues,
    ← Finset.univ_product_univ, Finset.product_val]
  simp only [SProd.sprod, Multiset.product, Multiset.bind_map, Multiset.map_bind,
    Multiset.map_map, Function.comp_def]

/-- A real number `θ` belongs to `(G ⊠ H).spectrumMultiset` if and only if
`θ = (lam + 1) * (mu + 1) - 1` for some `lam ∈ G.spectrumMultiset` and `mu ∈ H.spectrumMultiset`.
-/
@[grind =]
theorem mem_spectrumMultiset_strongProd_iff (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (θ : ℝ) :
    θ ∈ (G ⊠ H).spectrumMultiset ↔
      ∃ lam ∈ G.spectrumMultiset, ∃ mu ∈ H.spectrumMultiset, θ = (lam + 1) * (mu + 1) - 1 := by
  rw [spectrumMultiset_strongProd, Multiset.mem_map]
  constructor
  · rintro ⟨⟨lam, mu⟩, hmem, rfl⟩
    rw [Multiset.mem_product] at hmem
    exact ⟨lam, hmem.1, mu, hmem.2, rfl⟩
  · rintro ⟨lam, hlam, mu, hmu, rfl⟩
    exact ⟨(lam, mu), Multiset.mem_product.mpr ⟨hlam, hmu⟩, rfl⟩

/-- The finset of distinct real eigenvalues of `G ⊠ H` is the image of the Cartesian product of the
distinct-eigenvalue finsets of `G` and `H` under `(λ, μ) ↦ (λ + 1) * (μ + 1) - 1`. -/
theorem toFinset_spectrumMultiset_strongProd (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).spectrumMultiset.toFinset =
      (G.spectrumMultiset.toFinset ×ˢ H.spectrumMultiset.toFinset).image
        (fun p : ℝ × ℝ ↦ (p.1 + 1) * (p.2 + 1) - 1) := by
  ext θ
  simp only [Multiset.mem_toFinset, mem_spectrumMultiset_strongProd_iff, Finset.mem_image,
    Finset.mem_product, Prod.exists, eq_comm]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩, fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩⟩

/-- The real adjacency determinant of `G ⊠ H` equals the product of
`(G.adjEigenvalues i + 1) * (H.adjEigenvalues j + 1) - 1` over all eigenvalue pairs `(i, j)`. -/
theorem det_adjMatrix_strongProd_real (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((G ⊠ H).adjMatrix ℝ).det =
      ∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
        ((G.adjEigenvalues i + 1) * (H.adjEigenvalues j + 1) - 1) := by
  have heval := congrArg (Polynomial.eval (0 : ℝ)) (charpoly_adjMatrix_strongProd_real G H)
  have hlhs : ((G ⊠ H).adjMatrix ℝ).charpoly.eval 0 =
      (-1 : ℝ) ^ (Fintype.card V * Fintype.card W) * ((G ⊠ H).adjMatrix ℝ).det := by
    rw [Matrix.eval_charpoly]
    simp [Matrix.det_neg, Fintype.card_prod]
  have hrhs :
      (∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
          (Polynomial.X -
            Polynomial.C ((G.adjEigenvalues i + 1) * (H.adjEigenvalues j + 1) - 1))).eval 0 =
        (-1 : ℝ) ^ (Fintype.card V * Fintype.card W) *
          ∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
            ((G.adjEigenvalues i + 1) * (H.adjEigenvalues j + 1) - 1) := by
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm (Fintype.card W)]
  rw [hlhs, hrhs] at heval
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) heval

end StrongProdSpectrum

/-! ### 4. Cospectrality Preservation Under Strong Products -/

section CospectralStrongProd

variable {V₁ V₂ W₁ W₂ : Type*}
  [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
  [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]

/-- Strong products preserve cospectrality in both factors simultaneously. -/
theorem AreCospectral.strongProd (hG : G₁.AreCospectral G₂) (hH : H₁.AreCospectral H₂) :
    (G₁ ⊠ H₁).AreCospectral (G₂ ⊠ H₂) := by
  rw [areCospectral_iff_spectrumMultiset_eq] at hG hH ⊢
  rw [spectrumMultiset_strongProd, spectrumMultiset_strongProd, hG, hH]

/-- Strong products preserve cospectrality in the left factor. -/
theorem AreCospectral.strongProd_left (hG : G₁.AreCospectral G₂) :
    (G₁ ⊠ H₁).AreCospectral (G₂ ⊠ H₁) :=
  hG.strongProd (.refl H₁)

/-- Strong products preserve cospectrality in the right factor. -/
theorem AreCospectral.strongProd_right (hH : H₁.AreCospectral H₂) :
    (G₁ ⊠ H₁).AreCospectral (G₁ ⊠ H₂) :=
  (AreCospectral.refl G₁).strongProd hH

end CospectralStrongProd

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma spectrumMultiset_pathGraph_two : (pathGraph 2).spectrumMultiset = {1, -1} := by
  have hpoly : ((pathGraph 2).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
    rw [charpoly_adjMatrix_pathGraph_two]; simp only [map_one, map_neg]; ring
  rw [spectrumMultiset_def, hpoly,
    Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- The real adjacency spectrum multiset of `pathGraph 2 ⊠ pathGraph 2` equals `{3, -1, -1, -1}`. -/
theorem spectrumMultiset_pathGraph_two_strongProd :
    (pathGraph 2 ⊠ pathGraph 2).spectrumMultiset = {3, -1, -1, -1} := by
  rw [spectrumMultiset_strongProd, spectrumMultiset_pathGraph_two]
  simp only [Multiset.insert_eq_cons, Multiset.cons_product, Multiset.map_add, Multiset.map_cons]
  norm_num
  exact Multiset.cons_swap (-1) 3 {-1, -1}

/-- `3` belongs to the real spectrum multiset of `pathGraph 2 ⊠ pathGraph 2`. -/
theorem three_mem_spectrumMultiset_pathGraph_two_strongProd :
    (3 : ℝ) ∈ (pathGraph 2 ⊠ pathGraph 2).spectrumMultiset := by
  rw [spectrumMultiset_pathGraph_two_strongProd]
  simp

/-- `-1` belongs to the real spectrum multiset of `pathGraph 2 ⊠ pathGraph 2`. -/
theorem neg_one_mem_spectrumMultiset_pathGraph_two_strongProd :
    (-1 : ℝ) ∈ (pathGraph 2 ⊠ pathGraph 2).spectrumMultiset := by
  rw [spectrumMultiset_pathGraph_two_strongProd]
  simp

/-- `0` does not belong to the real spectrum multiset of `pathGraph 2 ⊠ pathGraph 2`. -/
theorem zero_notMem_spectrumMultiset_pathGraph_two_strongProd :
    (0 : ℝ) ∉ (pathGraph 2 ⊠ pathGraph 2).spectrumMultiset := by
  rw [spectrumMultiset_pathGraph_two_strongProd]
  norm_num

/-- Positive cospectrality witness: `pathGraph 2 ⊠ pathGraph 2` is cospectral with
`completeGraph (Fin 4)`. -/
theorem areCospectral_pathGraph_two_strongProd_completeGraph_fin_four :
    (pathGraph 2 ⊠ pathGraph 2).AreCospectral (completeGraph (Fin 4)) := by
  let e : pathGraph 2 ⊠ pathGraph 2 ≃g completeGraph (Fin 4) :=
    { toEquiv := finProdFinEquiv
      map_rel_iff' := by
        intro x y
        rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide }
  exact e.areCospectral

/-- Negative cospectrality witness: `pathGraph 2 ⊠ pathGraph 2` is not cospectral with the edgeless
graph `⊥ : SimpleGraph (Fin 4)`. -/
theorem not_areCospectral_pathGraph_two_strongProd_bot_fin_four :
    ¬ (pathGraph 2 ⊠ pathGraph 2).AreCospectral (⊥ : SimpleGraph (Fin 4)) := by
  intro h
  have hmem : (3 : ℝ) ∈ (⊥ : SimpleGraph (Fin 4)).spectrumMultiset := by
    rw [← (areCospectral_iff_spectrumMultiset_eq _ _).mp h]
    exact three_mem_spectrumMultiset_pathGraph_two_strongProd
  rw [mem_spectrumMultiset_iff_eval_charpoly_eq_zero] at hmem
  have hbot : ((⊥ : SimpleGraph (Fin 4)).adjMatrix ℝ).charpoly = Polynomial.X ^ 4 := by
    have hzero : (⊥ : SimpleGraph (Fin 4)).adjMatrix ℝ = 0 := by
      ext i j; simp [adjMatrix_apply]
    rw [hzero, Matrix.charpoly_zero, Fintype.card_fin]
  rw [hbot] at hmem
  norm_num at hmem

/-- Nontrivial strong-product cospectrality witness: taking strong products with `pathGraph 2`
preserves cospectrality of the non-isomorphic cospectral pair `(K_{1,4}, C_4 ⊕g K_1)`. -/
theorem areCospectral_completeBipartiteGraph_one_four_strongProd_pathGraph_two :
    (completeBipartiteGraph (Fin 1) (Fin 4) ⊠ pathGraph 2).AreCospectral
      ((cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) ⊠ pathGraph 2) :=
  areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot.strongProd_left

end Witnesses

end SimpleGraph
