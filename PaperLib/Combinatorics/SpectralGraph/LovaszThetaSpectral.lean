module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Characterization and Submultiplicativity of the Lovász $\vartheta$-Number

This module develops the Gram-matrix formulation, orthonormal-representation infimum
characterization, maximum-eigenvalue SDP characterization, and union submultiplicativity of the
Lovász $\vartheta$-number on `SimpleGraph`:

1. **Lovász Gram feasible set `G.lovaszGramSet`**: real positive-semidefinite matrices with unit
   diagonal vanishing on distinct non-adjacent vertex pairs of `G`, together with membership,
   monotonicity, submatrix restriction, and equivalence with real orthonormal representations.
2. **Orthonormal representation infimum formula**: exact `sInf` characterization of
   `lovaszTheta G` over real orthonormal representations and non-orthogonal unit handles.
3. **Spectral characterization of $\vartheta(\overline{G})$**: equality of `lovaszTheta Gᶜ` with
   the supremum (attained) of the largest eigenvalue `maxEigenvalue` over `M ∈ G.lovaszGramSet`,
   plus chromatic and induced-subgraph spectral bounds.
4. **Submultiplicativity under graph union**: `lovaszTheta (G₁ ⊔ G₂)ᶜ ≤ lovaszTheta G₁ᶜ *
   lovaszTheta G₂ᶜ` via Hadamard products of dual certificates, yielding
   `Fintype.card V ≤ ∏ i, lovaszTheta (G i)ᶜ` for graph coverings of `⊤` and edge labelings.
5. **Concrete evaluations on `Fin 3`**: `lovaszTheta (⊤ : SimpleGraph V)ᶜ = Fintype.card V` and
   explicit identity and all-ones Gram witnesses on `K₃` and `⊥`.

## Main declarations

* `SimpleGraph.lovaszGramSet`, `SimpleGraph.lovaszGramSet_def`,
  `SimpleGraph.mem_lovaszGramSet_iff`, `SimpleGraph.lovaszGramSet_mono`,
  `SimpleGraph.one_mem_lovaszGramSet`, `SimpleGraph.lovaszGramSet_nonempty`,
  `SimpleGraph.posSemidef_of_mem_lovaszGramSet`, `SimpleGraph.isHermitian_of_mem_lovaszGramSet`,
  `SimpleGraph.isSymm_of_mem_lovaszGramSet`, `SimpleGraph.mem_lovaszGramSet_bot_iff`,
  `SimpleGraph.mem_lovaszGramSet_top_iff`, `SimpleGraph.lovaszGramSet_submatrix`,
  `SimpleGraph.lovaszGramSet_induce`.
* `SimpleGraph.mem_lovaszGramSet_of_isOrthonormalRep`,
  `SimpleGraph.mem_lovaszGramSet_iff_exists_isOrthonormalRep`,
  `SimpleGraph.lovaszTheta_eq_sInf_isOrthonormalRep`.
* `SimpleGraph.maxEigenvalue_le_lovaszTheta_compl`,
  `SimpleGraph.exists_mem_lovaszGramSet_maxEigenvalue_eq_lovaszTheta_compl`,
  `SimpleGraph.lovaszTheta_compl_eq_sSup_maxEigenvalue`,
  `SimpleGraph.lovaszTheta_compl_mono`, `SimpleGraph.lovaszTheta_compl_le_of_colorable`,
  `SimpleGraph.maxEigenvalue_induce_le_of_colorable`.
* `SimpleGraph.lovaszTheta_compl_sup_le`, `SimpleGraph.card_le_prod_lovaszTheta_compl`,
  `SimpleGraph.card_le_prod_lovaszTheta_compl_labelGraph`.
* `SimpleGraph.lovaszTheta_compl_top_eq_card`,
  `SimpleGraph.one_mem_lovaszGramSet_maxEigenvalue_fin_three`,
  `SimpleGraph.allOnes_mem_lovaszGramSet_top_and_not_bot_fin_three`.
-/

public section

open scoped Finset Matrix Kronecker

namespace SimpleGraph

open PaperLib.SimpleGraph (lovaszTheta)

/-! ### 1. Lovász Gram Feasible Set and Submatrix Restriction -/

section LovaszGramSet

variable {V : Type*}

/-- The Lovász Gram feasible set of a simple graph `G`: real positive-semidefinite matrices `M`
with unit diagonal whose off-diagonal entries vanish on non-edges of `G`. -/
def lovaszGramSet (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {M : Matrix V V ℝ | M.PosSemidef ∧ (∀ v : V, M v v = 1) ∧
    ∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0}

/-- Definitional unfolding of `SimpleGraph.lovaszGramSet`. -/
theorem lovaszGramSet_def (G : SimpleGraph V) :
    G.lovaszGramSet =
      {M : Matrix V V ℝ | M.PosSemidef ∧ (∀ v : V, M v v = 1) ∧
        ∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0} := by
  rfl

/-- Membership characterization for `SimpleGraph.lovaszGramSet`. -/
@[simp, grind =]
theorem mem_lovaszGramSet_iff {G : SimpleGraph V} {M : Matrix V V ℝ} :
    M ∈ G.lovaszGramSet ↔
      M.PosSemidef ∧ (∀ v : V, M v v = 1) ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0 := by
  rfl

/-- Adding edges enlarges the Lovász Gram feasible set `lovaszGramSet`. -/
@[gcongr]
theorem lovaszGramSet_mono {G H : SimpleGraph V} (h : G ≤ H) :
    G.lovaszGramSet ⊆ H.lovaszGramSet := by
  intro M hM
  obtain ⟨hpsd, hdiag, hoff⟩ := mem_lovaszGramSet_iff.mp hM
  rw [mem_lovaszGramSet_iff]
  exact ⟨hpsd, hdiag, fun u v huv hna ↦ hoff u v huv fun hadj ↦ hna (h hadj)⟩

/-- The identity matrix belongs to `G.lovaszGramSet` for every simple graph `G`. -/
theorem one_mem_lovaszGramSet [DecidableEq V] (G : SimpleGraph V) :
    (1 : Matrix V V ℝ) ∈ G.lovaszGramSet := by
  rw [mem_lovaszGramSet_iff]
  exact ⟨Matrix.PosSemidef.one, fun _ ↦ Matrix.one_apply_eq _,
    fun _ _ huv _ ↦ Matrix.one_apply_ne huv⟩

/-- `G.lovaszGramSet` is always nonempty. -/
theorem lovaszGramSet_nonempty (G : SimpleGraph V) : G.lovaszGramSet.Nonempty := by
  classical
  exact ⟨1, G.one_mem_lovaszGramSet⟩

/-- Every matrix in `G.lovaszGramSet` is positive semidefinite. -/
theorem posSemidef_of_mem_lovaszGramSet {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : M ∈ G.lovaszGramSet) : M.PosSemidef :=
  (mem_lovaszGramSet_iff.mp hM).1

/-- Every matrix in `G.lovaszGramSet` is Hermitian. -/
theorem isHermitian_of_mem_lovaszGramSet {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : M ∈ G.lovaszGramSet) : M.IsHermitian :=
  (posSemidef_of_mem_lovaszGramSet hM).isHermitian

/-- Every matrix in `G.lovaszGramSet` is symmetric. -/
theorem isSymm_of_mem_lovaszGramSet {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : M ∈ G.lovaszGramSet) : M.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_of_mem_lovaszGramSet hM)

/-- On the edgeless graph `⊥`, the identity matrix is the unique element of `lovaszGramSet`. -/
theorem mem_lovaszGramSet_bot_iff [DecidableEq V] {M : Matrix V V ℝ} :
    M ∈ (⊥ : SimpleGraph V).lovaszGramSet ↔ M = 1 := by
  refine ⟨fun hM ↦ Matrix.ext fun u v ↦ ?_,
    fun h ↦ h ▸ (⊥ : SimpleGraph V).one_mem_lovaszGramSet⟩
  obtain ⟨_, hdiag, hoff⟩ := mem_lovaszGramSet_iff.mp hM
  by_cases huv : u = v
  · subst huv; simp [hdiag u]
  · simp [hoff u v huv (by simp), Matrix.one_apply_ne huv]

/-- On the complete graph `⊤`, `lovaszGramSet` consists of all positive-semidefinite matrices with
unit diagonal. -/
theorem mem_lovaszGramSet_top_iff {M : Matrix V V ℝ} :
    M ∈ (⊤ : SimpleGraph V).lovaszGramSet ↔ M.PosSemidef ∧ ∀ v : V, M v v = 1 := by
  rw [mem_lovaszGramSet_iff]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun _ _ huv hna ↦ (hna huv).elim⟩⟩

/-- Restricting `M ∈ G.lovaszGramSet` along an embedding `f : W ↪ V` yields an element of
`(G.comap f).lovaszGramSet`. -/
theorem lovaszGramSet_submatrix {W : Type*} {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : M ∈ G.lovaszGramSet) (f : W ↪ V) :
    M.submatrix f f ∈ (G.comap f).lovaszGramSet := by
  obtain ⟨hpsd, hdiag, hoff⟩ := mem_lovaszGramSet_iff.mp hM
  rw [mem_lovaszGramSet_iff]
  exact ⟨hpsd.submatrix f, fun w ↦ hdiag (f w),
    fun u v huv hna ↦ hoff (f u) (f v) (f.injective.ne huv) (by simpa [comap_adj] using hna)⟩

/-- Principal submatrices of `M ∈ G.lovaszGramSet` on `s : Set V` belong to
`(G.induce s).lovaszGramSet`. -/
theorem lovaszGramSet_induce {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : M ∈ G.lovaszGramSet) (s : Set V) :
    M.submatrix (Subtype.val : s → V) Subtype.val ∈ (G.induce s).lovaszGramSet :=
  lovaszGramSet_submatrix hM (Function.Embedding.subtype _)

end LovaszGramSet

/-! ### 2. Orthonormal Representations and Gram Factorization -/

section OrthonormalGram

/-- The Gram matrix of any real orthonormal representation of `G` belongs to `G.lovaszGramSet`. -/
theorem mem_lovaszGramSet_of_isOrthonormalRep {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (hx : G.IsOrthonormalRep x) {M : Matrix V V ℝ}
    (hM : ∀ u v : V, M u v = inner ℝ (x u) (x v)) : M ∈ G.lovaszGramSet := by
  rw [mem_lovaszGramSet_iff]
  refine ⟨⟨?_, fun y ↦ ?_⟩, fun v ↦ ?_, fun u v huv hna ↦ ?_⟩
  · ext u v
    simp only [Matrix.conjTranspose_apply, star_trivial, hM, real_inner_comm]
  · have hnorm : 0 ≤ ‖∑ i ∈ y.support, y i • x i‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at hnorm
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, Finset.mul_sum] at hnorm
    refine hnorm.trans_eq ?_
    simp only [Finsupp.sum, hM, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (x j) (x i)]
    ring
  · rw [hM v v, real_inner_self_eq_norm_sq, hx.1 v, one_pow]
  · rw [hM u v, hx.2 u v huv hna]

/-- **Gram characterization of `lovaszGramSet`**: on a finite vertex type `V`,
`M ∈ G.lovaszGramSet` if and only if `M` is the Gram matrix of a finite-dimensional real
orthonormal representation of `G`. -/
theorem mem_lovaszGramSet_iff_exists_isOrthonormalRep {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : Matrix V V ℝ} :
    M ∈ G.lovaszGramSet ↔
      ∃ (d : ℕ) (x : V → EuclideanSpace ℝ (Fin d)),
        G.IsOrthonormalRep x ∧ ∀ u v : V, M u v = inner ℝ (x u) (x v) := by
  classical
  have := Fintype.ofFinite V
  refine ⟨fun hM ↦ ?_, fun ⟨d, x, hx, hMx⟩ ↦ mem_lovaszGramSet_of_isOrthonormalRep hx hMx⟩
  obtain ⟨hM_psd, hM_diag, hM_off⟩ := mem_lovaszGramSet_iff.mp hM
  have hMH : M.IsHermitian := hM_psd.isHermitian
  let U : Matrix V V ℝ := (hMH.eigenvectorUnitary : Matrix V V ℝ)
  have hM_eq : M = U * Matrix.diagonal hMH.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hMH.spectral_theorem
  have hM_entry : ∀ u v : V, M u v = ∑ a : V, U u a * hMH.eigenvalues a * U v a := by
    intro u v
    conv_lhs => rw [hM_eq]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, star_trivial, mul_assoc]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let x : V → EuclideanSpace ℝ (Fin (Fintype.card V)) := fun u ↦
    WithLp.toLp 2 fun k ↦ Real.sqrt (hMH.eigenvalues (e k)) * U u (e k)
  have hinner : ∀ u v : V, M u v = inner ℝ (x u) (x v) := fun u v ↦ by
    rw [PiLp.inner_apply]
    simp only [x, RCLike.inner_apply, conj_trivial]
    have hterm : ∀ k : Fin (Fintype.card V),
        (Real.sqrt (hMH.eigenvalues (e k)) * U v (e k)) *
          (Real.sqrt (hMH.eigenvalues (e k)) * U u (e k)) =
          U u (e k) * hMH.eigenvalues (e k) * U v (e k) := fun k ↦ by
      have hsq : Real.sqrt (hMH.eigenvalues (e k)) * Real.sqrt (hMH.eigenvalues (e k)) =
          hMH.eigenvalues (e k) :=
        Real.mul_self_sqrt (hM_psd.eigenvalues_nonneg (e k))
      calc (Real.sqrt (hMH.eigenvalues (e k)) * U v (e k)) *
            (Real.sqrt (hMH.eigenvalues (e k)) * U u (e k))
        _ = U u (e k) * (Real.sqrt (hMH.eigenvalues (e k)) *
            Real.sqrt (hMH.eigenvalues (e k))) * U v (e k) := by ring
        _ = U u (e k) * hMH.eigenvalues (e k) * U v (e k) := by rw [hsq]
    simp_rw [hterm]
    rw [e.sum_comp (fun a ↦ U u a * hMH.eigenvalues a * U v a), ← hM_entry u v]
  refine ⟨Fintype.card V, x, ⟨fun u ↦ ?_, fun u v huv hna ↦ ?_⟩, hinner⟩
  · have hsq : ‖x u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← hinner u u, hM_diag u]
    nlinarith [norm_nonneg (x u)]
  · rw [← hinner u v, hM_off u v huv hna]

/-- **Orthonormal representation characterization of Lovász $\vartheta$**: on a nonempty finite
simple graph `G`, `lovaszTheta G` equals the infimum of `max_i 1 / ⟪c, u i⟫^2` over all real
orthonormal representations `u` of `G` and unit handles `c` not orthogonal to any `u i`. -/
theorem lovaszTheta_eq_sInf_isOrthonormalRep {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    lovaszTheta G =
      sInf {t : ℝ | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d))
        (c : EuclideanSpace ℝ (Fin d)),
        G.IsOrthonormalRep u ∧ ‖c‖ = 1 ∧ (∀ i : V, inner ℝ c (u i) ≠ 0) ∧
        t = Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ 1 / (inner ℝ c (u i)) ^ 2} := by
  obtain ⟨d, u, c, hu, hc, hcu, hval⟩ := G.exists_isOrthonormalRep_eq_lovaszTheta
  have hlb : ∀ t ∈ {t : ℝ | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d))
      (c : EuclideanSpace ℝ (Fin d)),
      G.IsOrthonormalRep u ∧ ‖c‖ = 1 ∧ (∀ i : V, inner ℝ c (u i) ≠ 0) ∧
      t = Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ 1 / (inner ℝ c (u i)) ^ 2},
      lovaszTheta G ≤ t := by
    rintro _ ⟨d', u', c', hu', hc', hcu', rfl⟩
    exact lovaszTheta_le_max_inv_sq_of_isOrthonormalRep hu' hc' hcu'
  exact le_antisymm
    (le_csInf ⟨lovaszTheta G, d, u, c, hu, hc, hcu, hval.symm⟩ hlb)
    (csInf_le ⟨lovaszTheta G, hlb⟩ ⟨d, u, c, hu, hc, hcu, hval.symm⟩)

end OrthonormalGram

/-! ### 3. Spectral Characterization of $\vartheta(\overline{G})$ -/

section SpectralCharacterization

/-- On an empty vertex type, `lovaszTheta G = 0`. -/
private lemma lovaszTheta_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : lovaszTheta G = 0 := by
  have hS : G.lovaszThetaSet = ∅ := Set.eq_empty_of_forall_notMem fun B hB ↦ by
    have htr := hB.2.1
    simp [Matrix.trace] at htr
  simp [lovaszTheta_def, hS]

/-- **Spectral lower bound for $\vartheta(\overline{G})$**: for any `M ∈ G.lovaszGramSet`,
`λ_max(M) ≤ lovaszTheta Gᶜ`. -/
theorem maxEigenvalue_le_lovaszTheta_compl {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : M ∈ G.lovaszGramSet) :
    (isHermitian_of_mem_lovaszGramSet hM).maxEigenvalue ≤ lovaszTheta Gᶜ := by
  obtain ⟨hM_psd, hM_diag, hM_off⟩ := mem_lovaszGramSet_iff.mp hM
  have hMH : M.IsHermitian := isHermitian_of_mem_lovaszGramSet hM
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let w : V → ℝ := (hMH.eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)).ofLp
  have hw_norm : w ⬝ᵥ w = 1 := by
    have hsq := congrArg (· ^ 2) (hMH.eigenvectorBasis.norm_eq_one (e ⟨0, Fintype.card_pos⟩))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [dotProduct, sq] using hsq
  have hw_eig : M *ᵥ w = hMH.maxEigenvalue • w := by
    have h := hMH.mulVec_eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)
    rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hMH,
      ← Matrix.IsHermitian.maxEigenvalue_def hMH] at h
  let B : Matrix V V ℝ := Matrix.diagonal w * M * Matrix.diagonal w
  have hB_mem : B ∈ Gᶜ.lovaszThetaSet := by
    refine ⟨?_, ?_, fun u v huv ↦ ?_⟩
    · have hD : (Matrix.diagonal w)ᴴ = Matrix.diagonal w := by
        rw [Matrix.diagonal_conjTranspose]; rfl
      simpa only [B, hD] using hM_psd.conjTranspose_mul_mul_same (Matrix.diagonal w)
    · simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        hM_diag, mul_one]
      simpa only [dotProduct] using hw_norm
    · rw [compl_adj] at huv
      simp [B, Matrix.diagonal_mul, Matrix.mul_diagonal, hM_off u v huv.1 huv.2]
  have hB_sum : (∑ u : V, ∑ v : V, B u v) = hMH.maxEigenvalue := by
    have hquad : (∑ u : V, ∑ v : V, B u v) = w ⬝ᵥ (M *ᵥ w) := by
      simp only [B, Matrix.diagonal_mul, Matrix.mul_diagonal, dotProduct, Matrix.mulVec,
        Finset.mul_sum, mul_assoc]
    rw [hquad, hw_eig, dotProduct_smul, smul_eq_mul, hw_norm, mul_one]
  exact hB_sum ▸ Gᶜ.sum_le_lovaszTheta hB_mem

/-- **Attainment of the spectral characterization of $\vartheta(\overline{G})$**: there exists
`M ∈ G.lovaszGramSet` with `λ_max(M) = lovaszTheta Gᶜ`. -/
theorem exists_mem_lovaszGramSet_maxEigenvalue_eq_lovaszTheta_compl {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    ∃ (M : Matrix V V ℝ) (hM : M ∈ G.lovaszGramSet),
      (isHermitian_of_mem_lovaszGramSet hM).maxEigenvalue = lovaszTheta Gᶜ := by
  obtain ⟨Y, hY_mem, hY_sum⟩ := Gᶜ.exists_mem_lovaszThetaSet_eq_lovaszTheta
  obtain ⟨M, hM_psd, hM_diag, hM_zero, hM_quad⟩ :=
    exists_posSemidef_diag_one_quadForm_eq_of_mem_lovaszThetaSet_compl hY_mem
  have hM_mem : M ∈ G.lovaszGramSet := mem_lovaszGramSet_iff.mpr ⟨hM_psd, hM_diag, hM_zero⟩
  let x : V → ℝ := fun u ↦ Real.sqrt (Y.diag u)
  have hx_norm : x ⬝ᵥ x = 1 :=
    (Finset.sum_congr rfl fun _ _ ↦ Real.mul_self_sqrt hY_mem.1.diag_nonneg).trans hY_mem.2.1
  have hx_M : x ⬝ᵥ (M *ᵥ x) = lovaszTheta Gᶜ := by
    rw [← hY_sum, ← hM_quad]
    simp only [x, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hge : lovaszTheta Gᶜ ≤ (isHermitian_of_mem_lovaszGramSet hM_mem).maxEigenvalue := by
    have hray := (isHermitian_of_mem_lovaszGramSet hM_mem).dotProduct_le_maxEigenvalue_mul x
    rwa [hx_M, hx_norm, mul_one] at hray
  exact ⟨M, hM_mem, le_antisymm (maxEigenvalue_le_lovaszTheta_compl hM_mem) hge⟩

/-- **Spectral characterization of Lovász $\vartheta$**: on any nonempty finite simple graph `G`,
`lovaszTheta Gᶜ` equals the supremum of `λ_max(M)` over `M ∈ G.lovaszGramSet`. -/
theorem lovaszTheta_compl_eq_sSup_maxEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) :
    lovaszTheta Gᶜ =
      sSup {t : ℝ | ∃ (M : Matrix V V ℝ) (hM : M ∈ G.lovaszGramSet),
        t = (isHermitian_of_mem_lovaszGramSet hM).maxEigenvalue} := by
  obtain ⟨M, hM, hMeq⟩ := G.exists_mem_lovaszGramSet_maxEigenvalue_eq_lovaszTheta_compl
  have hub : ∀ t ∈ {t : ℝ | ∃ (N : Matrix V V ℝ) (hN : N ∈ G.lovaszGramSet),
      t = (isHermitian_of_mem_lovaszGramSet hN).maxEigenvalue}, t ≤ lovaszTheta Gᶜ := by
    intro t ht
    rcases Set.mem_ofPred_eq.mp ht with ⟨N, hN, rfl⟩
    exact maxEigenvalue_le_lovaszTheta_compl hN
  exact le_antisymm
    (le_csSup ⟨lovaszTheta Gᶜ, hub⟩ ⟨M, hM, hMeq.symm⟩)
    (csSup_le ⟨_, M, hM, hMeq.symm⟩ hub)

/-- Monotonicity of `lovaszTheta Gᶜ` under subgraph inclusion. -/
theorem lovaszTheta_compl_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    lovaszTheta Gᶜ ≤ lovaszTheta Hᶜ := by
  by_cases hV : Nonempty V
  · exact lovaszTheta_anti (compl_le_compl h)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [lovaszTheta_eq_zero_of_isEmpty]

/-- Coloring upper bound for the complementary Lovász $\vartheta$-number: if `G` is
`r`-colorable, then `lovaszTheta Gᶜ ≤ r`. -/
theorem lovaszTheta_compl_le_of_colorable {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {r : ℕ} (hc : G.Colorable r) : lovaszTheta Gᶜ ≤ r :=
  lovaszTheta_le_of_compl_colorable (G := Gᶜ) (by simpa only [compl_compl] using hc)

/-- Induced-subgraph spectral coloring bound: if `M ∈ G.lovaszGramSet` and the induced subgraph
`G.induce s` on a finite nonempty subset `s` is `r`-colorable, then the principal submatrix
`M.submatrix Subtype.val Subtype.val` has largest eigenvalue at most `r`. -/
theorem maxEigenvalue_induce_le_of_colorable {V : Type*} {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : M ∈ G.lovaszGramSet) (s : Set V) [Fintype s] [DecidableEq s] [Nonempty s]
    {r : ℕ} (hc : (G.induce s).Colorable r) :
    ((posSemidef_of_mem_lovaszGramSet hM).submatrix
      (Subtype.val : s → V)).isHermitian.maxEigenvalue ≤ r :=
  (maxEigenvalue_le_lovaszTheta_compl (lovaszGramSet_induce hM s)).trans
    (lovaszTheta_compl_le_of_colorable hc)

end SpectralCharacterization

/-! ### 4. Submultiplicativity Under Graph Union and Edge Coverings -/

section Submultiplicativity

/-- **Submultiplicativity of $\vartheta(\overline{G})$ under graph union**: for finite simple
graphs `G₁, G₂` on `V`, `lovaszTheta (G₁ ⊔ G₂)ᶜ ≤ lovaszTheta G₁ᶜ * lovaszTheta G₂ᶜ`. -/
theorem lovaszTheta_compl_sup_le {V : Type*} [Fintype V] (G₁ G₂ : SimpleGraph V) :
    lovaszTheta (G₁ ⊔ G₂)ᶜ ≤ lovaszTheta G₁ᶜ * lovaszTheta G₂ᶜ := by
  by_cases hV : Nonempty V
  · obtain ⟨C₁, _, hC₁_diag, hC₁_off, hC₁J⟩ := G₁ᶜ.exists_dual_certificate_eq_lovaszTheta
    obtain ⟨C₂, hC₂_psd, hC₂_diag, hC₂_off, hC₂J⟩ := G₂ᶜ.exists_dual_certificate_eq_lovaszTheta
    let J : Matrix V V ℝ := Matrix.of fun _ _ : V ↦ (1 : ℝ)
    have hJ_psd : J.PosSemidef := by
      have hJ_eq : J = Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) (fun _ : V ↦ (1 : ℝ)) := by
        ext; simp [J, Matrix.vecMulVec_apply]
      rw [hJ_eq]
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (fun _ : V ↦ (1 : ℝ))
    let C₁₂ : Matrix V V ℝ := (C₁ ⊗ₖ C₂).submatrix (fun v ↦ (v, v)) (fun v ↦ (v, v))
    have hC₁₂J : (C₁₂ - J).PosSemidef := by
      have heq : C₁₂ - J =
          ((C₁ - J) ⊗ₖ C₂ + J ⊗ₖ (C₂ - J)).submatrix (fun v ↦ (v, v)) (fun v ↦ (v, v)) := by
        ext u v
        simp only [C₁₂, J, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.kroneckerMap_apply, Matrix.of_apply]
        ring
      rw [heq]
      exact ((hC₁J.kronecker hC₂_psd).add (hJ_psd.kronecker hC₂J)).submatrix _
    refine lovaszTheta_le_of_dual_certificate (M := C₁₂) ?_ ?_ hC₁₂J
    · intro u
      simp [C₁₂, hC₁_diag u, hC₂_diag u]
    · intro u v huv hna
      rw [compl_adj, not_and, not_not] at hna
      rcases (sup_adj G₁ G₂ u v).mp (hna huv) with h1 | h2
      · have hnc : ¬ G₁ᶜ.Adj u v := by simp [compl_adj, h1]
        simp [C₁₂, hC₁_off u v huv hnc]
      · have hnc : ¬ G₂ᶜ.Adj u v := by simp [compl_adj, h2]
        simp [C₁₂, hC₂_off u v huv hnc]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [lovaszTheta_eq_zero_of_isEmpty]

/-- **Product lower bound for graph coverings**: if `⨆ i, G i = ⊤` on a finite vertex type `V`,
then `(Fintype.card V : ℝ) ≤ ∏ i : ι, lovaszTheta (G i)ᶜ`. -/
theorem card_le_prod_lovaszTheta_compl {V ι : Type*} [Fintype V] [Fintype ι]
    (G : ι → SimpleGraph V) (hcov : ⨆ i, G i = ⊤) :
    (Fintype.card V : ℝ) ≤ ∏ i : ι, lovaszTheta (G i)ᶜ := by
  classical
  by_cases hV : Nonempty V
  · have hsub : ∀ s : Finset ι, lovaszTheta (s.sup G)ᶜ ≤ ∏ i ∈ s, lovaszTheta (G i)ᶜ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sup_insert, Finset.prod_insert ha]
        exact (lovaszTheta_compl_sup_le (G a) (s.sup G)).trans
          (mul_le_mul_of_nonneg_left ih (zero_le_one.trans (G a)ᶜ.one_le_lovaszTheta))
    have huniv := hsub Finset.univ
    rw [Finset.sup_univ_eq_iSup, hcov, compl_top, lovaszTheta_bot] at huniv
    exact huniv
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [lovaszTheta_eq_zero_of_isEmpty]

/-- **Product lower bound for edge labelings**: for any finite-color edge labeling `C` of the
complete graph on a finite vertex type `V`,
`(Fintype.card V : ℝ) ≤ ∏ i : ι, lovaszTheta (C.labelGraph i)ᶜ`. -/
theorem card_le_prod_lovaszTheta_compl_labelGraph {V ι : Type*} [Fintype V] [Fintype ι]
    (C : TopEdgeLabeling V ι) :
    (Fintype.card V : ℝ) ≤ ∏ i : ι, lovaszTheta (C.labelGraph i)ᶜ :=
  card_le_prod_lovaszTheta_compl C.labelGraph (EdgeLabeling.iSup_labelGraph C)

end Submultiplicativity

/-! ### 5. Concrete Evaluations and Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- On any finite vertex type `V`, `lovaszTheta (⊤ : SimpleGraph V)ᶜ = Fintype.card V`. -/
theorem lovaszTheta_compl_top_eq_card {V : Type*} [Fintype V] :
    lovaszTheta (⊤ : SimpleGraph V)ᶜ = Fintype.card V := by
  by_cases hV : Nonempty V
  · rw [compl_top, lovaszTheta_bot]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [lovaszTheta_eq_zero_of_isEmpty]

/-- Concrete spectral witness on `Fin 3`: the identity matrix belongs to `lovaszGramSet` for
both `⊥` and `⊤`, attains `lovaszTheta (⊥ : SimpleGraph (Fin 3))ᶜ = 1`, and satisfies
`λ_max(1) = 1 < 3 = lovaszTheta (⊤ : SimpleGraph (Fin 3))ᶜ`. -/
theorem one_mem_lovaszGramSet_maxEigenvalue_fin_three :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ (⊥ : SimpleGraph (Fin 3)).lovaszGramSet ∧
      (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ (⊤ : SimpleGraph (Fin 3)).lovaszGramSet ∧
      (Matrix.isHermitian_one : (1 : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian).maxEigenvalue = 1 ∧
      lovaszTheta (⊥ : SimpleGraph (Fin 3))ᶜ = 1 ∧
      lovaszTheta (⊤ : SimpleGraph (Fin 3))ᶜ = 3 ∧
      (Matrix.isHermitian_one : (1 : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian).maxEigenvalue <
        lovaszTheta (⊤ : SimpleGraph (Fin 3))ᶜ := by
  have h1_bot : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ (⊥ : SimpleGraph (Fin 3)).lovaszGramSet :=
    one_mem_lovaszGramSet _
  have h1_top : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ (⊤ : SimpleGraph (Fin 3)).lovaszGramSet :=
    one_mem_lovaszGramSet _
  have hmax1 :
      (Matrix.isHermitian_one : (1 : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian).maxEigenvalue = 1 :=
    Matrix.IsHermitian.maxEigenvalue_one
  have hbot : lovaszTheta (⊥ : SimpleGraph (Fin 3))ᶜ = 1 := by simp
  have htop : lovaszTheta (⊤ : SimpleGraph (Fin 3))ᶜ = 3 := by simp
  refine ⟨h1_bot, h1_top, hmax1, hbot, htop, ?_⟩
  linarith

/-- Separation and attainment witness on `Fin 3`: the all-ones matrix `J` belongs to
`(⊤ : SimpleGraph (Fin 3)).lovaszGramSet`, does not belong to
`(⊥ : SimpleGraph (Fin 3)).lovaszGramSet`, and attains `λ_max(J) = 3`. -/
theorem allOnes_mem_lovaszGramSet_top_and_not_bot_fin_three :
    let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    ∃ hJ : J ∈ (⊤ : SimpleGraph (Fin 3)).lovaszGramSet,
      J ∉ (⊥ : SimpleGraph (Fin 3)).lovaszGramSet ∧
        (isHermitian_of_mem_lovaszGramSet hJ).maxEigenvalue = 3 := by
  dsimp only
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hJ_psd : J.PosSemidef := by
    have hJ_eq : J = Matrix.vecMulVec (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)) := by
      ext; simp [J, Matrix.vecMulVec_apply]
    rw [hJ_eq]
    simpa only [star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 3 ↦ (1 : ℝ))
  have hJ_top : J ∈ (⊤ : SimpleGraph (Fin 3)).lovaszGramSet :=
    mem_lovaszGramSet_top_iff.mpr ⟨hJ_psd, fun _ ↦ rfl⟩
  have hJ_not_bot : J ∉ (⊥ : SimpleGraph (Fin 3)).lovaszGramSet := fun hbot ↦ by
    have h01 := (mem_lovaszGramSet_iff.mp hbot).2.2 0 1 (by decide) (by simp)
    simp [J] at h01
  have hle : (isHermitian_of_mem_lovaszGramSet hJ_top).maxEigenvalue ≤ 3 := by
    have h := maxEigenvalue_le_lovaszTheta_compl hJ_top
    rwa [show lovaszTheta (⊤ : SimpleGraph (Fin 3))ᶜ = 3 by simp] at h
  have hge : 3 ≤ (isHermitian_of_mem_lovaszGramSet hJ_top).maxEigenvalue := by
    let x : Fin 3 → ℝ := fun _ ↦ 1
    have hray := (isHermitian_of_mem_lovaszGramSet hJ_top).dotProduct_le_maxEigenvalue_mul x
    have hxx : x ⬝ᵥ x = 3 := by simp [x, dotProduct]
    have hxJx : x ⬝ᵥ (J *ᵥ x) = 9 := by simp [x, J, dotProduct, Matrix.mulVec]; norm_num
    rw [hxx, hxJx] at hray
    linarith
  exact ⟨hJ_top, hJ_not_bot, le_antisymm hle hge⟩

end ConcreteWitnesses

end SimpleGraph
