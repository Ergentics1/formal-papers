module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import TauCeti.LinearAlgebra.Matrix.Hermitian

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Block Hermitian Eigenvalue Perturbation (Li–Li Theorem)

For Hermitian block matrices `T = fromBlocks T₁ 0 0 T₂` and `T_hat = fromBlocks T₁ Eᴴ E T₂` over
`[RCLike 𝕜]`, this module develops the block eigenvalue splitting and perturbation theory of
Ren-Cang Li and Ren-Jie Li (2005):

1. **Block Hermitian structure and sorted eigenvalue splitting**: Hermiticity, characteristic
   polynomial factorization `(fromBlocks T₁ 0 0 T₂).charpoly = T₁.charpoly * T₂.charpoly`,
   bijection between sorted eigenvalues of `T` and those of `T₁` and `T₂`, antitone diagonal
   spectra, one-dimensional bordering invariance, and reversed negated eigenvalues.
2. **Off-diagonal block Euclidean operator norm**: `‖fromBlocks (0 : Matrix ι₁ ι₁ 𝕜) Eᴴ E 0‖ = ‖E‖`
   and `‖E‖ ^ 2 = ∑ j, (E 0 j) ^ 2` for single-row real matrices under `Matrix.Norms.L2Operator`.
3. **Li–Li spectral gap and bound function**: `Matrix.IsHermitian.blockEigenGap` and
   `Matrix.liLiBound` with symmetry, negation invariance, quadratic identities,
   `liLiBound η r ≤ ε ↔ r ^ 2 ≤ ε * η + ε ^ 2`, monotonicity/antitonicity, and Weyl comparison.
4. **Li–Li block eigenvalue perturbation theorem and bordering corollary**:
   `|(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i - (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i|
   ≤ liLiBound (hT₁.blockEigenGap hT₂ i) ‖E‖`, non-scoped `LinearMap.toContinuousLinearMap`
   form, and 1-row/1-column bordering corollary.
5. **Sharpness and `[Nontrivial]` witnesses**: exact `2 × 2` attainment, zero-gap reduction to
   Weyl, and a `3 × 3` block witness strictly sharper than Weyl.

## Main declarations

- `Matrix.IsHermitian.fromBlocks_zero`, `Matrix.IsHermitian.fromBlocks_conjTranspose`,
  `Matrix.charpoly_fromBlocks_zero`,
  `Matrix.IsHermitian.eigenvalues₀_fromBlocks_zero_equiv`,
  `Matrix.IsHermitian.eigenvalues₀_fromBlocks_zero_mem`,
  `Matrix.IsHermitian.eigenvalues₀_fromBlocks_finOne_eq`,
  `Matrix.IsHermitian.eigenvalues₀_diagonal_of_antitone`,
  `Matrix.IsHermitian.eigenvalues₀_neg_reindex_rev`.
- `Matrix.l2_opNorm_fromBlocks_offDiag_le`, `Matrix.l2_opNorm_fromBlocks_offDiag`,
  `Matrix.l2_opNorm_finOne_row_sq`.
- `Matrix.IsHermitian.blockEigenGap`, `Matrix.liLiBound`.
- `Matrix.IsHermitian.eigenvalues₀_fromBlocks_sub_le_liLiBound`,
  `Matrix.IsHermitian.eigenvalues₀_fromBlocks_sub_le_liLiBound_opNorm`,
  `Matrix.IsHermitian.eigenvalues₀_border_sub_le_liLiBound`.
- `Matrix.liLiBound_eq_exact_finTwo`, `Matrix.liLiBound_zero_gap_finTwo_witness`,
  `Matrix.liLiBound_strict_lt_weyl_finThree_witness`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Block Hermitian Matrices and Sorted Eigenvalue Splitting -/

section BlockHermitian

/-- A block-diagonal matrix `fromBlocks T₁ 0 0 T₂` with Hermitian diagonal blocks is Hermitian. -/
theorem IsHermitian.fromBlocks_zero {α ι₁ ι₂ : Type*} [AddMonoid α] [StarAddMonoid α]
    {T₁ : Matrix ι₁ ι₁ α} {T₂ : Matrix ι₂ ι₂ α} (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) :
    (Matrix.fromBlocks T₁ 0 0 T₂).IsHermitian :=
  IsHermitian.fromBlocks hT₁ conjTranspose_zero hT₂

/-- A block matrix `fromBlocks T₁ Eᴴ E T₂` with Hermitian diagonal blocks and conjugate-transpose
off-diagonal blocks is Hermitian. -/
theorem IsHermitian.fromBlocks_conjTranspose {α ι₁ ι₂ : Type*} [InvolutiveStar α]
    {T₁ : Matrix ι₁ ι₁ α} {T₂ : Matrix ι₂ ι₂ α} (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian)
    (E : Matrix ι₂ ι₁ α) : (Matrix.fromBlocks T₁ Eᴴ E T₂).IsHermitian :=
  IsHermitian.fromBlocks hT₁ (conjTranspose_conjTranspose E) hT₂

/-- The characteristic polynomial of `fromBlocks T₁ 0 0 T₂` factors as
`T₁.charpoly * T₂.charpoly`. -/
theorem charpoly_fromBlocks_zero {R ι₁ ι₂ : Type*} [CommRing R] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (T₁ : Matrix ι₁ ι₁ R) (T₂ : Matrix ι₂ ι₂ R) :
    (fromBlocks T₁ 0 0 T₂).charpoly = T₁.charpoly * T₂.charpoly :=
  charpoly_fromBlocks_zero₁₂ T₁ 0 T₂

end BlockHermitian

section BlockSpectralBasic

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Sorted eigenvalues of a Hermitian matrix depend only on the matrix, not its proof. -/
theorem IsHermitian.eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl

/-- Negating a Hermitian matrix reverses and negates its decreasing eigenvalue list. -/
theorem IsHermitian.eigenvalues₀_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    hA.neg.eigenvalues₀ i = -hA.eigenvalues₀ i.rev := by
  rw [← hA.neg.eigenvaluesInc_rev_eq_eigenvalues₀, hA.eigenvaluesInc_neg i.rev,
    hA.eigenvaluesInc_def, Fin.rev_rev]

/-- Reindexing a Hermitian matrix by an index equivalence preserves its decreasing eigenvalues. -/
theorem IsHermitian.eigenvalues₀_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A : Matrix ι₁ ι₁ 𝕜} (hA : A.IsHermitian) (e : ι₁ ≃ ι₂)
    (i : Fin (Fintype.card ι₂)) :
    (hA.reindex e).eigenvalues₀ i = hA.eigenvalues₀ (Fin.cast (Fintype.card_congr e).symm i) := by
  have hcard := Fintype.card_congr e
  rw [← (hA.reindex e).eigenvaluesInc_rev_eq_eigenvalues₀, hA.eigenvaluesInc_reindex e i.rev,
    show Fin.cast hcard.symm i.rev = (Fin.cast hcard.symm i).rev from
      Fin.ext (by simp [Fin.val_rev, hcard]), hA.eigenvaluesInc_rev_eq_eigenvalues₀]

/-- Unitary congruence `Uᴴ * A * U` preserves the decreasing eigenvalues of a Hermitian matrix. -/
theorem IsHermitian.eigenvalues₀_conjTranspose_mul_mul_of_unitary {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A U : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hU : Uᴴ * U = 1)
    (i : Fin (Fintype.card ι)) :
    (isHermitian_conjTranspose_mul_mul U hA).eigenvalues₀ i = hA.eigenvalues₀ i := by
  rw [← (isHermitian_conjTranspose_mul_mul U hA).eigenvaluesInc_rev_eq_eigenvalues₀,
    hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU i.rev,
    hA.eigenvaluesInc_rev_eq_eigenvalues₀]

/-- **Block eigenvalue splitting**: the decreasingly sorted eigenvalues of `fromBlocks T₁ 0 0 T₂`
match the disjoint union of the decreasingly sorted eigenvalues of `T₁` and `T₂` via an explicit
index equivalence. -/
theorem IsHermitian.eigenvalues₀_fromBlocks_zero_equiv {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {T₁ : Matrix ι₁ ι₁ 𝕜} {T₂ : Matrix ι₂ ι₂ 𝕜} (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) :
    ∃ e : Fin (Fintype.card (ι₁ ⊕ ι₂)) ≃ Fin (Fintype.card ι₁) ⊕ Fin (Fintype.card ι₂),
      ∀ r, (hT₁.fromBlocks_zero hT₂).eigenvalues₀ r =
        Sum.elim hT₁.eigenvalues₀ hT₂.eigenvalues₀ (e r) := by
  let hT := hT₁.fromBlocks_zero hT₂
  let σ₀ := (finCongr (@Fintype.card_sum ι₁ ι₂ _ _)).trans finSumFinEquiv.symm
  let g := fun r ↦ Sum.elim hT₁.eigenvalues₀ hT₂.eigenvalues₀ (σ₀ r)
  let τ := Tuple.sortDesc g
  have hre_roots : ((Matrix.fromBlocks T₁ 0 0 T₂).charpoly.roots.map RCLike.re) =
      Multiset.map (g ∘ τ) Finset.univ.val := by
    let eL : Fin (Fintype.card ι₁) ↪ Fin (Fintype.card ι₁) ⊕ Fin (Fintype.card ι₂) :=
      ⟨Sum.inl, Sum.inl_injective⟩
    let eR : Fin (Fintype.card ι₂) ↪ Fin (Fintype.card ι₁) ⊕ Fin (Fintype.card ι₂) :=
      ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint (Finset.univ.map eL) (Finset.univ.map eR) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, eL, eR,
          Function.Embedding.coeFn_mk] at h₁ h₂
        obtain ⟨_, rfl⟩ := h₁; cases h₂.choose_spec
    have hval := congrArg Finset.val (show (Finset.univ :
        Finset (Fin (Fintype.card ι₁) ⊕ Fin (Fintype.card ι₂))) =
        (Finset.univ.map eL).disjUnion (Finset.univ.map eR) hdisj from
      Finset.ext fun x ↦ by cases x <;> simp [eL, eR])
    rw [Finset.disjUnion_val, Finset.map_val, Finset.map_val] at hval
    have hσ₀ : Finset.univ.val.map σ₀ = Finset.univ.val := by
      simpa only [Finset.map_val, Equiv.coe_toEmbedding] using congrArg Finset.val
        (show Finset.univ.map σ₀.toEmbedding = Finset.univ from Finset.ext fun _ ↦ by simp)
    have hτ : Finset.univ.val.map τ = Finset.univ.val := by
      simpa only [Finset.map_val, Equiv.coe_toEmbedding] using congrArg Finset.val
        (show Finset.univ.map τ.toEmbedding = Finset.univ from Finset.ext fun _ ↦ by simp)
    rw [charpoly_fromBlocks_zero, Polynomial.roots_mul (mul_ne_zero
        (charpoly_monic T₁).ne_zero (charpoly_monic T₂).ne_zero), Multiset.map_add,
      hT₁.roots_charpoly_eq_eigenvalues₀, hT₂.roots_charpoly_eq_eigenvalues₀,
      Multiset.map_map, Multiset.map_map,
      show (RCLike.re (K := 𝕜)) ∘ (RCLike.ofReal ∘ hT₁.eigenvalues₀) = hT₁.eigenvalues₀ from
        funext fun _ ↦ by simp,
      show (RCLike.re (K := 𝕜)) ∘ (RCLike.ofReal ∘ hT₂.eigenvalues₀) = hT₂.eigenvalues₀ from
        funext fun _ ↦ by simp,
      ← show Multiset.map (Sum.elim hT₁.eigenvalues₀ hT₂.eigenvalues₀) Finset.univ.val =
          Multiset.map hT₁.eigenvalues₀ Finset.univ.val +
            Multiset.map hT₂.eigenvalues₀ Finset.univ.val by
        rw [hval, Multiset.map_add, Multiset.map_map, Multiset.map_map]; rfl,
      ← hσ₀, Multiset.map_map]
    conv_lhs => rw [← hτ, Multiset.map_map]
    rfl
  have hsort : List.ofFn hT.eigenvalues₀ = List.ofFn (g ∘ τ) := by
    rw [← hT.sort_roots_charpoly_eq_eigenvalues₀, hre_roots, Fin.univ_val_map, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact (Tuple.antitone_sortDesc g).sortedGE_ofFn)
  exact ⟨τ.trans σ₀, fun r ↦ congrFun (List.ofFn_inj.mp hsort) r⟩

/-- Every sorted eigenvalue of `fromBlocks T₁ 0 0 T₂` belongs to `Set.range hT₁.eigenvalues ∪
Set.range hT₂.eigenvalues`. -/
theorem IsHermitian.eigenvalues₀_fromBlocks_zero_mem {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {T₁ : Matrix ι₁ ι₁ 𝕜} {T₂ : Matrix ι₂ ι₂ 𝕜} (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian)
    (i : Fin (Fintype.card (ι₁ ⊕ ι₂))) :
    (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i ∈
      Set.range hT₁.eigenvalues ∪ Set.range hT₂.eigenvalues := by
  obtain ⟨e, he⟩ := hT₁.eigenvalues₀_fromBlocks_zero_equiv hT₂
  rw [he i]; rcases h : e i with a | b
  · exact Or.inl ⟨Fintype.equivOfCardEq (Fintype.card_fin _) a,
      hT₁.eigenvalues_apply_equivOfCardEq a⟩
  · exact Or.inr ⟨Fintype.equivOfCardEq (Fintype.card_fin _) b,
      hT₂.eigenvalues_apply_equivOfCardEq b⟩

/-- For a real antitone vector `d : Fin n → ℝ`, the decreasing eigenvalue enumeration of the
embedded diagonal matrix `diagonal fun i ↦ (d i : 𝕜)` recovers `d`. -/
theorem IsHermitian.eigenvalues₀_diagonal_of_antitone {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d)
    (i : Fin (Fintype.card (Fin n))) :
    (isHermitian_diagonal_ofReal (𝕜 := 𝕜) d).eigenvalues₀ i =
      d (Fin.cast (Fintype.card_fin n) i) := by
  set D : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun r ↦ (d r : 𝕜)
  set w := (EuclideanSpace.basisFun (Fin n) 𝕜).reindex (finCongr (Fintype.card_fin n)).symm
  set μ : Fin (Fintype.card (Fin n)) → ℝ := fun r ↦ d (Fin.cast (Fintype.card_fin n) r)
  have hw : ∀ r, D.toEuclideanLin (w r) = (μ r : 𝕜) • w r := fun r ↦ by
    have hs : w r = EuclideanSpace.single (Fin.cast (Fintype.card_fin n) r) (1 : 𝕜) := by
      simp [w, EuclideanSpace.basisFun_apply]
    rw [hs, EuclideanSpace.single]; ext a
    simp only [toLpLin_apply, PiLp.ofLp_single, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
      D, diagonal_mulVec_single, mul_one, Pi.single_apply, μ]
    split_ifs <;> simp
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonal_ofReal (𝕜 := 𝕜) d))
    finrank_euclideanSpace w (fun _ _ hrs ↦ hd (by simpa only [Fin.le_def, Fin.val_cast] using hrs))
    hw) i

private lemma eigenvalues_finOne_diagonal (c : ℝ) {d : Fin 1 → ℝ} (hd : ∀ x, d x = c)
    (hT : (diagonal fun x ↦ (d x : ℝ)).IsHermitian) (x : Fin 1) : hT.eigenvalues x = c := by
  have hx : x = Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))
      ⟨0, by simp⟩ := Subsingleton.elim _ _
  rw [hx, hT.eigenvalues_apply_equivOfCardEq,
    IsHermitian.eigenvalues₀_diagonal_of_antitone (fun a b _ ↦ by rw [hd a, hd b]), hd]

private lemma card_ge_eq_of_antitone_sum_finOne {N : ℕ} {μ : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    {d : ℝ} (e : Fin (N + 1) ≃ Fin N ⊕ Fin 1)
    (he : ∀ r, μ r = Sum.elim α (fun _ : Fin 1 ↦ d) (e r)) {x : ℝ} (hx : d < x) :
    (Finset.univ.filter fun r : Fin (N + 1) ↦ x ≤ μ r).card =
      (Finset.univ.filter fun j : Fin N ↦ x ≤ α j).card := by
  classical
  let f : {r : Fin (N + 1) // x ≤ μ r} → {j : Fin N // x ≤ α j} := fun r ↦
    match h : e r.1 with
    | Sum.inl j => ⟨j, by have hr := r.2; rwa [he r.1, h] at hr⟩
    | Sum.inr _ => False.elim (hx.not_ge (by have hr := r.2; rwa [he r.1, h] at hr))
  let g : {j : Fin N // x ≤ α j} → {r : Fin (N + 1) // x ≤ μ r} := fun j ↦
    ⟨e.symm (Sum.inl j.1), by rw [he, Equiv.apply_symm_apply]; exact j.2⟩
  refine (Fintype.card_subtype _).symm.trans <| (Fintype.card_congr ⟨f, g, ?_, ?_⟩).trans
    (Fintype.card_subtype _)
  · intro r; apply Subtype.ext; dsimp [f]; split
    · next j hj => change e.symm (Sum.inl j) = r.1; rw [← hj, Equiv.symm_apply_apply]
    · next _ hb => exact False.elim (hx.not_ge (by have hr := r.2; rwa [he r.1, hb] at hr))
  · intro j; apply Subtype.ext; dsimp [g, f]
    have h' : e (e.symm (Sum.inl j.1)) = Sum.inl j.1 := Equiv.apply_symm_apply e _
    split
    · next j' hj' => change j' = j.1; rw [h'] at hj'; exact Sum.inl.inj hj'.symm
    · next _ hb => exfalso; rw [h'] at hb; cases hb

private lemma le_of_card_le_antitone {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f) {x : ℝ}
    (k : Fin N) (hcnt : k.1 + 1 ≤ (Finset.univ.filter fun j : Fin N ↦ x ≤ f j).card) :
    x ≤ f k := by
  classical
  by_contra! hlt
  have hsub : (Finset.univ.filter fun j : Fin N ↦ x ≤ f j) ⊆
      Finset.image (Fin.castLE k.2.le) (Finset.univ : Finset (Fin k.1)) := by
    intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjk : j < k := by by_contra! hge; exact absurd (hj.trans (hf hge)) hlt.not_ge
    exact Finset.mem_image.mpr ⟨⟨j.1, hjk⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hle := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_fin k.1))
  omega

private lemma card_le_of_antitone {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f) (k : Fin N) :
    k.1 + 1 ≤ (Finset.univ.filter fun j : Fin N ↦ f k ≤ f j).card := by
  classical
  have hsub : Finset.image (Fin.castLE k.2) (Finset.univ : Finset (Fin (k.1 + 1))) ⊆
      (Finset.univ.filter fun j : Fin N ↦ f k ≤ f j) := by
    intro j hj; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hf (by rw [Fin.le_def]; dsimp; omega)
  simpa only [Finset.card_image_of_injective _ (Fin.castLE_injective _),
    Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub

/-- Bordering a Hermitian matrix `T₁` by a single real scalar block `d < hT₁.eigenvalues₀ k`
preserves the `k`-th decreasing eigenvalue. -/
theorem IsHermitian.eigenvalues₀_fromBlocks_finOne_eq {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    {T₁ : Matrix ι₁ ι₁ 𝕜} (hT₁ : T₁.IsHermitian) {d : ℝ} (k : Fin (Fintype.card ι₁))
    (hdk : d < hT₁.eigenvalues₀ k) :
    (hT₁.fromBlocks_zero (isHermitian_diagonal_ofReal (𝕜 := 𝕜) (fun _ : Fin 1 ↦ d))).eigenvalues₀
        (Fin.castLE (by rw [Fintype.card_sum]; exact Nat.le_add_right _ _) k) =
      hT₁.eigenvalues₀ k := by
  set hT₂ := isHermitian_diagonal_ofReal (𝕜 := 𝕜) (fun _ : Fin 1 ↦ d)
  set hT := hT₁.fromBlocks_zero hT₂
  have hd2 : ∀ b : Fin (Fintype.card (Fin 1)), hT₂.eigenvalues₀ b = d := fun b ↦
    IsHermitian.eigenvalues₀_diagonal_of_antitone (fun _ _ _ ↦ le_rfl) b
  obtain ⟨e₀, he₀⟩ := hT₁.eigenvalues₀_fromBlocks_zero_equiv hT₂
  have hcs : Fintype.card (ι₁ ⊕ Fin 1) = Fintype.card ι₁ + 1 := by simp [Fintype.card_sum]
  set μ : Fin (Fintype.card ι₁ + 1) → ℝ := fun r ↦ hT.eigenvalues₀ (Fin.cast hcs.symm r)
  have hμ_anti : Antitone μ := fun _ _ hab ↦
    hT.eigenvalues₀_antitone (by simpa only [Fin.le_def, Fin.val_cast] using hab)
  set e := ((finCongr hcs.symm).trans e₀).trans
    (Equiv.sumCongr (Equiv.refl _) (finCongr (Fintype.card_fin 1)))
  have he : ∀ r, μ r = Sum.elim hT₁.eigenvalues₀ (fun _ : Fin 1 ↦ d) (e r) := fun r ↦ by
    simp only [μ, e, Equiv.trans_apply, finCongr_apply, he₀, Equiv.sumCongr_apply]
    rcases e₀ (Fin.cast hcs.symm r) with a | b <;> simp [hd2]
  set k' : Fin (Fintype.card ι₁ + 1) := Fin.castLE (Nat.le_add_right _ _) k
  rw [show hT.eigenvalues₀ (Fin.castLE (by rw [Fintype.card_sum]; exact Nat.le_add_right _ _) k) =
      μ k' from congrArg hT.eigenvalues₀ (Fin.ext rfl)]
  have hlow : hT₁.eigenvalues₀ k ≤ μ k' := le_of_card_le_antitone hμ_anti k' (by
    simpa [k', card_ge_eq_of_antitone_sum_finOne e he hdk] using
      card_le_of_antitone hT₁.eigenvalues₀_antitone k)
  exact le_antisymm (le_of_card_le_antitone hT₁.eigenvalues₀_antitone k (by
    simpa [k', ← card_ge_eq_of_antitone_sum_finOne e he (hdk.trans_le hlow)] using
      card_le_of_antitone hμ_anti k')) hlow

/-- Negating a `Fin n × Fin n` Hermitian matrix and reindexing by `Fin.revPerm` reverses and
negates its decreasing eigenvalue enumeration. -/
theorem IsHermitian.eigenvalues₀_neg_reindex_rev {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin n))) :
    (hA.neg.reindex Fin.revPerm).eigenvalues₀ i = -hA.eigenvalues₀ i.rev := by
  rw [hA.neg.eigenvalues₀_reindex Fin.revPerm i, hA.eigenvalues₀_neg]; simp

end BlockSpectralBasic

/-! ### 2. Block Off-Diagonal L2 Operator Norm -/

section OffDiagNorm

open scoped Matrix.Norms.L2Operator

variable {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Under `Matrix.Norms.L2Operator`, `‖fromBlocks 0 Eᴴ E 0‖ ≤ ‖E‖`. -/
theorem l2_opNorm_fromBlocks_offDiag_le (E : Matrix ι₂ ι₁ 𝕜) :
    ‖fromBlocks (0 : Matrix ι₁ ι₁ 𝕜) Eᴴ E 0‖ ≤ ‖E‖ := by
  let M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 := fromBlocks 0 Eᴴ E 0
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg E) fun x ↦ ?_
  let x₁ : EuclideanSpace 𝕜 ι₁ := WithLp.toLp 2 (x ∘ Sum.inl)
  let x₂ : EuclideanSpace 𝕜 ι₂ := WithLp.toLp 2 (x ∘ Sum.inr)
  have hx_sq : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₁, x₂, Function.comp_apply]
  have hMx : ((toEuclideanLin.trans LinearMap.toContinuousLinearMap) M x) =
      WithLp.toLp 2 (Sum.elim (Eᴴ *ᵥ x₂.ofLp) (E *ᵥ x₁.ofLp)) := by
    ext (i | j) <;> simp [M, fromBlocks_mulVec, x₁, x₂, toLpLin_apply]
  have hMx_sq : ‖(toEuclideanLin.trans LinearMap.toContinuousLinearMap) M x‖ ^ 2 =
      ‖(EuclideanSpace.equiv ι₁ 𝕜).symm (Eᴴ *ᵥ x₂.ofLp)‖ ^ 2 +
        ‖(EuclideanSpace.equiv ι₂ 𝕜).symm (E *ᵥ x₁.ofLp)‖ ^ 2 := by
    rw [hMx]; simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have h1 : ‖(EuclideanSpace.equiv ι₁ 𝕜).symm (Eᴴ *ᵥ x₂.ofLp)‖ ≤ ‖E‖ * ‖x₂‖ := by
    simpa only [l2_opNorm_conjTranspose] using Eᴴ.l2_opNorm_mulVec x₂
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg E) (norm_nonneg x))).mp ?_
  rw [hMx_sq, mul_pow, hx_sq]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
    pow_le_pow_left₀ (norm_nonneg _) (E.l2_opNorm_mulVec x₁) 2]

/-- Under `Matrix.Norms.L2Operator`, `‖fromBlocks 0 Eᴴ E 0‖ = ‖E‖`. -/
@[simp] theorem l2_opNorm_fromBlocks_offDiag (E : Matrix ι₂ ι₁ 𝕜) :
    ‖fromBlocks (0 : Matrix ι₁ ι₁ 𝕜) Eᴴ E 0‖ = ‖E‖ := by
  refine le_antisymm (l2_opNorm_fromBlocks_offDiag_le E) ?_
  let M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 := fromBlocks 0 Eᴴ E 0
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x₁ ↦ ?_
  let x : EuclideanSpace 𝕜 (ι₁ ⊕ ι₂) := WithLp.toLp 2 (Sum.elim x₁.ofLp (0 : ι₂ → 𝕜))
  have hx_norm : ‖x‖ = ‖x₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x]
  have hMx : ‖(toEuclideanLin.trans LinearMap.toContinuousLinearMap) E x₁‖ ≤
      ‖(EuclideanSpace.equiv (ι₁ ⊕ ι₂) 𝕜).symm (M *ᵥ x.ofLp)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [show M *ᵥ x.ofLp = Sum.elim (0 : ι₁ → 𝕜) (E *ᵥ x₁.ofLp) by
      ext (i | j) <;> simp [M, fromBlocks_mulVec, x]]
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, toLpLin_apply]
  exact hMx.trans ((M.l2_opNorm_mulVec x).trans_eq (by rw [hx_norm]))

/-- For a single-row real matrix `E : Matrix (Fin 1) (Fin m) ℝ`, `‖E‖ ^ 2 = ∑ j, (E 0 j) ^ 2`
under `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_finOne_row_sq {m : ℕ} (E : Matrix (Fin 1) (Fin m) ℝ) :
    ‖E‖ ^ 2 = ∑ j : Fin m, (E 0 j) ^ 2 := by
  have hsq : ‖E‖ ^ 2 = ‖E * Eᴴ‖ := by
    rw [pow_two, ← l2_opNorm_conjTranspose E, ← l2_opNorm_conjTranspose_mul_self Eᴴ,
      conjTranspose_conjTranspose]
  have hdiag : E * Eᴴ = diagonal (fun _ : Fin 1 ↦ ∑ j : Fin m, (E 0 j) ^ 2) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, sq]
  have hnonneg : 0 ≤ ∑ j : Fin m, (E 0 j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hsq, hdiag, l2_opNorm_diagonal]; simp [Real.norm_eq_abs, abs_of_nonneg hnonneg]

end OffDiagNorm

/-! ### 3. Li–Li Spectral Gap and Perturbation Bound Function -/

section BlockEigenGap

variable {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] {T₁ : Matrix ι₁ ι₁ 𝕜} {T₂ : Matrix ι₂ ι₂ 𝕜}

/-- The Li–Li block spectral gap at index `i` of `fromBlocks T₁ 0 0 T₂`: the maximum distance from
`(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i` to the spectra of `T₁` and `T₂`. -/
noncomputable def IsHermitian.blockEigenGap (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian)
    (i : Fin (Fintype.card (ι₁ ⊕ ι₂))) : ℝ :=
  max ((Finset.univ : Finset ι₁).inf' Finset.univ_nonempty
      fun a ↦ |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i - hT₁.eigenvalues a|)
    ((Finset.univ : Finset ι₂).inf' Finset.univ_nonempty
      fun b ↦ |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i - hT₂.eigenvalues b|)

/-- Definitional expansion of `Matrix.IsHermitian.blockEigenGap`. -/
theorem IsHermitian.blockEigenGap_def (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian)
    (i : Fin (Fintype.card (ι₁ ⊕ ι₂))) :
    hT₁.blockEigenGap hT₂ i =
      max ((Finset.univ : Finset ι₁).inf' Finset.univ_nonempty
          fun a ↦ |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i - hT₁.eigenvalues a|)
        ((Finset.univ : Finset ι₂).inf' Finset.univ_nonempty
          fun b ↦ |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i - hT₂.eigenvalues b|) := rfl

/-- `Matrix.IsHermitian.blockEigenGap` is nonnegative. -/
theorem IsHermitian.blockEigenGap_nonneg (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian)
    (i : Fin (Fintype.card (ι₁ ⊕ ι₂))) : 0 ≤ hT₁.blockEigenGap hT₂ i :=
  le_max_of_le_left (Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _)

/-- When `(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i` is an eigenvalue of `T₁`, `blockEigenGap`
equals its minimum distance to the eigenvalues of `T₂`. -/
theorem IsHermitian.blockEigenGap_eq_inf'_right_of_mem_left (hT₁ : T₁.IsHermitian)
    (hT₂ : T₂.IsHermitian) {i : Fin (Fintype.card (ι₁ ⊕ ι₂))}
    (hi : (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i ∈ Set.range hT₁.eigenvalues) :
    hT₁.blockEigenGap hT₂ i = (Finset.univ : Finset ι₂).inf' Finset.univ_nonempty
        fun b ↦ |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i - hT₂.eigenvalues b| := by
  obtain ⟨a₀, ha₀⟩ := hi
  rw [blockEigenGap_def, show (Finset.univ : Finset ι₁).inf' Finset.univ_nonempty
      (fun a ↦ |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i - hT₁.eigenvalues a|) = 0 from
      le_antisymm ((Finset.inf'_le _ (Finset.mem_univ a₀)).trans_eq (by simp [ha₀]))
        (Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _),
    max_eq_right (Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _)]

/-- When `(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i` is an eigenvalue of `T₂`, `blockEigenGap`
equals its minimum distance to the eigenvalues of `T₁`. -/
theorem IsHermitian.blockEigenGap_eq_inf'_left_of_mem_right (hT₁ : T₁.IsHermitian)
    (hT₂ : T₂.IsHermitian) {i : Fin (Fintype.card (ι₁ ⊕ ι₂))}
    (hi : (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i ∈ Set.range hT₂.eigenvalues) :
    hT₁.blockEigenGap hT₂ i = (Finset.univ : Finset ι₁).inf' Finset.univ_nonempty
        fun a ↦ |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i - hT₁.eigenvalues a| := by
  obtain ⟨b₀, hb₀⟩ := hi
  rw [blockEigenGap_def, show (Finset.univ : Finset ι₂).inf' Finset.univ_nonempty
      (fun b ↦ |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i - hT₂.eigenvalues b|) = 0 from
      le_antisymm ((Finset.inf'_le _ (Finset.mem_univ b₀)).trans_eq (by simp [hb₀]))
        (Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _),
    max_eq_left (Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _)]

/-- Swapping the two blocks preserves `blockEigenGap` (up to the canonical index cast). -/
theorem IsHermitian.blockEigenGap_comm (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian)
    (i : Fin (Fintype.card (ι₁ ⊕ ι₂))) :
    hT₂.blockEigenGap hT₁ (Fin.cast (Fintype.card_congr (Equiv.sumComm ι₁ ι₂)) i) =
      hT₁.blockEigenGap hT₂ i := by
  have heig : (hT₂.fromBlocks_zero hT₁).eigenvalues₀
        (Fin.cast (Fintype.card_congr (Equiv.sumComm ι₁ ι₂)) i) =
      (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i := by
    rw [eigenvalues₀_congr (show Matrix.fromBlocks T₂ (0 : Matrix ι₂ ι₁ 𝕜) 0 T₁ =
          (Matrix.fromBlocks T₁ (0 : Matrix ι₁ ι₂ 𝕜) 0 T₂).reindex (Equiv.sumComm ι₁ ι₂)
            (Equiv.sumComm ι₁ ι₂) by ext (a | b) (c | d) <;> simp)
        (hT₂.fromBlocks_zero hT₁) ((hT₁.fromBlocks_zero hT₂).reindex (Equiv.sumComm ι₁ ι₂)),
      (hT₁.fromBlocks_zero hT₂).eigenvalues₀_reindex (Equiv.sumComm ι₁ ι₂)]
    exact congrArg _ (Fin.ext rfl)
  rw [blockEigenGap_def, blockEigenGap_def, heig, max_comm]

private lemma inf'_abs_sub_neg_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (x : ℝ) :
    (Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun a ↦ |(-x) - hA.neg.eigenvalues a|) =
      (Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun a ↦ |x - hA.eigenvalues a|) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let σ : ι ≃ ι := e.symm.trans (Fin.revPerm.trans e)
  have hperm : ∀ a : ι, hA.neg.eigenvalues a = -hA.eigenvalues (σ a) := fun a ↦ by
    conv_lhs => rw [← e.apply_symm_apply a]
    rw [hA.neg.eigenvalues_apply_equivOfCardEq, hA.eigenvalues₀_neg]
    dsimp [σ]; rw [Fin.revPerm_apply, hA.eigenvalues_apply_equivOfCardEq]
  refine le_antisymm
    (Finset.le_inf' _ _ fun a _ ↦ (Finset.inf'_le _ (Finset.mem_univ (σ.symm a))).trans_eq <| by
      rw [hperm (σ.symm a), Equiv.apply_symm_apply, sub_neg_eq_add, ← neg_sub, abs_neg]; ring_nf)
    (Finset.le_inf' _ _ fun a _ ↦ (Finset.inf'_le _ (Finset.mem_univ (σ a))).trans_eq <| by
      rw [hperm a, sub_neg_eq_add, ← neg_sub, abs_neg]; ring_nf)

/-- Negating both blocks reverses the index `i ↦ i.rev` in `blockEigenGap`. -/
theorem IsHermitian.blockEigenGap_neg (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian)
    (i : Fin (Fintype.card (ι₁ ⊕ ι₂))) :
    hT₁.neg.blockEigenGap hT₂.neg i.rev = hT₁.blockEigenGap hT₂ i := by
  have heig : (hT₁.neg.fromBlocks_zero hT₂.neg).eigenvalues₀ i.rev =
      -((hT₁.fromBlocks_zero hT₂).eigenvalues₀ i) := by
    rw [eigenvalues₀_congr (show Matrix.fromBlocks (-T₁) (0 : Matrix ι₁ ι₂ 𝕜) 0 (-T₂) =
          -(Matrix.fromBlocks T₁ 0 0 T₂) by simp only [fromBlocks_neg, neg_zero])
        (hT₁.neg.fromBlocks_zero hT₂.neg) (hT₁.fromBlocks_zero hT₂).neg,
      (hT₁.fromBlocks_zero hT₂).eigenvalues₀_neg i.rev, Fin.rev_rev]
  rw [blockEigenGap_def, blockEigenGap_def, heig, inf'_abs_sub_neg_eq hT₁, inf'_abs_sub_neg_eq hT₂]

end BlockEigenGap

section LiLiBound

/-- The Li–Li eigenvalue perturbation bound `2 * r ^ 2 / (η + √(η ^ 2 + 4 * r ^ 2))`. -/
noncomputable def liLiBound (η r : ℝ) : ℝ := 2 * r ^ 2 / (η + Real.sqrt (η ^ 2 + 4 * r ^ 2))

/-- Definitional expansion of `Matrix.liLiBound`. -/
theorem liLiBound_def (η r : ℝ) :
    liLiBound η r = 2 * r ^ 2 / (η + Real.sqrt (η ^ 2 + 4 * r ^ 2)) := rfl

/-- `Matrix.liLiBound` is always nonnegative. -/
theorem liLiBound_nonneg (η r : ℝ) : 0 ≤ liLiBound η r := by
  have hsq : |η| ≤ Real.sqrt (η ^ 2 + 4 * r ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  exact div_nonneg (by positivity) (by linarith [neg_abs_le η])

/-- At zero spectral gap `η = 0`, `liLiBound 0 r = |r|` (reducing to Weyl's bound). -/
@[simp, grind =] theorem liLiBound_zero_left (r : ℝ) : liLiBound 0 r = |r| := by
  rw [liLiBound_def, zero_pow two_ne_zero, zero_add, zero_add,
    show 4 * r ^ 2 = (2 * |r|) ^ 2 by rw [mul_pow, sq_abs]; ring, Real.sqrt_sq (by positivity)]
  by_cases hr : r = 0
  · simp [hr]
  · have ha : 0 < |r| := abs_pos.mpr hr; rw [← sq_abs r]; field_simp

/-- At zero perturbation `r = 0`, `liLiBound η 0 = 0`. -/
@[simp, grind =] theorem liLiBound_zero_right (η : ℝ) : liLiBound η 0 = 0 := by
  simp [liLiBound_def]

/-- `liLiBound` is even in its second argument. -/
@[simp, grind =] theorem liLiBound_neg_right (η r : ℝ) : liLiBound η (-r) = liLiBound η r := by
  simp [liLiBound_def]

/-- `liLiBound` depends on `r` only through `|r|`. -/
@[simp, grind =] theorem liLiBound_abs_right (η r : ℝ) : liLiBound η |r| = liLiBound η r := by
  simp [liLiBound_def]

/-- Rationalized difference form of `liLiBound` for `0 ≤ η`:
`liLiBound η r = (√(η ^ 2 + 4 * r ^ 2) - η) / 2`. -/
theorem liLiBound_eq_sqrt_sub_div {η : ℝ} (hη : 0 ≤ η) (r : ℝ) :
    liLiBound η r = (Real.sqrt (η ^ 2 + 4 * r ^ 2) - η) / 2 := by
  rw [liLiBound_def]
  by_cases h0 : η + Real.sqrt (η ^ 2 + 4 * r ^ 2) = 0
  · have hsqrt0 : Real.sqrt (η ^ 2 + 4 * r ^ 2) = 0 := by
      linarith [Real.sqrt_nonneg (η ^ 2 + 4 * r ^ 2)]
    simp [show η = 0 by linarith, show r = 0 by
      nlinarith [(Real.sqrt_eq_zero (by positivity)).mp hsqrt0]]
  · have hpos : 0 < η + Real.sqrt (η ^ 2 + 4 * r ^ 2) := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_eq_div_iff hpos.ne' two_ne_zero]
    nlinarith [Real.sq_sqrt (show 0 ≤ η ^ 2 + 4 * r ^ 2 by positivity)]

/-- Quadratic identity for `liLiBound`: when `0 ≤ η`,
`liLiBound η r ^ 2 + η * liLiBound η r = r ^ 2`. -/
theorem liLiBound_sq_add_mul {η : ℝ} (hη : 0 ≤ η) (r : ℝ) :
    liLiBound η r ^ 2 + η * liLiBound η r = r ^ 2 := by
  rw [liLiBound_eq_sqrt_sub_div hη]
  linarith [Real.sq_sqrt (show 0 ≤ η ^ 2 + 4 * r ^ 2 by positivity)]

/-- Equivalence characterizing upper bounds on `liLiBound` for `0 ≤ η` and `0 ≤ ε`:
`liLiBound η r ≤ ε ↔ r ^ 2 ≤ ε * η + ε ^ 2`. -/
theorem liLiBound_le_iff {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε) (r : ℝ) :
    liLiBound η r ≤ ε ↔ r ^ 2 ≤ ε * η + ε ^ 2 := by
  set δ := liLiBound η r; have hδ := liLiBound_nonneg η r
  have hquad := liLiBound_sq_add_mul hη r
  refine ⟨fun hle ↦ by rw [← hquad]; nlinarith, fun hle ↦ ?_⟩
  by_contra! hlt
  nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < δ + ε + η by linarith)]

/-- Monotonicity of `liLiBound η` in `0 ≤ r` for fixed `0 ≤ η`. -/
theorem liLiBound_mono_right {η r₁ r₂ : ℝ} (hη : 0 ≤ η) (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    liLiBound η r₁ ≤ liLiBound η r₂ := by
  rw [liLiBound_le_iff hη (liLiBound_nonneg η r₂)]
  nlinarith [pow_le_pow_left₀ hr₁ h 2, liLiBound_sq_add_mul hη r₂]

/-- Antitonicity of `liLiBound · r` in the nonnegative spectral gap `0 ≤ η`. -/
theorem liLiBound_antitone_left {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (h : η₁ ≤ η₂) (r : ℝ) :
    liLiBound η₂ r ≤ liLiBound η₁ r := by
  rw [liLiBound_le_iff (hη₁.trans h) (liLiBound_nonneg η₁ r)]
  nlinarith [mul_le_mul_of_nonneg_left h (liLiBound_nonneg η₁ r), liLiBound_sq_add_mul hη₁ r]

/-- Comparison with Weyl's bound: `liLiBound η r ≤ |r|` whenever `0 ≤ η`. -/
theorem liLiBound_le_abs {η : ℝ} (hη : 0 ≤ η) (r : ℝ) : liLiBound η r ≤ |r| := by
  simpa only [liLiBound_zero_left] using liLiBound_antitone_left le_rfl hη r

/-- Strict improvement over Weyl's bound whenever `0 < η` and `r ≠ 0`. -/
theorem liLiBound_lt_abs_of_pos {η r : ℝ} (hη : 0 < η) (hr : r ≠ 0) : liLiBound η r < |r| := by
  rw [liLiBound_def]; have ha : 0 < |r| := abs_pos.mpr hr
  have h4 : 2 * |r| ≤ Real.sqrt (η ^ 2 + 4 * r ^ 2) := by
    rw [show 2 * |r| = Real.sqrt (4 * r ^ 2) by
      rw [show 4 * r ^ 2 = (2 * |r|) ^ 2 by rw [mul_pow, sq_abs]; ring,
        Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg η))
  calc 2 * r ^ 2 / (η + Real.sqrt (η ^ 2 + 4 * r ^ 2)) < 2 * r ^ 2 / (2 * |r|) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    _ = |r| := by rw [← sq_abs r]; field_simp

/-- Simplification of `liLiBound η (√s)` when `0 ≤ s`. -/
theorem liLiBound_sqrt_of_nonneg (η : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    liLiBound η (Real.sqrt s) = 2 * s / (η + Real.sqrt (η ^ 2 + 4 * s)) := by
  rw [liLiBound_def, Real.sq_sqrt hs]

end LiLiBound

/-! ### 4. Li–Li Block Eigenvalue Perturbation Theorem -/

section LiLiTheorem

section ScopedL2Op

open scoped Matrix.Norms.L2Operator

private lemma re_inner_diagonal_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {c : ℝ} (hd : ∀ a, d a ≤ c) (z : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪(diagonal fun a ↦ (d a : 𝕜)).toEuclideanLin z, z⟫_𝕜 ≤ c * ‖z‖ ^ 2 := by
  rw [re_inner_toEuclideanLin_diagonal_apply_self d z, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ ↦
    (mul_le_mul_of_nonneg_left (hd a) (sq_nonneg _)).trans_eq (mul_comm _ _)

section BlockInner

variable {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

private lemma inner_submatrix_block_le {α : ι₁ → ℝ} {β : ι₂ → ℝ} (E : Matrix ι₂ ι₁ 𝕜)
    {s η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) (hquad : δ ^ 2 + η * δ = ‖E‖ ^ 2)
    (S₁ : Set ι₁) (S₂ : Set ι₂) [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    (hS₁ : ∀ a : S₁, α a.1 ≤ s) (hS₂ : ∀ b : S₂, β b.1 ≤ s - η) :
    let A : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 :=
      fromBlocks (diagonal fun a ↦ (α a : 𝕜)) Eᴴ E (diagonal fun b ↦ (β b : 𝕜))
    let f : S₁ ⊕ S₂ ↪ ι₁ ⊕ ι₂ := ⟨Sum.map Subtype.val Subtype.val,
      Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩⟩
    ∀ z : EuclideanSpace 𝕜 (S₁ ⊕ S₂),
      RCLike.re ⟪(A.submatrix f f).toEuclideanLin z, z⟫_𝕜 ≤ (s + δ) * ‖z‖ ^ 2 := by
  intro A f z
  let z₁ : EuclideanSpace 𝕜 S₁ := WithLp.toLp 2 (z ∘ Sum.inl)
  let z₂ : EuclideanSpace 𝕜 S₂ := WithLp.toLp 2 (z ∘ Sum.inr)
  let D₁' : Matrix S₁ S₁ 𝕜 := diagonal fun a : S₁ ↦ (α a.1 : 𝕜)
  let D₂' : Matrix S₂ S₂ 𝕜 := diagonal fun b : S₂ ↦ (β b.1 : 𝕜)
  let E' : Matrix S₂ S₁ 𝕜 := E.submatrix Subtype.val Subtype.val
  have hsplit : ⟪(A.submatrix f f).toEuclideanLin z, z⟫_𝕜 =
      ⟪D₁'.toEuclideanLin z₁, z₁⟫_𝕜 + ⟪E'ᴴ.toEuclideanLin z₂, z₁⟫_𝕜 +
        ⟪E'.toEuclideanLin z₁, z₂⟫_𝕜 + ⟪D₂'.toEuclideanLin z₂, z₂⟫_𝕜 := by
    rw [show A.submatrix f f = fromBlocks D₁' E'ᴴ E' D₂' by
      ext (a | b) (c | d) <;> simp [A, f, D₁', D₂', E', diagonal_apply, Subtype.ext_iff]]
    have hmul : (fromBlocks D₁' E'ᴴ E' D₂') *ᵥ z.ofLp =
        Sum.elim (D₁' *ᵥ z₁.ofLp + E'ᴴ *ᵥ z₂.ofLp) (E' *ᵥ z₁.ofLp + D₂' *ᵥ z₂.ofLp) := by
      simpa only [z₁, z₂] using fromBlocks_mulVec D₁' E'ᴴ E' D₂' z.ofLp
    simp only [PiLp.inner_apply, toLpLin_apply, hmul, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.add_apply, inner_add_left, Finset.sum_add_distrib, z₁, z₂,
      Function.comp_apply]
    ring
  have hE'_norm : ‖E'.toEuclideanLin z₁‖ ≤ ‖E‖ * ‖z₁‖ := by
    let emb₁ : S₁ ↪ ι₁ := ⟨Subtype.val, Subtype.val_injective⟩
    let emb₂ : S₂ ↪ ι₂ := ⟨Subtype.val, Subtype.val_injective⟩
    let w₁ : EuclideanSpace 𝕜 ι₁ := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 emb₁ z₁
    have hle_ext : ‖E'.toEuclideanLin z₁‖ ≤ ‖(EuclideanSpace.equiv ι₂ 𝕜).symm (E *ᵥ w₁.ofLp)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, toLpLin_apply]
      calc ∑ b : S₂, ‖(E' *ᵥ z₁.ofLp) b‖ ^ 2
          = ∑ b : S₂, ‖(E *ᵥ w₁.ofLp) (emb₂ b)‖ ^ 2 := Finset.sum_congr rfl fun b _ ↦ by
            simp only [mulVec, dotProduct, E', submatrix_apply]
            have hc := (LinearIsometry.sum_mul_piLpExtendByZero emb₁ z₁ (E b.1)).symm
            rw [show (∑ x : S₁, E b.1 x.1 * z₁.ofLp x) = ∑ x, E b.1 x * w₁.ofLp x by
              simpa [w₁, emb₁] using hc]; rfl
        _ = ∑ b ∈ (Finset.univ : Finset S₂).map emb₂, ‖(E *ᵥ w₁.ofLp) b‖ ^ 2 :=
            (Finset.sum_map Finset.univ emb₂ (fun b ↦ ‖(E *ᵥ w₁.ofLp) b‖ ^ 2)).symm
        _ ≤ ∑ b : ι₂, ‖(E *ᵥ w₁.ofLp) b‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    exact hle_ext.trans ((E.l2_opNorm_mulVec w₁).trans_eq (by rw [LinearIsometry.norm_map]))
  have hcross_eq : RCLike.re ⟪E'ᴴ.toEuclideanLin z₂, z₁⟫_𝕜 =
      RCLike.re ⟪E'.toEuclideanLin z₁, z₂⟫_𝕜 := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      ← inner_conj_symm, RCLike.conj_re]
  have hre_cross : RCLike.re ⟪E'.toEuclideanLin z₁, z₂⟫_𝕜 ≤ ‖E‖ * ‖z₁‖ * ‖z₂‖ :=
    (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hE'_norm (norm_nonneg z₂)))
  have hre_all : RCLike.re ⟪(A.submatrix f f).toEuclideanLin z, z⟫_𝕜 ≤
      s * ‖z₁‖ ^ 2 + 2 * ‖E‖ * ‖z₁‖ * ‖z₂‖ + (s - η) * ‖z₂‖ ^ 2 := by
    rw [hsplit, map_add, map_add, map_add, hcross_eq]
    linarith [re_inner_diagonal_le hS₁ z₁, re_inner_diagonal_le hS₂ z₂]
  have hquad_nn : 0 ≤ δ * ‖z₁‖ ^ 2 - 2 * ‖E‖ * ‖z₁‖ * ‖z₂‖ + (η + δ) * ‖z₂‖ ^ 2 := by
    refine (mul_nonneg_iff_of_pos_left (show 0 < η + δ by linarith)).mp ?_
    rw [show (η + δ) * (δ * ‖z₁‖ ^ 2 - 2 * ‖E‖ * ‖z₁‖ * ‖z₂‖ + (η + δ) * ‖z₂‖ ^ 2) =
        ((η + δ) * ‖z₂‖ - ‖E‖ * ‖z₁‖) ^ 2 + (δ ^ 2 + η * δ - ‖E‖ ^ 2) * ‖z₁‖ ^ 2 by ring,
      hquad, sub_self, zero_mul, add_zero]
    exact sq_nonneg _
  have hz_sq : ‖z‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, z₁, z₂, Function.comp_apply]
  rw [hz_sq]; linarith

private lemma card_le_sub_eigenvalues_fromBlocks {T₁ : Matrix ι₁ ι₁ 𝕜} {T₂ : Matrix ι₂ ι₂ 𝕜}
    (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (i : Fin (Fintype.card (ι₁ ⊕ ι₂))) :
    Fintype.card (ι₁ ⊕ ι₂) - i.1 ≤
      Fintype.card ({a : ι₁ | hT₁.eigenvalues a ≤ (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i} ⊕
        {b : ι₂ | hT₂.eigenvalues b ≤ (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i}) := by
  classical
  set s := (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i
  obtain ⟨e₀, he₀⟩ := hT₁.eigenvalues₀_fromBlocks_zero_equiv hT₂
  let e := e₀.trans (Equiv.sumCongr (Fintype.equivOfCardEq (Fintype.card_fin _))
    (Fintype.equivOfCardEq (Fintype.card_fin _)))
  have he : ∀ r, (hT₁.fromBlocks_zero hT₂).eigenvalues₀ r =
      Sum.elim hT₁.eigenvalues hT₂.eigenvalues (e r) := fun r ↦ by
    rw [he₀ r]; rcases h : e₀ r with a | b <;> simp [e, h]
  let idx (t : Fin (Fintype.card (ι₁ ⊕ ι₂) - i.1)) : Fin (Fintype.card (ι₁ ⊕ ι₂)) :=
    ⟨i.1 + t.1, by have := t.2; omega⟩
  have hle_s (t) : (hT₁.fromBlocks_zero hT₂).eigenvalues₀ (idx t) ≤ s :=
    (hT₁.fromBlocks_zero hT₂).eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [idx]; omega)
  let g : Fin (Fintype.card (ι₁ ⊕ ι₂) - i.1) →
      {a : ι₁ | hT₁.eigenvalues a ≤ s} ⊕ {b : ι₂ | hT₂.eigenvalues b ≤ s} := fun t ↦
    match h : e (idx t) with
    | Sum.inl a => Sum.inl ⟨a, by change hT₁.eigenvalues a ≤ s; simpa [he, h] using hle_s t⟩
    | Sum.inr b => Sum.inr ⟨b, by change hT₂.eigenvalues b ≤ s; simpa [he, h] using hle_s t⟩
  have hg_inj : Function.Injective g := fun t₁ t₂ ht ↦ by
    dsimp [g] at ht
    split at ht <;> split at ht
    · next a₁ h₁ a₂ h₂ =>
        have ha : a₁ = a₂ := congrArg Subtype.val (Sum.inl.inj ht)
        exact Fin.ext (by
          have := congrArg Fin.val (e.injective (h₁.trans (ha ▸ h₂.symm)))
          dsimp [idx] at this; omega)
    · cases ht
    · cases ht
    · next b₁ h₁ b₂ h₂ =>
        have hb : b₁ = b₂ := congrArg Subtype.val (Sum.inr.inj ht)
        exact Fin.ext (by
          have := congrArg Fin.val (e.injective (h₁.trans (hb ▸ h₂.symm)))
          dsimp [idx] at this; omega)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg_inj

end BlockInner

section LiLiCore

variable {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]

private lemma eigenvalues₀_fromBlocks_conjTranspose_le_core {T₁ : Matrix ι₁ ι₁ 𝕜}
    {T₂ : Matrix ι₂ ι₂ 𝕜} (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (E : Matrix ι₂ ι₁ 𝕜)
    (i : Fin (Fintype.card (ι₁ ⊕ ι₂))) (hgap : 0 < hT₁.blockEigenGap hT₂ i)
    (hmem : (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i ∈ Set.range hT₁.eigenvalues) :
    (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i ≤
      (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i + liLiBound (hT₁.blockEigenGap hT₂ i) ‖E‖ := by
  classical
  set s := (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i
  set η := hT₁.blockEigenGap hT₂ i
  set δ := liLiBound η ‖E‖
  have hS₂_bd : ∀ b : ι₂, hT₂.eigenvalues b ≤ s → hT₂.eigenvalues b ≤ s - η := fun b hb ↦ by
    have hdist : η ≤ |s - hT₂.eigenvalues b| := by
      rw [show η = _ from hT₁.blockEigenGap_eq_inf'_right_of_mem_left hT₂ hmem]
      exact Finset.inf'_le _ (Finset.mem_univ b)
    rw [abs_of_nonneg (sub_nonneg.mpr hb)] at hdist; linarith
  let U₁ := hT₁.eigenvectorUnitary; let U₂ := hT₂.eigenvectorUnitary
  let U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 := fromBlocks (U₁ : Matrix ι₁ ι₁ 𝕜) 0 0 (U₂ : Matrix ι₂ ι₂ 𝕜)
  have hU_unit : Uᴴ * U = 1 := by
    have h1 : (U₁ : Matrix ι₁ ι₁ 𝕜)ᴴ * U₁ = 1 := Unitary.star_mul_self_of_mem U₁.2
    have h2 : (U₂ : Matrix ι₂ ι₂ 𝕜)ᴴ * U₂ = 1 := Unitary.star_mul_self_of_mem U₂.2
    simp [U, fromBlocks_conjTranspose, fromBlocks_multiply, h1, h2]
  let E_tilde : Matrix ι₂ ι₁ 𝕜 := (U₂ : Matrix ι₂ ι₂ 𝕜)ᴴ * E * (U₁ : Matrix ι₁ ι₁ 𝕜)
  have hE_tilde_norm : ‖E_tilde‖ = ‖E‖ := by
    have hstar2 : (U₂ : Matrix ι₂ ι₂ 𝕜)ᴴ = ((star U₂ : unitaryGroup ι₂ 𝕜) : Matrix ι₂ ι₂ 𝕜) := rfl
    rw [show E_tilde = (U₂ : Matrix ι₂ ι₂ 𝕜)ᴴ * (E * (U₁ : Matrix ι₁ ι₁ 𝕜)) by
      simp [E_tilde, Matrix.mul_assoc], hstar2, l2_opNorm_unitary_mul, l2_opNorm_mul_unitary]
  let D₁ : Matrix ι₁ ι₁ 𝕜 := diagonal fun a ↦ (hT₁.eigenvalues a : 𝕜)
  let D₂ : Matrix ι₂ ι₂ 𝕜 := diagonal fun b ↦ (hT₂.eigenvalues b : 𝕜)
  let A : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 := fromBlocks D₁ E_tildeᴴ E_tilde D₂
  have hA_eq : Uᴴ * fromBlocks T₁ Eᴴ E T₂ * U = A := by
    have hD₁ : (U₁ : Matrix ι₁ ι₁ 𝕜)ᴴ * T₁ * U₁ = D₁ := by
      have h1 := hT₁.conjStarAlgAut_star_eigenvectorUnitary
      rwa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        star_eq_conjTranspose, conjTranspose_conjTranspose] at h1
    have hD₂ : (U₂ : Matrix ι₂ ι₂ 𝕜)ᴴ * T₂ * U₂ = D₂ := by
      have h2 := hT₂.conjStarAlgAut_star_eigenvectorUnitary
      rwa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        star_eq_conjTranspose, conjTranspose_conjTranspose] at h2
    simp only [U, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hD₁, hD₂, A, E_tilde,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hU_herm := isHermitian_conjTranspose_mul_mul U (hT₁.fromBlocks_conjTranspose hT₂ E)
  have hA_herm : A.IsHermitian := hA_eq ▸ hU_herm
  have hA_eig : hA_herm.eigenvalues₀ i = (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i := by
    rw [← IsHermitian.eigenvalues₀_congr hA_eq hU_herm hA_herm]
    exact (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀_conjTranspose_mul_mul_of_unitary
      hU_unit i
  let S₁ : Set ι₁ := {a | hT₁.eigenvalues a ≤ s}; let S₂ : Set ι₂ := {b | hT₂.eigenvalues b ≤ s}
  have hcard_le : Fintype.card (ι₁ ⊕ ι₂) - i.1 ≤ Fintype.card (S₁ ⊕ S₂) :=
    card_le_sub_eigenvalues_fromBlocks hT₁ hT₂ i
  let f : S₁ ⊕ S₂ ↪ ι₁ ⊕ ι₂ := ⟨Sum.map Subtype.val Subtype.val,
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩⟩
  have hcard_pos : 0 < Fintype.card (S₁ ⊕ S₂) := by have := i.2; omega
  let j₀ : Fin (Fintype.card (S₁ ⊕ S₂)) :=
    ⟨i.1 - (Fintype.card (ι₁ ⊕ ι₂) - Fintype.card (S₁ ⊕ S₂)), by have := i.2; omega⟩
  have hinter : hA_herm.eigenvalues₀ i ≤ (hA_herm.submatrix f).eigenvalues₀ ⟨0, hcard_pos⟩ := by
    have h1 := hA_herm.eigenvalues₀_le_eigenvalues₀_submatrix f j₀
    rw [show Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
        (j₀.addNat (Fintype.card (ι₁ ⊕ ι₂) - Fintype.card (S₁ ⊕ S₂))) = i from
      Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat, j₀]; omega)] at h1
    exact h1.trans ((hA_herm.submatrix f).eigenvalues₀_antitone
      (by rw [Fin.le_def]; exact Nat.zero_le _))
  let hM := hA_herm.submatrix f
  let v0 : Fin (Fintype.card (S₁ ⊕ S₂)) := ⟨0, hcard_pos⟩
  let eM := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (S₁ ⊕ S₂)))
  let v := hM.eigenvectorBasis (eM v0)
  have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.norm_eq_one (eM v0)
  have hv_ray : RCLike.re ⟪(A.submatrix f f).toEuclideanLin v, v⟫_𝕜 = hM.eigenvalues₀ v0 := by
    have hv_eig : (A.submatrix f f).toEuclideanLin v = ((hM.eigenvalues₀ v0 : ℝ) : 𝕜) • v := by
      apply WithLp.ofLp_injective 2
      have hmv := hM.mulVec_eigenvectorBasis (eM v0)
      dsimp only [eM] at hmv; rw [hM.eigenvalues_apply_equivOfCardEq v0] at hmv
      simpa only [toLpLin_apply, WithLp.ofLp_smul,
        RCLike.real_smul_eq_coe_smul (K := 𝕜), v] using hmv
    rw [hv_eig, inner_smul_left, inner_self_eq_norm_sq_to_K, hv_norm]; simp
  have hM_bound : RCLike.re ⟪(A.submatrix f f).toEuclideanLin v, v⟫_𝕜 ≤ (s + δ) * ‖v‖ ^ 2 :=
    inner_submatrix_block_le E_tilde hgap (liLiBound_nonneg η ‖E‖)
      (by rw [hE_tilde_norm]; exact liLiBound_sq_add_mul hgap.le ‖E‖)
      S₁ S₂ (fun a ↦ a.2) (fun b ↦ hS₂_bd b.1 b.2) v
  rw [hv_ray, hv_norm, one_pow, mul_one] at hM_bound
  exact hA_eig ▸ (hinter.trans hM_bound)

private lemma eigenvalues₀_fromBlocks_conjTranspose_le {T₁ : Matrix ι₁ ι₁ 𝕜} {T₂ : Matrix ι₂ ι₂ 𝕜}
    (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (E : Matrix ι₂ ι₁ 𝕜)
    (i : Fin (Fintype.card (ι₁ ⊕ ι₂))) :
    (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i ≤
      (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i + liLiBound (hT₁.blockEigenGap hT₂ i) ‖E‖ := by
  by_cases hgap : hT₁.blockEigenGap hT₂ i = 0
  · rw [hgap, liLiBound_zero_left, abs_of_nonneg (norm_nonneg E)]
    have hweyl := (hT₁.fromBlocks_conjTranspose hT₂ E).abs_eigenvalues₀_sub_le_norm
      (hT₁.fromBlocks_zero hT₂) i
    rw [show fromBlocks T₁ Eᴴ E T₂ - fromBlocks T₁ 0 0 T₂ = fromBlocks 0 Eᴴ E 0 from by
      ext (a | b) (c | d) <;> simp] at hweyl
    linarith [(abs_le.mp (hweyl.trans (l2_opNorm_fromBlocks_offDiag_le E))).2]
  · have hpos : 0 < hT₁.blockEigenGap hT₂ i :=
      lt_of_le_of_ne (hT₁.blockEigenGap_nonneg hT₂ i) (Ne.symm hgap)
    rcases hT₁.eigenvalues₀_fromBlocks_zero_mem hT₂ i with hmem | hmem
    · exact eigenvalues₀_fromBlocks_conjTranspose_le_core hT₁ hT₂ E i hpos hmem
    · let sw := Equiv.sumComm ι₁ ι₂
      let i' : Fin (Fintype.card (ι₂ ⊕ ι₁)) := Fin.cast (Fintype.card_congr sw) i
      have heig_hat : (hT₂.fromBlocks_conjTranspose hT₁ Eᴴ).eigenvalues₀ i' =
          (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i := by
        rw [IsHermitian.eigenvalues₀_congr (show fromBlocks T₂ (Eᴴ)ᴴ Eᴴ T₁ =
              (fromBlocks T₁ Eᴴ E T₂).reindex sw sw by ext (a | b) (c | d) <;> simp [sw])
            (hT₂.fromBlocks_conjTranspose hT₁ Eᴴ) ((hT₁.fromBlocks_conjTranspose hT₂ E).reindex sw),
          (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀_reindex sw i']
        exact congrArg _ (Fin.ext rfl)
      have heig_diag : (hT₂.fromBlocks_zero hT₁).eigenvalues₀ i' =
          (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i := by
        rw [IsHermitian.eigenvalues₀_congr (show fromBlocks T₂ (0 : Matrix ι₂ ι₁ 𝕜) 0 T₁ =
              (fromBlocks T₁ (0 : Matrix ι₁ ι₂ 𝕜) 0 T₂).reindex sw sw by
              ext (a | b) (c | d) <;> simp [sw])
            (hT₂.fromBlocks_zero hT₁) ((hT₁.fromBlocks_zero hT₂).reindex sw),
          (hT₁.fromBlocks_zero hT₂).eigenvalues₀_reindex sw i']
        exact congrArg _ (Fin.ext rfl)
      have hcore := eigenvalues₀_fromBlocks_conjTranspose_le_core hT₂ hT₁ Eᴴ i'
        (by rwa [hT₁.blockEigenGap_comm hT₂ i]) (by rwa [heig_diag])
      rwa [heig_hat, heig_diag, hT₁.blockEigenGap_comm hT₂ i, l2_opNorm_conjTranspose] at hcore

/-- **Li–Li (2005, Theorem 2) block eigenvalue perturbation theorem**: for a Hermitian block matrix
`fromBlocks T₁ Eᴴ E T₂` over `[RCLike 𝕜]` on nonempty finite index sets, each sorted eigenvalue
differs from that of `fromBlocks T₁ 0 0 T₂` by at most `liLiBound (hT₁.blockEigenGap hT₂ i) ‖E‖`. -/
theorem IsHermitian.eigenvalues₀_fromBlocks_sub_le_liLiBound {T₁ : Matrix ι₁ ι₁ 𝕜}
    {T₂ : Matrix ι₂ ι₂ 𝕜} (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (E : Matrix ι₂ ι₁ 𝕜)
    (i : Fin (Fintype.card (ι₁ ⊕ ι₂))) :
    |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i -
        (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i| ≤
      liLiBound (hT₁.blockEigenGap hT₂ i) ‖E‖ := by
  have hup := eigenvalues₀_fromBlocks_conjTranspose_le hT₁ hT₂ E i
  have hneg_up := eigenvalues₀_fromBlocks_conjTranspose_le hT₁.neg hT₂.neg (-E) i.rev
  have heig_hat : (hT₁.neg.fromBlocks_conjTranspose hT₂.neg (-E)).eigenvalues₀ i.rev =
      -((hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i) := by
    rw [IsHermitian.eigenvalues₀_congr (show Matrix.fromBlocks (-T₁) (-E)ᴴ (-E) (-T₂) =
          -(Matrix.fromBlocks T₁ Eᴴ E T₂) by rw [fromBlocks_neg, conjTranspose_neg])
        (hT₁.neg.fromBlocks_conjTranspose hT₂.neg (-E))
        (hT₁.fromBlocks_conjTranspose hT₂ E).neg,
      (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀_neg i.rev, Fin.rev_rev]
  have heig_diag : (hT₁.neg.fromBlocks_zero hT₂.neg).eigenvalues₀ i.rev =
      -((hT₁.fromBlocks_zero hT₂).eigenvalues₀ i) := by
    rw [IsHermitian.eigenvalues₀_congr (show Matrix.fromBlocks (-T₁) (0 : Matrix ι₁ ι₂ 𝕜) 0 (-T₂) =
          -(Matrix.fromBlocks T₁ 0 0 T₂) by simp only [fromBlocks_neg, neg_zero])
        (hT₁.neg.fromBlocks_zero hT₂.neg) (hT₁.fromBlocks_zero hT₂).neg,
      (hT₁.fromBlocks_zero hT₂).eigenvalues₀_neg i.rev, Fin.rev_rev]
  rw [heig_hat, heig_diag, hT₁.blockEigenGap_neg hT₂ i, norm_neg] at hneg_up
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end LiLiCore

/-- **Single-row/column bordering corollary**: if `A_hat : Matrix (Fin m) (Fin m) ℝ` is symmetric,
`d < λ_k(A_hat)` with gap `0 < δ ≤ λ_k(A_hat) - d`, and `A_hat` is bordered by `e : Fin m → ℝ`
and `d`, then `|λ_k(A_hat) - λ_k(A)| ≤ 2 * (∑ j, e j ^ 2) / (δ + √(δ ^ 2 + 4 * ∑ j, e j ^ 2))`. -/
theorem IsHermitian.eigenvalues₀_border_sub_le_liLiBound {m : ℕ}
    {A_hat : Matrix (Fin m) (Fin m) ℝ} (hA_hat : A_hat.IsHermitian) (e : Fin m → ℝ)
    (d : ℝ) (k : Fin m) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ hA_hat.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm k) - d) :
    let E : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ j ↦ e j
    let i : Fin (Fintype.card (Fin m ⊕ Fin 1)) :=
      Fin.castLE (by rw [Fintype.card_sum]; exact Nat.le_add_right _ _)
        (Fin.cast (Fintype.card_fin m).symm k)
    |hA_hat.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm k) -
        (hA_hat.fromBlocks_conjTranspose
          (isHermitian_diagonal_ofReal (𝕜 := ℝ) fun _ : Fin 1 ↦ d) E).eigenvalues₀ i| ≤
      2 * (∑ j, (e j) ^ 2) / (δ + Real.sqrt (δ ^ 2 + 4 * ∑ j, (e j) ^ 2)) := by
  intro E i; have : Nonempty (Fin m) := ⟨k⟩
  let hT₂ := isHermitian_diagonal_ofReal (𝕜 := ℝ) (fun _ : Fin 1 ↦ d)
  let k' : Fin (Fintype.card (Fin m)) := Fin.cast (Fintype.card_fin m).symm k
  have hdk : d < hA_hat.eigenvalues₀ k' := by linarith
  have hT_eq : (hA_hat.fromBlocks_zero hT₂).eigenvalues₀ i = hA_hat.eigenvalues₀ k' :=
    hA_hat.eigenvalues₀_fromBlocks_finOne_eq k' hdk
  have hmem : (hA_hat.fromBlocks_zero hT₂).eigenvalues₀ i ∈ Set.range hA_hat.eigenvalues := by
    rw [hT_eq]
    exact ⟨Fintype.equivOfCardEq (Fintype.card_fin _) k', hA_hat.eigenvalues_apply_equivOfCardEq k'⟩
  have hgap_eq : hA_hat.blockEigenGap hT₂ i = hA_hat.eigenvalues₀ k' - d := by
    rw [hA_hat.blockEigenGap_eq_inf'_right_of_mem_left hT₂ hmem, hT_eq]
    simp only [eigenvalues_finOne_diagonal d (fun _ ↦ rfl) hT₂, Finset.inf'_const]
    exact abs_of_pos (sub_pos.mpr hdk)
  have hE_norm : ‖E‖ = Real.sqrt (∑ j : Fin m, (e j) ^ 2) := by
    rw [← show ‖E‖ ^ 2 = ∑ j : Fin m, (e j) ^ 2 by simpa [E] using l2_opNorm_finOne_row_sq E,
      Real.sqrt_sq (norm_nonneg E)]
  have hmain := hA_hat.eigenvalues₀_fromBlocks_sub_le_liLiBound hT₂ E i
  rw [hT_eq, hgap_eq, hE_norm] at hmain
  exact hmain.trans ((liLiBound_antitone_left hδ_pos.le hδ_le _).trans_eq
    (liLiBound_sqrt_of_nonneg δ
      (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m))) fun j _ ↦ sq_nonneg (e j))))

end ScopedL2Op

/-- Non-scoped-norm form of the Li–Li block eigenvalue perturbation theorem using
`‖LinearMap.toContinuousLinearMap E.toEuclideanLin‖`. -/
theorem IsHermitian.eigenvalues₀_fromBlocks_sub_le_liLiBound_opNorm {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜]
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {T₁ : Matrix ι₁ ι₁ 𝕜} {T₂ : Matrix ι₂ ι₂ 𝕜}
    (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (E : Matrix ι₂ ι₁ 𝕜)
    (i : Fin (Fintype.card (ι₁ ⊕ ι₂))) :
    |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i -
        (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i| ≤
      liLiBound (hT₁.blockEigenGap hT₂ i) ‖LinearMap.toContinuousLinearMap E.toEuclideanLin‖ :=
  hT₁.eigenvalues₀_fromBlocks_sub_le_liLiBound hT₂ E i

end LiLiTheorem

/-! ### 5. Sharpness and `[Nontrivial]` Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma finTwo_eigenvalues₀_of_charpoly {a b d μ₀ μ₁ : ℝ}
    (hM : (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else d)).IsHermitian)
    (hchar : (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else d)).charpoly =
      (Polynomial.X - Polynomial.C μ₀) * (Polynomial.X - Polynomial.C μ₁)) (hμ : μ₁ ≤ μ₀) :
    hM.eigenvalues₀ ⟨0, by simp⟩ = μ₀ ∧ hM.eigenvalues₀ ⟨1, by simp⟩ = μ₁ := by
  have hroots : ((Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else d)).charpoly.roots.map
        RCLike.re) = {μ₀, μ₁} := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero μ₀)
      (Polynomial.X_sub_C_ne_zero μ₁)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp
  have hsort := hM.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, show ({μ₀, μ₁} : Multiset ℝ).sort (· ≥ ·) = [μ₀, μ₁] by
    change ([μ₀, μ₁] : Multiset ℝ).sort (· ≥ ·) = [μ₀, μ₁]
    rw [Multiset.coe_sort]; apply List.mergeSort_of_pairwise; simp [hμ]] at hsort
  have h0 := congrArg (fun l : List ℝ ↦ l[0]?) hsort.symm
  have h1 := congrArg (fun l : List ℝ ↦ l[1]?) hsort.symm
  simp only [List.getElem?_ofFn, Fintype.card_fin, Nat.reduceLT, ↓reduceDIte] at h0 h1
  exact ⟨Option.some.inj h0, Option.some.inj h1⟩

/-- **Exact `2 × 2` equality in the Li–Li theorem**: on `fromBlocks diag(a) diag(b) diag(b) diag(d)`
with `d ≤ a`, both eigenvalues attain equality `|λᵢ(T) - λᵢ(T_hat)| = liLiBound (a - d) |b|`. -/
theorem liLiBound_eq_exact_finTwo (a b d : ℝ) (hda : d ≤ a) :
    let T₁ : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ a
    let T₂ : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ d
    let E : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ b
    let hT₁ : T₁.IsHermitian := isHermitian_diagonal_ofReal (𝕜 := ℝ) (fun _ : Fin 1 ↦ a)
    let hT₂ : T₂.IsHermitian := isHermitian_diagonal_ofReal (𝕜 := ℝ) (fun _ : Fin 1 ↦ d)
    ∀ i : Fin (Fintype.card (Fin 1 ⊕ Fin 1)),
      |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i -
          (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i| =
        liLiBound (hT₁.blockEigenGap hT₂ i) ‖E‖ := by
  intro T₁ T₂ E hT₁ hT₂ i
  have hE : ‖E‖ = |b| := by rw [l2_opNorm_diagonal]; simp [Real.norm_eq_abs]
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  have he0 : e.symm 0 = Sum.inl 0 := (Equiv.symm_apply_eq e).mpr rfl
  have he1 : e.symm 1 = Sum.inr 0 := (Equiv.symm_apply_eq e).mpr rfl
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c : Fin 2 ↦
    if r = 0 then (if c = 0 then a else b) else (if c = 0 then b else d)
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i : Fin 2 ↦ ((![a, d] i : ℝ) : ℝ)
  have hM_herm : M.IsHermitian := by ext r c; fin_cases r <;> fin_cases c <;> simp [M]
  have hd_anti : Antitone (![a, d] : Fin 2 → ℝ) := fun r c hrc ↦ by
    fin_cases r <;> fin_cases c <;> simp_all
  have hD_herm := isHermitian_diagonal_ofReal (𝕜 := ℝ) (![a, d] : Fin 2 → ℝ)
  have hD0 : hD_herm.eigenvalues₀ ⟨0, by simp⟩ = a := by
    rw [IsHermitian.eigenvalues₀_diagonal_of_antitone hd_anti]; rfl
  have hD1 : hD_herm.eigenvalues₀ ⟨1, by simp⟩ = d := by
    rw [IsHermitian.eigenvalues₀_diagonal_of_antitone hd_anti]; rfl
  let disc := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  let μ₀ := (a + d + disc) / 2; let μ₁ := (a + d - disc) / 2
  have hdisc_sq : disc ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have hM_char :
      M.charpoly = (Polynomial.X - Polynomial.C μ₀) * (Polynomial.X - Polynomial.C μ₁) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    have hsum : μ₀ + μ₁ = a + d := by dsimp [μ₀, μ₁]; ring
    have hprod : μ₀ * μ₁ = a * d - b ^ 2 := by dsimp [μ₀, μ₁]; linarith [hdisc_sq]
    apply Polynomial.funext; intro x
    simp only [charmatrix_apply, Matrix.of_apply, Matrix.diagonal_apply, M,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero, Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false]
    linear_combination hsum * x - hprod
  obtain ⟨hM0, hM1⟩ := finTwo_eigenvalues₀_of_charpoly hM_herm hM_char
    (by have : 0 ≤ disc := Real.sqrt_nonneg _; dsimp [μ₀, μ₁]; linarith)
  have hgap_nn : a - d ≥ 0 := sub_nonneg.mpr hda
  have hli : liLiBound (a - d) |b| = (disc - (a - d)) / 2 := by
    simpa [disc, sq_abs] using liLiBound_eq_sqrt_sub_div hgap_nn |b|
  have hi_eq_T : (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i =
      hD_herm.eigenvalues₀ (Fin.cast (Fintype.card_congr e) i) := by
    have hc := congrFun (IsHermitian.eigenvalues₀_congr
      (show D = (fromBlocks T₁ 0 0 T₂).reindex e e by
        ext r c; fin_cases r <;> fin_cases c <;> simp [D, T₁, T₂, he0, he1])
      hD_herm ((hT₁.fromBlocks_zero hT₂).reindex e)) (Fin.cast (Fintype.card_congr e) i)
    rw [hc, (hT₁.fromBlocks_zero hT₂).eigenvalues₀_reindex e]; exact (congrArg _ (Fin.ext rfl)).symm
  have hi_eq_That : (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i =
      hM_herm.eigenvalues₀ (Fin.cast (Fintype.card_congr e) i) := by
    have hc := congrFun (IsHermitian.eigenvalues₀_congr
      (show M = (fromBlocks T₁ Eᴴ E T₂).reindex e e by
        ext r c; fin_cases r <;> fin_cases c <;> simp [M, T₁, T₂, E, he0, he1])
      hM_herm ((hT₁.fromBlocks_conjTranspose hT₂ E).reindex e)) (Fin.cast (Fintype.card_congr e) i)
    rw [hc, (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀_reindex e]
    exact (congrArg _ (Fin.ext rfl)).symm
  have hT₁_eig := eigenvalues_finOne_diagonal a (fun _ ↦ rfl) hT₁
  have hT₂_eig := eigenvalues_finOne_diagonal d (fun _ ↦ rfl) hT₂
  have had_le_disc : a - d ≤ disc := by
    rw [← Real.sqrt_sq hgap_nn]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  rw [hi_eq_T, hi_eq_That, hE]
  rcases hci : (Fin.cast (Fintype.card_congr e) i).1 with _ | _
  · have hci0 : Fin.cast (Fintype.card_congr e) i = ⟨0, by simp⟩ := Fin.ext hci
    rw [hci0, hD0, hM0, show hT₁.blockEigenGap hT₂ i = a - d by
      rw [hT₁.blockEigenGap_eq_inf'_right_of_mem_left hT₂
          ⟨0, by rw [hi_eq_T, hci0, hD0, hT₁_eig 0]⟩, hi_eq_T, hci0, hD0]
      simp only [hT₂_eig, Finset.inf'_const]; exact abs_of_nonneg hgap_nn, hli,
      show a - μ₀ = -((disc - (a - d)) / 2) by dsimp [μ₀]; ring, abs_neg,
      abs_of_nonneg (by linarith)]
  · have hci1 : Fin.cast (Fintype.card_congr e) i = ⟨1, by simp⟩ := by
      ext; have := (Fin.cast (Fintype.card_congr e) i).2; simp_all [Fintype.card_fin]
    rw [hci1, hD1, hM1, show hT₁.blockEigenGap hT₂ i = a - d by
      rw [hT₁.blockEigenGap_eq_inf'_left_of_mem_right hT₂
          ⟨0, by rw [hi_eq_T, hci1, hD1, hT₂_eig 0]⟩, hi_eq_T, hci1, hD1]
      simp only [hT₁_eig, Finset.inf'_const, ← neg_sub a d, abs_neg]
      exact abs_of_nonneg hgap_nn, hli,
      show d - μ₁ = (disc - (a - d)) / 2 by dsimp [μ₁]; ring, abs_of_nonneg (by linarith)]

/-- **Zero-gap witness**: at `a = d = 0, b = 1`, `blockEigenGap = 0` and the Li–Li bound reduces
with equality to Weyl's operator norm bound `‖fromBlocks 0 Eᴴ E 0‖ = 1`. -/
theorem liLiBound_zero_gap_finTwo_witness :
    let T₁ : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ 0
    let T₂ : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ 0
    let E : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ 1
    let hT₁ : T₁.IsHermitian := isHermitian_diagonal_ofReal (𝕜 := ℝ) (fun _ : Fin 1 ↦ 0)
    let hT₂ : T₂.IsHermitian := isHermitian_diagonal_ofReal (𝕜 := ℝ) (fun _ : Fin 1 ↦ 0)
    ∀ i : Fin (Fintype.card (Fin 1 ⊕ Fin 1)),
      hT₁.blockEigenGap hT₂ i = 0 ∧
      |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i -
          (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i| =
        liLiBound (hT₁.blockEigenGap hT₂ i) ‖E‖ ∧
      liLiBound (hT₁.blockEigenGap hT₂ i) ‖E‖ =
        ‖fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) Eᴴ E 0‖ := by
  intro T₁ T₂ E hT₁ hT₂ i
  have hE : ‖E‖ = 1 := by simp [E]
  have h0_1 := eigenvalues_finOne_diagonal 0 (fun _ ↦ rfl) hT₁
  have heig0 : (hT₁.fromBlocks_zero hT₂).eigenvalues₀ i = 0 := by
    rcases hT₁.eigenvalues₀_fromBlocks_zero_mem hT₂ i with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rw [← hx, h0_1]
  have hgap : hT₁.blockEigenGap hT₂ i = 0 := by
    rw [hT₁.blockEigenGap_def, heig0]
    simp only [h0_1, sub_self, abs_zero, Finset.inf'_const, max_self]
  refine ⟨hgap, liLiBound_eq_exact_finTwo 0 1 0 le_rfl i, ?_⟩
  rw [hgap, liLiBound_zero_left, l2_opNorm_fromBlocks_offDiag, hE, abs_one]

/-- **`3 × 3` strict improvement over Weyl**: for `T₁ = diag(3, 2)`, `T₂ = diag(0)`, and the
coupled `1 × 2` all-ones block `E = (1, 1)`, the Li–Li bound is strictly sharper than Weyl's norm
bound `‖fromBlocks 0 Eᴴ E 0‖ = √2` at every eigenvalue index `i : Fin 3`. -/
theorem liLiBound_strict_lt_weyl_finThree_witness :
    let T₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 2]
    let T₂ : Matrix (Fin 1) (Fin 1) ℝ := diagonal ![0]
    let E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let hT₁ : T₁.IsHermitian := isHermitian_diagonal_ofReal (𝕜 := ℝ) (![3, 2] : Fin 2 → ℝ)
    let hT₂ : T₂.IsHermitian := isHermitian_diagonal_ofReal (𝕜 := ℝ) (![0] : Fin 1 → ℝ)
    ∀ i : Fin (Fintype.card (Fin 2 ⊕ Fin 1)),
      |(hT₁.fromBlocks_zero hT₂).eigenvalues₀ i -
          (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ i| ≤
        liLiBound (hT₁.blockEigenGap hT₂ i) ‖E‖ ∧
      liLiBound (hT₁.blockEigenGap hT₂ i) ‖E‖ <
        ‖fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) Eᴴ E 0‖ := by
  intro T₁ T₂ E hT₁ hT₂ i
  have hE_ne : ‖E‖ ≠ 0 := fun h ↦ by
    have hsq : ‖E‖ ^ 2 = 2 := by rw [l2_opNorm_finOne_row_sq E]; simp [E]
    rw [h] at hsq; norm_num at hsq
  have hd_anti1 : Antitone (![3, 2] : Fin 2 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all; norm_num
  have h1_cases : ∀ a : Fin 2, hT₁.eigenvalues a = 3 ∨ hT₁.eigenvalues a = 2 := fun a ↦ by
    let c := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    have ha : hT₁.eigenvalues a = hT₁.eigenvalues₀ (c.symm a) := by
      rw [← hT₁.eigenvalues_apply_equivOfCardEq (c.symm a), Equiv.apply_symm_apply]
    rw [ha, IsHermitian.eigenvalues₀_diagonal_of_antitone hd_anti1]
    generalize hr : Fin.cast (Fintype.card_fin 2) (c.symm a) = r; fin_cases r <;> simp
  have h2_val := eigenvalues_finOne_diagonal 0 (fun x ↦ by fin_cases x; rfl) hT₂
  have hgap_pos : 0 < hT₁.blockEigenGap hT₂ i := by
    rcases hT₁.eigenvalues₀_fromBlocks_zero_mem hT₂ i with ⟨a, ha⟩ | ⟨b, hb⟩
    · rw [hT₁.blockEigenGap_eq_inf'_right_of_mem_left hT₂ ⟨a, ha⟩, ← ha]
      simp only [h2_val, Finset.inf'_const]; rcases h1_cases a with h | h <;> simp [h]
    · rw [hT₁.blockEigenGap_eq_inf'_left_of_mem_right hT₂ ⟨b, hb⟩, ← hb, h2_val b]
      refine (Finset.lt_inf'_iff _).mpr fun a _ ↦ ?_
      rcases h1_cases a with h | h <;> simp [h]
  refine ⟨hT₁.eigenvalues₀_fromBlocks_sub_le_liLiBound hT₂ E i, ?_⟩
  rw [l2_opNorm_fromBlocks_offDiag]
  simpa only [abs_of_nonneg (norm_nonneg E)] using liLiBound_lt_abs_of_pos hgap_pos hE_ne

end Witnesses

end Matrix
