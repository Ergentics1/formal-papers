module

public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import PaperLib.Analysis.OperatorIdeal.SchattenHolder
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Compound Matrices, Matrix Log-Majorization, Ando–Hiai, and Reversed GBLP Inequalities

For finite-dimensional matrices over commutative rings and `RCLike` fields `𝕜`, this module
develops `k`-th compound matrices $C_k(A)$ and the Cauchy–Binet formula, the spectral norm identity
$\|C_k(A)\|_2 = \prod_{j < k} \lambda_j(A)$ for positive semidefinite matrices, matrix
log-majorization $A \prec_{\log} B$ (`Matrix.IsLogMajorizedBy`) with its preorder, power/inversion,
trace/norm, and unitary/similarity invariance API, the compound-matrix operator-norm criterion,
Ando–Hiai log-majorization, reversed generalized Bebiano–Lemos–Providência log-majorization, and
concrete `Fin 2` positive and negative witnesses.

## Main declarations

- `Matrix.compoundMatrix`, `Matrix.compoundMatrix_def`, `Matrix.compoundMatrix_apply`,
  `Matrix.compoundMatrix_diagonal`, `Matrix.compoundMatrix_one`,
  `Matrix.compoundMatrix_conjTranspose`, `Matrix.compoundMatrix_mul`,
  `Matrix.compoundMatrix_mem_unitaryGroup`, `Matrix.PosSemidef.compoundMatrix_posSemidef`,
  `Matrix.PosDef.compoundMatrix_posDef`, `Matrix.PosDef.compoundMatrix_rpow`,
  `Matrix.PosDef.compoundMatrix_weightedGeometricMean`,
  `Matrix.PosSemidef.l2_opNorm_compoundMatrix`.
- `Matrix.IsLogMajorizedBy`, `Matrix.isLogMajorizedBy_iff`,
  `Matrix.IsLogMajorizedBy.posSemidef_left`, `Matrix.IsLogMajorizedBy.posSemidef_right`,
  `Matrix.IsLogMajorizedBy.det_eq`, `Matrix.IsLogMajorizedBy.eigenvalues₀_isLogMajorizedBy`,
  `Matrix.IsLogMajorizedBy.prod_eigenvalues₀_le`, `Matrix.PosSemidef.isLogMajorizedBy_refl`,
  `Matrix.IsLogMajorizedBy.trans`.
- `Matrix.IsHermitian.eigenvalues₀_eq_of_charpoly_eq`,
  `Matrix.IsHermitian.eigenvalues₀_eq_of_isUnit_conj`, `Matrix.PosSemidef.of_charpoly_eq`,
  `Matrix.PosSemidef.isLogMajorizedBy_of_charpoly_eq`,
  `Matrix.PosSemidef.isLogMajorizedBy_of_isUnit_conj`, `Matrix.isLogMajorizedBy_of_unitary_conj`,
  `Matrix.isLogMajorizedBy_unitary_conj_left_iff`, `Matrix.isLogMajorizedBy_unitary_conj_right_iff`,
  `Matrix.eigenvalues₀_conjTranspose_mul_self_eq`, `Matrix.isLogMajorizedBy_conjTranspose_mul_self`,
  `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_comm`,
  `Matrix.PosSemidef.isLogMajorizedBy_rpow_half_mul_mul_comm`.
- `Matrix.PosSemidef.eigenvalues₀_rpow`, `Matrix.IsLogMajorizedBy.rpow`,
  `Matrix.IsLogMajorizedBy.rpow_of_nonneg`, `Matrix.IsLogMajorizedBy.smul`,
  `Matrix.PosDef.eigenvalues₀_inv_eq`, `Matrix.PosDef.isLogMajorizedBy_inv`,
  `Matrix.PosDef.isLogMajorizedBy_rpow`, `Matrix.IsLogMajorizedBy.l2_opNorm_le`,
  `Matrix.IsLogMajorizedBy.re_trace_le`, `Matrix.IsLogMajorizedBy.trace_le`,
  `Matrix.IsLogMajorizedBy.re_trace_rpow_le`, `Matrix.IsLogMajorizedBy.trace_rpow_le`,
  `Matrix.PosDef.re_trace_rpow_le_of_isLogMajorizedBy`,
  `Matrix.PosDef.trace_rpow_le_of_isLogMajorizedBy`,
  `Matrix.PosSemidef.isLogMajorizedBy_of_l2_opNorm_compoundMatrix_le`.
- `Matrix.PosDef.weightedGeometricMean_rpow_le_one_of_le_one`,
  `Matrix.PosDef.andoHiai_logMajorization`,
  `Matrix.PosDef.inv_mul_rpow_sqrt_mul_mul_sqrt_inv_le_one`,
  `Matrix.PosDef.reversed_gblp_logMajorization`.
- `Matrix.exists_isLogMajorizedBy_and_not_fin_two`, `Matrix.exists_andoHiai_witness_fin_two`,
  `Matrix.exists_reversed_gblp_witness_fin_two`.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Private Algebraic and Norm Helpers -/

section Helpers

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma posDef_conj_of_isUnit {A C : Matrix n n 𝕜} (hA : A.PosDef) (hC : IsUnit C) :
    (C * A * Cᴴ).PosDef := by
  have hCstar : IsUnit Cᴴ := by rw [← star_eq_conjTranspose]; exact hC.star
  have heq : C * A * Cᴴ = (Cᴴ)ᴴ * A * Cᴴ := by rw [conjTranspose_conjTranspose]
  exact heq ▸ hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCstar)

omit [DecidableEq n] in
private lemma posDef_herm_conj {A C : Matrix n n 𝕜} (hA : A.PosDef) (hC : C.PosDef) :
    (C * A * C).PosDef := by
  classical simpa only [hC.isHermitian.eq] using posDef_conj_of_isUnit hA hC.isUnit

omit [DecidableEq n] in
private lemma conjugate_le_conjugate {A B : Matrix n n 𝕜} (C : Matrix n n 𝕜) (hab : A ≤ B) :
    C * A * Cᴴ ≤ C * B * Cᴴ := by
  rw [Matrix.le_iff] at hab ⊢
  have hsub : C * B * Cᴴ - C * A * Cᴴ = C * (B - A) * Cᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  exact hsub ▸ hab.mul_mul_conjTranspose_same C

private lemma det_eq_ofReal_re_of_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.det = ((RCLike.re A.det : ℝ) : 𝕜) := by
  have hconj : star A.det = A.det := by rw [← det_conjTranspose, hA.eq]
  exact (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hconj)).symm

private lemma spectral_rpow_eq {A : Matrix n n 𝕜} (hA : A.PosSemidef) (r : ℝ) :
    A ^ r = (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ r : ℝ) : 𝕜)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]; rfl

private lemma PosDef.inv_rpow {A : Matrix n n 𝕜} (hA : A.PosDef) (t : ℝ) :
    (A ^ t)⁻¹ = A ^ (-t) := by
  rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow A t hA.isStrictlyPositive]

private lemma PosDef.rpow_add {A : Matrix n n 𝕜} (hA : A.PosDef) (s t : ℝ) :
    A ^ (s + t) = A ^ s * A ^ t := CFC.rpow_add hA.isUnit

private lemma PosDef.rpow_rpow {A : Matrix n n 𝕜} (hA : A.PosDef) (s t : ℝ) :
    (A ^ s) ^ t = A ^ (s * t) := CFC.rpow_rpow A s t hA.isStrictlyPositive

private lemma posDef_inv_eq_rpow_neg_one {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A⁻¹ = A ^ (-1 : ℝ) := by
  calc A⁻¹ = (A ^ (1 : ℝ))⁻¹ := by rw [CFC.rpow_one A hA.posSemidef.nonneg]
    _ = A ^ (-1 : ℝ) := hA.inv_rpow 1

private lemma rpow_conj_cancel {A : Matrix n n 𝕜} (hA : A.PosDef) (s : ℝ) (M : Matrix n n 𝕜) :
    A ^ s * (A ^ (-s) * M * A ^ (-s)) * A ^ s = M := by
  have h1 : A ^ s * A ^ (-s) = 1 := by
    rw [← hA.rpow_add, add_neg_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  have h2 : A ^ (-s) * A ^ s = 1 := by
    rw [← hA.rpow_add, neg_add_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  calc _ = (A ^ s * A ^ (-s)) * M * (A ^ (-s) * A ^ s) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

private lemma PosDef.l2_opNorm_pos [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) : 0 < ‖A‖ := by
  rw [hA.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
  have h := hA.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨0, Fintype.card_pos⟩)
  rwa [hA.isHermitian.eigenvalues_apply_equivOfCardEq] at h

private lemma l2_opNorm_real_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (M : Matrix n n 𝕜) :
    ‖c • M‖ = c * ‖M‖ := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]

private lemma PosDef.inv_l2_opNorm_smul_le_one [Nonempty n] {M : Matrix n n 𝕜} (hM : M.PosDef) :
    ‖M‖⁻¹ • M ≤ 1 := by
  have hpos : 0 < ‖M‖ := hM.l2_opNorm_pos
  rw [← (hM.smul (inv_pos.mpr hpos)).posSemidef.l2_opNorm_le_one_iff,
    l2_opNorm_real_smul_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma PosDef.l2_opNorm_le_of_inv_smul_le_one {M : Matrix n n 𝕜} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) (hle : c⁻¹ • M ≤ 1) : ‖M‖ ≤ c := by
  rw [← (hM.smul (inv_pos.mpr hc)).posSemidef.l2_opNorm_le_one_iff,
    l2_opNorm_real_smul_of_nonneg (inv_nonneg.mpr hc.le)] at hle
  exact (inv_mul_le_one₀ hc).mp hle

end Helpers

/-! ### Compound Matrices and Cauchy–Binet -/

section CompoundMatrix

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The `k`-th compound matrix $C_k(A)$ of an `m × m` matrix `A`, indexed by strictly increasing
selections `I, J : Fin k ↪o Fin m` with entries `(C_k(A))_{I, J} = det (A.submatrix I J)`. -/
def compoundMatrix (k : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin k ↪o Fin m) (Fin k ↪o Fin m) R :=
  Matrix.of fun I J ↦ (A.submatrix I J).det

/-- Definitional expansion of `Matrix.compoundMatrix`. -/
lemma compoundMatrix_def (k : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    compoundMatrix k A = Matrix.of fun (I J : Fin k ↪o Fin m) ↦ (A.submatrix I J).det := by rfl

/-- Entrywise evaluation of `Matrix.compoundMatrix`. -/
@[simp, grind =]
theorem compoundMatrix_apply (k : ℕ) (A : Matrix (Fin m) (Fin m) R) (I J : Fin k ↪o Fin m) :
    compoundMatrix k A I J = (A.submatrix I J).det := by rfl

/-- The `k`-th compound matrix of a diagonal matrix is diagonal with products of `k` entries. -/
@[simp]
theorem compoundMatrix_diagonal (k : ℕ) [DecidableEq (Fin k ↪o Fin m)] (d : Fin m → R) :
    compoundMatrix k (diagonal d) = diagonal (fun I : Fin k ↪o Fin m ↦ ∏ i : Fin k, d (I i)) := by
  ext I J; rw [compoundMatrix_apply]
  by_cases hIJ : I = J
  · subst hIJ; rw [diagonal_apply_eq, submatrix_diagonal _ _ I.injective, det_diagonal]; rfl
  · rw [diagonal_apply_ne _ hIJ]
    have hne : ∃ i : Fin k, I i ∉ Set.range J := by
      by_contra h; push Not at h
      have hcard : (Finset.univ.image I).card = (Finset.univ.image J).card := by
        rw [Finset.card_image_of_injective _ I.injective,
          Finset.card_image_of_injective _ J.injective]
      have hsub : Finset.univ.image I ⊆ Finset.univ.image J := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rcases h i with ⟨j, hj⟩; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
      exact hIJ (OrderEmbedding.eq_of_range_eq (by ext x; simpa using congrArg (x ∈ ·) heq))
    rcases hne with ⟨i, hi⟩
    exact det_eq_zero_of_row_eq_zero i fun j ↦ diagonal_apply_ne d fun heq ↦ hi ⟨j, heq.symm⟩

/-- The `k`-th compound matrix of the identity matrix is the identity matrix. -/
@[simp]
theorem compoundMatrix_one (k : ℕ) [DecidableEq (Fin k ↪o Fin m)] :
    compoundMatrix k (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  rw [← diagonal_one, compoundMatrix_diagonal]
  ext I J; by_cases h : I = J
  · subst h; simp
  · simp [h]

/-- The `k`-th compound matrix commutes with conjugate transpose. -/
@[simp]
theorem compoundMatrix_conjTranspose [StarRing R] (k : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    (compoundMatrix k A)ᴴ = compoundMatrix k Aᴴ := by
  ext I J
  rw [conjTranspose_apply, compoundMatrix_apply, compoundMatrix_apply, ← conjTranspose_submatrix,
    det_conjTranspose]

/-- **Cauchy–Binet multiplicative law**:
`compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B`. -/
theorem compoundMatrix_mul (k : ℕ) (A B : Matrix (Fin m) (Fin m) R) :
    compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B := by
  classical
  ext I J
  rw [compoundMatrix_apply, Matrix.mul_apply,
    submatrix_mul A B I id J Function.bijective_id, det_mul_eq_sum_prod_mul_det_submatrix]
  have hzero : ∀ f : Fin k → Fin m, ¬ Function.Injective f →
      (∏ i, (A.submatrix I id) i (f i)) * ((B.submatrix id J).submatrix f id).det = 0 := by
    intro f hf; obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext j; simp [hfeq]), mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin k → Fin m ↦ Function.Injective f)
    (fun f _ hne ↦ by by_contra h; exact hne (hzero f h))]
  have hbij : ∑ p : (Fin k ↪o Fin m) × Equiv.Perm (Fin k),
        (∏ i, (A.submatrix I id) i ((p.1 : Fin k → Fin m) (p.2 i))) *
          ((B.submatrix id J).submatrix ((p.1 : Fin k → Fin m) ∘ p.2) id).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ Function.Injective f),
        (∏ i, (A.submatrix I id) i (f i)) * ((B.submatrix id J).submatrix f id).det := by
    refine Finset.sum_bij (fun p _ ↦ (p.1 : Fin k → Fin m) ∘ p.2)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.injective.comp p.2.injective⟩)
      ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨K₁, σ₁⟩ _ ⟨K₂, σ₂⟩ _ hfun
      have hrange : Set.range (K₁ : Fin k → Fin m) = Set.range (K₂ : Fin k → Fin m) := by
        have hr : ∀ (K : Fin k ↪o Fin m) (σ : Equiv.Perm (Fin k)),
            Set.range ((K : Fin k → Fin m) ∘ σ) = Set.range (K : Fin k → Fin m) := fun K σ ↦ by
          rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
        rw [← hr K₁ σ₁, ← hr K₂ σ₂, hfun]
      have hK : K₁ = K₂ := OrderEmbedding.eq_of_range_eq hrange
      subst hK
      exact Prod.ext rfl (Equiv.ext fun i ↦ K₁.injective (congrFun hfun i))
    · intro f hf
      have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      let s : Finset (Fin m) := Finset.univ.image f
      have hs : s.card = k := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
      let e : Fin k ≃o s := s.orderIsoOfFin hs
      let g : Fin k → Fin k := fun i ↦ e.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hg_inj : Function.Injective g := fun i j hij ↦ by
        have h1 := congrArg (fun x ↦ (e x : Fin m)) hij
        simp only [g, OrderIso.apply_symm_apply] at h1; exact hfinj h1
      refine ⟨(s.orderEmbOfFin hs, Equiv.ofBijective g ⟨hg_inj,
        Finite.injective_iff_surjective.mp hg_inj⟩), Finset.mem_univ _, ?_⟩
      ext i
      have hi : s.orderEmbOfFin hs (g i) = f i := by
        rw [← Finset.coe_orderIsoOfFin_apply s hs (g i)]
        exact congrArg Subtype.val
          (e.apply_symm_apply ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      exact congrArg Fin.val hi
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [compoundMatrix_apply, compoundMatrix_apply, ← det_transpose (A.submatrix I K), det_apply',
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsubB : (B.submatrix id J).submatrix (K ∘ σ) id = (B.submatrix K J).submatrix σ id := by
    ext i j; rfl
  rw [hsubB, det_permute]; simp only [submatrix_apply, transpose_apply, id_eq]; ring

end CompoundMatrix

section CompoundMatrixAnalysis

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

private lemma exists_unitary_diag_eigenvalues₀ {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin m) (Fin m) 𝕜, U ∈ unitaryGroup (Fin m) 𝕜 ∧
      A = U * diagonal (fun i : Fin m ↦
        (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) : 𝕜)) * Uᴴ := by
  let e : Fin m ≃ Fin m := (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
  let P : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j ↦ if i = e j then 1 else 0
  have hP_unit : P ∈ unitaryGroup (Fin m) 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro b _ hb; simp [show j ≠ e b from fun h ↦ hb (e.symm_apply_eq.mpr h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  let U₀ : Matrix (Fin m) (Fin m) 𝕜 := hA.eigenvectorUnitary
  refine ⟨U₀ * P, mul_mem hA.eigenvectorUnitary.2 hP_unit, ?_⟩
  have hP_diag : P * diagonal (fun i : Fin m ↦
        (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) : 𝕜)) * Pᴴ =
      diagonal (fun i : Fin m ↦ (hA.eigenvalues i : 𝕜)) := by
    ext i j; simp only [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · rw [Finset.sum_eq_single (e.symm i)]
      · by_cases hij : i = j
        · subst hij; simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one, star_one]
          simpa [e] using (hA.eigenvalues_apply_equivOfCardEq
            (Fin.cast (Fintype.card_fin m).symm (e.symm i))).symm
        · simp [hij, show e.symm i ≠ e.symm j from fun h ↦ hij (e.symm.injective h)]
      · intro a _ ha; simp [show i ≠ e a from fun h ↦ ha (e.symm_apply_eq.mpr h).symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [show j ≠ e b from fun h ↦ hb (e.symm_apply_eq.mpr h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hspec : A = U₀ * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * U₀ᴴ := by
    have h0 := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  conv_lhs => rw [hspec]
  rw [← hP_diag, conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- The `k`-th compound matrix of a unitary matrix is unitary. -/
theorem compoundMatrix_mem_unitaryGroup (k : ℕ) [DecidableEq (Fin k ↪o Fin m)]
    {U : Matrix (Fin m) (Fin m) 𝕜} (hU : U ∈ unitaryGroup (Fin m) 𝕜) :
    compoundMatrix k U ∈ unitaryGroup (Fin k ↪o Fin m) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, compoundMatrix_conjTranspose,
    ← compoundMatrix_mul,
    show U * Uᴴ = 1 by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU,
    compoundMatrix_one]

private lemma compoundMatrix_spectral_diag (k : ℕ) [DecidableEq (Fin k ↪o Fin m)]
    {A U : Matrix (Fin m) (Fin m) 𝕜} (d : Fin m → ℝ)
    (hspec : A = U * diagonal (fun i : Fin m ↦ (d i : 𝕜)) * Uᴴ) :
    compoundMatrix k A = compoundMatrix k U *
      diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜)) *
      (compoundMatrix k U)ᴴ := by
  conv_lhs => rw [hspec]
  rw [compoundMatrix_mul, compoundMatrix_mul, ← compoundMatrix_conjTranspose,
    compoundMatrix_diagonal]
  have hdiag : diagonal (fun I : Fin k ↪o Fin m ↦ ∏ i : Fin k, (d (I i) : 𝕜)) =
      diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜)) := by
    congr 1; ext I; exact (RCLike.ofReal_prod Finset.univ (fun i ↦ d (I i))).symm
  rw [hdiag]

/-- The `k`-th compound matrix of a positive semidefinite matrix is positive semidefinite. -/
theorem PosSemidef.compoundMatrix_posSemidef {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosSemidef)
    (k : ℕ) : (compoundMatrix k A).PosSemidef := by
  classical
  obtain ⟨U, _, hspec⟩ := exists_unitary_diag_eigenvalues₀ hA.isHermitian
  rw [compoundMatrix_spectral_diag k _ hspec]
  refine (PosSemidef.diagonal fun I ↦ RCLike.nonneg_iff.mpr
    ⟨by rw [RCLike.ofReal_re]; exact Finset.prod_nonneg fun i _ ↦ hA.eigenvalues₀_nonneg _,
      RCLike.ofReal_im _⟩).mul_mul_conjTranspose_same (compoundMatrix k U)

/-- The `k`-th compound matrix of a positive definite matrix is positive definite. -/
theorem PosDef.compoundMatrix_posDef {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosDef) (k : ℕ) :
    (compoundMatrix k A).PosDef := by
  classical
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_eigenvalues₀ hA.isHermitian
  rw [compoundMatrix_spectral_diag k _ hspec]
  let CU : unitaryGroup (Fin k ↪o Fin m) 𝕜 :=
    ⟨compoundMatrix k U, compoundMatrix_mem_unitaryGroup k hU⟩
  refine posDef_conj_of_isUnit (PosDef.diagonal fun I ↦ RCLike.pos_iff.mpr
    ⟨by rw [RCLike.ofReal_re]; refine Finset.prod_pos fun i _ ↦ ?_
        have h := hA.eigenvalues_pos (Fintype.equivOfCardEq
          (Fintype.card_fin (Fintype.card (Fin m))) (Fin.cast (Fintype.card_fin m).symm (I i)))
        rwa [hA.isHermitian.eigenvalues_apply_equivOfCardEq] at h,
      RCLike.ofReal_im _⟩) (Unitary.isUnit_coe (U := CU))

/-- The `k`-th compound matrix commutes with real powers of positive definite matrices. -/
theorem PosDef.compoundMatrix_rpow (k : ℕ) [DecidableEq (Fin k ↪o Fin m)]
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosDef) (t : ℝ) :
    compoundMatrix k (A ^ t) = (compoundMatrix k A) ^ t := by
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_eigenvalues₀ hA.isHermitian
  set d : Fin m → ℝ := fun i ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hA.posSemidef.eigenvalues₀_nonneg _
  have hD : (diagonal (fun i ↦ (d i : 𝕜))).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hd_nonneg i, by simp⟩
  have hCD : (diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜))).PosSemidef :=
    PosSemidef.diagonal fun I ↦ RCLike.nonneg_iff.mpr
      ⟨by rw [RCLike.ofReal_re]; exact Finset.prod_nonneg fun i _ ↦ hd_nonneg _, RCLike.ofReal_im _⟩
  have hAr : A ^ t = U * diagonal (fun i ↦ ((d i ^ t : ℝ) : 𝕜)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [hD.rpow_unitary_conj hU, rpow_diagonal_ofReal hd_nonneg]
  rw [compoundMatrix_spectral_diag k (fun i ↦ d i ^ t) hAr, compoundMatrix_spectral_diag k d hspec,
    hCD.rpow_unitary_conj (compoundMatrix_mem_unitaryGroup k hU),
    rpow_diagonal_ofReal (fun I ↦ Finset.prod_nonneg fun i _ ↦ hd_nonneg _)]
  have hfn : (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) ^ t : ℝ) : 𝕜)) =
      fun I : Fin k ↪o Fin m ↦ (((∏ i : Fin k, d (I i)) ^ t : ℝ) : 𝕜) := by
    ext I; rw [Real.finsetProd_rpow _ _ (fun i _ ↦ hd_nonneg _)]
  rw [hfn]

/-- The `k`-th compound matrix commutes with `Matrix.weightedGeometricMean` on positive definite
matrices. -/
theorem PosDef.compoundMatrix_weightedGeometricMean (k : ℕ) [DecidableEq (Fin k ↪o Fin m)]
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    compoundMatrix k (weightedGeometricMean t A B) =
      weightedGeometricMean t (compoundMatrix k A) (compoundMatrix k B) := by
  have hmid := posDef_herm_conj hB (hA.rpow_posDef (-(1 : ℝ) / 2))
  rw [weightedGeometricMean_def, weightedGeometricMean_def, compoundMatrix_mul, compoundMatrix_mul,
    hA.compoundMatrix_rpow k, hmid.compoundMatrix_rpow k, compoundMatrix_mul, compoundMatrix_mul,
    hA.compoundMatrix_rpow k]

/-- **Spectral norm of the `k`-th compound matrix**: for positive semidefinite
`A : Matrix (Fin m) (Fin m) 𝕜` and `k ≤ m`, `‖compoundMatrix k A‖ = ∏ j : Fin k, λ_j(A)`. -/
theorem PosSemidef.l2_opNorm_compoundMatrix {k : ℕ} [DecidableEq (Fin k ↪o Fin m)]
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosSemidef) (hk : k ≤ m) :
    ‖compoundMatrix k A‖ =
      ∏ j : Fin k, hA.isHermitian.eigenvalues₀
        (Fin.castLE (by simpa [Fintype.card_fin] using hk) j) := by
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_eigenvalues₀ hA.isHermitian
  set d : Fin m → ℝ := fun i ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hA.eigenvalues₀_nonneg _
  let CU : unitaryGroup (Fin k ↪o Fin m) 𝕜 :=
    ⟨compoundMatrix k U, compoundMatrix_mem_unitaryGroup k hU⟩
  rw [compoundMatrix_spectral_diag k d hspec,
    show compoundMatrix k U = (CU : Matrix _ _ 𝕜) from rfl,
    ← star_eq_conjTranspose, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  change _ = ∏ j : Fin k, d (Fin.castLE hk j)
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nonneg _)).mpr fun I ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nonneg _)]
    refine Finset.prod_le_prod₀ (fun i _ ↦ hd_nonneg (I i)) fun i _ ↦
      hA.isHermitian.eigenvalues₀_antitone ?_
    change (i : ℕ) ≤ (I i : ℕ)
    have hle : ∀ n : ℕ, ∀ (h : n < k), n ≤ (I ⟨n, h⟩ : ℕ) := by
      intro n; induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
          intro hn
          have hlt : (I ⟨n, Nat.lt_of_succ_lt hn⟩ : ℕ) < (I ⟨n + 1, hn⟩ : ℕ) :=
            I.lt_iff_lt.mpr (by simp)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hn)) hlt)
    exact hle i.val i.isLt
  · have hle := norm_le_pi_norm (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜))
      (Fin.castLEOrderEmb hk)
    rwa [RCLike.norm_ofReal, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nonneg _)] at hle

end CompoundMatrixAnalysis

/-! ### Matrix Log-Majorization -/

section MatrixLogMajorization

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Matrix log-majorization** ($A \prec_{\log} B$): positive semidefinite matrices `A, B` whose
decreasing eigenvalue tuples satisfy `TauCeti.IsLogMajorizedBy` and whose determinants agree. -/
def IsLogMajorizedBy (A B : Matrix n n 𝕜) : Prop :=
  ∃ (hA : A.PosSemidef) (hB : B.PosSemidef),
    TauCeti.IsLogMajorizedBy hA.isHermitian.eigenvalues₀ hB.isHermitian.eigenvalues₀ ∧
      A.det = B.det

/-- Definitional unfolding of `Matrix.IsLogMajorizedBy`. -/
@[grind =]
theorem isLogMajorizedBy_iff {A B : Matrix n n 𝕜} :
    IsLogMajorizedBy A B ↔
      ∃ (hA : A.PosSemidef) (hB : B.PosSemidef),
        TauCeti.IsLogMajorizedBy hA.isHermitian.eigenvalues₀ hB.isHermitian.eigenvalues₀ ∧
          A.det = B.det := Iff.rfl

/-- Left positive semidefiniteness extracted from `IsLogMajorizedBy A B`. -/
theorem IsLogMajorizedBy.posSemidef_left {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B) :
    A.PosSemidef := h.1

/-- Right positive semidefiniteness extracted from `IsLogMajorizedBy A B`. -/
theorem IsLogMajorizedBy.posSemidef_right {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B) :
    B.PosSemidef := h.2.1

/-- Determinant equality extracted from `IsLogMajorizedBy A B`. -/
theorem IsLogMajorizedBy.det_eq {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B) :
    A.det = B.det := h.2.2.2

/-- Eigenvalue-tuple log-majorization extracted from `IsLogMajorizedBy A B`. -/
theorem IsLogMajorizedBy.eigenvalues₀_isLogMajorizedBy {A B : Matrix n n 𝕜}
    (h : IsLogMajorizedBy A B) :
    TauCeti.IsLogMajorizedBy h.posSemidef_left.isHermitian.eigenvalues₀
      h.posSemidef_right.isHermitian.eigenvalues₀ := h.2.2.1

/-- Prefix-product inequality on sorted eigenvalues from `IsLogMajorizedBy A B`. -/
theorem IsLogMajorizedBy.prod_eigenvalues₀_le {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B)
    (k : ℕ) :
    (∏ j : Fin (Fintype.card n) with j.val < k, h.posSemidef_left.isHermitian.eigenvalues₀ j) ≤
      ∏ j : Fin (Fintype.card n) with j.val < k, h.posSemidef_right.isHermitian.eigenvalues₀ j :=
  h.eigenvalues₀_isLogMajorizedBy.prod_le k

/-- Reflexivity of matrix log-majorization on positive semidefinite matrices. -/
theorem PosSemidef.isLogMajorizedBy_refl {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    IsLogMajorizedBy A A :=
  ⟨hA, hA,
    TauCeti.IsLogMajorizedBy.refl hA.isHermitian.eigenvalues₀_antitone hA.eigenvalues₀_nonneg, rfl⟩

/-- Transitivity of matrix log-majorization. -/
@[trans]
theorem IsLogMajorizedBy.trans {A B C : Matrix n n 𝕜} (hAB : IsLogMajorizedBy A B)
    (hBC : IsLogMajorizedBy B C) : IsLogMajorizedBy A C :=
  ⟨hAB.posSemidef_left, hBC.posSemidef_right,
    hAB.eigenvalues₀_isLogMajorizedBy.trans hBC.eigenvalues₀_isLogMajorizedBy,
    hAB.det_eq.trans hBC.det_eq⟩

/-- Hermitian matrices with equal characteristic polynomials have identical decreasing eigenvalue
tuples `eigenvalues₀`. -/
theorem IsHermitian.eigenvalues₀_eq_of_charpoly_eq {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  apply List.ofFn_injective
  rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]

/-- Similarity by an invertible matrix `C` preserves the decreasing eigenvalue tuple `eigenvalues₀`
between Hermitian matrices. -/
theorem IsHermitian.eigenvalues₀_eq_of_isUnit_conj {A B C : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hC : IsUnit C) (hconj : A = C * B * C⁻¹) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hchar : A.charpoly = B.charpoly := by
    rw [hconj, charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hCdet,
      Matrix.one_mul]
  exact hA.eigenvalues₀_eq_of_charpoly_eq hB hchar

/-- A Hermitian matrix sharing its characteristic polynomial with a positive semidefinite matrix is
positive semidefinite. -/
theorem PosSemidef.of_charpoly_eq {A B : Matrix n n 𝕜} (hB : B.PosSemidef) (hA : A.IsHermitian)
    (hchar : A.charpoly = B.charpoly) : A.PosSemidef := by
  have heig : hA.eigenvalues₀ = hB.isHermitian.eigenvalues₀ :=
    hA.eigenvalues₀_eq_of_charpoly_eq hB.isHermitian hchar
  have hspec : A = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
    have h0 := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  rw [hspec]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine (PosSemidef.diagonal fun i ↦
    RCLike.nonneg_iff.mpr ⟨?_, by simp⟩).mul_mul_conjTranspose_same _
  have hi : hA.eigenvalues i = hB.isHermitian.eigenvalues₀ (e.symm i) := by
    calc hA.eigenvalues i = hA.eigenvalues (e (e.symm i)) := by rw [e.apply_symm_apply]
      _ = hA.eigenvalues₀ (e.symm i) := hA.eigenvalues_apply_equivOfCardEq (e.symm i)
      _ = hB.isHermitian.eigenvalues₀ (e.symm i) := congrFun heig (e.symm i)
  simpa [hi] using hB.eigenvalues₀_nonneg (e.symm i)

/-- A Hermitian matrix sharing its characteristic polynomial with a positive semidefinite matrix `B`
is log-majorized by `B`. -/
theorem PosSemidef.isLogMajorizedBy_of_charpoly_eq {A B : Matrix n n 𝕜} (hB : B.PosSemidef)
    (hA : A.IsHermitian) (hchar : A.charpoly = B.charpoly) : IsLogMajorizedBy A B := by
  have hA_psd : A.PosSemidef := hB.of_charpoly_eq hA hchar
  have hdet : A.det = B.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, hchar]
  refine ⟨hA_psd, hB, ?_, hdet⟩
  rw [hA.eigenvalues₀_eq_of_charpoly_eq hB.isHermitian hchar]
  exact TauCeti.IsLogMajorizedBy.refl hB.isHermitian.eigenvalues₀_antitone hB.eigenvalues₀_nonneg

/-- Any Hermitian matrix similar to a positive semidefinite matrix `B` via an invertible matrix `C`
is log-majorized by `B`. -/
theorem PosSemidef.isLogMajorizedBy_of_isUnit_conj {B C : Matrix n n 𝕜} (hB : B.PosSemidef)
    (hC : IsUnit C) (hA : (C * B * C⁻¹).IsHermitian) :
    IsLogMajorizedBy (C * B * C⁻¹) B := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  refine hB.isLogMajorizedBy_of_charpoly_eq hA ?_
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hCdet, Matrix.one_mul]

/-- Unitary conjugation preserves matrix log-majorization. -/
theorem isLogMajorizedBy_of_unitary_conj {A U : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hU : U ∈ unitaryGroup n 𝕜) : IsLogMajorizedBy (U * A * Uᴴ) A := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  refine hA.isLogMajorizedBy_of_charpoly_eq (hA.mul_mul_conjTranspose_same U).isHermitian ?_
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]

private lemma isLogMajorizedBy_unitary_conj_symm {A U : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hU : U ∈ unitaryGroup n 𝕜) : IsLogMajorizedBy A (U * A * Uᴴ) := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  refine (hA.mul_mul_conjTranspose_same U).isLogMajorizedBy_of_charpoly_eq hA.isHermitian ?_
  rw [charpoly_mul_comm (U * A) Uᴴ, ← Matrix.mul_assoc, hUU', Matrix.one_mul]

/-- Unitary conjugation on the left preserves `Matrix.IsLogMajorizedBy`. -/
@[simp]
theorem isLogMajorizedBy_unitary_conj_left_iff {A B U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) :
    IsLogMajorizedBy (U * A * Uᴴ) B ↔ IsLogMajorizedBy A B := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  refine ⟨fun h ↦ ?_, fun h ↦ (isLogMajorizedBy_of_unitary_conj h.posSemidef_left hU).trans h⟩
  have hcancel : Uᴴ * (U * A * Uᴴ) * U = A := by
    calc Uᴴ * (U * A * Uᴴ) * U = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  have hA : A.PosSemidef := hcancel ▸ h.posSemidef_left.conjTranspose_mul_mul_same U
  exact (isLogMajorizedBy_unitary_conj_symm hA hU).trans h

/-- Unitary conjugation on the right preserves `Matrix.IsLogMajorizedBy`. -/
@[simp]
theorem isLogMajorizedBy_unitary_conj_right_iff {A B U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) :
    IsLogMajorizedBy A (U * B * Uᴴ) ↔ IsLogMajorizedBy A B := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  refine ⟨fun h ↦ ?_, fun h ↦ h.trans (isLogMajorizedBy_unitary_conj_symm h.posSemidef_right hU)⟩
  have hcancel : Uᴴ * (U * B * Uᴴ) * U = B := by
    calc Uᴴ * (U * B * Uᴴ) * U = (Uᴴ * U) * B * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  have hB : B.PosSemidef := hcancel ▸ h.posSemidef_right.conjTranspose_mul_mul_same U
  exact h.trans (isLogMajorizedBy_of_unitary_conj hB hU)

/-- `Mᴴ * M` and `M * Mᴴ` have identical decreasing eigenvalue tuples `eigenvalues₀`. -/
theorem eigenvalues₀_conjTranspose_mul_self_eq (M : Matrix n n 𝕜) :
    (isHermitian_conjTranspose_mul_self M).eigenvalues₀ =
      (isHermitian_mul_conjTranspose_self M).eigenvalues₀ :=
  (isHermitian_conjTranspose_mul_self M).eigenvalues₀_eq_of_charpoly_eq
    (isHermitian_mul_conjTranspose_self M) (charpoly_mul_comm Mᴴ M)

/-- `Mᴴ * M` is log-majorized by `M * Mᴴ` (and vice versa) for every square matrix `M`. -/
theorem isLogMajorizedBy_conjTranspose_mul_self (M : Matrix n n 𝕜) :
    IsLogMajorizedBy (Mᴴ * M) (M * Mᴴ) := by
  have hMM : (M * Mᴴ).PosSemidef := by
    simpa only [Matrix.mul_one] using
      (PosSemidef.one (n := n) (R := 𝕜)).mul_mul_conjTranspose_same M
  exact hMM.isLogMajorizedBy_of_charpoly_eq (isHermitian_conjTranspose_mul_self M)
    (charpoly_mul_comm Mᴴ M)

/-- For positive semidefinite `X, Y`, `CFC.sqrt X * Y * CFC.sqrt X` and
`CFC.sqrt Y * X * CFC.sqrt Y` have identical decreasing eigenvalue tuples `eigenvalues₀`. -/
theorem PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_comm {X Y : Matrix n n 𝕜} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) :
    (isHermitian_sqrt_mul_mul_sqrt X hY.isHermitian).eigenvalues₀ =
      (isHermitian_sqrt_mul_mul_sqrt Y hX.isHermitian).eigenvalues₀ := by
  let M : Matrix n n 𝕜 := CFC.sqrt X * CFC.sqrt Y
  have hXs := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hYs := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq
  have hMM : M * Mᴴ = CFC.sqrt X * Y * CFC.sqrt X := by
    simp only [M, conjTranspose_mul, hXs, hYs, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (CFC.sqrt Y), CFC.sqrt_mul_sqrt_self Y hY.nonneg]
  have hMM' : Mᴴ * M = CFC.sqrt Y * X * CFC.sqrt Y := by
    simp only [M, conjTranspose_mul, hXs, hYs, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (CFC.sqrt X), CFC.sqrt_mul_sqrt_self X hX.nonneg]
  exact (isHermitian_sqrt_mul_mul_sqrt X hY.isHermitian).eigenvalues₀_eq_of_charpoly_eq
    (isHermitian_sqrt_mul_mul_sqrt Y hX.isHermitian) (by rw [← hMM, ← hMM', charpoly_mul_comm])

/-- For positive semidefinite `X, Y`, `X ^ (1 / 2) * Y * X ^ (1 / 2)` is log-majorized by
`Y ^ (1 / 2) * X * Y ^ (1 / 2)`. -/
theorem PosSemidef.isLogMajorizedBy_rpow_half_mul_mul_comm {X Y : Matrix n n 𝕜} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) :
    IsLogMajorizedBy (X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2))
      (Y ^ ((1 : ℝ) / 2) * X * Y ^ ((1 : ℝ) / 2)) := by
  let M : Matrix n n 𝕜 := Y ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2)
  have hXh := (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := X) (y := (1 : ℝ) / 2))).isHermitian
  have hYh := (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := Y) (y := (1 : ℝ) / 2))).isHermitian
  have hMM' : Mᴴ * M = X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2) := by
    simp only [M, conjTranspose_mul, hXh.eq, hYh.eq, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (Y ^ _), ← CFC.sqrt_eq_rpow, CFC.sqrt_mul_sqrt_self Y hY.nonneg]
  have hMM : M * Mᴴ = Y ^ ((1 : ℝ) / 2) * X * Y ^ ((1 : ℝ) / 2) := by
    simp only [M, conjTranspose_mul, hXh.eq, hYh.eq, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (X ^ _), ← CFC.sqrt_eq_rpow, CFC.sqrt_mul_sqrt_self X hX.nonneg]
  simpa only [hMM', hMM] using isLogMajorizedBy_conjTranspose_mul_self M

private lemma eigenvalues₀_eq_of_charpoly_prod {M : Matrix n n 𝕜} (hM : M.IsHermitian)
    {μ : Fin (Fintype.card n) → ℝ} (hanti : Antitone μ)
    (hchar : M.charpoly = ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (μ i : 𝕜))) :
    hM.eigenvalues₀ = μ := by
  have hroots : (M.charpoly.roots.map RCLike.re) = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Function.comp_def]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  apply List.ofFn_injective
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀]
  simp only [hroots, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn

/-- For positive semidefinite `A` and `r > 0`, the decreasing eigenvalues of `A ^ r` are the
`r`-th powers of the decreasing eigenvalues of `A`. -/
theorem PosSemidef.eigenvalues₀_rpow {A : Matrix n n 𝕜} (hA : A.PosSemidef) {r : ℝ} (hr : 0 < r)
    (hAr : (A ^ r).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := r))).isHermitian) :
    hAr.eigenvalues₀ = fun i ↦ (hA.isHermitian.eigenvalues₀ i) ^ r := by
  refine eigenvalues₀_eq_of_charpoly_prod hAr
    (fun _ j hij ↦ Real.rpow_le_rpow (hA.eigenvalues₀_nonneg j)
      (hA.isHermitian.eigenvalues₀_antitone hij) hr.le) ?_
  rw [spectral_rpow_eq hA, charpoly_mul_comm, ← Matrix.mul_assoc,
    show (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *
      hA.isHermitian.eigenvectorUnitary = 1 by
        simpa [star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary,
    Matrix.one_mul, charpoly_diagonal]
  exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
    fun i ↦ by rw [hA.isHermitian.eigenvalues_apply_equivOfCardEq]).symm

/-- Positive real powers preserve matrix log-majorization. -/
theorem IsLogMajorizedBy.rpow {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B) {r : ℝ}
    (hr : 0 < r) : IsLogMajorizedBy (A ^ r) (B ^ r) := by
  have hA := h.posSemidef_left; have hB := h.posSemidef_right
  refine ⟨nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := r)),
    nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := B) (y := r)), ?_,
    by rw [hA.det_rpow, hB.det_rpow, h.det_eq]⟩
  rw [hA.eigenvalues₀_rpow hr, hB.eigenvalues₀_rpow hr]
  refine TauCeti.isLogMajorizedBy_iff.mpr
    ⟨fun _ _ hij ↦ Real.rpow_le_rpow (hA.eigenvalues₀_nonneg _)
        (hA.isHermitian.eigenvalues₀_antitone hij) hr.le,
      fun _ _ hij ↦ Real.rpow_le_rpow (hB.eigenvalues₀_nonneg _)
        (hB.isHermitian.eigenvalues₀_antitone hij) hr.le,
      fun i ↦ Real.rpow_nonneg (hA.eigenvalues₀_nonneg i) r,
      fun i ↦ Real.rpow_nonneg (hB.eigenvalues₀_nonneg i) r, fun k ↦ ?_⟩
  rw [Real.finsetProd_rpow _ _ (fun j _ ↦ hA.eigenvalues₀_nonneg j) r,
    Real.finsetProd_rpow _ _ (fun j _ ↦ hB.eigenvalues₀_nonneg j) r]
  exact Real.rpow_le_rpow (Finset.prod_nonneg fun j _ ↦ hA.eigenvalues₀_nonneg j)
    (h.eigenvalues₀_isLogMajorizedBy.prod_le k) hr.le

/-- Nonnegative real powers preserve matrix log-majorization (`r ≥ 0`). -/
theorem IsLogMajorizedBy.rpow_of_nonneg {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B) {r : ℝ}
    (hr : 0 ≤ r) : IsLogMajorizedBy (A ^ r) (B ^ r) := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [CFC.rpow_zero A h.posSemidef_left.nonneg, CFC.rpow_zero B h.posSemidef_right.nonneg]
    exact PosSemidef.one.isLogMajorizedBy_refl
  · exact h.rpow hrpos

/-- Nonnegative real scalar multiplication preserves matrix log-majorization. -/
theorem IsLogMajorizedBy.smul {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B) {c : ℝ}
    (hc : 0 ≤ c) : IsLogMajorizedBy (c • A) (c • B) := by
  have hA := h.posSemidef_left; have hB := h.posSemidef_right
  have hcA : (c • A).PosSemidef := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hA.smul (RCLike.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩)
  have hcB : (c • B).PosSemidef := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hB.smul (RCLike.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩)
  have heig : ∀ {M : Matrix n n 𝕜} (hM : M.PosSemidef) (hcM : (c • M).PosSemidef),
      hcM.isHermitian.eigenvalues₀ = fun i ↦ c * hM.isHermitian.eigenvalues₀ i := by
    intro M hM hcM
    set U : Matrix n n 𝕜 := (hM.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
    have hUU' : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
    have hspec : c • M =
        U * diagonal (fun i ↦ ((c * hM.isHermitian.eigenvalues i : ℝ) : 𝕜)) * Uᴴ := by
      have h0 := hM.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0
      conv_lhs => rw [h0]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 3; ext i
      simp only [Function.comp_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜),
        smul_eq_mul, RCLike.ofReal_mul]
    refine eigenvalues₀_eq_of_charpoly_prod hcM.isHermitian
      (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hM.isHermitian.eigenvalues₀_antitone hij) hc) ?_
    rw [hspec, charpoly_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul, charpoly_diagonal]
    exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
      fun i ↦ by rw [hM.isHermitian.eigenvalues_apply_equivOfCardEq]).symm
  refine ⟨hcA, hcB, ?_, ?_⟩
  · rw [heig hA hcA, heig hB hcB]
    refine TauCeti.isLogMajorizedBy_iff.mpr
      ⟨fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hA.isHermitian.eigenvalues₀_antitone hij) hc,
        fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hB.isHermitian.eigenvalues₀_antitone hij) hc,
        fun i ↦ mul_nonneg hc (hA.eigenvalues₀_nonneg i),
        fun i ↦ mul_nonneg hc (hB.eigenvalues₀_nonneg i), fun k ↦ ?_⟩
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    exact mul_le_mul_of_nonneg_left (h.prod_eigenvalues₀_le k) (pow_nonneg hc _)
  · simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜), det_smul, h.det_eq]

/-- Decreasing sorted eigenvalues of the inverse of a positive definite matrix `A`:
`λ_i(A⁻¹) = (λ_{m - 1 - i}(A))⁻¹`. -/
theorem PosDef.eigenvalues₀_inv_eq {A : Matrix n n 𝕜} (hA : A.PosDef) :
    hA.inv.isHermitian.eigenvalues₀ = fun i ↦ (hA.isHermitian.eigenvalues₀ (Fin.rev i))⁻¹ := by
  have hpos : ∀ i, 0 < hA.isHermitian.eigenvalues₀ i := fun i ↦ by
    rw [← hA.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hA.eigenvalues_pos _
  refine eigenvalues₀_eq_of_charpoly_prod hA.inv.isHermitian
    (fun i _ hij ↦ inv_anti₀ (hpos (Fin.rev i))
      (hA.isHermitian.eigenvalues₀_antitone (Fin.rev_anti hij))) ?_
  rw [posDef_inv_eq_rpow_neg_one hA, spectral_rpow_eq hA.posSemidef, charpoly_mul_comm,
    ← Matrix.mul_assoc,
    show (hA.posSemidef.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *
      hA.posSemidef.isHermitian.eigenvectorUnitary = 1 by
        simpa [star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hA.posSemidef.isHermitian.eigenvectorUnitary,
    Matrix.one_mul, charpoly_diagonal]
  let e := Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
  exact (Fintype.prod_equiv e _ _ fun i ↦ by
    simp only [e, Equiv.trans_apply, Fin.revPerm_apply, Real.rpow_neg_one,
      hA.isHermitian.eigenvalues_apply_equivOfCardEq]).symm

/-- Matrix inversion preserves log-majorization on positive definite matrices. -/
theorem PosDef.isLogMajorizedBy_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (h : IsLogMajorizedBy A B) : IsLogMajorizedBy A⁻¹ B⁻¹ := by
  have hposA : ∀ i, 0 < hA.isHermitian.eigenvalues₀ i := fun i ↦ by
    rw [← hA.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hA.eigenvalues_pos _
  have hposB : ∀ i, 0 < hB.isHermitian.eigenvalues₀ i := fun i ↦ by
    rw [← hB.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hB.eigenvalues_pos _
  have hfull : ∀ {M : Matrix n n 𝕜} (hM : M.PosDef),
      (∏ i : Fin (Fintype.card n), hM.isHermitian.eigenvalues₀ i) = RCLike.re M.det := by
    intro M hM
    rw [hM.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
    exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
      fun i ↦ (hM.isHermitian.eigenvalues_apply_equivOfCardEq i).symm
  have hinv_prod : ∀ {M : Matrix n n 𝕜} (hM : M.PosDef)
      (hpos : ∀ i, 0 < hM.isHermitian.eigenvalues₀ i) (k : ℕ),
      (∏ j : Fin (Fintype.card n) with j.val < k,
        (hM.isHermitian.eigenvalues₀ (Fin.rev j))⁻¹) =
        (∏ i : Fin (Fintype.card n) with i.val < Fintype.card n - k,
          hM.isHermitian.eigenvalues₀ i) / RCLike.re M.det := by
    intro M hM hpos k
    set m := Fintype.card n
    set v := hM.isHermitian.eigenvalues₀
    have hdet_pos : 0 < RCLike.re M.det := (RCLike.pos_iff.mp hM.det_pos).1
    rcases le_or_gt m k with hmk | hkm
    · have hsub : m - k = 0 := Nat.sub_eq_zero_of_le hmk
      rw [hsub, Finset.filter_true_of_mem fun j _ ↦ lt_of_lt_of_le j.isLt hmk,
        show Finset.univ.filter (fun i : Fin m ↦ i.val < 0) = ∅ by ext; simp,
        Finset.prod_empty, Finset.prod_inv_distrib, one_div]
      congr 1
      calc (∏ x : Fin m, v (Fin.rev x)) = ∏ x : Fin m, v x :=
            Equiv.prod_comp Fin.revPerm v
        _ = RCLike.re M.det := hfull hM
    · have hrev : (∏ j : Fin m with j.val < k, v (Fin.rev j)) =
          ∏ i : Fin m with ¬ i.val < m - k, v i := by
        refine Finset.prod_bij (fun j _ ↦ Fin.rev j) (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun i hi ↦ ⟨Fin.rev i, ?_, Fin.rev_rev i⟩)
          (fun _ _ ↦ rfl)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
          have := j.isLt; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢
          have := i.isLt; omega
      have hpart := Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin m ↦ i.val < m - k) v
      rw [hfull hM, ← hrev] at hpart
      have hhead_pos : 0 < ∏ i : Fin m with i.val < m - k, v i :=
        Finset.prod_pos fun i _ ↦ hpos i
      rw [Finset.prod_inv_distrib, ← hpart]
      dsimp only [m] at hhead_pos ⊢
      rw [← one_div, ← mul_div_mul_left 1 _ hhead_pos.ne', mul_one]
  refine ⟨hA.inv.posSemidef, hB.inv.posSemidef, ?_,
    by rw [Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, h.det_eq]⟩
  rw [hA.eigenvalues₀_inv_eq, hB.eigenvalues₀_inv_eq]
  refine TauCeti.isLogMajorizedBy_iff.mpr
    ⟨fun i j hij ↦ inv_anti₀ (hposA (Fin.rev i))
        (hA.isHermitian.eigenvalues₀_antitone (Fin.rev_anti hij)),
      fun i j hij ↦ inv_anti₀ (hposB (Fin.rev i))
        (hB.isHermitian.eigenvalues₀_antitone (Fin.rev_anti hij)),
      fun i ↦ inv_nonneg.mpr (hposA (Fin.rev i)).le,
      fun i ↦ inv_nonneg.mpr (hposB (Fin.rev i)).le, fun k ↦ ?_⟩
  rw [hinv_prod hA hposA k, hinv_prod hB hposB k, h.det_eq]
  exact div_le_div_of_nonneg_right (h.prod_eigenvalues₀_le _)
    (RCLike.pos_iff.mp hB.det_pos).1.le

/-- Every real power `r : ℝ` (positive, zero, or negative) preserves log-majorization between
positive definite matrices. -/
theorem PosDef.isLogMajorizedBy_rpow {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (h : IsLogMajorizedBy A B) (r : ℝ) : IsLogMajorizedBy (A ^ r) (B ^ r) := by
  rcases le_or_gt 0 r with hr | hr
  · exact h.rpow_of_nonneg hr
  · have hneg : 0 < -r := neg_pos.mpr hr
    have hstep := (hA.isLogMajorizedBy_inv hB h).rpow hneg
    rwa [← hA.rpow_neg (-r), ← hB.rpow_neg (-r), neg_neg] at hstep

/-- Matrix log-majorization implies Euclidean operator-norm dominance `‖A‖ ≤ ‖B‖`. -/
theorem IsLogMajorizedBy.l2_opNorm_le {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B) :
    ‖A‖ ≤ ‖B‖ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim A 0, Subsingleton.elim B 0]
  · rw [h.posSemidef_left.l2_opNorm_eq_eigenvalues₀_zero,
      h.posSemidef_right.l2_opNorm_eq_eigenvalues₀_zero]
    have h1 := h.prod_eigenvalues₀_le 1
    have h0 : ∀ v : Fin (Fintype.card n) → ℝ,
        (∏ j : Fin (Fintype.card n) with j.val < 1, v j) = v ⟨0, Fintype.card_pos⟩ := fun v ↦ by
      refine Finset.prod_eq_single (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n))
        (fun j hj hne ↦ ?_) (fun hnot ↦ absurd (by simp) hnot)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact absurd (Fin.ext (Nat.lt_one_iff.mp hj)) hne
    rwa [h0, h0] at h1

/-- Matrix log-majorization implies `RCLike.re A.trace ≤ RCLike.re B.trace`. -/
theorem IsLogMajorizedBy.re_trace_le {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B) :
    RCLike.re A.trace ≤ RCLike.re B.trace := by
  have htr : ∀ {M : Matrix n n 𝕜} (hM : M.IsHermitian),
      RCLike.re M.trace = ∑ i : Fin (Fintype.card n), hM.eigenvalues₀ i := fun hM ↦ by
    rw [hM.trace_eq_sum_eigenvalues, map_sum]; simp only [RCLike.ofReal_re]
    exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
      fun i ↦ (hM.eigenvalues_apply_equivOfCardEq i).symm).symm
  rw [htr h.posSemidef_left.isHermitian, htr h.posSemidef_right.isHermitian]
  exact h.eigenvalues₀_isLogMajorizedBy.sum_map_le (ψ := id) (fun _ _ _ _ huv ↦ huv) convexOn_exp

/-- Matrix log-majorization implies `A.trace ≤ B.trace` in the scalar order on `𝕜`. -/
theorem IsLogMajorizedBy.trace_le {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B) :
    A.trace ≤ B.trace := by
  have him : ∀ {M : Matrix n n 𝕜}, M.IsHermitian → RCLike.im M.trace = 0 := fun hM ↦ by
    rw [hM.trace_eq_sum_eigenvalues, map_sum]; simp
  rw [RCLike.le_iff_re_im]
  exact ⟨h.re_trace_le,
    by rw [him h.posSemidef_left.isHermitian, him h.posSemidef_right.isHermitian]⟩

/-- Matrix log-majorization implies `RCLike.re (A ^ r).trace ≤ RCLike.re (B ^ r).trace` for every
`r ≥ 0`. -/
theorem IsLogMajorizedBy.re_trace_rpow_le {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B)
    {r : ℝ} (hr : 0 ≤ r) : RCLike.re (A ^ r).trace ≤ RCLike.re (B ^ r).trace :=
  (h.rpow_of_nonneg hr).re_trace_le

/-- Matrix log-majorization implies `(A ^ r).trace ≤ (B ^ r).trace` for every `r ≥ 0`. -/
theorem IsLogMajorizedBy.trace_rpow_le {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy A B)
    {r : ℝ} (hr : 0 ≤ r) : (A ^ r).trace ≤ (B ^ r).trace :=
  (h.rpow_of_nonneg hr).trace_le

/-- On positive definite matrices, `IsLogMajorizedBy A B` implies
`RCLike.re (A ^ r).trace ≤ RCLike.re (B ^ r).trace` for every real exponent `r : ℝ`. -/
theorem PosDef.re_trace_rpow_le_of_isLogMajorizedBy {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (h : IsLogMajorizedBy A B) (r : ℝ) :
    RCLike.re (A ^ r).trace ≤ RCLike.re (B ^ r).trace :=
  (hA.isLogMajorizedBy_rpow hB h r).re_trace_le

/-- On positive definite matrices, `IsLogMajorizedBy A B` implies `(A ^ r).trace ≤ (B ^ r).trace`
for every real exponent `r : ℝ`. -/
theorem PosDef.trace_rpow_le_of_isLogMajorizedBy {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (h : IsLogMajorizedBy A B) (r : ℝ) :
    (A ^ r).trace ≤ (B ^ r).trace :=
  (hA.isLogMajorizedBy_rpow hB h r).trace_le

/-- **Compound-matrix operator-norm criterion for log-majorization**: positive semidefinite
`m × m` matrices with equal determinant and `‖compoundMatrix k A‖ ≤ ‖compoundMatrix k B‖` for all
`k ≤ m` satisfy `IsLogMajorizedBy A B`. -/
theorem PosSemidef.isLogMajorizedBy_of_l2_opNorm_compoundMatrix_le {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (hdet : A.det = B.det)
    (hnorm : ∀ k, k ≤ m → ∀ [DecidableEq (Fin k ↪o Fin m)],
      ‖compoundMatrix k A‖ ≤ ‖compoundMatrix k B‖) :
    IsLogMajorizedBy A B := by
  classical
  refine ⟨hA, hB, TauCeti.isLogMajorizedBy_iff.mpr ⟨hA.isHermitian.eigenvalues₀_antitone,
    hB.isHermitian.eigenvalues₀_antitone, hA.eigenvalues₀_nonneg, hB.eigenvalues₀_nonneg,
    fun k ↦ ?_⟩, hdet⟩
  have hprod_eq : ∀ {M : Matrix (Fin m) (Fin m) 𝕜} (hM : M.PosSemidef) {k : ℕ} (hk : k ≤ m),
      (∏ j : Fin (Fintype.card (Fin m)) with j.val < k, hM.isHermitian.eigenvalues₀ j) =
        ∏ i : Fin k, hM.isHermitian.eigenvalues₀
          (Fin.castLE (by simpa [Fintype.card_fin] using hk) i) := fun {M} hM {k} hk ↦ by
    have hk' : k ≤ Fintype.card (Fin m) := by simpa [Fintype.card_fin] using hk
    have hmap := Finset.prod_map Finset.univ (Fin.castLEEmb hk') hM.isHermitian.eigenvalues₀
    simp only [Fin.castLEEmb_apply] at hmap; rw [← hmap]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  by_cases hk : k ≤ m
  · rw [hprod_eq hA hk, hprod_eq hB hk, ← hA.l2_opNorm_compoundMatrix hk,
      ← hB.l2_opNorm_compoundMatrix hk]; exact hnorm k hk
  · have hfilter : ∀ {M : Matrix (Fin m) (Fin m) 𝕜} (hM : M.PosSemidef),
        (∏ j : Fin (Fintype.card (Fin m)) with j.val < k, hM.isHermitian.eigenvalues₀ j) =
          RCLike.re M.det := fun hM ↦ by
      rw [Finset.filter_true_of_mem fun j _ ↦ by
        have := j.isLt; simp [Fintype.card_fin] at this; omega]
      rw [hM.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
      exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
        _ _ fun i ↦ (hM.isHermitian.eigenvalues_apply_equivOfCardEq i).symm)
    rw [hfilter hA, hfilter hB, hdet]

omit [DecidableEq n] in
private lemma submatrix_equiv_mul {m' : Type*} [Fintype m'] (e : m' ≃ n)
    (A B : Matrix n n 𝕜) : (A * B).submatrix e e = A.submatrix e e * B.submatrix e e :=
  submatrix_mul A B e e e e.bijective

private lemma submatrix_equiv_inv {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m' ≃ n)
    {A : Matrix n n 𝕜} (hA : IsUnit A) : A⁻¹.submatrix e e = (A.submatrix e e)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← submatrix_equiv_mul e,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), submatrix_one_equiv])).symm

private lemma submatrix_equiv_rpow {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m' ≃ n)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (t : ℝ) :
    (A ^ t).submatrix e e = (A.submatrix e e) ^ t := by
  let P : Matrix m' n 𝕜 := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have hPAP : ∀ M : Matrix n n 𝕜, M.submatrix e e = P * M * Pᴴ := fun M ↦ by
    ext i j; simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e j)]
    · rw [Finset.sum_eq_single (e i)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPP' : Pᴴ * P = 1 := by
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro a _ ha; simp [show e a ≠ i from fun h ↦ ha (e.symm_apply_eq.mpr h.symm).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAe : (A.submatrix e e).PosSemidef := hA.submatrix e
  have hcfc := hAe.isHermitian.cfc_mul_eq_mul_cfc hA.isHermitian
    (by rw [hPAP A, Matrix.mul_assoc, Matrix.mul_assoc, hPP', Matrix.mul_one]) (fun x : ℝ ↦ x ^ t)
  rw [← CFC.rpow_eq_cfc_real hAe.nonneg, ← CFC.rpow_eq_cfc_real hA.nonneg] at hcfc
  have hPP : P * Pᴴ = 1 := by simpa only [Matrix.mul_one, submatrix_one_equiv] using (hPAP 1).symm
  rw [hPAP (A ^ t), ← hcfc, Matrix.mul_assoc, hPP, Matrix.mul_one]

private lemma submatrix_equiv_weightedGeometricMean {m' : Type*} [Fintype m'] [DecidableEq m']
    (e : m' ≃ n) {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    (weightedGeometricMean t A B).submatrix e e =
      weightedGeometricMean t (A.submatrix e e) (B.submatrix e e) := by
  have hmid := posDef_herm_conj hB (hA.rpow_posDef (-(1 : ℝ) / 2))
  rw [weightedGeometricMean_def, weightedGeometricMean_def, submatrix_equiv_mul e,
    submatrix_equiv_mul e, submatrix_equiv_rpow e hA.posSemidef,
    submatrix_equiv_rpow e hmid.posSemidef, submatrix_equiv_mul e, submatrix_equiv_mul e,
    submatrix_equiv_rpow e hA.posSemidef]

private lemma isLogMajorizedBy_of_submatrix_equiv {m' : Type*} [Fintype m'] [DecidableEq m']
    (e : m' ≃ n) {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy (A.submatrix e e) (B.submatrix e e)) :
    IsLogMajorizedBy A B := by
  have hA : A.PosSemidef := by simpa [submatrix_submatrix] using h.posSemidef_left.submatrix e.symm
  have hB : B.PosSemidef := by simpa [submatrix_submatrix] using h.posSemidef_right.submatrix e.symm
  have hcard : Fintype.card n = Fintype.card m' := (Fintype.card_congr e).symm
  have heig : ∀ {M : Matrix n n 𝕜} (hM : M.IsHermitian),
      hM.eigenvalues₀ = (hM.submatrix e).eigenvalues₀ ∘ Fin.cast hcard := fun {M} hM ↦ by
    have hchar : M.charpoly = (M.submatrix e e).charpoly := by
      simp only [Matrix.charpoly, Matrix.charmatrix]; rw [← det_submatrix_equiv_self e]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show e i ≠ e j from fun h ↦ hij (e.injective h)]
    have hsort : List.ofFn hM.eigenvalues₀ = List.ofFn (hM.submatrix e).eigenvalues₀ := by
      rw [← hM.sort_roots_charpoly_eq_eigenvalues₀,
        ← (hM.submatrix e).sort_roots_charpoly_eq_eigenvalues₀, hchar]
    ext i
    have hget := congrArg (fun l ↦ l[i.val]?) hsort
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      show i.val < Fintype.card m' from hcard ▸ i.isLt] at hget
    exact Option.some.inj hget
  refine ⟨hA, hB, TauCeti.isLogMajorizedBy_iff.mpr ⟨hA.isHermitian.eigenvalues₀_antitone,
    hB.isHermitian.eigenvalues₀_antitone, hA.eigenvalues₀_nonneg, hB.eigenvalues₀_nonneg,
    fun k ↦ ?_⟩, ?_⟩
  · have hprod : ∀ {M : Matrix n n 𝕜} (hM : M.IsHermitian),
        (∏ j : Fin (Fintype.card n) with j.val < k, hM.eigenvalues₀ j) =
          ∏ j : Fin (Fintype.card m') with j.val < k, (hM.submatrix e).eigenvalues₀ j := fun hM ↦ by
      rw [heig hM]
      refine Finset.prod_bij (fun j _ ↦ Fin.cast hcard j) (fun j hj ↦ by simpa using hj)
        (fun _ _ _ _ h ↦ by simpa using h)
        (fun b hb ↦ ⟨Fin.cast hcard.symm b, by simpa using hb, by simp⟩)
        (fun j _ ↦ by simp [Function.comp_apply])
    rw [hprod hA.isHermitian, hprod hB.isHermitian]
    exact h.eigenvalues₀_isLogMajorizedBy.prod_le k
  · have hd := h.det_eq; rwa [det_submatrix_equiv_self e A, det_submatrix_equiv_self e B] at hd

end MatrixLogMajorization

/-! ### Ando–Hiai Log-Majorization -/

section AndoHiai

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma weightedGeometricMean_rpow_left_le_one {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) {t r : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hr : 1 ≤ r)
    (hle : weightedGeometricMean t A B ≤ 1) :
    weightedGeometricMean (r * t / (1 - t + r * t)) (A ^ r) B ≤ 1 := by
  have hA2 := hA.rpow_posDef (-(1 : ℝ) / 2); have hmid := posDef_herm_conj hB hA2
  have hstep1 : (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t ≤ A⁻¹ := by
    have hc := conjugate_le_conjugate (A ^ (-(1 : ℝ) / 2)) hle
    rw [weightedGeometricMean_def, hA2.isHermitian.eq, Matrix.mul_one] at hc
    have hlhs : A ^ (-(1 : ℝ) / 2) * (A ^ ((1 : ℝ) / 2) *
        (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t * A ^ ((1 : ℝ) / 2)) *
        A ^ (-(1 : ℝ) / 2) = (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t := by
      simpa only [neg_neg, neg_div] using
        rpow_conj_cancel hA (-(1 : ℝ) / 2) ((A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t)
    have hrhs : A ^ (-(1 : ℝ) / 2) * A ^ (-(1 : ℝ) / 2) = A⁻¹ := by
      rw [← hA.rpow_add, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring,
        ← posDef_inv_eq_rpow_neg_one hA]
    rwa [hlhs, hrhs] at hc
  have hfur := hA.inv.furuta_inequality (hmid.rpow_posDef t) hstep1
    ((one_le_div ht.1).mpr ht.2.le) (sub_nonneg.mpr hr)
  have hAinv_pow : ∀ x : ℝ, A⁻¹ ^ x = A ^ (-x) := fun x ↦ (hA.rpow_neg x).symm
  have hinner : A⁻¹ ^ ((r - 1) / 2) *
      ((A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t) ^ (1 / t) * A⁻¹ ^ ((r - 1) / 2) =
      (A ^ r) ^ (-(1 : ℝ) / 2) * B * (A ^ r) ^ (-(1 : ℝ) / 2) := by
    rw [hAinv_pow, hmid.rpow_rpow, mul_one_div_cancel ht.1.ne',
      CFC.rpow_one _ hmid.posSemidef.nonneg, hA.rpow_rpow]
    simp only [← Matrix.mul_assoc]; rw [← hA.rpow_add]
    simp only [Matrix.mul_assoc]; rw [← hA.rpow_add]
    rw [show -((r - 1) / 2) + -(1 : ℝ) / 2 = r * (-(1 : ℝ) / 2) by ring,
      show -(1 : ℝ) / 2 + -((r - 1) / 2) = r * (-(1 : ℝ) / 2) by ring]
  have hexp : (1 + (r - 1)) / (1 / t + (r - 1)) = r * t / (1 - t + r * t) := by
    have hnum : 1 / t + (r - 1) = (1 - t + r * t) / t := by field_simp [ht.1.ne']; ring
    rw [show 1 + (r - 1) = r by ring, hnum, div_div_eq_mul_div]
  rw [hinner, hexp, hAinv_pow, show -(1 + (r - 1)) = r * (-1) by ring, ← hA.rpow_rpow] at hfur
  have hAr := hA.rpow_posDef r
  have hc := conjugate_le_conjugate ((A ^ r) ^ ((1 : ℝ) / 2)) hfur
  rwa [(hAr.rpow_posDef ((1 : ℝ) / 2)).isHermitian.eq, ← weightedGeometricMean_def,
    ← hAr.rpow_add, ← hAr.rpow_add, show (1 : ℝ) / 2 + -1 + 1 / 2 = 0 by ring,
    CFC.rpow_zero _ hAr.posSemidef.nonneg] at hc

/-- **Ando–Hiai operator-norm inequality**: for positive definite `A, B`, `t ∈ [0, 1]`, and `r ≥ 1`,
`weightedGeometricMean t A B ≤ 1` implies `weightedGeometricMean t (A ^ r) (B ^ r) ≤ 1`. -/
theorem PosDef.weightedGeometricMean_rpow_le_one_of_le_one {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 1 ≤ r)
    (hle : weightedGeometricMean t A B ≤ 1) :
    weightedGeometricMean t (A ^ r) (B ^ r) ≤ 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [hA.posSemidef.weightedGeometricMean_zero hB.posSemidef] at hle
    rw [(hA.rpow_posDef r).posSemidef.weightedGeometricMean_zero (hB.rpow_posDef r).posSemidef]
    exact hA.posSemidef.rpow_le_one_of_le_one hle (by linarith)
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [hA.weightedGeometricMean_one hB.posSemidef] at hle
    rw [(hA.rpow_posDef r).weightedGeometricMean_one (hB.rpow_posDef r).posSemidef]
    exact hB.posSemidef.rpow_le_one_of_le_one hle (by linarith)
  set t' : ℝ := r * t / (1 - t + r * t)
  have hden : 0 < 1 - t + r * t := by nlinarith
  have h1t' : 1 - t' = (1 - t) / (1 - t + r * t) := by simp only [t']; field_simp [hden.ne']; ring
  have h1 := weightedGeometricMean_rpow_left_le_one hA hB ⟨ht0, ht1⟩ hr hle
  rw [(hA.rpow_posDef r).weightedGeometricMean_comm hB] at h1
  have h2 := weightedGeometricMean_rpow_left_le_one hB (hA.rpow_posDef r)
    ⟨h1t' ▸ div_pos (sub_pos.mpr ht1) hden, h1t' ▸ (div_lt_one hden).mpr (by nlinarith)⟩ hr h1
  have hr0 : r ≠ 0 := by linarith
  have hexp : r * (1 - t') / (1 - (1 - t') + r * (1 - t')) = 1 - t := by
    rw [sub_sub_cancel, h1t']; simp only [t']
    calc r * ((1 - t) / (1 - t + r * t)) /
            (r * t / (1 - t + r * t) + r * ((1 - t) / (1 - t + r * t)))
        = (r * (1 - t) / (1 - t + r * t)) / ((r * t + r * (1 - t)) / (1 - t + r * t)) := by ring
      _ = r * (1 - t) / (r * t + r * (1 - t)) := div_div_div_cancel_right₀ hden.ne' _ _
      _ = r * (1 - t) / r := by congr 1; ring
      _ = 1 - t := mul_div_cancel_left₀ (1 - t) hr0
  rwa [hexp, ← (hA.rpow_posDef r).weightedGeometricMean_comm (hB.rpow_posDef r)] at h2

private lemma andoHiai_logMajorization_fin {m : ℕ} {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLogMajorizedBy (weightedGeometricMean t A B)
      ((weightedGeometricMean t (A ^ s) (B ^ s)) ^ (1 / s)) := by
  have hX := hA.weightedGeometricMean_posDef hB t
  have hY0 := (hA.rpow_posDef s).weightedGeometricMean_posDef (hB.rpow_posDef s) t
  have hAdet : 0 < RCLike.re A.det := (RCLike.pos_iff.mp hA.det_pos).1
  have hBdet : 0 < RCLike.re B.det := (RCLike.pos_iff.mp hB.det_pos).1
  have hdet : (weightedGeometricMean t A B).det =
      ((weightedGeometricMean t (A ^ s) (B ^ s)) ^ (1 / s)).det := by
    rw [hA.det_weightedGeometricMean hB t, hY0.posSemidef.det_rpow,
      (hA.rpow_posDef s).det_weightedGeometricMean (hB.rpow_posDef s) t,
      hA.posSemidef.det_rpow, hB.posSemidef.det_rpow, RCLike.ofReal_re, RCLike.ofReal_re,
      RCLike.ofReal_re]
    congr 1
    rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg hAdet.le _) _)
        (Real.rpow_nonneg (Real.rpow_nonneg hBdet.le _) _),
      ← Real.rpow_mul hAdet.le, ← Real.rpow_mul hAdet.le,
      ← Real.rpow_mul hBdet.le, ← Real.rpow_mul hBdet.le,
      show s * (1 - t) * (1 / s) = 1 - t by field_simp [hs.1.ne'],
      show s * t * (1 / s) = t by field_simp [hs.1.ne']]
  refine hX.posSemidef.isLogMajorizedBy_of_l2_opNorm_compoundMatrix_le
    (hY0.rpow_posDef (1 / s)).posSemidef hdet fun k hk _ ↦ ?_
  let P := compoundMatrix k (A ^ s); let Q := compoundMatrix k (B ^ s)
  have hP : P.PosDef := (hA.rpow_posDef s).compoundMatrix_posDef k
  have hQ : Q.PosDef := (hB.rpow_posDef s).compoundMatrix_posDef k
  have hPr : P ^ (1 / s) = compoundMatrix k A := by
    rw [← (hA.rpow_posDef s).compoundMatrix_rpow k (1 / s), hA.rpow_rpow,
      mul_one_div_cancel hs.1.ne', CFC.rpow_one A hA.posSemidef.nonneg]
  have hQr : Q ^ (1 / s) = compoundMatrix k B := by
    rw [← (hB.rpow_posDef s).compoundMatrix_rpow k (1 / s), hB.rpow_rpow,
      mul_one_div_cancel hs.1.ne', CFC.rpow_one B hB.posSemidef.nonneg]
  rw [hA.compoundMatrix_weightedGeometricMean k hB t, ← hPr, ← hQr,
    hY0.compoundMatrix_rpow k (1 / s),
    (hA.rpow_posDef s).compoundMatrix_weightedGeometricMean k (hB.rpow_posDef s) t,
    (hP.weightedGeometricMean_posDef hQ t).posSemidef.l2_opNorm_rpow (div_pos zero_lt_one hs.1)]
  have hne : Nonempty (Fin k ↪o Fin m) := ⟨Fin.castLEOrderEmb hk⟩
  set α : ℝ := ‖weightedGeometricMean t P Q‖
  have hα_pos : 0 < α := (hP.weightedGeometricMean_posDef hQ t).l2_opNorm_pos
  have hscaled_le : weightedGeometricMean t (α⁻¹ • P) (α⁻¹ • Q) ≤ 1 := by
    rw [hP.weightedGeometricMean_smul hQ (inv_pos.mpr hα_pos) (inv_pos.mpr hα_pos) t,
      ← Real.rpow_add (inv_pos.mpr hα_pos), sub_add_cancel, Real.rpow_one]
    exact (hP.weightedGeometricMean_posDef hQ t).inv_l2_opNorm_smul_le_one
  have hstep := (hP.smul (inv_pos.mpr hα_pos)).weightedGeometricMean_rpow_le_one_of_le_one
    (hQ.smul (inv_pos.mpr hα_pos)) ht ((one_le_div hs.1).mpr hs.2.le) hscaled_le
  rw [hP.smul_rpow (inv_pos.mpr hα_pos), hQ.smul_rpow (inv_pos.mpr hα_pos),
    (hP.rpow_posDef _).weightedGeometricMean_smul (hQ.rpow_posDef _)
      (Real.rpow_pos_of_pos (inv_pos.mpr hα_pos) _) (Real.rpow_pos_of_pos (inv_pos.mpr hα_pos) _) t,
    ← Real.rpow_add (Real.rpow_pos_of_pos (inv_pos.mpr hα_pos) _), sub_add_cancel, Real.rpow_one,
    Real.inv_rpow hα_pos.le] at hstep
  have hM := (hP.rpow_posDef (1 / s)).weightedGeometricMean_posDef (hQ.rpow_posDef (1 / s)) t
  exact hM.l2_opNorm_le_of_inv_smul_le_one (Real.rpow_pos_of_pos hα_pos _) hstep

/-- **Ando–Hiai log-majorization**: for positive definite `A, B`, `s ∈ (0, 1)`, and `t ∈ [0, 1]`,
`weightedGeometricMean t A B` is log-majorized by
`(weightedGeometricMean t (A ^ s) (B ^ s)) ^ (1 / s)`. -/
theorem PosDef.andoHiai_logMajorization {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLogMajorizedBy (weightedGeometricMean t A B)
      ((weightedGeometricMean t (A ^ s) (B ^ s)) ^ (1 / s)) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  refine isLogMajorizedBy_of_submatrix_equiv e ?_
  have hY0 := (hA.rpow_posDef s).weightedGeometricMean_posDef (hB.rpow_posDef s) t
  rw [submatrix_equiv_weightedGeometricMean e hA hB t, submatrix_equiv_rpow e hY0.posSemidef,
    submatrix_equiv_weightedGeometricMean e (hA.rpow_posDef s) (hB.rpow_posDef s) t,
    submatrix_equiv_rpow e hA.posSemidef, submatrix_equiv_rpow e hB.posSemidef]
  exact andoHiai_logMajorization_fin (hA.submatrix e.injective) (hB.submatrix e.injective) hs ht

end AndoHiai

/-! ### Reversed Generalized Bebiano–Lemos–Providência Log-Majorization -/

section ReversedGBLP

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Reversed GBLP operator-norm inequality**: for positive definite `X, Y` and `s ∈ (0, 1)`,
`X ^ (-(1 + s) / 2) * Y ^ (1 - s) * X ^ (-(1 + s) / 2) ≤ 1` implies
`X⁻¹ * (X ^ (1 / 2) * Y * X ^ (1 / 2)) ^ (1 - s) * X⁻¹ ≤ 1`. -/
theorem PosDef.inv_mul_rpow_sqrt_mul_mul_sqrt_inv_le_one {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hle : X ^ (-(1 + s) / 2) * Y ^ (1 - s) * X ^ (-(1 + s) / 2) ≤ 1) :
    X⁻¹ * (X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ (1 - s) * X⁻¹ ≤ 1 := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have h1ps : 0 < 1 + s := by linarith [hs.1]
  have h2ps : 0 < 2 + s := by linarith [hs.1]
  have hYX : Y ^ (1 - s) ≤ X ^ (1 + s) := by
    have hc := conjugate_le_conjugate (X ^ ((1 + s) / 2)) hle
    rw [(hX.rpow_posDef ((1 + s) / 2)).isHermitian.eq, Matrix.mul_one] at hc
    have hlhs : X ^ ((1 + s) / 2) * (X ^ (-(1 + s) / 2) * Y ^ (1 - s) * X ^ (-(1 + s) / 2)) *
        X ^ ((1 + s) / 2) = Y ^ (1 - s) := by
      simpa only [neg_div] using rpow_conj_cancel hX ((1 + s) / 2) (Y ^ (1 - s))
    rwa [hlhs, ← hX.rpow_add, add_halves] at hc
  have hfur := (hX.rpow_posDef (1 + s)).furuta_inequality (hY.rpow_posDef (1 - s)) hYX
    ((one_le_div h1s).mpr (show 1 - s ≤ 1 by linarith [hs.1]))
    (div_nonneg zero_le_one h1ps.le)
  rw [hX.rpow_rpow, show (1 + s) * (1 / (1 + s) / 2) = 1 / 2 by field_simp [h1ps.ne'],
    hY.rpow_rpow, mul_one_div_cancel h1s.ne', CFC.rpow_one Y hY.posSemidef.nonneg,
    hX.rpow_rpow, show (1 + s) * (1 + 1 / (1 + s)) = 2 + s by field_simp [h1ps.ne']; ring,
    show (1 + 1 / (1 + s)) / (1 / (1 - s) + 1 / (1 + s)) = (2 + s) * (1 - s) / 2 by
      field_simp [h1s.ne', h1ps.ne']; ring] at hfur
  have hmid := posDef_herm_conj hY (hX.rpow_posDef ((1 : ℝ) / 2))
  have hq : (2 : ℝ) / (2 + s) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by norm_num) h2ps.le, (div_le_one h2ps).mpr (by linarith [hs.1])⟩
  have hlh := (hmid.rpow_posDef _).posSemidef.rpow_le_rpow_of_mem_Icc_zero_one hq hfur
  rw [hmid.rpow_rpow, hX.rpow_rpow,
    show (2 + s) * (1 - s) / 2 * (2 / (2 + s)) = 1 - s by field_simp [h2ps.ne'],
    show (2 + s) * (2 / (2 + s)) = 2 by field_simp [h2ps.ne']] at hlh
  have hc := conjugate_le_conjugate X⁻¹ hlh
  rw [hX.inv.isHermitian.eq] at hc
  have hone : X⁻¹ * X ^ (2 : ℝ) * X⁻¹ = 1 := by
    rw [posDef_inv_eq_rpow_neg_one hX, ← hX.rpow_add, ← hX.rpow_add,
      show (-1 : ℝ) + 2 + -1 = 0 by ring, CFC.rpow_zero X hX.posSemidef.nonneg]
  rwa [hone] at hc

private lemma reversed_gblp_logMajorization_fin {m : ℕ} {X Y : Matrix (Fin m) (Fin m) 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsLogMajorizedBy
      (X⁻¹ * (X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ (1 - s) * X⁻¹)
      (X ^ (-(1 + s) / 2) * Y ^ (1 - s) * X ^ (-(1 + s) / 2)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hmid := posDef_herm_conj hY (hX.rpow_posDef ((1 : ℝ) / 2))
  have hL := posDef_herm_conj (hmid.rpow_posDef (1 - s)) hX.inv
  have hR := posDef_herm_conj (hY.rpow_posDef (1 - s)) (hX.rpow_posDef (-(1 + s) / 2))
  have hXdet : 0 < RCLike.re X.det := (RCLike.pos_iff.mp hX.det_pos).1
  have hYdet : 0 < RCLike.re Y.det := (RCLike.pos_iff.mp hY.det_pos).1
  have hYdet_eq : Y.det = ((RCLike.re Y.det : ℝ) : 𝕜) :=
    det_eq_ofReal_re_of_isHermitian hY.isHermitian
  have hdet : (X⁻¹ * (X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ (1 - s) * X⁻¹).det =
      (X ^ (-(1 + s) / 2) * Y ^ (1 - s) * X ^ (-(1 + s) / 2)).det := by
    have hmid_det : RCLike.re (X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)).det =
        RCLike.re X.det * RCLike.re Y.det := by
      rw [det_mul, det_mul, hX.posSemidef.det_rpow]
      conv_lhs => rw [hYdet_eq]
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_right_comm,
        ← Real.rpow_add hXdet, add_halves, Real.rpow_one]
    rw [det_mul, det_mul, det_mul, det_mul, posDef_inv_eq_rpow_neg_one hX,
      hX.posSemidef.det_rpow, hmid.posSemidef.det_rpow, hmid_det, hX.posSemidef.det_rpow,
      hY.posSemidef.det_rpow, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
      ← RCLike.ofReal_mul]
    congr 1; rw [Real.mul_rpow hXdet.le hYdet.le]
    calc _ = (RCLike.re X.det ^ (-1 : ℝ) * RCLike.re X.det ^ (1 - s) *
          RCLike.re X.det ^ (-1 : ℝ)) * RCLike.re Y.det ^ (1 - s) := by ring
      _ = RCLike.re X.det ^ (-(1 + s)) * RCLike.re Y.det ^ (1 - s) := by
            rw [← Real.rpow_add hXdet, ← Real.rpow_add hXdet]; congr 2; ring
      _ = (RCLike.re X.det ^ (-(1 + s) / 2) * RCLike.re X.det ^ (-(1 + s) / 2)) *
          RCLike.re Y.det ^ (1 - s) := by rw [← Real.rpow_add hXdet]; congr 2; ring
      _ = _ := by ring
  refine hL.posSemidef.isLogMajorizedBy_of_l2_opNorm_compoundMatrix_le hR.posSemidef hdet
    fun k hk _ ↦ ?_
  let P := compoundMatrix k X; let Q := compoundMatrix k Y
  have hP : P.PosDef := hX.compoundMatrix_posDef k
  have hQ : Q.PosDef := hY.compoundMatrix_posDef k
  have hPinv : compoundMatrix k X⁻¹ = P⁻¹ := by
    rw [posDef_inv_eq_rpow_neg_one hX, hX.compoundMatrix_rpow k, ← posDef_inv_eq_rpow_neg_one hP]
  rw [compoundMatrix_mul, compoundMatrix_mul, hPinv, hmid.compoundMatrix_rpow k, compoundMatrix_mul,
    compoundMatrix_mul, hX.compoundMatrix_rpow k, compoundMatrix_mul, compoundMatrix_mul,
    hX.compoundMatrix_rpow k, hY.compoundMatrix_rpow k]
  set Rk := P ^ (-(1 + s) / 2) * Q ^ (1 - s) * P ^ (-(1 + s) / 2)
  set Lk := P⁻¹ * (P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2)) ^ (1 - s) * P⁻¹
  have hRk_pd : Rk.PosDef :=
    posDef_herm_conj (hQ.rpow_posDef (1 - s)) (hP.rpow_posDef (-(1 + s) / 2))
  have hLk_pd : Lk.PosDef := posDef_herm_conj
    ((posDef_herm_conj hQ (hP.rpow_posDef ((1 : ℝ) / 2))).rpow_posDef (1 - s)) hP.inv
  have hne : Nonempty (Fin k ↪o Fin m) := ⟨Fin.castLEOrderEmb hk⟩
  set α : ℝ := ‖Rk‖
  have hα_pos : 0 < α := hRk_pd.l2_opNorm_pos
  set c : ℝ := (α⁻¹) ^ (1 / (1 - s))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hα_pos) _
  have hc_pow : c ^ (1 - s) = α⁻¹ := by
    rw [show c ^ (1 - s) = (α⁻¹) ^ (1 / (1 - s) * (1 - s)) from
      (Real.rpow_mul (inv_nonneg.mpr hα_pos.le) _ _).symm, one_div_mul_cancel h1s.ne',
      Real.rpow_one]
  have hscaled_le : P ^ (-(1 + s) / 2) * (c • Q) ^ (1 - s) * P ^ (-(1 + s) / 2) ≤ 1 := by
    rw [hQ.smul_rpow hc_pos, hc_pow, Matrix.mul_smul, Matrix.smul_mul]
    exact hRk_pd.inv_l2_opNorm_smul_le_one
  have hstep := hP.inv_mul_rpow_sqrt_mul_mul_sqrt_inv_le_one (hQ.smul hc_pos) hs hscaled_le
  have hmidP := posDef_herm_conj hQ (hP.rpow_posDef ((1 : ℝ) / 2))
  rw [Matrix.mul_smul, Matrix.smul_mul, hmidP.smul_rpow hc_pos, hc_pow,
    Matrix.mul_smul, Matrix.smul_mul] at hstep
  exact hLk_pd.l2_opNorm_le_of_inv_smul_le_one hα_pos hstep

/-- **Reversed generalized Bebiano–Lemos–Providência log-majorization**: for positive definite
`X, Y` and `s ∈ (0, 1)`, `X⁻¹ * (X ^ (1 / 2) * Y * X ^ (1 / 2)) ^ (1 - s) * X⁻¹` is log-majorized
by `X ^ (-(1 + s) / 2) * Y ^ (1 - s) * X ^ (-(1 + s) / 2)`. -/
theorem PosDef.reversed_gblp_logMajorization {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsLogMajorizedBy
      (X⁻¹ * (X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ (1 - s) * X⁻¹)
      (X ^ (-(1 + s) / 2) * Y ^ (1 - s) * X ^ (-(1 + s) / 2)) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  refine isLogMajorizedBy_of_submatrix_equiv e ?_
  have hmid := posDef_herm_conj hY (hX.rpow_posDef ((1 : ℝ) / 2))
  rw [submatrix_equiv_mul e, submatrix_equiv_mul e, submatrix_equiv_inv e hX.isUnit,
    submatrix_equiv_rpow e hmid.posSemidef, submatrix_equiv_mul e, submatrix_equiv_mul e,
    submatrix_equiv_rpow e hX.posSemidef, submatrix_equiv_mul e, submatrix_equiv_mul e,
    submatrix_equiv_rpow e hX.posSemidef, submatrix_equiv_rpow e hY.posSemidef]
  exact reversed_gblp_logMajorization_fin (hX.submatrix e.injective) (hY.submatrix e.injective) hs

end ReversedGBLP

/-! ### Concrete `Fin 2` Witnesses -/

section WitnessesFinTwo

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma posDef_diagonal_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (diagonal ![(a : 𝕜), (b : 𝕜)]).PosDef :=
  PosDef.diagonal fun i ↦ RCLike.pos_iff.mpr
    ⟨by fin_cases i <;> simpa using ‹_›, by fin_cases i <;> simp⟩

/-- Non-vacuity and non-tautology witnesses for `Matrix.IsLogMajorizedBy` on `Fin 2`:
`A = diag(2, 2)` is strictly log-majorized by `B = diag(4, 1)` (`re tr A = 4 < 5 = re tr B`),
whereas `B` is not log-majorized by `A`. -/
theorem exists_isLogMajorizedBy_and_not_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((4 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)]
    A.PosDef ∧ B.PosDef ∧ IsLogMajorizedBy A B ∧ ¬ IsLogMajorizedBy B A ∧
      RCLike.re A.trace < RCLike.re B.trace := by
  intro A B
  have hA : A.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hB : B.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hdet : A.det = B.det := by
    simp only [A, B, det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← RCLike.ofReal_mul]; norm_num
  have htr : RCLike.re A.trace < RCLike.re B.trace := by
    simp only [A, B, trace, diag, Fin.sum_univ_two, diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, RCLike.ofReal_re]; norm_num
  have hAB : IsLogMajorizedBy A B := by
    refine hA.posSemidef.isLogMajorizedBy_of_l2_opNorm_compoundMatrix_le hB.posSemidef hdet
      fun k hk _ ↦ ?_
    have hnormA : ‖compoundMatrix k A‖ ≤ (2 : ℝ) ^ k := by
      have hA_eq : A = diagonal (fun _ : Fin 2 ↦ ((2 : ℝ) : 𝕜)) := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hA_eq, compoundMatrix_diagonal, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ ?_
      simp only [Finset.prod_const, Finset.card_fin, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), le_rfl]
    refine hnormA.trans ?_
    rw [show B = diagonal ![((4 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)] from rfl,
      compoundMatrix_diagonal, l2_opNorm_diagonal]
    refine le_trans ?_ (norm_le_pi_norm
      (fun I : Fin k ↪o Fin 2 ↦ ∏ i : Fin k, ![((4 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)] (I i))
      (Fin.castLEOrderEmb hk))
    rcases k with _ | _ | _ | k
    · simp
    · rw [pow_one, Fin.prod_univ_one]; change (2 : ℝ) ≤ ‖((4 : ℝ) : 𝕜)‖
      rw [RCLike.norm_ofReal]; norm_num
    · rw [Fin.prod_univ_two]; change (2 : ℝ) ^ 2 ≤ ‖((4 : ℝ) : 𝕜) * ((1 : ℝ) : 𝕜)‖
      rw [← RCLike.ofReal_mul, RCLike.norm_ofReal]; norm_num
    · omega
  exact ⟨hA, hB, hAB, fun hBA ↦ htr.not_ge hBA.re_trace_le, htr⟩

private lemma noncomm_witness_fin_two :
    (Matrix.of ![![(2 : 𝕜), 1], ![1, 2]]) * (Matrix.of ![![(1 : 𝕜), 1], ![1, 2]]) ≠
      (Matrix.of ![![(1 : 𝕜), 1], ![1, 2]]) * (Matrix.of ![![(2 : 𝕜), 1], ![1, 2]]) := fun h ↦ by
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ RCLike.re (M 0 1)) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Concrete non-commuting `Fin 2` active witness for Ando–Hiai log-majorization at
`s = t = 1 / 2`. -/
theorem exists_andoHiai_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 1], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 1], ![1, 2]]
    A.PosDef ∧ B.PosDef ∧ A * B ≠ B * A ∧
      IsLogMajorizedBy (weightedGeometricMean (1 / 2) A B)
        ((weightedGeometricMean (1 / 2) (A ^ ((1 : ℝ) / 2)) (B ^ ((1 : ℝ) / 2))) ^
          (1 / ((1 : ℝ) / 2))) := by
  intro A B
  have h2 := not_sq_le_sq_fin_two (𝕜 := 𝕜); dsimp only at h2
  obtain ⟨hB, hA, _, _, _⟩ := h2
  exact ⟨hA, hB, noncomm_witness_fin_two,
    hA.andoHiai_logMajorization hB (by norm_num) (by norm_num)⟩

/-- Concrete non-commuting `Fin 2` active witness for reversed generalized
Bebiano–Lemos–Providência log-majorization at `s = 1 / 2`. -/
theorem exists_reversed_gblp_witness_fin_two :
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 1], ![1, 2]]
    let Y : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 1], ![1, 2]]
    X.PosDef ∧ Y.PosDef ∧ X * Y ≠ Y * X ∧
      IsLogMajorizedBy
        (X⁻¹ * (X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ (1 - (1 : ℝ) / 2) * X⁻¹)
        (X ^ (-(1 + (1 : ℝ) / 2) / 2) * Y ^ (1 - (1 : ℝ) / 2) * X ^ (-(1 + (1 : ℝ) / 2) / 2)) := by
  intro X Y
  have h2 := not_sq_le_sq_fin_two (𝕜 := 𝕜); dsimp only at h2
  obtain ⟨hY, hX, _, _, _⟩ := h2
  exact ⟨hX, hY, noncomm_witness_fin_two, hX.reversed_gblp_logMajorization hY (by norm_num)⟩

end WitnessesFinTwo

end Matrix
