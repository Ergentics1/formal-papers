module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Monomial

/-!
# Generalized Permutation Matrices, Monomial Groups, and `ℓ^p` Isometries

Generalized permutation (unitary monomial) matrices over any `RCLike` scalar field `𝕜` (`ℝ` and
`ℂ`): entrywise characterization (`Matrix.IsGeneralizedPermutation`), factorization as diagonal and
permutation matrices, closure under identity, multiplication, and conjugate transpose, unitarity in
`Matrix.unitaryGroup`, canonical bridges to `TauCeti.monomialEquiv` and `TauCeti.monomialGroup`,
preservation of all `PiLp` norms (`0 ≤ p ≤ ∞`), and `[Nontrivial]` positive and negative witnesses.

## Main declarations

- Definition and factorizations (`Matrix`): `Matrix.IsGeneralizedPermutation`,
  `Matrix.isGeneralizedPermutation_def`, `Matrix.isGeneralizedPermutation_iff`,
  `Matrix.isGeneralizedPermutation_iff_diagonal_mul_permMatrix`,
  `Matrix.isGeneralizedPermutation_iff_permMatrix_mul_diagonal`,
  `Matrix.IsGeneralizedPermutation.one`, `Matrix.IsGeneralizedPermutation.mul`,
  `Matrix.IsGeneralizedPermutation.conjTranspose`,
  `Matrix.IsGeneralizedPermutation.mem_unitaryGroup`.
- `TauCeti` monomial group bridges (`Matrix`):
  `Matrix.toMatrix'_monomialEquiv_isGeneralizedPermutation`,
  `Matrix.isGeneralizedPermutation_iff_exists_monomialEquiv`,
  `Matrix.IsGeneralizedPermutation.exists_mem_monomialGroup`,
  `Matrix.isGeneralizedPermutation_iff_mem_monomialGroup_and_mem_unitaryGroup`.
- `ℓ^p` isometries (`Matrix`): `Matrix.IsGeneralizedPermutation.norm_toLp_mulVec_eq`,
  `Matrix.IsGeneralizedPermutation.lP_norm_mulVec_eq`,
  `Matrix.IsGeneralizedPermutation.lInf_norm_mulVec_eq`.
- Witnesses (`Matrix`): `Matrix.isGeneralizedPermutation_one`,
  `Matrix.isGeneralizedPermutation_swap`, `Matrix.normalizedHadamardTwoMatrix`,
  `Matrix.normalizedHadamardTwoMatrix_def`, `Matrix.normalizedHadamardTwoMatrix_apply`,
  `Matrix.normalizedHadamardTwoMatrix_mem_unitaryGroup`,
  `Matrix.not_isGeneralizedPermutation_normalizedHadamardTwoMatrix`.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace Matrix

private lemma permMatrix_apply_eq (𝕜 : Type*) [Semiring 𝕜] {d : Type*} [DecidableEq d]
    (σ : Equiv.Perm d) (i j : d) :
    σ.permMatrix 𝕜 i j = if σ i = j then 1 else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_def, Option.some.injEq]

section DefinitionAndClosure

variable {𝕜 d : Type*} [RCLike 𝕜] [DecidableEq d]

/-- A square matrix `U : Matrix d d 𝕜` over an `RCLike` field is a *generalized permutation matrix*
(unitary monomial matrix) if there exist a permutation `σ : Equiv.Perm d` and unimodular scalars
`w : d → 𝕜` (`‖w i‖ = 1`) such that `U i j = w i` when `σ j = i` and `0` otherwise. -/
def IsGeneralizedPermutation (U : Matrix d d 𝕜) : Prop :=
  ∃ (σ : Equiv.Perm d) (w : d → 𝕜), (∀ i, ‖w i‖ = 1) ∧
    ∀ i j, U i j = if σ j = i then w i else 0

/-- Definitional equation for `Matrix.IsGeneralizedPermutation`. -/
theorem isGeneralizedPermutation_def (U : Matrix d d 𝕜) :
    IsGeneralizedPermutation U =
      (∃ (σ : Equiv.Perm d) (w : d → 𝕜), (∀ i, ‖w i‖ = 1) ∧
        ∀ i j, U i j = if σ j = i then w i else 0) := rfl

/-- Characterization of `Matrix.IsGeneralizedPermutation`. -/
@[simp, grind =]
theorem isGeneralizedPermutation_iff {U : Matrix d d 𝕜} :
    IsGeneralizedPermutation U ↔
      ∃ (σ : Equiv.Perm d) (w : d → 𝕜), (∀ i, ‖w i‖ = 1) ∧
        ∀ i j, U i j = if σ j = i then w i else 0 := Iff.rfl

/-- `U` is a generalized permutation matrix iff `U = diagonal w * permMatrix 𝕜 σ` with
`‖w i‖ = 1`. -/
theorem isGeneralizedPermutation_iff_diagonal_mul_permMatrix [Fintype d] {U : Matrix d d 𝕜} :
    IsGeneralizedPermutation U ↔
      ∃ (σ : Equiv.Perm d) (w : d → 𝕜), (∀ i, ‖w i‖ = 1) ∧
        U = Matrix.diagonal w * Equiv.Perm.permMatrix 𝕜 σ := by
  have heq (σ : Equiv.Perm d) (w : d → 𝕜) (i j : d) :
      (if σ j = i then w i else 0) = (if σ⁻¹ i = j then w i else 0) := by
    rw [Equiv.Perm.inv_def]
    by_cases h : σ j = i
    · have h' : σ.symm i = j := by rw [← h]; exact σ.symm_apply_apply j
      rw [ite_eq_left_iff.mpr (fun h1 ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun h1 ↦ (h1 h').elim)]
    · have h' : σ.symm i ≠ j := fun h1 ↦ h (by rw [← h1]; exact σ.apply_symm_apply i)
      rw [ite_eq_right_iff.mpr (fun h1 ↦ (h h1).elim),
        ite_eq_right_iff.mpr (fun h1 ↦ (h' h1).elim)]
  constructor
  · rintro ⟨σ, w, hw, hU⟩
    refine ⟨σ⁻¹, w, hw, Matrix.ext fun i j ↦ ?_⟩
    rw [hU i j, Matrix.diagonal_mul, permMatrix_apply_eq, mul_ite, mul_one, mul_zero]
    exact heq σ w i j
  · rintro ⟨σ, w, hw, rfl⟩
    refine ⟨σ⁻¹, w, hw, fun i j ↦ ?_⟩
    rw [Matrix.diagonal_mul, permMatrix_apply_eq, mul_ite, mul_one, mul_zero]
    calc
      (if σ i = j then w i else 0) = if (σ⁻¹)⁻¹ i = j then w i else 0 := by rw [inv_inv]
      _ = if σ⁻¹ j = i then w i else 0 := (heq σ⁻¹ w i j).symm

/-- `U` is a generalized permutation matrix iff `U = permMatrix 𝕜 σ * diagonal w` with
`‖w i‖ = 1`. -/
theorem isGeneralizedPermutation_iff_permMatrix_mul_diagonal [Fintype d] {U : Matrix d d 𝕜} :
    IsGeneralizedPermutation U ↔
      ∃ (σ : Equiv.Perm d) (w : d → 𝕜), (∀ i, ‖w i‖ = 1) ∧
        U = Equiv.Perm.permMatrix 𝕜 σ * Matrix.diagonal w := by
  rw [isGeneralizedPermutation_iff_diagonal_mul_permMatrix]
  constructor
  · rintro ⟨σ, w, hw, rfl⟩
    refine ⟨σ, w ∘ σ.symm, fun i ↦ hw _, Matrix.ext fun i j ↦ ?_⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, permMatrix_apply_eq, mul_ite, ite_mul,
      mul_one, one_mul, mul_zero, zero_mul]
    by_cases h : σ i = j
    · rw [ite_eq_left_iff.mpr (fun h1 ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun h1 ↦ (h1 h).elim), Function.comp_apply, ← h, σ.symm_apply_apply]
    · simp [h]
  · rintro ⟨σ, w, hw, rfl⟩
    refine ⟨σ, w ∘ σ, fun i ↦ hw _, Matrix.ext fun i j ↦ ?_⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, permMatrix_apply_eq, mul_ite, ite_mul,
      mul_one, one_mul, mul_zero, zero_mul]
    by_cases h : σ i = j
    · rw [ite_eq_left_iff.mpr (fun h1 ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun h1 ↦ (h1 h).elim), Function.comp_apply, h]
    · simp [h]

private lemma star_mul_self_one {z : 𝕜} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [RCLike.star_def, RCLike.conj_mul, hz, RCLike.ofReal_one, one_pow]

/-- The identity matrix is a generalized permutation matrix. -/
theorem IsGeneralizedPermutation.one : IsGeneralizedPermutation (1 : Matrix d d 𝕜) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ norm_one, fun i j ↦ by
    simp only [Equiv.Perm.coe_one, id_eq, Matrix.one_apply]; congr 1; simp [eq_comm]⟩

/-- The product of two generalized permutation matrices is a generalized permutation matrix. -/
theorem IsGeneralizedPermutation.mul [Fintype d] {U V : Matrix d d 𝕜}
    (hU : IsGeneralizedPermutation U) (hV : IsGeneralizedPermutation V) :
    IsGeneralizedPermutation (U * V) := by
  rcases hU with ⟨σ, w, hw, hU⟩; rcases hV with ⟨τ, v, hv, hV⟩
  refine ⟨σ * τ, fun i ↦ w i * v (σ⁻¹ i), fun i ↦ by simp [hw i, hv _], fun i j ↦ ?_⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single (τ j) (fun k hk ↦ by
    rw [hV k j, ite_eq_right_iff.mpr (fun h ↦ (hk h.symm).elim), mul_zero]),
    hU i (τ j), hV (τ j) j, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Equiv.Perm.mul_apply]
  by_cases h : σ (τ j) = i
  · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim), ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim)]
    dsimp only; rw [← h, Equiv.Perm.inv_def, σ.symm_apply_apply]
  · simp [h]

private lemma isGeneralizedPermutation_mulVec_of_eq [Fintype d] {σ : Equiv.Perm d} {w : d → 𝕜}
    {U : Matrix d d 𝕜} (hU : ∀ i j, U i j = if σ j = i then w i else 0) (x : d → 𝕜) (i : d) :
    (U *ᵥ x) i = w i * x (σ⁻¹ i) := by
  have h1 : ∀ j, j ≠ σ⁻¹ i → U i j * x j = 0 := fun j hj ↦ by
    have hne : σ j ≠ i := fun h ↦ hj (by rw [← h]; exact (σ.symm_apply_apply j).symm)
    simp [hU i j, hne]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (σ⁻¹ i) h1, hU i (σ⁻¹ i)]; simp

/-- The conjugate transpose of a generalized permutation matrix is a generalized permutation matrix.
-/
theorem IsGeneralizedPermutation.conjTranspose {U : Matrix d d 𝕜}
    (hU : IsGeneralizedPermutation U) : IsGeneralizedPermutation Uᴴ := by
  rcases hU with ⟨σ, w, hw, hU⟩
  refine ⟨σ⁻¹, fun i ↦ star (w (σ i)), fun i ↦ by rw [norm_star, hw], fun i j ↦ ?_⟩
  rw [Matrix.conjTranspose_apply, hU j i, Equiv.Perm.inv_def]
  by_cases h : σ.symm j = i
  · have hji : σ i = j := by rw [← h]; exact σ.apply_symm_apply j
    rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hji).elim), ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim)]
    dsimp only; rw [hji]
  · have hji : σ i ≠ j := fun h' ↦ h (by rw [← h']; exact σ.symm_apply_apply i)
    rw [ite_eq_right_iff.mpr (fun h' ↦ (hji h').elim),
      ite_eq_right_iff.mpr (fun h' ↦ (h h').elim), star_zero]

/-- Every generalized permutation matrix is unitary. -/
theorem IsGeneralizedPermutation.mem_unitaryGroup [Fintype d] {U : Matrix d d 𝕜}
    (hU : IsGeneralizedPermutation U) : U ∈ Matrix.unitaryGroup d 𝕜 := by
  obtain ⟨σ, w, hw, rfl⟩ := isGeneralizedPermutation_iff_diagonal_mul_permMatrix.mp hU
  have hw_u : Matrix.diagonal w ∈ Matrix.unitaryGroup d 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff]; change Matrix.diagonal w * (Matrix.diagonal w)ᴴ = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, mul_comm,
        star_mul_self_one (hw i)]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hσ_u : Equiv.Perm.permMatrix 𝕜 σ ∈ Matrix.unitaryGroup d 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff]; change σ.permMatrix 𝕜 * (σ.permMatrix 𝕜)ᴴ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  exact Submonoid.mul_mem (Matrix.unitaryGroup d 𝕜) hw_u hσ_u

end DefinitionAndClosure

section TauCetiBridge

variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- **TauCeti Bridge**: the matrix of a `TauCeti.monomialEquiv u σ` with unimodular units `u`
is a generalized permutation matrix. -/
theorem toMatrix'_monomialEquiv_isGeneralizedPermutation (u : d → 𝕜ˣ) (σ : Equiv.Perm d)
    (hu : ∀ i, ‖(u i : 𝕜)‖ = 1) :
    IsGeneralizedPermutation
      (LinearMap.toMatrix' (TauCeti.monomialEquiv u σ : (d → 𝕜) →ₗ[𝕜] d → 𝕜)) := by
  refine ⟨σ, fun i ↦ (u (σ.symm i) : 𝕜), fun i ↦ hu _, fun i j ↦ ?_⟩
  rw [TauCeti.toMatrix'_monomialEquiv]
  by_cases h : σ j = i
  · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim), ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim)]
    dsimp only; rw [← h, σ.symm_apply_apply]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim),
      ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]

/-- **TauCeti Bridge**: `U : Matrix d d 𝕜` is a generalized permutation matrix iff `Matrix.toLin' U`
is the underlying linear map of some `TauCeti.monomialEquiv u σ` with unimodular multipliers `u`. -/
theorem isGeneralizedPermutation_iff_exists_monomialEquiv {U : Matrix d d 𝕜} :
    IsGeneralizedPermutation U ↔
      ∃ (u : d → 𝕜ˣ) (σ : Equiv.Perm d), (∀ i, ‖(u i : 𝕜)‖ = 1) ∧
        Matrix.toLin' U = (TauCeti.monomialEquiv u σ).toLinearMap := by
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, w, hw, hU⟩
    have hw_ne (i : d) : w i ≠ 0 := norm_ne_zero_iff.mp (by rw [hw i]; exact one_ne_zero)
    let u : d → 𝕜ˣ := fun j ↦ Units.mk0 (w (σ j)) (hw_ne (σ j))
    refine ⟨u, σ, fun j ↦ hw (σ j), ?_⟩
    apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_toLin']
    ext i j
    rw [hU i j, TauCeti.toMatrix'_monomialEquiv]
    by_cases h : σ j = i
    · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim),
        ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim), ← h]; rfl
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim),
        ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
  · rintro ⟨u, σ, hu, hlin⟩
    have hmat : U = LinearMap.toMatrix' (TauCeti.monomialEquiv u σ : (d → 𝕜) →ₗ[𝕜] d → 𝕜) := by
      rw [← LinearMap.toMatrix'_toLin' U, hlin]
    rw [hmat]
    exact toMatrix'_monomialEquiv_isGeneralizedPermutation u σ hu

/-- **TauCeti Bridge**: every generalized permutation matrix acts via an element of
`TauCeti.monomialGroup 𝕜 d`. -/
theorem IsGeneralizedPermutation.exists_mem_monomialGroup {U : Matrix d d 𝕜}
    (hU : IsGeneralizedPermutation U) :
    ∃ f ∈ TauCeti.monomialGroup 𝕜 d, Matrix.toLin' U = f.toLinearMap := by
  obtain ⟨u, σ, _, hlin⟩ := isGeneralizedPermutation_iff_exists_monomialEquiv.mp hU
  exact ⟨TauCeti.monomialEquiv u σ, TauCeti.monomialEquiv_mem_monomialGroup u σ, hlin⟩

/-- **TauCeti Bridge**: `U : Matrix d d 𝕜` is a generalized permutation matrix if and only if
`Matrix.toLin' U` lies in `TauCeti.monomialGroup 𝕜 d` and `U` is unitary (`U ∈ unitaryGroup d 𝕜`).
-/
theorem isGeneralizedPermutation_iff_mem_monomialGroup_and_mem_unitaryGroup {U : Matrix d d 𝕜} :
    IsGeneralizedPermutation U ↔
      (∃ f ∈ TauCeti.monomialGroup 𝕜 d, Matrix.toLin' U = f.toLinearMap) ∧
        U ∈ Matrix.unitaryGroup d 𝕜 := by
  refine ⟨fun hU ↦ ⟨hU.exists_mem_monomialGroup, hU.mem_unitaryGroup⟩, ?_⟩
  rintro ⟨⟨f, hf, hlin⟩, hunit⟩
  obtain ⟨u, σ, rfl⟩ := TauCeti.mem_monomialGroup.mp hf
  let M : Matrix d d 𝕜 :=
    LinearMap.toMatrix' (TauCeti.monomialEquiv u σ : (d → 𝕜) →ₗ[𝕜] d → 𝕜)
  have hmat : U = M := by rw [← LinearMap.toMatrix'_toLin' U, hlin]
  have hM (i k : d) : M i k = if σ k = i then (u k : 𝕜) else 0 :=
    TauCeti.toMatrix'_monomialEquiv u σ i k
  have hu : ∀ j : d, ‖(u j : 𝕜)‖ = 1 := fun j ↦ by
    have hunit' : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hunit)
    have hjj := congrFun (congrFun hunit' j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq, hmat] at hjj
    have hsum : (∑ i : d, (Mᴴ) j i * M i j) = star (u j : 𝕜) * (u j : 𝕜) := by
      rw [Fintype.sum_eq_single (σ j) fun i hi ↦ ?_]
      · simp [Matrix.conjTranspose_apply, hM]
      · simp [Matrix.conjTranspose_apply, hM, hi.symm]
    rw [hsum, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_one,
      RCLike.ofReal_inj] at hjj
    exact (sq_eq_one_iff.mp hjj).resolve_right (by linarith [norm_nonneg (u j : 𝕜)])
  rw [hmat]
  exact toMatrix'_monomialEquiv_isGeneralizedPermutation u σ hu

end TauCetiBridge

section LpIsometry

variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Every generalized permutation matrix preserves every `PiLp` norm (`0 ≤ p ≤ ∞`). -/
theorem IsGeneralizedPermutation.norm_toLp_mulVec_eq {U : Matrix d d 𝕜}
    (hU : IsGeneralizedPermutation U) (p : ℝ≥0∞) (x : d → 𝕜) :
    ‖WithLp.toLp p (U *ᵥ x)‖ = ‖WithLp.toLp p x‖ := by
  rcases hU with ⟨σ, w, hw, hU⟩
  have hcoord (i : d) : ‖(U *ᵥ x) i‖ = ‖x (σ⁻¹ i)‖ := by
    rw [isGeneralizedPermutation_mulVec_of_eq hU x i, norm_mul, hw i, one_mul]
  rcases p.trichotomy with rfl | rfl | hp
  · simp only [PiLp.norm_eq_card, hcoord]
    congr 1; exact Finset.card_bij (fun i _ ↦ σ⁻¹ i) (fun i hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ σ⁻¹.injective h)
      (fun j hj ↦ ⟨σ j, by simpa using hj, σ.symm_apply_apply j⟩)
  · simp only [PiLp.norm_eq_ciSup, hcoord]; exact σ.symm.iSup_congr fun _ ↦ rfl
  · simp only [PiLp.norm_eq_sum hp, hcoord]
    congr 1; exact Equiv.sum_comp σ.symm fun j ↦ ‖x j‖ ^ p.toReal

/-- Explicit finite-`p` (`1 ≤ p`) `ℓ^p`-norm invariance for generalized permutation matrices. -/
theorem IsGeneralizedPermutation.lP_norm_mulVec_eq {U : Matrix d d 𝕜}
    (hU : IsGeneralizedPermutation U) {p : ℝ} (hp : 1 ≤ p) (x : d → 𝕜) :
    (∑ i : d, ‖(U *ᵥ x) i‖ ^ p) ^ (1 / p) = (∑ i : d, ‖x i‖ ^ p) ^ (1 / p) := by
  have hp0 : (0 : ℝ) < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]; linarith
  have hnorm := hU.norm_toLp_mulVec_eq (ENNReal.ofReal p) x
  rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0, ENNReal.toReal_ofReal (by linarith)] at hnorm
  simpa [one_div] using hnorm

/-- Explicit `ℓ^∞`-norm invariance for generalized permutation matrices. -/
theorem IsGeneralizedPermutation.lInf_norm_mulVec_eq {U : Matrix d d 𝕜}
    (hU : IsGeneralizedPermutation U) (x : d → 𝕜) :
    (⨆ i : d, ‖(U *ᵥ x) i‖) = ⨆ i : d, ‖x i‖ := by
  simpa [PiLp.norm_eq_ciSup] using hU.norm_toLp_mulVec_eq ∞ x

end LpIsometry

section Witnesses

/-- Positive witness: `1 : Matrix (Fin 2) (Fin 2) 𝕜` is a generalized permutation matrix. -/
theorem isGeneralizedPermutation_one {𝕜 : Type*} [RCLike 𝕜] :
    IsGeneralizedPermutation (1 : Matrix (Fin 2) (Fin 2) 𝕜) :=
  IsGeneralizedPermutation.one

/-- Positive witness: the swap permutation matrix on `Fin 2` is a generalized permutation matrix.
-/
theorem isGeneralizedPermutation_swap {𝕜 : Type*} [RCLike 𝕜] :
    IsGeneralizedPermutation (Equiv.Perm.permMatrix 𝕜 (Equiv.swap (0 : Fin 2) 1)) := by
  rw [isGeneralizedPermutation_iff_permMatrix_mul_diagonal]
  exact ⟨Equiv.swap 0 1, fun _ ↦ 1, fun _ ↦ norm_one, by simp⟩

/-- The `2 × 2` real normalized Hadamard matrix `(1 / √2) • [[1, 1], [1, -1]]` over `𝕜`. -/
noncomputable def normalizedHadamardTwoMatrix (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  let c : 𝕜 := ((1 / √2 : ℝ) : 𝕜)
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => c | 0, 1 => c | 1, 0 => c | 1, 1 => -c

/-- Definitional equality unfolding `Matrix.normalizedHadamardTwoMatrix`. -/
theorem normalizedHadamardTwoMatrix_def (𝕜 : Type*) [RCLike 𝕜] :
    normalizedHadamardTwoMatrix 𝕜 =
      let c : 𝕜 := ((1 / √2 : ℝ) : 𝕜)
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => c | 0, 1 => c | 1, 0 => c | 1, 1 => -c := rfl

/-- Entrywise evaluation of `Matrix.normalizedHadamardTwoMatrix`. -/
@[simp, grind =]
theorem normalizedHadamardTwoMatrix_apply (𝕜 : Type*) [RCLike 𝕜] (i j : Fin 2) :
    normalizedHadamardTwoMatrix 𝕜 i j =
      match i, j with
      | 0, 0 => ((1 / √2 : ℝ) : 𝕜) | 0, 1 => ((1 / √2 : ℝ) : 𝕜)
      | 1, 0 => ((1 / √2 : ℝ) : 𝕜) | 1, 1 => -((1 / √2 : ℝ) : 𝕜) := rfl

/-- `normalizedHadamardTwoMatrix 𝕜` is unitary (`∈ unitaryGroup (Fin 2) 𝕜`). -/
theorem normalizedHadamardTwoMatrix_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] :
    normalizedHadamardTwoMatrix 𝕜 ∈ Matrix.unitaryGroup (Fin 2) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff]
  change normalizedHadamardTwoMatrix 𝕜 * (normalizedHadamardTwoMatrix 𝕜)ᴴ = 1
  have hsq : ((algebraMap ℝ 𝕜) √2)⁻¹ * (↑√2)⁻¹ + ((algebraMap ℝ 𝕜) √2)⁻¹ * (↑√2)⁻¹ = 1 := by
    rw [RCLike.algebraMap_eq_ofReal, ← mul_inv, ← RCLike.ofReal_mul,
      Real.mul_self_sqrt (by norm_num), RCLike.ofReal_ofNat]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedHadamardTwoMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, hsq]

/-- Negative witness: `normalizedHadamardTwoMatrix 𝕜` is unitary yet not a generalized permutation
matrix (and hence `Matrix.toLin' (normalizedHadamardTwoMatrix 𝕜)` does not lie in
`TauCeti.monomialGroup 𝕜 (Fin 2)`). -/
theorem not_isGeneralizedPermutation_normalizedHadamardTwoMatrix {𝕜 : Type*} [RCLike 𝕜] :
    ¬ IsGeneralizedPermutation (normalizedHadamardTwoMatrix 𝕜) := by
  rintro ⟨σ, w, hw, hU⟩
  have hne0 : (((1 / √2 : ℝ) : 𝕜)) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
  have h00 : normalizedHadamardTwoMatrix 𝕜 0 0 ≠ 0 := by
    rw [normalizedHadamardTwoMatrix_apply]; exact hne0
  have h01 : normalizedHadamardTwoMatrix 𝕜 0 1 ≠ 0 := by
    rw [normalizedHadamardTwoMatrix_apply]; exact hne0
  have hs0 : σ 0 = 0 := by
    by_contra h
    exact h00 (by simpa [h] using hU 0 0)
  have hs1 : σ 1 = 0 := by
    by_contra h
    exact h01 (by simpa [h] using hU 0 1)
  exact absurd (σ.injective (hs0.trans hs1.symm)) (by decide)

end Witnesses

end Matrix
