module

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Small-Gain Matrix Theory, Perron-Weighted Block Contractions, and Diagonal Lyapunov Scaling

This module develops spectral-radius characterizations for nonnegative gain matrices, `2 × 2`
Z-matrix criteria, Perron-weighted block maximum and diagonal Hilbert-product quadratic Lyapunov
contractions for finite block maps, and the Collatz–Wielandt optimal diagonal scaling formula:

1. **Spectral-radius comparisons and domination**: entrywise monotonicity
   (`Matrix.perronRoot_le_of_entrywise_le`), strict Perron–Frobenius monotonicity under
   irreducibility (`Matrix.perronRoot_lt_of_entrywise_le_of_isIrreducible`), exact diagonal-maximum
   formula for lower-triangular nonnegative matrices (`Matrix.perronRoot_of_isLowerTriangular`),
   and complex entrywise domination (`Matrix.spectralRadius_le_of_norm_le`,
   `Matrix.toReal_spectralRadius_le_perronRoot_of_norm_le`).
2. **Small-gain TFAE and Perron resolvent weight**: four-way equivalence
   (`Matrix.tfae_perronRoot_lt`) between `perronRoot L < γ`, `(γ • 1 - L).IsNonsingularMMatrix`,
   `IsUnit (γ • 1 - L) ∧ (γ • 1 - L)⁻¹.IsEntrywiseNonneg`, and existence of a positive
   subinvariant weight `w > 0` with `L *ᵥ w < γ • w`; plus the canonical weight
   `Matrix.perronWeight L γ = (γ • 1 - L)⁻¹ *ᵥ 1` and its positivity and resolvent identities.
3. **`2 × 2` Z-matrix criteria**: four-way TFAE (`Matrix.isNonsingularMMatrix_finTwo_tfae`)
   relating nonsingular M-matrix status to principal minors `C 0 0 > 0`, `C 1 1 > 0`, `C.det > 0`,
   and equivalence with `PosDef` for symmetric `2 × 2` Z-matrices
   (`Matrix.isNonsingularMMatrix_finTwo_iff_posDef_of_isHermitian`).
4. **Block-map contractions and diagonal Lyapunov scaling**: block norm vector
   `Matrix.blockNormVec`, weighted block maximum norm `Matrix.weightedBlockMaxNorm`, Perron-weighted
   contraction (`Matrix.weightedBlockMaxNorm_sub_le_of_blockGain`), Banach fixed-point existence,
   uniqueness, and Picard convergence on closed invariant subsets
   (`Matrix.existsUnique_fixedPt_of_blockGain`), diagonal quadratic Lyapunov weight
   `Matrix.lyapunovDiagWeight`, contraction factors `Matrix.lyapunovEtaR`, `Matrix.lyapunovEtaS`,
   `Matrix.lyapunovRate`, matrix inequality `q² P - Lᵀ P L ⪰ 0` (`Matrix.posSemidef_lyapunov_sub`),
   weighted block `L²` norm `Matrix.weightedBlockL2Norm`, `L²` contraction
   (`Matrix.weightedBlockL2Norm_sub_le_of_blockGain`), and componentwise fixed-point residual bound
   (`Matrix.blockNormVec_sub_fixedPt_le`).
5. **Collatz–Wielandt optimal diagonal scaling**: `Matrix.collatzQuotient`, universal lower bound
   `Matrix.perronRoot_le_collatzQuotient`, infimum identity
   `Matrix.sInf_collatzQuotient_eq_perronRoot`, and positive-vector attainment for irreducible
   matrices (`Matrix.exists_pos_collatzQuotient_eq_perronRoot_of_isIrreducible`).
6. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses for subcritical small-gain
   weights, diagonal Lyapunov contraction, and a Z-matrix with positive diagonal failing `det > 0`.

## Main declarations

* `Matrix.perronRoot_le_of_entrywise_le`,
  `Matrix.perronRoot_lt_of_entrywise_le_of_isIrreducible`,
  `Matrix.perronRoot_of_isLowerTriangular`, `Matrix.spectralRadius_le_of_norm_le`,
  `Matrix.toReal_spectralRadius_le_perronRoot_of_norm_le`.
* `Matrix.inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt`, `Matrix.perronWeight`,
  `Matrix.perronWeight_def`, `Matrix.perronWeight_pos`, `Matrix.mulVec_perronWeight`,
  `Matrix.mulVec_perronWeight_lt`, `Matrix.tfae_perronRoot_lt`.
* `Matrix.isNonsingularMMatrix_finTwo_tfae`,
  `Matrix.isNonsingularMMatrix_finTwo_iff_posDef_of_isHermitian`.
* `Matrix.blockNormVec`, `Matrix.weightedBlockMaxNorm`,
  `Matrix.weightedBlockMaxNorm_sub_le_of_blockGain`, `Matrix.existsUnique_fixedPt_of_blockGain`,
  `Matrix.lyapunovDiagWeight`, `Matrix.lyapunovEtaR`, `Matrix.lyapunovEtaS`, `Matrix.lyapunovRate`,
  `Matrix.dotProduct_lyapunovDiagWeight_le`, `Matrix.posSemidef_lyapunov_sub`,
  `Matrix.weightedBlockL2Norm`, `Matrix.weightedBlockL2Norm_sub_le_of_blockGain`,
  `Matrix.blockNormVec_sub_fixedPt_le`.
* `Matrix.collatzQuotient`, `Matrix.perronRoot_le_collatzQuotient`,
  `Matrix.sInf_collatzQuotient_eq_perronRoot`,
  `Matrix.exists_pos_collatzQuotient_eq_perronRoot_of_isIrreducible`.
* `Matrix.exists_smallGain_lyapunov_witness_finTwo`,
  `Matrix.exists_isZMatrix_pos_diag_not_isNonsingularMMatrix_finTwo`.
-/

@[expose] public section

open Filter
open scoped Matrix NNReal ENNReal Topology

namespace Matrix

/-! ### 1. Spectral-radius comparisons, monotonicity, triangular formula, and complex domination -/

section SpectralComparisons

variable {ι : Type*} [Fintype ι]

private lemma norm_pow_le_of_norm_le [DecidableEq ι] {M : Matrix ι ι ℂ} {L : Matrix ι ι ℝ}
    (hML : ∀ i j, ‖M i j‖ ≤ L i j) : ∀ k : ℕ, ∀ i j : ι, ‖(M ^ k) i j‖ ≤ (L ^ k) i j
  | 0, i, j => by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | k + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hLnn : ∀ a b, 0 ≤ L a b := fun a b ↦ (norm_nonneg _).trans (hML a b)
    calc ‖∑ l, (M ^ k) i l * M l j‖
        ≤ ∑ l, ‖(M ^ k) i l * M l j‖ := norm_sum_le _ _
      _ = ∑ l, ‖(M ^ k) i l‖ * ‖M l j‖ := Finset.sum_congr rfl fun l _ ↦ norm_mul _ _
      _ ≤ ∑ l, (L ^ k) i l * L l j := Finset.sum_le_sum fun l _ ↦
          mul_le_mul (norm_pow_le_of_norm_le hML k i l) (hML l j) (norm_nonneg _)
            (pow_apply_nonneg hLnn k i l)

/-- **Complex entrywise domination bound (in `ℝ≥0∞`)**: if `‖M i j‖ ≤ L i j` entrywise for
`M : Matrix ι ι ℂ` and `L : Matrix ι ι ℝ`, then
`spectralRadius ℂ M ≤ ENNReal.ofReal (perronRoot L)`. -/
theorem spectralRadius_le_of_norm_le {M : Matrix ι ι ℂ} {L : Matrix ι ι ℝ}
    (hML : ∀ i j, ‖M i j‖ ≤ L i j) :
    spectralRadius ℂ M ≤ ENNReal.ofReal (perronRoot L) := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [spectrum.spectralRadius_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  refine ENNReal.ofReal_le_ofReal (gelfandRadius_le_of_norm_pow_le 1 fun k ↦ ?_)
  rw [one_mul, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
  have hLnn : ∀ a b, 0 ≤ L a b := fun a b ↦ (norm_nonneg _).trans (hML a b)
  have hpow : (L.map Complex.ofReal) ^ k = (L ^ k).map Complex.ofReal := by
    induction k with
    | zero => ext i j; by_cases hij : i = j <;> simp [hij]
    | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]
  rw [hpow]
  refine Finset.sup_le fun i _ ↦ le_trans ?_ (Finset.le_sup (f := fun r : ι ↦
    ∑ j : ι, ‖((L ^ k).map Complex.ofReal) r j‖₊) (Finset.mem_univ i))
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [coe_nnNorm, coe_nnNorm, Matrix.map_apply, Complex.norm_real,
    Real.norm_of_nonneg (pow_apply_nonneg hLnn k i j)]
  exact norm_pow_le_of_norm_le hML k i j

/-- **Complex entrywise domination bound (in `ℝ`)**: if `‖M i j‖ ≤ L i j` entrywise for
`M : Matrix ι ι ℂ` and `L : Matrix ι ι ℝ`, then `(spectralRadius ℂ M).toReal ≤ perronRoot L`. -/
theorem toReal_spectralRadius_le_perronRoot_of_norm_le {M : Matrix ι ι ℂ} {L : Matrix ι ι ℝ}
    (hML : ∀ i j, ‖M i j‖ ≤ L i j) :
    (spectralRadius ℂ M).toReal ≤ perronRoot L := by
  have hle := spectralRadius_le_of_norm_le hML
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (perronRoot_nonneg L))

/-- **Entrywise monotonicity of the Perron root**: if `0 ≤ A ≤ B` entrywise, then
`perronRoot A ≤ perronRoot B`. -/
theorem perronRoot_le_of_entrywise_le {A B : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (hAB : ∀ i j, A i j ≤ B i j) :
    perronRoot A ≤ perronRoot B := by
  rw [perronRoot_def]
  refine toReal_spectralRadius_le_perronRoot_of_norm_le fun i j ↦ ?_
  rw [Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
  exact hAB i j

/-- **Strict Perron–Frobenius monotonicity**: if `0 ≤ A ≤ B` entrywise with `A ≠ B` and `B`
irreducible, then `perronRoot A < perronRoot B`. -/
theorem perronRoot_lt_of_entrywise_le_of_isIrreducible {A B : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (hAB : ∀ i j, A i j ≤ B i j) (hne : A ≠ B)
    (hB : B.IsIrreducible) : perronRoot A < perronRoot B := by
  have hle : perronRoot A ≤ perronRoot B := perronRoot_le_of_entrywise_le hA hAB
  obtain ⟨i₀, j₀, hne_entry⟩ : ∃ i j, A i j ≠ B i j := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
  have hlt_entry : A i₀ j₀ < B i₀ j₀ := lt_of_le_of_ne (hAB i₀ j₀) hne_entry
  have _ : Nonempty ι := ⟨i₀⟩
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨rA, hrA0, hspecA, v, hv0, hvne, hAv⟩ := exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hA i j)
  have hrA_eq : perronRoot A = rA := by rw [perronRoot_def, hspecA, ENNReal.toReal_ofReal hrA0]
  obtain ⟨rB, hrBpos, u, hu, hBu⟩ := hB.exists_mulVec_eq_smul
  have hrB_eq : perronRoot B = rB := perronRoot_eq_of_isIrreducible_mulVec hB hrBpos.le hu hBu
  have hr_eq : rA = rB := by linarith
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

/-- **Lower-triangular spectral radius**: for a nonnegative lower-triangular matrix `L` on a
nonempty finite linear order `ι`, `perronRoot L` equals the maximum of its diagonal entries. -/
theorem perronRoot_of_isLowerTriangular [LinearOrder ι] [Nonempty ι] {L : Matrix ι ι ℝ}
    (hL : L.IsEntrywiseNonneg) (htri : L.IsLowerTriangular) :
    perronRoot L = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ L i i) := by
  classical
  have hUT : (L.map Complex.ofReal)ᵀ.IsUpperTriangular := by
    intro i j hij
    change ((L j i : ℝ) : ℂ) = 0
    rw [htri hij, Complex.ofReal_zero]
  have hchar : (L.map Complex.ofReal).charpoly =
      ∏ i : ι, (Polynomial.X - Polynomial.C (L i i : ℂ)) := by
    rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular _ hUT]
    refine Finset.prod_congr rfl fun i _ ↦ by rfl
  have hmem_iff (μ : ℂ) : μ ∈ spectrum ℂ (L.map Complex.ofReal) ↔ ∃ i : ι, μ = (L i i : ℂ) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ L i i)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hL i₀ i₀).trans (Finset.le_sup' (f := fun i ↦ L i i) (Finset.mem_univ i₀))
  have hspec_eq : spectralRadius ℂ (L.map Complex.ofReal) = ENNReal.ofReal M := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) ?_
    · obtain ⟨i, rfl⟩ := (hmem_iff μ).mp hμ
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg (hL i i)]
      exact ENNReal.ofReal_le_ofReal (Finset.le_sup' (f := fun j ↦ L j j) (Finset.mem_univ i))
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ L i i)
      refine le_iSup₂_of_le (L i₀ i₀ : ℂ) ((hmem_iff _).mpr ⟨i₀, rfl⟩) ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg (hL i₀ i₀)]
      exact le_of_eq (congrArg ENNReal.ofReal hi₀)
  rw [perronRoot_def, hspec_eq, ENNReal.toReal_ofReal hM_nonneg]

/-- **Upper-triangular spectral radius**: for a nonnegative upper-triangular matrix `L` on a
nonempty finite linear order `ι`, `perronRoot L` equals the maximum of its diagonal entries. -/
theorem perronRoot_of_isUpperTriangular [LinearOrder ι] [Nonempty ι] {L : Matrix ι ι ℝ}
    (hL : L.IsEntrywiseNonneg) (htri : L.IsUpperTriangular) :
    perronRoot L = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ L i i) := by
  have hLT : Lᵀ.IsLowerTriangular := fun _ _ hij ↦ htri hij
  simpa [perronRoot_transpose] using perronRoot_of_isLowerTriangular hL.transpose hLT

end SpectralComparisons

/-! ### 2. Small-gain TFAE and the Perron resolvent weight -/

section SmallGainTFAE

/-- If `L` is entrywise nonnegative and `L *ᵥ w < γ • w` for some strictly positive `w`, then
`perronRoot L < γ`. -/
theorem perronRoot_lt_of_exists_pos_mulVec_lt {ι : Type*} [Fintype ι] {L : Matrix ι ι ℝ}
    (hL : L.IsEntrywiseNonneg) {γ : ℝ} (hγ : 0 < γ) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hLw : ∀ i, (L *ᵥ w) i < γ * w i) : perronRoot L < γ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rwa [perronRoot_eq_zero_of_isEmpty]
  · set c := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (L *ᵥ w) i / w i)
    have hc_lt : c < γ :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (div_lt_iff₀ (hw i)).mpr (hLw i)
    have hLw_le : L *ᵥ w ≤ c • w := fun i ↦ by
      have hdiv : (L *ᵥ w) i / w i ≤ c :=
        Finset.le_sup' (f := fun j ↦ (L *ᵥ w) j / w j) (Finset.mem_univ i)
      exact (div_le_iff₀ (hw i)).mp hdiv
    obtain ⟨r, hr0, hspec, v, hv0, hvne, hLv⟩ := exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hL i j)
    have hr_eq : perronRoot L = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    have hr_le_c : r ≤ c := le_of_smul_le_mulVec (fun i j ↦ hL i j) hw hLw_le hv0 hvne hLv.ge
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For an entrywise nonnegative matrix `L` with `perronRoot L < γ`, `(γ • 1 - L)⁻¹` is entrywise
nonnegative (bridging `Matrix.inv_smul_one_sub_nonneg_of_perronRoot_lt` to
`Matrix.IsEntrywiseNonneg`). -/
theorem inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt {L : Matrix ι ι ℝ}
    (hL : L.IsEntrywiseNonneg) {γ : ℝ} (hγ : perronRoot L < γ) :
    (γ • (1 : Matrix ι ι ℝ) - L)⁻¹.IsEntrywiseNonneg :=
  fun i j ↦ inv_smul_one_sub_nonneg_of_perronRoot_lt (fun a b ↦ hL a b) hγ i j

/-- The canonical Perron resolvent weight `w_γ := (γ • 1 - L)⁻¹ *ᵥ 1`. -/
noncomputable def perronWeight (L : Matrix ι ι ℝ) (γ : ℝ) : ι → ℝ :=
  (γ • (1 : Matrix ι ι ℝ) - L)⁻¹ *ᵥ (fun _ ↦ 1)

/-- Definitional expansion of `Matrix.perronWeight`. -/
theorem perronWeight_def (L : Matrix ι ι ℝ) (γ : ℝ) :
    perronWeight L γ = (γ • (1 : Matrix ι ι ℝ) - L)⁻¹ *ᵥ (fun _ ↦ 1) := rfl

@[simp, grind =]
theorem perronWeight_apply (L : Matrix ι ι ℝ) (γ : ℝ) (i : ι) :
    perronWeight L γ i = ∑ j, (γ • (1 : Matrix ι ι ℝ) - L)⁻¹ i j := by
  simp [perronWeight, mulVec, dotProduct]

/-- Whenever `γ • 1 - L` is a unit, `L *ᵥ perronWeight L γ = γ • perronWeight L γ - 1`. -/
theorem mulVec_perronWeight_of_isUnit {L : Matrix ι ι ℝ} {γ : ℝ}
    (hu : IsUnit (γ • (1 : Matrix ι ι ℝ) - L)) :
    L *ᵥ perronWeight L γ = γ • perronWeight L γ - (fun _ ↦ 1) := by
  have hmul : (γ • (1 : Matrix ι ι ℝ) - L) * (γ • (1 : Matrix ι ι ℝ) - L)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have h1 : (γ • (1 : Matrix ι ι ℝ) - L) *ᵥ perronWeight L γ = fun _ ↦ 1 := by
    rw [perronWeight_def, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  rw [sub_mulVec, smul_mulVec, one_mulVec] at h1
  ext i
  have hi := congrFun h1 i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linarith

/-- Whenever `perronRoot L < γ`, `L *ᵥ perronWeight L γ = γ • perronWeight L γ - 1`. -/
theorem mulVec_perronWeight {L : Matrix ι ι ℝ} {γ : ℝ} (hγ : perronRoot L < γ) :
    L *ᵥ perronWeight L γ = γ • perronWeight L γ - (fun _ ↦ 1) :=
  mulVec_perronWeight_of_isUnit (isUnit_smul_one_sub_of_perronRoot_lt hγ)

/-- If `γ • 1 - L` is a unit with entrywise nonnegative inverse, then every coordinate of
`perronWeight L γ` is strictly positive. -/
theorem perronWeight_pos_of_isUnit_inv_nonneg {L : Matrix ι ι ℝ} {γ : ℝ}
    (hu : IsUnit (γ • (1 : Matrix ι ι ℝ) - L))
    (hinv : (γ • (1 : Matrix ι ι ℝ) - L)⁻¹.IsEntrywiseNonneg) (i : ι) :
    0 < perronWeight L γ i := by
  rw [perronWeight_apply]
  have hdet_ne : ((γ • (1 : Matrix ι ι ℝ) - L)⁻¹).det ≠ 0 := by
    have hmul : (γ • (1 : Matrix ι ι ℝ) - L) * (γ • (1 : Matrix ι ι ℝ) - L)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    intro h0
    have h1 : ((γ • (1 : Matrix ι ι ℝ) - L) * (γ • (1 : Matrix ι ι ℝ) - L)⁻¹).det = 0 := by
      rw [Matrix.det_mul, h0, mul_zero]
    rw [hmul, Matrix.det_one] at h1
    exact one_ne_zero h1
  have hrow_ne : ∃ j, (γ • (1 : Matrix ι ι ℝ) - L)⁻¹ i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hdet_ne (Matrix.det_eq_zero_of_row_eq_zero i hall)
  obtain ⟨j, hj⟩ := hrow_ne
  exact Finset.sum_pos' (fun k _ ↦ hinv i k)
    ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hinv i j) hj.symm⟩

/-- For an entrywise nonnegative matrix `L` with `perronRoot L < γ`, every entry of
`perronWeight L γ` is strictly positive (in fact, at least `γ⁻¹`). -/
theorem perronWeight_pos {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg) {γ : ℝ}
    (hγ : perronRoot L < γ) (i : ι) : 0 < perronWeight L γ i :=
  perronWeight_pos_of_isUnit_inv_nonneg (isUnit_smul_one_sub_of_perronRoot_lt hγ)
    (inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt hL hγ) i

/-- For `perronRoot L < γ`, `(L *ᵥ perronWeight L γ) i < γ * perronWeight L γ i` for all `i`. -/
theorem mulVec_perronWeight_lt {L : Matrix ι ι ℝ} {γ : ℝ} (hγ : perronRoot L < γ) (i : ι) :
    (L *ᵥ perronWeight L γ) i < γ * perronWeight L γ i := by
  have h := congrFun (mulVec_perronWeight hγ) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  linarith

/-- **Four-way small-gain TFAE**: for an entrywise nonnegative real square matrix `L` and `γ > 0`,
the following four conditions are equivalent:
1. `perronRoot L < γ`;
2. `(γ • 1 - L).IsNonsingularMMatrix`;
3. `IsUnit (γ • 1 - L) ∧ (γ • 1 - L)⁻¹.IsEntrywiseNonneg`;
4. `∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (L *ᵥ w) i < γ * w i`. -/
theorem tfae_perronRoot_lt {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg) {γ : ℝ} (hγ : 0 < γ) :
    List.TFAE
      [ perronRoot L < γ,
        (γ • (1 : Matrix ι ι ℝ) - L).IsNonsingularMMatrix,
        IsUnit (γ • (1 : Matrix ι ι ℝ) - L) ∧ (γ • (1 : Matrix ι ι ℝ) - L)⁻¹.IsEntrywiseNonneg,
        ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (L *ᵥ w) i < γ * w i ] := by
  tfae_have 1 → 2 := fun hρ ↦ ⟨γ, L, hγ.le, hL, hρ, rfl⟩
  tfae_have 2 → 1 := by
    intro hM
    rcases isEmpty_or_nonempty ι with _ | _
    · rwa [perronRoot_eq_zero_of_isEmpty]
    · obtain ⟨r, hr0, hspec, v, _, hvne, hLv⟩ :=
        exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hL i j)
      have hr_eq : perronRoot L = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
      obtain ⟨i, hi⟩ := hM.isPMatrix.exists_mul_mulVec_pos hvne
      have hMv : (γ • (1 : Matrix ι ι ℝ) - L) *ᵥ v = (γ - r) • v := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, hLv, sub_smul]
      rw [hMv, Pi.smul_apply, smul_eq_mul] at hi
      have hsub : 0 < γ - r :=
        pos_of_mul_pos_left (show 0 < (γ - r) * (v i * v i) by linarith) (mul_self_nonneg (v i))
      linarith
  tfae_have 1 → 3 := fun hρ ↦
    ⟨isUnit_smul_one_sub_of_perronRoot_lt hρ,
      inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt hL hρ⟩
  tfae_have 3 → 4 := by
    rintro ⟨hu, hinv⟩
    refine ⟨perronWeight L γ, perronWeight_pos_of_isUnit_inv_nonneg hu hinv, fun i ↦ ?_⟩
    have h := congrFun (mulVec_perronWeight_of_isUnit hu) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    linarith
  tfae_have 4 → 1 := by
    rintro ⟨w, hw, hLw⟩
    exact perronRoot_lt_of_exists_pos_mulVec_lt hL hγ hw hLw
  tfae_finish

end SmallGainTFAE

/-! ### 3. `2 × 2` Z-matrix nonsingular M-matrix criteria -/

section FinTwoCriteria

/-- **Four-way `2 × 2` Z-matrix criterion**: for a `2 × 2` real Z-matrix `C`, the following are
equivalent:
1. `C.IsNonsingularMMatrix`;
2. `0 < C 0 0 ∧ 0 < C 1 1 ∧ 0 < C.det`;
3. `0 < C 0 0 ∧ 0 < C.det`;
4. `0 < C 1 1 ∧ 0 < C.det`. -/
theorem isNonsingularMMatrix_finTwo_tfae {C : Matrix (Fin 2) (Fin 2) ℝ} (hZ : C.IsZMatrix) :
    List.TFAE
      [ C.IsNonsingularMMatrix,
        0 < C 0 0 ∧ 0 < C 1 1 ∧ 0 < C.det,
        0 < C 0 0 ∧ 0 < C.det,
        0 < C 1 1 ∧ 0 < C.det ] := by
  have hbc : 0 ≤ C 0 1 * C 1 0 :=
    mul_nonneg_of_nonpos_of_nonpos (hZ.offDiag_nonpos (by decide)) (hZ.offDiag_nonpos (by decide))
  tfae_have 1 → 2 := fun hM ↦
    ⟨hM.isPMatrix.diag_pos 0, hM.isPMatrix.diag_pos 1, hM.det_pos⟩
  tfae_have 2 → 3 := fun h ↦ ⟨h.1, h.2.2⟩
  tfae_have 3 → 4 := by
    rintro ⟨h00, hdet⟩
    rw [Matrix.det_fin_two] at hdet
    have hprod : 0 < C 0 0 * C 1 1 := by linarith
    exact ⟨pos_of_mul_pos_right hprod h00.le, by rw [Matrix.det_fin_two]; exact hdet⟩
  tfae_have 4 → 2 := by
    rintro ⟨h11, hdet⟩
    rw [Matrix.det_fin_two] at hdet
    have hprod : 0 < C 0 0 * C 1 1 := by linarith
    exact ⟨pos_of_mul_pos_left hprod h11.le, h11, by rw [Matrix.det_fin_two]; exact hdet⟩
  tfae_have 2 → 1 := by
    rintro ⟨h00, h11, hdet⟩
    rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
    refine ⟨hZ, ?_⟩
    rw [isPMatrix_iff]
    intro s hs
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · have huniv : s = Finset.univ := by
        ext i; fin_cases i <;> simp [h0, h1]
      rwa [huniv, principalMinor_univ]
    · have hs0 : s = {0} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rwa [hs0, principalMinor_singleton]
    · have hs1 : s = {1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rwa [hs1, principalMinor_singleton]
    · obtain ⟨i, hi⟩ := hs
      fin_cases i
      · exact absurd hi h0
      · exact absurd hi h1
  tfae_finish

/-- For a symmetric `2 × 2` real Z-matrix `C`, `C` is a nonsingular M-matrix if and only if `C` is
positive definite. -/
theorem isNonsingularMMatrix_finTwo_iff_posDef_of_isHermitian {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hZ : C.IsZMatrix) (hH : C.IsHermitian) : C.IsNonsingularMMatrix ↔ C.PosDef := by
  constructor
  · intro hM
    obtain ⟨h00, _, hdet⟩ := (isNonsingularMMatrix_finTwo_tfae hZ).out 1 2 |>.mp hM
    rw [Matrix.det_fin_two] at hdet
    have hsym : C 1 0 = C 0 1 := by
      simpa using congr_fun₂ hH 0 1
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ (C *ᵥ x) =
        C 0 0 * (x 0 + (C 0 1 / C 0 0) * x 1) ^ 2 +
          ((C 0 0 * C 1 1 - C 0 1 * C 1 0) / C 0 0) * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, hsym]
      field_simp [h00.ne']
      ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx; ext i; fin_cases i <;> simp [h0, hx1]
      rw [hx1]
      simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
      exact mul_pos h00 (sq_pos_of_ne_zero hx0)
    · have ht1 : 0 ≤ C 0 0 * (x 0 + (C 0 1 / C 0 0) * x 1) ^ 2 :=
        mul_nonneg h00.le (sq_nonneg _)
      have ht2 : 0 < ((C 0 0 * C 1 1 - C 0 1 * C 1 0) / C 0 0) * x 1 ^ 2 :=
        mul_pos (div_pos hdet h00) (sq_pos_of_ne_zero hx1)
      linarith
  · intro hP
    exact isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, isPMatrix_of_posDef hP⟩

end FinTwoCriteria

/-! ### 4. Block norm vectors, weighted block maximum norm, and Perron block contraction -/

section BlockMaxNorm

variable {ι : Type*} {E : ι → Type*}

section NormVec

variable [∀ i, SeminormedAddCommGroup (E i)]

/-- Componentwise norm vector `e(z) = (‖z i‖)_{i ∈ ι}` of a block vector `z : ∀ i, E i`. -/
def blockNormVec (z : ∀ i, E i) (i : ι) : ℝ := ‖z i‖

/-- Definitional expansion of `Matrix.blockNormVec`. -/
theorem blockNormVec_def (z : ∀ i, E i) : blockNormVec z = fun i ↦ ‖z i‖ := rfl

@[simp, grind =]
theorem blockNormVec_apply (z : ∀ i, E i) (i : ι) : blockNormVec z i = ‖z i‖ := rfl

/-- Every coordinate of `blockNormVec z` is nonnegative. -/
theorem blockNormVec_nonneg (z : ∀ i, E i) (i : ι) : 0 ≤ blockNormVec z i := norm_nonneg _

@[simp] theorem blockNormVec_zero : blockNormVec (0 : ∀ i, E i) = 0 := by ext i; simp

@[simp] theorem blockNormVec_neg (z : ∀ i, E i) : blockNormVec (-z) = blockNormVec z := by
  ext i; simp

/-- Coordinatewise triangle inequality for `blockNormVec`. -/
theorem blockNormVec_add_le (z z' : ∀ i, E i) (i : ι) :
    blockNormVec (z + z') i ≤ blockNormVec z i + blockNormVec z' i := norm_add_le (z i) (z' i)

/-- Coordinatewise triangle inequality in difference form for `blockNormVec`. -/
theorem blockNormVec_sub_le (x y z : ∀ i, E i) (i : ι) :
    blockNormVec (x - z) i ≤ blockNormVec (x - y) i + blockNormVec (y - z) i := by
  simpa [sub_add_sub_cancel] using norm_add_le (x i - y i) (y i - z i)

end NormVec

section WeightedMax

variable [Fintype ι] [Nonempty ι] [∀ i, SeminormedAddCommGroup (E i)]

/-- Perron-weighted block maximum norm `‖z‖_{w,∞} = max_i (‖z i‖ / w i)`. -/
noncomputable def weightedBlockMaxNorm (w : ι → ℝ) (z : ∀ i, E i) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖z i‖ / w i)

/-- Definitional expansion of `Matrix.weightedBlockMaxNorm`. -/
theorem weightedBlockMaxNorm_def (w : ι → ℝ) (z : ∀ i, E i) :
    weightedBlockMaxNorm w z = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖z i‖ / w i) := rfl

/-- Characterization of upper bounds on `weightedBlockMaxNorm`: for positive weights `w > 0`,
`weightedBlockMaxNorm w z ≤ c` iff `‖z i‖ ≤ c * w i` for every `i`. -/
theorem weightedBlockMaxNorm_le_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) (z : ∀ i, E i) (c : ℝ) :
    weightedBlockMaxNorm w z ≤ c ↔ ∀ i, ‖z i‖ ≤ c * w i := by
  rw [weightedBlockMaxNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ (div_le_iff₀ (hw i)).mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ (div_le_iff₀ (hw i)).mpr (h i)⟩

/-- Componentwise norm bound `‖z i‖ ≤ weightedBlockMaxNorm w z * w i` for positive weights. -/
theorem norm_apply_le_weightedBlockMaxNorm_mul {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (z : ∀ i, E i) (i : ι) : ‖z i‖ ≤ weightedBlockMaxNorm w z * w i :=
  (weightedBlockMaxNorm_le_iff hw z _).mp le_rfl i

/-- `weightedBlockMaxNorm w z` is nonnegative for positive weights `w > 0`. -/
theorem weightedBlockMaxNorm_nonneg {w : ι → ℝ} (hw : ∀ i, 0 < w i) (z : ∀ i, E i) :
    0 ≤ weightedBlockMaxNorm w z := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact le_trans (div_nonneg (norm_nonneg _) (hw i₀).le)
    (Finset.le_sup' (f := fun i ↦ ‖z i‖ / w i) (Finset.mem_univ i₀))

@[simp]
theorem weightedBlockMaxNorm_zero (w : ι → ℝ) : weightedBlockMaxNorm w (0 : ∀ i, E i) = 0 := by
  simp [weightedBlockMaxNorm_def]

@[simp]
theorem weightedBlockMaxNorm_neg (w : ι → ℝ) (z : ∀ i, E i) :
    weightedBlockMaxNorm w (-z) = weightedBlockMaxNorm w z := by
  simp [weightedBlockMaxNorm_def]

/-- Triangle inequality for `weightedBlockMaxNorm`. -/
theorem weightedBlockMaxNorm_add_le {w : ι → ℝ} (hw : ∀ i, 0 < w i) (z z' : ∀ i, E i) :
    weightedBlockMaxNorm w (z + z') ≤ weightedBlockMaxNorm w z + weightedBlockMaxNorm w z' := by
  rw [weightedBlockMaxNorm_le_iff hw]
  intro i
  calc ‖(z + z') i‖ ≤ ‖z i‖ + ‖z' i‖ := norm_add_le (z i) (z' i)
    _ ≤ weightedBlockMaxNorm w z * w i + weightedBlockMaxNorm w z' * w i :=
        add_le_add (norm_apply_le_weightedBlockMaxNorm_mul hw z i)
          (norm_apply_le_weightedBlockMaxNorm_mul hw z' i)
    _ = (weightedBlockMaxNorm w z + weightedBlockMaxNorm w z') * w i := by ring

/-- Homogeneity of `weightedBlockMaxNorm` under scalar multiplication. -/
theorem weightedBlockMaxNorm_smul {𝕜 : Type*} [NormedField 𝕜] [∀ i, NormedSpace 𝕜 (E i)]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (c : 𝕜) (z : ∀ i, E i) :
    weightedBlockMaxNorm w (c • z) = ‖c‖ * weightedBlockMaxNorm w z := by
  refine le_antisymm ?_ ?_
  · rw [weightedBlockMaxNorm_le_iff hw]
    intro i
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_weightedBlockMaxNorm_mul hw z i) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcn, weightedBlockMaxNorm_le_iff hw]
      intro i
      rw [div_mul_eq_mul_div, le_div_iff₀' hcn]
      have h := norm_apply_le_weightedBlockMaxNorm_mul hw (c • z) i
      rwa [Pi.smul_apply, norm_smul] at h

/-- Lower equivalence constant relating `weightedBlockMaxNorm w z` to the product `sup` norm `‖z‖`.
-/
theorem mul_norm_le_weightedBlockMaxNorm {w : ι → ℝ} (hw : ∀ i, 0 < w i) (z : ∀ i, E i) :
    (Finset.univ.sup' Finset.univ_nonempty w)⁻¹ * ‖z‖ ≤ weightedBlockMaxNorm w z := by
  set wMax := Finset.univ.sup' Finset.univ_nonempty w
  have hwMax : 0 < wMax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hw i₀) (Finset.le_sup' (f := w) (Finset.mem_univ i₀))
  rw [inv_mul_le_iff₀ hwMax, pi_norm_le_iff_of_nonneg
    (mul_nonneg hwMax.le (weightedBlockMaxNorm_nonneg hw z))]
  intro i
  calc ‖z i‖ ≤ weightedBlockMaxNorm w z * w i := norm_apply_le_weightedBlockMaxNorm_mul hw z i
    _ ≤ weightedBlockMaxNorm w z * wMax :=
        mul_le_mul_of_nonneg_left (Finset.le_sup' (f := w) (Finset.mem_univ i))
          (weightedBlockMaxNorm_nonneg hw z)
    _ = wMax * weightedBlockMaxNorm w z := mul_comm _ _

/-- Upper equivalence constant relating `weightedBlockMaxNorm w z` to the product `sup` norm `‖z‖`.
-/
theorem weightedBlockMaxNorm_le_mul_norm {w : ι → ℝ} (hw : ∀ i, 0 < w i) (z : ∀ i, E i) :
    weightedBlockMaxNorm w z ≤ (Finset.univ.inf' Finset.univ_nonempty w)⁻¹ * ‖z‖ := by
  set wMin := Finset.univ.inf' Finset.univ_nonempty w
  have hwMin : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  rw [weightedBlockMaxNorm_le_iff hw]
  intro i
  have hi_le : wMin ≤ w i := Finset.inf'_le (f := w) (Finset.mem_univ i)
  calc ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
    _ = wMin⁻¹ * ‖z‖ * wMin := by field_simp [hwMin.ne']
    _ ≤ wMin⁻¹ * ‖z‖ * w i :=
        mul_le_mul_of_nonneg_left hi_le (mul_nonneg (inv_nonneg.mpr hwMin.le) (norm_nonneg z))

/-- **Perron-weighted block maximum contraction**: if `L ≥ 0` satisfies `perronRoot L < γ` and
`T` satisfies the componentwise block-gain bound `‖T z i - T z' i‖ ≤ (L *ᵥ blockNormVec (z - z')) i`
on `Ω`, then with `w := perronWeight L γ`, `T` satisfies
`weightedBlockMaxNorm w (T z - T z') ≤ γ * weightedBlockMaxNorm w (z - z')` on `Ω`. -/
theorem weightedBlockMaxNorm_sub_le_of_blockGain [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.IsEntrywiseNonneg) {γ : ℝ} (hγ : perronRoot L < γ)
    {Ω : Set (∀ i, E i)} {T : (∀ i, E i) → (∀ i, E i)}
    (hgain : ∀ z ∈ Ω, ∀ z' ∈ Ω, ∀ i, ‖T z i - T z' i‖ ≤ (L *ᵥ blockNormVec (z - z')) i)
    {z z' : ∀ i, E i} (hz : z ∈ Ω) (hz' : z' ∈ Ω) :
    weightedBlockMaxNorm (perronWeight L γ) (T z - T z') ≤
      γ * weightedBlockMaxNorm (perronWeight L γ) (z - z') := by
  set w := perronWeight L γ
  have hw : ∀ i, 0 < w i := perronWeight_pos hL hγ
  set δ := weightedBlockMaxNorm w (z - z')
  have hδ0 : 0 ≤ δ := weightedBlockMaxNorm_nonneg hw (z - z')
  rw [weightedBlockMaxNorm_le_iff hw]
  intro i
  have he : ∀ j, blockNormVec (z - z') j ≤ δ * w j := fun j ↦
    norm_apply_le_weightedBlockMaxNorm_mul hw (z - z') j
  have hLw : (L *ᵥ w) i ≤ γ * w i := (mulVec_perronWeight_lt hγ i).le
  calc ‖(T z - T z') i‖ = ‖T z i - T z' i‖ := rfl
    _ ≤ (L *ᵥ blockNormVec (z - z')) i := hgain z hz z' hz' i
    _ = ∑ j, L i j * blockNormVec (z - z') j := rfl
    _ ≤ ∑ j, L i j * (δ * w j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (he j) (hL i j)
    _ = δ * (L *ᵥ w) i := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ δ * (γ * w i) := mul_le_mul_of_nonneg_left hLw hδ0
    _ = γ * δ * w i := by ring

end WeightedMax

section ResidualBound

variable [Fintype ι] [DecidableEq ι] [∀ i, SeminormedAddCommGroup (E i)]

/-- **Componentwise fixed-point residual bound**: if `L ≥ 0` with `perronRoot L < 1`, `z⋆ ∈ Ω` is
a fixed point of `T`, and `T` satisfies the block-gain inequality on `Ω`, then for every `z ∈ Ω`,
`‖z i - z⋆ i‖ ≤ ((1 - L)⁻¹ *ᵥ blockNormVec (z - T z)) i`. -/
theorem blockNormVec_sub_fixedPt_le {L : Matrix ι ι ℝ}
    (hL : L.IsEntrywiseNonneg) (hρ : perronRoot L < 1)
    {Ω : Set (∀ i, E i)} {T : (∀ i, E i) → (∀ i, E i)}
    (hgain : ∀ z ∈ Ω, ∀ z' ∈ Ω, ∀ i, ‖T z i - T z' i‖ ≤ (L *ᵥ blockNormVec (z - z')) i)
    {z zStar : ∀ i, E i} (hz : z ∈ Ω) (hzStar : zStar ∈ Ω) (hfix : T zStar = zStar) (i : ι) :
    ‖z i - zStar i‖ ≤ (((1 : Matrix ι ι ℝ) - L)⁻¹ *ᵥ blockNormVec (z - T z)) i := by
  have hstep : ∀ j, (((1 : Matrix ι ι ℝ) - L) *ᵥ blockNormVec (z - zStar)) j ≤
      blockNormVec (z - T z) j := fun j ↦ by
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_le_iff_le_add]
    have htri : ‖z j - zStar j‖ ≤ ‖z j - T z j‖ + ‖T z j - T zStar j‖ := by
      have h1 : ‖z j - zStar j‖ ≤ ‖z j - T z j‖ + ‖T z j - zStar j‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z j - T z j) (T z j - zStar j)
      rwa [hfix]
    have hg := hgain z hz zStar hzStar j
    change ‖z j - zStar j‖ ≤ ‖z j - T z j‖ + (L *ᵥ blockNormVec (z - zStar)) j
    linarith
  have hinv_nn : ∀ a b, 0 ≤ ((1 : Matrix ι ι ℝ) - L)⁻¹ a b :=
    inv_one_sub_nonneg_of_perronRoot_lt_one (fun a b ↦ hL a b) hρ
  have hmul : ((1 : Matrix ι ι ℝ) - L)⁻¹ * ((1 : Matrix ι ι ℝ) - L) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_of_perronRoot_lt_one hρ))
  calc ‖z i - zStar i‖ = blockNormVec (z - zStar) i := rfl
    _ = (((1 : Matrix ι ι ℝ) - L)⁻¹ *ᵥ
          (((1 : Matrix ι ι ℝ) - L) *ᵥ blockNormVec (z - zStar))) i := by
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    _ ≤ (((1 : Matrix ι ι ℝ) - L)⁻¹ *ᵥ blockNormVec (z - T z)) i :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hstep j) (hinv_nn i j)

end ResidualBound

section NormedDefinite

variable [Fintype ι] [Nonempty ι] [∀ i, NormedAddCommGroup (E i)]

/-- Definiteness of `weightedBlockMaxNorm` on normed spaces: `weightedBlockMaxNorm w z = 0` iff
`z = 0`. -/
theorem weightedBlockMaxNorm_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) (z : ∀ i, E i) :
    weightedBlockMaxNorm w z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    ext i
    have hle := norm_apply_le_weightedBlockMaxNorm_mul hw z i
    rw [h0, zero_mul] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · rintro rfl; exact weightedBlockMaxNorm_zero w

end NormedDefinite

section BanachFixedPoint

variable [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, CompleteSpace (E i)]

/-- **Banach fixed-point theorem under a subcritical block gain**: if `L ≥ 0` with
`perronRoot L < γ < 1`, each `E i` is a complete normed abelian group, and `T` maps a nonempty
closed subset `Ω` into itself with componentwise gain `L`, then `T` has a unique fixed point
`z⋆ ∈ Ω`, every Picard orbit `T^[k] z₀` (`z₀ ∈ Ω`) converges to `z⋆`, and satisfies the
a priori weighted-max contraction bound. -/
theorem existsUnique_fixedPt_of_blockGain {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    {γ : ℝ} (hρ : perronRoot L < γ) (hγ1 : γ < 1)
    {Ω : Set (∀ i, E i)} (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    {T : (∀ i, E i) → (∀ i, E i)} (hΩ_inv : Set.MapsTo T Ω Ω)
    (hgain : ∀ z ∈ Ω, ∀ z' ∈ Ω, ∀ i, ‖T z i - T z' i‖ ≤ (L *ᵥ blockNormVec (z - z')) i) :
    ∃! zStar : ∀ i, E i, zStar ∈ Ω ∧ T zStar = zStar ∧
      ∀ z₀ ∈ Ω, Tendsto (fun k ↦ T^[k] z₀) atTop (𝓝 zStar) ∧
        ∀ k : ℕ, weightedBlockMaxNorm (perronWeight L γ) (T^[k] z₀ - zStar) ≤
          γ ^ k * weightedBlockMaxNorm (perronWeight L γ) (z₀ - zStar) := by
  set w := perronWeight L γ
  have hw : ∀ i, 0 < w i := perronWeight_pos hL hρ
  have hγ0 : 0 < γ := lt_of_le_of_lt (perronRoot_nonneg L) hρ
  have hmem_iter : ∀ {z : ∀ i, E i}, z ∈ Ω → ∀ k : ℕ, T^[k] z ∈ Ω := fun {z} hz k ↦ by
    induction k with
    | zero => simpa using hz
    | succ k ih => simpa [Function.iterate_succ_apply'] using hΩ_inv ih
  have hiter_bound : ∀ {z z' : ∀ i, E i}, z ∈ Ω → z' ∈ Ω → ∀ k : ℕ,
      weightedBlockMaxNorm w (T^[k] z - T^[k] z') ≤ γ ^ k * weightedBlockMaxNorm w (z - z') := by
    intro z z' hz hz' k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
      calc weightedBlockMaxNorm w (T (T^[k] z) - T (T^[k] z'))
          ≤ γ * weightedBlockMaxNorm w (T^[k] z - T^[k] z') :=
            weightedBlockMaxNorm_sub_le_of_blockGain hL hρ hgain (hmem_iter hz k) (hmem_iter hz' k)
        _ ≤ γ * (γ ^ k * weightedBlockMaxNorm w (z - z')) :=
            mul_le_mul_of_nonneg_left ih hγ0.le
        _ = γ * γ ^ k * weightedBlockMaxNorm w (z - z') := by ring
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  set wMax := Finset.univ.sup' Finset.univ_nonempty w
  have hwMax : 0 < wMax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hw i₀) (Finset.le_sup' (f := w) (Finset.mem_univ i₀))
  have hcauchy : CauchySeq (fun k ↦ T^[k] z₀) := by
    refine SeminormedAddCommGroup.cauchySeq_of_le_geometric hγ1
      (C := wMax * weightedBlockMaxNorm w (z₀ - T z₀)) fun k ↦ ?_
    have hnorm_le : ‖T^[k] z₀ - T^[k + 1] z₀‖ ≤
        wMax * weightedBlockMaxNorm w (T^[k] z₀ - T^[k + 1] z₀) := by
      have h := mul_norm_le_weightedBlockMaxNorm hw (T^[k] z₀ - T^[k + 1] z₀)
      rwa [inv_mul_le_iff₀ hwMax] at h
    have hstep : T^[k + 1] z₀ = T^[k] (T z₀) := Function.iterate_succ_apply T k z₀
    calc ‖T^[k] z₀ - T^[k + 1] z₀‖
        ≤ wMax * weightedBlockMaxNorm w (T^[k] z₀ - T^[k] (T z₀)) := hstep ▸ hnorm_le
      _ ≤ wMax * (γ ^ k * weightedBlockMaxNorm w (z₀ - T z₀)) :=
          mul_le_mul_of_nonneg_left (hiter_bound hz₀ (hΩ_inv hz₀) k) hwMax.le
      _ = wMax * weightedBlockMaxNorm w (z₀ - T z₀) * γ ^ k := by ring
  obtain ⟨zStar, hzStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzStar_mem : zStar ∈ Ω :=
    hΩ_closed.mem_of_tendsto hzStar_lim (Eventually.of_forall (hmem_iter hz₀))
  have hT_cont : ContinuousOn T Ω := by
    set wMin := Finset.univ.inf' Finset.univ_nonempty w
    have hwMin : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
    have hlip : ∀ z ∈ Ω, ∀ z' ∈ Ω, ‖T z - T z'‖ ≤ (γ * wMax * wMin⁻¹) * ‖z - z'‖ := by
      intro z hz z' hz'
      have h1 : ‖T z - T z'‖ ≤ wMax * weightedBlockMaxNorm w (T z - T z') := by
        have h := mul_norm_le_weightedBlockMaxNorm hw (T z - T z')
        rwa [inv_mul_le_iff₀ hwMax] at h
      have h2 := weightedBlockMaxNorm_sub_le_of_blockGain hL hρ hgain hz hz'
      have h3 := weightedBlockMaxNorm_le_mul_norm hw (z - z')
      calc ‖T z - T z'‖ ≤ wMax * weightedBlockMaxNorm w (T z - T z') := h1
        _ ≤ wMax * (γ * weightedBlockMaxNorm w (z - z')) := mul_le_mul_of_nonneg_left h2 hwMax.le
        _ ≤ wMax * (γ * (wMin⁻¹ * ‖z - z'‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hγ0.le) hwMax.le
        _ = γ * wMax * wMin⁻¹ * ‖z - z'‖ := by ring
    refine Metric.continuousOn_iff.mpr fun z hz ε hε ↦ ?_
    set K := γ * wMax * wMin⁻¹ + 1
    have hK : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK, fun z' hz' hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖T z' - T z‖ ≤ (γ * wMax * wMin⁻¹) * ‖z' - z‖ := hlip z' hz' z hz
      _ ≤ K * ‖z' - z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hfix : T zStar = zStar := by
    have hlim1 : Tendsto (fun k ↦ T (T^[k] z₀)) atTop (𝓝 (T zStar)) :=
      (hT_cont zStar hzStar_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzStar_lim
          (Eventually.of_forall (hmem_iter hz₀)))
    have hlim2 : Tendsto (fun k ↦ T (T^[k] z₀)) atTop (𝓝 zStar) := by
      have hshift : (fun k ↦ T (T^[k] z₀)) = fun k ↦ T^[k + 1] z₀ := by
        funext k; exact (Function.iterate_succ_apply' T k z₀).symm
      rw [hshift]
      exact hzStar_lim.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hlim1 hlim2
  have hfix_iter : ∀ k : ℕ, T^[k] zStar = zStar := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  refine ⟨zStar, ⟨hzStar_mem, hfix, fun y hy ↦ ?_⟩, ?_⟩
  · have hrate : ∀ k : ℕ, weightedBlockMaxNorm w (T^[k] y - zStar) ≤
        γ ^ k * weightedBlockMaxNorm w (y - zStar) := fun k ↦ by
      simpa [hfix_iter k] using hiter_bound hy hzStar_mem k
    refine ⟨?_, hrate⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun k : ℕ ↦ (wMax * weightedBlockMaxNorm w (y - zStar)) * γ ^ k)
        atTop (𝓝 0) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).const_mul
        (wMax * weightedBlockMaxNorm w (y - zStar))
      simpa [mul_zero] using hpow
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hupper
    have h1 : ‖T^[k] y - zStar‖ ≤ wMax * weightedBlockMaxNorm w (T^[k] y - zStar) := by
      have h := mul_norm_le_weightedBlockMaxNorm hw (T^[k] y - zStar)
      rwa [inv_mul_le_iff₀ hwMax] at h
    calc ‖T^[k] y - zStar‖ ≤ wMax * weightedBlockMaxNorm w (T^[k] y - zStar) := h1
      _ ≤ wMax * (γ ^ k * weightedBlockMaxNorm w (y - zStar)) :=
          mul_le_mul_of_nonneg_left (hrate k) hwMax.le
      _ = wMax * weightedBlockMaxNorm w (y - zStar) * γ ^ k := by ring
  · rintro y ⟨hy_mem, hy_fix, _⟩
    have hle : weightedBlockMaxNorm w (y - zStar) ≤ γ * weightedBlockMaxNorm w (y - zStar) := by
      simpa [hy_fix, hfix] using
        weightedBlockMaxNorm_sub_le_of_blockGain hL hρ hgain hy_mem hzStar_mem
    have h0 : weightedBlockMaxNorm w (y - zStar) = 0 := by
      have hnn := weightedBlockMaxNorm_nonneg hw (y - zStar)
      nlinarith
    exact sub_eq_zero.mp ((weightedBlockMaxNorm_eq_zero_iff hw _).mp h0)

end BanachFixedPoint

end BlockMaxNorm

/-! ### 5. Diagonal quadratic Lyapunov weight and weighted block `L²` contraction -/

section DiagonalLyapunov

section MatrixLyapunov

section DiagWeightDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constructive diagonal quadratic Lyapunov weights `p_i := s_i / r_i`, where `r = (1 - L)⁻¹ 1`
and `s = (1 - Lᵀ)⁻¹ 1`. -/
noncomputable def lyapunovDiagWeight (L : Matrix ι ι ℝ) (i : ι) : ℝ :=
  perronWeight Lᵀ 1 i / perronWeight L 1 i

/-- Definitional expansion of `Matrix.lyapunovDiagWeight`. -/
theorem lyapunovDiagWeight_def (L : Matrix ι ι ℝ) :
    lyapunovDiagWeight L = fun i ↦ perronWeight Lᵀ 1 i / perronWeight L 1 i := rfl

@[simp, grind =]
theorem lyapunovDiagWeight_apply (L : Matrix ι ι ℝ) (i : ι) :
    lyapunovDiagWeight L i = perronWeight Lᵀ 1 i / perronWeight L 1 i := rfl

/-- Every diagonal Lyapunov weight `lyapunovDiagWeight L i` is strictly positive when `L ≥ 0` and
`perronRoot L < 1`. -/
theorem lyapunovDiagWeight_pos {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    (hρ : perronRoot L < 1) (i : ι) : 0 < lyapunovDiagWeight L i :=
  div_pos (perronWeight_pos hL.transpose (by rwa [perronRoot_transpose]) i)
    (perronWeight_pos hL hρ i)

end DiagWeightDefs

private lemma weighted_cauchy_schwarz_row {ι : Type*} [Fintype ι] {L : Matrix ι ι ℝ}
    (hL : L.IsEntrywiseNonneg) {r : ι → ℝ} (hr : ∀ j, 0 < r j) (d : ι → ℝ) (i : ι) :
    ((L *ᵥ d) i) ^ 2 ≤ (L *ᵥ r) i * ∑ j, L i j * (d j ^ 2 / r j) := by
  let a : ι → ℝ := fun j ↦ Real.sqrt (L i j * r j)
  let b : ι → ℝ := fun j ↦ Real.sqrt (L i j / r j) * d j
  have hprod (j : ι) : a j * b j = L i j * d j := by
    have hLij := hL i j
    have hrj := hr j
    calc a j * b j
        = (Real.sqrt (L i j * r j) * Real.sqrt (L i j / r j)) * d j := by ring
      _ = Real.sqrt ((L i j * r j) * (L i j / r j)) * d j := by
          rw [← Real.sqrt_mul (mul_nonneg hLij hrj.le)]
      _ = Real.sqrt (L i j ^ 2) * d j := by congr 2; field_simp [hrj.ne']
      _ = L i j * d j := by rw [Real.sqrt_sq hLij]
  have hsum_eq : (L *ᵥ d) i = ∑ j, a j * b j := by
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ (hprod j).symm
  have ha_sq : ∑ j, a j ^ 2 = (L *ᵥ r) i := by
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (mul_nonneg (hL i j) (hr j).le)
  have hb_sq : ∑ j, b j ^ 2 = ∑ j, L i j * (d j ^ 2 / r j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hL i j) (hr j).le)]
    ring
  rw [hsum_eq, ← ha_sq, ← hb_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Right Perron-weight ratio `η_r := max_i (L r)_i / r_i` for `r = (1 - L)⁻¹ 1`. -/
noncomputable def lyapunovEtaR (L : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (L *ᵥ perronWeight L 1) i / perronWeight L 1 i)

/-- Definitional expansion of `Matrix.lyapunovEtaR`. -/
theorem lyapunovEtaR_def (L : Matrix ι ι ℝ) :
    lyapunovEtaR L = Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ (L *ᵥ perronWeight L 1) i / perronWeight L 1 i) := rfl

/-- Left (transpose) Perron-weight ratio `η_s := max_i (Lᵀ s)_i / s_i` for `s = (1 - Lᵀ)⁻¹ 1`. -/
noncomputable def lyapunovEtaS (L : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ (Lᵀ *ᵥ perronWeight Lᵀ 1) i / perronWeight Lᵀ 1 i)

/-- Definitional expansion of `Matrix.lyapunovEtaS`. -/
theorem lyapunovEtaS_def (L : Matrix ι ι ℝ) :
    lyapunovEtaS L = Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ (Lᵀ *ᵥ perronWeight Lᵀ 1) i / perronWeight Lᵀ 1 i) := rfl

/-- Diagonal Lyapunov contraction factor `q := √(η_r η_s)`. -/
noncomputable def lyapunovRate (L : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (lyapunovEtaR L * lyapunovEtaS L)

/-- Definitional expansion of `Matrix.lyapunovRate`. -/
theorem lyapunovRate_def (L : Matrix ι ι ℝ) :
    lyapunovRate L = Real.sqrt (lyapunovEtaR L * lyapunovEtaS L) := rfl

/-- `0 ≤ lyapunovEtaR L` and `lyapunovEtaR L < 1` whenever `L ≥ 0` and `perronRoot L < 1`. -/
theorem lyapunovEtaR_mem_Ico {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    (hρ : perronRoot L < 1) : 0 ≤ lyapunovEtaR L ∧ lyapunovEtaR L < 1 := by
  have hr : ∀ i, 0 < perronWeight L 1 i := perronWeight_pos hL hρ
  refine ⟨?_, ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hnn : 0 ≤ (L *ᵥ perronWeight L 1) i₀ :=
      hL.mulVec_nonneg (fun j ↦ (hr j).le) i₀
    exact (div_nonneg hnn (hr i₀).le).trans
      (Finset.le_sup' (f := fun i ↦ (L *ᵥ perronWeight L 1) i / perronWeight L 1 i)
        (Finset.mem_univ i₀))
  · rw [lyapunovEtaR_def, Finset.sup'_lt_iff Finset.univ_nonempty]
    intro i _
    exact (div_lt_one (hr i)).mpr (by simpa using mulVec_perronWeight_lt hρ i)

/-- `0 ≤ lyapunovEtaS L` and `lyapunovEtaS L < 1` whenever `L ≥ 0` and `perronRoot L < 1`. -/
theorem lyapunovEtaS_mem_Ico {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    (hρ : perronRoot L < 1) : 0 ≤ lyapunovEtaS L ∧ lyapunovEtaS L < 1 := by
  simpa [lyapunovEtaS_def, lyapunovEtaR_def] using
    lyapunovEtaR_mem_Ico hL.transpose (by rwa [perronRoot_transpose])

/-- `lyapunovRate L ^ 2 = lyapunovEtaR L * lyapunovEtaS L` for `L ≥ 0`, `perronRoot L < 1`. -/
theorem lyapunovRate_sq {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    (hρ : perronRoot L < 1) : lyapunovRate L ^ 2 = lyapunovEtaR L * lyapunovEtaS L :=
  Real.sq_sqrt (mul_nonneg (lyapunovEtaR_mem_Ico hL hρ).1 (lyapunovEtaS_mem_Ico hL hρ).1)

/-- `0 ≤ lyapunovRate L` and `lyapunovRate L < 1` whenever `L ≥ 0` and `perronRoot L < 1`. -/
theorem lyapunovRate_mem_Ico {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    (hρ : perronRoot L < 1) : 0 ≤ lyapunovRate L ∧ lyapunovRate L < 1 := by
  obtain ⟨hR0, hR1⟩ := lyapunovEtaR_mem_Ico hL hρ
  obtain ⟨hS0, hS1⟩ := lyapunovEtaS_mem_Ico hL hρ
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [lyapunovRate_def, Real.sqrt_lt' zero_lt_one, one_pow]
  have hle : lyapunovEtaR L * lyapunovEtaS L ≤ lyapunovEtaR L * 1 :=
    mul_le_mul_of_nonneg_left hS1.le hR0
  linarith

/-- **Quadratic Lyapunov inequality**: for `L ≥ 0` with `perronRoot L < 1` and any real vector
`d : ι → ℝ`, `(L *ᵥ d)ᵀ P (L *ᵥ d) ≤ q² (dᵀ P d)` where `P = diagonal (lyapunovDiagWeight L)` and
`q = lyapunovRate L`. -/
theorem dotProduct_lyapunovDiagWeight_le {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    (hρ : perronRoot L < 1) (d : ι → ℝ) :
    (L *ᵥ d) ⬝ᵥ (Matrix.diagonal (lyapunovDiagWeight L) *ᵥ (L *ᵥ d)) ≤
      lyapunovRate L ^ 2 * (d ⬝ᵥ (Matrix.diagonal (lyapunovDiagWeight L) *ᵥ d)) := by
  set r := perronWeight L 1
  set s := perronWeight Lᵀ 1
  have hr : ∀ i, 0 < r i := perronWeight_pos hL hρ
  have hs : ∀ i, 0 < s i := perronWeight_pos hL.transpose (by rwa [perronRoot_transpose])
  have hR0 : 0 ≤ lyapunovEtaR L := (lyapunovEtaR_mem_Ico hL hρ).1
  have hLr_le : ∀ i, (L *ᵥ r) i ≤ lyapunovEtaR L * r i := fun i ↦
    (div_le_iff₀ (hr i)).mp
      (Finset.le_sup' (f := fun k ↦ (L *ᵥ r) k / r k) (Finset.mem_univ i))
  have hLts_le : ∀ j, (Lᵀ *ᵥ s) j ≤ lyapunovEtaS L * s j := fun j ↦
    (div_le_iff₀ (hs j)).mp
      (Finset.le_sup' (f := fun k ↦ (Lᵀ *ᵥ s) k / s k) (Finset.mem_univ j))
  have hquad (x : ι → ℝ) :
      x ⬝ᵥ (Matrix.diagonal (lyapunovDiagWeight L) *ᵥ x) =
        ∑ i, (s i / r i) * x i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, lyapunovDiagWeight_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad (L *ᵥ d), hquad d, lyapunovRate_sq hL hρ]
  calc ∑ i, (s i / r i) * ((L *ᵥ d) i) ^ 2
      ≤ ∑ i, (s i / r i) * ((L *ᵥ r) i * ∑ j, L i j * (d j ^ 2 / r j)) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (weighted_cauchy_schwarz_row hL hr d i)
            (div_nonneg (hs i).le (hr i).le)
    _ ≤ ∑ i, (s i / r i) * ((lyapunovEtaR L * r i) * ∑ j, L i j * (d j ^ 2 / r j)) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hLr_le i)
              (Finset.sum_nonneg fun j _ ↦
                mul_nonneg (hL i j) (div_nonneg (sq_nonneg _) (hr j).le)))
            (div_nonneg (hs i).le (hr i).le)
    _ = lyapunovEtaR L * ∑ i, ∑ j, s i * L i j * (d j ^ 2 / r j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hri : r i ≠ 0 := (hr i).ne'
        have h1 : (s i / r i) * ((lyapunovEtaR L * r i) * ∑ j, L i j * (d j ^ 2 / r j)) =
            (lyapunovEtaR L * s i) * ∑ j, L i j * (d j ^ 2 / r j) := by
          field_simp [hri]
        rw [h1, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = lyapunovEtaR L * ∑ j, (Lᵀ *ᵥ s) j * (d j ^ 2 / r j) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ lyapunovEtaR L * ∑ j, (lyapunovEtaS L * s j) * (d j ^ 2 / r j) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hLts_le j) (div_nonneg (sq_nonneg _) (hr j).le))
          hR0
    _ = lyapunovEtaR L * lyapunovEtaS L * ∑ j, (s j / r j) * d j ^ 2 := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Matrix Lyapunov inequality**: `q² P - Lᵀ P L` is positive semidefinite, where
`P = diagonal (lyapunovDiagWeight L)` and `q = lyapunovRate L`. -/
theorem posSemidef_lyapunov_sub {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    (hρ : perronRoot L < 1) :
    ((lyapunovRate L ^ 2) • Matrix.diagonal (lyapunovDiagWeight L) -
      Lᵀ * Matrix.diagonal (lyapunovDiagWeight L) * L).PosSemidef := by
  set P := Matrix.diagonal (lyapunovDiagWeight L)
  have hP_sym : Pᵀ = P := Matrix.diagonal_transpose _
  have hH : ((lyapunovRate L ^ 2) • P - Lᵀ * P * L).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, hP_sym,
      Matrix.mul_assoc]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun d ↦ ?_⟩
  have h1 : star d ⬝ᵥ (((lyapunovRate L ^ 2) • P - Lᵀ * P * L) *ᵥ d) =
      lyapunovRate L ^ 2 * (d ⬝ᵥ (P *ᵥ d)) - (L *ᵥ d) ⬝ᵥ (P *ᵥ (L *ᵥ d)) := by
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, sub_nonneg]
  exact dotProduct_lyapunovDiagWeight_le hL hρ d

end MatrixLyapunov

section WeightedL2

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, SeminormedAddCommGroup (E i)]

/-- Diagonal weighted block `L²` norm `‖z‖_{p,2} = √(∑ i, p i * ‖z i‖²)`. -/
noncomputable def weightedBlockL2Norm (p : ι → ℝ) (z : ∀ i, E i) : ℝ :=
  Real.sqrt (∑ i, p i * ‖z i‖ ^ 2)

/-- Definitional expansion of `Matrix.weightedBlockL2Norm`. -/
theorem weightedBlockL2Norm_def (p : ι → ℝ) (z : ∀ i, E i) :
    weightedBlockL2Norm p z = Real.sqrt (∑ i, p i * ‖z i‖ ^ 2) := rfl

/-- `weightedBlockL2Norm p z` is always nonnegative. -/
theorem weightedBlockL2Norm_nonneg (p : ι → ℝ) (z : ∀ i, E i) :
    0 ≤ weightedBlockL2Norm p z := Real.sqrt_nonneg _

/-- Squared formula `weightedBlockL2Norm p z ^ 2 = ∑ i, p i * ‖z i‖²` when `p ≥ 0`. -/
theorem weightedBlockL2Norm_sq {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (z : ∀ i, E i) :
    weightedBlockL2Norm p z ^ 2 = ∑ i, p i * ‖z i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _))

@[simp]
theorem weightedBlockL2Norm_zero (p : ι → ℝ) :
    weightedBlockL2Norm p (0 : ∀ i, E i) = 0 := by
  simp [weightedBlockL2Norm_def]

@[simp]
theorem weightedBlockL2Norm_neg (p : ι → ℝ) (z : ∀ i, E i) :
    weightedBlockL2Norm p (-z) = weightedBlockL2Norm p z := by
  simp [weightedBlockL2Norm_def]

/-- Triangle inequality for `weightedBlockL2Norm` (via Cauchy–Schwarz) when `p ≥ 0`. -/
theorem weightedBlockL2Norm_add_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (z z' : ∀ i, E i) :
    weightedBlockL2Norm p (z + z') ≤ weightedBlockL2Norm p z + weightedBlockL2Norm p z' := by
  have h1 : 0 ≤ weightedBlockL2Norm p z + weightedBlockL2Norm p z' :=
    add_nonneg (weightedBlockL2Norm_nonneg p z) (weightedBlockL2Norm_nonneg p z')
  rw [← sq_le_sq₀ (weightedBlockL2Norm_nonneg p _) h1, weightedBlockL2Norm_sq hp]
  have hcs : (∑ i, Real.sqrt (p i) * ‖z i‖ * (Real.sqrt (p i) * ‖z' i‖)) ^ 2 ≤
      (∑ i, (Real.sqrt (p i) * ‖z i‖) ^ 2) * (∑ i, (Real.sqrt (p i) * ‖z' i‖) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsq_a : ∑ i, (Real.sqrt (p i) * ‖z i‖) ^ 2 = weightedBlockL2Norm p z ^ 2 := by
    rw [weightedBlockL2Norm_sq hp]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp i)]
  have hsq_b : ∑ i, (Real.sqrt (p i) * ‖z' i‖) ^ 2 = weightedBlockL2Norm p z' ^ 2 := by
    rw [weightedBlockL2Norm_sq hp]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp i)]
  have hcross : ∑ i, p i * (‖z i‖ * ‖z' i‖) ≤
      weightedBlockL2Norm p z * weightedBlockL2Norm p z' := by
    have hsum_eq : ∑ i, p i * (‖z i‖ * ‖z' i‖) =
        ∑ i, Real.sqrt (p i) * ‖z i‖ * (Real.sqrt (p i) * ‖z' i‖) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (p i) * Real.sqrt (p i) = p i := Real.mul_self_sqrt (hp i)
      calc p i * (‖z i‖ * ‖z' i‖) = (Real.sqrt (p i) * Real.sqrt (p i)) * (‖z i‖ * ‖z' i‖) := by
            rw [hsq]
        _ = Real.sqrt (p i) * ‖z i‖ * (Real.sqrt (p i) * ‖z' i‖) := by ring
    rw [hsum_eq]
    have hnn : 0 ≤ weightedBlockL2Norm p z * weightedBlockL2Norm p z' :=
      mul_nonneg (weightedBlockL2Norm_nonneg p z) (weightedBlockL2Norm_nonneg p z')
    rw [← sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ by positivity) hnn, mul_pow, ← hsq_a, ← hsq_b]
    exact hcs
  have hstep : ∑ i, p i * ‖(z + z') i‖ ^ 2 ≤
      ∑ i, p i * ‖z i‖ ^ 2 + 2 * ∑ i, p i * (‖z i‖ * ‖z' i‖) + ∑ i, p i * ‖z' i‖ ^ 2 := by
    calc ∑ i, p i * ‖(z + z') i‖ ^ 2
        ≤ ∑ i, p i * (‖z i‖ + ‖z' i‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (z i) (z' i)) 2) (hp i)
      _ = ∑ i, (p i * ‖z i‖ ^ 2 + 2 * (p i * (‖z i‖ * ‖z' i‖)) + p i * ‖z' i‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, p i * ‖z i‖ ^ 2 + 2 * ∑ i, p i * (‖z i‖ * ‖z' i‖) + ∑ i, p i * ‖z' i‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← weightedBlockL2Norm_sq hp z, ← weightedBlockL2Norm_sq hp z'] at hstep
  nlinarith

/-- Homogeneity of `weightedBlockL2Norm` under scalar multiplication. -/
theorem weightedBlockL2Norm_smul {𝕜 : Type*} [NormedField 𝕜] [∀ i, NormedSpace 𝕜 (E i)]
    (p : ι → ℝ) (c : 𝕜) (z : ∀ i, E i) :
    weightedBlockL2Norm p (c • z) = ‖c‖ * weightedBlockL2Norm p z := by
  have h1 : ∑ i, p i * ‖(c • z) i‖ ^ 2 = ‖c‖ ^ 2 * ∑ i, p i * ‖z i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, norm_smul, mul_pow]
    ring
  rw [weightedBlockL2Norm_def, h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c),
    ← weightedBlockL2Norm_def]

/-- Lower equivalence constant relating `weightedBlockL2Norm p z` to the product `sup` norm `‖z‖`.
-/
theorem mul_norm_le_weightedBlockL2Norm [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (z : ∀ i, E i) :
    Real.sqrt (Finset.univ.inf' Finset.univ_nonempty p) * ‖z‖ ≤ weightedBlockL2Norm p z := by
  set pMin := Finset.univ.inf' Finset.univ_nonempty p
  have hpMin : 0 < pMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp i
  rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z))
    (weightedBlockL2Norm_nonneg p z), mul_pow, Real.sq_sqrt hpMin.le,
    weightedBlockL2Norm_sq (fun i ↦ (hp i).le)]
  have hpi : ∃ i : ι, ‖z‖ = ‖z i‖ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := Finset.univ) Finset.univ_nonempty
      (fun j ↦ ‖z j‖₊)
    exact ⟨i, by rw [Pi.norm_def, hi, coe_nnNorm]⟩
  obtain ⟨i, hi⟩ := hpi
  calc pMin * ‖z‖ ^ 2 = pMin * ‖z i‖ ^ 2 := by rw [hi]
    _ ≤ p i * ‖z i‖ ^ 2 := mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i))
        (sq_nonneg _)
    _ ≤ ∑ j, p j * ‖z j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ p j * ‖z j‖ ^ 2)
          (fun j _ ↦ mul_nonneg (hp j).le (sq_nonneg _)) (Finset.mem_univ i)

/-- Upper equivalence constant relating `weightedBlockL2Norm p z` to the product `sup` norm `‖z‖`.
-/
theorem weightedBlockL2Norm_le_mul_norm {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (z : ∀ i, E i) :
    weightedBlockL2Norm p z ≤ Real.sqrt (∑ i, p i) * ‖z‖ := by
  rw [← sq_le_sq₀ (weightedBlockL2Norm_nonneg p z)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z)),
    weightedBlockL2Norm_sq hp, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ hp i),
    Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2) (hp i)

/-- **Diagonal Hilbert-product block contraction**: if `L ≥ 0` with `perronRoot L < 1` and `T`
satisfies the componentwise gain inequality on `Ω`, then `T` is a `lyapunovRate L`-contraction
in the diagonal weighted `L²` norm `weightedBlockL2Norm (lyapunovDiagWeight L)`. -/
theorem weightedBlockL2Norm_sub_le_of_blockGain [Nonempty ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.IsEntrywiseNonneg) (hρ : perronRoot L < 1)
    {Ω : Set (∀ i, E i)} {T : (∀ i, E i) → (∀ i, E i)}
    (hgain : ∀ z ∈ Ω, ∀ z' ∈ Ω, ∀ i, ‖T z i - T z' i‖ ≤ (L *ᵥ blockNormVec (z - z')) i)
    {z z' : ∀ i, E i} (hz : z ∈ Ω) (hz' : z' ∈ Ω) :
    weightedBlockL2Norm (lyapunovDiagWeight L) (T z - T z') ≤
      lyapunovRate L * weightedBlockL2Norm (lyapunovDiagWeight L) (z - z') := by
  have hp : ∀ i, 0 ≤ lyapunovDiagWeight L i := fun i ↦ (lyapunovDiagWeight_pos hL hρ i).le
  have hq : 0 ≤ lyapunovRate L := (lyapunovRate_mem_Ico hL hρ).1
  rw [← sq_le_sq₀ (weightedBlockL2Norm_nonneg _ _) (mul_nonneg hq (weightedBlockL2Norm_nonneg _ _)),
    mul_pow, weightedBlockL2Norm_sq hp, weightedBlockL2Norm_sq hp]
  set d := blockNormVec (z - z')
  have hsum_le : ∑ i, lyapunovDiagWeight L i * ‖(T z - T z') i‖ ^ 2 ≤
      (L *ᵥ d) ⬝ᵥ (Matrix.diagonal (lyapunovDiagWeight L) *ᵥ (L *ᵥ d)) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hgi : ‖(T z - T z') i‖ ≤ (L *ᵥ d) i := hgain z hz z' hz' i
    have hsq : ‖(T z - T z') i‖ ^ 2 ≤ (L *ᵥ d) i ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgi 2
    calc lyapunovDiagWeight L i * ‖(T z - T z') i‖ ^ 2
        ≤ lyapunovDiagWeight L i * (L *ᵥ d) i ^ 2 := mul_le_mul_of_nonneg_left hsq (hp i)
      _ = (L *ᵥ d) i * (lyapunovDiagWeight L i * (L *ᵥ d) i) := by ring
  have hquad_eq : d ⬝ᵥ (Matrix.diagonal (lyapunovDiagWeight L) *ᵥ d) =
      ∑ i, lyapunovDiagWeight L i * ‖(z - z') i‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [d]; ring
  exact hsum_le.trans ((dotProduct_lyapunovDiagWeight_le hL hρ d).trans_eq (by rw [hquad_eq]))

end WeightedL2

section WeightedL2Definite

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, NormedAddCommGroup (E i)]

/-- Definiteness of `weightedBlockL2Norm` on normed spaces when `p > 0`. -/
theorem weightedBlockL2Norm_eq_zero_iff {p : ι → ℝ} (hp : ∀ i, 0 < p i) (z : ∀ i, E i) :
    weightedBlockL2Norm p z = 0 ↔ z = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ weightedBlockL2Norm_zero p⟩
  have hsq := weightedBlockL2Norm_sq (fun i ↦ (hp i).le) z
  rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hsq
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hp i).le (sq_nonneg ‖z i‖)).mp hsq.symm
  ext i
  have hi := hall i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hp i).ne'))

end WeightedL2Definite

end DiagonalLyapunov

/-! ### 6. Collatz–Wielandt optimal diagonal block scaling -/

section CollatzWielandt

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Collatz–Wielandt upper quotient `c(w) := max_i ((L *ᵥ w) i / w i)` certifying the weighted
block maximum contraction factor of `L` with positive weight `w`. -/
noncomputable def collatzQuotient (L : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (L *ᵥ w) i / w i)

/-- Definitional expansion of `Matrix.collatzQuotient`. -/
theorem collatzQuotient_def (L : Matrix ι ι ℝ) (w : ι → ℝ) :
    collatzQuotient L w = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (L *ᵥ w) i / w i) := rfl

/-- Universal lower bound: for any nonnegative matrix `L` and strictly positive vector `w > 0`,
`perronRoot L ≤ collatzQuotient L w`. -/
theorem perronRoot_le_collatzQuotient {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) : perronRoot L ≤ collatzQuotient L w := by
  have hLw : L *ᵥ w ≤ collatzQuotient L w • w := fun i ↦
    (div_le_iff₀ (hw i)).mp
      (Finset.le_sup' (f := fun j ↦ (L *ᵥ w) j / w j) (Finset.mem_univ i))
  obtain ⟨r, hr0, hspec, v, hv0, hvne, hLv⟩ := exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hL i j)
  rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  exact le_of_smul_le_mulVec (fun i j ↦ hL i j) hw hLw hv0 hvne hLv.ge

/-- **Collatz–Wielandt infimum identity**: for every entrywise nonnegative matrix `L`,
`sInf {c | ∃ w > 0, c = collatzQuotient L w} = perronRoot L`. -/
theorem sInf_collatzQuotient_eq_perronRoot {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg) :
    sInf {c : ℝ | ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ c = collatzQuotient L w} = perronRoot L := by
  classical
  set S : Set ℝ := {c : ℝ | ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ c = collatzQuotient L w}
  have hne : S.Nonempty := ⟨collatzQuotient L (fun _ ↦ 1), fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
  have hlb : ∀ c ∈ S, perronRoot L ≤ c := by
    rintro c ⟨w, hw, rfl⟩
    exact perronRoot_le_collatzQuotient hL hw
  refine le_antisymm ?_ (le_csInf hne hlb)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set γ := perronRoot L + ε
  have hρ_lt : perronRoot L < γ := by linarith
  set w := perronWeight L γ
  have hw : ∀ i, 0 < w i := perronWeight_pos hL hρ_lt
  have hcw_le : collatzQuotient L w ≤ γ := by
    rw [collatzQuotient_def, Finset.sup'_le_iff]
    intro i _
    exact (div_le_iff₀ (hw i)).mpr (mulVec_perronWeight_lt hρ_lt i).le
  exact (csInf_le ⟨perronRoot L, hlb⟩ ⟨w, hw, rfl⟩).trans hcw_le

/-- **Irreducible attainment**: for every irreducible real matrix `L`, there exists a strictly
positive vector `w > 0` attaining `collatzQuotient L w = perronRoot L`. -/
theorem exists_pos_collatzQuotient_eq_perronRoot_of_isIrreducible {L : Matrix ι ι ℝ}
    (hL : L.IsIrreducible) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ collatzQuotient L w = perronRoot L := by
  obtain ⟨r, hr_pos, w, hw, hLw⟩ := hL.exists_mulVec_eq_smul
  have hr_eq : perronRoot L = r := perronRoot_eq_of_isIrreducible_mulVec hL hr_pos.le hw hLw
  refine ⟨w, hw, ?_⟩
  rw [hr_eq, collatzQuotient_def]
  have hconst (i : ι) : (L *ᵥ w) i / w i = r := by
    rw [congrFun hLw i, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ r (hw i).ne']
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hconst i).le) ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (hconst i₀).symm.le.trans
    (Finset.le_sup' (f := fun i ↦ (L *ᵥ w) i / w i) (Finset.mem_univ i₀))

end CollatzWielandt

/-! ### 7. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` small-gain and diagonal-Lyapunov witness: `L = [[1/2, 1/4], [1/4, 1/4]]` is
entrywise nonnegative with `perronRoot L < 1`, strictly positive Perron weight `perronWeight L 1`,
strictly positive diagonal Lyapunov weights `lyapunovDiagWeight L`, and contraction rate
`lyapunovRate L < 1`. -/
theorem exists_smallGain_lyapunov_witness_finTwo :
    ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
      L.IsEntrywiseNonneg ∧ perronRoot L < 1 ∧ (1 - L).IsNonsingularMMatrix ∧
        (∀ i, 0 < perronWeight L 1 i) ∧ (∀ i, 0 < lyapunovDiagWeight L i) ∧ lyapunovRate L < 1 := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 2 else 1 / 4
  have hL : L.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [L]
  have hLw : ∀ i : Fin 2, (L *ᵥ (fun _ ↦ (1 : ℝ))) i < 1 * (1 : ℝ) := fun i ↦ by
    fin_cases i <;> simp [L, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hρ : perronRoot L < 1 :=
    perronRoot_lt_of_exists_pos_mulVec_lt hL zero_lt_one (fun _ ↦ zero_lt_one) hLw
  have hM : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - L).IsNonsingularMMatrix :=
    (tfae_perronRoot_lt hL zero_lt_one).out 1 2 |>.mp hρ
  rw [one_smul] at hM
  exact ⟨L, hL, hρ, hM, perronWeight_pos hL hρ, lyapunovDiagWeight_pos hL hρ,
    (lyapunovRate_mem_Ico hL hρ).2⟩

/-- Sharpness witness for the `2 × 2` Z-matrix criterion: `C = [[1, -2], [-2, 1]]` is a symmetric
Z-matrix with strictly positive diagonal entries `C 0 0 > 0` and `C 1 1 > 0`, yet fails
`C.IsNonsingularMMatrix` (and `C.PosDef`) because `C.det = -3 < 0`. -/
theorem exists_isZMatrix_pos_diag_not_isNonsingularMMatrix_finTwo :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ,
      C.IsZMatrix ∧ C.IsHermitian ∧ 0 < C 0 0 ∧ 0 < C 1 1 ∧ C.det < 0 ∧
        ¬ C.IsNonsingularMMatrix ∧ ¬ C.PosDef := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -2
  have hZ : C.IsZMatrix := by rw [isZMatrix_iff]; intro i j hij; simp [C, hij]
  have hH : C.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hdet : C.det < 0 := by rw [Matrix.det_fin_two]; simp [C]; norm_num
  have hnotM : ¬ C.IsNonsingularMMatrix := fun hM ↦ by linarith [hM.det_pos]
  exact ⟨C, hZ, hH, by simp [C], by simp [C], hdet, hnotM, fun hP ↦
    hnotM ((isNonsingularMMatrix_finTwo_iff_posDef_of_isHermitian hZ hH).mpr hP)⟩

end Witnesses

end Matrix
