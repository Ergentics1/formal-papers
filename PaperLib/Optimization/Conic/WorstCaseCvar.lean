module

public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.Conic.SymmetricSDP
public import PaperLib.Probability.Moments.SecondMomentMatrix

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Worst-Case Conditional Value-at-Risk under Second-Order Moment Ambiguity

Variational theory of Conditional Value-at-Risk (`ProbabilityTheory.cvar`) and Worst-Case
Conditional Value-at-Risk (`ProbabilityTheory.wcCvar`) over second-order moment ambiguity sets
`ProbabilityTheory.momentAmbiguitySet` on finite-dimensional real Euclidean spaces:

1. **Second-order moment ambiguity sets and augmented moment matrices**:
   `ProbabilityTheory.momentAmbiguitySet`, nonemptiness via multivariate Gaussian laws
   (`ProbabilityTheory.nonempty_momentAmbiguitySet`), block augmented second-order moment matrix
   `ProbabilityTheory.augmentedMomentMatrix`, positive semidefiniteness and positive
   definiteness equivalences (`ProbabilityTheory.posSemidef_augmentedMomentMatrix_iff`,
   `ProbabilityTheory.posDef_augmentedMomentMatrix_iff`), and quadratic expectation trace
   identity (`ProbabilityTheory.integral_quadForm_eq_trace_augmentedMomentMatrix`).
2. **Variational CVaR, WC-CVaR, and fundamental properties**:
   `ProbabilityTheory.cvar`, `ProbabilityTheory.wcCvar`, integrability and uniform upper
   boundedness of quadratic positive-part expectations over moment ambiguity sets, monotonicity
   (`ProbabilityTheory.wcCvar_mono_of_ae_le`, `ProbabilityTheory.wcCvar_quadForm_mono`),
   translation invariance (`ProbabilityTheory.wcCvar_add_const`), and positive scaling
   (`ProbabilityTheory.wcCvar_const_mul`).
3. **Semidefinite programming (SDP) reformulation for quadratic losses**:
   weak duality (`ProbabilityTheory.wcCvar_quadForm_le_sdp`) and Slater strong duality
   (`ProbabilityTheory.wcCvar_quadForm_eq_sdp`) via symmetric SDP duality and discrete moment
   realization.
4. **Inverse-covariance quadratic form and two-radius extremal law**:
   explicit construction of an extremal discrete probability measure
   (`ProbabilityTheory.exists_twoRadius_extremal_measure`) and exact worst-case CVaR evaluation
   `|\iota| / \varepsilon` (`ProbabilityTheory.wcCvar_inv_cov_quadForm_eq`).

## Main declarations

- `ProbabilityTheory.momentAmbiguitySet`, `ProbabilityTheory.momentAmbiguitySet_def`,
  `ProbabilityTheory.mem_momentAmbiguitySet_iff`, `ProbabilityTheory.nonempty_momentAmbiguitySet`
- `ProbabilityTheory.augmentedMomentMatrix`, `ProbabilityTheory.augmentedMomentMatrix_def`,
  `ProbabilityTheory.isSymm_augmentedMomentMatrix`,
  `ProbabilityTheory.posSemidef_augmentedMomentMatrix_iff`,
  `ProbabilityTheory.posDef_augmentedMomentMatrix_iff`,
  `ProbabilityTheory.integral_quadForm_eq_trace_augmentedMomentMatrix`
- `ProbabilityTheory.cvar`, `ProbabilityTheory.cvar_def`, `ProbabilityTheory.wcCvar`,
  `ProbabilityTheory.wcCvar_def`, `ProbabilityTheory.integrable_quadForm_of_mem_momentAmbiguitySet`,
  `ProbabilityTheory.bddAbove_integral_posPart_quadForm_momentAmbiguitySet`
- `ProbabilityTheory.wcCvar_mono_of_ae_le`, `ProbabilityTheory.wcCvar_add_const`,
  `ProbabilityTheory.wcCvar_const_mul`, `ProbabilityTheory.wcCvar_quadForm_mono`
- `ProbabilityTheory.wcCvar_quadForm_le_sdp`, `ProbabilityTheory.wcCvar_quadForm_eq_sdp`
- `ProbabilityTheory.exists_twoRadius_extremal_measure`,
  `ProbabilityTheory.wcCvar_inv_cov_quadForm_eq`
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace ProbabilityTheory

/-! ### Second-Order Moment Ambiguity Sets and Augmented Moment Matrices -/

section MomentAmbiguity

variable {ι : Type*}

/-- The second-order moment ambiguity set `𝒫(μ, S)` of Borel probability measures on
`EuclideanSpace ℝ ι` having finite second moments, mean `μ`, and covariance matrix `S`. -/
@[expose] def momentAmbiguitySet [Fintype ι] (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Set (Measure (EuclideanSpace ℝ ι)) :=
  {P : Measure (EuclideanSpace ℝ ι) |
    IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ x, x ∂P) = μ ∧ TauCeti.covMatrix P = S}

/-- Definitional expansion of `ProbabilityTheory.momentAmbiguitySet`. -/
theorem momentAmbiguitySet_def [Fintype ι] (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    momentAmbiguitySet μ S =
      {P : Measure (EuclideanSpace ℝ ι) |
        IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ x, x ∂P) = μ ∧ TauCeti.covMatrix P = S} := rfl

/-- Membership characterization for `ProbabilityTheory.momentAmbiguitySet`. -/
@[simp, grind =]
theorem mem_momentAmbiguitySet_iff [Fintype ι] {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    {P : Measure (EuclideanSpace ℝ ι)} :
    P ∈ momentAmbiguitySet μ S ↔
      IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ x, x ∂P) = μ ∧ TauCeti.covMatrix P = S := Iff.rfl

/-- Whenever `S` is positive semidefinite, the second-order moment ambiguity set
`momentAmbiguitySet μ S` is nonempty, witnessed by `multivariateGaussian μ S`. -/
theorem nonempty_momentAmbiguitySet [Fintype ι] {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) : (momentAmbiguitySet μ S).Nonempty := by
  classical
  refine ⟨multivariateGaussian μ S, inferInstance, IsGaussian.memLp_two_id, ?_,
    TauCeti.Probability.covMatrix_multivariateGaussian μ hS⟩
  ext i
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (IsGaussian.memLp_two_id (μ := multivariateGaussian μ S).integrable one_le_two)).symm
  simpa only [EuclideanSpace.coe_proj, id_eq,
    TauCeti.Probability.integral_eval_multivariateGaussian] using hproj

/-- The augmented second-order moment matrix
`Ω(μ, S) = [[S + μ μᵀ, μ], [μᵀ, 1]]` in `Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ`. -/
@[expose] def augmentedMomentMatrix (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (S + Matrix.vecMulVec μ.ofLp μ.ofLp)
    (Matrix.replicateCol Unit μ.ofLp) (Matrix.replicateRow Unit μ.ofLp) 1

/-- Definitional expansion of `ProbabilityTheory.augmentedMomentMatrix`. -/
theorem augmentedMomentMatrix_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    augmentedMomentMatrix μ S =
      Matrix.fromBlocks (S + Matrix.vecMulVec μ.ofLp μ.ofLp)
        (Matrix.replicateCol Unit μ.ofLp) (Matrix.replicateRow Unit μ.ofLp) 1 :=
  rfl

private lemma replicateCol_mul_replicateRow_eq_vecMulVec (v : ι → ℝ) :
    Matrix.replicateCol Unit v * Matrix.replicateRow Unit v = Matrix.vecMulVec v v := by
  ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

private lemma neg_augmentedMomentMatrix_eq (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    -augmentedMomentMatrix μ S =
      Matrix.fromBlocks (-(S + Matrix.vecMulVec μ.ofLp μ.ofLp))
        (-Matrix.replicateCol Unit μ.ofLp) (-Matrix.replicateCol Unit μ.ofLp)ᵀ (-1) := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [augmentedMomentMatrix_def]

/-- Symmetry of `augmentedMomentMatrix μ S` whenever `S` is symmetric. -/
theorem isSymm_augmentedMomentMatrix {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) : (augmentedMomentMatrix μ S).IsSymm := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;>
    simp [augmentedMomentMatrix_def, hS.apply, Matrix.vecMulVec_apply, mul_comm]

/-- Positive semidefiniteness of `augmentedMomentMatrix μ S` is equivalent to positive
semidefiniteness of `S`. -/
theorem posSemidef_augmentedMomentMatrix_iff [Finite ι] (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    (augmentedMomentMatrix μ S).PosSemidef ↔ S.PosSemidef := by
  have hle : (augmentedMomentMatrix μ S).PosSemidef ↔ -augmentedMomentMatrix μ S ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, neg_neg]
  have hSle : S.PosSemidef ↔ -S ≤ 0 := by rw [Matrix.le_iff, zero_sub, neg_neg]
  rw [hle, hSle, neg_augmentedMomentMatrix_eq,
    Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ _ _ Matrix.PosDef.one]
  have hschur : -(S + Matrix.vecMulVec μ.ofLp μ.ofLp) +
      (-Matrix.replicateCol Unit μ.ofLp) * (1 : Matrix Unit Unit ℝ)⁻¹ *
        (-Matrix.replicateCol Unit μ.ofLp)ᵀ = -S := by
    rw [inv_one, Matrix.mul_one, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg,
      Matrix.transpose_replicateCol, replicateCol_mul_replicateRow_eq_vecMulVec]
    abel
  rw [hschur]

/-- Positive definiteness of `augmentedMomentMatrix μ S` is equivalent to positive definiteness of
`S`. -/
theorem posDef_augmentedMomentMatrix_iff [Finite ι] (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    (augmentedMomentMatrix μ S).PosDef ↔ S.PosDef := by
  have hpos : (augmentedMomentMatrix μ S).PosDef ↔ (-(-augmentedMomentMatrix μ S)).PosDef := by
    rw [neg_neg]
  rw [hpos, neg_augmentedMomentMatrix_eq,
    Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ Matrix.PosDef.one]
  have hschur : -(-(S + Matrix.vecMulVec μ.ofLp μ.ofLp) +
      (-Matrix.replicateCol Unit μ.ofLp) * (1 : Matrix Unit Unit ℝ)⁻¹ *
        (-Matrix.replicateCol Unit μ.ofLp)ᵀ) = S := by
    rw [inv_one, Matrix.mul_one, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg,
      Matrix.transpose_replicateCol, replicateCol_mul_replicateRow_eq_vecMulVec]
    abel
  rw [hschur]

private lemma memLp_coord_id [Fintype ι] {P : Measure (EuclideanSpace ℝ ι)}
    (hP : MemLp id 2 P) (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 P := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hP

private lemma integrable_coord_id [Fintype ι] {P : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure P] (hP : MemLp id 2 P) (i : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x i) P :=
  (memLp_coord_id hP i).integrable one_le_two

private lemma integrable_coord_mul_id [Fintype ι] {P : Measure (EuclideanSpace ℝ ι)}
    (hP : MemLp id 2 P) (i j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x i * x j) P :=
  (memLp_coord_id hP i).integrable_mul (memLp_coord_id hP j)

private lemma integral_coord_eq_of_mem [Fintype ι] {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ momentAmbiguitySet μ S) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i ∂P = μ i := by
  obtain ⟨_, hmem, hmean, -⟩ := hP
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (hmem.integrable one_le_two)).symm
  simp only [EuclideanSpace.coe_proj, id_eq, hmean] at hproj
  exact hproj.symm

private lemma integral_coord_mul_eq_of_mem [Fintype ι] {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ momentAmbiguitySet μ S)
    (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i * x j ∂P = (S + Matrix.vecMulVec μ.ofLp μ.ofLp) i j := by
  obtain ⟨hprob, hmem, hmean, hcov⟩ := hP
  have hsec := secondMomentMatrix_eq_covMatrix_add_outer (μ := P) (X := id) hmem
  have hmean' : (∫ ω : EuclideanSpace ℝ ι, id ω ∂P) = μ := hmean
  rw [Measure.map_id, hmean', hcov] at hsec
  simpa only [secondMomentMatrix_apply, id_eq] using congrFun (congrFun hsec i) j

private lemma integrable_augBasisProd [Fintype ι] {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (a b : ι ⊕ Unit) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) a *
        Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) b) P := by
  cases a with
  | inl i => cases b with
    | inl j => exact integrable_coord_mul_id hP i j
    | inr u => simpa using integrable_coord_id hP i
  | inr u => cases b with
    | inl j => simpa using integrable_coord_id hP j
    | inr v => simp

private lemma integral_augBasisProd_eq [Fintype ι] {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ momentAmbiguitySet μ S) (a b : ι ⊕ Unit) :
    ∫ x : EuclideanSpace ℝ ι,
      Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) a *
        Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) b ∂P =
      augmentedMomentMatrix μ S a b := by
  have hprob := hP.1
  cases a with
  | inl i => cases b with
    | inl j => simpa [augmentedMomentMatrix_def] using integral_coord_mul_eq_of_mem hP i j
    | inr u => simpa [augmentedMomentMatrix_def] using integral_coord_eq_of_mem hP i
  | inr u => cases b with
    | inl j => simpa [augmentedMomentMatrix_def] using integral_coord_eq_of_mem hP j
    | inr v => simp [augmentedMomentMatrix_def]

private lemma mem_momentAmbiguitySet_of_augMom [Fintype ι] {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)}
    (hprob : IsProbabilityMeasure P) (hmem : MemLp id 2 P)
    (hmom : ∀ a b : ι ⊕ Unit,
      ∫ x : EuclideanSpace ℝ ι,
        Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) a *
          Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) b ∂P =
        augmentedMomentMatrix μ S a b) :
    P ∈ momentAmbiguitySet μ S := by
  refine ⟨hprob, hmem, ?_, ?_⟩
  · ext i
    have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (hmem.integrable one_le_two)).symm
    have hi := hmom (Sum.inl i) (Sum.inr ())
    simp only [Sum.elim_inl, Sum.elim_inr, mul_one, augmentedMomentMatrix_def,
      Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply] at hi
    simpa only [EuclideanSpace.coe_proj, id_eq] using hproj.trans hi
  · ext i j
    rw [TauCeti.covMatrix_apply, covariance_eq_sub (memLp_coord_id hmem i) (memLp_coord_id hmem j)]
    have hij := hmom (Sum.inl i) (Sum.inl j)
    have hi := hmom (Sum.inl i) (Sum.inr ()); have hj := hmom (Sum.inl j) (Sum.inr ())
    simp only [Sum.elim_inl, Sum.elim_inr, mul_one, augmentedMomentMatrix_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
      Matrix.vecMulVec_apply, Matrix.replicateCol_apply] at hij hi hj
    change (∫ x : EuclideanSpace ℝ ι, x.ofLp i * x.ofLp j ∂P) -
      (∫ x : EuclideanSpace ℝ ι, x.ofLp i ∂P) * (∫ x : EuclideanSpace ℝ ι, x.ofLp j ∂P) = S i j
    rw [hij, hi, hj]; ring

/-- For every measure `P ∈ momentAmbiguitySet μ S` and every matrix
`M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ`, the expected augmented quadratic form
`∫ x, (x, 1)ᵀ M (x, 1) ∂P` equals `Tr(Ω(μ, S) M)`. -/
theorem integral_quadForm_eq_trace_augmentedMomentMatrix [Fintype ι]
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)}
    (hP : P ∈ momentAmbiguitySet μ S) (M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :
    ∫ x : EuclideanSpace ℝ ι,
      (Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ))) ⬝ᵥ
        M *ᵥ (Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ))) ∂P =
      (augmentedMomentMatrix μ S * M).trace := by
  have hprob := hP.1; have hmem := hP.2.1
  let xbar : EuclideanSpace ℝ ι → ι ⊕ Unit → ℝ := fun x ↦ Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ))
  have hint (p : (ι ⊕ Unit) × (ι ⊕ Unit)) :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ M p.1 p.2 * (xbar x p.1 * xbar x p.2)) P :=
    (integrable_augBasisProd hmem p.1 p.2).const_mul _
  have hpt (x : EuclideanSpace ℝ ι) : xbar x ⬝ᵥ M *ᵥ xbar x =
      ∑ p : (ι ⊕ Unit) × (ι ⊕ Unit), M p.1 p.2 * (xbar x p.1 * xbar x p.2) := by
    simp only [Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  change ∫ x, xbar x ⬝ᵥ M *ᵥ xbar x ∂P = (augmentedMomentMatrix μ S * M).trace
  simp_rw [hpt]; rw [integral_finsetSum _ fun p _ ↦ hint p]; simp only [integral_const_mul]
  dsimp only [xbar]
  simp only [integral_augBasisProd_eq hP, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hsym : augmentedMomentMatrix μ S b a = augmentedMomentMatrix μ S a b := by
    rw [← integral_augBasisProd_eq hP b a, ← integral_augBasisProd_eq hP a b]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hsym, mul_comm]

end MomentAmbiguity

/-! ### Variational CVaR, WC-CVaR, and Fundamental Properties -/

section WcCvarProperties

/-- Conditional Value-at-Risk at tail level `ε > 0` of a real-valued loss function `L` under a
probability measure `P`, defined via the Rockafellar–Uryasev variational formula. -/
@[expose] def cvar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ) (L : Ω → ℝ) : ℝ :=
  sInf (Set.range fun β : ℝ ↦ β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P)

/-- Definitional expansion of `ProbabilityTheory.cvar`. -/
theorem cvar_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ) (L : Ω → ℝ) :
    cvar P ε L = sInf (Set.range fun β : ℝ ↦ β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P) := rfl

/-- Worst-Case Conditional Value-at-Risk at tail level `ε > 0` of a real-valued loss function `L`
over a family of probability measures `ℱ`, defined as `sup_{P ∈ ℱ} cvar P ε L`. -/
@[expose] def wcCvar {Ω : Type*} [MeasurableSpace Ω] (ℱ : Set (Measure Ω)) (ε : ℝ) (L : Ω → ℝ) :
    ℝ :=
  sSup ((fun P : Measure Ω ↦ cvar P ε L) '' ℱ)

/-- Definitional expansion of `ProbabilityTheory.wcCvar`. -/
theorem wcCvar_def {Ω : Type*} [MeasurableSpace Ω] (ℱ : Set (Measure Ω)) (ε : ℝ) (L : Ω → ℝ) :
    wcCvar ℱ ε L = sSup ((fun P : Measure Ω ↦ cvar P ε L) '' ℱ) := rfl

private lemma integrable_posPart_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Integrable L P) (β : ℝ) :
    Integrable (fun ω ↦ max (L ω - β) 0) P :=
  (hL.sub (integrable_const β)).sup (integrable_const 0)

private lemma bddBelow_cvarRange {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {L : Ω → ℝ}
    (hL : Integrable L P) :
    BddBelow (Set.range fun β : ℝ ↦ β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P) := by
  refine ⟨∫ ω, L ω ∂P, ?_⟩; rintro _ ⟨β, rfl⟩
  have hnonneg : 0 ≤ ∫ ω, max (L ω - β) 0 ∂P := integral_nonneg fun _ ↦ le_max_right _ _
  have hsub_le : (∫ ω, L ω ∂P) - β ≤ ∫ ω, max (L ω - β) 0 ∂P := by
    rw [← show ∫ ω, (L ω - β) ∂P = (∫ ω, L ω ∂P) - β by
      rw [integral_sub hL (integrable_const β), integral_const, probReal_univ, one_smul]]
    exact integral_mono (hL.sub (integrable_const β)) (integrable_posPart_sub_const hL β)
      fun _ ↦ le_max_left _ _
  have hεinv_ge_one : 1 ≤ ε⁻¹ := (one_le_inv₀ hε₀).mpr hε₁
  have hεinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε₀
  by_cases hsign : 0 ≤ (∫ ω, L ω ∂P) - β
  · have hmul : (∫ ω, L ω ∂P) - β ≤ ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P :=
      (one_mul _).symm.trans_le (mul_le_mul hεinv_ge_one hsub_le hsign hεinv_pos.le)
    linarith
  · push Not at hsign; linarith [mul_nonneg hεinv_pos.le hnonneg]

private lemma cvar_le_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {L : Ω → ℝ}
    (hL : Integrable L P) (β : ℝ) :
    cvar P ε L ≤ β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P :=
  csInf_le (bddBelow_cvarRange hε₀ hε₁ hL) ⟨β, rfl⟩

private lemma bddAbove_cvar_image {Ω : Type*} [MeasurableSpace Ω] {ℱ : Set (Measure Ω)}
    (hprob : ∀ P ∈ ℱ, IsProbabilityMeasure P) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    {L : Ω → ℝ} (hL : ∀ P ∈ ℱ, Integrable L P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, max (L ω - 0) 0 ∂P) '' ℱ)) :
    BddAbove ((fun P : Measure Ω ↦ cvar P ε L) '' ℱ) := by
  obtain ⟨M, hM⟩ := hbdd; refine ⟨ε⁻¹ * M, ?_⟩; rintro _ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure P := hprob P hP
  have hle := cvar_le_eval hε₀ hε₁ (hL P hP) 0; rw [zero_add] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (hM ⟨P, hP, rfl⟩) (inv_nonneg.mpr hε₀.le))

private lemma cvar_mono_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {L₁ L₂ : Ω → ℝ}
    (hle : L₁ ≤ᵐ[P] L₂) (hL₁ : Integrable L₁ P) (hL₂ : Integrable L₂ P) :
    cvar P ε L₁ ≤ cvar P ε L₂ := by
  rw [cvar_def, cvar_def]; refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨β, rfl⟩
  refine (cvar_le_eval hε₀ hε₁ hL₁ β).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε₀.le)) β)
  refine integral_mono_ae (integrable_posPart_sub_const hL₁ β)
    (integrable_posPart_sub_const hL₂ β) ?_
  filter_upwards [hle] with ω hω; exact max_le_max_right 0 (sub_le_sub_right hω β)

private lemma cvar_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {L : Ω → ℝ}
    (hL : Integrable L P) (c : ℝ) :
    cvar P ε (fun ω ↦ L ω + c) = cvar P ε L + c := by
  have hLc : Integrable (fun ω ↦ L ω + c) P := hL.add (integrable_const c)
  have hshift (β : ℝ) : ∫ ω, max ((L ω + c) - β) 0 ∂P = ∫ ω, max (L ω - (β - c)) 0 ∂P :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by ring_nf)
  rw [cvar_def, cvar_def]
  apply le_antisymm
  · rw [← sub_le_iff_le_add]; refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨β, rfl⟩
    have hle := cvar_le_eval hε₀ hε₁ hLc (β + c)
    rw [cvar_def, hshift, add_sub_cancel_right] at hle; linarith
  · refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨β, rfl⟩
    have hle := cvar_le_eval hε₀ hε₁ hL (β - c)
    rw [cvar_def] at hle; dsimp only; rw [hshift β]; linarith

private lemma cvar_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {L : Ω → ℝ}
    (hL : Integrable L P) {a : ℝ} (ha : 0 < a) :
    cvar P ε (fun ω ↦ a * L ω) = a * cvar P ε L := by
  have hpt_int (β : ℝ) : ∫ ω, max (a * L ω - β) 0 ∂P = a * ∫ ω, max (L ω - β / a) 0 ∂P := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [mul_max_of_nonneg _ _ ha.le, mul_sub, mul_div_cancel₀ _ ha.ne', mul_zero]
  have hLa : Integrable (fun ω ↦ a * L ω) P := hL.const_mul a
  rw [cvar_def, cvar_def]
  apply le_antisymm
  · rw [← div_le_iff₀' ha]; refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨β, rfl⟩
    have hle := cvar_le_eval hε₀ hε₁ hLa (a * β)
    rw [cvar_def, hpt_int (a * β), mul_div_cancel_left₀ _ ha.ne'] at hle
    rw [div_le_iff₀' ha]; linarith
  · refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨β, rfl⟩
    have hle := cvar_le_eval hε₀ hε₁ hL (β / a)
    rw [cvar_def] at hle; dsimp only; rw [hpt_int β]
    have heq : β + ε⁻¹ * (a * ∫ ω, max (L ω - β / a) 0 ∂P) =
        a * ((β / a) + ε⁻¹ * ∫ ω, max (L ω - β / a) 0 ∂P) := by
      rw [mul_add, mul_div_cancel₀ β ha.ne']; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hle ha.le

/-- Monotonicity of `wcCvar` with respect to almost-everywhere loss domination across `ℱ`. -/
theorem wcCvar_mono_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {ℱ : Set (Measure Ω)}
    (hℱ : ℱ.Nonempty) (hprob : ∀ P ∈ ℱ, IsProbabilityMeasure P)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {L₁ L₂ : Ω → ℝ}
    (hle : ∀ P ∈ ℱ, L₁ ≤ᵐ[P] L₂)
    (hL₁ : ∀ P ∈ ℱ, Integrable L₁ P) (hL₂ : ∀ P ∈ ℱ, Integrable L₂ P)
    (hbdd₂ : ∀ β : ℝ, BddAbove ((fun P : Measure Ω ↦ ∫ ω, max (L₂ ω - β) 0 ∂P) '' ℱ)) :
    wcCvar ℱ ε L₁ ≤ wcCvar ℱ ε L₂ := by
  have hbdd_cvar₂ := bddAbove_cvar_image hprob hε₀ hε₁ hL₂ (hbdd₂ 0)
  rw [wcCvar_def, wcCvar_def]; refine csSup_le (hℱ.image _) ?_; rintro _ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure P := hprob P hP
  exact (cvar_mono_of_ae_le hε₀ hε₁ (hle P hP) (hL₁ P hP) (hL₂ P hP)).trans
    (le_csSup hbdd_cvar₂ ⟨P, hP, rfl⟩)

/-- Translation equivariance of `wcCvar` under additive constants:
`wcCvar ℱ ε (L + c) = wcCvar ℱ ε L + c`. -/
theorem wcCvar_add_const {Ω : Type*} [MeasurableSpace Ω] {ℱ : Set (Measure Ω)}
    (hℱ : ℱ.Nonempty) (hprob : ∀ P ∈ ℱ, IsProbabilityMeasure P)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {L : Ω → ℝ}
    (hL : ∀ P ∈ ℱ, Integrable L P)
    (hbdd : ∀ β : ℝ, BddAbove ((fun P : Measure Ω ↦ ∫ ω, max (L ω - β) 0 ∂P) '' ℱ))
    (c : ℝ) :
    wcCvar ℱ ε (fun ω ↦ L ω + c) = wcCvar ℱ ε L + c := by
  have hpt (P : Measure Ω) (hP : P ∈ ℱ) : cvar P ε (fun ω ↦ L ω + c) = cvar P ε L + c := by
    have := hprob P hP; exact cvar_add_const hε₀ hε₁ (hL P hP) c
  have hbdd_cvar := bddAbove_cvar_image hprob hε₀ hε₁ hL (hbdd 0)
  have hbdd_cvar_c : BddAbove ((fun P : Measure Ω ↦ cvar P ε (fun ω ↦ L ω + c)) '' ℱ) := by
    obtain ⟨M, hM⟩ := hbdd_cvar
    exact ⟨M + c, by
      rintro _ ⟨P, hP, rfl⟩; dsimp only; rw [hpt P hP]; linarith [hM ⟨P, hP, rfl⟩]⟩
  rw [wcCvar_def, wcCvar_def]
  apply le_antisymm
  · refine csSup_le (hℱ.image _) ?_; rintro _ ⟨P, hP, rfl⟩
    dsimp only; rw [hpt P hP]; linarith [le_csSup hbdd_cvar ⟨P, hP, rfl⟩]
  · rw [← le_sub_iff_add_le]; refine csSup_le (hℱ.image _) ?_; rintro _ ⟨P, hP, rfl⟩
    dsimp only; rw [le_sub_iff_add_le, ← hpt P hP]; exact le_csSup hbdd_cvar_c ⟨P, hP, rfl⟩

/-- Positive homogeneity of `wcCvar` under positive scalar multiplication:
`wcCvar ℱ ε (a * L) = a * wcCvar ℱ ε L` for `a > 0`. -/
theorem wcCvar_const_mul {Ω : Type*} [MeasurableSpace Ω] {ℱ : Set (Measure Ω)}
    (hℱ : ℱ.Nonempty) (hprob : ∀ P ∈ ℱ, IsProbabilityMeasure P)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {L : Ω → ℝ}
    (hL : ∀ P ∈ ℱ, Integrable L P)
    (hbdd : ∀ β : ℝ, BddAbove ((fun P : Measure Ω ↦ ∫ ω, max (L ω - β) 0 ∂P) '' ℱ))
    {a : ℝ} (ha : 0 < a) :
    wcCvar ℱ ε (fun ω ↦ a * L ω) = a * wcCvar ℱ ε L := by
  have hpt (P : Measure Ω) (hP : P ∈ ℱ) : cvar P ε (fun ω ↦ a * L ω) = a * cvar P ε L := by
    have := hprob P hP; exact cvar_const_mul hε₀ hε₁ (hL P hP) ha
  have hbdd_cvar := bddAbove_cvar_image hprob hε₀ hε₁ hL (hbdd 0)
  have hbdd_cvar_a : BddAbove ((fun P : Measure Ω ↦ cvar P ε (fun ω ↦ a * L ω)) '' ℱ) := by
    obtain ⟨M, hM⟩ := hbdd_cvar
    exact ⟨a * M, by
      rintro _ ⟨P, hP, rfl⟩; dsimp only; rw [hpt P hP]
      exact mul_le_mul_of_nonneg_left (hM ⟨P, hP, rfl⟩) ha.le⟩
  rw [wcCvar_def, wcCvar_def]
  apply le_antisymm
  · refine csSup_le (hℱ.image _) ?_; rintro _ ⟨P, hP, rfl⟩
    dsimp only; rw [hpt P hP]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd_cvar ⟨P, hP, rfl⟩) ha.le
  · rw [← le_div_iff₀' ha]; refine csSup_le (hℱ.image _) ?_; rintro _ ⟨P, hP, rfl⟩
    dsimp only; rw [le_div_iff₀' ha, ← hpt P hP]; exact le_csSup hbdd_cvar_a ⟨P, hP, rfl⟩

private lemma quadForm_le_sum_abs_mul_sum_sq {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (z : n → ℝ) : z ⬝ᵥ M *ᵥ z ≤ (∑ p : n × n, |M p.1 p.2|) * (∑ a : n, z a ^ 2) := by
  have hexp : z ⬝ᵥ M *ᵥ z = ∑ p : n × n, M p.1 p.2 * (z p.1 * z p.2) := by
    simp only [Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hexp, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have h1 : z p.1 * z p.2 ≤ (z p.1 ^ 2 + z p.2 ^ 2) / 2 := by nlinarith [sq_nonneg (z p.1 - z p.2)]
  have h2 : -(z p.1 * z p.2) ≤ (z p.1 ^ 2 + z p.2 ^ 2) / 2 := by
    nlinarith [sq_nonneg (z p.1 + z p.2)]
  have ha1 : z p.1 ^ 2 ≤ ∑ a : n, z a ^ 2 :=
    Finset.single_le_sum (fun a _ ↦ sq_nonneg (z a)) (Finset.mem_univ p.1)
  have ha2 : z p.2 ^ 2 ≤ ∑ a : n, z a ^ 2 :=
    Finset.single_le_sum (fun a _ ↦ sq_nonneg (z a)) (Finset.mem_univ p.2)
  have habs : |z p.1 * z p.2| ≤ ∑ a : n, z a ^ 2 := by rw [abs_le]; constructor <;> linarith
  calc M p.1 p.2 * (z p.1 * z p.2) ≤ |M p.1 p.2 * (z p.1 * z p.2)| := le_abs_self _
    _ = |M p.1 p.2| * |z p.1 * z p.2| := abs_mul _ _
    _ ≤ |M p.1 p.2| * (∑ a : n, z a ^ 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)

private lemma integrable_quadForm_of_memLp_id {ι : Type*} [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hmem : MemLp id 2 P)
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (ρ : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ) P := by
  have hquad : Integrable (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ A *ᵥ x.ofLp) P := by
    have hpt : (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ A *ᵥ x.ofLp) =
        fun x ↦ ∑ p : ι × ι, A p.1 p.2 * (x p.1 * x p.2) := by
      ext x; simp only [Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    exact integrable_finsetSum _ fun p _ ↦ (integrable_coord_mul_id hmem p.1 p.2).const_mul _
  have hlin : Integrable (fun x : EuclideanSpace ℝ ι ↦ 2 * (θ ⬝ᵥ x.ofLp)) P := by
    have hpt : (fun x : EuclideanSpace ℝ ι ↦ 2 * (θ ⬝ᵥ x.ofLp)) =
        fun x ↦ ∑ i : ι, (2 * θ i) * x i := by
      ext x; simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpt]; exact integrable_finsetSum _ fun i _ ↦ (integrable_coord_id hmem i).const_mul _
  exact (hquad.add hlin).add (integrable_const ρ)

/-- Every quadratic loss function `x ↦ xᵀ A x + 2 θᵀ x + ρ` is integrable with respect to
every measure `P ∈ momentAmbiguitySet μ S`. -/
theorem integrable_quadForm_of_mem_momentAmbiguitySet {ι : Type*} [Fintype ι]
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)}
    (hP : P ∈ momentAmbiguitySet μ S) (A : Matrix ι ι ℝ) (θ : ι → ℝ) (ρ : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ) P := by
  have := hP.1; exact integrable_quadForm_of_memLp_id hP.2.1 A θ ρ

/-- The family of positive-part expectations `{∫ max(xᵀ A x + 2 θᵀ x + ρ - β, 0) dP : P ∈ 𝒫(μ, S)}`
is bounded above for every `β ∈ ℝ`. -/
theorem bddAbove_integral_posPart_quadForm_momentAmbiguitySet {ι : Type*} [Fintype ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (θ : ι → ℝ)
    (ρ β : ℝ) :
    BddAbove ((fun P : Measure (EuclideanSpace ℝ ι) ↦
      ∫ x, max (x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ - β) 0 ∂P) ''
      momentAmbiguitySet μ S) := by
  let CA : ℝ := ∑ p : ι × ι, |A p.1 p.2|
  let Cθ : ℝ := ∑ i : ι, |θ i|
  let C₁ : ℝ := CA + Cθ
  let C₀ : ℝ := Cθ + |ρ - β|
  refine ⟨C₁ * (S + Matrix.vecMulVec μ.ofLp μ.ofLp).trace + C₀, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have hprob := hP.1; have hmem := hP.2.1
  have hint_pos := integrable_posPart_sub_const
    (integrable_quadForm_of_mem_momentAmbiguitySet hP A θ ρ) β
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, x i ^ 2) P := by
    simp_rw [sq]; exact integrable_finsetSum _ fun i _ ↦ integrable_coord_mul_id hmem i i
  have hpt_le (x : EuclideanSpace ℝ ι) :
      max (x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ - β) 0 ≤
        C₁ * (∑ i : ι, x i ^ 2) + C₀ := by
    have hcoord_sq (i : ι) : x i ^ 2 ≤ ∑ j : ι, x j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    have hquad_le : x.ofLp ⬝ᵥ A *ᵥ x.ofLp ≤ CA * (∑ i : ι, x i ^ 2) :=
      quadForm_le_sum_abs_mul_sum_sq A x.ofLp
    have hlin_le : 2 * (θ ⬝ᵥ x.ofLp) ≤ Cθ * (∑ i : ι, x i ^ 2) + Cθ := by
      have hexp : 2 * (θ ⬝ᵥ x.ofLp) = ∑ i : ι, θ i * (2 * x i) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp]
      change ∑ i : ι, θ i * (2 * x i) ≤ (∑ i : ι, |θ i|) * (∑ j : ι, x j ^ 2) + ∑ i : ι, |θ i|
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h2x : |2 * x i| ≤ (∑ j : ι, x j ^ 2) + 1 := by
        have h1 : 2 * x i ≤ x i ^ 2 + 1 := by nlinarith [sq_nonneg (x i - 1)]
        have h2 : -(2 * x i) ≤ x i ^ 2 + 1 := by nlinarith [sq_nonneg (x i + 1)]
        have h3 := hcoord_sq i; rw [abs_le]; constructor <;> linarith
      calc θ i * (2 * x i) ≤ |θ i * (2 * x i)| := le_abs_self _
        _ = |θ i| * |2 * x i| := abs_mul _ _
        _ ≤ |θ i| * ((∑ j : ι, x j ^ 2) + 1) := mul_le_mul_of_nonneg_left h2x (abs_nonneg _)
        _ = |θ i| * (∑ j : ι, x j ^ 2) + |θ i| := by ring
    have hnonneg_rhs : 0 ≤ C₁ * (∑ i : ι, x i ^ 2) + C₀ := by
      have hC1 : 0 ≤ C₁ := add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hC0 : 0 ≤ C₀ := add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
      have hq : 0 ≤ ∑ i : ι, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
      positivity
    refine max_le ?_ hnonneg_rhs
    have hrb : ρ - β ≤ |ρ - β| := le_abs_self _
    dsimp only [C₁, C₀]; linarith
  have hmono := integral_mono hint_pos ((hint_sq.const_mul C₁).add (integrable_const C₀)) hpt_le
  have hint_sq_eq : ∫ x : EuclideanSpace ℝ ι, (∑ i : ι, x i ^ 2) ∂P =
      (S + Matrix.vecMulVec μ.ofLp μ.ofLp).trace := by
    simp_rw [sq]; rw [integral_finsetSum _ fun i _ ↦ integrable_coord_mul_id hmem i i]
    simp_rw [integral_coord_mul_eq_of_mem hP]; rfl
  dsimp only; simp only [Pi.add_apply] at hmono
  rw [integral_add (hint_sq.const_mul C₁) (integrable_const C₀), integral_const_mul,
    integral_const, probReal_univ, one_smul, hint_sq_eq] at hmono
  exact hmono

/-- Monotonicity of `wcCvar` over `momentAmbiguitySet μ S` for pointwise ordered quadratic loss
functions, requiring no external integrability or tail-boundedness hypotheses. -/
theorem wcCvar_quadForm_mono {ι : Type*} [Fintype ι] {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    {A₁ A₂ : Matrix ι ι ℝ} {θ₁ θ₂ : ι → ℝ} {ρ₁ ρ₂ : ℝ}
    (hle : ∀ x : EuclideanSpace ℝ ι,
      x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp + 2 * (θ₁ ⬝ᵥ x.ofLp) + ρ₁ ≤
        x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp + 2 * (θ₂ ⬝ᵥ x.ofLp) + ρ₂) :
    wcCvar (momentAmbiguitySet μ S) ε
      (fun x ↦ x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp + 2 * (θ₁ ⬝ᵥ x.ofLp) + ρ₁) ≤
      wcCvar (momentAmbiguitySet μ S) ε
        (fun x ↦ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp + 2 * (θ₂ ⬝ᵥ x.ofLp) + ρ₂) :=
  wcCvar_mono_of_ae_le (nonempty_momentAmbiguitySet hS) (fun _ hP ↦ hP.1) hε₀ hε₁
    (fun _ _ ↦ Eventually.of_forall hle)
    (fun _ hP ↦ integrable_quadForm_of_mem_momentAmbiguitySet hP A₁ θ₁ ρ₁)
    (fun _ hP ↦ integrable_quadForm_of_mem_momentAmbiguitySet hP A₂ θ₂ ρ₂)
    (bddAbove_integral_posPart_quadForm_momentAmbiguitySet μ S A₂ θ₂ ρ₂)

end WcCvarProperties

/-! ### Semidefinite Programming Reformulation for Quadratic Losses -/

section QuadraticSDP

variable {ι : Type*}

private def quadLossMatrix (A : Matrix ι ι ℝ) (θ : ι → ℝ) (ρ β : ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks A (Matrix.replicateCol Unit θ) (Matrix.replicateRow Unit θ)
    ((ρ - β) • (1 : Matrix Unit Unit ℝ))

private lemma isSymm_quadLossMatrix {A : Matrix ι ι ℝ} (hA : A.IsSymm) (θ : ι → ℝ)
    (ρ β : ℝ) : (quadLossMatrix A θ ρ β).IsSymm := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [quadLossMatrix, hA.apply]

private lemma augQuadForm_quadLossMatrix_eq [Fintype ι] (A : Matrix ι ι ℝ) (θ : ι → ℝ)
    (ρ β : ℝ) (x : EuclideanSpace ℝ ι) :
    (Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ))) ⬝ᵥ
        quadLossMatrix A θ ρ β *ᵥ (Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ))) =
      x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ - β := by
  simp only [quadLossMatrix, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    one_mul]
  have h1 : (∑ i : ι, x.ofLp i * ((∑ j : ι, A i j * x.ofLp j) + θ i)) =
      (∑ i : ι, x.ofLp i * ∑ j : ι, A i j * x.ofLp j) + ∑ i : ι, θ i * x.ofLp i := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1]; ring

/-- **Weak duality for quadratic `WC-CVaR`**: for `S ⪰ 0`, `ε ∈ (0, 1]`, and any feasible dual
pair `(β, N)` with `N ⪰ 0` and `N - M(β) ⪰ 0`, `WC-CVaR_{𝒫(μ, S), ε}(L) ≤ β + ε⁻¹ Tr(Ω(μ, S) N)`.
-/
theorem wcCvar_quadForm_le_sdp [Fintype ι] {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (ρ β : ℝ)
    {N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hN : N.PosSemidef)
    (hNM : (N - Matrix.fromBlocks A (Matrix.replicateCol Unit θ) (Matrix.replicateRow Unit θ)
      ((ρ - β) • (1 : Matrix Unit Unit ℝ))).PosSemidef) :
    wcCvar (momentAmbiguitySet μ S) ε
      (fun x ↦ x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ) ≤
      β + ε⁻¹ * (augmentedMomentMatrix μ S * N).trace := by
  let L : EuclideanSpace ℝ ι → ℝ := fun x ↦ x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ
  have hℱ : (momentAmbiguitySet μ S).Nonempty := nonempty_momentAmbiguitySet hS
  rw [wcCvar_def]
  refine csSup_le (hℱ.image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  have hprob := hP.1; have hmem := hP.2.1
  refine (cvar_le_eval hε₀ hε₁ (integrable_quadForm_of_mem_momentAmbiguitySet hP A θ ρ) β).trans ?_
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε₀.le)) β
  let xbar : EuclideanSpace ℝ ι → ι ⊕ Unit → ℝ := fun x ↦ Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ))
  have hint_dom : Integrable (fun x : EuclideanSpace ℝ ι ↦ xbar x ⬝ᵥ N *ᵥ xbar x) P := by
    have hpt : (fun x : EuclideanSpace ℝ ι ↦ xbar x ⬝ᵥ N *ᵥ xbar x) =
        fun x ↦ ∑ p : (ι ⊕ Unit) × (ι ⊕ Unit), N p.1 p.2 * (xbar x p.1 * xbar x p.2) := by
      ext x; simp only [Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hpt]
    exact integrable_finsetSum _ fun p _ ↦ (integrable_augBasisProd hmem p.1 p.2).const_mul _
  have hpt_le (x : EuclideanSpace ℝ ι) : max (L x - β) 0 ≤ xbar x ⬝ᵥ N *ᵥ xbar x := by
    refine max_le ?_ (by simpa only [star_trivial] using hN.dotProduct_mulVec_nonneg (xbar x))
    have hdiff : 0 ≤ xbar x ⬝ᵥ (N - quadLossMatrix A θ ρ β) *ᵥ xbar x := by
      simpa only [star_trivial, quadLossMatrix] using hNM.dotProduct_mulVec_nonneg (xbar x)
    rw [sub_mulVec, dotProduct_sub, augQuadForm_quadLossMatrix_eq] at hdiff
    dsimp only [L]; linarith
  calc ∫ x, max (L x - β) 0 ∂P
      ≤ ∫ x, xbar x ⬝ᵥ N *ᵥ xbar x ∂P :=
        integral_mono (integrable_posPart_sub_const
          (integrable_quadForm_of_mem_momentAmbiguitySet hP A θ ρ) β) hint_dom hpt_le
    _ = (augmentedMomentMatrix μ S * N).trace :=
        integral_quadForm_eq_trace_augmentedMomentMatrix hP N

private lemma diag_add_diag_posDef {n : Type*} [Finite n] [DecidableEq n] (t : ℝ) (ht : 0 < t) :
    (t • (1 : Matrix n n ℝ)).PosDef :=
  have := Fintype.ofFinite n; Matrix.PosDef.one.smul ht

private lemma diag_sub_posDef_of_sum_abs_lt {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {t : ℝ} (ht : ∑ p : n × n, |M p.1 p.2| < t) :
    (t • (1 : Matrix n n ℝ) - M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Matrix.IsSymm.smul Matrix.isSymm_one t).sub hM
  · simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hz
    have hsum_pos : 0 < ∑ a : n, z a ^ 2 :=
      Finset.sum_pos' (fun a _ ↦ sq_nonneg (z a)) ⟨a₀, Finset.mem_univ a₀, sq_pos_of_ne_zero ha₀⟩
    have hdot : z ⬝ᵥ z = ∑ a : n, z a ^ 2 := by simp [dotProduct, sq]
    have hquad_le := quadForm_le_sum_abs_mul_sum_sq M z
    rw [hdot]; have hlt := mul_lt_mul_of_pos_right ht hsum_pos; linarith

private lemma fromBlocks_diag_posDef {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_zero, hA.isHermitian.isSymm.eq,
      hD.isHermitian.isSymm.eq]
  · have hquad : star z ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ z =
        (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) + (z ∘ Sum.inr) ⬝ᵥ D *ᵥ (z ∘ Sum.inr) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type]
    rw [hquad]
    by_cases h1 : z ∘ Sum.inl = 0
    · have h2 : z ∘ Sum.inr ≠ 0 := fun h20 ↦ hz <| funext fun
        | Sum.inl i => congrFun h1 i
        | Sum.inr j => congrFun h20 j
      simp only [h1]
      simpa only [zero_mulVec, zero_dotProduct, zero_add, star_trivial] using
        hD.dotProduct_mulVec_pos h2
    · have ha_pos : 0 < (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) := hA.dotProduct_mulVec_pos h1
      have hd_nn : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ D *ᵥ (z ∘ Sum.inr) := by
        simpa only [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
      linarith

private lemma fromBlocks_diag_posSemidef {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_zero, hA.isHermitian.isSymm.eq,
      hD.isHermitian.isSymm.eq]
  · have hquad : star z ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ z =
        (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) + (z ∘ Sum.inr) ⬝ᵥ D *ᵥ (z ∘ Sum.inr) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type]
    rw [hquad]
    have ha_nn : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
    have hd_nn : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ D *ᵥ (z ∘ Sum.inr) := by
      simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
    linarith

private def symSingle {n : Type*} [DecidableEq n] (a b : n) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (Matrix.single a b 1 + Matrix.single b a 1)

private lemma isSymm_symSingle {n : Type*} [DecidableEq n] (a b : n) :
    (symSingle a b).IsSymm := by
  ext i j
  simp only [symSingle, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  by_cases hai : a = i <;> by_cases hbj : b = j <;>
    by_cases hbi : b = i <;> by_cases haj : a = j <;> simp_all

private lemma symmTraceInner_symSingle {n : Type*} [Fintype n] [DecidableEq n]
    (a b : n) (X : Matrix n n ℝ) :
    Matrix.symmTraceInner (symSingle a b) X = (X b a + X a b) / 2 := by
  simp only [Matrix.symmTraceInner_def, symSingle, Matrix.smul_mul, Matrix.add_mul,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_single_mul, one_mul, smul_eq_mul]; ring

private lemma symmTraceInner_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    (A₁ : Matrix m m ℝ) (D₁ : Matrix n n ℝ) (X : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    Matrix.symmTraceInner (Matrix.fromBlocks A₁ 0 0 D₁) X =
      Matrix.symmTraceInner A₁ (X.submatrix Sum.inl Sum.inl) +
        Matrix.symmTraceInner D₁ (X.submatrix Sum.inr Sum.inr) := by
  simp [Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
    Matrix.mul_apply]

private def symOfPairs {n : Type*} (y : n × n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun a b ↦ (y (a, b) + y (b, a)) / 2

private lemma sum_smul_symSingle_eq {n : Type*} [Fintype n] [DecidableEq n] (y : n × n → ℝ) :
    (∑ p : n × n, y p • symSingle p.1 p.2) = symOfPairs y := by
  ext i j
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, symSingle,
    Matrix.add_apply, Matrix.single_apply, smul_eq_mul, symOfPairs, Matrix.of_apply]
  simp_rw [mul_add, Finset.sum_add_distrib]
  simp [mul_ite, ite_and]; ring

private abbrev Off22 (ι : Type*) :=
  {p : (ι ⊕ Unit) × (ι ⊕ Unit) // p ≠ (Sum.inr (), Sum.inr ())}

private def e22Mat {ι : Type*} [DecidableEq ι] : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.single (Sum.inr ()) (Sum.inr ()) 1

private lemma isSymm_e22Mat {ι : Type*} [DecidableEq ι] : (e22Mat (ι := ι)).IsSymm := by
  ext a b
  simp only [e22Mat, Matrix.transpose_apply, Matrix.single_apply]
  by_cases ha : Sum.inr () = a <;> by_cases hb : Sum.inr () = b <;> simp_all

private def extendOff22 {ι : Type*} [DecidableEq ι] (y : Off22 ι → ℝ) :
    (ι ⊕ Unit) × (ι ⊕ Unit) → ℝ :=
  fun p ↦ if h : p = (Sum.inr (), Sum.inr ()) then 0 else y ⟨p, h⟩

private def symOfOff22 {ι : Type*} [DecidableEq ι] (y : Off22 ι → ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  symOfPairs (extendOff22 y)

private lemma sum_off22_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [AddCommMonoid α]
    (f : (ι ⊕ Unit) × (ι ⊕ Unit) → α) (hf : f (Sum.inr (), Sum.inr ()) = 0) :
    (∑ p : Off22 ι, f p.1) = ∑ p : (ι ⊕ Unit) × (ι ⊕ Unit), f p := by
  classical
  have h1 := Fintype.sum_subtype_add_sum_subtype
    (fun p : (ι ⊕ Unit) × (ι ⊕ Unit) ↦ p ≠ (Sum.inr (), Sum.inr ())) f
  have h2 :
      (∑ p : {p : (ι ⊕ Unit) × (ι ⊕ Unit) // ¬p ≠ (Sum.inr (), Sum.inr ())}, f p.1) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp : p.1 = (Sum.inr (), Sum.inr ()) := not_not.mp p.2
    rw [hp, hf]
  rw [h2, add_zero] at h1
  exact h1

private lemma sum_smul_symSingle_off22_eq [Fintype ι] [DecidableEq ι] (y : Off22 ι → ℝ) :
    (∑ p : Off22 ι, y p • symSingle p.1.1 p.1.2) = symOfOff22 y := by
  have h1 : (∑ p : Off22 ι, y p • symSingle p.1.1 p.1.2) =
      ∑ p : Off22 ι, extendOff22 y p.1 • symSingle p.1.1 p.1.2 :=
    Finset.sum_congr rfl fun p _ ↦ by simp [extendOff22, p.2]
  rw [h1, sum_off22_eq (fun p ↦ extendOff22 y p • symSingle p.1 p.2) (by simp [extendOff22])]
  exact sum_smul_symSingle_eq (extendOff22 y)

private def wccvarSDP [DecidableEq ι] (ε : ℝ)
    (Ω M₀ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :
    Optimization.SymmSDP (Off22 ι) ((ι ⊕ Unit) ⊕ (ι ⊕ Unit)) where
  cost := Matrix.fromBlocks (ε⁻¹ • Ω - e22Mat) 0 0 e22Mat
  constraint p := Matrix.fromBlocks (symSingle p.1.1 p.1.2) 0 0 (-symSingle p.1.1 p.1.2)
  rhs p := M₀ p.1.1 p.1.2

private lemma wccvarSDP_isSymm [DecidableEq ι] (ε : ℝ)
    {Ω : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hΩ : Ω.IsSymm)
    (M₀ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) : (wccvarSDP ε Ω M₀).IsSymm := by
  refine ⟨?_, fun p ↦ ?_⟩
  · ext (a | a) (b | b) <;> simp [wccvarSDP, hΩ.apply, isSymm_e22Mat.apply]
  · ext (a | a) (b | b) <;> simp [wccvarSDP, (isSymm_symSingle p.1.1 p.1.2).apply]

private lemma wccvarSDP_dualSlack_eq [Fintype ι] [DecidableEq ι] (ε : ℝ)
    (Ω M₀ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) (y : Off22 ι → ℝ) :
    (wccvarSDP ε Ω M₀).dualSlack y =
      Matrix.fromBlocks (ε⁻¹ • Ω - (e22Mat + symOfOff22 y)) 0 0 (e22Mat + symOfOff22 y) := by
  rw [Optimization.SymmSDP.dualSlack_def]; dsimp only [wccvarSDP]
  have hsum : (∑ p : Off22 ι,
      y p • Matrix.fromBlocks (symSingle p.1.1 p.1.2) 0 0 (-symSingle p.1.1 p.1.2)) =
      Matrix.fromBlocks (symOfOff22 y) 0 0 (-symOfOff22 y) := by
    rw [← sum_smul_symSingle_off22_eq y]; ext (a | a) (b | b) <;> simp [Matrix.sum_apply]
  rw [hsum]; ext (a | a) (b | b) <;> simp [sub_sub]

private lemma wccvarSDP_primalFeasible_exists [Fintype ι] [DecidableEq ι] (ε : ℝ)
    (Ω : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) {M₀ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ}
    (hM₀ : M₀.IsSymm) :
    ∃ X₀, (wccvarSDP ε Ω M₀).IsPrimalFeasible X₀ := by
  let t : ℝ := (∑ p : (ι ⊕ Unit) × (ι ⊕ Unit), |M₀ p.1 p.2|) + 1
  have ht_pos : 0 < t := by
    have hnn : 0 ≤ ∑ p : (ι ⊕ Unit) × (ι ⊕ Unit), |M₀ p.1 p.2| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have ht1_pd : (t • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ)).PosDef :=
    diag_add_diag_posDef t ht_pos
  have htM_pd : (t • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) - M₀).PosDef :=
    diag_sub_posDef_of_sum_abs_lt hM₀ (by dsimp only [t]; linarith)
  refine ⟨Matrix.fromBlocks (t • 1) 0 0 (t • 1 - M₀),
    (fromBlocks_diag_posDef ht1_pd htM_pd).posSemidef, fun p ↦ ?_⟩
  dsimp only [wccvarSDP]
  rw [symmTraceInner_fromBlocks_diag, Matrix.symmTraceInner_neg_left,
    symmTraceInner_symSingle, symmTraceInner_symSingle]
  simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  rw [ht1_pd.isHermitian.isSymm.apply p.1.2 p.1.1, htM_pd.isHermitian.isSymm.apply p.1.2 p.1.1,
    hM₀.apply p.1.2 p.1.1]
  simp only [Matrix.sub_apply]; ring

private lemma wccvarSDP_strictlyDualFeasible [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {Ω : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hΩ : Ω.PosDef)
    (hΩ22 : Ω (Sum.inr ()) (Sum.inr ()) = 1)
    (M₀ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :
    ∃ y₀ : Off22 ι → ℝ, (wccvarSDP ε Ω M₀).IsStrictlyDualFeasible y₀ := by
  refine ⟨fun p ↦ Ω p.1.1 p.1.2, ?_⟩
  rw [Optimization.SymmSDP.isStrictlyDualFeasible_iff, wccvarSDP_dualSlack_eq]
  have hZ : e22Mat + symOfOff22 (fun p : Off22 ι ↦ Ω p.1.1 p.1.2) = Ω := by
    ext a b
    simp only [Matrix.add_apply, e22Mat, Matrix.single_apply, symOfOff22, symOfPairs,
      Matrix.of_apply, extendOff22]
    by_cases h : (a, b) = (Sum.inr (), Sum.inr ())
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp [hΩ22]
    · have h' : (b, a) ≠ (Sum.inr (), Sum.inr ()) := fun hba ↦
        h (Prod.ext (Prod.mk.inj hba).2 (Prod.mk.inj hba).1)
      have hne : ¬(Sum.inr () = a ∧ Sum.inr () = b) := fun ⟨ha, hb⟩ ↦
        h (Prod.ext ha.symm hb.symm)
      simp only [hne, h, h', ↓reduceIte, ↓reduceDIte, zero_add]
      rw [hΩ.isHermitian.isSymm.apply b a]; ring
  rw [hZ, show ε⁻¹ • Ω - Ω = (ε⁻¹ - 1) • Ω by module]
  have hpos : 0 < ε⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hε₀).mpr hε₁)
  exact fromBlocks_diag_posDef (hΩ.smul hpos) hΩ

private lemma memLp_id_dirac [Fintype ι] (x : EuclideanSpace ℝ ι) :
    MemLp id 2 (Measure.dirac x) :=
  MemLp.of_bound aestronglyMeasurable_id ‖x‖ (by simp)

private lemma memLp_id_finsetSum [Fintype ι] {κ : Type*} (s : Finset κ)
    (f : κ → Measure (EuclideanSpace ℝ ι)) (hf : ∀ k ∈ s, MemLp id 2 (f k)) :
    MemLp id 2 (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma finsetSum_measure_apply {α κ : Type*} [MeasurableSpace α]
    (s : Finset κ) (μ : κ → Measure α) (E : Set α) :
    (∑ k ∈ s, μ k) E = ∑ k ∈ s, μ k E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integral_finsetSum_measure {α κ : Type*} [MeasurableSpace α]
    (s : Finset κ) (μ : κ → Measure α) (f : α → ℝ)
    (hf : ∀ k ∈ s, Integrable f (μ k)) :
    ∫ x, f x ∂(∑ k ∈ s, μ k) = ∑ k ∈ s, ∫ x, f x ∂(μ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finsetSum_measure.mpr fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private noncomputable def twoPointCoordMixture [Fintype ι]
    (m : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (w : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  ∑ k : ι, (ENNReal.ofReal w • Measure.dirac (m + WithLp.toLp 2 (fun i ↦ V i k)) +
    ENNReal.ofReal w • Measure.dirac (m - WithLp.toLp 2 (fun i ↦ V i k)))

private lemma memLp_id_twoPointCoordMixture [Fintype ι]
    (m : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (w : ℝ) :
    MemLp id 2 (twoPointCoordMixture m V w) :=
  memLp_id_finsetSum Finset.univ _ fun _ _ ↦
    ((memLp_id_dirac _).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((memLp_id_dirac _).smul_measure ENNReal.ofReal_ne_top)

private lemma twoPointCoordMixture_univ [Fintype ι]
    (m : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (w : ℝ) :
    twoPointCoordMixture m V w Set.univ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * w)) := by
  simp only [twoPointCoordMixture, finsetSum_measure_apply, add_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← two_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

private lemma integrable_twoPointCoordMixture [Fintype ι]
    (m : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (w : ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    Integrable f (twoPointCoordMixture m V w) :=
  integrable_finsetSum_measure.mpr fun _ _ ↦
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_augBasisProd_twoPointCoordMixture [Fintype ι]
    (m : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) {w : ℝ} (hw : 0 ≤ w) (a b : ι ⊕ Unit) :
    (∫ x : EuclideanSpace ℝ ι,
      Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) a *
        Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) b ∂twoPointCoordMixture m V w) =
      match a, b with
      | Sum.inl i, Sum.inl j =>
          (Fintype.card ι : ℝ) * (2 * w) * (m.ofLp i * m.ofLp j) + (2 * w) * (V * Vᵀ) i j
      | Sum.inl i, Sum.inr _ => (Fintype.card ι : ℝ) * (2 * w) * m.ofLp i
      | Sum.inr _, Sum.inl j => (Fintype.card ι : ℝ) * (2 * w) * m.ofLp j
      | Sum.inr _, Sum.inr _ => (Fintype.card ι : ℝ) * (2 * w) := by
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦
    Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) a * Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) b
  change ∫ x, g x ∂twoPointCoordMixture m V w = _
  rw [twoPointCoordMixture, integral_finsetSum_measure Finset.univ _ g fun _ _ ↦
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  have hterm (k : ι) :
      ∫ x, g x ∂(ENNReal.ofReal w • Measure.dirac (m + WithLp.toLp 2 (fun i ↦ V i k)) +
        ENNReal.ofReal w • Measure.dirac (m - WithLp.toLp 2 (fun i ↦ V i k))) =
        w * g (m + WithLp.toLp 2 (fun i ↦ V i k)) +
          w * g (m - WithLp.toLp 2 (fun i ↦ V i k)) := by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hw, smul_eq_mul, smul_eq_mul]
  simp_rw [hterm]
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      have hk (k : ι) : w * g (m + WithLp.toLp 2 (fun r ↦ V r k)) +
          w * g (m - WithLp.toLp 2 (fun r ↦ V r k)) =
          (2 * w) * (m.ofLp i * m.ofLp j) + (2 * w) * (V i k * V j k) := by
        simp only [g, Sum.elim_inl, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]
        ring
      simp_rw [hk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]; ring
    | inr u =>
      have hk (k : ι) : w * g (m + WithLp.toLp 2 (fun r ↦ V r k)) +
          w * g (m - WithLp.toLp 2 (fun r ↦ V r k)) = (2 * w) * m.ofLp i := by
        simp only [g, Sum.elim_inl, Sum.elim_inr, mul_one, WithLp.ofLp_add, WithLp.ofLp_sub,
          Pi.add_apply, Pi.sub_apply]; ring
      simp_rw [hk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  | inr u =>
    cases b with
    | inl j =>
      have hk (k : ι) : w * g (m + WithLp.toLp 2 (fun r ↦ V r k)) +
          w * g (m - WithLp.toLp 2 (fun r ↦ V r k)) = (2 * w) * m.ofLp j := by
        simp only [g, Sum.elim_inl, Sum.elim_inr, one_mul, WithLp.ofLp_add, WithLp.ofLp_sub,
          Pi.add_apply, Pi.sub_apply]; ring
      simp_rw [hk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    | inr v =>
      simp only [g, Sum.elim_inr, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma exists_discrete_augMom_realization [Fintype ι]
    {Y : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hY : Y.PosSemidef)
    (hY22 : Y (Sum.inr ()) (Sum.inr ()) = 1) :
    ∃ Q : Measure (EuclideanSpace ℝ ι),
      IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧
      ∀ a b : ι ⊕ Unit,
        ∫ x : EuclideanSpace ℝ ι,
          Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) a *
            Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) b ∂Q = Y a b := by
  classical
  by_cases hι : IsEmpty ι
  · refine ⟨Measure.dirac 0, inferInstance, memLp_id_dirac 0, fun a b ↦ ?_⟩
    rw [integral_dirac]
    cases a with
    | inl i => exact hι.elim i
    | inr u => cases b with | inl j => exact hι.elim j | inr v => simp [hY22]
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    let y₁₂ : ι → ℝ := fun i ↦ Y (Sum.inl i) (Sum.inr ())
    let S_Y : Matrix ι ι ℝ := Y.submatrix Sum.inl Sum.inl - Matrix.vecMulVec y₁₂ y₁₂
    have hS_Y : S_Y.PosSemidef := by
      have hneg : -Y = Matrix.fromBlocks (-Y.submatrix Sum.inl Sum.inl)
          (-Matrix.replicateCol Unit y₁₂) (-Matrix.replicateCol Unit y₁₂)ᵀ (-1) := by
        ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [y₁₂, hY22, hY.isHermitian.isSymm.apply]
      have hYle : -Y ≤ 0 := by rw [Matrix.le_iff, zero_sub, neg_neg]; exact hY
      rw [hneg, Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ _ _ Matrix.PosDef.one] at hYle
      have hschur : -Y.submatrix Sum.inl Sum.inl +
          (-Matrix.replicateCol Unit y₁₂) * (1 : Matrix Unit Unit ℝ)⁻¹ *
            (-Matrix.replicateCol Unit y₁₂)ᵀ = -S_Y := by
        rw [inv_one, Matrix.mul_one, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg,
          Matrix.transpose_replicateCol, replicateCol_mul_replicateRow_eq_vecMulVec]
        dsimp only [S_Y]; abel
      rw [hschur, Matrix.le_iff, zero_sub, neg_neg] at hYle; exact hYle
    let m_Y : EuclideanSpace ℝ ι := WithLp.toLp 2 y₁₂
    let d : ℝ := (Fintype.card ι : ℝ)
    let V : Matrix ι ι ℝ := Real.sqrt d • CFC.sqrt S_Y
    let Q := twoPointCoordMixture m_Y V (1 / (2 * d))
    have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    have hw_nn : 0 ≤ 1 / (2 * d) := by positivity
    have hcard : (Fintype.card ι : ℝ) * (2 * (1 / (2 * d))) = 1 := by
      dsimp only [d]; field_simp [hd_pos.ne']
    have hprob : IsProbabilityMeasure Q :=
      ⟨by rw [twoPointCoordMixture_univ m_Y V, hcard, ENNReal.ofReal_one]⟩
    refine ⟨Q, hprob, memLp_id_twoPointCoordMixture m_Y V (1 / (2 * d)), fun a b ↦ ?_⟩
    rw [integral_augBasisProd_twoPointCoordMixture m_Y V hw_nn a b]
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have hV : (2 * (1 / (2 * d))) • (V * Vᵀ) = S_Y := by
          dsimp only [V]
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
            hS_Y.sqrt_mul_transpose_sqrt, mul_assoc, Real.mul_self_sqrt hd_pos.le,
            show 2 * (1 / (2 * d)) * d = 1 by field_simp [hd_pos.ne'], one_smul]
        have hVij := congrFun (congrFun hV i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hVij
        simp only [hcard, one_mul, hVij, m_Y, S_Y, Matrix.sub_apply, Matrix.submatrix_apply,
          Matrix.vecMulVec_apply]; ring
      | inr u => simp only [hcard, one_mul]; rfl
    | inr u =>
      cases b with
      | inl j =>
        simp only [hcard, one_mul]
        exact (hY.isHermitian.isSymm.apply (Sum.inl j) (Sum.inr ())).symm
      | inr v => simp only [hcard, hY22]

private lemma trace_le_wcCvar_of_dualFeasible [Fintype ι]
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (ρ : ℝ)
    {Z : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ}
    (hZ : Z.PosSemidef) (hSlack : (ε⁻¹ • augmentedMomentMatrix μ S - Z).PosSemidef)
    (hZ22 : Z (Sum.inr ()) (Sum.inr ()) = 1) :
    (quadLossMatrix A θ ρ 0 * Z).trace ≤
      wcCvar (momentAmbiguitySet μ S) ε
        (fun x ↦ x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ) := by
  classical
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε₁
  let Ω := augmentedMomentMatrix μ S
  let X₁ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := ε • (ε⁻¹ • Ω - Z)
  have hX₁_eq : X₁ = Ω - ε • Z := by
    dsimp only [X₁]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hε₀.ne', one_smul]
  have hX₁ : X₁.PosSemidef := hSlack.smul hε₀.le
  let Y₁ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := (1 - ε)⁻¹ • X₁
  have hY₁_22 : Y₁ (Sum.inr ()) (Sum.inr ()) = 1 := by
    simp only [Y₁, hX₁_eq, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Ω,
      augmentedMomentMatrix_def, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, hZ22, mul_one]
    exact inv_mul_cancel₀ h1ε_pos.ne'
  obtain ⟨Q₁, hprob₁, hmem₁, hmom₁⟩ :=
    exists_discrete_augMom_realization (hX₁.smul (inv_nonneg.mpr h1ε_pos.le)) hY₁_22
  obtain ⟨Q₂, hprob₂, hmem₂, hmom₂⟩ := exists_discrete_augMom_realization hZ hZ22
  let P : Measure (EuclideanSpace ℝ ι) := ENNReal.ofReal (1 - ε) • Q₁ + ENNReal.ofReal ε • Q₂
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h1ε_pos.le hε₀.le, sub_add_cancel, ENNReal.ofReal_one]
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hP_mem : MemLp id 2 P :=
    (hmem₁.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hmem₂.smul_measure ENNReal.ofReal_ne_top)
  have hP_in : P ∈ momentAmbiguitySet μ S := by
    refine mem_momentAmbiguitySet_of_augMom hP_prob hP_mem fun a b ↦ ?_
    rw [integral_add_measure
      ((integrable_augBasisProd hmem₁ a b).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_augBasisProd hmem₂ a b).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, hmom₁ a b, hmom₂ a b,
      ENNReal.toReal_ofReal h1ε_pos.le, ENNReal.toReal_ofReal hε₀.le]
    simp only [smul_eq_mul, Matrix.smul_apply]
    rw [mul_inv_cancel_left₀ h1ε_pos.ne', hX₁_eq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  let m₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Z (Sum.inl i) (Sum.inr ())
  let S₂ : Matrix ι ι ℝ := Z.submatrix Sum.inl Sum.inl -
    Matrix.vecMulVec (fun i ↦ Z (Sum.inl i) (Sum.inr ())) (fun i ↦ Z (Sum.inl i) (Sum.inr ()))
  have hZ_symm : Z.IsSymm := hZ.isHermitian.isSymm
  have haug_Z : augmentedMomentMatrix m₂ S₂ = Z := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [augmentedMomentMatrix_def, m₂, S₂, hZ22, hZ_symm.apply]
  have hQ₂_in : Q₂ ∈ momentAmbiguitySet m₂ S₂ :=
    mem_momentAmbiguitySet_of_augMom hprob₂ hmem₂ fun a b ↦ (hmom₂ a b).trans (by rw [haug_Z])
  let L : EuclideanSpace ℝ ι → ℝ := fun x ↦ x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ
  have htr_Q₂ : ∫ x, L x ∂Q₂ = (quadLossMatrix A θ ρ 0 * Z).trace := by
    have hpt : L = fun x ↦ (Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ))) ⬝ᵥ
        quadLossMatrix A θ ρ 0 *ᵥ (Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ))) :=
      funext fun x ↦ by simpa [L] using (augQuadForm_quadLossMatrix_eq A θ ρ 0 x).symm
    rw [hpt, integral_quadForm_eq_trace_augmentedMomentMatrix hQ₂_in, haug_Z, Matrix.trace_mul_comm]
  have hcvar_ge : (quadLossMatrix A θ ρ 0 * Z).trace ≤ cvar P ε L := by
    rw [cvar_def]; refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨β, rfl⟩
    have hint_Q₁ := integrable_posPart_sub_const (integrable_quadForm_of_memLp_id hmem₁ A θ ρ) β
    have hint_Q₂ := integrable_posPart_sub_const (integrable_quadForm_of_memLp_id hmem₂ A θ ρ) β
    have hQ₂_sub : (∫ x, L x ∂Q₂) - β ≤ ∫ x, max (L x - β) 0 ∂Q₂ := by
      have hint_sub : ∫ x, (L x - β) ∂Q₂ = (∫ x, L x ∂Q₂) - β := by
        rw [integral_sub (integrable_quadForm_of_memLp_id hmem₂ A θ ρ) (integrable_const β),
          integral_const, probReal_univ, one_smul]
      rw [← hint_sub]
      exact integral_mono ((integrable_quadForm_of_memLp_id hmem₂ A θ ρ).sub (integrable_const β))
        hint_Q₂ fun _ ↦ le_max_left _ _
    have hP_int : ∫ x, max (L x - β) 0 ∂P =
        (1 - ε) * ∫ x, max (L x - β) 0 ∂Q₁ + ε * ∫ x, max (L x - β) 0 ∂Q₂ := by
      rw [integral_add_measure (hint_Q₁.smul_measure ENNReal.ofReal_ne_top)
        (hint_Q₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
        integral_smul_measure, ENNReal.toReal_ofReal h1ε_pos.le, ENNReal.toReal_ofReal hε₀.le]
      simp only [smul_eq_mul, L]
    have h1_nn : 0 ≤ (1 - ε) * ∫ x, max (L x - β) 0 ∂Q₁ :=
      mul_nonneg h1ε_pos.le (integral_nonneg fun _ ↦ le_max_right _ _)
    have hmul_ge : ∫ x, max (L x - β) 0 ∂Q₂ ≤ ε⁻¹ * ∫ x, max (L x - β) 0 ∂P := by
      rw [hP_int]
      have hge_term : ε * ∫ x, max (L x - β) 0 ∂Q₂ ≤
          (1 - ε) * ∫ x, max (L x - β) 0 ∂Q₁ + ε * ∫ x, max (L x - β) 0 ∂Q₂ := by linarith
      calc ∫ x, max (L x - β) 0 ∂Q₂ = ε⁻¹ * (ε * ∫ x, max (L x - β) 0 ∂Q₂) := by
            rw [← mul_assoc, inv_mul_cancel₀ hε₀.ne', one_mul]
        _ ≤ ε⁻¹ * ((1 - ε) * ∫ x, max (L x - β) 0 ∂Q₁ + ε * ∫ x, max (L x - β) 0 ∂Q₂) :=
            mul_le_mul_of_nonneg_left hge_term (inv_nonneg.mpr hε₀.le)
    rw [← htr_Q₂]; linarith
  have hbdd_cvar := bddAbove_cvar_image (ℱ := momentAmbiguitySet μ S) (fun _ hP ↦ hP.1) hε₀ hε₁.le
    (fun _ hP ↦ integrable_quadForm_of_mem_momentAmbiguitySet hP A θ ρ)
    (bddAbove_integral_posPart_quadForm_momentAmbiguitySet μ S A θ ρ 0)
  rw [wcCvar_def]; exact hcvar_ge.trans (le_csSup hbdd_cvar ⟨P, hP_in, rfl⟩)

/-- **Strong duality for quadratic `WC-CVaR`**: when `S ≻ 0`, `ε ∈ (0, 1)`, and `A` is symmetric,
`WC-CVaR_{𝒫(μ, S), ε}(L)` equals the semidefinite program infimum
`inf {β + ε⁻¹ Tr(Ω(μ, S) N) : β ∈ ℝ, N ⪰ 0, N - M(β) ⪰ 0}`. -/
theorem wcCvar_quadForm_eq_sdp [Fintype ι]
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (θ : ι → ℝ) (ρ : ℝ) :
    wcCvar (momentAmbiguitySet μ S) ε
      (fun x ↦ x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ) =
      sInf {v : ℝ | ∃ (β : ℝ) (N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ),
        N.PosSemidef ∧
        (N - Matrix.fromBlocks A (Matrix.replicateCol Unit θ) (Matrix.replicateRow Unit θ)
          ((ρ - β) • (1 : Matrix Unit Unit ℝ))).PosSemidef ∧
        v = β + ε⁻¹ * (augmentedMomentMatrix μ S * N).trace} := by
  classical
  let L : EuclideanSpace ℝ ι → ℝ := fun x ↦ x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ
  let DualSet : Set ℝ :=
    {v : ℝ | ∃ (β : ℝ) (N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ),
      N.PosSemidef ∧ (N - quadLossMatrix A θ ρ β).PosSemidef ∧
      v = β + ε⁻¹ * (augmentedMomentMatrix μ S * N).trace}
  have hDualNonempty : DualSet.Nonempty := by
    let M0 := quadLossMatrix A θ ρ 0
    let t : ℝ := (∑ p : (ι ⊕ Unit) × (ι ⊕ Unit), |M0 p.1 p.2|) + 1
    have ht_pos : 0 < t := by
      have hnn : 0 ≤ ∑ p : (ι ⊕ Unit) × (ι ⊕ Unit), |M0 p.1 p.2| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    refine ⟨0 + ε⁻¹ * (augmentedMomentMatrix μ S * (t • 1)).trace, 0, t • 1,
      (diag_add_diag_posDef t ht_pos).posSemidef,
      (diag_sub_posDef_of_sum_abs_lt (isSymm_quadLossMatrix hA θ ρ 0)
        (by dsimp only [t]; linarith)).posSemidef, rfl⟩
  have hDualBdd : BddBelow DualSet :=
    ⟨wcCvar (momentAmbiguitySet μ S) ε L, by
      rintro _ ⟨β', N', hN', hNM', rfl⟩
      exact wcCvar_quadForm_le_sdp hS.posSemidef hε₀ hε₁.le A θ ρ β' hN' hNM'⟩
  have hle : wcCvar (momentAmbiguitySet μ S) ε L ≤ sInf DualSet := by
    refine le_csInf hDualNonempty ?_
    rintro v ⟨β, N, hN, hNM, rfl⟩
    exact wcCvar_quadForm_le_sdp hS.posSemidef hε₀ hε₁.le A θ ρ β hN hNM
  have hge : sInf DualSet ≤ wcCvar (momentAmbiguitySet μ S) ε L := by
    let M₀ := quadLossMatrix A θ ρ 0
    let Ω := augmentedMomentMatrix μ S
    have hΩ_pd : Ω.PosDef := (posDef_augmentedMomentMatrix_iff μ S).mpr hS
    have hΩ22 : Ω (Sum.inr ()) (Sum.inr ()) = 1 := by simp [Ω, augmentedMomentMatrix_def]
    let P_sdp := wccvarSDP ε Ω M₀
    have hPsymm : P_sdp.IsSymm := wccvarSDP_isSymm ε hΩ_pd.isHermitian.isSymm M₀
    obtain ⟨X₀, hX₀⟩ := wccvarSDP_primalFeasible_exists ε Ω (isSymm_quadLossMatrix hA θ ρ 0)
    obtain ⟨y₀, hy₀⟩ := wccvarSDP_strictlyDualFeasible hε₀ hε₁ hΩ_pd hΩ22 M₀
    obtain ⟨hd_eq_p, X, hX_feas, hX_opt⟩ :=
      Optimization.SymmSDP.dualValue_eq_primalValue_of_slater hPsymm hX₀ hy₀
    let N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := X.submatrix Sum.inl Sum.inl
    let S₂ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := X.submatrix Sum.inr Sum.inr
    have hN_psd : N.PosSemidef := hX_feas.1.submatrix Sum.inl
    have hS₂_psd : S₂.PosSemidef := hX_feas.1.submatrix Sum.inr
    let β : ℝ := ρ - (N (Sum.inr ()) (Sum.inr ()) - S₂ (Sum.inr ()) (Sum.inr ()))
    have hN_sub_eq : N - quadLossMatrix A θ ρ β = S₂ := by
      ext a b
      by_cases h : (a, b) = (Sum.inr (), Sum.inr ())
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp only [Matrix.sub_apply, quadLossMatrix, Matrix.fromBlocks_apply₂₂,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, β]
        ring
      · have hp := hX_feas.2 ⟨(a, b), h⟩
        dsimp only [P_sdp, wccvarSDP] at hp
        rw [symmTraceInner_fromBlocks_diag, Matrix.symmTraceInner_neg_left,
          symmTraceInner_symSingle, symmTraceInner_symSingle] at hp
        change (N b a + N a b) / 2 - (S₂ b a + S₂ a b) / 2 = M₀ a b at hp
        rw [hN_psd.isHermitian.isSymm.apply a b, hS₂_psd.isHermitian.isSymm.apply a b] at hp
        have hM_eq : quadLossMatrix A θ ρ β a b = M₀ a b := by
          cases a with
          | inl i => cases b <;> simp [quadLossMatrix, M₀]
          | inr u => cases b with
            | inl j => simp [quadLossMatrix, M₀]
            | inr v => exact False.elim (h rfl)
        simp only [Matrix.sub_apply, hM_eq]; linarith
    have hN_in : β + ε⁻¹ * (Ω * N).trace ∈ DualSet :=
      ⟨β, N, hN_psd, by rw [hN_sub_eq]; exact hS₂_psd, rfl⟩
    have hprimal_val : P_sdp.primalObjective X + ρ = β + ε⁻¹ * (Ω * N).trace := by
      simp only [Optimization.SymmSDP.primalObjective_def, P_sdp, wccvarSDP]
      rw [symmTraceInner_fromBlocks_diag, Matrix.symmTraceInner_sub_left,
        Matrix.symmTraceInner_smul_left, Matrix.symmTraceInner_def, Matrix.symmTraceInner_def,
        Matrix.symmTraceInner_def]
      have he22_N : (e22Mat * N).trace = N (Sum.inr ()) (Sum.inr ()) := by
        simp [e22Mat, Matrix.trace_single_mul]
      have he22_S₂ : (e22Mat * S₂).trace = S₂ (Sum.inr ()) (Sum.inr ()) := by
        simp [e22Mat, Matrix.trace_single_mul]
      rw [he22_N, he22_S₂]; dsimp only [β]; ring
    have hSDP_bound : sInf DualSet ≤ P_sdp.dualValue + ρ := by
      have heq : β + ε⁻¹ * (Ω * N).trace = P_sdp.dualValue + ρ := by
        rw [← hprimal_val, hX_opt, ← hd_eq_p]
      exact (csInf_le hDualBdd hN_in).trans (le_of_eq heq)
    have hdual_le : P_sdp.dualValue ≤ wcCvar (momentAmbiguitySet μ S) ε L - ρ := by
      rw [Optimization.SymmSDP.dualValue_le_iff
        (Optimization.SymmSDP.bddAbove_dualObjectiveSet hX_feas) hy₀.isDualFeasible]
      intro y hy
      let Z : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := e22Mat + symOfOff22 y
      have hblocks_psd : (Matrix.fromBlocks (ε⁻¹ • Ω - Z) 0 0 Z).PosSemidef := by
        rw [← wccvarSDP_dualSlack_eq ε Ω M₀ y]; exact hy
      have hSlack : (ε⁻¹ • Ω - Z).PosSemidef := hblocks_psd.submatrix Sum.inl
      have hZ_psd : Z.PosSemidef := hblocks_psd.submatrix Sum.inr
      have hZ22 : Z (Sum.inr ()) (Sum.inr ()) = 1 := by
        simp [Z, e22Mat, symOfOff22, symOfPairs, extendOff22]
      have hobj_eq : P_sdp.dualObjective y + ρ = (M₀ * Z).trace := by
        have htr_e22 : (M₀ * e22Mat).trace = ρ := by
          rw [Matrix.trace_mul_comm]; simp [e22Mat, Matrix.trace_single_mul, M₀, quadLossMatrix]
        have htr_off : (M₀ * symOfOff22 y).trace = P_sdp.dualObjective y := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, symOfOff22, symOfPairs,
            Matrix.of_apply]
          have hswap : (∑ a : ι ⊕ Unit, ∑ b : ι ⊕ Unit, M₀ a b * extendOff22 y (b, a)) =
              ∑ a : ι ⊕ Unit, ∑ b : ι ⊕ Unit, M₀ a b * extendOff22 y (a, b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            have hMsymm := (isSymm_quadLossMatrix hA θ ρ 0).apply b a
            change M₀ a b = M₀ b a at hMsymm; rw [hMsymm]
          have hsplit :
              (∑ a : ι ⊕ Unit, ∑ b : ι ⊕ Unit,
                M₀ a b * ((extendOff22 y (b, a) + extendOff22 y (a, b)) / 2)) =
                (1 / 2 : ℝ) * (∑ a : ι ⊕ Unit, ∑ b : ι ⊕ Unit, M₀ a b * extendOff22 y (b, a)) +
                  (1 / 2 : ℝ) *
                    (∑ a : ι ⊕ Unit, ∑ b : ι ⊕ Unit, M₀ a b * extendOff22 y (a, b)) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
          rw [hsplit, hswap, show ∀ r : ℝ, (1 / 2 : ℝ) * r + (1 / 2 : ℝ) * r = r from fun _ ↦ by
            ring, ← Fintype.sum_prod_type']
          rw [← sum_off22_eq (fun p : (ι ⊕ Unit) × (ι ⊕ Unit) ↦ M₀ p.1 p.2 * extendOff22 y p)
            (by simp [extendOff22])]
          simp only [Optimization.SymmSDP.dualObjective_def, P_sdp, wccvarSDP]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp [extendOff22, p.2]
        rw [show M₀ * Z = M₀ * e22Mat + M₀ * symOfOff22 y by simp [Z, Matrix.mul_add],
          Matrix.trace_add, htr_e22, htr_off]; ring
      have htr_le := trace_le_wcCvar_of_dualFeasible hε₀ hε₁ A θ ρ hZ_psd hSlack hZ22
      linarith
    linarith
  exact le_antisymm hle hge

end QuadraticSDP

/-! ### Inverse-Covariance Quadratic Form and Two-Radius Extremal Law -/

section InverseCovariance

private lemma dotProduct_mulVec_comm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Two-radius extremal distribution for inverse-covariance quadratic losses**: for nonempty
finite `ι`, `S ≻ 0`, and `ε ∈ (0, 1)`, there exists a finite discrete probability measure
`P* ∈ 𝒫(0, S)` under which `x ↦ xᵀ S⁻¹ x` equals `|ι| / ε` with probability `ε` and `0` with
probability `1 - ε`. -/
theorem exists_twoRadius_extremal_measure {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ P : Measure (EuclideanSpace ℝ ι),
      P ∈ momentAmbiguitySet (0 : EuclideanSpace ℝ ι) S ∧
      P {x : EuclideanSpace ℝ ι |
        x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp = (Fintype.card ι : ℝ) / ε} = ENNReal.ofReal ε ∧
      P {x : EuclideanSpace ℝ ι | x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp = 0} = ENNReal.ofReal (1 - ε) := by
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hR_symm : R.IsSymm := hR_psd.isHermitian.isSymm
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_det : IsUnit R.det := isUnit_iff_ne_zero.mpr fun h0 ↦
    hS.det_pos.ne' (by rw [← hR_sq, Matrix.det_mul, h0, mul_zero])
  have hS_det : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
  have hR_invS_R : R * S⁻¹ * R = 1 := by
    calc R * S⁻¹ * R = R * S⁻¹ * (R * (R * R⁻¹)) := by rw [hR_mul_inv, Matrix.mul_one]
      _ = R * (S⁻¹ * S) * R⁻¹ := by rw [← Matrix.mul_assoc R R, hR_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul S hS_det, Matrix.mul_one, hR_mul_inv]
  let c : ℝ := Real.sqrt (d / ε)
  let V : Matrix ι ι ℝ := c • R
  let v : ι → EuclideanSpace ℝ ι := fun k ↦ WithLp.toLp 2 (fun i ↦ V i k)
  let w0 : ℝ≥0∞ := ENNReal.ofReal (1 - ε)
  let P : Measure (EuclideanSpace ℝ ι) :=
    twoPointCoordMixture 0 V (ε / (2 * d)) + w0 • Measure.dirac 0
  have hw_nn : 0 ≤ ε / (2 * d) := by positivity
  have hw0_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁.le
  have hquad_v (k : ι) : (v k).ofLp ⬝ᵥ S⁻¹ *ᵥ (v k).ofLp = d / ε := by
    have hvk : (v k).ofLp = c • (R *ᵥ Pi.single k 1) := by ext i; simp [v, V, smul_eq_mul]
    rw [hvk, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt (by positivity), dotProduct_mulVec_comm, mulVec_mulVec, mulVec_mulVec,
      hR_symm.eq, hR_invS_R, one_mulVec]
    simp [dotProduct, Pi.single_apply]
  have hquad_neg_v (k : ι) : (-v k).ofLp ⬝ᵥ S⁻¹ *ᵥ (-v k).ofLp = d / ε := by
    rw [WithLp.ofLp_neg, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]; exact hquad_v k
  have hquad_zero : (0 : EuclideanSpace ℝ ι).ofLp ⬝ᵥ S⁻¹ *ᵥ (0 : EuclideanSpace ℝ ι).ofLp = 0 := by
    simp
  have hde_ne : d / ε ≠ 0 := by positivity
  have hcard_eps : (Fintype.card ι : ℝ) * (2 * (ε / (2 * d))) = ε := by
    dsimp only [d]; field_simp [hd_pos.ne']
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, twoPointCoordMixture_univ 0 V, hcard_eps, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    dsimp only [w0]
    rw [← ENNReal.ofReal_add hε₀.le hw0_nn, add_sub_cancel, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hmem : MemLp id 2 P :=
    (memLp_id_twoPointCoordMixture 0 V (ε / (2 * d))).add_measure
      ((memLp_id_dirac 0).smul_measure ENNReal.ofReal_ne_top)
  have hP_in : P ∈ momentAmbiguitySet (0 : EuclideanSpace ℝ ι) S := by
    refine mem_momentAmbiguitySet_of_augMom hprob hmem fun a b ↦ ?_
    let g : EuclideanSpace ℝ ι → ℝ := fun x ↦
      Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) a * Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)) b
    change ∫ x, g x ∂P = augmentedMomentMatrix 0 S a b; dsimp only [P]
    rw [integral_add_measure (integrable_twoPointCoordMixture 0 V (ε / (2 * d)) g)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw0_nn, smul_eq_mul]
    have h1 := integral_augBasisProd_twoPointCoordMixture 0 V hw_nn a b
    change ∫ x, g x ∂twoPointCoordMixture 0 V (ε / (2 * d)) = _ at h1
    rw [h1]
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have hV : (2 * (ε / (2 * d))) • (V * Vᵀ) = S := by
          dsimp only [V]
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
            hR_symm.eq, hR_sq, mul_assoc, Real.mul_self_sqrt (by positivity),
            show 2 * (ε / (2 * d)) * (d / ε) = 1 by field_simp [hd_pos.ne', hε₀.ne'], one_smul]
        have hVij := congrFun (congrFun hV i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hVij
        simp [g, hVij, augmentedMomentMatrix_def]
      | inr u => simp [g, augmentedMomentMatrix_def]
    | inr u =>
      cases b with
      | inl j => simp [g, augmentedMomentMatrix_def]
      | inr v' => simp [g, hcard_eps, augmentedMomentMatrix_def]
  have hP_hi :
      P {x : EuclideanSpace ℝ ι | x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp = (Fintype.card ι : ℝ) / ε} =
        ENNReal.ofReal ε := by
    let Ehi : Set (EuclideanSpace ℝ ι) :=
      {x : EuclideanSpace ℝ ι | x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp = d / ε}
    change P Ehi = ENNReal.ofReal ε
    have hv_mem (k : ι) : (WithLp.toLp 2 fun i ↦ V i k) ∈ Ehi := hquad_v k
    have hnv_mem (k : ι) : -(WithLp.toLp 2 fun i ↦ V i k) ∈ Ehi := hquad_neg_v k
    have h0_nmem : (0 : EuclideanSpace ℝ ι) ∉ Ehi := by
      simp only [Ehi, Set.mem_ofPred_eq, hquad_zero]; exact hde_ne.symm
    simp only [P, twoPointCoordMixture, add_apply, finsetSum_measure_apply, smul_apply,
      Measure.dirac_apply, smul_eq_mul, zero_add, zero_sub,
      Set.indicator_of_mem (hv_mem _), Set.indicator_of_mem (hnv_mem _),
      Set.indicator_of_notMem h0_nmem, Pi.one_apply, mul_one, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← two_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hcard_eps]
  have hP_lo :
      P {x : EuclideanSpace ℝ ι | x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp = 0} = ENNReal.ofReal (1 - ε) := by
    let Elo : Set (EuclideanSpace ℝ ι) :=
      {x : EuclideanSpace ℝ ι | x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp = 0}
    change P Elo = ENNReal.ofReal (1 - ε)
    have hv_nmem (k : ι) : (WithLp.toLp 2 fun i ↦ V i k) ∉ Elo := by
      change v k ∉ Elo; simp only [Elo, Set.mem_ofPred_eq, hquad_v k]; exact hde_ne
    have hnv_nmem (k : ι) : -(WithLp.toLp 2 fun i ↦ V i k) ∉ Elo := by
      change -v k ∉ Elo; simp only [Elo, Set.mem_ofPred_eq, hquad_neg_v k]; exact hde_ne
    have h0_mem : (0 : EuclideanSpace ℝ ι) ∈ Elo := hquad_zero
    simp only [P, twoPointCoordMixture, add_apply, finsetSum_measure_apply, smul_apply,
      Measure.dirac_apply, smul_eq_mul, zero_add, zero_sub, Set.indicator_of_notMem (hv_nmem _),
      Set.indicator_of_notMem (hnv_nmem _), Set.indicator_of_mem h0_mem,
      Pi.one_apply, mul_zero, add_zero, Finset.sum_const_zero, zero_add, mul_one]
    rfl
  exact ⟨P, hP_in, hP_hi, hP_lo⟩

/-- **Exact `WC-CVaR` of the inverse-covariance quadratic form**: for nonempty finite `ι`,
`S ≻ 0`, and `ε ∈ (0, 1)`,
`WC-CVaR_{𝒫(0, S), ε}(x ↦ xᵀ S⁻¹ x) = |ι| / ε`. -/
theorem wcCvar_inv_cov_quadForm_eq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    wcCvar (momentAmbiguitySet (0 : EuclideanSpace ℝ ι) S) ε
      (fun x ↦ x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp) = (Fintype.card ι : ℝ) / ε := by
  let d : ℝ := (Fintype.card ι : ℝ)
  have hle : wcCvar (momentAmbiguitySet (0 : EuclideanSpace ℝ ι) S) ε
      (fun x ↦ x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp) ≤ d / ε := by
    let N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := Matrix.fromBlocks S⁻¹ 0 0 (0 : Matrix Unit Unit ℝ)
    have hN_psd : N.PosSemidef :=
      fromBlocks_diag_posSemidef hS.inv.posSemidef Matrix.PosSemidef.zero
    have hNM_psd : (N - Matrix.fromBlocks S⁻¹ (Matrix.replicateCol Unit 0)
        (Matrix.replicateRow Unit 0) ((0 - 0 : ℝ) • (1 : Matrix Unit Unit ℝ))).PosSemidef := by
      have hzero : N - Matrix.fromBlocks S⁻¹ (Matrix.replicateCol Unit 0)
          (Matrix.replicateRow Unit 0) ((0 - 0 : ℝ) • (1 : Matrix Unit Unit ℝ)) = 0 := by
        ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [N]
      rw [hzero]; exact Matrix.PosSemidef.zero
    have hweak := wcCvar_quadForm_le_sdp (μ := (0 : EuclideanSpace ℝ ι)) hS.posSemidef hε₀ hε₁.le
      S⁻¹ 0 0 0 hN_psd hNM_psd
    have htr : (augmentedMomentMatrix (0 : EuclideanSpace ℝ ι) S * N).trace = d := by
      have hS_det : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
      have haug : augmentedMomentMatrix (0 : EuclideanSpace ℝ ι) S =
          Matrix.fromBlocks S 0 0 (1 : Matrix Unit Unit ℝ) := by
        ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [augmentedMomentMatrix_def]
      rw [haug]; dsimp only [N]
      simp [Matrix.fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type,
        Matrix.mul_nonsing_inv S hS_det, Matrix.one_apply_eq, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, d]
    have hsimp : (fun x : EuclideanSpace ℝ ι ↦
        x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp + 2 * ((0 : ι → ℝ) ⬝ᵥ x.ofLp) + (0 : ℝ)) =
        fun x ↦ x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp := by ext x; simp
    rw [hsimp, htr, zero_add, ← div_eq_inv_mul] at hweak; exact hweak
  have hge : d / ε ≤ wcCvar (momentAmbiguitySet (0 : EuclideanSpace ℝ ι) S) ε
      (fun x ↦ x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp) := by
    obtain ⟨P_star, hP_in, hP_hi, _⟩ := exists_twoRadius_extremal_measure hS hε₀ hε₁
    have := hP_in.1
    have hcvar_ge : d / ε ≤ cvar P_star ε (fun x ↦ x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp) := by
      rw [cvar_def]; refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨β, rfl⟩
      let Ehi : Set (EuclideanSpace ℝ ι) :=
        {x : EuclideanSpace ℝ ι | x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp = d / ε}
      let f : EuclideanSpace ℝ ι → ℝ := fun x ↦ max (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp - β) 0
      have hint_f : Integrable f P_star := integrable_posPart_sub_const
        (by simpa using integrable_quadForm_of_mem_momentAmbiguitySet hP_in S⁻¹ 0 0) β
      have hEhi_meas : MeasurableSet Ehi := by
        have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp := by
          simp only [dotProduct, mulVec]; fun_prop
        exact (isClosed_singleton.preimage hcont).measurableSet
      have hset_int : ∫ x in Ehi, f x ∂P_star = ε * max (d / ε - β) 0 := by
        have hcongr : ∫ x in Ehi, f x ∂P_star = ∫ _ in Ehi, max (d / ε - β) 0 ∂P_star :=
          setIntegral_congr_fun hEhi_meas fun x hx ↦ by
            simp only [Ehi, Set.mem_ofPred_eq] at hx; simp [f, hx]
        rw [hcongr, setIntegral_const, Measure.real_def, hP_hi, ENNReal.toReal_ofReal hε₀.le,
          smul_eq_mul]
      have hint_ge : ε * max (d / ε - β) 0 ≤ ∫ x, f x ∂P_star :=
        hset_int.symm.trans_le (setIntegral_le_integral hint_f
          (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _))
      have hmul_ge : max (d / ε - β) 0 ≤ ε⁻¹ * ∫ x, f x ∂P_star := by
        calc max (d / ε - β) 0 = ε⁻¹ * (ε * max (d / ε - β) 0) := by
              rw [← mul_assoc, inv_mul_cancel₀ hε₀.ne', one_mul]
          _ ≤ ε⁻¹ * ∫ x, f x ∂P_star := mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr hε₀.le)
      have hmax_ge : d / ε - β ≤ max (d / ε - β) 0 := le_max_left _ _
      dsimp only [f] at hmul_ge; linarith
    have hbdd_pos : BddAbove ((fun P : Measure (EuclideanSpace ℝ ι) ↦
        ∫ x, max (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp - 0) 0 ∂P) ''
        momentAmbiguitySet (0 : EuclideanSpace ℝ ι) S) := by
      simpa using bddAbove_integral_posPart_quadForm_momentAmbiguitySet
        (0 : EuclideanSpace ℝ ι) S S⁻¹ 0 0 0
    have hbdd_cvar := bddAbove_cvar_image (ℱ := momentAmbiguitySet (0 : EuclideanSpace ℝ ι) S)
      (fun _ hP ↦ hP.1) hε₀ hε₁.le
      (fun _ hP ↦ by simpa using integrable_quadForm_of_mem_momentAmbiguitySet hP S⁻¹ 0 0) hbdd_pos
    rw [wcCvar_def]; exact hcvar_ge.trans (le_csSup hbdd_cvar ⟨P_star, hP_in, rfl⟩)
  exact le_antisymm hle hge

end InverseCovariance

end ProbabilityTheory
