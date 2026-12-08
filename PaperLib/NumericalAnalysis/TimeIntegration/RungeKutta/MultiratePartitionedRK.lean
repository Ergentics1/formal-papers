module

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK

/-!
# Partitioned Runge–Kutta Methods, Kronecker Stability, and Kraaijevanger SSP Necessity

Partitioned Runge–Kutta (PRK) Butcher tableaus, P-series order-3 reduction and 5-stage order-4
coupling separation, non-autonomous stage solvability, coordinate mask matrices, additive linear
invariants, Hundsdorfer–Steininger Kronecker linear stability, partitioned Shu–Osher strong
stability, and Kraaijevanger positive-weight necessity.

## Main declarations
- `ButcherTableau.IsAbsolutelyMonotonicAt`,
  `ButcherTableau.kraaijevanger_neg_matrix_refutes`,
  `ButcherTableau.kraaijevanger_active_zero_weight_refutes`,
  `ButcherTableau.kraaijevanger_positive_weights_necessary`,
  `ButcherTableau.kraaijevanger_nonautonomous_interval_violation`.
- `NumericalAnalysis.RungeKutta.MultirateButcherTableau`, `HasSharedNodes`, `HasSharedWeights`,
  `IsInternallyConsistent`, `IsExplicit`, `IsPSeriesOrderOne`, `IsPSeriesOrderTwo`,
  `IsPSeriesOrderThree`, `HasOrderFourCoupling`, `isPSeriesOrderThree_iff_of_shared`,
  `exists_orderFour_coupling_separation`, `stageMapNonauto`, `stageOutNonauto`,
  `explicitStagesNonauto`, `explicitStepNonauto`,
  `existsUnique_isStageSolutionNonauto_of_isExplicit`, `maskMatrix`, `partitionEquiv`,
  `explicitStepNonauto_eq_maskMatrix`, `additiveInvariant_stageOutNonauto_eq`,
  `exists_additiveInvariant_drift_of_weights_ne`, `kroneckerColId`, `kroneckerPencil`,
  `kroneckerStabilityMatrix`, `det_kroneckerPencil_of_isExplicit`,
  `kroneckerStabilityMatrix_mulVec_eq_explicitStep`, `partitionedShuOsherStages`,
  `partitionedShuOsher_convex_ssp`.

## Formalization notes
None.
-/

@[expose] public section
open scoped Kronecker Matrix Topology

namespace NumericalAnalysis.RungeKutta

/-- An `R`-component, `s`-stage Partitioned Runge–Kutta (PRK) Butcher tableau. -/
@[ext] structure MultirateButcherTableau (R s : ℕ) where
  /-- Component Butcher tableaus `(A^{(r)}, b^{(r)}, c^{(r)})` indexed by `r : Fin R`. -/
  tableau : Fin R → ButcherTableau s

namespace MultirateButcherTableau
section Predicates
variable {R s : ℕ} (P : MultirateButcherTableau R s)
/-- Row sum `ρ_i^{(r)} = ∑_j a_{ij}^{(r)}` of matrix row `i` in component `r`. -/
def rowSum (r : Fin R) (i : Fin s) : ℝ := ∑ j, (P.tableau r).matrix i j

lemma rowSum_def (r : Fin R) (i : Fin s) : P.rowSum r i = ∑ j, (P.tableau r).matrix i j := rfl

@[simp, grind =] lemma rowSum_apply (r : Fin R) (i : Fin s) :
    P.rowSum r i = ∑ j, (P.tableau r).matrix i j := rfl

/-- Shared abscissae `c^{(r₁)} = c^{(r₂)}` across all components. -/
def HasSharedNodes : Prop := ∀ r₁ r₂, (P.tableau r₁).nodes = (P.tableau r₂).nodes

lemma hasSharedNodes_def :
    P.HasSharedNodes = ∀ r₁ r₂, (P.tableau r₁).nodes = (P.tableau r₂).nodes := rfl

/-- Shared quadrature weights `b^{(r₁)} = b^{(r₂)}` across all components. -/
def HasSharedWeights : Prop := ∀ r₁ r₂, (P.tableau r₁).weights = (P.tableau r₂).weights

lemma hasSharedWeights_def :
    P.HasSharedWeights = ∀ r₁ r₂, (P.tableau r₁).weights = (P.tableau r₂).weights := rfl

/-- Internal consistency: each component is node-consistent and all share abscissae. -/
def IsInternallyConsistent : Prop := (∀ r, (P.tableau r).IsNodeConsistent) ∧ P.HasSharedNodes

lemma isInternallyConsistent_def :
    P.IsInternallyConsistent = ((∀ r, (P.tableau r).IsNodeConsistent) ∧ P.HasSharedNodes) := rfl

/-- Explicitness of every constituent Butcher tableau. -/
def IsExplicit : Prop := ∀ r, (P.tableau r).IsExplicit

lemma isExplicit_def : P.IsExplicit = ∀ r, (P.tableau r).IsExplicit := rfl

/-- P-series order-1 conditions (`R` equations). -/
def IsPSeriesOrderOne : Prop := ∀ r, (∑ i, (P.tableau r).weights i) = 1

lemma isPSeriesOrderOne_def : P.IsPSeriesOrderOne = ∀ r, (∑ i, (P.tableau r).weights i) = 1 := rfl

/-- P-series order-2 conditions (`R + R^2` equations). -/
def IsPSeriesOrderTwo : Prop :=
  P.IsPSeriesOrderOne ∧ ∀ r₁ r₂, (∑ i, (P.tableau r₁).weights i * P.rowSum r₂ i) = 1 / 2

lemma isPSeriesOrderTwo_def : P.IsPSeriesOrderTwo =
    (P.IsPSeriesOrderOne ∧ ∀ r₁ r₂, (∑ i, (P.tableau r₁).weights i * P.rowSum r₂ i) = 1 / 2) := rfl

/-- P-series order-3 conditions (`R + R^2 + 2 R^3` equations). -/
def IsPSeriesOrderThree : Prop :=
  P.IsPSeriesOrderTwo ∧
    (∀ r₁ r₂ r₃, (∑ i, (P.tableau r₁).weights i * P.rowSum r₂ i * P.rowSum r₃ i) = 1 / 3) ∧
    ∀ r₁ r₂ r₃, (∑ i, ∑ j, (P.tableau r₁).weights i * (P.tableau r₂).matrix i j * P.rowSum r₃ j) =
      1 / 6

lemma isPSeriesOrderThree_def : P.IsPSeriesOrderThree =
    (P.IsPSeriesOrderTwo ∧
      (∀ r₁ r₂ r₃, (∑ i, (P.tableau r₁).weights i * P.rowSum r₂ i * P.rowSum r₃ i) = 1 / 3) ∧
      ∀ r₁ r₂ r₃, (∑ i, ∑ j, (P.tableau r₁).weights i * (P.tableau r₂).matrix i j *
        P.rowSum r₃ j) = 1 / 6) := rfl

/-- Order-4 coupled tall-chain P-tree condition `bᵀ A^{(r₁)} A^{(r₂)} c = 1 / 24`. -/
def HasOrderFourCoupling : Prop :=
  ∀ r₁ r₂, (∑ i, ∑ j, ∑ k, (P.tableau r₁).weights i * (P.tableau r₁).matrix i j *
    (P.tableau r₂).matrix j k * (P.tableau r₂).nodes k) = 1 / 24

lemma hasOrderFourCoupling_def : P.HasOrderFourCoupling = ∀ r₁ r₂,
    (∑ i, ∑ j, ∑ k, (P.tableau r₁).weights i * (P.tableau r₁).matrix i j *
      (P.tableau r₂).matrix j k * (P.tableau r₂).nodes k) = 1 / 24 := rfl
end Predicates
section PredicateIffs
variable {R s : ℕ} {P : MultirateButcherTableau R s}
@[simp, grind =] lemma hasSharedNodes_iff :
    P.HasSharedNodes ↔ ∀ r₁ r₂, (P.tableau r₁).nodes = (P.tableau r₂).nodes := Iff.rfl

@[simp, grind =] lemma hasSharedWeights_iff :
    P.HasSharedWeights ↔ ∀ r₁ r₂, (P.tableau r₁).weights = (P.tableau r₂).weights := Iff.rfl

@[simp, grind =] lemma isInternallyConsistent_iff :
    P.IsInternallyConsistent ↔ (∀ r, (P.tableau r).IsNodeConsistent) ∧ P.HasSharedNodes := Iff.rfl

@[simp, grind =] lemma isExplicit_iff : P.IsExplicit ↔ ∀ r, (P.tableau r).IsExplicit := Iff.rfl

@[simp, grind =] lemma isPSeriesOrderOne_iff :
    P.IsPSeriesOrderOne ↔ ∀ r, (∑ i, (P.tableau r).weights i) = 1 := Iff.rfl

@[simp, grind =] lemma isPSeriesOrderTwo_iff : P.IsPSeriesOrderTwo ↔
    P.IsPSeriesOrderOne ∧ ∀ r₁ r₂, (∑ i, (P.tableau r₁).weights i * P.rowSum r₂ i) = 1 / 2 :=
  Iff.rfl

@[simp, grind =] lemma isPSeriesOrderThree_iff : P.IsPSeriesOrderThree ↔ P.IsPSeriesOrderTwo ∧
    (∀ r₁ r₂ r₃, (∑ i, (P.tableau r₁).weights i * P.rowSum r₂ i * P.rowSum r₃ i) = 1 / 3) ∧
    ∀ r₁ r₂ r₃, (∑ i, ∑ j, (P.tableau r₁).weights i * (P.tableau r₂).matrix i j *
      P.rowSum r₃ j) = 1 / 6 := Iff.rfl

@[simp, grind =] lemma hasOrderFourCoupling_iff : P.HasOrderFourCoupling ↔ ∀ r₁ r₂,
    (∑ i, ∑ j, ∑ k, (P.tableau r₁).weights i * (P.tableau r₁).matrix i j *
      (P.tableau r₂).matrix j k * (P.tableau r₂).nodes k) = 1 / 24 := Iff.rfl
end PredicateIffs
section OrderReduction
variable {R s : ℕ}
private lemma rowSum_eq_nodes (P : MultirateButcherTableau R s)
    (hic : P.IsInternallyConsistent) (r₁ r₂ : Fin R) (i : Fin s) :
    P.rowSum r₁ i = (P.tableau r₂).nodes i := by
  rw [rowSum_apply, ← (ButcherTableau.isNodeConsistent_iff.mp (hic.1 r₁) i)]
  exact congrFun (hic.2 r₁ r₂) i

private lemma weights_eq (P : MultirateButcherTableau R s) (hb : P.HasSharedWeights) (r₁ r₂) (i) :
    (P.tableau r₁).weights i = (P.tableau r₂).weights i := congrFun (hb r₁ r₂) i

/-- Under shared quadrature weights, P-series order 1 reduces iff-wise to classical order 1. -/
theorem isPSeriesOrderOne_iff_of_shared {P : MultirateButcherTableau R s}
    (hb : P.HasSharedWeights) (r₀ : Fin R) : P.IsPSeriesOrderOne ↔ (P.tableau r₀).IsOrderOne := by
  rw [isPSeriesOrderOne_iff, ButcherTableau.isOrderOne_iff]
  exact ⟨fun h ↦ h r₀, fun h r ↦ by simpa only [weights_eq P hb r r₀] using h⟩

/-- Under internal consistency and shared weights, P-series order 2 reduces to classical order 2. -/
theorem isPSeriesOrderTwo_iff_of_shared {P : MultirateButcherTableau R s}
    (hic : P.IsInternallyConsistent) (hb : P.HasSharedWeights) (r₀ : Fin R) :
    P.IsPSeriesOrderTwo ↔ (P.tableau r₀).IsOrderTwo := by
  rw [isPSeriesOrderTwo_iff, ButcherTableau.isOrderTwo_iff, isPSeriesOrderOne_iff_of_shared hb r₀]
  exact ⟨fun h ↦ ⟨h.1, by simpa only [rowSum_eq_nodes P hic r₀ r₀] using h.2 r₀ r₀⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun r₁ r₂ ↦
      by simpa only [weights_eq P hb r₁ r₀, rowSum_eq_nodes P hic r₂ r₀] using h2⟩⟩

/-- Under internal consistency and shared weights, all `R + R^2 + 2 R^3` P-series order-3
conditions hold if and only if every constituent tableau satisfies classical order 3. -/
theorem isPSeriesOrderThree_iff_of_shared {P : MultirateButcherTableau R s}
    (hic : P.IsInternallyConsistent) (hb : P.HasSharedWeights) :
    P.IsPSeriesOrderThree ↔ ∀ r, (P.tableau r).IsOrderThree := by
  rw [isPSeriesOrderThree_iff]; constructor
  · rintro ⟨h2, h3a, h3b⟩ r; rw [ButcherTableau.isOrderThree_iff]
    exact ⟨(isPSeriesOrderTwo_iff_of_shared hic hb r).mp h2,
      by simpa only [sq, mul_assoc, rowSum_eq_nodes P hic r r] using h3a r r r,
      by simpa only [rowSum_eq_nodes P hic r r] using h3b r r r⟩
  · intro h; rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [IsPSeriesOrderTwo, IsPSeriesOrderOne]
    · refine ⟨(isPSeriesOrderTwo_iff_of_shared hic hb ⟨0, hR⟩).mpr (h ⟨0, hR⟩).isOrderTwo,
        fun r₁ r₂ r₃ ↦ ?_, fun r₁ r₂ r₃ ↦ ?_⟩
      · simpa only [weights_eq P hb r₁ r₂, rowSum_eq_nodes P hic r₂ r₂,
          rowSum_eq_nodes P hic r₃ r₂, sq, mul_assoc] using
          (ButcherTableau.isOrderThree_iff.mp (h r₂)).2.1
      · simpa only [weights_eq P hb r₁ r₂, rowSum_eq_nodes P hic r₃ r₂] using
          (ButcherTableau.isOrderThree_iff.mp (h r₂)).2.2

/-- Repeating any node-consistent classical order-4 tableau across all `R` components yields an
internally consistent, shared-weight PRK tableau with P-series order 3 and order-4 coupling. -/
theorem const_hasOrderFourCoupling {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (h4 : T.IsOrderFour) (R : ℕ) :
    let P : MultirateButcherTableau R s := ⟨fun _ ↦ T⟩
    P.IsInternallyConsistent ∧ P.HasSharedWeights ∧ P.IsPSeriesOrderThree ∧
      P.HasOrderFourCoupling :=
  ⟨⟨fun _ ↦ hnc, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl,
    (isPSeriesOrderThree_iff_of_shared ⟨fun _ ↦ hnc, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)).mpr
      fun _ ↦ h4.isOrderThree, fun _ _ ↦ (ButcherTableau.isOrderFour_iff.mp h4).2.2.2.2⟩

private lemma isOrderFour_of_mulVec {n : ℕ} (T : ButcherTableau n)
    (h1 : (∑ i, T.weights i) = 1) (h2 : (∑ i, T.weights i * T.nodes i) = 1 / 2)
    (h3a : (∑ i, T.weights i * T.nodes i ^ 2) = 1 / 3)
    (h3b : (∑ i, T.weights i * (T.matrix *ᵥ T.nodes) i) = 1 / 6)
    (h4a : (∑ i, T.weights i * T.nodes i ^ 3) = 1 / 4)
    (h4b : (∑ i, T.weights i * T.nodes i * (T.matrix *ᵥ T.nodes) i) = 1 / 8)
    (h4c : (∑ i, T.weights i * (T.matrix *ᵥ fun j ↦ T.nodes j ^ 2) i) = 1 / 12)
    (h4d : (∑ i, T.weights i * (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) i) = 1 / 24) :
    T.IsOrderFour := by
  rw [ButcherTableau.isOrderFour_iff, ButcherTableau.isOrderThree_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  exact ⟨⟨⟨h1, h2⟩, h3a, by simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    using h3b⟩, h4a,
    by simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using h4b,
    by simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using h4c,
    by simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using h4d⟩

/-- **Order-4 Coupling Separation Witness**: explicit 5-stage classical order-4 tableaus sharing
`c = ![0, 1/2, 1/2, 1/2, 1]` and `b = ![1/6, 2/9, 2/9, 2/9, 1/6]` satisfy internal consistency,
shared weights, P-series order 3, and individual order 4, yet `bᵀ A₀ A₁ c = 0 ≠ 1 / 24`. -/
theorem exists_orderFour_coupling_separation :
    ∃ P : MultirateButcherTableau 2 5,
      P.IsExplicit ∧ P.IsInternallyConsistent ∧ P.HasSharedWeights ∧ P.IsPSeriesOrderThree ∧
        (∀ r, (P.tableau r).IsOrderFour) ∧
        (∑ i, ∑ j, ∑ k, (P.tableau 0).weights i * (P.tableau 0).matrix i j *
          (P.tableau 1).matrix j k * (P.tableau 1).nodes k) = 0 ∧ ¬ P.HasOrderFourCoupling := by
  let b : Fin 5 → ℝ := ![1 / 6, 2 / 9, 2 / 9, 2 / 9, 1 / 6]
  let c : Fin 5 → ℝ := ![0, 1 / 2, 1 / 2, 1 / 2, 1]
  let A0 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 2 | 2, 0 => -(1 / 4) | 2, 1 => 3 / 4 | 3, 0 => 1 / 2
    | 4, 1 => 1 / 3 | 4, 2 => 2 / 3 | _, _ => 0
  let A1 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 2 | 2, 0 => 1 / 2 | 3, 0 => -(1 / 4) | 3, 2 => 3 / 4
    | 4, 2 => 1 / 3 | 4, 3 => 2 / 3 | _, _ => 0
  let T0 : ButcherTableau 5 := ⟨A0, b, c⟩; let T1 : ButcherTableau 5 := ⟨A1, b, c⟩
  let P : MultirateButcherTableau 2 5 := ⟨![T0, T1]⟩
  have hexp : P.IsExplicit := fun r i j hij ↦ by
    fin_cases r <;> fin_cases i <;> fin_cases j <;> simp_all [P, T0, T1, A0, A1]
  have hic : P.IsInternallyConsistent :=
    ⟨fun r i ↦ by
      fin_cases r <;> fin_cases i <;> norm_num [Fin.sum_univ_five, P, T0, T1, A0, A1, c],
     fun r₁ r₂ ↦ by fin_cases r₁ <;> fin_cases r₂ <;> rfl⟩
  have hb : P.HasSharedWeights := fun r₁ r₂ ↦ by fin_cases r₁ <;> fin_cases r₂ <;> rfl
  have hT0 : T0.IsOrderFour := by
    apply isOrderFour_of_mulVec <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, T0, A0, b, c]
  have hT1 : T1.IsOrderFour := by
    apply isOrderFour_of_mulVec <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, T1, A1, b, c]
  have h4 : ∀ r : Fin 2, (P.tableau r).IsOrderFour := fun r ↦ by fin_cases r; exacts [hT0, hT1]
  have hcross : (∑ i, ∑ j, ∑ k, (P.tableau 0).weights i * (P.tableau 0).matrix i j *
      (P.tableau 1).matrix j k * (P.tableau 1).nodes k) = 0 := by
    change (∑ i, ∑ j, ∑ k, b i * A0 i j * A1 j k * c k) = 0
    rw [show (∑ i, ∑ j, ∑ k, b i * A0 i j * A1 j k * c k) = ∑ i, b i * (A0 *ᵥ (A1 *ᵥ c)) i by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, A0, A1, b, c]
  refine ⟨P, hexp, hic, hb, (isPSeriesOrderThree_iff_of_shared hic hb).mpr fun r ↦ (h4 r).1,
    h4, hcross, fun h4p ↦ ?_⟩
  have hc := h4p 0 1; rw [hcross] at hc; norm_num at hc
end OrderReduction

section StageOps
variable {R s : ℕ} {E : Fin R → Type*} [∀ r, AddCommMonoid (E r)] [∀ r, Module ℝ (E r)]
section StageDefs
variable (P : MultirateButcherTableau R s) (F : ℝ → (∀ r, E r) → (∀ r, E r)) (t₀ h : ℝ)
/-- Non-autonomous partitioned Runge–Kutta stage fixed-point map on `∏ r, E r`. -/
def stageMapNonauto (u₀ : ∀ r, E r) (Y : Fin s → ∀ r, E r) (i : Fin s) (r : Fin R) : E r :=
  u₀ r + h • ∑ j, (P.tableau r).matrix i j • F (t₀ + h * (P.tableau r).nodes j) (Y j) r

lemma stageMapNonauto_def (u₀ : ∀ r, E r) (Y : Fin s → ∀ r, E r) : P.stageMapNonauto F t₀ h u₀ Y =
    fun i r ↦ u₀ r + h • ∑ j,
      (P.tableau r).matrix i j • F (t₀ + h * (P.tableau r).nodes j) (Y j) r := rfl

@[simp, grind =] lemma stageMapNonauto_apply (u₀ : ∀ r, E r) (Y : Fin s → ∀ r, E r) (i : Fin s)
    (r : Fin R) : P.stageMapNonauto F t₀ h u₀ Y i r =
      u₀ r + h • ∑ j, (P.tableau r).matrix i j • F (t₀ + h * (P.tableau r).nodes j) (Y j) r := rfl

/-- Non-autonomous partitioned Runge–Kutta stage readout map on `∏ r, E r`. -/
def stageOutNonauto (u₀ : ∀ r, E r) (Y : Fin s → ∀ r, E r) (r : Fin R) : E r :=
  u₀ r + h • ∑ i, (P.tableau r).weights i • F (t₀ + h * (P.tableau r).nodes i) (Y i) r

lemma stageOutNonauto_def : P.stageOutNonauto F t₀ h = fun u₀ Y r ↦
    u₀ r + h • ∑ i, (P.tableau r).weights i • F (t₀ + h * (P.tableau r).nodes i) (Y i) r := rfl

@[simp, grind =] lemma stageOutNonauto_apply (u₀ : ∀ r, E r) (Y : Fin s → ∀ r, E r) (r : Fin R) :
    P.stageOutNonauto F t₀ h u₀ Y r =
      u₀ r + h • ∑ i, (P.tableau r).weights i • F (t₀ + h * (P.tableau r).nodes i) (Y i) r := rfl

/-- Stage-solution predicate for a non-autonomous PRK scheme. -/
def IsStageSolutionNonauto (u₀ : ∀ r, E r) (Y : Fin s → ∀ r, E r) : Prop :=
  P.stageMapNonauto F t₀ h u₀ Y = Y

lemma isStageSolutionNonauto_def (u₀ : ∀ r, E r) (Y : Fin s → ∀ r, E r) :
    P.IsStageSolutionNonauto F t₀ h u₀ Y = (P.stageMapNonauto F t₀ h u₀ Y = Y) := rfl

/-- Recursive stage tuple of an explicit PRK scheme over arbitrary real modules `E r`. -/
def explicitStagesNonauto (u₀ : ∀ r, E r) : Fin s → ∀ r, E r
  | i => fun r ↦ u₀ r + h • ∑ j, if _ : j.1 < i.1 then (P.tableau r).matrix i j •
      F (t₀ + h * (P.tableau r).nodes j) (explicitStagesNonauto u₀ j) r else 0
termination_by i => i.1

lemma explicitStagesNonauto_def (u₀ : ∀ r, E r) : P.explicitStagesNonauto F t₀ h u₀ = fun i r ↦
    u₀ r + h • ∑ j, if j.1 < i.1 then (P.tableau r).matrix i j •
      F (t₀ + h * (P.tableau r).nodes j) (P.explicitStagesNonauto F t₀ h u₀ j) r else 0 := by
  ext i r; (conv_lhs => rw [explicitStagesNonauto]); rfl

@[grind =] lemma explicitStagesNonauto_apply (u₀ : ∀ r, E r) (i : Fin s) (r : Fin R) :
    P.explicitStagesNonauto F t₀ h u₀ i r = u₀ r + h • ∑ j, if j.1 < i.1 then
      (P.tableau r).matrix i j •
        F (t₀ + h * (P.tableau r).nodes j) (P.explicitStagesNonauto F t₀ h u₀ j) r else 0 :=
  congrFun (congrFun (P.explicitStagesNonauto_def F t₀ h u₀) i) r

/-- Non-autonomous explicit PRK one-step map on `∏ r, E r`. -/
def explicitStepNonauto (u₀ : ∀ r, E r) : ∀ r, E r :=
  P.stageOutNonauto F t₀ h u₀ (P.explicitStagesNonauto F t₀ h u₀)

lemma explicitStepNonauto_def : P.explicitStepNonauto F t₀ h =
    fun u₀ ↦ P.stageOutNonauto F t₀ h u₀ (P.explicitStagesNonauto F t₀ h u₀) := rfl

@[simp, grind =] lemma explicitStepNonauto_apply (u₀ : ∀ r, E r) :
    P.explicitStepNonauto F t₀ h u₀ =
      P.stageOutNonauto F t₀ h u₀ (P.explicitStagesNonauto F t₀ h u₀) := rfl
end StageDefs
@[simp, grind =] lemma isStageSolutionNonauto_iff {P : MultirateButcherTableau R s}
    {F : ℝ → (∀ r, E r) → (∀ r, E r)} {t₀ h : ℝ} {u₀ : ∀ r, E r} {Y : Fin s → ∀ r, E r} :
    P.IsStageSolutionNonauto F t₀ h u₀ Y ↔ P.stageMapNonauto F t₀ h u₀ Y = Y := Iff.rfl

/-- Componentwise characterization of `IsStageSolutionNonauto`. -/
theorem isStageSolutionNonauto_iff_forall {P : MultirateButcherTableau R s}
    {F : ℝ → (∀ r, E r) → (∀ r, E r)} {t₀ h : ℝ} {u₀ : ∀ r, E r} {Y : Fin s → ∀ r, E r} :
    P.IsStageSolutionNonauto F t₀ h u₀ Y ↔ ∀ i r, u₀ r + h • ∑ j,
      (P.tableau r).matrix i j • F (t₀ + h * (P.tableau r).nodes j) (Y j) r = Y i r := by
  rw [isStageSolutionNonauto_iff, funext_iff]; exact forall_congr' fun _ ↦ funext_iff

/-- Existence and uniqueness (`∃!`) of non-autonomous stage solutions for explicit PRKMs,
realized by `explicitStagesNonauto`. -/
theorem existsUnique_isStageSolutionNonauto_of_isExplicit {P : MultirateButcherTableau R s}
    (hP : P.IsExplicit) (F : ℝ → (∀ r, E r) → (∀ r, E r)) (t₀ h : ℝ) (u₀ : ∀ r, E r) :
    P.IsStageSolutionNonauto F t₀ h u₀ (P.explicitStagesNonauto F t₀ h u₀) ∧
      ∃! Y : Fin s → ∀ r, E r, P.IsStageSolutionNonauto F t₀ h u₀ Y := by
  have hex : P.IsStageSolutionNonauto F t₀ h u₀ (P.explicitStagesNonauto F t₀ h u₀) := by
    rw [isStageSolutionNonauto_iff_forall]; intro i r; conv_rhs => rw [explicitStagesNonauto_apply]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < i.1; · simp [hj]
    · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
      simp [hj, (ButcherTableau.isExplicit_iff.mp (hP r)) i j hij]
  refine ⟨hex, P.explicitStagesNonauto F t₀ h u₀, hex, fun Y hY ↦ ?_⟩
  funext i
  suffices hrec : ∀ k, ∀ m : Fin s, m.1 = k → Y m = P.explicitStagesNonauto F t₀ h u₀ m from
    hrec i.1 i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm; funext r
    rw [(isStageSolutionNonauto_iff_forall.mp hY m r).symm, explicitStagesNonauto_apply]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < m.1; · simp [hj, ih j.1 (hm ▸ hj) j rfl]
    · have hij : m ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
      simp [hj, (ButcherTableau.isExplicit_iff.mp (hP r)) m j hij]
end StageOps

section MaskMatrices
variable {R N : ℕ} (π : Fin N → Fin R)
/-- Coordinate mask matrix `I^{(r)} ∈ {0, 1}^{N × N}` selecting entries `m` with `π m = r`. -/
def maskMatrix (r : Fin R) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun m ↦ if π m = r then 1 else 0

lemma maskMatrix_def (r : Fin R) :
    maskMatrix π r = Matrix.diagonal fun m ↦ if π m = r then 1 else 0 := rfl

@[simp, grind =] lemma maskMatrix_apply (r : Fin R) (m n : Fin N) :
    maskMatrix π r m n = if m = n then (if π m = r then 1 else 0) else 0 :=
  Matrix.diagonal_apply _ _ _

@[simp, grind =] lemma maskMatrix_mulVec (r : Fin R) (v : Fin N → ℝ) (m : Fin N) :
    (maskMatrix π r *ᵥ v) m = if π m = r then v m else 0 := by
  rw [maskMatrix_def, Matrix.mulVec_diagonal]; simp

/-- Coordinate mask matrices sum to the identity matrix: `∑ r, I^{(r)} = I_N`. -/
theorem sum_maskMatrix : ∑ r : Fin R, maskMatrix π r = 1 := by
  ext m n; by_cases hmn : m = n <;> simp [Matrix.sum_apply, Matrix.one_apply, hmn]

/-- Distinct coordinate mask matrices are orthogonal idempotents. -/
theorem maskMatrix_mul_maskMatrix (r₁ r₂ : Fin R) :
    maskMatrix π r₁ * maskMatrix π r₂ = if r₁ = r₂ then maskMatrix π r₁ else 0 := by
  ext m n; rw [maskMatrix_def, maskMatrix_def, Matrix.diagonal_mul_diagonal]
  by_cases hr : r₁ = r₂
  · subst hr; simp only [↓reduceIte, Matrix.diagonal_apply]; split_ifs <;> ring
  · simp only [hr, ↓reduceIte, Matrix.diagonal_apply, Matrix.zero_apply]; split_ifs <;> simp_all

/-- Canonical linear equivalence `ℝ^N ≃ₗ[ℝ] ∏ r, ({m : Fin N // π m = r} → ℝ)`. -/
def partitionEquiv : (Fin N → ℝ) ≃ₗ[ℝ] (∀ r : Fin R, {m : Fin N // π m = r} → ℝ) where
  toFun u r m := u m.1; invFun v m := v (π m) ⟨m, rfl⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl
  right_inv v := by ext r ⟨m, hm⟩; subst hm; rfl

@[simp, grind =] lemma partitionEquiv_apply (u : Fin N → ℝ) (r : Fin R)
    (m : {m : Fin N // π m = r}) : partitionEquiv π u r m = u m.1 := rfl

@[simp, grind =] lemma partitionEquiv_symm_apply (v : ∀ r : Fin R, {m : Fin N // π m = r} → ℝ)
    (m : Fin N) : (partitionEquiv π).symm v m = v (π m) ⟨m, rfl⟩ := rfl

private lemma sum_maskMatrix_vec (coeff : Fin R → ℝ) (g : Fin R → Fin N → ℝ) (m : Fin N) :
    (∑ r, coeff r * (maskMatrix π r *ᵥ g r) m) = coeff (π m) * g (π m) m := by
  simp only [maskMatrix_mulVec, mul_ite, mul_zero]
  exact (Finset.sum_eq_single (π m) (fun r _ hr ↦ by simp [Ne.symm hr])
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)

/-- Conjugated explicit PRK stages satisfy the coordinate-mask recursion on `ℝ^N`. -/
theorem explicitStagesNonauto_eq_maskMatrix {s : ℕ} (P : MultirateButcherTableau R s)
    (g : ℝ → (Fin N → ℝ) → (Fin N → ℝ)) (t₀ h : ℝ) (U₀ : Fin N → ℝ) (i : Fin s) :
    let e := partitionEquiv π; let F := fun t v ↦ e (g t (e.symm v))
    e.symm (P.explicitStagesNonauto F t₀ h (e U₀) i) = U₀ + h • ∑ r, ∑ j,
      if j.1 < i.1 then (P.tableau r).matrix i j • (maskMatrix π r *ᵥ g (t₀ + h *
        (P.tableau r).nodes j) (e.symm (P.explicitStagesNonauto F t₀ h (e U₀) j))) else 0 := by
  intro e F; ext m; rw [partitionEquiv_symm_apply, explicitStagesNonauto_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, F]
  rw [partitionEquiv_apply, Finset.sum_comm]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < i.1
  · simp only [hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; rw [partitionEquiv_apply]
    exact (sum_maskMatrix_vec π (fun r ↦ (P.tableau r).matrix i j) (fun r ↦ g (t₀ + h *
      (P.tableau r).nodes j) (e.symm (P.explicitStagesNonauto F t₀ h (e U₀) j))) m).symm
  · simp [hj]

/-- Conjugated explicit PRK step equals `U₀ + h ∑_{r, i} b_i^{(r)} I^{(r)} g(t_i, Ũ_i)`. -/
theorem explicitStepNonauto_eq_maskMatrix {s : ℕ} (P : MultirateButcherTableau R s)
    (g : ℝ → (Fin N → ℝ) → (Fin N → ℝ)) (t₀ h : ℝ) (U₀ : Fin N → ℝ) :
    let e := partitionEquiv π; let F := fun t v ↦ e (g t (e.symm v))
    e.symm (P.explicitStepNonauto F t₀ h (e U₀)) = U₀ + h • ∑ r, ∑ i,
      (P.tableau r).weights i • (maskMatrix π r *ᵥ g (t₀ + h * (P.tableau r).nodes i)
        (e.symm (P.explicitStagesNonauto F t₀ h (e U₀) i))) := by
  intro e F; ext m; rw [partitionEquiv_symm_apply, explicitStepNonauto_apply, stageOutNonauto_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, F]
  rw [partitionEquiv_apply, Finset.sum_comm]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partitionEquiv_apply]; exact (sum_maskMatrix_vec π (fun r ↦ (P.tableau r).weights i)
    (fun r ↦ g (t₀ + h * (P.tableau r).nodes i)
      (e.symm (P.explicitStagesNonauto F t₀ h (e U₀) i))) m).symm
end MaskMatrices

section AdditiveInvariants
variable {R s : ℕ} {E : Fin R → Type*} [∀ r, AddCommGroup (E r)] [∀ r, Module ℝ (E r)]
/-- **Exact Additive Linear Invariant Conservation**: under shared weights and either shared
abscissae or autonomous `F`, both `stageOutNonauto` and `explicitStepNonauto` conserve
`∑ r, ℓ r (u r)`. -/
theorem additiveInvariant_stageOutNonauto_eq (P : MultirateButcherTableau R s)
    (hb : P.HasSharedWeights) (ℓ : ∀ r, E r →ₗ[ℝ] ℝ) (F : ℝ → (∀ r, E r) → (∀ r, E r))
    (hc_or_auto : P.HasSharedNodes ∨ ∀ t₁ t₂ U, F t₁ U = F t₂ U)
    (hcons : ∀ t U, (∑ r, ℓ r (F t U r)) = 0) (t₀ h : ℝ) (u₀ : ∀ r, E r) :
    (∀ Y, (∑ r, ℓ r (P.stageOutNonauto F t₀ h u₀ Y r)) = ∑ r, ℓ r (u₀ r)) ∧
      (∑ r, ℓ r (P.explicitStepNonauto F t₀ h u₀ r)) = ∑ r, ℓ r (u₀ r) := by
  have hout : ∀ Y, (∑ r, ℓ r (P.stageOutNonauto F t₀ h u₀ Y r)) = ∑ r, ℓ r (u₀ r) := fun Y ↦ by
    simp only [stageOutNonauto_apply, map_add, map_smul, map_sum, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos R with rfl | hR; · simp
    · let r₀ : Fin R := ⟨0, hR⟩
      have hzero : (∑ r, ∑ i, (P.tableau r).weights i *
          ℓ r (F (t₀ + h * (P.tableau r).nodes i) (Y i) r)) = 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hterm : ∀ r, (P.tableau r).weights i *
            ℓ r (F (t₀ + h * (P.tableau r).nodes i) (Y i) r) =
            (P.tableau r₀).weights i * ℓ r (F (t₀ + h * (P.tableau r₀).nodes i) (Y i) r) :=
          fun r ↦ by
            rw [weights_eq P hb r r₀]; rcases hc_or_auto with hc | hauto
            · rw [congrFun (hc r r₀) i]
            · rw [hauto (t₀ + h * (P.tableau r).nodes i) (t₀ + h * (P.tableau r₀).nodes i) (Y i)]
        simp_rw [hterm, ← Finset.mul_sum, hcons, mul_zero]
      rw [hzero, mul_zero, add_zero]
  exact ⟨hout, hout _⟩
end AdditiveInvariants

private lemma sum_pair_ite {R : ℕ} {r₁ r₂ : Fin R} (hr12 : r₁ ≠ r₂) (a b : ℝ) :
    (∑ r : Fin R, if r = r₁ then a else if r = r₂ then b else 0) = a + b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r₂⟩)]
  have hrest : (∑ x ∈ (Finset.univ.erase r₁).erase r₂,
      if x = r₁ then a else if x = r₂ then b else 0) = 0 := Finset.sum_eq_zero fun x hx ↦ by
    simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
  simp [hr12.symm, hrest]

/-- **Sharp Converse for Non-Shared Weights**: whenever `b_{i₀}^{(r₁)} ≠ b_{i₀}^{(r₂)}` under
shared distinct abscissae `c_j ≠ c_{i₀}`, a conservative polynomial field breaks
`explicitStepNonauto` conservation. -/
theorem exists_additiveInvariant_drift_of_weights_ne {R s : ℕ}
    (P : MultirateButcherTableau R s) {r₁ r₂ : Fin R} {i₀ : Fin s}
    (hne : (P.tableau r₁).weights i₀ ≠ (P.tableau r₂).weights i₀)
    (hc : P.HasSharedNodes) (hdist : ∀ j ≠ i₀, (P.tableau r₁).nodes j ≠ (P.tableau r₁).nodes i₀) :
    ∃ F : ℝ → (Fin R → ℝ) → (Fin R → ℝ),
      (∀ t U, (∑ r, F t U r) = 0) ∧ (∑ r, P.explicitStepNonauto F 0 1 0 r) ≠ 0 := by
  have hr12 : r₁ ≠ r₂ := fun h ↦ hne (congrArg (fun r ↦ (P.tableau r).weights i₀) h)
  let φ : ℝ → ℝ := fun t ↦ ∏ j ∈ Finset.univ.erase i₀, (t - (P.tableau r₁).nodes j)
  have hφ_ne : φ ((P.tableau r₁).nodes i₀) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr (hdist j (Finset.mem_erase.mp hj).1).symm
  have hφ_zero : ∀ j ≠ i₀, φ ((P.tableau r₁).nodes j) = 0 := fun j hj ↦
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (sub_self _)
  refine ⟨fun t _ r ↦ if r = r₁ then φ t else if r = r₂ then -(φ t) else 0,
    fun _ _ ↦ by simp [sum_pair_ite hr12], ?_⟩
  simp only [explicitStepNonauto_apply, stageOutNonauto_apply, Pi.zero_apply, zero_add,
    smul_eq_mul, one_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single i₀]
  · have hterm : ∀ r, (P.tableau r).weights i₀ * (if r = r₁ then φ ((P.tableau r).nodes i₀)
        else if r = r₂ then -(φ ((P.tableau r).nodes i₀)) else 0) =
        if r = r₁ then (P.tableau r₁).weights i₀ * φ ((P.tableau r₁).nodes i₀)
        else if r = r₂ then -((P.tableau r₂).weights i₀ * φ ((P.tableau r₁).nodes i₀)) else 0 :=
      fun r ↦ by
        rw [congrFun (hc r r₁) i₀]; by_cases h1 : r = r₁ <;> by_cases h2 : r = r₂ <;> simp_all
    simp_rw [hterm, sum_pair_ite hr12]
    rw [show (P.tableau r₁).weights i₀ * φ ((P.tableau r₁).nodes i₀) +
      -((P.tableau r₂).weights i₀ * φ ((P.tableau r₁).nodes i₀)) =
      ((P.tableau r₁).weights i₀ - (P.tableau r₂).weights i₀) * φ ((P.tableau r₁).nodes i₀) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hne) hφ_ne
  · intro j _ hj; refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [congrFun (hc r r₁) j, hφ_zero j hj]; simp
  · intro h; exact (h (Finset.mem_univ _)).elim

section KroneckerStability
variable {R s N : ℕ}
/-- Block-column Kronecker lift `v ⊗ I_N : Matrix (Fin s × Fin N) (Fin N) ℝ`. -/
def kroneckerColId (v : Fin s → ℝ) (N : ℕ) : Matrix (Fin s × Fin N) (Fin N) ℝ :=
  Matrix.of fun p n ↦ v p.1 * (1 : Matrix (Fin N) (Fin N) ℝ) p.2 n

lemma kroneckerColId_def (v : Fin s → ℝ) (N : ℕ) :
    kroneckerColId v N = Matrix.of fun p n ↦ v p.1 * (1 : Matrix (Fin N) (Fin N) ℝ) p.2 n := rfl

@[simp, grind =] lemma kroneckerColId_apply (v : Fin s → ℝ) (N : ℕ) (i : Fin s) (m n : Fin N) :
    kroneckerColId v N (i, m) n = v i * (1 : Matrix (Fin N) (Fin N) ℝ) m n := rfl

@[simp] private lemma kroneckerColId_ones_mulVec (u : Fin N → ℝ) :
    kroneckerColId (1 : Fin s → ℝ) N *ᵥ u = Function.uncurry (fun _ : Fin s ↦ u) := by
  ext ⟨i, m⟩; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

@[simp] private lemma transpose_kroneckerColId_mul_one_kronecker (v : Fin s → ℝ)
    (Z : Matrix (Fin N) (Fin N) ℝ) (m : Fin N) (j : Fin s) (n : Fin N) :
    ((kroneckerColId v N)ᵀ * ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Z)) m (j, n) = v j * Z m n := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single m]; · simp
    · intro k _ hkm; simp [hkm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hij; exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.one_apply, hij]
  · intro h; exact (h (Finset.mem_univ _)).elim
section PencilDefs
variable (P : MultirateButcherTableau R s) (Z : Fin R → Matrix (Fin N) (Fin N) ℝ)
/-- The Hundsdorfer–Steininger stage stability pencil `I_{sN} - ∑_r A^{(r)} ⊗ₖ Z^{(r)}`. -/
def kroneckerPencil : Matrix (Fin s × Fin N) (Fin s × Fin N) ℝ :=
  1 - ∑ r, (P.tableau r).matrix ⊗ₖ Z r

lemma kroneckerPencil_def : P.kroneckerPencil Z = 1 - ∑ r, (P.tableau r).matrix ⊗ₖ Z r := rfl

@[simp, grind =] lemma kroneckerPencil_apply (p q : Fin s × Fin N) : P.kroneckerPencil Z p q =
    (1 : Matrix (Fin s × Fin N) (Fin s × Fin N) ℝ) p q -
      ∑ r, (P.tableau r).matrix p.1 q.1 * Z r p.2 q.2 := by
  simp [kroneckerPencil_def, Matrix.sum_apply]

/-- Factorized Kronecker form `I_{sN} - ∑_r (A^{(r)} ⊗ I_N)(I_s ⊗ Z^{(r)})`. -/
theorem kroneckerPencil_eq_mul : P.kroneckerPencil Z = 1 - ∑ r,
    ((P.tableau r).matrix ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
      ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Z r) := by
  rw [kroneckerPencil_def]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- The Hundsdorfer–Steininger partitioned linear stability matrix, guarded by
`IsUnit (P.kroneckerPencil Z).det` and extended by `0` at poles. -/
noncomputable def kroneckerStabilityMatrix : Matrix (Fin N) (Fin N) ℝ :=
  have := Classical.propDecidable (IsUnit (P.kroneckerPencil Z).det)
  if IsUnit (P.kroneckerPencil Z).det then
    1 + (∑ r, (kroneckerColId (P.tableau r).weights N)ᵀ * ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Z r)) *
      (P.kroneckerPencil Z)⁻¹ * kroneckerColId 1 N else 0

lemma kroneckerStabilityMatrix_def : P.kroneckerStabilityMatrix Z =
    have := Classical.propDecidable (IsUnit (P.kroneckerPencil Z).det)
    if IsUnit (P.kroneckerPencil Z).det then
      1 + (∑ r, (kroneckerColId (P.tableau r).weights N)ᵀ *
          ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Z r)) *
        (P.kroneckerPencil Z)⁻¹ * kroneckerColId 1 N else 0 := rfl
end PencilDefs

@[simp, grind =] lemma kroneckerStabilityMatrix_of_det_eq_zero (P : MultirateButcherTableau R s)
    {Z : Fin R → Matrix (Fin N) (Fin N) ℝ} (h0 : (P.kroneckerPencil Z).det = 0) :
    P.kroneckerStabilityMatrix Z = 0 := by
  classical
  rw [kroneckerStabilityMatrix_def, ite_eq_right (by simp [h0])]

/-- For any explicit PRK tableau, `P.kroneckerPencil Z` is unipotent with determinant `1`. -/
theorem det_kroneckerPencil_of_isExplicit {P : MultirateButcherTableau R s} (hP : P.IsExplicit)
    (Z : Fin R → Matrix (Fin N) (Fin N) ℝ) : (P.kroneckerPencil Z).det = 1 := by
  let e : Fin s × Fin N ≃ Fin (s * N) := finProdFinEquiv
  let M : Matrix (Fin (s * N)) (Fin (s * N)) ℝ := Matrix.reindex e e (P.kroneckerPencil Z)
  have hlt : M.IsLowerTriangular := fun a b hab ↦ by
    have hab' : a < b := hab
    have hne : e.symm a ≠ e.symm b := fun h ↦ hab'.ne (e.symm.injective h)
    change P.kroneckerPencil Z (e.symm a) (e.symm b) = 0
    rw [kroneckerPencil_apply, Matrix.one_apply, ite_eq_right hne, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [(ButcherTableau.isExplicit_iff.mp (hP r)) _ _
        (Fin.le_def.mpr (Nat.div_le_div_right hab'.le)), zero_mul]
  rw [← Matrix.det_reindex_self e (P.kroneckerPencil Z)]; change M.det = 1
  rw [Matrix.det_of_isLowerTriangular M hlt]; refine Finset.prod_eq_one fun a _ ↦ ?_
  change P.kroneckerPencil Z (e.symm a) (e.symm a) = 1; rw [kroneckerPencil_apply]
  have h0 : (∑ r, (P.tableau r).matrix (e.symm a).1 (e.symm a).1 *
      Z r (e.symm a).2 (e.symm a).2) = 0 := Finset.sum_eq_zero fun r _ ↦ by
    rw [(ButcherTableau.isExplicit_iff.mp (hP r)) _ _ le_rfl, zero_mul]
  simp [h0]

private lemma sum_weighted_Z (coeff : Fin R → Fin s → ℝ) (B : Fin R → Matrix (Fin N) (Fin N) ℝ)
    (Y : Fin s → Fin N → ℝ) (dt : ℝ) (m : Fin N) :
    (∑ j : Fin s, ∑ n : Fin N, (∑ r : Fin R, coeff r j * (dt • B r) m n) * Y j n) =
      dt * ∑ r : Fin R, ∑ j : Fin s, coeff r j * (B r *ᵥ Y j) m := by
  have hterm : ∀ j, (∑ n, (∑ r, coeff r j * (dt • B r) m n) * Y j n) =
      ∑ r, dt * (coeff r j * (B r *ᵥ Y j) m) := fun j ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Hundsdorfer–Steininger Linear Step Agreement** on `U' = Λ U` with `Λ^{(r)} = I^{(r)} Λ`. -/
theorem kroneckerStabilityMatrix_mulVec_eq_explicitStep {P : MultirateButcherTableau R s}
    (hP : P.IsExplicit) (π : Fin N → Fin R) (Λ : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ)
    (U₀ : Fin N → ℝ) :
    let e := partitionEquiv π; let F := fun (_ : ℝ) v ↦ e (Λ *ᵥ e.symm v)
    P.kroneckerStabilityMatrix (fun r ↦ dt • (maskMatrix π r * Λ)) *ᵥ U₀ =
      e.symm (P.explicitStepNonauto F 0 dt (e U₀)) := by
  intro e F; classical
  let Z : Fin R → Matrix (Fin N) (Fin N) ℝ := fun r ↦ dt • (maskMatrix π r * Λ)
  have hu : IsUnit (P.kroneckerPencil Z).det := det_kroneckerPencil_of_isExplicit hP Z ▸ isUnit_one
  let Ystage : Fin s → Fin N → ℝ := fun i ↦ e.symm (P.explicitStagesNonauto F 0 dt (e U₀) i)
  have hpencil_Y : P.kroneckerPencil Z *ᵥ Function.uncurry Ystage =
      Function.uncurry (fun _ : Fin s ↦ U₀) := by
    ext ⟨i, m⟩
    have hi := congrFun (explicitStagesNonauto_eq_maskMatrix π P (fun _ u ↦ Λ *ᵥ u) 0 dt U₀ i) m
    dsimp only [Ystage] at hi ⊢
    have hsum_eq : (∑ r, ∑ j : Fin s,
        if j.1 < i.1 then (P.tableau r).matrix i j • (maskMatrix π r *ᵥ (Λ *ᵥ Ystage j)) else 0) =
        ∑ r, ∑ j, (P.tableau r).matrix i j • (maskMatrix π r *ᵥ (Λ *ᵥ Ystage j)) :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j.1 < i.1; · simp [hj]
        · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
          simp [hj, (ButcherTableau.isExplicit_iff.mp (hP r)) i j hij]
    rw [hsum_eq] at hi
    rw [kroneckerPencil_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Function.uncurry_apply_pair, Function.uncurry_apply_pair]
    have h2 : ((∑ r, (P.tableau r).matrix ⊗ₖ Z r) *ᵥ Function.uncurry Ystage) (i, m) =
        dt * ∑ r, ∑ j, (P.tableau r).matrix i j * ((maskMatrix π r * Λ) *ᵥ Ystage j) m := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.sum_apply,
        Matrix.kronecker_apply, Function.uncurry_apply_pair]
      exact sum_weighted_Z (fun r j ↦ (P.tableau r).matrix i j) (fun r ↦ maskMatrix π r * Λ)
        Ystage dt m
    rw [h2]; simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Matrix.mulVec_mulVec] at hi; linarith
  have hY_inv : (P.kroneckerPencil Z)⁻¹ *ᵥ Function.uncurry (fun _ : Fin s ↦ U₀) =
      Function.uncurry Ystage := by
    rw [← hpencil_Y, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [explicitStepNonauto_eq_maskMatrix π P (fun _ u ↦ Λ *ᵥ u) 0 dt U₀]
  change P.kroneckerStabilityMatrix Z *ᵥ U₀ = U₀ + dt • ∑ r, ∑ i,
    (P.tableau r).weights i • (maskMatrix π r *ᵥ (Λ *ᵥ Ystage i))
  rw [kroneckerStabilityMatrix_def, ite_eq_left hu, Matrix.add_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, kroneckerColId_ones_mulVec, ← Matrix.mulVec_mulVec, hY_inv]
  ext m; simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; congr 1
  simp_rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.sum_apply,
    transpose_kroneckerColId_mul_one_kronecker, Function.uncurry_apply_pair]
  exact sum_weighted_Z (fun r i ↦ (P.tableau r).weights i) (fun r ↦ maskMatrix π r * Λ) Ystage dt m
end KroneckerStability

section PartitionedSSP
variable {R : ℕ} {E : Fin R → Type*} [∀ r, AddCommGroup (E r)] [∀ r, Module ℝ (E r)]
/-- Componentwise partitioned Shu–Osher stage sequence `u^{(i)} ∈ ∏ r, E r`. -/
def partitionedShuOsherStages (α β : Fin R → ℕ → ℕ → ℝ) (F : (∀ r, E r) → (∀ r, E r))
    (dt : ℝ) (u₀ : ∀ r, E r) : ℕ → ∀ r, E r
  | 0 => u₀
  | i + 1 => fun r ↦ ∑ k : Fin (i + 1), (α r (i + 1) k • partitionedShuOsherStages α β F dt u₀ k r +
      (dt * β r (i + 1) k) • F (partitionedShuOsherStages α β F dt u₀ k) r)

@[simp, grind =] lemma partitionedShuOsherStages_zero (α β : Fin R → ℕ → ℕ → ℝ)
    (F : (∀ r, E r) → (∀ r, E r)) (dt : ℝ) (u₀ : ∀ r, E r) :
    partitionedShuOsherStages α β F dt u₀ 0 = u₀ := by rw [partitionedShuOsherStages]

@[simp, grind =] lemma partitionedShuOsherStages_succ (α β : Fin R → ℕ → ℕ → ℝ)
    (F : (∀ r, E r) → (∀ r, E r)) (dt : ℝ) (u₀ : ∀ r, E r) (i : ℕ) (r : Fin R) :
    partitionedShuOsherStages α β F dt u₀ (i + 1) r = ∑ k : Fin (i + 1),
      (α r (i + 1) k • partitionedShuOsherStages α β F dt u₀ k r +
        (dt * β r (i + 1) k) • F (partitionedShuOsherStages α β F dt u₀ k) r) := by
  rw [partitionedShuOsherStages]

private noncomputable def prkCflStep (α β : Fin R → ℕ → ℕ → ℝ) (dt : ℝ) (r : Fin R)
    (i : ℕ) (k : Fin i) : ℝ := if α r i k = 0 then 0 else dt * β r i k / α r i k

/-- **Partitioned Shu–Osher Convex-Functional SSP Theorem** under
`0 ≤ dt ≤ (min_r c_r^SSP) * dtFE`. -/
theorem partitionedShuOsher_convex_ssp [NeZero R]
    {J : ∀ r : Fin R, E r → ℝ} {F : (∀ r, E r) → (∀ r, E r)} {α β : Fin R → ℕ → ℕ → ℝ}
    {c_ssp : Fin R → ℝ} {dtFE dt : ℝ} {s : ℕ} (u₀ : ∀ r, E r) (hJ : ∀ r, ConvexOn ℝ Set.univ (J r))
    (hFE : ∀ τ ∈ Set.Icc 0 dtFE, ∀ U : ∀ r, E r, ∀ r, J r (U r + τ • F U r) ≤ J r (U r))
    (hssp : ∀ r, 0 < c_ssp r) (hα_nn : ∀ r i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α r i k)
    (hα_sum : ∀ r i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α r i k) = 1)
    (hβ_nn : ∀ r i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β r i k)
    (hcfl : ∀ r i, 1 ≤ i → i ≤ s → ∀ k : Fin i, c_ssp r * β r i k ≤ α r i k)
    (hdtFE : 0 ≤ dtFE) (hdt_nn : 0 ≤ dt)
    (hdt_le : dt ≤ Finset.univ.inf' Finset.univ_nonempty c_ssp * dtFE) :
    ∀ i ≤ s, (∀ r, J r (partitionedShuOsherStages α β F dt u₀ i r) ≤ J r (u₀ r)) ∧
      (∑ r, J r (partitionedShuOsherStages α β F dt u₀ i r)) ≤ ∑ r, J r (u₀ r) := by
  have hdt_r : ∀ r, dt ≤ c_ssp r * dtFE := fun r ↦
    hdt_le.trans (mul_le_mul_of_nonneg_right (Finset.inf'_le c_ssp (Finset.mem_univ r)) hdtFE)
  have hcomp : ∀ i ≤ s, ∀ r, J r (partitionedShuOsherStages α β F dt u₀ i r) ≤ J r (u₀ r) := by
    intro i hi; induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => simp
      | succ m =>
        intro r; let v : Fin (m + 1) → E r := fun k ↦ partitionedShuOsherStages α β F dt u₀ k r +
          prkCflStep α β dt r (m + 1) k • F (partitionedShuOsherStages α β F dt u₀ k) r
        have hstage : partitionedShuOsherStages α β F dt u₀ (m + 1) r =
            ∑ k : Fin (m + 1), α r (m + 1) k • v k :=
          (partitionedShuOsherStages_succ α β F dt u₀ m r).trans (Finset.sum_congr rfl fun k _ ↦ by
            by_cases hα0 : α r (m + 1) k = 0
            · have hβ0 : β r (m + 1) k = 0 := by
                nlinarith [hcfl r (m + 1) (Nat.succ_pos m) hi k, hssp r,
                  hβ_nn r (m + 1) (Nat.succ_pos m) hi k]
              simp [prkCflStep, v, hα0, hβ0]
            · simp only [prkCflStep, v, hα0, ↓reduceIte, smul_add, smul_smul]
              rw [mul_div_cancel₀ _ hα0])
        have hjensen := (hJ r).map_sum_le (fun k _ ↦ hα_nn r (m + 1) (Nat.succ_pos m) hi k)
          (hα_sum r (m + 1) (Nat.succ_pos m) hi) (p := v) (fun _ _ ↦ Set.mem_univ _)
        have hsum_le : (∑ k : Fin (m + 1), α r (m + 1) k • J r (v k)) ≤
            ∑ k : Fin (m + 1), α r (m + 1) k • J r (u₀ r) := Finset.sum_le_sum fun k _ ↦ by
          simp only [smul_eq_mul]
          rcases (hα_nn r (m + 1) (Nat.succ_pos m) hi k).eq_or_lt with hα0 | hα_pos
          · simp [← hα0]
          · have hmul : dt * β r (m + 1) k ≤ dtFE * α r (m + 1) k := by
              nlinarith [hdt_r r, hβ_nn r (m + 1) (Nat.succ_pos m) hi k,
                hcfl r (m + 1) (Nat.succ_pos m) hi k, hdtFE]
            have hτ : prkCflStep α β dt r (m + 1) k ∈ Set.Icc 0 dtFE := by
              simp only [prkCflStep, hα_pos.ne', ↓reduceIte, Set.mem_Icc]
              exact ⟨div_nonneg (mul_nonneg hdt_nn (hβ_nn r (m + 1) (Nat.succ_pos m) hi k))
                hα_pos.le, (div_le_iff₀ hα_pos).mpr hmul⟩
            exact mul_le_mul_of_nonneg_left ((hFE _ hτ _ r).trans
              (ih k.1 k.2 ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi)) r)) hα_pos.le
        rw [hstage]; refine hjensen.trans (hsum_le.trans_eq ?_)
        simp_rw [smul_eq_mul, ← Finset.sum_mul, hα_sum r (m + 1) (Nat.succ_pos m) hi, one_mul]
  exact fun i hi ↦ ⟨hcomp i hi, Finset.sum_le_sum fun r _ ↦ hcomp i hi r⟩
end PartitionedSSP
end MultirateButcherTableau
end NumericalAnalysis.RungeKutta

namespace ButcherTableau
section Kraaijevanger
variable {s : ℕ}
/-- Kraaijevanger algebraic absolute monotonicity of `T` at step ratio `r : ℝ`: `0 ≤ r`,
`I_s + r A` invertible, `(I_s + r A)⁻¹ A ≥ 0`, `(I_s + r A)⁻¹ 1 ≥ 0`, `bᵀ (I_s + r A)⁻¹ ≥ 0`,
and `r bᵀ (I_s + r A)⁻¹ 1 ≤ 1`. -/
def IsAbsolutelyMonotonicAt (T : ButcherTableau s) (r : ℝ) : Prop :=
  0 ≤ r ∧ IsUnit (1 + r • T.matrix).det ∧
    (∀ i j, 0 ≤ ((1 + r • T.matrix)⁻¹ * T.matrix) i j) ∧
    (∀ i, 0 ≤ ((1 + r • T.matrix)⁻¹ *ᵥ (1 : Fin s → ℝ)) i) ∧
    (∀ k, 0 ≤ Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹ k) ∧
    r * dotProduct (Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹) 1 ≤ 1

lemma isAbsolutelyMonotonicAt_def (T : ButcherTableau s) (r : ℝ) : T.IsAbsolutelyMonotonicAt r =
    (0 ≤ r ∧ IsUnit (1 + r • T.matrix).det ∧
      (∀ i j, 0 ≤ ((1 + r • T.matrix)⁻¹ * T.matrix) i j) ∧
      (∀ i, 0 ≤ ((1 + r • T.matrix)⁻¹ *ᵥ (1 : Fin s → ℝ)) i) ∧
      (∀ k, 0 ≤ Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹ k) ∧
      r * dotProduct (Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹) 1 ≤ 1) := rfl

@[simp, grind =] lemma isAbsolutelyMonotonicAt_iff {T : ButcherTableau s} {r : ℝ} :
    T.IsAbsolutelyMonotonicAt r ↔ 0 ≤ r ∧ IsUnit (1 + r • T.matrix).det ∧
      (∀ i j, 0 ≤ ((1 + r • T.matrix)⁻¹ * T.matrix) i j) ∧
      (∀ i, 0 ≤ ((1 + r • T.matrix)⁻¹ *ᵥ (1 : Fin s → ℝ)) i) ∧
      (∀ k, 0 ≤ Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹ k) ∧
      r * dotProduct (Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹) 1 ≤ 1 := Iff.rfl

private lemma explicit_matrix_pow_entry {T : ButcherTableau s} (hT : T.IsExplicit) :
    ∀ m : ℕ, ∀ i j : Fin s, i.1 < j.1 + m → (T.matrix ^ m) i j = 0 := by
  intro m; induction m with
  | zero =>
    intro i j hij; have hne : i ≠ j := fun h ↦ by subst h; omega
    change (1 : Matrix (Fin s) (Fin s) ℝ) i j = 0; rw [Matrix.one_apply, ite_eq_right hne]
  | succ k ih =>
    intro i j hij; change (T.matrix ^ k * T.matrix) i j = 0; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : l ≤ j; · exact mul_eq_zero_of_right _ (isExplicit_iff.mp hT l j hlj)
    · have hjl : j.1 < l.1 := not_le.mp (mt Fin.le_def.mpr hlj)
      exact mul_eq_zero_of_left (ih i l (by omega)) _

/-- An explicit `s`-stage Butcher tableau has nilpotent matrix `T.matrix ^ s = 0`. -/
theorem matrix_pow_eq_zero_of_isExplicit {T : ButcherTableau s} (hT : T.IsExplicit) :
    T.matrix ^ s = 0 := by ext i j; exact explicit_matrix_pow_entry hT s i j (by omega)

private lemma one_sub_inv_eq_geom_sum {K : Matrix (Fin s) (Fin s) ℝ} (hnil : K ^ s = 0) :
    (1 - K)⁻¹ = ∑ m ∈ Finset.range s, K ^ m := by
  refine Matrix.inv_eq_right_inv ?_; rw [sub_mul, one_mul, Finset.mul_sum]
  rw [show (∑ m ∈ Finset.range s, K * K ^ m) = ∑ m ∈ Finset.range s, K ^ (m + 1) from
    Finset.sum_congr rfl fun m _ ↦ (pow_succ' K m).symm, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun m ↦ K ^ m) s, hnil, pow_zero, sub_zero]

/-- Unipotency and Neumann inverse `(I_s + r A)⁻¹ = ∑_{m < s} (-r)^m A^m` for explicit `T`. -/
theorem pencil_inv_of_isExplicit {T : ButcherTableau s} (hT : T.IsExplicit) (r : ℝ) :
    (1 + r • T.matrix).det = 1 ∧
      (1 + r • T.matrix)⁻¹ = ∑ m ∈ Finset.range s, (-r) ^ m • T.matrix ^ m := by
  have hlt : (1 + r • T.matrix).IsLowerTriangular := fun i j hij ↦ by
    have hij_fin : i < j := hij; simp [hij_fin.ne, isExplicit_iff.mp hT i j hij_fin.le]
  have hdet : (1 + r • T.matrix).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hlt]
    exact Finset.prod_eq_one fun i _ ↦ by simp [isExplicit_iff.mp hT i i le_rfl]
  refine ⟨hdet, ?_⟩
  have hnil : ((-r) • T.matrix) ^ s = 0 := by
    rw [smul_pow, matrix_pow_eq_zero_of_isExplicit hT, smul_zero]
  rw [show 1 + r • T.matrix = 1 - (-r) • T.matrix by rw [neg_smul, sub_neg_eq_add],
    one_sub_inv_eq_geom_sum hnil]
  exact Finset.sum_congr rfl fun m _ ↦ smul_pow (-r) T.matrix m

private lemma continuous_finset_sum_real {α : Type*} (S : Finset α) {g : α → ℝ → ℝ}
    (hg : ∀ a ∈ S, Continuous (g a)) : Continuous (fun x ↦ ∑ a ∈ S, g a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a S)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma exists_pos_forall_Ioo_neg_of_eval_zero {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : g 0 < 0) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo 0 r₀, g r < 0 := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (hg.continuousAt.eventually (gt_mem_nhds h0))
  exact ⟨δ, hδ, fun r hr ↦ h (by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2)⟩

private lemma matrix_pow_nonneg {M : Matrix (Fin s) (Fin s) ℝ}
    (hM : ∀ p q, 0 ≤ M p q) : ∀ m : ℕ, ∀ p q, 0 ≤ (M ^ m) p q := by
  intro m; induction m with
  | zero => intro p q; by_cases hpq : p = q <;> simp [hpq]
  | succ m ih =>
    intro p q; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih p l) (hM l q)

/-- **Negative Matrix-Entry Obstruction**: if an explicit Butcher tableau has `a_{ik} < 0`
(in particular when `b_i > 0` and `a_{ik} < 0`), then `((I_s + r A)⁻¹ A)_{ik} < 0` (so
`(I_s + r A)⁻¹ A ≥ 0` fails) for every `r ∈ (0, r₁)` for some `r₁ > 0`. -/
theorem kraaijevanger_neg_matrix_refutes {T : ButcherTableau s} (hT : T.IsExplicit)
    {i k : Fin s} (ha : T.matrix i k < 0) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r ∈ Set.Ioo 0 r₁, ((1 + r • T.matrix)⁻¹ * T.matrix) i k < 0 ∧
      ¬ ∀ p q, 0 ≤ ((1 + r • T.matrix)⁻¹ * T.matrix) p q := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ s' =>
    let g : ℝ → ℝ := fun r ↦ ∑ m ∈ Finset.range (s' + 1), (-r) ^ m * (T.matrix ^ m * T.matrix) i k
    have hg_eq : ∀ r, ((1 + r • T.matrix)⁻¹ * T.matrix) i k = g r := fun r ↦ by
      rw [(pencil_inv_of_isExplicit hT r).2, Matrix.sum_mul, Matrix.sum_apply]; simp [g]
    have hg_cont : Continuous g := continuous_finset_sum_real _ fun m _ ↦
      (continuous_id.neg.pow m).mul continuous_const
    obtain ⟨r₁, hr₁, hneg⟩ :=
      exists_pos_forall_Ioo_neg_of_eval_zero hg_cont (by simp [g, Finset.sum_range_succ', ha])
    refine ⟨r₁, hr₁, fun r hr ↦ ?_⟩
    have hlt : ((1 + r • T.matrix)⁻¹ * T.matrix) i k < 0 := (hg_eq r).trans_lt (hneg r hr)
    exact ⟨hlt, fun hall ↦ not_le_of_gt hlt (hall i k)⟩

private lemma kraaijevanger_chain_step {T : ButcherTableau s}
    (hA : ∀ i j, 0 ≤ T.matrix i j) (hb : ∀ i, 0 ≤ T.weights i) :
    ∀ m : ℕ, ∀ k₀ : Fin s, 1 ≤ m → T.weights k₀ = 0 →
      Matrix.vecMul T.weights (T.matrix ^ m) k₀ ≠ 0 →
      ∃ k : Fin s, T.weights k = 0 ∧ 0 < Matrix.vecMul T.weights T.matrix k := by
  have hvec_nn : ∀ p : ℕ, ∀ j, 0 ≤ Matrix.vecMul T.weights (T.matrix ^ p) j := fun p j ↦ by
    rw [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (matrix_pow_nonneg hA p i j)
  intro m; induction m with
  | zero => intro _ hm; omega
  | succ n ih =>
    intro k₀ _ hk0 hne; cases n with
    | zero =>
      rw [pow_one] at hne
      exact ⟨k₀, hk0, lt_of_le_of_ne (by simpa using hvec_nn 1 k₀) (Ne.symm hne)⟩
    | succ d =>
      have hpos := lt_of_le_of_ne (hvec_nn (d + 2) k₀) (Ne.symm hne)
      rw [pow_succ, ← Matrix.vecMul_vecMul] at hpos
      obtain ⟨j, _, hj⟩ := ( by
        by_contra hall; push Not at hall
        have hle : Matrix.vecMul (Matrix.vecMul T.weights (T.matrix ^ (d + 1))) T.matrix k₀ ≤ 0 :=
          by rw [Matrix.vecMul, dotProduct]; exact Finset.sum_nonpos fun j hj ↦ hall j hj
        linarith : ∃ j ∈ Finset.univ,
          0 < Matrix.vecMul T.weights (T.matrix ^ (d + 1)) j * T.matrix j k₀)
      have hj1 := pos_of_mul_pos_left hj (hA j k₀)
      have hj2 := pos_of_mul_pos_right hj (hvec_nn (d + 1) j)
      rcases (hb j).eq_or_lt with hbj0 | hbj_pos
      · exact ih j (Nat.succ_pos d) hbj0.symm hj1.ne'
      · refine ⟨k₀, hk0, (mul_pos hbj_pos hj2).trans_le ?_⟩; rw [Matrix.vecMul, dotProduct]
        exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hb i) (hA i k₀)) (Finset.mem_univ j)

/-- **Active Zero-Weight Obstruction**: if an explicit Butcher tableau has `A ≥ 0`, `b ≥ 0`, and
an active zero-weight stage (`b_{k₀} = 0` and `(bᵀ A^m)_{k₀} ≠ 0` for `m ≥ 1`), then there is a
stage `k` with `b_k = 0` and `(bᵀ A)_k > 0`, and `(bᵀ (I_s + r A)⁻¹)_k < 0` on `(0, r₀)`. -/
theorem kraaijevanger_active_zero_weight_refutes {T : ButcherTableau s} (hT : T.IsExplicit)
    (hA : ∀ i j, 0 ≤ T.matrix i j) (hb : ∀ i, 0 ≤ T.weights i) {k₀ : Fin s} {m : ℕ} (hm : 1 ≤ m)
    (hk₀ : T.weights k₀ = 0) (hact : Matrix.vecMul T.weights (T.matrix ^ m) k₀ ≠ 0) :
    ∃ k : Fin s, T.weights k = 0 ∧ 0 < Matrix.vecMul T.weights T.matrix k ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r ∈ Set.Ioo 0 r₀, Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹ k < 0 := by
  obtain ⟨k, hk, hpos⟩ := kraaijevanger_chain_step hA hb m k₀ hm hk₀ hact
  cases s with
  | zero => exact Fin.elim0 k
  | succ s' =>
    cases s' with
    | zero =>
      have hk0 : T.matrix k k = 0 := isExplicit_iff.mp hT k k le_rfl
      rw [Fin.eq_zero k] at *; simp [Matrix.vecMul, dotProduct, hk0] at hpos
    | succ s'' =>
      let g : ℝ → ℝ := fun r ↦ -Matrix.vecMul T.weights T.matrix k -
        ∑ n ∈ Finset.range s'', (-r) ^ (n + 1) * Matrix.vecMul T.weights (T.matrix ^ (n + 1 + 1)) k
      have hg_cont : Continuous g := continuous_const.sub <| continuous_finset_sum_real _
        fun n _ ↦ (continuous_id.neg.pow (n + 1)).mul continuous_const
      obtain ⟨r₀, hr₀, hneg⟩ := exists_pos_forall_Ioo_neg_of_eval_zero hg_cont (by simp [g, hpos])
      refine ⟨k, hk, hpos, r₀, hr₀, fun r hr ↦ ?_⟩
      rw [(pencil_inv_of_isExplicit hT r).2, Matrix.vecMul_sum, Finset.sum_apply,
        Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, pow_zero, one_smul, pow_one, Matrix.vecMul_one, Matrix.vecMul_smul,
        Pi.smul_apply, smul_eq_mul, hk, add_zero]
      have hfac : (∑ x ∈ Finset.range s'',
          (-r) ^ (x + 1 + 1) * Matrix.vecMul T.weights (T.matrix ^ (x + 1 + 1)) k) +
          -r * Matrix.vecMul T.weights T.matrix k = r * g r := by
        dsimp only [g]; rw [mul_sub, Finset.mul_sum, show (∑ x ∈ Finset.range s'',
            (-r) ^ (x + 1 + 1) * Matrix.vecMul T.weights (T.matrix ^ (x + 1 + 1)) k) =
            -(∑ n ∈ Finset.range s'',
              r * ((-r) ^ (n + 1) * Matrix.vecMul T.weights (T.matrix ^ (n + 1 + 1)) k)) by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ' (-r) (n + 1)]; ring]; ring
      rw [hfac]; exact mul_neg_of_pos_of_neg hr.1 (hneg r hr)

/-- **Kraaijevanger Positive-Weight Necessity Theorem**: if an explicit Butcher tableau `T` is
algebraically absolutely monotonic on `(0, r*)` (`0 < r*`), then `A ≥ 0`, `b ≥ 0`, and every
active stage `k` (`b_k ≠ 0` or `∃ m ≥ 1, (bᵀ A^m)_k ≠ 0`) has strictly positive weight `0 < b_k`. -/
theorem kraaijevanger_positive_weights_necessary {T : ButcherTableau s} (hT : T.IsExplicit)
    {r_star : ℝ} (hr_pos : 0 < r_star) (hAM : ∀ r ∈ Set.Ioo 0 r_star, T.IsAbsolutelyMonotonicAt r) :
    (∀ i j, 0 ≤ T.matrix i j) ∧ (∀ i, 0 ≤ T.weights i) ∧
    (∀ k, (T.weights k ≠ 0 ∨ ∃ m : ℕ, 1 ≤ m ∧ Matrix.vecMul T.weights (T.matrix ^ m) k ≠ 0) →
      0 < T.weights k) := by
  have hr_half : r_star / 2 ∈ Set.Ioo 0 r_star := ⟨by linarith, by linarith⟩
  have hmid : ∀ {b : ℝ}, 0 < b → min (r_star / 2) (b / 2) ∈ Set.Ioo 0 r_star ∧
      min (r_star / 2) (b / 2) ∈ Set.Ioo 0 b := fun hb ↦
    ⟨⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩,
     ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩⟩
  have hA : ∀ i j, 0 ≤ T.matrix i j := fun i j ↦ by
    by_contra hlt; obtain ⟨r₁, hr₁, hneg⟩ := kraaijevanger_neg_matrix_refutes hT (lt_of_not_ge hlt)
    exact (hneg _ (hmid hr₁).2).2 (hAM _ (hmid hr₁).1).2.2.1
  have hb : ∀ i, 0 ≤ T.weights i := fun i ↦ by
    let r : ℝ := r_star / 2
    rw [show T.weights = Matrix.vecMul (Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹)
        (1 + r • T.matrix) by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (hAM r hr_half).2.1, Matrix.vecMul_one],
      Matrix.vecMul, dotProduct]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hAM r hr_half).2.2.2.2.1 j) ?_
    change 0 ≤ (1 + r • T.matrix) j i
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hr0 : 0 ≤ r := hr_half.1.le; have hAji : 0 ≤ T.matrix j i := hA j i
    by_cases hji : j = i <;> [rw [ite_eq_left hji]; rw [ite_eq_right hji]] <;> positivity
  refine ⟨hA, hb, fun k hk ↦ ?_⟩; rcases hk with hkne | ⟨m, hm, hact⟩
  · exact lt_of_le_of_ne (hb k) (Ne.symm hkne)
  · by_contra hle
    obtain ⟨k', _, _, r₀, hr₀, hneg⟩ := kraaijevanger_active_zero_weight_refutes hT hA hb hm
      (le_antisymm (not_lt.mp hle) (hb k)) hact
    linarith [(hAM _ (hmid hr₀).1).2.2.2.2.1 k', hneg _ (hmid hr₀).2]

/-- **Non-Autonomous `[0, 1]`-Preservation Obstruction for Active Zero Weights**: if an explicit
tableau has `A ≥ 0`, `b ≥ 0`, pairwise distinct abscissae, and an active zero-weight stage, then
for every `τFE > 0` and every step ratio `c_step > 0` there exist `α, β : ℝ → ℝ` with
`α t ≥ 0`, `β t ≥ 0`, `α t + β t ≤ τFE⁻¹` such that `f t u = α t * (1 - u) - β t * u` keeps
forward Euler inside `[0, 1]` on `[0, τFE]`, yet
`T.explicitStepNonauto f 0 (c_step * τFE) 0 < 0`. -/
theorem kraaijevanger_nonautonomous_interval_violation {T : ButcherTableau s} (hT : T.IsExplicit)
    (hA : ∀ i j, 0 ≤ T.matrix i j) (hb : ∀ i, 0 ≤ T.weights i) (hc_inj : Function.Injective T.nodes)
    {k₀ : Fin s} {m : ℕ} (hm : 1 ≤ m) (hk₀ : T.weights k₀ = 0)
    (hact : Matrix.vecMul T.weights (T.matrix ^ m) k₀ ≠ 0)
    {τFE c_step : ℝ} (hτFE : 0 < τFE) (hc_step : 0 < c_step) :
    ∃ (α β : ℝ → ℝ), (∀ t : ℝ, 0 ≤ α t ∧ 0 ≤ β t ∧ α t + β t ≤ τFE⁻¹) ∧
      (∀ t : ℝ, ∀ τ ∈ Set.Icc 0 τFE, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        u + τ * (α t * (1 - u) - β t * u) ∈ Set.Icc (0 : ℝ) 1) ∧
      T.explicitStepNonauto (fun t u ↦ α t * (1 - u) - β t * u) 0 (c_step * τFE) 0 < 0 := by
  classical
  obtain ⟨k, hk, hpos⟩ := kraaijevanger_chain_step hA hb m k₀ hm hk₀ hact
  let h : ℝ := c_step * τFE; have hh_pos : 0 < h := mul_pos hc_step hτFE
  let α : ℝ → ℝ := fun t ↦ if t = h * T.nodes k then τFE⁻¹ else 0
  let β_fn : ℝ → ℝ → ℝ := fun η t ↦ if ∃ j : Fin s, j ≠ k ∧ t = h * T.nodes j then η else 0
  let f : ℝ → ℝ → ℝ → ℝ := fun η t u ↦ α t * (1 - u) - β_fn η t * u
  let Y : ℝ → Fin s → ℝ := fun η ↦ T.explicitStagesNonauto (f η) 0 h 0
  have hnode_ne : ∀ {j : Fin s}, j ≠ k → h * T.nodes j ≠ h * T.nodes k :=
    fun hj heq ↦ hj (hc_inj (mul_left_cancel₀ hh_pos.ne' heq))
  have hf0_ne : ∀ {l : Fin s}, l ≠ k → ∀ u, f 0 (h * T.nodes l) u = 0 := fun hl u ↦ by
    simp [f, α, β_fn, hnode_ne hl]
  have hY0k : Y 0 k = 0 := by
    change T.explicitStagesNonauto (f 0) 0 h 0 k = 0
    rw [ButcherTableau.explicitStagesNonauto_apply, zero_add, smul_eq_mul]
    rw [Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j.1 < k.1
      · simp only [hj, ↓reduceIte, zero_add, smul_eq_mul, hf0_ne (Fin.lt_def.mpr hj).ne, mul_zero]
      · simp [hj], mul_zero]
  have hY_zero : ∀ j : Fin s, Y 0 j = c_step * T.matrix j k := fun j ↦ by
    have hexp : Y 0 j = h * ∑ l, if l.1 < j.1 then T.matrix j l * f 0 (h * T.nodes l) (Y 0 l)
        else 0 := by
      dsimp only [Y]; rw [ButcherTableau.explicitStagesNonauto_apply]; simp
    rw [hexp, Finset.sum_eq_single k
      (fun l _ hlk ↦ by by_cases hlj : l.1 < j.1 <;> simp [hlj, hf0_ne hlk])
      (fun hm_u ↦ (hm_u (Finset.mem_univ _)).elim)]
    by_cases hkj : k.1 < j.1
    · have hnot : ¬ ∃ j' : Fin s, j' ≠ k ∧ h * T.nodes k = h * T.nodes j' :=
        fun ⟨j', hj', heq⟩ ↦ hnode_ne hj' heq.symm
      have hfk : f 0 (h * T.nodes k) (Y 0 k) = τFE⁻¹ := by simp [f, α, β_fn, hY0k]
      rw [ite_eq_left hkj, hfk]; dsimp only [h]; field_simp [hτFE.ne']
    · simp [hkj, isExplicit_iff.mp hT j k (Fin.le_def.mpr (Nat.le_of_not_lt hkj))]
  have hY_cont : ∀ i : Fin s, Continuous (fun η ↦ Y η i) := by
    intro i; obtain ⟨n, hn⟩ := i; induction n using Nat.strong_induction_on with
    | ind n ih =>
      let idx : Fin s := ⟨n, hn⟩
      rw [show (fun η ↦ Y η idx) = fun η ↦ h * ∑ j : Fin s,
          if j.1 < idx.1 then T.matrix idx j * f η (h * T.nodes j) (Y η j) else 0 by
        ext η; dsimp only [Y]; rw [ButcherTableau.explicitStagesNonauto_apply]; simp]
      refine continuous_const.mul (continuous_finset_sum_real _ fun j _ ↦ ?_)
      by_cases hj : j.1 < idx.1
      · simp only [hj, ↓reduceIte]; refine continuous_const.mul ?_
        have hYj := ih j.1 hj j.2
        have hβ_eq : ∀ η, β_fn η (h * T.nodes j) =
            (if ∃ j' : Fin s, j' ≠ k ∧ h * T.nodes j = h * T.nodes j' then (1 : ℝ) else 0) * η :=
          fun η ↦ by
            by_cases hx : ∃ j' : Fin s, j' ≠ k ∧ h * T.nodes j = h * T.nodes j'
            · simp only [β_fn, ite_eq_left hx, one_mul]
            · simp only [β_fn, ite_eq_right hx, zero_mul]
        simp_rw [f, hβ_eq]
        exact (continuous_const.mul (continuous_const.sub hYj)).sub
          ((continuous_const.mul continuous_id).mul hYj)
      · simp only [hj, ↓reduceIte]; exact continuous_const
  let S : ℝ → ℝ := fun η ↦ ∑ i, T.weights i * Y η i
  have hS_cont : Continuous S :=
    continuous_finset_sum_real _ fun i _ ↦ continuous_const.mul (hY_cont i)
  have hS0 : 0 < S 0 := by
    rw [show S 0 = c_step * Matrix.vecMul T.weights T.matrix k by
      simp only [S, hY_zero, Matrix.vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]
    exact mul_pos hc_step hpos
  obtain ⟨r_s, hr_s, hS_neg⟩ :=
    exists_pos_forall_Ioo_neg_of_eval_zero hS_cont.neg (neg_lt_zero.mpr hS0)
  let η : ℝ := min τFE⁻¹ (r_s / 2); have hη_pos : 0 < η := lt_min (inv_pos.mpr hτFE) (by linarith)
  have hSη_pos : 0 < S η :=
    neg_lt_zero.mp <| hS_neg η ⟨hη_pos, (min_le_right _ _).trans_lt (by linarith)⟩
  have hbound : ∀ t, 0 ≤ α t ∧ 0 ≤ β_fn η t ∧ α t + β_fn η t ≤ τFE⁻¹ := fun t ↦ by
    by_cases htk : t = h * T.nodes k
    · have hnot : ¬ ∃ j : Fin s, j ≠ k ∧ t = h * T.nodes j :=
        fun ⟨j, hj, heq⟩ ↦ hnode_ne hj (htk.symm.trans heq).symm
      simp only [α, β_fn, ite_eq_left htk, ite_eq_right hnot, add_zero]
      exact ⟨inv_nonneg.mpr hτFE.le, le_rfl, le_rfl⟩
    · by_cases hex : ∃ j : Fin s, j ≠ k ∧ t = h * T.nodes j
      · simp only [α, β_fn, ite_eq_right htk, ite_eq_left hex, zero_add]
        exact ⟨le_rfl, hη_pos.le, min_le_left _ _⟩
      · simp only [α, β_fn, ite_eq_right htk, ite_eq_right hex, add_zero]
        exact ⟨le_rfl, le_rfl, inv_nonneg.mpr hτFE.le⟩
  refine ⟨α, β_fn η, hbound, fun t τ hτ u hu ↦ ?_, ?_⟩
  · have hb_t := hbound t
    have hcoeff : τ * (α t + β_fn η t) ≤ 1 :=
      (mul_le_mul hτ.2 hb_t.2.2 (add_nonneg hb_t.1 hb_t.2.1) hτFE.le).trans_eq
        (mul_inv_cancel₀ hτFE.ne')
    constructor <;> nlinarith [hb_t.1, hb_t.2.1, hτ.1, hu.1, hu.2,
      mul_nonneg (sub_nonneg.mpr hcoeff) hu.1,
      mul_nonneg (sub_nonneg.mpr hcoeff) (sub_nonneg.mpr hu.2)]
  · change T.explicitStepNonauto (f η) 0 h 0 < 0
    rw [ButcherTableau.explicitStepNonauto_eq_add_smul, zero_add, smul_eq_mul]
    simp_rw [smul_eq_mul]
    rw [show (∑ i, T.weights i * f η (0 + h * T.nodes i) (Y η i)) = -(η * S η) by
      dsimp only [S]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hik : i = k; · subst hik; simp [hk]
      · have hex : ∃ j : Fin s, j ≠ k ∧ h * T.nodes i = h * T.nodes j := ⟨i, hik, rfl⟩
        simp only [zero_add, f, α, β_fn, ite_eq_right (hnode_ne hik), zero_mul, zero_sub,
          ite_eq_left hex]; ring]
    exact mul_neg_of_pos_of_neg hh_pos (neg_lt_zero.mpr (mul_pos hη_pos hSη_pos))
end Kraaijevanger
end ButcherTableau
