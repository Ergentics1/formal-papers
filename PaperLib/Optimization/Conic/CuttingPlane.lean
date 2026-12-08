module

public import PaperLib.Analysis.Matrix.OperatorInterpolation
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Analysis.Matrix.PosDef

/-!
# Standard-Form SDP Duality, Eigenvalue Cutting Planes, and Rank-One SOS Certificates

This module develops standard equality-form semidefinite programming duality, polyhedral eigenvalue
cutting-plane outer approximations of the dual spectrahedron, dual-multiplier rank-one
sum-of-squares (SOS) primal certificates, and block-diagonal semidefinite decompositions on
`Matrix n n ℝ`:

1. **Standard-form primal and dual SDP**: slack matrix `Matrix.sdpSlack A C y`, objectives
   `Matrix.sdpPrimalObj C X` and `Matrix.sdpDualObj b y`, feasibility predicates
   `Matrix.IsSdpPrimalFeasible` and `Matrix.IsSdpDualFeasible`, convexity of feasible sets,
   duality gap identity `Matrix.sdp_duality_gap_eq`, weak duality `Matrix.sdp_weak_duality`,
   complementary slackness `Matrix.sdp_zero_gap_iff`, and zero-gap optimality certification
   `Matrix.sdp_optimal_of_zero_gap`.
2. **Eigenvalue cutting-plane polyhedral relaxation `(D_V)`**: cut feasibility
   `Matrix.IsCutFeasible A C V y`, diagonal initialization `Matrix.diagCutSet` with
   `Matrix.isCutFeasible_diagCutSet_iff`, outer approximation
   `Matrix.isCutFeasible_of_isSdpDualFeasible`, exactness on `Set.univ`
   `Matrix.isSdpDualFeasible_iff_isCutFeasible_univ`, monotonicity (`Matrix.isCutFeasible_anti`,
   `Matrix.sInf_cutFeasible_mono`, `Matrix.sInf_cutFeasible_le_sInf_sdpDualFeasible`), optimality
   certification `Matrix.isSdpDualOptimal_of_isCutOptimal_and_posSemidef`, and spectral separation
   (`Matrix.exists_min_unit_eigenvector_neg_of_not_posSemidef`,
   `Matrix.exists_unit_eigenvector_neg_eigenvalue_of_not_posSemidef`,
   `Matrix.exists_spectral_cut_of_not_isSdpDualFeasible`).
3. **Dual-multiplier rank-one SOS certificates and block-diagonal helpers**:
   `Matrix.posSemidef_vecMulVec_self`, weighted sum of rank-one outer products
   `Matrix.sumOfOuter`, `Matrix.posSemidef_sumOfOuter`, `Matrix.trace_mul_sumOfOuter`,
   `Matrix.isSdpPrimalFeasible_sumOfOuter_of_eq`, `Matrix.sum_mul_quad_le_sdpDualObj_of_sumOfOuter`,
   `Matrix.sum_mul_quad_le_sdpDualObj_of_isCutFeasible`, and block-diagonal PSD / trace identities
   (`Matrix.posSemidef_blockDiagonal_iff`, `Matrix.posSemidef_blockDiagonal'_iff`,
   `Matrix.trace_blockDiagonal_mul`, `Matrix.trace_blockDiagonal'_mul`,
   `Matrix.exists_blockDiagonal'_spectral_cut_of_block_not_posSemidef`).
4. **Nontrivial `Fin 2` witnesses**: an explicit `2 × 2` trace-normalized SDP with zero-gap
   primal–dual optima and rank-one SOS certificate
   (`Matrix.cutWitness_primal_dual_optimal_and_sos`), and a diagonal-feasible non-PSD slack
   separated in one step by its negative unit eigenvector
   (`Matrix.cutWitness_diag_relaxation_and_spectral_cut`).

## Main declarations

- `Matrix.sdpSlack`, `Matrix.sdpPrimalObj`, `Matrix.sdpDualObj`, `Matrix.IsSdpPrimalFeasible`,
  `Matrix.IsSdpDualFeasible`, `Matrix.isSymm_sdpSlack`, `Matrix.sdp_duality_gap_eq`,
  `Matrix.sdp_weak_duality`, `Matrix.sdp_zero_gap_iff`, `Matrix.sdp_optimal_of_zero_gap`.
- `Matrix.IsCutFeasible`, `Matrix.diagCutSet`, `Matrix.isCutFeasible_diagCutSet_iff`,
  `Matrix.isCutFeasible_of_isSdpDualFeasible`, `Matrix.isSdpDualFeasible_iff_isCutFeasible_univ`,
  `Matrix.isCutFeasible_anti`, `Matrix.sInf_cutFeasible_mono`,
  `Matrix.sInf_cutFeasible_le_sInf_sdpDualFeasible`,
  `Matrix.isSdpDualOptimal_of_isCutOptimal_and_posSemidef`,
  `Matrix.exists_unit_eigenvector_neg_eigenvalue_of_not_posSemidef`,
  `Matrix.exists_spectral_cut_of_not_isSdpDualFeasible`.
- `Matrix.posSemidef_vecMulVec_self`, `Matrix.sumOfOuter`, `Matrix.posSemidef_sumOfOuter`,
  `Matrix.trace_mul_sumOfOuter`,
  `Matrix.isSdpPrimalFeasible_sumOfOuter_of_eq`, `Matrix.sum_mul_quad_le_sdpDualObj_of_sumOfOuter`,
  `Matrix.posSemidef_blockDiagonal_iff`, `Matrix.posSemidef_blockDiagonal'_iff`,
  `Matrix.trace_blockDiagonal_mul`, `Matrix.trace_blockDiagonal'_mul`.
- `Matrix.cutWitness_primal_dual_optimal_and_sos`,
  `Matrix.cutWitness_diag_relaxation_and_spectral_cut`.
-/

@[expose] public section

namespace Matrix

/-! ### Standard-form primal and dual semidefinite programs -/

section StandardFormSdp
variable {n m : Type*} [Fintype m]

/-- Dual slack matrix $\sum_{i \in m} y_i A_i - C$ of a standard-form semidefinite program. -/
def sdpSlack (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ) : Matrix n n ℝ :=
  (∑ i : m, y i • A i) - C

/-- Definitional formula for `Matrix.sdpSlack`. -/
lemma sdpSlack_def (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ) :
    sdpSlack A C y = (∑ i : m, y i • A i) - C := rfl

/-- Entry `(j, k)` of `Matrix.sdpSlack A C y`. -/
@[simp, grind =] lemma sdpSlack_apply (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (j k : n) :
    sdpSlack A C y j k = (∑ i : m, y i * A i j k) - C j k := by
  simp [sdpSlack_def, Matrix.sum_apply]

/-- Evaluating `Matrix.sdpSlack A C` at `0` yields `-C`. -/
@[simp] lemma sdpSlack_zero (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) :
    sdpSlack A C 0 = -C := by
  simp [sdpSlack_def]

/-- Additive shift identity for `Matrix.sdpSlack`. -/
theorem sdpSlack_add (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y₁ y₂ : m → ℝ) :
    sdpSlack A C (y₁ + y₂) = sdpSlack A C y₁ + ∑ i : m, y₂ i • A i := by
  ext j k
  simp only [sdpSlack_apply, Pi.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  ring

/-- Difference of two dual slack matrices depends linearly on `y₁ - y₂`. -/
theorem sdpSlack_sub_sdpSlack (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y₁ y₂ : m → ℝ) :
    sdpSlack A C y₁ - sdpSlack A C y₂ = ∑ i : m, (y₁ i - y₂ i) • A i := by
  ext j k
  simp only [Matrix.sub_apply, sdpSlack_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib]
  ring

/-- `Matrix.sdpSlack A C` preserves affine combinations `a • y₁ + b • y₂` with `a + b = 1`. -/
theorem sdpSlack_affine_combo {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {y₁ y₂ : m → ℝ} {a b : ℝ} (hab : a + b = 1) :
    sdpSlack A C (a • y₁ + b • y₂) = a • sdpSlack A C y₁ + b • sdpSlack A C y₂ := by
  ext j k
  simp only [sdpSlack_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply]
  have hsum : ∑ i : m, (a * y₁ i + b * y₂ i) * A i j k =
      a * (∑ i : m, y₁ i * A i j k) + b * (∑ i : m, y₂ i * A i j k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  calc a * (∑ i : m, y₁ i * A i j k) + b * (∑ i : m, y₂ i * A i j k) - C j k
    _ = a * (∑ i : m, y₁ i * A i j k) + b * (∑ i : m, y₂ i * A i j k) - (a + b) * C j k := by
        rw [hab, one_mul]
    _ = a * ((∑ i : m, y₁ i * A i j k) - C j k) + b * ((∑ i : m, y₂ i * A i j k) - C j k) := by
        ring

/-- If every `A i` and `C` are symmetric, then `Matrix.sdpSlack A C y` is symmetric. -/
theorem isSymm_sdpSlack {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (y : m → ℝ) :
    (sdpSlack A C y).IsSymm := by
  rw [sdpSlack_def]
  refine Matrix.IsSymm.sub ?_ hC
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (hA i).eq]

/-- If every `A i` and `C` are symmetric, then `Matrix.sdpSlack A C y` is Hermitian. -/
theorem isHermitian_sdpSlack {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (y : m → ℝ) :
    (sdpSlack A C y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_sdpSlack hA hC y)

/-- Dual objective $\sum_{i \in m} b_i y_i$ of a standard-form semidefinite program. -/
def sdpDualObj (b y : m → ℝ) : ℝ :=
  ∑ i : m, b i * y i

/-- Definitional formula for `Matrix.sdpDualObj`. -/
lemma sdpDualObj_def (b y : m → ℝ) : sdpDualObj b y = ∑ i : m, b i * y i := rfl

/-- Evaluating `Matrix.sdpDualObj b` at `0` yields `0`. -/
@[simp] lemma sdpDualObj_zero_right (b : m → ℝ) : sdpDualObj b 0 = 0 := by simp [sdpDualObj_def]

/-- Evaluating `Matrix.sdpDualObj 0` at `y` yields `0`. -/
@[simp] lemma sdpDualObj_zero_left (y : m → ℝ) : sdpDualObj 0 y = 0 := by simp [sdpDualObj_def]

/-- Additivity of `Matrix.sdpDualObj` in the dual variable `y`. -/
lemma sdpDualObj_add_right (b y₁ y₂ : m → ℝ) :
    sdpDualObj b (y₁ + y₂) = sdpDualObj b y₁ + sdpDualObj b y₂ := by
  simp [sdpDualObj_def, mul_add, Finset.sum_add_distrib]

/-- Real homogeneity of `Matrix.sdpDualObj` in the dual variable `y`. -/
lemma sdpDualObj_smul_right (b : m → ℝ) (r : ℝ) (y : m → ℝ) :
    sdpDualObj b (r • y) = r * sdpDualObj b y := by
  simp only [sdpDualObj_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Dual feasibility for standard-form SDP `(D)`: the slack matrix `sdpSlack A C y` is positive
semidefinite. -/
def IsSdpDualFeasible (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ) : Prop :=
  (sdpSlack A C y).PosSemidef

/-- Definitional equality for `Matrix.IsSdpDualFeasible`. -/
lemma isSdpDualFeasible_def (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ) :
    IsSdpDualFeasible A C y = (sdpSlack A C y).PosSemidef := rfl

/-- Characterization of `Matrix.IsSdpDualFeasible` via positive semidefiniteness of `sdpSlack`. -/
@[simp, grind =] lemma isSdpDualFeasible_iff {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {y : m → ℝ} :
    IsSdpDualFeasible A C y ↔ (sdpSlack A C y).PosSemidef := .rfl

/-- The dual feasible set `{y | IsSdpDualFeasible A C y}` is convex. -/
theorem convex_isSdpDualFeasible (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) :
    Convex ℝ {y | IsSdpDualFeasible A C y} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isSdpDualFeasible_iff, sdpSlack_affine_combo hab]
  exact (hy₁.smul ha).add (hy₂.smul hb)

end StandardFormSdp

section StandardFormSdpPrimal
variable {n m : Type*} [Fintype n]

/-- Primal objective $\mathrm{tr}(C X)$ of a standard-form semidefinite program. -/
def sdpPrimalObj (C X : Matrix n n ℝ) : ℝ :=
  (C * X).trace

/-- Definitional formula for `Matrix.sdpPrimalObj`. -/
lemma sdpPrimalObj_def (C X : Matrix n n ℝ) : sdpPrimalObj C X = (C * X).trace := rfl

/-- Evaluating `Matrix.sdpPrimalObj C` at `0` yields `0`. -/
@[simp] lemma sdpPrimalObj_zero_right (C : Matrix n n ℝ) : sdpPrimalObj C 0 = 0 := by
  simp [sdpPrimalObj_def]

/-- Evaluating `Matrix.sdpPrimalObj 0` at `X` yields `0`. -/
@[simp] lemma sdpPrimalObj_zero_left (X : Matrix n n ℝ) : sdpPrimalObj 0 X = 0 := by
  simp [sdpPrimalObj_def]

/-- Additivity of `Matrix.sdpPrimalObj` in the primal matrix `X`. -/
lemma sdpPrimalObj_add_right (C X₁ X₂ : Matrix n n ℝ) :
    sdpPrimalObj C (X₁ + X₂) = sdpPrimalObj C X₁ + sdpPrimalObj C X₂ := by
  simp [sdpPrimalObj_def, Matrix.mul_add, Matrix.trace_add]

/-- Real homogeneity of `Matrix.sdpPrimalObj` in the primal matrix `X`. -/
lemma sdpPrimalObj_smul_right (C : Matrix n n ℝ) (r : ℝ) (X : Matrix n n ℝ) :
    sdpPrimalObj C (r • X) = r * sdpPrimalObj C X := by
  simp [sdpPrimalObj_def, Matrix.mul_smul, Matrix.trace_smul]

/-- Primal feasibility for standard-form SDP `(P)`: `X` is positive semidefinite and satisfies
`(A i * X).trace = b i` for every constraint index `i : m`. -/
def IsSdpPrimalFeasible (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) : Prop :=
  X.PosSemidef ∧ ∀ i : m, (A i * X).trace = b i

/-- Definitional equality for `Matrix.IsSdpPrimalFeasible`. -/
lemma isSdpPrimalFeasible_def (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) :
    IsSdpPrimalFeasible A b X = (X.PosSemidef ∧ ∀ i : m, (A i * X).trace = b i) := rfl

/-- Characterization of `Matrix.IsSdpPrimalFeasible`. -/
@[simp, grind =] lemma isSdpPrimalFeasible_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {X : Matrix n n ℝ} :
    IsSdpPrimalFeasible A b X ↔ X.PosSemidef ∧ ∀ i : m, (A i * X).trace = b i := .rfl

/-- The primal feasible set `{X | IsSdpPrimalFeasible A b X}` is convex. -/
theorem convex_isSdpPrimalFeasible (A : m → Matrix n n ℝ) (b : m → ℝ) :
    Convex ℝ {X | IsSdpPrimalFeasible A b X} := by
  intro X₁ hX₁ X₂ hX₂ a b' ha hb hab
  refine ⟨(hX₁.1.smul ha).add (hX₂.1.smul hb), fun i ↦ ?_⟩
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hX₁.2 i, hX₂.2 i]
  calc a * b i + b' * b i = (a + b') * b i := by ring
    _ = b i := by rw [hab, one_mul]

end StandardFormSdpPrimal

section StandardFormDuality
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Duality gap identity**: for any primal-feasible `X` and arbitrary dual vector `y`,
`sdpDualObj b y - sdpPrimalObj C X = (sdpSlack A C y * X).trace`. -/
theorem sdp_duality_gap_eq {A : m → Matrix n n ℝ} {b : m → ℝ} {X : Matrix n n ℝ}
    (hX : IsSdpPrimalFeasible A b X) (C : Matrix n n ℝ) (y : m → ℝ) :
    sdpDualObj b y - sdpPrimalObj C X = (sdpSlack A C y * X).trace := by
  rw [sdpSlack_def, Matrix.sub_mul, Matrix.trace_sub, Finset.sum_mul, Matrix.trace_sum,
    sdpDualObj_def, sdpPrimalObj_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hX.2 i, mul_comm]

/-- **Weak SDP duality**: every primal-feasible `X` and dual-feasible `y` satisfy
`sdpPrimalObj C X ≤ sdpDualObj b y`. -/
theorem sdp_weak_duality {A : m → Matrix n n ℝ} {b : m → ℝ} {C X : Matrix n n ℝ} {y : m → ℝ}
    (hX : IsSdpPrimalFeasible A b X) (hy : IsSdpDualFeasible A C y) :
    sdpPrimalObj C X ≤ sdpDualObj b y := by
  have hnn : 0 ≤ (sdpSlack A C y * X).trace := hy.trace_mul_nonneg hX.1
  linarith [sdp_duality_gap_eq hX C y]

/-- **Complementary slackness**: for primal-feasible `X` and dual-feasible `y`, zero duality gap
`sdpPrimalObj C X = sdpDualObj b y` holds if and only if `sdpSlack A C y * X = 0`. -/
theorem sdp_zero_gap_iff {A : m → Matrix n n ℝ} {b : m → ℝ} {C X : Matrix n n ℝ} {y : m → ℝ}
    (hX : IsSdpPrimalFeasible A b X) (hy : IsSdpDualFeasible A C y) :
    sdpPrimalObj C X = sdpDualObj b y ↔ sdpSlack A C y * X = 0 := by
  rw [← hy.trace_mul_eq_zero_iff hX.1, ← sdp_duality_gap_eq hX C y, sub_eq_zero, eq_comm]

/-- **Zero-gap optimality certification**: a primal-feasible `X` and dual-feasible `y` with
`sdpPrimalObj C X = sdpDualObj b y` are simultaneously primal optimal for `(P)` and dual optimal
for `(D)`. -/
theorem sdp_optimal_of_zero_gap {A : m → Matrix n n ℝ} {b : m → ℝ} {C X : Matrix n n ℝ} {y : m → ℝ}
    (hX : IsSdpPrimalFeasible A b X) (hy : IsSdpDualFeasible A C y)
    (hgap : sdpPrimalObj C X = sdpDualObj b y) :
    (∀ X', IsSdpPrimalFeasible A b X' → sdpPrimalObj C X' ≤ sdpPrimalObj C X) ∧
      (∀ y', IsSdpDualFeasible A C y' → sdpDualObj b y ≤ sdpDualObj b y') :=
  ⟨fun _ hX' ↦ (sdp_weak_duality hX' hy).trans_eq hgap.symm,
    fun _ hy' ↦ hgap.symm.trans_le (sdp_weak_duality hX hy')⟩

end StandardFormDuality

/-! ### Eigenvalue cutting-plane polyhedral relaxation `(D_V)` -/

section DiagCutSet

/-- Standard basis test-vector family `{e_j : j ∈ n}` generating the initial diagonal relaxation
of a standard-form dual SDP. -/
def diagCutSet (n : Type*) [DecidableEq n] : Set (n → ℝ) :=
  Set.range (fun j : n ↦ Pi.single j (1 : ℝ))

/-- Definitional set equality for `Matrix.diagCutSet`. -/
lemma diagCutSet_def (n : Type*) [DecidableEq n] :
    diagCutSet n = Set.range (fun j : n ↦ Pi.single j (1 : ℝ)) := rfl

/-- Membership in `Matrix.diagCutSet n` means being a standard basis vector `Pi.single j 1`. -/
@[simp, grind =] lemma mem_diagCutSet_iff {n : Type*} [DecidableEq n] {v : n → ℝ} :
    v ∈ diagCutSet n ↔ ∃ j : n, Pi.single j (1 : ℝ) = v := .rfl

end DiagCutSet

section CuttingPlaneRelaxation
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Feasibility of `y : m → ℝ` in the cutting-plane polyhedral relaxation `(D_V)` defined by test
vectors `V : Set (n → ℝ)`: every `v ∈ V` satisfies `0 ≤ v ⬝ᵥ (sdpSlack A C y *ᵥ v)`. -/
def IsCutFeasible (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (V : Set (n → ℝ)) (y : m → ℝ) : Prop :=
  ∀ v ∈ V, 0 ≤ dotProduct v ((sdpSlack A C y).mulVec v)

/-- Definitional equality for `Matrix.IsCutFeasible`. -/
lemma isCutFeasible_def (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (V : Set (n → ℝ)) (y : m → ℝ) :
    IsCutFeasible A C V y = ∀ v ∈ V, 0 ≤ dotProduct v ((sdpSlack A C y).mulVec v) := rfl

/-- Characterization of `Matrix.IsCutFeasible`. -/
@[simp, grind =] lemma isCutFeasible_iff {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {V : Set (n → ℝ)} {y : m → ℝ} :
    IsCutFeasible A C V y ↔ ∀ v ∈ V, 0 ≤ dotProduct v ((sdpSlack A C y).mulVec v) := .rfl

/-- Every `y : m → ℝ` is feasible for the empty cut set `∅`. -/
lemma isCutFeasible_empty (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ) :
    IsCutFeasible A C ∅ y := by simp [isCutFeasible_iff]

/-- Inserting a cut vector `v` into `V` adds the linear inequality
`0 ≤ v ⬝ᵥ (sdpSlack A C y *ᵥ v)`. -/
lemma isCutFeasible_insert_iff {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {v : n → ℝ} {V : Set (n → ℝ)} {y : m → ℝ} :
    IsCutFeasible A C (insert v V) y ↔
      0 ≤ dotProduct v ((sdpSlack A C y).mulVec v) ∧ IsCutFeasible A C V y := by
  simp [isCutFeasible_iff]

/-- Cut feasibility over a union `V₁ ∪ V₂` is the conjunction of cut feasibility on `V₁` and
`V₂`. -/
lemma isCutFeasible_union_iff {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {V₁ V₂ : Set (n → ℝ)} {y : m → ℝ} :
    IsCutFeasible A C (V₁ ∪ V₂) y ↔ IsCutFeasible A C V₁ y ∧ IsCutFeasible A C V₂ y := by
  simp only [isCutFeasible_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun v hv ↦ h v (.inl hv), fun v hv ↦ h v (.inr hv)⟩,
    fun ⟨h₁, h₂⟩ v hv ↦ hv.elim (h₁ v) (h₂ v)⟩

/-- Explicit linear expansion of a cutting-plane constraint in the dual variables `y`:
`v ⬝ᵥ (sdpSlack A C y *ᵥ v) = (∑ i, y i * (v ⬝ᵥ (A i *ᵥ v))) - v ⬝ᵥ (C *ᵥ v)`. -/
theorem dotProduct_sdpSlack_mulVec (A : m → Matrix n n ℝ) (C : Matrix n n ℝ)
    (y : m → ℝ) (v : n → ℝ) :
    dotProduct v ((sdpSlack A C y).mulVec v) =
      (∑ i : m, y i * dotProduct v ((A i).mulVec v)) - dotProduct v (C.mulVec v) := by
  rw [sdpSlack_def, Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  calc dotProduct v ((∑ i : m, y i • A i).mulVec v)
    _ = ∑ j : n, v j * ∑ k : n, (∑ i : m, y i * A i j k) * v k := by
        simp [dotProduct, Matrix.mulVec, Matrix.sum_apply]
    _ = ∑ j : n, ∑ i : m, y i * (v j * ∑ k : n, A i j k * v k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : m, y i * dotProduct v ((A i).mulVec v) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- The cutting-plane relaxation feasible set `{y | IsCutFeasible A C V y}` is convex. -/
theorem convex_isCutFeasible (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (V : Set (n → ℝ)) :
    Convex ℝ {y | IsCutFeasible A C V y} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab v hv
  rw [sdpSlack_affine_combo hab, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hy₁ v hv)) (mul_nonneg hb (hy₂ v hv))

/-- Cutting-plane feasibility for `Matrix.diagCutSet n` is equivalent to nonnegativity of every
diagonal entry of `sdpSlack A C y`. -/
theorem isCutFeasible_diagCutSet_iff [DecidableEq n] {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {y : m → ℝ} :
    IsCutFeasible A C (diagCutSet n) y ↔ ∀ j : n, 0 ≤ sdpSlack A C y j j := by
  simp only [isCutFeasible_iff, mem_diagCutSet_iff, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun j ↦ ?_
  have hdiag :
      dotProduct (Pi.single j (1 : ℝ)) ((sdpSlack A C y).mulVec (Pi.single j (1 : ℝ))) =
        sdpSlack A C y j j := by simp [Matrix.mulVec_single]
  rw [hdiag]

/-- **Outer approximation (soundness)**: every SDP-dual feasible `y` is feasible for `(D_V)` for
every set of test vectors `V`. -/
theorem isCutFeasible_of_isSdpDualFeasible {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {y : m → ℝ} (hy : IsSdpDualFeasible A C y) (V : Set (n → ℝ)) :
    IsCutFeasible A C V y := by
  intro v _
  simpa only [star_trivial] using hy.dotProduct_mulVec_nonneg v

/-- **Exact equivalence at `Set.univ`**: when `A i` and `C` are symmetric, SDP dual feasibility is
equivalent to cut feasibility over all vectors `v ∈ Set.univ`. -/
theorem isSdpDualFeasible_iff_isCutFeasible_univ {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (y : m → ℝ) :
    IsSdpDualFeasible A C y ↔ IsCutFeasible A C Set.univ y := by
  rw [isSdpDualFeasible_iff, Matrix.posSemidef_iff_dotProduct_mulVec, isCutFeasible_iff]
  refine ⟨fun ⟨_, h⟩ v _ ↦ by simpa only [star_trivial] using h v,
    fun h ↦ ⟨isHermitian_sdpSlack hA hC y, fun v ↦ by simpa only [star_trivial] using h v trivial⟩⟩

/-- **Antitonicity of relaxation feasible sets**: enlarging the cut family `V₁ ⊆ V₂` shrinks the
feasible set (`IsCutFeasible A C V₂ y → IsCutFeasible A C V₁ y`). -/
theorem isCutFeasible_anti {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {V₁ V₂ : Set (n → ℝ)} (hV : V₁ ⊆ V₂) {y : m → ℝ} (hy : IsCutFeasible A C V₂ y) :
    IsCutFeasible A C V₁ y :=
  fun v hv ↦ hy v (hV hv)

/-- **Monotonicity of relaxation lower bounds**: enlarging `V₁ ⊆ V₂` increases (non-strictly) the
infimal dual objective over the cutting-plane relaxation. -/
theorem sInf_cutFeasible_mono {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ}
    {V₁ V₂ : Set (n → ℝ)} (hV : V₁ ⊆ V₂)
    (hne : {y | IsCutFeasible A C V₂ y}.Nonempty)
    (hbdd : BddBelow (sdpDualObj b '' {y | IsCutFeasible A C V₁ y})) :
    sInf (sdpDualObj b '' {y | IsCutFeasible A C V₁ y}) ≤
      sInf (sdpDualObj b '' {y | IsCutFeasible A C V₂ y}) :=
  csInf_le_csInf hbdd (hne.image _) (Set.image_mono fun _ hy ↦ isCutFeasible_anti hV hy)

/-- **Relaxation lower-bound inequality**: the infimal objective of `(D_V)` is a lower bound on the
infimal objective of the exact dual SDP `(D)`. -/
theorem sInf_cutFeasible_le_sInf_sdpDualFeasible {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {V : Set (n → ℝ)}
    (hne : {y | IsSdpDualFeasible A C y}.Nonempty)
    (hbdd : BddBelow (sdpDualObj b '' {y | IsCutFeasible A C V y})) :
    sInf (sdpDualObj b '' {y | IsCutFeasible A C V y}) ≤
      sInf (sdpDualObj b '' {y | IsSdpDualFeasible A C y}) :=
  csInf_le_csInf hbdd (hne.image _)
    (Set.image_mono fun _ hy ↦ isCutFeasible_of_isSdpDualFeasible hy V)

/-- **Optimality certification**: if `y` minimizes `sdpDualObj b` over the relaxation `(D_V)` and
its slack matrix `sdpSlack A C y` is positive semidefinite, then `y` is SDP dual optimal. -/
theorem isSdpDualOptimal_of_isCutOptimal_and_posSemidef {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {V : Set (n → ℝ)} {y : m → ℝ}
    (hmin : ∀ y', IsCutFeasible A C V y' → sdpDualObj b y ≤ sdpDualObj b y')
    (hpsd : (sdpSlack A C y).PosSemidef) :
    IsSdpDualFeasible A C y ∧ ∀ y', IsSdpDualFeasible A C y' → sdpDualObj b y ≤ sdpDualObj b y' :=
  ⟨hpsd, fun y' hy' ↦ hmin y' (isCutFeasible_of_isSdpDualFeasible hy' V)⟩

/-- **Minimum-eigenvalue spectral separation**: any real symmetric matrix `M` that is not positive
semidefinite admits a smallest eigenvalue `lam < 0` and a unit eigenvector `v` (`v ⬝ᵥ v = 1`) such
that `M *ᵥ v = lam • v`, `v ⬝ᵥ (M *ᵥ v) = lam`, and `lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w)` for all
`w : n → ℝ`. -/
theorem exists_min_unit_eigenvector_neg_of_not_posSemidef {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hnot : ¬ M.PosSemidef) :
    ∃ (lam : ℝ) (v : n → ℝ),
      lam < 0 ∧ dotProduct v v = 1 ∧ M.mulVec v = lam • v ∧
        dotProduct v (M.mulVec v) = lam ∧
        ∀ w : n → ℝ, lam * dotProduct w w ≤ dotProduct w (M.mulVec w) := by
  classical
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hex : ∃ i : n, hH.eigenvalues i < 0 := by
    by_contra! hall
    exact hnot (hH.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨iMin, -, hiMin⟩ :=
    Finset.exists_min_image Finset.univ hH.eigenvalues ⟨i₀, Finset.mem_univ i₀⟩
  let lam : ℝ := hH.eigenvalues iMin
  let u : EuclideanSpace ℝ n := hH.eigenvectorBasis iMin
  let v : n → ℝ := u.ofLp
  have hlam : lam < 0 := lt_of_le_of_lt (hiMin i₀ (Finset.mem_univ i₀)) hi₀
  have hv1 : dotProduct v v = 1 := by
    have hnorm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 iMin
    have hinner : inner ℝ u u = dotProduct v v := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [v, sq]
    rw [← hinner, real_inner_self_eq_norm_sq, hnorm, one_pow]
  have heig : M.mulVec v = lam • v := hH.mulVec_eigenvectorBasis iMin
  have hquad : dotProduct v (M.mulVec v) = lam := by
    rw [heig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
  refine ⟨lam, v, hlam, hv1, heig, hquad, fun w ↦ ?_⟩
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hshift_eq : M - lam • (1 : Matrix n n ℝ) =
      U * Matrix.diagonal (fun j ↦ hH.eigenvalues j - lam) * Uᴴ := by
    have hspec := hH.spectral_theorem
    have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hdiag : Matrix.diagonal (fun j : n ↦ hH.eigenvalues j - lam) =
        Matrix.diagonal hH.eigenvalues - lam • (1 : Matrix n n ℝ) := by
      ext j k; by_cases hjk : j = k <;> simp [hjk]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU]
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp] using
      congrArg (· - lam • (1 : Matrix n n ℝ)) hspec
  have hshift : (M - lam • (1 : Matrix n n ℝ)).PosSemidef := by
    rw [hshift_eq]
    have hd : (Matrix.diagonal (fun j : n ↦ hH.eigenvalues j - lam)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun j ↦ sub_nonneg.mpr (hiMin j (Finset.mem_univ j))
    exact hd.mul_mul_conjTranspose_same U
  have hq := hshift.dotProduct_mulVec_nonneg w
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hq
  linarith

/-- **Spectral separation (eigenvalue cut theorem)**: any real symmetric matrix `M` that is not
positive semidefinite admits a negative eigenvalue `lam < 0` and unit eigenvector `v`
(`dotProduct v v = 1`) with `M.mulVec v = lam • v` and `dotProduct v (M.mulVec v) = lam`. -/
theorem exists_unit_eigenvector_neg_eigenvalue_of_not_posSemidef {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hnot : ¬ M.PosSemidef) :
    ∃ (lam : ℝ) (v : n → ℝ),
      lam < 0 ∧ dotProduct v v = 1 ∧ M.mulVec v = lam • v ∧ dotProduct v (M.mulVec v) = lam := by
  obtain ⟨lam, v, hlam, hv1, heig, hquad, -⟩ :=
    exists_min_unit_eigenvector_neg_of_not_posSemidef hM hnot
  exact ⟨lam, v, hlam, hv1, heig, hquad⟩

/-- **Strict spectral cutting-plane separation**: if `y` is not SDP dual feasible (with symmetric
`A i` and `C`), there exists a unit eigenvector `v` of `sdpSlack A C y` with negative eigenvalue
`lam < 0` that strictly cuts off `y` from `insert v V` while preserving every SDP-dual feasible
`y'`. -/
theorem exists_spectral_cut_of_not_isSdpDualFeasible {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (V : Set (n → ℝ)) {y : m → ℝ}
    (hnot : ¬ IsSdpDualFeasible A C y) :
    ∃ (lam : ℝ) (v : n → ℝ),
      lam < 0 ∧ dotProduct v v = 1 ∧ (sdpSlack A C y).mulVec v = lam • v ∧
        ¬ IsCutFeasible A C (insert v V) y ∧
        (∀ y', IsSdpDualFeasible A C y' → IsCutFeasible A C (insert v V) y') := by
  obtain ⟨lam, v, hlam, hv1, heig, hquad⟩ :=
    exists_unit_eigenvector_neg_eigenvalue_of_not_posSemidef (isSymm_sdpSlack hA hC y) hnot
  refine ⟨lam, v, hlam, hv1, heig, ?_, fun y' hy' ↦ isCutFeasible_of_isSdpDualFeasible hy' _⟩
  intro hcut
  linarith [hcut v (Set.mem_insert v V)]

end CuttingPlaneRelaxation

/-! ### Dual-multiplier rank-one SOS certificates and block-diagonal PSD helpers -/

section RankOneSosBasic
variable {n ι : Type*}

/-- Every real rank-one outer product `Matrix.vecMulVec v v` is positive semidefinite. -/
theorem posSemidef_vecMulVec_self (v : n → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v

/-- Weighted sum of rank-one outer products $\sum_{j \in \iota} \mu_j v_j v_j^\top$. -/
def sumOfOuter [Fintype ι] (μ : ι → ℝ) (v : ι → (n → ℝ)) : Matrix n n ℝ :=
  ∑ j : ι, μ j • Matrix.vecMulVec (v j) (v j)

/-- Definitional formula for `Matrix.sumOfOuter`. -/
lemma sumOfOuter_def [Fintype ι] (μ : ι → ℝ) (v : ι → (n → ℝ)) :
    sumOfOuter μ v = ∑ j : ι, μ j • Matrix.vecMulVec (v j) (v j) := rfl

/-- Entry `(k, l)` of `Matrix.sumOfOuter μ v`. -/
@[simp, grind =] lemma sumOfOuter_apply [Fintype ι] (μ : ι → ℝ) (v : ι → (n → ℝ)) (k l : n) :
    sumOfOuter μ v k l = ∑ j : ι, μ j * (v j k * v j l) := by
  simp [sumOfOuter_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `Matrix.sumOfOuter` with zero weights equals `0`. -/
@[simp] lemma sumOfOuter_zero [Fintype ι] (v : ι → (n → ℝ)) :
    sumOfOuter (0 : ι → ℝ) v = 0 := by simp [sumOfOuter_def]

/-- Every `Matrix.sumOfOuter μ v` is symmetric. -/
theorem isSymm_sumOfOuter [Fintype ι] (μ : ι → ℝ) (v : ι → (n → ℝ)) :
    (sumOfOuter μ v).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, sumOfOuter_apply, mul_comm (v _ l)]

/-- A nonnegatively weighted sum of rank-one outer products `Matrix.sumOfOuter μ v` is positive
semidefinite. -/
theorem posSemidef_sumOfOuter [Fintype ι] {μ : ι → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    (v : ι → (n → ℝ)) :
    (sumOfOuter μ v).PosSemidef := by
  rw [sumOfOuter_def]
  exact Matrix.posSemidef_sum Finset.univ fun j _ ↦ (posSemidef_vecMulVec_self (v j)).smul (hμ j)

end RankOneSosBasic

section RankOneSosTrace
variable {n m ι : Type*} [Fintype n]

/-- Trace pairing of `M` with `Matrix.sumOfOuter μ v` equals the weighted sum of quadratic forms
`∑ j, μ j * (v j ⬝ᵥ (M *ᵥ v j))`. -/
theorem trace_mul_sumOfOuter [Fintype ι] (M : Matrix n n ℝ) (μ : ι → ℝ) (v : ι → (n → ℝ)) :
    (M * sumOfOuter μ v).trace = ∑ j : ι, μ j * dotProduct (v j) (M.mulVec (v j)) := by
  rw [sumOfOuter_def, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec]

/-- **Rank-one SOS primal feasibility**: nonnegative weights `μ : ι → ℝ` and vectors
`v : ι → (n → ℝ)` matching the constraint moments `∑ j, μ j * (v j ⬝ᵥ (A i *ᵥ v j)) = b i`
produce a primal-feasible SDP matrix `sumOfOuter μ v`. -/
theorem isSdpPrimalFeasible_sumOfOuter_of_eq [Fintype ι] {A : m → Matrix n n ℝ} {b : m → ℝ}
    {μ : ι → ℝ} {v : ι → (n → ℝ)} (hμ : ∀ j, 0 ≤ μ j)
    (heq : ∀ i : m, ∑ j : ι, μ j * dotProduct (v j) ((A i).mulVec (v j)) = b i) :
    IsSdpPrimalFeasible A b (sumOfOuter μ v) :=
  ⟨posSemidef_sumOfOuter hμ v, fun i ↦ by rw [trace_mul_sumOfOuter, heq i]⟩

/-- **Cutting-plane LP dual certificate**: nonnegative multipliers `μ` on cut vectors `v j ∈ V`
matching the right-hand side `b` certify `∑ j, μ j * (v j ⬝ᵥ (C *ᵥ v j)) ≤ sdpDualObj b y` for
every cut-feasible `y` of `(D_V)`. -/
theorem sum_mul_quad_le_sdpDualObj_of_isCutFeasible [Fintype m] [Fintype ι]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {V : Set (n → ℝ)}
    {μ : ι → ℝ} {v : ι → (n → ℝ)} (hμ : ∀ j, 0 ≤ μ j)
    (heq : ∀ i : m, ∑ j : ι, μ j * dotProduct (v j) ((A i).mulVec (v j)) = b i)
    (hv : ∀ j, v j ∈ V) {y : m → ℝ} (hy : IsCutFeasible A C V y) :
    ∑ j : ι, μ j * dotProduct (v j) (C.mulVec (v j)) ≤ sdpDualObj b y := by
  have hnn : 0 ≤ ∑ j : ι, μ j * dotProduct (v j) ((sdpSlack A C y).mulVec (v j)) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ j) (hy (v j) (hv j))
  have hexp : ∑ j : ι, μ j * dotProduct (v j) ((sdpSlack A C y).mulVec (v j)) =
      sdpDualObj b y - ∑ j : ι, μ j * dotProduct (v j) (C.mulVec (v j)) := by
    rw [← trace_mul_sumOfOuter, ← trace_mul_sumOfOuter,
      ← sdp_duality_gap_eq (isSdpPrimalFeasible_sumOfOuter_of_eq hμ heq) C y, sdpPrimalObj_def]
  linarith

/-- **Dual-multiplier rank-one SOS certificate**: nonnegative weights `μ` and vectors `v` matching
the constraint right-hand side `b` certify `∑ j, μ j * (v j ⬝ᵥ (C *ᵥ v j)) ≤ sdpDualObj b y` for
every SDP-dual feasible `y`. -/
theorem sum_mul_quad_le_sdpDualObj_of_sumOfOuter [Fintype m] [Fintype ι]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ}
    {μ : ι → ℝ} {v : ι → (n → ℝ)} (hμ : ∀ j, 0 ≤ μ j)
    (heq : ∀ i : m, ∑ j : ι, μ j * dotProduct (v j) ((A i).mulVec (v j)) = b i)
    {y : m → ℝ} (hy : IsSdpDualFeasible A C y) :
    ∑ j : ι, μ j * dotProduct (v j) (C.mulVec (v j)) ≤ sdpDualObj b y :=
  sum_mul_quad_le_sdpDualObj_of_isCutFeasible hμ heq (fun _ ↦ Set.mem_univ _)
    (isCutFeasible_of_isSdpDualFeasible hy Set.univ)

end RankOneSosTrace

section BlockDiagonalPsd

/-- A uniform block-diagonal real matrix `Matrix.blockDiagonal B` is positive semidefinite if and
only if every diagonal block `B i` is positive semidefinite. -/
theorem posSemidef_blockDiagonal_iff {ι n : Type*} [DecidableEq ι] [Finite ι] [Finite n]
    {B : ι → Matrix n n ℝ} :
    (Matrix.blockDiagonal B).PosSemidef ↔ ∀ i : ι, (B i).PosSemidef := by
  cases nonempty_fintype ι
  cases nonempty_fintype n
  refine ⟨fun hB i ↦ ?_, fun hB ↦ ?_⟩
  · have hsub : (Matrix.blockDiagonal B).submatrix (fun j ↦ (j, i)) (fun j ↦ (j, i)) = B i := by
      ext j k; exact Matrix.blockDiagonal_apply_eq B j k i
    exact hsub ▸ hB.submatrix (fun j ↦ (j, i))
  · have hH : (Matrix.blockDiagonal B).IsHermitian :=
      Matrix.isHermitian_blockDiagonal_iff.mpr fun i ↦ (hB i).isHermitian
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    have hquad : star v ⬝ᵥ (Matrix.blockDiagonal B *ᵥ v) =
        ∑ i : ι, star (fun j ↦ v (j, i)) ⬝ᵥ (B i *ᵥ fun j ↦ v (j, i)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.blockDiagonal_apply_eq]
      · intro i' _ hi'
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [Matrix.blockDiagonal_apply_ne B j k hi'.symm, zero_mul]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hquad]
    exact Finset.sum_nonneg fun i _ ↦ (hB i).dotProduct_mulVec_nonneg (fun j ↦ v (j, i))

/-- A dependent block-diagonal real matrix `Matrix.blockDiagonal' B` is positive semidefinite if
and only if every diagonal block `B i` is positive semidefinite. -/
theorem posSemidef_blockDiagonal'_iff {ι : Type*} {κ : ι → Type*} [DecidableEq ι] [Finite ι]
    [∀ i, Finite (κ i)] {B : ∀ i, Matrix (κ i) (κ i) ℝ} :
    (Matrix.blockDiagonal' B).PosSemidef ↔ ∀ i : ι, (B i).PosSemidef := by
  cases nonempty_fintype ι
  let _ : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
  refine ⟨fun hB i ↦ ?_, fun hB ↦ ?_⟩
  · have hsub : (Matrix.blockDiagonal' B).submatrix (fun j ↦ ⟨i, j⟩) (fun j ↦ ⟨i, j⟩) = B i := by
      ext j k; exact Matrix.blockDiagonal'_apply_eq B i j k
    exact hsub ▸ hB.submatrix (fun j ↦ ⟨i, j⟩)
  · have hH : (Matrix.blockDiagonal' B).IsHermitian :=
      Matrix.isHermitian_blockDiagonal'_iff.mpr fun i ↦ (hB i).isHermitian
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    have hquad : star v ⬝ᵥ (Matrix.blockDiagonal' B *ᵥ v) =
        ∑ i : ι, star (fun j ↦ v ⟨i, j⟩) ⬝ᵥ (B i *ᵥ fun j ↦ v ⟨i, j⟩) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
      · intro i' _ hi'
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [Matrix.blockDiagonal'_apply_ne B j k hi'.symm, zero_mul]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hquad]
    exact Finset.sum_nonneg fun i _ ↦ (hB i).dotProduct_mulVec_nonneg (fun j ↦ v ⟨i, j⟩)

/-- Trace of a product of two uniform block-diagonal matrices decomposes blockwise:
`(Matrix.blockDiagonal B₁ * Matrix.blockDiagonal B₂).trace = ∑ i, (B₁ i * B₂ i).trace`. -/
theorem trace_blockDiagonal_mul {ι n : Type*} [DecidableEq ι] [Fintype ι] [Fintype n]
    (B₁ B₂ : ι → Matrix n n ℝ) :
    (Matrix.blockDiagonal B₁ * Matrix.blockDiagonal B₂).trace = ∑ i : ι, (B₁ i * B₂ i).trace := by
  rw [← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal]

/-- Trace of a product of two dependent block-diagonal matrices decomposes blockwise:
`(Matrix.blockDiagonal' B₁ * Matrix.blockDiagonal' B₂).trace = ∑ i, (B₁ i * B₂ i).trace`. -/
theorem trace_blockDiagonal'_mul {ι : Type*} {κ : ι → Type*} [DecidableEq ι] [Fintype ι]
    [∀ i, Fintype (κ i)] (B₁ B₂ : ∀ i, Matrix (κ i) (κ i) ℝ) :
    (Matrix.blockDiagonal' B₁ * Matrix.blockDiagonal' B₂).trace =
      ∑ i : ι, (B₁ i * B₂ i).trace := by
  rw [← Matrix.blockDiagonal'_mul, Matrix.trace_blockDiagonal']

/-- **Block-extension spectral cut**: if block `B i₀` of a dependent block-diagonal symmetric
matrix is not positive semidefinite, extending a negative unit eigenvector of `B i₀` by zero
outside block `i₀` produces a unit eigenvector of `Matrix.blockDiagonal' B` with the same negative
eigenvalue. -/
theorem exists_blockDiagonal'_spectral_cut_of_block_not_posSemidef {ι : Type*} {κ : ι → Type*}
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)] {B : ∀ i, Matrix (κ i) (κ i) ℝ}
    {i₀ : ι} (hsym : (B i₀).IsSymm) (hnot : ¬ (B i₀).PosSemidef) :
    ∃ (lam : ℝ) (w : (Σ i, κ i) → ℝ),
      lam < 0 ∧ dotProduct w w = 1 ∧ (Matrix.blockDiagonal' B).mulVec w = lam • w ∧
        dotProduct w ((Matrix.blockDiagonal' B).mulVec w) = lam ∧
        ∀ i (j : κ i), i ≠ i₀ → w ⟨i, j⟩ = 0 := by
  obtain ⟨lam, v, hlam, hv1, heig, -⟩ :=
    exists_unit_eigenvector_neg_eigenvalue_of_not_posSemidef hsym hnot
  let w : (Σ i, κ i) → ℝ := fun p ↦ if h : p.1 = i₀ then v (h ▸ p.2) else 0
  have hw_eq : ∀ j : κ i₀, w ⟨i₀, j⟩ = v j := fun j ↦ by simp [w]
  have hw_ne : ∀ i (j : κ i), i ≠ i₀ → w ⟨i, j⟩ = 0 := fun i j hi ↦ by simp [w, hi]
  have hw1 : dotProduct w w = 1 := by
    simp only [dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i₀]
    · simpa only [dotProduct, hw_eq] using hv1
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hw_ne i j hi]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  have hmul : (Matrix.blockDiagonal' B).mulVec w = lam • w := by
    funext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · by_cases hi : i = i₀
      · subst hi
        have hstep : ∑ k : κ i, Matrix.blockDiagonal' B ⟨i, j⟩ ⟨i, k⟩ * w ⟨i, k⟩ =
            ((B i).mulVec v) j := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.blockDiagonal'_apply_eq, hw_eq]
        rw [hstep, heig, hw_eq, Pi.smul_apply, smul_eq_mul]
      · rw [hw_ne i j hi, mul_zero]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hw_ne i k hi, mul_zero]
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne B j k hi'.symm, zero_mul]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  refine ⟨lam, w, hlam, hw1, hmul, ?_, hw_ne⟩
  rw [hmul, dotProduct_smul, hw1, smul_eq_mul, mul_one]

end BlockDiagonalPsd

/-! ### Non-vacuity and separation witnesses on `Fin 2` -/

section Witnesses

/-- Constraint matrix family `A₀ = I₂` for the `2 × 2` cutting-plane SDP witness. -/
def cutWitnessA : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

/-- Objective matrix `C = [[1, 1], [1, 1]]` for the `2 × 2` cutting-plane SDP witness. -/
def cutWitnessC : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

/-- Right-hand side `b₀ = 1` (trace normalization) for the `2 × 2` cutting-plane SDP witness. -/
def cutWitnessB : Fin 1 → ℝ := fun _ ↦ 1

/-- **Positive witness on `Fin 2`**: the trace-normalized SDP with `A₀ = I₂`,
`C = [[1, 1], [1, 1]]`, and `b₀ = 1` attains zero duality gap `2` at the rank-one SOS primal
matrix `X = (1/2) • ![1, 1] ![1, 1]ᵀ` and dual scalar `y = ![2]`, certifying primal and dual
optimality and complementary slackness `sdpSlack * X = 0`. -/
theorem cutWitness_primal_dual_optimal_and_sos :
    let μ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let v : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![1, 1]
    let X : Matrix (Fin 2) (Fin 2) ℝ := sumOfOuter μ v
    let y : Fin 1 → ℝ := fun _ ↦ 2
    IsSdpPrimalFeasible cutWitnessA cutWitnessB X ∧
      IsSdpDualFeasible cutWitnessA cutWitnessC y ∧
      sdpPrimalObj cutWitnessC X = 2 ∧
      sdpDualObj cutWitnessB y = 2 ∧
      sdpSlack cutWitnessA cutWitnessC y * X = 0 ∧
      (∀ X', IsSdpPrimalFeasible cutWitnessA cutWitnessB X' → sdpPrimalObj cutWitnessC X' ≤ 2) ∧
      (∀ y', IsSdpDualFeasible cutWitnessA cutWitnessC y' → 2 ≤ sdpDualObj cutWitnessB y') := by
  intro μ v X y
  have hμ : ∀ j : Fin 1, 0 ≤ μ j := fun _ ↦ by norm_num [μ]
  have heq : ∀ i : Fin 1, ∑ j : Fin 1, μ j * dotProduct (v j) ((cutWitnessA i).mulVec (v j)) =
      cutWitnessB i := fun i ↦ by
    fin_cases i
    norm_num [μ, v, cutWitnessA, cutWitnessB, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hX : IsSdpPrimalFeasible cutWitnessA cutWitnessB X :=
    isSdpPrimalFeasible_sumOfOuter_of_eq hμ heq
  have hy : IsSdpDualFeasible cutWitnessA cutWitnessC y := by
    rw [isSdpDualFeasible_iff]
    have hslack : sdpSlack cutWitnessA cutWitnessC y = Matrix.vecMulVec ![1, -1] ![1, -1] := by
      ext j k
      fin_cases j <;> fin_cases k <;>
        norm_num [sdpSlack_apply, cutWitnessA, cutWitnessC, y, Matrix.vecMulVec_apply]
    rw [hslack]
    exact posSemidef_vecMulVec_self ![1, -1]
  have hP : sdpPrimalObj cutWitnessC X = 2 := by
    rw [sdpPrimalObj_def, trace_mul_sumOfOuter]
    norm_num [μ, v, cutWitnessC, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hD : sdpDualObj cutWitnessB y = 2 := by norm_num [sdpDualObj_def, cutWitnessB, y]
  have hgap : sdpPrimalObj cutWitnessC X = sdpDualObj cutWitnessB y := hP.trans hD.symm
  have hcs : sdpSlack cutWitnessA cutWitnessC y * X = 0 := (sdp_zero_gap_iff hX hy).mp hgap
  obtain ⟨hPopt, hDopt⟩ := sdp_optimal_of_zero_gap hX hy hgap
  exact ⟨hX, hy, hP, hD, hcs, fun X' hX' ↦ (hPopt X' hX').trans_eq hP,
    fun y' hy' ↦ hD.symm.trans_le (hDopt y' hy')⟩

/-- **Negative and spectral-separation witness on `Fin 2`**: at `y₀ = ![1]`, the dual slack
`sdpSlack cutWitnessA cutWitnessC y₀ = [[0, -1], [-1, 0]]` has nonnegative diagonal (hence
`IsCutFeasible` for `diagCutSet (Fin 2)`), is not positive semidefinite, and is strictly separated
by its unit eigenvector `v = ![1 / √2, 1 / √2]` with eigenvalue `-1 < 0`; adding this single cut
raises the relaxation minimum from `1` to the exact SDP dual optimum `2`. -/
theorem cutWitness_diag_relaxation_and_spectral_cut :
    let y₀ : Fin 1 → ℝ := fun _ ↦ 1
    let y₁ : Fin 1 → ℝ := fun _ ↦ 2
    let v : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    IsCutFeasible cutWitnessA cutWitnessC (diagCutSet (Fin 2)) y₀ ∧
      ¬ IsSdpDualFeasible cutWitnessA cutWitnessC y₀ ∧
      dotProduct v v = 1 ∧
      (sdpSlack cutWitnessA cutWitnessC y₀).mulVec v = (-1 : ℝ) • v ∧
      dotProduct v ((sdpSlack cutWitnessA cutWitnessC y₀).mulVec v) = -1 ∧
      ¬ IsCutFeasible cutWitnessA cutWitnessC (insert v (diagCutSet (Fin 2))) y₀ ∧
      (∀ y', IsCutFeasible cutWitnessA cutWitnessC (insert v (diagCutSet (Fin 2))) y' →
        sdpDualObj cutWitnessB y₁ ≤ sdpDualObj cutWitnessB y') ∧
      IsSdpDualFeasible cutWitnessA cutWitnessC y₁ := by
  intro y₀ y₁ v
  have hdiag : IsCutFeasible cutWitnessA cutWitnessC (diagCutSet (Fin 2)) y₀ := by
    rw [isCutFeasible_diagCutSet_iff]
    intro j
    fin_cases j <;> norm_num [sdpSlack_apply, cutWitnessA, cutWitnessC, y₀]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmul : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by rw [one_div_mul_one_div, hsq]
  have hv1 : dotProduct v v = 1 := by
    simp only [dotProduct, Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith
  have heig : (sdpSlack cutWitnessA cutWitnessC y₀).mulVec v = (-1 : ℝ) • v := by
    funext j
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sdpSlack_apply, cutWitnessA, cutWitnessC,
        y₀, v]
  have hquad : dotProduct v ((sdpSlack cutWitnessA cutWitnessC y₀).mulVec v) = -1 := by
    rw [heig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
  have hnotPsd : ¬ IsSdpDualFeasible cutWitnessA cutWitnessC y₀ := by
    intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    rw [star_trivial, hquad] at hnn
    linarith
  have hnotCut : ¬ IsCutFeasible cutWitnessA cutWitnessC (insert v (diagCutSet (Fin 2))) y₀ := by
    intro hcut
    linarith [hcut v (Set.mem_insert v _)]
  have hmin : ∀ y', IsCutFeasible cutWitnessA cutWitnessC (insert v (diagCutSet (Fin 2))) y' →
      sdpDualObj cutWitnessB y₁ ≤ sdpDualObj cutWitnessB y' := by
    intro y' hy'
    have hv_ineq := hy' v (Set.mem_insert v _)
    have hval : dotProduct v ((sdpSlack cutWitnessA cutWitnessC y').mulVec v) = y' 0 - 2 := by
      rw [dotProduct_sdpSlack_mulVec]
      have hA0 : dotProduct v ((cutWitnessA 0).mulVec v) = 1 := by
        simpa only [cutWitnessA, Matrix.one_mulVec] using hv1
      have hC0 : dotProduct v (cutWitnessC.mulVec v) = 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, cutWitnessC, Matrix.of_apply,
          one_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
      simp only [Fin.sum_univ_one, hA0, hC0, mul_one]
    have hy'2 : 2 ≤ y' 0 := by linarith
    simpa only [sdpDualObj_def, Fin.sum_univ_one, cutWitnessB, y₁, one_mul] using hy'2
  exact ⟨hdiag, hnotPsd, hv1, heig, hquad, hnotCut, hmin,
    cutWitness_primal_dual_optimal_and_sos.2.1⟩

end Witnesses

end Matrix
