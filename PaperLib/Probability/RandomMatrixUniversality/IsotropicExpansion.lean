module

public import PaperLib.Probability.RandomMatrixUniversality.StrongLocalLaw

/-!
# Isotropic Resolvent Expansion

Deterministic Schur-complement, rank-one update, isotropic Ward, spectral representation, and
finite geometric-series expansion identities for isotropic resolvent forms `⟪v, G(z) v⟫` and
their off-diagonal parts `Z(v) = ∑_{a ≠ b} v̄_a G_{ab} v_b`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Deterministic isotropic resolvent identities -/

section DeterministicIsotropic

variable {N : ℕ}

/-- Full quadratic form `∑_{a, b} v̄_a G^{(T)}_{ab} v_b` for the minor resolvent `G^{(T)}(z)`. -/
@[expose] def isoQuadMinor (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) (z : ℂ)
    (v : Fin N → ℂ) : ℂ :=
  ∑ a : Fin N, ∑ b : Fin N, star (v a) * minorResolvent A T z a b * v b

theorem isoQuadMinor_def (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) (z : ℂ)
    (v : Fin N → ℂ) :
    isoQuadMinor A T z v =
      ∑ a : Fin N, ∑ b : Fin N, star (v a) * minorResolvent A T z a b * v b := rfl

/-- Off-diagonal quadratic form `∑_{a ≠ b} v̄_a G^{(T)}_{ab} v_b` for `G^{(T)}(z)`. -/
@[expose] def isoOffDiag (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) (z : ℂ)
    (v : Fin N → ℂ) : ℂ :=
  ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else star (v a) * minorResolvent A T z a b * v b

theorem isoOffDiag_def (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) (z : ℂ)
    (v : Fin N → ℂ) :
    isoOffDiag A T z v =
      ∑ a : Fin N, ∑ b : Fin N,
        if a = b then 0 else star (v a) * minorResolvent A T z a b * v b := rfl

/-- Column minor-resolvent vector `(G^{(i)} v)_k = ∑_j G^{(i)}_{kj} v_j`. -/
@[expose] def isoVec (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i k : Fin N) : ℂ :=
  ∑ j : Fin N, minorResolvent A (insert i ∅) z k j * v j

theorem isoVec_def (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i k : Fin N) :
    isoVec A z v i k = ∑ j : Fin N, minorResolvent A (insert i ∅) z k j * v j := rfl

/-- Row minor-resolvent vector `(v^* G^{(i)})_k = ∑_j v̄_j G^{(i)}_{jk}`. -/
@[expose] def isoRowVec (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i k : Fin N) : ℂ :=
  ∑ j : Fin N, star (v j) * minorResolvent A (insert i ∅) z j k

theorem isoRowVec_def (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i k : Fin N) :
    isoRowVec A z v i k = ∑ j : Fin N, star (v j) * minorResolvent A (insert i ∅) z j k := rfl

/-- Linear form `W_i = ∑_k A_{ik} (G^{(i)} v)_k` in row `i` of `A`. -/
@[expose] def isoLin (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) : ℂ :=
  ∑ k : Fin N, A i k * isoVec A z v i k

theorem isoLin_def (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    isoLin A z v i = ∑ k : Fin N, A i k * isoVec A z v i k := rfl

/-- Linear form `W̃_i = ∑_k (v^* G^{(i)})_k A_{ki}` in column `i` of `A`. -/
@[expose] def isoRowLin (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) : ℂ :=
  ∑ k : Fin N, isoRowVec A z v i k * A k i

theorem isoRowLin_def (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    isoRowLin A z v i = ∑ k : Fin N, isoRowVec A z v i k * A k i := rfl

/-- Off-diagonal row sum `Y_i = ∑_{j ≠ i} G_{ij} v_j`. -/
@[expose] def isoY (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) : ℂ :=
  ∑ j : Fin N, if j = i then 0 else minorResolvent A ∅ z i j * v j

/-- Off-diagonal column sum `Ỹ_i = ∑_{j ≠ i} v̄_j G_{ji}`. -/
@[expose] def isoRowY (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) : ℂ :=
  ∑ j : Fin N, if j = i then 0 else star (v j) * minorResolvent A ∅ z j i

/-- Vector-weighted perturbation `Δ_{i, v} = v̄_i Y_i + Ỹ_i v_i`. -/
@[expose] def isoDeltaV (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) : ℂ :=
  star (v i) * isoY A z v i + isoRowY A z v i * v i

theorem isoDeltaV_def (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    isoDeltaV A z v i = star (v i) * isoY A z v i + isoRowY A z v i * v i := rfl

/-- Inner quadratic factor `T_i = W̃_i W_i - ∑_c |v_c|² (G^{(i)} h_i)_c (h_i^* G^{(i)})_c`. -/
@[expose] def isoT (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) : ℂ :=
  isoRowLin A z v i * isoLin A z v i -
    ∑ c : Fin N, ((‖v c‖ ^ 2 : ℝ) : ℂ) *
      (∑ b : Fin N, minorResolvent A (insert i ∅) z c b * A b i) *
      (∑ a : Fin N, A i a * minorResolvent A (insert i ∅) z a c)

theorem isoT_def (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    isoT A z v i =
      isoRowLin A z v i * isoLin A z v i -
        ∑ c : Fin N, ((‖v c‖ ^ 2 : ℝ) : ℂ) *
          (∑ b : Fin N, minorResolvent A (insert i ∅) z c b * A b i) *
          (∑ a : Fin N, A i a * minorResolvent A (insert i ∅) z a c) := rfl

/-- Rank-one off-diagonal update `Δ_{i, 0} = G_{ii} * T_i`. -/
@[expose] def isoDeltaZero (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) : ℂ :=
  minorResolvent A ∅ z i i * isoT A z v i

theorem isoDeltaZero_def (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    isoDeltaZero A z v i = minorResolvent A ∅ z i i * isoT A z v i := rfl

/-- Diagonal Schur denominator `D_i = -z - ∑_k S_{ik} G^{(i)}_{kk}`, which is
`IndepOf (upperTouchSet i)`. -/
@[expose] def isoDiagDenom {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i : Fin N) : ℂ :=
  -z - ∑ k : Fin N, (wignerEntryVar H P i k : ℂ) * minorResolvent A (insert i ∅) z k k

theorem isoDiagDenom_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i : Fin N) :
    isoDiagDenom H P A z i =
      -z - ∑ k : Fin N, (wignerEntryVar H P i k : ℂ) * minorResolvent A (insert i ∅) z k k := rfl

/-- Centered row quadratic form `Q_i = -diagFluct_i` (`IndepOf` diagonal entry `A_{ii}`). -/
@[expose] def isoQuadRow {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i : Fin N) : ℂ :=
  -(∑ a : Fin N, ∑ b : Fin N,
    minorResolvent A (insert i ∅) z a b *
      (A i a * A b i - if a = b then (wignerEntryVar H P i a : ℂ) else 0))

theorem isoQuadRow_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i : Fin N) :
    isoQuadRow H P A z i =
      -(∑ a : Fin N, ∑ b : Fin N,
        minorResolvent A (insert i ∅) z a b *
          (A i a * A b i - if a = b then (wignerEntryVar H P i a : ℂ) else 0)) := rfl

/-- Full Schur remainder `R_i = A_{ii} + Q_i` satisfying `(G_{ii})⁻¹ = D_i + R_i`. -/
@[expose] def isoSchurRem {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i : Fin N) : ℂ :=
  A i i + isoQuadRow H P A z i

theorem isoSchurRem_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i : Fin N) :
    isoSchurRem H P A z i = A i i + isoQuadRow H P A z i := rfl

/-- Degree-`M` geometric approximation to `G_{ii} = (D_i + R_i)⁻¹`. -/
@[expose] def isoDiagApprox {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (M : ℕ) (i : Fin N) : ℂ :=
  ∑ m ∈ Finset.range M,
    (isoDiagDenom H P A z i)⁻¹ * (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) ^ m

theorem isoDiagApprox_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (M : ℕ) (i : Fin N) :
    isoDiagApprox H P A z M i =
      ∑ m ∈ Finset.range M,
        (isoDiagDenom H P A z i)⁻¹ *
          (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) ^ m := rfl

/-- Geometric-series remainder `E_{i, M} = (-D_i⁻¹ R_i)^M G_{ii}`. -/
@[expose] def isoDiagRem {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (M : ℕ) (i : Fin N) : ℂ :=
  (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) ^ M * minorResolvent A ∅ z i i

theorem isoDiagRem_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (M : ℕ) (i : Fin N) :
    isoDiagRem H P A z M i =
      (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) ^ M *
        minorResolvent A ∅ z i i := rfl

@[simp] theorem isoVec_self (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    isoVec A z v i i = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    rw [minorResolvent_apply_of_mem_left A (insert i ∅) z (Finset.mem_insert_self i ∅) j, zero_mul]

@[simp] theorem isoRowVec_self (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    isoRowVec A z v i i = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    rw [minorResolvent_apply_of_mem_right A (insert i ∅) z j (Finset.mem_insert_self i ∅),
      mul_zero]

/-- `isoQuadMinor A ∅ z v` equals the Euclidean inner product `⟪v, (A - zI)⁻¹ v⟫_ℂ`. -/
theorem isoQuadMinor_empty_eq_inner {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (v : EuclideanSpace ℂ (Fin N)) :
    ⟪v, Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ v⟫_ℂ =
      isoQuadMinor A ∅ z (fun i ↦ v i) := by
  rw [PiLp.inner_apply, isoQuadMinor, minorResolvent_empty hA hz]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.toLpLin_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change (A - z • 1)⁻¹ a b * v b * star (v a) = star (v a) * (A - z • 1)⁻¹ a b * v b
  ring

/-- Splitting `isoQuadMinor A ∅ z v - m * ‖v‖²` into diagonal and off-diagonal parts. -/
theorem isoQuadMinor_sub_smul_eq (A : Matrix (Fin N) (Fin N) ℂ) (z m : ℂ) (v : Fin N → ℂ) :
    isoQuadMinor A ∅ z v - m * (∑ i : Fin N, ((‖v i‖ ^ 2 : ℝ) : ℂ)) =
      (∑ i : Fin N, ((‖v i‖ ^ 2 : ℝ) : ℂ) * (minorResolvent A ∅ z i i - m)) +
        isoOffDiag A ∅ z v := by
  have hstar (a : Fin N) : star (v a) * v a = ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsplit : isoQuadMinor A ∅ z v =
      (∑ i : Fin N, ((‖v i‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z i i) + isoOffDiag A ∅ z v := by
    rw [isoQuadMinor, isoOffDiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ star (v a) * minorResolvent A ∅ z a b * v b)
      (Finset.mem_univ a), ← Finset.add_sum_erase Finset.univ
      (fun b ↦ if a = b then 0 else star (v a) * minorResolvent A ∅ z a b * v b)
      (Finset.mem_univ a)]
    simp only [↓reduceIte, zero_add]
    congr 1
    · rw [← hstar a]; ring
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hb).1)]
  rw [hsplit, Finset.mul_sum]
  have hsub : (∑ i : Fin N, ((‖v i‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z i i) -
      ∑ i : Fin N, m * ((‖v i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin N, ((‖v i‖ ^ 2 : ℝ) : ℂ) * (minorResolvent A ∅ z i i - m) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linear_combination hsub

/-- Row Schur identity: `Y_i = -G_{ii} W_i`. -/
theorem isoY_eq_neg_mul_isoLin {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (v : Fin N → ℂ) (i : Fin N) :
    isoY A z v i = -minorResolvent A ∅ z i i * isoLin A z v i := by
  rw [isoY, isoLin, Finset.mul_sum]
  have hterm (j : Fin N) :
      (if j = i then (0 : ℂ) else minorResolvent A ∅ z i j * v j) =
        ∑ k : Fin N, -minorResolvent A ∅ z i i * (A i k * minorResolvent A (insert i ∅) z k j *
          v j) := by
    split_ifs with hji
    · subst hji
      symm
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [minorResolvent_apply_of_mem_right A (insert j ∅) z k (Finset.mem_insert_self j ∅)]
        ring
    · rw [minorResolvent_offDiag_eq_left hA ∅ hz (Finset.notMem_empty i)
        (Finset.notMem_empty j) (Ne.symm hji), Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [isoVec, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Column Schur identity: `Ỹ_i = -G_{ii} W̃_i`. -/
theorem isoRowY_eq_neg_mul_isoRowLin {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (v : Fin N → ℂ) (i : Fin N) :
    isoRowY A z v i = -minorResolvent A ∅ z i i * isoRowLin A z v i := by
  rw [isoRowY, isoRowLin, Finset.mul_sum]
  have hterm (j : Fin N) :
      (if j = i then (0 : ℂ) else star (v j) * minorResolvent A ∅ z j i) =
        ∑ k : Fin N, -minorResolvent A ∅ z i i *
          (star (v j) * minorResolvent A (insert i ∅) z j k * A k i) := by
    split_ifs with hji
    · subst hji
      symm
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [minorResolvent_apply_of_mem_left A (insert j ∅) z (Finset.mem_insert_self j ∅) k]
        ring
    · rw [minorResolvent_offDiag_eq_right hA ∅ hz (Finset.notMem_empty j)
        (Finset.notMem_empty i) hji, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [isoRowVec, Finset.sum_mul, Finset.mul_sum]

/-- Row-sum representation `Z = ∑_i v̄_i Y_i`. -/
theorem isoOffDiag_eq_sum_isoY (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ) :
    isoOffDiag A ∅ z v = ∑ i : Fin N, star (v i) * isoY A z v i := by
  rw [isoOffDiag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [isoY, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j <;> simp [h, eq_comm, mul_assoc]

/-- Exact rank-one update for the off-diagonal isotropic form:
`Z = Z^{(i)} + Δ_{i, v} + Δ_{i, 0}`. -/
theorem isoOffDiag_eq_add_deltas {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (v : Fin N → ℂ) (i : Fin N) :
    isoOffDiag A ∅ z v =
      isoOffDiag A (insert i ∅) z v + isoDeltaV A z v i + isoDeltaZero A z v i := by
  have hGii_ne : minorResolvent A ∅ z i i ≠ 0 :=
    minorResolvent_self_ne_zero hA ∅ hz (Finset.notMem_empty i)
  have hstar (c : Fin N) : star (v c) * v c = ((‖v c‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdiff : isoOffDiag A ∅ z v - isoOffDiag A (insert i ∅) z v =
      isoDeltaV A z v i +
        (minorResolvent A ∅ z i i)⁻¹ *
          (isoRowY A z v i * isoY A z v i -
            ∑ c : Fin N, if c = i then 0 else
              ((‖v c‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z c i * minorResolvent A ∅ z i c) := by
    rw [isoOffDiag, isoOffDiag, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrow_i : ∑ b : Fin N,
        ((if i = b then 0 else star (v i) * minorResolvent A ∅ z i b * v b) -
         (if i = b then 0 else star (v i) * minorResolvent A (insert i ∅) z i b * v b)) =
        star (v i) * isoY A z v i := by
      rw [isoY, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hbi : b = i
      · subst hbi; simp
      · rw [ite_eq_right (Ne.symm hbi), ite_eq_right (Ne.symm hbi), ite_eq_right hbi,
          minorResolvent_apply_of_mem_left A (insert i ∅) z (Finset.mem_insert_self i ∅) b]
        ring
    have hrest : ∑ a ∈ Finset.univ.erase i, ∑ b : Fin N,
        ((if a = b then 0 else star (v a) * minorResolvent A ∅ z a b * v b) -
         (if a = b then 0 else star (v a) * minorResolvent A (insert i ∅) z a b * v b)) =
        isoRowY A z v i * v i +
          (minorResolvent A ∅ z i i)⁻¹ *
            (isoRowY A z v i * isoY A z v i -
              ∑ c : Fin N, if c = i then 0 else
                ((‖v c‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z c i *
                  minorResolvent A ∅ z i c) := by
      have hinner (a : Fin N) (ha : a ∈ Finset.univ.erase i) :
          ∑ b : Fin N,
            ((if a = b then 0 else star (v a) * minorResolvent A ∅ z a b * v b) -
             (if a = b then 0 else star (v a) * minorResolvent A (insert i ∅) z a b * v b)) =
          star (v a) * minorResolvent A ∅ z a i * v i +
            (minorResolvent A ∅ z i i)⁻¹ *
              ((star (v a) * minorResolvent A ∅ z a i) * isoY A z v i -
                ((‖v a‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z a i *
                  minorResolvent A ∅ z i a) := by
        have hai : a ≠ i := (Finset.mem_erase.mp ha).1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hbi : (if a = i then 0 else star (v a) * minorResolvent A ∅ z a i * v i) -
            (if a = i then 0 else star (v a) * minorResolvent A (insert i ∅) z a i * v i) =
            star (v a) * minorResolvent A ∅ z a i * v i := by
          rw [ite_eq_right hai, ite_eq_right hai,
            minorResolvent_apply_of_mem_right A (insert i ∅) z a (Finset.mem_insert_self i ∅)]
          ring
        rw [hbi]
        congr 1
        have hsum_b : ∑ b ∈ Finset.univ.erase i,
            ((if a = b then 0 else star (v a) * minorResolvent A ∅ z a b * v b) -
             (if a = b then 0 else star (v a) * minorResolvent A (insert i ∅) z a b * v b)) =
            ∑ b ∈ Finset.univ.erase i,
              if a = b then 0 else
                (minorResolvent A ∅ z i i)⁻¹ *
                  (star (v a) * minorResolvent A ∅ z a i * (minorResolvent A ∅ z i b * v b)) := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hbi' : b ≠ i := (Finset.mem_erase.mp hb).1
          split_ifs with hab
          · ring
          · rw [minorResolvent_rank_one_update hA ∅ hz (Finset.notMem_empty a)
              (Finset.notMem_empty b) (Finset.notMem_empty i) hai hbi']
            field_simp [hGii_ne]; ring
        rw [hsum_b, ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩)]
        simp only [↓reduceIte, zero_add]
        have hY_split : isoY A z v i =
            minorResolvent A ∅ z i a * v a +
              ∑ b ∈ (Finset.univ.erase i).erase a, minorResolvent A ∅ z i b * v b := by
          rw [isoY, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          rw [← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩), ite_eq_right hai]
          congr 1
          exact Finset.sum_congr rfl fun b hb ↦
            ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        rw [hY_split, mul_add, ← hstar a]
        have heq_sum : ∑ b ∈ (Finset.univ.erase i).erase a,
            (if a = b then 0 else
              (minorResolvent A ∅ z i i)⁻¹ *
                (star (v a) * minorResolvent A ∅ z a i * (minorResolvent A ∅ z i b * v b))) =
            (minorResolvent A ∅ z i i)⁻¹ *
              (star (v a) * minorResolvent A ∅ z a i *
                ∑ b ∈ (Finset.univ.erase i).erase a, minorResolvent A ∅ z i b * v b) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hb).1)]
        rw [heq_sum]; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      have hrowY_er : ∑ a ∈ Finset.univ.erase i, star (v a) * minorResolvent A ∅ z a i =
          isoRowY A z v i := by
        rw [isoRowY, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun a ha ↦ by rw [ite_eq_right (Finset.mem_erase.mp ha).1]
      have hdiag_er : ∑ a ∈ Finset.univ.erase i,
            ((‖v a‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z a i * minorResolvent A ∅ z i a =
          ∑ c : Fin N, if c = i then 0 else
            ((‖v c‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z c i * minorResolvent A ∅ z i c := by
        symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun c hc ↦ ite_eq_right (Finset.mem_erase.mp hc).1
      rw [hrowY_er, hdiag_er]
    rw [hrow_i, hrest, isoDeltaV]; ring
  have hT_eq : (minorResolvent A ∅ z i i)⁻¹ *
      (isoRowY A z v i * isoY A z v i -
        ∑ c : Fin N, if c = i then 0 else
          ((‖v c‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z c i * minorResolvent A ∅ z i c) =
      isoDeltaZero A z v i := by
    rw [isoDeltaZero, isoT, isoRowY_eq_neg_mul_isoRowLin hA hz v i,
      isoY_eq_neg_mul_isoLin hA hz v i]
    have hdiag_sum : ∑ c : Fin N, (if c = i then (0 : ℂ) else
        ((‖v c‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z c i * minorResolvent A ∅ z i c) =
        (minorResolvent A ∅ z i i) ^ 2 *
          ∑ c : Fin N, ((‖v c‖ ^ 2 : ℝ) : ℂ) *
            (∑ b : Fin N, minorResolvent A (insert i ∅) z c b * A b i) *
            (∑ a : Fin N, A i a * minorResolvent A (insert i ∅) z a c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs with hci
      · subst hci
        have h0 : ∑ b : Fin N, minorResolvent A (insert c ∅) z c b * A b c = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            rw [minorResolvent_apply_of_mem_left A (insert c ∅) z (Finset.mem_insert_self c ∅) b,
              zero_mul]
        rw [h0]; ring
      · rw [minorResolvent_offDiag_eq_right hA ∅ hz (Finset.notMem_empty c)
          (Finset.notMem_empty i) hci,
          minorResolvent_offDiag_eq_left hA ∅ hz (Finset.notMem_empty i)
          (Finset.notMem_empty c) (Ne.symm hci)]
        ring
    rw [hdiag_sum]
    field_simp [hGii_ne]
  linear_combination hdiff + hT_eq

/-- Exact rank-one update for the full quadratic form `⟪v, G v⟫ - ⟪v^{(i)}, G^{(i)} v^{(i)}⟫`. -/
theorem isoQuadMinor_sub_insert_eq {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (v : Fin N → ℂ) (i : Fin N) :
    isoQuadMinor A ∅ z v - isoQuadMinor A (insert i ∅) z v =
      ((‖v i‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z i i + isoDeltaV A z v i +
        isoRowY A z v i * isoY A z v i / minorResolvent A ∅ z i i := by
  have hGii_ne : minorResolvent A ∅ z i i ≠ 0 :=
    minorResolvent_self_ne_zero hA ∅ hz (Finset.notMem_empty i)
  have hstar (a : Fin N) : star (v a) * v a = ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [isoQuadMinor, isoQuadMinor, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hrow_i : ∑ b : Fin N,
      (star (v i) * minorResolvent A ∅ z i b * v b -
        star (v i) * minorResolvent A (insert i ∅) z i b * v b) =
      ((‖v i‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z i i + star (v i) * isoY A z v i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rw [minorResolvent_apply_of_mem_left A (insert i ∅) z (Finset.mem_insert_self i ∅) i]
    congr 1
    · rw [← hstar i]; ring
    · rw [isoY, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hb).1,
        minorResolvent_apply_of_mem_left A (insert i ∅) z (Finset.mem_insert_self i ∅) b]
      ring
  have hrest : ∑ a ∈ Finset.univ.erase i, ∑ b : Fin N,
      (star (v a) * minorResolvent A ∅ z a b * v b -
        star (v a) * minorResolvent A (insert i ∅) z a b * v b) =
      isoRowY A z v i * v i + isoRowY A z v i * isoY A z v i / minorResolvent A ∅ z i i := by
    have hinner (a : Fin N) (ha : a ∈ Finset.univ.erase i) :
        ∑ b : Fin N, (star (v a) * minorResolvent A ∅ z a b * v b -
          star (v a) * minorResolvent A (insert i ∅) z a b * v b) =
        star (v a) * minorResolvent A ∅ z a i * v i +
          (star (v a) * minorResolvent A ∅ z a i) * isoY A z v i /
            minorResolvent A ∅ z i i := by
      have hai : a ≠ i := (Finset.mem_erase.mp ha).1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      rw [minorResolvent_apply_of_mem_right A (insert i ∅) z a (Finset.mem_insert_self i ∅)]
      congr 1
      · ring
      · rw [isoY, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
        rw [ite_eq_right hbi, minorResolvent_rank_one_update hA ∅ hz (Finset.notMem_empty a)
          (Finset.notMem_empty b) (Finset.notMem_empty i) hai hbi]
        field_simp [hGii_ne]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      ← Finset.sum_mul]
    have hrowY_er : ∑ a ∈ Finset.univ.erase i, star (v a) * minorResolvent A ∅ z a i =
        isoRowY A z v i := by
      rw [isoRowY, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun a ha ↦ (ite_eq_right (Finset.mem_erase.mp ha).1).symm
    rw [hrowY_er]
  rw [hrow_i, hrest, isoDeltaV]; ring

/-- Expansion of `isoVec A z v i k` (`k ≠ i`) in terms of `G` and `isoY`. -/
theorem isoVec_eq_expansion {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (v : Fin N → ℂ) {i k : Fin N} (hki : k ≠ i) :
    isoVec A z v i k =
      minorResolvent A ∅ z k k * v k + isoY A z v k - minorResolvent A ∅ z k i * v i -
        minorResolvent A ∅ z k i / minorResolvent A ∅ z i i * isoY A z v i := by
  have hGii_ne : minorResolvent A ∅ z i i ≠ 0 :=
    minorResolvent_self_ne_zero hA ∅ hz (Finset.notMem_empty i)
  rw [isoVec, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    minorResolvent_apply_of_mem_right A (insert i ∅) z k (Finset.mem_insert_self i ∅),
    zero_mul, zero_add]
  have hsplit : ∑ j ∈ Finset.univ.erase i, minorResolvent A (insert i ∅) z k j * v j =
      (∑ j ∈ Finset.univ.erase i, minorResolvent A ∅ z k j * v j) -
        minorResolvent A ∅ z k i / minorResolvent A ∅ z i i *
          ∑ j ∈ Finset.univ.erase i, minorResolvent A ∅ z i j * v j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hr := minorResolvent_rank_one_update hA ∅ hz (Finset.notMem_empty k)
      (Finset.notMem_empty j) (Finset.notMem_empty i) hki hji
    have hr' : minorResolvent A (insert i ∅) z k j = minorResolvent A ∅ z k j -
        minorResolvent A ∅ z k i * minorResolvent A ∅ z i j / minorResolvent A ∅ z i i := by
      linear_combination -hr
    rw [hr']; field_simp [hGii_ne]
  rw [hsplit]
  have h1 : ∑ j ∈ Finset.univ.erase i, minorResolvent A ∅ z k j * v j =
      minorResolvent A ∅ z k k * v k + isoY A z v k - minorResolvent A ∅ z k i * v i := by
    have hfull : ∑ j : Fin N, minorResolvent A ∅ z k j * v j =
        minorResolvent A ∅ z k k * v k + isoY A z v k := by
      rw [isoY, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ if j = k then 0 else
          minorResolvent A ∅ z k j * v j) (Finset.mem_univ k)]
      simp only [↓reduceIte, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_right (Finset.mem_erase.mp hj).1).symm
    have her := Finset.add_sum_erase Finset.univ
      (fun j ↦ minorResolvent A ∅ z k j * v j) (Finset.mem_univ i)
    linear_combination her + hfull
  have h2 : ∑ j ∈ Finset.univ.erase i, minorResolvent A ∅ z i j * v j = isoY A z v i := by
    rw [isoY, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_right (Finset.mem_erase.mp hj).1).symm
  rw [h1, h2]

/-- Expansion of `isoRowVec A z v i k` (`k ≠ i`) in terms of `G` and `isoRowY`. -/
theorem isoRowVec_eq_expansion {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (v : Fin N → ℂ) {i k : Fin N} (hki : k ≠ i) :
    isoRowVec A z v i k =
      star (v k) * minorResolvent A ∅ z k k + isoRowY A z v k -
        star (v i) * minorResolvent A ∅ z i k -
        isoRowY A z v i * (minorResolvent A ∅ z i k / minorResolvent A ∅ z i i) := by
  have hGii_ne : minorResolvent A ∅ z i i ≠ 0 :=
    minorResolvent_self_ne_zero hA ∅ hz (Finset.notMem_empty i)
  rw [isoRowVec, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    minorResolvent_apply_of_mem_left A (insert i ∅) z (Finset.mem_insert_self i ∅) k,
    mul_zero, zero_add]
  have hsplit : ∑ j ∈ Finset.univ.erase i, star (v j) * minorResolvent A (insert i ∅) z j k =
      (∑ j ∈ Finset.univ.erase i, star (v j) * minorResolvent A ∅ z j k) -
        (∑ j ∈ Finset.univ.erase i, star (v j) * minorResolvent A ∅ z j i) *
          (minorResolvent A ∅ z i k / minorResolvent A ∅ z i i) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hr := minorResolvent_rank_one_update hA ∅ hz (Finset.notMem_empty j)
      (Finset.notMem_empty k) (Finset.notMem_empty i) hji hki
    have hr' : minorResolvent A (insert i ∅) z j k = minorResolvent A ∅ z j k -
        minorResolvent A ∅ z j i * minorResolvent A ∅ z i k / minorResolvent A ∅ z i i := by
      linear_combination -hr
    rw [hr']; field_simp [hGii_ne]
  rw [hsplit]
  have h1 : ∑ j ∈ Finset.univ.erase i, star (v j) * minorResolvent A ∅ z j k =
      star (v k) * minorResolvent A ∅ z k k + isoRowY A z v k -
        star (v i) * minorResolvent A ∅ z i k := by
    have hfull : ∑ j : Fin N, star (v j) * minorResolvent A ∅ z j k =
        star (v k) * minorResolvent A ∅ z k k + isoRowY A z v k := by
      rw [isoRowY, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ if j = k then 0 else
          star (v j) * minorResolvent A ∅ z j k) (Finset.mem_univ k)]
      simp only [↓reduceIte, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_right (Finset.mem_erase.mp hj).1).symm
    have her := Finset.add_sum_erase Finset.univ
      (fun j ↦ star (v j) * minorResolvent A ∅ z j k) (Finset.mem_univ i)
    linear_combination her + hfull
  have h2 : ∑ j ∈ Finset.univ.erase i, star (v j) * minorResolvent A ∅ z j i = isoRowY A z v i := by
    rw [isoRowY, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_right (Finset.mem_erase.mp hj).1).symm
  rw [h1, h2]

/-- First resolvent identity for `minorResolvent` at `z` and `star z` (row-conjugate product). -/
private lemma minorResolvent_sub_conjTranspose_eq_left {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) (a b : Fin N) :
    minorResolvent A T z a b - star (minorResolvent A T z b a) =
      (z - starRingEnd ℂ z) *
        ∑ k : Fin N, star (minorResolvent A T z k a) * minorResolvent A T z k b := by
  by_cases ha : a ∉ T
  · by_cases hb : b ∉ T
    · let B := minorSubmatrix A T
      have hB : B.IsHermitian := isHermitian_minorSubmatrix hA T
      have hz' : RCLike.im z ≠ 0 := by simpa using hz
      have hcz' : RCLike.im (starRingEnd ℂ z) ≠ 0 := by simp [hz]
      have hres := hB.inv_sub_smul_one_sub_inv_sub_smul_one_eq hcz' hz'
      have h1 : (B - starRingEnd ℂ z • 1)⁻¹ = (B - z • 1)⁻¹ᴴ :=
        (hB.conjTranspose_inv_sub_smul_one z).symm
      rw [h1] at hres
      have hent := congr_fun (congr_fun hres ⟨a, ha⟩) ⟨b, hb⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        smul_eq_mul] at hent
      have hsum : ∑ k : Fin N, star (minorResolvent A T z k a) * minorResolvent A T z k b =
          ∑ k : {x : Fin N // x ∉ T},
            star ((B - z • 1)⁻¹ k ⟨a, ha⟩) * (B - z • 1)⁻¹ k ⟨b, hb⟩ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ k ∉ T)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k ∉ T),
            star (minorResolvent A T z k a) * minorResolvent A T z k b = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hmem : k ∈ T := not_not.mp (Finset.mem_filter.mp hk).2
            rw [minorResolvent_apply_of_mem_left A T z hmem a, star_zero, zero_mul]
        rw [hzero, add_zero]
        refine (Finset.sum_bij (fun (k : {x : Fin N // x ∉ T}) _ ↦ k.1)
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun k _ ↦ by
            rw [minorResolvent_apply_of_notMem A T z k.2 ha,
              minorResolvent_apply_of_notMem A T z k.2 hb])).symm
      rw [hsum, minorResolvent_apply_of_notMem A T z ha hb,
        minorResolvent_apply_of_notMem A T z hb ha]
      linear_combination -hent
    · push Not at hb
      rw [minorResolvent_apply_of_mem_right A T z a hb,
        minorResolvent_apply_of_mem_left A T z hb a, star_zero, sub_self]
      symm
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
      rw [minorResolvent_apply_of_mem_right A T z k hb, mul_zero]
  · push Not at ha
    rw [minorResolvent_apply_of_mem_left A T z ha b,
      minorResolvent_apply_of_mem_right A T z b ha, star_zero, sub_self]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
    rw [minorResolvent_apply_of_mem_right A T z k ha, star_zero, zero_mul]

/-- First resolvent identity for `minorResolvent` at `z` and `star z` (column-conjugate product). -/
private lemma minorResolvent_sub_conjTranspose_eq_right {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) (a b : Fin N) :
    minorResolvent A T z a b - star (minorResolvent A T z b a) =
      (z - starRingEnd ℂ z) *
        ∑ k : Fin N, minorResolvent A T z a k * star (minorResolvent A T z b k) := by
  by_cases ha : a ∉ T
  · by_cases hb : b ∉ T
    · let B := minorSubmatrix A T
      have hB : B.IsHermitian := isHermitian_minorSubmatrix hA T
      have hz' : RCLike.im z ≠ 0 := by simpa using hz
      have hcz' : RCLike.im (starRingEnd ℂ z) ≠ 0 := by simp [hz]
      have hres := hB.inv_sub_smul_one_sub_inv_sub_smul_one_eq hz' hcz'
      have h1 : (B - starRingEnd ℂ z • 1)⁻¹ = (B - z • 1)⁻¹ᴴ :=
        (hB.conjTranspose_inv_sub_smul_one z).symm
      rw [h1] at hres
      have hent := congr_fun (congr_fun hres ⟨a, ha⟩) ⟨b, hb⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        smul_eq_mul] at hent
      have hsum : ∑ k : Fin N, minorResolvent A T z a k * star (minorResolvent A T z b k) =
          ∑ k : {x : Fin N // x ∉ T},
            (B - z • 1)⁻¹ ⟨a, ha⟩ k * star ((B - z • 1)⁻¹ ⟨b, hb⟩ k) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ k ∉ T)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k ∉ T),
            minorResolvent A T z a k * star (minorResolvent A T z b k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hmem : k ∈ T := not_not.mp (Finset.mem_filter.mp hk).2
            rw [minorResolvent_apply_of_mem_right A T z a hmem, zero_mul]
        rw [hzero, add_zero]
        refine (Finset.sum_bij (fun (k : {x : Fin N // x ∉ T}) _ ↦ k.1)
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun k _ ↦ by
            rw [minorResolvent_apply_of_notMem A T z ha k.2,
              minorResolvent_apply_of_notMem A T z hb k.2])).symm
      rw [hsum, minorResolvent_apply_of_notMem A T z ha hb,
        minorResolvent_apply_of_notMem A T z hb ha]
      exact hent
    · push Not at hb
      rw [minorResolvent_apply_of_mem_right A T z a hb,
        minorResolvent_apply_of_mem_left A T z hb a, star_zero, sub_self]
      symm
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
      rw [minorResolvent_apply_of_mem_left A T z hb k, star_zero, mul_zero]
  · push Not at ha
    rw [minorResolvent_apply_of_mem_left A T z ha b,
      minorResolvent_apply_of_mem_right A T z b ha, star_zero, sub_self]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
    rw [minorResolvent_apply_of_mem_left A T z ha k, zero_mul]

/-- **Isotropic Ward identity (column vector)**:
`∑ k, ‖(G^{(i)} v)_k‖^2 = Im ⟪v, G^{(i)} v⟫ / Im z`. -/
theorem sum_norm_sq_isoVec_eq {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (v : Fin N → ℂ) (i : Fin N) :
    ∑ k : Fin N, ‖isoVec A z v i k‖ ^ 2 = (isoQuadMinor A (insert i ∅) z v).im / z.im := by
  have hQ : isoQuadMinor A (insert i ∅) z v - starRingEnd ℂ (isoQuadMinor A (insert i ∅) z v) =
      (z - starRingEnd ℂ z) * (((∑ k : Fin N, ‖isoVec A z v i k‖ ^ 2) : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ (isoQuadMinor A (insert i ∅) z v) =
        ∑ a : Fin N, ∑ b : Fin N,
          star (v a) * star (minorResolvent A (insert i ∅) z b a) * v b := by
      rw [isoQuadMinor, map_sum]
      simp_rw [map_sum, map_mul, ← Complex.star_def, star_star]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hconj, isoQuadMinor, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have h1 : ∑ a : Fin N, ∑ b : Fin N,
        (star (v a) * minorResolvent A (insert i ∅) z a b * v b -
          star (v a) * star (minorResolvent A (insert i ∅) z b a) * v b) =
        (z - starRingEnd ℂ z) * ∑ k : Fin N,
          star (isoVec A z v i k) * isoVec A z v i k := by
      have hterm (a b : Fin N) :
          star (v a) * minorResolvent A (insert i ∅) z a b * v b -
            star (v a) * star (minorResolvent A (insert i ∅) z b a) * v b =
          (z - starRingEnd ℂ z) * ∑ k : Fin N,
            (star (minorResolvent A (insert i ∅) z k a * v a)) *
              (minorResolvent A (insert i ∅) z k b * v b) := by
        have hres := minorResolvent_sub_conjTranspose_eq_left hA (insert i ∅) hz a b
        have hfac : star (v a) * minorResolvent A (insert i ∅) z a b * v b -
            star (v a) * star (minorResolvent A (insert i ∅) z b a) * v b =
            star (v a) * (minorResolvent A (insert i ∅) z a b -
              star (minorResolvent A (insert i ∅) z b a)) * v b := by ring
        rw [hfac, hres, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [star_mul]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      calc ∑ a : Fin N, ∑ b : Fin N, ∑ k : Fin N,
            star (minorResolvent A (insert i ∅) z k a * v a) *
              (minorResolvent A (insert i ∅) z k b * v b)
          = ∑ a : Fin N, ∑ k : Fin N, ∑ b : Fin N,
              star (minorResolvent A (insert i ∅) z k a * v a) *
                (minorResolvent A (insert i ∅) z k b * v b) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ k : Fin N, ∑ a : Fin N, ∑ b : Fin N,
              star (minorResolvent A (insert i ∅) z k a * v a) *
                (minorResolvent A (insert i ∅) z k b * v b) := Finset.sum_comm
        _ = ∑ k : Fin N, star (isoVec A z v i k) * isoVec A z v i k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [isoVec, star_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    rw [h1]
    congr 1
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have him := congr_arg Complex.im hQ
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero] at him
  have heq : z.im * ∑ k : Fin N, ‖isoVec A z v i k‖ ^ 2 =
      (isoQuadMinor A (insert i ∅) z v).im := by linarith
  exact (eq_div_iff hz).mpr (by linarith)

/-- **Isotropic Ward identity (row vector)**:
`∑ k, ‖(v^* G^{(i)})_k‖^2 = Im ⟪v, G^{(i)} v⟫ / Im z`. -/
theorem sum_norm_sq_isoRowVec_eq {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (v : Fin N → ℂ) (i : Fin N) :
    ∑ k : Fin N, ‖isoRowVec A z v i k‖ ^ 2 = (isoQuadMinor A (insert i ∅) z v).im / z.im := by
  have hQ : isoQuadMinor A (insert i ∅) z v - starRingEnd ℂ (isoQuadMinor A (insert i ∅) z v) =
      (z - starRingEnd ℂ z) * (((∑ k : Fin N, ‖isoRowVec A z v i k‖ ^ 2) : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ (isoQuadMinor A (insert i ∅) z v) =
        ∑ a : Fin N, ∑ b : Fin N,
          star (v a) * star (minorResolvent A (insert i ∅) z b a) * v b := by
      rw [isoQuadMinor, map_sum]
      simp_rw [map_sum, map_mul, ← Complex.star_def, star_star]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hconj, isoQuadMinor, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have h1 : ∑ a : Fin N, ∑ b : Fin N,
        (star (v a) * minorResolvent A (insert i ∅) z a b * v b -
          star (v a) * star (minorResolvent A (insert i ∅) z b a) * v b) =
        (z - starRingEnd ℂ z) * ∑ k : Fin N,
          isoRowVec A z v i k * star (isoRowVec A z v i k) := by
      have hterm (a b : Fin N) :
          star (v a) * minorResolvent A (insert i ∅) z a b * v b -
            star (v a) * star (minorResolvent A (insert i ∅) z b a) * v b =
          (z - starRingEnd ℂ z) * ∑ k : Fin N,
            (star (v a) * minorResolvent A (insert i ∅) z a k) *
              star (star (v b) * minorResolvent A (insert i ∅) z b k) := by
        have hres := minorResolvent_sub_conjTranspose_eq_right hA (insert i ∅) hz a b
        have hfac : star (v a) * minorResolvent A (insert i ∅) z a b * v b -
            star (v a) * star (minorResolvent A (insert i ∅) z b a) * v b =
            star (v a) * (minorResolvent A (insert i ∅) z a b -
              star (minorResolvent A (insert i ∅) z b a)) * v b := by ring
        rw [hfac, hres, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [star_mul, star_star]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      calc ∑ a : Fin N, ∑ b : Fin N, ∑ k : Fin N,
            (star (v a) * minorResolvent A (insert i ∅) z a k) *
              star (star (v b) * minorResolvent A (insert i ∅) z b k)
          = ∑ a : Fin N, ∑ k : Fin N, ∑ b : Fin N,
              (star (v a) * minorResolvent A (insert i ∅) z a k) *
                star (star (v b) * minorResolvent A (insert i ∅) z b k) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ k : Fin N, ∑ a : Fin N, ∑ b : Fin N,
              (star (v a) * minorResolvent A (insert i ∅) z a k) *
                star (star (v b) * minorResolvent A (insert i ∅) z b k) := Finset.sum_comm
        _ = ∑ k : Fin N, isoRowVec A z v i k * star (isoRowVec A z v i k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [isoRowVec, star_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    rw [h1]
    congr 1
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have him := congr_arg Complex.im hQ
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero] at him
  have heq : z.im * ∑ k : Fin N, ‖isoRowVec A z v i k‖ ^ 2 =
      (isoQuadMinor A (insert i ∅) z v).im := by linarith
  exact (eq_div_iff hz).mpr (by linarith)

/-- Spectral representation of `isoQuadMinor A T z v` via the eigenbasis of `minorSubmatrix A T`. -/
theorem isoQuadMinor_eq_spectral_sum {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) (v : Fin N → ℂ) :
    let hB := isHermitian_minorSubmatrix hA T
    let U : Matrix {a : Fin N // a ∉ T} {a : Fin N // a ∉ T} ℂ := hB.eigenvectorUnitary
    isoQuadMinor A T z v =
      ∑ k : {a : Fin N // a ∉ T},
        ((‖∑ a : {a : Fin N // a ∉ T}, star (U a k) * v a.1‖ ^ 2 : ℝ) : ℂ) *
          ((hB.eigenvalues k : ℂ) - z)⁻¹ := by
  intro hB U
  have hspec : z ∉ spectrum ℂ (minorSubmatrix A T) :=
    hB.notMem_spectrum_of_im_ne_zero (by simpa using hz)
  have hdrop : isoQuadMinor A T z v =
      ∑ a : {a : Fin N // a ∉ T}, ∑ b : {a : Fin N // a ∉ T},
        star (v a.1) * (minorSubmatrix A T - z • 1)⁻¹ a b * v b.1 := by
    rw [isoQuadMinor, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ a ∉ T)]
    have hz1 : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a ∉ T),
        ∑ b : Fin N, star (v a) * minorResolvent A T z a b * v b = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
        rw [minorResolvent_apply_of_mem_left A T z (not_not.mp (Finset.mem_filter.mp ha).2) b]
        ring
    rw [hz1, add_zero]
    refine (Finset.sum_bij (fun (a : {x : Fin N // x ∉ T}) _ ↦ a.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
      fun a _ ↦ ?_).symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin N ↦ b ∉ T)]
    have hz2 : ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ ¬ b ∉ T),
        star (v a.1) * minorResolvent A T z a.1 b * v b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        rw [minorResolvent_apply_of_mem_right A T z a.1 (not_not.mp (Finset.mem_filter.mp hb).2)]
        ring
    rw [hz2, add_zero]
    refine Finset.sum_bij (fun (b : {x : Fin N // x ∉ T}) _ ↦ b.1)
      (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      fun b _ ↦ by rw [minorResolvent_apply_of_notMem A T z a.2 b.2]
  rw [hdrop]
  have hterm (a b : {x : Fin N // x ∉ T}) :
      star (v a.1) * (minorSubmatrix A T - z • 1)⁻¹ a b * v b.1 =
        ∑ k : {x : Fin N // x ∉ T},
          ((hB.eigenvalues k : ℂ) - z)⁻¹ *
            (star (star (U a k) * v a.1) * (star (U b k) * v b.1)) := by
    rw [hB.inv_sub_smul_one_apply hspec a b, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.coe_algebraMap, star_mul, star_star]
    dsimp only [U]; ring
  simp_rw [hterm]
  calc ∑ a : {x : Fin N // x ∉ T}, ∑ b : {x : Fin N // x ∉ T}, ∑ k : {x : Fin N // x ∉ T},
        ((hB.eigenvalues k : ℂ) - z)⁻¹ * (star (star (U a k) * v a.1) * (star (U b k) * v b.1))
      = ∑ a : {x : Fin N // x ∉ T}, ∑ k : {x : Fin N // x ∉ T}, ∑ b : {x : Fin N // x ∉ T},
          ((hB.eigenvalues k : ℂ) - z)⁻¹ * (star (star (U a k) * v a.1) * (star (U b k) * v b.1)) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ k : {x : Fin N // x ∉ T}, ∑ a : {x : Fin N // x ∉ T}, ∑ b : {x : Fin N // x ∉ T},
          ((hB.eigenvalues k : ℂ) - z)⁻¹ * (star (star (U a k) * v a.1) * (star (U b k) * v b.1)) :=
        Finset.sum_comm
    _ = ∑ k : {x : Fin N // x ∉ T},
          ((‖∑ a : {a : Fin N // a ∉ T}, star (U a k) * v a.1‖ ^ 2 : ℝ) : ℂ) *
            ((hB.eigenvalues k : ℂ) - z)⁻¹ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hstar : star (∑ a : {x : Fin N // x ∉ T}, star (U a k) * v a.1) *
            (∑ b : {x : Fin N // x ∉ T}, star (U b k) * v b.1) =
            ((‖∑ a : {a : Fin N // a ∉ T}, star (U a k) * v a.1‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [← hstar, mul_comm _ ((hB.eigenvalues k : ℂ) - z)⁻¹, star_sum, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]

/-- Positivity `0 ≤ Im ⟪v, G^{(T)}(z) v⟫` for `0 < z.im`. -/
theorem im_isoQuadMinor_nonneg {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) (v : Fin N → ℂ) :
    0 ≤ (isoQuadMinor A T z v).im := by
  rw [isoQuadMinor_eq_spectral_sum hA T hz.ne' v, Complex.im_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  refine mul_nonneg (sq_nonneg _) ?_
  rw [Complex.inv_im]
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
  exact div_nonneg hz.le (Complex.normSq_nonneg _)

/-- **Spectral halving monotonicity**: for `0 < η₁ ≤ η₂`,
`Im ⟪v, G^{(T)}(E + i η₁) v⟫ ≤ (η₂ / η₁) * Im ⟪v, G^{(T)}(E + i η₂) v⟫`. -/
theorem im_isoQuadMinor_le_of_im_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) (E : ℝ) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) (v : Fin N → ℂ) :
    (isoQuadMinor A T ((E : ℂ) + (η₁ : ℂ) * Complex.I) v).im ≤
      (η₂ / η₁) * (isoQuadMinor A T ((E : ℂ) + (η₂ : ℂ) * Complex.I) v).im := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hle
  rw [isoQuadMinor_eq_spectral_sum hA T (by simp [hη₁.ne']) v,
    isoQuadMinor_eq_spectral_sum hA T (by simp [hη₂.ne']) v,
    Complex.im_sum, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add,
    Complex.inv_im, Complex.sub_im, Complex.add_im, Complex.I_im, Complex.I_re, mul_one, mul_zero,
    zero_sub, neg_neg, Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.mul_re,
    sub_zero]
  rw [← mul_assoc, mul_comm (η₂ / η₁), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  set d : ℝ := (isHermitian_minorSubmatrix hA T).eigenvalues k - E
  have hd1 : 0 < d * d + -η₁ * -η₁ := by nlinarith
  have hd2 : 0 < d * d + -η₂ * -η₂ := by nlinarith
  rw [← mul_div_assoc, div_le_div_iff₀ hd1 hd2, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ hη₁]
  nlinarith [sq_nonneg d, mul_le_mul hle hle hη₁.le hη₂.le]

/-- Deterministic bound `‖isoQuadMinor A T z v‖ ≤ (∑ a, ‖v a‖^2) / |z.im|`. -/
theorem norm_isoQuadMinor_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) (v : Fin N → ℂ) :
    ‖isoQuadMinor A T z v‖ ≤ (∑ a : Fin N, ‖v a‖ ^ 2) / |z.im| := by
  rw [isoQuadMinor_eq_spectral_sum hA T hz v]
  let hB := isHermitian_minorSubmatrix hA T
  let U : Matrix {a : Fin N // a ∉ T} {a : Fin N // a ∉ T} ℂ := hB.eigenvectorUnitary
  have hsum_c : ∑ k : {a : Fin N // a ∉ T},
      ‖∑ a : {a : Fin N // a ∉ T}, star (U a k) * v a.1‖ ^ 2 =
      ∑ a : {a : Fin N // a ∉ T}, ‖v a.1‖ ^ 2 := by
    have hU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
    have hC : (((∑ k : {a : Fin N // a ∉ T},
        ‖∑ a : {a : Fin N // a ∉ T}, star (U a k) * v a.1‖ ^ 2) : ℝ) : ℂ) =
        (((∑ a : {a : Fin N // a ∉ T}, ‖v a.1‖ ^ 2) : ℝ) : ℂ) := by
      have hstar (x : ℂ) : star x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp_rw [← hstar, star_sum, Finset.sum_mul, Finset.mul_sum]
      calc ∑ k : {a : Fin N // a ∉ T}, ∑ a : {a : Fin N // a ∉ T}, ∑ b : {a : Fin N // a ∉ T},
            star (star (U a k) * v a.1) * (star (U b k) * v b.1)
          = ∑ a : {a : Fin N // a ∉ T}, ∑ k : {a : Fin N // a ∉ T}, ∑ b : {a : Fin N // a ∉ T},
              star (star (U a k) * v a.1) * (star (U b k) * v b.1) := Finset.sum_comm
        _ = ∑ a : {a : Fin N // a ∉ T}, ∑ b : {a : Fin N // a ∉ T}, ∑ k : {a : Fin N // a ∉ T},
              star (star (U a k) * v a.1) * (star (U b k) * v b.1) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ a : {a : Fin N // a ∉ T}, ∑ b : {a : Fin N // a ∉ T},
              star (v a.1) * v b.1 * (U * Uᴴ) a b := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.conjTranspose_apply, star_mul, star_star]; ring
        _ = ∑ a : {a : Fin N // a ∉ T}, star (v a.1) * v a.1 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hU]
            simp [Matrix.one_apply]
    exact Complex.ofReal_injective hC
  have hsub_le : ∑ a : {a : Fin N // a ∉ T}, ‖v a.1‖ ^ 2 ≤ ∑ a : Fin N, ‖v a‖ ^ 2 := by
    have heq : ∑ a : {a : Fin N // a ∉ T}, ‖v a.1‖ ^ 2 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a ∉ T), ‖v a‖ ^ 2 :=
      Finset.sum_bij (fun (a : {x : Fin N // x ∉ T}) _ ↦ a.1)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [heq]
    exact Finset.sum_le_univ_sum_of_nonneg fun a ↦ sq_nonneg _
  calc ‖∑ k : {a : Fin N // a ∉ T},
          ((‖∑ a : {a : Fin N // a ∉ T}, star (U a k) * v a.1‖ ^ 2 : ℝ) : ℂ) *
            ((hB.eigenvalues k : ℂ) - z)⁻¹‖
      ≤ ∑ k : {a : Fin N // a ∉ T},
          ‖((‖∑ a : {a : Fin N // a ∉ T}, star (U a k) * v a.1‖ ^ 2 : ℝ) : ℂ) *
            ((hB.eigenvalues k : ℂ) - z)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ k : {a : Fin N // a ∉ T},
          ‖∑ a : {a : Fin N // a ∉ T}, star (U a k) * v a.1‖ ^ 2 * |z.im|⁻¹ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_inv]
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (abs_pos.mpr hz) ?_) (sq_nonneg _)
        simpa using Complex.abs_im_le_norm ((hB.eigenvalues k : ℂ) - z)
    _ = (∑ k : {a : Fin N // a ∉ T},
          ‖∑ a : {a : Fin N // a ∉ T}, star (U a k) * v a.1‖ ^ 2) * |z.im|⁻¹ :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ a : Fin N, ‖v a‖ ^ 2) / |z.im| := by
        rw [hsum_c, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hsub_le (inv_nonneg.mpr (abs_nonneg _))

/-- Deterministic bound `‖isoOffDiag A T z v‖ ≤ 2 * (∑ a, ‖v a‖^2) / |z.im|`. -/
theorem norm_isoOffDiag_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) (v : Fin N → ℂ) :
    ‖isoOffDiag A T z v‖ ≤ 2 * (∑ a : Fin N, ‖v a‖ ^ 2) / |z.im| := by
  have hstar (a : Fin N) : star (v a) * v a = ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsplit : isoOffDiag A T z v =
      isoQuadMinor A T z v - ∑ a : Fin N, ((‖v a‖ ^ 2 : ℝ) : ℂ) * minorResolvent A T z a a := by
    have hq : isoQuadMinor A T z v =
        (∑ a : Fin N, ((‖v a‖ ^ 2 : ℝ) : ℂ) * minorResolvent A T z a a) + isoOffDiag A T z v := by
      rw [isoQuadMinor, isoOffDiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ star (v a) * minorResolvent A T z a b * v b)
        (Finset.mem_univ a), ← Finset.add_sum_erase Finset.univ
        (fun b ↦ if a = b then 0 else star (v a) * minorResolvent A T z a b * v b)
        (Finset.mem_univ a)]
      simp only [↓reduceIte, zero_add]
      congr 1
      · rw [← hstar a]; ring
      · exact Finset.sum_congr rfl fun b hb ↦
          (ite_eq_right (Ne.symm (Finset.mem_erase.mp hb).1)).symm
    linear_combination -hq
  rw [hsplit]
  have hdiag : ‖∑ a : Fin N, ((‖v a‖ ^ 2 : ℝ) : ℂ) * minorResolvent A T z a a‖ ≤
      (∑ a : Fin N, ‖v a‖ ^ 2) / |z.im| := by
    calc ‖∑ a : Fin N, ((‖v a‖ ^ 2 : ℝ) : ℂ) * minorResolvent A T z a a‖
        ≤ ∑ a : Fin N, ‖((‖v a‖ ^ 2 : ℝ) : ℂ) * minorResolvent A T z a a‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin N, ‖v a‖ ^ 2 * |z.im|⁻¹ := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (norm_minorResolvent_apply_le hA T hz a a) (sq_nonneg _)
      _ = (∑ a : Fin N, ‖v a‖ ^ 2) / |z.im| := by rw [← Finset.sum_mul, div_eq_mul_inv]
  calc ‖isoQuadMinor A T z v - ∑ a : Fin N, ((‖v a‖ ^ 2 : ℝ) : ℂ) * minorResolvent A T z a a‖
      ≤ ‖isoQuadMinor A T z v‖ +
          ‖∑ a : Fin N, ((‖v a‖ ^ 2 : ℝ) : ℂ) * minorResolvent A T z a a‖ := norm_sub_le _ _
    _ ≤ (∑ a : Fin N, ‖v a‖ ^ 2) / |z.im| + (∑ a : Fin N, ‖v a‖ ^ 2) / |z.im| :=
        add_le_add (norm_isoQuadMinor_le hA T hz v) hdiag
    _ = 2 * (∑ a : Fin N, ‖v a‖ ^ 2) / |z.im| := by ring

/-- Exact Schur splitting `(G_{ii})⁻¹ = D_i + R_i`. -/
theorem inv_minorResolvent_self_eq_denom_add_rem {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : Fin N) :
    (minorResolvent A ∅ z i i)⁻¹ = isoDiagDenom H P A z i + isoSchurRem H P A z i := by
  rw [inv_minorResolvent_self_eq hA ∅ hz (Finset.notMem_empty i), isoDiagDenom, isoSchurRem,
    isoQuadRow]
  have hsum : ∑ a : Fin N, ∑ b : Fin N,
      minorResolvent A (insert i ∅) z a b *
        (A i a * A b i - if a = b then (wignerEntryVar H P i a : ℂ) else 0) =
      (∑ a : Fin N, ∑ b : Fin N, A i a * minorResolvent A (insert i ∅) z a b * A b i) -
        ∑ a : Fin N, (wignerEntryVar H P i a : ℂ) * minorResolvent A (insert i ∅) z a a := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsum]; ring

/-- Exact finite geometric-series expansion `G_{ii} = S_{i, M} + E_{i, M}` for every `M : ℕ`. -/
theorem minorResolvent_self_eq_isoDiagApprox_add_rem {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (i : Fin N) (hD : isoDiagDenom H P A z i ≠ 0) (M : ℕ) :
    minorResolvent A ∅ z i i = isoDiagApprox H P A z M i + isoDiagRem H P A z M i := by
  have hGne : minorResolvent A ∅ z i i ≠ 0 :=
    minorResolvent_self_ne_zero hA ∅ hz (Finset.notMem_empty i)
  have hstep : (isoDiagDenom H P A z i)⁻¹ +
      (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) * minorResolvent A ∅ z i i =
      minorResolvent A ∅ z i i := by
    have hinv := inv_minorResolvent_self_eq_denom_add_rem H P hA hz i
    have h1 : (isoDiagDenom H P A z i + isoSchurRem H P A z i) * minorResolvent A ∅ z i i = 1 := by
      rw [← hinv, inv_mul_cancel₀ hGne]
    have h2 : isoDiagDenom H P A z i * minorResolvent A ∅ z i i =
        1 - isoSchurRem H P A z i * minorResolvent A ∅ z i i := by linear_combination h1
    calc (isoDiagDenom H P A z i)⁻¹ +
          (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) * minorResolvent A ∅ z i i
        = (isoDiagDenom H P A z i)⁻¹ *
            (1 - isoSchurRem H P A z i * minorResolvent A ∅ z i i) := by ring
      _ = (isoDiagDenom H P A z i)⁻¹ *
            (isoDiagDenom H P A z i * minorResolvent A ∅ z i i) := by rw [← h2]
      _ = minorResolvent A ∅ z i i := inv_mul_cancel_left₀ hD _
  induction M with
  | zero => simp [isoDiagApprox, isoDiagRem]
  | succ m ih =>
      rw [isoDiagApprox, Finset.sum_range_succ, ← isoDiagApprox, isoDiagRem, pow_succ]
      have hcomb : (isoDiagDenom H P A z i)⁻¹ *
            (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) ^ m +
          (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) ^ m *
            (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) *
            minorResolvent A ∅ z i i =
          isoDiagRem H P A z m i := by
        rw [isoDiagRem]
        calc _ = (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) ^ m *
              ((isoDiagDenom H P A z i)⁻¹ +
                (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) *
                  minorResolvent A ∅ z i i) := by ring
          _ = (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) ^ m *
                minorResolvent A ∅ z i i := by rw [hstep]
      linear_combination ih - hcomb

end DeterministicIsotropic

end ProbabilityTheory
