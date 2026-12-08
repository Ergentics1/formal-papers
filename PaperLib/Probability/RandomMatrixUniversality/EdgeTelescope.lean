module

public import PaperLib.Probability.RandomMatrixUniversality.EdgePairSwap

/-!
# Symmetric-Pair Telescoping and Non-Block Edge Lindeberg Bounds

This module builds the symmetric-pair Lindeberg telescoping engine over upper-triangular coordinate
sets and proves the single-step and summed error bounds for non-block coordinate swaps:
1. `pairSet`, `symClose`, `upperTri`, `upperNonBlock`, `upperBlock`, and the general Finset
   telescoping lemma `abs_integral_symClose_swap_le`, together with `hybridCoord` endpoint
   identities (`hybridCoord_symClose_upperNonBlock_eq`, `hybridCoord_symClose_upperBlock_eq`).
2. Deterministic `EdgeEnsembleHyp` sum and cardinality bounds (`sum_norm_M2_off_le`,
   `sum_Ra_Rb_nonCase3_le`, `card_upperCase3_le`, `card_upperCase2_le`, `card_upperBlock_le`).
3. Elementary 3rd-moment AM-GM bound `abs_integral_cube_le_of_var_fourth` and almost-everywhere
   entry bound `ae_norm_mat_zeroPair_le`.
4. Single-step non-block Lindeberg bounds for diagonal swaps (`nonBlock_step_diag_le`, order 2),
   Case 3 pairs (`nonBlock_step_case3_le`, order 3), and Cases 1 & 2 pairs
   (`nonBlock_step_decoupled_le`, order 4 decoupled), plus the summed error bound
   `sum_nonBlock_err_le` over `upperNonBlock E.T`.
-/

noncomputable section

open Complex Finset Filter MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ComplexConjugate ENNReal Matrix NNReal BigOperators Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Section 1: Symmetric-Pair Sets and Finset Telescoping -/

/-- Symmetric coordinate pair `{u}` (diagonal) or `{(u.1, u.2), (u.2, u.1)}` (off-diagonal). -/
def pairSet {N : ℕ} (u : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  if u.1 = u.2 then {u} else {(u.1, u.2), (u.2, u.1)}

/-- Diagonal simplification of `pairSet`. -/
@[simp]
theorem pairSet_diag {N : ℕ} (a : Fin N) : pairSet (a, a) = {(a, a)} := by
  simp [pairSet]

/-- Off-diagonal expansion of `pairSet`. -/
theorem pairSet_of_ne {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    pairSet (a, b) = {(a, b), (b, a)} := by
  simp [pairSet, hab]

/-- Symmetric closure of an upper-triangular coordinate set `U`. -/
def symClose {N : ℕ} (U : Finset (Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  U.biUnion pairSet

/-- Symmetric closure of the empty set is empty. -/
@[simp]
theorem symClose_empty {N : ℕ} : symClose (∅ : Finset (Fin N × Fin N)) = ∅ := by
  simp [symClose]

/-- Symmetric closure distributes over `insert`. -/
theorem symClose_insert {N : ℕ} (u : Fin N × Fin N) (U : Finset (Fin N × Fin N)) :
    symClose (insert u U) = pairSet u ∪ symClose U := by
  simp [symClose]

/-- Membership characterization in `symClose U` for upper-triangular `U`. -/
theorem mem_symClose_iff_of_upper {N : ℕ} {U : Finset (Fin N × Fin N)}
    (hU : ∀ u ∈ U, u.1 ≤ u.2) (p : Fin N × Fin N) :
    p ∈ symClose U ↔ (p.1 ≤ p.2 ∧ p ∈ U) ∨ (p.2 < p.1 ∧ (p.2, p.1) ∈ U) := by
  simp only [symClose, Finset.mem_biUnion, pairSet]
  constructor
  · rintro ⟨u, huU, hpu⟩
    have hule := hU u huU
    by_cases hdiag : u.1 = u.2
    · rw [ite_eq_left hdiag, Finset.mem_singleton] at hpu
      subst hpu
      exact Or.inl ⟨hule, huU⟩
    · rw [ite_eq_right hdiag, Finset.mem_insert, Finset.mem_singleton] at hpu
      have hult : u.1 < u.2 := lt_of_le_of_ne hule hdiag
      rcases hpu with rfl | rfl
      · exact Or.inl ⟨hule, huU⟩
      · exact Or.inr ⟨hult, huU⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨p, h2, ?_⟩
      by_cases hdiag : p.1 = p.2
      · simp [hdiag]
      · simp [hdiag]
    · refine ⟨(p.2, p.1), h2, ?_⟩
      have hne : p.2 ≠ p.1 := h1.ne
      simp [hne]

/-- Inserting a diagonal coordinate into `symClose U` updates `hybridCoord` at `(a, a)`. -/
theorem hybridCoord_symClose_insert_diag {N : ℕ} (ν₁ ν₂ : Fin N × Fin N → Measure ℝ)
    (U : Finset (Fin N × Fin N)) (a : Fin N) :
    hybridCoord ν₁ ν₂ (symClose (insert (a, a) U)) =
      Function.update (hybridCoord ν₁ ν₂ (symClose U)) (a, a) (ν₂ (a, a)) := by
  funext p
  rw [hybridCoord_def, symClose_insert, pairSet_diag]
  by_cases hp : p = (a, a)
  · subst hp; simp [Function.update_self]
  · simp [hybridCoord_def, hp]

/-- Inserting an off-diagonal coordinate `(a, b)` (`a < b`) into `symClose U` performs a
two-coordinate update of `hybridCoord` at `(a, b)` and `(b, a)`. -/
theorem hybridCoord_symClose_insert_off {N : ℕ} (ν₁ ν₂ : Fin N × Fin N → Measure ℝ)
    (U : Finset (Fin N × Fin N)) {a b : Fin N} (hab : a < b) :
    hybridCoord ν₁ ν₂ (symClose (insert (a, b) U)) =
      Function.update (Function.update (hybridCoord ν₁ ν₂ (symClose U)) (a, b) (ν₂ (a, b)))
        (b, a) (ν₂ (b, a)) := by
  funext p
  rw [hybridCoord_def, symClose_insert, pairSet_of_ne hab.ne]
  by_cases hba : p = (b, a)
  · subst hba; simp [Function.update_self]
  · rw [Function.update_of_ne hba]
    by_cases habp : p = (a, b)
    · subst habp; simp [Function.update_self]
    · simp [hybridCoord_def, hba, habp]

/-- General Finset telescoping bound along symmetric closures of upper-triangular sets. -/
theorem abs_integral_symClose_swap_le {N : ℕ} (ν₁ ν₂ : Fin N × Fin N → Measure ℝ)
    (U : Finset (Fin N × Fin N)) (f : (Fin N × Fin N → ℝ) → ℝ) (err : Fin N × Fin N → ℝ)
    (hstep : ∀ S : Finset (Fin N × Fin N), S ⊆ U → ∀ u ∈ U, u ∉ S →
      |∫ g, f g ∂(Measure.pi (hybridCoord ν₁ ν₂ (symClose S))) -
        ∫ g, f g ∂(Measure.pi (hybridCoord ν₁ ν₂ (symClose (insert u S))))| ≤ err u) :
    |∫ g, f g ∂(Measure.pi ν₁) -
      ∫ g, f g ∂(Measure.pi (hybridCoord ν₁ ν₂ (symClose U)))| ≤ ∑ u ∈ U, err u := by
  have hind : ∀ S : Finset (Fin N × Fin N), S ⊆ U →
      |∫ g, f g ∂(Measure.pi ν₁) -
        ∫ g, f g ∂(Measure.pi (hybridCoord ν₁ ν₂ (symClose S)))| ≤ ∑ u ∈ S, err u := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro _
      have heq : hybridCoord ν₁ ν₂ (symClose (∅ : Finset (Fin N × Fin N))) = ν₁ := by
        funext p; simp [hybridCoord_def]
      rw [heq, sub_self, abs_zero, Finset.sum_empty]
    · intro u S huS ih hsub
      have hSU : S ⊆ U := Finset.Subset.trans (Finset.subset_insert u S) hsub
      have huU : u ∈ U := hsub (Finset.mem_insert_self u S)
      have h1 := ih hSU
      have h2 := hstep S hSU u huU huS
      rw [Finset.sum_insert huS]
      have htri : |∫ g, f g ∂(Measure.pi ν₁) -
            ∫ g, f g ∂(Measure.pi (hybridCoord ν₁ ν₂ (symClose (insert u S))))| ≤
          |∫ g, f g ∂(Measure.pi ν₁) -
            ∫ g, f g ∂(Measure.pi (hybridCoord ν₁ ν₂ (symClose S)))| +
          |∫ g, f g ∂(Measure.pi (hybridCoord ν₁ ν₂ (symClose S))) -
            ∫ g, f g ∂(Measure.pi (hybridCoord ν₁ ν₂ (symClose (insert u S))))| :=
        abs_sub_le _ _ _
      linarith
  exact hind U (Finset.Subset.refl U)

/-- A probability measure on `ℝ` concentrated a.e. at `0` equals `Measure.dirac 0`. -/
theorem eq_dirac_zero_of_ae_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, x = 0) : μ = Measure.dirac 0 := by
  ext s hs
  rw [Measure.dirac_apply' 0 hs]
  have hnull : μ {x : ℝ | x ≠ 0} = 0 := ae_iff.mp h
  by_cases h0 : (0 : ℝ) ∈ s
  · rw [Set.indicator_of_mem h0]
    have hsub : sᶜ ⊆ {x : ℝ | x ≠ 0} := fun x hx (h0x : x = 0) ↦ hx (h0x ▸ h0)
    have h1 : μ sᶜ = 0 := measure_mono_null hsub hnull
    have h2 : μ s + μ sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
    rw [h1, add_zero] at h2; exact h2
  · rw [Set.indicator_of_notMem h0]
    have hsub : s ⊆ {x : ℝ | x ≠ 0} := fun x hx (h0x : x = 0) ↦ h0 (h0x ▸ hx)
    exact measure_mono_null hsub hnull

/-- Upper-triangular coordinate pairs `(i, j)` with `i ≤ j`. -/
def upperTri (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun u ↦ u.1 ≤ u.2

/-- Upper-triangular non-block coordinates. -/
def upperNonBlock {N : ℕ} (T : Finset (Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  (upperTri N).filter fun u ↦ u ∉ blockCoords T

/-- Definitional expansion of `upperNonBlock`. -/
theorem upperNonBlock_def {N : ℕ} (T : Finset (Fin N × Fin N)) :
    upperNonBlock T = (upperTri N).filter fun u ↦ u ∉ blockCoords T := by rfl

/-- Upper-triangular block coordinates. -/
def upperBlock {N : ℕ} (T : Finset (Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  (upperTri N).filter fun u ↦ u ∈ blockCoords T

/-- Definitional expansion of `upperBlock`. -/
theorem upperBlock_def {N : ℕ} (T : Finset (Fin N × Fin N)) :
    upperBlock T = (upperTri N).filter fun u ↦ u ∈ blockCoords T := by rfl

/-- Every element of `upperTri N` has `u.1 ≤ u.2`. -/
theorem upperTri_le {N : ℕ} {u : Fin N × Fin N} (hu : u ∈ upperTri N) : u.1 ≤ u.2 :=
  (Finset.mem_filter.mp hu).2

/-- Symmetric closure of `upperBlock T` equals `blockCoords T` on a `GoodGraph`. -/
theorem symClose_upperBlock_eq {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)}
    (hG : GoodGraph N ε T) : symClose (upperBlock T) = blockCoords T := by
  have hup : ∀ u ∈ upperBlock T, u.1 ≤ u.2 := fun u hu ↦
    upperTri_le (Finset.mem_filter.mp hu).1
  ext p
  rw [mem_symClose_iff_of_upper hup]
  simp only [upperBlock, upperTri, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨_, _, hp⟩ | ⟨_, _, hp⟩)
    · exact hp
    · exact blockCoords_symm hG hp
  · intro hp
    by_cases hle : p.1 ≤ p.2
    · exact Or.inl ⟨hle, hle, hp⟩
    · have hlt : p.2 < p.1 := not_le.mp hle
      exact Or.inr ⟨hlt, hlt.le, blockCoords_symm hG hp⟩

/-- Symmetric closure of `upperNonBlock T` equals `Finset.univ \ blockCoords T` on a `GoodGraph`. -/
theorem symClose_upperNonBlock_eq {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)}
    (hG : GoodGraph N ε T) : symClose (upperNonBlock T) = Finset.univ \ blockCoords T := by
  have hup : ∀ u ∈ upperNonBlock T, u.1 ≤ u.2 := fun u hu ↦
    upperTri_le (Finset.mem_filter.mp hu).1
  ext p
  rw [mem_symClose_iff_of_upper hup]
  simp only [upperNonBlock, upperTri, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · rintro (⟨_, _, hp⟩ | ⟨_, _, hp⟩)
    · exact hp
    · exact fun hmem ↦ hp (blockCoords_symm hG hmem)
  · intro hp
    by_cases hle : p.1 ≤ p.2
    · exact Or.inl ⟨hle, hle, hp⟩
    · have hlt : p.2 < p.1 := not_le.mp hle
      exact Or.inr ⟨hlt, hlt.le, fun hmem ↦ hp (blockCoords_symm hG hmem)⟩

/-- After swapping all coordinates in `upperNonBlock E.T`, `hybridCoord` equals
`truncGaussCoord s' ε E.T`. -/
theorem hybridCoord_symClose_upperNonBlock_eq {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (s' : Fin N → Fin N → ℝ) :
    hybridCoord E.ν (truncGaussCoord s' ε E.T) (symClose (upperNonBlock E.T)) =
      truncGaussCoord s' ε E.T := by
  funext p
  rw [hybridCoord_def, symClose_upperNonBlock_eq E.hT]
  by_cases hp : p ∈ blockCoords E.T
  · have hnot : p ∉ Finset.univ \ blockCoords E.T := by simp [hp]
    rw [ite_eq_right hnot, truncGaussCoord_def, ite_eq_left hp]
    exact @eq_dirac_zero_of_ae_eq_zero (E.ν p) (E.hν_prob p) (E.hν_block p hp)
  · have hmem : p ∈ Finset.univ \ blockCoords E.T := by simp [hp]
    rw [ite_eq_left hmem]

/-- After reinserting all coordinates in `upperBlock T`, `hybridCoord` equals
`truncBlockGaussCoord s' ε T`. -/
theorem hybridCoord_symClose_upperBlock_eq {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)}
    (hG : GoodGraph N ε T) (s' : Fin N → Fin N → ℝ) :
    hybridCoord (truncGaussCoord s' ε T) (truncBlockGaussCoord s' ε T) (symClose (upperBlock T)) =
      truncBlockGaussCoord s' ε T := by
  funext p
  rw [hybridCoord_def, symClose_upperBlock_eq hG]
  by_cases hp : p ∈ blockCoords T
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp, truncGaussCoord_def, ite_eq_right hp, truncBlockGaussCoord_def,
      blockGaussCutoff_def, ite_eq_right hp]

/-! ### Section 2: Deterministic Sum, Cardinality, and Moment Bounds -/

/-- For any `a ≠ b` with at least one vertex outside `blockVerts E.T`, `¬ twoStepAdj E.T a b`. -/
theorem not_twoStepAdj_of_not_both_blockVerts {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)}
    (hG : GoodGraph N ε T) {a b : Fin N} (hab : a ≠ b)
    (hnot : ¬ (a ∈ blockVerts T ∧ b ∈ blockVerts T)) : ¬ twoStepAdj T a b := by
  intro hadj
  by_cases ha : a ∈ blockVerts T
  · have hb : b ∉ blockVerts T := fun hb ↦ hnot ⟨ha, hb⟩
    have hadj_symm : twoStepAdj T b a := (equivalence_twoStepAdj_of_goodGraph hG).symm hadj
    have hmem : a ∈ comp T b := by
      rw [comp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hadj_symm⟩
    rw [comp_eq_singleton_of_notMem_blockVerts hb, Finset.mem_singleton] at hmem
    exact hab hmem
  · have hmem : b ∈ comp T a := by
      rw [comp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj⟩
    rw [comp_eq_singleton_of_notMem_blockVerts ha, Finset.mem_singleton] at hmem
    exact hab hmem.symm

/-- Cauchy–Schwarz bound on the sum of off-diagonal entries of `E.M₂` over any set of
off-diagonal pairs `S`. -/
theorem sum_norm_M2_off_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {S : Finset (Fin N × Fin N)} (hS : ∀ u ∈ S, u.1 ≠ u.2) :
    ∑ u ∈ S, ‖E.M₂ u.1 u.2‖ ≤ Real.sqrt C_M * Real.sqrt N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hCM : 0 < C_M := E.hC_M
  have hsq_le : ∑ u ∈ S, ‖E.M₂ u.1 u.2‖ ^ 2 ≤ C_M / (N : ℝ) := by
    have hsub : S ⊆ Finset.univ.filter fun u : Fin N × Fin N ↦ u.1 ≠ u.2 := fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hS u hu⟩
    calc ∑ u ∈ S, ‖E.M₂ u.1 u.2‖ ^ 2
        ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin N × Fin N ↦ u.1 ≠ u.2), ‖E.M₂ u.1 u.2‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖E.M₂ i j‖ ^ 2 := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext j; simp [eq_comm]
      _ ≤ ∑ _i : Fin N, C_M / (N : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ E.hM₂_row i
      _ = (N : ℝ) * (C_M / (N : ℝ) ^ 2) := by simp
      _ = C_M / (N : ℝ) := by field_simp
  have hcard : (S.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : S.card ≤ Fintype.card (Fin N × Fin N) := Finset.card_le_univ S
    have h2 : (S.card : ℝ) ≤ (Fintype.card (Fin N × Fin N) : ℝ) := by exact_mod_cast h1
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using h2
  have hcs : (∑ u ∈ S, ‖E.M₂ u.1 u.2‖) ^ 2 ≤
      (∑ _u ∈ S, (1 : ℝ) ^ 2) * ∑ u ∈ S, ‖E.M₂ u.1 u.2‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun u ↦ ‖E.M₂ u.1 u.2‖)
  have hsum_sq : (∑ u ∈ S, ‖E.M₂ u.1 u.2‖) ^ 2 ≤ C_M * (N : ℝ) := by
    calc (∑ u ∈ S, ‖E.M₂ u.1 u.2‖) ^ 2
        ≤ (S.card : ℝ) * ∑ u ∈ S, ‖E.M₂ u.1 u.2‖ ^ 2 := by simpa using hcs
      _ ≤ (N : ℝ) ^ 2 * (C_M / (N : ℝ)) :=
          mul_le_mul hcard hsq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = C_M * (N : ℝ) := by field_simp
  have hnn : 0 ≤ ∑ u ∈ S, ‖E.M₂ u.1 u.2‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc ∑ u ∈ S, ‖E.M₂ u.1 u.2‖
      = Real.sqrt ((∑ u ∈ S, ‖E.M₂ u.1 u.2‖) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (C_M * (N : ℝ)) := Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt C_M * Real.sqrt N := Real.sqrt_mul hCM.le _

/-- Unified Cases 1 & 2 bound on `∑ R_a * R_b` over all pairs with at least one vertex outside
`blockVerts E.T`: `≤ 16 * √(C_B * C_M) * N^{1/2 - min ε 1 / 12} + 2 * C_M`. -/
theorem sum_Ra_Rb_nonCase3_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {S : Finset (Fin N × Fin N)}
    (hS : ∀ u ∈ S, ¬ (u.1 ∈ blockVerts E.T ∧ u.2 ∈ blockVerts E.T)) :
    ∑ u ∈ S,
      Real.sqrt (∑ k : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) k.1 u.1‖ ^ 2) *
      Real.sqrt (∑ l : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) l.1 u.2‖ ^ 2) ≤
      16 * Real.sqrt (C_B * C_M) * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12) + 2 * C_M := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hCB : 0 < C_B := E.hC_B
  have hCM : 0 < C_M := E.hC_M
  let bNorm : Fin N → ℝ := fun i ↦ Real.sqrt (∑ k : Fin N, ‖E.B k i‖ ^ 2)
  let mNorm : ℝ := Real.sqrt C_M / (N : ℝ)
  have hm_nn : 0 ≤ mNorm := by positivity
  have hb_nn (i : Fin N) : 0 ≤ bNorm i := Real.sqrt_nonneg _
  have hM2_col (i : Fin N) : ∑ k ∈ Finset.univ.erase i, ‖E.M₂ k i‖ ^ 2 ≤ mNorm ^ 2 := by
    have heq : ∑ k ∈ Finset.univ.erase i, ‖E.M₂ k i‖ ^ 2 =
        ∑ k ∈ Finset.univ.erase i, ‖E.M₂ i k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconj : E.M₂ k i = star (E.M₂ i k) := by
        have := congr_fun (congr_fun E.hM₂_herm.eq k) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hconj, norm_star]
    rw [heq]
    exact (E.hM₂_row i).trans_eq (by dsimp only [mNorm]; rw [div_pow, Real.sq_sqrt hCM.le])
  have hsub_M2 (a b : Fin N) :
      ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖E.M₂ k.1 a‖ ^ 2 ≤ mNorm ^ 2 := by
    let f : Fin N → ℝ := fun x ↦ ‖E.M₂ x a‖ ^ 2
    have h1 : ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, f k.1 =
        ∑ k ∈ Finset.univ.filter (fun x : Fin N ↦ x ≠ a ∧ x ≠ b), f k := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun x : Fin N ↦ x ≠ a ∧ x ≠ b))
        (fun _ ↦ by simp)]
    calc ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖E.M₂ k.1 a‖ ^ 2
        = ∑ k ∈ Finset.univ.filter (fun x : Fin N ↦ x ≠ a ∧ x ≠ b), ‖E.M₂ k a‖ ^ 2 := h1
      _ ≤ ∑ k ∈ Finset.univ.erase a, ‖E.M₂ k a‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩)
            fun _ _ _ ↦ sq_nonneg _
      _ ≤ mNorm ^ 2 := hM2_col a
  have hsub_B (a b : Fin N) :
      ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖E.B k.1 a‖ ^ 2 ≤ (bNorm a) ^ 2 := by
    let f : Fin N → ℝ := fun x ↦ ‖E.B x a‖ ^ 2
    have h1 : ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, f k.1 =
        ∑ k ∈ Finset.univ.filter (fun x : Fin N ↦ x ≠ a ∧ x ≠ b), f k := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun x : Fin N ↦ x ≠ a ∧ x ≠ b))
        (fun _ ↦ by simp)]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖E.B k.1 a‖ ^ 2
        = ∑ k ∈ Finset.univ.filter (fun x : Fin N ↦ x ≠ a ∧ x ≠ b), ‖E.B k a‖ ^ 2 := h1
      _ ≤ ∑ k : Fin N, ‖E.B k a‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hR_any (a b : Fin N) :
      Real.sqrt (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.1 a‖ ^ 2) ≤
        2 * (bNorm a + mNorm) := by
    have hsum : ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.1 a‖ ^ 2 ≤
        (2 * (bNorm a + mNorm)) ^ 2 := by
      have h1 : ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.1 a‖ ^ 2 ≤
          2 * (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖E.B k.1 a‖ ^ 2) +
          2 * (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖E.M₂ k.1 a‖ ^ 2) := by
        calc ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.1 a‖ ^ 2
            ≤ ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, (2 * ‖E.B k.1 a‖ ^ 2 + 2 * ‖E.M₂ k.1 a‖ ^ 2) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have htri : ‖(E.B + E.M₂) k.1 a‖ ≤ ‖E.B k.1 a‖ + ‖E.M₂ k.1 a‖ := by
                simpa [Matrix.add_apply] using norm_add_le (E.B k.1 a) (E.M₂ k.1 a)
              nlinarith [norm_nonneg ((E.B + E.M₂) k.1 a),
                sq_nonneg (‖E.B k.1 a‖ - ‖E.M₂ k.1 a‖)]
          _ = 2 * (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖E.B k.1 a‖ ^ 2) +
                2 * (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖E.M₂ k.1 a‖ ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith [hsub_B a b, hsub_M2 a b, hb_nn a, hm_nn]
    calc Real.sqrt (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.1 a‖ ^ 2)
        ≤ Real.sqrt ((2 * (bNorm a + mNorm)) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = 2 * (bNorm a + mNorm) := Real.sqrt_sq (by linarith [hb_nn a, hm_nn])
  have hR_out (a b : Fin N) (ha : a ∉ blockVerts E.T) :
      Real.sqrt (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.1 a‖ ^ 2) ≤ mNorm := by
    have heq : ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.1 a‖ ^ 2 =
        ∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖E.M₂ k.1 a‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.add_apply, E.b_eq_zero_of_notMem_blockVerts_right ha, zero_add]
    rw [heq]
    calc Real.sqrt (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖E.M₂ k.1 a‖ ^ 2)
        ≤ Real.sqrt (mNorm ^ 2) := Real.sqrt_le_sqrt (hsub_M2 a b)
      _ = mNorm := Real.sqrt_sq hm_nn
  have hR_swap (a b : Fin N) :
      ∑ l : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) l.1 b‖ ^ 2 =
      ∑ l : {x : Fin N // x ≠ b ∧ x ≠ a}, ‖(E.B + E.M₂) l.1 b‖ ^ 2 := by
    refine Fintype.sum_equiv
      ⟨fun x ↦ ⟨x.1, x.2.2, x.2.1⟩, fun x ↦ ⟨x.1, x.2.2, x.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      _ _ fun _ ↦ rfl
  have hpt (u : Fin N × Fin N) (hu : u ∈ S) :
      Real.sqrt (∑ k : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) k.1 u.1‖ ^ 2) *
      Real.sqrt (∑ l : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) l.1 u.2‖ ^ 2) ≤
        2 * mNorm * (bNorm u.1 + bNorm u.2 + mNorm) := by
    rw [hR_swap u.1 u.2]
    by_cases ha : u.1 ∈ blockVerts E.T
    · have hb : u.2 ∉ blockVerts E.T := fun hb ↦ hS u hu ⟨ha, hb⟩
      have h1 := hR_any u.1 u.2
      have h2 := hR_out u.2 u.1 hb
      have hmul := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by linarith [hb_nn u.1, hm_nn])
      nlinarith [hb_nn u.2, hm_nn]
    · have h1 := hR_out u.1 u.2 ha
      have h2 := hR_any u.2 u.1
      have hmul := mul_le_mul h1 h2 (Real.sqrt_nonneg _) hm_nn
      nlinarith [hb_nn u.1, hm_nn]
  have hb_sum : ∑ i : Fin N, bNorm i ≤
      4 * Real.sqrt C_B * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12) := by
    have hsupp : ∑ i : Fin N, bNorm i = ∑ i ∈ blockVerts E.T, bNorm i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      dsimp only [bNorm]
      have hz : ∑ k : Fin N, ‖E.B k i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [E.b_eq_zero_of_notMem_blockVerts_right hi]; simp
      rw [hz, Real.sqrt_zero]
    rw [hsupp]
    have hcs : (∑ i ∈ blockVerts E.T, bNorm i) ^ 2 ≤
        ((blockVerts E.T).card : ℝ) * ∑ i ∈ blockVerts E.T, (bNorm i) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (blockVerts E.T) (fun _ ↦ (1 : ℝ)) bNorm
    have hfrob : ∑ i ∈ blockVerts E.T, (bNorm i) ^ 2 ≤
        C_B * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 24) := by
      have h1 : ∑ i ∈ blockVerts E.T, (bNorm i) ^ 2 ≤ ∑ i : Fin N, ∑ k : Fin N, ‖E.B k i‖ ^ 2 := by
        calc ∑ i ∈ blockVerts E.T, (bNorm i) ^ 2
            = ∑ i ∈ blockVerts E.T, ∑ k : Fin N, ‖E.B k i‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ ≤ ∑ i : Fin N, ∑ k : Fin N, ‖E.B k i‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : ∑ i : Fin N, ∑ k : Fin N, ‖E.B k i‖ ^ 2 = ∑ k : Fin N, ∑ i : Fin N, ‖E.B k i‖ ^ 2 :=
        Finset.sum_comm
      have h3 : ∑ k : Fin N, ∑ i : Fin N, ‖E.B k i‖ ^ 2 ≤
          C_B * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 24) := by
        have hraw := mul_le_mul_of_nonneg_right E.hB_frob hNpos.le
        rw [div_mul_cancel₀ _ hNpos.ne'] at hraw
        refine hraw.trans_eq ?_
        rw [mul_assoc, ← Real.rpow_add_one hNpos.ne']
        congr 2; ring
      linarith
    have hcard := card_blockVerts_le E.hN E.hε E.hT
    have hsq : (∑ i ∈ blockVerts E.T, bNorm i) ^ 2 ≤
        (4 * Real.sqrt C_B * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12)) ^ 2 := by
      have hprod : (14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) *
          (C_B * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 24)) =
          14 * C_B * (N : ℝ) ^ ((1 : ℝ) - min ε 1 / 6) := by
        have he : (2 : ℝ) / 3 - min ε 1 / 8 + ((1 : ℝ) / 3 - min ε 1 / 24) =
            1 - min ε 1 / 6 := by ring
        calc (14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) *
              (C_B * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 24))
            = 14 * C_B * ((N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) *
                (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 24)) := by ring
          _ = 14 * C_B * (N : ℝ) ^ ((1 : ℝ) - min ε 1 / 6) := by
              rw [← Real.rpow_add hNpos, he]
      have hrhs : (4 * Real.sqrt C_B * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12)) ^ 2 =
          16 * C_B * (N : ℝ) ^ ((1 : ℝ) - min ε 1 / 6) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCB.le,
          ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12)) 2,
          ← Real.rpow_mul hNpos.le]
        have he : ((1 : ℝ) / 2 - min ε 1 / 12) * (2 : ℕ) = 1 - min ε 1 / 6 := by push_cast; ring
        rw [he]; ring
      have hle16 : 14 * C_B * (N : ℝ) ^ ((1 : ℝ) - min ε 1 / 6) ≤
          16 * C_B * (N : ℝ) ^ ((1 : ℝ) - min ε 1 / 6) := by
        have : 0 ≤ C_B * (N : ℝ) ^ ((1 : ℝ) - min ε 1 / 6) := by positivity
        linarith
      calc (∑ i ∈ blockVerts E.T, bNorm i) ^ 2
          ≤ ((blockVerts E.T).card : ℝ) * ∑ i ∈ blockVerts E.T, (bNorm i) ^ 2 := hcs
        _ ≤ (14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) *
              (C_B * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 24)) :=
            mul_le_mul hcard hfrob (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = 14 * C_B * (N : ℝ) ^ ((1 : ℝ) - min ε 1 / 6) := hprod
        _ ≤ (4 * Real.sqrt C_B * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12)) ^ 2 := by
            rw [hrhs]; exact hle16
    have hnn : 0 ≤ ∑ i ∈ blockVerts E.T, bNorm i := Finset.sum_nonneg fun i _ ↦ hb_nn i
    calc ∑ i ∈ blockVerts E.T, bNorm i
        = Real.sqrt ((∑ i ∈ blockVerts E.T, bNorm i) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((4 * Real.sqrt C_B * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = 4 * Real.sqrt C_B * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12) :=
          Real.sqrt_sq (by positivity)
  calc ∑ u ∈ S,
        Real.sqrt (∑ k : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) k.1 u.1‖ ^ 2) *
        Real.sqrt (∑ l : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) l.1 u.2‖ ^ 2)
      ≤ ∑ u ∈ S, (2 * mNorm * (bNorm u.1 + bNorm u.2 + mNorm)) := Finset.sum_le_sum hpt
    _ ≤ ∑ u : Fin N × Fin N, (2 * mNorm * (bNorm u.1 + bNorm u.2 + mNorm)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦
          mul_nonneg (by positivity) (by linarith [hb_nn u.1, hb_nn u.2, hm_nn])
    _ = 2 * mNorm * (2 * (N : ℝ) * (∑ i : Fin N, bNorm i) + (N : ℝ) ^ 2 * mNorm) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ = 4 * Real.sqrt C_M * (∑ i : Fin N, bNorm i) + 2 * C_M := by
        dsimp only [mNorm]
        have hsqM : Real.sqrt C_M ^ 2 = C_M := Real.sq_sqrt hCM.le
        field_simp
        nlinarith [hsqM]
    _ ≤ 4 * Real.sqrt C_M * (4 * Real.sqrt C_B * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12)) +
          2 * C_M := by
        linarith [mul_le_mul_of_nonneg_left hb_sum (by positivity : 0 ≤ 4 * Real.sqrt C_M)]
    _ = 16 * Real.sqrt (C_B * C_M) * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12) + 2 * C_M := by
        rw [Real.sqrt_mul hCB.le]; ring

/-- Cardinality bound on Case 3 pairs `(a, b) ∈ blockVerts T ×ˢ blockVerts T`. -/
theorem card_upperCase3_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {T : Finset (Fin N × Fin N)} (hG : GoodGraph N ε T) {S : Finset (Fin N × Fin N)}
    (hS : ∀ u ∈ S, u.1 ∈ blockVerts T ∧ u.2 ∈ blockVerts T) :
    (S.card : ℝ) ≤ 196 * (N : ℝ) ^ ((4 : ℝ) / 3 - min ε 1 / 4) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub : S ⊆ blockVerts T ×ˢ blockVerts T := fun u hu ↦
    Finset.mem_product.mpr (hS u hu)
  have hcard : (S.card : ℝ) ≤ ((blockVerts T).card : ℝ) ^ 2 := by
    have h1 : S.card ≤ (blockVerts T).card * (blockVerts T).card := by
      simpa [Finset.card_product] using Finset.card_le_card hsub
    have h2 : (S.card : ℝ) ≤ ((blockVerts T).card : ℝ) * ((blockVerts T).card : ℝ) := by
      exact_mod_cast h1
    simpa [sq] using h2
  have hbv := card_blockVerts_le hN hε hG
  calc (S.card : ℝ) ≤ ((blockVerts T).card : ℝ) ^ 2 := hcard
    _ ≤ (14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hbv 2
    _ = 196 * (N : ℝ) ^ ((4 : ℝ) / 3 - min ε 1 / 4) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) 2,
          ← Real.rpow_mul hNpos.le]
        have he : ((2 : ℝ) / 3 - min ε 1 / 8) * (2 : ℕ) = (4 : ℝ) / 3 - min ε 1 / 4 := by
          push_cast; ring
        rw [he]; norm_num

/-- Cardinality bound on Case 2 pairs (`u.1 ∈ blockVerts T ∨ u.2 ∈ blockVerts T`). -/
theorem card_upperCase2_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {T : Finset (Fin N × Fin N)} (hG : GoodGraph N ε T) {S : Finset (Fin N × Fin N)}
    (hS : ∀ u ∈ S, u.1 ∈ blockVerts T ∨ u.2 ∈ blockVerts T) :
    (S.card : ℝ) ≤ 28 * (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub : S ⊆ (blockVerts T ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ blockVerts T) := fun u hu ↦ by
    rcases hS u hu with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, h2⟩)
  have hcard : (S.card : ℝ) ≤ 2 * ((blockVerts T).card : ℝ) * (N : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (S.card : ℝ) ≤ ((blockVerts T).card : ℝ) * (N : ℝ) +
        (N : ℝ) * ((blockVerts T).card : ℝ) := by exact_mod_cast h1
    linarith
  have hbv := card_blockVerts_le hN hε hG
  calc (S.card : ℝ) ≤ 2 * ((blockVerts T).card : ℝ) * (N : ℝ) := hcard
    _ ≤ 2 * (14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) * (N : ℝ) := by nlinarith [hbv, hNpos]
    _ = 28 * ((N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) * (N : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = 28 * (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8) := by
        rw [← Real.rpow_add hNpos]; congr 2; ring

/-- Cardinality bound on `upperBlock T` for a `GoodGraph`: `≤ 7 * N^{2/3 - min ε 1 / 8}`. -/
theorem card_upperBlock_le {N : ℕ} (hN : 0 < N) {ε : ℝ}
    {T : Finset (Fin N × Fin N)} (hG : GoodGraph N ε T) :
    ((upperBlock T).card : ℝ) ≤ 7 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hsub : upperBlock T ⊆ blockCoords T := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have h1 : ((upperBlock T).card : ℝ) ≤ ((blockCoords T).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 : ((blockCoords T).card : ℝ) ≤
      6 * ((T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card : ℝ) +
      ((T.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ) := by
    exact_mod_cast card_blockCoords_le_of_goodGraph hG
  have hG' := (goodGraph_def N ε T).mp hG
  have hdiag_le : (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 24) ≤
      (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_right ε 1])
  linarith [h1, h2, hG'.2.2.2.1, hG'.2.2.2.2, hdiag_le]

/-- Elementary AM-GM 3rd-moment bound from 2nd and 4th moments:
`|∫ x^3 ∂μ| ≤ (C_4 + C_v) / (2 * N * √N)`. -/
theorem abs_integral_cube_le_of_var_fourth {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {C_v C_4 M : ℝ}
    (hM : ∀ᵐ x ∂μ, |x| ≤ M)
    (hv : ∫ x, x ^ 2 ∂μ ≤ C_v / N)
    (h4 : ∫ x, x ^ 4 ∂μ ≤ C_4 / (N : ℝ) ^ 2) :
    |∫ x, x ^ 3 ∂μ| ≤ (C_4 + C_v) / (2 * (N : ℝ) * Real.sqrt N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hint (k : ℕ) : Integrable (fun x : ℝ ↦ |x| ^ k) μ :=
    Integrable.of_bound (continuous_abs.pow k).aestronglyMeasurable (|M| ^ k)
      (by filter_upwards [hM] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) k)]
          exact pow_le_pow_left₀ (abs_nonneg x) (hx.trans (le_abs_self M)) k)
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := by simpa [sq_abs] using hint 2
  have hint4 : Integrable (fun x : ℝ ↦ x ^ 4) μ := by
    have heq : (fun x : ℝ ↦ x ^ 4) = fun x ↦ |x| ^ 4 := funext fun x ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [heq]; exact hint 4
  have hpt : ∀ x : ℝ, 2 * Real.sqrt N * |x| ^ 3 ≤ (N : ℝ) * x ^ 4 + x ^ 2 := fun x ↦ by
    have hsq : 0 ≤ (Real.sqrt N * x ^ 2 - |x|) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt N * x ^ 2 - |x|) ^ 2 =
        (N : ℝ) * x ^ 4 - 2 * Real.sqrt N * |x| ^ 3 + x ^ 2 := by
      have habs2 : |x| ^ 2 = x ^ 2 := sq_abs x
      have habs3 : x ^ 2 * |x| = |x| ^ 3 := by rw [← habs2]; ring
      calc (Real.sqrt N * x ^ 2 - |x|) ^ 2
          = Real.sqrt N ^ 2 * x ^ 4 - 2 * Real.sqrt N * (x ^ 2 * |x|) + |x| ^ 2 := by ring
        _ = (N : ℝ) * x ^ 4 - 2 * Real.sqrt N * |x| ^ 3 + x ^ 2 := by
            rw [Real.sq_sqrt hNpos.le, habs3, habs2]
    linarith
  have hsum_int : Integrable (fun x : ℝ ↦ (N : ℝ) * x ^ 4 + x ^ 2) μ :=
    (hint4.const_mul (N : ℝ)).add hint2
  have hmono := integral_mono ((hint 3).const_mul (2 * Real.sqrt N)) hsum_int hpt
  rw [integral_const_mul, integral_add (hint4.const_mul (N : ℝ)) hint2,
    integral_const_mul] at hmono
  have hsum : (N : ℝ) * ∫ x, x ^ 4 ∂μ + ∫ x, x ^ 2 ∂μ ≤ (C_4 + C_v) / (N : ℝ) := by
    calc (N : ℝ) * ∫ x, x ^ 4 ∂μ + ∫ x, x ^ 2 ∂μ
        ≤ (N : ℝ) * (C_4 / (N : ℝ) ^ 2) + C_v / (N : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left h4 hNpos.le) hv
      _ = (C_4 + C_v) / (N : ℝ) := by field_simp
  have habs : |∫ x, x ^ 3 ∂μ| ≤ ∫ x, |x| ^ 3 ∂μ := by
    calc |∫ x, x ^ 3 ∂μ| ≤ ∫ x, |x ^ 3| ∂μ := abs_integral_le_integral_abs
      _ = ∫ x, |x| ^ 3 ∂μ := by simp_rw [abs_pow]
  have hdiv : ∫ x, |x| ^ 3 ∂μ ≤ (C_4 + C_v) / (2 * (N : ℝ) * Real.sqrt N) := by
    have h2 : 2 * Real.sqrt N * ∫ x, |x| ^ 3 ∂μ ≤ (C_4 + C_v) / (N : ℝ) := hmono.trans hsum
    rw [le_div_iff₀ (by positivity : 0 < 2 * (N : ℝ) * Real.sqrt N)]
    have h3 := mul_le_mul_of_nonneg_right h2 hNpos.le
    rw [div_mul_cancel₀ _ hNpos.ne'] at h3
    linarith
  exact habs.trans hdiv

/-- Almost-everywhere uniform entry bound `‖E.mat (zeroPair g a b) i j‖ ≤ 5 + C_M` under
`Measure.pi E.ν` whenever `‖E.B‖ ≤ 1 / 16`. -/
theorem ae_norm_mat_zeroPair_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (hB_norm : ‖E.B‖ ≤ 1 / 16) (a b : Fin N) :
    ∀ᵐ g ∂(Measure.pi E.ν), ∀ i j : Fin N, ‖E.mat (zeroPair g a b) i j‖ ≤ 5 + C_M := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr E.hN
  have hcoord (p : Fin N × Fin N) : ∀ᵐ g ∂(Measure.pi E.ν), |g p| ≤ 2 := by
    have h1d : ∀ᵐ x ∂(E.ν p), |x| ≤ 2 := by
      by_cases hpB : p ∈ blockCoords E.T
      · filter_upwards [E.hν_block p hpB] with x hx; simp [hx]
      · filter_upwards [E.hν_bdd p hpB] with x hx
        have hcut : stage2Cutoff N ε p ≤ 1 := by
          rw [stage2Cutoff_def]
          split_ifs
          · exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by
              rw [stage2DiagExp_def, stage2Delta_def]
              linarith [le_min E.hε.le zero_le_one])
          · exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by
              rw [stage2OffExp_def, stage2Delta_def]
              linarith [le_min E.hε.le zero_le_one])
        linarith
    have hmp := @MeasureTheory.measurePreserving_eval (Fin N × Fin N) (fun _ ↦ ℝ) _ _ _ E.hν_prob p
    exact hmp.quasiMeasurePreserving.ae h1d
  have hall : ∀ᵐ g ∂(Measure.pi E.ν), ∀ p : Fin N × Fin N, |g p| ≤ 2 :=
    ae_all_iff.mpr hcoord
  filter_upwards [hall] with g hg i j
  have hzp (p : Fin N × Fin N) : |zeroPair g a b p| ≤ 2 := by
    rw [zeroPair_def]
    by_cases hba : p = (b, a)
    · subst hba; simp
    · rw [Function.update_of_ne hba]
      by_cases hab : p = (a, b)
      · subst hab; simp
      · rw [Function.update_of_ne hab]; exact hg p
  have hherm : ‖hermOfCoord (zeroPair g a b) i j‖ ≤ 4 := by
    rw [hermOfCoord_def]
    split_ifs with hlt heq
    · have h1 := Complex.norm_le_abs_re_add_abs_im
        (⟨zeroPair g a b (i, j), zeroPair g a b (j, i)⟩ : ℂ)
      linarith [hzp (i, j), hzp (j, i)]
    · have h1 := Complex.norm_le_abs_re_add_abs_im (⟨zeroPair g a b (i, i), 0⟩ : ℂ)
      simp only [abs_zero, add_zero] at h1
      linarith [hzp (i, i)]
    · have h1 := Complex.norm_le_abs_re_add_abs_im
        (⟨zeroPair g a b (j, i), -zeroPair g a b (i, j)⟩ : ℂ)
      simp only [abs_neg] at h1
      linarith [hzp (j, i), hzp (i, j)]
  have hB : ‖E.B i j‖ ≤ 1 :=
    (norm_entry_le_l2_opNorm E.B i j).trans (hB_norm.trans (by norm_num))
  have hM2 : ‖E.M₂ i j‖ ≤ C_M := by
    have h1 := (norm_entry_le_l2_opNorm E.M₂ i j).trans E.hM₂_op
    have hs1 : (1 : ℝ) ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
    exact h1.trans (div_le_self E.hC_M.le hs1)
  rw [EdgeEnsembleHyp.mat_def, Matrix.add_apply, Matrix.add_apply]
  have htri1 := norm_add_le (hermOfCoord (zeroPair g a b) i j) (E.B i j + E.M₂ i j)
  have htri2 := norm_add_le (E.B i j) (E.M₂ i j)
  linarith

/-! ### Section 3: Non-Block Lindeberg Step Bounds and Error Sum -/

/-- Single diagonal non-block Lindeberg step bound (order 2). -/
theorem nonBlock_step_diag_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β p_bad L_bnd : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 1) (hβ₀_le : β₀ ≤ 1 / 4)
    (hr₀_pos : 0 < r₀) (hr₀_sq : r₀ ^ 2 = 8 * C_v / (N : ℝ))
    (hr₀_le : 32 * (Real.sqrt 2 * r₀) ≤ 1 / 4)
    (hτ_diag_le : 2 * (N : ℝ) ^ (-stage2DiagExp ε) ≤ 1 / 16)
    (hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * r₀) ≤ β)
    (hp_bad_nn : 0 ≤ p_bad) (hL_nn : 0 ≤ L_bnd)
    {a : Fin N} (ha_notB : (a, a) ∉ blockCoords E.T)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_zero : ∫ x, x ∂μ = 0)
    (hμ_bdd : ∀ᵐ x ∂μ, |x| ≤ 2 * (N : ℝ) ^ (-stage2DiagExp ε))
    (hμ_var : ∫ x, x ^ 2 ∂μ ≤ C_v / (N : ℝ))
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_prob : (Measure.pi E.ν).real Ωᶜ ≤ p_bad)
    (hΩ_loc : ∀ g ∈ Ω, ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ‖E.res g ((Ev : ℂ) + (η : ℂ) * I) a a -
        blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) a a‖ ≤ β₀) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi E.ν) -
        ∫ g, F g ∂(Measure.pi (Function.update E.ν (a, a) μ))| ≤
      2 * (1 + L_bnd) * p_bad + 4096 * edgeCutoffDerivMax * β * (C_v / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hCv : 0 < C_v := E.hC_v
  have hM := edgeCutoffDerivMax_pos.le
  have h1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h32r₀_le : 32 * r₀ ≤ 1 / 4 := by nlinarith [hr₀_pos, hr₀_le]
  have hcut_aa : stage2Cutoff N ε (a, a) = (N : ℝ) ^ (-stage2DiagExp ε) := by
    rw [stage2Cutoff_def, ite_eq_left rfl]
  have hν_bdd : ∀ᵐ x ∂(E.ν (a, a)), |x| ≤ 2 * (N : ℝ) ^ (-stage2DiagExp ε) := by
    simpa [hcut_aa] using E.hν_bdd (a, a) ha_notB
  have hr₀_prob : 1 / 2 ≤ (E.ν (a, a)).real {x : ℝ | |x| ≤ r₀} :=
    @half_le_measureReal_abs_le_of_second_moment (E.ν (a, a)) (E.hν_prob (a, a))
      (C_v / (N : ℝ)) r₀ (2 * (N : ℝ) ^ (-stage2DiagExp ε)) hr₀_pos hν_bdd
      (E.hν_var (a, a))
      (by rw [hr₀_sq, mul_div_assoc]; linarith [show 0 < C_v / (N : ℝ) by positivity])
  have hβ_diag : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * r₀ ≤ β :=
    fun Ev hEv ↦ by nlinarith [hβ_im Ev hEv, hr₀_pos]
  have hswap := @abs_integral_singleDiagSwap_le N c₁ c₂ c₃ ε C_B C_M C_v C_4 E hB_norm
    E₁ E₂ η β₀ r₀ β (2 * (N : ℝ) ^ (-stage2DiagExp ε)) hE₁ hE₂ hη hη_le hβ_nn hβ_le
    hβ₀_le h32r₀_le hτ_diag_le hβ_diag a μ inferInstance hμ_zero hν_bdd hμ_bdd hr₀_prob
    Ω hΩ_meas hΩ_loc
  dsimp only at hswap ⊢
  have hvar_sum : (∫ x, x ^ 2 ∂(E.ν (a, a))) + (∫ x, x ^ 2 ∂μ) ≤ 2 * (C_v / (N : ℝ)) := by
    linarith [E.hν_var (a, a), hμ_var]
  have hprob_le : 2 * (Measure.pi E.ν).real Ωᶜ ≤ 2 * (1 + L_bnd) * p_bad := by
    nlinarith [hΩ_prob, hL_nn, hp_bad_nn]
  have hvar_mul : 2048 * edgeCutoffDerivMax * β *
      ((∫ x, x ^ 2 ∂(E.ν (a, a))) + (∫ x, x ^ 2 ∂μ)) ≤
      4096 * edgeCutoffDerivMax * β * (C_v / (N : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hvar_sum
      (by positivity : 0 ≤ 2048 * edgeCutoffDerivMax * β)
    linarith
  exact hswap.trans (add_le_add hprob_le hvar_mul)

private lemma pair_swap_moments_aux {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_sq : r₀ ^ 2 = 8 * C_v / (N : ℝ))
    {a b : Fin N} (hab : a < b)
    (hab_notB : (a, b) ∉ blockCoords E.T) (hba_notB : (b, a) ∉ blockCoords E.T)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_bdd : ∀ᵐ s ∂μ₁, |s| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε))
    (hμ₂_bdd : ∀ᵐ t ∂μ₂, |t| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε))
    (hμ₁_var : ∫ s, s ^ 2 ∂μ₁ ≤ C_v / (N : ℝ)) (hμ₂_var : ∫ t, t ^ 2 ∂μ₂ ≤ C_v / (N : ℝ))
    (hμ₁_fourth : ∫ s, s ^ 4 ∂μ₁ ≤ C_4 / (N : ℝ) ^ 2)
    (hμ₂_fourth : ∫ t, t ^ 4 ∂μ₂ ≤ C_4 / (N : ℝ) ^ 2)
    (hμ₁_match : |∫ s, s ^ 2 ∂μ₁ - E.s a b / 2| ≤ C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4))
    (hμ₂_match : |∫ t, t ^ 2 ∂μ₂ - E.s b a / 2| ≤ C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) :
    (∀ᵐ s ∂(E.ν (a, b)), |s| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε)) ∧
    (∀ᵐ t ∂(E.ν (b, a)), |t| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε)) ∧
    (1 / 2 ≤ ((E.ν (a, b)).prod (E.ν (b, a))).real {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀}) ∧
    (|∫ s, s ^ 2 ∂(E.ν (a, b)) - ∫ s, s ^ 2 ∂μ₁| +
        |∫ t, t ^ 2 ∂(E.ν (b, a)) - ∫ t, t ^ 2 ∂μ₂| ≤
      4 * (C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4))) ∧
    ((∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂((E.ν (a, b)).prod (E.ν (b, a)))) +
      (∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(μ₁.prod μ₂)) ≤
      2 * ((2 * C_4 + C_v) / ((N : ℝ) * Real.sqrt N))) := by
  have hcut_ab : stage2Cutoff N ε (a, b) = (N : ℝ) ^ (-stage2OffExp ε) := by
    rw [stage2Cutoff_def, ite_eq_right hab.ne]
  have hcut_ba : stage2Cutoff N ε (b, a) = (N : ℝ) ^ (-stage2OffExp ε) := by
    rw [stage2Cutoff_def, ite_eq_right hab.ne']
  have hν₁_bdd : ∀ᵐ s ∂(E.ν (a, b)), |s| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε) := by
    simpa [hcut_ab] using E.hν_bdd (a, b) hab_notB
  have hν₂_bdd : ∀ᵐ t ∂(E.ν (b, a)), |t| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε) := by
    simpa [hcut_ba] using E.hν_bdd (b, a) hba_notB
  refine ⟨hν₁_bdd, hν₂_bdd, ?_, ?_, ?_⟩
  · exact @half_le_prod_measureReal_abs_le_of_second_moment (E.ν (a, b)) (E.ν (b, a))
      (E.hν_prob (a, b)) (E.hν_prob (b, a)) (C_v / (N : ℝ)) r₀
      (2 * (N : ℝ) ^ (-stage2OffExp ε)) hr₀_pos hν₁_bdd hν₂_bdd
      (E.hν_var (a, b)) (E.hν_var (b, a)) (by rw [hr₀_sq, mul_div_assoc])
  · have ht1 := abs_sub_le (∫ s, s ^ 2 ∂(E.ν (a, b))) (E.s a b / 2) (∫ s, s ^ 2 ∂μ₁)
    rw [abs_sub_comm (E.s a b / 2)] at ht1
    have ht2 := abs_sub_le (∫ t, t ^ 2 ∂(E.ν (b, a))) (E.s b a / 2) (∫ t, t ^ 2 ∂μ₂)
    rw [abs_sub_comm (E.s b a / 2)] at ht2
    linarith [E.hν_match (a, b) hab_notB hab.ne, E.hν_match (b, a) hba_notB hab.ne',
      hμ₁_match, hμ₂_match]
  · have h1 := @integral_sqrt_sq_add_sq_cube_le (E.ν (a, b)) (E.ν (b, a))
      (E.hν_prob (a, b)) (E.hν_prob (b, a)) N E.hN C_v C_4
      (2 * (N : ℝ) ^ (-stage2OffExp ε)) hν₁_bdd hν₂_bdd (E.hν_var (a, b)) (E.hν_var (b, a))
      (E.hν_fourth (a, b)) (E.hν_fourth (b, a))
    have h2 := @integral_sqrt_sq_add_sq_cube_le μ₁ μ₂ inferInstance inferInstance
      N E.hN C_v C_4 (2 * (N : ℝ) ^ (-stage2OffExp ε)) hμ₁_bdd hμ₂_bdd
      hμ₁_var hμ₂_var hμ₁_fourth hμ₂_fourth
    linarith

/-- Component double-sum bound for non-two-step-adjacent vertices under the entry cutoff. -/
theorem offBlock_comp_sum_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hg_supp : ∀ p ∉ blockCoords E.T, |g p| ≤ 2 * stage2Cutoff N ε p)
    {i j : Fin N} (hnot2 : ¬ twoStepAdj E.T i j) :
    16 * ∑ c ∈ comp E.T i, ∑ d ∈ comp E.T j, ‖hermOfCoord g c d‖ ≤
      576 * (N : ℝ) ^ (-stage2OffExp ε) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have heq := equivalence_twoStepAdj_of_goodGraph E.hT
  have hterm (c d : Fin N) (hc : c ∈ comp E.T i) (hd : d ∈ comp E.T j) :
      ‖hermOfCoord g c d‖ ≤ 4 * (N : ℝ) ^ (-stage2OffExp ε) := by
    have hic : twoStepAdj E.T i c := (Finset.mem_filter.mp (by rwa [comp_def] at hc)).2
    have hjd : twoStepAdj E.T j d := (Finset.mem_filter.mp (by rwa [comp_def] at hd)).2
    have hcd : ¬ twoStepAdj E.T c d := fun h ↦ hnot2 (heq.trans (heq.trans hic h) (heq.symm hjd))
    have hne : c ≠ d := fun h ↦ hcd (h ▸ heq.refl c)
    have hnotB1 : (c, d) ∉ blockCoords E.T := fun h ↦ hcd (twoStepAdj_of_mem_blockCoords h)
    have hnotB2 : (d, c) ∉ blockCoords E.T := fun h ↦ hnotB1 (blockCoords_symm E.hT h)
    have h1 := hg_supp (c, d) hnotB1; simp only [stage2Cutoff_def, hne, ↓reduceIte] at h1
    have h2 := hg_supp (d, c) hnotB2; simp only [stage2Cutoff_def, hne.symm, ↓reduceIte] at h2
    linarith [norm_hermOfCoord_apply_le g c d]
  have hci : ((comp E.T i).card : ℝ) ≤ 3 := by
    exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
  have hcj : ((comp E.T j).card : ℝ) ≤ 3 := by
    exact_mod_cast card_comp_le_three_of_goodGraph E.hT j
  have hsum : ∑ c ∈ comp E.T i, ∑ d ∈ comp E.T j, ‖hermOfCoord g c d‖ ≤
      36 * (N : ℝ) ^ (-stage2OffExp ε) := by
    calc ∑ c ∈ comp E.T i, ∑ d ∈ comp E.T j, ‖hermOfCoord g c d‖
        ≤ ∑ _c ∈ comp E.T i, ∑ _d ∈ comp E.T j, (4 * (N : ℝ) ^ (-stage2OffExp ε)) :=
          Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum fun d hd ↦ hterm c d hc hd
      _ = ((comp E.T i).card : ℝ) * (((comp E.T j).card : ℝ) *
            (4 * (N : ℝ) ^ (-stage2OffExp ε))) := by simp [Finset.sum_const]
      _ ≤ 3 * (3 * (4 * (N : ℝ) ^ (-stage2OffExp ε))) :=
          mul_le_mul hci (mul_le_mul_of_nonneg_right hcj (by positivity))
            (by positivity) (by norm_num)
      _ = 36 * (N : ℝ) ^ (-stage2OffExp ε) := by ring
  linarith

/-- Single Case-3 off-diagonal non-block Lindeberg step bound (order 3). -/
theorem nonBlock_step_case3_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β p_bad L_bnd : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_le : β ≤ 1) (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4)
    (hr₀_pos : 0 < r₀) (hr₀_sq : r₀ ^ 2 = 8 * C_v / (N : ℝ))
    (hr₀_le : 32 * (Real.sqrt 2 * r₀) ≤ 1 / 4)
    (hτ_off_le : Real.sqrt 2 * (2 * (N : ℝ) ^ (-stage2OffExp ε)) ≤ 1 / 16)
    (hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * r₀) ≤ β)
    (hp_bad_nn : 0 ≤ p_bad) (hL_nn : 0 ≤ L_bnd)
    {a b : Fin N} (hab : a < b)
    (hab_notB : (a, b) ∉ blockCoords E.T) (hba_notB : (b, a) ∉ blockCoords E.T)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_zero : ∫ s, s ∂μ₁ = 0) (hμ₂_zero : ∫ t, t ∂μ₂ = 0)
    (hμ₁_bdd : ∀ᵐ s ∂μ₁, |s| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε))
    (hμ₂_bdd : ∀ᵐ t ∂μ₂, |t| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε))
    (hμ₁_var : ∫ s, s ^ 2 ∂μ₁ ≤ C_v / (N : ℝ)) (hμ₂_var : ∫ t, t ^ 2 ∂μ₂ ≤ C_v / (N : ℝ))
    (hμ₁_fourth : ∫ s, s ^ 4 ∂μ₁ ≤ C_4 / (N : ℝ) ^ 2)
    (hμ₂_fourth : ∫ t, t ^ 4 ∂μ₂ ≤ C_4 / (N : ℝ) ^ 2)
    (hμ₁_match : |∫ s, s ^ 2 ∂μ₁ - E.s a b / 2| ≤ C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4))
    (hμ₂_match : |∫ t, t ^ 2 ∂μ₂ - E.s b a / 2| ≤ C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4))
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_prob : (Measure.pi E.ν).real Ωᶜ ≤ p_bad)
    (hΩ_loc : ∀ g ∈ Ω, |g (a, b)| ≤ r₀ → |g (b, a)| ≤ r₀ →
      ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖E.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi E.ν) -
        ∫ g, F g ∂(Measure.pi (Function.update (Function.update E.ν (a, b) μ₁) (b, a) μ₂))| ≤
      2 * (1 + L_bnd) * p_bad +
      4096 * edgeCutoffDerivMax * (C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) +
      80000000 * edgeCutoffDerivMax * ((2 * C_4 + C_v) / ((N : ℝ) * Real.sqrt N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hM := edgeCutoffDerivMax_pos.le
  have hτ_off_nn : 0 ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε) := by positivity
  obtain ⟨hν₁_bdd, hν₂_bdd, hr₀_prob, hV_diff, hI₃_sum⟩ :=
    pair_swap_moments_aux E hr₀_pos hr₀_sq hab hab_notB hba_notB μ₁ μ₂ hμ₁_bdd hμ₂_bdd
      hμ₁_var hμ₂_var hμ₁_fourth hμ₂_fourth hμ₁_match hμ₂_match
  have hβ1_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ +
        32 * (Real.sqrt 2 * r₀) ≤ 1 := fun Ev hEv ↦ (hβ_im Ev hEv).trans hβ_le
  have hβ1_off : β₀ + 32 * (Real.sqrt 2 * r₀) + (4 / 3) * ‖E.B‖ ≤ 1 := by linarith
  have hswap := @abs_integral_singleOffDiagSwap_case3_le N c₁ c₂ c₃ ε C_B C_M C_v C_4
    E hB_norm E₁ E₂ η β₀ r₀ 1 (2 * (N : ℝ) ^ (-stage2OffExp ε))
    hE₁ hE₂ hη hη_le zero_le_one le_rfl hβ₀_nn hβ₀_le hr₀_pos.le hr₀_le hτ_off_nn
    hτ_off_le hβ1_im hβ1_off a b hab μ₁ μ₂ inferInstance inferInstance
    hμ₁_zero hμ₂_zero hν₁_bdd hν₂_bdd hμ₁_bdd hμ₂_bdd hr₀_prob Ω hΩ_meas hΩ_loc
  dsimp only at hswap ⊢
  have hprob_le : 2 * (Measure.pi E.ν).real Ωᶜ ≤ 2 * (1 + L_bnd) * p_bad := by
    nlinarith [hΩ_prob, hL_nn, hp_bad_nn]
  have hV_mul := mul_le_mul_of_nonneg_left hV_diff (by positivity : 0 ≤ 1024 * edgeCutoffDerivMax)
  have hI3_mul := mul_le_mul_of_nonneg_left hI₃_sum
    (by positivity : 0 ≤ 40000000 * edgeCutoffDerivMax)
  linarith

/-- Single decoupled off-diagonal non-block Lindeberg step bound (order 4, Cases 1 & 2). -/
theorem nonBlock_step_decoupled_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β p_bad : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ16 : β ≤ 1 / 16) (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4)
    (hr₀_pos : 0 < r₀) (hr₀_sq : r₀ ^ 2 = 8 * C_v / (N : ℝ))
    (hr₀_le : 32 * (Real.sqrt 2 * r₀) ≤ 1 / 4)
    (hτ_off_le : Real.sqrt 2 * (2 * (N : ℝ) ^ (-stage2OffExp ε)) ≤ 1 / 16)
    (hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * r₀) ≤ β)
    {a b : Fin N} (hab : a < b) (hnot2 : ¬ twoStepAdj E.T a b)
    (hab_notB : (a, b) ∉ blockCoords E.T) (hba_notB : (b, a) ∉ blockCoords E.T)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_zero : ∫ s, s ∂μ₁ = 0) (hμ₂_zero : ∫ t, t ∂μ₂ = 0)
    (hμ₁_bdd : ∀ᵐ s ∂μ₁, |s| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε))
    (hμ₂_bdd : ∀ᵐ t ∂μ₂, |t| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε))
    (hμ₁_var : ∫ s, s ^ 2 ∂μ₁ ≤ C_v / (N : ℝ)) (hμ₂_var : ∫ t, t ^ 2 ∂μ₂ ≤ C_v / (N : ℝ))
    (hμ₁_fourth : ∫ s, s ^ 4 ∂μ₁ ≤ C_4 / (N : ℝ) ^ 2)
    (hμ₂_fourth : ∫ t, t ^ 4 ∂μ₂ ≤ C_4 / (N : ℝ) ^ 2)
    (hμ₁_match : |∫ s, s ^ 2 ∂μ₁ - E.s a b / 2| ≤ C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4))
    (hμ₂_match : |∫ t, t ^ 2 ∂μ₂ - E.s b a / 2| ≤ C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4))
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_prob : (Measure.pi E.ν).real Ωᶜ ≤ p_bad)
    (hΩ_loc : ∀ g ∈ Ω, |g (a, b)| ≤ r₀ → |g (b, a)| ≤ r₀ →
      ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖E.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) :
    let K_M : ℝ := 2 * (C_4 + C_v) / ((N : ℝ) * Real.sqrt N)
    let L_bnd : ℝ := K_M * (12 * edgeCutoffDerivMax * ((N : ℝ) * (5 + C_M) ^ 2 / η))
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi E.ν) -
        ∫ g, F g ∂(Measure.pi (Function.update (Function.update E.ν (a, b) μ₁) (b, a) μ₂))| ≤
      2 * (1 + L_bnd) * p_bad +
      K_M * (12 * edgeCutoffDerivMax *
        (Real.sqrt (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.1 a‖ ^ 2) *
         Real.sqrt (∑ l : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) l.1 b‖ ^ 2) / η)) +
      4096 * edgeCutoffDerivMax * β * (C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) +
      (80000 * edgeCutoffDerivMax * β ^ 2 + 24 * edgeCutoffDerivMax * ‖E.M₂ a b‖) *
        ((2 * C_4 + C_v) / ((N : ℝ) * Real.sqrt N)) +
      4000000000 * edgeCutoffDerivMax * β * (C_4 / (N : ℝ) ^ 2) := by
  intro K_M L_bnd F
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hM := edgeCutoffDerivMax_pos.le
  have hCv : 0 < C_v := E.hC_v
  have hC4 : 0 < C_4 := E.hC_4
  have hτ_off_nn : 0 ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε) := by positivity
  obtain ⟨hν₁_bdd, hν₂_bdd, hr₀_prob, hV_diff, hI₃_sum⟩ :=
    pair_swap_moments_aux E hr₀_pos hr₀_sq hab hab_notB hba_notB μ₁ μ₂ hμ₁_bdd hμ₂_bdd
      hμ₁_var hμ₂_var hμ₁_fourth hμ₂_fourth hμ₁_match hμ₂_match
  have hMA_ae := ae_norm_mat_zeroPair_le E hB_norm a b
  have hswap := @abs_integral_singleOffDiagSwap_decoupled_le N c₁ c₂ c₃ ε C_B C_M C_v C_4
    E hB_norm E₁ E₂ η β₀ r₀ β (2 * (N : ℝ) ^ (-stage2OffExp ε)) (5 + C_M)
    hE₁ hE₂ hη hη_le hβ_nn hβ16 hβ₀_nn hβ₀_le hr₀_pos.le hr₀_le hτ_off_nn hτ_off_le
    hβ_im a b hab hnot2 μ₁ μ₂ inferInstance inferInstance
    hμ₁_zero hμ₂_zero hν₁_bdd hν₂_bdd hμ₁_bdd hμ₂_bdd hr₀_prob
    (by linarith [E.hC_M]) hMA_ae Ω hΩ_meas hΩ_loc
  dsimp only at hswap
  have hI₄_sum :
      (∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ 2 ∂((E.ν (a, b)).prod (E.ν (b, a)))) +
      (∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ 2 ∂(μ₁.prod μ₂)) ≤
      8 * (C_4 / (N : ℝ) ^ 2) := by
    have h1 := @integral_sq_add_sq_sq_le (E.ν (a, b)) (E.ν (b, a))
      (E.hν_prob (a, b)) (E.hν_prob (b, a)) N E.hN C_4
      (2 * (N : ℝ) ^ (-stage2OffExp ε)) hν₁_bdd hν₂_bdd
      (E.hν_fourth (a, b)) (E.hν_fourth (b, a))
    have h2 := @integral_sq_add_sq_sq_le μ₁ μ₂ inferInstance inferInstance
      N E.hN C_4 (2 * (N : ℝ) ^ (-stage2OffExp ε)) hμ₁_bdd hμ₂_bdd hμ₁_fourth hμ₂_fourth
    linarith [show 8 * (C_4 / (N : ℝ) ^ 2) = 4 * C_4 / (N : ℝ) ^ 2 + 4 * C_4 / (N : ℝ) ^ 2 by ring]
  have hm3_sum :
      |(∫ s, s ^ 3 ∂(E.ν (a, b))) - ∫ s, s ^ 3 ∂μ₁| +
      |(∫ t, t ^ 3 ∂(E.ν (b, a))) - ∫ t, t ^ 3 ∂μ₂| ≤ K_M := by
    have ha1 := @abs_integral_cube_le_of_var_fourth (E.ν (a, b)) (E.hν_prob (a, b))
      N E.hN C_v C_4 (2 * (N : ℝ) ^ (-stage2OffExp ε)) hν₁_bdd (E.hν_var (a, b))
      (E.hν_fourth (a, b))
    have ha2 := @abs_integral_cube_le_of_var_fourth μ₁ inferInstance
      N E.hN C_v C_4 (2 * (N : ℝ) ^ (-stage2OffExp ε)) hμ₁_bdd hμ₁_var hμ₁_fourth
    have hb1 := @abs_integral_cube_le_of_var_fourth (E.ν (b, a)) (E.hν_prob (b, a))
      N E.hN C_v C_4 (2 * (N : ℝ) ^ (-stage2OffExp ε)) hν₂_bdd (E.hν_var (b, a))
      (E.hν_fourth (b, a))
    have hb2 := @abs_integral_cube_le_of_var_fourth μ₂ inferInstance
      N E.hN C_v C_4 (2 * (N : ℝ) ^ (-stage2OffExp ε)) hμ₂_bdd hμ₂_var hμ₂_fourth
    have ht1 := abs_sub (∫ s, s ^ 3 ∂(E.ν (a, b))) (∫ s, s ^ 3 ∂μ₁)
    have ht2 := abs_sub (∫ t, t ^ 3 ∂(E.ν (b, a))) (∫ t, t ^ 3 ∂μ₂)
    dsimp only [K_M]
    have h4 : 4 * ((C_4 + C_v) / (2 * (N : ℝ) * Real.sqrt N)) =
        2 * (C_4 + C_v) / ((N : ℝ) * Real.sqrt N) := by ring
    linarith
  have hlead_le := mul_le_mul_of_nonneg_right hm3_sum
    (show 0 ≤ 12 * edgeCutoffDerivMax *
      (Real.sqrt (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.1 a‖ ^ 2) *
       Real.sqrt (∑ l : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) l.1 b‖ ^ 2) / η) by
      positivity)
  have hV_mul := mul_le_mul_of_nonneg_left hV_diff
    (by positivity : 0 ≤ 1024 * edgeCutoffDerivMax * β)
  have hI3_mul := mul_le_mul_of_nonneg_left hI₃_sum
    (by positivity : 0 ≤ 40000 * edgeCutoffDerivMax * β ^ 2 + 12 * edgeCutoffDerivMax * ‖E.M₂ a b‖)
  have hI4_mul := mul_le_mul_of_nonneg_left hI₄_sum
    (by positivity : 0 ≤ 500000000 * edgeCutoffDerivMax * β)
  have hL_le := mul_le_mul_of_nonneg_right hm3_sum
    (show 0 ≤ 12 * edgeCutoffDerivMax * ((N : ℝ) * (5 + C_M) ^ 2 / η) by positivity)
  have hprob_le :
      2 * (1 +
        (|(∫ s, s ^ 3 ∂(E.ν (a, b))) - ∫ s, s ^ 3 ∂μ₁| +
         |(∫ t, t ^ 3 ∂(E.ν (b, a))) - ∫ t, t ^ 3 ∂μ₂|) *
        (12 * edgeCutoffDerivMax * ((N : ℝ) * (5 + C_M) ^ 2 / η))) *
        (Measure.pi E.ν).real Ωᶜ ≤
      2 * (1 + L_bnd) * p_bad :=
    mul_le_mul (by dsimp only [L_bnd]; linarith) hΩ_prob measureReal_nonneg
      (by dsimp only [L_bnd, K_M]; positivity)
  exact hswap.trans (by linarith [hlead_le, hV_mul, hI3_mul, hI4_mul, hprob_le])

private lemma sum_beta_of_le {N : ℕ} {ε : ℝ} (hN : 0 < N) (hε : 0 < ε)
    {T : Finset (Fin N × Fin N)} (hT : GoodGraph N ε T)
    {U_12 : Finset (Fin N × Fin N)} {β : ℝ} (hβ_nn : 0 ≤ β)
    (hδ_β : 576 * (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 / 16) :
    let δ_β : ℝ := 576 * (N : ℝ) ^ (-stage2OffExp ε)
    let β_of : Fin N × Fin N → ℝ :=
      fun u ↦ if u.1 ∈ blockVerts T ∨ u.2 ∈ blockVerts T then β + δ_β else β
    (∑ u ∈ U_12, β_of u ≤ (N : ℝ) ^ 2 * β + 2 * (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8)) ∧
    (∑ u ∈ U_12, (β_of u) ^ 2 ≤
      2 * (N : ℝ) ^ 2 * β ^ 2 +
      18600000 * (N : ℝ) ^ ((4 : ℝ) / 3 - 5 * min ε 1 / 32)) := by
  intro δ_β β_of
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ_nn : 0 ≤ δ_β := by positivity
  set U_2 := U_12.filter fun u ↦ u.1 ∈ blockVerts T ∨ u.2 ∈ blockVerts T
  have hcard_12 : (U_12.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h2 : (U_12.card : ℝ) ≤ (Fintype.card (Fin N × Fin N) : ℝ) := by
      exact_mod_cast Finset.card_le_univ U_12
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using h2
  have hcard_2 : (U_2.card : ℝ) ≤ 28 * (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8) :=
    card_upperCase2_le hN hε hT fun u hu ↦ (Finset.mem_filter.mp hu).2
  constructor
  · have h1 : ∑ u ∈ U_12, β_of u =
        (∑ _u ∈ U_12, β) + ∑ u ∈ U_12,
          if u.1 ∈ blockVerts T ∨ u.2 ∈ blockVerts T then δ_β else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [β_of]; split_ifs <;> ring
    rw [h1, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have ha := mul_le_mul_of_nonneg_right hcard_12 hβ_nn
    have hb : (U_2.card : ℝ) * δ_β ≤ 2 * (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8) := by
      have hmul := mul_le_mul hcard_2 hδ_β hδ_nn (by positivity)
      have hnn : 0 ≤ (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8) := by positivity
      linarith only [hmul, hnn]
    linarith only [ha, hb]
  · have hpt (u : Fin N × Fin N) : (β_of u) ^ 2 ≤
        2 * β ^ 2 + if u.1 ∈ blockVerts T ∨ u.2 ∈ blockVerts T then 2 * δ_β ^ 2 else 0 := by
      dsimp only [β_of]; split_ifs <;> nlinarith [sq_nonneg (β - δ_β), sq_nonneg β]
    have h1 : ∑ u ∈ U_12, (β_of u) ^ 2 ≤
        (U_12.card : ℝ) * (2 * β ^ 2) + (U_2.card : ℝ) * (2 * δ_β ^ 2) := by
      calc ∑ u ∈ U_12, (β_of u) ^ 2
          ≤ ∑ u ∈ U_12, (2 * β ^ 2 +
              if u.1 ∈ blockVerts T ∨ u.2 ∈ blockVerts T then 2 * δ_β ^ 2 else 0) :=
            Finset.sum_le_sum fun u _ ↦ hpt u
        _ = (U_12.card : ℝ) * (2 * β ^ 2) + (U_2.card : ℝ) * (2 * δ_β ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
              nsmul_eq_mul, nsmul_eq_mul]
    have ha := mul_le_mul_of_nonneg_right hcard_12 (by positivity : 0 ≤ 2 * β ^ 2)
    have hδsq : δ_β ^ 2 = 331776 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 32) := by
      dsimp only [δ_β]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-stage2OffExp ε)) 2,
        ← Real.rpow_mul hNpos.le, stage2OffExp_def, stage2Delta_def]
      norm_num; congr 2; ring
    have hb : (U_2.card : ℝ) * (2 * δ_β ^ 2) ≤
        18600000 * (N : ℝ) ^ ((4 : ℝ) / 3 - 5 * min ε 1 / 32) := by
      calc (U_2.card : ℝ) * (2 * δ_β ^ 2)
          ≤ (28 * (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8)) * (2 * δ_β ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_2 (by positivity)
        _ = 18579456 * ((N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8) *
              (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 32)) := by rw [hδsq]; ring
        _ = 18579456 * (N : ℝ) ^ ((4 : ℝ) / 3 - 5 * min ε 1 / 32) := by
            rw [← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ 18600000 * (N : ℝ) ^ ((4 : ℝ) / 3 - 5 * min ε 1 / 32) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h1, ha, hb]

/-- Sum of non-block Lindeberg step errors over `upperNonBlock E.T`. -/
theorem sum_nonBlock_err_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {C_v' C_4' η β p_bad K_M L_bnd : ℝ}
    (hCv' : 0 < C_v') (hC4' : 0 < C_4') (hη : 0 < η) (hβ_nn : 0 ≤ β)
    (hδ_β : 576 * (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 / 16)
    (hp_bad_nn : 0 ≤ p_bad) (hK_M_nn : 0 ≤ K_M) (hL_bnd_nn : 0 ≤ L_bnd) :
    let δ_β : ℝ := 576 * (N : ℝ) ^ (-stage2OffExp ε)
    let β_of : Fin N × Fin N → ℝ :=
      fun u ↦ if u.1 ∈ blockVerts E.T ∨ u.2 ∈ blockVerts E.T then β + δ_β else β
    let err : Fin N × Fin N → ℝ := fun u ↦
      if u.1 = u.2 then
        2 * (1 + L_bnd) * p_bad + 4096 * edgeCutoffDerivMax * β * (C_v' / (N : ℝ))
      else if u.1 ∈ blockVerts E.T ∧ u.2 ∈ blockVerts E.T then
        2 * (1 + L_bnd) * p_bad +
        4096 * edgeCutoffDerivMax * (C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) +
        80000000 * edgeCutoffDerivMax * ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N))
      else
        2 * (1 + L_bnd) * p_bad +
        K_M * (12 * edgeCutoffDerivMax *
          (Real.sqrt (∑ k : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) k.1 u.1‖ ^ 2) *
           Real.sqrt (∑ l : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) l.1 u.2‖ ^ 2) / η)) +
        4096 * edgeCutoffDerivMax * β_of u * (C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) +
        (80000 * edgeCutoffDerivMax * (β_of u) ^ 2 + 24 * edgeCutoffDerivMax * ‖E.M₂ u.1 u.2‖) *
          ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) +
        4000000000 * edgeCutoffDerivMax * β_of u * (C_4' / (N : ℝ) ^ 2)
    ∑ u ∈ upperNonBlock E.T, err u ≤
      2 * (N : ℝ) ^ 2 * (1 + L_bnd) * p_bad +
      4096 * edgeCutoffDerivMax * C_v' * (β + 2 * (N : ℝ) ^ (-3 * min ε 1 / 8)) +
      4096 * edgeCutoffDerivMax * C_v' * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 4) *
        (196 + (N : ℝ) ^ ((2 : ℝ) / 3) * β) +
      80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (19000 * (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * min ε 1 / 32) +
          (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 +
          Real.sqrt C_M / (N : ℝ)) +
      4000000000 * edgeCutoffDerivMax * C_4' * (β + 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8)) +
      K_M * (12 * edgeCutoffDerivMax / η) *
        (16 * Real.sqrt (C_B * C_M) * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12) + 2 * C_M) := by
  intro δ_β β_of err
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr E.hN
  have hM := edgeCutoffDerivMax_pos.le
  set U := upperNonBlock E.T
  set U_d := U.filter fun u ↦ u.1 = u.2
  set U_off := U.filter fun u ↦ u.1 ≠ u.2
  set U_3 := U_off.filter fun u ↦ u.1 ∈ blockVerts E.T ∧ u.2 ∈ blockVerts E.T
  set U_12 := U_off.filter fun u ↦ ¬ (u.1 ∈ blockVerts E.T ∧ u.2 ∈ blockVerts E.T)
  have hsplit : ∑ u ∈ U, err u =
      (∑ u ∈ U_d, err u) + (∑ u ∈ U_3, err u) + (∑ u ∈ U_12, err u) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not U
      (fun u : Fin N × Fin N ↦ u.1 = u.2) err).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not U_off
      (fun u : Fin N × Fin N ↦ u.1 ∈ blockVerts E.T ∧ u.2 ∈ blockVerts E.T) err).symm
    linarith only [h1, h2]
  have hcard_U : (U.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h2 : (U.card : ℝ) ≤ (Fintype.card (Fin N × Fin N) : ℝ) := by
      exact_mod_cast Finset.card_le_univ U
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using h2
  have hcard_d : (U_d.card : ℝ) ≤ (N : ℝ) := by
    have hsub : U_d ⊆ Finset.univ.image (fun i : Fin N ↦ (i, i)) := fun u hu ↦
      Finset.mem_image.mpr ⟨u.1, Finset.mem_univ u.1, Prod.ext rfl (Finset.mem_filter.mp hu).2⟩
    have h2 : (Finset.univ.image (fun i : Fin N ↦ (i, i))).card ≤ N := by
      simpa [Fintype.card_fin] using Finset.card_image_le (s := (Finset.univ : Finset (Fin N)))
        (f := fun i : Fin N ↦ (i, i))
    exact_mod_cast (Finset.card_le_card hsub).trans h2
  have hcard_3 : (U_3.card : ℝ) ≤ 196 * (N : ℝ) ^ ((4 : ℝ) / 3 - min ε 1 / 4) :=
    card_upperCase3_le E.hN E.hε E.hT fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hcard_parts : (U_d.card : ℝ) + (U_3.card : ℝ) + (U_12.card : ℝ) = (U.card : ℝ) := by
    have h1 := Finset.sum_filter_add_sum_filter_not U
      (fun u : Fin N × Fin N ↦ u.1 = u.2) (fun _ ↦ (1 : ℝ))
    have h2 := Finset.sum_filter_add_sum_filter_not U_off
      (fun u : Fin N × Fin N ↦ u.1 ∈ blockVerts E.T ∧ u.2 ∈ blockVerts E.T) (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2; linarith only [h1, h2]
  have hsum_d : ∑ u ∈ U_d, err u ≤
      (U_d.card : ℝ) * (2 * (1 + L_bnd) * p_bad) + 4096 * edgeCutoffDerivMax * C_v' * β := by
    have heq : ∑ u ∈ U_d, err u =
        ∑ _u ∈ U_d, (2 * (1 + L_bnd) * p_bad + 4096 * edgeCutoffDerivMax * β * (C_v' / (N : ℝ))) :=
      Finset.sum_congr rfl fun u hu ↦ by
        dsimp only [err]; rw [ite_eq_left (Finset.mem_filter.mp hu).2]
    rw [heq, Finset.sum_const, nsmul_eq_mul, mul_add]
    have h2 : (U_d.card : ℝ) * (4096 * edgeCutoffDerivMax * β * (C_v' / (N : ℝ))) ≤
        4096 * edgeCutoffDerivMax * C_v' * β :=
      (mul_le_mul_of_nonneg_right hcard_d (by positivity)).trans_eq (by field_simp)
    linarith only [h2]
  have hsum_3 : ∑ u ∈ U_3, err u ≤
      (U_3.card : ℝ) * (2 * (1 + L_bnd) * p_bad) +
      4096 * edgeCutoffDerivMax * C_v' * (196 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 4)) +
      80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (196 * (N : ℝ) ^ (-(1 : ℝ) / 6 - min ε 1 / 4)) := by
    have heq : ∑ u ∈ U_3, err u =
        ∑ _u ∈ U_3, (2 * (1 + L_bnd) * p_bad +
          4096 * edgeCutoffDerivMax * (C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) +
          80000000 * edgeCutoffDerivMax * ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N))) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      dsimp only [err]
      rw [ite_eq_right (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2,
        ite_eq_left (Finset.mem_filter.mp hu).2]
    rw [heq, Finset.sum_const, nsmul_eq_mul, mul_add, mul_add]
    have hp1 : (196 * (N : ℝ) ^ ((4 : ℝ) / 3 - min ε 1 / 4)) *
        (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) ≤ 196 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 4) := by
      rw [mul_assoc, ← Real.rpow_add hNpos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1
        (by linarith [le_min E.hε.le zero_le_one])) (by norm_num)
    have hp2 : (196 * (N : ℝ) ^ ((4 : ℝ) / 3 - min ε 1 / 4)) / ((N : ℝ) * Real.sqrt N) =
        196 * (N : ℝ) ^ (-(1 : ℝ) / 6 - min ε 1 / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg hNpos.le, mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
    have hV : (U_3.card : ℝ) * (4096 * edgeCutoffDerivMax *
        (C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4))) ≤
        4096 * edgeCutoffDerivMax * C_v' * (196 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 4)) := by
      calc _ ≤ (196 * (N : ℝ) ^ ((4 : ℝ) / 3 - min ε 1 / 4)) *
              (4096 * edgeCutoffDerivMax * (C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4))) :=
            mul_le_mul_of_nonneg_right hcard_3 (by positivity)
        _ = 4096 * edgeCutoffDerivMax * C_v' *
              ((196 * (N : ℝ) ^ ((4 : ℝ) / 3 - min ε 1 / 4)) *
                (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp1 (by positivity)
    have hI3 : (U_3.card : ℝ) * (80000000 * edgeCutoffDerivMax *
        ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N))) ≤
        80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
          (196 * (N : ℝ) ^ (-(1 : ℝ) / 6 - min ε 1 / 4)) := by
      calc _ ≤ (196 * (N : ℝ) ^ ((4 : ℝ) / 3 - min ε 1 / 4)) *
              (80000000 * edgeCutoffDerivMax * ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N))) :=
            mul_le_mul_of_nonneg_right hcard_3 (by positivity)
        _ = 80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
              ((196 * (N : ℝ) ^ ((4 : ℝ) / 3 - min ε 1 / 4)) / ((N : ℝ) * Real.sqrt N)) := by ring
        _ = _ := by rw [hp2]
    linarith only [hV, hI3]
  obtain ⟨hsum_β, hsum_βsq⟩ := sum_beta_of_le E.hN E.hε E.hT (U_12 := U_12) hβ_nn hδ_β
  have hsum_12 : ∑ u ∈ U_12, err u ≤
      (U_12.card : ℝ) * (2 * (1 + L_bnd) * p_bad) +
      K_M * (12 * edgeCutoffDerivMax / η) *
        (16 * Real.sqrt (C_B * C_M) * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12) + 2 * C_M) +
      4096 * edgeCutoffDerivMax * C_v' *
        ((N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 4) * β + 2 * (N : ℝ) ^ (-3 * min ε 1 / 8)) +
      160000 * edgeCutoffDerivMax * (2 * C_4' + C_v') * (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 +
      80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (18600 * (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * min ε 1 / 32)) +
      24 * edgeCutoffDerivMax * (2 * C_4' + C_v') * (Real.sqrt C_M / (N : ℝ)) +
      4000000000 * edgeCutoffDerivMax * C_4' *
        (β + 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8)) := by
    have heq : ∑ u ∈ U_12, err u =
        (∑ _u ∈ U_12, (2 * (1 + L_bnd) * p_bad)) +
        K_M * (12 * edgeCutoffDerivMax / η) *
          (∑ u ∈ U_12,
            Real.sqrt (∑ k : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) k.1 u.1‖ ^ 2) *
            Real.sqrt (∑ l : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) l.1 u.2‖ ^ 2)) +
        4096 * edgeCutoffDerivMax * (C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) *
          (∑ u ∈ U_12, β_of u) +
        80000 * edgeCutoffDerivMax * ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
          (∑ u ∈ U_12, (β_of u) ^ 2) +
        24 * edgeCutoffDerivMax * ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
          (∑ u ∈ U_12, ‖E.M₂ u.1 u.2‖) +
        4000000000 * edgeCutoffDerivMax * (C_4' / (N : ℝ) ^ 2) * (∑ u ∈ U_12, β_of u) := by
      have hterm (u : Fin N × Fin N) (hu : u ∈ U_12) :
          err u =
            (2 * (1 + L_bnd) * p_bad) +
            K_M * (12 * edgeCutoffDerivMax / η) *
              (Real.sqrt (∑ k : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) k.1 u.1‖ ^ 2) *
               Real.sqrt (∑ l : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) l.1 u.2‖ ^ 2)) +
            4096 * edgeCutoffDerivMax * (C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) * β_of u +
            80000 * edgeCutoffDerivMax * ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
              (β_of u) ^ 2 +
            24 * edgeCutoffDerivMax * ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
              ‖E.M₂ u.1 u.2‖ +
            4000000000 * edgeCutoffDerivMax * (C_4' / (N : ℝ) ^ 2) * β_of u := by
        dsimp only [err]
        rw [ite_eq_right (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2,
          ite_eq_right (Finset.mem_filter.mp hu).2]; ring
      rw [Finset.sum_congr rfl hterm]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [heq]
    have hRa := sum_Ra_Rb_nonCase3_le E (S := U_12) fun u hu ↦ (Finset.mem_filter.mp hu).2
    have hM2 := sum_norm_M2_off_le E (S := U_12) fun u hu ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have ht1 : ∑ _u ∈ U_12, (2 * (1 + L_bnd) * p_bad) =
        (U_12.card : ℝ) * (2 * (1 + L_bnd) * p_bad) := by simp
    have ht2 := mul_le_mul_of_nonneg_left hRa
      (by positivity : 0 ≤ K_M * (12 * edgeCutoffDerivMax / η))
    have ht3 : 4096 * edgeCutoffDerivMax * (C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) *
          (∑ u ∈ U_12, β_of u) ≤
        4096 * edgeCutoffDerivMax * C_v' *
          ((N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 4) * β + 2 * (N : ℝ) ^ (-3 * min ε 1 / 8)) := by
      have hp_a : (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) * (N : ℝ) ^ 2 =
          (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 4) := by
        rw [← Real.rpow_two (N : ℝ), ← Real.rpow_add hNpos]; congr 1; ring
      have hp_b : (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) * (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8) =
          (N : ℝ) ^ (-3 * min ε 1 / 8) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc _ ≤ 4096 * edgeCutoffDerivMax * (C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) *
              ((N : ℝ) ^ 2 * β + 2 * (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8)) :=
            mul_le_mul_of_nonneg_left hsum_β (by positivity)
        _ = 4096 * edgeCutoffDerivMax * C_v' *
              (((N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) * (N : ℝ) ^ 2) * β +
                2 * ((N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) *
                  (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8))) := by ring
        _ = _ := by rw [hp_a, hp_b]
    have ht4 : 80000 * edgeCutoffDerivMax * ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
          (∑ u ∈ U_12, (β_of u) ^ 2) ≤
        160000 * edgeCutoffDerivMax * (2 * C_4' + C_v') * (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 +
        80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
          (18600 * (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * min ε 1 / 32)) := by
      have hpow1 : (N : ℝ) ^ 2 / ((N : ℝ) * Real.sqrt N) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_two (N : ℝ), Real.sqrt_eq_rpow,
          ← Real.rpow_one_add' hNpos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]; congr 1; ring
      have hpow2 : (N : ℝ) ^ ((4 : ℝ) / 3 - 5 * min ε 1 / 32) / ((N : ℝ) * Real.sqrt N) =
          (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * min ε 1 / 32) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]; congr 1; ring
      calc _ ≤ 80000 * edgeCutoffDerivMax * ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
              (2 * (N : ℝ) ^ 2 * β ^ 2 +
                18600000 * (N : ℝ) ^ ((4 : ℝ) / 3 - 5 * min ε 1 / 32)) :=
            mul_le_mul_of_nonneg_left hsum_βsq (by positivity)
        _ = 160000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
              ((N : ℝ) ^ 2 / ((N : ℝ) * Real.sqrt N)) * β ^ 2 +
            80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
              (18600 * ((N : ℝ) ^ ((4 : ℝ) / 3 - 5 * min ε 1 / 32) /
                ((N : ℝ) * Real.sqrt N))) := by ring
        _ = _ := by rw [hpow1, hpow2]
    have ht5 : 24 * edgeCutoffDerivMax * ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) *
          (∑ u ∈ U_12, ‖E.M₂ u.1 u.2‖) ≤
        24 * edgeCutoffDerivMax * (2 * C_4' + C_v') * (Real.sqrt C_M / (N : ℝ)) :=
      (mul_le_mul_of_nonneg_left hM2 (by positivity)).trans_eq (by field_simp)
    have ht6 : 4000000000 * edgeCutoffDerivMax * (C_4' / (N : ℝ) ^ 2) *
          (∑ u ∈ U_12, β_of u) ≤
        4000000000 * edgeCutoffDerivMax * C_4' *
          (β + 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8)) := by
      have hp_c : (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8) / (N : ℝ) ^ 2 =
          (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) := by
        rw [← Real.rpow_two (N : ℝ), div_eq_mul_inv, ← Real.rpow_neg hNpos.le,
          ← Real.rpow_add hNpos]; congr 1; ring
      calc _ ≤ 4000000000 * edgeCutoffDerivMax * (C_4' / (N : ℝ) ^ 2) *
              ((N : ℝ) ^ 2 * β + 2 * (N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8)) :=
            mul_le_mul_of_nonneg_left hsum_β (by positivity)
        _ = 4000000000 * edgeCutoffDerivMax * C_4' *
              (β + 2 * ((N : ℝ) ^ ((5 : ℝ) / 3 - min ε 1 / 8) / (N : ℝ) ^ 2)) := by field_simp
        _ = _ := by rw [hp_c]
    linarith only [ht1, ht2, ht3, ht4, ht5, ht6]
  have hprob_tot :
      ((U_d.card : ℝ) + (U_3.card : ℝ) + (U_12.card : ℝ)) * (2 * (1 + L_bnd) * p_bad) ≤
      2 * (N : ℝ) ^ 2 * (1 + L_bnd) * p_bad := by
    rw [hcard_parts]
    linarith only [mul_le_mul_of_nonneg_right hcard_U (by positivity : 0 ≤ 2 * (1 + L_bnd) * p_bad)]
  have hV_comb :
      4096 * edgeCutoffDerivMax * C_v' * (196 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 4)) +
      4096 * edgeCutoffDerivMax * C_v' * ((N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 4) * β) =
      4096 * edgeCutoffDerivMax * C_v' * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 4) *
        (196 + (N : ℝ) ^ ((2 : ℝ) / 3) * β) := by
    have hpow : (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 4) * (N : ℝ) ^ ((2 : ℝ) / 3) =
        (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 4) := by rw [← Real.rpow_add hNpos]; congr 1; ring
    rw [← hpow]; ring
  have hI3_comb :
      80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (196 * (N : ℝ) ^ (-(1 : ℝ) / 6 - min ε 1 / 4) +
          18600 * (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * min ε 1 / 32)) +
      160000 * edgeCutoffDerivMax * (2 * C_4' + C_v') * (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 +
      24 * edgeCutoffDerivMax * (2 * C_4' + C_v') * (Real.sqrt C_M / (N : ℝ)) ≤
      80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (19000 * (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * min ε 1 / 32) +
          (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 + Real.sqrt C_M / (N : ℝ)) := by
    have hpow_le : (N : ℝ) ^ (-(1 : ℝ) / 6 - min ε 1 / 4) ≤
        (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * min ε 1 / 32) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [le_min E.hε.le zero_le_one])
    have hnn1 : 0 ≤ edgeCutoffDerivMax * (2 * C_4' + C_v') * (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 := by
      positivity
    have hnn2 : 0 ≤ edgeCutoffDerivMax * (2 * C_4' + C_v') * (Real.sqrt C_M / (N : ℝ)) := by
      positivity
    have hnn3 : 0 ≤ edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * min ε 1 / 32) := by positivity
    have hterm_a : 80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (196 * (N : ℝ) ^ (-(1 : ℝ) / 6 - min ε 1 / 4)) ≤
        80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (196 * (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * min ε 1 / 32)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (by positivity)
    linarith only [hterm_a, hnn1, hnn2, hnn3]
  linarith only [hsplit, hsum_d, hsum_3, hsum_12, hprob_tot, hV_comb, hI3_comb]

end

end ProbabilityTheory
