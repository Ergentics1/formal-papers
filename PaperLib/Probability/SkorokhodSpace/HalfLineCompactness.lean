module

public import PaperLib.Probability.SkorokhodSpace.Convergence
public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import PaperLib.Probability.SkorokhodSpace.SeparableMetric

import PaperLib.Probability.SkorokhodSpace.Compactness

/-!
# Relative Compactness and Step-Partition Moduli on $D([0, \infty), \mathbb{R})$

This module establishes Hausdorff separation of `ProbabilityTheory.SkorokhodSpace E` for a metric
space `E` (building on $T_0$ separation and metrizability from
`PaperLib.Probability.SkorokhodSpace.SeparableMetric`), introduces Billingsley's half-line
$\delta$-sparse step-partition modulus `ProbabilityTheory.SkorokhodSpace.stepModulusAt`, proves
countability of discontinuities and Lebesgue-a.e. pointwise convergence along $J_1$-convergent
sequences, proves Billingsley's Arzelà–Ascoli relative compactness theorem on
$D([0, \infty), \mathbb{R})$ with its sequential $\limsup$ criterion, and establishes sharpness
benchmarks for the all-horizons quantifier and overshooting partition endpoint. All results are
proved under standard Lean axioms.

## Main declarations

- **Hausdorff separation**: `ProbabilityTheory.SkorokhodSpace.instT2Space`.
- **Half-line step-partition modulus**: `ProbabilityTheory.SkorokhodSpace.stepModulusAt`,
  `ProbabilityTheory.SkorokhodSpace.stepModulusAt_def`,
  `ProbabilityTheory.SkorokhodSpace.stepModulusAt_le_of_osc_le`,
  `ProbabilityTheory.SkorokhodSpace.stepModulusAt_add_le`,
  `ProbabilityTheory.SkorokhodSpace.tendsto_stepModulusAt_nhdsGT_zero`.
- **Discontinuities and a.e. limits**:
  `ProbabilityTheory.SkorokhodSpace.countable_not_continuousAt`,
  `ProbabilityTheory.SkorokhodSpace.ae_tendsto_of_tendsto`.
- **Relative compactness**:
  `ProbabilityTheory.SkorokhodSpace.isCompact_closure_iff_supNormAt_and_stepModulusAt`,
  `ProbabilityTheory.SkorokhodSpace.isCompact_closure_range_iff_limsup_stepModulusAt`,
  `ProbabilityTheory.SkorokhodSpace.exists_subseq_tendsto_of_supNormAt_and_limsup_stepModulusAt`.
- **Sharpness**: `ProbabilityTheory.SkorokhodSpace.exists_not_isCompact_closure_of_single_horizon`,
  `ProbabilityTheory.SkorokhodSpace.exists_convergent_seq_rigid_endpoint_osc_eq_one`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity unitInterval

namespace ProbabilityTheory.SkorokhodSpace

/-! ### 1. Hausdorff Separation of `SkorokhodSpace E` -/

section Separation

variable {E : Type*} [MetricSpace E]

/-- When `E` is a metric space, `SkorokhodSpace E` is Hausdorff ($T_2$). -/
instance instT2Space : T2Space (SkorokhodSpace E) := inferInstance

end Separation

/-! ### 2. Billingsley's Half-Line Step-Partition Modulus -/

section StepModulusAt

private abbrev StepModulusSet (x : SkorokhodSpace ℝ) (T : ℝ≥0) (δ : ℝ) : Set ℝ :=
  {c : ℝ | 0 ≤ c ∧ ∃ (k : ℕ) (t : Fin (k + 2) → ℝ≥0),
    t 0 = 0 ∧ T < t (Fin.last (k + 1)) ∧
    (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
    ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
      t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → |x u - x v| ≤ c}

/-- Billingsley's half-line $\delta$-sparse step-partition modulus $w'_x(\delta, T)$ on
`SkorokhodSpace ℝ`: the infimum of $c \ge 0$ over finite grids $0 = t_0 < \dots < t_{k+1}$ in
$\mathbb{R}_{\ge 0}$ with $T < t_{k+1}$, gaps $t_{j+1} - t_j > \delta$, and subinterval
oscillation $\sup_{u, v \in [t_j, t_{j+1})} |x(u) - x(v)| \le c$. -/
noncomputable def stepModulusAt (x : SkorokhodSpace ℝ) (T : ℝ≥0) (δ : ℝ) : ℝ :=
  sInf (StepModulusSet x T δ)

lemma stepModulusAt_def (x : SkorokhodSpace ℝ) (T : ℝ≥0) (δ : ℝ) :
    stepModulusAt x T δ =
      sInf {c : ℝ | 0 ≤ c ∧ ∃ (k : ℕ) (t : Fin (k + 2) → ℝ≥0),
        t 0 = 0 ∧ T < t (Fin.last (k + 1)) ∧
        (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
        ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
          t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
            |x u - x v| ≤ c} := by rfl

private lemma coe_horizonCap (T : ℝ≥0) (δ : ℝ) :
    ((T + Real.toNNReal (max δ 0) + 1 : ℝ≥0) : ℝ) = (T : ℝ) + max δ 0 + 1 := by
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ (le_max_right δ 0)]

private lemma lt_horizonCap (T : ℝ≥0) (δ : ℝ) : T < T + Real.toNNReal (max δ 0) + 1 := by
  rw [← NNReal.coe_lt_coe, coe_horizonCap]; linarith [le_max_right δ 0]

private lemma delta_lt_horizonCap (T : ℝ≥0) (δ : ℝ) :
    δ < ((T + Real.toNNReal (max δ 0) + 1 : ℝ≥0) : ℝ) - (0 : ℝ) := by
  rw [coe_horizonCap]; linarith [NNReal.coe_nonneg T, le_max_left δ 0]

/-- The half-line step-partition modulus `stepModulusAt x T δ` is non-negative. -/
lemma stepModulusAt_nonneg (x : SkorokhodSpace ℝ) (T : ℝ≥0) (δ : ℝ) :
    0 ≤ stepModulusAt x T δ :=
  Real.sInf_nonneg fun _ hc ↦ hc.1

/-- Upper bound on `stepModulusAt x T δ` from any admissible $\delta$-sparse partition. -/
lemma stepModulusAt_le_of_partition {x : SkorokhodSpace ℝ} {T : ℝ≥0} {δ c : ℝ} (hc : 0 ≤ c)
    {k : ℕ} {t : Fin (k + 2) → ℝ≥0} (ht0 : t 0 = 0) (htT : T < t (Fin.last (k + 1)))
    (hgap : ∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ))
    (hosc : ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
      t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → |x u - x v| ≤ c) :
    stepModulusAt x T δ ≤ c :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, k, t, ht0, htT, hgap, hosc⟩

private lemma two_mul_supNormAt_mem (x : SkorokhodSpace ℝ) (T : ℝ≥0) (δ : ℝ) :
    2 * supNormAt (T + Real.toNNReal (max δ 0) + 1) x ∈ StepModulusSet x T δ := by
  let T' : ℝ≥0 := T + Real.toNNReal (max δ 0) + 1
  refine ⟨by linarith [supNormAt_nonneg T' x], 0, ![0, T'], rfl, lt_horizonCap T δ,
    fun j ↦ by fin_cases j; exact delta_lt_horizonCap T δ, fun j u v _ hu2 _ hv2 ↦ ?_⟩
  fin_cases j
  have hxu : |x u| ≤ supNormAt T' x := norm_le_supNormAt (le_of_lt (by simpa using hu2)) x
  have hxv : |x v| ≤ supNormAt T' x := norm_le_supNormAt (le_of_lt (by simpa using hv2)) x
  linarith [abs_sub (x u) (x v)]

private lemma stepModulusAtSet_nonempty (x : SkorokhodSpace ℝ) (T : ℝ≥0) (δ : ℝ) :
    (StepModulusSet x T δ).Nonempty := ⟨_, two_mul_supNormAt_mem x T δ⟩

/-- Trivial two-point partition bound `stepModulusAt x T δ ≤ 2 * supNormAt T' x`. -/
lemma stepModulusAt_le_two_mul_supNormAt (x : SkorokhodSpace ℝ) (T : ℝ≥0) (δ : ℝ) :
    stepModulusAt x T δ ≤ 2 * supNormAt (T + Real.toNNReal (max δ 0) + 1) x :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ (two_mul_supNormAt_mem x T δ)

/-- Witnessing partition when `stepModulusAt x T δ < ε`. -/
lemma exists_partition_of_stepModulusAt_lt {x : SkorokhodSpace ℝ} {T : ℝ≥0} {δ ε : ℝ}
    (h : stepModulusAt x T δ < ε) :
    ∃ (k : ℕ) (t : Fin (k + 2) → ℝ≥0),
      t 0 = 0 ∧ T < t (Fin.last (k + 1)) ∧
      (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → |x u - x v| < ε := by
  rcases exists_lt_of_csInf_lt (stepModulusAtSet_nonempty x T δ) h with
    ⟨c, ⟨_, k, t, ht0, htT, hgap, hosc⟩, hcε⟩
  exact ⟨k, t, ht0, htT, hgap, fun j u v hu1 hu2 hv1 hv2 ↦
    (hosc j u v hu1 hu2 hv1 hv2).trans_lt hcε⟩

/-- Monotonicity of `stepModulusAt` in the horizon $T$. -/
lemma stepModulusAt_mono_horizon (x : SkorokhodSpace ℝ) {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) (δ : ℝ) :
    stepModulusAt x T₁ δ ≤ stepModulusAt x T₂ δ :=
  csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ (stepModulusAtSet_nonempty x T₂ δ)
    fun _ ⟨hc, k, t, ht0, htT, hgap, hosc⟩ ↦ ⟨hc, k, t, ht0, hT.trans_lt htT, hgap, hosc⟩

/-- Monotonicity of `stepModulusAt` in the mesh parameter $\delta$. -/
lemma stepModulusAt_mono_delta (x : SkorokhodSpace ℝ) (T : ℝ≥0) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    stepModulusAt x T δ₁ ≤ stepModulusAt x T δ₂ :=
  csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ (stepModulusAtSet_nonempty x T δ₂)
    fun _ ⟨hc, k, t, ht0, htT, hgap, hosc⟩ ↦
      ⟨hc, k, t, ht0, htT, fun j ↦ hδ.trans_lt (hgap j), hosc⟩

@[simp, grind =]
lemma stepModulusAt_const (c : ℝ) (T : ℝ≥0) (δ : ℝ) : stepModulusAt (const c) T δ = 0 :=
  le_antisymm (stepModulusAt_le_of_partition le_rfl (k := 0)
    (t := ![0, T + Real.toNNReal (max δ 0) + 1]) rfl (lt_horizonCap T δ)
    (fun j ↦ by fin_cases j; exact delta_lt_horizonCap T δ) (fun _ _ _ _ _ _ _ ↦ by simp))
    (stepModulusAt_nonneg _ T δ)

@[simp, grind =]
lemma stepModulusAt_zero (T : ℝ≥0) (δ : ℝ) : stepModulusAt 0 T δ = 0 := stepModulusAt_const 0 T δ

@[simp, grind =]
lemma stepModulusAt_neg (x : SkorokhodSpace ℝ) (T : ℝ≥0) (δ : ℝ) :
    stepModulusAt (-x) T δ = stepModulusAt x T δ := by
  simp only [stepModulusAt_def, neg_apply,
    show ∀ u v : ℝ≥0, |-x u - -x v| = |x u - x v| from fun u v ↦ by
      rw [show -x u - -x v = -(x u - x v) by ring, abs_neg]]

private lemma exists_clamped_partition {T : ℝ≥0} {δ : ℝ} {k : ℕ} {t : Fin (k + 2) → ℝ≥0}
    (ht0 : t 0 = 0) (htT : T < t (Fin.last (k + 1)))
    (hgap : ∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) :
    ∃ (k' : ℕ) (_ : k' ≤ k) (t' : Fin (k' + 2) → ℝ≥0),
      t' 0 = 0 ∧ T < t' (Fin.last (k' + 1)) ∧
      t' (Fin.last (k' + 1)) ≤ T + Real.toNNReal (max δ 0) + 1 ∧
      (∀ j : Fin (k' + 1), t' j.castSucc ≤ T) ∧
      (∀ j : Fin (k' + 1), δ < (t' j.succ : ℝ) - (t' j.castSucc : ℝ)) ∧
      ∀ j : Fin (k' + 1), t' j.castSucc = t ⟨j.1, by omega⟩ ∧
        t' j.succ ≤ t ⟨j.1 + 1, by omega⟩ := by
  classical
  let S : Finset (Fin (k + 2)) := Finset.univ.filter fun i ↦ T < t i
  have hS_ne : S.Nonempty := ⟨Fin.last (k + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, htT⟩⟩
  let r : Fin (k + 2) := S.min' hS_ne
  have hr_gt : T < t r := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hr_pos : 0 < r.1 := by
    by_contra h0
    rw [show r = 0 from Fin.ext (Nat.eq_zero_of_not_pos h0), ht0] at hr_gt
    exact not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ T) hr_gt
  let k' : ℕ := r.1 - 1
  have hk'_eq : k' + 1 = r.1 := Nat.sub_add_cancel hr_pos
  have hi_le_T : ∀ i : Fin (k' + 1), t ⟨i.1, by omega⟩ ≤ T := fun i ↦ by
    by_contra! hgt
    exact not_le_of_gt (show i.1 < r.1 by omega)
      (Finset.min'_le S ⟨i.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
  let Tcap : ℝ≥0 := T + Real.toNNReal (max δ 0) + 1
  let head : Fin (k' + 1) → ℝ≥0 := fun i ↦ t ⟨i.1, by omega⟩
  let t' : Fin (k' + 2) → ℝ≥0 := Fin.snoc head (min (t r) Tcap)
  have hcs : ∀ i : Fin (k' + 1), t' i.castSucc = head i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ≥0) (min (t r) Tcap) head i
  have hlast : t' (Fin.last (k' + 1)) = min (t r) Tcap :=
    Fin.snoc_last (α := fun _ ↦ ℝ≥0) (min (t r) Tcap) head
  refine ⟨k', by omega, t', by rw [← Fin.castSucc_zero, hcs]; exact ht0,
    by rw [hlast]; exact lt_min hr_gt (lt_horizonCap T δ),
    by rw [hlast]; exact min_le_right _ _, fun j ↦ by rw [hcs]; exact hi_le_T j,
    fun j ↦ Fin.lastCases ?_ (fun i ↦ by
      rw [Fin.succ_castSucc, hcs, hcs]; exact hgap ⟨i.1, by omega⟩) j,
    fun j ↦ ⟨by rw [hcs], Fin.lastCases ?_ (fun i ↦ by
      rw [Fin.succ_castSucc, hcs]; exact le_rfl) j⟩⟩
  · rw [Fin.succ_last, hlast, hcs]
    rcases le_total (t r) Tcap with hle | hle
    · rw [min_eq_left hle, show t r = t (⟨k', by omega⟩ : Fin (k + 1)).succ from
        congrArg t (Fin.ext (by simp [hk'_eq]))]
      exact hgap ⟨k', by omega⟩
    · rw [min_eq_right hle]; dsimp only [Tcap]; rw [coe_horizonCap]
      linarith [NNReal.coe_le_coe.mpr (hi_le_T (Fin.last k')), le_max_left δ 0]
  · rw [Fin.succ_last, hlast, show (⟨(Fin.last k').1 + 1, by omega⟩ : Fin (k + 2)) = r from
      Fin.ext (by simp [hk'_eq])]
    exact min_le_left _ _

/-- Increment-domination bound for `stepModulusAt`: if
$|x(t) - x(s)| \le |\psi(t) - \psi(s)| + \eta$ for all $0 \le s \le t \le T + \max(\delta, 0) + 1$,
then $w'_x(\delta, T) \le w'_\psi(\delta, T) + \eta$. -/
theorem stepModulusAt_le_of_osc_le {x ψ : SkorokhodSpace ℝ} {T : ℝ≥0} {δ η : ℝ} (hη : 0 ≤ η)
    (hdom : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (t : ℝ) ≤ (T : ℝ) + max δ 0 + 1 →
      |x t - x s| ≤ |ψ t - ψ s| + η) :
    stepModulusAt x T δ ≤ stepModulusAt ψ T δ + η := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_partition_of_stepModulusAt_lt (lt_add_of_pos_right (stepModulusAt ψ T δ) hε) with
    ⟨k, t, ht0, htT, hgap, hosc⟩
  rcases exists_clamped_partition ht0 htT hgap with
    ⟨k', _, t', ht'0, ht'T, ht'cap, ht'le, ht'gap, ht'sub⟩
  refine (stepModulusAt_le_of_partition (c := stepModulusAt ψ T δ + η + ε)
    (by linarith [stepModulusAt_nonneg ψ T δ])
    ht'0 ht'T ht'gap fun j u v hu1 hu2 hv1 hv2 ↦ ?_).trans_eq (by ring)
  have hts_cap : (t' j.succ : ℝ) ≤ (T : ℝ) + max δ 0 + 1 := Fin.lastCases
    (by rw [Fin.succ_last]; exact (NNReal.coe_le_coe.mpr ht'cap).trans_eq (coe_horizonCap T δ))
    (fun i ↦ by
      rw [Fin.succ_castSucc]; linarith [NNReal.coe_le_coe.mpr (ht'le i.succ), le_max_right δ 0]) j
  have hψ_osc : |ψ u - ψ v| ≤ stepModulusAt ψ T δ + ε :=
    (hosc ⟨j.1, by omega⟩ u v ((ht'sub j).1 ▸ hu1) (hu2.trans_le (ht'sub j).2)
      ((ht'sub j).1 ▸ hv1) (hv2.trans_le (ht'sub j).2)).le
  rcases le_total u v with huv | hvu
  · linarith [hdom huv ((NNReal.coe_lt_coe.mpr hv2).le.trans hts_cap),
      abs_sub_comm (x u) (x v), abs_sub_comm (ψ u) (ψ v)]
  · linarith [hdom hvu ((NNReal.coe_lt_coe.mpr hu2).le.trans hts_cap)]

/-- Perturbation bound for `stepModulusAt` under addition of a path `y`. -/
theorem stepModulusAt_add_le (x y : SkorokhodSpace ℝ) (T : ℝ≥0) (δ : ℝ) :
    stepModulusAt (x + y) T δ ≤
      stepModulusAt x T δ + 2 * supNormAt (T + Real.toNNReal (max δ 0) + 1) y := by
  let T' : ℝ≥0 := T + Real.toNNReal (max δ 0) + 1
  refine stepModulusAt_le_of_osc_le (by linarith [supNormAt_nonneg T' y]) fun s t hst ht ↦ ?_
  have ht' : t ≤ T' := NNReal.coe_le_coe.mp (ht.trans_eq (coe_horizonCap T δ).symm)
  have h1 : |(x + y) t - (x + y) s| ≤ |x t - x s| + |y t - y s| := by
    simpa [add_apply, show x t + y t - (x s + y s) = (x t - x s) + (y t - y s) by ring] using
      abs_add_le (x t - x s) (y t - y s)
  have hyt : |y t| ≤ supNormAt T' y := norm_le_supNormAt ht' y
  have hys : |y s| ≤ supNormAt T' y := norm_le_supNormAt (hst.trans ht') y
  linarith [abs_sub (y t) (y s)]

private lemma mul_cutoffRescale_eq {M : ℕ} (x : SkorokhodSpace ℝ) {z : ℝ≥0}
    (hz : (z : ℝ) ≤ (M : ℝ) + 1) {w : I} (hw : (w : ℝ) = (z : ℝ) / ((M : ℝ) + 4)) :
    ((M : ℝ) + 4) * cutoffRescale M x w = x z := by
  have hS : (0 : ℝ) < (M : ℝ) + 4 := by positivity
  have hSz : Real.toNNReal (((M : ℝ) + 4) * (w : ℝ)) = z := NNReal.coe_injective
    (by rw [Real.coe_toNNReal _ (mul_nonneg hS.le w.2.1), hw, mul_div_cancel₀ _ hS.ne'])
  simp only [cutoffRescale_apply, hSz, cutoffFn_eq_one hz, mul_one]
  field_simp [hS.ne']

private lemma exists_strictMono_osc_partition (x : SkorokhodSpace ℝ) (T : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (k : ℕ) (t : Fin (k + 2) → ℝ≥0),
      t 0 = 0 ∧ T < t (Fin.last (k + 1)) ∧ StrictMono t ∧
      ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → |x u - x v| < ε := by
  obtain ⟨M, hM⟩ := exists_nat_ge T
  have hMR : (T : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let S : ℝ := (M : ℝ) + 4
  have hS : 0 < S := by dsimp only [S]; positivity
  rcases SkorokhodD01.exists_osc_partition (cutoffRescale M x) (div_pos hε hS) with
    ⟨k, w, hw0, hw1, hw_mono, hw_osc⟩
  let p : Fin (k + 2) → ℝ≥0 := fun i ↦ Real.toNNReal (S * (w i : ℝ))
  have hp_coe : ∀ i, (p i : ℝ) = S * (w i : ℝ) :=
    fun i ↦ Real.coe_toNNReal _ (mul_nonneg hS.le (w i).2.1)
  have hp_mono : StrictMono p := fun i j hij ↦
    NNReal.coe_lt_coe.mp (by rw [hp_coe, hp_coe]; exact mul_lt_mul_of_pos_left (hw_mono hij) hS)
  have hp_last : T < p (Fin.last (k + 1)) := NNReal.coe_lt_coe.mp (by
    rw [hp_coe, show (w (Fin.last (k + 1)) : ℝ) = 1 from congrArg Subtype.val hw1, mul_one]
    dsimp only [S]; linarith)
  rcases exists_clamped_partition (δ := 0) (NNReal.coe_injective (by simp [hp_coe, hw0])) hp_last
      (fun j ↦ sub_pos.mpr (NNReal.coe_lt_coe.mpr (hp_mono j.castSucc_lt_succ))) with
    ⟨k', _, t, ht0, htT, htcap, _, htgap, htsub⟩
  have ht_mono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun j ↦
    NNReal.coe_lt_coe.mp (sub_pos.mp (htgap j))
  refine ⟨k', t, ht0, htT, ht_mono, fun j u v hu1 hu2 hv1 hv2 ↦ ?_⟩
  have hts_le : t j.succ ≤ (M : ℝ≥0) + 1 := (ht_mono.monotone (Fin.le_last j.succ)).trans
    (htcap.trans (by simpa using add_le_add_right hM 1))
  let mkI : ∀ z ≤ (M : ℝ≥0) + 1, I := fun z hz ↦
    ⟨(z : ℝ) / S, div_nonneg (NNReal.coe_nonneg z) hS.le, (div_le_one hS).mpr
      (by
        have := NNReal.coe_le_coe.mpr hz
        push_cast at this; linarith)⟩
  let uI : I := mkI u (hu2.le.trans hts_le); let vI : I := mkI v (hv2.le.trans hts_le)
  let j₀ : Fin (k + 1) := ⟨j.1, by omega⟩
  have hw_in : ∀ {z : ℝ≥0}, t j.castSucc ≤ z → z < t j.succ → (z : ℝ) / S ∈ Icc (w j₀.castSucc : ℝ)
      (w j₀.succ : ℝ) ∧ (z : ℝ) / S < (w j₀.succ : ℝ) := fun {z} hz1 hz2 ↦
    ⟨⟨by rw [le_div_iff₀' hS, ← hp_coe]; exact NNReal.coe_le_coe.mpr ((htsub j).1 ▸ hz1),
      (by rw [div_lt_iff₀' hS, ← hp_coe]; exact NNReal.coe_lt_coe.mpr (hz2.trans_le (htsub j).2) :
        (z : ℝ) / S < (w j₀.succ : ℝ)).le⟩,
      by rw [div_lt_iff₀' hS, ← hp_coe]; exact NNReal.coe_lt_coe.mpr (hz2.trans_le (htsub j).2)⟩
  have hosc_w := hw_osc j₀ uI vI (Subtype.coe_le_coe.mp (hw_in hu1 hu2).1.1)
    (Subtype.coe_lt_coe.mp (hw_in hu1 hu2).2) (Subtype.coe_le_coe.mp (hw_in hv1 hv2).1.1)
    (Subtype.coe_lt_coe.mp (hw_in hv1 hv2).2)
  rw [← mul_cutoffRescale_eq x (by exact_mod_cast hu2.le.trans hts_le) (w := uI) rfl,
    ← mul_cutoffRescale_eq x (by exact_mod_cast hv2.le.trans hts_le) (w := vI) rfl,
    ← mul_sub, abs_mul, abs_of_pos hS]
  exact (mul_lt_mul_of_pos_left hosc_w hS).trans_eq (mul_div_cancel₀ ε hS.ne')

/-- For every single càdlàg path $x \in D([0, \infty), \mathbb{R})$ and horizon $T \ge 0$,
`stepModulusAt x T δ → 0` as $\delta \downarrow 0$. -/
theorem tendsto_stepModulusAt_nhdsGT_zero (x : SkorokhodSpace ℝ) (T : ℝ≥0) :
    Tendsto (stepModulusAt x T) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  rcases exists_strictMono_osc_partition x T (half_pos hε) with ⟨k, t, ht0, htT, ht_mono, hosc⟩
  let gfn : Fin (k + 1) → ℝ := fun j ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)
  let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty gfn
  refine ⟨gap, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht_mono j.castSucc_lt_succ)), fun δ hδ0 hδ_dist ↦ ?_⟩
  have hδ_lt : δ < gap := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos (show 0 < δ from hδ0)] at hδ_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (stepModulusAt_nonneg x T δ)]
  exact (stepModulusAt_le_of_partition (half_pos hε).le ht0 htT
    (fun j ↦ hδ_lt.trans_le (Finset.inf'_le gfn (Finset.mem_univ j)))
    fun j u v hu1 hu2 hv1 hv2 ↦ (hosc j u v hu1 hu2 hv1 hv2).le).trans_lt (half_lt_self hε)

end StepModulusAt

/-! ### 3. Countability of Discontinuities and Lebesgue-a.e. Pointwise Convergence -/

section DiscontinuitiesAndAE

/-- Every path $x \in D([0, \infty), \mathbb{R})$ has at most countably many discontinuities. -/
theorem countable_not_continuousAt (x : SkorokhodSpace ℝ) :
    {t : ℝ≥0 | ¬ ContinuousAt x t}.Countable := by
  classical
  choose k p hp0 hpN _ hp_osc using fun q : ℕ × ℕ ↦
    exists_strictMono_osc_partition x (q.1 : ℝ≥0) (ε := 1 / (2 * ((q.2 : ℝ) + 1))) (by positivity)
  refine (Set.countable_iUnion fun q : ℕ × ℕ ↦
    (Set.finite_range (p q)).countable).mono fun t ht ↦ ?_
  rw [mem_ofPred_eq, Metric.continuousAt_iff] at ht; push Not at ht
  rcases ht with ⟨ε, hε, hdisc⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := exists_nat_ge t
  refine mem_iUnion.mpr ⟨(N, m), ?_⟩; by_contra hnot_mem
  let S : Finset (Fin (k (N, m) + 2)) := Finset.univ.filter fun i ↦ p (N, m) i ≤ t
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp0 (N, m)]⟩⟩
  let idx : Fin (k (N, m) + 2) := S.max' hS_ne
  have hidx_le : p (N, m) idx ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hidx_lt : idx < Fin.last (k (N, m) + 1) := by
    by_contra! hge
    exact not_le_of_gt (hN.trans_lt (hpN (N, m))) ((le_antisymm (Fin.le_last idx) hge) ▸ hidx_le)
  let j : Fin (k (N, m) + 1) := ⟨idx.1, hidx_lt⟩
  have ht_lt_succ : t < p (N, m) j.succ := by
    by_contra! hle
    exact not_lt_of_ge (Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
      (show idx < j.succ from j.castSucc_lt_succ)
  have hlt_cs : p (N, m) j.castSucc < t :=
    lt_of_le_of_ne hidx_le fun heq ↦ hnot_mem ⟨j.castSucc, heq⟩
  let d₁ : ℝ := (t : ℝ) - (p (N, m) j.castSucc : ℝ)
  let d₂ : ℝ := (p (N, m) j.succ : ℝ) - (t : ℝ)
  rcases hdisc (min d₁ d₂) (lt_min (sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt_cs))
    (sub_pos.mpr (NNReal.coe_lt_coe.mpr ht_lt_succ))) with ⟨s, hst_dist, hε_le⟩
  rw [NNReal.dist_eq] at hst_dist; rw [Real.dist_eq] at hε_le
  have hs1 : p (N, m) j.castSucc ≤ s := NNReal.coe_le_coe.mp
    (by dsimp only [d₁] at *; linarith [(abs_lt.mp hst_dist).1, min_le_left d₁ d₂])
  have hs2 : s < p (N, m) j.succ := NNReal.coe_lt_coe.mp
    (by dsimp only [d₂] at *; linarith [(abs_lt.mp hst_dist).2, min_le_right d₁ d₂])
  linarith [hp_osc (N, m) j s t hs1 hs2 hlt_cs.le ht_lt_succ,
    one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by linarith : (m : ℝ) + 1 < 2 * ((m : ℝ) + 1))]

/-- If $u_n \to x$ in `SkorokhodSpace ℝ`, then $u_n(t) \to x(t)$ for Lebesgue-a.e. $t \ge 0$. -/
theorem ae_tendsto_of_tendsto {u : ℕ → SkorokhodSpace ℝ} {x : SkorokhodSpace ℝ}
    (h : Tendsto u atTop (𝓝 x)) :
    ∀ᵐ t : ℝ ∂volume, 0 ≤ t → Tendsto (fun n ↦ u n t.toNNReal) atTop (𝓝 (x t.toNNReal)) := by
  have hD : (({0} : Set ℝ) ∪ ((↑) '' {s : ℝ≥0 | ¬ ContinuousAt x s})).Countable :=
    (Set.countable_singleton 0).union ((countable_not_continuousAt x).image _)
  filter_upwards [compl_mem_ae_iff.mpr (hD.measure_zero volume)] with t ht ht0
  refine (continuousAt_eval_of_continuousAt ?_).tendsto.comp h
  by_contra hnc; exact ht (Or.inr ⟨t.toNNReal, hnc, Real.coe_toNNReal t ht0⟩)

end DiscontinuitiesAndAE

/-! ### 4. Billingsley's Arzelà–Ascoli Relative Compactness Theorem on `SkorokhodSpace ℝ` -/

section RelativeCompactness

private lemma exists_pos_lt_of_tendsto_nhdsGT {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, f δ < ε := by
  rcases Metric.tendsto_nhdsWithin_nhds.mp hf ε hε with ⟨d, hd, hlt⟩
  refine ⟨d / 2, half_pos hd, (le_abs_self _).trans_lt ?_⟩
  simpa [Real.dist_eq] using hlt (half_pos hd)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hd)]; exact half_lt_self hd)

private lemma stepModulusAt_le_of_skorokhodCostAt_lt {x y : SkorokhodSpace ℝ} {T : ℝ≥0}
    {δ c η : ℝ} (hc : 0 ≤ c) (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hη_δ : η ≤ δ / 4)
    {k : ℕ} {t : Fin (k + 2) → ℝ≥0} (ht0 : t 0 = 0) (htT : T + 1 < t (Fin.last (k + 1)))
    (ht_mono : StrictMono t) (hgap : ∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ))
    (hosc : ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
      t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → |x u - x v| ≤ c)
    {γ : TimeChange} (hγ : skorokhodCostAt x y (t (Fin.last (k + 1)) + 1) γ < η) :
    stepModulusAt y T (δ / 2) ≤ c + 2 * η := by
  let Tx : ℝ≥0 := t (Fin.last (k + 1))
  let s : Fin (k + 2) → ℝ≥0 := fun i ↦ γ.symm (t i)
  have hs_le : ∀ i : Fin (k + 2), s i ≤ Tx + 1 := fun i ↦ by
    by_contra! hgt
    have htd : |(γ (Tx + 1) : ℝ) - ((Tx + 1 : ℝ≥0) : ℝ)| < η :=
      ((abs_coe_sub_le_timeDistortion γ le_rfl).trans
        (timeDistortion_le_skorokhodCostAt x y (Tx + 1) γ)).trans_lt hγ
    have hlt_coe := NNReal.coe_lt_coe.mpr
      ((show γ (Tx + 1) < t i by simpa [s] using γ.strictMono hgt).trans_le
        (ht_mono.monotone (Fin.le_last i)))
    rw [NNReal.coe_add, NNReal.coe_one] at htd; linarith [(abs_lt.mp htd).1]
  have hs_close : ∀ i : Fin (k + 2), |(t i : ℝ) - (s i : ℝ)| < η := fun i ↦ by
    simpa [s] using ((abs_coe_sub_le_timeDistortion γ (hs_le i)).trans
      (timeDistortion_le_skorokhodCostAt x y (Tx + 1) γ)).trans_lt hγ
  have hs0 : s 0 = 0 := by simpa [s, ht0] using (OrderIso.map_bot γ.symm : γ.symm ⊥ = ⊥)
  have hsT : T < s (Fin.last (k + 1)) := NNReal.coe_lt_coe.mp (by
    have hTx : (T : ℝ) + 1 < (Tx : ℝ) := by exact_mod_cast htT
    linarith [(abs_lt.mp (hs_close (Fin.last (k + 1)))).2])
  refine stepModulusAt_le_of_partition (by linarith) hs0 hsT
    (fun j ↦ by
      linarith [(abs_lt.mp (hs_close j.succ)).2, (abs_lt.mp (hs_close j.castSucc)).1, hgap j])
    fun j u v hu1 hu2 hv1 hv2 ↦ ?_
  have hclose_val : ∀ z ≤ Tx + 1, |x (γ z) - y z| < η := fun z hz ↦ by
    simpa [Real.dist_eq] using ((dist_le_distSupAt x y γ hz).trans
      (distSupAt_le_skorokhodCostAt x y (Tx + 1) γ)).trans_lt hγ
  have hx_osc : |x (γ u) - x (γ v)| ≤ c := hosc j (γ u) (γ v)
    (by simpa [s] using γ.monotone hu1) (by simpa [s] using γ.strictMono hu2)
    (by simpa [s] using γ.monotone hv1) (by simpa [s] using γ.strictMono hv2)
  linarith [hclose_val u (hu2.le.trans (hs_le j.succ)), hclose_val v (hv2.le.trans (hs_le j.succ)),
    abs_sub_le (y u) (x (γ u)) (y v), abs_sub_le (x (γ u)) (x (γ v)) (y v),
    abs_sub_comm (y u) (x (γ u))]

private lemma exists_refined_partition {δ : ℝ} (hδ : 0 < δ) {P : ℝ → ℝ → Prop}
    (hP_sub : ∀ {a a' b' b : ℝ}, a ≤ a' → b' ≤ b → P a b → P a' b') :
    ∀ (n k : ℕ) (t : Fin (k + 2) → ℝ),
      t (Fin.last (k + 1)) - t 0 ≤ (n : ℝ) * δ →
      (∀ j : Fin (k + 1), δ < t j.succ - t j.castSucc) →
      (∀ j : Fin (k + 1), P (t j.castSucc) (t j.succ)) →
      ∃ (m : ℕ) (s : Fin (m + 2) → ℝ),
        s 0 = t 0 ∧ s (Fin.last (m + 1)) = t (Fin.last (k + 1)) ∧
        (∀ i : Fin (m + 1), δ < s i.succ - s i.castSucc ∧ s i.succ - s i.castSucc ≤ 3 * δ) ∧
        ∀ i : Fin (m + 1), P (s i.castSucc) (s i.succ) := by
  intro n; induction n with
  | zero =>
    intro k t hspan hgap _
    have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by linarith [hgap j]
    have h01 : δ < t 1 - t 0 := hgap 0
    push_cast at hspan; linarith [hmono.monotone (Fin.le_last 1)]
  | succ n ih =>
    intro k t hspan hgap hP
    have h01_gt : δ < t 1 - t 0 := hgap 0
    by_cases hbig : 3 * δ < t 1 - t 0
    · let a₁ : ℝ := t 0 + 3 / 2 * δ
      let t' : Fin (k + 2) → ℝ := Fin.cons a₁ fun j ↦ t j.succ
      have ht'last : t' (Fin.last (k + 1)) = t (Fin.last (k + 1)) := by
        dsimp only [t']; rw [← Fin.succ_last, Fin.cons_succ]
      have ht'0 : t' 0 = a₁ := rfl
      have h0_eq : t (0 : Fin (k + 1)).castSucc = t 0 := rfl
      have h1_eq : t (0 : Fin (k + 1)).succ = t 1 := rfl
      rcases ih k t'
        (by rw [ht'last]; change t (Fin.last (k + 1)) - a₁ ≤ _; dsimp only [a₁]; push_cast at hspan
            linarith)
        (Fin.cases (by change δ < t 1 - a₁; dsimp only [a₁]; linarith)
          fun i ↦ by simpa only [t', ← Fin.succ_castSucc, Fin.cons_succ] using hgap i.succ)
        (Fin.cases (hP_sub (by change t 0 ≤ a₁; dsimp only [a₁]; linarith) h1_eq.le (hP 0))
          fun i ↦ by simpa only [t', ← Fin.succ_castSucc, Fin.cons_succ] using hP i.succ) with
        ⟨m, s, hs0, hslast, hsgap, hsP⟩
      refine ⟨m + 1, Fin.cons (t 0) s, rfl,
        by rw [← Fin.succ_last, Fin.cons_succ, hslast, ht'last],
        Fin.cases (by change δ < s 0 - t 0 ∧ s 0 - t 0 ≤ 3 * δ; rw [hs0, ht'0]; dsimp only [a₁]
                      constructor <;> linarith)
          fun i ↦ by simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hsgap i,
        Fin.cases (by change P (t 0) (s 0); rw [hs0, ht'0]
                      exact hP_sub le_rfl (by change a₁ ≤ t 1; dsimp only [a₁]; linarith) (hP 0))
          fun i ↦ by simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hsP i⟩
    · push Not at hbig
      cases k with
      | zero => exact ⟨0, t, rfl, rfl, fun i ↦ by fin_cases i; exact ⟨h01_gt, hbig⟩, hP⟩
      | succ k' =>
        rcases ih k' (t ∘ Fin.succ)
          (by change t (Fin.last (k' + 2)) - t 1 ≤ _; push_cast at hspan; linarith)
          (fun j ↦ hgap j.succ) (fun j ↦ hP j.succ) with ⟨m, s, hs0, hslast, hsgap, hsP⟩
        refine ⟨m + 1, Fin.cons (t 0) s, rfl, by rw [← Fin.succ_last, Fin.cons_succ]; exact hslast,
          Fin.cases (by change δ < s 0 - t 0 ∧ s 0 - t 0 ≤ 3 * δ; rw [hs0]; exact ⟨h01_gt, hbig⟩)
            fun i ↦ by simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hsgap i,
          Fin.cases (by change P (t 0) (s 0); rw [hs0]; exact hP 0)
            fun i ↦ by simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hsP i⟩

private lemma isCompact_closure_image_cutoffRescale {A : Set (SkorokhodSpace ℝ)}
    (hsup : ∀ T : ℝ≥0, BddAbove ((supNormAt T) '' A))
    (hmod : ∀ T : ℝ≥0, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, stepModulusAt x T δ < ε) (M : ℕ) :
    IsCompact (closure (cutoffRescale M '' A)) := by
  let S : ℝ := (M : ℝ) + 4
  have hS : 0 < S := by dsimp only [S]; positivity
  rcases hsup ((M : ℝ≥0) + 4) with ⟨C₀, hC₀⟩
  let B : ℝ := max C₀ 0
  have hB0 : 0 ≤ B := le_max_right C₀ 0
  have hxB : ∀ x ∈ A, ∀ t ≤ (M : ℝ≥0) + 4, |x t| ≤ B := fun x hx t ht ↦
    (norm_le_supNormAt ht x).trans ((hC₀ ⟨x, hx, rfl⟩).trans (le_max_left C₀ 0))
  refine isCompact_of_supAbs_le_and_stepModulus isClosed_closure (M := B)
    (closure_minimal (by
      rintro _ ⟨x, hx, rfl⟩
      refine supAbsFunctional_le fun w ↦ ?_
      let t : ℝ≥0 := Real.toNNReal (S * (w : ℝ))
      have ht_le : t ≤ (M : ℝ≥0) + 4 := NNReal.coe_le_coe.mp
        ((Real.coe_toNNReal _ (mul_nonneg hS.le w.2.1)).trans_le
          ((mul_le_of_le_one_right hS.le w.2.2).trans_eq (by dsimp only [S]; push_cast; rfl)))
      rw [cutoffRescale_apply, show (M : ℝ) + 4 = S from rfl, mul_assoc, abs_mul, abs_mul,
        abs_of_pos (one_div_pos.mpr hS), abs_of_nonneg (cutoffFn_nonneg M t)]
      calc (1 / S) * (cutoffFn M t * |x t|)
        _ ≤ 1 * (1 * B) := mul_le_mul
            ((one_div_le hS zero_lt_one).mpr (by dsimp only [S]; linarith))
            (mul_le_mul (cutoffFn_le_one M t) (hxB x hx t ht_le)
              (abs_nonneg (x t)) zero_le_one)
            (mul_nonneg (cutoffFn_nonneg M t) (abs_nonneg (x t))) zero_le_one
        _ = B := by ring)
      (isClosed_le continuous_supAbsFunctional continuous_const)) fun ε hε ↦ ?_
  let ε' : ℝ := ε / 3
  have hε' : 0 < ε' := by positivity
  rcases hmod ((M : ℝ≥0) + 2) (S * ε' / 3) (by positivity) with ⟨δ₁, hδ₁, hδ₁_mod⟩
  let δ₂ : ℝ := min δ₁ (min (1 / 4) (S * ε' / (12 * (B + 1))))
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₁ (lt_min (by norm_num) (by positivity))
  have hδ₂_qtr : δ₂ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hA_mod : ∀ x ∈ A, skorokhodStepModulus (cutoffRescale M x) (δ₂ / S) < ε' := fun x hx ↦ by
    rcases exists_partition_of_stepModulusAt_lt
        ((stepModulusAt_mono_delta x _ (min_le_left _ _)).trans_lt (hδ₁_mod x hx)) with
      ⟨k, t, ht0, htT, hgap, hosc⟩
    rcases exists_clamped_partition ht0 htT hgap with
      ⟨k', _, t', ht'0, ht'T, ht'cap, _, ht'gap, ht'sub⟩
    let Q : ℝ → ℝ → Prop := fun a b ↦ 0 ≤ a ∧ b ≤ S ∧
      ((∀ z : ℝ≥0, a ≤ (z : ℝ) → (z : ℝ) < b → cutoffFn M z = 0) ∨
        (∀ u v : ℝ≥0, a ≤ (u : ℝ) → (u : ℝ) < b → a ≤ (v : ℝ) → (v : ℝ) < b →
          |x u - x v| ≤ S * ε' / 3))
    have ht'last_le : (t' (Fin.last (k' + 1)) : ℝ) ≤ (M : ℝ) + 13 / 4 := by
      have h1 := (NNReal.coe_le_coe.mpr ht'cap).trans_eq (coe_horizonCap ((M : ℝ≥0) + 2) δ₂)
      push_cast at h1; rw [max_eq_left hδ₂_pos.le] at h1; linarith
    have ht'last_gt : (M : ℝ) + 2 < (t' (Fin.last (k' + 1)) : ℝ) := by
      simpa using NNReal.coe_lt_coe.mpr ht'T
    have ht'_mono : StrictMono t' := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
      rw [← NNReal.coe_lt_coe]; linarith [ht'gap j]
    let p₀ : Fin (k' + 2) → ℝ := fun i ↦ (t' i : ℝ)
    let p : Fin (k' + 3) → ℝ := Fin.snoc p₀ S
    have hcs_p : ∀ i : Fin (k' + 2), p i.castSucc = p₀ i :=
      fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) S p₀ i
    have hlast_p : p (Fin.last (k' + 2)) = S := Fin.snoc_last (α := fun _ ↦ ℝ) S p₀
    obtain ⟨n, hn⟩ := exists_nat_gt (S / δ₂)
    rcases exists_refined_partition (P := Q) hδ₂_pos
      (fun {a a' b' b} ha hb ⟨ha0, hbS, hor⟩ ↦ ⟨ha0.trans ha, hb.trans hbS, hor.imp
        (fun h0 z hz1 hz2 ↦ h0 z (ha.trans hz1) (hz2.trans_le hb))
        (fun hx' u v hu1 hu2 hv1 hv2 ↦
          hx' u v (ha.trans hu1) (hu2.trans_le hb) (ha.trans hv1) (hv2.trans_le hb))⟩)
      n (k' + 1) p
      (by rw [hlast_p, ← Fin.castSucc_zero, hcs_p]; change S - (t' 0 : ℝ) ≤ (n : ℝ) * δ₂
          rw [ht'0, NNReal.coe_zero, sub_zero]; exact ((div_lt_iff₀ hδ₂_pos).mp hn).le)
      (fun j ↦ Fin.lastCases
        (by rw [Fin.succ_last, hlast_p, hcs_p]; dsimp only [p₀, S]; linarith)
        (fun i ↦ by rw [Fin.succ_castSucc, hcs_p, hcs_p]; exact ht'gap i) j)
      (fun j ↦ Fin.lastCases
        (by rw [Fin.succ_last, hlast_p, hcs_p]
            exact ⟨NNReal.coe_nonneg _, le_rfl,
              Or.inl fun z hz1 _ ↦ cutoffFn_eq_zero (ht'last_gt.le.trans hz1)⟩)
        (fun i ↦ by
          rw [Fin.succ_castSucc, hcs_p, hcs_p]
          exact ⟨NNReal.coe_nonneg _, (NNReal.coe_le_coe.mpr
            (ht'_mono.monotone (Fin.le_last i.succ))).trans (by dsimp only [S]; linarith),
            Or.inr fun u v hu1 hu2 hv1 hv2 ↦ (hosc ⟨i.1, by omega⟩ u v
              ((ht'sub i).1 ▸ NNReal.coe_le_coe.mp hu1)
              ((NNReal.coe_lt_coe.mp hu2).trans_le (ht'sub i).2)
              ((ht'sub i).1 ▸ NNReal.coe_le_coe.mp hv1)
              ((NNReal.coe_lt_coe.mp hv2).trans_le (ht'sub i).2)).le⟩) j) with
      ⟨m, q, hq0, hqlast, hqgap, hqQ⟩
    have hq_mono : Monotone q :=
      (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by linarith [(hqgap i).1]).monotone
    have hq0_val : q 0 = 0 := by rw [hq0, ← Fin.castSucc_zero, hcs_p]; simp [p₀, ht'0]
    have hqlast_val : q (Fin.last (m + 1)) = S := hqlast.trans hlast_p
    let w : Fin (m + 2) → I := fun i ↦ ⟨q i / S,
      div_nonneg (hq0_val ▸ hq_mono (Fin.zero_le i)) hS.le,
      (div_le_one hS).mpr (hqlast_val ▸ hq_mono (Fin.le_last i))⟩
    refine (skorokhodStepModulus_le_of_partition (c := 7 / 12 * ε') (by positivity) (t := w)
      (Subtype.ext (by simp [w, hq0_val])) (Subtype.ext (by simp [w, hqlast_val, hS.ne']))
      (fun i ↦ by
        change δ₂ / S < q i.succ / S - q i.castSucc / S
        rw [← sub_div]; exact div_lt_div_of_pos_right (hqgap i).1 hS)
      fun i u v hu1 hu2 hv1 hv2 ↦ ?_).trans_lt (by linarith)
    let su : ℝ≥0 := Real.toNNReal (S * (u : ℝ)); let sv : ℝ≥0 := Real.toNNReal (S * (v : ℝ))
    have hsu_coe : (su : ℝ) = S * (u : ℝ) := Real.coe_toNNReal _ (mul_nonneg hS.le u.2.1)
    have hsv_coe : (sv : ℝ) = S * (v : ℝ) := Real.coe_toNNReal _ (mul_nonneg hS.le v.2.1)
    have hsu1 : q i.castSucc ≤ (su : ℝ) :=
      hsu_coe ▸ (div_le_iff₀' hS).mp (Subtype.coe_le_coe.mpr hu1)
    have hsu2 : (su : ℝ) < q i.succ :=
      hsu_coe ▸ (lt_div_iff₀' hS).mp (Subtype.coe_lt_coe.mpr hu2)
    have hsv1 : q i.castSucc ≤ (sv : ℝ) :=
      hsv_coe ▸ (div_le_iff₀' hS).mp (Subtype.coe_le_coe.mpr hv1)
    have hsv2 : (sv : ℝ) < q i.succ :=
      hsv_coe ▸ (lt_div_iff₀' hS).mp (Subtype.coe_lt_coe.mpr hv2)
    simp only [cutoffRescale_apply, show (M : ℝ) + 4 = S from rfl]
    change |(1 / S) * cutoffFn M su * x su - (1 / S) * cutoffFn M sv * x sv| ≤ 7 / 12 * ε'
    rcases (hqQ i).2.2 with hzero | hx_osc
    · rw [hzero su hsu1 hsu2, hzero sv hsv1 hsv2]
      simp only [mul_zero, zero_mul, sub_self, abs_zero]; positivity
    · have hsu_le : su ≤ (M : ℝ≥0) + 4 := NNReal.coe_le_coe.mp
        ((hsu2.le.trans (hqQ i).2.1).trans_eq (by dsimp only [S]; push_cast; rfl))
      have hdiff_s : |(su : ℝ) - (sv : ℝ)| ≤ 3 * δ₂ :=
        abs_sub_le_iff.mpr ⟨by linarith [(hqgap i).2], by linarith [(hqgap i).2]⟩
      have hδ₂_B : δ₂ ≤ S * ε' / (12 * (B + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : |(cutoffFn M su - cutoffFn M sv) * x su| ≤ 1 / 4 * S * ε' := by
        rw [abs_mul]
        calc |cutoffFn M su - cutoffFn M sv| * |x su|
          _ ≤ (3 * δ₂) * B := mul_le_mul ((abs_cutoffFn_sub_le M su sv).trans hdiff_s)
              (hxB x hx su hsu_le) (abs_nonneg _) (by positivity)
          _ ≤ (3 * (S * ε' / (12 * (B + 1)))) * (B + 1) :=
              mul_le_mul (by linarith) (by linarith) hB0 (by positivity)
          _ = 1 / 4 * S * ε' := by
              have hBne : B + 1 ≠ 0 := by positivity
              field_simp [hBne]; ring
      have h2 : |cutoffFn M sv * (x su - x sv)| ≤ S * ε' / 3 := by
        rw [abs_mul, abs_of_nonneg (cutoffFn_nonneg M sv)]
        exact (mul_le_mul (cutoffFn_le_one M sv) (hx_osc su sv hsu1 hsu2 hsv1 hsv2)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [show (1 / S) * cutoffFn M su * x su - (1 / S) * cutoffFn M sv * x sv =
          (1 / S) * ((cutoffFn M su - cutoffFn M sv) * x su +
            cutoffFn M sv * (x su - x sv)) by ring,
        abs_mul, abs_of_pos (one_div_pos.mpr hS)]
      have hsum : |(cutoffFn M su - cutoffFn M sv) * x su + cutoffFn M sv * (x su - x sv)| ≤
          7 / 12 * S * ε' := (abs_add_le _ _).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
        have hSne : S ≠ 0 := hS.ne'; field_simp [hSne])
  refine ⟨δ₂ / (2 * S), by positivity, fun g hg ↦ ?_⟩
  let η : ℝ := min (δ₂ / (8 * S)) (ε' / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  rcases Metric.mem_closure_iff.mp hg η hη with ⟨_, ⟨x, hx, rfl⟩, hdist⟩
  rw [dist_comm] at hdist
  have hle := skorokhodStepModulus_le_of_dist_lt hη
    (lt_of_le_of_lt (min_le_left _ _) (by
      rw [show δ₂ / S / 4 = δ₂ / (4 * S) by ring]
      exact div_lt_div_of_pos_left hδ₂_pos (by positivity) (by linarith)))
    ((div_lt_one hS).mpr (by dsimp only [S]; linarith)) hdist
  rw [show δ₂ / S / 2 = δ₂ / (2 * S) by ring] at hle
  have hη_le : η ≤ ε' / 4 := min_le_right _ _
  have hAx := hA_mod x hx
  dsimp only [ε'] at hAx hη_le; linarith

private noncomputable def liftTimeChange01 (R : ℕ) (lam : TimeChange01) : TimeChange := by
  let S : ℝ≥0 := (R : ℝ≥0) + 4
  have hS : (0 : ℝ) < (S : ℝ) := by dsimp only [S]; positivity
  let mkFun : TimeChange01 → ℝ≥0 → ℝ≥0 := fun mu t ↦
    if t ≤ S then S * Real.toNNReal (mu (Set.projIcc 0 1 zero_le_one ((t : ℝ) / (S : ℝ))) : ℝ)
    else t
  have hleS : ∀ (mu : TimeChange01) (t : ℝ≥0),
      S * Real.toNNReal (mu (Set.projIcc 0 1 zero_le_one ((t : ℝ) / (S : ℝ))) : ℝ) ≤ S :=
    fun mu _ ↦ by
      simpa using mul_le_mul_of_nonneg_left (Real.toNNReal_le_one.mpr (mu _).2.2)
        (zero_le : (0 : ℝ≥0) ≤ S)
  have hmono : ∀ mu : TimeChange01, StrictMono (mkFun mu) := fun mu s t hst ↦ by
    dsimp only [mkFun]; split_ifs with h1 h2 h2
    · have hs_mem : (s : ℝ) / (S : ℝ) ∈ I :=
        ⟨div_nonneg (NNReal.coe_nonneg s) hS.le, (div_le_one hS).mpr (NNReal.coe_le_coe.mpr h1)⟩
      have ht_mem : (t : ℝ) / (S : ℝ) ∈ I :=
        ⟨div_nonneg (NNReal.coe_nonneg t) hS.le, (div_le_one hS).mpr (NNReal.coe_le_coe.mpr h2)⟩
      have hltI : Set.projIcc 0 1 zero_le_one ((s : ℝ) / (S : ℝ)) <
          Set.projIcc 0 1 zero_le_one ((t : ℝ) / (S : ℝ)) := Subtype.coe_lt_coe.mp (by
        rw [Set.projIcc_of_mem zero_le_one hs_mem, Set.projIcc_of_mem zero_le_one ht_mem]
        exact div_lt_div_of_pos_right (NNReal.coe_lt_coe.mpr hst) hS)
      refine mul_lt_mul_of_pos_left ((Real.toNNReal_lt_toNNReal_iff ?_).mpr
        (Subtype.coe_lt_coe.mpr (mu.strictMono hltI))) (NNReal.coe_pos.mp hS)
      exact lt_of_le_of_lt (mu _).2.1 (Subtype.coe_lt_coe.mpr (mu.strictMono hltI))
    · exact (hleS mu s).trans_lt (lt_of_not_ge h2)
    · exact (h1 (hst.le.trans h2)).elim
    · exact hst
  have hinv : ∀ mu : TimeChange01, ∀ t : ℝ≥0, mkFun mu⁻¹ (mkFun mu t) = t := fun mu t ↦ by
    dsimp only [mkFun]; by_cases ht : t ≤ S
    · simp only [ht, hleS mu t, ↓reduceIte]
      have ht_mem : (t : ℝ) / (S : ℝ) ∈ I :=
        ⟨div_nonneg (NNReal.coe_nonneg t) hS.le, (div_le_one hS).mpr (NNReal.coe_le_coe.mpr ht)⟩
      let u : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) / (S : ℝ))
      have hdiv : ((S * Real.toNNReal (mu u : ℝ) : ℝ≥0) : ℝ) / (S : ℝ) = (mu u : ℝ) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (mu u).2.1, mul_div_cancel_left₀ _ hS.ne']
      apply NNReal.coe_injective
      change ((S * Real.toNNReal (mu⁻¹ (Set.projIcc 0 1 zero_le_one
        (((S * Real.toNNReal (mu u : ℝ) : ℝ≥0) : ℝ) / (S : ℝ))) : ℝ) : ℝ≥0) : ℝ) = (t : ℝ)
      rw [hdiv, Set.projIcc_of_mem zero_le_one (mu u).2, Subtype.coe_eta,
        TimeChange01.inv_apply_apply]
      dsimp only [u]
      rw [Set.projIcc_of_mem zero_le_one ht_mem, NNReal.coe_mul, Real.coe_toNNReal _ ht_mem.1,
        mul_div_cancel₀ _ hS.ne']
    · simp only [ht, ↓reduceIte]
  exact StrictMono.orderIsoOfRightInverse
    (mkFun lam) (hmono lam) (mkFun lam⁻¹) (fun t ↦ hinv lam⁻¹ t)

private lemma coe_liftTimeChange01_of_le {R : ℕ} {lam : TimeChange01} {t : ℝ≥0}
    (ht : t ≤ (R : ℝ≥0) + 4) :
    (liftTimeChange01 R lam t : ℝ) =
      ((R : ℝ) + 4) *
        (lam ⟨(t : ℝ) / ((R : ℝ) + 4), div_nonneg (NNReal.coe_nonneg t) (by positivity),
          (div_le_one (by positivity)).mpr (by
            have := NNReal.coe_le_coe.mpr ht; push_cast at this; exact this)⟩ : ℝ) := by
  let S : ℝ≥0 := (R : ℝ≥0) + 4
  have hS_coe : (S : ℝ) = (R : ℝ) + 4 := by dsimp only [S]; push_cast; rfl
  have ht_mem : (t : ℝ) / (S : ℝ) ∈ I :=
    ⟨div_nonneg (NNReal.coe_nonneg t) (by dsimp only [S]; positivity),
      (div_le_one (by dsimp only [S]; positivity)).mpr (NNReal.coe_le_coe.mpr ht)⟩
  have heq : liftTimeChange01 R lam t =
      S * Real.toNNReal (lam (Set.projIcc 0 1 zero_le_one ((t : ℝ) / (S : ℝ))) : ℝ) := by
    change (if t ≤ S then S * Real.toNNReal
      (lam (Set.projIcc 0 1 zero_le_one ((t : ℝ) / (S : ℝ))) : ℝ) else t) = _
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim
  rw [heq, Set.projIcc_of_mem zero_le_one ht_mem, NNReal.coe_mul,
    Real.coe_toNNReal _ (lam _).2.1]
  exact congrArg₂ (· * ·) hS_coe
    (congrArg Subtype.val (congrArg lam (Subtype.ext (by simp [hS_coe]))))

private noncomputable def scaleProj (R : ℕ) (t : ℝ≥0) : I :=
  Set.projIcc 0 1 zero_le_one ((t : ℝ) / ((R : ℝ) + 4))

private lemma continuous_scaleProj (R : ℕ) : Continuous (scaleProj R) :=
  continuous_projIcc.comp (NNReal.continuous_coe.div_const _)

private lemma scaleProj_eq_of_le {R : ℕ} {t : ℝ≥0} (ht : (t : ℝ) ≤ (R : ℝ) + 4) :
    (scaleProj R t : ℝ) = (t : ℝ) / ((R : ℝ) + 4) := by
  have hS : (0 : ℝ) < (R : ℝ) + 4 := by positivity
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg (NNReal.coe_nonneg t) hS.le, (div_le_one hS).mpr ht⟩)

private lemma strictMonoOn_scaleProj (R : ℕ) :
    StrictMonoOn (scaleProj R) (Iic ((R : ℝ≥0) + 4)) := by
  intro s hs t ht hst
  have hS : (0 : ℝ) < (R : ℝ) + 4 := by positivity
  rw [← Subtype.coe_lt_coe, scaleProj_eq_of_le (by exact_mod_cast hs),
    scaleProj_eq_of_le (by exact_mod_cast ht)]
  exact div_lt_div_of_pos_right (NNReal.coe_lt_coe.mpr hst) hS

private noncomputable def unscaleAt (g : ℕ → SkorokhodD01) (R : ℕ) (t : ℝ≥0) : ℝ :=
  ((R : ℝ) + 4) * g R (scaleProj R t)

private lemma tendsto_unscaleAt_nhdsGT (g : ℕ → SkorokhodD01) {R : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ) < (R : ℝ) + 1) :
    Tendsto (unscaleAt g R) (𝓝[>] t) (𝓝 (unscaleAt g R t)) := by
  have hS : (0 : ℝ) < (R : ℝ) + 4 := by positivity
  have ht_lt_S : t < (R : ℝ≥0) + 4 := NNReal.coe_lt_coe.mp (by push_cast; linarith)
  have hφt_lt1 : scaleProj R t < 1 := Subtype.coe_lt_coe.mp
    ((scaleProj_eq_of_le (by linarith)).trans_lt ((div_lt_one hS).mpr (by linarith)))
  refine tendsto_const_nhds.mul (((g R).isCadlag.tendsto_nhdsGT hφt_lt1).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_scaleProj R).continuousAt.continuousWithinAt ?_))
  filter_upwards [Ioo_mem_nhdsGT ht_lt_S] with s hs
  exact strictMonoOn_scaleProj R ht_lt_S.le hs.2.le hs.1

private lemma exists_tendsto_unscaleAt_nhdsLT (g : ℕ → SkorokhodD01) {R : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ) < (R : ℝ) + 1) :
    ∃ L : ℝ, Tendsto (unscaleAt g R) (𝓝[<] t) (𝓝 L) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
  · exact ⟨unscaleAt g R 0,
      by rw [show Iio (0 : ℝ≥0) = ∅ by ext s; simp, nhdsWithin_empty]; exact tendsto_bot⟩
  · have hS : (0 : ℝ) < (R : ℝ) + 4 := by positivity
    have ht_le_S : t ≤ (R : ℝ≥0) + 4 := NNReal.coe_le_coe.mp (by push_cast; linarith)
    have hφt_pos : (0 : I) < scaleProj R t := Subtype.coe_lt_coe.mp
      ((scaleProj_eq_of_le (by linarith)).symm ▸ div_pos (NNReal.coe_pos.mpr ht0) hS)
    rcases (g R).isCadlag.exists_tendsto_nhdsLT hφt_pos with ⟨L, hL⟩
    refine ⟨((R : ℝ) + 4) * L, tendsto_const_nhds.mul (hL.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_scaleProj R).continuousAt.continuousWithinAt ?_))⟩
    filter_upwards [self_mem_nhdsWithin] with s hst
    exact strictMonoOn_scaleProj R (hst.le.trans ht_le_S) ht_le_S hst

private lemma unscaleAt_eq_of_tendsto {v : ℕ → SkorokhodSpace ℝ} {g : ℕ → SkorokhodD01}
    (hg : ∀ R : ℕ, Tendsto (fun n ↦ cutoffRescale R (v n)) atTop (𝓝 (g R)))
    {R₁ R₂ : ℕ} {t : ℝ≥0} (ht₁ : (t : ℝ) < (R₁ : ℝ) + 1) (ht₂ : (t : ℝ) < (R₂ : ℝ) + 1) :
    unscaleAt g R₁ t = unscaleAt g R₂ t := by
  refine eq_of_forall_dist_le fun η hη ↦ ?_
  rcases Metric.tendsto_nhdsWithin_nhds.mp (tendsto_unscaleAt_nhdsGT g ht₁)
    (η / 4) (by positivity) with ⟨δ₁, hδ₁, hc₁⟩
  rcases Metric.tendsto_nhdsWithin_nhds.mp (tendsto_unscaleAt_nhdsGT g ht₂)
    (η / 4) (by positivity) with ⟨δ₂, hδ₂, hc₂⟩
  let d : ℝ := min (min δ₁ δ₂) (min ((R₁ : ℝ) + 1 - (t : ℝ)) ((R₂ : ℝ) + 1 - (t : ℝ)))
  have hd : 0 < d := lt_min (lt_min hδ₁ hδ₂) (lt_min (sub_pos.mpr ht₁) (sub_pos.mpr ht₂))
  let s : ℝ≥0 := t + Real.toNNReal (d / 2)
  have hs_coe : (s : ℝ) = (t : ℝ) + d / 2 := by
    dsimp only [s]; rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
  have hclose : ∀ (R : ℕ) (hR_gt : (t : ℝ) + d ≤ (R : ℝ) + 1)
      (hc : ∀ ⦃z : ℝ≥0⦄, t < z → dist z t < d → dist (unscaleAt g R z) (unscaleAt g R t) < η / 4),
      ∀ᶠ n in atTop, |unscaleAt g R t - v n s| < η / 2 := by
    intro R hR_gt hc
    let SR : ℝ := (R : ℝ) + 4
    have hSR : 0 < SR := by dsimp only [SR]; positivity
    filter_upwards [(Metric.tendsto_nhds.mp (hg R)) (min (d / (4 * SR)) (η / (4 * SR)))
      (lt_min (by positivity) (by positivity))] with n hn
    rw [dist_comm, SkorokhodD01.dist_eq] at hn
    rcases exists_timeChange01_skorokhodJ1Cost_lt hn with ⟨lam, hlam⟩
    have hs_le1 : (s : ℝ) ≤ (R : ℝ) + 1 := by linarith [hs_coe]
    let u : I := ⟨(s : ℝ) / SR, div_nonneg (NNReal.coe_nonneg s) hSR.le,
      (div_le_one hSR).mpr (by dsimp only [SR]; linarith)⟩
    let z : ℝ≥0 := Real.toNNReal (SR * (lam u : ℝ))
    have hz_coe : (z : ℝ) = SR * (lam u : ℝ) := Real.coe_toNNReal _ (mul_nonneg hSR.le (lam u).2.1)
    have hzs : |(z : ℝ) - (s : ℝ)| < d / 4 := by
      rw [show (z : ℝ) - (s : ℝ) = SR * ((lam u : ℝ) - (u : ℝ)) by
          rw [hz_coe]; dsimp only [u]; field_simp [hSR.ne'], abs_mul, abs_of_pos hSR]
      exact (mul_lt_mul_of_pos_left ((abs_timeChange_sub_le_skorokhodJ1Cost _ _ lam u).trans_lt
        (hlam.trans_le (min_le_left _ _))) hSR).trans_eq (by field_simp [hSR.ne'])
    have htz : t < z := NNReal.coe_lt_coe.mp (by linarith [(abs_lt.mp hzs).1, hs_coe])
    have hz_dist : dist z t < d := by
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr htz))]
      linarith [(abs_lt.mp hzs).2, hs_coe]
    have hun_z : unscaleAt g R z = SR * g R (lam u) := by
      dsimp only [unscaleAt, scaleProj]
      have hdiv : (z : ℝ) / SR = (lam u : ℝ) := by rw [hz_coe, mul_div_cancel_left₀ _ hSR.ne']
      simp only [show (R : ℝ) + 4 = SR from rfl, hdiv, Set.projIcc_of_mem zero_le_one (lam u).2,
        Subtype.coe_eta]
    have hvn_s : SR * cutoffRescale R (v n) u = v n s := mul_cutoffRescale_eq (v n) hs_le1 rfl
    have hstep1 : |unscaleAt g R z - v n s| < η / 4 := by
      rw [hun_z, ← hvn_s, ← mul_sub, abs_mul, abs_of_pos hSR]
      exact (mul_lt_mul_of_pos_left ((abs_apply_sub_le_skorokhodJ1Cost _ _ lam u).trans_lt
        (hlam.trans_le (min_le_right _ _))) hSR).trans_eq (by field_simp [hSR.ne'])
    have hstep2 : |unscaleAt g R z - unscaleAt g R t| < η / 4 := by
      simpa [Real.dist_eq] using hc htz hz_dist
    linarith [abs_sub_le (unscaleAt g R t) (unscaleAt g R z) (v n s),
      abs_sub_comm (unscaleAt g R t) (unscaleAt g R z)]
  have hd_b1 : d ≤ (R₁ : ℝ) + 1 - (t : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hd_b2 : d ≤ (R₂ : ℝ) + 1 - (t : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have h1 := hclose R₁ (by linarith)
    (fun z htz hzd ↦ hc₁ htz (hzd.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  have h2 := hclose R₂ (by linarith)
    (fun z htz hzd ↦ hc₂ htz (hzd.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  rcases (h1.and h2).exists with ⟨n, hn1, hn2⟩
  rw [Real.dist_eq]
  linarith [abs_sub_le (unscaleAt g R₁ t) (v n s) (unscaleAt g R₂ t),
    abs_sub_comm (v n s) (unscaleAt g R₂ t)]

private lemma exists_subseq_tendsto_of_mem {A : Set (SkorokhodSpace ℝ)}
    (hsup : ∀ T : ℝ≥0, BddAbove ((supNormAt T) '' A))
    (hmod : ∀ T : ℝ≥0, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, stepModulusAt x T δ < ε)
    {u : ℕ → SkorokhodSpace ℝ} (hu : ∀ n, u n ∈ A) :
    ∃ (x : SkorokhodSpace ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_univ_pi (isCompact_closure_image_cutoffRescale hsup hmod)).tendsto_subseq
      (x := fun n R ↦ cutoffRescale R (u n)) (fun n R _ ↦ subset_closure ⟨u n, hu n, rfl⟩)
  have hg_tend : ∀ R : ℕ, Tendsto (fun k ↦ cutoffRescale R (u (φ k))) atTop (𝓝 (g R)) :=
    tendsto_pi_nhds.mp hφ_tend
  let xfun : ℝ≥0 → ℝ := fun t ↦ unscaleAt g (⌊(t : ℝ)⌋₊ + 1) t
  have hxfun_eq : ∀ {R : ℕ} {t : ℝ≥0}, (t : ℝ) < (R : ℝ) + 1 → xfun t = unscaleAt g R t :=
    fun {R t} ht ↦ unscaleAt_eq_of_tendsto hg_tend
      (by push_cast; linarith [Nat.lt_floor_add_one (t : ℝ)]) ht
  have hR_lt : ∀ t : ℝ≥0, t < ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) + 1 := fun t ↦ NNReal.coe_lt_coe.mp
    (by push_cast; linarith [Nat.lt_floor_add_one (t : ℝ)])
  let x : SkorokhodSpace ℝ := ⟨xfun,
    { isRightContinuous := fun t ↦ by
        rw [ContinuousWithinAt, hxfun_eq (by exact_mod_cast hR_lt t)]
        refine (tendsto_unscaleAt_nhdsGT g (by exact_mod_cast hR_lt t)).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hR_lt t))] with s hs
        exact (hxfun_eq (by exact_mod_cast hs)).symm
      tendsto_nhdsLT := fun t ↦ by
        rcases exists_tendsto_unscaleAt_nhdsLT g (by exact_mod_cast hR_lt t) with ⟨L, hL⟩
        refine ⟨L, hL.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hxfun_eq (by exact_mod_cast hs.trans (hR_lt t))).symm }⟩
  refine ⟨x, φ, hφ_mono, tendsto_iff_forall_skorokhodCostAt.mpr fun T ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_ge T
  let R : ℕ := M + 1; let S : ℝ := (R : ℝ) + 4; let r : ℝ := min ε (1 / 2)
  have hS : 0 < S := by dsimp only [S]; positivity
  filter_upwards [(Metric.tendsto_nhds.mp (hg_tend R)) (r / S)
    (div_pos (lt_min hε (by norm_num)) hS)] with k hk
  rw [dist_comm, SkorokhodD01.dist_eq] at hk
  let c : ℝ := (S * skorokhodJ1Dist (g R) (cutoffRescale R (u (φ k))) + r) / 2
  have hSr : S * skorokhodJ1Dist (g R) (cutoffRescale R (u (φ k))) < r := (lt_div_iff₀' hS).mp hk
  have hc_lt : c < r := by dsimp only [c]; linarith
  rcases exists_timeChange01_skorokhodJ1Cost_lt
      (show skorokhodJ1Dist (g R) (cutoffRescale R (u (φ k))) < c / S by
        rw [lt_div_iff₀' hS]; dsimp only [c]; linarith) with ⟨lam, hlam⟩
  let γ : TimeChange := liftTimeChange01 R lam
  have hstep : ∀ t ≤ T, |(γ t : ℝ) - (t : ℝ)| ≤ c ∧ dist (x (γ t)) (u (φ k) t) ≤ c := fun t ht ↦ by
    have htM : (t : ℝ) ≤ (M : ℝ) := NNReal.coe_le_coe.mpr (ht.trans hM)
    let w : I := ⟨(t : ℝ) / S, div_nonneg (NNReal.coe_nonneg t) hS.le,
      (div_le_one hS).mpr (by dsimp only [S, R]; push_cast; linarith)⟩
    have hγt : (γ t : ℝ) = S * (lam w : ℝ) := coe_liftTimeChange01_of_le
      ((ht.trans hM).trans (NNReal.coe_le_coe.mp (by dsimp only [R]; push_cast; linarith)))
    have htd : |(γ t : ℝ) - (t : ℝ)| ≤ c := by
      rw [show (γ t : ℝ) - (t : ℝ) = S * ((lam w : ℝ) - (w : ℝ)) by
          rw [hγt]; dsimp only [w]; field_simp [hS.ne'], abs_mul, abs_of_pos hS]
      exact (mul_le_mul_of_nonneg_left ((abs_timeChange_sub_le_skorokhodJ1Cost _ _ lam w).trans
        hlam.le) hS.le).trans_eq (mul_div_cancel₀ c hS.ne')
    refine ⟨htd, ?_⟩
    have hγt_lt : (γ t : ℝ) < (R : ℝ) + 1 := by
      have := hc_lt.trans_le (min_le_right ε (1 / 2))
      dsimp only [R]; push_cast; linarith [(abs_le.mp htd).2]
    have hx_γt : x (γ t) = S * g R (lam w) := by
      change xfun (γ t) = S * g R (lam w); rw [hxfun_eq hγt_lt]; dsimp only [unscaleAt, scaleProj]
      have hdiv : (γ t : ℝ) / S = (lam w : ℝ) := by rw [hγt, mul_div_cancel_left₀ _ hS.ne']
      simp only [show (R : ℝ) + 4 = S from rfl, hdiv, Set.projIcc_of_mem zero_le_one (lam w).2,
        Subtype.coe_eta]
    have hu_t : u (φ k) t = S * cutoffRescale R (u (φ k)) w :=
      (mul_cutoffRescale_eq (u (φ k)) (by dsimp only [R]; push_cast; linarith) rfl).symm
    rw [Real.dist_eq, hx_γt, hu_t, ← mul_sub, abs_mul, abs_of_pos hS]
    exact (mul_le_mul_of_nonneg_left ((abs_apply_sub_le_skorokhodJ1Cost _ _ lam w).trans
      hlam.le) hS.le).trans_eq (mul_div_cancel₀ c hS.ne')
  exact ⟨γ, (skorokhodCostAt_le_iff.mpr ⟨timeDistortion_le fun t ht ↦ (hstep t ht).1,
    distSupAt_le fun t ht ↦ (hstep t ht).2⟩).trans_lt (hc_lt.trans_le (min_le_left ε (1 / 2)))⟩

/-- **Billingsley's Arzelà–Ascoli relative compactness theorem on $D([0, \infty), \mathbb{R})$**:
a subset $A \subseteq D([0, \infty), \mathbb{R})$ has compact closure in the Skorokhod $J_1$
topology if and only if (i) for every horizon $T \ge 0$, $\sup_{x \in A} \sup_{t \le T} |x(t)|$ is
bounded above, and (ii) for every $T \ge 0$ and $\varepsilon > 0$, there exists $\delta > 0$ such
that $w'_x(\delta, T) < \varepsilon$ for all $x \in A$. -/
theorem isCompact_closure_iff_supNormAt_and_stepModulusAt {A : Set (SkorokhodSpace ℝ)} :
    IsCompact (closure A) ↔
      (∀ T : ℝ≥0, BddAbove ((supNormAt T) '' A)) ∧
        (∀ T : ℝ≥0, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, stepModulusAt x T δ < ε) := by
  classical
  refine ⟨fun hK ↦ ⟨fun T ↦ ?_, fun T ε hε ↦ ?_⟩, fun ⟨hsup, hmod⟩ ↦ ?_⟩
  · obtain ⟨F, hF_sub⟩ := hK.elim_finite_subcover
      (fun x ↦ interior {y | ∃ γ : TimeChange, skorokhodCostAt x y T γ < 1})
      (fun _ ↦ isOpen_interior) fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr
        ((nhds_hasBasis x).mem_of_mem (i := (T, 1)) zero_lt_one)⟩
    refine ⟨F.fold max 0 fun x ↦ supNormAt (T + 1) x + 1, ?_⟩
    rintro _ ⟨y, hyA, rfl⟩
    rcases mem_iUnion₂.mp (hF_sub (subset_closure hyA)) with ⟨x, hxF, hyV⟩
    rcases interior_subset hyV with ⟨γ, hγ⟩
    have hy_le : supNormAt T y ≤ supNormAt (T + 1) x + 1 := supNormAt_le fun t ht ↦ by
      have htd : |(γ t : ℝ) - (t : ℝ)| < 1 := ((abs_coe_sub_le_timeDistortion γ ht).trans
        (timeDistortion_le_skorokhodCostAt x y T γ)).trans_lt hγ
      have hγt_le : γ t ≤ T + 1 := NNReal.coe_le_coe.mp (by
        rw [NNReal.coe_add, NNReal.coe_one]; linarith [(abs_lt.mp htd).2, NNReal.coe_le_coe.mpr ht])
      have hxy : |x (γ t) - y t| < 1 := by
        simpa [Real.dist_eq] using ((dist_le_distSupAt x y γ ht).trans
          (distSupAt_le_skorokhodCostAt x y T γ)).trans_lt hγ
      have hx_norm : |x (γ t)| ≤ supNormAt (T + 1) x := norm_le_supNormAt hγt_le x
      change |y t| ≤ supNormAt (T + 1) x + 1
      linarith [abs_sub_abs_le_abs_sub (y t) (x (γ t)), abs_sub_comm (y t) (x (γ t))]
    exact hy_le.trans ((Finset.le_fold_max (supNormAt (T + 1) x + 1)).2 (Or.inr ⟨x, hxF, le_rfl⟩))
  · have hloc : ∀ x : SkorokhodSpace ℝ, ∃ (δx : ℝ) (W : Set (SkorokhodSpace ℝ)),
        0 < δx ∧ IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, stepModulusAt y T δx < ε := fun x ↦ by
      rcases exists_pos_lt_of_tendsto_nhdsGT (tendsto_stepModulusAt_nhdsGT_zero x (T + 1))
        (by positivity : 0 < ε / 4) with ⟨δ₀, hδ₀, hmod₀⟩
      rcases exists_partition_of_stepModulusAt_lt hmod₀ with ⟨k, t, ht0, htT, hgap, hosc⟩
      let η : ℝ := min (min (δ₀ / 4) (1 / 2)) (ε / 4)
      have hη : 0 < η := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
      let W : Set (SkorokhodSpace ℝ) :=
        interior {y | ∃ γ : TimeChange, skorokhodCostAt x y (t (Fin.last (k + 1)) + 1) γ < η}
      refine ⟨δ₀ / 2, W, half_pos hδ₀, isOpen_interior, mem_interior_iff_mem_nhds.mpr
        ((nhds_hasBasis x).mem_of_mem (i := (t (Fin.last (k + 1)) + 1, η)) hη), fun y hy ↦ ?_⟩
      rcases interior_subset hy with ⟨γ, hγ⟩
      have hle := stepModulusAt_le_of_skorokhodCostAt_lt (c := ε / 4) (by positivity) hη
        ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_left _ _))
        ht0 htT
        (Fin.strictMono_iff_lt_succ.mpr fun j ↦ by rw [← NNReal.coe_lt_coe]; linarith [hgap j])
        hgap (fun j u v hu1 hu2 hv1 hv2 ↦ (hosc j u v hu1 hu2 hv1 hv2).le) hγ
      linarith [min_le_right (min (δ₀ / 4) (1 / 2)) (ε / 4)]
    choose δx W hδx_pos hW_open hxW hW_mod using hloc
    obtain ⟨F, hF_sub⟩ := hK.elim_finite_subcover W hW_open fun x _ ↦ mem_iUnion.mpr ⟨x, hxW x⟩
    by_cases hF : F.Nonempty
    · refine ⟨F.inf' hF δx, (Finset.lt_inf'_iff hF).mpr fun x _ ↦ hδx_pos x, fun y hyA ↦ ?_⟩
      rcases mem_iUnion₂.mp (hF_sub (subset_closure hyA)) with ⟨x, hxF, hyW⟩
      exact (stepModulusAt_mono_delta y T (Finset.inf'_le δx hxF)).trans_lt (hW_mod x y hyW)
    · refine ⟨1, zero_lt_one, fun y hyA ↦ ?_⟩
      rcases mem_iUnion₂.mp (hF_sub (subset_closure hyA)) with ⟨x, hxF, _⟩
      exact (hF ⟨x, hxF⟩).elim
  · rcases A.eq_empty_or_nonempty with rfl | _
    · simp
    · let instM : MetricSpace (SkorokhodSpace ℝ) :=
        TopologicalSpace.metrizableSpaceMetric (SkorokhodSpace ℝ)
      rw [isCompact_iff_isSeqCompact]; intro v hv
      choose u huA hvu using fun n : ℕ ↦
        Metric.mem_closure_iff.mp (hv n) (1 / ((n : ℝ) + 1)) (by positivity)
      rcases exists_subseq_tendsto_of_mem hsup hmod huA with ⟨x, φ, hφ_mono, hu_tend⟩
      have hv_tend : Tendsto (v ∘ φ) atTop (𝓝 x) := by
        rw [Metric.tendsto_nhds] at hu_tend ⊢; intro ε hε
        have h0 : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
        filter_upwards [hu_tend (ε / 2) (half_pos hε),
          h0.eventually (Iio_mem_nhds (half_pos hε))] with k hk1 hk2
        have hk1' : dist (u (φ k)) x < ε / 2 := hk1
        exact (dist_triangle (v (φ k)) (u (φ k)) x).trans_lt
          ((add_lt_add ((hvu (φ k)).trans hk2) hk1').trans_eq (add_halves ε))
      exact ⟨x, isClosed_closure.mem_of_tendsto hv_tend
        (Filter.Eventually.of_forall fun k ↦ hv (φ k)), φ, hφ_mono, hv_tend⟩

/-- Sequential $\limsup$ relative compactness criterion on `SkorokhodSpace ℝ`. -/
theorem isCompact_closure_range_iff_limsup_stepModulusAt {u : ℕ → SkorokhodSpace ℝ} :
    IsCompact (closure (range u)) ↔
      (∀ T : ℝ≥0, BddAbove (range fun n ↦ supNormAt T (u n))) ∧
        (∀ T : ℝ≥0,
          Tendsto (fun δ ↦ Filter.limsup (fun n ↦ stepModulusAt (u n) T δ) atTop)
            (𝓝[>] 0) (𝓝 0)) := by
  classical
  rw [isCompact_closure_iff_supNormAt_and_stepModulusAt]
  simp_rw [← Set.range_comp]
  refine and_congr_right fun hsup ↦ ⟨fun hmod T ↦ ?_, fun hlim T ε hε ↦ ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    rcases hmod T (ε / 2) (half_pos hε) with ⟨δ₀, hδ₀, hδ₀_lt⟩
    refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_dist ↦ ?_⟩
    have hδ_le : δ ≤ δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (show 0 < δ from hδ_pos)] at hδ_dist; exact hδ_dist.le
    have hall : ∀ n : ℕ, stepModulusAt (u n) T δ ≤ ε / 2 := fun n ↦
      (stepModulusAt_mono_delta (u n) T hδ_le).trans (hδ₀_lt (u n) ⟨n, rfl⟩).le
    have hls_nonneg : 0 ≤ Filter.limsup (fun n ↦ stepModulusAt (u n) T δ) atTop :=
      Filter.le_limsup_of_frequently_le
        (Eventually.frequently (Filter.Eventually.of_forall fun n ↦ stepModulusAt_nonneg (u n) T δ))
        (Filter.isBoundedUnder_of ⟨ε / 2, hall⟩)
    have hls_le : Filter.limsup (fun n ↦ stepModulusAt (u n) T δ) atTop ≤ ε / 2 :=
      Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le atTop
        (Filter.Eventually.of_forall fun n ↦ stepModulusAt_nonneg (u n) T δ))
        (Filter.Eventually.of_forall hall)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hls_nonneg]; exact hls_le.trans_lt (half_lt_self hε)
  · rcases exists_pos_lt_of_tendsto_nhdsGT (hlim T) (half_pos hε) with ⟨δ₁, hδ₁, hls_lt⟩
    rcases hsup (T + Real.toNNReal (max δ₁ 0) + 1) with ⟨C, hC⟩
    have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ stepModulusAt (u n) T δ₁) :=
      Filter.isBoundedUnder_of ⟨2 * max C 0, fun n ↦ by
        have hCn : supNormAt (T + Real.toNNReal (max δ₁ 0) + 1) (u n) ≤ C := hC ⟨n, rfl⟩
        linarith [stepModulusAt_le_two_mul_supNormAt (u n) T δ₁, le_max_left C 0]⟩
    have hev : ∀ᶠ n in atTop, stepModulusAt (u n) T δ₁ < ε := by
      have hev' : ∀ᶠ n in atTop, stepModulusAt (u n) T δ₁ < ε / 2 := by
        by_contra hnot; rw [Filter.not_eventually] at hnot
        exact not_le_of_gt hls_lt
          (Filter.le_limsup_of_frequently_le (hnot.mono fun _ hge ↦ not_lt.mp hge) hbdd)
      exact hev'.mono fun _ h ↦ h.trans (half_lt_self hε)
    rcases hev.exists_forall_of_atTop with ⟨N, hN⟩
    choose δn hδn_pos hδn_lt using fun n : ℕ ↦
      exists_pos_lt_of_tendsto_nhdsGT (tendsto_stepModulusAt_nhdsGT_zero (u n) T) hε
    let F : Finset ℕ := Finset.range N
    by_cases hF : F.Nonempty
    · refine ⟨min δ₁ (F.inf' hF δn),
        lt_min hδ₁ ((Finset.lt_inf'_iff hF).mpr fun n _ ↦ hδn_pos n), ?_⟩
      rintro _ ⟨n, rfl⟩
      by_cases hn : n < N
      · exact (stepModulusAt_mono_delta (u n) T
          ((min_le_right _ _).trans (Finset.inf'_le δn (Finset.mem_range.mpr hn)))).trans_lt
          (hδn_lt n)
      · exact (stepModulusAt_mono_delta (u n) T (min_le_left _ _)).trans_lt (hN n (not_lt.mp hn))
    · refine ⟨δ₁, hδ₁, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hN0 : N = 0 := by
        by_contra h0; exact hF ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero h0)⟩
      exact hN n (hN0 ▸ Nat.zero_le n)

/-- Direct convergent-subsequence extraction on `SkorokhodSpace ℝ` from bounded horizon suprema
and vanishing $\limsup_{n \to \infty} w'_{u_n}(\delta, T)$ as $\delta \downarrow 0$. -/
theorem exists_subseq_tendsto_of_supNormAt_and_limsup_stepModulusAt {u : ℕ → SkorokhodSpace ℝ}
    (hsup : ∀ T : ℝ≥0, BddAbove (range fun n ↦ supNormAt T (u n)))
    (hmod : ∀ T : ℝ≥0,
      Tendsto (fun δ ↦ Filter.limsup (fun n ↦ stepModulusAt (u n) T δ) atTop) (𝓝[>] 0) (𝓝 0)) :
    ∃ (x : SkorokhodSpace ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨x, _, φ, hφ, htend⟩ := (isCompact_closure_range_iff_limsup_stepModulusAt.mpr
    ⟨hsup, hmod⟩).tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  exact ⟨x, φ, hφ, htend⟩

end RelativeCompactness

/-! ### 5. Sharpness Benchmarks -/

section SharpnessBenchmarks

private lemma isCadlag_indicator_Ici {a : ℝ≥0} (ha : 0 < a) :
    IsCadlag (fun t : ℝ≥0 ↦ if a ≤ t then (1 : ℝ) else 0) := by
  have hc : 0 < (a : ℝ) := NNReal.coe_pos.mpr ha
  have heq : (fun t : ℝ≥0 ↦ if a ≤ t then (1 : ℝ) else 0) =
      fun t : ℝ≥0 ↦ (fun k : ℕ ↦ if 1 ≤ k then (1 : ℝ) else 0) ⌊(1 / (a : ℝ)) * (t : ℝ)⌋₊ := by
    ext t
    have hiff : 1 ≤ ⌊(1 / (a : ℝ)) * (t : ℝ)⌋₊ ↔ a ≤ t := by
      rw [Nat.one_le_floor_iff, one_div, inv_mul_eq_div, one_le_div hc, NNReal.coe_le_coe]
    simp only [hiff]
  rw [heq]
  exact isCadlag_floor_mul (fun k : ℕ ↦ if 1 ≤ k then (1 : ℝ) else 0) (by positivity)

/-- **Sharpness of the all-horizons quantifier**: fixing a single horizon $T \in \mathbb{R}_{\ge 0}$
in the supremum-norm and step-modulus conditions does not suffice for relative compactness in
`SkorokhodSpace ℝ` (witnessed by $u_n(t) = n\,\mathbf{1}_{[T + 1, \infty)}(t)$). -/
theorem exists_not_isCompact_closure_of_single_horizon (T : ℝ≥0) :
    ∃ u : ℕ → SkorokhodSpace ℝ,
      BddAbove (range fun n ↦ supNormAt T (u n)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, stepModulusAt (u n) T δ < ε) ∧
      ¬ IsCompact (closure (range u)) := by
  let ind : SkorokhodSpace ℝ :=
    ⟨fun t ↦ if T + 1 ≤ t then 1 else 0, isCadlag_indicator_Ici (lt_of_le_of_lt zero_le
      (lt_add_of_pos_right T zero_lt_one))⟩
  let u : ℕ → SkorokhodSpace ℝ := fun n ↦ (n : ℝ) • ind
  refine ⟨u, ⟨0, ?_⟩, fun ε hε ↦ ⟨1 / 2, by norm_num, fun n ↦ ?_⟩, fun hcomp ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine supNormAt_le fun t ht ↦ ?_
    simp [u, ind, not_le.mpr (ht.trans_lt (lt_add_of_pos_right T zero_lt_one))]
  · refine (stepModulusAt_le_of_partition le_rfl (k := 0) (t := ![0, T + 1]) rfl
      (lt_add_of_pos_right T zero_lt_one)
      (fun j ↦ by
        fin_cases j; change (1 / 2 : ℝ) < ((T + 1 : ℝ≥0) : ℝ) - 0
        push_cast; linarith [NNReal.coe_nonneg T])
      (fun j v₁ v₂ _ hv₁ _ hv₂ ↦ by
        fin_cases j
        simp [u, ind, not_le.mpr (by simpa using hv₁ : v₁ < T + 1),
          not_le.mpr (by simpa using hv₂ : v₂ < T + 1)])).trans_lt hε
  · rcases (isCompact_closure_iff_supNormAt_and_stepModulusAt.mp hcomp).1 (T + 1) with ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hle : (n : ℝ) ≤ supNormAt (T + 1) (u n) := by
      have hval : ‖u n (T + 1)‖ = (n : ℝ) := by simp [u, ind]
      exact hval ▸ norm_le_supNormAt le_rfl (u n)
    linarith [hC ⟨u n, ⟨n, rfl⟩, rfl⟩]

/-- **Sharpness of the overshooting right endpoint $T < t_{k+1}$ in `stepModulusAt`**: the
sequence $u_n = \mathbf{1}_{[1 - (n+2)^{-1}, \infty)}$ converges in `SkorokhodSpace ℝ` to
$x = \mathbf{1}_{[1, \infty)}$ (hence has compact closure), yet for every $\delta \in (0, 1)$,
eventually in $n$ every $\delta$-sparse grid forced to terminate rigidly at $T = 1$ has
oscillation equal to $1$ on its final subinterval $[t_k, 1)$. -/
theorem exists_convergent_seq_rigid_endpoint_osc_eq_one :
    ∃ (u : ℕ → SkorokhodSpace ℝ) (x : SkorokhodSpace ℝ),
      Tendsto u atTop (𝓝 x) ∧ IsCompact (closure (range u)) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n in atTop,
        ∀ (k : ℕ) (t : Fin (k + 2) → ℝ≥0),
          t 0 = 0 → t (Fin.last (k + 1)) = 1 →
          (∀ j : Fin (k + 1), δ ≤ (t j.succ : ℝ) - (t j.castSucc : ℝ)) →
          ∃ v₁ v₂ : ℝ≥0,
            t (Fin.last k).castSucc ≤ v₁ ∧ v₁ < 1 ∧
            t (Fin.last k).castSucc ≤ v₂ ∧ v₂ < 1 ∧
            |u n v₁ - u n v₂| = 1 := by
  let x : SkorokhodSpace ℝ := ⟨fun t ↦ if (1 : ℝ≥0) ≤ t then 1 else 0, isCadlag_indicator_Ici_one⟩
  let a : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1) / ((n : ℝ≥0) + 2)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos (by positivity) (by positivity)
  have ha_coe : ∀ n : ℕ, (a n : ℝ) = 1 - 1 / ((n : ℝ) + 2) := fun n ↦ by
    dsimp only [a]; push_cast; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
  have ha_lt1 : ∀ n : ℕ, a n < 1 := fun n ↦ NNReal.coe_lt_coe.mp (by
    rw [ha_coe, NNReal.coe_one]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
  let u : ℕ → SkorokhodSpace ℝ := fun n ↦ ⟨fun t ↦ if a n ≤ t then 1 else 0,
    isCadlag_indicator_Ici (ha_pos n)⟩
  have htend : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_iff_forall_skorokhodCostAt]; intro T ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : 0 < (T : ℝ) + 1))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn_lt : ((T : ℝ) + 1) * (1 / ((n : ℝ) + 1)) < ε :=
      (mul_lt_mul_of_pos_left ((one_div_le_one_div_of_le (by positivity)
        (by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn])).trans_lt hN)
        (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity))
    let γ : TimeChange := StrictMono.orderIsoOfRightInverse
      (fun t : ℝ≥0 ↦ (a n)⁻¹ * t) (fun _ _ h ↦ mul_lt_mul_of_pos_left h (inv_pos.mpr (ha_pos n)))
      (fun s : ℝ≥0 ↦ a n * s) (fun s ↦ inv_mul_cancel_left₀ (ha_pos n).ne' s)
    refine ⟨γ, (skorokhodCostAt_le_iff.mpr
      ⟨timeDistortion_le (c := ((T : ℝ) + 1) * (1 / ((n : ℝ) + 1))) fun t ht ↦ ?_,
        distSupAt_le fun t _ ↦ ?_⟩).trans_lt hn_lt⟩
    · have hγt : (γ t : ℝ) = (a n : ℝ)⁻¹ * (t : ℝ) := NNReal.coe_mul _ _
      have hinv : (a n : ℝ)⁻¹ - 1 = 1 / ((n : ℝ) + 1) := by
        dsimp only [a]; push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [hγt, show (a n : ℝ)⁻¹ * (t : ℝ) - (t : ℝ) = (t : ℝ) * ((a n : ℝ)⁻¹ - 1) by ring,
        hinv, abs_mul, abs_of_nonneg (NNReal.coe_nonneg t), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith [NNReal.coe_le_coe.mpr ht]) (by positivity)
    · have hiff : (1 : ℝ≥0) ≤ γ t ↔ a n ≤ t := by
        rw [show (1 : ℝ≥0) = γ (a n) from (inv_mul_cancel₀ (ha_pos n).ne').symm, γ.le_iff_le]
      have heq_val : x (γ t) = u n t := by
        dsimp only [x, u, coe_mk]; by_cases h : a n ≤ t <;> simp [h, hiff]
      rw [heq_val, dist_self]; positivity
  have hcomp : IsCompact (closure (range u)) :=
    (htend.isCompact_insert_range).of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert x (range u)) (htend.isCompact_insert_range).isClosed)
  refine ⟨u, x, htend, hcomp, fun δ hδ0 _ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ0
  filter_upwards [eventually_ge_atTop N] with n hn k t _ ht1 hgap
  have hlt_δ : 1 / ((n : ℝ) + 2) < δ := (one_div_le_one_div_of_le (by positivity)
    (by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn])).trans_lt hN
  have hlast_gap := hgap (Fin.last k); rw [Fin.succ_last, ht1, NNReal.coe_one] at hlast_gap
  have ht_lt_a : t (Fin.last k).castSucc < a n := NNReal.coe_lt_coe.mp (by rw [ha_coe]; linarith)
  refine ⟨a n, t (Fin.last k).castSucc, ht_lt_a.le, ha_lt1 n, le_rfl,
    ht_lt_a.trans (ha_lt1 n), ?_⟩
  simp [u, not_le.mpr ht_lt_a]

end SharpnessBenchmarks

end ProbabilityTheory.SkorokhodSpace
