module

public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Single Joint Chance Constraints, Bilevel Equivalence, ALSO-X, and CVaR Dominance

Reusable infrastructure for single Joint Chance Constraints (JCCs), Individual Chance Constraints
(ICCs), Distributionally Robust JCCs (DRJCCs), Jiang–Xie (2022) bilevel equivalence (sample-based
and measure-theoretic), Original ALSO-X relaxation and bisection, and sample CVaR with Jensen
infeasibility certificates and ALSO-X dominance.

## Main declarations

`ChanceConstrained.JointSatisfied`, `ChanceConstrained.jointSatisfiedEvent`,
`ChanceConstrained.IsMeasureJCCFeasible`, `ChanceConstrained.IsMeasureSJCCLevelFeasible`,
`ChanceConstrained.IsDRJCCFeasible`, `ChanceConstrained.sampleJCCRate`,
`ChanceConstrained.sampleJCCViolationRate`, `ChanceConstrained.IsSampleJCCFeasible`,
`ChanceConstrained.IsSampleSJCCLevelFeasible`, `ChanceConstrained.IsBilevelLowerFeasible`,
`ChanceConstrained.bilevelObj`, `ChanceConstrained.zeroSlackRate`, `ChanceConstrained.tightSlack`,
`ChanceConstrained.tightActivation`, `ChanceConstrained.IsMeasureBilevelLowerFeasible`,
`ChanceConstrained.measureBilevelObj`, `ChanceConstrained.IsALSOXLowerFeasible`,
`ChanceConstrained.alsoxLowerFeasibleSet`, `ChanceConstrained.alsoxObj`,
`ChanceConstrained.IsALSOXLowerOptimal`, `ChanceConstrained.IsALSOXFeasible`,
`ChanceConstrained.alsoxBisectStep`, `ChanceConstrained.alsoxBisectIter`,
`ChanceConstrained.alsoxBisectMid`, `ChanceConstrained.IsSampleCVaRFeasible`,
`ChanceConstrained.IsStrictSampleCVaRFeasible`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ChanceConstrained

/-! ### Pointwise joint satisfaction, measure-theoretic JCC, and sample-based JCC -/

section JCCDefs
variable {X Ξ : Type*} {m : ℕ}

/-- Pointwise joint satisfaction of `g j x ξ ≤ 0` for all `j : Fin m`. -/
def JointSatisfied (g : Fin m → X → Ξ → ℝ) (x : X) (ξ : Ξ) : Prop := ∀ j : Fin m, g j x ξ ≤ 0

theorem jointSatisfied_def (g : Fin m → X → Ξ → ℝ) (x : X) (ξ : Ξ) :
    JointSatisfied g x ξ ↔ ∀ j : Fin m, g j x ξ ≤ 0 := Iff.rfl

@[simp, grind =] theorem jointSatisfied_iff {g : Fin m → X → Ξ → ℝ} {x : X} {ξ : Ξ} :
    JointSatisfied g x ξ ↔ ∀ j : Fin m, g j x ξ ≤ 0 := Iff.rfl

/-- Reduction of `JointSatisfied` for `m = 1` to `g 0 x ξ ≤ 0`. -/
theorem jointSatisfied_fin_one_iff (g : Fin 1 → X → Ξ → ℝ) (x : X) (ξ : Ξ) :
    JointSatisfied g x ξ ↔ g 0 x ξ ≤ 0 := ⟨fun h ↦ h 0, fun h j ↦ Fin.fin_one_eq_zero j ▸ h⟩

/-- The set of realizations `ξ : Ξ` jointly satisfying `g j x ξ ≤ 0`. -/
def jointSatisfiedEvent (g : Fin m → X → Ξ → ℝ) (x : X) : Set Ξ := {ξ | JointSatisfied g x ξ}

theorem jointSatisfiedEvent_def (g : Fin m → X → Ξ → ℝ) (x : X) :
    jointSatisfiedEvent g x = {ξ | JointSatisfied g x ξ} := rfl

@[simp, grind =] theorem mem_jointSatisfiedEvent_iff {g : Fin m → X → Ξ → ℝ} {x : X} {ξ : Ξ} :
    ξ ∈ jointSatisfiedEvent g x ↔ JointSatisfied g x ξ := Iff.rfl

/-- `jointSatisfiedEvent g x` as the finite intersection of single-constraint events. -/
theorem jointSatisfiedEvent_eq_iInter (g : Fin m → X → Ξ → ℝ) (x : X) :
    jointSatisfiedEvent g x = ⋂ j : Fin m, {ξ | g j x ξ ≤ 0} := by ext ξ; simp

/-- Measurability of `jointSatisfiedEvent g x` when each constraint `g j x` is measurable. -/
theorem measurableSet_jointSatisfiedEvent [MeasurableSpace Ξ] (g : Fin m → X → Ξ → ℝ) (x : X)
    (hg : ∀ j, Measurable fun ξ ↦ g j x ξ) : MeasurableSet (jointSatisfiedEvent g x) := by
  rw [jointSatisfiedEvent_eq_iInter]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (hg j) measurable_const
end JCCDefs

section MeasureJCC
variable {X Ξ : Type*} [MeasurableSpace Ξ] {m : ℕ}

section Explicit
variable (P : Measure Ξ) (Pset : Set (Measure Ξ)) (Xset : Set X) (obj : X → ℝ)
variable (g : Fin m → X → Ξ → ℝ) (ε f : ℝ) (x : X)

/-- Measure-theoretic single JCC feasibility: `1 - ε ≤ P.real (jointSatisfiedEvent g x)`. -/
def IsMeasureJCCFeasible : Prop := 1 - ε ≤ P.real (jointSatisfiedEvent g x)

theorem isMeasureJCCFeasible_def :
    IsMeasureJCCFeasible P g ε x ↔ 1 - ε ≤ P.real (jointSatisfiedEvent g x) := Iff.rfl

/-- Measure-theoretic SJCC feasibility at objective level `f`. -/
def IsMeasureSJCCLevelFeasible : Prop := x ∈ Xset ∧ obj x ≤ f ∧ IsMeasureJCCFeasible P g ε x

theorem isMeasureSJCCLevelFeasible_def :
    IsMeasureSJCCLevelFeasible P Xset obj g ε f x ↔
      x ∈ Xset ∧ obj x ≤ f ∧ IsMeasureJCCFeasible P g ε x := Iff.rfl

/-- Distributionally robust JCC feasibility: `IsMeasureJCCFeasible P g ε x` for all `P ∈ Pset`. -/
def IsDRJCCFeasible : Prop := ∀ P ∈ Pset, IsMeasureJCCFeasible P g ε x

theorem isDRJCCFeasible_def :
    IsDRJCCFeasible Pset g ε x ↔ ∀ P ∈ Pset, IsMeasureJCCFeasible P g ε x := Iff.rfl
end Explicit

section Implicit
variable {P : Measure Ξ} {Xset : Set X} {obj : X → ℝ} {g : Fin m → X → Ξ → ℝ}
variable {Pset Pset₁ Pset₂ : Set (Measure Ξ)} {ε ε₁ ε₂ f f₁ f₂ : ℝ} {x : X}

@[simp, grind =] theorem isMeasureJCCFeasible_iff :
    IsMeasureJCCFeasible P g ε x ↔ 1 - ε ≤ P.real (jointSatisfiedEvent g x) := Iff.rfl

/-- `Fin 1` ICC reduction of `IsMeasureJCCFeasible`. -/
theorem isMeasureJCCFeasible_fin_one_iff (P : Measure Ξ) (g : Fin 1 → X → Ξ → ℝ) (ε : ℝ) (x : X) :
    IsMeasureJCCFeasible P g ε x ↔ 1 - ε ≤ P.real {ξ | g 0 x ξ ≤ 0} := by
  have heq : jointSatisfiedEvent g x = {ξ | g 0 x ξ ≤ 0} := by ext ξ; simp
  simp only [isMeasureJCCFeasible_iff, heq]

/-- A measure-theoretic JCC implies every individual chance constraint when `P` is finite. -/
theorem isMeasureJCCFeasible_implies_icc [IsFiniteMeasure P] (h : IsMeasureJCCFeasible P g ε x)
    (j : Fin m) : 1 - ε ≤ P.real {ξ | g j x ξ ≤ 0} := h.trans (measureReal_mono fun _ hξ ↦ hξ j)

/-- Monotonicity of `IsMeasureJCCFeasible` in the risk budget `ε`. -/
theorem IsMeasureJCCFeasible.mono (h : IsMeasureJCCFeasible P g ε₁ x) (hε : ε₁ ≤ ε₂) :
    IsMeasureJCCFeasible P g ε₂ x := (sub_le_sub_left hε 1).trans h

@[simp, grind =] theorem isMeasureSJCCLevelFeasible_iff :
    IsMeasureSJCCLevelFeasible P Xset obj g ε f x ↔
      x ∈ Xset ∧ obj x ≤ f ∧ IsMeasureJCCFeasible P g ε x := Iff.rfl

/-- Monotonicity of `IsMeasureSJCCLevelFeasible` in the risk budget `ε`. -/
theorem IsMeasureSJCCLevelFeasible.mono_eps (h : IsMeasureSJCCLevelFeasible P Xset obj g ε₁ f x)
    (hε : ε₁ ≤ ε₂) : IsMeasureSJCCLevelFeasible P Xset obj g ε₂ f x := ⟨h.1, h.2.1, h.2.2.mono hε⟩

/-- Monotonicity of `IsMeasureSJCCLevelFeasible` in the objective upper bound `f`. -/
theorem IsMeasureSJCCLevelFeasible.mono_level (h : IsMeasureSJCCLevelFeasible P Xset obj g ε f₁ x)
    (hf : f₁ ≤ f₂) : IsMeasureSJCCLevelFeasible P Xset obj g ε f₂ x := ⟨h.1, h.2.1.trans hf, h.2.2⟩

@[simp, grind =] theorem isDRJCCFeasible_iff :
    IsDRJCCFeasible Pset g ε x ↔ ∀ P ∈ Pset, IsMeasureJCCFeasible P g ε x := Iff.rfl

/-- Instantiates `IsDRJCCFeasible` at any measure `P ∈ Pset`. -/
theorem IsDRJCCFeasible.isMeasureJCCFeasible (h : IsDRJCCFeasible Pset g ε x) (hP : P ∈ Pset) :
    IsMeasureJCCFeasible P g ε x := h P hP

/-- Monotonicity of `IsDRJCCFeasible` in the risk budget `ε`. -/
theorem IsDRJCCFeasible.mono_eps (h : IsDRJCCFeasible Pset g ε₁ x) (hε : ε₁ ≤ ε₂) :
    IsDRJCCFeasible Pset g ε₂ x := fun P hP ↦ (h P hP).mono hε

/-- Antitonicity of `IsDRJCCFeasible` in the ambiguity set `Pset`. -/
theorem IsDRJCCFeasible.antitone_set (h : IsDRJCCFeasible Pset₂ g ε x) (hsub : Pset₁ ⊆ Pset₂) :
    IsDRJCCFeasible Pset₁ g ε x := fun P hP ↦ h P (hsub hP)
end Implicit
end MeasureJCC

section SampleJCC
variable {X Ξ : Type*} {m n : ℕ}

private lemma inv_mul_sum_nonneg (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, p i :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hp i)

private lemma inv_mul_sum_le_one (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, p i ≤ 1) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, p i ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ hp i).trans_eq (by simp))
      (inv_nonneg.mpr hn'.le)).trans_eq (inv_mul_cancel₀ hn'.ne')

section Rates
variable (g : Fin m → X → Ξ → ℝ) (x : X) (ξ : Fin n → Ξ)

/-- Empirical joint-constraint satisfaction rate (`0` when `n = 0`). -/
noncomputable def sampleJCCRate : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ξ i)

theorem sampleJCCRate_def : sampleJCCRate g x ξ =
    (n : ℝ)⁻¹ * ∑ i : Fin n, (jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ξ i) := rfl

@[simp, grind =] theorem sampleJCCRate_zero (ξ : Fin 0 → Ξ) : sampleJCCRate g x ξ = 0 := by
  simp [sampleJCCRate_def]

/-- Nonnegativity of `sampleJCCRate`. -/
theorem sampleJCCRate_nonneg : 0 ≤ sampleJCCRate g x ξ :=
  inv_mul_sum_nonneg n _ fun i ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (ξ i)

/-- Upper bound `sampleJCCRate ≤ 1`. -/
theorem sampleJCCRate_le_one : sampleJCCRate g x ξ ≤ 1 :=
  inv_mul_sum_le_one n _ fun i ↦ by by_cases h : ξ i ∈ jointSatisfiedEvent g x <;> simp [h]

/-- Empirical joint-constraint violation rate (`0` when `n = 0`). -/
noncomputable def sampleJCCViolationRate : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) (ξ i)

theorem sampleJCCViolationRate_def : sampleJCCViolationRate g x ξ =
    (n : ℝ)⁻¹ * ∑ i : Fin n, (jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) (ξ i) := rfl

@[simp, grind =] theorem sampleJCCViolationRate_zero (ξ : Fin 0 → Ξ) :
    sampleJCCViolationRate g x ξ = 0 := by simp [sampleJCCViolationRate_def]

/-- Nonnegativity of `sampleJCCViolationRate`. -/
theorem sampleJCCViolationRate_nonneg : 0 ≤ sampleJCCViolationRate g x ξ :=
  inv_mul_sum_nonneg n _ fun i ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (ξ i)

/-- Upper bound `sampleJCCViolationRate ≤ 1`. -/
theorem sampleJCCViolationRate_le_one : sampleJCCViolationRate g x ξ ≤ 1 :=
  inv_mul_sum_le_one n _ fun i ↦ by by_cases h : ξ i ∈ jointSatisfiedEvent g x <;> simp [h]

/-- Complementarity identity `sampleJCCRate + sampleJCCViolationRate = 1` for `0 < n`. -/
theorem sampleJCCRate_add_sampleJCCViolationRate (hn : 0 < n) :
    sampleJCCRate g x ξ + sampleJCCViolationRate g x ξ = 1 := by
  rw [sampleJCCRate_def, sampleJCCViolationRate_def, ← mul_add, ← Finset.sum_add_distrib]
  have hsum : ∑ i : Fin n, ((jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ξ i) +
      (jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) (ξ i)) = ∑ _i : Fin n, (1 : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases h : ξ i ∈ jointSatisfiedEvent g x <;> simp [h]
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Bridge connecting `sampleJCCRate` to `TauCeti.Probability.empiricalFiniteMeasure` (`∀ n`). -/
theorem empiricalFiniteMeasure_real_jointSatisfiedEvent_eq_sampleJCCRate [MeasurableSpace Ξ]
    (hm : MeasurableSet (jointSatisfiedEvent g x)) :
    (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ).real (jointSatisfiedEvent g x) =
      sampleJCCRate g x ξ := by
  rw [Measure.real, TauCeti.Probability.empiricalFiniteMeasure_apply hm, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, sampleJCCRate_def,
    ENNReal.toReal_sum fun i _ ↦ by
      by_cases hmem : ξ i ∈ jointSatisfiedEvent g x <;> simp [hmem]]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by
    by_cases hmem : ξ i ∈ jointSatisfiedEvent g x <;> simp [hmem])
end Rates

section Feas
variable (Xset : Set X) (obj : X → ℝ) (g : Fin m → X → Ξ → ℝ) (ξ : Fin n → Ξ) (ε f : ℝ) (x : X)
/-- Sample-based single JCC feasibility: `1 - ε ≤ sampleJCCRate g x ξ`. -/
def IsSampleJCCFeasible : Prop := 1 - ε ≤ sampleJCCRate g x ξ

theorem isSampleJCCFeasible_def : IsSampleJCCFeasible g ξ ε x ↔ 1 - ε ≤ sampleJCCRate g x ξ :=
  Iff.rfl

/-- Sample-based SJCC feasibility at objective level `f`. -/
def IsSampleSJCCLevelFeasible : Prop := x ∈ Xset ∧ obj x ≤ f ∧ IsSampleJCCFeasible g ξ ε x

theorem isSampleSJCCLevelFeasible_def : IsSampleSJCCLevelFeasible Xset obj g ξ ε f x ↔
    x ∈ Xset ∧ obj x ≤ f ∧ IsSampleJCCFeasible g ξ ε x := Iff.rfl
end Feas

section FeasProps
variable {Xset : Set X} {obj : X → ℝ} {g : Fin m → X → Ξ → ℝ} {ξ : Fin n → Ξ}
variable {ε ε₁ ε₂ f f₁ f₂ : ℝ} {x : X}

@[simp, grind =] theorem isSampleJCCFeasible_iff :
    IsSampleJCCFeasible g ξ ε x ↔ 1 - ε ≤ sampleJCCRate g x ξ := Iff.rfl

/-- `Fin 1` ICC reduction of `IsSampleJCCFeasible`. -/
theorem isSampleJCCFeasible_fin_one_iff (g : Fin 1 → X → Ξ → ℝ) (ξ : Fin n → Ξ) (ε : ℝ) (x : X) :
    IsSampleJCCFeasible g ξ ε x ↔
      1 - ε ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, if g 0 x (ξ i) ≤ 0 then (1 : ℝ) else 0 := by
  simp only [isSampleJCCFeasible_iff, sampleJCCRate_def]
  rw [show ∑ i : Fin n, (jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ξ i) =
      ∑ i : Fin n, if g 0 x (ξ i) ≤ 0 then (1 : ℝ) else 0 from
    Finset.sum_congr rfl fun i _ ↦ by by_cases h : g 0 x (ξ i) ≤ 0 <;> simp [h]]

/-- Sample-based JCC feasibility implies every sample-based individual chance constraint. -/
theorem isSampleJCCFeasible_implies_icc (h : IsSampleJCCFeasible g ξ ε x) (j : Fin m) :
    1 - ε ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, if g j x (ξ i) ≤ 0 then (1 : ℝ) else 0 := by
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n)))
  by_cases hs : JointSatisfied g x (ξ i)
  · simp [Set.indicator_of_mem (mem_jointSatisfiedEvent_iff.mpr hs), hs j]
  · rw [Set.indicator_of_notMem (mem_jointSatisfiedEvent_iff.not.mpr hs)]
    split_ifs <;> norm_num

/-- For `0 < n`, sample JCC feasibility is equivalent to `sampleJCCViolationRate g x ξ ≤ ε`. -/
theorem isSampleJCCFeasible_iff_violationRate_le (hn : 0 < n) (g : Fin m → X → Ξ → ℝ)
    (ξ : Fin n → Ξ) (ε : ℝ) (x : X) :
    IsSampleJCCFeasible g ξ ε x ↔ sampleJCCViolationRate g x ξ ≤ ε := by
  have hsum := sampleJCCRate_add_sampleJCCViolationRate g x ξ hn
  rw [isSampleJCCFeasible_iff]; constructor <;> intro h <;> linarith

/-- Monotonicity of `IsSampleJCCFeasible` in the risk budget `ε`. -/
theorem IsSampleJCCFeasible.mono (h : IsSampleJCCFeasible g ξ ε₁ x) (hε : ε₁ ≤ ε₂) :
    IsSampleJCCFeasible g ξ ε₂ x := (sub_le_sub_left hε 1).trans h

@[simp, grind =] theorem isSampleSJCCLevelFeasible_iff :
    IsSampleSJCCLevelFeasible Xset obj g ξ ε f x ↔
      x ∈ Xset ∧ obj x ≤ f ∧ IsSampleJCCFeasible g ξ ε x := Iff.rfl

/-- Monotonicity of `IsSampleSJCCLevelFeasible` in the risk budget `ε`. -/
theorem IsSampleSJCCLevelFeasible.mono_eps (h : IsSampleSJCCLevelFeasible Xset obj g ξ ε₁ f x)
    (hε : ε₁ ≤ ε₂) : IsSampleSJCCLevelFeasible Xset obj g ξ ε₂ f x := ⟨h.1, h.2.1, h.2.2.mono hε⟩

/-- Monotonicity of `IsSampleSJCCLevelFeasible` in the objective upper bound `f`. -/
theorem IsSampleSJCCLevelFeasible.mono_level (h : IsSampleSJCCLevelFeasible Xset obj g ξ ε f₁ x)
    (hf : f₁ ≤ f₂) : IsSampleSJCCLevelFeasible Xset obj g ξ ε f₂ x := ⟨h.1, h.2.1.trans hf, h.2.2⟩
end FeasProps
end SampleJCC

/-! ### Sample-based and measure-theoretic bilevel equivalence (Jiang–Xie 2022) -/

section SampleBilevel
variable {X Ξ : Type*} {m n : ℕ}

/-- Complementarity bound: if `z ≤ 1` and `z * s = 0`, then `z ≤ 1_{s = 0}`. -/
theorem le_indicator_zero_of_mul_eq_zero {z s : ℝ} (hz : z ≤ 1) (h : z * s = 0) :
    z ≤ if s = 0 then (1 : ℝ) else 0 := by
  by_cases hs : s = 0
  · simp [hs, hz]
  · simp [hs, (mul_eq_zero.mp h).resolve_right hs]

section Defs
variable (Xset : Set X) (obj : X → ℝ) (g : Fin m → X → Ξ → ℝ) (ξ : Fin n → Ξ)
variable (ε f : ℝ) (x : X) (s z : Fin n → ℝ)

/-- Lower-level feasibility predicate for the sample-based Jiang–Xie bilevel reformulation. -/
def IsBilevelLowerFeasible : Prop :=
  x ∈ Xset ∧ obj x ≤ f ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
    1 - ε ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, z i ∧ ∀ i j, g j x (ξ i) ≤ s i

theorem isBilevelLowerFeasible_def : IsBilevelLowerFeasible Xset obj g ξ ε f x s z ↔
    x ∈ Xset ∧ obj x ≤ f ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      1 - ε ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, z i ∧ ∀ i j, g j x (ξ i) ≤ s i := Iff.rfl

/-- Lower-level bilevel objective `(n : ℝ)⁻¹ * ∑ i, z i * s i`. -/
noncomputable def bilevelObj : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, z i * s i

theorem bilevelObj_def : bilevelObj s z = (n : ℝ)⁻¹ * ∑ i : Fin n, z i * s i := rfl

@[simp, grind =] theorem bilevelObj_zero (s z : Fin 0 → ℝ) : bilevelObj s z = 0 := by
  simp [bilevelObj_def]

/-- Empirical fraction of samples with zero slack `s i = 0`. -/
noncomputable def zeroSlackRate : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, if s i = 0 then (1 : ℝ) else 0

theorem zeroSlackRate_def :
    zeroSlackRate s = (n : ℝ)⁻¹ * ∑ i : Fin n, if s i = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =] theorem zeroSlackRate_zero (s : Fin 0 → ℝ) : zeroSlackRate s = 0 := by
  simp [zeroSlackRate_def]

/-- Nonnegativity of `zeroSlackRate`. -/
theorem zeroSlackRate_nonneg : 0 ≤ zeroSlackRate s :=
  inv_mul_sum_nonneg n _ fun _ ↦ by split_ifs <;> norm_num

/-- Upper bound `zeroSlackRate ≤ 1`. -/
theorem zeroSlackRate_le_one : zeroSlackRate s ≤ 1 :=
  inv_mul_sum_le_one n _ fun _ ↦ by split_ifs <;> norm_num
end Defs

@[simp, grind =] theorem isBilevelLowerFeasible_iff {Xset : Set X} {obj : X → ℝ}
    {g : Fin m → X → Ξ → ℝ} {ξ : Fin n → Ξ} {ε f : ℝ} {x : X} {s z : Fin n → ℝ} :
    IsBilevelLowerFeasible Xset obj g ξ ε f x s z ↔
      x ∈ Xset ∧ obj x ≤ f ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
        1 - ε ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, z i ∧ ∀ i j, g j x (ξ i) ≤ s i := Iff.rfl

section Tight
variable (g : Fin m → X → Ξ → ℝ) (x : X) (ξ : Fin n → Ξ)

/-- Sample-indexed tight slack `i ↦ max(0, max_j g j x (ξ i))` via `Finset.univ.sup`. -/
noncomputable def tightSlack (i : Fin n) : ℝ :=
  ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i)).toNNReal : ℝ≥0) : ℝ)

theorem tightSlack_def : tightSlack g x ξ =
    fun i ↦ ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i)).toNNReal : ℝ≥0) : ℝ) := rfl

@[simp, grind =] theorem tightSlack_apply (i : Fin n) : tightSlack g x ξ i =
    ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i)).toNNReal : ℝ≥0) : ℝ) := rfl

/-- Nonnegativity of `tightSlack`. -/
theorem tightSlack_nonneg (i : Fin n) : 0 ≤ tightSlack g x ξ i := NNReal.coe_nonneg _

/-- Each constraint value `g j x (ξ i)` is bounded above by `tightSlack g x ξ i`. -/
theorem le_tightSlack (i : Fin n) (j : Fin m) : g j x (ξ i) ≤ tightSlack g x ξ i :=
  (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun k : Fin m ↦ (g k x (ξ i)).toNNReal) (Finset.mem_univ j)))

/-- Characterization of upper bounds on `tightSlack g x ξ i`. -/
theorem tightSlack_le_iff (i : Fin n) (r : ℝ) :
    tightSlack g x ξ i ≤ r ↔ 0 ≤ r ∧ ∀ j : Fin m, g j x (ξ i) ≤ r :=
  ⟨fun hr ↦ ⟨(tightSlack_nonneg g x ξ i).trans hr, fun j ↦ (le_tightSlack g x ξ i j).trans hr⟩,
    fun ⟨hr0, hj⟩ ↦ (NNReal.coe_le_coe.mpr
      (Finset.sup_le fun j _ ↦ Real.toNNReal_mono (hj j))).trans_eq (Real.coe_toNNReal r hr0)⟩

/-- `tightSlack g x ξ i = 0` iff sample `i` jointly satisfies all constraints. -/
theorem tightSlack_eq_zero_iff_jointSatisfied (i : Fin n) :
    tightSlack g x ξ i = 0 ↔ JointSatisfied g x (ξ i) :=
  ⟨fun h ↦ ((tightSlack_le_iff g x ξ i 0).mp h.le).2, fun h ↦
    le_antisymm ((tightSlack_le_iff g x ξ i 0).mpr ⟨le_rfl, h⟩) (tightSlack_nonneg g x ξ i)⟩

@[simp] theorem zeroSlackRate_tightSlack :
    zeroSlackRate (tightSlack g x ξ) = sampleJCCRate g x ξ := by
  rw [zeroSlackRate_def, sampleJCCRate_def]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  split_ifs with hs
  · rw [Set.indicator_of_mem (mem_jointSatisfiedEvent_iff.mpr
      ((tightSlack_eq_zero_iff_jointSatisfied g x ξ i).mp hs)), Pi.one_apply]
  · rw [Set.indicator_of_notMem (mem_jointSatisfiedEvent_iff.not.mpr
      ((tightSlack_eq_zero_iff_jointSatisfied g x ξ i).not.mp hs))]

/-- Canonical binary activation vector `1_{JointSatisfied g x (ξ i)}`. -/
noncomputable def tightActivation (i : Fin n) : ℝ :=
  (jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ξ i)

theorem tightActivation_def : tightActivation g x ξ =
    fun i ↦ (jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ξ i) := rfl

@[simp, grind =] theorem tightActivation_apply (i : Fin n) :
    tightActivation g x ξ i = (jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) (ξ i) := rfl

/-- Nonnegativity of `tightActivation`. -/
theorem tightActivation_nonneg (i : Fin n) : 0 ≤ tightActivation g x ξ i :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (ξ i)

/-- Upper bound `tightActivation ≤ 1`. -/
theorem tightActivation_le_one (i : Fin n) : tightActivation g x ξ i ≤ 1 := by
  by_cases h : ξ i ∈ jointSatisfiedEvent g x <;> simp [h]

/-- Sample average of `tightActivation` equals `sampleJCCRate`. -/
theorem sum_tightActivation_div :
    (∑ i : Fin n, tightActivation g x ξ i) / (n : ℝ) = sampleJCCRate g x ξ := by
  rw [div_eq_inv_mul, sampleJCCRate_def]; simp only [tightActivation_apply]

@[simp] theorem bilevelObj_tightSlack_tightActivation :
    bilevelObj (tightSlack g x ξ) (tightActivation g x ξ) = 0 := by
  rw [bilevelObj_def]
  have hterm : ∀ i : Fin n, tightActivation g x ξ i * tightSlack g x ξ i = 0 := fun i ↦ by
    by_cases h : JointSatisfied g x (ξ i)
    · rw [(tightSlack_eq_zero_iff_jointSatisfied g x ξ i).mpr h, mul_zero]
    · rw [tightActivation_apply, Set.indicator_of_notMem (mem_jointSatisfiedEvent_iff.not.mpr h),
        zero_mul]
  simp only [hterm, Finset.sum_const_zero, mul_zero]
end Tight

section Equivalence
variable {Xset : Set X} {obj : X → ℝ} {g : Fin m → X → Ξ → ℝ} {ξ : Fin n → Ξ} {ε f : ℝ} {x : X}
variable {s z : Fin n → ℝ}

/-- Nonnegativity of `bilevelObj` for nonnegative `s` and `z`. -/
theorem bilevelObj_nonneg (hs : ∀ i, 0 ≤ s i) (hz : ∀ i, 0 ≤ z i) : 0 ≤ bilevelObj s z :=
  inv_mul_sum_nonneg n _ fun i ↦ mul_nonneg (hz i) (hs i)

/-- Vanishing of `bilevelObj s z` forces `z i * s i = 0` at every sample `i`. -/
theorem mul_eq_zero_of_bilevelObj_eq_zero (hs : ∀ i, 0 ≤ s i) (hz : ∀ i, 0 ≤ z i)
    (hobj : bilevelObj s z = 0) (i : Fin n) : z i * s i = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact i.elim0
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hz j) (hs j)).mp
      ((mul_eq_zero.mp hobj).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))) i
      (Finset.mem_univ i)

/-- Complementarity implication: `bilevelObj s z = 0` implies `1 - ε ≤ zeroSlackRate s`. -/
theorem zeroSlackRate_ge_of_bilevelObj_eq_zero (hs : ∀ i, 0 ≤ s i) (hz0 : ∀ i, 0 ≤ z i)
    (hz1 : ∀ i, z i ≤ 1) (hsum : 1 - ε ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, z i)
    (hobj : bilevelObj s z = 0) : 1 - ε ≤ zeroSlackRate s :=
  hsum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    le_indicator_zero_of_mul_eq_zero (hz1 i) (mul_eq_zero_of_bilevelObj_eq_zero hs hz0 hobj i))
    (inv_nonneg.mpr (Nat.cast_nonneg n)))

/-- Any slack vector dominating `g j x (ξ i)` satisfies `zeroSlackRate s ≤ sampleJCCRate g x ξ`. -/
theorem zeroSlackRate_le_sampleJCCRate (h : ∀ i j, g j x (ξ i) ≤ s i) :
    zeroSlackRate s ≤ sampleJCCRate g x ξ := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  split_ifs with hs0
  · rw [Set.indicator_of_mem (mem_jointSatisfiedEvent_iff.mpr fun j ↦ (h i j).trans hs0.le),
      Pi.one_apply]
  · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (ξ i)

/-- A lower-feasible bilevel tuple with `bilevelObj s z = 0` yields `IsSampleSJCCLevelFeasible`. -/
theorem isSampleSJCCLevelFeasible_of_bilevelObj_eq_zero
    (hf : IsBilevelLowerFeasible Xset obj g ξ ε f x s z) (hobj : bilevelObj s z = 0) :
    IsSampleSJCCLevelFeasible Xset obj g ξ ε f x :=
  ⟨hf.1, hf.2.1, (zeroSlackRate_ge_of_bilevelObj_eq_zero hf.2.2.1 (fun i ↦ (hf.2.2.2.1 i).1)
    (fun i ↦ (hf.2.2.2.1 i).2) hf.2.2.2.2.1 hobj).trans
    (zeroSlackRate_le_sampleJCCRate hf.2.2.2.2.2)⟩

/-- Lower-level bilevel feasibility of `(x, tightSlack g x ξ, tightActivation g x ξ)`. -/
theorem isBilevelLowerFeasible_tightSlack (hx : IsSampleSJCCLevelFeasible Xset obj g ξ ε f x) :
    IsBilevelLowerFeasible Xset obj g ξ ε f x (tightSlack g x ξ) (tightActivation g x ξ) :=
  ⟨hx.1, hx.2.1, tightSlack_nonneg g x ξ, fun i ↦
    ⟨tightActivation_nonneg g x ξ i, tightActivation_le_one g x ξ i⟩,
    by simpa [tightActivation_apply, sampleJCCRate_def] using hx.2.2,
    fun i j ↦ le_tightSlack g x ξ i j⟩

/-- Global lower-level optimality (`IsLeast`) of `(tightSlack, tightActivation)`. -/
theorem isLeast_bilevelObj_tightSlack (hx : IsSampleSJCCLevelFeasible Xset obj g ξ ε f x) :
    IsLeast {r : ℝ | ∃ x' s z, IsBilevelLowerFeasible Xset obj g ξ ε f x' s z ∧ r = bilevelObj s z}
      (bilevelObj (tightSlack g x ξ) (tightActivation g x ξ)) :=
  ⟨⟨x, tightSlack g x ξ, tightActivation g x ξ, isBilevelLowerFeasible_tightSlack hx, rfl⟩, by
    rintro r ⟨_, s, z, hfeas, rfl⟩
    rw [bilevelObj_tightSlack_tightActivation]
    exact bilevelObj_nonneg hfeas.2.2.1 fun i ↦ (hfeas.2.2.2.1 i).1⟩
end Equivalence

section Iffs
variable (Xset : Set X) (obj : X → ℝ) (g : Fin m → X → Ξ → ℝ) (ξ : Fin n → Ξ) (ε f : ℝ) (x : X)

/-- Sample-based SJCC level feasibility iff lower-feasible `s, z` exist with `bilevelObj = 0`. -/
theorem isSampleSJCCLevelFeasible_iff_exists_bilevelObj_eq_zero :
    IsSampleSJCCLevelFeasible Xset obj g ξ ε f x ↔
      ∃ s z : Fin n → ℝ, IsBilevelLowerFeasible Xset obj g ξ ε f x s z ∧ bilevelObj s z = 0 :=
  ⟨fun hx ↦ ⟨tightSlack g x ξ, tightActivation g x ξ,
      isBilevelLowerFeasible_tightSlack hx, bilevelObj_tightSlack_tightActivation g x ξ⟩,
    fun ⟨_, _, hf, h0⟩ ↦ isSampleSJCCLevelFeasible_of_bilevelObj_eq_zero hf h0⟩

/-- Sample-based SJCC level feasibility iff lower-feasible `s, z` give `1 - ε ≤ zeroSlackRate`. -/
theorem isSampleSJCCLevelFeasible_iff_exists_zeroSlackRate_ge :
    IsSampleSJCCLevelFeasible Xset obj g ξ ε f x ↔ ∃ s z : Fin n → ℝ,
      IsBilevelLowerFeasible Xset obj g ξ ε f x s z ∧ 1 - ε ≤ zeroSlackRate s :=
  ⟨fun hx ↦ ⟨tightSlack g x ξ, tightActivation g x ξ,
      isBilevelLowerFeasible_tightSlack hx, (zeroSlackRate_tightSlack g x ξ).symm ▸ hx.2.2⟩,
    fun ⟨_, _, hf, hs⟩ ↦ ⟨hf.1, hf.2.1, hs.trans (zeroSlackRate_le_sampleJCCRate hf.2.2.2.2.2)⟩⟩
end Iffs
end SampleBilevel

section MeasureBilevel
variable {X Ξ : Type*} [MeasurableSpace Ξ] {m : ℕ}

section Defs
variable (P : Measure Ξ) (Xset : Set X) (obj : X → ℝ) (g : Fin m → X → Ξ → ℝ)
variable (ε f : ℝ) (x : X) (s z : Ξ → ℝ)

/-- Measure-theoretic lower-level bilevel feasibility predicate with `Integrable` guards. -/
def IsMeasureBilevelLowerFeasible : Prop :=
  x ∈ Xset ∧ obj x ≤ f ∧ (∀ ξ, 0 ≤ s ξ) ∧ (∀ ξ, 0 ≤ z ξ ∧ z ξ ≤ 1) ∧ Integrable z P ∧
    Integrable (fun ξ ↦ z ξ * s ξ) P ∧ 1 - ε ≤ ∫ ξ, z ξ ∂P ∧ ∀ ξ j, g j x ξ ≤ s ξ

theorem isMeasureBilevelLowerFeasible_def : IsMeasureBilevelLowerFeasible P Xset obj g ε f x s z ↔
    x ∈ Xset ∧ obj x ≤ f ∧ (∀ ξ, 0 ≤ s ξ) ∧ (∀ ξ, 0 ≤ z ξ ∧ z ξ ≤ 1) ∧ Integrable z P ∧
      Integrable (fun ξ ↦ z ξ * s ξ) P ∧ 1 - ε ≤ ∫ ξ, z ξ ∂P ∧ ∀ ξ j, g j x ξ ≤ s ξ := Iff.rfl

/-- Measure-theoretic bilevel objective `∫ ξ, z ξ * s ξ ∂P`. -/
noncomputable def measureBilevelObj : ℝ := ∫ ξ, z ξ * s ξ ∂P

theorem measureBilevelObj_def : measureBilevelObj P s z = ∫ ξ, z ξ * s ξ ∂P := rfl

@[simp] theorem measureBilevelObj_zero_measure : measureBilevelObj (0 : Measure Ξ) s z = 0 := by
  simp [measureBilevelObj_def]
end Defs

@[simp, grind =] theorem isMeasureBilevelLowerFeasible_iff {P : Measure Ξ} {Xset : Set X}
    {obj : X → ℝ} {g : Fin m → X → Ξ → ℝ} {ε f : ℝ} {x : X} {s z : Ξ → ℝ} :
    IsMeasureBilevelLowerFeasible P Xset obj g ε f x s z ↔
      x ∈ Xset ∧ obj x ≤ f ∧ (∀ ξ, 0 ≤ s ξ) ∧ (∀ ξ, 0 ≤ z ξ ∧ z ξ ≤ 1) ∧ Integrable z P ∧
        Integrable (fun ξ ↦ z ξ * s ξ) P ∧ 1 - ε ≤ ∫ ξ, z ξ ∂P ∧ ∀ ξ j, g j x ξ ≤ s ξ := Iff.rfl

/-- Nonnegativity of `measureBilevelObj` for pointwise nonnegative `s` and `z`. -/
theorem measureBilevelObj_nonneg {P : Measure Ξ} {s z : Ξ → ℝ} (hs : ∀ ξ, 0 ≤ s ξ)
    (hz : ∀ ξ, 0 ≤ z ξ) : 0 ≤ measureBilevelObj P s z :=
  integral_nonneg fun ξ ↦ mul_nonneg (hz ξ) (hs ξ)

/-- Measure-theoretic bilevel equivalence for `IsMeasureJCCFeasible` under `[IsFiniteMeasure P]`
and `MeasurableSet (jointSatisfiedEvent g x)`. -/
theorem isMeasureJCCFeasible_iff_exists_bilevel {P : Measure Ξ} [IsFiniteMeasure P]
    (g : Fin m → X → Ξ → ℝ) (ε : ℝ) (x : X) (hm : MeasurableSet (jointSatisfiedEvent g x)) :
    IsMeasureJCCFeasible P g ε x ↔
      ∃ s z : Ξ → ℝ, (∀ ξ, 0 ≤ s ξ) ∧ (∀ ξ, 0 ≤ z ξ ∧ z ξ ≤ 1) ∧ Integrable z P ∧
        Integrable (fun ξ ↦ z ξ * s ξ) P ∧ 1 - ε ≤ ∫ ξ, z ξ ∂P ∧ (∀ ξ j, g j x ξ ≤ s ξ) ∧
        measureBilevelObj P s z = 0 := by
  constructor
  · intro hx
    let s : Ξ → ℝ := fun ξ ↦ tightSlack g x (fun _ : Fin 1 ↦ ξ) 0
    let z : Ξ → ℝ := (jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ)
    have hzs : (fun ξ ↦ z ξ * s ξ) = 0 := funext fun ξ ↦ by
      by_cases hmem : ξ ∈ jointSatisfiedEvent g x
      · have hs0 : s ξ = 0 :=
          (tightSlack_eq_zero_iff_jointSatisfied g x (fun _ : Fin 1 ↦ ξ) 0).mpr hmem
        rw [hs0, mul_zero, Pi.zero_apply]
      · simp [z, hmem]
    refine ⟨s, z, fun ξ ↦ tightSlack_nonneg g x (fun _ : Fin 1 ↦ ξ) 0, fun ξ ↦ ?_,
      (integrable_const (1 : ℝ)).indicator hm, by rw [hzs]; exact integrable_zero Ξ ℝ P,
      (integral_indicator_one (μ := P) hm).symm ▸ hx,
      fun ξ j ↦ le_tightSlack g x (fun _ : Fin 1 ↦ ξ) 0 j, by simp [measureBilevelObj_def, hzs]⟩
    by_cases hmem : ξ ∈ jointSatisfiedEvent g x <;> simp [z, hmem]
  · rintro ⟨s, z, hs, hz, hiz, hizs, hsum, hg, hobj⟩
    have hae : (fun ξ ↦ z ξ * s ξ) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ξ ↦ mul_nonneg (hz ξ).1 (hs ξ)) hizs).mp hobj
    have hle : z ≤ᵐ[P] (jointSatisfiedEvent g x).indicator (1 : Ξ → ℝ) := by
      filter_upwards [hae] with ξ hξ
      have hcomp := le_indicator_zero_of_mul_eq_zero (hz ξ).2 hξ
      by_cases hmem : ξ ∈ jointSatisfiedEvent g x
      · simp [hmem, (hz ξ).2]
      · have hs0 : s ξ ≠ 0 := fun hs_eq ↦ hmem fun j ↦ (hg ξ j).trans hs_eq.le
        simpa [hmem, hs0] using hcomp
    exact hsum.trans ((integral_mono_ae hiz ((integrable_const (1 : ℝ)).indicator hm) hle).trans_eq
      (integral_indicator_one (μ := P) hm))

/-- Measure-theoretic bilevel equivalence for `IsMeasureSJCCLevelFeasible` under
`[IsFiniteMeasure P]` and `MeasurableSet (jointSatisfiedEvent g x)`. -/
theorem isMeasureSJCCLevelFeasible_iff_exists_measureBilevelObj_eq_zero {P : Measure Ξ}
    [IsFiniteMeasure P] (Xset : Set X) (obj : X → ℝ) (g : Fin m → X → Ξ → ℝ)
    (ε f : ℝ) (x : X) (hm : MeasurableSet (jointSatisfiedEvent g x)) :
    IsMeasureSJCCLevelFeasible P Xset obj g ε f x ↔
      ∃ s z : Ξ → ℝ, IsMeasureBilevelLowerFeasible P Xset obj g ε f x s z ∧
        measureBilevelObj P s z = 0 := by
  rw [isMeasureSJCCLevelFeasible_iff, isMeasureJCCFeasible_iff_exists_bilevel g ε x hm]
  exact ⟨fun ⟨hx, hobj, s, z, h⟩ ↦ ⟨s, z, ⟨hx, hobj, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2⟩,
    fun ⟨s, z, ⟨hx, hobj, h⟩, hm0⟩ ↦ ⟨hx, hobj, s, z, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2, hm0⟩⟩
end MeasureBilevel

/-! ### Original ALSO-X relaxation and bisection algorithm -/

section ALSOX
variable {X Ξ : Type*} {m n : ℕ}

section Defs
variable (Xset : Set X) (obj : X → ℝ) (g : Fin m → X → Ξ → ℝ) (ξ : Fin n → Ξ)
variable (ε f : ℝ) (x : X) (s : Fin n → ℝ)

/-- Lower-level feasibility predicate for Original ALSO-X (fixing `z ≡ 1`). -/
def IsALSOXLowerFeasible : Prop := x ∈ Xset ∧ obj x ≤ f ∧ (∀ i, 0 ≤ s i) ∧ ∀ i j, g j x (ξ i) ≤ s i

theorem isALSOXLowerFeasible_def : IsALSOXLowerFeasible Xset obj g ξ f x s ↔
    x ∈ Xset ∧ obj x ≤ f ∧ (∀ i, 0 ≤ s i) ∧ ∀ i j, g j x (ξ i) ≤ s i := Iff.rfl

/-- Set of pairs `(x, s)` feasible for the Original ALSO-X lower-level problem at level `f`. -/
def alsoxLowerFeasibleSet : Set (X × (Fin n → ℝ)) :=
  {p | IsALSOXLowerFeasible Xset obj g ξ f p.1 p.2}

theorem alsoxLowerFeasibleSet_def :
    alsoxLowerFeasibleSet Xset obj g ξ f = {p | IsALSOXLowerFeasible Xset obj g ξ f p.1 p.2} := rfl

/-- Original ALSO-X lower-level objective `(n : ℝ)⁻¹ * ∑ i, s i`. -/
noncomputable def alsoxObj : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, s i

theorem alsoxObj_def : alsoxObj s = (n : ℝ)⁻¹ * ∑ i : Fin n, s i := rfl

@[simp, grind =] theorem alsoxObj_zero (s : Fin 0 → ℝ) : alsoxObj s = 0 := by simp [alsoxObj_def]

/-- Optimality of `(x, s)` for the Original ALSO-X lower-level problem at level `f`:
`(x, s)` is lower-level feasible and minimizes `alsoxObj` over all lower-level feasible pairs. -/
def IsALSOXLowerOptimal : Prop :=
  IsALSOXLowerFeasible Xset obj g ξ f x s ∧
    ∀ x' s', IsALSOXLowerFeasible Xset obj g ξ f x' s' → alsoxObj s ≤ alsoxObj s'

theorem isALSOXLowerOptimal_def : IsALSOXLowerOptimal Xset obj g ξ f x s ↔
    IsALSOXLowerFeasible Xset obj g ξ f x s ∧
      ∀ x' s', IsALSOXLowerFeasible Xset obj g ξ f x' s' → alsoxObj s ≤ alsoxObj s' :=
  Iff.rfl

/-- Original ALSO-X feasibility at level `f`: `(x, s)` is an optimal solution of the ALSO-X
lower-level problem at level `f` and satisfies `1 - ε ≤ zeroSlackRate s`. -/
def IsALSOXFeasible : Prop :=
  IsALSOXLowerOptimal Xset obj g ξ f x s ∧ 1 - ε ≤ zeroSlackRate s

theorem isALSOXFeasible_def : IsALSOXFeasible Xset obj g ξ ε f x s ↔
    IsALSOXLowerOptimal Xset obj g ξ f x s ∧ 1 - ε ≤ zeroSlackRate s := Iff.rfl
end Defs

section Props
variable {Xset : Set X} {obj : X → ℝ} {g : Fin m → X → Ξ → ℝ} {ξ : Fin n → Ξ}
variable {ε f fStar : ℝ} {x : X} {s : Fin n → ℝ} {p : X × (Fin n → ℝ)}

@[simp, grind =] theorem isALSOXLowerFeasible_iff : IsALSOXLowerFeasible Xset obj g ξ f x s ↔
    x ∈ Xset ∧ obj x ≤ f ∧ (∀ i, 0 ≤ s i) ∧ ∀ i j, g j x (ξ i) ≤ s i := Iff.rfl

@[simp, grind =] theorem mem_alsoxLowerFeasibleSet_iff :
    p ∈ alsoxLowerFeasibleSet Xset obj g ξ f ↔ IsALSOXLowerFeasible Xset obj g ξ f p.1 p.2 :=
  Iff.rfl

@[simp, grind =] theorem isALSOXLowerOptimal_iff : IsALSOXLowerOptimal Xset obj g ξ f x s ↔
    IsALSOXLowerFeasible Xset obj g ξ f x s ∧
      ∀ x' s', IsALSOXLowerFeasible Xset obj g ξ f x' s' → alsoxObj s ≤ alsoxObj s' :=
  Iff.rfl

@[simp, grind =] theorem isALSOXFeasible_iff : IsALSOXFeasible Xset obj g ξ ε f x s ↔
    IsALSOXLowerOptimal Xset obj g ξ f x s ∧ 1 - ε ≤ zeroSlackRate s := Iff.rfl

/-- Characterization of `IsALSOXLowerOptimal` via `IsMinOn` on `alsoxLowerFeasibleSet`. -/
theorem isALSOXLowerOptimal_iff_isMinOn :
    IsALSOXLowerOptimal Xset obj g ξ f x s ↔
      (x, s) ∈ alsoxLowerFeasibleSet Xset obj g ξ f ∧
        IsMinOn (fun p ↦ alsoxObj p.2) (alsoxLowerFeasibleSet Xset obj g ξ f) (x, s) :=
  ⟨fun ⟨hf, hmin⟩ ↦ ⟨hf, fun p hp ↦ hmin p.1 p.2 hp⟩,
    fun ⟨hf, hmin⟩ ↦ ⟨hf, fun x' s' h' ↦ @hmin (x', s') h'⟩⟩

/-- Characterization of `IsALSOXLowerOptimal` via `IsLeast` of lower-level objectives. -/
theorem isALSOXLowerOptimal_iff_isLeast :
    IsALSOXLowerOptimal Xset obj g ξ f x s ↔
      IsALSOXLowerFeasible Xset obj g ξ f x s ∧
        IsLeast
          {r : ℝ | ∃ x' s', IsALSOXLowerFeasible Xset obj g ξ f x' s' ∧ r = alsoxObj s'}
          (alsoxObj s) :=
  ⟨fun ⟨hf, hmin⟩ ↦
      ⟨hf, ⟨x, s, hf, rfl⟩, by rintro r ⟨x', s', h', rfl⟩; exact hmin x' s' h'⟩,
    fun ⟨hf, _, hlb⟩ ↦ ⟨hf, fun x' s' h' ↦ hlb ⟨x', s', h', rfl⟩⟩⟩

/-- Fixing `z ≡ 1` embeds any ALSO-X lower-feasible `(x, s)` into `IsBilevelLowerFeasible` (`0 < n`,
`0 ≤ ε`). -/
theorem isBilevelLowerFeasible_const_one (hn : 0 < n) (hε : 0 ≤ ε)
    (h : IsALSOXLowerFeasible Xset obj g ξ f x s) :
    IsBilevelLowerFeasible Xset obj g ξ ε f x s (fun _ ↦ 1) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_, h.2.2.2⟩
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]; linarith

/-- Fixing `z ≡ 1` reduces `bilevelObj s z` to the Original ALSO-X objective `alsoxObj s`. -/
@[simp] theorem bilevelObj_const_one (s : Fin n → ℝ) : bilevelObj s (fun _ ↦ 1) = alsoxObj s := by
  simp [bilevelObj_def, alsoxObj_def]

/-- Tight slack `tightSlack g x ξ` is always lower-level feasible for Original ALSO-X whenever
`x ∈ Xset` and `obj x ≤ f`. -/
theorem isALSOXLowerFeasible_tightSlack (hx : x ∈ Xset) (hf : obj x ≤ f) :
    IsALSOXLowerFeasible Xset obj g ξ f x (tightSlack g x ξ) :=
  ⟨hx, hf, tightSlack_nonneg g x ξ, fun i j ↦ le_tightSlack g x ξ i j⟩

/-- Among ALSO-X lower-feasible slacks for fixed `x`, `tightSlack g x ξ` minimizes `alsoxObj`. -/
theorem alsoxObj_tightSlack_le (h : IsALSOXLowerFeasible Xset obj g ξ f x s) :
    alsoxObj (tightSlack g x ξ) ≤ alsoxObj s :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    (tightSlack_le_iff g x ξ i (s i)).mpr ⟨h.2.2.1 i, fun j ↦ h.2.2.2 i j⟩)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- For `0 < n`, any ALSO-X lower-level optimal slack equals `tightSlack g x ξ`. -/
theorem eq_tightSlack_of_isALSOXLowerOptimal (hn : 0 < n)
    (h : IsALSOXLowerOptimal Xset obj g ξ f x s) : s = tightSlack g x ξ := by
  have hle : ∀ i, tightSlack g x ξ i ≤ s i := fun i ↦
    (tightSlack_le_iff g x ξ i (s i)).mpr ⟨h.1.2.2.1 i, fun j ↦ h.1.2.2.2 i j⟩
  have hobj : alsoxObj s ≤ alsoxObj (tightSlack g x ξ) :=
    h.2 x (tightSlack g x ξ) (isALSOXLowerFeasible_tightSlack h.1.1 h.1.2.1)
  have hsum : ∑ i : Fin n, (s i - tightSlack g x ξ i) = 0 := by
    have hnonneg : 0 ≤ ∑ i : Fin n, (s i - tightSlack g x ξ i) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hle i)
    have hnonpos : ∑ i : Fin n, (s i - tightSlack g x ξ i) ≤ 0 := by
      have hinv : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
      rw [Finset.sum_sub_distrib]
      exact sub_nonpos.mpr ((mul_le_mul_iff_right₀ hinv).mp hobj)
    exact le_antisymm hnonpos hnonneg
  funext i
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    sub_nonneg.mpr (hle k)).mp hsum i (Finset.mem_univ i))

/-- Convexity of `alsoxLowerFeasibleSet` under convex `Xset`, `obj`, and `g j · (ξ i)`. -/
theorem convex_alsoxLowerFeasibleSet [AddCommMonoid X] [Module ℝ X] (hX : Convex ℝ Xset)
    (hobj : ConvexOn ℝ Xset obj) (hg : ∀ i j, ConvexOn ℝ Xset (fun x ↦ g j x (ξ i))) :
    Convex ℝ (alsoxLowerFeasibleSet Xset obj g ξ f) := by
  rintro ⟨x₁, s₁⟩ hx₁ ⟨x₂, s₂⟩ hx₂ a b ha hb hab
  simp only [mem_alsoxLowerFeasibleSet_iff, isALSOXLowerFeasible_iff] at hx₁ hx₂ ⊢
  refine ⟨hX hx₁.1 hx₂.1 ha hb hab, ?_,
    fun i ↦ add_nonneg (mul_nonneg ha (hx₁.2.2.1 i)) (mul_nonneg hb (hx₂.2.2.1 i)),
    fun i j ↦ ((hg i j).2 hx₁.1 hx₂.1 ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hx₁.2.2.2 i j) ha)
        (mul_le_mul_of_nonneg_left (hx₂.2.2.2 i j) hb))⟩
  calc obj (a • x₁ + b • x₂) ≤ a * obj x₁ + b * obj x₂ := hobj.2 hx₁.1 hx₂.1 ha hb hab
    _ ≤ a * f + b * f :=
      add_le_add (mul_le_mul_of_nonneg_left hx₁.2.1 ha) (mul_le_mul_of_nonneg_left hx₂.2.1 hb)
    _ = f := by rw [← add_mul, hab, one_mul]

/-- Convexity of `(x, s) ↦ alsoxObj s` on `alsoxLowerFeasibleSet`. -/
theorem convexOn_alsoxObj [AddCommMonoid X] [Module ℝ X] (hX : Convex ℝ Xset)
    (hobj : ConvexOn ℝ Xset obj) (hg : ∀ i j, ConvexOn ℝ Xset (fun x ↦ g j x (ξ i))) :
    ConvexOn ℝ (alsoxLowerFeasibleSet Xset obj g ξ f) (fun p ↦ alsoxObj p.2) := by
  refine ⟨convex_alsoxLowerFeasibleSet hX hobj hg, ?_⟩
  rintro ⟨x₁, s₁⟩ _ ⟨x₂, s₂⟩ _ a b _ _ _
  simp only [Prod.smul_snd, Prod.snd_add, alsoxObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_of_eq (by ring)

/-- Any ALSO-X feasible solution is feasible for the sample-based SJCC at level `f`. -/
theorem isSampleSJCCLevelFeasible_of_isALSOXFeasible (h : IsALSOXFeasible Xset obj g ξ ε f x s) :
    IsSampleSJCCLevelFeasible Xset obj g ξ ε f x :=
  ⟨h.1.1.1, h.1.1.2.1, h.2.trans (zeroSlackRate_le_sampleJCCRate h.1.1.2.2.2)⟩

/-- An ALSO-X feasible level `f` upper-bounds every lower bound `fStar` on sample-SJCC
objectives at level `f`. -/
theorem le_of_isALSOXFeasible_of_forall_isSampleSJCCLevelFeasible
    (h : IsALSOXFeasible Xset obj g ξ ε f x s)
    (hlb : ∀ y, IsSampleSJCCLevelFeasible Xset obj g ξ ε f y → fStar ≤ obj y) : fStar ≤ f :=
  (hlb x (isSampleSJCCLevelFeasible_of_isALSOXFeasible h)).trans h.1.1.2.1
end Props
end ALSOX

section Bisection
variable (ok : ℝ → Prop)

/-- Single step of ALSO-X outer bisection testing `ok ((p.1 + p.2) / 2)`. -/
noncomputable def alsoxBisectStep (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if ok ((p.1 + p.2) / 2) then (p.1, (p.1 + p.2) / 2) else ((p.1 + p.2) / 2, p.2)

theorem alsoxBisectStep_def (p : ℝ × ℝ) : alsoxBisectStep ok p = by
    classical
    exact if ok ((p.1 + p.2) / 2) then (p.1, (p.1 + p.2) / 2) else ((p.1 + p.2) / 2, p.2) := rfl

@[simp] theorem alsoxBisectStep_of_pos {ok : ℝ → Prop} {p : ℝ × ℝ} (h : ok ((p.1 + p.2) / 2)) :
    alsoxBisectStep ok p = (p.1, (p.1 + p.2) / 2) := by
  classical
  simp [alsoxBisectStep_def, h]

@[simp] theorem alsoxBisectStep_of_neg {ok : ℝ → Prop} {p : ℝ × ℝ} (h : ¬ ok ((p.1 + p.2) / 2)) :
    alsoxBisectStep ok p = ((p.1 + p.2) / 2, p.2) := by
  classical
  simp [alsoxBisectStep_def, h]

/-- `k`-th interval `(fL_k, fU_k)` produced by iterating `alsoxBisectStep ok` from `(fL, fU)`. -/
noncomputable def alsoxBisectIter (fL fU : ℝ) : ℕ → ℝ × ℝ
  | 0 => (fL, fU)
  | k + 1 => alsoxBisectStep ok (alsoxBisectIter fL fU k)

theorem alsoxBisectIter_def (fL fU : ℝ) (k : ℕ) : alsoxBisectIter ok fL fU k = match k with
    | 0 => (fL, fU) | j + 1 => alsoxBisectStep ok (alsoxBisectIter ok fL fU j) := by
  cases k <;> rfl

@[simp] theorem alsoxBisectIter_zero (fL fU : ℝ) : alsoxBisectIter ok fL fU 0 = (fL, fU) := rfl

@[simp] theorem alsoxBisectIter_succ (fL fU : ℝ) (k : ℕ) :
    alsoxBisectIter ok fL fU (k + 1) = alsoxBisectStep ok (alsoxBisectIter ok fL fU k) := rfl

/-- Midpoint `((fL_k + fU_k) / 2)` at bisection iteration `k`. -/
noncomputable def alsoxBisectMid (fL fU : ℝ) (k : ℕ) : ℝ :=
  ((alsoxBisectIter ok fL fU k).1 + (alsoxBisectIter ok fL fU k).2) / 2

theorem alsoxBisectMid_def (fL fU : ℝ) (k : ℕ) : alsoxBisectMid ok fL fU k =
    ((alsoxBisectIter ok fL fU k).1 + (alsoxBisectIter ok fL fU k).2) / 2 := rfl

@[simp, grind =] theorem alsoxBisectMid_apply (fL fU : ℝ) (k : ℕ) : alsoxBisectMid ok fL fU k =
    ((alsoxBisectIter ok fL fU k).1 + (alsoxBisectIter ok fL fU k).2) / 2 := rfl

/-- Invariant ordering `fL_k ≤ fU_k` along bisection when `fL ≤ fU`. -/
theorem alsoxBisectIter_le {fL fU : ℝ} (hLU : fL ≤ fU) :
    ∀ k : ℕ, (alsoxBisectIter ok fL fU k).1 ≤ (alsoxBisectIter ok fL fU k).2
  | 0 => hLU
  | k + 1 => by
      have ih := alsoxBisectIter_le hLU k
      by_cases hok : ok (((alsoxBisectIter ok fL fU k).1 + (alsoxBisectIter ok fL fU k).2) / 2) <;>
        · simp [hok]; linarith

/-- Monotonicity of the lower endpoint `k ↦ (alsoxBisectIter ok fL fU k).1`. -/
theorem alsoxBisectIter_fst_mono {fL fU : ℝ} (hLU : fL ≤ fU) :
    Monotone fun k ↦ (alsoxBisectIter ok fL fU k).1 :=
  monotone_nat_of_le_succ fun k ↦ by
    have hle := alsoxBisectIter_le ok hLU k
    by_cases hok : ok (((alsoxBisectIter ok fL fU k).1 + (alsoxBisectIter ok fL fU k).2) / 2)
    · simp [hok]
    · simp [hok]; linarith

/-- Antitonicity of the upper endpoint `k ↦ (alsoxBisectIter ok fL fU k).2`. -/
theorem alsoxBisectIter_snd_anti {fL fU : ℝ} (hLU : fL ≤ fU) :
    Antitone fun k ↦ (alsoxBisectIter ok fL fU k).2 :=
  antitone_nat_of_succ_le fun k ↦ by
    have hle := alsoxBisectIter_le ok hLU k
    by_cases hok : ok (((alsoxBisectIter ok fL fU k).1 + (alsoxBisectIter ok fL fU k).2) / 2)
    · simp [hok]; linarith
    · simp [hok]

/-- Exact bisection width formula `(fU_k - fL_k) = (fU - fL) / 2 ^ k`. -/
theorem alsoxBisectIter_width (fL fU : ℝ) :
    ∀ k : ℕ, (alsoxBisectIter ok fL fU k).2 - (alsoxBisectIter ok fL fU k).1 =
      (fU - fL) / (2 : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := alsoxBisectIter_width fL fU k
      by_cases hok : ok (((alsoxBisectIter ok fL fU k).1 + (alsoxBisectIter ok fL fU k).2) / 2) <;>
        · simp [hok, pow_succ, ← div_div]; linarith

/-- Tolerance bound: if `0 < δ` and `(fU - fL) / δ < 2 ^ k`, then the `k`-th width is `< δ`. -/
theorem alsoxBisectIter_width_lt_of_div_lt_two_pow {fL fU δ : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hk : (fU - fL) / δ < (2 : ℝ) ^ k) :
    (alsoxBisectIter ok fL fU k).2 - (alsoxBisectIter ok fL fU k).1 < δ := by
  rw [alsoxBisectIter_width, div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hδ).mp hk]

/-- Invariant feasibility of `fU_k` whenever `ok fU` initially holds. -/
theorem alsoxBisectIter_snd_ok {ok : ℝ → Prop} {fL fU : ℝ} (hok : ok fU) :
    ∀ k : ℕ, ok (alsoxBisectIter ok fL fU k).2
  | 0 => hok
  | k + 1 => by
      have ih := alsoxBisectIter_snd_ok (fL := fL) hok k
      by_cases hmid : ok (((alsoxBisectIter ok fL fU k).1 + (alsoxBisectIter ok fL fU k).2) / 2)
      · simp [hmid]
      · simpa [hmid] using ih

/-- Closed form of `alsoxBisectIter` when `ok` is everywhere false. -/
theorem alsoxBisectIter_of_forall_false {ok : ℝ → Prop} (hfalse : ∀ f, ¬ ok f) (fL fU : ℝ) :
    ∀ k : ℕ, alsoxBisectIter ok fL fU k = (fU - (fU - fL) / (2 : ℝ) ^ k, fU)
  | 0 => by simp
  | k + 1 => by
      rw [alsoxBisectIter_succ, alsoxBisectStep_of_neg (hfalse _),
        alsoxBisectIter_of_forall_false hfalse fL fU k]
      ext <;> [simp only [pow_succ]; rfl]
      ring

/-- When `ok` is everywhere false, `(alsoxBisectIter ok fL fU k).1 → fU`. -/
theorem tendsto_alsoxBisectIter_fst_of_forall_false {ok : ℝ → Prop} (hfalse : ∀ f, ¬ ok f)
    (fL fU : ℝ) : Tendsto (fun k ↦ (alsoxBisectIter ok fL fU k).1) atTop (nhds fU) := by
  have hseq : (fun k ↦ (alsoxBisectIter ok fL fU k).1) =
      fun k ↦ fU - (fU - fL) * ((1 / 2 : ℝ) ^ k) := funext fun k ↦ by
    rw [alsoxBisectIter_of_forall_false hfalse fL fU k]; simp [div_eq_mul_inv, inv_pow]
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [hseq]; simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)

/-- When `ok` is everywhere false, `alsoxBisectMid ok fL fU k → fU`. -/
theorem tendsto_alsoxBisectMid_of_forall_false {ok : ℝ → Prop} (hfalse : ∀ f, ¬ ok f)
    (fL fU : ℝ) : Tendsto (fun k ↦ alsoxBisectMid ok fL fU k) atTop (nhds fU) := by
  have hsnd : Tendsto (fun k ↦ (alsoxBisectIter ok fL fU k).2) atTop (nhds fU) := by
    rw [show (fun k ↦ (alsoxBisectIter ok fL fU k).2) = fun _ ↦ fU from
      funext fun k ↦ by rw [alsoxBisectIter_of_forall_false hfalse fL fU k]]
    exact tendsto_const_nhds
  simpa using ((tendsto_alsoxBisectIter_fst_of_forall_false hfalse fL fU).add hsnd).div_const 2
end Bisection

/-! ### Sample CVaR approximation, Jensen infeasibility, and ALSO-X dominance -/

section SampleCVaR
variable {X Ξ : Type*} {m n : ℕ}

section Defs
variable (g : Fin m → X → Ξ → ℝ) (ξ : Fin n → Ξ) (ε : ℝ) (x : X)

/-- Sample-based Rockafellar–Uryasev CVaR feasibility (`0 < ε` guards division). -/
def IsSampleCVaRFeasible : Prop := 0 < ε ∧ ∃ β : ℝ, β + ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
    ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i) - β).toNNReal : ℝ≥0) : ℝ)) ≤ 0

theorem isSampleCVaRFeasible_def : IsSampleCVaRFeasible g ξ ε x ↔ 0 < ε ∧ ∃ β : ℝ,
    β + ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i) - β).toNNReal : ℝ≥0) : ℝ)) ≤ 0 := Iff.rfl

/-- Strict sample-based Rockafellar–Uryasev CVaR feasibility (`< 0`, `0 < ε`). -/
def IsStrictSampleCVaRFeasible : Prop := 0 < ε ∧ ∃ β : ℝ, β + ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
    ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i) - β).toNNReal : ℝ≥0) : ℝ)) < 0

theorem isStrictSampleCVaRFeasible_def : IsStrictSampleCVaRFeasible g ξ ε x ↔ 0 < ε ∧ ∃ β : ℝ,
    β + ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i) - β).toNNReal : ℝ≥0) : ℝ)) < 0 := Iff.rfl
end Defs

section Props
variable {Xset : Set X} {obj : X → ℝ} {g : Fin m → X → Ξ → ℝ} {ξ : Fin n → Ξ} {ε f β : ℝ} {x : X}

@[simp, grind =] theorem isSampleCVaRFeasible_iff : IsSampleCVaRFeasible g ξ ε x ↔
    0 < ε ∧ ∃ β : ℝ, β + ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i) - β).toNNReal : ℝ≥0) : ℝ)) ≤ 0 := Iff.rfl

@[simp, grind =] theorem isStrictSampleCVaRFeasible_iff : IsStrictSampleCVaRFeasible g ξ ε x ↔
    0 < ε ∧ ∃ β : ℝ, β + ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i) - β).toNNReal : ℝ≥0) : ℝ)) < 0 := Iff.rfl

/-- Strict sample CVaR feasibility implies weak sample CVaR feasibility. -/
theorem IsStrictSampleCVaRFeasible.isSampleCVaRFeasible (h : IsStrictSampleCVaRFeasible g ξ ε x) :
    IsSampleCVaRFeasible g ξ ε x := ⟨h.1, let ⟨β, hβ⟩ := h.2; ⟨β, hβ.le⟩⟩

/-- Sample-average Jensen step: if `a i - β ≤ b i` for all `i`, then the sample average of `a`
is bounded above by `β` plus the sample average of `b` (for `0 < n`). -/
theorem sample_avg_le_add_sample_avg_of_sub_le (hn : 0 < n) {a b : Fin n → ℝ}
    (h : ∀ i, a i - β ≤ b i) : (n : ℝ)⁻¹ * ∑ i : Fin n, a i ≤ β + (n : ℝ)⁻¹ * ∑ i : Fin n, b i := by
  have hmul : (n : ℝ)⁻¹ * ∑ i : Fin n, a i ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (β + b i) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by linarith [h i])
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul] at hmul
  exact hmul

/-- Scaling a nonnegative sample average by `ε⁻¹ ≥ 1` (for `0 < ε ≤ 1`) does not decrease
`β + avg(b)`. -/
theorem add_sample_avg_le_cvar_of_nonneg {b : Fin n → ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hb : ∀ i, 0 ≤ b i) :
    β + (n : ℝ)⁻¹ * ∑ i : Fin n, b i ≤ β + ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, b i) :=
  add_le_add_right (le_mul_of_one_le_left (inv_mul_sum_nonneg n b hb) ((one_le_inv₀ hε0).mpr hε1)) β

/-- Jensen sample-average lower bound on the Rockafellar–Uryasev CVaR objective for any
pointwise-dominated selector `a : Fin n → ℝ`. -/
theorem cvar_sample_avg_le (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, ∃ j : Fin m, a i ≤ g j x (ξ i))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, a i ≤ β + ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i) - β).toNNReal : ℝ≥0) : ℝ)) := by
  refine (sample_avg_le_add_sample_avg_of_sub_le hn fun i ↦ ?_).trans
    (add_sample_avg_le_cvar_of_nonneg hε0 hε1 fun _ ↦ NNReal.coe_nonneg _)
  obtain ⟨j, hj⟩ := ha i
  exact (sub_le_sub_right hj β).trans ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun k : Fin m ↦ (g k x (ξ i) - β).toNNReal) (Finset.mem_univ j))))

/-- Positive selector sample-average infeasibility certificate for sample CVaR (`ε ≤ 1`). -/
theorem not_isSampleCVaRFeasible_of_pos_sample_avg (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ i, ∃ j : Fin m, a i ≤ g j x (ξ i)) (hpos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, a i)
    (hε1 : ε ≤ 1) : ¬ IsSampleCVaRFeasible g ξ ε x := fun ⟨hε0, _, hβ⟩ ↦
  not_lt_of_ge hβ (hpos.trans_le (cvar_sample_avg_le hn ha hε0 hε1))

/-- Single-constraint specialization of `not_isSampleCVaRFeasible_of_pos_sample_avg`. -/
theorem not_isSampleCVaRFeasible_of_pos_single_sample_avg (hn : 0 < n) (j : Fin m)
    (hpos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, g j x (ξ i)) (hε1 : ε ≤ 1) :
    ¬ IsSampleCVaRFeasible g ξ ε x :=
  not_isSampleCVaRFeasible_of_pos_sample_avg hn (fun _ ↦ ⟨j, le_rfl⟩) hpos hε1

private lemma zeroSlackRate_tightSlack_ge_of_cvar_aux (hn : 0 < n) (hε : 0 < ε)
    (hcvar : β + ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i) - β).toNNReal : ℝ≥0) : ℝ)) ≤ 0) :
    1 - ε ≤ zeroSlackRate (tightSlack g x ξ) := by
  let S : Fin n → ℝ := fun i ↦
    ((Finset.univ.sup fun j : Fin m ↦ (g j x (ξ i) - β).toNNReal : ℝ≥0) : ℝ)
  have hS0 : ∀ i, 0 ≤ S i := fun _ ↦ NNReal.coe_nonneg _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rcases lt_or_ge β 0 with hβ | hβ
  · have hpos : 0 < -β := neg_pos.mpr hβ
    have hind : ∀ i : Fin n,
        (if tightSlack g x ξ i = 0 then (0 : ℝ) else 1) ≤ (-β)⁻¹ * S i := fun i ↦ by
      split_ifs with hs
      · exact mul_nonneg (inv_nonneg.mpr hpos.le) (hS0 i)
      · have hnot := (tightSlack_eq_zero_iff_jointSatisfied g x ξ i).not.mp hs
        simp only [JointSatisfied, not_forall, not_le] at hnot
        obtain ⟨j, hj⟩ := hnot
        have hS_ge : -β ≤ S i := by
          have := (Real.le_coe_toNNReal (g j x (ξ i) - β)).trans (NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun k : Fin m ↦ (g k x (ξ i) - β).toNNReal) (Finset.mem_univ j)))
          linarith
        rw [← inv_mul_cancel₀ hpos.ne']
        exact mul_le_mul_of_nonneg_left hS_ge (inv_nonneg.mpr hpos.le)
    have hviol : 1 - zeroSlackRate (tightSlack g x ξ) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (if tightSlack g x ξ i = 0 then (0 : ℝ) else 1) := by
      have h1 : (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) = 1 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn0]
      rw [zeroSlackRate_def]; nth_rw 1 [← h1]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
    have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n, (if tightSlack g x ξ i = 0 then (0 : ℝ) else 1) ≤
        (-β)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, S i) :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hind i)
        (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by rw [← Finset.mul_sum]; ring)
    have hε_le : (-β)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, S i) ≤ ε := (inv_mul_le_iff₀ hpos).mpr
      (((inv_mul_le_iff₀ hε).mp (by linarith)).trans_eq (mul_comm ε (-β)))
    linarith
  · have hmul0 : ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, S i) = 0 := by
      have := mul_nonneg (inv_nonneg.mpr hε.le) (inv_mul_sum_nonneg n S hS0); linarith
    have hβ0 : β = 0 := by linarith
    have hsum_eq : ∑ i : Fin n, S i = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero hε.ne'))).resolve_left
        (inv_ne_zero hn0)
    have hts0 : ∀ i : Fin n, tightSlack g x ξ i = 0 := fun i ↦ by
      simpa [S, tightSlack_apply, hβ0] using
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hS0 k).mp hsum_eq i (Finset.mem_univ i)
    have hz1 : zeroSlackRate (tightSlack g x ξ) = 1 := by
      rw [zeroSlackRate_def]
      simp only [hts0, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hn0]
    linarith

/-- Any sample CVaR-feasible point satisfies `1 - ε ≤ zeroSlackRate (tightSlack g x ξ)`. -/
theorem zeroSlackRate_tightSlack_ge_of_isSampleCVaRFeasible (hn : 0 < n)
    (h : IsSampleCVaRFeasible g ξ ε x) : 1 - ε ≤ zeroSlackRate (tightSlack g x ξ) :=
  let ⟨_, hβ⟩ := h.2; zeroSlackRate_tightSlack_ge_of_cvar_aux hn h.1 hβ

/-- Any strictly sample CVaR-feasible point satisfies `1 - ε ≤ zeroSlackRate (tightSlack g x ξ)`. -/
theorem zeroSlackRate_tightSlack_ge_of_isStrictSampleCVaRFeasible (hn : 0 < n)
    (h : IsStrictSampleCVaRFeasible g ξ ε x) : 1 - ε ≤ zeroSlackRate (tightSlack g x ξ) :=
  zeroSlackRate_tightSlack_ge_of_isSampleCVaRFeasible hn h.isSampleCVaRFeasible

/-- Every sample CVaR-feasible point is sample JCC feasible (`0 < n`). -/
theorem isSampleJCCFeasible_of_isSampleCVaRFeasible (hn : 0 < n)
    (h : IsSampleCVaRFeasible g ξ ε x) : IsSampleJCCFeasible g ξ ε x := by
  simpa [zeroSlackRate_tightSlack] using zeroSlackRate_tightSlack_ge_of_isSampleCVaRFeasible hn h

/-- Every strictly sample CVaR-feasible point is sample JCC feasible (`0 < n`). -/
theorem isSampleJCCFeasible_of_isStrictSampleCVaRFeasible (hn : 0 < n)
    (h : IsStrictSampleCVaRFeasible g ξ ε x) : IsSampleJCCFeasible g ξ ε x :=
  isSampleJCCFeasible_of_isSampleCVaRFeasible hn h.isSampleCVaRFeasible

/-- **Convex dominance of ALSO-X over sample CVaR (Jiang–Xie 2022)**: when `0 < n`, `Xset` is
convex, `obj` and each `y ↦ g j y (ξ i)` are convex on `Xset`, and some `xC ∈ Xset` with
`obj xC ≤ f` is sample CVaR feasible, every optimal solution `(x, s)` of the ALSO-X lower-level
problem at level `f` satisfies `1 - ε ≤ zeroSlackRate s` and is therefore ALSO-X feasible. -/
theorem isALSOXFeasible_of_isALSOXLowerOptimal_of_isSampleCVaRFeasible
    [AddCommMonoid X] [Module ℝ X] (hn : 0 < n)
    (hX : Convex ℝ Xset) (hobj : ConvexOn ℝ Xset obj)
    (hg : ∀ i j, ConvexOn ℝ Xset (fun y ↦ g j y (ξ i)))
    {xC : X} (hxC : xC ∈ Xset) (hfC : obj xC ≤ f) (hcvar : IsSampleCVaRFeasible g ξ ε xC)
    {s : Fin n → ℝ} (hopt : IsALSOXLowerOptimal Xset obj g ξ f x s) :
    IsALSOXFeasible Xset obj g ξ ε f x s := by
  refine ⟨hopt, ?_⟩
  classical
  obtain ⟨hε, β, hβ⟩ := hcvar
  let S : Fin n → ℝ := fun i ↦
    ((Finset.univ.sup fun j : Fin m ↦ (g j xC (ξ i) - β).toNNReal : ℝ≥0) : ℝ)
  have hS0 : ∀ i, 0 ≤ S i := fun _ ↦ NNReal.coe_nonneg _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1_avg : (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn0]
  rcases lt_or_ge β 0 with hβlt | hβge
  · set τ : ℝ := -β
    have hτ : 0 < τ := neg_pos.mpr hβlt
    let V : Finset (Fin n) := Finset.univ.filter fun i ↦ s i ≠ 0
    by_cases hV : V.Nonempty
    · let smin : ℝ := V.inf' hV s
      have hsmin_pos : 0 < smin := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        exact lt_of_le_of_ne (hopt.1.2.2.1 i) (Ne.symm (Finset.mem_filter.mp hi).2)
      let lam : ℝ := smin / (smin + τ)
      have hden : 0 < smin + τ := add_pos hsmin_pos hτ
      have hlam0 : 0 < lam := div_pos hsmin_pos hden
      have h1mlam : 1 - lam = τ / (smin + τ) := by
        dsimp [lam]; field_simp [hden.ne']; ring
      have h1mlam_nonneg : 0 ≤ 1 - lam := by rw [h1mlam]; positivity
      have hbal : lam * τ = (1 - lam) * smin := by
        rw [h1mlam]; dsimp [lam]; ring
      let xlam : X := (1 - lam) • x + lam • xC
      let slam : Fin n → ℝ := tightSlack g xlam ξ
      have hxlam_mem : xlam ∈ Xset := hX hopt.1.1 hxC h1mlam_nonneg hlam0.le (by ring)
      have hxlam_obj : obj xlam ≤ f := by
        calc obj xlam ≤ (1 - lam) * obj x + lam * obj xC :=
              hobj.2 hopt.1.1 hxC h1mlam_nonneg hlam0.le (by ring)
          _ ≤ (1 - lam) * f + lam * f := add_le_add
              (mul_le_mul_of_nonneg_left hopt.1.2.1 h1mlam_nonneg)
              (mul_le_mul_of_nonneg_left hfC hlam0.le)
          _ = f := by ring
      have hmin : alsoxObj s ≤ alsoxObj slam :=
        hopt.2 xlam slam (isALSOXLowerFeasible_tightSlack hxlam_mem hxlam_obj)
      have hpoint : ∀ i : Fin n,
          slam i ≤ s i + lam * S i - lam * τ * (if s i = 0 then (0 : ℝ) else 1) := fun i ↦ by
        have hg_le : ∀ j : Fin m,
            g j xlam (ξ i) ≤ (1 - lam) * s i + lam * (S i - τ) := fun j ↦ by
          have hgC : g j xC (ξ i) ≤ S i - τ := by
            have := (Real.le_coe_toNNReal (g j xC (ξ i) - β)).trans (NNReal.coe_le_coe.mpr
              (Finset.le_sup (f := fun k : Fin m ↦ (g k xC (ξ i) - β).toNNReal)
                (Finset.mem_univ j)))
            dsimp [S, τ]; linarith
          calc g j xlam (ξ i) ≤ (1 - lam) * g j x (ξ i) + lam * g j xC (ξ i) :=
                (hg i j).2 hopt.1.1 hxC h1mlam_nonneg hlam0.le (by ring)
            _ ≤ (1 - lam) * s i + lam * (S i - τ) := add_le_add
                (mul_le_mul_of_nonneg_left (hopt.1.2.2.2 i j) h1mlam_nonneg)
                (mul_le_mul_of_nonneg_left hgC hlam0.le)
        by_cases hsi : s i = 0
        · simp only [hsi, ↓reduceIte, mul_zero, sub_zero, zero_add]
          refine (tightSlack_le_iff g xlam ξ i (lam * S i)).mpr
            ⟨mul_nonneg hlam0.le (hS0 i), fun j ↦ ?_⟩
          have := hg_le j; rw [hsi, mul_zero, zero_add] at this
          nlinarith [hlam0, hτ]
        · simp only [hsi, ↓reduceIte, mul_one]
          have hiV : i ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi⟩
          have hsmin_le : smin ≤ s i := Finset.inf'_le s hiV
          have hnonneg : 0 ≤ (1 - lam) * s i + lam * (S i - τ) := by
            have h1 : lam * τ ≤ (1 - lam) * s i :=
              hbal.trans_le (mul_le_mul_of_nonneg_left hsmin_le h1mlam_nonneg)
            nlinarith [mul_nonneg hlam0.le (hS0 i)]
          have hts : slam i ≤ (1 - lam) * s i + lam * (S i - τ) :=
            (tightSlack_le_iff g xlam ξ i _).mpr ⟨hnonneg, hg_le⟩
          nlinarith [hopt.1.2.2.1 i, hlam0]
      have hviol : 1 - zeroSlackRate s =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (if s i = 0 then (0 : ℝ) else 1) := by
        rw [zeroSlackRate_def]; nth_rw 1 [← h1_avg]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg ((n : ℝ)⁻¹ * ·)
          (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
      have havg : alsoxObj slam ≤
          alsoxObj s + lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, S i) -
            lam * τ * (1 - zeroSlackRate s) := by
        have hsum_le : ∑ i : Fin n, slam i ≤
            ∑ i : Fin n, (s i + lam * S i - lam * τ * (if s i = 0 then (0 : ℝ) else 1)) :=
          Finset.sum_le_sum fun i _ ↦ hpoint i
        have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          at hmul
        rw [alsoxObj_def, alsoxObj_def, hviol]
        linarith
      have hS_bound : (n : ℝ)⁻¹ * ∑ i : Fin n, S i ≤ ε * τ := by
        have hle : ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, S i) ≤ τ := by
          dsimp [S, τ]; linarith
        exact (inv_mul_le_iff₀ hε).mp hle
      have hlam_bound : lam * τ * (1 - zeroSlackRate s) ≤ lam * τ * ε := by
        have h1 : lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, S i) ≤ lam * (ε * τ) :=
          mul_le_mul_of_nonneg_left hS_bound hlam0.le
        linarith
      have hrate_le : 1 - zeroSlackRate s ≤ ε :=
        (mul_le_mul_iff_right₀ (mul_pos hlam0 hτ)).mp hlam_bound
      linarith
    · have hs0 : ∀ i : Fin n, s i = 0 := fun i ↦ by
        by_contra hne
        exact hV ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      have hz1 : zeroSlackRate s = 1 := by rw [zeroSlackRate_def]; simp [hs0, inv_mul_cancel₀ hn0]
      linarith
  · have hmul0 : ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, S i) = 0 := by
      have := mul_nonneg (inv_nonneg.mpr hε.le) (inv_mul_sum_nonneg n S hS0); linarith
    have hβ0 : β = 0 := by linarith
    have hsum_eq : ∑ i : Fin n, S i = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero hε.ne'))).resolve_left
        (inv_ne_zero hn0)
    have htsC0 : ∀ i : Fin n, tightSlack g xC ξ i = 0 := fun i ↦ by
      simpa [S, tightSlack_apply, hβ0] using
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hS0 k).mp hsum_eq i (Finset.mem_univ i)
    have hobj0 : alsoxObj s = 0 := le_antisymm
      ((hopt.2 xC (tightSlack g xC ξ) (isALSOXLowerFeasible_tightSlack hxC hfC)).trans_eq
        (by simp only [alsoxObj_def, htsC0, Finset.sum_const_zero, mul_zero]))
      (inv_mul_sum_nonneg n s hopt.1.2.2.1)
    have hs_sum : ∑ i : Fin n, s i = 0 :=
      (mul_eq_zero.mp hobj0).resolve_left (inv_ne_zero hn0)
    have hs0 : ∀ i : Fin n, s i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hopt.1.2.2.1 k).mp hs_sum i (Finset.mem_univ i)
    have hz1 : zeroSlackRate s = 1 := by rw [zeroSlackRate_def]; simp [hs0, inv_mul_cancel₀ hn0]
    linarith

/-- Strict-CVaR specialization of
`isALSOXFeasible_of_isALSOXLowerOptimal_of_isSampleCVaRFeasible`. -/
theorem isALSOXFeasible_of_isALSOXLowerOptimal_of_isStrictSampleCVaRFeasible
    [AddCommMonoid X] [Module ℝ X] (hn : 0 < n)
    (hX : Convex ℝ Xset) (hobj : ConvexOn ℝ Xset obj)
    (hg : ∀ i j, ConvexOn ℝ Xset (fun y ↦ g j y (ξ i)))
    {xC : X} (hxC : xC ∈ Xset) (hfC : obj xC ≤ f)
    (hcvar : IsStrictSampleCVaRFeasible g ξ ε xC)
    {s : Fin n → ℝ} (hopt : IsALSOXLowerOptimal Xset obj g ξ f x s) :
    IsALSOXFeasible Xset obj g ξ ε f x s :=
  isALSOXFeasible_of_isALSOXLowerOptimal_of_isSampleCVaRFeasible hn hX hobj hg hxC hfC
    hcvar.isSampleCVaRFeasible hopt
end Props
end SampleCVaR

/-! ### Nontrivial positive, negative, and separation witnesses -/

section Witnesses

private noncomputable def witnessG (j : Fin 2) (x ξ : ℝ) : ℝ :=
  if j = 0 then ξ - x else x - (ξ + 2)

private lemma jointSatisfied_witnessG_iff (x y : ℝ) :
    JointSatisfied witnessG x y ↔ y ≤ x ∧ x ≤ y + 2 :=
  ⟨fun h ↦ ⟨sub_nonpos.mp (h 0), sub_nonpos.mp (h 1)⟩, fun ⟨h0, h1⟩ j ↦ by
    fin_cases j <;> [exact sub_nonpos.mpr h0; exact sub_nonpos.mpr h1]⟩

private lemma measurableSet_witnessG (x : ℝ) : MeasurableSet (jointSatisfiedEvent witnessG x) :=
  measurableSet_jointSatisfiedEvent witnessG x fun j ↦ by dsimp [witnessG]; split_ifs <;> fun_prop

/-- Positive and negative `[Nontrivial]` witnesses for `JointSatisfied`. -/
theorem exists_jointSatisfied_and_not :
    ∃ (g : Fin 2 → ℝ → ℝ → ℝ) (x ξ₁ ξ₂ : ℝ),
      JointSatisfied g x ξ₁ ∧ ¬ JointSatisfied g x ξ₂ :=
  ⟨witnessG, 1, 1, 3, (jointSatisfied_witnessG_iff 1 1).mpr (by norm_num),
    fun h ↦ by linarith [(jointSatisfied_witnessG_iff 1 3).mp h]⟩

/-- Positive and negative witnesses for `IsMeasureJCCFeasible`, `IsMeasureSJCCLevelFeasible`, and
`IsDRJCCFeasible` using Dirac mixtures on `ℝ`. -/
theorem exists_measure_and_drjcc_witnesses :
    ∃ (P : Measure ℝ) (Pset : Set (Measure ℝ)) (g : Fin 2 → ℝ → ℝ → ℝ),
      (IsMeasureJCCFeasible P g (1 / 2) 1 ∧ ¬ IsMeasureJCCFeasible P g (1 / 2) 5) ∧
      (IsMeasureSJCCLevelFeasible (Set.Ici (0 : ℝ)) id g (P := P) (1 / 2) 1 1 ∧
        ¬ IsMeasureSJCCLevelFeasible (Set.Ici (0 : ℝ)) id g (P := P) (1 / 2) 1 5) ∧
      (IsDRJCCFeasible Pset g 0 1 ∧ ¬ IsDRJCCFeasible Pset g 0 3) := by
  let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
  have h1 : P.real (jointSatisfiedEvent witnessG 1) = 1 / 2 := by
    have h0 : (0 : ℝ) ∈ jointSatisfiedEvent witnessG 1 :=
      (jointSatisfied_witnessG_iff 1 0).mpr (by norm_num)
    have h2 : (2 : ℝ) ∉ jointSatisfiedEvent witnessG 1 := fun h ↦ by
      linarith [(jointSatisfied_witnessG_iff 1 2).mp h]
    simp [P, Measure.real, Measure.dirac_apply' _ (measurableSet_witnessG 1), h0, h2]
  have h5 : P.real (jointSatisfiedEvent witnessG 5) = 0 := by
    have h0 : (0 : ℝ) ∉ jointSatisfiedEvent witnessG 5 := fun h ↦ by
      linarith [(jointSatisfied_witnessG_iff 5 0).mp h]
    have h2 : (2 : ℝ) ∉ jointSatisfiedEvent witnessG 5 := fun h ↦ by
      linarith [(jointSatisfied_witnessG_iff 5 2).mp h]
    simp [P, Measure.real, Measure.dirac_apply' _ (measurableSet_witnessG 5), h0, h2]
  refine ⟨P, {Measure.dirac 0, Measure.dirac 1}, witnessG,
    ⟨by simp [h1]; norm_num, by simp [h5]; norm_num⟩,
    ⟨⟨by norm_num, by norm_num, by simp [h1]; norm_num⟩, fun ⟨_, hle, _⟩ ↦ by simp at hle⟩,
    ⟨fun Q hQ ↦ ?_, fun h ↦ ?_⟩⟩
  · rcases hQ with rfl | rfl
    · have h0 : (0 : ℝ) ∈ jointSatisfiedEvent witnessG 1 :=
        (jointSatisfied_witnessG_iff 1 0).mpr (by norm_num)
      simp [Measure.real, h0]
    · have h1' : (1 : ℝ) ∈ jointSatisfiedEvent witnessG 1 :=
        (jointSatisfied_witnessG_iff 1 1).mpr (by norm_num)
      simp [Measure.real, h1']
  · have hP := h (Measure.dirac 0) (Or.inl rfl)
    have h0 : (0 : ℝ) ∉ jointSatisfiedEvent witnessG 3 := fun hm ↦ by
      linarith [(jointSatisfied_witnessG_iff 3 0).mp hm]
    simp [Measure.real, h0] at hP; norm_num at hP

/-- Positive and negative witnesses for `IsSampleJCCFeasible`, `IsSampleSJCCLevelFeasible`,
`IsBilevelLowerFeasible`, `IsMeasureBilevelLowerFeasible`, `IsALSOXLowerFeasible`, and
`IsALSOXFeasible` (including genuine `alsoxObj` optimality). -/
theorem exists_sample_bilevel_alsox_witnesses :
    ∃ (g : Fin 2 → ℝ → ℝ → ℝ) (ξ : Fin 2 → ℝ) (sNeg : Fin 2 → ℝ),
      (IsSampleJCCFeasible g ξ (1 / 2) 1 ∧ ¬ IsSampleJCCFeasible g ξ 0 1) ∧
      (IsSampleSJCCLevelFeasible (Set.Ici (0 : ℝ)) id g ξ (1 / 2) 1 1 ∧
        ¬ IsSampleSJCCLevelFeasible (Set.Ici (0 : ℝ)) id g ξ (1 / 2) 0 1) ∧
      (IsBilevelLowerFeasible (Set.Ici (0 : ℝ)) id g ξ (1 / 2) 1 1
          (tightSlack g 1 ξ) (tightActivation g 1 ξ) ∧
        ¬ IsBilevelLowerFeasible (Set.Ici (0 : ℝ)) id g ξ (1 / 2) 1 1 sNeg (fun _ ↦ 1)) ∧
      (IsMeasureBilevelLowerFeasible (Measure.dirac (0 : ℝ)) (Set.Ici (0 : ℝ)) id g 0 1 1
          (fun y ↦ tightSlack g 1 (fun _ : Fin 1 ↦ y) 0) (fun _ ↦ 1) ∧
        ¬ IsMeasureBilevelLowerFeasible (Measure.dirac (0 : ℝ)) (Set.Ici (0 : ℝ)) id g 0 1 (-1)
          (fun y ↦ tightSlack g (-1) (fun _ : Fin 1 ↦ y) 0) (fun _ ↦ 1)) ∧
      (IsALSOXLowerFeasible (Set.Ici (0 : ℝ)) id g ξ 1 1 (tightSlack g 1 ξ) ∧
        ¬ IsALSOXLowerFeasible (Set.Ici (0 : ℝ)) id g ξ 1 1 sNeg) ∧
      (IsALSOXFeasible (Set.Ici (0 : ℝ)) id g ξ (1 / 2) 1 1 (tightSlack g 1 ξ) ∧
        ¬ IsALSOXFeasible (Set.Ici (0 : ℝ)) id g ξ 0 1 1 (tightSlack g 1 ξ)) := by
  let ξ : Fin 2 → ℝ := ![1, 4]; let sNeg : Fin 2 → ℝ := fun _ ↦ -1
  have hrate : sampleJCCRate witnessG 1 ξ = 1 / 2 := by
    have hj1 : (ξ 0) ∈ jointSatisfiedEvent witnessG 1 :=
      (jointSatisfied_witnessG_iff 1 1).mpr (by norm_num)
    have hnj4 : (ξ 1) ∉ jointSatisfiedEvent witnessG 1 := fun h ↦ by
      linarith [(jointSatisfied_witnessG_iff 1 4).mp h]
    rw [sampleJCCRate_def, Fin.sum_univ_two, Set.indicator_of_mem hj1,
      Set.indicator_of_notMem hnj4]; norm_num
  have hfeas : IsSampleSJCCLevelFeasible (Set.Ici (0 : ℝ)) id witnessG ξ (1 / 2) 1 1 :=
    ⟨by norm_num, by norm_num, by rw [isSampleJCCFeasible_iff, hrate]; norm_num⟩
  have hopt : IsALSOXLowerOptimal (Set.Ici (0 : ℝ)) id witnessG ξ 1 1
      (tightSlack witnessG 1 ξ) := by
    refine ⟨isALSOXLowerFeasible_tightSlack (by norm_num) (by norm_num), fun x' s' h' ↦ ?_⟩
    have hts0 : tightSlack witnessG 1 ξ 0 = 0 :=
      (tightSlack_eq_zero_iff_jointSatisfied witnessG 1 ξ 0).mpr
        ((jointSatisfied_witnessG_iff 1 1).mpr (by norm_num))
    have hts1 : tightSlack witnessG 1 ξ 1 ≤ 3 :=
      (tightSlack_le_iff witnessG 1 ξ 1 3).mpr ⟨by norm_num, fun j ↦ by
        fin_cases j <;> simp [witnessG, ξ] <;> norm_num⟩
    have hs'0 : 0 ≤ s' 0 := h'.2.2.1 0
    have hs'1 : 3 ≤ s' 1 := by
      have hg1 : witnessG 0 x' (ξ 1) ≤ s' 1 := h'.2.2.2 1 0
      have hx' : x' ≤ 1 := h'.2.1
      simp only [witnessG, ξ, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte] at hg1
      linarith
    rw [alsoxObj_def, alsoxObj_def, Fin.sum_univ_two, Fin.sum_univ_two]
    linarith
  refine ⟨witnessG, ξ, sNeg, ⟨hfeas.2.2, by rw [isSampleJCCFeasible_iff, hrate]; norm_num⟩,
    ⟨hfeas, fun ⟨_, hle, _⟩ ↦ by simp at hle; norm_num at hle⟩,
    ⟨isBilevelLowerFeasible_tightSlack hfeas,
      fun ⟨_, _, hs, _⟩ ↦ by have := hs 0; simp [sNeg] at this; norm_num at this⟩,
    ⟨⟨by norm_num, by norm_num, fun y ↦ tightSlack_nonneg witnessG 1 (fun _ : Fin 1 ↦ y) 0,
        fun _ ↦ ⟨zero_le_one, le_rfl⟩, integrable_const 1, integrable_dirac (by norm_num),
        by simp, fun y j ↦ le_tightSlack witnessG 1 (fun _ : Fin 1 ↦ y) 0 j⟩,
      fun ⟨hx, _⟩ ↦ by simp at hx; norm_num at hx⟩,
    ⟨isALSOXLowerFeasible_tightSlack (by norm_num) (by norm_num),
      fun ⟨_, _, hs, _⟩ ↦ by have := hs 0; simp [sNeg] at this; norm_num at this⟩,
    ⟨⟨hopt, by rw [zeroSlackRate_tightSlack, hrate]; norm_num⟩,
      fun ⟨_, hz⟩ ↦ by rw [zeroSlackRate_tightSlack, hrate] at hz; norm_num at hz⟩⟩

/-- Positive, negative, and weak-vs-strict separation witnesses for `IsSampleCVaRFeasible` and
`IsStrictSampleCVaRFeasible`. -/
theorem exists_isSampleCVaRFeasible_witnesses :
    ∃ (g : Fin 1 → ℝ → ℝ → ℝ) (ξ : Fin 2 → ℝ),
      IsStrictSampleCVaRFeasible g ξ (1 / 2) 1 ∧ ¬ IsSampleCVaRFeasible g ξ (1 / 2) (-1) ∧
      IsSampleCVaRFeasible g ξ (1 / 2) 0 ∧ ¬ IsStrictSampleCVaRFeasible g ξ (1 / 2) 0 := by
  let g : Fin 1 → ℝ → ℝ → ℝ := fun _ x ξ' ↦ ξ' - x; let ξ : Fin 2 → ℝ := ![0, 0]
  refine ⟨g, ξ, ⟨by norm_num, -1, by simp [g, ξ, Fin.sum_univ_two]⟩,
    not_isSampleCVaRFeasible_of_pos_single_sample_avg (by norm_num) 0
      (by simp [g, ξ, Fin.sum_univ_two]) (by norm_num),
    ⟨by norm_num, 0, by simp [g, ξ, Fin.sum_univ_two]⟩, ?_⟩
  rintro ⟨_, β, hβ⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, g, ξ, zero_sub, sub_zero,
    Real.coe_toNNReal'] at hβ
  rcases le_or_gt β 0 with h0 | h0
  · rw [max_eq_left (neg_nonneg.mpr h0)] at hβ; linarith
  · rw [max_eq_right (neg_nonpos.mpr h0.le)] at hβ; linarith

/-- Separation witness: on samples `![1, 2, 3, 4, 5]` with affine constraints
`ξ_i ≤ x ≤ ξ_i + 2`, `(3, tightSlack g 3 ξ)` minimizes `alsoxObj` over all lower-level
feasible pairs at level `f = 3` and is genuinely ALSO-X feasible at `ε = 2 / 5`, whereas sample
CVaR is infeasible for every `x : ℝ` and `ε ≤ 1`. -/
theorem exists_isALSOXFeasible_and_not_isSampleCVaRFeasible :
    ∃ (g : Fin 2 → ℝ → ℝ → ℝ) (ξ : Fin 5 → ℝ),
      IsALSOXFeasible Set.univ id g ξ (2 / 5) 3 3 (tightSlack g 3 ξ) ∧
      ∀ x : ℝ, ∀ ε ≤ 1, ¬ IsSampleCVaRFeasible g ξ ε x := by
  let ξ : Fin 5 → ℝ := ![1, 2, 3, 4, 5]
  have hrate : sampleJCCRate witnessG 3 ξ = 3 / 5 := by
    have h0 : (ξ 0) ∈ jointSatisfiedEvent witnessG 3 :=
      (jointSatisfied_witnessG_iff 3 1).mpr (by norm_num)
    have h1 : (ξ 1) ∈ jointSatisfiedEvent witnessG 3 :=
      (jointSatisfied_witnessG_iff 3 2).mpr (by norm_num)
    have h2 : (ξ 2) ∈ jointSatisfiedEvent witnessG 3 :=
      (jointSatisfied_witnessG_iff 3 3).mpr (by norm_num)
    have h3 : (ξ 3) ∉ jointSatisfiedEvent witnessG 3 := fun h ↦ by
      linarith [(jointSatisfied_witnessG_iff 3 4).mp h]
    have h4 : (ξ 4) ∉ jointSatisfiedEvent witnessG 3 := fun h ↦ by
      linarith [(jointSatisfied_witnessG_iff 3 5).mp h]
    rw [sampleJCCRate_def, Fin.sum_univ_five, Set.indicator_of_mem h0, Set.indicator_of_mem h1,
      Set.indicator_of_mem h2, Set.indicator_of_notMem h3, Set.indicator_of_notMem h4]; norm_num
  have hopt : IsALSOXLowerOptimal Set.univ id witnessG ξ 3 3 (tightSlack witnessG 3 ξ) := by
    refine ⟨isALSOXLowerFeasible_tightSlack (mem_univ _) le_rfl, fun x' s' h' ↦ ?_⟩
    have hts0 : tightSlack witnessG 3 ξ 0 = 0 :=
      (tightSlack_eq_zero_iff_jointSatisfied witnessG 3 ξ 0).mpr
        ((jointSatisfied_witnessG_iff 3 1).mpr (by norm_num))
    have hts1 : tightSlack witnessG 3 ξ 1 = 0 :=
      (tightSlack_eq_zero_iff_jointSatisfied witnessG 3 ξ 1).mpr
        ((jointSatisfied_witnessG_iff 3 2).mpr (by norm_num))
    have hts2 : tightSlack witnessG 3 ξ 2 = 0 :=
      (tightSlack_eq_zero_iff_jointSatisfied witnessG 3 ξ 2).mpr
        ((jointSatisfied_witnessG_iff 3 3).mpr (by norm_num))
    have hts3 : tightSlack witnessG 3 ξ 3 ≤ 1 :=
      (tightSlack_le_iff witnessG 3 ξ 3 1).mpr ⟨by norm_num, fun j ↦ by
        fin_cases j <;> simp [witnessG, ξ] <;> norm_num⟩
    have hts4 : tightSlack witnessG 3 ξ 4 ≤ 2 :=
      (tightSlack_le_iff witnessG 3 ξ 4 2).mpr ⟨by norm_num, fun j ↦ by
        fin_cases j <;> simp [witnessG, ξ] <;> norm_num⟩
    have hs'0 : 0 ≤ s' 0 := h'.2.2.1 0
    have hs'1 : 0 ≤ s' 1 := h'.2.2.1 1
    have hs'2 : 0 ≤ s' 2 := h'.2.2.1 2
    have hx' : x' ≤ 3 := h'.2.1
    have hs'3 : 1 ≤ s' 3 := by
      have hg3 : witnessG 0 x' (ξ 3) ≤ s' 3 := h'.2.2.2 3 0
      simp only [witnessG, ξ, Matrix.cons_val, ↓reduceIte] at hg3
      linarith
    have hs'4 : 2 ≤ s' 4 := by
      have hg4 : witnessG 0 x' (ξ 4) ≤ s' 4 := h'.2.2.2 4 0
      simp only [witnessG, ξ, Matrix.cons_val, ↓reduceIte] at hg4
      linarith
    rw [alsoxObj_def, alsoxObj_def, Fin.sum_univ_five, Fin.sum_univ_five]
    linarith
  refine ⟨witnessG, ξ, ⟨hopt, by rw [zeroSlackRate_tightSlack, hrate]; norm_num⟩,
    fun x ε hε1 ↦ ?_⟩
  rcases le_or_gt x 4 with hx | hx
  · let j : Fin 5 → Fin 2 := ![1, 1, 0, 0, 0]
    refine not_isSampleCVaRFeasible_of_pos_sample_avg (by norm_num)
      (a := fun i ↦ witnessG (j i) x (ξ i)) (fun i ↦ ⟨j i, le_rfl⟩) ?_ hε1
    have : ∑ i : Fin 5, witnessG (j i) x (ξ i) = 5 - x := by
      simp [j, witnessG, ξ, Fin.sum_univ_five]; ring
    rw [this]; linarith
  · let j : Fin 5 → Fin 2 := ![1, 1, 1, 0, 0]
    refine not_isSampleCVaRFeasible_of_pos_sample_avg (by norm_num)
      (a := fun i ↦ witnessG (j i) x (ξ i)) (fun i ↦ ⟨j i, le_rfl⟩) ?_ hε1
    have : ∑ i : Fin 5, witnessG (j i) x (ξ i) = x - 3 := by
      simp [j, witnessG, ξ, Fin.sum_univ_five]; ring
    rw [this]; linarith

/-- Strict conservativeness of true ALSO-X relative to sample-SJCC: on `Fin 3` with convex affine
constraints `x - 1`, `x - 1`, `10 - 3 * x`, `x = 1` is sample-SJCC level-feasible at `ε = 1 / 3`
and `f = 0`, whereas no pair `(x, s)` is ALSO-X feasible because `alsoxObj` optimality forces
`s 0 ≠ 0` and `s 1 ≠ 0`, yielding `zeroSlackRate s ≤ 1 / 3 < 2 / 3`. -/
theorem exists_isSampleSJCCLevelFeasible_and_not_exists_isALSOXFeasible :
    ∃ (g : Fin 1 → ℝ → ℝ → ℝ) (ξ : Fin 3 → ℝ),
      (∀ i j, ConvexOn ℝ Set.univ (fun x ↦ g j x (ξ i))) ∧
      (∃ x : ℝ, IsSampleSJCCLevelFeasible Set.univ (fun _ ↦ 0) g ξ (1 / 3) 0 x) ∧
      (∀ (x : ℝ) (s : Fin 3 → ℝ),
        ¬ IsALSOXFeasible Set.univ (fun _ ↦ 0) g ξ (1 / 3) 0 x s) := by
  let g : Fin 1 → ℝ → ℝ → ℝ := fun _ x y ↦ if y = 0 then x - 1 else 10 - 3 * x
  let ξ : Fin 3 → ℝ := ![0, 0, 1]
  refine ⟨g, ξ, fun i j ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩,
    ⟨1, mem_univ _, le_rfl, ?_⟩, fun x s h ↦ ?_⟩
  · dsimp only [g]; split_ifs <;> simp only [smul_eq_mul] <;> nlinarith
  · have h0 : (ξ 0) ∈ jointSatisfiedEvent g 1 := fun j ↦ by simp [g, ξ]
    have h1 : (ξ 1) ∈ jointSatisfiedEvent g 1 := fun j ↦ by simp [g, ξ]
    have h2 : (ξ 2) ∉ jointSatisfiedEvent g 1 := fun hm ↦ by
      have := hm 0; simp [g, ξ] at this; linarith
    rw [isSampleJCCFeasible_iff, sampleJCCRate_def, Fin.sum_univ_three,
      Set.indicator_of_mem h0, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    norm_num
  · have hcomp : alsoxObj s ≤ alsoxObj (tightSlack g (10 / 3) ξ) :=
      h.1.2 (10 / 3) (tightSlack g (10 / 3) ξ)
        (isALSOXLowerFeasible_tightSlack (mem_univ _) le_rfl)
    have hts0 : tightSlack g (10 / 3) ξ 0 ≤ 7 / 3 :=
      (tightSlack_le_iff g (10 / 3) ξ 0 (7 / 3)).mpr ⟨by norm_num, fun j ↦ by
        simp [g, ξ]; norm_num⟩
    have hts1 : tightSlack g (10 / 3) ξ 1 ≤ 7 / 3 :=
      (tightSlack_le_iff g (10 / 3) ξ 1 (7 / 3)).mpr ⟨by norm_num, fun j ↦ by
        simp [g, ξ]; norm_num⟩
    have hts2 : tightSlack g (10 / 3) ξ 2 ≤ 0 :=
      (tightSlack_le_iff g (10 / 3) ξ 2 0).mpr ⟨le_rfl, fun j ↦ by simp [g, ξ]; norm_num⟩
    have hsum_s : s 0 + s 1 + s 2 ≤ 14 / 3 := by
      rw [alsoxObj_def, alsoxObj_def, Fin.sum_univ_three, Fin.sum_univ_three] at hcomp
      linarith
    have hs0_nn : 0 ≤ s 0 := h.1.1.2.2.1 0
    have hs1_nn : 0 ≤ s 1 := h.1.1.2.2.1 1
    have hg0 : x - 1 ≤ s 0 := by simpa [g, ξ] using h.1.1.2.2.2 0 0
    have hg1 : x - 1 ≤ s 1 := by simpa [g, ξ] using h.1.1.2.2.2 1 0
    have hg2 : 10 - 3 * x ≤ s 2 := by simpa [g, ξ] using h.1.1.2.2.2 2 0
    have hs0_ne : s 0 ≠ 0 := fun h0 ↦ by linarith
    have hs1_ne : s 1 ≠ 0 := fun h1 ↦ by linarith
    have hz := h.2
    rw [zeroSlackRate_def, Fin.sum_univ_three] at hz
    simp only [hs0_ne, hs1_ne, ↓reduceIte, zero_add] at hz
    split_ifs at hz <;> linarith
end Witnesses

end ChanceConstrained
