module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Proper Orthogonal Decomposition Foundations in Hilbert Spaces

Foundational numerical analysis infrastructure for Proper Orthogonal Decomposition (POD)
over arbitrary real inner product and Hilbert spaces:

1. **Parametric equations and solution sets**: `IsParametricSolution`,
   `IsParametricSolutionFamily`, `parametricSolutionFiber`, and `parametricSolutionSet`.
2. **Bochner trajectory space $\mathcal{L}^2([0, T]; H)$**: `trajectoryL2NormSq`,
   `trajectoryL2Norm`, `trajectoryL2Inner`, `IsTrajectoryL2`, interval-integral identification,
   continuity membership, algebraic closure, Pythagorean identities, Cauchy–Schwarz, and
   triangle inequality.
3. **$d$-mode POD orthogonal projection $\Pi^d(\phi)$**: `podProject`, `podProjectLM`,
   `podProjectCLM`, `podSubspace`, self-adjointness, and under `Orthonormal ℝ ϕ`: idempotence,
   Parseval and residual identities, orthogonal Pythagorean decompositions, best-approximation
   optimality, Bessel's inequality, contraction bounds, and integrated trajectory residual.
4. **Continuous POD covariance operator $\mathbf{C}$ and optimality**: `continuousPodError`,
   `continuousPodOperator`, `IsPodEigenpair`, double-integral quadratic form, symmetry, PSD,
   Rayleigh eigenvalue characterization, POD error identities, and optimality equivalence.
5. **POD projection residual time-derivative calculus**: `HasDerivAt` rules for `podProject`,
   the residual, and its squared norm, plus orthogonality simplification and derivative bounds.

## Main declarations

- Parametric: `PaperLib.ReducedOrder.IsParametricSolution`,
  `PaperLib.ReducedOrder.IsParametricSolutionFamily`,
  `PaperLib.ReducedOrder.parametricSolutionFiber`, `PaperLib.ReducedOrder.parametricSolutionSet`,
  `PaperLib.ReducedOrder.exists_isParametricSolution_and_not_isParametricSolution`,
  `PaperLib.ReducedOrder.exists_isParametricSolutionFamily_and_not_isParametricSolutionFamily`.
- Trajectory $\mathcal{L}^2$: `PaperLib.ReducedOrder.trajectoryL2NormSq`,
  `PaperLib.ReducedOrder.trajectoryL2Norm`, `PaperLib.ReducedOrder.trajectoryL2Inner`,
  `PaperLib.ReducedOrder.IsTrajectoryL2`, `PaperLib.ReducedOrder.isTrajectoryL2_iff_memLp`,
  `PaperLib.ReducedOrder.sq_trajectoryL2Norm`,
  `PaperLib.ReducedOrder.trajectoryL2NormSq_eq_intervalIntegral`,
  `PaperLib.ReducedOrder.isTrajectoryL2_of_continuousOn`,
  `PaperLib.ReducedOrder.isTrajectoryL2_of_continuous`,
  `PaperLib.ReducedOrder.IsTrajectoryL2.add`, `PaperLib.ReducedOrder.IsTrajectoryL2.sub`,
  `PaperLib.ReducedOrder.trajectoryL2NormSq_add`,
  `PaperLib.ReducedOrder.trajectoryL2NormSq_add_of_ortho`,
  `PaperLib.ReducedOrder.trajectoryL2NormSq_add_of_pointwise_ortho`,
  `PaperLib.ReducedOrder.sq_trajectoryL2Inner_le`, `PaperLib.ReducedOrder.abs_trajectoryL2Inner_le`,
  `PaperLib.ReducedOrder.trajectoryL2Norm_add_le`,
  `PaperLib.ReducedOrder.exists_isTrajectoryL2_and_not_isTrajectoryL2`.
- POD projection: `PaperLib.ReducedOrder.podProject`, `PaperLib.ReducedOrder.podProjectLM`,
  `PaperLib.ReducedOrder.podProjectCLM`, `PaperLib.ReducedOrder.podSubspace`,
  `PaperLib.ReducedOrder.podProject_mem_podSubspace`,
  `PaperLib.ReducedOrder.inner_podProject_left`, `PaperLib.ReducedOrder.inner_podProject_right`,
  `PaperLib.ReducedOrder.podProject_selfAdjoint`, `PaperLib.ReducedOrder.inner_podProject_basis`,
  `PaperLib.ReducedOrder.inner_sub_podProject_basis`, `PaperLib.ReducedOrder.podProject_idem`,
  `PaperLib.ReducedOrder.norm_podProject_sq`, `PaperLib.ReducedOrder.inner_podProject_sub_self`,
  `PaperLib.ReducedOrder.norm_sub_podProject_sq`, `PaperLib.ReducedOrder.norm_sub_sum_smul_sq`,
  `PaperLib.ReducedOrder.norm_sub_sum_smul_sq_eq_add_norm_sq`,
  `PaperLib.ReducedOrder.norm_sub_podProject_sq_le`,
  `PaperLib.ReducedOrder.norm_sub_podProject_le_of_mem_podSubspace`,
  `PaperLib.ReducedOrder.sum_sq_inner_le`, `PaperLib.ReducedOrder.norm_podProject_le`,
  `PaperLib.ReducedOrder.norm_sub_podProject_le`,
  `PaperLib.ReducedOrder.orthonormal_trajectoryL2NormSq_sub_podProject`.
- Continuous POD: `PaperLib.ReducedOrder.continuousPodError`,
  `PaperLib.ReducedOrder.continuousPodOperator`, `PaperLib.ReducedOrder.IsPodEigenpair`,
  `PaperLib.ReducedOrder.inner_continuousPodOperator_eq`,
  `PaperLib.ReducedOrder.continuousPodOperator_symm`,
  `PaperLib.ReducedOrder.inner_continuousPodOperator_self_nonneg`,
  `PaperLib.ReducedOrder.IsPodEigenpair.eigenvalue_eq_inner`,
  `PaperLib.ReducedOrder.IsPodEigenpair.eigenvalue_nonneg`,
  `PaperLib.ReducedOrder.orthonormal_continuousPodError_eq_sub_sum_inner`,
  `PaperLib.ReducedOrder.orthonormal_continuousPodError_eq_sub_sum_eigenvalue`,
  `PaperLib.ReducedOrder.orthonormal_continuousPodError_le_iff`,
  `PaperLib.ReducedOrder.exists_isPodEigenpair_and_not_isPodEigenpair_euclideanSpace_fin_two`.
- Derivative calculus: `PaperLib.ReducedOrder.hasDerivAt_podProject`,
  `PaperLib.ReducedOrder.hasDerivAt_sub_podProject`,
  `PaperLib.ReducedOrder.hasDerivAt_norm_sub_podProject_sq`,
  `PaperLib.ReducedOrder.orthonormal_inner_sub_podProject_sub_podProject`,
  `PaperLib.ReducedOrder.orthonormal_hasDerivAt_norm_sub_podProject_sq_eq`,
  `PaperLib.ReducedOrder.abs_two_mul_inner_sub_podProject_le_norm_residual`,
  `PaperLib.ReducedOrder.orthonormal_abs_two_mul_inner_sub_podProject_le_norm`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace PaperLib.ReducedOrder

/-! ### Parametric equations and solution sets -/

section ParametricEquations

variable {U Γ R : Type*} [Zero R]

/-- A state `u` solves the parametric equation `F u ξ = 0` at parameter `ξ`. -/
def IsParametricSolution (F : U → Γ → R) (u : U) (ξ : Γ) : Prop := F u ξ = 0

theorem isParametricSolution_def (F : U → Γ → R) (u : U) (ξ : Γ) :
    IsParametricSolution F u ξ ↔ F u ξ = 0 := Iff.rfl

@[simp, grind =] theorem isParametricSolution_iff (F : U → Γ → R) (u : U) (ξ : Γ) :
    IsParametricSolution F u ξ ↔ F u ξ = 0 := Iff.rfl

/-- A map `u : Γ → U` is a solution family on `S` when `F (u ξ) ξ = 0` for every `ξ ∈ S`. -/
def IsParametricSolutionFamily (F : U → Γ → R) (S : Set Γ) (u : Γ → U) : Prop :=
  ∀ ξ ∈ S, IsParametricSolution F (u ξ) ξ

theorem isParametricSolutionFamily_def (F : U → Γ → R) (S : Set Γ) (u : Γ → U) :
    IsParametricSolutionFamily F S u ↔ ∀ ξ ∈ S, IsParametricSolution F (u ξ) ξ := Iff.rfl

@[grind =] theorem isParametricSolutionFamily_iff (F : U → Γ → R) (S : Set Γ) (u : Γ → U) :
    IsParametricSolutionFamily F S u ↔ ∀ ξ ∈ S, F (u ξ) ξ = 0 := Iff.rfl

theorem IsParametricSolutionFamily.apply {F : U → Γ → R} {S : Set Γ} {u : Γ → U}
    (h : IsParametricSolutionFamily F S u) {ξ : Γ} (hξ : ξ ∈ S) :
    IsParametricSolution F (u ξ) ξ := h ξ hξ

theorem IsParametricSolutionFamily.mono {F : U → Γ → R} {S T : Set Γ} {u : Γ → U}
    (h : IsParametricSolutionFamily F S u) (hTS : T ⊆ S) :
    IsParametricSolutionFamily F T u := fun ξ hξ ↦ h ξ (hTS hξ)

/-- The fiber of all solutions `u` to `F u ξ = 0` at parameter `ξ`. -/
def parametricSolutionFiber (F : U → Γ → R) (ξ : Γ) : Set U := {u | IsParametricSolution F u ξ}

theorem parametricSolutionFiber_def (F : U → Γ → R) (ξ : Γ) :
    parametricSolutionFiber F ξ = {u | IsParametricSolution F u ξ} := by rfl

@[simp, grind =] theorem mem_parametricSolutionFiber_iff (F : U → Γ → R) (ξ : Γ) (u : U) :
    u ∈ parametricSolutionFiber F ξ ↔ F u ξ = 0 := Iff.rfl

/-- The parametric solution manifold `{u | ∃ ξ ∈ S, F u ξ = 0}` over `S`. -/
def parametricSolutionSet (F : U → Γ → R) (S : Set Γ) : Set U :=
  {u | ∃ ξ ∈ S, IsParametricSolution F u ξ}

theorem parametricSolutionSet_def (F : U → Γ → R) (S : Set Γ) :
    parametricSolutionSet F S = {u | ∃ ξ ∈ S, IsParametricSolution F u ξ} := by rfl

@[grind =] theorem mem_parametricSolutionSet_iff (F : U → Γ → R) (S : Set Γ) (u : U) :
    u ∈ parametricSolutionSet F S ↔ ∃ ξ ∈ S, F u ξ = 0 := Iff.rfl

/-- Every parameter fiber at `ξ ∈ S` is contained in the parametric solution set over `S`. -/
theorem parametricSolutionFiber_subset_parametricSolutionSet (F : U → Γ → R) {S : Set Γ} {ξ : Γ}
    (hξ : ξ ∈ S) : parametricSolutionFiber F ξ ⊆ parametricSolutionSet F S :=
  fun _ hu ↦ ⟨ξ, hξ, hu⟩

/-- Monotonicity of the parametric solution set with respect to the parameter domain. -/
theorem parametricSolutionSet_mono (F : U → Γ → R) {S T : Set Γ} (hST : S ⊆ T) :
    parametricSolutionSet F S ⊆ parametricSolutionSet F T :=
  fun _ ⟨ξ, hξ, hu⟩ ↦ ⟨ξ, hST hξ, hu⟩

/-- Every value `u ξ` (`ξ ∈ S`) of a solution family lies in the parametric solution set. -/
theorem IsParametricSolutionFamily.mem_parametricSolutionSet {F : U → Γ → R} {S : Set Γ}
    {u : Γ → U} (h : IsParametricSolutionFamily F S u) {ξ : Γ} (hξ : ξ ∈ S) :
    u ξ ∈ parametricSolutionSet F S := ⟨ξ, hξ, h ξ hξ⟩

/-- Positive and negative witnesses for `IsParametricSolution` on any nontrivial additive group. -/
theorem exists_isParametricSolution_and_not_isParametricSolution
    {G : Type*} [AddGroup G] [Nontrivial G] :
    ∃ (F : G → G → G) (u₁ u₂ ξ : G),
      IsParametricSolution F u₁ ξ ∧ ¬ IsParametricSolution F u₂ ξ := by
  obtain ⟨c, hc⟩ := exists_ne (0 : G)
  exact ⟨fun u ξ ↦ u - ξ, 0, c, 0, by simp, by simp [hc]⟩

/-- Positive and negative witnesses for `IsParametricSolutionFamily` on any nontrivial additive
group. -/
theorem exists_isParametricSolutionFamily_and_not_isParametricSolutionFamily
    {G : Type*} [AddGroup G] [Nontrivial G] :
    ∃ (F : G → G → G) (S : Set G) (u₁ u₂ : G → G),
      S.Nonempty ∧ IsParametricSolutionFamily F S u₁ ∧
        ¬ IsParametricSolutionFamily F S u₂ := by
  obtain ⟨c, hc⟩ := exists_ne (0 : G)
  refine ⟨fun u ξ ↦ u - ξ, Set.univ, id, fun ξ ↦ ξ + c, Set.univ_nonempty, fun _ _ ↦ by simp, ?_⟩
  intro h; have h0 := h 0 (Set.mem_univ 0); simp [hc] at h0

end ParametricEquations

/-! ### Bochner trajectory space $\mathcal{L}^2([0, T]; H)$ -/

section TrajectoryL2

variable {H : Type*} [NormedAddCommGroup H]

/-- The squared Bochner $\mathcal{L}^2([0, T]; H)$ norm $\int_0^T \|u(t)\|^2 \, dt$. -/
noncomputable def trajectoryL2NormSq (T : ℝ) (u : ℝ → H) : ℝ := ∫ t in Set.Icc 0 T, ‖u t‖ ^ 2

theorem trajectoryL2NormSq_def (T : ℝ) (u : ℝ → H) :
    trajectoryL2NormSq T u = ∫ t in Set.Icc 0 T, ‖u t‖ ^ 2 := by rfl

/-- The Bochner $\mathcal{L}^2([0, T]; H)$ norm $\left(\int_0^T \|u(t)\|^2 \, dt\right)^{1/2}$. -/
noncomputable def trajectoryL2Norm (T : ℝ) (u : ℝ → H) : ℝ := Real.sqrt (trajectoryL2NormSq T u)

theorem trajectoryL2Norm_def (T : ℝ) (u : ℝ → H) :
    trajectoryL2Norm T u = Real.sqrt (trajectoryL2NormSq T u) := by rfl

/-- Square-integrability predicate for trajectories in $\mathcal{L}^2([0, T]; H)$:
a.e. strong measurability of `u` and Lebesgue integrability of `t ↦ ‖u t‖ ^ 2` on `[0, T]`
(equivalently `MemLp u 2 (volume.restrict (Set.Icc 0 T))`). -/
def IsTrajectoryL2 (T : ℝ) (u : ℝ → H) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)) ∧
    IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Set.Icc 0 T) volume

theorem isTrajectoryL2_def (T : ℝ) (u : ℝ → H) :
    IsTrajectoryL2 T u ↔
      AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)) ∧
        IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Set.Icc 0 T) volume := Iff.rfl

@[simp, grind =] theorem isTrajectoryL2_iff (T : ℝ) (u : ℝ → H) :
    IsTrajectoryL2 T u ↔
      AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)) ∧
        IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Set.Icc 0 T) volume := Iff.rfl

/-- Equivalence of `IsTrajectoryL2 T u` with Mathlib's `MemLp u 2 (volume.restrict (Set.Icc 0 T))`.
-/
theorem isTrajectoryL2_iff_memLp (T : ℝ) (u : ℝ → H) :
    IsTrajectoryL2 T u ↔ MemLp u 2 (volume.restrict (Set.Icc 0 T)) :=
  ⟨fun ⟨hm, hi⟩ ↦ (memLp_two_iff_integrable_sq_norm hm).mpr hi,
    fun h ↦
      ⟨h.aestronglyMeasurable, (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h⟩⟩

theorem IsTrajectoryL2.aestronglyMeasurable {T : ℝ} {u : ℝ → H} (hu : IsTrajectoryL2 T u) :
    AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)) := hu.1

theorem IsTrajectoryL2.integrableOn_norm_sq {T : ℝ} {u : ℝ → H} (hu : IsTrajectoryL2 T u) :
    IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Set.Icc 0 T) volume := hu.2

/-- Nonnegativity of the squared trajectory $\mathcal{L}^2$ norm. -/
theorem trajectoryL2NormSq_nonneg (T : ℝ) (u : ℝ → H) : 0 ≤ trajectoryL2NormSq T u :=
  MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of the trajectory $\mathcal{L}^2$ norm. -/
theorem trajectoryL2Norm_nonneg (T : ℝ) (u : ℝ → H) : 0 ≤ trajectoryL2Norm T u :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem sq_trajectoryL2Norm (T : ℝ) (u : ℝ → H) :
    trajectoryL2Norm T u ^ 2 = trajectoryL2NormSq T u :=
  Real.sq_sqrt (trajectoryL2NormSq_nonneg T u)

/-- For `0 ≤ T`, `trajectoryL2NormSq` equals the interval integral over `0..T`. -/
theorem trajectoryL2NormSq_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T) (u : ℝ → H) :
    trajectoryL2NormSq T u = ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
  rw [trajectoryL2NormSq_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hT]

@[simp, grind =] theorem trajectoryL2NormSq_zero (T : ℝ) :
    trajectoryL2NormSq T (0 : ℝ → H) = 0 := by simp [trajectoryL2NormSq_def]

@[simp, grind =] theorem trajectoryL2Norm_zero (T : ℝ) :
    trajectoryL2Norm T (0 : ℝ → H) = 0 := by simp [trajectoryL2Norm_def]

@[simp, grind =] theorem trajectoryL2NormSq_neg (T : ℝ) (u : ℝ → H) :
    trajectoryL2NormSq T (-u) = trajectoryL2NormSq T u := by simp [trajectoryL2NormSq_def]

@[simp, grind =] theorem trajectoryL2Norm_neg (T : ℝ) (u : ℝ → H) :
    trajectoryL2Norm T (-u) = trajectoryL2Norm T u := by simp [trajectoryL2Norm_def]

@[simp, grind =] theorem trajectoryL2NormSq_smul [NormedSpace ℝ H] (T c : ℝ) (u : ℝ → H) :
    trajectoryL2NormSq T (c • u) = c ^ 2 * trajectoryL2NormSq T u := by
  simp only [trajectoryL2NormSq_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    MeasureTheory.integral_const_mul]

@[simp, grind =] theorem trajectoryL2Norm_smul [NormedSpace ℝ H] (T c : ℝ) (u : ℝ → H) :
    trajectoryL2Norm T (c • u) = |c| * trajectoryL2Norm T u := by
  rw [trajectoryL2Norm_def, trajectoryL2NormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, trajectoryL2Norm_def]

theorem isTrajectoryL2_zero (T : ℝ) : IsTrajectoryL2 T (0 : ℝ → H) :=
  ⟨aestronglyMeasurable_const, by simp⟩

theorem IsTrajectoryL2.neg {T : ℝ} {u : ℝ → H} (hu : IsTrajectoryL2 T u) :
    IsTrajectoryL2 T (-u) :=
  ⟨hu.1.neg, by simpa using hu.2⟩

theorem IsTrajectoryL2.smul [NormedSpace ℝ H] {T : ℝ} {u : ℝ → H}
    (hu : IsTrajectoryL2 T u) (c : ℝ) : IsTrajectoryL2 T (c • u) := by
  refine ⟨hu.1.const_smul c, ?_⟩
  have h : (fun t ↦ ‖(c • u) t‖ ^ 2) = fun t ↦ c ^ 2 * ‖u t‖ ^ 2 := by
    ext t; simp [norm_smul, mul_pow]
  rw [h]; exact hu.2.const_mul (c ^ 2)

/-- Every trajectory continuous on `[0, T]` belongs to $\mathcal{L}^2([0, T]; H)$. -/
theorem isTrajectoryL2_of_continuousOn {T : ℝ} {u : ℝ → H}
    (hu : ContinuousOn u (Set.Icc 0 T)) : IsTrajectoryL2 T u :=
  ⟨hu.aestronglyMeasurable measurableSet_Icc, (hu.norm.pow 2).integrableOn_Icc⟩

/-- Every globally continuous trajectory belongs to $\mathcal{L}^2([0, T]; H)$. -/
theorem isTrajectoryL2_of_continuous {T : ℝ} {u : ℝ → H} (hu : Continuous u) :
    IsTrajectoryL2 T u := isTrajectoryL2_of_continuousOn hu.continuousOn

/-- Closure of `IsTrajectoryL2` under pointwise addition on `[0, T]`. -/
theorem IsTrajectoryL2.add {T : ℝ} {u v : ℝ → H} (hu : IsTrajectoryL2 T u)
    (hv : IsTrajectoryL2 T v) : IsTrajectoryL2 T (u + v) := by
  have huv : AEStronglyMeasurable (u + v) (volume.restrict (Set.Icc 0 T)) := hu.1.add hv.1
  refine ⟨huv, (Integrable.add (hu.2.const_mul 2) (hv.2.const_mul 2)).mono' (huv.norm.pow 2)
    (Filter.Eventually.of_forall fun t ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]; dsimp only [Pi.add_apply]
  have hsq : ‖u t + v t‖ ^ 2 ≤ (‖u t‖ + ‖v t‖) ^ 2 := by
    nlinarith [norm_add_le (u t) (v t), norm_nonneg (u t + v t), norm_nonneg (u t),
      norm_nonneg (v t)]
  nlinarith [sq_nonneg (‖u t‖ - ‖v t‖)]

/-- Closure of `IsTrajectoryL2` under pointwise subtraction on `[0, T]`. -/
theorem IsTrajectoryL2.sub {T : ℝ} {u v : ℝ → H} (hu : IsTrajectoryL2 T u)
    (hv : IsTrajectoryL2 T v) : IsTrajectoryL2 T (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- Positive and negative witnesses for `IsTrajectoryL2` on any nontrivial real normed space:
a nonzero constant trajectory is in $\mathcal{L}^2([0, 1]; H)$, whereas
`t ↦ Real.sqrt t⁻¹ • v` is not square-integrable on `[0, 1]`. -/
theorem exists_isTrajectoryL2_and_not_isTrajectoryL2 [NormedSpace ℝ H] [Nontrivial H] :
    ∃ (u₁ u₂ : ℝ → H), IsTrajectoryL2 1 u₁ ∧ ¬ IsTrajectoryL2 1 u₂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨fun _ ↦ v, fun t ↦ Real.sqrt t⁻¹ • v, isTrajectoryL2_of_continuous continuous_const,
    fun h_int ↦ ?_⟩
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have h_ioc : IntegrableOn (fun t : ℝ ↦ t⁻¹ * ‖v‖ ^ 2) (Set.Ioc 0 1) volume :=
    (h_int.2.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t ht ↦ by
      dsimp only; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (inv_nonneg.mpr ht.1.le)]) measurableSet_Ioc
  have h_div : IntegrableOn (fun t : ℝ ↦ t⁻¹ * ‖v‖ ^ 2 / ‖v‖ ^ 2) (Set.Ioc 0 1) volume :=
    h_ioc.div_const (‖v‖ ^ 2)
  have h_iv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact h_div.congr_fun (fun t _ ↦ by dsimp only; field_simp [hv_sq]) measurableSet_Ioc
  rw [intervalIntegrable_inv_iff] at h_iv
  rcases h_iv with h_eq | h_nmem
  · norm_num at h_eq
  · exact h_nmem (by simp)

section Inner

variable [InnerProductSpace ℝ H]

/-- The Bochner $\mathcal{L}^2([0, T]; H)$ inner product
$\int_0^T \langle u(t), v(t) \rangle \, dt$. -/
noncomputable def trajectoryL2Inner (T : ℝ) (u v : ℝ → H) : ℝ :=
  ∫ t in Set.Icc 0 T, ⟪u t, v t⟫_ℝ

theorem trajectoryL2Inner_def (T : ℝ) (u v : ℝ → H) :
    trajectoryL2Inner T u v = ∫ t in Set.Icc 0 T, ⟪u t, v t⟫_ℝ := by rfl

/-- For `0 ≤ T`, `trajectoryL2Inner` coincides with the interval integral over `0..T`. -/
theorem trajectoryL2Inner_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T) (u v : ℝ → H) :
    trajectoryL2Inner T u v = ∫ t in (0 : ℝ)..T, ⟪u t, v t⟫_ℝ := by
  rw [trajectoryL2Inner_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hT]

@[simp, grind =] theorem trajectoryL2Inner_self (T : ℝ) (u : ℝ → H) :
    trajectoryL2Inner T u u = trajectoryL2NormSq T u := by
  simp only [trajectoryL2Inner_def, trajectoryL2NormSq_def, real_inner_self_eq_norm_sq]

/-- Symmetry of the trajectory $\mathcal{L}^2$ inner product. -/
theorem trajectoryL2Inner_comm (T : ℝ) (u v : ℝ → H) :
    trajectoryL2Inner T u v = trajectoryL2Inner T v u := by
  simp only [trajectoryL2Inner_def]; congr 1; ext t; exact real_inner_comm (v t) (u t)

@[simp, grind =] theorem trajectoryL2Inner_zero_left (T : ℝ) (v : ℝ → H) :
    trajectoryL2Inner T 0 v = 0 := by simp [trajectoryL2Inner_def]

@[simp, grind =] theorem trajectoryL2Inner_zero_right (T : ℝ) (u : ℝ → H) :
    trajectoryL2Inner T u 0 = 0 := by simp [trajectoryL2Inner_def]

@[simp, grind =] theorem trajectoryL2Inner_neg_left (T : ℝ) (u v : ℝ → H) :
    trajectoryL2Inner T (-u) v = -trajectoryL2Inner T u v := by
  simp [trajectoryL2Inner_def, MeasureTheory.integral_neg]

@[simp, grind =] theorem trajectoryL2Inner_neg_right (T : ℝ) (u v : ℝ → H) :
    trajectoryL2Inner T u (-v) = -trajectoryL2Inner T u v := by
  simp [trajectoryL2Inner_def, MeasureTheory.integral_neg]

@[simp, grind =] theorem trajectoryL2Inner_smul_left (T c : ℝ) (u v : ℝ → H) :
    trajectoryL2Inner T (c • u) v = c * trajectoryL2Inner T u v := by
  simp only [trajectoryL2Inner_def, Pi.smul_apply, real_inner_smul_left,
    MeasureTheory.integral_const_mul]

@[simp, grind =] theorem trajectoryL2Inner_smul_right (T c : ℝ) (u v : ℝ → H) :
    trajectoryL2Inner T u (c • v) = c * trajectoryL2Inner T u v := by
  simp only [trajectoryL2Inner_def, Pi.smul_apply, real_inner_smul_right,
    MeasureTheory.integral_const_mul]

/-- Pointwise inner products of $\mathcal{L}^2([0, T]; H)$ trajectories are integrable on `[0, T]`.
-/
theorem IsTrajectoryL2.integrableOn_inner {T : ℝ} {u v : ℝ → H} (hu : IsTrajectoryL2 T u)
    (hv : IsTrajectoryL2 T v) :
    IntegrableOn (fun t ↦ ⟪u t, v t⟫_ℝ) (Set.Icc 0 T) volume := by
  refine (Integrable.add hu.2 hv.2).mono' (hu.1.inner hv.1) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  nlinarith [abs_real_inner_le_norm (u t) (v t), sq_nonneg (‖u t‖ - ‖v t‖)]

/-- Polarization expansion of `trajectoryL2NormSq T (u + v)`. -/
theorem trajectoryL2NormSq_add {T : ℝ} {u v : ℝ → H} (hu : IsTrajectoryL2 T u)
    (hv : IsTrajectoryL2 T v) :
    trajectoryL2NormSq T (u + v) =
      trajectoryL2NormSq T u + 2 * trajectoryL2Inner T u v + trajectoryL2NormSq T v := by
  have huv := hu.integrableOn_inner hv
  have h_eq : (fun t ↦ ‖(u + v) t‖ ^ 2) = fun t ↦ ‖u t‖ ^ 2 + 2 * ⟪u t, v t⟫_ℝ + ‖v t‖ ^ 2 := by
    ext t; simp only [Pi.add_apply, norm_add_sq_real]
  have h12 : IntegrableOn (fun t ↦ ‖u t‖ ^ 2 + 2 * ⟪u t, v t⟫_ℝ) (Set.Icc 0 T) volume :=
    Integrable.add hu.2 (huv.const_mul 2)
  rw [trajectoryL2NormSq_def, h_eq, MeasureTheory.integral_add h12 hv.2,
    MeasureTheory.integral_add hu.2 (huv.const_mul 2), MeasureTheory.integral_const_mul]
  rfl

/-- Polarization expansion of `trajectoryL2NormSq T (u - v)`. -/
theorem trajectoryL2NormSq_sub {T : ℝ} {u v : ℝ → H} (hu : IsTrajectoryL2 T u)
    (hv : IsTrajectoryL2 T v) :
    trajectoryL2NormSq T (u - v) =
      trajectoryL2NormSq T u - 2 * trajectoryL2Inner T u v + trajectoryL2NormSq T v := by
  rw [sub_eq_add_neg, trajectoryL2NormSq_add hu hv.neg]
  simp [sub_eq_add_neg]

/-- Pythagorean identity for $\mathcal{L}^2([0, T]; H)$-orthogonal trajectories. -/
theorem trajectoryL2NormSq_add_of_ortho {T : ℝ} {u v : ℝ → H} (hu : IsTrajectoryL2 T u)
    (hv : IsTrajectoryL2 T v) (h_orth : trajectoryL2Inner T u v = 0) :
    trajectoryL2NormSq T (u + v) = trajectoryL2NormSq T u + trajectoryL2NormSq T v := by
  rw [trajectoryL2NormSq_add hu hv, h_orth, mul_zero, add_zero]

/-- Pythagorean identity for pointwise orthogonal trajectories on `[0, T]`. -/
theorem trajectoryL2NormSq_add_of_pointwise_ortho {T : ℝ} {u v : ℝ → H} (hu : IsTrajectoryL2 T u)
    (hv : IsTrajectoryL2 T v) (h_orth : ∀ t ∈ Set.Icc 0 T, ⟪u t, v t⟫_ℝ = 0) :
    trajectoryL2NormSq T (u + v) = trajectoryL2NormSq T u + trajectoryL2NormSq T v :=
  trajectoryL2NormSq_add_of_ortho hu hv
    (by rw [trajectoryL2Inner_def, MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero h_orth])

/-- Squared Cauchy–Schwarz inequality for $\mathcal{L}^2([0, T]; H)$ trajectories. -/
theorem sq_trajectoryL2Inner_le {T : ℝ} {u v : ℝ → H} (hu : IsTrajectoryL2 T u)
    (hv : IsTrajectoryL2 T v) :
    trajectoryL2Inner T u v ^ 2 ≤ trajectoryL2NormSq T u * trajectoryL2NormSq T v := by
  have hquad : ∀ c : ℝ, 0 ≤ trajectoryL2NormSq T u + 2 * c * trajectoryL2Inner T u v +
      c ^ 2 * trajectoryL2NormSq T v := fun c ↦ by
    have h0 : 0 ≤ trajectoryL2NormSq T (u + c • v) := trajectoryL2NormSq_nonneg T _
    rw [trajectoryL2NormSq_add hu (hv.smul c), trajectoryL2Inner_smul_right,
      trajectoryL2NormSq_smul] at h0
    linarith
  set a := trajectoryL2NormSq T v; set b := trajectoryL2Inner T u v
  set d := trajectoryL2NormSq T u
  have ha : 0 ≤ a := trajectoryL2NormSq_nonneg T v
  rcases ha.eq_or_lt with ha0 | ha_pos
  · have hb0 : b = 0 := by
      by_contra hb_ne
      have h1 := hquad (-(d + 1) / (2 * b)); rw [← ha0] at h1
      have h2 : 2 * (-(d + 1) / (2 * b)) * b = -(d + 1) := by field_simp [hb_ne]
      linarith
    rw [hb0, zero_pow two_ne_zero]
    exact mul_nonneg (trajectoryL2NormSq_nonneg T u) ha
  · have hmin := hquad (-b / a)
    have h_alg : d + 2 * (-b / a) * b + (-b / a) ^ 2 * a = (d * a - b ^ 2) / a := by
      field_simp [ne_of_gt ha_pos]; ring
    rw [h_alg, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hneg⟩ <;> linarith

/-- Cauchy–Schwarz inequality for the Bochner trajectory inner product. -/
theorem abs_trajectoryL2Inner_le {T : ℝ} {u v : ℝ → H} (hu : IsTrajectoryL2 T u)
    (hv : IsTrajectoryL2 T v) :
    |trajectoryL2Inner T u v| ≤ trajectoryL2Norm T u * trajectoryL2Norm T v := by
  have hsq := sq_trajectoryL2Inner_le hu hv
  have h_rhs : (trajectoryL2Norm T u * trajectoryL2Norm T v) ^ 2 =
      trajectoryL2NormSq T u * trajectoryL2NormSq T v := by
    rw [mul_pow, sq_trajectoryL2Norm, sq_trajectoryL2Norm]
  rw [← h_rhs] at hsq
  nlinarith [sq_abs (trajectoryL2Inner T u v), abs_nonneg (trajectoryL2Inner T u v),
    mul_nonneg (trajectoryL2Norm_nonneg T u) (trajectoryL2Norm_nonneg T v)]

/-- Triangle inequality for the Bochner $\mathcal{L}^2([0, T]; H)$ trajectory norm. -/
theorem trajectoryL2Norm_add_le {T : ℝ} {u v : ℝ → H} (hu : IsTrajectoryL2 T u)
    (hv : IsTrajectoryL2 T v) :
    trajectoryL2Norm T (u + v) ≤ trajectoryL2Norm T u + trajectoryL2Norm T v := by
  have h_sq_le : trajectoryL2NormSq T (u + v) ≤
      (trajectoryL2Norm T u + trajectoryL2Norm T v) ^ 2 := by
    rw [trajectoryL2NormSq_add hu hv, add_sq, sq_trajectoryL2Norm, sq_trajectoryL2Norm]
    linarith [(le_abs_self _).trans (abs_trajectoryL2Inner_le hu hv)]
  exact (Real.sqrt_le_sqrt h_sq_le).trans_eq
    (Real.sqrt_sq (add_nonneg (trajectoryL2Norm_nonneg T u) (trajectoryL2Norm_nonneg T v)))

end Inner

end TrajectoryL2

/-! ### $d$-mode POD orthogonal projection $\Pi^d(\phi)$ -/

section PodProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The $d$-mode POD projection $\Pi^d(\phi) v = \sum_{j=0}^{d-1} \langle v, \phi_j \rangle \phi_j$
associated to a family `ϕ : Fin d → H`. -/
def podProject {d : ℕ} (ϕ : Fin d → H) (v : H) : H := ∑ j : Fin d, ⟪v, ϕ j⟫_ℝ • ϕ j

theorem podProject_def {d : ℕ} (ϕ : Fin d → H) (v : H) :
    podProject ϕ v = ∑ j : Fin d, ⟪v, ϕ j⟫_ℝ • ϕ j := by rfl

@[simp, grind =] theorem podProject_zero {d : ℕ} (ϕ : Fin d → H) :
    podProject ϕ 0 = 0 := by simp [podProject_def]

@[simp, grind =] theorem podProject_add {d : ℕ} (ϕ : Fin d → H) (v w : H) :
    podProject ϕ (v + w) = podProject ϕ v + podProject ϕ w := by
  simp only [podProject_def, inner_add_left, add_smul, Finset.sum_add_distrib]

@[simp, grind =] theorem podProject_neg {d : ℕ} (ϕ : Fin d → H) (v : H) :
    podProject ϕ (-v) = -podProject ϕ v := by
  simp only [podProject_def, inner_neg_left, neg_smul, Finset.sum_neg_distrib]

@[simp, grind =] theorem podProject_sub {d : ℕ} (ϕ : Fin d → H) (v w : H) :
    podProject ϕ (v - w) = podProject ϕ v - podProject ϕ w := by
  simp only [podProject_def, inner_sub_left, sub_smul, Finset.sum_sub_distrib]

@[simp, grind =] theorem podProject_smul {d : ℕ} (ϕ : Fin d → H) (c : ℝ) (v : H) :
    podProject ϕ (c • v) = c • podProject ϕ v := by
  simp only [podProject_def, real_inner_smul_left, mul_smul, Finset.smul_sum]

/-- The $d$-mode POD projection bundled as a real linear map `H →ₗ[ℝ] H`. -/
def podProjectLM {d : ℕ} (ϕ : Fin d → H) : H →ₗ[ℝ] H where
  toFun := podProject ϕ
  map_add' := podProject_add ϕ
  map_smul' := podProject_smul ϕ

theorem podProjectLM_def {d : ℕ} (ϕ : Fin d → H) : (podProjectLM ϕ : H → H) = podProject ϕ := by rfl

@[simp, grind =] theorem podProjectLM_apply {d : ℕ} (ϕ : Fin d → H) (v : H) :
    podProjectLM ϕ v = podProject ϕ v := by rfl

/-- The $d$-mode POD projection bundled as a bounded linear operator `H →L[ℝ] H`. -/
noncomputable def podProjectCLM {d : ℕ} (ϕ : Fin d → H) : H →L[ℝ] H :=
  ∑ j : Fin d, (innerSL ℝ (ϕ j)).smulRight (ϕ j)

theorem podProjectCLM_def {d : ℕ} (ϕ : Fin d → H) :
    podProjectCLM ϕ = ∑ j : Fin d, (innerSL ℝ (ϕ j)).smulRight (ϕ j) := by rfl

@[simp, grind =] theorem podProjectCLM_apply {d : ℕ} (ϕ : Fin d → H) (v : H) :
    podProjectCLM ϕ v = podProject ϕ v := by
  simp only [podProjectCLM_def, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm, podProject_def]

/-- Continuity of the $d$-mode POD projection map `podProject ϕ`. -/
theorem continuous_podProject {d : ℕ} (ϕ : Fin d → H) : Continuous (podProject ϕ) := by
  have h : podProject ϕ = podProjectCLM ϕ := by ext v; exact (podProjectCLM_apply ϕ v).symm
  rw [h]; exact (podProjectCLM ϕ).continuous

/-- The finite-dimensional POD subspace spanned by the mode family `ϕ : Fin d → H`. -/
def podSubspace {d : ℕ} (ϕ : Fin d → H) : Submodule ℝ H := Submodule.span ℝ (Set.range ϕ)

theorem podSubspace_def {d : ℕ} (ϕ : Fin d → H) :
    podSubspace ϕ = Submodule.span ℝ (Set.range ϕ) := by rfl

/-- Every projected vector `podProject ϕ v` lies in `podSubspace ϕ`. -/
theorem podProject_mem_podSubspace {d : ℕ} (ϕ : Fin d → H) (v : H) :
    podProject ϕ v ∈ podSubspace ϕ :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Inner product expansion with `podProject ϕ` in the left slot. -/
theorem inner_podProject_left {d : ℕ} (ϕ : Fin d → H) (v w : H) :
    ⟪podProject ϕ v, w⟫_ℝ = ∑ j : Fin d, ⟪v, ϕ j⟫_ℝ * ⟪ϕ j, w⟫_ℝ := by
  simp only [podProject_def, sum_inner, real_inner_smul_left]

/-- Inner product expansion with `podProject ϕ` in the right slot. -/
theorem inner_podProject_right {d : ℕ} (ϕ : Fin d → H) (v w : H) :
    ⟪v, podProject ϕ w⟫_ℝ = ∑ j : Fin d, ⟪v, ϕ j⟫_ℝ * ⟪ϕ j, w⟫_ℝ := by
  simp only [podProject_def, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, real_inner_comm (ϕ j) w]

/-- Self-adjointness of `podProject ϕ` for any family `ϕ`. -/
theorem podProject_selfAdjoint {d : ℕ} (ϕ : Fin d → H) (v w : H) :
    ⟪podProject ϕ v, w⟫_ℝ = ⟪v, podProject ϕ w⟫_ℝ := by
  rw [inner_podProject_left, inner_podProject_right]

/-- For an orthonormal family `ϕ`, `podProject ϕ` fixes each basis mode `ϕ k`. -/
theorem podProject_basis {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (k : Fin d) :
    podProject ϕ (ϕ k) = ϕ k := by
  rw [podProject_def, Finset.sum_eq_single k]
  · rw [real_inner_self_eq_norm_sq, hϕ.1 k, one_pow, one_smul]
  · intro j _ hjk; rw [hϕ.2 hjk.symm, zero_smul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- For an orthonormal family `ϕ`, `podProject ϕ` fixes every linear combination of `ϕ`. -/
theorem podProject_sum_smul {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (c : Fin d → ℝ) :
    podProject ϕ (∑ j : Fin d, c j • ϕ j) = ∑ j : Fin d, c j • ϕ j := by
  change podProjectLM ϕ (∑ j : Fin d, c j • ϕ j) = ∑ j : Fin d, c j • ϕ j
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, podProjectLM_apply, podProject_basis hϕ j]

/-- Projecting preserves inner products with every mode `ϕ k` of an orthonormal family. -/
theorem inner_podProject_basis {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H) (k : Fin d) :
    ⟪podProject ϕ v, ϕ k⟫_ℝ = ⟪v, ϕ k⟫_ℝ := by rw [podProject_selfAdjoint, podProject_basis hϕ k]

/-- The projection residual `v - podProject ϕ v` is orthogonal to every mode `ϕ k`. -/
theorem inner_sub_podProject_basis {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H)
    (k : Fin d) : ⟪v - podProject ϕ v, ϕ k⟫_ℝ = 0 := by
  rw [inner_sub_left, inner_podProject_basis hϕ v k, sub_self]

/-- Idempotence of the POD projection onto an orthonormal mode family. -/
theorem podProject_idem {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H) :
    podProject ϕ (podProject ϕ v) = podProject ϕ v :=
  Finset.sum_congr rfl fun j _ ↦ by rw [inner_podProject_basis hϕ v j]

/-- Parseval identity for the projected vector: `‖podProject ϕ v‖ ^ 2 = ∑ j, ⟪v, ϕ j⟫_ℝ ^ 2`. -/
theorem norm_podProject_sq {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H) :
    ‖podProject ϕ v‖ ^ 2 = ∑ j : Fin d, ⟪v, ϕ j⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_podProject_left]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_comm (podProject ϕ v) (ϕ j), inner_podProject_basis hϕ v j, sq]

private lemma norm_sum_smul_sq_of_orthonormal {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ)
    (a : Fin d → ℝ) : ‖∑ j : Fin d, a j • ϕ j‖ ^ 2 = ∑ j : Fin d, a j ^ 2 := by
  rw [← podProject_sum_smul hϕ a, norm_podProject_sq hϕ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_inner, Finset.sum_eq_single j]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hϕ.1 j, one_pow, mul_one]
  · intro k _ hkj; rw [real_inner_smul_left, hϕ.2 hkj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Orthogonality between `podProject ϕ v` and the residual `v - podProject ϕ v`. -/
theorem inner_podProject_sub_self {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H) :
    ⟪podProject ϕ v, v - podProject ϕ v⟫_ℝ = 0 := by
  have h : ⟪podProject ϕ v, podProject ϕ v⟫_ℝ = ⟪podProject ϕ v, v⟫_ℝ := by
    rw [podProject_selfAdjoint, podProject_idem hϕ, podProject_selfAdjoint]
  rw [inner_sub_right, h, sub_self]

/-- Exact squared residual formula `‖v - podProject ϕ v‖ ^ 2 = ‖v‖ ^ 2 - ∑ j, ⟪v, ϕ j⟫_ℝ ^ 2`. -/
theorem norm_sub_podProject_sq {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H) :
    ‖v - podProject ϕ v‖ ^ 2 = ‖v‖ ^ 2 - ∑ j : Fin d, ⟪v, ϕ j⟫_ℝ ^ 2 := by
  have h1 : ⟪v, podProject ϕ v⟫_ℝ = ∑ j : Fin d, ⟪v, ϕ j⟫_ℝ ^ 2 := by
    rw [← podProject_idem hϕ v, ← podProject_selfAdjoint, real_inner_self_eq_norm_sq,
      norm_podProject_sq hϕ v]
  rw [norm_sub_sq_real, h1, norm_podProject_sq hϕ v]; ring

/-- Orthogonal Pythagorean decomposition of `‖v - ∑ j, c j • ϕ j‖ ^ 2` in coordinates. -/
theorem norm_sub_sum_smul_sq {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H)
    (c : Fin d → ℝ) :
    ‖v - ∑ j : Fin d, c j • ϕ j‖ ^ 2 =
      ‖v - podProject ϕ v‖ ^ 2 + ∑ j : Fin d, (⟪v, ϕ j⟫_ℝ - c j) ^ 2 := by
  have h_decomp : v - ∑ j : Fin d, c j • ϕ j =
      (v - podProject ϕ v) + ∑ j : Fin d, (⟪v, ϕ j⟫_ℝ - c j) • ϕ j := by
    simp only [podProject_def, sub_smul, Finset.sum_sub_distrib]; abel
  have h_orth : ⟪v - podProject ϕ v, ∑ j : Fin d, (⟪v, ϕ j⟫_ℝ - c j) • ϕ j⟫_ℝ = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [real_inner_smul_right, inner_sub_podProject_basis hϕ v j, mul_zero]
  rw [h_decomp, norm_add_sq_real, h_orth, norm_sum_smul_sq_of_orthonormal hϕ]; ring

/-- Orthogonal Pythagorean decomposition of `‖v - ∑ j, c j • ϕ j‖ ^ 2` into the projection
residual and the in-subspace error `‖podProject ϕ v - ∑ j, c j • ϕ j‖ ^ 2`. -/
theorem norm_sub_sum_smul_sq_eq_add_norm_sq {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H)
    (c : Fin d → ℝ) :
    ‖v - ∑ j : Fin d, c j • ϕ j‖ ^ 2 =
      ‖v - podProject ϕ v‖ ^ 2 + ‖podProject ϕ v - ∑ j : Fin d, c j • ϕ j‖ ^ 2 := by
  have h_eq : podProject ϕ v - ∑ j : Fin d, c j • ϕ j =
      ∑ j : Fin d, (⟪v, ϕ j⟫_ℝ - c j) • ϕ j := by
    simp only [podProject_def, sub_smul, Finset.sum_sub_distrib]
  rw [norm_sub_sum_smul_sq hϕ v c, h_eq, norm_sum_smul_sq_of_orthonormal hϕ]

/-- Best-approximation optimality of `podProject ϕ v` over all linear combinations of `ϕ`. -/
theorem norm_sub_podProject_sq_le {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H)
    (c : Fin d → ℝ) : ‖v - podProject ϕ v‖ ^ 2 ≤ ‖v - ∑ j : Fin d, c j • ϕ j‖ ^ 2 := by
  rw [norm_sub_sum_smul_sq hϕ v c]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg (⟪v, ϕ j⟫_ℝ - c j)]

/-- Best-approximation optimality of `podProject ϕ v` over every `w ∈ podSubspace ϕ`. -/
theorem norm_sub_podProject_le_of_mem_podSubspace {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ)
    (v : H) {w : H} (hw : w ∈ podSubspace ϕ) : ‖v - podProject ϕ v‖ ≤ ‖v - w‖ := by
  rw [podSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨c, rfl⟩ := hw
  nlinarith [norm_sub_podProject_sq_le hϕ v c, norm_nonneg (v - podProject ϕ v),
    norm_nonneg (v - ∑ j : Fin d, c j • ϕ j)]

/-- Finite-dimensional Bessel inequality for an orthonormal mode family `ϕ`. -/
theorem sum_sq_inner_le {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H) :
    ∑ j : Fin d, ⟪v, ϕ j⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
  linarith [norm_sub_podProject_sq hϕ v, sq_nonneg ‖v - podProject ϕ v‖]

/-- Contraction bound `‖podProject ϕ v‖ ≤ ‖v‖` for an orthonormal mode family `ϕ`. -/
theorem norm_podProject_le {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H) :
    ‖podProject ϕ v‖ ≤ ‖v‖ := by
  nlinarith [norm_podProject_sq hϕ v, sum_sq_inner_le hϕ v,
    norm_nonneg (podProject ϕ v), norm_nonneg v]

/-- Residual contraction bound `‖v - podProject ϕ v‖ ≤ ‖v‖` for an orthonormal family `ϕ`. -/
theorem norm_sub_podProject_le {d : ℕ} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (v : H) :
    ‖v - podProject ϕ v‖ ≤ ‖v‖ := by
  nlinarith [norm_sub_podProject_sq hϕ v,
    Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg ⟪v, ϕ j⟫_ℝ,
    norm_nonneg (v - podProject ϕ v), norm_nonneg v]

/-- Integrated trajectory residual decomposition in $\mathcal{L}^2([0, T]; H)$ for an orthonormal
POD basis `ϕ`. -/
theorem orthonormal_trajectoryL2NormSq_sub_podProject {d : ℕ} {ϕ : Fin d → H}
    (hϕ : Orthonormal ℝ ϕ) (T : ℝ) (u : ℝ → H) (hu : IsTrajectoryL2 T u)
    (h_int : ∀ j : Fin d, IntegrableOn (fun t ↦ ⟪u t, ϕ j⟫_ℝ ^ 2) (Set.Icc 0 T) volume) :
    trajectoryL2NormSq T (fun t ↦ u t - podProject ϕ (u t)) =
      trajectoryL2NormSq T u - ∑ j : Fin d, ∫ t in Set.Icc 0 T, ⟪u t, ϕ j⟫_ℝ ^ 2 := by
  have h_eq : (fun t ↦ ‖u t - podProject ϕ (u t)‖ ^ 2) =
      fun t ↦ ‖u t‖ ^ 2 - ∑ j : Fin d, ⟪u t, ϕ j⟫_ℝ ^ 2 := by
    ext t; exact norm_sub_podProject_sq hϕ (u t)
  have hsum : IntegrableOn (fun t ↦ ∑ j : Fin d, ⟪u t, ϕ j⟫_ℝ ^ 2) (Set.Icc 0 T) volume :=
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ h_int j
  rw [trajectoryL2NormSq_def, h_eq, MeasureTheory.integral_sub hu.2 hsum,
    MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ h_int j, trajectoryL2NormSq_def]

end PodProjection

/-! ### Continuous POD covariance operator $\mathbf{C}$ and optimality -/

section ContinuousPod

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Expected POD projection error
$\mathcal{E}^{\mathrm{POD}}(\phi) = \int_\Omega
  \|u(\omega) - \Pi^d(\phi) u(\omega)\|^2_{\mathcal{L}^2([0, T]; H)} \, d\mu(\omega)$. -/
noncomputable def continuousPodError {d : ℕ} (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H)
    (ϕ : Fin d → H) : ℝ :=
  ∫ ω, trajectoryL2NormSq T (fun t ↦ u ω t - podProject ϕ (u ω t)) ∂μ

theorem continuousPodError_def {d : ℕ} (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H) (ϕ : Fin d → H) :
    continuousPodError μ T u ϕ =
      ∫ ω, trajectoryL2NormSq T (fun t ↦ u ω t - podProject ϕ (u ω t)) ∂μ := by rfl

/-- Nonnegativity of the continuous POD projection error. -/
theorem continuousPodError_nonneg {d : ℕ} (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H)
    (ϕ : Fin d → H) : 0 ≤ continuousPodError μ T u ϕ :=
  MeasureTheory.integral_nonneg fun _ ↦ trajectoryL2NormSq_nonneg T _

/-- The continuous POD covariance operator
$\mathbf{C}\psi = \int_\Omega \left(\int_0^T \langle u(\omega, t), \psi \rangle
  u(\omega, t) \, dt\right) d\mu(\omega)$. -/
noncomputable def continuousPodOperator (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H) (ψ : H) : H :=
  ∫ ω, (∫ t in Set.Icc 0 T, ⟪u ω t, ψ⟫_ℝ • u ω t) ∂μ

theorem continuousPodOperator_def (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H) (ψ : H) :
    continuousPodOperator μ T u ψ = ∫ ω, (∫ t in Set.Icc 0 T, ⟪u ω t, ψ⟫_ℝ • u ω t) ∂μ := by rfl

@[simp, grind =] theorem continuousPodOperator_zero (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H) :
    continuousPodOperator μ T u 0 = 0 := by simp [continuousPodOperator_def]

/-- Predicate asserting that `(lam, ψ)` is an eigenpair of the continuous POD covariance operator
$\mathbf{C}$, i.e., `ψ ≠ 0` and `continuousPodOperator μ T u ψ = lam • ψ`. -/
def IsPodEigenpair (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H) (lam : ℝ) (ψ : H) : Prop :=
  ψ ≠ 0 ∧ continuousPodOperator μ T u ψ = lam • ψ

theorem isPodEigenpair_def (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H) (lam : ℝ) (ψ : H) :
    IsPodEigenpair μ T u lam ψ ↔ ψ ≠ 0 ∧ continuousPodOperator μ T u ψ = lam • ψ := Iff.rfl

@[simp, grind =] theorem isPodEigenpair_iff (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H) (lam : ℝ)
    (ψ : H) : IsPodEigenpair μ T u lam ψ ↔ ψ ≠ 0 ∧ continuousPodOperator μ T u ψ = lam • ψ :=
  Iff.rfl

/-- Rayleigh quotient formula for an eigenvalue of the continuous POD covariance operator. -/
theorem IsPodEigenpair.eigenvalue_eq_inner {μ : Measure Ω} {T : ℝ} {u : Ω → ℝ → H} {lam : ℝ}
    {ψ : H} (h : IsPodEigenpair μ T u lam ψ) :
    lam = ⟪continuousPodOperator μ T u ψ, ψ⟫_ℝ / ‖ψ‖ ^ 2 := by
  have hψ_sq : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h.1)
  rw [h.2, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hψ_sq]

/-- For a unit-norm eigenmode, the eigenvalue equals `⟪continuousPodOperator μ T u ψ, ψ⟫_ℝ`. -/
theorem IsPodEigenpair.eigenvalue_eq_inner_of_norm_eq_one {μ : Measure Ω} {T : ℝ} {u : Ω → ℝ → H}
    {lam : ℝ} {ψ : H} (h : IsPodEigenpair μ T u lam ψ) (hψ : ‖ψ‖ = 1) :
    lam = ⟪continuousPodOperator μ T u ψ, ψ⟫_ℝ := by
  rw [h.eigenvalue_eq_inner, hψ, one_pow, div_one]

section Complete

variable [CompleteSpace H]

/-- Double-integral quadratic-form identity for the continuous POD covariance operator
$\mathbf{C}$ under explicit Bochner integrability hypotheses. -/
theorem inner_continuousPodOperator_eq (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H) (ψ₁ ψ₂ : H)
    (h_outer : Integrable (fun ω ↦ ∫ t in Set.Icc 0 T, ⟪u ω t, ψ₁⟫_ℝ • u ω t) μ)
    (h_inner : ∀ ω, IntegrableOn (fun t ↦ ⟪u ω t, ψ₁⟫_ℝ • u ω t) (Set.Icc 0 T) volume) :
    ⟪continuousPodOperator μ T u ψ₁, ψ₂⟫_ℝ =
      ∫ ω, (∫ t in Set.Icc 0 T, ⟪u ω t, ψ₁⟫_ℝ * ⟪u ω t, ψ₂⟫_ℝ) ∂μ := by
  rw [continuousPodOperator_def, real_inner_comm, ← integral_inner h_outer ψ₂]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [← integral_inner (h_inner ω) ψ₂]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [real_inner_smul_right, real_inner_comm ψ₂ (u ω t)]

/-- Symmetry of the continuous POD covariance operator $\mathbf{C}$. -/
theorem continuousPodOperator_symm (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H) (ψ₁ ψ₂ : H)
    (h_outer₁ : Integrable (fun ω ↦ ∫ t in Set.Icc 0 T, ⟪u ω t, ψ₁⟫_ℝ • u ω t) μ)
    (h_inner₁ : ∀ ω, IntegrableOn (fun t ↦ ⟪u ω t, ψ₁⟫_ℝ • u ω t) (Set.Icc 0 T) volume)
    (h_outer₂ : Integrable (fun ω ↦ ∫ t in Set.Icc 0 T, ⟪u ω t, ψ₂⟫_ℝ • u ω t) μ)
    (h_inner₂ : ∀ ω, IntegrableOn (fun t ↦ ⟪u ω t, ψ₂⟫_ℝ • u ω t) (Set.Icc 0 T) volume) :
    ⟪continuousPodOperator μ T u ψ₁, ψ₂⟫_ℝ = ⟪ψ₁, continuousPodOperator μ T u ψ₂⟫_ℝ := by
  rw [inner_continuousPodOperator_eq μ T u ψ₁ ψ₂ h_outer₁ h_inner₁,
    real_inner_comm (continuousPodOperator μ T u ψ₂) ψ₁,
    inner_continuousPodOperator_eq μ T u ψ₂ ψ₁ h_outer₂ h_inner₂]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ mul_comm _ _))

/-- Positive semidefiniteness of the continuous POD covariance operator $\mathbf{C}$. -/
theorem inner_continuousPodOperator_self_nonneg (μ : Measure Ω) (T : ℝ) (u : Ω → ℝ → H) (ψ : H)
    (h_outer : Integrable (fun ω ↦ ∫ t in Set.Icc 0 T, ⟪u ω t, ψ⟫_ℝ • u ω t) μ)
    (h_inner : ∀ ω, IntegrableOn (fun t ↦ ⟪u ω t, ψ⟫_ℝ • u ω t) (Set.Icc 0 T) volume) :
    0 ≤ ⟪continuousPodOperator μ T u ψ, ψ⟫_ℝ := by
  rw [inner_continuousPodOperator_eq μ T u ψ ψ h_outer h_inner]
  exact MeasureTheory.integral_nonneg fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦
    mul_self_nonneg _

/-- Every eigenvalue of the continuous POD covariance operator $\mathbf{C}$ is nonnegative. -/
theorem IsPodEigenpair.eigenvalue_nonneg {μ : Measure Ω} {T : ℝ} {u : Ω → ℝ → H} {lam : ℝ}
    {ψ : H} (h : IsPodEigenpair μ T u lam ψ)
    (h_outer : Integrable (fun ω ↦ ∫ t in Set.Icc 0 T, ⟪u ω t, ψ⟫_ℝ • u ω t) μ)
    (h_inner : ∀ ω, IntegrableOn (fun t ↦ ⟪u ω t, ψ⟫_ℝ • u ω t) (Set.Icc 0 T) volume) :
    0 ≤ lam := by
  rw [h.eigenvalue_eq_inner]
  exact div_nonneg (inner_continuousPodOperator_self_nonneg μ T u ψ h_outer h_inner) (sq_nonneg _)

/-- Exact continuous POD error identity in terms of total expected energy and covariance Rayleigh
terms `⟪continuousPodOperator μ T u (ϕ j), ϕ j⟫_ℝ`. -/
theorem orthonormal_continuousPodError_eq_sub_sum_inner {d : ℕ} {μ : Measure Ω} {T : ℝ}
    {u : Ω → ℝ → H} {ϕ : Fin d → H} (hϕ : Orthonormal ℝ ϕ)
    (hu_l2 : ∀ ω, IsTrajectoryL2 T (u ω))
    (hu_int : Integrable (fun ω ↦ trajectoryL2NormSq T (u ω)) μ)
    (h_outer : ∀ j : Fin d,
      Integrable (fun ω ↦ ∫ t in Set.Icc 0 T, ⟪u ω t, ϕ j⟫_ℝ • u ω t) μ)
    (h_inner : ∀ (j : Fin d) (ω : Ω),
      IntegrableOn (fun t ↦ ⟪u ω t, ϕ j⟫_ℝ • u ω t) (Set.Icc 0 T) volume) :
    continuousPodError μ T u ϕ =
      (∫ ω, trajectoryL2NormSq T (u ω) ∂μ) -
        ∑ j : Fin d, ⟪continuousPodOperator μ T u (ϕ j), ϕ j⟫_ℝ := by
  have h_sq_inner : ∀ (j : Fin d) (ω : Ω),
      IntegrableOn (fun t ↦ ⟪u ω t, ϕ j⟫_ℝ ^ 2) (Set.Icc 0 T) volume := fun j ω ↦ by
    have h_ci : IntegrableOn (fun t ↦ ⟪ϕ j, ⟪u ω t, ϕ j⟫_ℝ • u ω t⟫_ℝ) (Set.Icc 0 T) volume :=
      (h_inner j ω).const_inner (ϕ j)
    exact h_ci.congr_fun (fun t _ ↦ by
      dsimp only; rw [real_inner_smul_right, real_inner_comm (ϕ j) (u ω t), sq]) measurableSet_Icc
  have h_sq_outer : ∀ j : Fin d,
      Integrable (fun ω ↦ ∫ t in Set.Icc 0 T, ⟪u ω t, ϕ j⟫_ℝ ^ 2) μ := fun j ↦
    ((h_outer j).const_inner (ϕ j)).congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [← integral_inner (h_inner j ω) (ϕ j)]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [real_inner_smul_right, real_inner_comm (ϕ j) (u ω t), sq]))
  have h_pt : (fun ω ↦ trajectoryL2NormSq T (fun t ↦ u ω t - podProject ϕ (u ω t))) =
      fun ω ↦ trajectoryL2NormSq T (u ω) - ∑ j : Fin d, ∫ t in Set.Icc 0 T, ⟪u ω t, ϕ j⟫_ℝ ^ 2 := by
    ext ω
    exact orthonormal_trajectoryL2NormSq_sub_podProject hϕ T (u ω) (hu_l2 ω)
      (fun j ↦ h_sq_inner j ω)
  rw [continuousPodError_def, h_pt,
    MeasureTheory.integral_sub hu_int
      (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ h_sq_outer j),
    MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ h_sq_outer j]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_continuousPodOperator_eq μ T u (ϕ j) (ϕ j) (h_outer j) (h_inner j)]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ sq _))

/-- Continuous POD error formula when the orthonormal basis consists of eigenmodes of
$\mathbf{C}$: the error equals total expected energy minus the sum of retained eigenvalues. -/
theorem orthonormal_continuousPodError_eq_sub_sum_eigenvalue {d : ℕ} {μ : Measure Ω}
    {T : ℝ} {u : Ω → ℝ → H} {ϕ : Fin d → H} {lam : Fin d → ℝ} (hϕ : Orthonormal ℝ ϕ)
    (heig : ∀ j : Fin d, IsPodEigenpair μ T u (lam j) (ϕ j))
    (hu_l2 : ∀ ω, IsTrajectoryL2 T (u ω))
    (hu_int : Integrable (fun ω ↦ trajectoryL2NormSq T (u ω)) μ)
    (h_outer : ∀ j : Fin d,
      Integrable (fun ω ↦ ∫ t in Set.Icc 0 T, ⟪u ω t, ϕ j⟫_ℝ • u ω t) μ)
    (h_inner : ∀ (j : Fin d) (ω : Ω),
      IntegrableOn (fun t ↦ ⟪u ω t, ϕ j⟫_ℝ • u ω t) (Set.Icc 0 T) volume) :
    continuousPodError μ T u ϕ =
      (∫ ω, trajectoryL2NormSq T (u ω) ∂μ) - ∑ j : Fin d, lam j := by
  rw [orthonormal_continuousPodError_eq_sub_sum_inner hϕ hu_l2 hu_int h_outer h_inner]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
    ((heig j).eigenvalue_eq_inner_of_norm_eq_one (hϕ.1 j)).symm)

/-- Comparison equivalence for continuous POD optimality: among orthonormal $d$-mode frames,
minimizing `continuousPodError` is equivalent to maximizing the covariance Rayleigh trace. -/
theorem orthonormal_continuousPodError_le_iff {d : ℕ} {μ : Measure Ω} {T : ℝ}
    {u : Ω → ℝ → H} {ϕ ψ : Fin d → H} (hϕ : Orthonormal ℝ ϕ) (hψ : Orthonormal ℝ ψ)
    (hu_l2 : ∀ ω, IsTrajectoryL2 T (u ω))
    (hu_int : Integrable (fun ω ↦ trajectoryL2NormSq T (u ω)) μ)
    (h_outer_ϕ : ∀ j : Fin d,
      Integrable (fun ω ↦ ∫ t in Set.Icc 0 T, ⟪u ω t, ϕ j⟫_ℝ • u ω t) μ)
    (h_inner_ϕ : ∀ (j : Fin d) (ω : Ω),
      IntegrableOn (fun t ↦ ⟪u ω t, ϕ j⟫_ℝ • u ω t) (Set.Icc 0 T) volume)
    (h_outer_ψ : ∀ j : Fin d,
      Integrable (fun ω ↦ ∫ t in Set.Icc 0 T, ⟪u ω t, ψ j⟫_ℝ • u ω t) μ)
    (h_inner_ψ : ∀ (j : Fin d) (ω : Ω),
      IntegrableOn (fun t ↦ ⟪u ω t, ψ j⟫_ℝ • u ω t) (Set.Icc 0 T) volume) :
    continuousPodError μ T u ϕ ≤ continuousPodError μ T u ψ ↔
      ∑ j : Fin d, ⟪continuousPodOperator μ T u (ψ j), ψ j⟫_ℝ ≤
        ∑ j : Fin d, ⟪continuousPodOperator μ T u (ϕ j), ϕ j⟫_ℝ := by
  rw [orthonormal_continuousPodError_eq_sub_sum_inner hϕ hu_l2 hu_int h_outer_ϕ h_inner_ϕ,
    orthonormal_continuousPodError_eq_sub_sum_inner hψ hu_l2 hu_int h_outer_ψ h_inner_ψ]
  constructor <;> intro h <;> linarith

end Complete

/-- Positive and negative witnesses for `IsPodEigenpair` on `EuclideanSpace ℝ (Fin 2)` with
nonzero eigenvector `e₀` (eigenvalue `1`) and nonzero non-eigenvector `e₀ + e₁`. -/
theorem exists_isPodEigenpair_and_not_isPodEigenpair_euclideanSpace_fin_two :
    ∃ (μ : Measure (Fin 2)) (u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
      (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2)),
      ψ₁ ≠ 0 ∧ ψ₂ ≠ 0 ∧ IsPodEigenpair μ 1 u 1 ψ₁ ∧
        ∀ lam : ℝ, ¬ IsPodEigenpair μ 1 u lam ψ₂ := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have hsum_ne : e 0 + e 1 ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0; simp [e] at hc
  let μ : Measure (Fin 2) := Measure.dirac 0
  let u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e 0
  have h_op : ∀ ψ, continuousPodOperator μ 1 u ψ = ⟪e 0, ψ⟫_ℝ • e 0 := fun ψ ↦ by
    rw [continuousPodOperator_def, MeasureTheory.integral_dirac]; simp [u]
  refine ⟨μ, u, e 0, e 0 + e 1, he.ne_zero 0, hsum_ne,
    ⟨he.ne_zero 0, by rw [h_op (e 0), real_inner_self_eq_norm_sq, he.1 0, one_pow]⟩,
    fun lam h_eig ↦ ?_⟩
  have h_eq := h_eig.2
  rw [h_op (e 0 + e 1), inner_add_right, real_inner_self_eq_norm_sq, he.1 0,
    he.2 (by decide : (0 : Fin 2) ≠ 1), one_pow, add_zero, one_smul] at h_eq
  have hc0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h_eq
  have hc1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h_eq
  simp [e] at hc0 hc1; linarith

end ContinuousPod

/-! ### POD projection residual time-derivative calculus -/

section PodDerivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : ℕ}

/-- Time derivative of a POD-projected trajectory `s ↦ podProject ϕ (u s)`. -/
theorem hasDerivAt_podProject (ϕ : Fin d → H) {u : ℝ → H} {u' : H} {t : ℝ}
    (hu : HasDerivAt u u' t) : HasDerivAt (fun s ↦ podProject ϕ (u s)) (podProject ϕ u') t := by
  have h_fn : (fun s ↦ podProject ϕ (u s)) = fun s ↦ podProjectCLM ϕ (u s) := by
    ext s; exact (podProjectCLM_apply ϕ (u s)).symm
  rw [h_fn, ← podProjectCLM_apply ϕ u']
  exact (podProjectCLM ϕ).hasFDerivAt.comp_hasDerivAt t hu

/-- Time derivative of the POD projection residual `s ↦ u s - podProject ϕ (u s)`. -/
theorem hasDerivAt_sub_podProject (ϕ : Fin d → H) {u : ℝ → H} {u' : H} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ u s - podProject ϕ (u s)) (u' - podProject ϕ u') t :=
  hu.sub (hasDerivAt_podProject ϕ hu)

/-- Time derivative of the squared POD projection residual norm
`s ↦ ‖u s - podProject ϕ (u s)‖ ^ 2`. -/
theorem hasDerivAt_norm_sub_podProject_sq (ϕ : Fin d → H) {u : ℝ → H} {u' : H} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ ‖u s - podProject ϕ (u s)‖ ^ 2)
      (2 * ⟪u t - podProject ϕ (u t), u' - podProject ϕ u'⟫_ℝ) t := by
  have hr := hasDerivAt_sub_podProject ϕ hu
  have h_fn : (fun s ↦ ⟪u s - podProject ϕ (u s), u s - podProject ϕ (u s)⟫_ℝ) =
      fun s ↦ ‖u s - podProject ϕ (u s)‖ ^ 2 := by ext s; exact real_inner_self_eq_norm_sq _
  have h_d : ⟪u t - podProject ϕ (u t), u' - podProject ϕ u'⟫_ℝ +
      ⟪u' - podProject ϕ u', u t - podProject ϕ (u t)⟫_ℝ =
      2 * ⟪u t - podProject ϕ (u t), u' - podProject ϕ u'⟫_ℝ := by
    rw [real_inner_comm (u' - podProject ϕ u'), two_mul]
  simpa only [h_fn, h_d] using hr.inner ℝ hr

/-- Orthogonality simplification for the inner product of two POD projection residuals under an
orthonormal basis `ϕ`. -/
theorem orthonormal_inner_sub_podProject_sub_podProject {ϕ : Fin d → H}
    (hϕ : Orthonormal ℝ ϕ) (v w : H) :
    ⟪v - podProject ϕ v, w - podProject ϕ w⟫_ℝ = ⟪v - podProject ϕ v, w⟫_ℝ := by
  have h_orth : ⟪v - podProject ϕ v, podProject ϕ w⟫_ℝ = 0 := by
    rw [inner_podProject_right]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_sub_podProject_basis hϕ v j, zero_mul]
  rw [inner_sub_right, h_orth, sub_zero]

/-- Simplified squared-residual derivative for an orthonormal POD basis `ϕ`. -/
theorem orthonormal_hasDerivAt_norm_sub_podProject_sq_eq {ϕ : Fin d → H}
    (hϕ : Orthonormal ℝ ϕ) {u : ℝ → H} {u' : H} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ ‖u s - podProject ϕ (u s)‖ ^ 2)
      (2 * ⟪u t - podProject ϕ (u t), u'⟫_ℝ) t := by
  rw [← orthonormal_inner_sub_podProject_sub_podProject hϕ (u t) u']
  exact hasDerivAt_norm_sub_podProject_sq ϕ hu

/-- Residual Cauchy–Schwarz bound for the squared-residual derivative expression. -/
theorem abs_two_mul_inner_sub_podProject_le_norm_residual (ϕ : Fin d → H) (v w : H) :
    |2 * ⟪v - podProject ϕ v, w - podProject ϕ w⟫_ℝ| ≤
      2 * ‖v - podProject ϕ v‖ * ‖w - podProject ϕ w‖ := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)

/-- Uniform norm bound `|2 * ⟪v - podProject ϕ v, w - podProject ϕ w⟫_ℝ| ≤ 2 * ‖v‖ * ‖w‖` for an
orthonormal POD basis `ϕ`. -/
theorem orthonormal_abs_two_mul_inner_sub_podProject_le_norm {ϕ : Fin d → H}
    (hϕ : Orthonormal ℝ ϕ) (v w : H) :
    |2 * ⟪v - podProject ϕ v, w - podProject ϕ w⟫_ℝ| ≤ 2 * ‖v‖ * ‖w‖ := by
  calc |2 * ⟪v - podProject ϕ v, w - podProject ϕ w⟫_ℝ|
      ≤ 2 * ‖v - podProject ϕ v‖ * ‖w - podProject ϕ w‖ :=
    abs_two_mul_inner_sub_podProject_le_norm_residual ϕ v w
    _ ≤ 2 * ‖v‖ * ‖w‖ := by
      nlinarith [norm_sub_podProject_le hϕ v, norm_sub_podProject_le hϕ w,
        norm_nonneg (v - podProject ϕ v), norm_nonneg (w - podProject ϕ w),
        norm_nonneg v, norm_nonneg w]

end PodDerivative

end PaperLib.ReducedOrder
