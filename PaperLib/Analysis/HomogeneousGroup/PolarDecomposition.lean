module

public import PaperLib.Analysis.HomogeneousGroup.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Homogeneous Quasi-Norms, Folland–Stein Polar Decomposition, and Quasi-Ball Volumes

This module develops general continuous homogeneous quasi-norms `HomogeneousGroup.IsQuasiNorm` on
a homogeneous group `HomogeneousGroup`, global equivalence of any two homogeneous quasi-norms,
Folland–Stein polar coordinates with respect to an arbitrary homogeneous quasi-norm, exact
quasi-ball volumes, sphere nullity, spherical averages, and metric-space polar decompositions at a
basepoint (`MeasureTheory.HasPolarDecompositionAt`) instantiated on general homogeneous groups,
Euclidean spaces, and the real Heisenberg group `TauCeti.HeisenbergGroup ℝ`.

## Main declarations

- `HomogeneousGroup.IsQuasiNorm`: typeclass for continuous symmetric homogeneous quasi-norms
  $N : G \to [0, \infty)$ ($N(x^{-1}) = N(x)$, $N(\delta_r x) = r N(x)$ for $r > 0$,
  $N(x) = 0 \iff x = 1$), with canonical instances on `HomogeneousGroup.homNorm`, Euclidean norms
  on `Multiplicative (Fin d → ℝ)`, and `TauCeti.HeisenbergGroup.koranyiNorm`.
- `HomogeneousGroup.IsQuasiNorm.equiv_homNorm`, `HomogeneousGroup.IsQuasiNorm.isCompact_closedBall`,
  `HomogeneousGroup.IsQuasiNorm.exists_quasiTriangleConst`: global two-sided equivalence with
  `homNorm`, compactness of closed sublevel sets, and automatic quasi-triangle inequality.
- `HomogeneousGroup.unitSphere`, `HomogeneousGroup.quasiBall`, `HomogeneousGroup.sphericalAvg`,
  `HomogeneousGroup.unitSphereMeasure`: unit quasi-sphere $\mathfrak{S}_N$, open quasi-balls
  $B_N(x, r)$, spherical average, and Folland–Stein surface measure $\sigma_N$.
- `HomogeneousGroup.lintegral_eq_polar`, `HomogeneousGroup.integral_eq_polar`,
  `HomogeneousGroup.haarMeasure_quasiBall`, `HomogeneousGroup.haarMeasure_quasiSphere_eq_zero`:
  Folland–Stein polar integration formulas, exact quasi-ball volume
  $\mu(B_N(x, R)) = R^Q \sigma_N(\mathfrak{S}_N) / Q$, and quasi-sphere nullity.
- `MeasureTheory.HasPolarDecompositionAt`,
  `HomogeneousGroup.hasPolarDecompositionAt_of_isQuasiNorm`,
  `HomogeneousGroup.hasPolarDecompositionAt_euclidean`,
  `HomogeneousGroup.hasPolarDecompositionAt_heisenberg_koranyi`: metric-measure polar decomposition
  at a basepoint and witnesses on homogeneous groups, Euclidean spaces, and the Korányi Heisenberg
  group.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Metric-Space Polar Decomposition at a Basepoint -/

namespace MeasureTheory

/-- A metric-like distance `d : X → X → ℝ` and Borel measure `μ` on `X` admit a **polar
decomposition at a basepoint** `a : X` with direction space `S`, surface measure `σ`, polar map
`Ψ : ℝ → S → X`, and Jacobian density `lam : ℝ → S → ℝ` if `μ {a} = 0`, `d (Ψ r ω) a = r` for
`r > 0`, `Ψ r ω → a` as `r → 0⁺`, and Lebesgue integration decomposes as
$\int_X f(x)\,d\mu(x) =
  \int_0^\infty \int_S f(\Psi(r, \omega))\lambda(r, \omega)\,d\sigma(\omega)\,dr$.
-/
def HasPolarDecompositionAt {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (d : X → X → ℝ) (a : X) {S : Type*} [MeasurableSpace S]
    (σ : Measure S) (Ψ : ℝ → S → X) (lam : ℝ → S → ℝ) : Prop :=
  μ {a} = 0 ∧
  (∀ {r : ℝ}, 0 < r → ∀ ω : S, d (Ψ r ω) a = r) ∧
  (∀ ω : S, Tendsto (fun r : ℝ ↦ Ψ r ω) (𝓝[>] 0) (𝓝 a)) ∧
  ∀ {f : X → ℝ≥0∞}, Measurable f →
    ∫⁻ x : X, f x ∂μ =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω : S, f (Ψ r ω) * ENNReal.ofReal (lam r ω) ∂σ

end MeasureTheory

/-! ### Homogeneous Quasi-Norms and Equivalence with `homNorm` -/

namespace HomogeneousGroup

/-- A **homogeneous quasi-norm** on a homogeneous group `G` is a continuous function
`N : G → [0, ∞)` symmetric under inversion, degree-one homogeneous under positive dilations, and
vanishing only at the group identity `1`. -/
class IsQuasiNorm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] (N : G → ℝ) : Prop where
  /-- Continuity of `N`. -/
  continuous_norm : Continuous N
  /-- Nonnegativity of `N`. -/
  nonneg : ∀ x : G, 0 ≤ N x
  /-- Inversion symmetry `N x⁻¹ = N x`. -/
  norm_inv : ∀ x : G, N x⁻¹ = N x
  /-- Degree-one homogeneity under positive dilations. -/
  norm_dilation : ∀ {r : ℝ}, 0 < r → ∀ x : G, N (dilation r x) = r * N x
  /-- Definiteness `N x = 0 ↔ x = 1`. -/
  eq_zero_iff : ∀ {x : G}, N x = 0 ↔ x = 1

section UnitSphereDef

variable {G : Type*}

/-- The unit quasi-sphere $\mathfrak{S}_N = \{x \in G : N(x) = 1\}$. -/
def unitSphere (N : G → ℝ) : Set G := {x : G | N x = 1}

theorem unitSphere_def (N : G → ℝ) : unitSphere N = {x : G | N x = 1} := rfl

@[simp, grind =]
theorem mem_unitSphere_iff {N : G → ℝ} {x : G} : x ∈ unitSphere N ↔ N x = 1 := Iff.rfl

end UnitSphereDef

section QuasiBallDef

variable {G : Type*} [Group G]

/-- Open **quasi-ball** $B_N(x, r) := \{y \in G : N(x^{-1} y) < r\}$ with respect to `N`. -/
def quasiBall (N : G → ℝ) (x : G) (r : ℝ) : Set G := {y : G | N (x⁻¹ * y) < r}

theorem quasiBall_def (N : G → ℝ) (x : G) (r : ℝ) :
    quasiBall N x r = {y : G | N (x⁻¹ * y) < r} := rfl

@[simp, grind =]
theorem mem_quasiBall_iff {N : G → ℝ} {x y : G} {r : ℝ} : y ∈ quasiBall N x r ↔ N (x⁻¹ * y) < r :=
  Iff.rfl

end QuasiBallDef

section GeneralQuasiNorm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- The canonical homogeneous norm `HomogeneousGroup.homNorm` is a homogeneous quasi-norm. -/
instance instIsQuasiNormHomNorm : IsQuasiNorm (homNorm : G → ℝ) where
  continuous_norm := continuous_homNorm
  nonneg := homNorm_nonneg
  norm_inv := homNorm_inv
  norm_dilation hr x := homNorm_dilation hr.le x
  eq_zero_iff := homNorm_eq_zero_iff

namespace IsQuasiNorm

variable {N : G → ℝ} [hN : IsQuasiNorm N]

theorem norm_one : N (1 : G) = 0 := hN.eq_zero_iff.mpr rfl

/-- Measurability of a homogeneous quasi-norm `N`. -/
theorem measurable : Measurable N := hN.continuous_norm.measurable

/-- Degree-one homogeneity of `N` under all nonnegative dilations `r ≥ 0`. -/
theorem norm_dilation_nonneg {r : ℝ} (hr : 0 ≤ r) (x : G) : N (dilation r x) = r * N x := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [norm_one]
  · exact hN.norm_dilation hpos x

/-- Positivity of `N x` for `x ≠ 1`. -/
theorem pos_of_ne_one {x : G} (hx : x ≠ 1) : 0 < N x :=
  lt_of_le_of_ne (hN.nonneg x) (Ne.symm (mt hN.eq_zero_iff.mp hx))

/-- Any homogeneous quasi-norm `N` is globally two-sided equivalent to `homNorm`. -/
theorem equiv_homNorm :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : G, c₁ * homNorm x ≤ N x ∧ N x ≤ c₂ * homNorm x := by
  by_cases hnt : Nontrivial G
  · let S : Set G := {x : G | homNorm x = 1}
    have hS_comp : IsCompact S :=
      (isCompact_closedHomBall 1).of_isClosed_subset
        (isClosed_eq continuous_homNorm continuous_const) (fun _ hx ↦ hx.le)
    obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G)
    have hnx₀ : 0 < homNorm x₀ :=
      lt_of_le_of_ne (homNorm_nonneg x₀) (Ne.symm (mt homNorm_eq_zero_iff.mp hx₀))
    have hS_ne : S.Nonempty := ⟨dilation (homNorm x₀)⁻¹ x₀, by
      change homNorm (dilation (homNorm x₀)⁻¹ x₀) = 1
      rw [homNorm_dilation (inv_pos.mpr hnx₀).le, inv_mul_cancel₀ hnx₀.ne']⟩
    obtain ⟨xmin, hxminS, hxmin⟩ := hS_comp.exists_isMinOn hS_ne hN.continuous_norm.continuousOn
    obtain ⟨xmax, hxmaxS, hxmax⟩ := hS_comp.exists_isMaxOn hS_ne hN.continuous_norm.continuousOn
    have hmin_pos : 0 < N xmin :=
      pos_of_ne_one fun h ↦ by simp [S, h] at hxminS
    have hmin_le_max : N xmin ≤ N xmax := hxmin hxmaxS
    refine ⟨N xmin, N xmax, hmin_pos, hmin_le_max, fun x ↦ ?_⟩
    by_cases hx : x = 1
    · simp [hx, norm_one]
    · have hnx : 0 < homNorm x :=
        lt_of_le_of_ne (homNorm_nonneg x) (Ne.symm (mt homNorm_eq_zero_iff.mp hx))
      let u : G := dilation (homNorm x)⁻¹ x
      have huS : u ∈ S := by
        change homNorm (dilation (homNorm x)⁻¹ x) = 1
        rw [homNorm_dilation (inv_pos.mpr hnx).le, inv_mul_cancel₀ hnx.ne']
      have hxu : x = dilation (homNorm x) u := (dilation_dilation_inv hnx x).symm
      have hNx : N x = homNorm x * N u := by
        conv_lhs => rw [hxu, hN.norm_dilation hnx]
      have hlo : N xmin ≤ N u := hxmin huS
      have hhi : N u ≤ N xmax := hxmax huS
      rw [hNx]
      exact ⟨mul_comm (N xmin) _ ▸ mul_le_mul_of_nonneg_left hlo hnx.le,
        mul_comm (N xmax) _ ▸ mul_le_mul_of_nonneg_left hhi hnx.le⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ ?_⟩
    have hx1 : x = 1 := Subsingleton.elim x 1
    simp [hx1, norm_one]

/-- Every closed sublevel set `{x : G | N x ≤ R}` of a homogeneous quasi-norm is compact. -/
theorem isCompact_closedBall (R : ℝ) : IsCompact {x : G | N x ≤ R} := by
  obtain ⟨c₁, _, hc₁, _, hequiv⟩ := equiv_homNorm (N := N)
  refine (isCompact_closedHomBall (R / c₁)).of_isClosed_subset
    (isClosed_le hN.continuous_norm continuous_const) fun x hx ↦ ?_
  change homNorm x ≤ R / c₁
  rw [le_div_iff₀ hc₁, mul_comm]
  exact (hequiv x).1.trans hx

/-- Automatic quasi-triangle inequality for any homogeneous quasi-norm `N`. -/
theorem exists_quasiTriangleConst :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : G, N (x * y) ≤ C * (N x + N y) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hequiv⟩ := equiv_homNorm (N := N)
  let C : ℝ := max 1 (c₂ / c₁ * quasiTriangleConst G)
  refine ⟨C, le_max_left _ _, fun x y ↦ ?_⟩
  have h1 : N (x * y) ≤ c₂ * homNorm (x * y) := (hequiv (x * y)).2
  have h2 : homNorm (x * y) ≤ quasiTriangleConst G * (homNorm x + homNorm y) :=
    homNorm_mul_le x y
  have h3 : homNorm x + homNorm y ≤ (N x + N y) / c₁ := by
    rw [le_div_iff₀ hc₁]
    linarith [(hequiv x).1, (hequiv y).1]
  have hC : c₂ / c₁ * quasiTriangleConst G ≤ C := le_max_right _ _
  calc N (x * y)
    _ ≤ c₂ * (quasiTriangleConst G * ((N x + N y) / c₁)) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans
          (mul_le_mul_of_nonneg_left h3 quasiTriangleConst_pos.le)) (hc₁.trans_le hc₁₂).le)
    _ = (c₂ / c₁ * quasiTriangleConst G) * (N x + N y) := by ring
    _ ≤ C * (N x + N y) :=
        mul_le_mul_of_nonneg_right hC (add_nonneg (hN.nonneg x) (hN.nonneg y))

end IsQuasiNorm

/-! ### Unit Sphere, Quasi-Balls, Spherical Average, and Folland–Stein Surface Measure -/

theorem isCompact_unitSphere (N : G → ℝ) [hN : IsQuasiNorm N] : IsCompact (unitSphere N) :=
  (hN.isCompact_closedBall 1).of_isClosed_subset
    (isClosed_eq hN.continuous_norm continuous_const) (fun _ hx ↦ hx.le)

theorem measurableSet_unitSphere (N : G → ℝ) [hN : IsQuasiNorm N] :
    MeasurableSet (unitSphere N) := by
  have : T2Space G := t2Space G
  exact (isCompact_unitSphere N).measurableSet

theorem unitSphere_nonempty [Nontrivial G] (N : G → ℝ) [hN : IsQuasiNorm N] :
    (unitSphere N).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G)
  have hnx₀ : 0 < N x₀ := hN.pos_of_ne_one hx₀
  refine ⟨dilation (N x₀)⁻¹ x₀, ?_⟩
  rw [mem_unitSphere_iff, hN.norm_dilation (inv_pos.mpr hnx₀), inv_mul_cancel₀ hnx₀.ne']

theorem isOpen_quasiBall (N : G → ℝ) [hN : IsQuasiNorm N] (x : G) (r : ℝ) :
    IsOpen (quasiBall N x r) :=
  isOpen_lt (hN.continuous_norm.comp (continuous_const.mul continuous_id)) continuous_const

theorem measurableSet_quasiBall (N : G → ℝ) [hN : IsQuasiNorm N] (x : G) (r : ℝ) :
    MeasurableSet (quasiBall N x r) :=
  (isOpen_quasiBall N x r).measurableSet

theorem quasiBall_eq_left_mul_dilation (N : G → ℝ) [hN : IsQuasiNorm N] (x : G) {r : ℝ}
    (hr : 0 < r) :
    quasiBall N x r = (fun y ↦ x * dilation r y) '' quasiBall N 1 1 := by
  ext y; constructor
  · intro hy
    refine ⟨dilation r⁻¹ (x⁻¹ * y), ?_, by
      dsimp only; rw [dilation_dilation_inv hr, mul_inv_cancel_left]⟩
    rw [mem_quasiBall_iff, inv_one, one_mul, hN.norm_dilation (inv_pos.mpr hr),
      inv_mul_lt_iff₀ hr, mul_one]
    exact hy
  · rintro ⟨z, hz, rfl⟩
    rw [mem_quasiBall_iff, inv_mul_cancel_left, hN.norm_dilation hr]
    have hz' : N z < 1 := by simpa using hz
    nlinarith

/-- Folland–Stein **surface measure** $\sigma_N$ on `G` supported on `unitSphere N`, defined by
$\sigma_N(E) = Q \cdot \mu(\{x \in G : 0 < N(x) \le 1,\, \delta_{N(x)^{-1}}(x) \in E\})$. -/
noncomputable def unitSphereMeasure (N : G → ℝ) : Measure G :=
  ENNReal.ofReal (homDim G) •
    Measure.map (fun x : G ↦ dilation (N x)⁻¹ x)
      ((haarMeasure G).restrict {x : G | 0 < N x ∧ N x ≤ 1})

theorem unitSphereMeasure_def (N : G → ℝ) :
    unitSphereMeasure N =
      ENNReal.ofReal (homDim G) •
        Measure.map (fun x : G ↦ dilation (N x)⁻¹ x)
          ((haarMeasure G).restrict {x : G | 0 < N x ∧ N x ≤ 1}) := rfl

private theorem measurable_radialProj (N : G → ℝ) [hN : IsQuasiNorm N] :
    Measurable (fun x : G ↦ dilation (N x)⁻¹ x) := by
  have h1 : Measurable (fun x : G ↦ (N x)⁻¹) := hN.measurable.inv
  have h2 : Measurable (fun p : ℝ × G ↦ dilation p.1 p.2) := by
    simp_rw [dilation_def]
    refine coords.symm.continuous.measurable.comp (Measurable.of_eval fun i ↦ ?_)
    exact (measurable_fst.pow_const _).mul
      ((continuous_apply i).measurable.comp (coords.continuous.measurable.comp measurable_snd))
  exact h2.comp (h1.prodMk measurable_id)

theorem unitSphereMeasure_compl_unitSphere (N : G → ℝ) [hN : IsQuasiNorm N] :
    unitSphereMeasure N (unitSphere N)ᶜ = 0 := by
  rw [unitSphereMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_radialProj N) (measurableSet_unitSphere N).compl,
    Measure.restrict_apply ((measurable_radialProj N) (measurableSet_unitSphere N).compl)]
  have hempty : ((fun x : G ↦ dilation (N x)⁻¹ x) ⁻¹' (unitSphere N)ᶜ) ∩
      {x : G | 0 < N x ∧ N x ≤ 1} = ∅ := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_unitSphere_iff,
      mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hne hx0 _
    apply hne
    rw [hN.norm_dilation (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  rw [hempty, measure_empty, mul_zero]

theorem unitSphereMeasure_ne_top (N : G → ℝ) [hN : IsQuasiNorm N] :
    unitSphereMeasure N Set.univ ≠ ⊤ := by
  rw [unitSphereMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_radialProj N) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  have hsub : {x : G | 0 < N x ∧ N x ≤ 1} ⊆ {x : G | N x ≤ 1} := fun _ hx ↦ hx.2
  exact ((measure_mono hsub).trans_lt (hN.isCompact_closedBall 1).measure_lt_top).ne

instance instIsFiniteMeasureUnitSphereMeasure (N : G → ℝ) [hN : IsQuasiNorm N] :
    IsFiniteMeasure (unitSphereMeasure N) :=
  ⟨(unitSphereMeasure_ne_top N).lt_top⟩

private theorem haarMeasure_singleton_one [Nontrivial G] : haarMeasure G ({1} : Set G) = 0 := by
  have : T2Space G := t2Space G
  rw [haarMeasure_def, Measure.map_apply coords.symm.continuous.measurable
    (measurableSet_singleton 1)]
  have hpre : coords.symm ⁻¹' ({1} : Set G) = ({0} : Set (Fin (dim G) → ℝ)) := by
    ext u; simp [coords.symm_apply_eq, coords_one]
  have hdim : 0 < dim G := dim_pos (G := G)
  have hne : Nonempty (Fin (dim G)) := ⟨⟨0, hdim⟩⟩
  rw [hpre]
  exact measure_singleton (0 : Fin (dim G) → ℝ)

theorem unitSphereMeasure_pos [Nontrivial G] (N : G → ℝ) [hN : IsQuasiNorm N] :
    0 < unitSphereMeasure N (unitSphere N) := by
  have huniv : unitSphereMeasure N Set.univ = unitSphereMeasure N (unitSphere N) := by
    rw [← measure_add_measure_compl (measurableSet_unitSphere N),
      unitSphereMeasure_compl_unitSphere N, add_zero]
  rw [← huniv, unitSphereMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_radialProj N) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (homDim_pos (G := G))).ne' ?_
  have hsub : quasiBall N 1 1 \ {1} ⊆ {x : G | 0 < N x ∧ N x ≤ 1} := by
    rintro x ⟨hxB, hx1⟩
    exact ⟨hN.pos_of_ne_one hx1, (show N x < 1 by simpa using hxB).le⟩
  have hopen : 0 < haarMeasure G (quasiBall N 1 1) :=
    (isOpen_quasiBall N 1 1).measure_pos (haarMeasure G) ⟨1, by simp [IsQuasiNorm.norm_one]⟩
  have hdiff : haarMeasure G (quasiBall N 1 1 \ {1}) = haarMeasure G (quasiBall N 1 1) :=
    measure_sdiff_null (haarMeasure_singleton_one (G := G))
  rw [← hdiff] at hopen
  exact (hopen.trans_le (measure_mono hsub)).ne'

/-- Spherical average
$u_1(x) := |\mathfrak{S}_N|^{-1} \int_{\mathfrak{S}_N} u(\delta_{N(x)} \sigma)\,d\sigma_N(\sigma)$.
-/
noncomputable def sphericalAvg (N : G → ℝ) (u : G → ℝ) (x : G) : ℝ :=
  (unitSphereMeasure N (unitSphere N)).toReal⁻¹ *
    ∫ ω in unitSphere N, u (dilation (N x) ω) ∂unitSphereMeasure N

theorem sphericalAvg_def (N : G → ℝ) (u : G → ℝ) (x : G) :
    sphericalAvg N u x =
      (unitSphereMeasure N (unitSphere N)).toReal⁻¹ *
        ∫ ω in unitSphere N, u (dilation (N x) ω) ∂unitSphereMeasure N := rfl

/-! ### Folland–Stein Polar Decomposition and Quasi-Ball Volumes -/

private noncomputable def polarCoordsMap (N : G → ℝ) (x : G) : ℝ × G :=
  (N x, dilation (N x)⁻¹ x)

private theorem measurable_polarCoordsMap (N : G → ℝ) [hN : IsQuasiNorm N] :
    Measurable (polarCoordsMap N) :=
  hN.measurable.prodMk (measurable_radialProj N)

section Polar

variable [Nontrivial G] (N : G → ℝ) [hN : IsQuasiNorm N]

private noncomputable def polarRadialMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal (r ^ (homDim G - 1)))

private theorem polarRadialMeasure_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    polarRadialMeasure (G := G) (Ioc a b) =
      ENNReal.ofReal ((b ^ homDim G - a ^ homDim G) / homDim G) := by
  have hQ : 0 < homDim G := homDim_pos (G := G)
  dsimp only [polarRadialMeasure]
  rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Ioc a b ∩ Ioi 0 = Ioc a b := inter_eq_left.mpr fun _ hx ↦ ha.trans_lt hx.1
  rw [hinter]
  have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ (homDim G - 1)) volume a b := by
    apply intervalIntegral.intervalIntegrable_rpow'; linarith
  have hnn : ∀ᵐ r ∂(volume.restrict (Ioc a b)), 0 ≤ r ^ (homDim G - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
      Real.rpow_nonneg (ha.trans hr.1.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
    ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel]

private theorem sigmaFinite_polarRadialMeasure : SigmaFinite (polarRadialMeasure (G := G)) := by
  refine ⟨⟨fun n ↦ Iic ((n : ℝ) + 1), fun _ ↦ mem_univ _, fun n ↦ ?_,
    iUnion_eq_univ_iff.mpr fun r ↦ ?_⟩⟩
  · have hsub : Iic ((n : ℝ) + 1) ∩ Ioi 0 ⊆ Ioc 0 ((n : ℝ) + 1) :=
      fun _ hx ↦ ⟨hx.2, hx.1⟩
    calc polarRadialMeasure (G := G) (Iic ((n : ℝ) + 1))
      _ = polarRadialMeasure (G := G) (Iic ((n : ℝ) + 1) ∩ Ioi 0) := by
          dsimp only [polarRadialMeasure]
          rw [withDensity_apply _ measurableSet_Iic,
            withDensity_apply _ (measurableSet_Iic.inter measurableSet_Ioi),
            Measure.restrict_restrict measurableSet_Iic,
            Measure.restrict_restrict (measurableSet_Iic.inter measurableSet_Ioi),
            inter_assoc, inter_self]
      _ ≤ polarRadialMeasure (G := G) (Ioc 0 ((n : ℝ) + 1)) := measure_mono hsub
      _ < ⊤ := by
          rw [polarRadialMeasure_Ioc le_rfl (by positivity)]; exact ENNReal.ofReal_lt_top
  · obtain ⟨n, hn⟩ := exists_nat_gt r
    exact ⟨n, mem_Iic.mpr (hn.le.trans (by linarith))⟩

private theorem polarCoordsMap_prod_eq :
    (polarRadialMeasure (G := G)).prod (unitSphereMeasure N) =
      Measure.map (polarCoordsMap N) ((haarMeasure G).restrict ({1} : Set G)ᶜ) := by
  have : T2Space G := t2Space G
  let C : Set (Set ℝ) := {s : Set ℝ | ∃ a b : ℝ, a ≤ b ∧ s = Ioc a b}
  let D : Set (Set G) := {E : Set G | MeasurableSet E}
  have hC_gen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace ℝ) := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
    · rintro _ ⟨a, b, _, rfl⟩; exact measurableSet_Ioc
    · have hborel : (inferInstance : MeasurableSpace ℝ) = borel ℝ := BorelSpace.measurable_eq
      rw [hborel, borel_eq_generateFrom_Ioc]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨a, b, hab, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨a, b, hab.le, rfl⟩
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨a₁, b₁, _, rfl⟩ _ ⟨a₂, b₂, _, rfl⟩ _
    rw [Ioc_inter_Ioc]
    by_cases h : max a₁ a₂ ≤ min b₁ b₂
    · exact ⟨max a₁ a₂, min b₁ b₂, h, rfl⟩
    · have hempty : Ioc (max a₁ a₂) (min b₁ b₂) = Ioc (0 : ℝ) 0 := by
        rw [Ioc_eq_empty (by linarith), Ioc_eq_empty (by linarith)]
      rw [hempty]
      exact ⟨0, 0, le_rfl, rfl⟩
  have hC_span : (polarRadialMeasure (G := G)).FiniteSpanningSetsIn C :=
    { set := fun n ↦ Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
      set_mem := fun n ↦ ⟨-((n : ℝ) + 1), (n : ℝ) + 1, by linarith, rfl⟩
      finite := fun n ↦ by
        have hsub : Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ∩ Ioi 0 ⊆ Ioc 0 ((n : ℝ) + 1) :=
          fun _ hx ↦ ⟨hx.2, hx.1.2⟩
        calc polarRadialMeasure (G := G) (Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
          _ = polarRadialMeasure (G := G) (Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ∩ Ioi 0) := by
              dsimp only [polarRadialMeasure]
              rw [withDensity_apply _ measurableSet_Ioc,
                withDensity_apply _ (measurableSet_Ioc.inter measurableSet_Ioi),
                Measure.restrict_restrict measurableSet_Ioc,
                Measure.restrict_restrict (measurableSet_Ioc.inter measurableSet_Ioi),
                inter_assoc, inter_self]
          _ ≤ polarRadialMeasure (G := G) (Ioc 0 ((n : ℝ) + 1)) := measure_mono hsub
          _ < ⊤ := by
              rw [polarRadialMeasure_Ioc le_rfl (by positivity)]; exact ENNReal.ofReal_lt_top
      spanning := iUnion_eq_univ_iff.mpr fun r ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt |r|
        have habs := abs_lt.mp hn
        exact ⟨n, ⟨by linarith, by linarith⟩⟩ }
  have hD_span : (unitSphereMeasure N).FiniteSpanningSetsIn D :=
    (unitSphereMeasure N).toFiniteSpanningSetsIn
  refine Measure.prod_eq_generateFrom hC_gen MeasurableSpace.generateFrom_measurableSet hC_pi
    MeasurableSpace.isPiSystem_measurableSet hC_span hD_span ?_
  rintro _ ⟨a, b, hab, rfl⟩ E hE
  rw [Measure.map_apply (measurable_polarCoordsMap N) (measurableSet_Ioc.prod hE),
    Measure.restrict_apply ((measurable_polarCoordsMap N) (measurableSet_Ioc.prod hE))]
  have h0b : ∀ r : ℝ, 0 < r →
      haarMeasure G ((polarCoordsMap N ⁻¹' (Ioc 0 r ×ˢ E)) ∩ ({1} : Set G)ᶜ) =
        ENNReal.ofReal (r ^ homDim G / homDim G) * unitSphereMeasure N E := fun r hr ↦ by
    let A₁ : Set G := {z : G | 0 < N z ∧ N z ≤ 1 ∧ dilation (N z)⁻¹ z ∈ E}
    have himg : (polarCoordsMap N ⁻¹' (Ioc 0 r ×ˢ E)) ∩ ({1} : Set G)ᶜ = dilation r '' A₁ := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_compl_iff,
        mem_singleton_iff, polarCoordsMap, mem_image, A₁, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨hx0, hxr⟩, hxE⟩, _⟩
        refine ⟨dilation r⁻¹ x, ⟨?_, ?_, ?_⟩, dilation_dilation_inv hr x⟩
        · rw [hN.norm_dilation (inv_pos.mpr hr)]; exact mul_pos (inv_pos.mpr hr) hx0
        · rw [hN.norm_dilation (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]; exact hxr
        · have hNr : N (dilation r⁻¹ x) = r⁻¹ * N x := hN.norm_dilation (inv_pos.mpr hr) x
          rw [hNr, mul_inv_rev, inv_inv]
          have hcomp : dilation ((N x)⁻¹ * r) (dilation r⁻¹ x) = dilation (N x)⁻¹ x := by
            rw [dilation_dilation (mul_pos (inv_pos.mpr hx0) hr) (inv_pos.mpr hr),
              mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
          rw [hcomp]; exact hxE
      · rintro ⟨z, ⟨hz0, hz1, hzE⟩, rfl⟩
        have hNrz : N (dilation r z) = r * N z := hN.norm_dilation hr z
        refine ⟨⟨⟨by rw [hNrz]; exact mul_pos hr hz0,
          by rw [hNrz]; nlinarith⟩, ?_⟩, ?_⟩
        · rw [hNrz, mul_inv_rev, dilation_dilation (mul_pos (inv_pos.mpr hz0) (inv_pos.mpr hr)) hr,
            mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
          exact hzE
        · intro h1
          have h0 : N (dilation r z) = 0 := by rw [h1]; exact IsQuasiNorm.norm_one
          rw [hNrz] at h0
          linarith [mul_pos hr hz0]
    rw [himg, haarMeasure_image_dilation hr, unitSphereMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_radialProj N) hE,
      Measure.restrict_apply ((measurable_radialProj N) hE)]
    have hA₁ : ((fun z : G ↦ dilation (N z)⁻¹ z) ⁻¹' E) ∩ {z : G | 0 < N z ∧ N z ≤ 1} = A₁ := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, A₁]; tauto
    rw [hA₁, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hr.le _) (homDim_pos (G := G)).le),
      div_mul_cancel₀ _ (homDim_pos (G := G)).ne']
  by_cases hb0 : b ≤ 0
  · have h1 : polarRadialMeasure (G := G) (Ioc a b) = 0 := by
      dsimp only [polarRadialMeasure]
      rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      have hempty : Ioc a b ∩ Ioi 0 = ∅ := by
        ext r; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hrb⟩, hr0⟩; linarith
      rw [hempty, setLIntegral_measure_zero _ _ (by simp)]
    have h2 : (polarCoordsMap N ⁻¹' (Ioc a b ×ˢ E)) ∩ ({1} : Set G)ᶜ = ∅ := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_compl_iff,
        mem_singleton_iff, polarCoordsMap, mem_empty_iff_false, iff_false]
      rintro ⟨⟨⟨_, hxb⟩, _⟩, hx1⟩
      linarith [hN.pos_of_ne_one hx1]
    rw [h1, zero_mul, h2, measure_empty]
  · push Not at hb0
    by_cases ha0 : a ≤ 0
    · have hIoc : Ioc a b ∩ Ioi 0 = Ioc 0 b := by
        ext r; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; constructor
        · rintro ⟨⟨_, hrb⟩, hr0⟩; exact ⟨hr0, hrb⟩
        · rintro ⟨hr0, hrb⟩; exact ⟨⟨ha0.trans_lt hr0, hrb⟩, hr0⟩
      have h1 : polarRadialMeasure (G := G) (Ioc a b) =
          ENNReal.ofReal ((b ^ homDim G - 0 ^ homDim G) / homDim G) := by
        rw [← polarRadialMeasure_Ioc le_rfl hb0.le]
        dsimp only [polarRadialMeasure]
        rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          hIoc, inter_eq_left.mpr fun _ hx ↦ (hx : _ ∧ _).1]
      have hpre : (polarCoordsMap N ⁻¹' (Ioc a b ×ˢ E)) ∩ ({1} : Set G)ᶜ =
          (polarCoordsMap N ⁻¹' (Ioc 0 b ×ˢ E)) ∩ ({1} : Set G)ᶜ := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_compl_iff,
          mem_singleton_iff, polarCoordsMap]
        constructor
        · rintro ⟨⟨⟨_, hxb⟩, hxE⟩, hx1⟩; exact ⟨⟨⟨hN.pos_of_ne_one hx1, hxb⟩, hxE⟩, hx1⟩
        · rintro ⟨⟨⟨hx0, hxb⟩, hxE⟩, hx1⟩; exact ⟨⟨⟨ha0.trans_lt hx0, hxb⟩, hxE⟩, hx1⟩
      rw [h1, hpre, h0b b hb0, Real.zero_rpow (homDim_pos (G := G)).ne', sub_zero]
    · push Not at ha0
      have hdiff : Ioc 0 b \ Ioc 0 a = Ioc a b := by
        ext r; simp only [Set.mem_sdiff, mem_Ioc]; constructor
        · rintro ⟨⟨_, hrb⟩, hna⟩
          exact ⟨lt_of_not_ge fun hle ↦ hna ⟨by linarith, hle⟩, hrb⟩
        · rintro ⟨hra, hrb⟩; exact ⟨⟨ha0.trans hra, hrb⟩, fun h ↦ not_lt.mpr h.2 hra⟩
      have hsub : Ioc 0 a ⊆ Ioc 0 b := Ioc_subset_Ioc_right hab
      have hfin_a : polarRadialMeasure (G := G) (Ioc 0 a) ≠ ⊤ := by
        rw [polarRadialMeasure_Ioc le_rfl ha0.le]; exact ENNReal.ofReal_ne_top
      rw [← hdiff, measure_sdiff hsub measurableSet_Ioc.nullMeasurableSet hfin_a,
        polarRadialMeasure_Ioc le_rfl hb0.le, polarRadialMeasure_Ioc le_rfl ha0.le,
        Real.zero_rpow (homDim_pos (G := G)).ne', sub_zero, sub_zero]
      have hpre_diff :
          (polarCoordsMap N ⁻¹' ((Ioc 0 b \ Ioc 0 a) ×ˢ E)) ∩ ({1} : Set G)ᶜ =
            ((polarCoordsMap N ⁻¹' (Ioc 0 b ×ˢ E)) ∩ ({1} : Set G)ᶜ) \
              ((polarCoordsMap N ⁻¹' (Ioc 0 a ×ˢ E)) ∩ ({1} : Set G)ᶜ) := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_prod, Set.mem_sdiff, polarCoordsMap]
        tauto
      have hpre_sub :
          (polarCoordsMap N ⁻¹' (Ioc 0 a ×ˢ E)) ∩ ({1} : Set G)ᶜ ⊆
            (polarCoordsMap N ⁻¹' (Ioc 0 b ×ˢ E)) ∩ ({1} : Set G)ᶜ :=
        inter_subset_inter_left _ (preimage_mono (prod_mono_left hsub))
      have hpre_meas :
          MeasurableSet ((polarCoordsMap N ⁻¹' (Ioc 0 a ×ˢ E)) ∩ ({1} : Set G)ᶜ) :=
        ((measurable_polarCoordsMap N) (measurableSet_Ioc.prod hE)).inter
          (measurableSet_singleton 1).compl
      have hpre_fin :
          haarMeasure G ((polarCoordsMap N ⁻¹' (Ioc 0 a ×ˢ E)) ∩ ({1} : Set G)ᶜ) ≠ ⊤ := by
        rw [h0b a ha0]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (unitSphereMeasure N) E)
      rw [hpre_diff, measure_sdiff hpre_sub hpre_meas.nullMeasurableSet hpre_fin,
        h0b b hb0, h0b a ha0,
        ← ENNReal.sub_mul (fun _ _ ↦ measure_ne_top (unitSphereMeasure N) E),
        ← ENNReal.ofReal_sub _
          (div_nonneg (Real.rpow_nonneg ha0.le _) (homDim_pos (G := G)).le)]

/-- **Folland–Stein polar integration** (`ℝ≥0∞`): for every Borel measurable `f : G → ℝ≥0∞`,
$\int_G f(x)\,d\mu(x) =
  \int_0^\infty r^{Q-1}\int_{\mathfrak{S}_N} f(\delta_r\omega)\,d\sigma_N(\omega)\,dr$. -/
theorem lintegral_eq_polar {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : G, f x ∂haarMeasure G =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (homDim G - 1)) *
          ∫⁻ ω in unitSphere N, f (dilation r ω) ∂unitSphereMeasure N := by
  have : T2Space G := t2Space G
  let g : ℝ × G → ℝ≥0∞ := fun p ↦ f (dilation p.1 p.2)
  have hg : Measurable g := by
    refine hf.comp ?_
    simp_rw [dilation_def]
    refine coords.symm.continuous.measurable.comp (Measurable.of_eval fun i ↦ ?_)
    exact (measurable_fst.pow_const _).mul
      ((continuous_apply i).measurable.comp (coords.continuous.measurable.comp measurable_snd))
  have hcomp : ∀ x ∈ ({1} : Set G)ᶜ, g (polarCoordsMap N x) = f x := fun x hx ↦ by
    have hx0 : 0 < N x := hN.pos_of_ne_one hx
    change f (dilation (N x) (dilation (N x)⁻¹ x)) = f x
    rw [dilation_dilation_inv hx0]
  have h1 : ∫⁻ x : G, f x ∂haarMeasure G =
      ∫⁻ x in ({1} : Set G)ᶜ, g (polarCoordsMap N x) ∂haarMeasure G := by
    rw [← lintegral_add_compl f (measurableSet_singleton (1 : G)),
      setLIntegral_measure_zero _ _ (haarMeasure_singleton_one (G := G)), zero_add]
    exact setLIntegral_congr_fun (measurableSet_singleton 1).compl fun x hx ↦ (hcomp x hx).symm
  rw [h1, ← lintegral_map hg (measurable_polarCoordsMap N), ← polarCoordsMap_prod_eq N]
  have hsf : SigmaFinite (polarRadialMeasure (G := G)) := sigmaFinite_polarRadialMeasure (G := G)
  rw [lintegral_prod g hg.aemeasurable]
  dsimp only [polarRadialMeasure]
  have hdens_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (homDim G - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi (0 : ℝ)))
      hdens_meas (hg.lintegral_prod_right')]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  dsimp only [g, Pi.mul_apply]
  congr 1
  rw [← lintegral_add_compl (fun ω ↦ f (dilation r ω)) (measurableSet_unitSphere N),
    setLIntegral_measure_zero _ _ (unitSphereMeasure_compl_unitSphere N), add_zero]

/-- **Folland–Stein polar integration** (Bochner integral): for every Bochner integrable
`f : G → E` into a Banach space `E`,
$\int_G f(x)\,d\mu(x) =
  \int_0^\infty r^{Q-1}\int_{\mathfrak{S}_N} f(\delta_r\omega)\,d\sigma_N(\omega)\,dr$. -/
theorem integral_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : Integrable f (haarMeasure G)) :
    ∫ x : G, f x ∂haarMeasure G =
      ∫ r in Ioi (0 : ℝ),
        r ^ (homDim G - 1) • ∫ ω in unitSphere N, f (dilation r ω) ∂unitSphereMeasure N := by
  have : T2Space G := t2Space G
  let g : ℝ × G → E := fun p ↦ f (dilation p.1 p.2)
  have hcomp : ∀ x ∈ ({1} : Set G)ᶜ, g (polarCoordsMap N x) = f x := fun x hx ↦ by
    have hx0 : 0 < N x := hN.pos_of_ne_one hx
    change f (dilation (N x) (dilation (N x)⁻¹ x)) = f x
    rw [dilation_dilation_inv hx0]
  have hmeas_d : Measurable (fun p : ℝ × G ↦ dilation p.1 p.2) := by
    simp_rw [dilation_def]
    refine coords.symm.continuous.measurable.comp (Measurable.of_eval fun i ↦ ?_)
    exact (measurable_fst.pow_const _).mul
      ((continuous_apply i).measurable.comp (coords.continuous.measurable.comp measurable_snd))
  have hmap_id : Measure.map (fun p : ℝ × G ↦ dilation p.1 p.2)
      (Measure.map (polarCoordsMap N) ((haarMeasure G).restrict ({1} : Set G)ᶜ)) =
      (haarMeasure G).restrict ({1} : Set G)ᶜ := by
    rw [Measure.map_map hmeas_d (measurable_polarCoordsMap N)]
    refine (Measure.map_congr (ae_restrict_of_forall_mem (measurableSet_singleton 1).compl
      fun x hx ↦ ?_)).trans Measure.map_id
    exact dilation_dilation_inv (hN.pos_of_ne_one hx) x
  have hg_meas : AEStronglyMeasurable g
      (Measure.map (polarCoordsMap N) ((haarMeasure G).restrict ({1} : Set G)ᶜ)) :=
    (hmap_id ▸ hf.restrict.aestronglyMeasurable).comp_aemeasurable hmeas_d.aemeasurable
  have hg_int : Integrable g ((polarRadialMeasure (G := G)).prod (unitSphereMeasure N)) := by
    rw [polarCoordsMap_prod_eq N, integrable_map_measure hg_meas
      (measurable_polarCoordsMap N).aemeasurable]
    exact hf.integrableOn.congr_fun (fun x hx ↦ (hcomp x hx).symm)
      (measurableSet_singleton 1).compl
  have h1 : ∫ x : G, f x ∂haarMeasure G =
      ∫ x in ({1} : Set G)ᶜ, g (polarCoordsMap N x) ∂haarMeasure G := by
    rw [← integral_add_compl (measurableSet_singleton (1 : G)) hf,
      setIntegral_measure_zero _ (haarMeasure_singleton_one (G := G)), zero_add]
    exact setIntegral_congr_fun (measurableSet_singleton 1).compl fun x hx ↦ (hcomp x hx).symm
  rw [h1, ← integral_map (measurable_polarCoordsMap N).aemeasurable hg_meas,
    ← polarCoordsMap_prod_eq N]
  have hsf : SigmaFinite (polarRadialMeasure (G := G)) := sigmaFinite_polarRadialMeasure (G := G)
  rw [integral_prod g hg_int]
  let ρ : ℝ → ℝ≥0 := fun r ↦ Real.toNNReal (r ^ (homDim G - 1))
  have hρ_meas : Measurable ρ :=
    (measurable_id.pow_const _).real_toNNReal
  have hrad_eq : polarRadialMeasure (G := G) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r ↦ (ρ r : ℝ≥0∞)) := by
    dsimp only [polarRadialMeasure, ρ]
    refine withDensity_congr_ae (ae_of_all _ fun _ ↦ rfl)
  rw [hrad_eq, integral_withDensity_eq_integral_smul hρ_meas]
  have hrestrict_sph : (unitSphereMeasure N).restrict (unitSphere N) = unitSphereMeasure N := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    exact unitSphereMeasure_compl_unitSphere N
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  dsimp only [g, ρ]
  rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.rpow_nonneg (mem_Ioi.mp hr).le _), hrestrict_sph]

/-- **Exact quasi-ball volume**: $\mu(B_N(x, R)) = \frac{R^Q \sigma_N(\mathfrak{S}_N)}{Q}$ for all
$x \in G$ and $R > 0$. -/
theorem haarMeasure_quasiBall (x : G) {R : ℝ} (hR : 0 < R) :
    haarMeasure G (quasiBall N x R) =
      ENNReal.ofReal (R ^ homDim G / homDim G) * unitSphereMeasure N (unitSphere N) := by
  have hQ : 0 < homDim G := homDim_pos (G := G)
  have hcomp_img :
      (fun y : G ↦ x * y) '' (dilation R '' quasiBall N 1 1) =
        (fun y : G ↦ x * dilation R y) '' quasiBall N 1 1 :=
    Set.image_image _ _ _
  have hpre : (fun y : G ↦ x * y) '' (dilation R '' quasiBall N 1 1) =
      (fun y : G ↦ x⁻¹ * y) ⁻¹' (dilation R '' quasiBall N 1 1) := by
    ext y; simp [Set.mem_image, eq_inv_mul_iff_mul_eq]
  rw [quasiBall_eq_left_mul_dilation N x hR, ← hcomp_img, hpre, measure_preimage_mul,
    haarMeasure_image_dilation hR, ← setLIntegral_one,
    ← lintegral_indicator (measurableSet_quasiBall N 1 1) (fun _ ↦ (1 : ℝ≥0∞)),
    lintegral_eq_polar N (measurable_const.indicator (measurableSet_quasiBall N 1 1))]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (homDim G - 1)) *
        ∫⁻ ω in unitSphere N, (quasiBall N 1 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (dilation r ω)
          ∂unitSphereMeasure N =
      (Ioo 0 1).indicator (fun r ↦ ENNReal.ofReal (r ^ (homDim G - 1)) *
        unitSphereMeasure N (unitSphere N)) r := by
    intro r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    by_cases hr1 : r < 1
    · rw [indicator_of_mem (show r ∈ Ioo 0 1 from ⟨hr0, hr1⟩)]
      congr 1
      refine (setLIntegral_congr_fun (measurableSet_unitSphere N) fun ω hω ↦ ?_).trans
        (by rw [setLIntegral_one])
      rw [indicator_of_mem]
      rw [mem_quasiBall_iff, inv_one, one_mul, hN.norm_dilation hr0, mem_unitSphere_iff.mp hω,
        mul_one]
      exact hr1
    · rw [indicator_of_notMem (show r ∉ Ioo 0 1 from fun h ↦ hr1 h.2)]
      have hzero : ∫⁻ ω in unitSphere N,
          (quasiBall N 1 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (dilation r ω) ∂unitSphereMeasure N =
          0 := by
        refine setLIntegral_eq_zero (measurableSet_unitSphere N) fun ω hω ↦ ?_
        rw [indicator_of_notMem]
        · rfl
        · rw [mem_quasiBall_iff, inv_one, one_mul, hN.norm_dilation hr0, mem_unitSphere_iff.mp hω,
            mul_one]
          exact hr1
      rw [hzero, mul_zero]
  have hinter01 : Ioo (0 : ℝ) 1 ∩ Ioi 0 = Ioo 0 1 := inter_eq_left.mpr fun _ hx ↦ hx.1
  have hpow_meas : Measurable (fun a : ℝ ↦ ENNReal.ofReal (a ^ (homDim G - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    hinter01, lintegral_mul_const _ hpow_meas,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := (1 : ℝ)))]
  have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ (homDim G - 1)) volume 0 1 := by
    apply intervalIntegral.intervalIntegrable_rpow'; linarith
  have hnn : ∀ᵐ r : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), (0 : ℝ) ≤ r ^ (homDim G - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ Real.rpow_nonneg hr.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), Real.one_rpow, sub_zero, sub_add_cancel, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  congr 2; ring

/-- Every quasi-sphere $\{y \in G : N(x^{-1} y) = R\}$ has Haar measure zero. -/
theorem haarMeasure_quasiSphere_eq_zero (x : G) (R : ℝ) :
    haarMeasure G {y : G | N (x⁻¹ * y) = R} = 0 := by
  by_cases hR : R ≤ 0
  · rcases lt_or_eq_of_le hR with hlt | h0
    · have hempty : {y : G | N (x⁻¹ * y) = R} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun y hy ↦ not_lt.mpr (hN.nonneg _) (hy ▸ hlt)
      rw [hempty, measure_empty]
    · subst h0
      have hsing : {y : G | N (x⁻¹ * y) = 0} = {x} := by
        ext y; simp [hN.eq_zero_iff, inv_mul_eq_one]
      have hpre : ({x} : Set G) = (fun y : G ↦ x⁻¹ * y) ⁻¹' ({1} : Set G) := by
        ext y; simp [eq_comm]
      rw [hsing, hpre, measure_preimage_mul, haarMeasure_singleton_one]
  · push Not at hR
    have hpre : {y : G | N (x⁻¹ * y) = R} = (fun y : G ↦ x⁻¹ * y) ⁻¹' {y : G | N y = R} := rfl
    rw [hpre, measure_preimage_mul, ← setLIntegral_one,
      ← lintegral_indicator (isClosed_eq hN.continuous_norm continuous_const).measurableSet
        (fun _ ↦ (1 : ℝ≥0∞)),
      lintegral_eq_polar N (measurable_const.indicator
        (isClosed_eq hN.continuous_norm continuous_const).measurableSet)]
    have hzero_ae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        ENNReal.ofReal (r ^ (homDim G - 1)) *
          ∫⁻ ω in unitSphere N,
            ({y : G | N y = R}).indicator (fun _ ↦ (1 : ℝ≥0∞)) (dilation r ω)
              ∂unitSphereMeasure N = 0 := by
      have hae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ≠ R := by
        rw [ae_iff]; push Not
        exact measure_mono_null (fun r hr ↦ hr) (measure_singleton R)
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with r hrR hr
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hzero : ∫⁻ ω in unitSphere N,
          ({y : G | N y = R}).indicator (fun _ ↦ (1 : ℝ≥0∞)) (dilation r ω) ∂unitSphereMeasure N =
          0 := by
        refine setLIntegral_eq_zero (measurableSet_unitSphere N) fun ω hω ↦ ?_
        rw [indicator_of_notMem]
        · rfl
        · simp [hN.norm_dilation hr0, mem_unitSphere_iff.mp hω, hrR]
      rw [hzero, mul_zero]
    exact lintegral_eq_zero_of_ae_eq_zero hzero_ae

/-- Every nontrivial homogeneous group equipped with a homogeneous quasi-norm `N` admits a
metric-measure polar decomposition at every basepoint `a : G`. -/
theorem hasPolarDecompositionAt_of_isQuasiNorm (a : G) :
    HasPolarDecompositionAt (haarMeasure G) (fun x y ↦ N (x⁻¹ * y)) a
      (Measure.comap Subtype.val (unitSphereMeasure N))
      (fun r (ω : unitSphere N) ↦ a * dilation r ω.1) (fun r _ ↦ r ^ (homDim G - 1)) := by
  have : T2Space G := t2Space G
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpre : ({a} : Set G) = (fun y : G ↦ a⁻¹ * y) ⁻¹' ({1} : Set G) := by
      ext y; simp [eq_comm]
    rw [hpre, measure_preimage_mul, haarMeasure_singleton_one]
  · intro r hr ω
    dsimp only
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
      hN.norm_inv, hN.norm_dilation hr, mem_unitSphere_iff.mp ω.2, mul_one]
  · intro ω
    have hcont : Continuous (fun r : ℝ ↦ a * dilation r ω.1) :=
      continuous_const.mul (by
        simp_rw [dilation_def]
        refine coords.symm.continuous.comp (continuous_pi fun i ↦ ?_)
        exact (continuous_id.rpow_const fun _ ↦ Or.inr (weights_pos (G := G) i).le).mul
          continuous_const)
    have h0 : a * dilation (0 : ℝ) ω.1 = a := by simp
    simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · intro f hf
    have hmap : Measure.map (fun x : G ↦ a * x) (haarMeasure G) = haarMeasure G :=
      Measure.IsMulLeftInvariant.map_mul_left_eq_self a
    have hmap_int :
        ∫⁻ x : G, f x ∂Measure.map (fun x : G ↦ a * x) (haarMeasure G) =
          ∫⁻ x : G, f (a * x) ∂haarMeasure G :=
      lintegral_map hf (continuous_const_mul a).measurable
    have hpol := lintegral_eq_polar N (hf.comp (continuous_const_mul a).measurable)
    rw [← hmap, hmap_int]
    refine hpol.trans (setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [lintegral_subtype_comap (measurableSet_unitSphere N)
        (f := fun x : G ↦ f (a * dilation r x) * ENNReal.ofReal (r ^ (homDim G - 1))),
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      mul_comm]

end Polar

end GeneralQuasiNorm

/-! ### Metric-Measure Polar Decomposition Witnesses: Euclidean and Heisenberg Groups -/

section MetricWitnesses

/-- Euclidean space `Multiplicative (Fin d → ℝ)` carries the standard Euclidean quasi-norm
$x \mapsto \|x\|_2 = \sqrt{\sum_{i=1}^d x_i^2}$. -/
instance instIsQuasiNormEuclidean (d : ℕ) :
    IsQuasiNorm (fun x : Multiplicative (Fin d → ℝ) ↦
      ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖) where
  continuous_norm :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_id)
  nonneg _ := norm_nonneg _
  norm_inv x := by
    rw [toAdd_inv, WithLp.toLp_neg, norm_neg]
  norm_dilation {r} hr x := by
    have heq : Multiplicative.toAdd (dilation r x) = r • Multiplicative.toAdd x := by
      ext i
      change Multiplicative.toAdd
        ((multiplicativePiCoords d).symm fun j ↦ r ^ (1 : ℝ) * multiplicativePiCoords d x j) i =
        r * Multiplicative.toAdd x i
      simp [Real.rpow_one]
    rw [heq, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hr.le]
  eq_zero_iff {x} := by
    rw [norm_eq_zero, WithLp.toLp_eq_zero]
    rfl

/-- The real Heisenberg group `TauCeti.HeisenbergGroup ℝ` carries the Korányi–Cygan homogeneous
quasi-norm `TauCeti.HeisenbergGroup.koranyiNorm`. -/
instance instIsQuasiNormKoranyiNorm :
    IsQuasiNorm (TauCeti.HeisenbergGroup.koranyiNorm : TauCeti.HeisenbergGroup ℝ → ℝ) where
  continuous_norm := by
    have hdef : (TauCeti.HeisenbergGroup.koranyiNorm : TauCeti.HeisenbergGroup ℝ → ℝ) =
        fun p ↦ √(√((p.x ^ 2 + p.y ^ 2) ^ 2 + 16 * TauCeti.HeisenbergGroup.balancedZ p ^ 2)) :=
      funext TauCeti.HeisenbergGroup.koranyiNorm_def
    have hx := TauCeti.HeisenbergGroup.continuous_x (R := ℝ)
    have hy := TauCeti.HeisenbergGroup.continuous_y (R := ℝ)
    have hz := TauCeti.HeisenbergGroup.continuous_z (R := ℝ)
    have hbz : Continuous (TauCeti.HeisenbergGroup.balancedZ : TauCeti.HeisenbergGroup ℝ → ℝ) :=
      hz.sub ((hx.mul hy).div_const 2)
    rw [hdef]; fun_prop
  nonneg := TauCeti.HeisenbergGroup.koranyiNorm_nonneg
  norm_inv := TauCeti.HeisenbergGroup.koranyiNorm_inv
  norm_dilation {r} hr p := by
    rw [heisenberg_dilation_eq_koranyi, TauCeti.HeisenbergGroup.koranyiNorm_dilation,
      abs_of_pos hr]
  eq_zero_iff := TauCeti.HeisenbergGroup.koranyiNorm_eq_zero_iff

/-- For every $d \ge 1$ and every basepoint $a$, `Multiplicative (Fin d → ℝ)` with Euclidean
distance $d(x, y) = \|y - x\|_2$ admits a metric-measure polar decomposition at $a$ with Jacobian
$r^{d - 1}$. -/
theorem hasPolarDecompositionAt_euclidean {d : ℕ} (hd : 0 < d)
    (a : Multiplicative (Fin d → ℝ)) :
    let N : Multiplicative (Fin d → ℝ) → ℝ :=
      fun x ↦ ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖
    HasPolarDecompositionAt (haarMeasure (Multiplicative (Fin d → ℝ)))
      (fun x y ↦ N (x⁻¹ * y)) a
      (Measure.comap Subtype.val (unitSphereMeasure N))
      (fun r (ω : unitSphere N) ↦ a * dilation r ω.1) (fun r _ ↦ r ^ (d - 1 : ℝ)) := by
  have : Nontrivial (Multiplicative (Fin d → ℝ)) := nontrivial_multiplicative_pi hd
  simpa using hasPolarDecompositionAt_of_isQuasiNorm
    (fun x : Multiplicative (Fin d → ℝ) ↦ ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖) a

/-- On the real Heisenberg group `TauCeti.HeisenbergGroup ℝ` ($Q = 4$), the Korányi–Cygan gauge
admits a metric-measure polar decomposition at every basepoint $a$ with Jacobian $r^3$. -/
theorem hasPolarDecompositionAt_heisenberg_koranyi (a : TauCeti.HeisenbergGroup ℝ) :
    HasPolarDecompositionAt (haarMeasure (TauCeti.HeisenbergGroup ℝ))
      (fun p q ↦ TauCeti.HeisenbergGroup.koranyiNorm (p⁻¹ * q)) a
      (Measure.comap Subtype.val (unitSphereMeasure TauCeti.HeisenbergGroup.koranyiNorm))
      (fun r (ω : unitSphere TauCeti.HeisenbergGroup.koranyiNorm) ↦ a * dilation r ω.1)
      (fun r _ ↦ r ^ (3 : ℝ)) := by
  have : Nontrivial (TauCeti.HeisenbergGroup ℝ) := nontrivial_heisenberg
  have hQ : homDim (TauCeti.HeisenbergGroup ℝ) - 1 = (3 : ℝ) := by
    rw [homDim_heisenberg]; norm_num
  have h := hasPolarDecompositionAt_of_isQuasiNorm TauCeti.HeisenbergGroup.koranyiNorm a
  simpa only [hQ] using h

end MetricWitnesses

end HomogeneousGroup
