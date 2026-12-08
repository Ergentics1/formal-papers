module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum
public import TauCeti.Analysis.Complex.RiemannSurface.ComplexTorus

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnipotentFlow
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Torus Stratum Model and EMM Predicate Witnesses (under standard Lean axioms)

This (under standard Lean axioms) companion module to
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum` supplies concrete `[Nontrivial]`
positive and negative witnesses for the Eskin–Mirzakhani–Mohammadi stratum predicates:

1. **Curved quadratic hypersurface negative witness (`Dynamics.ProdTorusPeriodCone`)**: on the
   $4$-dimensional product period cone `TorusPeriodCone × TorusPeriodCone` with sum-of-areas
   functional `prodTorusConeArea`, the equal-area locus `equalAreaSlice` is nonempty, closed, and
   $\mathrm{SL}_2(\mathbb{R})$-invariant, yet **not** an immersed affine invariant submanifold
   (`Dynamics.not_isAffineInvariantSubmanifold_equalAreaSlice`).
2. **Concrete translation structure on $\mathbb{C} / \mathbb{Z}[i]$ and stratum counterexamples**:
   the standard holomorphic $1$-form $dz$ on the Gaussian complex torus $\mathbb{C} / \mathbb{Z}[i]$
   gives a concrete `[Nontrivial]` witness of `Dynamics.TranslationStructure`
   (`Dynamics.nonempty_translationStructure_torus`), paired with negative witnesses for
   `Dynamics.IsAbelianStratum` at genus $0$ (`Dynamics.not_isAbelianStratum_zero_genus`) and for
   non-quadratic area (`Dynamics.not_isAbelianStratum_torusPeriodCone_const`).
3. **Genus-$1$ torus stratum quotient (`Dynamics.TorusStratum`) and Masur–Veech cone measure**:
   equipping $\mathcal{H}(0) \cong \mathbb{R}_{>0} \times (\mathrm{SL}_2(\mathbb{R}) /
   \mathrm{SL}_2(\mathbb{Z}))$ with its local-covering integral period atlas makes it a
   $2$-dimensional integral period manifold (`Dynamics.isIntegralPeriodManifold_torusStratum`)
   with connected unit-area locus (`Dynamics.connectedSpace_unitAreaLocus_torusStratum`). Its
   normalized Masur–Veech measure `Dynamics.torusStratumMasurVeechProb` is an
   $\mathrm{SL}_2(\mathbb{R})$-preserving Borel probability measure
   (`Dynamics.torusStratumMasurVeechProb_isProbabilityMeasure_and_sl2_mp`) whose degree-$4$
   homogeneous cone measure pushes forward locally under period charts to $12 / \pi^2$ times
   Lebesgue measure (`Dynamics.local_chart_map_homogeneousConeMeasure_torusStratum`).

## Main declarations

- `Dynamics.ProdTorusPeriodCone`, `Dynamics.prodTorusConeArea`,
  `Dynamics.isIntegralPeriodManifold_prodTorusPeriodCone`, `Dynamics.equalAreaSlice`,
  `Dynamics.equalAreaSlice_nonempty_closed_sl2_invariant`,
  `Dynamics.not_isAffineInvariantSubmanifold_equalAreaSlice`.
- `Dynamics.gaussianLattice`, `Dynamics.GaussianTorus`, `Dynamics.gaussianTorusDz`,
  `Dynamics.gaussianTorusTranslationStructure`, `Dynamics.nonempty_translationStructure_torus`,
  `Dynamics.not_isAbelianStratum_zero_genus`,
  `Dynamics.not_isAbelianStratum_torusPeriodCone_const`.
- `Dynamics.TorusStratum`, `Dynamics.torusStratumArea`, `Dynamics.torusPeriodConeProj`,
  `Dynamics.torusPeriodConeProj_sl2_smul`, `Dynamics.torusPeriodConeProj_posReal_smul`,
  `Dynamics.exists_localInverse_of_mem_atlas_torusStratum`,
  `Dynamics.isIntegralPeriodManifold_torusStratum`,
  `Dynamics.connectedSpace_unitAreaLocus_torusStratum`, `Dynamics.torusStratumMasurVeechProb`,
  `Dynamics.torusStratumMasurVeechProb_isProbabilityMeasure_and_sl2_mp`,
  `Dynamics.local_chart_map_homogeneousConeMeasure_torusStratum`.
-/

@[expose] public section

noncomputable section

open Filter IsManifold MeasureTheory Set Topology UpperHalfPlane ModularGroup
open scoped Dynamics ENNReal Manifold Matrix MatrixGroups Pointwise

namespace Dynamics

/-! ### 1. Product period cone and curved equal-area hypersurface negative witness -/

section CurvedHypersurfaceWitness

/-- Concrete $4$-dimensional product period cone `TorusPeriodCone × TorusPeriodCone`. -/
abbrev ProdTorusPeriodCone : Type := TorusPeriodCone × TorusPeriodCone

/-- Sum-of-areas quadratic functional on `Dynamics.ProdTorusPeriodCone`. -/
def prodTorusConeArea (p : ProdTorusPeriodCone) : ℝ := torusConeArea p.1 + torusConeArea p.2

/-- Definitional formula for `Dynamics.prodTorusConeArea`. -/
lemma prodTorusConeArea_def (p : ProdTorusPeriodCone) :
    prodTorusConeArea p = torusConeArea p.1 + torusConeArea p.2 := rfl

/-- Concatenate two $2$-dimensional period pairs into a $4$-dimensional period pair. -/
def periodSpaceTwoProdToFour (p : PeriodSpace 2 × PeriodSpace 2) : PeriodSpace 4 :=
  (![p.1.1 0, p.1.1 1, p.2.1 0, p.2.1 1], ![p.1.2 0, p.1.2 1, p.2.2 0, p.2.2 1])

/-- Definitional formula for `Dynamics.periodSpaceTwoProdToFour`. -/
lemma periodSpaceTwoProdToFour_def (p : PeriodSpace 2 × PeriodSpace 2) :
    periodSpaceTwoProdToFour p =
      (![p.1.1 0, p.1.1 1, p.2.1 0, p.2.1 1], ![p.1.2 0, p.1.2 1, p.2.2 0, p.2.2 1]) := rfl

/-- Split a $4$-dimensional period pair into two $2$-dimensional period pairs. -/
def periodSpaceFourToTwoProd (q : PeriodSpace 4) : PeriodSpace 2 × PeriodSpace 2 :=
  ((![q.1 0, q.1 1], ![q.2 0, q.2 1]), (![q.1 2, q.1 3], ![q.2 2, q.2 3]))

/-- Definitional formula for `Dynamics.periodSpaceFourToTwoProd`. -/
lemma periodSpaceFourToTwoProd_def (q : PeriodSpace 4) :
    periodSpaceFourToTwoProd q =
      ((![q.1 0, q.1 1], ![q.2 0, q.2 1]), (![q.1 2, q.1 3], ![q.2 2, q.2 3])) := rfl

/-- Open cone image of `ProdTorusPeriodCone` inside `PeriodSpace 4`. -/
def prodTorusPeriodTargetOpen : TopologicalSpace.Opens (PeriodSpace 4) :=
  ⟨{q : PeriodSpace 4 |
      0 < q.1 0 * q.2 1 - q.1 1 * q.2 0 ∧ 0 < q.1 2 * q.2 3 - q.1 3 * q.2 2},
    (isOpen_lt continuous_const (by fun_prop :
      Continuous fun q : PeriodSpace 4 ↦ q.1 0 * q.2 1 - q.1 1 * q.2 0)).inter
    (isOpen_lt continuous_const (by fun_prop :
      Continuous fun q : PeriodSpace 4 ↦ q.1 2 * q.2 3 - q.1 3 * q.2 2))⟩

/-- Membership criterion for `Dynamics.prodTorusPeriodTargetOpen`. -/
@[simp] lemma mem_prodTorusPeriodTargetOpen_iff (q : PeriodSpace 4) :
    q ∈ prodTorusPeriodTargetOpen ↔
      0 < q.1 0 * q.2 1 - q.1 1 * q.2 0 ∧ 0 < q.1 2 * q.2 3 - q.1 3 * q.2 2 := Iff.rfl

/-- Homeomorphism identifying `ProdTorusPeriodCone` with `prodTorusPeriodTargetOpen`. -/
def prodTorusPeriodHomeomorph : ProdTorusPeriodCone ≃ₜ prodTorusPeriodTargetOpen where
  toFun p := ⟨periodSpaceTwoProdToFour (p.1.1, p.2.1), And.intro p.1.2 p.2.2⟩
  invFun q :=
    (⟨(periodSpaceFourToTwoProd q.1).1, q.2.1⟩, ⟨(periodSpaceFourToTwoProd q.1).2, q.2.2⟩)
  left_inv p := by
    have h : periodSpaceFourToTwoProd (periodSpaceTwoProdToFour (p.1.1, p.2.1)) = (p.1.1, p.2.1) :=
      by ext i <;> fin_cases i <;> rfl
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  right_inv q := Subtype.ext (by ext i <;> fin_cases i <;> rfl)
  continuous_toFun := by
    have hc : Continuous periodSpaceTwoProdToFour := by
      refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_) <;>
        fin_cases i <;> dsimp [periodSpaceTwoProdToFour] <;> fun_prop
    exact (hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun := by
    have hc : Continuous periodSpaceFourToTwoProd := by
      refine Continuous.prodMk
        (Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_))
        (Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)) <;>
        fin_cases i <;> dsimp [periodSpaceFourToTwoProd] <;> fun_prop
    exact ((continuous_fst.comp (hc.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_snd.comp (hc.comp continuous_subtype_val)).subtype_mk _)

/-- Evaluation formula for `Dynamics.prodTorusPeriodHomeomorph`. -/
@[simp] lemma prodTorusPeriodHomeomorph_apply_val (p : ProdTorusPeriodCone) :
    (prodTorusPeriodHomeomorph p).1 = periodSpaceTwoProdToFour (p.1.1, p.2.1) := rfl

/-- Inverse evaluation formula for `Dynamics.prodTorusPeriodHomeomorph`. -/
@[simp] lemma prodTorusPeriodHomeomorph_symm_apply (q : prodTorusPeriodTargetOpen) :
    prodTorusPeriodHomeomorph.symm q =
      (⟨(periodSpaceFourToTwoProd q.1).1, q.2.1⟩, ⟨(periodSpaceFourToTwoProd q.1).2, q.2.2⟩) := rfl

/-- Global period chart identifying `ProdTorusPeriodCone` with an open cone in `PeriodSpace 4`. -/
def prodTorusPeriodChart : OpenPartialHomeomorph ProdTorusPeriodCone (PeriodSpace 4) :=
  prodTorusPeriodHomeomorph.toOpenPartialHomeomorph.trans
    (prodTorusPeriodTargetOpen.openPartialHomeomorphSubtypeCoe
      ⟨⟨(![1, 0, 1, 0], ![0, 1, 0, 1]), by
        change 0 < (1 : ℝ) * 1 - 0 * 0 ∧ 0 < (1 : ℝ) * 1 - 0 * 0; norm_num⟩⟩)

/-- Evaluation formula for `Dynamics.prodTorusPeriodChart`. -/
@[simp] lemma prodTorusPeriodChart_apply (p : ProdTorusPeriodCone) :
    prodTorusPeriodChart p = periodSpaceTwoProdToFour (p.1.1, p.2.1) := rfl

private lemma prodTorusPeriodChart_source : prodTorusPeriodChart.source = Set.univ := by
  ext p; simp [prodTorusPeriodChart]

/-- Single-chart period atlas on `ProdTorusPeriodCone` modeled on `PeriodSpace 4`. -/
scoped instance instChartedSpaceProdTorusPeriodCone :
    ChartedSpace (PeriodSpace 4) ProdTorusPeriodCone where
  atlas := {prodTorusPeriodChart}
  chartAt _ := prodTorusPeriodChart
  mem_chart_source _ := by rw [prodTorusPeriodChart_source]; trivial
  chart_mem_atlas _ := rfl

/-- Positive `[Nontrivial]` witness for `Dynamics.IsIntegralPeriodManifold` in dimension `4`:
`ProdTorusPeriodCone` with `prodTorusConeArea` is an integral period manifold. -/
instance isIntegralPeriodManifold_prodTorusPeriodCone :
    IsIntegralPeriodManifold 4 ProdTorusPeriodCone prodTorusConeArea where
  isQuadraticConeScaling :=
    let hq := IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2) (A := torusConeArea)
    { continuous_area :=
        (hq.continuous_area.comp continuous_fst).add (hq.continuous_area.comp continuous_snd)
      continuousSMul :=
        let _ := hq.continuousSMul
        ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
          (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
      area_pos := fun p ↦ add_pos p.1.2 p.2.2
      area_smul := fun r p ↦ by
        change torusConeArea (r • p.1) + torusConeArea (r • p.2) =
          (r : ℝ) ^ 2 * (torusConeArea p.1 + torusConeArea p.2)
        rw [hq.area_smul, hq.area_smul]; ring }
  continuousSMul_sl2 :=
    let _ := IsIntegralPeriodManifold.continuousSMul_sl2 (d := 2) (A := torusConeArea)
    ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
  area_sl2_invariant := fun g p ↦ by
    change torusConeArea (g • p.1) + torusConeArea (g • p.2) =
      torusConeArea p.1 + torusConeArea p.2
    rw [IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusConeArea) g p.1,
      IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusConeArea) g p.2]
  smul_comm_posReal := fun g r p ↦ Prod.ext
    (IsIntegralPeriodManifold.smul_comm_posReal (d := 2) (A := torusConeArea) g r p.1)
    (IsIntegralPeriodManifold.smul_comm_posReal (d := 2) (A := torusConeArea) g r p.2)
  integral_transitions := fun _ _ he₁ he₂ _ _ ↦ by
    rw [Set.mem_singleton_iff.mp he₁, Set.mem_singleton_iff.mp he₂]
    exact ⟨Set.univ, 1, isOpen_univ, trivial, by rw [prodTorusPeriodChart_source, inter_univ],
      fun _ _ ↦ by simp⟩
  local_sl2_linear := fun _ he _ _ ↦ by
    rw [Set.mem_singleton_iff.mp he]
    refine Filter.Eventually.of_forall fun g ↦
      ⟨by rw [prodTorusPeriodChart_source]; trivial, ?_⟩
    ext i <;> fin_cases i <;>
      simp [prodTorusPeriodChart, prodTorusPeriodHomeomorph, periodSpaceTwoProdToFour,
        prodMatTwoRealAct_apply] <;> rfl
  local_posReal_linear := fun _ he _ _ ↦ by
    rw [Set.mem_singleton_iff.mp he]
    refine Filter.Eventually.of_forall fun r ↦
      ⟨by rw [prodTorusPeriodChart_source]; trivial, ?_⟩
    ext i <;> fin_cases i <;>
      simp [prodTorusPeriodChart, prodTorusPeriodHomeomorph, periodSpaceTwoProdToFour] <;> rfl

/-- The curved equal-area hypersurface `{x | torusConeArea x.1.1 = torusConeArea x.1.2}` inside
`unitAreaLocus prodTorusConeArea`. -/
def equalAreaSlice : Set (unitAreaLocus prodTorusConeArea) :=
  {x | torusConeArea x.1.1 = torusConeArea x.1.2}

/-- Definitional formula for `Dynamics.equalAreaSlice`. -/
lemma equalAreaSlice_def :
    equalAreaSlice =
      {x : unitAreaLocus prodTorusConeArea | torusConeArea x.1.1 = torusConeArea x.1.2} := rfl

/-- Membership characterization of `Dynamics.equalAreaSlice`. -/
@[simp, grind =] lemma mem_equalAreaSlice_iff {x : unitAreaLocus prodTorusConeArea} :
    x ∈ equalAreaSlice ↔ torusConeArea x.1.1 = torusConeArea x.1.2 := Iff.rfl

private def diagPosTorus (a : ℝ) (ha : 0 < a) : TorusPeriodCone :=
  ⟨(![a, 0], ![0, a⁻¹]), by
    change 0 < a * a⁻¹ - 0 * 0
    rw [mul_inv_cancel₀ ha.ne', mul_zero, sub_zero]; exact zero_lt_one⟩

private lemma mem_radialCone_equalAreaSlice_iff (p : ProdTorusPeriodCone) :
    p ∈ radialConeMap prodTorusConeArea '' (Set.univ ×ˢ equalAreaSlice) ↔
      torusConeArea p.1 = torusConeArea p.2 := by
  have _ : IsQuadraticConeScaling prodTorusConeArea :=
    IsIntegralPeriodManifold.isQuadraticConeScaling (d := 4) (A := prodTorusConeArea)
  have hq := IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2) (A := torusConeArea)
  refine ⟨by rintro ⟨⟨r, y⟩, ⟨-, hy⟩, rfl⟩
             change torusConeArea (r • y.1.1) = torusConeArea (r • y.1.2)
             rw [hq.area_smul, hq.area_smul, hy], fun heq ↦ ?_⟩
  let r : {t : ℝ // 0 < t} :=
    ⟨√(prodTorusConeArea p), Real.sqrt_pos.2 (add_pos p.1.2 p.2.2)⟩
  refine ⟨(r, ⟨r⁻¹ • p, inv_sqrt_smul_mem_unitAreaLocus prodTorusConeArea p⟩),
    ⟨trivial, ?_⟩, by change r • (r⁻¹ • p) = p; rw [smul_inv_smul]⟩
  change torusConeArea (r⁻¹ • p.1) = torusConeArea (r⁻¹ • p.2)
  rw [hq.area_smul, hq.area_smul, heq]

/-- `equalAreaSlice` is nonempty, closed, and $\mathrm{SL}_2(\mathbb{R})$-invariant. -/
theorem equalAreaSlice_nonempty_closed_sl2_invariant :
    equalAreaSlice.Nonempty ∧ IsClosed equalAreaSlice ∧
      ∀ (g : SL(2, ℝ)) (x : unitAreaLocus prodTorusConeArea), x ∈ equalAreaSlice →
        ∀ hx : g • (x : ProdTorusPeriodCone) ∈ unitAreaLocus prodTorusConeArea,
          (⟨g • (x : ProdTorusPeriodCone), hx⟩ : unitAreaLocus prodTorusConeArea) ∈
            equalAreaSlice := by
  have hq := IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2) (A := torusConeArea)
  obtain ⟨⟨_, y⟩, ⟨-, hy⟩, -⟩ := (mem_radialCone_equalAreaSlice_iff
    (torusUnitBasePoint.1, torusUnitBasePoint.1)).mpr rfl
  refine ⟨⟨y, hy⟩,
    isClosed_eq (hq.continuous_area.comp (continuous_fst.comp continuous_subtype_val))
      (hq.continuous_area.comp (continuous_snd.comp continuous_subtype_val)), fun g x hx _ ↦ ?_⟩
  change torusConeArea (g • x.1.1) = torusConeArea (g • x.1.2)
  rw [IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusConeArea) g x.1.1,
    IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusConeArea) g x.1.2, hx]

/-- **Curved quadratic hypersurface negative witness**: `equalAreaSlice` is nonempty, closed, and
$\mathrm{SL}_2(\mathbb{R})$-invariant inside `unitAreaLocus prodTorusConeArea`, yet fails the
local finite-union-of-subspaces condition of `Dynamics.IsAffineInvariantSubmanifold`. -/
theorem not_isAffineInvariantSubmanifold_equalAreaSlice :
    ¬ IsAffineInvariantSubmanifold 4 prodTorusConeArea equalAreaSlice := by
  rintro ⟨-, -, -, m_dim, -, -, hloc⟩
  let x₀ : ProdTorusPeriodCone := (diagPosTorus 1 one_pos, diagPosTorus 1 one_pos)
  obtain ⟨e, he, -, k, V, U, -, -, hU_open, hx₀U, -, hU_eq⟩ :=
    hloc x₀ ((mem_radialCone_equalAreaSlice_iff x₀).mpr rfl)
  rw [Set.mem_singleton_iff.mp he] at hU_eq
  have heU_open : IsOpen (prodTorusPeriodChart '' U) :=
    prodTorusPeriodChart.isOpen_image_of_subset_source hU_open
      (by rw [prodTorusPeriodChart_source]; exact subset_univ U)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp heU_open (prodTorusPeriodChart x₀) ⟨x₀, hx₀U, rfl⟩
  let γ : ℝ → PeriodSpace 4 := fun t ↦ (![t, 0, 1, 0], ![0, t⁻¹, 0, 1])
  have hγ_one : γ 1 = prodTorusPeriodChart x₀ := by
    ext i <;> fin_cases i <;> simp [γ, prodTorusPeriodChart, prodTorusPeriodHomeomorph,
      periodSpaceTwoProdToFour, x₀, diagPosTorus]
  have hγ_cont : ContinuousAt γ 1 :=
    (continuousAt_pi.mpr fun i ↦ by fin_cases i <;> dsimp <;> fun_prop).prodMk
      (continuousAt_pi.mpr fun i ↦ by
        fin_cases i <;> dsimp
        exacts [continuousAt_const, continuousAt_inv₀ one_ne_zero,
          continuousAt_const, continuousAt_const])
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hγ_cont ε hε
  let a : Fin (k + 1) → ℝ := fun i ↦ 1 + (δ / ((k : ℝ) + 2)) * (i : ℝ)
  have ha_pos (i : Fin (k + 1)) : 0 < a i := by
    have : 0 ≤ (δ / ((k : ℝ) + 2)) * (i : ℝ) :=
      mul_nonneg (div_pos hδ (by positivity)).le (Nat.cast_nonneg _)
    dsimp [a]; linarith
  have ha_ball (i : Fin (k + 1)) : γ (a i) ∈ Metric.ball (prodTorusPeriodChart x₀) ε := by
    rw [← hγ_one, Metric.mem_ball]; refine hδ_ball ?_; rw [Real.dist_eq]
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hi_lt : (i : ℝ) < (k : ℝ) + 2 := by exact_mod_cast lt_trans i.2 (Nat.lt_succ_self _)
    rw [show a i - 1 = (δ / ((k : ℝ) + 2)) * (i : ℝ) by dsimp [a]; ring,
      abs_of_nonneg (mul_nonneg (div_pos hδ hk2).le (Nat.cast_nonneg _)),
      div_mul_eq_mul_div, div_lt_iff₀ hk2]
    exact mul_lt_mul_of_pos_left hi_lt hδ
  have ha_mem_union (i : Fin (k + 1)) :
      ∃ ℓ : Fin k, γ (a i) ∈ (complexifiedSubspace (V ℓ) : Set (PeriodSpace 4)) := by
    let p : ProdTorusPeriodCone := (diagPosTorus (a i) (ha_pos i), diagPosTorus 1 one_pos)
    have hp_chart : prodTorusPeriodChart p = γ (a i) := by
      ext j <;> fin_cases j <;> simp [γ, prodTorusPeriodChart, prodTorusPeriodHomeomorph,
        periodSpaceTwoProdToFour, p, diagPosTorus]
    obtain ⟨y, hyU, hy_eq⟩ := hball (ha_ball i)
    have hp_mem_U : p ∈ U := (prodTorusPeriodChart.injOn
      (by rw [prodTorusPeriodChart_source]; trivial)
      (by rw [prodTorusPeriodChart_source]; trivial) (hp_chart.trans hy_eq.symm)) ▸ hyU
    have hp_cone : p ∈ radialConeMap prodTorusConeArea '' (Set.univ ×ˢ equalAreaSlice) :=
      (mem_radialCone_equalAreaSlice_iff p).mpr <| by
        change a i * (a i)⁻¹ - 0 * 0 = (1 : ℝ) * 1⁻¹ - 0 * 0
        rw [mul_inv_cancel₀ (ha_pos i).ne']; norm_num
    exact Set.mem_iUnion.mp ((show γ (a i) ∈ prodTorusPeriodChart '' U ∩
      ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace 4)) by
        rw [← hU_eq]; exact ⟨p, ⟨hp_mem_U, hp_cone⟩, hp_chart⟩)).2
  choose f hf using ha_mem_union
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  let m : PeriodSpace 4 := ((1 / 2 : ℝ) • γ (a i)) + ((1 / 2 : ℝ) • γ (a j))
  have hm_ball : m ∈ Metric.ball (prodTorusPeriodChart x₀) ε :=
    convex_ball (prodTorusPeriodChart x₀) ε (ha_ball i) (ha_ball j) (by norm_num) (by norm_num)
      (by norm_num)
  have hm_sub : m ∈ (complexifiedSubspace (V (f i)) : Set (PeriodSpace 4)) :=
    (complexifiedSubspace (V (f i))).add_mem
      ((complexifiedSubspace (V (f i))).smul_mem (1 / 2 : ℝ) (hf i))
      ((complexifiedSubspace (V (f i))).smul_mem (1 / 2 : ℝ) (hfeq ▸ hf j))
  obtain ⟨y, ⟨-, hy_cone⟩, hy_eq⟩ : m ∈ prodTorusPeriodChart ''
      (U ∩ radialConeMap prodTorusConeArea '' (Set.univ ×ˢ equalAreaSlice)) := by
    rw [hU_eq]; exact ⟨hball hm_ball, Set.mem_iUnion.mpr ⟨f i, hm_sub⟩⟩
  have hdet_eq : m.1 0 * m.2 1 - m.1 1 * m.2 0 = m.1 2 * m.2 3 - m.1 3 * m.2 2 := by
    rw [← hy_eq]
    simpa [prodTorusPeriodChart, prodTorusPeriodHomeomorph, periodSpaceTwoProdToFour,
      torusConeArea_def] using (mem_radialCone_equalAreaSlice_iff y).mp hy_cone
  have hcalc : ((a i + a j) / 2) * (((a i)⁻¹ + (a j)⁻¹) / 2) = 1 := by
    simp only [m, γ, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, add_zero, mul_one] at hdet_eq
    linarith
  have hsq_zero : (a i - a j) ^ 2 = 0 := by
    have hmul := congrArg (· * (4 * a i * a j)) hcalc
    have hinv : ((a i + a j) / 2) * (((a i)⁻¹ + (a j)⁻¹) / 2) * (4 * a i * a j) =
        (a i + a j) ^ 2 := by field_simp [(ha_pos i).ne', (ha_pos j).ne']; ring
    rw [hinv, one_mul] at hmul; linarith
  have hi_eq_j : (i : ℝ) = (j : ℝ) :=
    mul_left_cancel₀ (a := δ / ((k : ℝ) + 2)) (div_pos hδ (by positivity)).ne' <| by
      have := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero); dsimp [a] at this; linarith
  exact hij (Fin.ext (Nat.cast_injective hi_eq_j))

end CurvedHypersurfaceWitness

/-! ### 2. Concrete `TranslationStructure` on $\mathbb{C} / \mathbb{Z}[i]$ and counterexamples -/

section TorusTranslationStructure

/-- The Gaussian integer lattice $\mathbb{Z}[i] = \mathbb{Z} \cdot 1 \oplus \mathbb{Z} \cdot i$
inside $\mathbb{C}$. -/
abbrev gaussianLattice : Submodule ℤ ℂ := Submodule.span ℤ (Set.range Complex.basisOneI)

/-- The square Gaussian complex torus $\mathbb{C} / \mathbb{Z}[i]$ equipped with TauCeti's
quotient complex manifold structure. -/
abbrev GaussianTorus : Type := AddAction.orbitRel.Quotient gaussianLattice ℂ

private lemma deriv_chart_trans_gaussianTorus
    {e e' : OpenPartialHomeomorph GaussianTorus ℂ}
    (he : e ∈ atlas ℂ GaussianTorus) (he' : e' ∈ atlas ℂ GaussianTorus)
    {y : GaussianTorus} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    deriv (e ∘ e'.symm) (e' y) = 1 := by
  obtain ⟨z₁, he_symm⟩ := TauCeti.exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient he
  obtain ⟨z₂, he'_symm⟩ := TauCeti.exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient he'
  let f : ℂ → ℂ := fun w ↦ e (e'.symm w) - w
  have hf_cont : ContinuousAt f (e' y) :=
    ((e.continuousAt (by rwa [e'.left_inv hy'])).comp
      (e'.continuousAt_symm (e'.map_source hy'))).sub continuousAt_id
  have hmem_nhds : ∀ᶠ w in 𝓝 (e' y), f w ∈ gaussianLattice := by
    have h1 : ∀ᶠ w in 𝓝 (e' y), w ∈ e'.target :=
      e'.open_target.mem_nhds (e'.map_source hy')
    have h2 : ∀ᶠ w in 𝓝 (e' y), e'.symm w ∈ e.source :=
      (e'.continuousAt_symm (e'.map_source hy')).preimage_mem_nhds
        (e.open_source.mem_nhds (by rwa [e'.left_inv hy']))
    filter_upwards [h1, h2] with w hw' hw
    rw [← gaussianLattice.orbitRelQuotient_mk_eq_mk_iff]
    have hsym1 : e.symm (e (e'.symm w)) = Quotient.mk (AddAction.orbitRel gaussianLattice ℂ)
        (e (e'.symm w)) := (he_symm (e (e'.symm w)) (e.map_source hw)).2
    have hsym2 : e'.symm w = Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) w :=
      (he'_symm w hw').2
    rw [← hsym1, ← hsym2, e.left_inv hw]
  have hdisc : IsDiscrete (gaussianLattice : Set ℂ) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology gaussianLattice))
  have hconst : ∀ᶠ w in 𝓝 (e' y), f w = f (e' y) := by
    obtain ⟨U, hU_open, hU_eq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdisc
      (f (e' y)) hmem_nhds.self_of_nhds
    have hU_mem : f (e' y) ∈ U := (show f (e' y) ∈ U ∩ (gaussianLattice : Set ℂ) from
      hU_eq.symm ▸ rfl).1
    filter_upwards [hf_cont.preimage_mem_nhds (hU_open.mem_nhds hU_mem), hmem_nhds] with w hwU hwL
    exact Set.mem_singleton_iff.mp (hU_eq ▸ ⟨hwU, hwL⟩)
  have hev : (e ∘ e'.symm) =ᶠ[𝓝 (e' y)] fun w : ℂ ↦ w + f (e' y) := by
    filter_upwards [hconst] with w hw
    change e (e'.symm w) = w + f (e' y); dsimp [f] at hw ⊢; linear_combination hw
  rw [hev.deriv_eq, deriv_add_const, deriv_id'']

/-- The canonical translation-invariant holomorphic $1$-form $dz$ on `Dynamics.GaussianTorus`. -/
def gaussianTorusDz : TauCeti.RiemannSurface.OneForm GaussianTorus :=
  fun x ↦ mvfderiv 𝓘(ℂ) (chartAt ℂ x) x

/-- Definitional formula for `Dynamics.gaussianTorusDz`. -/
lemma gaussianTorusDz_def (x : GaussianTorus) :
    gaussianTorusDz x = mvfderiv 𝓘(ℂ) (chartAt ℂ x) x := rfl

private lemma gaussianTorusDz_coeff_eq_one {e : OpenPartialHomeomorph GaussianTorus ℂ}
    (he : e ∈ atlas ℂ GaussianTorus) {z : ℂ} (hz : z ∈ e.target) :
    gaussianTorusDz.coeff e z = 1 := by
  have he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 GaussianTorus :=
    subset_maximalAtlas (I := 𝓘(ℂ)) (n := 1) he
  have hy_src : e.symm z ∈ e.source := e.map_target hz
  have hcoeff := (TauCeti.RiemannSurface.OneForm.coeff_eq_iff gaussianTorusDz he_max hy_src
    (c := 1)).mpr ?_
  · rwa [e.right_inv hz] at hcoeff
  · rw [one_smul, gaussianTorusDz_def,
      TauCeti.RiemannSurface.OneForm.mvfderiv_eq_deriv_smul (f := chartAt ℂ (e.symm z))
        he_max hy_src,
      deriv_chart_trans_gaussianTorus (chart_mem_atlas ℂ (e.symm z)) he
        (mem_chart_source ℂ (e.symm z)) hy_src, one_smul]

/-- The canonical $1$-form `gaussianTorusDz` is everywhere holomorphic on `GaussianTorus`. -/
theorem gaussianTorusDz_holomorphicAt (x : GaussianTorus) : gaussianTorusDz.HolomorphicAt x := by
  rw [TauCeti.RiemannSurface.OneForm.holomorphicAt_def]
  have hev :
      gaussianTorusDz.coeff (chartAt ℂ x) =ᶠ[𝓝 (chartAt ℂ x x)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with z hz
    exact gaussianTorusDz_coeff_eq_one (chart_mem_atlas ℂ x) hz
  exact analyticAt_const.congr hev.symm

/-- Concrete marked translation structure on the Gaussian complex torus
$(\mathbb{C} / \mathbb{Z}[i], dz, [0])$ in the genus-$1$ stratum profile `(1, ![0])`. -/
def gaussianTorusTranslationStructure :
    TranslationStructure GaussianTorus
      (fun _ : Fin 1 ↦ Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) (0 : ℂ))
      (![0] : Fin 1 → ℕ) where
  complexCharts := inferInstance
  isRiemannSurface := inferInstance
  contMDiff_id_toComplex := contMDiff_id
  contMDiff_id_fromComplex := contMDiff_id
  ω := gaussianTorusDz
  holomorphic := gaussianTorusDz_holomorphicAt
  ne_zero := ⟨Quotient.mk _ (0 : ℂ), TauCeti.RiemannSurface.OneForm.mvfderiv_ne_zero
    (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) _) (mem_chart_source ℂ _)⟩
  divisor_eq := by
    have hdiv_zero : gaussianTorusDz.divisor = 0 := by
      refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun x ↦ ?_
      rw [TauCeti.RiemannSurface.OneForm.coeff_divisor
        (fun y ↦ (gaussianTorusDz_holomorphicAt y).meromorphicAt) x]
      have hev : gaussianTorusDz.coeff (chartAt ℂ x) =ᶠ[𝓝 (chartAt ℂ x x)]
          fun _ ↦ (1 : ℂ) := by
        filter_upwards [(chartAt ℂ x).open_target.mem_nhds
          ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with z hz
        exact gaussianTorusDz_coeff_eq_one (chart_mem_atlas ℂ x) hz
      have hord : gaussianTorusDz.order x = 0 := by
        rw [TauCeti.RiemannSurface.OneForm.order_def,
          meromorphicOrderAt_congr (hev.filter_mono nhdsWithin_le_nhds),
          (analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
          (analyticOrderAt_eq_zero (f := fun _ : ℂ ↦ (1 : ℂ))).mpr (Or.inr one_ne_zero)]
        rfl
      rw [hord]; simp
    rw [hdiv_zero]; simp

/-- Positive `[Nontrivial]` witness for `Dynamics.TranslationStructure`: the Gaussian complex
torus $\mathbb{C} / \mathbb{Z}[i]$ carries a canonical translation structure for `κ = ![0]`. -/
theorem nonempty_translationStructure_torus :
    Nonempty (TranslationStructure GaussianTorus
      (fun _ : Fin 1 ↦ Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) (0 : ℂ))
      (![0] : Fin 1 → ℕ)) :=
  ⟨gaussianTorusTranslationStructure⟩

/-- Negative witness for `Dynamics.IsAbelianStratum`: no carrier satisfies
`IsAbelianStratum 0 ![0] A` because genus `0` is not admissible. -/
theorem not_isAbelianStratum_zero_genus {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim 0 1)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] (A : X → ℝ) :
    ¬ IsAbelianStratum 0 (![0] : Fin 1 → ℕ) A := fun h ↦
  not_isAdmissibleAbelianStratum_zero h.admissible

/-- Negative witness for `Dynamics.IsAbelianStratum`: `TorusPeriodCone` equipped with the constant
area functional `1` fails `IsAbelianStratum 1 ![0]`. -/
theorem not_isAbelianStratum_torusPeriodCone_const :
    let _ : LocallyCompactSpace TorusPeriodCone := torusPeriodConeOpen.isOpen.locallyCompactSpace
    let _ : ChartedSpace (PeriodSpace (abelianPeriodDim 1 1)) TorusPeriodCone :=
      inferInstanceAs (ChartedSpace (PeriodSpace 2) TorusPeriodCone)
    ¬ IsAbelianStratum 1 (![0] : Fin 1 → ℕ) (fun _ : TorusPeriodCone ↦ (1 : ℝ)) := by
  let _ : LocallyCompactSpace TorusPeriodCone := torusPeriodConeOpen.isOpen.locallyCompactSpace
  let _ : ChartedSpace (PeriodSpace (abelianPeriodDim 1 1)) TorusPeriodCone :=
    inferInstanceAs (ChartedSpace (PeriodSpace 2) TorusPeriodCone)
  exact fun h ↦ not_isIntegralPeriodManifold_torusPeriodCone_const h.periodManifold

end TorusTranslationStructure

/-! ### 3. Genus-$1$ torus stratum quotient and Masur–Veech cone measure -/

section TorusStratumQuotient

/-- Genus-$1$ torus stratum $\mathcal{H}(0) \cong \mathbb{R}_{>0} \times
(\mathrm{SL}_2(\mathbb{R}) / \mathrm{SL}_2(\mathbb{Z}))$ with positive area scaling. -/
abbrev TorusStratum : Type := {r : ℝ // 0 < r} × UnitAreaTorusStratum

/-- Quadratic area functional `A (r, u) = r ^ 2` on `Dynamics.TorusStratum`. -/
def torusStratumArea (x : TorusStratum) : ℝ := (x.1 : ℝ) ^ 2

/-- Definitional formula for `Dynamics.torusStratumArea`. -/
lemma torusStratumArea_def (x : TorusStratum) : torusStratumArea x = (x.1 : ℝ) ^ 2 := rfl

/-- Positive-real radial scaling action on `Dynamics.TorusStratum`. -/
scoped instance instMulActionPosRealTorusStratum : MulAction {r : ℝ // 0 < r} TorusStratum where
  smul c x := (c * x.1, x.2)
  one_smul x := Prod.ext (one_mul x.1) rfl
  mul_smul c₁ c₂ x := Prod.ext (mul_assoc c₁ c₂ x.1) rfl

/-- $\mathrm{SL}_2(\mathbb{R})$-action on `Dynamics.TorusStratum` acting on the unit-area factor. -/
scoped instance instMulActionSL2TorusStratum : MulAction SL(2, ℝ) TorusStratum where
  smul g x := (x.1, g • x.2)
  one_smul x := Prod.ext rfl (one_smul _ x.2)
  mul_smul g₁ g₂ x := Prod.ext rfl (mul_smul g₁ g₂ x.2)

private lemma continuous_sl2_val : Continuous (fun g : SL(2, ℝ) ↦ g.1) := continuous_induced_dom

private def sl2Rot (θ : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ),
    by rw [Matrix.det_fin_two]; change Real.cos θ * Real.cos θ - (-Real.sin θ) * Real.sin θ = 1
       linarith [Real.sin_sq_add_cos_sq θ]⟩

private def sl2Upper (t u : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then Real.exp t else u)
      else (if j = 0 then 0 else Real.exp (-t)),
    by rw [Matrix.det_fin_two]; change Real.exp t * Real.exp (-t) - u * 0 = 1
       rw [mul_zero, sub_zero, ← Real.exp_add, add_neg_cancel, Real.exp_zero]⟩

private lemma connectedSpace_sl2Real : ConnectedSpace SL(2, ℝ) := by
  let f : ℝ × ℝ × ℝ → SL(2, ℝ) := fun p ↦ sl2Rot p.1 * sl2Upper p.2.1 p.2.2
  have hrot : Continuous sl2Rot := Continuous.subtype_mk (continuous_pi fun i ↦
    continuous_pi fun j ↦ by fin_cases i <;> fin_cases j <;> dsimp [sl2Rot] <;> fun_prop) _
  have hup : Continuous (fun p : ℝ × ℝ ↦ sl2Upper p.1 p.2) := Continuous.subtype_mk
    (continuous_pi fun i ↦ continuous_pi fun j ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [sl2Upper] <;> fun_prop) _
  have hf_cont : Continuous f := (hrot.comp continuous_fst).mul (hup.comp continuous_snd)
  have hf_surj : Function.Surjective f := fun g ↦ by
    let z : ℂ := (g.1 0 0 : ℂ) + (g.1 1 0 : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      have hre : g.1 0 0 = 0 := by simpa [z] using congrArg Complex.re h0
      have him : g.1 1 0 = 0 := by simpa [z] using congrArg Complex.im h0
      have hdet := g.2; rw [Matrix.det_fin_two, hre, him] at hdet; norm_num at hdet
    have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    let θ := Complex.arg z; let t := Real.log ‖z‖
    let u := Real.cos θ * g.1 0 1 + Real.sin θ * g.1 1 1
    have hcos : ‖z‖ * Real.cos θ = g.1 0 0 := by simp [z, θ]
    have hsin : ‖z‖ * Real.sin θ = g.1 1 0 := by simp [z, θ]
    have hexp : Real.exp t = ‖z‖ := Real.exp_log hr_pos
    have hexp_neg : Real.exp (-t) = ‖z‖⁻¹ := by rw [Real.exp_neg, hexp]
    have hdet_g : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have h := g.2; rwa [Matrix.det_fin_two] at h
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
    refine ⟨(θ, t, u), Subtype.ext (by
      ext i j; change (sl2Rot θ * sl2Upper t u).1 i j = g.1 i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sl2Rot, sl2Upper, Matrix.of_apply,
          ↓reduceIte, one_ne_zero, mul_zero, add_zero, hexp, hexp_neg]
      · linarith
      · dsimp [u]; field_simp [hr_pos.ne']
        linear_combination Real.sin θ * hdet_g + g.1 0 1 * ‖z‖ * htrig +
          Real.sin θ * g.1 1 1 * hcos - Real.sin θ * g.1 0 1 * hsin
      · linarith
      · dsimp [u]; field_simp [hr_pos.ne']
        linear_combination -Real.cos θ * hdet_g + g.1 1 1 * ‖z‖ * htrig -
          Real.cos θ * g.1 1 1 * hcos + Real.cos θ * g.1 0 1 * hsin)⟩
  rw [connectedSpace_iff_univ, ← hf_surj.range_eq, ← Set.image_univ]
  exact isConnected_univ.image f hf_cont.continuousOn

/-- Homeomorphism identifying `unitAreaLocus torusStratumArea` with `UnitAreaTorusStratum`. -/
def unitAreaLocusTorusStratumHomeomorph :
    unitAreaLocus torusStratumArea ≃ₜ UnitAreaTorusStratum where
  toFun x := x.1.2
  invFun u := ⟨(⟨1, one_pos⟩, u), by simp [torusStratumArea]⟩
  left_inv x := Subtype.ext <| Prod.ext (Subtype.ext <| by
    have hx : (x.1.1 : ℝ) ^ 2 = 1 := x.2; nlinarith [x.1.1.2]) rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk fun _ ↦ by
    simp [torusStratumArea]

/-- Evaluation formula for `Dynamics.unitAreaLocusTorusStratumHomeomorph`. -/
@[simp] lemma unitAreaLocusTorusStratumHomeomorph_apply (x : unitAreaLocus torusStratumArea) :
    unitAreaLocusTorusStratumHomeomorph x = x.1.2 := rfl

/-- Inverse evaluation formula for `Dynamics.unitAreaLocusTorusStratumHomeomorph`. -/
@[simp] lemma unitAreaLocusTorusStratumHomeomorph_symm_apply (u : UnitAreaTorusStratum) :
    (unitAreaLocusTorusStratumHomeomorph.symm u).1 = (⟨1, one_pos⟩, u) := rfl

/-- Positive witness: `unitAreaLocus torusStratumArea` is connected. -/
theorem connectedSpace_unitAreaLocus_torusStratum :
    ConnectedSpace (unitAreaLocus torusStratumArea) := by
  have _ : ConnectedSpace SL(2, ℝ) := connectedSpace_sl2Real
  have _ : ConnectedSpace UnitAreaTorusStratum := by
    rw [connectedSpace_iff_univ, ← QuotientGroup.mk_surjective.range_eq, ← Set.image_univ]
    exact isConnected_univ.image QuotientGroup.mk QuotientGroup.continuous_mk.continuousOn
  rw [connectedSpace_iff_univ, ← unitAreaLocusTorusStratumHomeomorph.symm.surjective.range_eq,
    ← Set.image_univ]
  exact isConnected_univ.image _ unitAreaLocusTorusStratumHomeomorph.symm.continuous.continuousOn

/-- Homeomorphism identifying `TorusPeriodCone` with `{r : ℝ // 0 < r} × SL(2, ℝ)`. -/
def torusPeriodConeToPosSL2 : TorusPeriodCone ≃ₜ {r : ℝ // 0 < r} × SL(2, ℝ) where
  toFun p :=
    let r : ℝ := √(torusConeArea p)
    (⟨r, Real.sqrt_pos.2 p.2⟩,
     ⟨Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then r⁻¹ * p.1.1 0 else r⁻¹ * p.1.1 1)
        else (if j = 0 then r⁻¹ * p.1.2 0 else r⁻¹ * p.1.2 1),
      by
        have hp : 0 < torusConeArea p := p.2
        rw [Matrix.det_fin_two]
        change (r⁻¹ * p.1.1 0) * (r⁻¹ * p.1.2 1) - (r⁻¹ * p.1.1 1) * (r⁻¹ * p.1.2 0) = 1
        calc (r⁻¹ * p.1.1 0) * (r⁻¹ * p.1.2 1) - (r⁻¹ * p.1.1 1) * (r⁻¹ * p.1.2 0)
            = (r ^ 2)⁻¹ * torusConeArea p := by rw [torusConeArea_def]; ring
          _ = 1 := by dsimp only [r]; rw [Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']⟩)
  invFun rg :=
    ⟨(![(rg.1 : ℝ) * rg.2.1 0 0, (rg.1 : ℝ) * rg.2.1 0 1],
      ![(rg.1 : ℝ) * rg.2.1 1 0, (rg.1 : ℝ) * rg.2.1 1 1]),
     by
       change 0 < ((rg.1 : ℝ) * rg.2.1 0 0) * ((rg.1 : ℝ) * rg.2.1 1 1) -
         ((rg.1 : ℝ) * rg.2.1 0 1) * ((rg.1 : ℝ) * rg.2.1 1 0)
       have hdet : rg.2.1 0 0 * rg.2.1 1 1 - rg.2.1 0 1 * rg.2.1 1 0 = 1 := by
         have h := rg.2.2; rwa [Matrix.det_fin_two] at h
       nlinarith [sq_pos_of_pos rg.1.2]⟩
  left_inv p := Subtype.ext <| by
    have hr : √(torusConeArea p) ≠ 0 := (Real.sqrt_pos.2 p.2).ne'
    ext i <;> fin_cases i <;> simp [mul_inv_cancel_left₀ hr]
  right_inv rg := by
    have hdet : rg.2.1 0 0 * rg.2.1 1 1 - rg.2.1 0 1 * rg.2.1 1 0 = 1 := by
      have h := rg.2.2; rwa [Matrix.det_fin_two] at h
    have harea : torusConeArea ⟨(![(rg.1 : ℝ) * rg.2.1 0 0, (rg.1 : ℝ) * rg.2.1 0 1],
        ![(rg.1 : ℝ) * rg.2.1 1 0, (rg.1 : ℝ) * rg.2.1 1 1]), by
      change 0 < ((rg.1 : ℝ) * rg.2.1 0 0) * ((rg.1 : ℝ) * rg.2.1 1 1) -
        ((rg.1 : ℝ) * rg.2.1 0 1) * ((rg.1 : ℝ) * rg.2.1 1 0)
      nlinarith [sq_pos_of_pos rg.1.2]⟩ = (rg.1 : ℝ) ^ 2 := by
      change ((rg.1 : ℝ) * rg.2.1 0 0) * ((rg.1 : ℝ) * rg.2.1 1 1) -
        ((rg.1 : ℝ) * rg.2.1 0 1) * ((rg.1 : ℝ) * rg.2.1 1 0) = (rg.1 : ℝ) ^ 2
      linear_combination (rg.1 : ℝ) ^ 2 * hdet
    have hsqrt : √((rg.1 : ℝ) ^ 2) = (rg.1 : ℝ) := Real.sqrt_sq rg.1.2.le
    refine Prod.ext (Subtype.ext (by change √_ = (rg.1 : ℝ); rw [harea, hsqrt]))
      (Subtype.ext (by
        ext i j; change (if i = 0 then _ else _) = rg.2.1 i j; rw [harea, hsqrt]
        fin_cases i <;> fin_cases j <;> simp [inv_mul_cancel_left₀ rg.1.2.ne']))
  continuous_toFun := by
    have hq := IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2) (A := torusConeArea)
    have hsqrt : Continuous fun p : TorusPeriodCone ↦ √(torusConeArea p) :=
      Real.continuous_sqrt.comp hq.continuous_area
    have hinv : Continuous fun p : TorusPeriodCone ↦ (√(torusConeArea p))⁻¹ :=
      hsqrt.inv₀ fun p ↦ (Real.sqrt_pos.2 p.2).ne'
    refine (hsqrt.subtype_mk _).prodMk (Continuous.subtype_mk (continuous_pi fun i ↦
      continuous_pi fun j ↦ ?_) _)
    fin_cases i <;> fin_cases j <;> dsimp <;> exact hinv.mul (by fun_prop)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i ↦ ?_)
      (continuous_pi fun i ↦ ?_)) _ <;>
    fin_cases i <;> dsimp <;>
      exact (continuous_subtype_val.comp continuous_fst).mul
        (((continuous_apply_apply _ _).comp continuous_sl2_val).comp continuous_snd)

/-- Radial factor of `Dynamics.torusPeriodConeToPosSL2 p`. -/
lemma torusPeriodConeToPosSL2_fst_val (p : TorusPeriodCone) :
    ((torusPeriodConeToPosSL2 p).1 : ℝ) = √(torusConeArea p) := rfl

/-- Inverse coordinate formula for `Dynamics.torusPeriodConeToPosSL2`. -/
lemma torusPeriodConeToPosSL2_symm_val (rg : {r : ℝ // 0 < r} × SL(2, ℝ)) :
    (torusPeriodConeToPosSL2.symm rg).1 =
      (![(rg.1 : ℝ) * rg.2.1 0 0, (rg.1 : ℝ) * rg.2.1 0 1],
       ![(rg.1 : ℝ) * rg.2.1 1 0, (rg.1 : ℝ) * rg.2.1 1 1]) := rfl

/-- Covering projection `TorusPeriodCone → TorusStratum` quotienting by
$\mathrm{SL}_2(\mathbb{Z})$. -/
def torusPeriodConeProj (p : TorusPeriodCone) : TorusStratum :=
  ((torusPeriodConeToPosSL2 p).1, QuotientGroup.mk (torusPeriodConeToPosSL2 p).2)

/-- Definitional formula for `Dynamics.torusPeriodConeProj`. -/
lemma torusPeriodConeProj_def (p : TorusPeriodCone) :
    torusPeriodConeProj p =
      ((torusPeriodConeToPosSL2 p).1, QuotientGroup.mk (torusPeriodConeToPosSL2 p).2) := rfl

/-- `Dynamics.torusPeriodConeProj` is surjective onto `Dynamics.TorusStratum`. -/
theorem torusPeriodConeProj_surjective : Function.Surjective torusPeriodConeProj := fun x ↦ by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x.2
  exact ⟨torusPeriodConeToPosSL2.symm (x.1, g), by simp [torusPeriodConeProj_def, hg]⟩

/-- `Dynamics.torusPeriodConeProj` is a local homeomorphism. -/
theorem isLocalHomeomorph_torusPeriodConeProj : IsLocalHomeomorph torusPeriodConeProj := by
  have _ : DiscreteTopology TauCeti.Lie.integralSL2Subgroup := discreteTopology_integralSL2Subgroup
  exact (IsLocalHomeomorph.prodMap (Homeomorph.refl _).isLocalHomeomorph
    TauCeti.Lie.integralSL2Subgroup.isLocalHomeomorph_quotientMk).comp
    torusPeriodConeToPosSL2.isLocalHomeomorph

/-- Local-covering period atlas on `Dynamics.TorusStratum` pushed forward from `TorusPeriodCone`. -/
scoped instance instChartedSpaceTorusStratum : ChartedSpace (PeriodSpace 2) TorusStratum :=
  isLocalHomeomorph_torusPeriodConeProj.chartedSpace torusPeriodConeProj_surjective

private lemma torusPeriodConeToPosSL2_sl2_smul (h : SL(2, ℝ)) (p : TorusPeriodCone) :
    torusPeriodConeToPosSL2 (h • p) =
      ((torusPeriodConeToPosSL2 p).1, h * (torusPeriodConeToPosSL2 p).2) := by
  have harea : torusConeArea (h • p) = torusConeArea p :=
    IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusConeArea) h p
  refine Prod.ext
    (Subtype.ext (by change √(torusConeArea (h • p)) = √(torusConeArea p); rw [harea]))
    (Subtype.ext (by
      ext i j; change (if i = 0 then _ else _) = (h.1 * (torusPeriodConeToPosSL2 p).2.1) i j
      rw [harea, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero]
      · change (√(torusConeArea p))⁻¹ * (h.1 0 0 * p.1.1 0 + h.1 0 1 * p.1.2 0) =
          h.1 0 0 * ((√(torusConeArea p))⁻¹ * p.1.1 0) +
          h.1 0 1 * ((√(torusConeArea p))⁻¹ * p.1.2 0); ring
      · change (√(torusConeArea p))⁻¹ * (h.1 0 0 * p.1.1 1 + h.1 0 1 * p.1.2 1) =
          h.1 0 0 * ((√(torusConeArea p))⁻¹ * p.1.1 1) +
          h.1 0 1 * ((√(torusConeArea p))⁻¹ * p.1.2 1); ring
      · change (√(torusConeArea p))⁻¹ * (h.1 1 0 * p.1.1 0 + h.1 1 1 * p.1.2 0) =
          h.1 1 0 * ((√(torusConeArea p))⁻¹ * p.1.1 0) +
          h.1 1 1 * ((√(torusConeArea p))⁻¹ * p.1.2 0); ring
      · change (√(torusConeArea p))⁻¹ * (h.1 1 0 * p.1.1 1 + h.1 1 1 * p.1.2 1) =
          h.1 1 0 * ((√(torusConeArea p))⁻¹ * p.1.1 1) +
          h.1 1 1 * ((√(torusConeArea p))⁻¹ * p.1.2 1); ring))

private lemma torusPeriodConeToPosSL2_posReal_smul (c : {r : ℝ // 0 < r}) (p : TorusPeriodCone) :
    torusPeriodConeToPosSL2 (c • p) =
      (c * (torusPeriodConeToPosSL2 p).1, (torusPeriodConeToPosSL2 p).2) := by
  have harea : torusConeArea (c • p) = (c : ℝ) ^ 2 * torusConeArea p :=
    (IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2) (A := torusConeArea)).area_smul c p
  have hsqrt : √(torusConeArea (c • p)) = (c : ℝ) * √(torusConeArea p) := by
    rw [harea, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c.2.le]
  refine Prod.ext (Subtype.ext hsqrt) (Subtype.ext (by
    ext i j; change (if i = 0 then _ else _) = (if i = 0 then _ else _)
    rw [hsqrt, mul_inv]; set r := √(torusConeArea p)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero]
    · change (c : ℝ)⁻¹ * r⁻¹ * ((c : ℝ) * p.1.1 0) = _; field_simp [c.2.ne']
    · change (c : ℝ)⁻¹ * r⁻¹ * ((c : ℝ) * p.1.1 1) = _; field_simp [c.2.ne']
    · change (c : ℝ)⁻¹ * r⁻¹ * ((c : ℝ) * p.1.2 0) = _; field_simp [c.2.ne']
    · change (c : ℝ)⁻¹ * r⁻¹ * ((c : ℝ) * p.1.2 1) = _; field_simp [c.2.ne']))

/-- $\mathrm{SL}_2(\mathbb{R})$-equivariance of `Dynamics.torusPeriodConeProj`. -/
@[simp] lemma torusPeriodConeProj_sl2_smul (h : SL(2, ℝ)) (p : TorusPeriodCone) :
    torusPeriodConeProj (h • p) = h • torusPeriodConeProj p := by
  simp only [torusPeriodConeProj_def, torusPeriodConeToPosSL2_sl2_smul]; rfl

/-- Positive-scalar equivariance of `Dynamics.torusPeriodConeProj`. -/
@[simp] lemma torusPeriodConeProj_posReal_smul (c : {r : ℝ // 0 < r}) (p : TorusPeriodCone) :
    torusPeriodConeProj (c • p) = c • torusPeriodConeProj p := by
  simp only [torusPeriodConeProj_def, torusPeriodConeToPosSL2_posReal_smul]; rfl

/-- Every period chart in the atlas of `Dynamics.TorusStratum` factors through a continuous local
section into `Dynamics.TorusPeriodCone`. -/
lemma exists_localInverse_of_mem_atlas_torusStratum
    {e : OpenPartialHomeomorph TorusStratum (PeriodSpace 2)}
    (he : e ∈ atlas (PeriodSpace 2) TorusStratum) :
    ∃ s : OpenPartialHomeomorph TorusStratum TorusPeriodCone,
      e.source = s.source ∧ (∀ y ∈ e.source, e y = (s y).1) ∧
      (∀ y ∈ s.source, torusPeriodConeProj (s y) = y) ∧
      (∀ w ∈ s.target, s.symm w = torusPeriodConeProj w) := by
  rw [IsLocalHomeomorph.atlas_chartedSpaceOfRightInverse
    (hg := torusPeriodConeProj_surjective.hasRightInverse.choose_spec)] at he
  obtain ⟨q, rfl⟩ := he
  let s := isLocalHomeomorph_torusPeriodConeProj.localInverseAt
    (torusPeriodConeProj_surjective.hasRightInverse.choose q)
  obtain ⟨p₀, hch⟩ := TopologicalSpace.Opens.chart_eq (s := torusPeriodConeOpen) inferInstance
    (chart_mem_atlas (PeriodSpace 2) _)
  refine ⟨s, ?_, fun y _ ↦ ?_, fun y hy ↦
    isLocalHomeomorph_torusPeriodConeProj.apply_localInverseAt_of_mem hy,
    fun w _ ↦ congrFun (isLocalHomeomorph_torusPeriodConeProj.localInverseAt_symm _) w⟩
  · ext y; change y ∈ s.source ∧ s y ∈ (chartAt (PeriodSpace 2) _).source ↔ y ∈ s.source
    rw [hch]; simp
  · change (chartAt (PeriodSpace 2) _ (s y)) = (s y).1; rw [hch]; rfl

/-- Positive `[Nontrivial]` witness: `Dynamics.TorusStratum` equipped with `torusStratumArea` and
its local-covering period atlas is a $2$-dimensional integral period manifold. -/
instance isIntegralPeriodManifold_torusStratum :
    IsIntegralPeriodManifold 2 TorusStratum torusStratumArea where
  isQuadraticConeScaling :=
    { continuous_area := (continuous_subtype_val.comp continuous_fst).pow 2
      continuousSMul :=
        ⟨Continuous.prodMk
          (((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).subtype_mk _)
          (continuous_snd.comp continuous_snd)⟩
      area_pos := fun x ↦ sq_pos_of_pos x.1.2
      area_smul := fun r x ↦ by
        change ((r : ℝ) * (x.1 : ℝ)) ^ 2 = (r : ℝ) ^ 2 * (x.1 : ℝ) ^ 2; ring }
  continuousSMul_sl2 := ⟨(continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
  area_sl2_invariant := fun _ _ ↦ rfl
  smul_comm_posReal := fun _ _ _ ↦ rfl
  integral_transitions := fun e₁ e₂ he₁ he₂ x hx ↦ by
    have _ : DiscreteTopology TauCeti.Lie.integralSL2Subgroup :=
      discreteTopology_integralSL2Subgroup
    obtain ⟨s₁, hs₁_src, hs₁_val, hs₁_proj, -⟩ :=
      exists_localInverse_of_mem_atlas_torusStratum he₁
    obtain ⟨s₂, hs₂_src, hs₂_val, hs₂_proj, -⟩ :=
      exists_localInverse_of_mem_atlas_torusStratum he₂
    let ratio : TorusStratum → SL(2, ℝ) := fun y ↦
      (torusPeriodConeToPosSL2 (s₁ y)).2⁻¹ * (torusPeriodConeToPosSL2 (s₂ y)).2
    have hratio_mem :
        ∀ y ∈ e₁.source ∩ e₂.source, ratio y ∈ TauCeti.Lie.integralSL2Subgroup :=
      fun y hy ↦ QuotientGroup.eq.mp (congrArg (Prod.snd : TorusStratum → _) <|
        (hs₁_proj y (hs₁_src ▸ hy.1)).trans (hs₂_proj y (hs₂_src ▸ hy.2)).symm)
    obtain ⟨γ₀, hγ₀⟩ := (TauCeti.Lie.mem_integralSL2Subgroup _).mp (hratio_mem x hx)
    have hratio_cont : ContinuousAt ratio x :=
      ((continuous_snd.continuousAt.comp (torusPeriodConeToPosSL2.continuous.continuousAt.comp
        (s₁.continuousAt (hs₁_src ▸ hx.1)))).inv).mul
        (continuous_snd.continuousAt.comp (torusPeriodConeToPosSL2.continuous.continuousAt.comp
          (s₂.continuousAt (hs₂_src ▸ hx.2))))
    let γ₀Sub : TauCeti.Lie.integralSL2Subgroup := ⟨ratio x, hratio_mem x hx⟩
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp
      (isOpen_discrete ({γ₀Sub} : Set TauCeti.Lie.integralSL2Subgroup))
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp <| Filter.inter_mem
      ((e₁.open_source.inter e₂.open_source).mem_nhds hx)
      (hratio_cont.preimage_mem_nhds (hV_open.mem_nhds
        (show γ₀Sub ∈ Subtype.val ⁻¹' V from hV_eq.symm ▸ rfl)))
    let γT : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
      ((Matrix.isUnit_iff_isUnit_det γ₀.1ᵀ).mpr
        (by rw [Matrix.det_transpose, γ₀.2]; exact isUnit_one)).unit
    refine ⟨U, γT, hU_open, hxU, hU_sub.trans inter_subset_left, fun y hyU ↦ ?_⟩
    have hy12 : y ∈ e₁.source ∩ e₂.source := (hU_sub hyU).1
    have hratio_eq : ratio y = (γ₀ : SL(2, ℝ)) :=
      (congrArg Subtype.val (Set.mem_singleton_iff.mp
        (hV_eq ▸ (hU_sub hyU).2 : (⟨ratio y, hratio_mem y hy12⟩ :
          TauCeti.Lie.integralSL2Subgroup) ∈ {γ₀Sub}))).trans hγ₀.symm
    have hproj : torusPeriodConeProj (s₁ y) = torusPeriodConeProj (s₂ y) :=
      (hs₁_proj y (hs₁_src ▸ hy12.1)).trans (hs₂_proj y (hs₂_src ▸ hy12.2)).symm
    let rg := torusPeriodConeToPosSL2 (s₁ y)
    have hs₂_rg : torusPeriodConeToPosSL2 (s₂ y) = (rg.1, rg.2 * (γ₀ : SL(2, ℝ))) :=
      Prod.ext (congrArg (Prod.fst : TorusStratum → _) hproj).symm <| by
        simpa [ratio, rg, mul_inv_cancel_left] using congrArg (rg.2 * ·) hratio_eq
    rw [hs₁_val y hy12.1, hs₂_val y hy12.2,
      (torusPeriodConeToPosSL2.symm_apply_apply (s₁ y)).symm,
      show s₂ y = torusPeriodConeToPosSL2.symm (rg.1, rg.2 * (γ₀ : SL(2, ℝ))) by
        rw [← hs₂_rg, torusPeriodConeToPosSL2.symm_apply_apply]]
    have hsymm (p : {r : ℝ // 0 < r} × SL(2, ℝ)) : (torusPeriodConeToPosSL2.symm p).1 =
        (![(p.1 : ℝ) * p.2.1 0 0, (p.1 : ℝ) * p.2.1 0 1],
         ![(p.1 : ℝ) * p.2.1 1 0, (p.1 : ℝ) * p.2.1 1 1]) := rfl
    have hmul (i j : Fin 2) : (rg.2 * (γ₀ : SL(2, ℝ))).1 i j =
        rg.2.1 i 0 * (γ₀.1 0 j : ℝ) + rg.2.1 i 1 * (γ₀.1 1 j : ℝ) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp
    have hγT (i j : Fin 2) :
        ((γT.map (Int.castRingHom ℝ)).1 i j : ℝ) = (γ₀.1 j i : ℝ) := by simp [γT]
    rw [hsymm, hsymm]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmul, hγT] <;> ring
  local_sl2_linear := fun e he x hx ↦ by
    obtain ⟨s, hs_src, hs_val, hs_proj, hs_symm⟩ :=
      exists_localInverse_of_mem_atlas_torusStratum he
    have _ : ContinuousSMul SL(2, ℝ) TorusPeriodCone :=
      IsIntegralPeriodManifold.continuousSMul_sl2 (d := 2) (A := torusConeArea)
    filter_upwards [(s.open_target.preimage
      (continuous_smul.comp (continuous_id.prodMk continuous_const))).mem_nhds
      (by change (1 : SL(2, ℝ)) • s x ∈ s.target
          rw [one_smul]; exact s.map_source (hs_src ▸ hx))] with g hg
    change g • s x ∈ s.target at hg
    have hgx_eq : g • x = s.symm (g • s x) := by
      rw [hs_symm _ hg, torusPeriodConeProj_sl2_smul, hs_proj x (hs_src ▸ hx)]
    have hgx_src : g • x ∈ e.source := by rw [hs_src, hgx_eq]; exact s.map_target hg
    exact ⟨hgx_src, by rw [hs_val _ hgx_src, hs_val x hx, hgx_eq, s.right_inv hg]; rfl⟩
  local_posReal_linear := fun e he x hx ↦ by
    obtain ⟨s, hs_src, hs_val, hs_proj, hs_symm⟩ :=
      exists_localInverse_of_mem_atlas_torusStratum he
    have _ : ContinuousSMul {r : ℝ // 0 < r} TorusPeriodCone :=
      (IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2) (A := torusConeArea)).continuousSMul
    filter_upwards [(s.open_target.preimage
      (continuous_smul.comp (continuous_id.prodMk continuous_const))).mem_nhds
      (by change (1 : {r : ℝ // 0 < r}) • s x ∈ s.target
          rw [one_smul]; exact s.map_source (hs_src ▸ hx))] with r hr
    change r • s x ∈ s.target at hr
    have hrx_eq : r • x = s.symm (r • s x) := by
      rw [hs_symm _ hr, torusPeriodConeProj_posReal_smul, hs_proj x (hs_src ▸ hx)]
    have hrx_src : r • x ∈ e.source := by rw [hs_src, hrx_eq]; exact s.map_target hr
    exact ⟨hrx_src, by rw [hs_val _ hrx_src, hs_val x hx, hrx_eq, s.right_inv hr]; rfl⟩

/-- Normalized Masur–Veech Borel probability measure on `unitAreaLocus torusStratumArea`,
transported from `Dynamics.torusMasurVeechProb`. -/
def torusStratumMasurVeechProb : Measure (unitAreaLocus torusStratumArea) :=
  Measure.map unitAreaLocusTorusStratumHomeomorph.symm torusMasurVeechProb

/-- Definitional formula for `Dynamics.torusStratumMasurVeechProb`. -/
lemma torusStratumMasurVeechProb_def :
    torusStratumMasurVeechProb =
      Measure.map unitAreaLocusTorusStratumHomeomorph.symm torusMasurVeechProb := rfl

private def periodSpace2ToComplexProd : PeriodSpace 2 ≃ₗ[ℝ] ℂ × ℂ where
  toFun p := ((p.1 0 : ℂ) + (p.2 0 : ℂ) * Complex.I, (p.1 1 : ℂ) + (p.2 1 : ℂ) * Complex.I)
  invFun z := (![z.1.re, z.2.re], ![z.1.im, z.2.im])
  map_add' _ _ := by refine Prod.ext ?_ ?_ <;> (simp; ring)
  map_smul' _ _ := by refine Prod.ext ?_ ?_ <;> (simp; ring)
  left_inv p := by ext i <;> fin_cases i <;> simp
  right_inv z := by ext <;> simp

private lemma measurePreserving_periodSpace2ToComplexProd :
    MeasurePreserving periodSpace2ToComplexProd volume volume := by
  let e1 : PeriodSpace 2 ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))
  let eSwapMid : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    MeasurableEquiv.prodAssoc.symm.trans
      (((MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).prodCongr
        (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc)
  let e2 : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl ℝ).prodCongr eSwapMid).trans MeasurableEquiv.prodAssoc.symm)
  let e3 : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℂ × ℂ :=
    Complex.measurableEquivRealProd.symm.prodCongr Complex.measurableEquivRealProd.symm
  have hmp_mid : MeasurePreserving eSwapMid volume volume :=
    (MeasureTheory.measurePreserving_prodAssoc volume volume volume).comp
      (((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id volume)).comp
        (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm)
  have hmp2 : MeasurePreserving e2 volume volume :=
    (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm.comp
      (((MeasurePreserving.id volume).prod hmp_mid).comp
        (MeasureTheory.measurePreserving_prodAssoc volume volume volume))
  have hmp : MeasurePreserving (e3 ∘ e2 ∘ e1) volume volume :=
    (Complex.volume_preserving_equiv_real_prod.symm.prod
      Complex.volume_preserving_equiv_real_prod.symm).comp
      (hmp2.comp ((MeasureTheory.volume_preserving_finTwoArrow ℝ).prod
        (MeasureTheory.volume_preserving_finTwoArrow ℝ)))
  have heq : (periodSpace2ToComplexProd : PeriodSpace 2 → ℂ × ℂ) = e3 ∘ e2 ∘ e1 := by
    ext p : 1
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      (simp only [periodSpace2ToComplexProd, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]; rfl)
  rwa [heq]

private lemma periodSpace2ToComplexProd_sl2_smul (g : SL(2, ℝ)) (q : PeriodSpace 2) :
    periodSpace2ToComplexProd (prodMatTwoRealAct (Fin 2 → ℝ) g.1 q) =
      torusRealMatAct g.1 (periodSpace2ToComplexProd q) := by
  refine Prod.ext ?_ ?_ <;>
    exact Complex.ext (by simp [periodSpace2ToComplexProd, prodMatTwoRealAct_apply,
      torusRealMatAct_fst, torusRealMatAct_snd])
      (by simp [periodSpace2ToComplexProd, prodMatTwoRealAct_apply,
        torusRealMatAct_fst, torusRealMatAct_snd])

private def torusModularAct (γ : SL(2, ℤ)) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((γ.1 1 1 : ℂ) * z.1 + (γ.1 1 0 : ℂ) * z.2, (γ.1 0 1 : ℂ) * z.1 + (γ.1 0 0 : ℂ) * z.2)

private def torusSwapTranspose (γ : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then γ.1 1 1 else γ.1 0 1)
    else (if j = 0 then γ.1 1 0 else γ.1 0 0),
   by rw [Matrix.det_fin_two]; have h := γ.2; rw [Matrix.det_fin_two] at h
      change γ.1 1 1 * γ.1 0 0 - γ.1 0 1 * γ.1 1 0 = 1; linarith⟩

private lemma torusPeriodArea_periodSpace2ToComplexProd (p : PeriodSpace 2) :
    torusPeriodArea (periodSpace2ToComplexProd p) = p.1 0 * p.2 1 - p.1 1 * p.2 0 := by
  simp [periodSpace2ToComplexProd, torusPeriodArea_mk]; ring

private lemma torusNormalizeSL2_periodSpace2ToComplexProd (p : TorusPeriodCone) :
    torusNormalizeSL2 (periodSpace2ToComplexProd p.1) = (torusPeriodConeToPosSL2 p).2 := by
  have hmem : periodSpace2ToComplexProd p.1 ∈ torusPeriodDomain := by
    rw [mem_torusPeriodDomain_iff, torusPeriodArea_periodSpace2ToComplexProd]; exact p.2
  ext i j
  rw [torusNormalizeSL2_of_mem hmem, torusPeriodArea_periodSpace2ToComplexProd]
  fin_cases i <;> fin_cases j <;>
    simp [torusPeriodConeToPosSL2, periodSpace2ToComplexProd, torusConeArea_def]

private lemma torusPeriodArea_torusModularAct (γ : SL(2, ℤ)) (z : ℂ × ℂ) :
    torusPeriodArea (torusModularAct γ z) = torusPeriodArea z := by
  have hdet : (γ.1 0 0 : ℝ) * (γ.1 1 1 : ℝ) - (γ.1 0 1 : ℝ) * (γ.1 1 0 : ℝ) = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact_mod_cast h
  rw [torusPeriodArea_mk, torusPeriodArea_mk]
  simp only [torusModularAct, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  linear_combination (z.1.re * z.2.im - z.1.im * z.2.re) * hdet

private lemma torusNormalizeSL2_torusModularAct (γ : SL(2, ℤ)) {z : ℂ × ℂ}
    (hz : z ∈ torusPeriodDomain) :
    torusNormalizeSL2 (torusModularAct γ z) =
      torusNormalizeSL2 z * (torusSwapTranspose γ : SL(2, ℝ)) := by
  have harea := torusPeriodArea_torusModularAct γ z
  have hgz : torusModularAct γ z ∈ torusPeriodDomain := by
    rw [mem_torusPeriodDomain_iff, harea]; exact hz
  ext i j; rw [torusNormalizeSL2_of_mem hgz, harea]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    torusNormalizeSL2_of_mem hz, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, Int.coe_castRingHom]
  fin_cases i <;> fin_cases j <;>
    simp [torusModularAct, torusSwapTranspose, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] <;> ring

private def torusFullConeFundDomain : Set (ℂ × ℂ) :=
  {z : ℂ × ℂ | z.1 ∈ torusUpperRightHalf ∧ z.2 / z.1 ∈ UpperHalfPlane.coe '' fd}

private def torusIntFundDomain : Set (ℂ × ℂ) :=
  {z : ℂ × ℂ | 0 < z.1.im ∧ z.2 / z.1 ∈ UpperHalfPlane.coe '' fdo}

private lemma torusFullConeFundDomain_subset_periodDomain :
    torusFullConeFundDomain ⊆ torusPeriodDomain := by
  rintro z ⟨hz1, τ, -, hτ⟩
  have hne : z.1 ≠ 0 := fun h0 ↦ by
    rcases mem_torusUpperRightHalf_iff.mp hz1 with him | ⟨-, hre⟩ <;> simp [h0] at *
  have him : (z.2 / z.1).im = torusPeriodArea z / Complex.normSq z.1 := by
    rw [div_eq_mul_inv, Complex.inv_def, torusPeriodArea_mk]
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hne)).mp
    (by rw [← him, ← hτ]; exact τ.im_pos)

private lemma eq_of_proj_eq_of_mem_int {p₁ p₂ : TorusPeriodCone}
    (hp₁ : periodSpace2ToComplexProd p₁.1 ∈ torusIntFundDomain)
    (hp₂ : periodSpace2ToComplexProd p₂.1 ∈ torusFullConeFundDomain)
    (hproj : torusPeriodConeProj p₁ = torusPeriodConeProj p₂) : p₁ = p₂ := by
  have harea_eq : torusConeArea p₁ = torusConeArea p₂ := by
    have h1 : 0 < torusConeArea p₁ := p₁.2; have h2 : 0 < torusConeArea p₂ := p₂.2
    have hsq := congrArg (· ^ 2) (congrArg (fun x : TorusStratum ↦ (x.1 : ℝ)) hproj)
    change √(torusConeArea p₁) ^ 2 = √(torusConeArea p₂) ^ 2 at hsq
    rwa [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le] at hsq
  obtain ⟨γ', hγ'⟩ := (TauCeti.Lie.mem_integralSL2Subgroup _).mp
    (QuotientGroup.eq.mp (congrArg Prod.snd hproj))
  let γ : SL(2, ℤ) := torusSwapTranspose γ'
  have hswap : torusSwapTranspose γ = γ' := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [γ, torusSwapTranspose]
  let z₁ := periodSpace2ToComplexProd p₁.1; let z₂ := periodSpace2ToComplexProd p₂.1
  have hz₁_dom : z₁ ∈ torusPeriodDomain := torusFullConeFundDomain_subset_periodDomain
    ⟨Or.inl hp₁.1, hp₁.2.imp fun _ h ↦ ⟨fdo_subset_fd h.1, h.2⟩⟩
  have hz₂_dom : z₂ ∈ torusPeriodDomain := torusFullConeFundDomain_subset_periodDomain hp₂
  have hz₂_eq : torusModularAct γ z₁ = z₂ := by
    have hgz₁ : torusModularAct γ z₁ ∈ torusPeriodDomain := by
      rw [mem_torusPeriodDomain_iff, torusPeriodArea_torusModularAct γ z₁]; exact hz₁_dom
    have harea : torusPeriodArea (torusModularAct γ z₁) = torusPeriodArea z₂ := by
      rw [torusPeriodArea_torusModularAct, torusPeriodArea_periodSpace2ToComplexProd,
        torusPeriodArea_periodSpace2ToComplexProd, ← torusConeArea_def, ← torusConeArea_def,
        harea_eq]
    have hnorm : torusNormalizeSL2 (torusModularAct γ z₁) = torusNormalizeSL2 z₂ := by
      rw [torusNormalizeSL2_torusModularAct γ hz₁_dom, hswap,
        torusNormalizeSL2_periodSpace2ToComplexProd, torusNormalizeSL2_periodSpace2ToComplexProd,
        hγ', mul_inv_cancel_left]
    have hs_ne : (√(torusPeriodArea (torusModularAct γ z₁)))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.2 hgz₁).ne'
    have hentry (i j : Fin 2) : (torusNormalizeSL2 (torusModularAct γ z₁)).1 i j =
        (torusNormalizeSL2 z₂).1 i j := congrArg (fun M : SL(2, ℝ) ↦ M.1 i j) hnorm
    have h00 := hentry 0 0; have h10 := hentry 1 0; have h01 := hentry 0 1; have h11 := hentry 1 1
    rw [torusNormalizeSL2_of_mem hgz₁, torusNormalizeSL2_of_mem hz₂_dom, ← harea]
      at h00 h10 h01 h11
    exact Prod.ext
      (Complex.ext (mul_left_cancel₀ hs_ne (by simpa using h00))
        (mul_left_cancel₀ hs_ne (by simpa using h10)))
      (Complex.ext (mul_left_cancel₀ hs_ne (by simpa using h01))
        (mul_left_cancel₀ hs_ne (by simpa using h11)))
  obtain ⟨hz₁_im, τ₁, hτ₁_fdo, hτ₁_eq⟩ := hp₁
  obtain ⟨hz₂_half, τ₂, hτ₂_fd, hτ₂_eq⟩ := hp₂
  change 0 < z₁.1.im at hz₁_im
  change (τ₁ : ℂ) = z₁.2 / z₁.1 at hτ₁_eq
  change (τ₂ : ℂ) = z₂.2 / z₂.1 at hτ₂_eq
  have hz₁_ne : z₁.1 ≠ 0 := fun h0 ↦ by simp [h0] at hz₁_im
  have hgz₁_ne : (torusModularAct γ z₁).1 ≠ 0 := fun h0 ↦ by
    have hpos : 0 < torusPeriodArea (torusModularAct γ z₁) := by
      rw [torusPeriodArea_torusModularAct]; exact hz₁_dom
    rw [torusPeriodArea_def, h0] at hpos; simp at hpos
  have hτ₂_smul : τ₂ = γ • τ₁ := UpperHalfPlane.ext <| by
    rw [hτ₂_eq, ← hz₂_eq, UpperHalfPlane.coe_specialLinearGroup_apply, hτ₁_eq]
    change ((γ.1 0 1 : ℂ) * z₁.1 + (γ.1 0 0 : ℂ) * z₁.2) /
        ((γ.1 1 1 : ℂ) * z₁.1 + (γ.1 1 0 : ℂ) * z₁.2) =
      (((γ.1 0 0 : ℝ) : ℂ) * (z₁.2 / z₁.1) + ((γ.1 0 1 : ℝ) : ℂ)) /
        (((γ.1 1 0 : ℝ) : ℂ) * (z₁.2 / z₁.1) + ((γ.1 1 1 : ℝ) : ℂ))
    simp only [Complex.ofReal_intCast]
    have hden : (γ.1 1 0 : ℂ) * (z₁.2 / z₁.1) + (γ.1 1 1 : ℂ) ≠ 0 := fun h0 ↦
      hgz₁_ne <| by
        change (γ.1 1 1 : ℂ) * z₁.1 + (γ.1 1 0 : ℂ) * z₁.2 = 0
        have hm := congrArg (· * z₁.1) h0
        simp only [zero_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hz₁_ne] at hm
        linear_combination hm
    field_simp [hz₁_ne, hgz₁_ne, hden]; ring
  have hre : |τ₁.re| < 1 / 2 := hτ₁_fdo.2
  have hns : 1 < Complex.normSq (τ₁ : ℂ) := hτ₁_fdo.1
  have hγ_pm : γ = 1 ∨ γ = -1 := by
    rcases ModularGroup.cases_of_mem_fd_smul_mem_fd (fdo_subset_fd hτ₁_fdo)
        (hτ₂_smul ▸ hτ₂_fd) with
      h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
        ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · rw [h] at hre; norm_num at hre
    · rw [h] at hre; norm_num at hre
    · rw [Complex.normSq_eq_norm_sq, h] at hns; norm_num at hns
    all_goals rw [h] at hre; norm_num [UpperHalfPlane.ρ] at hre
  rcases hγ_pm with hγ | hγ
  · rw [hγ] at hz₂_eq
    exact Subtype.ext (periodSpace2ToComplexProd.injective <| by
      simpa [torusModularAct, z₁, z₂] using hz₂_eq)
  · exfalso; rw [hγ] at hz₂_eq
    have hneg : z₂.1 = -z₁.1 := by simpa [torusModularAct] using congrArg Prod.fst hz₂_eq.symm
    rcases mem_torusUpperRightHalf_iff.mp hz₂_half with him | ⟨him, -⟩ <;>
      (rw [hneg, Complex.neg_im] at him; linarith)

private lemma secondCountable_unitAreaTorusStratum :
    SecondCountableTopology UnitAreaTorusStratum := by
  have _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have _ : SecondCountableTopology SL(2, ℝ) :=
    TopologicalSpace.secondCountableTopology_induced SL(2, ℝ) (Matrix (Fin 2) (Fin 2) ℝ) Subtype.val
  exact QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology

private def torusStratumFullConeMeasure : Measure TorusStratum :=
  Measure.map torusPeriodConeProj
    ((Measure.comap Subtype.val volume).restrict
      ((periodSpace2ToComplexProd ∘ Subtype.val) ⁻¹' torusFullConeFundDomain))

/-- `Dynamics.torusStratumMasurVeechProb` is an $\mathrm{SL}_2(\mathbb{R})$-preserving Borel
probability measure on `unitAreaLocus torusStratumArea`. -/
theorem torusStratumMasurVeechProb_isProbabilityMeasure_and_sl2_mp :
    IsProbabilityMeasure torusStratumMasurVeechProb ∧
      ∀ g : SL(2, ℝ),
        let _ := unitAreaSpecialLinearAct torusStratumArea
          (IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusStratumArea))
        MeasurePreserving (g • · : unitAreaLocus torusStratumArea → _)
          torusStratumMasurVeechProb torusStratumMasurVeechProb := by
  let _ := unitAreaSpecialLinearAct torusStratumArea
    (IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusStratumArea))
  have _ := IsIntegralPeriodManifold.continuousSMul_sl2 (d := 2) (A := torusStratumArea)
  have _ := instBorelSpaceUnitAreaTorusStratum
  have _ := secondCountable_unitAreaTorusStratum
  have _ : BorelSpace TorusStratum := Prod.borelSpace
  have _ : BorelSpace (unitAreaLocus torusStratumArea) := Subtype.borelSpace _
  have hsymm_meas : Measurable unitAreaLocusTorusStratumHomeomorph.symm :=
    unitAreaLocusTorusStratumHomeomorph.symm.continuous.measurable
  refine ⟨⟨by rw [torusStratumMasurVeechProb_def, Measure.map_apply hsymm_meas MeasurableSet.univ,
      preimage_univ, measure_univ]⟩, fun g ↦ ?_⟩
  have hg_meas : Measurable (g • · : unitAreaLocus torusStratumArea → _) :=
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _ |>.measurable
  refine ⟨hg_meas, ?_⟩
  ext A hA
  rw [Measure.map_apply hg_meas hA, torusStratumMasurVeechProb_def,
    Measure.map_apply hsymm_meas (hA.preimage hg_meas), Measure.map_apply hsymm_meas hA]
  exact (measurePreserving_smul_torusMasurVeechProb g).measure_preimage
    (hA.preimage hsymm_meas).nullMeasurableSet

private lemma torusStratumFullConeMeasure_eval {A : Set TorusStratum} (hA : MeasurableSet A) :
    torusStratumFullConeMeasure A = (volume : Measure (ℂ × ℂ))
      (periodSpace2ToComplexProd ''
        (Subtype.val '' (torusPeriodConeProj ⁻¹' A ∩
          (periodSpace2ToComplexProd ∘ Subtype.val) ⁻¹' torusFullConeFundDomain))) := by
  have _ := instBorelSpaceUnitAreaTorusStratum
  have _ := secondCountable_unitAreaTorusStratum
  have _ : BorelSpace TorusStratum := Prod.borelSpace
  have hF_meas : MeasurableSet
      ((periodSpace2ToComplexProd ∘ Subtype.val) ⁻¹' torusFullConeFundDomain :
        Set TorusPeriodCone) := by
    have hURH : MeasurableSet torusUpperRightHalf := by
      rw [torusUpperRightHalf_def]
      exact (measurableSet_lt measurable_const Complex.continuous_im.measurable).union
        ((measurableSet_eq_fun Complex.continuous_im.measurable measurable_const).inter
          (measurableSet_lt measurable_const Complex.continuous_re.measurable))
    have hFD : MeasurableSet torusFullConeFundDomain := (hURH.preimage measurable_fst).inter
      ((UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
        isClosed_fd.measurableSet).preimage (measurable_snd.div measurable_fst))
    exact hFD.preimage (periodSpace2ToComplexProd.toContinuousLinearEquiv.continuous.measurable.comp
      measurable_subtype_coe)
  have hproj_meas : Measurable torusPeriodConeProj :=
    isLocalHomeomorph_torusPeriodConeProj.continuous.measurable
  have hval_emb : MeasurableEmbedding (Subtype.val : TorusPeriodCone → PeriodSpace 2) :=
    torusPeriodConeOpen.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hp2c_emb : MeasurableEmbedding (periodSpace2ToComplexProd : PeriodSpace 2 → ℂ × ℂ) :=
    periodSpace2ToComplexProd.toContinuousLinearEquiv.toHomeomorph.isEmbedding.measurableEmbedding
      (by simp)
  rw [torusStratumFullConeMeasure, Measure.map_apply hproj_meas hA,
    Measure.restrict_apply (hproj_meas hA), hval_emb.comap_apply,
    ← measurePreserving_periodSpace2ToComplexProd.measure_preimage
      (hp2c_emb.measurableSet_image.mpr
        (hval_emb.measurableSet_image.mpr ((hproj_meas hA).inter hF_meas))).nullMeasurableSet,
    periodSpace2ToComplexProd.injective.preimage_image]

private lemma periodSpace2ToComplexProd_posReal_smul (a : {r : ℝ // 0 < r})
    (p : TorusPeriodCone) :
    periodSpace2ToComplexProd (a • p).1 =
      ((a : ℂ) * (periodSpace2ToComplexProd p.1).1,
       (a : ℂ) * (periodSpace2ToComplexProd p.1).2) := by
  have hval : (a • p).1 = ((a : ℝ) • p.1.1, (a : ℝ) • p.1.2) := rfl
  rw [hval]; exact Prod.ext (by simp [periodSpace2ToComplexProd]; ring)
    (by simp [periodSpace2ToComplexProd]; ring)

private lemma homogeneousConeMeasure_torusStratum_eq :
    let _ := IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2) (A := torusStratumArea)
    homogeneousConeMeasure torusStratumArea 2 torusStratumMasurVeechProb =
      ENNReal.ofReal (12 / Real.pi ^ 2) • torusStratumFullConeMeasure := by
  have _ := IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2) (A := torusStratumArea)
  have _ := (IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2)
    (A := torusStratumArea)).continuousSMul
  have _ := secondCountable_unitAreaTorusStratum
  have _ := instBorelSpaceUnitAreaTorusStratum
  have _ : BorelSpace TorusStratum := Prod.borelSpace
  have _ : BorelSpace (unitAreaLocus torusStratumArea) := Subtype.borelSpace _
  have _ : (volume : Measure (PeriodSpace 2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hsymm_meas : Measurable unitAreaLocusTorusStratumHomeomorph.symm :=
    unitAreaLocusTorusStratumHomeomorph.symm.continuous.measurable
  let F_cone : Set TorusPeriodCone :=
    (periodSpace2ToComplexProd ∘ Subtype.val) ⁻¹' torusFullConeFundDomain
  have hproj_meas : Measurable torusPeriodConeProj :=
    isLocalHomeomorph_torusPeriodConeProj.continuous.measurable
  have hval_emb : MeasurableEmbedding (Subtype.val : TorusPeriodCone → PeriodSpace 2) :=
    torusPeriodConeOpen.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hμFull_trunc : ∀ {B : Set (unitAreaLocus torusStratumArea)}, MeasurableSet B →
      torusStratumFullConeMeasure (truncatedCone torusStratumArea 1 B) =
        (volume : Measure (ℂ × ℂ))
          (unitTorusConeProj ⁻¹' (unitAreaLocusTorusStratumHomeomorph.symm ⁻¹' B) ∩
            torusUnitConeFundDomain) := fun {B} hB ↦ by
    have hB_trunc : MeasurableSet (truncatedCone torusStratumArea 1 B) := by
      rw [← (radialConeHomeomorph torusStratumArea).image_preimage
          (truncatedCone torusStratumArea 1 B),
        preimage_radialConeHomeomorph_truncatedCone torusStratumArea one_pos B]
      exact (radialConeHomeomorph torusStratumArea).toMeasurableEquiv.measurableEmbedding
        |>.measurableSet_image.mpr (measurableSet_Iic.prod hB)
    rw [torusStratumFullConeMeasure_eval hB_trunc]; congr 1; ext z; constructor
    · rintro ⟨q, ⟨p, ⟨hp_tr, hp_F⟩, rfl⟩, rfl⟩
      obtain ⟨r, hr1, y, hyB, hry⟩ := mem_truncatedCone_iff.mp hp_tr
      have hy1 : (y.1.1 : ℝ) = 1 := by
        have hy2 : (y.1.1 : ℝ) ^ 2 = 1 := y.2; nlinarith [y.1.1.2]
      have hr_eq : (r : ℝ) = √(torusConeArea p) := by
        have h1 : (r : ℝ) * (y.1.1 : ℝ) = √(torusConeArea p) :=
          congrArg (fun x : TorusStratum ↦ (x.1 : ℝ)) hry
        rwa [hy1, mul_one] at h1
      have harea_le : torusPeriodArea (periodSpace2ToComplexProd p.1) ≤ 1 := by
        have hp_nn : 0 ≤ torusConeArea p := p.2.le
        rw [torusPeriodArea_periodSpace2ToComplexProd, ← torusConeArea_def,
          ← Real.sq_sqrt hp_nn, ← hr_eq]; nlinarith [r.2]
      have hu_eq : unitTorusConeProj (periodSpace2ToComplexProd p.1) = y.1.2 := by
        rw [unitTorusConeProj_def, torusNormalizeSL2_periodSpace2ToComplexProd]
        exact (congrArg Prod.snd hry).symm
      refine ⟨?_, by rw [torusUnitConeFundDomain_eq_polarCone]; exact ⟨hp_F.1, harea_le, hp_F.2⟩⟩
      change unitAreaLocusTorusStratumHomeomorph.symm
        (unitTorusConeProj (periodSpace2ToComplexProd p.1)) ∈ B
      rw [hu_eq, show unitAreaLocusTorusStratumHomeomorph.symm y.1.2 = y from
        unitAreaLocusTorusStratumHomeomorph.left_inv y]; exact hyB
    · rintro ⟨hzB, hzFD⟩
      rw [torusUnitConeFundDomain_eq_polarCone] at hzFD
      have hz_dom := torusFullConeFundDomain_subset_periodDomain ⟨hzFD.1, hzFD.2.2⟩
      let p : TorusPeriodCone := ⟨periodSpace2ToComplexProd.symm z, by
        have h := torusPeriodArea_periodSpace2ToComplexProd (periodSpace2ToComplexProd.symm z)
        rw [periodSpace2ToComplexProd.apply_symm_apply] at h
        change 0 < _; have hpos : 0 < torusPeriodArea z := hz_dom; linarith⟩
      have hp_img := periodSpace2ToComplexProd.apply_symm_apply z
      have harea_p : torusConeArea p = torusPeriodArea z := by
        rw [← hp_img, torusPeriodArea_periodSpace2ToComplexProd, torusConeArea_def]
      refine ⟨p.1, ⟨p, ⟨?_, by
        change periodSpace2ToComplexProd p.1 ∈ torusFullConeFundDomain
        rw [hp_img]; exact ⟨hzFD.1, hzFD.2.2⟩⟩, rfl⟩, hp_img⟩
      refine ⟨(torusPeriodConeToPosSL2 p).1,
        by change √(torusConeArea p) ≤ 1; rw [harea_p, Real.sqrt_le_one]; exact hzFD.2.1,
        unitAreaLocusTorusStratumHomeomorph.symm (unitTorusConeProj z), hzB,
        Prod.ext (Subtype.ext (mul_one _)) ?_⟩
      change unitTorusConeProj z = QuotientGroup.mk (torusPeriodConeToPosSL2 p).2
      rw [unitTorusConeProj_def, ← torusNormalizeSL2_periodSpace2ToComplexProd p, hp_img]
  have hZ_eq : torusStratumFullConeMeasure (truncatedCone torusStratumArea 1 Set.univ) =
      ENNReal.ofReal (Real.pi ^ 2 / 12) := by
    rw [hμFull_trunc MeasurableSet.univ, preimage_univ, preimage_univ, univ_inter,
      volume_torusUnitConeFundDomain]
  have hrec : recoveredUnitAreaMeasure torusStratumArea torusStratumFullConeMeasure =
      torusStratumMasurVeechProb := by
    ext B hB
    rw [recoveredUnitAreaMeasure_apply torusStratumArea torusStratumFullConeMeasure hB, hZ_eq,
      hμFull_trunc hB, torusStratumMasurVeechProb_def, Measure.map_apply hsymm_meas hB,
      torusMasurVeechProb_apply (hB.preimage hsymm_meas),
      ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  have hhom : ∀ (c : {r : ℝ // 0 < r}) (E : Set TorusStratum), MeasurableSet E →
      torusStratumFullConeMeasure (c • E) =
        ENNReal.ofReal ((c : ℝ) ^ (2 * 2)) * torusStratumFullConeMeasure E := fun c E hE ↦ by
    have hcE : MeasurableSet (c • E) := by
      rw [show c • E = (c⁻¹ • ·) ⁻¹' E by ext x; simp [mem_smul_set_iff_inv_smul_mem]]
      exact hE.preimage (continuous_const_smul c⁻¹).measurable
    rw [torusStratumFullConeMeasure, Measure.map_apply hproj_meas hcE,
      Measure.restrict_apply (hproj_meas hcE), hval_emb.comap_apply,
      Measure.map_apply hproj_meas hE, Measure.restrict_apply (hproj_meas hE), hval_emb.comap_apply]
    have hF_smul : ∀ (a : {r : ℝ // 0 < r}) (p : TorusPeriodCone),
        p ∈ F_cone → a • p ∈ F_cone := fun a p hp ↦ by
      change (periodSpace2ToComplexProd (a • p).1).1 ∈ torusUpperRightHalf ∧
        (periodSpace2ToComplexProd (a • p).1).2 / (periodSpace2ToComplexProd (a • p).1).1 ∈
          UpperHalfPlane.coe '' fd
      rw [periodSpace2ToComplexProd_posReal_smul]
      refine ⟨?_, by rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr a.2.ne')]; exact hp.2⟩
      rw [mem_torusUpperRightHalf_iff]
      rcases mem_torusUpperRightHalf_iff.mp hp.1 with him | ⟨him, hre⟩
      · exact Or.inl (by simpa using mul_pos a.2 him)
      · exact Or.inr ⟨by simpa using mul_eq_zero_of_right (a : ℝ) him,
          by simpa using mul_pos a.2 hre⟩
    have hsmul_set : Subtype.val '' (torusPeriodConeProj ⁻¹' (c • E) ∩ F_cone) =
        (c : ℝ) • (Subtype.val '' (torusPeriodConeProj ⁻¹' E ∩ F_cone)) := by
      ext q; constructor
      · rintro ⟨p, ⟨hpE, hpF⟩, rfl⟩
        refine ⟨(c⁻¹ • p).1, ⟨c⁻¹ • p, ⟨?_, hF_smul c⁻¹ p hpF⟩, rfl⟩,
          by change (c : ℝ) • ((c : ℝ)⁻¹ • p.1.1, (c : ℝ)⁻¹ • p.1.2) = p.1
             ext i <;> simp [smul_smul, mul_inv_cancel₀ c.2.ne']⟩
        exact (smul_mem_smul_set_iff (a := c) (s := E)).mp <| by
          rw [← torusPeriodConeProj_posReal_smul, smul_inv_smul]; exact hpE
      · rintro ⟨_, ⟨p, ⟨hpE, hpF⟩, rfl⟩, rfl⟩
        exact ⟨c • p, ⟨by rw [mem_preimage, torusPeriodConeProj_posReal_smul]
                          exact smul_mem_smul_set hpE, hF_smul c p hpF⟩, rfl⟩
    rw [hsmul_set, Measure.addHaar_smul_of_nonneg _ c.2.le,
      show Module.finrank ℝ (PeriodSpace 2) = 2 * 2 by
        rw [Module.finrank_prod, Module.finrank_fin_fun]]
  have hμ := eq_smul_homogeneousConeMeasure_of_homogeneous torusStratumArea (by decide : 1 ≤ 2)
    torusStratumFullConeMeasure hhom
    (by rw [hZ_eq]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    (by rw [hZ_eq]; exact ENNReal.ofReal_ne_top)
  rw [hZ_eq, hrec] at hμ
  have hsmul := congrArg (ENNReal.ofReal (12 / Real.pi ^ 2) • ·) hμ
  rw [smul_smul, ← ENNReal.ofReal_mul (by positivity),
    show 12 / Real.pi ^ 2 * (Real.pi ^ 2 / 12) = 1 by field_simp [Real.pi_ne_zero],
    ENNReal.ofReal_one, one_smul] at hsmul
  exact hsmul.symm

/-- Locally around every point of `Dynamics.TorusStratum`, the degree-$4$ homogeneous cone measure
of `Dynamics.torusStratumMasurVeechProb` pushes forward under the period chart to
`12 / π²` times Lebesgue measure on `PeriodSpace 2`. -/
theorem local_chart_map_homogeneousConeMeasure_torusStratum (x : TorusStratum) :
    let _ := IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2) (A := torusStratumArea)
    ∃ U : Set TorusStratum, IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt (PeriodSpace 2) x).source ∧
      Measure.map (chartAt (PeriodSpace 2) x)
          ((homogeneousConeMeasure torusStratumArea 2 torusStratumMasurVeechProb).restrict U) =
        (ENNReal.ofReal (12 / Real.pi ^ 2) • (volume : Measure (PeriodSpace 2))).restrict
          ((chartAt (PeriodSpace 2) x) '' U) := by
  have _ := IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2) (A := torusStratumArea)
  have _ := (IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2)
    (A := torusStratumArea)).continuousSMul
  have _ := IsIntegralPeriodManifold.continuousSMul_sl2 (d := 2) (A := torusStratumArea)
  have _ := secondCountable_unitAreaTorusStratum
  have _ := instBorelSpaceUnitAreaTorusStratum
  have _ : BorelSpace TorusStratum := Prod.borelSpace
  have _ : BorelSpace (unitAreaLocus torusStratumArea) := Subtype.borelSpace _
  let _ := unitAreaSpecialLinearAct torusStratumArea
    (IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusStratumArea))
  have _ := torusStratumMasurVeechProb_isProbabilityMeasure_and_sl2_mp.1
  have hSL2_mp := torusStratumMasurVeechProb_isProbabilityMeasure_and_sl2_mp.2
  have hp2c_emb : MeasurableEmbedding (periodSpace2ToComplexProd : PeriodSpace 2 → ℂ × ℂ) :=
    periodSpace2ToComplexProd.toContinuousLinearEquiv.toHomeomorph.isEmbedding.measurableEmbedding
      (by simp)
  let νCone := homogeneousConeMeasure torusStratumArea 2 torusStratumMasurVeechProb
  have hcone_sl2 : ∀ (g : SL(2, ℝ)) {E : Set TorusStratum}, MeasurableSet E →
      νCone (g • E) = νCone E := fun g E hE ↦ by
    have hg_pre : g • E = (g⁻¹ • ·) ⁻¹' E := by ext z; simp [mem_smul_set_iff_inv_smul_mem]
    have hrc_meas : Measurable (radialConeMap torusStratumArea) :=
      (radialConeHomeomorph torusStratumArea).continuous.measurable
    have hg_inv_meas : Measurable (g⁻¹ • · : TorusStratum → TorusStratum) :=
      (continuous_const_smul g⁻¹).measurable
    have hprod_eq : (radialConeMap torusStratumArea) ⁻¹' ((g⁻¹ • ·) ⁻¹' E) =
        (Prod.map id (g⁻¹ • ·)) ⁻¹' ((radialConeMap torusStratumArea) ⁻¹' E) := by
      ext ⟨r, y⟩; rfl
    rw [hg_pre, show νCone ((g⁻¹ • ·) ⁻¹' E) =
        ((radialWeightMeasure 2).prod torusStratumMasurVeechProb)
          ((radialConeMap torusStratumArea) ⁻¹' ((g⁻¹ • ·) ⁻¹' E)) from
        Measure.map_apply hrc_meas (hE.preimage hg_inv_meas)]
    rw [hprod_eq, ((MeasurePreserving.id _).prod (hSL2_mp g⁻¹)).measure_preimage
        (hE.preimage hrc_meas).nullMeasurableSet, ← Measure.map_apply hrc_meas hE]; rfl
  let V₀ : Set TorusPeriodCone := (periodSpace2ToComplexProd ∘ Subtype.val) ⁻¹' torusIntFundDomain
  have hV₀_open : IsOpen V₀ := by
    have hopen_int : IsOpen torusIntFundDomain := by
      rw [isOpen_iff_mem_nhds]; rintro z ⟨hz_im, hz_fdo⟩
      have hz1 : z.1 ≠ 0 := fun h0 ↦ by simp [h0] at hz_im
      filter_upwards
        [(isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).mem_nhds hz_im,
         (continuousAt_snd.div continuousAt_fst hz1).preimage_mem_nhds
           ((UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_fdo).mem_nhds hz_fdo)]
        with w h1 h2; exact ⟨h1, h2⟩
    exact hopen_int.preimage
      (periodSpace2ToComplexProd.toContinuousLinearEquiv.continuous.comp continuous_subtype_val)
  let z₀ : ℂ × ℂ := (Complex.I, -2)
  have hz₀_int : z₀ ∈ torusIntFundDomain :=
    ⟨by simp [z₀], ⟨2 * Complex.I, by simp⟩,
      ⟨by simp [Complex.normSq_apply]; norm_num, by simp⟩,
      by change 2 * Complex.I = (-2 : ℂ) / Complex.I
         rw [eq_div_iff Complex.I_ne_zero]; linear_combination 2 * Complex.I_sq⟩
  let p₀ : TorusPeriodCone := ⟨periodSpace2ToComplexProd.symm z₀, by
    change 0 < (periodSpace2ToComplexProd.symm z₀).1 0 * (periodSpace2ToComplexProd.symm z₀).2 1 -
      (periodSpace2ToComplexProd.symm z₀).1 1 * (periodSpace2ToComplexProd.symm z₀).2 0
    simp [periodSpace2ToComplexProd, z₀]⟩
  let e := chartAt (PeriodSpace 2) x
  obtain ⟨s, hs_src, hs_val, hs_proj, -⟩ :=
    exists_localInverse_of_mem_atlas_torusStratum (chart_mem_atlas _ x)
  have _ := IsIntegralPeriodManifold.continuousSMul_sl2 (d := 2) (A := torusConeArea)
  let g : SL(2, ℝ) := (torusPeriodConeToPosSL2 p₀).2 * (torusPeriodConeToPosSL2 (s x)).2⁻¹
  let U : Set TorusStratum := e.source ∩ (fun y ↦ g • s y) ⁻¹' V₀
  have hU_open : IsOpen U := ((continuous_const_smul g).comp_continuousOn
    (hs_src ▸ s.continuousOn)).isOpen_inter_preimage e.open_source hV₀_open
  have hx_U : x ∈ U := by
    refine ⟨mem_chart_source _ x, ?_⟩
    let r : {t : ℝ // 0 < t} := (torusPeriodConeToPosSL2 (s x)).1 * (torusPeriodConeToPosSL2 p₀).1⁻¹
    have hgsx : g • s x = r • p₀ := torusPeriodConeToPosSL2.injective <| by
      rw [torusPeriodConeToPosSL2_sl2_smul, torusPeriodConeToPosSL2_posReal_smul]
      exact Prod.ext (by dsimp [r]; rw [inv_mul_cancel_right])
        (by dsimp [g]; rw [inv_mul_cancel_right])
    change (periodSpace2ToComplexProd (g • s x).1).1.im > 0 ∧
      (periodSpace2ToComplexProd (g • s x).1).2 /
        (periodSpace2ToComplexProd (g • s x).1).1 ∈ UpperHalfPlane.coe '' fdo
    rw [hgsx, periodSpace2ToComplexProd_posReal_smul, periodSpace2ToComplexProd.apply_symm_apply z₀]
    exact ⟨by simpa using mul_pos r.2 hz₀_int.1,
      by rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr r.2.ne')]; exact hz₀_int.2⟩
  refine ⟨U, hU_open, hx_U, inter_subset_left, ?_⟩
  ext A hA
  rw [Measure.map_apply_of_aemeasurable
      ((e.continuousOn.mono inter_subset_left).aemeasurable hU_open.measurableSet) hA,
    Measure.restrict_apply' hU_open.measurableSet, Measure.restrict_apply hA, smul_apply,
    smul_eq_mul]
  have hpre_meas : MeasurableSet (e ⁻¹' A ∩ U) := by
    rw [show e ⁻¹' A ∩ U = (Subtype.val : U → TorusStratum) '' ((fun y : U ↦ e y.1) ⁻¹' A) by
      ext z; exact ⟨fun h ↦ ⟨⟨z, h.2⟩, h.1, rfl⟩, by rintro ⟨⟨z, hzU⟩, hzA, rfl⟩; exact ⟨hzA, hzU⟩⟩]
    exact hU_open.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
      (hA.preimage ((e.continuousOn.mono inter_subset_left).domRestrict.measurable))
  have hgpre_meas : MeasurableSet (g • (e ⁻¹' A ∩ U)) := by
    rw [show g • (e ⁻¹' A ∩ U) = (g⁻¹ • ·) ⁻¹' (e ⁻¹' A ∩ U) by
      ext z; simp [mem_smul_set_iff_inv_smul_mem]]
    exact hpre_meas.preimage (continuous_const_smul g⁻¹).measurable
  rw [← hcone_sl2 g hpre_meas, show νCone = _ from homogeneousConeMeasure_torusStratum_eq,
    smul_apply, smul_eq_mul, torusStratumFullConeMeasure_eval hgpre_meas]
  congr 1
  have hset_eq : periodSpace2ToComplexProd ''
      (Subtype.val '' (torusPeriodConeProj ⁻¹' (g • (e ⁻¹' A ∩ U)) ∩
        (periodSpace2ToComplexProd ∘ Subtype.val) ⁻¹' torusFullConeFundDomain)) =
      torusRealMatAct g.1 '' (periodSpace2ToComplexProd '' (A ∩ e '' U)) := by
    ext z; constructor
    · rintro ⟨_, ⟨p, ⟨⟨y, ⟨hyA, hyU⟩, hy_eq⟩, hpF⟩, rfl⟩, rfl⟩
      have hgsy_proj : torusPeriodConeProj (g • s y) = torusPeriodConeProj p := by
        rw [torusPeriodConeProj_sl2_smul, hs_proj y (hs_src ▸ hyU.1)]; exact hy_eq
      obtain rfl : g • s y = p := eq_of_proj_eq_of_mem_int hyU.2 hpF hgsy_proj
      exact ⟨periodSpace2ToComplexProd (s y).1,
        ⟨(s y).1, ⟨by rwa [← hs_val y hyU.1], ⟨y, hyU, hs_val y hyU.1⟩⟩, rfl⟩,
        (periodSpace2ToComplexProd_sl2_smul g (s y).1).symm⟩
    · rintro ⟨_, ⟨_, ⟨hA_mem, y, hyU, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(g • s y).1, ⟨g • s y, ⟨⟨y, ⟨hA_mem, hyU⟩, by
        rw [torusPeriodConeProj_sl2_smul, hs_proj y (hs_src ▸ hyU.1)]⟩,
        ⟨Or.inl hyU.2.1, hyU.2.2.imp fun _ h ↦ ⟨fdo_subset_fd h.1, h.2⟩⟩⟩, rfl⟩, by
        rw [hs_val y hyU.1]; exact periodSpace2ToComplexProd_sl2_smul g (s y).1⟩
  have hS_meas : MeasurableSet (periodSpace2ToComplexProd '' (A ∩ e '' U)) :=
    hp2c_emb.measurableSet_image.mpr
      (hA.inter (e.isOpen_image_of_subset_source hU_open inter_subset_left).measurableSet)
  have hpre_g : torusRealMatAct g.1 '' (periodSpace2ToComplexProd '' (A ∩ e '' U)) =
      torusRealMatAct g⁻¹.1 ⁻¹' (periodSpace2ToComplexProd '' (A ∩ e '' U)) := by
    ext w; refine ⟨?_, fun hw ↦ ⟨torusRealMatAct g⁻¹.1 w, hw, by
      rw [← torusRealMatAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, torusRealMatAct_one]⟩⟩
    rintro ⟨u, hu, rfl⟩
    rw [Set.mem_preimage, ← torusRealMatAct_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, torusRealMatAct_one]; exact hu
  rw [hset_eq, hpre_g,
    (measurePreserving_torusRealMatAct_sl2 g⁻¹).measure_preimage hS_meas.nullMeasurableSet,
    ← measurePreserving_periodSpace2ToComplexProd.measure_preimage hS_meas.nullMeasurableSet,
    periodSpace2ToComplexProd.injective.preimage_image]

end TorusStratumQuotient

end Dynamics
end
