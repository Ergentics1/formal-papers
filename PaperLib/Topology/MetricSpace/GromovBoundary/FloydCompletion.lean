module

public import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric
public import PaperLib.Topology.MetricSpace.QuasiIsometry

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Floyd Completion, Floyd Boundary, and the Karlsson–Gromov Bridge

This module constructs the exponential Floyd completion (`Metric.FloydCompletion`) and Floyd
boundary (`Metric.FloydBoundary`) of a unit-geodesic metric space $(X, d)$, establishes the
Karlsson–Frink lower bound comparing `Metric.floydDist` against $\exp(-a (x \mid y)_o)$ in
$\delta$-hyperbolic unit-geodesic spaces, and proves that for decay parameters $a > 0$ satisfying
$a \delta \le \log 2$ on unit-geodesic Gromov hyperbolic spaces:
1. `Metric.FloydCompletion o a` is canonically homeomorphic to `Metric.GromovCompactification o`,
2. `Metric.FloydBoundary o a` is canonically homeomorphic to `Metric.GromovBoundary o`,
3. the induced Floyd metric `Metric.floydBoundaryDist o ha` on `Metric.GromovBoundary o` is a
   visual metric with explicit constants $\bigl(\tfrac{1}{4} e^{-a},
   \tfrac{1 + e^{-a}}{1 - e^{-a}} e^{2 a \delta}\bigr)$ (and $\bigl(e^{-a},
   \tfrac{1 + e^{-a}}{1 - e^{-a}}\bigr)$ when $\delta = 0$), and
4. when `[ProperSpace X]` also holds, both `FloydCompletion o a` and `FloydBoundary o a` are
   compact for every $a > 0$.

## Main declarations

- `Metric.IsUnitGeodesicSpace.isRoughlyGeodesicFromWith_one`,
  `Metric.IsUnitGeodesicSpace.instIsRoughlyGeodesicFrom`: unit-geodesic spaces are $1$-roughly
  star-geodesic from every basepoint.
- `Metric.FloydCompletion`, `Metric.toFloydCompletion`, `Metric.floydBoundarySet`,
  `Metric.FloydBoundary`, `Metric.totallyBounded_floydSpace`,
  `Metric.compactSpace_floydCompletion`, `Metric.compactSpace_floydBoundary`: Floyd completion,
  interior open embedding, closed boundary subtype, and compactness for $a > 0$.
- `Metric.max_dist_le_gromovProduct_add_one`,
  `Metric.quarter_exp_neg_le_floydDist_of_basepointHyperbolic`,
  `Metric.quarter_exp_neg_le_floydDist`, `Metric.exp_neg_le_floydDist_of_zero`: Karlsson–Frink and
  tree ($0$-hyperbolic) exponential Gromov-product lower bounds on `Metric.floydDist`.
- `Metric.IsGromovSeq.cauchySeq_floydSpace`,
  `Metric.cauchySeq_floydSpace_and_tendsto_dist_iff_isGromovSeq`,
  `Metric.tendsto_floydCompletion_eq_iff_gromovSeqEquiv`: sequential equivalence between
  unbounded Floyd-Cauchy sequences and Gromov-convergent sequences under $a \delta \le \log 2$.
- `Metric.gromovToFloydBoundary`, `Metric.gromovToFloydCompletion`,
  `Metric.floydCompletionHomeomorph`, `Metric.floydBoundaryHomeomorph`,
  `Metric.floydBoundaryDist`, `Metric.isVisualMetricWith_floydBoundaryDist`,
  `Metric.isVisualMetricWith_floydBoundaryDist_of_zero`,
  `Metric.isVisualMetric_floydBoundaryDist`: canonical maps, homeomorphisms, and visual metrics.
- `Metric.isGromovHyperbolicWith_zero_int`, `Metric.posInfFloydInt`, `Metric.negInfFloydInt`,
  `Metric.floydBoundaryIntHomeomorphBool`, `Metric.not_compactSpace_floydCompletion_int_of_nonpos`,
  `Metric.isEmpty_floydBoundary_of_boundedSpace`,
  `Metric.exists_metricSpace_bool_isEmpty_floydBoundary`: nontrivial $\mathbb{Z}$ two-point Floyd
  boundary witnesses and sharpness counterexamples.

## Source correspondence

- `\label{sec:floyd-completion-and-gromov-bridge}`: `Metric.FloydCompletion`,
  `Metric.toFloydCompletion`, `Metric.floydBoundarySet`, `Metric.FloydBoundary`,
  `Metric.totallyBounded_floydSpace`, `Metric.compactSpace_floydCompletion`,
  `Metric.compactSpace_floydBoundary`, `Metric.max_dist_le_gromovProduct_add_one`,
  `Metric.quarter_exp_neg_le_floydDist_of_basepointHyperbolic`,
  `Metric.quarter_exp_neg_le_floydDist`, `Metric.gromovToFloydBoundary`,
  `Metric.gromovToFloydCompletion`, `Metric.floydCompletionHomeomorph`,
  `Metric.floydBoundaryHomeomorph`, `Metric.floydBoundaryDist`,
  `Metric.isVisualMetricWith_floydBoundaryDist`, `Metric.isVisualMetric_floydBoundaryDist`.
- `\label{thm:floyd-gromov-homeomorph-and-visual}`:
  `Metric.quarter_exp_neg_le_floydDist_of_basepointHyperbolic`,
  `Metric.quarter_exp_neg_le_floydDist`, `Metric.exp_neg_le_floydDist_of_zero`,
  `Metric.cauchySeq_floydSpace_and_tendsto_dist_iff_isGromovSeq`,
  `Metric.tendsto_floydCompletion_eq_iff_gromovSeqEquiv`,
  `Metric.continuous_gromovToFloydCompletion`, `Metric.continuous_gromovToFloydBoundary`,
  `Metric.floydCompletionHomeomorph`, `Metric.floydBoundaryHomeomorph`,
  `Metric.isVisualMetricWith_floydBoundaryDist`,
  `Metric.isVisualMetricWith_floydBoundaryDist_of_zero`,
  `Metric.isVisualMetric_floydBoundaryDist`, `Metric.posInfFloydInt`, `Metric.negInfFloydInt`,
  `Metric.floydBoundaryIntHomeomorphBool`, `Metric.not_compactSpace_floydCompletion_int_of_nonpos`,
  `Metric.isEmpty_floydBoundary_of_boundedSpace`,
  `Metric.exists_metricSpace_bool_isEmpty_floydBoundary`.
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped ENNReal NNReal

namespace Metric

/-! ### Rough Star-Geodesicity of Unit-Geodesic Spaces -/

section RoughGeodesic

variable {X : Type*} [MetricSpace X] [IsUnitGeodesicSpace X]

/-- Every unit-geodesic metric space is $1$-roughly star-geodesic from any basepoint $o \in X$. -/
theorem IsUnitGeodesicSpace.isRoughlyGeodesicFromWith_one (o : X) :
    IsRoughlyGeodesicFromWith o 1 := by
  refine IsRoughlyGeodesicFromWith.of_between zero_le_one fun x r hr hrx ↦ ?_
  obtain ⟨k, γ, hk, hγ⟩ := IsUnitGeodesicSpace.exists_unitGeodesic o x
  let m : ℕ := ⌊r⌋₊
  have hm_le_r : (m : ℝ) ≤ r := Nat.floor_le hr
  have hr_lt_m1 : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
  have hm_le_k : m ≤ k := by exact_mod_cast hm_le_r.trans (hk ▸ hrx)
  have hd_start : dist o (γ m) = (m : ℝ) := hγ.dist_start_eq_of_geodesic hk hm_le_k
  have hd_end : dist (γ m) x = ((k - m : ℕ) : ℝ) := hγ.dist_end_eq_of_geodesic hk hm_le_k
  refine ⟨γ m, by linarith, by linarith, ?_⟩
  rw [hd_start, hd_end, hk]; exact_mod_cast Nat.add_sub_of_le hm_le_k

/-- Every unit-geodesic metric space satisfies `Metric.IsRoughlyGeodesicFrom` at every basepoint. -/
instance IsUnitGeodesicSpace.instIsRoughlyGeodesicFrom (o : X) : IsRoughlyGeodesicFrom o :=
  ⟨1, IsUnitGeodesicSpace.isRoughlyGeodesicFromWith_one o⟩

end RoughGeodesic

/-! ### Floyd Completion and Floyd Boundary -/

section FloydCompletionBasic

variable {X : Type*} [MetricSpace X] [IsUnitGeodesicSpace X]

/-- The exponential Floyd completion of $X$ centered at basepoint $o \in X$ with parameter
$a \in \mathbb{R}$, defined as the Cauchy metric completion of `Metric.FloydSpace o a`. -/
abbrev FloydCompletion (o : X) (a : ℝ) : Type _ := UniformSpace.Completion (FloydSpace o a)

/-- Canonical isometric inclusion of $X$ into `Metric.FloydCompletion o a`. -/
noncomputable def toFloydCompletion (o : X) (a : ℝ) (x : X) : FloydCompletion o a :=
  (FloydSpace.ofVal o a x : FloydCompletion o a)

/-- Equational unfolding of `Metric.toFloydCompletion`. -/
theorem toFloydCompletion_def (o : X) (a : ℝ) (x : X) :
    toFloydCompletion o a x = (FloydSpace.ofVal o a x : FloydCompletion o a) := rfl

@[simp, grind =] lemma coe_ofVal_eq_toFloydCompletion (o : X) (a : ℝ) (x : X) :
    (FloydSpace.ofVal o a x : FloydCompletion o a) = toFloydCompletion o a x := rfl

@[simp, grind =] lemma dist_toFloydCompletion (o : X) (a : ℝ) (x y : X) :
    dist (toFloydCompletion o a x) (toFloydCompletion o a y) = floydDist o a x y := by
  rw [toFloydCompletion_def, toFloydCompletion_def, UniformSpace.Completion.dist_eq,
    FloydSpace.dist_ofVal]

/-- `Metric.toFloydCompletion o a` is an isometry from `FloydSpace o a` into
`Metric.FloydCompletion o a`. -/
theorem isometry_toFloydCompletion_ofVal (o : X) (a : ℝ) :
    Isometry (fun p : FloydSpace o a ↦ toFloydCompletion o a p.val) :=
  Isometry.of_dist_eq fun p q ↦ dist_toFloydCompletion o a p.val q.val

/-- `Metric.toFloydCompletion o a` is injective for every $a \in \mathbb{R}$. -/
theorem toFloydCompletion_injective (o : X) (a : ℝ) :
    Function.Injective (toFloydCompletion o a) := fun x y h ↦
  eq_of_floydDist_eq_zero o a (dist_toFloydCompletion o a x y ▸ by simp [h])

@[simp, grind =] lemma toFloydCompletion_inj {o : X} {a : ℝ} {x y : X} :
    toFloydCompletion o a x = toFloydCompletion o a y ↔ x = y :=
  (toFloydCompletion_injective o a).eq_iff

/-- `Metric.toFloydCompletion o a` is continuous with respect to the metric topology of $X$. -/
theorem continuous_toFloydCompletion (o : X) (a : ℝ) : Continuous (toFloydCompletion o a) := by
  let _ : DiscreteTopology X := IsUnitGeodesicSpace.discreteTopology
  exact continuous_of_discreteTopology

private lemma range_toFloydCompletion_eq (o : X) (a : ℝ) :
    range (toFloydCompletion o a) = range ((↑) : FloydSpace o a → FloydCompletion o a) := by
  ext ζ; simp only [mem_range, toFloydCompletion_def]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨FloydSpace.ofVal o a x, hx⟩, fun ⟨p, hp⟩ ↦ ⟨p.val, hp⟩⟩

/-- The embedded image of $X$ is dense in `Metric.FloydCompletion o a`. -/
theorem denseRange_toFloydCompletion (o : X) (a : ℝ) : DenseRange (toFloydCompletion o a) := by
  rw [DenseRange, range_toFloydCompletion_eq]; exact UniformSpace.Completion.denseRange_coe

/-- Every embedded point `toFloydCompletion o a x` is isolated in `FloydCompletion o a`. -/
theorem ball_toFloydCompletion_eq_singleton (o : X) (a : ℝ) (x : X) :
    ball (toFloydCompletion o a x) (Real.exp (-|a| * (dist o x + 1))) =
      {toFloydCompletion o a x} :=
  FloydSpace.ball_coe_completion_eq_singleton o a (FloydSpace.ofVal o a x)

/-- The embedded image `range (toFloydCompletion o a)` is open in `FloydCompletion o a`. -/
theorem isOpen_range_toFloydCompletion (o : X) (a : ℝ) :
    IsOpen (range (toFloydCompletion o a)) := by
  rw [range_toFloydCompletion_eq]; exact FloydSpace.isOpen_range_coe_completion o a

/-- `Metric.toFloydCompletion o a` is an open embedding of $X$ into `FloydCompletion o a`. -/
theorem isOpenEmbedding_toFloydCompletion (o : X) (a : ℝ) :
    Topology.IsOpenEmbedding (toFloydCompletion o a) := by
  let _ : DiscreteTopology X := IsUnitGeodesicSpace.discreteTopology
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_toFloydCompletion o a) (toFloydCompletion_injective o a) fun U _ ↦ ?_
  rw [image_eq_iUnion]; refine isOpen_biUnion fun x _ ↦ ?_
  rw [← ball_toFloydCompletion_eq_singleton o a x]; exact isOpen_ball

/-- The Floyd boundary subset inside `Metric.FloydCompletion o a`, defined as the complement of
`range (toFloydCompletion o a)`. -/
noncomputable def floydBoundarySet (o : X) (a : ℝ) : Set (FloydCompletion o a) :=
  (range (toFloydCompletion o a))ᶜ

/-- Equational unfolding of `Metric.floydBoundarySet`. -/
theorem floydBoundarySet_def (o : X) (a : ℝ) :
    floydBoundarySet o a = (range (toFloydCompletion o a))ᶜ := rfl

@[simp, grind =] lemma mem_floydBoundarySet_iff {o : X} {a : ℝ} {ζ : FloydCompletion o a} :
    ζ ∈ floydBoundarySet o a ↔ ∀ x : X, toFloydCompletion o a x ≠ ζ := by simp [floydBoundarySet]

lemma toFloydCompletion_notMem_floydBoundarySet (o : X) (a : ℝ) (x : X) :
    toFloydCompletion o a x ∉ floydBoundarySet o a := by simp [floydBoundarySet]

/-- `Metric.floydBoundarySet o a` is closed in `Metric.FloydCompletion o a`. -/
theorem isClosed_floydBoundarySet (o : X) (a : ℝ) : IsClosed (floydBoundarySet o a) :=
  (isOpen_range_toFloydCompletion o a).isClosed_compl

/-- The Floyd boundary $\partial_F(X, o, a)$ as a subtype of `Metric.FloydCompletion o a`,
inheriting its canonical `MetricSpace` and `CompleteSpace` structures. -/
def FloydBoundary (o : X) (a : ℝ) : Type _ := floydBoundarySet o a

namespace FloydBoundary

/-- Canonical `CoeOut` from `Metric.FloydBoundary o a` to `Metric.FloydCompletion o a`. -/
instance instCoeFloydCompletion (o : X) (a : ℝ) :
    CoeOut (FloydBoundary o a) (FloydCompletion o a) := ⟨Subtype.val⟩

/-- Metric space structure on `Metric.FloydBoundary o a` induced as a subspace of
`Metric.FloydCompletion o a`. -/
noncomputable instance instMetricSpace (o : X) (a : ℝ) : MetricSpace (FloydBoundary o a) :=
  Subtype.metricSpace

/-- `FloydBoundary o a` is a complete metric space for every $a \in \mathbb{R}$. -/
instance instCompleteSpace (o : X) (a : ℝ) : CompleteSpace (FloydBoundary o a) :=
  (isClosed_floydBoundarySet o a).completeSpace_coe

/-- Extensionality for points of `Metric.FloydBoundary o a`. -/
@[ext] theorem ext {o : X} {a : ℝ} {ξ η : FloydBoundary o a}
    (h : (ξ : FloydCompletion o a) = η) : ξ = η := Subtype.ext h

@[simp, grind =] lemma dist_coe {o : X} {a : ℝ} (ξ η : FloydBoundary o a) :
    dist (ξ : FloydCompletion o a) (η : FloydCompletion o a) = dist ξ η := rfl

/-- Coerced boundary points lie in `floydBoundarySet o a`. -/
theorem coe_mem (o : X) (a : ℝ) (ξ : FloydBoundary o a) :
    (ξ : FloydCompletion o a) ∈ floydBoundarySet o a := ξ.2

@[simp] lemma toFloydCompletion_ne_coe (o : X) (a : ℝ) (x : X) (ξ : FloydBoundary o a) :
    toFloydCompletion o a x ≠ (ξ : FloydCompletion o a) := mem_floydBoundarySet_iff.mp ξ.2 x

@[simp] lemma coe_ne_toFloydCompletion (o : X) (a : ℝ) (ξ : FloydBoundary o a) (x : X) :
    (ξ : FloydCompletion o a) ≠ toFloydCompletion o a x := (toFloydCompletion_ne_coe o a x ξ).symm

/-- The inclusion `(↑) : FloydBoundary o a → FloydCompletion o a` is a closed embedding. -/
theorem isClosedEmbedding_coe (o : X) (a : ℝ) :
    Topology.IsClosedEmbedding ((↑) : FloydBoundary o a → FloydCompletion o a) :=
  (isClosed_floydBoundarySet o a).isClosedEmbedding_subtypeVal

end FloydBoundary

/-- Every point of `FloydCompletion o a` is either an interior point or a boundary point. -/
theorem eq_toFloydCompletion_or_eq_coe {o : X} {a : ℝ} (ζ : FloydCompletion o a) :
    (∃ x : X, ζ = toFloydCompletion o a x) ∨ (∃ ξ : FloydBoundary o a, ζ = ξ) := by
  by_cases h : ζ ∈ range (toFloydCompletion o a)
  · obtain ⟨x, hx⟩ := h; exact Or.inl ⟨x, hx.symm⟩
  · exact Or.inr ⟨⟨ζ, h⟩, rfl⟩

/-- Every point of `FloydCompletion o a` is the limit of an approximating sequence from $X$. -/
theorem exists_seq_tendsto_toFloydCompletion {o : X} {a : ℝ} (ζ : FloydCompletion o a) :
    ∃ u : ℕ → X, Tendsto (fun n ↦ toFloydCompletion o a (u n)) atTop (𝓝 ζ) := by
  have hex : ∀ n : ℕ, ∃ y : X, dist ζ (toFloydCompletion o a y) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ Metric.denseRange_iff.mp (denseRange_toFloydCompletion o a) ζ _
      (div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
  refine ⟨fun n ↦ Classical.choose (hex n), Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm]; refine (Classical.choose_spec (hex n)).trans ?_
  rw [div_lt_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)]
  nlinarith [(div_lt_iff₀ hε).mp hN, Nat.cast_le (α := ℝ).mpr hn]

/-- Sequential characterization of `floydBoundarySet o a`: a sequence `u : ℕ → X` converging to
`ζ : FloydCompletion o a` lands in `floydBoundarySet o a` iff `dist o (u n) → +∞`. -/
theorem mem_floydBoundarySet_iff_tendsto_dist_atTop {o : X} {a : ℝ} {u : ℕ → X}
    {ζ : FloydCompletion o a}
    (hu : Tendsto (fun n ↦ toFloydCompletion o a (u n)) atTop (𝓝 ζ)) :
    ζ ∈ floydBoundarySet o a ↔ Tendsto (fun n ↦ dist o (u n)) atTop atTop := by
  refine ⟨fun hζ ↦ FloydSpace.tendsto_dist_atTop_of_tendsto_completion o a
    (fun ⟨p, hp⟩ ↦ mem_floydBoundarySet_iff.mp hζ p.val hp) hu, fun hdist ↦ ?_⟩
  rw [mem_floydBoundarySet_iff]; rintro x rfl
  have hev := hu (ball_mem_nhds _ (Real.exp_pos (-|a| * (dist o x + 1))))
  rw [ball_toFloydCompletion_eq_singleton] at hev
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp hdist) (dist o x + 1)
  have heq := toFloydCompletion_inj.mp (mem_singleton_iff.mp (hN₁ _ (le_max_left N₁ N₂)))
  have hge := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
  rw [heq] at hge; linarith

/-- For $a > 0$, `Metric.FloydCompletion o a` is a bounded metric space. -/
theorem boundedSpace_floydCompletion (o : X) {a : ℝ} (ha : 0 < a) :
    BoundedSpace (FloydCompletion o a) := by
  refine boundedSpace_iff.mpr ⟨2 * Real.exp (-a) / (1 - Real.exp (-a)), fun ζ η ↦ ?_⟩
  refine UniformSpace.Completion.induction_on₂ ζ η
    (isClosed_le (UniformSpace.Completion.continuous_dist continuous_fst continuous_snd)
      continuous_const) fun p q ↦ ?_
  rw [UniformSpace.Completion.dist_eq, FloydSpace.dist_floydSpace]
  exact floydDist_le_sharp_const o ha p.val q.val

/-- For $a > 0$, `Metric.FloydBoundary o a` is a bounded metric space. -/
theorem boundedSpace_floydBoundary (o : X) {a : ℝ} (ha : 0 < a) :
    BoundedSpace (FloydBoundary o a) := by
  obtain ⟨C, hC⟩ := boundedSpace_iff.mp (boundedSpace_floydCompletion o ha)
  exact boundedSpace_iff.mpr ⟨C, fun ξ η ↦ hC ξ η⟩

end FloydCompletionBasic

/-! ### Total Boundedness and Compactness of the Floyd Completion -/

section FloydCompactness

variable {X : Type*} [MetricSpace X] [ProperSpace X] [IsUnitGeodesicSpace X]

/-- In a proper unit-geodesic metric space, every closed ball is finite. -/
lemma finite_closedBall_of_isUnitGeodesicSpace (x : X) (r : ℝ) : (closedBall x r).Finite := by
  let _ : DiscreteTopology X := IsUnitGeodesicSpace.discreteTopology
  exact (isCompact_closedBall x r).finite_of_discrete

/-- For $a > 0$ and `[ProperSpace X] [IsUnitGeodesicSpace X]`, `Metric.FloydSpace o a` is totally
bounded via radial geodesic truncations onto finite closed balls around $o$. -/
theorem totallyBounded_floydSpace (o : X) {a : ℝ} (ha : 0 < a) :
    TotallyBounded (univ : Set (FloydSpace o a)) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  let C : ℝ := (1 + Real.exp (-a)) / (1 - Real.exp (-a))
  have hC : 0 < C := div_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  obtain ⟨R, hR⟩ := exists_nat_gt (max 0 (-Real.log (ε / C) / a))
  refine ⟨FloydSpace.ofVal o a '' closedBall o (R : ℝ),
    (finite_closedBall_of_isUnitGeodesicSpace o (R : ℝ)).image _, fun p _ ↦ ?_⟩
  simp only [mem_iUnion, mem_ball]
  by_cases hp : dist o p.val ≤ (R : ℝ)
  · exact ⟨FloydSpace.ofVal o a p.val,
      ⟨p.val, by simpa only [mem_closedBall, dist_comm] using hp, rfl⟩, by simp [hε]⟩
  · push Not at hp
    obtain ⟨k, γ, hk, hγ⟩ := IsUnitGeodesicSpace.exists_unitGeodesic o p.val
    have hRk : R ≤ k := by exact_mod_cast hp.le.trans_eq hk
    have hd_start : dist o (γ R) = (R : ℝ) := hγ.dist_start_eq_of_geodesic hk hRk
    have hd_end : dist (γ R) p.val = ((k - R : ℕ) : ℝ) := hγ.dist_end_eq_of_geodesic hk hRk
    have hgp : gromovProduct o p.val (γ R) = (R : ℝ) := by
      rw [gromovProduct_eq, hk, hd_start, dist_comm p.val (γ R), hd_end]
      linarith [Nat.cast_sub (R := ℝ) hRk]
    refine ⟨FloydSpace.ofVal o a (γ R),
      ⟨γ R, by simp only [mem_closedBall, dist_comm _ o, hd_start, le_rfl], rfl⟩, ?_⟩
    rw [FloydSpace.dist_floydSpace, FloydSpace.val_ofVal]
    have hm := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hR) ha
    rw [mul_div_cancel₀ _ ha.ne'] at hm
    have hexp_lt : Real.exp (-a * (R : ℝ)) < ε / C :=
      (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (div_pos hε hC))
    exact (floydDist_le_sharp_exp_gromovProduct o ha p.val (γ R)).trans_lt <| by
      rw [hgp]; exact (mul_lt_mul_of_pos_left hexp_lt hC).trans_eq (mul_div_cancel₀ _ hC.ne')

/-- Compactness of `Metric.FloydCompletion o a` when $X$ is proper and unit-geodesic and $a > 0$. -/
theorem compactSpace_floydCompletion (o : X) {a : ℝ} (ha : 0 < a) :
    CompactSpace (FloydCompletion o a) := by
  refine ⟨isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isComplete_univ⟩⟩
  have hsub : (univ : Set (FloydCompletion o a)) ⊆
      closure (range ((↑) : FloydSpace o a → FloydCompletion o a)) := by
    rw [UniformSpace.Completion.denseRange_coe.closure_eq]
  refine TotallyBounded.subset hsub (TotallyBounded.closure ?_)
  rw [← image_univ]
  exact (totallyBounded_floydSpace o ha).image
    (UniformSpace.Completion.uniformContinuous_coe (FloydSpace o a))

/-- Compactness of `Metric.FloydBoundary o a` when $X$ is proper and unit-geodesic and $a > 0$. -/
theorem compactSpace_floydBoundary (o : X) {a : ℝ} (ha : 0 < a) :
    CompactSpace (FloydBoundary o a) := by
  let _ : CompactSpace (FloydCompletion o a) := compactSpace_floydCompletion o ha
  exact isCompact_iff_compactSpace.mp (isClosed_floydBoundarySet o a).isCompact

end FloydCompactness

/-! ### Karlsson–Frink Exponential Gromov-Product Lower Bound -/

section KarlssonLowerBound

section UnitStepInequality

variable {X : Type*} [PseudoMetricSpace X]

/-- Along any unit edge $\mathrm{dist}(x, y) = 1$,
$\max(\mathrm{dist}(o, x), \mathrm{dist}(o, y)) \le (x \mid y)_o + 1$. -/
theorem max_dist_le_gromovProduct_add_one (o : X) {x y : X} (hxy : dist x y = 1) :
    max (dist o x) (dist o y) ≤ gromovProduct o x y + 1 := by
  rw [gromovProduct_eq, hxy]
  exact max_le (by linarith [dist_triangle o y x, dist_comm y x])
    (by linarith [dist_triangle o x y])

/-- Along any unit-step path $\gamma$ of length $k$ and for $a \ge 0$, `Metric.floydPathLength`
dominates $e^{-a}$ times the `Metric.chainLength` of the interior exponential Gromov premetric. -/
theorem exp_neg_mul_chainLength_le_floydPathLength [DecidableEq X] (o : X) {a : ℝ} (ha : 0 ≤ a)
    {x y : X} {k : ℕ} {γ : ℕ → X} (hγ : IsUnitStepPath x y k γ) :
    Real.exp (-a) * chainLength
      (fun u v : X ↦ if u = v then 0 else Real.exp (-a * gromovProduct o u v)) k γ ≤
      floydPathLength o a k γ := by
  rw [chainLength_def, floydPathLength_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hstep : dist (γ i) (γ (i + 1)) = 1 := hγ.2.2 i (Finset.mem_range.mp hi)
  have hne : γ i ≠ γ (i + 1) := fun heq ↦ by simp [heq] at hstep
  simp only [hne, ↓reduceIte, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [max_dist_le_gromovProduct_add_one o hstep])

end UnitStepInequality

section HyperbolicLowerBound

variable {X : Type*} [MetricSpace X] [IsUnitGeodesicSpace X]

/-- **Karlsson–Frink lower bound (single-basepoint $\delta$-hyperbolic form)**: in a unit-geodesic
metric space that is $\delta$-hyperbolic at $o \in X$, for every $a \ge 0$ with
$a \delta \le \log 2$ and all distinct $x \neq y$ in $X$,
$\frac{1}{4} e^{-a} e^{-a (x \mid y)_o} \le \mathrm{floydDist}\,o\,a\,x\,y$. -/
theorem quarter_exp_neg_le_floydDist_of_basepointHyperbolic {o : X} {δ : ℝ}
    (hδ : IsBasepointHyperbolic o δ) {a : ℝ} (ha : 0 ≤ a) (haδ : a * δ ≤ Real.log 2)
    {x y : X} (hne : x ≠ y) :
    (1 / 4 : ℝ) * Real.exp (-a) * Real.exp (-a * gromovProduct o x y) ≤ floydDist o a x y := by
  classical
  let ρ : X → X → ℝ := fun u v ↦ if u = v then 0 else Real.exp (-a * gromovProduct o u v)
  have hρ_nonneg : ∀ u v, 0 ≤ ρ u v := fun u v ↦ by
    dsimp only [ρ]; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
  have hρ_self : ∀ u, ρ u u = 0 := fun u ↦ by simp [ρ]
  have hexp_δ : Real.exp (a * δ) ≤ 2 :=
    (Real.exp_le_exp.mpr haδ).trans_eq (Real.exp_log zero_lt_two)
  have hρ_quasi : ∀ u v w, ρ u w ≤ 2 * max (ρ u v) (ρ v w) := fun u v w ↦ by
    by_cases huw : u = w
    · subst huw; rw [hρ_self]; exact mul_nonneg zero_le_two (le_max_of_le_left (hρ_nonneg u v))
    · by_cases huv : u = v
      · subst huv; exact le_trans (by linarith [hρ_nonneg u w])
          (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
      · by_cases hvw : v = w
        · subst hvw; exact le_trans (by linarith [hρ_nonneg u v])
            (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
        · have hgp := hδ.le_gromovProduct u v w
          have hexp_step : Real.exp (-a * gromovProduct o u w) ≤
              Real.exp (a * δ) * Real.exp (-a * min (gromovProduct o u v) (gromovProduct o v w)) :=
            by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          have hmin_max : Real.exp (-a * min (gromovProduct o u v) (gromovProduct o v w)) =
              max (ρ u v) (ρ v w) := by
            simp only [ρ, huv, hvw, ↓reduceIte]
            rcases le_total (gromovProduct o u v) (gromovProduct o v w) with hle | hle
            · rw [min_eq_left hle, max_eq_left (Real.exp_le_exp.mpr (by nlinarith))]
            · rw [min_eq_right hle, max_eq_right (Real.exp_le_exp.mpr (by nlinarith))]
          rw [show ρ u w = Real.exp (-a * gromovProduct o u w) by simp [ρ, huw]]
          refine hexp_step.trans ?_
          rw [hmin_max]; exact mul_le_mul_of_nonneg_right hexp_δ (le_max_of_le_left (hρ_nonneg u v))
  refine le_csInf (nonempty_floydPathSet o a x y) ?_
  rintro _ ⟨k, γ, hγ, rfl⟩
  have hfrink := quarter_mul_le_chainLength hρ_nonneg hρ_self hρ_quasi k γ
  rw [hγ.1, hγ.2.1, show ρ x y = Real.exp (-a * gromovProduct o x y) by simp [ρ, hne]] at hfrink
  calc (1 / 4 : ℝ) * Real.exp (-a) * Real.exp (-a * gromovProduct o x y)
      = Real.exp (-a) * ((1 / 4 : ℝ) * Real.exp (-a * gromovProduct o x y)) := by ring
    _ ≤ Real.exp (-a) * chainLength ρ k γ := mul_le_mul_of_nonneg_left hfrink (Real.exp_pos _).le
    _ ≤ floydPathLength o a k γ := exp_neg_mul_chainLength_le_floydPathLength o ha hγ

/-- **Karlsson–Frink lower bound (global $\delta$-hyperbolic form)**: in a $\delta$-hyperbolic
unit-geodesic metric space, for every $a \ge 0$ with $a \delta \le \log 2$ and all distinct
$x \neq y$, $\frac{1}{4} e^{-a} e^{-a (x \mid y)_o} \le \mathrm{floydDist}\,o\,a\,x\,y$. -/
theorem quarter_exp_neg_le_floydDist {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) (o : X)
    {a : ℝ} (ha : 0 ≤ a) (haδ : a * δ ≤ Real.log 2) {x y : X} (hne : x ≠ y) :
    (1 / 4 : ℝ) * Real.exp (-a) * Real.exp (-a * gromovProduct o x y) ≤ floydDist o a x y :=
  quarter_exp_neg_le_floydDist_of_basepointHyperbolic (hδ.isBasepointHyperbolic o) ha haδ hne

/-- Sharp ultrametric lower bound when $\delta = 0$ (trees and $\mathbb{Z}$): for $a \ge 0$ and
$x \neq y$, $e^{-a} e^{-a (x \mid y)_o} \le \mathrm{floydDist}\,o\,a\,x\,y$ without the Frink factor
$1/4$. -/
theorem exp_neg_le_floydDist_of_zero (h0 : IsGromovHyperbolicWith 0 X) (o : X)
    {a : ℝ} (ha : 0 ≤ a) {x y : X} (hne : x ≠ y) :
    Real.exp (-a) * Real.exp (-a * gromovProduct o x y) ≤ floydDist o a x y := by
  classical
  let ρ : X → X → ℝ := fun u v ↦ if u = v then 0 else Real.exp (-a * gromovProduct o u v)
  have hρ_nonneg : ∀ u v, 0 ≤ ρ u v := fun u v ↦ by
    dsimp only [ρ]; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
  have hρ_self : ∀ u, ρ u u = 0 := fun u ↦ by simp [ρ]
  have hρ_ultra : ∀ u v w, ρ u w ≤ max (ρ u v) (ρ v w) := fun u v w ↦ by
    by_cases huw : u = w
    · subst huw; rw [hρ_self]; exact le_max_of_le_left (hρ_nonneg u v)
    · by_cases huv : u = v
      · subst huv; exact le_max_right _ _
      · by_cases hvw : v = w
        · subst hvw; exact le_max_left _ _
        · have hgp : min (gromovProduct o u v) (gromovProduct o v w) ≤ gromovProduct o u w := by
            simpa using h0.le_gromovProduct o u v w
          simp only [ρ, huw, huv, hvw, ↓reduceIte]
          rcases le_total (gromovProduct o u v) (gromovProduct o v w) with hle | hle
          · rw [min_eq_left hle] at hgp
            exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_left _ _)
          · rw [min_eq_right hle] at hgp
            exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
  refine le_csInf (nonempty_floydPathSet o a x y) ?_
  rintro _ ⟨k, γ, hγ, rfl⟩
  have hult := le_chainLength_of_ultrametric hρ_nonneg hρ_self hρ_ultra k γ
  rw [hγ.1, hγ.2.1, show ρ x y = Real.exp (-a * gromovProduct o x y) by simp [ρ, hne]] at hult
  exact (mul_le_mul_of_nonneg_left hult (Real.exp_pos _).le).trans
    (exp_neg_mul_chainLength_le_floydPathLength o ha hγ)

end HyperbolicLowerBound

end KarlssonLowerBound

/-! ### Sequential Equivalence Between Floyd Completion and Gromov Compactification -/

section SequentialEquivalence

variable {X : Type*} [MetricSpace X] [IsUnitGeodesicSpace X]

private lemma floydDist_lt_of_gromovProduct_ge (o : X) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : X, M ≤ gromovProduct o x y → floydDist o a x y < ε := by
  let C : ℝ := (1 + Real.exp (-a)) / (1 - Real.exp (-a))
  have hC : 0 < C := div_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  let M : ℝ := max 0 (-Real.log (ε / C) / a) + 1
  have hm := mul_lt_mul_of_pos_left
    (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _) : -Real.log (ε / C) / a < M) ha
  rw [mul_div_cancel₀ _ ha.ne'] at hm
  have hexp_M : Real.exp (-a * M) < ε / C :=
    (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (div_pos hε hC))
  refine ⟨M, by positivity, fun x y hgp ↦ ?_⟩
  exact (floydDist_le_sharp_exp_gromovProduct o ha x y).trans_lt <|
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le).trans_lt <|
      (mul_lt_mul_of_pos_left hexp_M hC).trans_eq (mul_div_cancel₀ _ hC.ne')

private lemma eq_of_gromovSeqEquiv_tendsto_floydCompletion {o : X} {a : ℝ} (ha : 0 < a)
    {u v : ℕ → X} {ζ η : FloydCompletion o a} (huv : GromovSeqEquiv o u v)
    (hu : Tendsto (fun n ↦ toFloydCompletion o a (u n)) atTop (𝓝 ζ))
    (hv : Tendsto (fun n ↦ toFloydCompletion o a (v n)) atTop (𝓝 η)) : ζ = η := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨M, _, hM⟩ := floydDist_lt_of_gromovProduct_ge o ha (by linarith : 0 < ε / 3)
  obtain ⟨N₁, hN₁⟩ := huv M
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu (ε / 3) (by linarith))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hv (ε / 3) (by linarith))
  let N := max (max N₁ N₂) N₃
  have hmid : dist (toFloydCompletion o a (u N)) (toFloydCompletion o a (v N)) < ε / 3 := by
    rw [dist_toFloydCompletion]
    exact hM _ _ (hN₁ N ((le_max_left N₁ N₂).trans (le_max_left _ _))
      N ((le_max_left N₁ N₂).trans (le_max_left _ _)))
  have h1 : dist ζ (toFloydCompletion o a (u N)) < ε / 3 := by
    rw [dist_comm]; exact hN₂ N ((le_max_right N₁ N₂).trans (le_max_left _ _))
  have h2 : dist (toFloydCompletion o a (v N)) η < ε / 3 := hN₃ N (le_max_right _ _)
  linarith [dist_triangle4 ζ (toFloydCompletion o a (u N)) (toFloydCompletion o a (v N)) η]

/-- Every Gromov-convergent sequence in a unit-geodesic space (without hyperbolicity) is a Cauchy
sequence in `Metric.FloydSpace o a` for all $a > 0$. -/
theorem IsGromovSeq.cauchySeq_floydSpace {o : X} {a : ℝ} (ha : 0 < a) {u : ℕ → X}
    (hu : IsGromovSeq o u) : CauchySeq (fun n ↦ FloydSpace.ofVal o a (u n)) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨M, _, hM⟩ := floydDist_lt_of_gromovProduct_ge o ha hε
  obtain ⟨N, hN⟩ := hu M
  exact ⟨N, fun m hm n hn ↦ FloydSpace.dist_ofVal o a (u m) (u n) ▸ hM _ _ (hN m hm n hn)⟩

/-- Every Gromov-convergent sequence $u : \mathbb{N} \to X$ converges in `FloydCompletion o a`
for $a > 0$ to a point of `floydBoundarySet o a`. -/
theorem IsGromovSeq.exists_tendsto_floydCompletion {o : X} {a : ℝ} (ha : 0 < a) {u : ℕ → X}
    (hu : IsGromovSeq o u) :
    ∃ ζ ∈ floydBoundarySet o a,
      Tendsto (fun n ↦ toFloydCompletion o a (u n)) atTop (𝓝 ζ) := by
  obtain ⟨ζ, hζ⟩ := cauchySeq_tendsto_of_complete <|
    (UniformSpace.Completion.uniformContinuous_coe (FloydSpace o a)).comp_cauchySeq
      (hu.cauchySeq_floydSpace ha)
  exact ⟨ζ, (mem_floydBoundarySet_iff_tendsto_dist_atTop hζ).mpr hu.tendsto_dist_atTop, hζ⟩

/-- Canonical limit point in `FloydBoundary o a` of a Gromov-convergent sequence $u$ for $a > 0$. -/
noncomputable def floydLimitOfGromovSeq {o : X} {a : ℝ} (ha : 0 < a) {u : ℕ → X}
    (hu : IsGromovSeq o u) : FloydBoundary o a :=
  ⟨Classical.choose (hu.exists_tendsto_floydCompletion ha),
    (Classical.choose_spec (hu.exists_tendsto_floydCompletion ha)).1⟩

/-- Every Gromov-convergent sequence converges in `FloydCompletion o a` to
`floydLimitOfGromovSeq ha hu`. -/
theorem tendsto_toFloydCompletion_floydLimitOfGromovSeq {o : X} {a : ℝ} (ha : 0 < a) {u : ℕ → X}
    (hu : IsGromovSeq o u) :
    Tendsto (fun n ↦ toFloydCompletion o a (u n)) atTop
      (𝓝 (floydLimitOfGromovSeq ha hu : FloydCompletion o a)) :=
  (Classical.choose_spec (hu.exists_tendsto_floydCompletion ha)).2

/-- `Metric.floydLimitOfGromovSeq` respects `Metric.GromovSeqEquiv` for every $a > 0$. -/
theorem floydLimitOfGromovSeq_congr {o : X} {a : ℝ} (ha : 0 < a) {u v : ℕ → X}
    (hu : IsGromovSeq o u) (hv : IsGromovSeq o v) (huv : GromovSeqEquiv o u v) :
    floydLimitOfGromovSeq ha hu = floydLimitOfGromovSeq ha hv :=
  FloydBoundary.ext <| eq_of_gromovSeqEquiv_tendsto_floydCompletion ha huv
    (tendsto_toFloydCompletion_floydLimitOfGromovSeq ha hu)
    (tendsto_toFloydCompletion_floydLimitOfGromovSeq ha hv)

/-- Conversely, in a $\delta$-hyperbolic unit-geodesic space with $0 < a$ and $a \delta \le \log 2$,
any sequence $u : \mathbb{N} \to X$ escaping to infinity ($\mathrm{dist}(o, u_n) \to \infty$) that
is Cauchy in `FloydSpace o a` is Gromov-convergent (`IsGromovSeq o u`). -/
theorem isGromovSeq_of_cauchySeq_floydSpace {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) {u : ℕ → X}
    (hdist : Tendsto (fun n ↦ dist o (u n)) atTop atTop)
    (hcauchy : CauchySeq (fun n ↦ FloydSpace.ofVal o a (u n))) :
    IsGromovSeq o u := fun M ↦ by
  let c₁ : ℝ := (1 / 4 : ℝ) * Real.exp (-a)
  have hc₁ : 0 < c₁ := mul_pos (by norm_num) (Real.exp_pos _)
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hcauchy (c₁ * Real.exp (-a * M))
    (mul_pos hc₁ (Real.exp_pos _))
  obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp hdist) M
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  by_cases heq : u m = u n
  · rw [heq, gromovProduct_self]; exact hN₂ n ((le_max_right _ _).trans hn)
  · have hlt : floydDist o a (u m) (u n) < c₁ * Real.exp (-a * M) := by
      simpa only [FloydSpace.dist_ofVal] using
        hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    have hexp_lt := lt_of_mul_lt_mul_left
      ((quarter_exp_neg_le_floydDist hδ o ha.le haδ heq).trans_lt hlt) hc₁.le
    nlinarith [Real.exp_lt_exp.mp hexp_lt]

/-- Characterization of unbounded Floyd-Cauchy sequences: under $0 < a$ and $a \delta \le \log 2$,
`u` is Cauchy in `FloydSpace o a` and escapes to infinity iff `IsGromovSeq o u`. -/
theorem cauchySeq_floydSpace_and_tendsto_dist_iff_isGromovSeq {δ : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) {o : X} {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2)
    {u : ℕ → X} :
    (CauchySeq (fun n ↦ FloydSpace.ofVal o a (u n)) ∧
      Tendsto (fun n ↦ dist o (u n)) atTop atTop) ↔ IsGromovSeq o u :=
  ⟨fun ⟨hc, hd⟩ ↦ isGromovSeq_of_cauchySeq_floydSpace hδ ha haδ hd hc,
    fun hu ↦ ⟨hu.cauchySeq_floydSpace ha, hu.tendsto_dist_atTop⟩⟩

/-- Two sequences escaping to infinity in a $\delta$-hyperbolic unit-geodesic space ($0 < a$,
$a \delta \le \log 2$) that converge to $\zeta, \eta \in \mathrm{FloydCompletion}\,o\,a$ have equal
limits $\zeta = \eta$ if and only if they are `GromovSeqEquiv`. -/
theorem tendsto_floydCompletion_eq_iff_gromovSeqEquiv {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) {u v : ℕ → X}
    {ζ η : FloydCompletion o a}
    (hdist : Tendsto (fun n ↦ dist o (u n)) atTop atTop)
    (hu : Tendsto (fun n ↦ toFloydCompletion o a (u n)) atTop (𝓝 ζ))
    (hv : Tendsto (fun n ↦ toFloydCompletion o a (v n)) atTop (𝓝 η)) :
    ζ = η ↔ GromovSeqEquiv o u v := by
  refine ⟨fun hEq M ↦ ?_, fun huv ↦ eq_of_gromovSeqEquiv_tendsto_floydCompletion ha huv hu hv⟩
  subst hEq
  let c₁ : ℝ := (1 / 4 : ℝ) * Real.exp (-a)
  have hc₁ : 0 < c₁ := mul_pos (by norm_num) (Real.exp_pos _)
  let ε : ℝ := c₁ * Real.exp (-a * M)
  have hε : 0 < ε := mul_pos hc₁ (Real.exp_pos _)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hv (ε / 2) (half_pos hε))
  obtain ⟨N₃, hN₃⟩ := (tendsto_atTop_atTop.mp hdist) M
  refine ⟨max (max N₁ N₂) N₃, fun m hm n hn ↦ ?_⟩
  by_cases heq : u m = v n
  · rw [← heq, gromovProduct_self]; exact hN₃ m ((le_max_right _ _).trans hm)
  · have hm' := hN₁ m (((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hm)
    have hn' := hN₂ n (((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hn)
    have hd_lt : floydDist o a (u m) (v n) < ε := by
      rw [← dist_toFloydCompletion]
      linarith [dist_triangle_right (toFloydCompletion o a (u m)) (toFloydCompletion o a (v n)) ζ]
    have hexp_lt := lt_of_mul_lt_mul_left
      ((quarter_exp_neg_le_floydDist hδ o ha.le haδ heq).trans_lt hd_lt) hc₁.le
    nlinarith [Real.exp_lt_exp.mp hexp_lt]

end SequentialEquivalence

/-! ### Homeomorphisms and Visual Metric Theorem -/

section GromovRepHelpers

variable {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X]

private lemma exists_isRep {o : X} (z : GromovCompactification o) :
    ∃ u : ℕ → X, GromovCompactification.IsRep o z u := by
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · exact ⟨fun _ ↦ x, (GromovCompactification.isRep_inl_iff x _).mpr rfl⟩
  · obtain ⟨u, hu, hξ⟩ := ξ.exists_rep
    exact ⟨u, (GromovCompactification.isRep_inr_iff ξ u).mpr ⟨hu, hξ⟩⟩

private lemma exists_eventually_ne_of_isRep_ne {o : X} {z w : GromovCompactification o}
    (hne : z ≠ w) {u v : ℕ → X}
    (hu : GromovCompactification.IsRep o z u) (hv : GromovCompactification.IsRep o w v) :
    (∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, u m ≠ v n) ∨
      (IsGromovSeq o u ∧ seqPairLiminf o u v ≠ ⊤) := by
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩ <;>
  rcases w.eq_inl_or_eq_inr with ⟨y, rfl⟩ | ⟨η, rfl⟩
  · rw [GromovCompactification.isRep_inl_iff] at hu hv; subst hu; subst hv
    exact Or.inl ⟨0, fun _ _ _ _ heq ↦ hne (congrArg _ heq)⟩
  · rw [GromovCompactification.isRep_inl_iff] at hu; subst hu
    obtain ⟨hv_s, _⟩ := (GromovCompactification.isRep_inr_iff η v).mp hv
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hv_s.tendsto_dist_atTop) (dist o x + 1)
    exact Or.inl ⟨N, fun _ _ n hn heq ↦ by have := hN n hn; rw [← heq] at this; linarith⟩
  · rw [GromovCompactification.isRep_inl_iff] at hv; subst hv
    obtain ⟨hu_s, _⟩ := (GromovCompactification.isRep_inr_iff ξ u).mp hu
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hu_s.tendsto_dist_atTop) (dist o y + 1)
    exact Or.inl ⟨N, fun m hm _ _ heq ↦ by have := hN m hm; rw [heq] at this; linarith⟩
  · obtain ⟨hu_s, rfl⟩ := (GromovCompactification.isRep_inr_iff ξ u).mp hu
    obtain ⟨hv_s, rfl⟩ := (GromovCompactification.isRep_inr_iff η v).mp hv
    exact Or.inr ⟨hu_s, fun htop ↦ hne (congrArg _
      ((GromovBoundary.mk_eq_mk_iff hu_s hv_s).mpr (seqPairLiminf_eq_top_iff.mp htop)))⟩

private lemma seqPairLiminf_ne_top_of_isRep_ne {o : X} {z w : GromovCompactification o}
    (hne : z ≠ w) {u v : ℕ → X}
    (hu : GromovCompactification.IsRep o z u) (hv : GromovCompactification.IsRep o w v) :
    seqPairLiminf o u v ≠ ⊤ := fun htop ↦ by
  have huv := seqPairLiminf_eq_top_iff.mp htop
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · rw [GromovCompactification.isRep_inl_iff] at hu; subst hu
    obtain ⟨K, hK⟩ := huv (dist o x + 1)
    linarith [hK K le_rfl K le_rfl, gromovProduct_le_dist_left o x (v K)]
  · rcases w.eq_inl_or_eq_inr with ⟨y, rfl⟩ | ⟨η, rfl⟩
    · rw [GromovCompactification.isRep_inl_iff] at hv; subst hv
      obtain ⟨K, hK⟩ := huv (dist o y + 1)
      linarith [hK K le_rfl K le_rfl, gromovProduct_le_dist_right o (u K) y]
    · obtain ⟨hu_s, rfl⟩ := (GromovCompactification.isRep_inr_iff ξ u).mp hu
      obtain ⟨hv_s, rfl⟩ := (GromovCompactification.isRep_inr_iff η v).mp hv
      exact hne (congrArg _ ((GromovBoundary.mk_eq_mk_iff hu_s hv_s).mpr huv))

private lemma extGromovProduct_le_seqPairLiminf_add {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {z w : GromovCompactification o} {u v : ℕ → X}
    (hu : GromovCompactification.IsRep o z u) (hv : GromovCompactification.IsRep o w v) :
    extGromovProduct o z w ≤ seqPairLiminf o u v + ENNReal.ofReal (2 * δ) := by
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩ <;>
  rcases w.eq_inl_or_eq_inr with ⟨y, rfl⟩ | ⟨η, rfl⟩
  · rw [GromovCompactification.isRep_inl_iff] at hu hv; subst hu; subst hv
    rw [extGromovProduct_inl_inl, seqPairLiminf_const_const]; exact le_self_add
  · rw [GromovCompactification.isRep_inl_iff] at hu; subst hu
    obtain ⟨hv_s, rfl⟩ := (GromovCompactification.isRep_inr_iff η v).mp hv
    exact (extGromovProduct_inl_inr_le_seqPairLiminf_add hδ x hv_s).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith [hδ.nonneg])))
  · rw [GromovCompactification.isRep_inl_iff] at hv; subst hv
    obtain ⟨hu_s, rfl⟩ := (GromovCompactification.isRep_inr_iff ξ u).mp hu
    rw [extGromovProduct_comm, seqPairLiminf_comm]
    exact (extGromovProduct_inl_inr_le_seqPairLiminf_add hδ y hu_s).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith [hδ.nonneg])))
  · obtain ⟨hu_s, rfl⟩ := (GromovCompactification.isRep_inr_iff ξ u).mp hu
    obtain ⟨hv_s, rfl⟩ := (GromovCompactification.isRep_inr_iff η v).mp hv
    rw [extGromovProduct_inr_inr]; exact boundaryGromovProduct_le_seqPairLiminf_add hδ hu_s hv_s

end GromovRepHelpers

section HomeomorphismsAndVisual

variable {X : Type*} [MetricSpace X] [IsUnitGeodesicSpace X] [IsGromovHyperbolic X]

/-- Canonical natural map `GromovBoundary o → FloydBoundary o a` defined for *every* $a > 0$,
sending the equivalence class of a Gromov-convergent sequence to its Floyd limit. -/
noncomputable def gromovToFloydBoundary (o : X) {a : ℝ} (ha : 0 < a) :
    GromovBoundary o → FloydBoundary o a :=
  Quotient.lift (fun s ↦ floydLimitOfGromovSeq ha s.2) fun _ _ hab ↦
    floydLimitOfGromovSeq_congr ha _ _ hab

/-- Equational unfolding of `Metric.gromovToFloydBoundary`. -/
theorem gromovToFloydBoundary_def (o : X) {a : ℝ} (ha : 0 < a) :
    gromovToFloydBoundary o ha =
      Quotient.lift (fun s ↦ floydLimitOfGromovSeq ha s.2)
        (fun _ _ hab ↦ floydLimitOfGromovSeq_congr ha _ _ hab) := rfl

@[simp, grind =] lemma gromovToFloydBoundary_mk {o : X} {a : ℝ} (ha : 0 < a) {u : ℕ → X}
    (hu : IsGromovSeq o u) :
    gromovToFloydBoundary o ha (GromovBoundary.mk u hu) = floydLimitOfGromovSeq ha hu := rfl

/-- For every Gromov-convergent sequence $u$ representing $\xi \in \partial_\infty X$ and $a > 0$,
`toFloydCompletion o a (u n)` converges to `gromovToFloydBoundary o ha ξ`. -/
theorem tendsto_toFloydCompletion_gromovToFloydBoundary {o : X} {a : ℝ} (ha : 0 < a)
    {u : ℕ → X} {ξ : GromovBoundary o} (hu : IsGromovSeq o u) (hξ : GromovBoundary.mk u hu = ξ) :
    Tendsto (fun n ↦ toFloydCompletion o a (u n)) atTop
      (𝓝 (gromovToFloydBoundary o ha ξ : FloydCompletion o a)) := by
  subst hξ; exact tendsto_toFloydCompletion_floydLimitOfGromovSeq ha hu

/-- Canonical extension `GromovCompactification o → FloydCompletion o a` defined for all $a > 0$. -/
noncomputable def gromovToFloydCompletion (o : X) {a : ℝ} (ha : 0 < a)
    (z : GromovCompactification o) : FloydCompletion o a :=
  Sum.elim (toFloydCompletion o a) (fun ξ ↦ (gromovToFloydBoundary o ha ξ : FloydCompletion o a))
    (GromovCompactification.equivSum o z)

/-- Equational unfolding of `Metric.gromovToFloydCompletion`. -/
theorem gromovToFloydCompletion_def (o : X) {a : ℝ} (ha : 0 < a) (z : GromovCompactification o) :
    gromovToFloydCompletion o ha z =
      Sum.elim (toFloydCompletion o a)
        (fun ξ ↦ (gromovToFloydBoundary o ha ξ : FloydCompletion o a))
        (GromovCompactification.equivSum o z) := rfl

@[simp, grind =] lemma gromovToFloydCompletion_inl (o : X) {a : ℝ} (ha : 0 < a) (x : X) :
    gromovToFloydCompletion o ha (.inl o x) = toFloydCompletion o a x := rfl

@[simp, grind =] lemma gromovToFloydCompletion_inr (o : X) {a : ℝ} (ha : 0 < a)
    (ξ : GromovBoundary o) : gromovToFloydCompletion o ha (.inr o ξ) =
      (gromovToFloydBoundary o ha ξ : FloydCompletion o a) := rfl

private lemma tendsto_gromovToFloydCompletion_of_isRep {o : X} {a : ℝ} (ha : 0 < a)
    {z : GromovCompactification o} {u : ℕ → X} (hu : GromovCompactification.IsRep o z u) :
    Tendsto (fun n ↦ toFloydCompletion o a (u n)) atTop (𝓝 (gromovToFloydCompletion o ha z)) := by
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · rw [GromovCompactification.isRep_inl_iff] at hu; subst hu
    rw [gromovToFloydCompletion_inl]; exact tendsto_const_nhds
  · obtain ⟨hu_seq, hξ⟩ := (GromovCompactification.isRep_inr_iff ξ u).mp hu
    rw [gromovToFloydCompletion_inr]
    exact tendsto_toFloydCompletion_gromovToFloydBoundary ha hu_seq hξ

private lemma dist_gromovToFloydCompletion_le_seqPairLiminf (o : X) {a : ℝ} (ha : 0 < a)
    {z w : GromovCompactification o} {u v : ℕ → X}
    (hu : GromovCompactification.IsRep o z u) (hv : GromovCompactification.IsRep o w v) :
    dist (gromovToFloydCompletion o ha z) (gromovToFloydCompletion o ha w) ≤
      (1 + Real.exp (-a)) / (1 - Real.exp (-a)) * expNegMulENNReal a (seqPairLiminf o u v) := by
  let C : ℝ := (1 + Real.exp (-a)) / (1 - Real.exp (-a))
  have hC : 0 < C := div_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have htu := tendsto_gromovToFloydCompletion_of_isRep ha hu
  have htv := tendsto_gromovToFloydCompletion_of_isRep ha hv
  by_cases htop : seqPairLiminf o u v = ⊤
  · rw [htop, expNegMulENNReal_top, mul_zero, eq_of_gromovSeqEquiv_tendsto_floydCompletion ha
      (seqPairLiminf_eq_top_iff.mp htop) htu htv, dist_self]
  · rw [expNegMulENNReal_eq_exp_of_ne_top a htop]
    let L : ℝ := (seqPairLiminf o u v).toReal
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htu (ε / 3) (by linarith))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htv (ε / 3) (by linarith))
    by_cases hL0 : L = 0
    · let N := max N₁ N₂
      have hmid : dist (toFloydCompletion o a (u N)) (toFloydCompletion o a (v N)) ≤
          C * Real.exp (-a * (seqPairLiminf o u v).toReal) := by
        rw [dist_toFloydCompletion, show (seqPairLiminf o u v).toReal = 0 from hL0,
          mul_zero, Real.exp_zero, mul_one]
        have hexp_le : Real.exp (-a * gromovProduct o (u N) (v N)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [gromovProduct_nonneg o (u N) (v N)])
        exact (floydDist_le_sharp_exp_gromovProduct o ha (u N) (v N)).trans
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le hC.le)
      have h1 := dist_comm (toFloydCompletion o a (u N)) _ ▸ hN₁ N (le_max_left _ _)
      linarith [hN₂ N (le_max_right _ _), dist_triangle4 (gromovToFloydCompletion o ha z)
        (toFloydCompletion o a (u N)) (toFloydCompletion o a (v N))
        (gromovToFloydCompletion o ha w)]
    · have hL_pos : 0 < L := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hL0)
      let K_rat : ℝ := 1 + (ε / 3) / (C * Real.exp (-a * L))
      have hK_gt_one : 1 < K_rat := lt_add_of_pos_right 1 (div_pos (by linarith) (by positivity))
      let η_g : ℝ := min (L / 2) (Real.log K_rat / a)
      have hη_pos : 0 < η_g := lt_min (half_pos hL_pos) (div_pos (Real.log_pos hK_gt_one) ha)
      have hlt_liminf : ENNReal.ofReal (L - η_g) < seqPairLiminf o u v :=
        ENNReal.ofReal_toReal htop ▸ (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by linarith)
      obtain ⟨N₃, hN₃⟩ := exists_nat_of_lt_seqPairLiminf hlt_liminf
      let N := max (max N₁ N₂) N₃
      have hgp_ge : L - η_g ≤ gromovProduct o (u N) (v N) := by_contra fun hlt_gp ↦
        (hN₃ N (le_max_right _ _) N (le_max_right _ _)).not_ge
          (ENNReal.ofReal_le_ofReal (le_of_not_ge hlt_gp))
      have hm := mul_le_mul_of_nonneg_left (min_le_right (L / 2) (Real.log K_rat / a)) ha.le
      rw [mul_div_cancel₀ _ ha.ne'] at hm
      have hexp_η : Real.exp (a * η_g) ≤ K_rat :=
        (Real.exp_le_exp.mpr hm).trans_eq (Real.exp_log (zero_lt_one.trans hK_gt_one))
      have hmid : dist (toFloydCompletion o a (u N)) (toFloydCompletion o a (v N)) ≤
          C * Real.exp (-a * L) + ε / 3 := by
        rw [dist_toFloydCompletion]
        calc floydDist o a (u N) (v N)
            ≤ C * Real.exp (-a * (L - η_g)) :=
              (floydDist_le_sharp_exp_gromovProduct o ha (u N) (v N)).trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le)
          _ = C * Real.exp (-a * L) * Real.exp (a * η_g) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ C * Real.exp (-a * L) * K_rat := mul_le_mul_of_nonneg_left hexp_η (by positivity)
          _ = C * Real.exp (-a * L) + ε / 3 := by
              dsimp only [K_rat]
              rw [mul_add, mul_one, mul_div_cancel₀ _ (mul_pos hC (Real.exp_pos _)).ne']
      have h1 := dist_comm (toFloydCompletion o a (u N)) _ ▸
        hN₁ N ((le_max_left N₁ N₂).trans (le_max_left _ _))
      linarith [hN₂ N ((le_max_right N₁ N₂).trans (le_max_left _ _)),
        dist_triangle4 (gromovToFloydCompletion o ha z) (toFloydCompletion o a (u N))
          (toFloydCompletion o a (v N)) (gromovToFloydCompletion o ha w)]

/-- Upper exponential Gromov-product bound on `gromovToFloydCompletion o ha` in a
$\delta$-hyperbolic unit-geodesic space, valid for all $a > 0$. -/
theorem dist_gromovToFloydCompletion_le {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (z w : GromovCompactification o) :
    dist (gromovToFloydCompletion o ha z) (gromovToFloydCompletion o ha w) ≤
      (1 + Real.exp (-a)) / (1 - Real.exp (-a)) * Real.exp (2 * a * δ) *
        expNegMulENNReal a (extGromovProduct o z w) := by
  obtain ⟨u, hu⟩ := exists_isRep z; obtain ⟨v, hv⟩ := exists_isRep w
  have hden : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hanti := expNegMulENNReal_anti ha.le (extGromovProduct_le_seqPairLiminf_add hδ hu hv)
  rw [expNegMulENNReal_add_ofReal a _ (by linarith [hδ.nonneg])] at hanti
  have hexp_inv : Real.exp (2 * a * δ) * Real.exp (-a * (2 * δ)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  have hseq_le : expNegMulENNReal a (seqPairLiminf o u v) ≤
      Real.exp (2 * a * δ) * expNegMulENNReal a (extGromovProduct o z w) := by
    rw [← one_mul (expNegMulENNReal a (seqPairLiminf o u v)), ← hexp_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left hanti (Real.exp_pos _).le
  refine (dist_gromovToFloydCompletion_le_seqPairLiminf o ha hu hv).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hseq_le (div_pos (by positivity) hden).le

/-- Specializing `dist_gromovToFloydCompletion_le` to boundary points yields the global upper
bound against `Metric.visualPremetric o a` for all $a > 0$. -/
theorem dist_gromovToFloydBoundary_le {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (ξ η : GromovBoundary o) :
    dist (gromovToFloydBoundary o ha ξ) (gromovToFloydBoundary o ha η) ≤
      (1 + Real.exp (-a)) / (1 - Real.exp (-a)) * Real.exp (2 * a * δ) *
        visualPremetric o a ξ η := by
  simpa only [← FloydBoundary.dist_coe, ← gromovToFloydCompletion_inr, extGromovProduct_inr_inr,
    ← visualPremetric_def] using dist_gromovToFloydCompletion_le hδ o ha (.inr o ξ) (.inr o η)

/-- The canonical map `gromovToFloydCompletion o ha` from `GromovCompactification o` to
`FloydCompletion o a` is continuous for *every* $a > 0$. -/
theorem continuous_gromovToFloydCompletion (o : X) {a : ℝ} (ha : 0 < a) :
    Continuous (gromovToFloydCompletion o ha) := by
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  rw [continuous_iff_continuousAt]; intro z
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · let _ : DiscreteTopology X := IsUnitGeodesicSpace.discreteTopology
    have hopen : IsOpen ({GromovCompactification.inl o x} : Set (GromovCompactification o)) := by
      rw [← image_singleton]; exact (isOpenEmbedding_inl o).isOpenMap {x} (isOpen_discrete {x})
    rw [ContinuousAt, Filter.tendsto_def]; intro s hs
    refine mem_of_superset (hopen.mem_nhds rfl) fun w hw ↦ ?_
    rw [mem_preimage, mem_singleton_iff.mp hw]; exact mem_of_mem_nhds hs
  · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    let C : ℝ := (1 + Real.exp (-a)) / (1 - Real.exp (-a)) * Real.exp (2 * a * δ)
    have hC : 0 < C := mul_pos
      (div_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))))
      (Real.exp_pos _)
    let M : ℝ := max 0 (-Real.log (ε / C) / a) + 1
    filter_upwards [gromovNbhd_mem_nhds o ξ M] with w hw
    have hanti := expNegMulENNReal_strictAnti ha (mem_gromovNbhd_iff.mp hw)
    rw [expNegMulENNReal_ofReal a (by positivity)] at hanti
    have hm := mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _) : -Real.log (ε / C) / a < M) ha
    rw [mul_div_cancel₀ _ ha.ne'] at hm
    have hexp_M : Real.exp (-a * M) < ε / C :=
      (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (div_pos hε hC))
    exact (dist_gromovToFloydCompletion_le hδ o ha w (.inr o ξ)).trans_lt <|
      (mul_lt_mul_of_pos_left hanti hC).trans <|
        (mul_lt_mul_of_pos_left hexp_M hC).trans_eq (mul_div_cancel₀ _ hC.ne')

/-- The canonical boundary map `gromovToFloydBoundary o ha` is continuous for *every* $a > 0$. -/
theorem continuous_gromovToFloydBoundary (o : X) {a : ℝ} (ha : 0 < a) :
    Continuous (gromovToFloydBoundary o ha) :=
  Continuous.subtype_mk
    ((continuous_gromovToFloydCompletion o ha).comp (isClosedEmbedding_inr o).continuous)
    fun ξ ↦ (gromovToFloydBoundary o ha ξ).2

private lemma rep_lower_floydDist_limit
    (o : X) {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hstep : ∀ {x y : X}, x ≠ y → K * Real.exp (-a * gromovProduct o x y) ≤ floydDist o a x y)
    {z w : GromovCompactification o} (hne : z ≠ w) :
    K * expNegMulENNReal a (extGromovProduct o z w) ≤
      dist (gromovToFloydCompletion o ha z) (gromovToFloydCompletion o ha w) := by
  obtain ⟨u, hu⟩ := exists_isRep z; obtain ⟨v, hv⟩ := exists_isRep w
  refine (mul_le_mul_of_nonneg_left
    (expNegMulENNReal_anti ha.le (seqPairLiminf_le_extGromovProduct hu hv)) hK.le).trans ?_
  have htu := tendsto_gromovToFloydCompletion_of_isRep ha hu
  have htv := tendsto_gromovToFloydCompletion_of_isRep ha hv
  have htop := seqPairLiminf_ne_top_of_isRep_ne hne hu hv
  rw [expNegMulENNReal_eq_exp_of_ne_top a htop]
  let L : ℝ := (seqPairLiminf o u v).toReal
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htu (ε / 3) (by linarith))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htv (ε / 3) (by linarith))
  have hden_pos : 0 < K * Real.exp (-a * L) * a := mul_pos (mul_pos hK (Real.exp_pos _)) ha
  let η_g : ℝ := (ε / 6) / (K * Real.exp (-a * L) * a)
  have hη_pos : 0 < η_g := div_pos (by linarith) hden_pos
  have hlt_L : ENNReal.ofReal L < ENNReal.ofReal (L + η_g) :=
    (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hη_pos)).mpr
      (lt_add_of_pos_right L hη_pos)
  have hle_sup_at (N : ℕ) :
      (⨅ m ≥ N, ⨅ n ≥ N, ENNReal.ofReal (gromovProduct o (u m) (v n))) ≤ ENNReal.ofReal L :=
    ENNReal.ofReal_toReal htop ▸ le_iSup
      (fun M_i : ℕ ↦ ⨅ m ≥ M_i, ⨅ n ≥ M_i, ENNReal.ofReal (gromovProduct o (u m) (v n))) N
  have hex_mn : ∃ m ≥ max N₁ N₂, ∃ n ≥ max N₁ N₂,
      u m ≠ v n ∧ gromovProduct o (u m) (v n) ≤ L + η_g := by
    rcases exists_eventually_ne_of_isRep_ne hne hu hv with ⟨N₃, hN₃⟩ | ⟨hu_s, _⟩
    · let N := max (max N₁ N₂) N₃
      by_contra hall; push Not at hall
      refine (hlt_L.trans_le ?_).not_ge (hle_sup_at N)
      exact le_iInf fun m ↦ le_iInf fun hm ↦ le_iInf fun n ↦ le_iInf fun hn ↦
        ENNReal.ofReal_le_ofReal (hall m ((le_max_left _ _).trans hm) n
          ((le_max_left _ _).trans hn)
          (hN₃ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn))).le
    · obtain ⟨N₃, hN₃⟩ := (tendsto_atTop_atTop.mp hu_s.tendsto_dist_atTop) (L + η_g + 1)
      let N := max (max N₁ N₂) N₃
      by_contra hall; push Not at hall
      refine (hlt_L.trans_le ?_).not_ge (hle_sup_at N)
      exact le_iInf fun m ↦ le_iInf fun hm ↦ le_iInf fun n ↦ le_iInf fun hn ↦ by
        by_cases heq_mn : u m = v n
        · rw [← heq_mn, gromovProduct_self]
          exact ENNReal.ofReal_le_ofReal (by linarith [hN₃ m ((le_max_right _ _).trans hm)])
        · exact ENNReal.ofReal_le_ofReal
            (hall m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn) heq_mn).le
  obtain ⟨m, hm, n, hn, hne_mn, hgp_le⟩ := hex_mn
  have hlow_mn : K * Real.exp (-a * (L + η_g)) ≤
      dist (toFloydCompletion o a (u m)) (toFloydCompletion o a (v n)) := by
    rw [dist_toFloydCompletion]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK.le).trans
      (hstep hne_mn)
  have h2 := dist_comm (toFloydCompletion o a (v n)) _ ▸ hN₂ n ((le_max_right _ _).trans hn)
  have hexp_split : Real.exp (-a * (L + η_g)) = Real.exp (-a * L) * Real.exp (-a * η_g) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdiff : K * Real.exp (-a * L) - K * Real.exp (-a * (L + η_g)) ≤ ε / 6 := by
    rw [hexp_split]
    calc K * Real.exp (-a * L) - K * (Real.exp (-a * L) * Real.exp (-a * η_g))
        = K * Real.exp (-a * L) * (1 - Real.exp (-a * η_g)) := by ring
      _ ≤ K * Real.exp (-a * L) * (a * η_g) := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (-a * η_g)]) (mul_pos hK (Real.exp_pos _)).le
      _ = ε / 6 := by dsimp only [η_g]; field_simp [hden_pos.ne']
  change K * Real.exp (-a * L) < _
  linarith [hN₁ m ((le_max_left _ _).trans hm), dist_triangle4 (toFloydCompletion o a (u m))
    (gromovToFloydCompletion o ha z) (gromovToFloydCompletion o ha w)
    (toFloydCompletion o a (v n))]

/-- Sharp lower bound on `gromovToFloydCompletion` when $0 < a$ and $a \delta \le \log 2$. -/
theorem quarter_exp_neg_le_dist_gromovToFloydCompletion {δ : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2)
    {z w : GromovCompactification o} (hne : z ≠ w) :
    (1 / 4 : ℝ) * Real.exp (-a) * expNegMulENNReal a (extGromovProduct o z w) ≤
      dist (gromovToFloydCompletion o ha z) (gromovToFloydCompletion o ha w) :=
  rep_lower_floydDist_limit o ha (by positivity)
    (fun hxy ↦ quarter_exp_neg_le_floydDist hδ o ha.le haδ hxy) hne

/-- Sharp $0$-hyperbolic lower bound on `gromovToFloydCompletion` for $a > 0$ and $z \neq w$. -/
theorem exp_neg_le_dist_gromovToFloydCompletion_of_zero
    (h0 : IsGromovHyperbolicWith 0 X) (o : X) {a : ℝ} (ha : 0 < a)
    {z w : GromovCompactification o} (hne : z ≠ w) :
    Real.exp (-a) * expNegMulENNReal a (extGromovProduct o z w) ≤
      dist (gromovToFloydCompletion o ha z) (gromovToFloydCompletion o ha w) :=
  rep_lower_floydDist_limit o ha (Real.exp_pos _)
    (fun hxy ↦ exp_neg_le_floydDist_of_zero h0 o ha.le hxy) hne

/-- Lower bound on `gromovToFloydBoundary` under $0 < a$ and $a \delta \le \log 2$. -/
theorem quarter_exp_neg_le_dist_gromovToFloydBoundary {δ : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2)
    (ξ η : GromovBoundary o) :
    (1 / 4 : ℝ) * Real.exp (-a) * visualPremetric o a ξ η ≤
      dist (gromovToFloydBoundary o ha ξ) (gromovToFloydBoundary o ha η) := by
  by_cases hne : ξ = η
  · subst hne; simp
  · simpa only [← FloydBoundary.dist_coe, ← gromovToFloydCompletion_inr, extGromovProduct_inr_inr,
      ← visualPremetric_def] using
      quarter_exp_neg_le_dist_gromovToFloydCompletion hδ o ha haδ
        (fun h ↦ hne (GromovCompactification.inr_inj.mp h))

/-- Sharp $0$-hyperbolic lower bound on `gromovToFloydBoundary` for $a > 0$. -/
theorem exp_neg_le_dist_gromovToFloydBoundary_of_zero
    (h0 : IsGromovHyperbolicWith 0 X) (o : X) {a : ℝ} (ha : 0 < a)
    (ξ η : GromovBoundary o) :
    Real.exp (-a) * visualPremetric o a ξ η ≤
      dist (gromovToFloydBoundary o ha ξ) (gromovToFloydBoundary o ha η) := by
  by_cases hne : ξ = η
  · subst hne; simp
  · simpa only [← FloydBoundary.dist_coe, ← gromovToFloydCompletion_inr, extGromovProduct_inr_inr,
      ← visualPremetric_def] using
      exp_neg_le_dist_gromovToFloydCompletion_of_zero h0 o ha
        (fun h ↦ hne (GromovCompactification.inr_inj.mp h))

/-- Under $0 < a$ and $a \delta \le \log 2$, `gromovToFloydCompletion o ha` is injective. -/
theorem gromovToFloydCompletion_injective {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) :
    Function.Injective (gromovToFloydCompletion o ha) := fun z w hEq ↦ by
  by_contra hne
  have hlow := quarter_exp_neg_le_dist_gromovToFloydCompletion hδ o ha haδ hne
  rw [hEq, dist_self] at hlow
  have hfin : extGromovProduct o z w ≠ ⊤ := by
    rcases w.eq_inl_or_eq_inr with ⟨y, rfl⟩ | ⟨η, rfl⟩
    · rw [extGromovProduct_comm]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (extGromovProduct_inl_le_dist o y z)
    · exact fun htop ↦ hne ((extGromovProduct_inr_eq_top_iff o z η).mp htop)
  linarith [mul_pos (by positivity : 0 < (1 / 4 : ℝ) * Real.exp (-a))
    (expNegMulENNReal_pos_of_ne_top a hfin)]

/-- Under $0 < a$ and $a \delta \le \log 2$, `gromovToFloydBoundary o ha` is injective. -/
theorem gromovToFloydBoundary_injective {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) :
    Function.Injective (gromovToFloydBoundary o ha) := fun _ _ hEq ↦
  GromovCompactification.inr_inj.mp <|
    gromovToFloydCompletion_injective hδ o ha haδ (congrArg Subtype.val hEq)

/-- Under $0 < a$ and $a \delta \le \log 2$, `gromovToFloydBoundary o ha` is surjective. -/
theorem gromovToFloydBoundary_surjective {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) :
    Function.Surjective (gromovToFloydBoundary o ha) := fun ζ ↦ by
  obtain ⟨u, hu⟩ := exists_seq_tendsto_toFloydCompletion (ζ : FloydCompletion o a)
  have hdist := (mem_floydBoundarySet_iff_tendsto_dist_atTop hu).mp ζ.2
  have hcauchy : CauchySeq (fun n ↦ FloydSpace.ofVal o a (u n)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ by
      simpa only [dist_toFloydCompletion, FloydSpace.dist_ofVal] using hN m hm n hn⟩
  have hu_g := isGromovSeq_of_cauchySeq_floydSpace hδ ha haδ hdist hcauchy
  exact ⟨GromovBoundary.mk u hu_g, FloydBoundary.ext <|
    tendsto_nhds_unique (tendsto_toFloydCompletion_floydLimitOfGromovSeq ha hu_g) hu⟩

/-- Under $0 < a$ and $a \delta \le \log 2$, `gromovToFloydCompletion o ha` is surjective. -/
theorem gromovToFloydCompletion_surjective {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) :
    Function.Surjective (gromovToFloydCompletion o ha) := fun ζ ↦ by
  rcases eq_toFloydCompletion_or_eq_coe ζ with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · exact ⟨.inl o x, rfl⟩
  · obtain ⟨η, hη⟩ := gromovToFloydBoundary_surjective hδ o ha haδ ξ
    exact ⟨.inr o η, by rw [gromovToFloydCompletion_inr, hη]⟩

/-- Under $0 < a$ and $a \delta \le \log 2$, `gromovToFloydCompletion o ha` is a topological
inducing map (without requiring `[ProperSpace X]`). -/
theorem isInducing_gromovToFloydCompletion {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) :
    Topology.IsInducing (gromovToFloydCompletion o ha) := by
  refine Topology.isInducing_iff_nhds.mpr fun z ↦ le_antisymm
    ((continuous_gromovToFloydCompletion o ha).tendsto z).le_comap ?_
  intro s hs
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · rw [gromovToFloydCompletion_inl]
    refine ⟨ball (toFloydCompletion o a x) (Real.exp (-|a| * (dist o x + 1))),
      ball_mem_nhds _ (Real.exp_pos _), fun w hw ↦ ?_⟩
    rw [mem_preimage, ball_toFloydCompletion_eq_singleton, mem_singleton_iff,
      ← gromovToFloydCompletion_inl o ha x] at hw
    rw [gromovToFloydCompletion_injective hδ o ha haδ hw]; exact mem_of_mem_nhds hs
  · obtain ⟨r, hr⟩ := mem_nhds_inr_iff.mp hs
    refine ⟨ball (gromovToFloydCompletion o ha (.inr o ξ))
        ((1 / 4 : ℝ) * Real.exp (-a) * Real.exp (-a * max r 0)),
      ball_mem_nhds _ (by positivity), fun w hw ↦ ?_⟩
    rw [mem_preimage, mem_ball] at hw
    refine hr (gromovNbhd_anti ξ (le_max_left r 0) ?_)
    rw [mem_gromovNbhd_iff]
    by_cases hne : w = .inr o ξ
    · subst hne; exact inr_mem_gromovNbhd o ξ (max r 0)
    · by_contra hle
      have hanti := expNegMulENNReal_anti ha.le (le_of_not_gt hle)
      rw [expNegMulENNReal_ofReal a (le_max_right r 0)] at hanti
      exact hw.not_ge ((mul_le_mul_of_nonneg_left hanti (by positivity)).trans
        (quarter_exp_neg_le_dist_gromovToFloydCompletion hδ o ha haδ hne))

/-- Under $0 < a$ and $a \delta \le \log 2$, `gromovToFloydBoundary o ha` is a topological
inducing map. -/
theorem isInducing_gromovToFloydBoundary {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) :
    Topology.IsInducing (gromovToFloydBoundary o ha) := by
  have hcomp : ((↑) : FloydBoundary o a → FloydCompletion o a) ∘ gromovToFloydBoundary o ha =
      gromovToFloydCompletion o ha ∘ GromovCompactification.inr o := rfl
  have hind : Topology.IsInducing
      (((↑) : FloydBoundary o a → FloydCompletion o a) ∘ gromovToFloydBoundary o ha) := by
    rw [hcomp]
    exact (isInducing_gromovToFloydCompletion hδ o ha haδ).comp
      (isClosedEmbedding_inr o).isInducing
  exact (FloydBoundary.isClosedEmbedding_coe o a).isInducing.of_comp_iff.mp hind

/-- **Canonical Homeomorphism between the Floyd Completion and the Gromov Compactification**
(valid for any $\delta$-hyperbolic unit-geodesic metric space whenever $0 < a$ and
$a \delta \le \log 2$, without requiring `[ProperSpace X]`). -/
noncomputable def floydCompletionHomeomorph {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) :
    FloydCompletion o a ≃ₜ GromovCompactification o :=
  ((Equiv.ofBijective (gromovToFloydCompletion o ha)
    ⟨gromovToFloydCompletion_injective hδ o ha haδ,
      gromovToFloydCompletion_surjective hδ o ha haδ⟩).toHomeomorphOfIsInducing
    (isInducing_gromovToFloydCompletion hδ o ha haδ)).symm

@[simp, grind =] lemma floydCompletionHomeomorph_symm_apply {δ : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2)
    (z : GromovCompactification o) :
    (floydCompletionHomeomorph hδ o ha haδ).symm z = gromovToFloydCompletion o ha z := rfl

@[simp, grind =] lemma floydCompletionHomeomorph_toFloydCompletion {δ : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2)
    (x : X) : floydCompletionHomeomorph hδ o ha haδ (toFloydCompletion o a x) = .inl o x :=
  (floydCompletionHomeomorph hδ o ha haδ).symm.injective <| by
    rw [Homeomorph.symm_apply_apply, floydCompletionHomeomorph_symm_apply,
      gromovToFloydCompletion_inl]

/-- **Canonical Homeomorphism between the Floyd Boundary and the Gromov Boundary**
(valid for any $\delta$-hyperbolic unit-geodesic metric space whenever $0 < a$ and
$a \delta \le \log 2$, without requiring `[ProperSpace X]`). -/
noncomputable def floydBoundaryHomeomorph {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) :
    FloydBoundary o a ≃ₜ GromovBoundary o :=
  ((Equiv.ofBijective (gromovToFloydBoundary o ha)
    ⟨gromovToFloydBoundary_injective hδ o ha haδ,
      gromovToFloydBoundary_surjective hδ o ha haδ⟩).toHomeomorphOfIsInducing
    (isInducing_gromovToFloydBoundary hδ o ha haδ)).symm

@[simp, grind =] lemma floydBoundaryHomeomorph_symm_apply {δ : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2)
    (ξ : GromovBoundary o) :
    (floydBoundaryHomeomorph hδ o ha haδ).symm ξ = gromovToFloydBoundary o ha ξ := rfl

@[simp, grind =] lemma floydCompletionHomeomorph_coe_boundary {δ : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2)
    (ζ : FloydBoundary o a) :
    floydCompletionHomeomorph hδ o ha haδ (ζ : FloydCompletion o a) =
      .inr o (floydBoundaryHomeomorph hδ o ha haδ ζ) := by
  apply (floydCompletionHomeomorph hδ o ha haδ).symm.injective
  rw [Homeomorph.symm_apply_apply, floydCompletionHomeomorph_symm_apply,
    gromovToFloydCompletion_inr, ← floydBoundaryHomeomorph_symm_apply hδ o ha haδ,
    Homeomorph.symm_apply_apply]

/-- Induced Floyd pseudometric / metric on `Metric.GromovBoundary o` for any $a > 0$, defined by
pulling back the completion distance along `Metric.gromovToFloydBoundary o ha`. -/
noncomputable def floydBoundaryDist (o : X) {a : ℝ} (ha : 0 < a) (ξ η : GromovBoundary o) : ℝ :=
  dist (gromovToFloydBoundary o ha ξ) (gromovToFloydBoundary o ha η)

/-- Equational unfolding of `Metric.floydBoundaryDist`. -/
theorem floydBoundaryDist_def (o : X) {a : ℝ} (ha : 0 < a) (ξ η : GromovBoundary o) :
    floydBoundaryDist o ha ξ η =
      dist (gromovToFloydBoundary o ha ξ) (gromovToFloydBoundary o ha η) := rfl

@[simp, grind =] lemma floydBoundaryDist_self (o : X) {a : ℝ} (ha : 0 < a) (ξ : GromovBoundary o) :
    floydBoundaryDist o ha ξ ξ = 0 := dist_self _

/-- `Metric.floydBoundaryDist` is symmetric for every $a > 0$. -/
theorem floydBoundaryDist_comm (o : X) {a : ℝ} (ha : 0 < a) (ξ η : GromovBoundary o) :
    floydBoundaryDist o ha ξ η = floydBoundaryDist o ha η ξ := dist_comm _ _

/-- `Metric.floydBoundaryDist` satisfies the triangle inequality for every $a > 0$. -/
theorem floydBoundaryDist_triangle (o : X) {a : ℝ} (ha : 0 < a) (ξ η ζ : GromovBoundary o) :
    floydBoundaryDist o ha ξ ζ ≤ floydBoundaryDist o ha ξ η + floydBoundaryDist o ha η ζ :=
  dist_triangle _ _ _

/-- **Karlsson Visual Metric Theorem (explicit constants)**: in a $\delta$-hyperbolic unit-geodesic
metric space, whenever $0 < a$ and $a \delta \le \log 2$, `Metric.floydBoundaryDist o ha` is an
$a$-visual metric on `Metric.GromovBoundary o` with constants $c_1 = \frac{1}{4} e^{-a}$ and
$c_2 = \frac{1 + e^{-a}}{1 - e^{-a}} e^{2 a \delta}$. -/
theorem isVisualMetricWith_floydBoundaryDist {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) :
    IsVisualMetricWith o a ((1 / 4 : ℝ) * Real.exp (-a))
      ((1 + Real.exp (-a)) / (1 - Real.exp (-a)) * Real.exp (2 * a * δ))
      (floydBoundaryDist o ha) := by
  have hden : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hc_le : (1 / 4 : ℝ) * Real.exp (-a) ≤
      (1 + Real.exp (-a)) / (1 - Real.exp (-a)) * Real.exp (2 * a * δ) := by
    have h1 : (1 / 4 : ℝ) * Real.exp (-a) ≤ (1 + Real.exp (-a)) / (1 - Real.exp (-a)) := by
      rw [le_div_iff₀ hden]; nlinarith [Real.exp_pos (-a)]
    exact h1.trans (le_mul_of_one_le_right (div_pos (by positivity) hden).le
      (Real.one_le_exp (by nlinarith [hδ.nonneg])))
  exact ⟨ha, by positivity, hc_le, floydBoundaryDist_comm o ha, floydBoundaryDist_triangle o ha,
    fun ξ η ↦ ⟨quarter_exp_neg_le_dist_gromovToFloydBoundary hδ o ha haδ ξ η,
      dist_gromovToFloydBoundary_le hδ o ha ξ η⟩⟩

/-- **Tree / $0$-Hyperbolic Floyd Visual Metric Theorem**: in a $0$-hyperbolic unit-geodesic metric
space, for *every* $a > 0$, `Metric.floydBoundaryDist o ha` is an $a$-visual metric with constants
$c_1 = e^{-a}$ and $c_2 = \frac{1 + e^{-a}}{1 - e^{-a}}$. -/
theorem isVisualMetricWith_floydBoundaryDist_of_zero
    (h0 : IsGromovHyperbolicWith 0 X) (o : X) {a : ℝ} (ha : 0 < a) :
    IsVisualMetricWith o a (Real.exp (-a))
      ((1 + Real.exp (-a)) / (1 - Real.exp (-a))) (floydBoundaryDist o ha) := by
  have hden : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hc_le : Real.exp (-a) ≤ (1 + Real.exp (-a)) / (1 - Real.exp (-a)) := by
    rw [le_div_iff₀ hden]
    nlinarith [Real.exp_pos (-a), Real.exp_lt_one_iff.mpr (by linarith : -a < 0)]
  refine ⟨ha, Real.exp_pos _, hc_le, floydBoundaryDist_comm o ha,
    floydBoundaryDist_triangle o ha, fun ξ η ↦
      ⟨exp_neg_le_dist_gromovToFloydBoundary_of_zero h0 o ha ξ η, ?_⟩⟩
  rw [floydBoundaryDist_def]
  simpa only [mul_zero, Real.exp_zero, mul_one] using dist_gromovToFloydBoundary_le h0 o ha ξ η

/-- Qualitative visual metric witness: under $0 < a$ and $a \delta \le \log 2$,
`Metric.floydBoundaryDist o ha` satisfies `Metric.IsVisualMetric o a`. -/
theorem isVisualMetric_floydBoundaryDist {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : a * δ ≤ Real.log 2) :
    IsVisualMetric o a (floydBoundaryDist o ha) :=
  (isVisualMetricWith_floydBoundaryDist hδ o ha haδ).isVisualMetric

end HomeomorphismsAndVisual

/-! ### Nontrivial Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma isometry_intCast_real : Isometry ((↑) : ℤ → ℝ) := Isometry.of_dist_eq fun _ _ ↦ rfl

private lemma gromovProduct_int_eq (o x y : ℤ) :
    gromovProduct o x y = gromovProduct (o : ℝ) (x : ℝ) (y : ℝ) :=
  (isometry_intCast_real.gromovProduct_eq o x y).symm

/-- The integers $\mathbb{Z}$ with their standard metric are $0$-hyperbolic. -/
theorem isGromovHyperbolicWith_zero_int : IsGromovHyperbolicWith 0 ℤ :=
  isometry_intCast_real.isGromovHyperbolicWith isGromovHyperbolicWith_zero_real

/-- The sequence $n \mapsto (n : \mathbb{Z})$ is Gromov-convergent in $\mathbb{Z}$ from $0$. -/
theorem isGromovSeq_nat_int : IsGromovSeq (0 : ℤ) (fun n : ℕ ↦ (n : ℤ)) := fun M ↦ by
  obtain ⟨N, hN⟩ := isGromovSeq_nat_real M
  exact ⟨N, fun m hm n hn ↦ by rw [gromovProduct_int_eq]; simpa using hN m hm n hn⟩

/-- The sequence $n \mapsto -(n : \mathbb{Z})$ is Gromov-convergent in $\mathbb{Z}$ from $0$. -/
theorem isGromovSeq_neg_nat_int : IsGromovSeq (0 : ℤ) (fun n : ℕ ↦ -(n : ℤ)) := fun M ↦ by
  obtain ⟨N, hN⟩ := isGromovSeq_neg_nat_real M
  exact ⟨N, fun m hm n hn ↦ by rw [gromovProduct_int_eq]; simpa using hN m hm n hn⟩

/-- Positive-infinity point $+\infty$ in `Metric.FloydBoundary (0 : ℤ) a` for $a > 0$. -/
noncomputable def posInfFloydInt {a : ℝ} (ha : 0 < a) : FloydBoundary (0 : ℤ) a :=
  floydLimitOfGromovSeq ha isGromovSeq_nat_int

/-- Negative-infinity point $-\infty$ in `Metric.FloydBoundary (0 : ℤ) a` for $a > 0$. -/
noncomputable def negInfFloydInt {a : ℝ} (ha : 0 < a) : FloydBoundary (0 : ℤ) a :=
  floydLimitOfGromovSeq ha isGromovSeq_neg_nat_int

/-- The Floyd boundary points $+\infty$ and $-\infty$ of $\mathbb{Z}$ are distinct for $a > 0$. -/
theorem posInfFloydInt_ne_negInfFloydInt {a : ℝ} (ha : 0 < a) :
    posInfFloydInt ha ≠ negInfFloydInt ha := fun h ↦ by
  have heq := (tendsto_floydCompletion_eq_iff_gromovSeqEquiv isGromovHyperbolicWith_zero_int ha
    (by simpa only [mul_zero] using (Real.log_pos one_lt_two).le)
    isGromovSeq_nat_int.tendsto_dist_atTop
    (tendsto_toFloydCompletion_floydLimitOfGromovSeq ha isGromovSeq_nat_int)
    (tendsto_toFloydCompletion_floydLimitOfGromovSeq ha isGromovSeq_neg_nat_int)).mp
    (congrArg Subtype.val h)
  refine not_gromovSeqEquiv_nat_neg_nat_real fun M ↦ ?_
  obtain ⟨N, hN⟩ := heq M
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hmn := hN m hm n hn
  rwa [gromovProduct_int_eq, Int.cast_zero, Int.cast_natCast, Int.cast_neg, Int.cast_natCast] at hmn

private lemma gromovProduct_int_zero_of_opposite {x y : ℤ} (hx : x ≤ 0) (hy : 0 ≤ y) :
    gromovProduct (0 : ℤ) x y = 0 := by
  rw [gromovProduct_int_eq, Int.cast_zero, gromovProduct_eq]
  have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast hx
  have hy' : 0 ≤ (y : ℝ) := by exact_mod_cast hy
  simp only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos hx', abs_of_nonneg hy',
    abs_of_nonpos (by linarith : (x : ℝ) - (y : ℝ) ≤ 0)]; ring

private lemma gromovProduct_int_eq_min_of_nonneg {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gromovProduct (0 : ℤ) x y = min (x : ℝ) (y : ℝ) := by
  rw [gromovProduct_int_eq, Int.cast_zero, gromovProduct_eq]
  have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have hy' : 0 ≤ (y : ℝ) := by exact_mod_cast hy
  simp only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hx', abs_of_nonneg hy']
  rcases le_total (x : ℝ) (y : ℝ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring

private lemma gromovProduct_int_neg_neg (a b : ℤ) :
    gromovProduct (0 : ℤ) a b = gromovProduct (0 : ℤ) (-a) (-b) := by
  rw [gromovProduct_int_eq, gromovProduct_int_eq, Int.cast_zero, Int.cast_neg, Int.cast_neg,
    gromovProduct_eq, gromovProduct_eq]
  simp only [Real.dist_eq, zero_sub, abs_neg]; congr 1; congr 1; rw [← abs_neg]; congr 1; ring

private lemma gromovSeqEquiv_nat_int_of_nonneg {u : ℕ → ℤ} (hu : IsGromovSeq (0 : ℤ) u)
    {N₀ : ℕ} (hN₀ : ∀ m ≥ N₀, ∀ n ≥ N₀, 1 ≤ gromovProduct (0 : ℤ) (u m) (u n))
    (hsign : 0 ≤ u N₀) : GromovSeqEquiv (0 : ℤ) u (fun n : ℕ ↦ (n : ℤ)) := fun M ↦ by
  obtain ⟨N₁, hN₁⟩ := hu (max M 1); obtain ⟨N₂, hN₂⟩ := exists_nat_ge M
  refine ⟨max (max N₀ N₁) N₂, fun m hm n hn ↦ ?_⟩
  have hm0 : N₀ ≤ m := ((le_max_left N₀ N₁).trans (le_max_left _ _)).trans hm
  have hm1 : N₁ ≤ m := ((le_max_right N₀ N₁).trans (le_max_left _ _)).trans hm
  have hum_nonneg : 0 ≤ u m := by_contra fun hneg ↦ by
    have h0 := gromovProduct_int_zero_of_opposite (le_of_not_ge hneg) hsign
    linarith [hN₀ m hm0 N₀ le_rfl]
  have hself := hN₁ m hm1 m hm1
  rw [gromovProduct_int_eq_min_of_nonneg hum_nonneg hum_nonneg, min_self] at hself
  rw [gromovProduct_int_eq_min_of_nonneg hum_nonneg (Nat.cast_nonneg n)]
  exact le_min ((le_max_left M 1).trans hself)
    (hN₂.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))

/-- Every point of `GromovBoundary (0 : ℤ)` is either $+\infty$ or $-\infty$. -/
theorem eq_mk_nat_or_neg_nat_int (ξ : GromovBoundary (0 : ℤ)) :
    ξ = GromovBoundary.mk _ isGromovSeq_nat_int ∨
      ξ = GromovBoundary.mk _ isGromovSeq_neg_nat_int := by
  obtain ⟨u, hu, rfl⟩ := ξ.exists_rep; obtain ⟨N₀, hN₀⟩ := hu 1
  by_cases hsign : 0 ≤ u N₀
  · exact Or.inl ((GromovBoundary.mk_eq_mk_iff hu isGromovSeq_nat_int).mpr
      (gromovSeqEquiv_nat_int_of_nonneg hu hN₀ hsign))
  · refine Or.inr ((GromovBoundary.mk_eq_mk_iff hu isGromovSeq_neg_nat_int).mpr fun M ↦ ?_)
    have hu' : IsGromovSeq (0 : ℤ) (fun k ↦ -u k) := fun R ↦ by
      obtain ⟨N, hN⟩ := hu R
      exact ⟨N, fun m hm n hn ↦ gromovProduct_int_neg_neg (u m) (u n) ▸ hN m hm n hn⟩
    obtain ⟨N, hN⟩ := gromovSeqEquiv_nat_int_of_nonneg hu'
      (fun m hm n hn ↦ gromovProduct_int_neg_neg (u m) (u n) ▸ hN₀ m hm n hn)
      (neg_nonneg.mpr (le_of_not_ge hsign)) M
    exact ⟨N, fun m hm n hn ↦ by
      simpa only [gromovProduct_int_neg_neg (u m) (-(n : ℤ)), neg_neg] using hN m hm n hn⟩

/-- The two-point map `b ↦ if b then +∞ else -∞` onto `FloydBoundary (0 : ℤ) a` is bijective. -/
lemma bijective_ite_posInf_negInf {a : ℝ} (ha : 0 < a) :
    Function.Bijective (fun b : Bool ↦ if b then posInfFloydInt ha else negInfFloydInt ha) := by
  refine ⟨fun b₁ b₂ h ↦ ?_, fun ζ ↦ ?_⟩
  · cases b₁ <;> cases b₂
    · rfl
    · exact absurd h (posInfFloydInt_ne_negInfFloydInt ha).symm
    · exact absurd h (posInfFloydInt_ne_negInfFloydInt ha)
    · rfl
  · obtain ⟨ξ, rfl⟩ := gromovToFloydBoundary_surjective isGromovHyperbolicWith_zero_int
      (0 : ℤ) ha (by simpa only [mul_zero] using (Real.log_pos one_lt_two).le) ζ
    rcases eq_mk_nat_or_neg_nat_int ξ with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

/-- `FloydBoundary (0 : ℤ) a` has the discrete topology for every $a > 0$. -/
lemma discreteTopology_floydBoundary_int {a : ℝ} (ha : 0 < a) :
    DiscreteTopology (FloydBoundary (0 : ℤ) a) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun ζ ↦ ?_
  obtain ⟨b, hb⟩ := (bijective_ite_posInf_negInf ha).2 ζ
  rw [← hb]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · convert (isClosed_singleton (x := posInfFloydInt ha)).isOpen_compl using 1
    ext η; obtain ⟨c, hc⟩ := (bijective_ite_posInf_negInf ha).2 η; rw [← hc]
    cases c <;> simp [posInfFloydInt_ne_negInfFloydInt ha,
      (posInfFloydInt_ne_negInfFloydInt ha).symm]
  · convert (isClosed_singleton (x := negInfFloydInt ha)).isOpen_compl using 1
    ext η; obtain ⟨c, hc⟩ := (bijective_ite_posInf_negInf ha).2 η; rw [← hc]
    cases c <;> simp [posInfFloydInt_ne_negInfFloydInt ha,
      (posInfFloydInt_ne_negInfFloydInt ha).symm]

/-- Explicit two-point homeomorphism `FloydBoundary (0 : ℤ) a ≃ₜ Bool` for every $a > 0$, sending
$+\infty \mapsto \mathrm{true}$ and $-\infty \mapsto \mathrm{false}$. -/
noncomputable def floydBoundaryIntHomeomorphBool {a : ℝ} (ha : 0 < a) :
    FloydBoundary (0 : ℤ) a ≃ₜ Bool :=
  let _ : DiscreteTopology (FloydBoundary (0 : ℤ) a) := discreteTopology_floydBoundary_int ha
  (Homeomorph.ofDiscrete (Equiv.ofBijective _ (bijective_ite_posInf_negInf ha))).symm

@[simp, grind =] lemma floydBoundaryIntHomeomorphBool_symm_apply {a : ℝ} (ha : 0 < a) (b : Bool) :
    (floydBoundaryIntHomeomorphBool ha).symm b =
      if b then posInfFloydInt ha else negInfFloydInt ha := rfl

@[simp, grind =] lemma floydBoundaryIntHomeomorphBool_posInf {a : ℝ} (ha : 0 < a) :
    floydBoundaryIntHomeomorphBool ha (posInfFloydInt ha) = true :=
  (floydBoundaryIntHomeomorphBool ha).symm.injective (by simp)

@[simp, grind =] lemma floydBoundaryIntHomeomorphBool_negInf {a : ℝ} (ha : 0 < a) :
    floydBoundaryIntHomeomorphBool ha (negInfFloydInt ha) = false :=
  (floydBoundaryIntHomeomorphBool ha).symm.injective (by simp)

/-- Sharpness witness for parameter $a > 0$: when $a \le 0$, `FloydCompletion (0 : ℤ) a` is NOT
compact (in fact unbounded, since $\mathrm{floydDist}\,0\,a\,0\,n \ge n$ for $n \in \mathbb{N}$). -/
theorem not_compactSpace_floydCompletion_int_of_nonpos {a : ℝ} (ha : a ≤ 0) :
    ¬ CompactSpace (FloydCompletion (0 : ℤ) a) := fun hcomp ↦ by
  let _ : CompactSpace (FloydCompletion (0 : ℤ) a) := hcomp
  obtain ⟨B, hB⟩ := Metric.isBounded_iff.mp
    (isCompact_univ (X := FloydCompletion (0 : ℤ) a)).isBounded
  obtain ⟨n, hn⟩ := exists_nat_gt (max B 0)
  have hle_B : floydDist (0 : ℤ) a 0 (n : ℤ) ≤ B := by
    rw [← dist_toFloydCompletion]; exact hB (mem_univ _) (mem_univ _)
  have hge_n : (n : ℝ) ≤ floydDist (0 : ℤ) a 0 (n : ℤ) := by
    refine le_csInf (nonempty_floydPathSet (0 : ℤ) a 0 (n : ℤ)) ?_
    rintro _ ⟨k, γ, hγ, rfl⟩
    have hd : dist (0 : ℤ) (n : ℤ) = (n : ℝ) := by
      rw [Int.dist_eq, Int.cast_zero, zero_sub, abs_neg, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg n)]
    refine (hd ▸ hγ.dist_le).trans ?_
    rw [floydPathLength_def, show (k : ℝ) = ∑ _i ∈ Finset.range k, (1 : ℝ) by simp]
    exact Finset.sum_le_sum fun i _ ↦
      Real.one_le_exp (mul_nonneg (neg_nonneg.mpr ha) (dist_nonneg.trans (le_max_left _ _)))
  linarith [le_max_left B 0]

/-- General bounded-space vanishing: if $X$ is a bounded unit-geodesic metric space, then
`Metric.FloydBoundary o a` is empty for every $a \in \mathbb{R}$. -/
theorem isEmpty_floydBoundary_of_boundedSpace {X : Type*} [MetricSpace X] [IsUnitGeodesicSpace X]
    [BoundedSpace X] (o : X) (a : ℝ) : IsEmpty (FloydBoundary o a) := ⟨fun ζ ↦ by
  obtain ⟨C, hC⟩ := boundedSpace_iff.mp ‹BoundedSpace X›
  obtain ⟨u, hu⟩ := exists_seq_tendsto_toFloydCompletion (ζ : FloydCompletion o a)
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp
    ((mem_floydBoundarySet_iff_tendsto_dist_atTop hu).mp ζ.2)) (C + 1)
  linarith [hN N le_rfl, hC o (u N)]⟩

/-- Contrast witness on a bounded unit-geodesic space: on `Bool` equipped with the `{0, 1}` unit
metric, `FloydBoundary false a` is empty for every $a \in \mathbb{R}$. -/
theorem exists_metricSpace_bool_isEmpty_floydBoundary (a : ℝ) :
    ∃ (m : MetricSpace Bool) (hu : @IsUnitGeodesicSpace Bool m),
      IsEmpty (@FloydBoundary Bool m hu false a) := by
  let m : MetricSpace Bool := MetricSpace.induced (fun b : Bool ↦ if b then (1 : ℝ) else 0)
    (fun b₁ b₂ hab ↦ by cases b₁ <;> cases b₂ <;> simp_all) inferInstance
  let _ : MetricSpace Bool := m
  have hu : IsUnitGeodesicSpace Bool := ⟨fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; exact ⟨0, fun _ ↦ x, by simp [dist_self], isUnitStepPath_refl x⟩
    · have hd1 : dist x y = 1 := by
        change |(if x then (1 : ℝ) else 0) - (if y then 1 else 0)| = 1
        cases x <;> cases y <;> simp_all
      exact ⟨1, fun i ↦ if i = 0 then x else y, by simp [hd1], isUnitStepPath_single hd1⟩⟩
  have hbnd : BoundedSpace Bool := boundedSpace_iff.mpr ⟨1, fun x y ↦ by
    change |(if x then (1 : ℝ) else 0) - (if y then 1 else 0)| ≤ 1
    cases x <;> cases y <;> norm_num⟩
  exact ⟨m, hu, isEmpty_floydBoundary_of_boundedSpace false a⟩

end Witnesses

end Metric
