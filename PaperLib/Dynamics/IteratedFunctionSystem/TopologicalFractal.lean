module

public import PaperLib.Dynamics.IteratedFunctionSystem.GeneralizedAttractor
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Topology.JordanCurve.Basic

/-!
# Topological Fractals, Peano Continua, and Hata's Conjecture

In topological dynamics and fractal geometry (Hata 1985), a compact metrizable space $X$ is a
*topological fractal* if it is covered by the images of a finite nonempty family of continuous
self-maps $f_0, \dots, f_{n-1} : X \to X$ that is topologically contractive with respect to every
compatible metric $d$ on $X$, meaning that for every $\varepsilon > 0$ there exists $k \ge 1$ such
that all $k$-fold compositions $f_{w_0} \circ \dots \circ f_{w_{k-1}}(X)$ have $d$-diameter less
than $\varepsilon$. Hata's conjecture asks whether every Peano continuum (a compact, connected,
locally connected metrizable space) is a topological fractal.

This module defines Peano continua (`TopologicalSpace.IsPeanoContinuum`), topologically contractive
map families (`Dynamics.IsTopologicallyContractive`), topological fractals
(`Dynamics.IsTopologicalFractal`), the minimal witnessing cardinality (`Dynamics.witnessingNumber`),
Hata's conjecture (`Dynamics.HataConjecture`), and Hata's nonexpanding remetrization
(`Dynamics.nonexpandingDist` and `Dynamics.nonexpandingMetricSpace`), under which every branch of a
topologically contractive continuous family on a compact metric space becomes $1$-Lipschitz.

## Main declarations
- `TopologicalSpace.IsPeanoContinuum`, `TopologicalSpace.isPeanoContinuum_def`,
  `TopologicalSpace.isPeanoContinuum_iff`, `TopologicalSpace.IsPeanoContinuum.compactSpace`,
  `TopologicalSpace.IsPeanoContinuum.connectedSpace`,
  `TopologicalSpace.IsPeanoContinuum.locallyConnectedSpace`,
  `TopologicalSpace.IsPeanoContinuum.metrizableSpace`, `Homeomorph.isPeanoContinuum_iff`,
  `TopologicalSpace.isPeanoContinuum_unitInterval`, `TopologicalSpace.isPeanoContinuum_circle`,
  `TopologicalSpace.not_isPeanoContinuum_bool`: Peano continua, homeomorphism invariance, and
  concrete positive and negative witnesses.
- `Dynamics.IsTopologicallyContractive`, `Dynamics.isTopologicallyContractive_def`,
  `Dynamics.isTopologicallyContractive_iff`,
  `Dynamics.IsTopologicallyContractive.of_uniformContinuous_id`,
  `Dynamics.isTopologicallyContractive_of_lipschitzWith`: topological contractivity of map
  families, uniform transfer, and deduction from Lipschitz hyperbolicity.
- `Dynamics.IsTopologicalFractal`, `Dynamics.isTopologicalFractal_def`,
  `Dynamics.isTopologicalFractal_iff`, `Dynamics.isTopologicalFractal_of_metricSpace`,
  `Homeomorph.isTopologicalFractal_iff`: topological fractals, single-metric characterization, and
  homeomorphism invariance.
- `Dynamics.witnessingNumber`, `Dynamics.witnessingNumber_def`,
  `Dynamics.witnessingNumber_pos_of_isTopologicalFractal`,
  `Dynamics.witnessingNumber_le_of_witness`, `Dynamics.le_witnessingNumber`,
  `Homeomorph.witnessingNumber_eq`, `Dynamics.two_le_witnessingNumber_of_nontrivial`: minimal IFS
  witnessing cardinality, homeomorphism invariance, and nontrivial lower bound.
- `Dynamics.HataConjecture`, `Dynamics.hataConjecture_def`, `Dynamics.hataConjecture_iff`: Hata's
  conjecture that every Peano continuum is a topological fractal.
- `Dynamics.nonexpandingDist`, `Dynamics.nonexpandingMetricSpace`,
  `Dynamics.lipschitzWith_nonexpandingMetricSpace`: Hata's supremum-over-words remetrization
  making every map of a topologically contractive continuous family $1$-Lipschitz.

## Source correspondence
- `sec:topological-fractal`: module overview.
- `def:peano-continuum`: `TopologicalSpace.IsPeanoContinuum`,
  `TopologicalSpace.isPeanoContinuum_def`, `TopologicalSpace.isPeanoContinuum_iff`,
  `TopologicalSpace.IsPeanoContinuum.compactSpace`,
  `TopologicalSpace.IsPeanoContinuum.connectedSpace`,
  `TopologicalSpace.IsPeanoContinuum.locallyConnectedSpace`,
  `TopologicalSpace.IsPeanoContinuum.metrizableSpace`, `Homeomorph.isPeanoContinuum_iff`,
  `TopologicalSpace.isPeanoContinuum_unitInterval`, `TopologicalSpace.isPeanoContinuum_circle`,
  `TopologicalSpace.not_isPeanoContinuum_bool`.
- `def:topologically-contractive`: `Dynamics.IsTopologicallyContractive`,
  `Dynamics.isTopologicallyContractive_def`, `Dynamics.isTopologicallyContractive_iff`,
  `Dynamics.IsTopologicallyContractive.of_uniformContinuous_id`,
  `Dynamics.isTopologicallyContractive_of_lipschitzWith`.
- `def:topological-fractal`: `Dynamics.IsTopologicalFractal`, `Dynamics.isTopologicalFractal_def`,
  `Dynamics.isTopologicalFractal_iff`, `Dynamics.isTopologicalFractal_of_metricSpace`,
  `Homeomorph.isTopologicalFractal_iff`.
- `def:witnessing-number`: `Dynamics.witnessingNumber`, `Dynamics.witnessingNumber_def`,
  `Dynamics.witnessingNumber_pos_of_isTopologicalFractal`,
  `Dynamics.witnessingNumber_le_of_witness`, `Dynamics.le_witnessingNumber`,
  `Homeomorph.witnessingNumber_eq`, `Dynamics.two_le_witnessingNumber_of_nontrivial`.
- `conj:hata`: `Dynamics.HataConjecture`, `Dynamics.hataConjecture_def`,
  `Dynamics.hataConjecture_iff`.
- `thm:hata-nonexpanding-remetrization`: `Dynamics.nonexpandingDist`,
  `Dynamics.nonexpandingMetricSpace`, `Dynamics.lipschitzWith_nonexpandingMetricSpace`.
-/

public section

universe u

namespace TopologicalSpace

/-- A topological space $X$ is a *Peano continuum* if it is compact, connected, locally
connected, and metrizable. -/
@[expose] def IsPeanoContinuum (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧ TopologicalSpace.MetrizableSpace X

lemma isPeanoContinuum_def (X : Type*) [TopologicalSpace X] :
    IsPeanoContinuum X =
      (CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧
        TopologicalSpace.MetrizableSpace X) := rfl

@[simp, grind =] lemma isPeanoContinuum_iff {X : Type*} [TopologicalSpace X] :
    IsPeanoContinuum X ↔
      CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧
        TopologicalSpace.MetrizableSpace X := Iff.rfl

lemma IsPeanoContinuum.compactSpace {X : Type*} [TopologicalSpace X] (h : IsPeanoContinuum X) :
    CompactSpace X := h.1

lemma IsPeanoContinuum.connectedSpace {X : Type*} [TopologicalSpace X] (h : IsPeanoContinuum X) :
    ConnectedSpace X := h.2.1

lemma IsPeanoContinuum.locallyConnectedSpace {X : Type*} [TopologicalSpace X]
    (h : IsPeanoContinuum X) : LocallyConnectedSpace X := h.2.2.1

lemma IsPeanoContinuum.metrizableSpace {X : Type*} [TopologicalSpace X] (h : IsPeanoContinuum X) :
    TopologicalSpace.MetrizableSpace X := h.2.2.2

private lemma isPeanoContinuum_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (g : A ≃ₜ B) (hA : IsPeanoContinuum A) : IsPeanoContinuum B := by
  have := hA.compactSpace
  have := hA.connectedSpace
  have := hA.locallyConnectedSpace
  have := hA.metrizableSpace
  have hconn : ConnectedSpace B :=
    { toNonempty := ⟨g (Classical.arbitrary A)⟩
      isPreconnected_univ := by
        rw [← g.surjective.range_eq, ← Set.image_univ]
        exact isPreconnected_univ.image g g.continuous.continuousOn }
  exact ⟨g.compactSpace, hconn, g.isQuotientMap.locallyConnectedSpace,
    g.symm.isEmbedding.metrizableSpace⟩

/-- Being a Peano continuum is invariant under homeomorphism. -/
theorem _root_.Homeomorph.isPeanoContinuum_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsPeanoContinuum X ↔ IsPeanoContinuum Y :=
  ⟨isPeanoContinuum_of_homeomorph e, isPeanoContinuum_of_homeomorph e.symm⟩

private lemma locallyConnectedSpace_unitInterval : LocallyConnectedSpace unitInterval := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
  let V : Set unitInterval :=
    {y : unitInterval | (y : ℝ) ∈ Set.Ioo ((x : ℝ) - ε) ((x : ℝ) + ε)}
  refine ⟨V, ?_, ?_, ?_⟩
  · exact (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨by linarith, by linarith⟩
  · refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
    have himg : Subtype.val '' V =
        Set.Icc (0 : ℝ) 1 ∩ Set.Ioo ((x : ℝ) - ε) ((x : ℝ) + ε) := by
      ext t; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
      · rintro ⟨ht01, ht⟩; exact ⟨⟨t, ht01⟩, ht, rfl⟩
    rw [himg]
    exact ((convex_Icc (0 : ℝ) 1).inter (convex_Ioo ((x : ℝ) - ε) ((x : ℝ) + ε))).isPreconnected
  · intro y hy
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Positive witness: the unit interval $[0, 1]$ is a Peano continuum. -/
theorem isPeanoContinuum_unitInterval : IsPeanoContinuum unitInterval :=
  ⟨inferInstance, inferInstance, locallyConnectedSpace_unitInterval, inferInstance⟩

/-- Positive witness: the unit circle $S^1$ is a Peano continuum. -/
theorem isPeanoContinuum_circle : IsPeanoContinuum Circle :=
  ⟨inferInstance, inferInstance, TauCeti.locallyConnectedSpace_circle, inferInstance⟩

/-- Negative witness: the discrete two-point space `Bool` is not a Peano continuum. -/
theorem not_isPeanoContinuum_bool : ¬ IsPeanoContinuum Bool := by
  intro h
  have := h.connectedSpace
  rcases isClopen_iff.mp (isClopen_discrete ({true} : Set Bool)) with hempty | huniv
  · exact Set.singleton_nonempty true |>.ne_empty hempty
  · have hmem : false ∈ ({true} : Set Bool) := huniv ▸ Set.mem_univ false
    simp at hmem

end TopologicalSpace

namespace Dynamics

section TopologicalContractivity

open scoped NNReal

/-- A family $f : \iota \to X \to X$ on a pseudometric space $X$ is *topologically contractive* if
for every $\varepsilon > 0$ there exists $n \ge 1$ such that every $n$-fold composition
$f_{w_0} \circ \dots \circ f_{w_{n-1}}(X)$ has extended diameter strictly less than
$\varepsilon$. -/
@[expose] def IsTopologicallyContractive {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (f : ι → X → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧
    ∀ w : Fin n → ι,
      Metric.ediam (Dynamics.evalUnaryWord f w '' Set.univ) < ENNReal.ofReal ε

lemma isTopologicallyContractive_def {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (f : ι → X → X) :
    IsTopologicallyContractive f =
      (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧
        ∀ w : Fin n → ι,
          Metric.ediam (Dynamics.evalUnaryWord f w '' Set.univ) < ENNReal.ofReal ε) := rfl

@[simp, grind =] lemma isTopologicallyContractive_iff {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} {f : ι → X → X} :
    IsTopologicallyContractive f ↔
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧
        ∀ w : Fin n → ι,
          Metric.ediam (Dynamics.evalUnaryWord f w '' Set.univ) < ENNReal.ofReal ε := Iff.rfl

/-- If the identity map from $(X, d_1)$ to $(X, d_2)$ is uniformly continuous, then topological
contractivity transfers from $d_1$ to $d_2$. -/
theorem IsTopologicallyContractive.of_uniformContinuous_id {X : Type*} {ι : Type*}
    {f : ι → X → X} {d₁ d₂ : PseudoMetricSpace X}
    (huc : @UniformContinuous X X d₁.toUniformSpace d₂.toUniformSpace id)
    (h : @IsTopologicallyContractive X d₁ ι f) :
    @IsTopologicallyContractive X d₂ ι f := by
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := (@Metric.uniformContinuous_iff X X d₁ d₂ id).mp huc (ε / 2) (half_pos hε)
  obtain ⟨n, hn, hdiam⟩ := h δ hδ
  refine ⟨n, hn, fun w ↦ ?_⟩
  have hle : @Metric.ediam X d₂.toEDist (evalUnaryWord f w '' Set.univ) ≤
      ENNReal.ofReal (ε / 2) := by
    refine @Metric.ediam_le_of_forall_dist_le X (evalUnaryWord f w '' Set.univ) d₂ (ε / 2)
      fun a ha b hb ↦ ?_
    have hed1 : @edist X d₁.toEDist a b < ENNReal.ofReal δ :=
      lt_of_le_of_lt
        (@Metric.edist_le_ediam_of_mem X (evalUnaryWord f w '' Set.univ) a b
          d₁.toUniformSpace.toTopologicalSpace
          d₁.toPseudoEMetricSpace.toWeakPseudoEMetricSpace ha hb)
        (hdiam w)
    have hd1 : @dist X d₁.toDist a b < δ := by
      rwa [@edist_dist X d₁, ENNReal.ofReal_lt_ofReal_iff hδ] at hed1
    exact le_of_lt (hdist hd1)
  exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))

private lemma lipschitzWith_evalUnaryWord {X : Type*} [PseudoEMetricSpace X] {ι : Type*}
    {f : ι → X → X} {r : ℝ≥0} (hf : ∀ i : ι, LipschitzWith r (f i)) :
    ∀ {n : ℕ} (w : Fin n → ι), LipschitzWith (r ^ n) (evalUnaryWord f w)
  | 0, _ => LipschitzWith.id
  | n + 1, w => by
    rw [evalUnaryWord_succ_def, pow_succ']
    exact (hf (w 0)).comp (lipschitzWith_evalUnaryWord hf (Fin.tail w))

/-- Every hyperbolic IFS with contraction factor $r < 1$ on a bounded pseudometric space is
topologically contractive. -/
theorem isTopologicallyContractive_of_lipschitzWith {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    {f : ι → X → X} {r : ℝ≥0} (hr : r < 1) (hf : ∀ i : ι, LipschitzWith r (f i))
    (hb : Bornology.IsBounded (Set.univ : Set X)) :
    IsTopologicallyContractive f := by
  intro ε hε
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
  have hr_lt_one : (r : ℝ) < 1 := hr
  have htend : Filter.Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n * Metric.diam (Set.univ : Set X))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).mul_const
      (Metric.diam (Set.univ : Set X))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨max N 1, le_max_right N 1, fun w ↦ ?_⟩
  have hdiam_le : Metric.ediam (evalUnaryWord f w '' Set.univ) ≤
      ENNReal.ofReal ((r : ℝ) ^ max N 1 * Metric.diam (Set.univ : Set X)) := by
    refine Metric.ediam_le_of_forall_dist_le fun a ha b hb_mem ↦ ?_
    obtain ⟨x, _, rfl⟩ := ha
    obtain ⟨y, _, rfl⟩ := hb_mem
    calc dist (evalUnaryWord f w x) (evalUnaryWord f w y)
        ≤ ((r ^ max N 1 : ℝ≥0) : ℝ) * dist x y := (lipschitzWith_evalUnaryWord hf w).dist_le_mul x y
      _ = (r : ℝ) ^ max N 1 * dist x y := by push_cast; rfl
      _ ≤ (r : ℝ) ^ max N 1 * Metric.diam (Set.univ : Set X) :=
          mul_le_mul_of_nonneg_left
            (Metric.dist_le_diam_of_mem hb (Set.mem_univ x) (Set.mem_univ y))
            (pow_nonneg hr_nonneg _)
  exact lt_of_le_of_lt hdiam_le
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (hN (max N 1) (le_max_left N 1)))

end TopologicalContractivity

section TopologicalFractal

/-- A topological space $X$ is a *topological fractal* (Hata 1985) if it is metrizable and
compact and there exists a finite nonempty family $f_0, \dots, f_{n-1} : X \to X$ ($n \ge 1$) of
continuous self-maps covering $X$ ($\bigcup_{i} f_i(X) = X$) that is topologically contractive
with respect to every compatible metric on $X$. -/
@[expose] def IsTopologicalFractal (X : Type*) [TopologicalSpace X] : Prop :=
  TopologicalSpace.MetrizableSpace X ∧ CompactSpace X ∧
    ∃ (n : ℕ) (f : Fin n → X → X), 0 < n ∧ (∀ i, Continuous (f i)) ∧
      (⋃ i, Set.range (f i)) = Set.univ ∧
      ∀ (d : MetricSpace X),
        d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› →
          @Dynamics.IsTopologicallyContractive X d.toPseudoMetricSpace (Fin n) f

lemma isTopologicalFractal_def (X : Type*) [TopologicalSpace X] :
    IsTopologicalFractal X =
      (TopologicalSpace.MetrizableSpace X ∧ CompactSpace X ∧
        ∃ (n : ℕ) (f : Fin n → X → X), 0 < n ∧ (∀ i, Continuous (f i)) ∧
          (⋃ i, Set.range (f i)) = Set.univ ∧
          ∀ (d : MetricSpace X),
            d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› →
              @Dynamics.IsTopologicallyContractive X d.toPseudoMetricSpace (Fin n) f) := rfl

@[simp, grind =] lemma isTopologicalFractal_iff {X : Type*} [TopologicalSpace X] :
    IsTopologicalFractal X ↔
      TopologicalSpace.MetrizableSpace X ∧ CompactSpace X ∧
        ∃ (n : ℕ) (f : Fin n → X → X), 0 < n ∧ (∀ i, Continuous (f i)) ∧
          (⋃ i, Set.range (f i)) = Set.univ ∧
          ∀ (d : MetricSpace X),
            d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› →
              @Dynamics.IsTopologicallyContractive X d.toPseudoMetricSpace (Fin n) f := Iff.rfl

/-- On a compact metric space $X$, any finite nonempty surjective family of continuous self-maps
that is topologically contractive with respect to the given metric witnesses that $X$ is a
topological fractal. -/
theorem isTopologicalFractal_of_metricSpace {X : Type*} [mX : MetricSpace X]
    [hcomp : CompactSpace X] {n : ℕ} (hn : 0 < n) (f : Fin n → X → X)
    (hf_cont : ∀ i, Continuous (f i)) (hf_cov : (⋃ i, Set.range (f i)) = Set.univ)
    (hf_tc : IsTopologicallyContractive f) :
    IsTopologicalFractal X := by
  refine ⟨inferInstance, hcomp, n, f, hn, hf_cont, hf_cov, fun d hd ↦ ?_⟩
  have hcont_id : @Continuous X X mX.toUniformSpace.toTopologicalSpace
      d.toUniformSpace.toTopologicalSpace id :=
    hd ▸ @continuous_id X d.toUniformSpace.toTopologicalSpace
  have huc : @UniformContinuous X X mX.toUniformSpace d.toUniformSpace id :=
    @CompactSpace.uniformContinuous_of_continuous X X mX.toUniformSpace d.toUniformSpace hcomp id
      hcont_id
  exact hf_tc.of_uniformContinuous_id huc

private lemma evalUnaryWord_conj {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) {ι : Type*} (f : ι → A → A) :
    ∀ {k : ℕ} (w : Fin k → ι) (y : B),
      evalUnaryWord (fun i b ↦ e (f i (e.symm b))) w y = e (evalUnaryWord f w (e.symm y))
  | 0, _, y => by simp
  | k + 1, w, y => by
    simp only [evalUnaryWord_succ]
    rw [evalUnaryWord_conj e f (Fin.tail w) y, e.symm_apply_apply]

private lemma ediam_induced_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (g : A ≃ₜ B) (dB : MetricSpace B) (S : Set A) :
    @Metric.ediam B dB.toEDist (g '' S) =
      @Metric.ediam A (dB.induced g g.injective).toEDist S := by
  let dA := dB.induced g g.injective
  refine le_antisymm ?_ ?_
  · refine @Metric.ediam_le B (g '' S) dB.toUniformSpace.toTopologicalSpace
      dB.toPseudoEMetricSpace.toWeakPseudoEMetricSpace (@Metric.ediam A dA.toEDist S) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact @Metric.edist_le_ediam_of_mem A S x y dA.toUniformSpace.toTopologicalSpace
      dA.toPseudoEMetricSpace.toWeakPseudoEMetricSpace hx hy
  · refine @Metric.ediam_le A S dA.toUniformSpace.toTopologicalSpace
      dA.toPseudoEMetricSpace.toWeakPseudoEMetricSpace (@Metric.ediam B dB.toEDist (g '' S)) ?_
    intro x hx y hy
    exact @Metric.edist_le_ediam_of_mem B (g '' S) (g x) (g y) dB.toUniformSpace.toTopologicalSpace
      dB.toPseudoEMetricSpace.toWeakPseudoEMetricSpace ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private lemma isTopologicalFractal_of_homeomorph {A B : Type*} [tA : TopologicalSpace A]
    [tB : TopologicalSpace B] (g : A ≃ₜ B) (hA : IsTopologicalFractal A) :
    IsTopologicalFractal B := by
  have := hA.1
  have := hA.2.1
  obtain ⟨n, f, hn, hf_cont, hf_cov, hf_tc⟩ := hA.2.2
  have hcompB : CompactSpace B := g.compactSpace
  refine ⟨g.symm.isEmbedding.metrizableSpace, hcompB, n,
    fun i y ↦ g (f i (g.symm y)), hn,
    fun i ↦ g.continuous.comp ((hf_cont i).comp g.symm.continuous), ?_, fun dB hdB ↦ ?_⟩
  · ext y; constructor
    · intro _; exact Set.mem_univ y
    · intro _
      have hx : g.symm y ∈ ⋃ i, Set.range (f i) := hf_cov.symm ▸ Set.mem_univ (g.symm y)
      obtain ⟨i, x, hix⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨i, g x, ?_⟩
      dsimp only
      rw [g.symm_apply_apply, hix, g.apply_symm_apply]
  · let dA : MetricSpace A := dB.induced g g.injective
    have hdA : dA.toUniformSpace.toTopologicalSpace = tA := by
      change TopologicalSpace.induced g dB.toUniformSpace.toTopologicalSpace = tA
      rw [hdB, ← g.isInducing.eq_induced]
    intro ε hε
    obtain ⟨k, hk, hdiam⟩ := hf_tc dA hdA ε hε
    refine ⟨k, hk, fun w ↦ ?_⟩
    have himg : evalUnaryWord (fun i y ↦ g (f i (g.symm y))) w '' Set.univ =
        g '' (evalUnaryWord f w '' Set.univ) := by
      ext y; constructor
      · rintro ⟨b, _, rfl⟩
        rw [evalUnaryWord_conj]
        exact ⟨evalUnaryWord f w (g.symm b), ⟨g.symm b, Set.mem_univ _, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, _, rfl⟩, rfl⟩
        refine ⟨g a, Set.mem_univ _, ?_⟩
        rw [evalUnaryWord_conj, g.symm_apply_apply]
    rw [himg, ediam_induced_image g dB (evalUnaryWord f w '' Set.univ)]
    exact hdiam w

/-- Being a topological fractal is invariant under homeomorphism. -/
theorem _root_.Homeomorph.isTopologicalFractal_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsTopologicalFractal X ↔ IsTopologicalFractal Y :=
  ⟨isTopologicalFractal_of_homeomorph e, isTopologicalFractal_of_homeomorph e.symm⟩

end TopologicalFractal

section WitnessingNumber

/-- The *witnessing number* (minimal IFS cardinality) of a topological fractal $X$ is the least
positive integer $n$ admitting a continuous surjective topologically contractive family
$f : \mathrm{Fin}\,n \to X \to X$, and $0$ if $X$ is not a topological fractal. -/
@[expose] noncomputable def witnessingNumber (X : Type*) [TopologicalSpace X] : ℕ :=
  @dite _ (IsTopologicalFractal X) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h.2.2) (fun _ ↦ 0)

lemma witnessingNumber_def (X : Type*) [TopologicalSpace X] :
    witnessingNumber X =
      @dite _ (IsTopologicalFractal X) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h.2.2) (fun _ ↦ 0) := rfl

/-- Every topological fractal has strictly positive witnessing number. -/
theorem witnessingNumber_pos_of_isTopologicalFractal {X : Type*} [TopologicalSpace X]
    (h : IsTopologicalFractal X) : 0 < witnessingNumber X := by
  classical
  rw [witnessingNumber_def, dite_eq_left h]
  obtain ⟨_, hn_pos, _⟩ := Nat.find_spec h.2.2
  exact hn_pos

/-- Any witnessing family of size $n$ bounds `Dynamics.witnessingNumber X` from above by $n$. -/
theorem witnessingNumber_le_of_witness {X : Type*} [TopologicalSpace X] {n : ℕ}
    (hn : 0 < n) (f : Fin n → X → X) (hf_cont : ∀ i, Continuous (f i))
    (hf_cov : (⋃ i, Set.range (f i)) = Set.univ)
    (hf_tc : ∀ (d : MetricSpace X),
      d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› →
        @Dynamics.IsTopologicallyContractive X d.toPseudoMetricSpace (Fin n) f) :
    witnessingNumber X ≤ n := by
  classical
  by_cases h : IsTopologicalFractal X
  · rw [witnessingNumber_def, dite_eq_left h]
    exact Nat.find_min' h.2.2 ⟨f, hn, hf_cont, hf_cov, hf_tc⟩
  · rw [witnessingNumber_def, dite_eq_right h]
    exact Nat.zero_le n

/-- Lower bound characterization for `Dynamics.witnessingNumber X`: if $X$ is a topological fractal
and no $k < m$ admits a valid witnessing family, then $m \le \text{witnessingNumber } X$. -/
theorem le_witnessingNumber {X : Type*} [TopologicalSpace X] (h : IsTopologicalFractal X)
    {m : ℕ}
    (hm : ∀ k < m, ¬ ∃ (f : Fin k → X → X), 0 < k ∧
      (∀ i, Continuous (f i)) ∧ (⋃ i, Set.range (f i)) = Set.univ ∧
      ∀ (d : MetricSpace X),
        d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› →
          @Dynamics.IsTopologicallyContractive X d.toPseudoMetricSpace (Fin k) f) :
    m ≤ witnessingNumber X := by
  classical
  rw [witnessingNumber_def, dite_eq_left h]
  exact (Nat.le_find_iff h.2.2 m).mpr hm

private lemma witnessingNumber_le_of_homeomorph {A B : Type*} [tA : TopologicalSpace A]
    [tB : TopologicalSpace B] (g : A ≃ₜ B) (hA : IsTopologicalFractal A) :
    witnessingNumber B ≤ witnessingNumber A := by
  classical
  have hspec := Nat.find_spec hA.2.2
  have hn_eq : Nat.find hA.2.2 = witnessingNumber A := by
    rw [witnessingNumber_def, dite_eq_left hA]
  generalize Nat.find hA.2.2 = n at hspec hn_eq
  subst hn_eq
  obtain ⟨f, hn_pos, hf_cont, hf_cov, hf_tc⟩ := hspec
  refine witnessingNumber_le_of_witness hn_pos (fun i y ↦ g (f i (g.symm y)))
    (fun i ↦ g.continuous.comp ((hf_cont i).comp g.symm.continuous)) ?_ fun dB hdB ↦ ?_
  · ext y; constructor
    · intro _; exact Set.mem_univ y
    · intro _
      have hx : g.symm y ∈ ⋃ i, Set.range (f i) := hf_cov.symm ▸ Set.mem_univ (g.symm y)
      obtain ⟨i, x, hix⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨i, g x, ?_⟩
      dsimp only
      rw [g.symm_apply_apply, hix, g.apply_symm_apply]
  · let dA : MetricSpace A := dB.induced g g.injective
    have hdA : dA.toUniformSpace.toTopologicalSpace = tA := by
      change TopologicalSpace.induced g dB.toUniformSpace.toTopologicalSpace = tA
      rw [hdB, ← g.isInducing.eq_induced]
    intro ε hε
    obtain ⟨k, hk, hdiam⟩ := hf_tc dA hdA ε hε
    refine ⟨k, hk, fun w ↦ ?_⟩
    have himg : evalUnaryWord (fun i y ↦ g (f i (g.symm y))) w '' Set.univ =
        g '' (evalUnaryWord f w '' Set.univ) := by
      ext y; constructor
      · rintro ⟨b, _, rfl⟩
        rw [evalUnaryWord_conj]
        exact ⟨evalUnaryWord f w (g.symm b), ⟨g.symm b, Set.mem_univ _, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, _, rfl⟩, rfl⟩
        refine ⟨g a, Set.mem_univ _, ?_⟩
        rw [evalUnaryWord_conj, g.symm_apply_apply]
    rw [himg, ediam_induced_image g dB (evalUnaryWord f w '' Set.univ)]
    exact hdiam w

/-- The witnessing number of a topological space is a homeomorphism invariant. -/
theorem _root_.Homeomorph.witnessingNumber_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : witnessingNumber X = witnessingNumber Y := by
  classical
  by_cases hX : IsTopologicalFractal X
  · have hY : IsTopologicalFractal Y := e.isTopologicalFractal_iff.mp hX
    exact le_antisymm (witnessingNumber_le_of_homeomorph e.symm hY)
      (witnessingNumber_le_of_homeomorph e hX)
  · have hY : ¬ IsTopologicalFractal Y := mt e.isTopologicalFractal_iff.mpr hX
    rw [witnessingNumber_def, dite_eq_right hX, witnessingNumber_def, dite_eq_right hY]

private lemma image_evalUnaryWord_const_zero_eq_univ {X : Type*} (f : Fin 1 → X → X)
    (hsurj : Set.range (f 0) = Set.univ) :
    ∀ k : ℕ, evalUnaryWord f (fun _ : Fin k ↦ (0 : Fin 1)) '' Set.univ = Set.univ
  | 0 => by simp [evalUnaryWord_zero_def]
  | k + 1 => by
    have htail : Fin.tail (fun _ : Fin (k + 1) ↦ (0 : Fin 1)) =
        (fun _ : Fin k ↦ (0 : Fin 1)) := rfl
    ext y; constructor
    · intro _; exact Set.mem_univ y
    · intro _
      have hsurj' : Function.Surjective (f 0) := Set.range_eq_univ.mp hsurj
      obtain ⟨z, rfl⟩ := hsurj' y
      have hz : z ∈ evalUnaryWord f (fun _ : Fin k ↦ (0 : Fin 1)) '' Set.univ := by
        rw [image_evalUnaryWord_const_zero_eq_univ f hsurj k]; exact Set.mem_univ z
      obtain ⟨x, _, rfl⟩ := hz
      refine ⟨x, Set.mem_univ x, ?_⟩
      rw [evalUnaryWord_succ, htail]

/-- Every nontrivial topological fractal requires at least $2$ maps in any witnessing family. -/
theorem two_le_witnessingNumber_of_nontrivial {X : Type*} [TopologicalSpace X]
    (h : IsTopologicalFractal X) [Nontrivial X] : 2 ≤ witnessingNumber X := by
  classical
  by_contra hlt
  have hpos : 0 < witnessingNumber X := witnessingNumber_pos_of_isTopologicalFractal h
  have hone : witnessingNumber X = 1 := by omega
  have hspec := Nat.find_spec h.2.2
  have hn_eq : Nat.find h.2.2 = 1 := by
    rw [witnessingNumber_def, dite_eq_left h] at hone; exact hone
  generalize Nat.find h.2.2 = n at hspec hn_eq
  subst hn_eq
  obtain ⟨f, _, _, hf_cov, hf_tc⟩ := hspec
  have hsurj : Set.range (f 0) = Set.univ := by
    ext z
    have hz : z ∈ ⋃ i : Fin 1, Set.range (f i) := hf_cov.symm ▸ Set.mem_univ z
    simpa using hz
  have := (isTopologicalFractal_iff.mp h).1
  let d : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hd : d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› := rfl
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hdist_pos : 0 < @dist X d.toDist x y := (@dist_pos X d x y).mpr hxy
  obtain ⟨k, _, hdiam⟩ := hf_tc d hd (@dist X d.toDist x y) hdist_pos
  have hdiam_k := hdiam (fun _ : Fin k ↦ (0 : Fin 1))
  rw [image_evalUnaryWord_const_zero_eq_univ f hsurj k] at hdiam_k
  have hed_le : @edist X d.toEDist x y ≤ @Metric.ediam X d.toEDist Set.univ :=
    @Metric.edist_le_ediam_of_mem X Set.univ x y d.toUniformSpace.toTopologicalSpace
      d.toPseudoEMetricSpace.toWeakPseudoEMetricSpace (Set.mem_univ x) (Set.mem_univ y)
  have hed_lt : @edist X d.toEDist x y < ENNReal.ofReal (@dist X d.toDist x y) :=
    lt_of_le_of_lt hed_le hdiam_k
  rw [@edist_dist X d.toPseudoMetricSpace] at hed_lt
  exact lt_irrefl _ hed_lt

end WitnessingNumber

section HataConjecture

/-- **Hata's Conjecture** (M. Hata, *Japan J. Appl. Math.* 2(2), 1985, 381–414): every Peano
continuum is a topological fractal. -/
@[expose] def HataConjecture : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    TopologicalSpace.IsPeanoContinuum X → Dynamics.IsTopologicalFractal X

lemma hataConjecture_def :
    HataConjecture.{u} =
      (∀ (X : Type u) [TopologicalSpace X],
        TopologicalSpace.IsPeanoContinuum X → Dynamics.IsTopologicalFractal X) := rfl

@[simp, grind =] lemma hataConjecture_iff :
    HataConjecture.{u} ↔
      ∀ (X : Type u) [TopologicalSpace X],
        TopologicalSpace.IsPeanoContinuum X → Dynamics.IsTopologicalFractal X := Iff.rfl

end HataConjecture

section NonexpandingMetric

open scoped NNReal

/-- Hata's supremum-over-words distance $d^*(x, y) := \sup_{w} d(f_w(x), f_w(y))$ associated to a
map family $f : \iota \to X \to X$ on a pseudometric space $X$. -/
@[expose] noncomputable def nonexpandingDist {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (f : ι → X → X) (x y : X) : ℝ :=
  ⨆ w : Σ n : ℕ, Fin n → ι, dist (Dynamics.evalUnaryWord f w.2 x) (Dynamics.evalUnaryWord f w.2 y)

lemma nonexpandingDist_def {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (f : ι → X → X) (x y : X) :
    nonexpandingDist f x y =
      ⨆ w : Σ n : ℕ, Fin n → ι,
        dist (Dynamics.evalUnaryWord f w.2 x) (Dynamics.evalUnaryWord f w.2 y) := rfl

private lemma bddAbove_range_dist_evalUnaryWord {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {ι : Type*} (f : ι → X → X) (x y : X) :
    BddAbove (Set.range fun w : Σ n : ℕ, Fin n → ι ↦
      dist (evalUnaryWord f w.2 x) (evalUnaryWord f w.2 y)) := by
  refine ⟨Metric.diam (Set.univ : Set X), ?_⟩
  rintro _ ⟨w, rfl⟩
  exact Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
    (Set.mem_univ _) (Set.mem_univ _)

private lemma dist_le_nonexpandingDist {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {ι : Type*} (f : ι → X → X) (x y : X) :
    dist x y ≤ nonexpandingDist f x y := by
  have h0 : dist (evalUnaryWord f (⟨0, Fin.elim0⟩ : Σ n : ℕ, Fin n → ι).2 x)
      (evalUnaryWord f (⟨0, Fin.elim0⟩ : Σ n : ℕ, Fin n → ι).2 y) = dist x y := rfl
  rw [← h0, nonexpandingDist_def]
  exact le_ciSup (bddAbove_range_dist_evalUnaryWord f x y) ⟨0, Fin.elim0⟩

private lemma nonexpandingDist_self {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (f : ι → X → X) (x : X) : nonexpandingDist f x x = 0 := by
  have : Nonempty (Σ n : ℕ, Fin n → ι) := ⟨⟨0, Fin.elim0⟩⟩
  simp [nonexpandingDist_def]

private lemma nonexpandingDist_comm {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (f : ι → X → X) (x y : X) : nonexpandingDist f x y = nonexpandingDist f y x := by
  simp only [nonexpandingDist_def]
  exact iSup_congr fun w ↦ dist_comm _ _

private lemma nonexpandingDist_triangle {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {ι : Type*} (f : ι → X → X) (x y z : X) :
    nonexpandingDist f x z ≤ nonexpandingDist f x y + nonexpandingDist f y z := by
  have : Nonempty (Σ n : ℕ, Fin n → ι) := ⟨⟨0, Fin.elim0⟩⟩
  rw [nonexpandingDist_def]
  refine ciSup_le fun w ↦ ?_
  calc dist (evalUnaryWord f w.2 x) (evalUnaryWord f w.2 z)
      ≤ dist (evalUnaryWord f w.2 x) (evalUnaryWord f w.2 y) +
          dist (evalUnaryWord f w.2 y) (evalUnaryWord f w.2 z) := dist_triangle _ _ _
    _ ≤ nonexpandingDist f x y + nonexpandingDist f y z :=
        add_le_add (le_ciSup (bddAbove_range_dist_evalUnaryWord f x y) w)
          (le_ciSup (bddAbove_range_dist_evalUnaryWord f y z) w)

private lemma eq_of_nonexpandingDist_eq_zero {X : Type*} [MetricSpace X] [CompactSpace X]
    {ι : Type*} {f : ι → X → X} {x y : X} (h : nonexpandingDist f x y = 0) : x = y := by
  have hle : dist x y ≤ 0 := h ▸ dist_le_nonexpandingDist f x y
  exact eq_of_dist_eq_zero (le_antisymm hle dist_nonneg)

private lemma continuous_evalUnaryWord {X : Type*} [TopologicalSpace X] {ι : Type*}
    {f : ι → X → X} (hf : ∀ i, Continuous (f i)) :
    ∀ {n : ℕ} (w : Fin n → ι), Continuous (evalUnaryWord f w)
  | 0, _ => continuous_id
  | n + 1, w => by
    rw [evalUnaryWord_succ_def]
    exact (hf (w 0)).comp (continuous_evalUnaryWord hf (Fin.tail w))

private lemma evalUnaryWord_congr {X : Type*} {ι : Type*} (f : ι → X → X) {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) (w₁ : Fin k₁ → ι) (w₂ : Fin k₂ → ι)
    (hw : ∀ i : Fin k₁, w₁ i = w₂ (Fin.cast hk i)) (x : X) :
    evalUnaryWord f w₁ x = evalUnaryWord f w₂ x := by
  subst hk
  have : w₁ = w₂ := funext hw
  subst this
  rfl

private lemma evalUnaryWord_eq_prefix_suffix {X : Type*} {ι : Type*} (f : ι → X → X) :
    ∀ {N m : ℕ} (hNm : N ≤ m) (u : Fin m → ι) (x : X),
      evalUnaryWord f u x =
        evalUnaryWord f (fun i : Fin N ↦ u (Fin.castLE hNm i))
          (evalUnaryWord f (fun j : Fin (m - N) ↦ u ⟨N + j, by omega⟩) x)
  | 0, m, _, u, x => by
    rw [evalUnaryWord_zero]
    exact evalUnaryWord_congr f (Nat.sub_zero m).symm u _ (fun i ↦ by congr 1; ext; simp) x
  | N + 1, m, hNm, u, x => by
    have hm : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨k, rfl⟩ := hm
    rw [evalUnaryWord_succ, evalUnaryWord_succ]
    congr 1
    have hNk : N ≤ k := Nat.succ_le_succ_iff.mp hNm
    rw [evalUnaryWord_eq_prefix_suffix f hNk (Fin.tail u) x]
    congr 1
    exact evalUnaryWord_congr f (Nat.succ_sub_succ k N).symm _ _
      (fun j ↦ by
        simp only [Fin.tail, Fin.val_cast]
        congr 1
        ext
        dsimp
        omega) x

private lemma nonexpandingDist_isOpen_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    {ι : Type*} [Finite ι] {f : ι → X → X} (hf_cont : ∀ i, Continuous (f i))
    (hf_tc : IsTopologicallyContractive f) (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, nonexpandingDist f x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs x hx
    refine ⟨ε, hε, fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩
    rw [dist_comm]
    exact lt_of_le_of_lt (dist_le_nonexpandingDist f x y) hy
  · intro h
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨ε, hε, hy_mem⟩ := h x hx
    obtain ⟨N, hN_pos, hdiam⟩ := hf_tc (ε / 2) (half_pos hε)
    have huc : ∀ p : Σ m : Fin N, Fin m → ι, UniformContinuous (evalUnaryWord f p.2) :=
      fun p ↦ CompactSpace.uniformContinuous_of_continuous (continuous_evalUnaryWord hf_cont p.2)
    choose δ hδ_pos hδ_spec using fun p : Σ m : Fin N, Fin m → ι ↦
      Metric.uniformContinuous_iff.mp (huc p) (ε / 2) (half_pos hε)
    have : Fintype (Σ m : Fin N, Fin m → ι) := Fintype.ofFinite _
    have : Nonempty (Σ m : Fin N, Fin m → ι) := ⟨⟨⟨0, hN_pos⟩, Fin.elim0⟩⟩
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hδ_pos p
    refine ⟨δ₀, hδ₀_pos, fun y hy_ball ↦ hy_mem y ?_⟩
    have hy_dist : dist x y < δ₀ := by rw [dist_comm]; exact Metric.mem_ball.mp hy_ball
    have : Nonempty (Σ n : ℕ, Fin n → ι) := ⟨⟨0, Fin.elim0⟩⟩
    have hle_half : nonexpandingDist f x y ≤ ε / 2 := by
      rw [nonexpandingDist_def]
      refine ciSup_le fun w ↦ ?_
      by_cases hw : w.1 < N
      · let p : Σ m : Fin N, Fin m → ι := ⟨⟨w.1, hw⟩, w.2⟩
        have hlt : dist x y < δ p :=
          lt_of_lt_of_le hy_dist (Finset.inf'_le δ (Finset.mem_univ p))
        exact le_of_lt (hδ_spec p hlt)
      · have hNw : N ≤ w.1 := Nat.not_lt.mp hw
        let u₀ : Fin N → ι := fun i ↦ w.2 (Fin.castLE hNw i)
        let u₁ : Fin (w.1 - N) → ι := fun j ↦ w.2 ⟨N + j, by omega⟩
        have hx_mem : evalUnaryWord f w.2 x ∈ evalUnaryWord f u₀ '' Set.univ :=
          ⟨evalUnaryWord f u₁ x, Set.mem_univ _, (evalUnaryWord_eq_prefix_suffix f hNw w.2 x).symm⟩
        have hy_mem_img : evalUnaryWord f w.2 y ∈ evalUnaryWord f u₀ '' Set.univ :=
          ⟨evalUnaryWord f u₁ y, Set.mem_univ _, (evalUnaryWord_eq_prefix_suffix f hNw w.2 y).symm⟩
        have hed_lt : edist (evalUnaryWord f w.2 x) (evalUnaryWord f w.2 y) <
            ENNReal.ofReal (ε / 2) :=
          lt_of_le_of_lt (Metric.edist_le_ediam_of_mem hx_mem hy_mem_img) (hdiam u₀)
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hε)] at hed_lt
        exact le_of_lt hed_lt
    linarith

/-- Hata's topologically equivalent metric $d^*$ on a compact metric space $X$ making every
branch $f_i$ of a topologically contractive continuous family $1$-Lipschitz. -/
@[instance_reducible] noncomputable def nonexpandingMetricSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] {ι : Type*} [Finite ι] {f : ι → X → X}
    (hf_cont : ∀ i, Continuous (f i)) (hf_tc : IsTopologicallyContractive f) :
    MetricSpace X :=
  MetricSpace.ofDistTopology (nonexpandingDist f) (nonexpandingDist_self f)
    (nonexpandingDist_comm f) (nonexpandingDist_triangle f)
    (nonexpandingDist_isOpen_iff hf_cont hf_tc) (fun _ _ ↦ eq_of_nonexpandingDist_eq_zero)

private lemma dist_nonexpandingMetricSpace {X : Type*} [mX : MetricSpace X]
    [CompactSpace X] {ι : Type*} [Finite ι] {f : ι → X → X}
    (hf_cont : ∀ i, Continuous (f i)) (hf_tc : IsTopologicallyContractive f) (u v : X) :
    @dist X (nonexpandingMetricSpace hf_cont hf_tc).toDist u v =
      @nonexpandingDist X mX.toPseudoMetricSpace ι f u v :=
  rfl

/-- The topology induced by `Dynamics.nonexpandingMetricSpace` coincides with the original
topology on $X$. -/
theorem nonexpandingMetricSpace_toTopologicalSpace {X : Type*} [mX : MetricSpace X]
    [CompactSpace X] {ι : Type*} [Finite ι] {f : ι → X → X}
    (hf_cont : ∀ i, Continuous (f i)) (hf_tc : IsTopologicallyContractive f) :
    (nonexpandingMetricSpace hf_cont hf_tc).toUniformSpace.toTopologicalSpace =
      mX.toUniformSpace.toTopologicalSpace := by
  refine TopologicalSpace.ext (funext fun s ↦ propext ?_)
  let ρ := nonexpandingMetricSpace hf_cont hf_tc
  conv_lhs => rw [@Metric.isOpen_iff X ρ.toPseudoMetricSpace s]
  conv_rhs => rw [@nonexpandingDist_isOpen_iff X mX ‹CompactSpace X› ι ‹Finite ι› f hf_cont hf_tc s]
  have hdist_eq : ∀ u v : X,
      @dist X ρ.toDist u v = @nonexpandingDist X mX.toPseudoMetricSpace ι f u v := fun _ _ ↦ rfl
  constructor
  · intro h x hx
    obtain ⟨ε, hε, hb⟩ := h x hx
    refine ⟨ε, hε, fun y hy ↦ hb ((@Metric.mem_ball X ρ.toPseudoMetricSpace x y ε).mpr ?_)⟩
    rw [hdist_eq, @nonexpandingDist_comm X mX.toPseudoMetricSpace]
    exact hy
  · intro h x hx
    obtain ⟨ε, hε, hb⟩ := h x hx
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    have hy' : @dist X ρ.toDist y x < ε :=
      (@Metric.mem_ball X ρ.toPseudoMetricSpace x y ε).mp hy
    rw [hdist_eq, @nonexpandingDist_comm X mX.toPseudoMetricSpace] at hy'
    exact hb y hy'

private def appendWord {ι : Type*} {n : ℕ} (w : Fin n → ι) (i : ι) : Fin (n + 1) → ι :=
  fun j ↦ if h : j.1 < n then w ⟨j.1, h⟩ else i

private lemma evalUnaryWord_appendWord {X : Type*} {ι : Type*} (f : ι → X → X) :
    ∀ {n : ℕ} (w : Fin n → ι) (i : ι) (x : X),
      evalUnaryWord f (appendWord w i) x = evalUnaryWord f w (f i x)
  | 0, w, i, x => by
    rw [evalUnaryWord_succ, evalUnaryWord_zero, evalUnaryWord_zero]
    simp [appendWord]
  | n + 1, w, i, x => by
    rw [evalUnaryWord_succ, evalUnaryWord_succ]
    have h0 : appendWord w i 0 = w 0 := by simp [appendWord]
    have htail : Fin.tail (appendWord w i) = appendWord (Fin.tail w) i := by
      ext j
      simp only [Fin.tail, appendWord, Fin.val_succ, Nat.add_lt_add_iff_right]
      split_ifs <;> rfl
    rw [h0, htail]
    congr 1
    exact evalUnaryWord_appendWord f (Fin.tail w) i x

/-- Every map $f_i$ is $1$-Lipschitz with respect to `Dynamics.nonexpandingMetricSpace`. -/
theorem lipschitzWith_nonexpandingMetricSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    {ι : Type*} [Finite ι] {f : ι → X → X}
    (hf_cont : ∀ i, Continuous (f i)) (hf_tc : IsTopologicallyContractive f) (i : ι) :
    @LipschitzWith X X
      (nonexpandingMetricSpace hf_cont hf_tc).toPseudoEMetricSpace
      (nonexpandingMetricSpace hf_cont hf_tc).toPseudoEMetricSpace 1 (f i) := by
  refine @LipschitzWith.of_dist_le_mul X X
    (nonexpandingMetricSpace hf_cont hf_tc).toPseudoMetricSpace
    (nonexpandingMetricSpace hf_cont hf_tc).toPseudoMetricSpace 1 (f i) fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_nonexpandingMetricSpace, dist_nonexpandingMetricSpace]
  have : Nonempty (Σ n : ℕ, Fin n → ι) := ⟨⟨0, Fin.elim0⟩⟩
  refine ciSup_le fun w ↦ ?_
  let w' : Σ n : ℕ, Fin n → ι := ⟨w.1 + 1, appendWord w.2 i⟩
  have h1 : dist (evalUnaryWord f w.2 (f i x)) (evalUnaryWord f w.2 (f i y)) =
      dist (evalUnaryWord f w'.2 x) (evalUnaryWord f w'.2 y) := by
    rw [evalUnaryWord_appendWord, evalUnaryWord_appendWord]
  rw [h1]
  exact le_ciSup (bddAbove_range_dist_evalUnaryWord f x y) w'

end NonexpandingMetric

end Dynamics
