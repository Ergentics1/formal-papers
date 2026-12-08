module

public import PaperLib.Probability.RandomWalk.DirichletEnvironment.Basic

import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Statistical Time-Reversal Invariance of Dirichlet Random Environments

This module proves Sabot--Tournier statistical reversibility (C. Sabot and L. Tournier, *Random
walks in Dirichlet environment: an overview*, Ann. Fac. Sci. Toulouse Math. (6) 26 (2017),
pp. 463--509) for random walks in Dirichlet environments (RWDE) on finite strongly connected
directed graphs with divergence-free positive edge weights, derives its positive-scaling and
annealed closed-trajectory corollaries, and establishes sharpness of the zero-divergence hypothesis
via a concrete three-vertex counterexample:

1. **Arc-count flow balance and mixed-monomial factorization (`walkArcCount`,
   `integral_prod_pow_dirichletEnvMeasure`)**:
   directed walk arc multiplicities `ProbabilityTheory.walkArcCount` factor `walkProd` into an
   edge-indexed monomial, commute with `reverseArrowWalk` along `Digraph.edgeRev`, satisfy vertex
   Kirchhoff conservation on every closed walk, and evaluate under `dirichletEnvMeasure` to a
   product of vertex-level and edge-level Gamma ratios.
2. **Cycle-product gauge reconstruction (`exists_measurable_cycle_leftInverse_posSimplexEnv`)**:
   for any finite strongly connected digraph, the finite family of rooted closed walks indexed by
   `V ⊕ D.Edge` induces a continuous map `Φ : Env D → ((V ⊕ D.Edge) → ℝ)` into the compact unit
   cube `[0, 1]^{V ⊕ D.Edge}` admitting a globally Borel measurable left-inverse `Ψ` on
   `posSimplexEnv D`, constructed by solving the nonsingular harmonic gauge system via the discrete
   maximum principle.
3. **Sabot--Tournier statistical reversibility and annealed closed-trajectory invariance
   (`map_timeRevEnv_dirichletEnvMeasure`, `annealedLaw_dirichletEnvMeasure_reverse_closed`)**:
   when `G` is strongly connected, `∀ e, 0 < a e`, and `∀ x, G.divergence a x = 0`, pushing
   `dirichletEnvMeasure G a` forward along `timeRevEnv G` yields
   `dirichletEnvMeasure G.reverse (G.revWeight a)`; scaling `a` by `ε > 0` preserves this identity,
   and annealed probabilities of closed finite trajectories coincide with those of their time
   reversals in the dual RWDE.
4. **Balanced witness and sharpness of zero divergence (`bidirCycleFin3_map_timeRevEnv_witness`,
   `exists_pos_weights_map_timeRevEnv_dirichletEnvMeasure_ne`)**:
   an asymmetric divergence-free weight witness on `bidirCycleFin3` where `G.revWeight a ≠ a`, and
   a 4-edge strongly connected digraph `unbalancedWitnessDigraph` on `Fin 3` with positive weights
   for which `(dirichletEnvMeasure G a).map (timeRevEnv G) ≠
   dirichletEnvMeasure G.reverse (G.revWeight a)`.

## Main declarations

* `Digraph`: `revWeight_smul`, `outWeightSum_smul`, `inWeightSum_smul`, `divergence_smul`.
* `ProbabilityTheory`: `walkArcCount`, `walkArcCount_nil`, `walkArcCount_cons`,
  `walkArcCount_append`, `walkArcCount_reverseArrowWalk`, `sum_outEdge_walkArcCount_eq_sum_inEdge`,
  `walkProd_eq_prod_pow`, `integral_prod_pow_dirichletEnvMeasure`,
  `exists_measurable_cycle_leftInverse_posSimplexEnv`, `map_timeRevEnv_dirichletEnvMeasure`,
  `map_timeRevEnv_dirichletEnvMeasure_smul`, `quenchedLaw_timeRevEnv_reverse_closed`,
  `annealedLaw_dirichletEnvMeasure_reverse_closed`, `bidirCycleFin3_map_timeRevEnv_witness`,
  `unbalancedWitnessDigraph`, `exists_pos_weights_map_timeRevEnv_dirichletEnvMeasure_ne`.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal Digraph
open Finset Function MeasureTheory Relation

/-! ### Scalar linearity of reversed weights and digraph divergence -/

namespace Digraph
section WeightScaling
variable {V : Type*}

/-- Scalar multiplication commutes with `Digraph.revWeight`. -/
@[simp] theorem revWeight_smul (G : Digraph V) (c : ℝ) (a : G.Edge → ℝ) :
    G.revWeight (c • a) = c • G.revWeight a := rfl

section FiniteScaling
variable [Fintype V] [DecidableEq V]

/-- Outgoing edge-weight sum scales linearly under scalar multiplication of weights. -/
@[simp] theorem outWeightSum_smul (G : Digraph V) [DecidableRel G.Adj] (c : ℝ) (a : G.Edge → ℝ)
    (x : V) : G.outWeightSum (c • a) x = c * G.outWeightSum a x := by
  simp only [outWeightSum_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- Incoming edge-weight sum scales linearly under scalar multiplication of weights. -/
@[simp] theorem inWeightSum_smul (G : Digraph V) [DecidableRel G.Adj] (c : ℝ) (a : G.Edge → ℝ)
    (x : V) : G.inWeightSum (c • a) x = c * G.inWeightSum a x := by
  simp only [inWeightSum_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- Digraph vertex divergence scales linearly under scalar multiplication of weights. -/
@[simp] theorem divergence_smul (G : Digraph V) [DecidableRel G.Adj] (c : ℝ) (a : G.Edge → ℝ)
    (x : V) : G.divergence (c • a) x = c * G.divergence a x := by
  rw [divergence_def, divergence_def, inWeightSum_smul, outWeightSum_smul, mul_sub]

end FiniteScaling
end WeightScaling
end Digraph

namespace ProbabilityTheory

/-! ### Walk arc-counts, Kirchhoff conservation, and Dirichlet monomial moments -/

section WalkArcCount
variable {V : Type*} [DecidableEq V]

/-- Number of traversals of directed edge `e : G.Edge` along a walk `w`. -/
def walkArcCount {G : Digraph V} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk G.AdjHom u v → G.Edge → ℕ
  | _, @Quiver.Path.nil _ .(_) _, _ => 0
  | _, @Quiver.Path.cons _ .(_) _ b c p hbc, e =>
    walkArcCount p e + if e = ⟨(b, c), hbc.down⟩ then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.walkArcCount`. -/
lemma walkArcCount_def {G : Digraph V} {u v : V} (w : TauCeti.ArrowWalk G.AdjHom u v)
    (e : G.Edge) :
    walkArcCount w e =
      match w with
      | @Quiver.Path.nil _ .(_) _ => 0
      | @Quiver.Path.cons _ .(_) _ b c p hbc =>
        walkArcCount p e + if e = ⟨(b, c), hbc.down⟩ then 1 else 0 := by
  cases w <;> rfl

/-- The empty walk traverses every edge zero times. -/
@[simp, grind =] theorem walkArcCount_nil {G : Digraph V} (u : V) (e : G.Edge) :
    walkArcCount (TauCeti.ArrowWalk.nil (Q := G.AdjHom) u) e = 0 := rfl

/-- Arc-count recursion when extending a walk by a single directed step. -/
@[simp, grind =] theorem walkArcCount_cons {G : Digraph V} {u b c : V}
    (p : TauCeti.ArrowWalk G.AdjHom u b) (hbc : G.AdjHom b c) (e : G.Edge) :
    walkArcCount (p.cons hbc) e = walkArcCount p e + if e = ⟨(b, c), hbc.down⟩ then 1 else 0 := rfl

/-- Arc multiplicities add across walk concatenation `ArrowWalk.comp`. -/
@[simp, grind =] theorem walkArcCount_append {G : Digraph V} {u v z : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) (q : TauCeti.ArrowWalk G.AdjHom v z) (e : G.Edge) :
    walkArcCount (p.comp q) e = walkArcCount p e + walkArcCount q e := by
  induction q with
  | nil => simp [TauCeti.ArrowWalk.comp]
  | cons q hbc ih =>
    change walkArcCount ((p.comp q).cons hbc) e =
      walkArcCount p e + (walkArcCount q e + if e = _ then 1 else 0)
    rw [walkArcCount_cons, ih, Nat.add_assoc]

/-- Reversing a directed walk transports arc counts along `Digraph.edgeRev`. -/
theorem walkArcCount_reverseArrowWalk {G : Digraph V} {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) (er : G.reverse.Edge) :
    walkArcCount (reverseArrowWalk w) er = walkArcCount w (G.edgeRev.symm er) := by
  induction w with
  | nil => simp
  | @cons b c p hbc ih =>
    rw [reverseArrowWalk_cons, walkArcCount_append, walkArcCount_cons, walkArcCount_nil, zero_add,
      ih, walkArcCount_cons, Nat.add_comm]
    congr 1
    have heq : (er = ⟨(c, b), G.reverse_adj.mpr hbc.down⟩) ↔
        G.edgeRev.symm er = ⟨(b, c), hbc.down⟩ := by
      rcases er with ⟨⟨x, y⟩, hxy⟩
      rw [Subtype.ext_iff, Subtype.ext_iff]
      change (x, y) = (c, b) ↔ (y, x) = (b, c)
      simp only [Prod.mk.injEq]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hy, hx⟩, fun ⟨hy, hx⟩ ↦ ⟨hx, hy⟩⟩
    simp [heq]

section FiniteArcCount
variable [Fintype V]

private lemma sum_outEdge_ite_eq {G : Digraph V} [DecidableRel G.Adj] (e₀ : G.Edge) (x : V) :
    (∑ eo : G.OutEdge x, if eo.1 = e₀ then (1 : ℤ) else 0) = if e₀.1.1 = x then 1 else 0 := by
  by_cases hx : e₀.1.1 = x
  · let eo₀ : G.OutEdge x := ⟨e₀, hx⟩
    have hiff (eo : G.OutEdge x) : eo.1 = e₀ ↔ eo = eo₀ :=
      ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
    simp only [hx, ↓reduceIte, hiff, Finset.sum_ite_eq', mem_univ]
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun eo _ ↦ ?_
    have hne : eo.1 ≠ e₀ := fun h ↦ hx (h ▸ eo.2)
    simp [hne]

private lemma sum_inEdge_ite_eq {G : Digraph V} [DecidableRel G.Adj] (e₀ : G.Edge) (x : V) :
    (∑ ei : G.InEdge x, if ei.1 = e₀ then (1 : ℤ) else 0) = if e₀.1.2 = x then 1 else 0 := by
  by_cases hx : e₀.1.2 = x
  · let ei₀ : G.InEdge x := ⟨e₀, hx⟩
    have hiff (ei : G.InEdge x) : ei.1 = e₀ ↔ ei = ei₀ :=
      ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
    simp only [hx, ↓reduceIte, hiff, Finset.sum_ite_eq', mem_univ]
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun ei _ ↦ ?_
    have hne : ei.1 ≠ e₀ := fun h ↦ hx (h ▸ ei.2)
    simp [hne]

private lemma walkArcCount_net_flow {G : Digraph V} [DecidableRel G.Adj] {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) (x : V) :
    (∑ ei : G.InEdge x, (walkArcCount w ei.1 : ℤ)) -
      (∑ eo : G.OutEdge x, (walkArcCount w eo.1 : ℤ)) =
      (if v = x then 1 else 0) - (if u = x then 1 else 0) := by
  induction w with
  | nil => simp
  | @cons b c p hbc ih =>
    simp only [walkArcCount_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_add_distrib, sum_inEdge_ite_eq ⟨(b, c), hbc.down⟩ x,
      sum_outEdge_ite_eq ⟨(b, c), hbc.down⟩ x]
    linarith

/-- Kirchhoff conservation for closed walks: at every vertex `x`, a closed walk traverses equally
many outgoing and incoming arcs. -/
theorem sum_outEdge_walkArcCount_eq_sum_inEdge {G : Digraph V} [DecidableRel G.Adj] {x₀ : V}
    (w : TauCeti.ArrowWalk G.AdjHom x₀ x₀) (x : V) :
    (∑ eo : G.OutEdge x, walkArcCount w eo.1) = ∑ ei : G.InEdge x, walkArcCount w ei.1 := by
  have h := walkArcCount_net_flow w x
  simp only [sub_self, sub_eq_zero] at h
  exact Nat.cast_injective (R := ℤ) (by simpa using h.symm)

/-- Monomial expansion of `walkProd`: the product of weights along `w` equals the product over all
edges `e : G.Edge` of `(ω e.1.1 ⟨e, rfl⟩) ^ walkArcCount w e`. -/
theorem walkProd_eq_prod_pow {G : Digraph V} [DecidableRel G.Adj] (ω : Env G) {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    walkProd G ω w = ∏ e : G.Edge, (ω e.1.1 ⟨e, rfl⟩) ^ walkArcCount w e := by
  induction w with
  | nil => simp
  | @cons b c p hbc ih =>
    rw [walkProd_cons, ih]
    let e₀ : G.Edge := ⟨(b, c), hbc.down⟩
    have hstep : (∏ e : G.Edge, (ω e.1.1 ⟨e, rfl⟩) ^
          (walkArcCount p e + if e = e₀ then 1 else 0)) =
        (∏ e : G.Edge, (ω e.1.1 ⟨e, rfl⟩) ^ walkArcCount p e) *
          (∏ e : G.Edge, if e = e₀ then ω e.1.1 ⟨e, rfl⟩ else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : e = e₀ <;> simp [he, pow_add]
    simpa [walkArcCount_cons, e₀, Finset.prod_ite_eq'] using hstep.symm

private lemma prod_edge_pow_eq_prod_vertex_outEdge {G : Digraph V} [DecidableRel G.Adj]
    (ω : Env G) (m : G.Edge → ℕ) :
    (∏ e : G.Edge, (ω e.1.1 ⟨e, rfl⟩) ^ m e) =
      ∏ v : V, ∏ eo : G.OutEdge v, (ω v eo) ^ m eo.1 := by
  rw [← Equiv.prod_comp G.sigmaOutEdgeEquiv (fun e : G.Edge ↦ (ω e.1.1 ⟨e, rfl⟩) ^ m e),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun eo _ ↦ ?_
  rcases eo with ⟨e, rfl⟩; rfl

/-- Exact mixed-monomial moment of `dirichletEnvMeasure` in terms of vertex-degree and edge Gamma
ratios. -/
theorem integral_prod_pow_dirichletEnvMeasure {D : Digraph V} [DecidableRel D.Adj]
    [∀ v, Nonempty (D.OutEdge v)] {b : D.Edge → ℝ} (hb : ∀ e, 0 < b e) (m : D.Edge → ℕ) :
    (∫ q : Env D, (∏ e : D.Edge, (q e.1.1 ⟨e, rfl⟩) ^ m e) ∂dirichletEnvMeasure D b) =
      (∏ v : V, Real.Gamma (D.outWeightSum b v) /
        Real.Gamma (D.outWeightSum b v + ∑ eo : D.OutEdge v, (m eo.1 : ℝ))) *
      (∏ e : D.Edge, Real.Gamma (b e + m e) / Real.Gamma (b e)) := by
  simp_rw [prod_edge_pow_eq_prod_vertex_outEdge, dirichletEnvMeasure_def]
  let μ : ∀ v : V, Measure (EuclideanSpace ℝ (D.OutEdge v)) :=
    fun v ↦ TauCeti.Probability.dirichletMeasure (fun eo : D.OutEdge v ↦ b eo.1)
  let _ (v : V) : IsProbabilityMeasure (μ v) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun eo ↦ hb eo.1)
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (v : V) (u : EuclideanSpace ℝ (D.OutEdge v)) ↦ ∏ eo : D.OutEdge v, (u eo) ^ m eo.1)]
  have hvert (v : V) :
      (∫ u : EuclideanSpace ℝ (D.OutEdge v), (∏ eo : D.OutEdge v, (u eo) ^ m eo.1) ∂μ v) =
        (Real.Gamma (D.outWeightSum b v) /
          Real.Gamma (D.outWeightSum b v + ∑ eo : D.OutEdge v, (m eo.1 : ℝ))) *
        ∏ eo : D.OutEdge v, Real.Gamma (b eo.1 + m eo.1) / Real.Gamma (b eo.1) := by
    rw [Digraph.outWeightSum_def]
    exact TauCeti.Probability.integral_prod_pow_dirichletMeasure
      (a := fun eo : D.OutEdge v ↦ b eo.1) (fun eo ↦ hb eo.1) (fun eo ↦ m eo.1)
  rw [Finset.prod_congr rfl fun v _ ↦ hvert v, Finset.prod_mul_distrib]
  congr 1
  rw [← Fintype.prod_sigma (f := fun p : Σ v : V, D.OutEdge v ↦
    Real.Gamma (b p.2.1 + m p.2.1) / Real.Gamma (b p.2.1))]
  exact Equiv.prod_comp D.sigmaOutEdgeEquiv
    (fun e : D.Edge ↦ Real.Gamma (b e + m e) / Real.Gamma (b e))

end FiniteArcCount
end WalkArcCount

/-! ### Cycle-product gauge reconstruction on `posSimplexEnv` -/

section CycleGaugeReconstruction
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma exists_arrowWalk_of_transGen {D : Digraph V} {u v : V}
    (h : TransGen D.Adj u v) : Nonempty (TauCeti.ArrowWalk D.AdjHom u v) := by
  induction h with
  | @single z huz => exact ⟨(TauCeti.ArrowWalk.nil u).cons ⟨huz⟩⟩
  | @tail b c _ hbc ih => obtain ⟨p⟩ := ih; exact ⟨p.cons ⟨hbc⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma measurable_walkProd {D : Digraph V} {u v : V}
    (w : TauCeti.ArrowWalk D.AdjHom u v) : Measurable fun q : Env D ↦ walkProd D q w := by
  induction w with
  | nil => exact measurable_const
  | @cons b c p hbc ih =>
    let eo : D.OutEdge b := ⟨⟨(b, c), hbc.down⟩, rfl⟩
    exact ih.mul (((measurable_pi_apply eo).comp
      (WithLp.measurable_ofLp 2 (D.OutEdge b → ℝ))).comp (measurable_pi_apply b))

private lemma walkProd_pos_of_mem_posSimplexEnv {D : Digraph V} [DecidableRel D.Adj] {q : Env D}
    (hq : q ∈ posSimplexEnv D) {u v : V} (w : TauCeti.ArrowWalk D.AdjHom u v) :
    0 < walkProd D q w := by
  induction w with
  | nil => exact zero_lt_one
  | @cons b c p hbc ih => exact mul_pos ih (hq.1 b ⟨⟨(b, c), hbc.down⟩, rfl⟩)

private lemma walkProd_le_one_of_mem_posSimplexEnv {D : Digraph V} [DecidableRel D.Adj] {q : Env D}
    (hq : q ∈ posSimplexEnv D) {u v : V} (w : TauCeti.ArrowWalk D.AdjHom u v) :
    walkProd D q w ≤ 1 := by
  induction w with
  | nil => exact le_rfl
  | @cons b c p hbc ih =>
    have heo : q b ⟨⟨(b, c), hbc.down⟩, rfl⟩ ≤ 1 :=
      hq.2 b ▸ Finset.single_le_sum (fun e _ ↦ (hq.1 b e).le) (mem_univ _)
    exact (mul_le_mul ih heo (hq.1 b _).le zero_le_one).trans_eq (one_mul 1)

private lemma sum_eq_add_sum_subtype_ne (x₀ : V) (f : V → ℝ) :
    ∑ z : V, f z = f x₀ + ∑ u : {y : V // y ≠ x₀}, f u.1 := by
  rw [← Finset.add_sum_erase univ f (mem_univ x₀)]; congr 1
  exact Finset.sum_subtype (univ.erase x₀) (fun y ↦ by simp only [mem_erase, mem_univ, and_true]) f

private noncomputable def cycleAuxMatrix {D : Digraph V} [DecidableRel D.Adj]
    (c : (V ⊕ D.Edge) → ℝ) : Matrix V V ℝ :=
  Matrix.of fun y z ↦ if h : D.Adj y z then c (Sum.inr ⟨(y, z), h⟩) / c (Sum.inl z) else 0

omit [Fintype V] [DecidableEq V] in
private lemma measurable_cycleAuxMatrix {D : Digraph V} [DecidableRel D.Adj] :
    Measurable (cycleAuxMatrix (D := D)) := by
  rw [Matrix.measurable_iff]; intro y z
  by_cases h : D.Adj y z
  · let e : D.Edge := ⟨(y, z), h⟩
    simp only [cycleAuxMatrix, Matrix.of_apply, h, ↓reduceDIte]
    exact (measurable_pi_apply (Sum.inr e)).div (measurable_pi_apply (Sum.inl z))
  · simp only [cycleAuxMatrix, Matrix.of_apply, h, ↓reduceDIte]; exact measurable_const

private noncomputable def cycleSubmatrix {D : Digraph V} [DecidableRel D.Adj] (x₀ : V)
    (c : (V ⊕ D.Edge) → ℝ) : Matrix {y : V // y ≠ x₀} {y : V // y ≠ x₀} ℝ :=
  (1 - cycleAuxMatrix c).submatrix Subtype.val Subtype.val

omit [Fintype V] in
private lemma measurable_cycleSubmatrix {D : Digraph V} [DecidableRel D.Adj] (x₀ : V) :
    Measurable (cycleSubmatrix (D := D) x₀) := by
  rw [Matrix.measurable_iff]; intro u v
  simp only [cycleSubmatrix, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply]
  exact measurable_const.sub ((Matrix.measurable_iff.mp measurable_cycleAuxMatrix) u.1 v.1)

private noncomputable def cycleRecGauge {D : Digraph V} [DecidableRel D.Adj] (x₀ : V)
    (c : (V ⊕ D.Edge) → ℝ) (y : V) : ℝ :=
  if hy : y = x₀ then 1
  else ((cycleSubmatrix x₀ c)⁻¹ *ᵥ fun u : {z : V // z ≠ x₀} ↦ cycleAuxMatrix c u.1 x₀) ⟨y, hy⟩

private lemma measurable_cycleRecGauge {D : Digraph V} [DecidableRel D.Adj] (x₀ : V) (y : V) :
    Measurable fun c : (V ⊕ D.Edge) → ℝ ↦ cycleRecGauge x₀ c y := by
  by_cases hy : y = x₀
  · simp only [cycleRecGauge, hy, ↓reduceDIte]; exact measurable_const
  · simp only [cycleRecGauge, hy, ↓reduceDIte, Matrix.mulVec, dotProduct]
    have hinv := Matrix.measurable_iff.mp
      (TauCeti.measurable_matrix_inv.comp (measurable_cycleSubmatrix (D := D) x₀))
    have hM := Matrix.measurable_iff.mp (measurable_cycleAuxMatrix (D := D))
    exact Finset.measurable_sum univ fun u _ ↦ (hinv ⟨y, hy⟩ u).mul (hM u.1 x₀)

private noncomputable def cycleLeftInv {D : Digraph V} [DecidableRel D.Adj] (x₀ : V)
    (c : (V ⊕ D.Edge) → ℝ) : Env D :=
  fun y ↦ WithLp.toLp 2 fun eo ↦
    (cycleRecGauge x₀ c eo.1.1.2 / cycleRecGauge x₀ c y) * cycleAuxMatrix c y eo.1.1.2

private lemma measurable_cycleLeftInv {D : Digraph V} [DecidableRel D.Adj] (x₀ : V) :
    Measurable (cycleLeftInv (D := D) x₀) := by
  have hM := Matrix.measurable_iff.mp (measurable_cycleAuxMatrix (D := D))
  refine measurable_pi_iff.mpr fun y ↦ (WithLp.measurable_toLp 2 _).comp ?_
  refine measurable_pi_iff.mpr fun eo ↦ ?_
  exact ((measurable_cycleRecGauge x₀ eo.1.1.2).div (measurable_cycleRecGauge x₀ y)).mul
    (hM y eo.1.1.2)

private lemma harmonic_eq_zero_of_walks_to_root {D : Digraph V} [DecidableRel D.Adj] {q : Env D}
    (hq : q ∈ posSimplexEnv D) (x₀ : V)
    (η : ∀ y : V, TauCeti.ArrowWalk D.AdjHom y x₀) (w : V → ℝ) (hw0 : w x₀ = 0)
    (hharm : ∀ u : {y : V // y ≠ x₀}, w u.1 = ∑ z : V, envMatrix D q u.1 z * w z) :
    ∀ y : V, w y = 0 := by
  have hst := isStochasticMatrix_envMatrix hq
  obtain ⟨ymax, _, hmax⟩ := Finset.exists_max_image univ (fun y ↦ |w y|) ⟨x₀, mem_univ x₀⟩
  let C : ℝ := |w ymax|
  have hprop : ∀ {y₁ y₂ : V}, TauCeti.ArrowWalk D.AdjHom y₁ y₂ →
      0 < C → |w y₁| = C → |w y₂| = C := by
    intro y₁ y₂ p hCpos
    induction p with
    | nil => exact id
    | @cons b c p hbc ih =>
      intro hy₁
      have hbC : |w b| = C := ih hy₁
      have hb0 : b ≠ x₀ := by rintro rfl; simp [hw0, ← hbC] at hCpos
      have hwb : w b = ∑ z : V, envMatrix D q b z * w z := hharm ⟨b, hb0⟩
      have hnn (z : V) : 0 ≤ envMatrix D q b z * (C - |w z|) :=
        mul_nonneg (hst.nonneg b z) (sub_nonneg.mpr (hmax z (mem_univ z)))
      have hsum_le : ∑ z : V, envMatrix D q b z * (C - |w z|) ≤ 0 := by
        have habs : C ≤ ∑ z : V, envMatrix D q b z * |w z| := by
          calc C = |w b| := hbC.symm
            _ = |∑ z : V, envMatrix D q b z * w z| := by rw [hwb]
            _ ≤ ∑ z : V, |envMatrix D q b z * w z| := abs_sum_le_sum_abs _ _
            _ = ∑ z : V, envMatrix D q b z * |w z| := Finset.sum_congr rfl fun z _ ↦ by
                rw [abs_mul, abs_of_nonneg (hst.nonneg b z)]
        have hexp : (∑ z : V, envMatrix D q b z * (C - |w z|)) =
            C - ∑ z : V, envMatrix D q b z * |w z| := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hst.row_sum b, one_mul]
        linarith
      have hzero : ∑ z : V, envMatrix D q b z * (C - |w z|) = 0 :=
        le_antisymm hsum_le (Finset.sum_nonneg fun z _ ↦ hnn z)
      have hc0 : envMatrix D q b c * (C - |w c|) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ hnn z)).mp hzero c (mem_univ c)
      have hQbc : 0 < envMatrix D q b c := by
        rw [envMatrix_apply_of_adj D q hbc.down]; exact hq.1 b _
      rcases mul_eq_zero.mp hc0 with hbad | hwc
      · exact absurd hbad hQbc.ne'
      · linarith
  have hCle : C ≤ 0 := by
    by_contra! hCpos
    have hx₀C : |w x₀| = C := hprop (η ymax) hCpos rfl
    simp [hw0] at hx₀C
    linarith
  intro y
  exact abs_eq_zero.mp (le_antisymm ((hmax y (mem_univ y)).trans hCle) (abs_nonneg _))

/-- **Cycle-product gauge reconstruction**: on any finite strongly connected digraph `D` with chosen
base vertex `x₀`, there exists a family `L` of closed walks at `x₀` indexed by `V ⊕ D.Edge` and a
globally Borel measurable map `Ψ : ((V ⊕ D.Edge) → ℝ) → Env D` such that `Φ q l := walkProd D q
(L l)` maps `posSimplexEnv D` into `[0, 1]^{V ⊕ D.Edge}` and satisfies `Ψ (Φ q) = q` for every
`q ∈ posSimplexEnv D`. -/
theorem exists_measurable_cycle_leftInverse_posSimplexEnv {D : Digraph V} [DecidableRel D.Adj]
    (hD : ∀ u v : V, TransGen D.Adj u v) (x₀ : V) :
    ∃ (L : (V ⊕ D.Edge) → TauCeti.ArrowWalk D.AdjHom x₀ x₀)
      (Ψ : ((V ⊕ D.Edge) → ℝ) → Env D),
      Measurable (fun (q : Env D) (l : V ⊕ D.Edge) ↦ walkProd D q (L l)) ∧
      Measurable Ψ ∧
      (∀ q ∈ posSimplexEnv D,
        (fun l ↦ walkProd D q (L l)) ∈ Set.univ.pi fun _ : V ⊕ D.Edge ↦ Set.Icc (0 : ℝ) 1) ∧
      (∀ q ∈ posSimplexEnv D, Ψ (fun l ↦ walkProd D q (L l)) = q) := by
  classical
  let γ : ∀ y : V, TauCeti.ArrowWalk D.AdjHom x₀ y := fun y ↦
    if hy : y = x₀ then
      hy.symm.rec (motive := fun z _ ↦ TauCeti.ArrowWalk D.AdjHom x₀ z)
        (TauCeti.ArrowWalk.nil x₀)
    else (exists_arrowWalk_of_transGen (hD x₀ y)).some
  let η : ∀ y : V, TauCeti.ArrowWalk D.AdjHom y x₀ := fun y ↦
    if hy : y = x₀ then
      hy.symm.rec (motive := fun z _ ↦ TauCeti.ArrowWalk D.AdjHom z x₀)
        (TauCeti.ArrowWalk.nil x₀)
    else (exists_arrowWalk_of_transGen (hD y x₀)).some
  have hγ0 : γ x₀ = TauCeti.ArrowWalk.nil x₀ := by simp [γ]
  let L : (V ⊕ D.Edge) → TauCeti.ArrowWalk D.AdjHom x₀ x₀ := fun l ↦
    match l with
    | Sum.inl y => (γ y).comp (η y)
    | Sum.inr e => ((γ e.1.1).cons ⟨e.2⟩).comp (η e.1.2)
  let Φ : Env D → ((V ⊕ D.Edge) → ℝ) := fun q l ↦ walkProd D q (L l)
  refine ⟨L, cycleLeftInv x₀, measurable_pi_iff.mpr fun l ↦ measurable_walkProd (L l),
    measurable_cycleLeftInv x₀, fun q hq l _ ↦ ⟨(walkProd_pos_of_mem_posSimplexEnv hq _).le,
      walkProd_le_one_of_mem_posSimplexEnv hq _⟩, fun q hq ↦ ?_⟩
  let d : V → ℝ := fun y ↦ walkProd D q (γ y)
  have hd_pos (y : V) : 0 < d y := walkProd_pos_of_mem_posSimplexEnv hq (γ y)
  have hd0 : d x₀ = 1 := by simp [d, hγ0]
  have hM (y z : V) : cycleAuxMatrix (Φ q) y z = (d y / d z) * envMatrix D q y z := by
    by_cases h : D.Adj y z
    · simp only [cycleAuxMatrix, Matrix.of_apply, h, ↓reduceDIte, Φ, L, walkProd_append,
        walkProd_cons, envMatrix_apply_of_adj D q h, d]
      have hr : walkProd D q (η z) ≠ 0 := (walkProd_pos_of_mem_posSimplexEnv hq (η z)).ne'
      have hdz : walkProd D q (γ z) ≠ 0 := (hd_pos z).ne'
      field_simp [hr, hdz]
    · simp [cycleAuxMatrix, h]
  let U := {y : V // y ≠ x₀}
  have hlin : cycleSubmatrix x₀ (Φ q) *ᵥ (fun u : U ↦ d u.1) =
      fun u : U ↦ cycleAuxMatrix (Φ q) u.1 x₀ := by
    have hst := isStochasticMatrix_envMatrix hq
    ext u
    simp only [cycleSubmatrix, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, Subtype.coe_inj]
    have h1 : (∑ v : U, (if u = v then (1 : ℝ) else 0) * d v.1) = d u.1 := by
      simp
    have h2 : (∑ v : U, cycleAuxMatrix (Φ q) u.1 v.1 * d v.1) =
        d u.1 * ∑ v : U, envMatrix D q u.1 v.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hM u.1 v.1]; have hdv : d v.1 ≠ 0 := (hd_pos v.1).ne'; field_simp [hdv]
    have hrow : envMatrix D q u.1 x₀ + ∑ v : U, envMatrix D q u.1 v.1 = 1 := by
      rw [← sum_eq_add_sum_subtype_ne x₀ (envMatrix D q u.1), hst.row_sum u.1]
    rw [h1, h2, hM u.1 x₀, hd0, div_one,
      show envMatrix D q u.1 x₀ = 1 - ∑ v : U, envMatrix D q u.1 v.1 by linarith]
    ring
  have hinj : Function.Injective (cycleSubmatrix x₀ (Φ q)).mulVec := by
    intro v₁ v₂ hv
    have hv0 : cycleSubmatrix x₀ (Φ q) *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    let v : U → ℝ := v₁ - v₂
    let w : V → ℝ := fun y ↦ if hy : y = x₀ then 0 else v ⟨y, hy⟩ / d y
    have hw0 : w x₀ = 0 := by simp [w]
    have hharm (u : U) : w u.1 = ∑ z : V, envMatrix D q u.1 z * w z := by
      have hu0 : (cycleSubmatrix x₀ (Φ q) *ᵥ v) u = 0 := congrFun hv0 u
      simp only [cycleSubmatrix, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, Subtype.coe_inj,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte] at hu0
      have hvu : v u = ∑ z : U, cycleAuxMatrix (Φ q) u.1 z.1 * v z := sub_eq_zero.mp hu0
      rw [sum_eq_add_sum_subtype_ne x₀ fun z ↦ envMatrix D q u.1 z * w z, hw0, mul_zero, zero_add]
      have hsum : (∑ z : U, envMatrix D q u.1 z.1 * w z.1) = v u / d u.1 := by
        have hdu : d u.1 ≠ 0 := (hd_pos u.1).ne'
        rw [eq_div_iff hdu, hvu, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hdz : d z.1 ≠ 0 := (hd_pos z.1).ne'
        simp only [w, z.2, ↓reduceDIte, hM u.1 z.1, Subtype.eta]
        field_simp [hdu, hdz]
      rw [hsum]; simp [w, u.2]
    have hw_all := harmonic_eq_zero_of_walks_to_root hq x₀ η w hw0 hharm
    ext u
    have hwu : w u.1 = 0 := hw_all u.1
    simp only [w, u.2, ↓reduceDIte, div_eq_zero_iff, (hd_pos u.1).ne', or_false] at hwu
    exact sub_eq_zero.mp hwu
  have hunit : IsUnit (cycleSubmatrix x₀ (Φ q)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.mulVec_injective_iff_isUnit (A := cycleSubmatrix x₀ (Φ q))).mp hinj)
  have hsol : (cycleSubmatrix x₀ (Φ q))⁻¹ *ᵥ (fun u : U ↦ cycleAuxMatrix (Φ q) u.1 x₀) =
      fun u : U ↦ d u.1 := by
    rw [← hlin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hdRec (y : V) : cycleRecGauge x₀ (Φ q) y = d y := by
    by_cases hy : y = x₀
    · subst hy; simp [cycleRecGauge, hd0]
    · simp only [cycleRecGauge, hy, ↓reduceDIte]
      exact congrFun hsol ⟨y, hy⟩
  ext y eo
  have hadj : D.Adj y eo.1.1.2 := Digraph.OutEdge.adj_target eo
  have heo : (⟨⟨(y, eo.1.1.2), hadj⟩, rfl⟩ : D.OutEdge y) = eo := by
    rcases eo with ⟨⟨⟨_, _⟩, _⟩, rfl⟩; rfl
  change (cycleRecGauge x₀ (Φ q) eo.1.1.2 / cycleRecGauge x₀ (Φ q) y) *
      cycleAuxMatrix (Φ q) y eo.1.1.2 = q y eo
  rw [hdRec eo.1.1.2, hdRec y, hM y eo.1.1.2, envMatrix_apply_of_adj D q hadj, heo]
  have hdy : d y ≠ 0 := (hd_pos y).ne'
  have hdt : d eo.1.1.2 ≠ 0 := (hd_pos eo.1.1.2).ne'
  field_simp [hdy, hdt]

end CycleGaugeReconstruction

/-! ### Sabot--Tournier statistical time-reversal invariance and annealed corollaries -/

section SabotTournier
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

omit [Nonempty V] in
private lemma prod_pow_walkProd_eq_prod_edge {D : Digraph V} [DecidableRel D.Adj] {ι : Type*}
    [Fintype ι] {x₀ : V} (L : ι → TauCeti.ArrowWalk D.AdjHom x₀ x₀) (n : ι → ℕ) (q : Env D) :
    (∏ l : ι, (walkProd D q (L l)) ^ n l) =
      ∏ e : D.Edge, (q e.1.1 ⟨e, rfl⟩) ^ (∑ l : ι, n l * walkArcCount (L l) e) := by
  simp_rw [walkProd_eq_prod_pow q (L _), ← Finset.prod_pow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, mul_comm (walkArcCount _ _) (n _)]

/-- **Sabot--Tournier zero-divergence statistical reversibility**: on a finite nonempty strongly
connected digraph `G` with positive edge weights `a` satisfying `∀ x, G.divergence a x = 0`, the
time-reversed environment `timeRevEnv G` pushes `dirichletEnvMeasure G a` onto
`dirichletEnvMeasure G.reverse (G.revWeight a)`. -/
theorem map_timeRevEnv_dirichletEnvMeasure {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y)
    {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) (hdiv : ∀ x, G.divergence a x = 0) :
    (dirichletEnvMeasure G a).map (timeRevEnv G) =
      dirichletEnvMeasure G.reverse (G.revWeight a) := by
  have hconn_rev : ∀ u v : V, TransGen G.reverse.Adj u v :=
    G.forall_transGen_reverse_iff.mpr hconn
  let _ (v : V) : Nonempty (G.OutEdge v) := G.nonempty_outEdge_of_transGen hconn v
  let _ (v : V) : Nonempty (G.reverse.OutEdge v) :=
    G.reverse.nonempty_outEdge_of_transGen hconn_rev v
  have ha_rev (er : G.reverse.Edge) : 0 < G.revWeight a er := ha (G.edgeRev.symm er)
  let _ : IsProbabilityMeasure (dirichletEnvMeasure G a) :=
    isProbabilityMeasure_dirichletEnvMeasure G ha
  let _ : IsProbabilityMeasure (dirichletEnvMeasure G.reverse (G.revWeight a)) :=
    isProbabilityMeasure_dirichletEnvMeasure G.reverse ha_rev
  let x₀ : V := Classical.arbitrary V
  obtain ⟨L, Ψ, hΦ_meas, hΨ_meas, hΦ_mem, hΨΦ⟩ :=
    exists_measurable_cycle_leftInverse_posSimplexEnv hconn_rev x₀
  let ι := V ⊕ G.reverse.Edge
  let Φ : Env G.reverse → (ι → ℝ) := fun q l ↦ walkProd G.reverse q (L l)
  let K : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let μ₁ : Measure (Env G.reverse) := (dirichletEnvMeasure G a).map (timeRevEnv G)
  let μ₂ : Measure (Env G.reverse) := dirichletEnvMeasure G.reverse (G.revWeight a)
  let _ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply (measurable_timeRevEnv G) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hae₁ : ∀ᵐ q ∂μ₁, q ∈ posSimplexEnv G.reverse := by
    have hm : MeasurableSet (posSimplexEnv G.reverse) := measurableSet_posSimplexEnv G.reverse
    exact (ae_map_iff (p := (· ∈ posSimplexEnv G.reverse))
      (measurable_timeRevEnv G).aemeasurable hm).mpr
      ((ae_mem_posSimplexEnv_dirichletEnvMeasure G a).mono fun ω hω ↦
        timeRevEnv_mem_posSimplexEnv hconn hω)
  have hae₂ : ∀ᵐ q ∂μ₂, q ∈ posSimplexEnv G.reverse :=
    ae_mem_posSimplexEnv_dirichletEnvMeasure G.reverse (G.revWeight a)
  let _ : IsProbabilityMeasure (μ₁.map Φ) :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (μ₂.map Φ) :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsupp₁ : (μ₁.map Φ) Kᶜ = 0 := by
    rw [Measure.map_apply hΦ_meas hK.measurableSet.compl]
    exact measure_mono_null (t := (posSimplexEnv G.reverse)ᶜ)
      (fun q hq hmem ↦ hq (hΦ_mem q hmem)) (ae_iff.mp hae₁)
  have hsupp₂ : (μ₂.map Φ) Kᶜ = 0 := by
    rw [Measure.map_apply hΦ_meas hK.measurableSet.compl]
    exact measure_mono_null (t := (posSimplexEnv G.reverse)ᶜ)
      (fun q hq hmem ↦ hq (hΦ_mem q hmem)) (ae_iff.mp hae₂)
  have hmap_eq : μ₁.map Φ = μ₂.map Φ := by
    refine TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support hK hsupp₁ hsupp₂ fun n ↦ ?_
    let mon : (ι → ℝ) → ℝ := fun c ↦ ∏ l : ι, c l ^ n l
    have hmon_meas : Measurable mon :=
      Finset.measurable_prod univ fun l _ ↦ (measurable_pi_apply l).pow_const (n l)
    have hcomp_meas : Measurable fun q : Env G.reverse ↦ mon (Φ q) := hmon_meas.comp hΦ_meas
    rw [integral_map hΦ_meas.aemeasurable hmon_meas.aestronglyMeasurable,
      integral_map hΦ_meas.aemeasurable hmon_meas.aestronglyMeasurable,
      show μ₁ = (dirichletEnvMeasure G a).map (timeRevEnv G) from rfl,
      integral_map (measurable_timeRevEnv G).aemeasurable hcomp_meas.aestronglyMeasurable]
    let Lf : ι → TauCeti.ArrowWalk G.AdjHom x₀ x₀ := fun l ↦ reverseArrowWalk (L l)
    let kf : G.Edge → ℕ := fun e ↦ ∑ l : ι, n l * walkArcCount (Lf l) e
    let kr : G.reverse.Edge → ℕ := fun er ↦ ∑ l : ι, n l * walkArcCount (L l) er
    have hae_mon : (fun ω : Env G ↦ mon (Φ (timeRevEnv G ω))) =ᵐ[dirichletEnvMeasure G a]
        fun ω : Env G ↦ ∏ e : G.Edge, (ω e.1.1 ⟨e, rfl⟩) ^ kf e := by
      filter_upwards [ae_mem_posSimplexEnv_dirichletEnvMeasure G a] with ω hω
      have hwalk (l : ι) : Φ (timeRevEnv G ω) l = walkProd G ω (Lf l) := by
        have hrev := walkProd_timeRevEnv_reverseArrowWalk_eq hconn_rev
          (timeRevEnv_mem_posSimplexEnv hconn hω) (L l)
        rw [timeRevEnv_timeRevEnv hconn hω] at hrev
        exact hrev.symm
      simpa [mon, hwalk, kf] using prod_pow_walkProd_eq_prod_edge Lf n ω
    rw [integral_congr_ae hae_mon]
    have hmon₂ : (fun q : Env G.reverse ↦ mon (Φ q)) =
        fun q : Env G.reverse ↦ ∏ er : G.reverse.Edge, (q er.1.1 ⟨er, rfl⟩) ^ kr er :=
      funext fun q ↦ prod_pow_walkProd_eq_prod_edge L n q
    rw [show (∫ q : Env G.reverse, mon (fun l ↦ walkProd G.reverse q (L l)) ∂μ₂) =
      ∫ q : Env G.reverse, (∏ er : G.reverse.Edge, (q er.1.1 ⟨er, rfl⟩) ^ kr er) ∂μ₂
      from congrArg (fun f ↦ ∫ q, f q ∂μ₂) hmon₂]
    rw [integral_prod_pow_dirichletEnvMeasure ha kf,
      integral_prod_pow_dirichletEnvMeasure ha_rev kr]
    have hk_rel (e : G.Edge) : kr (G.edgeRev e) = kf e := by
      simp only [kr, kf]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact congrArg (n l * ·) (walkArcCount_reverseArrowWalk (G := G.reverse) (L l) e).symm
    have hk_bal (v : V) :
        (∑ er : G.reverse.OutEdge v, (kr er.1 : ℝ)) = ∑ eo : G.OutEdge v, (kf eo.1 : ℝ) := by
      have h1 : (∑ er : G.reverse.OutEdge v, kr er.1) = ∑ ei : G.InEdge v, kf ei.1 :=
        (Equiv.sum_comp (G.inEdgeEquivOutEdgeReverse v)
          (fun er : G.reverse.OutEdge v ↦ kr er.1)).symm.trans
          (Finset.sum_congr rfl fun ei _ ↦ hk_rel ei.1)
      have h2 : (∑ ei : G.InEdge v, kf ei.1) = ∑ eo : G.OutEdge v, kf eo.1 := by
        calc ∑ ei : G.InEdge v, kf ei.1
            = ∑ l : ι, ∑ ei : G.InEdge v, n l * walkArcCount (Lf l) ei.1 := Finset.sum_comm
          _ = ∑ l : ι, ∑ eo : G.OutEdge v, n l * walkArcCount (Lf l) eo.1 := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [← Finset.mul_sum, ← Finset.mul_sum,
                  sum_outEdge_walkArcCount_eq_sum_inEdge (Lf l) v]
          _ = ∑ eo : G.OutEdge v, kf eo.1 := Finset.sum_comm
      exact_mod_cast h1.trans h2
    have ha_bal (v : V) : G.reverse.outWeightSum (G.revWeight a) v = G.outWeightSum a v := by
      have h0 : G.inWeightSum a v = G.outWeightSum a v :=
        sub_eq_zero.mp (by rw [← G.divergence_def]; exact hdiv v)
      rw [G.outWeightSum_reverse, h0]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [ha_bal v, hk_bal v]
    · symm
      refine (Equiv.prod_comp G.edgeRev
        (fun er : G.reverse.Edge ↦ Real.Gamma (G.revWeight a er + kr er) /
          Real.Gamma (G.revWeight a er))).symm.trans ?_
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [G.revWeight_edgeRev, hk_rel e]
  have hpush := congrArg (Measure.map Ψ) hmap_eq
  rw [Measure.map_map hΨ_meas hΦ_meas, Measure.map_map hΨ_meas hΦ_meas] at hpush
  have hid₁ : μ₁.map (Ψ ∘ Φ) = μ₁ := by
    have hae_eq : Ψ ∘ Φ =ᵐ[μ₁] id := by
      filter_upwards [hae₁] with q hq using hΨΦ q hq
    rw [Measure.map_congr hae_eq, Measure.map_id]
  have hid₂ : μ₂.map (Ψ ∘ Φ) = μ₂ := by
    have hae_eq : Ψ ∘ Φ =ᵐ[μ₂] id := by
      filter_upwards [hae₂] with q hq using hΨΦ q hq
    rw [Measure.map_congr hae_eq, Measure.map_id]
  rwa [hid₁, hid₂] at hpush

/-- Positive scalar rescaling `ε • a` (`ε > 0`) preserves Sabot--Tournier statistical reversibility
on strongly connected digraphs with divergence-free weights. -/
theorem map_timeRevEnv_dirichletEnvMeasure_smul {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y)
    {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) (hdiv : ∀ x, G.divergence a x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    (dirichletEnvMeasure G (ε • a)).map (timeRevEnv G) =
      dirichletEnvMeasure G.reverse (ε • G.revWeight a) := by
  rw [← G.revWeight_smul]
  exact map_timeRevEnv_dirichletEnvMeasure hconn (fun e ↦ mul_pos hε (ha e))
    (fun x ↦ by rw [G.divergence_smul, hdiv x, mul_zero])

section ClosedTrajectories
variable [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma prod_div_succ_fin {m : ℕ} (f : Fin (m + 1) → ℝ) (hf : ∀ k, f k ≠ 0) :
    (∏ t : Fin m, f t.castSucc / f t.succ) = f 0 / f (Fin.last m) := by
  induction m with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact (div_self (hf 0)).symm
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    have hprev : (∏ t : Fin m, f t.castSucc.castSucc / f t.castSucc.succ) =
        f 0 / f (Fin.last m).castSucc :=
      (Finset.prod_congr rfl fun t _ ↦ rfl).trans
        (ih (fun k : Fin (m + 1) ↦ f k.castSucc) (fun k ↦ hf k.castSucc))
    rw [hprev, Fin.succ_last]
    have hmid : f (Fin.last m).castSucc ≠ 0 := hf _
    have hlast : f (Fin.last (m + 1)) ≠ 0 := hf _
    field_simp [hmid, hlast]

omit [Fintype V] [Nonempty V] [DecidableEq V] in
private lemma measurableSet_trajectory_eq {m : ℕ} (w : Fin (m + 1) → V) :
    MeasurableSet {X : ℕ → V | ∀ k : Fin (m + 1), X k.1 = w k} := by
  have heq : {X : ℕ → V | ∀ k : Fin (m + 1), X k.1 = w k} =
      (fun (X : ℕ → V) (k : Fin (m + 1)) ↦ X k.1) ⁻¹' {w} := by
    ext X; simp [funext_iff]
  rw [heq]
  exact (Measurable.of_eval fun k ↦ measurable_pi_apply k.1) (measurableSet_singleton w)

omit [Nonempty V] in
private lemma quenchedLaw_trajectory_eq (D : Digraph V) [DecidableRel D.Adj] (z₀ : V) (ω : Env D)
    {m : ℕ} (w : Fin (m + 1) → V) :
    quenchedLaw D z₀ ω {X : ℕ → V | ∀ k : Fin (m + 1), X k.1 = w k} =
      Measure.dirac z₀ {w 0} * ∏ t : Fin m, envStepKernel D ω (w t.castSucc) {w t.succ} := by
  rw [← quenchedLaw_map_prefix_apply_singleton D z₀ ω m w,
    Measure.map_apply (Measurable.of_eval fun k ↦ measurable_pi_apply k.1)
      (measurableSet_singleton w)]
  congr 1; ext X; simp [funext_iff]

/-- **Quenched closed-trajectory reversibility**: for any `ω ∈ posSimplexEnv G` on a strongly
connected digraph `G` and any closed trajectory `z : Fin (m + 1) → V` (`z (Fin.last m) = z 0`),
the quenched probability of the reversed trajectory `k ↦ z (Fin.rev k)` under `timeRevEnv G ω`
equals that of `z` under `ω`. -/
theorem quenchedLaw_timeRevEnv_reverse_closed {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G)
    (m : ℕ) (z : Fin (m + 1) → V) (hclosed : z (Fin.last m) = z 0) :
    quenchedLaw G.reverse (z 0) (timeRevEnv G ω)
        {X | ∀ k : Fin (m + 1), X k.1 = z (Fin.rev k)} =
      quenchedLaw G (z 0) ω {X | ∀ k : Fin (m + 1), X k.1 = z k} := by
  have hrev_mem := timeRevEnv_mem_posSimplexEnv hconn hω
  have hst := isStochasticMatrix_envMatrix hω
  have hst_rev := isStochasticMatrix_envMatrix hrev_mem
  have hpos := stationaryVec_envMatrix_pos hconn hω
  rw [quenchedLaw_trajectory_eq G.reverse (z 0) (timeRevEnv G ω) (fun k ↦ z (Fin.rev k)),
    quenchedLaw_trajectory_eq G (z 0) ω z]
  simp only [Fin.rev_zero, hclosed]
  congr 1
  simp_rw [envStepKernel_apply_singleton_of_mem hrev_mem, envStepKernel_apply_singleton_of_mem hω]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun t _ ↦ hst_rev.nonneg _ _),
    ← ENNReal.ofReal_prod_of_nonneg (fun t _ ↦ hst.nonneg _ _)]
  congr 1
  have hperm : (∏ t : Fin m, envMatrix G.reverse (timeRevEnv G ω)
        (z (Fin.rev t.castSucc)) (z (Fin.rev t.succ))) =
      ∏ s : Fin m, envMatrix G.reverse (timeRevEnv G ω) (z s.succ) (z s.castSucc) := by
    simp_rw [Fin.rev_castSucc, Fin.rev_succ]
    exact Equiv.prod_comp Fin.revPerm
      (fun s : Fin m ↦ envMatrix G.reverse (timeRevEnv G ω) (z s.succ) (z s.castSucc))
  rw [hperm]
  simp_rw [envMatrix_timeRevEnv, Finset.prod_mul_distrib]
  rw [prod_div_succ_fin (fun k ↦ stationaryVec (envMatrix G ω) (z k)) (fun k ↦ (hpos (z k)).ne'),
    hclosed, div_self (hpos (z 0)).ne', one_mul]

/-- **Annealed closed-trajectory reversibility**: under `dirichletEnvMeasure` with positive
divergence-free weights on a strongly connected digraph `G`, every closed finite trajectory has the
same annealed probability as its time reversal in the reversed RWDE on `G.reverse`. -/
theorem annealedLaw_dirichletEnvMeasure_reverse_closed {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y)
    {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) (hdiv : ∀ x, G.divergence a x = 0)
    (m : ℕ) (z : Fin (m + 1) → V) (hclosed : z (Fin.last m) = z 0) :
    annealedLaw G.reverse (dirichletEnvMeasure G.reverse (G.revWeight a)) (z 0)
        {X | ∀ k : Fin (m + 1), X k.1 = z (Fin.rev k)} =
      annealedLaw G (dirichletEnvMeasure G a) (z 0)
        {X | ∀ k : Fin (m + 1), X k.1 = z k} := by
  let _ : IsProbabilityMeasure (dirichletEnvMeasure G a) :=
    isProbabilityMeasure_dirichletEnvMeasure_of_transGen hconn ha
  have ha_rev (er : G.reverse.Edge) : 0 < G.revWeight a er := ha (G.edgeRev.symm er)
  let _ : IsProbabilityMeasure (dirichletEnvMeasure G.reverse (G.revWeight a)) :=
    isProbabilityMeasure_dirichletEnvMeasure_of_transGen (G.forall_transGen_reverse_iff.mpr hconn)
      ha_rev
  let B_rev : Set (ℕ → V) := {X | ∀ k : Fin (m + 1), X k.1 = z (Fin.rev k)}
  let B_fwd : Set (ℕ → V) := {X | ∀ k : Fin (m + 1), X k.1 = z k}
  have hB_rev : MeasurableSet B_rev := measurableSet_trajectory_eq (fun k ↦ z (Fin.rev k))
  have hB_fwd : MeasurableSet B_fwd := measurableSet_trajectory_eq z
  rw [annealedLaw_eq_comp, annealedLaw_eq_comp,
    Measure.bind_apply hB_rev (Kernel.aemeasurable _),
    Measure.bind_apply hB_fwd (Kernel.aemeasurable _),
    ← map_timeRevEnv_dirichletEnvMeasure hconn ha hdiv]
  simp only [quenchedKernel_apply]
  have hmeas_ev : Measurable fun q : Env G.reverse ↦ quenchedLaw G.reverse (z 0) q B_rev :=
    (Measure.measurable_coe hB_rev).comp (measurable_quenchedLaw G.reverse (z 0))
  rw [lintegral_map hmeas_ev (measurable_timeRevEnv G)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_posSimplexEnv_dirichletEnvMeasure G a] with ω hω
  exact quenchedLaw_timeRevEnv_reverse_closed hconn hω m z hclosed

end ClosedTrajectories
end SabotTournier

/-! ### Nontrivial balanced witness and sharpness of zero divergence on `Fin 3` -/

section SharpnessAndWitnesses

private lemma transGen_bidirCycleFin3' (x y : Fin 3) : TransGen bidirCycleFin3.Adj x y := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : bidirCycleFin3.Adj x (x + 1) := by fin_cases x <;> decide
    have h2 : bidirCycleFin3.Adj (x + 1) x := by fin_cases x <;> decide
    exact (TransGen.single h1).tail h2
  · exact TransGen.single hxy

/-- Positive `[Nontrivial]` witness on `bidirCycleFin3`: asymmetric positive edge weights (`2` on
clockwise edges `i → i + 1`, `1` on counterclockwise edges `i → i + 2`) satisfy
`bidirCycleFin3.revWeight a ≠ a`, `∀ x, bidirCycleFin3.divergence a x = 0`, and Sabot--Tournier
time-reversal invariance. -/
theorem bidirCycleFin3_map_timeRevEnv_witness :
    ∃ a : bidirCycleFin3.Edge → ℝ,
      (∀ e, 0 < a e) ∧
      (∀ x : Fin 3, bidirCycleFin3.divergence a x = 0) ∧
      (∃ (i j : Fin 3) (h1 : bidirCycleFin3.Adj i j) (h2 : bidirCycleFin3.reverse.Adj i j),
        a ⟨(i, j), h1⟩ ≠ bidirCycleFin3.revWeight a ⟨(i, j), h2⟩) ∧
      (dirichletEnvMeasure bidirCycleFin3 a).map (timeRevEnv bidirCycleFin3) =
        dirichletEnvMeasure bidirCycleFin3.reverse (bidirCycleFin3.revWeight a) := by
  let a : bidirCycleFin3.Edge → ℝ := fun e ↦ if e.1.2 = e.1.1 + 1 then 2 else 1
  have ha : ∀ e, 0 < a e := fun e ↦ by dsimp [a]; split_ifs <;> norm_num
  have hdiv : ∀ x : Fin 3, bidirCycleFin3.divergence a x = 0 := by
    rw [bidirCycleFin3.divergence_eq_zero_iff_isWeightBalanced]; intro x
    rw [Matrix.outWeight_def, Matrix.inWeight_def]
    fin_cases x <;> simp [Fin.sum_univ_three, Digraph.weightMatrix_def, a] <;> norm_num
  have h01 : bidirCycleFin3.Adj 0 1 := by decide
  have hr01 : bidirCycleFin3.reverse.Adj 0 1 := by decide
  refine ⟨a, ha, hdiv, ⟨0, 1, h01, hr01, ?_⟩,
    map_timeRevEnv_dirichletEnvMeasure transGen_bidirCycleFin3' ha hdiv⟩
  simp [Digraph.revWeight_apply, a]

/-- Four-edge strongly connected digraph on `Fin 3` with arcs `0 → 1`, `0 → 2`, `1 → 2`, `2 → 0`,
used to witness sharpness of the zero-divergence hypothesis in
`map_timeRevEnv_dirichletEnvMeasure`. -/
def unbalancedWitnessDigraph : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

/-- Definitional unfolding of `ProbabilityTheory.unbalancedWitnessDigraph`. -/
lemma unbalancedWitnessDigraph_def :
    unbalancedWitnessDigraph =
      ⟨fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)⟩ :=
  rfl

/-- Adjacency characterization for `unbalancedWitnessDigraph`. -/
@[simp, grind =] theorem unbalancedWitnessDigraph_adj (i j : Fin 3) :
    unbalancedWitnessDigraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := Iff.rfl

/-- Decidable adjacency on `unbalancedWitnessDigraph`. -/
instance instDecidableRelUnbalancedWitnessDigraphAdj :
    DecidableRel unbalancedWitnessDigraph.Adj :=
  fun i j ↦ by dsimp [unbalancedWitnessDigraph]; infer_instance

private lemma transGen_unbalancedWitnessDigraph (x y : Fin 3) :
    TransGen unbalancedWitnessDigraph.Adj x y := by
  have h01 : unbalancedWitnessDigraph.Adj 0 1 := by decide
  have h12 : unbalancedWitnessDigraph.Adj 1 2 := by decide
  have h20 : unbalancedWitnessDigraph.Adj 2 0 := by decide
  fin_cases x <;> fin_cases y
  · exact ((TransGen.single h01).tail h12).tail h20
  · exact TransGen.single h01
  · exact (TransGen.single h01).tail h12
  · exact (TransGen.single h12).tail h20
  · exact ((TransGen.single h12).tail h20).tail h01
  · exact TransGen.single h12
  · exact TransGen.single h20
  · exact (TransGen.single h20).tail h01
  · exact ((TransGen.single h20).tail h01).tail h12

/-- **Sharpness of zero divergence**: on the strongly connected digraph `unbalancedWitnessDigraph`,
there exist strictly positive edge weights `a` (`a(0, 1) = 2` and `1` elsewhere) for which
`(dirichletEnvMeasure G a).map (timeRevEnv G) ≠ dirichletEnvMeasure G.reverse (G.revWeight a)`. -/
theorem exists_pos_weights_map_timeRevEnv_dirichletEnvMeasure_ne :
    (∀ x y : Fin 3, TransGen unbalancedWitnessDigraph.Adj x y) ∧
    ∃ a : unbalancedWitnessDigraph.Edge → ℝ, (∀ e, 0 < a e) ∧
      (dirichletEnvMeasure unbalancedWitnessDigraph a).map (timeRevEnv unbalancedWitnessDigraph) ≠
        dirichletEnvMeasure unbalancedWitnessDigraph.reverse
          (unbalancedWitnessDigraph.revWeight a) := by
  let G := unbalancedWitnessDigraph
  let a : G.Edge → ℝ := fun e ↦ if e.1 = (0, 1) then 2 else 1
  have ha : ∀ e, 0 < a e := fun e ↦ by dsimp [a]; split_ifs <;> norm_num
  refine ⟨transGen_unbalancedWitnessDigraph, a, ha, fun heq ↦ ?_⟩
  have hconn := transGen_unbalancedWitnessDigraph
  have hconn_rev : ∀ x y : Fin 3, TransGen G.reverse.Adj x y :=
    G.forall_transGen_reverse_iff.mpr hconn
  let _ (v : Fin 3) : Nonempty (G.OutEdge v) := G.nonempty_outEdge_of_transGen hconn v
  let _ (v : Fin 3) : Nonempty (G.reverse.OutEdge v) :=
    G.reverse.nonempty_outEdge_of_transGen hconn_rev v
  have ha_rev (er : G.reverse.Edge) : 0 < G.revWeight a er := ha (G.edgeRev.symm er)
  have h00 : ¬ G.Adj 0 0 := by decide
  have h01 : G.Adj 0 1 := by decide
  have h02 : G.Adj 0 2 := by decide
  have h10 : ¬ G.Adj 1 0 := by decide
  have h11 : ¬ G.Adj 1 1 := by decide
  have h12 : G.Adj 1 2 := by decide
  have h20 : G.Adj 2 0 := by decide
  have h21 : ¬ G.Adj 2 1 := by decide
  have h22 : ¬ G.Adj 2 2 := by decide
  have hr21 : G.reverse.Adj 2 1 := G.reverse_adj.mpr h12
  let e01 : G.OutEdge 0 := ⟨⟨(0, 1), h01⟩, rfl⟩
  let e02 : G.OutEdge 0 := ⟨⟨(0, 2), h02⟩, rfl⟩
  let e12 : G.OutEdge 1 := ⟨⟨(1, 2), h12⟩, rfl⟩
  let e20 : G.OutEdge 2 := ⟨⟨(2, 0), h20⟩, rfl⟩
  let er21 : G.reverse.OutEdge 2 := ⟨⟨(2, 1), hr21⟩, rfl⟩
  have hcoord : ∀ ω ∈ posSimplexEnv G, timeRevEnv G ω 2 er21 = ω 0 e01 := by
    intro ω hω
    have hω12 : ω 1 e12 = 1 := by
      have hrow := sum_envMatrix_row G ω 1
      rw [hω.2 1, Fin.sum_univ_three, envMatrix_apply_of_not_adj G ω h10,
        envMatrix_apply_of_not_adj G ω h11, envMatrix_apply_of_adj G ω h12] at hrow; linarith
    have hω20 : ω 2 e20 = 1 := by
      have hrow := sum_envMatrix_row G ω 2
      rw [hω.2 2, Fin.sum_univ_three, envMatrix_apply_of_adj G ω h20,
        envMatrix_apply_of_not_adj G ω h21, envMatrix_apply_of_not_adj G ω h22] at hrow; linarith
    have hω02 : ω 0 e02 = 1 - ω 0 e01 := by
      have hrow := sum_envMatrix_row G ω 0
      rw [hω.2 0, Fin.sum_univ_three, envMatrix_apply_of_not_adj G ω h00,
        envMatrix_apply_of_adj G ω h01, envMatrix_apply_of_adj G ω h02] at hrow; linarith
    let p : ℝ := ω 0 e01
    have hp_pos : 0 < p := hω.1 0 e01
    let c : ℝ := (2 + p)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (by linarith)
    let π : Fin 3 → ℝ := ![c, c * p, c]
    have hprob : IsProbDist π := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact hc_pos.le
        · exact (mul_pos hc_pos hp_pos).le
        · exact hc_pos.le
      · rw [Fin.sum_univ_three]
        simp only [π, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; dsimp [c]
        have hden : 2 + p ≠ 0 := by linarith
        field_simp [hden]; ring
    have hstat : IsStationaryMeasure (envMatrix G ω) π := by
      rw [isStationaryMeasure_iff]
      refine funext (by
        rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
        refine ⟨?_, ?_, ?_, fun i ↦ Fin.elim0 i⟩ <;>
          simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.vecMul, dotProduct,
            Fin.sum_univ_three]
        · rw [envMatrix_apply_of_not_adj G ω h00, envMatrix_apply_of_not_adj G ω h10,
            envMatrix_apply_of_adj G ω h20, hω20]; simp [π]
        · rw [envMatrix_apply_of_adj G ω h01, envMatrix_apply_of_not_adj G ω h11,
            envMatrix_apply_of_not_adj G ω h21]; simp [π, p, e01]
        · rw [envMatrix_apply_of_adj G ω h02, envMatrix_apply_of_adj G ω h12,
            envMatrix_apply_of_not_adj G ω h22, hω02, hω12]; simp [π, p]; ring)
    have hπ_eq : stationaryVec (envMatrix G ω) = π :=
      (eq_stationaryVec_envMatrix_of_isStationaryMeasure hconn hω hstat hprob).symm
    rw [timeRevEnv_apply, hπ_eq]
    change (π 1 / π 2) * ω 1 e12 = p
    rw [hω12, mul_one]; simp only [π, Matrix.cons_val_one, Matrix.cons_val]
    exact mul_div_cancel_left₀ p hc_pos.ne'
  let obs : Env G.reverse → ℝ := fun q ↦ q 2 er21
  have hobs_meas : Measurable obs := ((measurable_pi_apply er21).comp
    (WithLp.measurable_ofLp 2 (G.reverse.OutEdge 2 → ℝ))).comp (measurable_pi_apply 2)
  have hint_lhs : (∫ q, obs q ∂((dirichletEnvMeasure G a).map (timeRevEnv G))) = 2 / 3 := by
    rw [integral_map (measurable_timeRevEnv G).aemeasurable hobs_meas.aestronglyMeasurable]
    have hae : (fun ω : Env G ↦ obs (timeRevEnv G ω)) =ᵐ[dirichletEnvMeasure G a]
        fun ω : Env G ↦ ω 0 e01 := by
      filter_upwards [ae_mem_posSimplexEnv_dirichletEnvMeasure G a] with ω hω using hcoord ω hω
    rw [integral_congr_ae hae, show (∫ ω : Env G, ω 0 e01 ∂dirichletEnvMeasure G a) =
        ∫ u : EuclideanSpace ℝ (G.OutEdge 0), u e01 ∂((dirichletEnvMeasure G a).map
          (Function.eval 0)) by
      rw [integral_map (measurable_pi_apply 0).aemeasurable (((measurable_pi_apply e01).comp
        (WithLp.measurable_ofLp 2 (G.OutEdge 0 → ℝ))).aestronglyMeasurable)],
      eval_dirichletEnvMeasure G ha 0,
      TauCeti.Probability.integral_eval_dirichletMeasure (fun eo : G.OutEdge 0 ↦ ha eo.1) e01]
    have hsum0 : (∑ eo : G.OutEdge 0, a eo.1) = 3 := by
      rw [← G.outWeightSum_def, ← G.outWeight_weightMatrix, Matrix.outWeight_def,
        Fin.sum_univ_three, G.weightMatrix_apply_of_not_adj a h00,
        G.weightMatrix_apply_of_adj a h01, G.weightMatrix_apply_of_adj a h02]; simp [a]; norm_num
    rw [hsum0]; simp [e01, a]
  have hint_rhs : (∫ q, obs q ∂dirichletEnvMeasure G.reverse (G.revWeight a)) = 1 / 2 := by
    rw [show (∫ q : Env G.reverse, obs q ∂dirichletEnvMeasure G.reverse (G.revWeight a)) =
        ∫ u : EuclideanSpace ℝ (G.reverse.OutEdge 2), u er21 ∂
          ((dirichletEnvMeasure G.reverse (G.revWeight a)).map (Function.eval 2)) by
      rw [integral_map (measurable_pi_apply 2).aemeasurable (((measurable_pi_apply er21).comp
        (WithLp.measurable_ofLp 2 (G.reverse.OutEdge 2 → ℝ))).aestronglyMeasurable)],
      eval_dirichletEnvMeasure G.reverse ha_rev 2,
      TauCeti.Probability.integral_eval_dirichletMeasure
        (fun er : G.reverse.OutEdge 2 ↦ ha_rev er.1) er21]
    have hsum2 : (∑ er : G.reverse.OutEdge 2, G.revWeight a er.1) = 2 := by
      rw [← G.reverse.outWeightSum_def, G.outWeightSum_reverse, ← G.inWeight_weightMatrix,
        Matrix.inWeight_def, Fin.sum_univ_three, G.weightMatrix_apply_of_adj a h02,
        G.weightMatrix_apply_of_adj a h12, G.weightMatrix_apply_of_not_adj a h22]
      simp [a]; norm_num
    rw [hsum2]; simp [er21, Digraph.revWeight_apply, a]
  have heq_int : (∫ q, obs q ∂((dirichletEnvMeasure G a).map (timeRevEnv G))) =
      ∫ q, obs q ∂dirichletEnvMeasure G.reverse (G.revWeight a) := by rw [heq]
  rw [hint_lhs, hint_rhs] at heq_int; norm_num at heq_int

end SharpnessAndWitnesses
end ProbabilityTheory

