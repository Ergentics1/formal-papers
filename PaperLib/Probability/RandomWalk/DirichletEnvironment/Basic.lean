module

public import PaperLib.Probability.RandomWalk.DirichletEnvironment.Defs
public import PaperLib.Probability.MarkovChain.OcinneidePerturbation

/-!
# Globally Measurable Stationary Vector, Time-Reversed Environment, and Walk Invariance

This module develops the Markov-Chain-Tree stationary vector, the Sabot--Tarrès time-reversed
environment, and directed walk product invariance on finite directed graphs (`Digraph V`), building
on the edge-bundle combinatorics and Dirichlet environment laws of
`PaperLib.Probability.RandomWalk.DirichletEnvironment.Defs`:

* **Globally measurable stationary vector (`ProbabilityTheory.stationaryVec`)**:
  the normalized Markov-Chain-Tree rational map $\pi_P(r) = \tau_P(r) / \sum_{s \in V} \tau_P(s)$,
  globally Borel measurable on `Matrix V V ℝ` and equal to the unique strictly positive stationary
  probability distribution on irreducible stochastic environments.
* **Sabot--Tarrès time-reversed environment (`ProbabilityTheory.timeRevEnv`)**:
  $\check{\omega}(y, \check{e}) = (\pi^\omega(x)/\pi^\omega(y)) \omega(x, e)$ with global
  measurability, simplex preservation, stationary-distribution invariance, and involutivity.
* **Directed walk edge-products and closed-walk invariance (`ProbabilityTheory.walkProd`,
  `ProbabilityTheory.reverseArrowWalk`)**:
  walk reversal (preserving length and strictly involutive across `G.reverse`) and telescoping
  edge-weight product invariance for closed directed walks, together with nontrivial witnesses on
  `Fin 3`.

## Main declarations

* `ProbabilityTheory`: `stationaryVec`, `measurable_stationaryVec_apply`,
  `measurable_stationaryVec`, `stationaryVec_envMatrix_pos`, `sum_stationaryVec_envMatrix`,
  `isProbDist_stationaryVec_envMatrix`, `isStationaryMeasure_stationaryVec_envMatrix`,
  `eq_stationaryVec_envMatrix_of_isStationaryMeasure`, `timeRevEnv`, `envMatrix_timeRevEnv`,
  `measurable_timeRevEnv`, `timeRevEnv_mem_posSimplexEnv`, `stationaryVec_envMatrix_timeRevEnv`,
  `envMatrix_timeRevEnv_timeRevEnv`, `timeRevEnv_timeRevEnv`, `reverseArrowWalk`,
  `length_reverseArrowWalk`, `reverseArrowWalk_reverseArrowWalk`, `walkProd`,
  `walkProd_timeRevEnv_reverseArrowWalk`, `walkProd_timeRevEnv_reverseArrowWalk_eq`,
  `bidirCycleFin3`, `bidirCycleEnvFin3`, `bidirCycleFin3_timeRevEnv_witness`.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal Digraph
open Finset Function MeasureTheory Relation

namespace ProbabilityTheory

/-! ### Globally measurable stationary vector, time-reversed environment, and walk invariance -/

section StationaryAndTimeReversal
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalized Markov-Chain-Tree vector $\pi_P(r) = \tau_P(r) / \sum_{s \in V} \tau_P(s)$, globally
defined on all square matrices `Matrix V V ℝ`. -/
noncomputable def stationaryVec (P : Matrix V V ℝ) (r : V) : ℝ :=
  P.treeWeightSum r / ∑ s : V, P.treeWeightSum s

/-- Definitional unfolding of `ProbabilityTheory.stationaryVec`. -/
lemma stationaryVec_def (P : Matrix V V ℝ) :
    stationaryVec P = fun r ↦ P.treeWeightSum r / ∑ s : V, P.treeWeightSum s := rfl

/-- Pointwise evaluation of `stationaryVec P`. -/
@[grind =] theorem stationaryVec_apply (P : Matrix V V ℝ) (r : V) :
    stationaryVec P r = P.treeWeightSum r / ∑ s : V, P.treeWeightSum s := rfl

private lemma measurable_treeWeightSum (r : V) :
    Measurable fun P : Matrix V V ℝ ↦ P.treeWeightSum r := by
  classical
  have heq : (fun P : Matrix V V ℝ ↦ P.treeWeightSum r) =
      let _ := Classical.decPred (Matrix.IsInArborescence r)
      fun P ↦ ∑ f : {f : V → V // Matrix.IsInArborescence r f},
        ∏ x ∈ univ.erase r, P x (f.1 x) := by
    ext P; rw [Matrix.treeWeightSum_def]; simp_rw [Matrix.arborescenceWeight_def]
  rw [heq]
  exact Finset.measurable_sum _ fun f _ ↦
    Finset.measurable_prod _ fun x _ ↦ Matrix.measurable_apply

/-- Each coordinate `P ↦ stationaryVec P r` is globally Borel measurable on `Matrix V V ℝ`. -/
@[fun_prop] theorem measurable_stationaryVec_apply (r : V) :
    Measurable fun P : Matrix V V ℝ ↦ stationaryVec P r :=
  (measurable_treeWeightSum r).div
    (Finset.measurable_sum univ fun s _ ↦ measurable_treeWeightSum s)

/-- The vector-valued map `stationaryVec : Matrix V V ℝ → (V → ℝ)` is globally measurable. -/
@[fun_prop] theorem measurable_stationaryVec : Measurable (stationaryVec (V := V)) :=
  measurable_pi_iff.mpr measurable_stationaryVec_apply

/-- On a nonempty strongly connected digraph `G`, `stationaryVec (envMatrix G ω)` is strictly
positive at every vertex whenever `ω ∈ posSimplexEnv G`. -/
theorem stationaryVec_envMatrix_pos [Nonempty V] {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G) (r : V) :
    0 < stationaryVec (envMatrix G ω) r := by
  have hirr := isIrreducible_envMatrix hconn hω
  exact div_pos (Matrix.treeWeightSum_pos_of_isIrreducible hirr r)
    (Finset.sum_pos (fun s _ ↦ Matrix.treeWeightSum_pos_of_isIrreducible hirr s) univ_nonempty)

/-- On a nonempty strongly connected digraph `G`, the coordinates of
`stationaryVec (envMatrix G ω)` sum to `1` for every `ω ∈ posSimplexEnv G`. -/
@[simp] theorem sum_stationaryVec_envMatrix [Nonempty V] {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G) :
    ∑ r : V, stationaryVec (envMatrix G ω) r = 1 := by
  have hirr := isIrreducible_envMatrix hconn hω
  have hZ : 0 < ∑ s : V, (envMatrix G ω).treeWeightSum s :=
    Finset.sum_pos (fun s _ ↦ Matrix.treeWeightSum_pos_of_isIrreducible hirr s) univ_nonempty
  simp_rw [stationaryVec_apply, ← Finset.sum_div]; exact div_self hZ.ne'

/-- On a nonempty strongly connected digraph `G`, `stationaryVec (envMatrix G ω)` is a probability
distribution (`IsProbDist`) for every `ω ∈ posSimplexEnv G`. -/
theorem isProbDist_stationaryVec_envMatrix [Nonempty V] {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G) :
    IsProbDist (stationaryVec (envMatrix G ω)) :=
  ⟨fun r ↦ (stationaryVec_envMatrix_pos hconn hω r).le, sum_stationaryVec_envMatrix hconn hω⟩

/-- For every `ω ∈ posSimplexEnv G`, `stationaryVec (envMatrix G ω)` is a stationary measure of
`envMatrix G ω`. -/
theorem isStationaryMeasure_stationaryVec_envMatrix {G : Digraph V} [DecidableRel G.Adj]
    {ω : Env G} (hω : ω ∈ posSimplexEnv G) :
    IsStationaryMeasure (envMatrix G ω) (stationaryVec (envMatrix G ω)) := by
  have hst := isStochasticMatrix_envMatrix hω
  have hsmul : stationaryVec (envMatrix G ω) =
      (∑ s : V, (envMatrix G ω).treeWeightSum s)⁻¹ • (envMatrix G ω).treeWeightSum := by
    ext r; simp [stationaryVec_apply, div_eq_inv_mul]
  rw [isStationaryMeasure_iff, hsmul, Matrix.smul_vecMul,
    (isStationaryMeasure_iff _ _).mp (Matrix.isStationaryMeasure_treeWeightSum hst)]

/-- Uniqueness of the stationary probability distribution on `envMatrix G ω`: any stationary
probability distribution equals `stationaryVec (envMatrix G ω)`. -/
theorem eq_stationaryVec_envMatrix_of_isStationaryMeasure {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G)
    {π : V → ℝ} (hstat : IsStationaryMeasure (envMatrix G ω) π) (hprob : IsProbDist π) :
    π = stationaryVec (envMatrix G ω) :=
  funext (Matrix.stationary_eq_treeWeightSum_div
    (isStochasticMatrix_envMatrix hω) (isIrreducible_envMatrix hconn hω) hstat hprob)

/-- Sabot--Tarrès time-reversed environment on `G.reverse`, defined globally by
$\check{\omega}(y, \check{e}) = (\pi^\omega(x) / \pi^\omega(y)) \, \omega(x, e)$ for every reversed
outgoing edge $\check{e} = (y, x)$ leaving $y$. -/
noncomputable def timeRevEnv (G : Digraph V) [DecidableRel G.Adj] (ω : Env G) : Env G.reverse :=
  fun y ↦ WithLp.toLp 2 fun er ↦
    (stationaryVec (envMatrix G ω) er.1.1.2 / stationaryVec (envMatrix G ω) y) *
      ω er.1.1.2 ⟨⟨(er.1.1.2, y), G.adj_of_reverse_outEdge er⟩, rfl⟩

/-- Definitional unfolding of `ProbabilityTheory.timeRevEnv`. -/
lemma timeRevEnv_def (G : Digraph V) [DecidableRel G.Adj] (ω : Env G) :
    timeRevEnv G ω = fun y ↦ WithLp.toLp 2 fun er ↦
      (stationaryVec (envMatrix G ω) er.1.1.2 / stationaryVec (envMatrix G ω) y) *
        ω er.1.1.2 ⟨⟨(er.1.1.2, y), G.adj_of_reverse_outEdge er⟩, rfl⟩ := rfl

/-- Coordinate evaluation of `timeRevEnv G ω` at vertex `y` and reversed outgoing edge `er`. -/
@[simp, grind =] theorem timeRevEnv_apply (G : Digraph V) [DecidableRel G.Adj] (ω : Env G) (y : V)
    (er : G.reverse.OutEdge y) :
    timeRevEnv G ω y er =
      (stationaryVec (envMatrix G ω) er.1.1.2 / stationaryVec (envMatrix G ω) y) *
        ω er.1.1.2 ⟨⟨(er.1.1.2, y), G.adj_of_reverse_outEdge er⟩, rfl⟩ := rfl

/-- Transition-matrix entries of the time-reversed environment satisfy
`envMatrix G.reverse (timeRevEnv G ω) y x = (π(x) / π(y)) * envMatrix G ω x y`. -/
@[simp, grind =] theorem envMatrix_timeRevEnv (G : Digraph V) [DecidableRel G.Adj] (ω : Env G)
    (y x : V) :
    envMatrix G.reverse (timeRevEnv G ω) y x =
      (stationaryVec (envMatrix G ω) x / stationaryVec (envMatrix G ω) y) *
        envMatrix G ω x y := by
  by_cases h : G.Adj x y
  · have hr : G.reverse.Adj y x := G.reverse_adj.mpr h
    rw [envMatrix_apply_of_adj G.reverse _ hr, envMatrix_apply_of_adj G _ h, timeRevEnv_apply]
  · have hr : ¬ G.reverse.Adj y x := fun hyx ↦ h (G.reverse_adj.mp hyx)
    rw [envMatrix_apply_of_not_adj G.reverse _ hr, envMatrix_apply_of_not_adj G _ h, mul_zero]

/-- The time-reversal map `timeRevEnv G : Env G → Env G.reverse` is globally measurable. -/
@[fun_prop] theorem measurable_timeRevEnv (G : Digraph V) [DecidableRel G.Adj] :
    Measurable (timeRevEnv G) := by
  refine measurable_pi_iff.mpr fun y ↦ (WithLp.measurable_toLp 2 _).comp ?_
  refine measurable_pi_iff.mpr fun er ↦ ?_
  have hstat (z : V) : Measurable fun ω : Env G ↦ stationaryVec (envMatrix G ω) z :=
    (measurable_stationaryVec_apply z).comp (measurable_envMatrix G)
  let e : G.OutEdge er.1.1.2 := ⟨⟨(er.1.1.2, y), G.adj_of_reverse_outEdge er⟩, rfl⟩
  have heval : Measurable fun ω : Env G ↦ ω er.1.1.2 e :=
    ((measurable_pi_apply e).comp
      (WithLp.measurable_ofLp 2 (G.OutEdge er.1.1.2 → ℝ))).comp (measurable_pi_apply er.1.1.2)
  exact ((hstat er.1.1.2).div (hstat y)).mul heval

/-- On a nonempty strongly connected digraph `G`, `timeRevEnv G` maps `posSimplexEnv G` into
`posSimplexEnv G.reverse`. -/
theorem timeRevEnv_mem_posSimplexEnv [Nonempty V] {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G) :
    timeRevEnv G ω ∈ posSimplexEnv G.reverse := by
  have hpos := stationaryVec_envMatrix_pos hconn hω
  have hstat := (isStationaryMeasure_iff _ _).mp (isStationaryMeasure_stationaryVec_envMatrix hω)
  refine ⟨fun y er ↦ ?_, fun y ↦ ?_⟩
  · rw [timeRevEnv_apply]; exact mul_pos (div_pos (hpos er.1.1.2) (hpos y)) (hω.1 _ _)
  · rw [← sum_envMatrix_row G.reverse (timeRevEnv G ω) y]
    simp_rw [envMatrix_timeRevEnv, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [show (∑ x : V, stationaryVec (envMatrix G ω) x * envMatrix G ω x y) =
      stationaryVec (envMatrix G ω) y from congrFun hstat y, div_self (hpos y).ne']

/-- Stationary-distribution invariance under time reversal: on `posSimplexEnv G` for a nonempty
strongly connected digraph `G`, the time-reversed chain shares the exact same stationary
distribution `stationaryVec (envMatrix G ω)`. -/
@[simp] theorem stationaryVec_envMatrix_timeRevEnv [Nonempty V] {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G) :
    stationaryVec (envMatrix G.reverse (timeRevEnv G ω)) = stationaryVec (envMatrix G ω) := by
  symm
  refine eq_stationaryVec_envMatrix_of_isStationaryMeasure
    (G.forall_transGen_reverse_iff.mpr hconn) (timeRevEnv_mem_posSimplexEnv hconn hω) ?_
    (isProbDist_stationaryVec_envMatrix hconn hω)
  rw [isStationaryMeasure_iff]; ext x
  simp only [Matrix.vecMul, dotProduct, envMatrix_timeRevEnv]
  have hpos := stationaryVec_envMatrix_pos hconn hω
  have hst := isStochasticMatrix_envMatrix hω
  calc ∑ y : V, stationaryVec (envMatrix G ω) y *
          ((stationaryVec (envMatrix G ω) x / stationaryVec (envMatrix G ω) y) *
            envMatrix G ω x y)
      = ∑ y : V, stationaryVec (envMatrix G ω) x * envMatrix G ω x y :=
        Finset.sum_congr rfl fun y _ ↦ by
          have hy : stationaryVec (envMatrix G ω) y ≠ 0 := (hpos y).ne'; field_simp [hy]
    _ = stationaryVec (envMatrix G ω) x * ∑ y : V, envMatrix G ω x y := (Finset.mul_sum ..).symm
    _ = stationaryVec (envMatrix G ω) x := by rw [hst.row_sum x, mul_one]

/-- Matrix-level involution: applying `timeRevEnv` twice recovers `envMatrix G ω` for any
`ω ∈ posSimplexEnv G` on a nonempty strongly connected digraph `G`. -/
theorem envMatrix_timeRevEnv_timeRevEnv [Nonempty V] {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G) :
    envMatrix G.reverse.reverse (timeRevEnv G.reverse (timeRevEnv G ω)) = envMatrix G ω := by
  ext x y
  rw [envMatrix_timeRevEnv G.reverse (timeRevEnv G ω) x y,
    stationaryVec_envMatrix_timeRevEnv hconn hω, envMatrix_timeRevEnv G ω y x]
  have hx : stationaryVec (envMatrix G ω) x ≠ 0 := (stationaryVec_envMatrix_pos hconn hω x).ne'
  have hy : stationaryVec (envMatrix G ω) y ≠ 0 := (stationaryVec_envMatrix_pos hconn hω y).ne'
  field_simp [hx, hy]

/-- Coordinatewise involution of `timeRevEnv` on `OutEdge` for `ω ∈ posSimplexEnv G`. -/
theorem timeRevEnv_timeRevEnv_apply [Nonempty V] {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G)
    (x : V) (e : G.OutEdge x) :
    (timeRevEnv G.reverse (timeRevEnv G ω) : Env G) x e = ω x e := by
  have hadj : G.Adj x e.1.1.2 := Digraph.OutEdge.adj_target e
  have hadjrr : G.reverse.reverse.Adj x e.1.1.2 := hadj
  have hmat : envMatrix G.reverse.reverse (timeRevEnv G.reverse (timeRevEnv G ω)) x e.1.1.2 =
      envMatrix G ω x e.1.1.2 := by rw [envMatrix_timeRevEnv_timeRevEnv hconn hω]
  rw [envMatrix_apply_of_adj G.reverse.reverse _ hadjrr, envMatrix_apply_of_adj G _ hadj] at hmat
  have he : (⟨⟨(x, e.1.1.2), hadj⟩, rfl⟩ : G.OutEdge x) = e := by
    rcases e with ⟨⟨⟨_, _⟩, _⟩, rfl⟩; rfl
  exact he ▸ hmat

/-- Environment-level involution: `timeRevEnv G.reverse (timeRevEnv G ω) = ω` for every
`ω ∈ posSimplexEnv G` on a nonempty strongly connected digraph `G`. -/
@[simp] theorem timeRevEnv_timeRevEnv [Nonempty V] {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G) :
    (timeRevEnv G.reverse (timeRevEnv G ω) : Env G) = ω := by
  ext x e; exact timeRevEnv_timeRevEnv_apply hconn hω x e

end StationaryAndTimeReversal

/-! ### Directed walk edge-products, walk reversal, and closed-walk invariance -/

section WalkProducts
variable {V : Type*}

/-- Reverse a directed walk in `G` into a directed walk in `G.reverse` swapping its endpoints. -/
def reverseArrowWalk {G : Digraph V} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk G.AdjHom u v → TauCeti.ArrowWalk G.reverse.AdjHom v u
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ c p e =>
    ((TauCeti.ArrowWalk.nil c).cons ⟨G.reverse_adj.mpr e.down⟩).comp (reverseArrowWalk p)

/-- Reversing the empty walk at `u` gives the empty walk at `u` in `G.reverse`. -/
@[simp, grind =] theorem reverseArrowWalk_nil {G : Digraph V} (u : V) :
    reverseArrowWalk (TauCeti.ArrowWalk.nil (Q := G.AdjHom) u) =
      TauCeti.ArrowWalk.nil (Q := G.reverse.AdjHom) u := rfl

/-- Reversing a walk extended by an arc `e` prepends the reversed arc to `reverseArrowWalk p`. -/
@[simp, grind =] theorem reverseArrowWalk_cons {G : Digraph V} {u b c : V}
    (p : TauCeti.ArrowWalk G.AdjHom u b) (e : G.AdjHom b c) :
    reverseArrowWalk (p.cons e) =
      ((TauCeti.ArrowWalk.nil (Q := G.reverse.AdjHom) c).cons
        ⟨G.reverse_adj.mpr e.down⟩).comp (reverseArrowWalk p) := rfl

/-- Reversing the concatenation of two directed walks reverses each and swaps their order. -/
@[simp] theorem reverseArrowWalk_append {G : Digraph V} {u v z : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) (q : TauCeti.ArrowWalk G.AdjHom v z) :
    reverseArrowWalk (p.comp q) = (reverseArrowWalk q).comp (reverseArrowWalk p) := by
  induction q with
  | nil =>
    change reverseArrowWalk p = (TauCeti.ArrowWalk.nil v).comp (reverseArrowWalk p)
    exact (@Quiver.Path.nil_comp V ⟨G.reverse.AdjHom⟩ v u (reverseArrowWalk p)).symm
  | @cons b c q e ih =>
    let step : TauCeti.ArrowWalk G.reverse.AdjHom c b :=
      (TauCeti.ArrowWalk.nil (Q := G.reverse.AdjHom) c).cons ⟨G.reverse_adj.mpr e.down⟩
    change step.comp (reverseArrowWalk (p.comp q)) =
      (step.comp (reverseArrowWalk q)).comp (reverseArrowWalk p)
    rw [ih]
    exact (@Quiver.Path.comp_assoc V ⟨G.reverse.AdjHom⟩ c b v u step
      (reverseArrowWalk q) (reverseArrowWalk p)).symm

private lemma arrowWalk_length_cons {Q : V → V → Type*} {u b c : V}
    (p : TauCeti.ArrowWalk Q u b) (e : Q b c) :
    (p.cons e).length = p.length + 1 := rfl

private lemma arrowWalk_length_comp {Q : V → V → Type*} {u v z : V}
    (p : TauCeti.ArrowWalk Q u v) (q : TauCeti.ArrowWalk Q v z) :
    (p.comp q).length = p.length + q.length :=
  @Quiver.Path.length_comp V ⟨Q⟩ u v p z q

/-- Walk reversal preserves the number of traversed arcs. -/
@[simp, grind =] theorem length_reverseArrowWalk {G : Digraph V} {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    (reverseArrowWalk w).length = w.length := by
  induction w with
  | nil => rfl
  | @cons b c p e ih =>
    rw [reverseArrowWalk_cons, arrowWalk_length_comp, ih, arrowWalk_length_cons,
      arrowWalk_length_cons]
    exact add_comm _ _

/-- Walk reversal across `G.reverse` is strictly involutive. -/
@[simp, grind =] theorem reverseArrowWalk_reverseArrowWalk {G : Digraph V} {u v : V}
    (w : TauCeti.ArrowWalk G.AdjHom u v) :
    (reverseArrowWalk (reverseArrowWalk w) : TauCeti.ArrowWalk G.AdjHom u v) = w := by
  induction w with
  | nil => rfl
  | @cons b c p e ih =>
    rw [reverseArrowWalk_cons, reverseArrowWalk_append, ih, reverseArrowWalk_cons,
      reverseArrowWalk_nil]
    rfl

/-- Product of transition weights along a directed walk `w` in environment `ω : Env G`. -/
def walkProd (G : Digraph V) (ω : Env G) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk G.AdjHom u v → ℝ
  | _, @Quiver.Path.nil _ .(_) _ => 1
  | _, @Quiver.Path.cons _ .(_) _ b c p e => walkProd G ω p * ω b ⟨⟨(b, c), e.down⟩, rfl⟩

/-- Definitional unfolding of `ProbabilityTheory.walkProd`. -/
lemma walkProd_def (G : Digraph V) (ω : Env G) {u v : V} (w : TauCeti.ArrowWalk G.AdjHom u v) :
    walkProd G ω w =
      match w with
      | @Quiver.Path.nil _ .(_) _ => 1
      | @Quiver.Path.cons _ .(_) _ b c p e => walkProd G ω p * ω b ⟨⟨(b, c), e.down⟩, rfl⟩ := by
  cases w <;> rfl

/-- The empty walk has unit edge-weight product. -/
@[simp, grind =] theorem walkProd_nil (G : Digraph V) (ω : Env G) (u : V) :
    walkProd G ω (TauCeti.ArrowWalk.nil u) = 1 := rfl

/-- Extending a walk by an arc multiplies `walkProd` by that arc's transition weight. -/
@[simp, grind =] theorem walkProd_cons (G : Digraph V) (ω : Env G) {u b c : V}
    (p : TauCeti.ArrowWalk G.AdjHom u b) (e : G.AdjHom b c) :
    walkProd G ω (p.cons e) = walkProd G ω p * ω b ⟨⟨(b, c), e.down⟩, rfl⟩ := rfl

/-- Multiplicativity of `walkProd` under walk concatenation `ArrowWalk.comp`. -/
@[simp, grind =] theorem walkProd_append (G : Digraph V) (ω : Env G) {u v z : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) (q : TauCeti.ArrowWalk G.AdjHom v z) :
    walkProd G ω (p.comp q) = walkProd G ω p * walkProd G ω q := by
  induction q with
  | nil => simp [TauCeti.ArrowWalk.comp]
  | cons q e ih =>
    change walkProd G ω ((p.comp q).cons e) = walkProd G ω p * (walkProd G ω q * _)
    rw [walkProd_cons, ih, mul_assoc]

/-- Telescoping edge-product identity along any directed walk from `u` to `v` under `timeRevEnv`:
`walkProd G.reverse (timeRevEnv G ω) (reverseArrowWalk w) = (π(u) / π(v)) * walkProd G ω w`. -/
theorem walkProd_timeRevEnv_reverseArrowWalk [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} [DecidableRel G.Adj] (hconn : ∀ x y : V, TransGen G.Adj x y)
    {ω : Env G} (hω : ω ∈ posSimplexEnv G) {u v : V} (w : TauCeti.ArrowWalk G.AdjHom u v) :
    walkProd G.reverse (timeRevEnv G ω) (reverseArrowWalk w) =
      (stationaryVec (envMatrix G ω) u / stationaryVec (envMatrix G ω) v) * walkProd G ω w := by
  have hpos := stationaryVec_envMatrix_pos hconn hω
  induction w with
  | nil =>
    rw [reverseArrowWalk_nil, walkProd_nil, walkProd_nil, div_self (hpos u).ne', mul_one]
  | @cons b c p e ih =>
    rw [reverseArrowWalk_cons, walkProd_append, walkProd_cons, walkProd_nil, one_mul, ih,
      walkProd_cons, timeRevEnv_apply]
    have hb : stationaryVec (envMatrix G ω) b ≠ 0 := (hpos b).ne'
    have hc : stationaryVec (envMatrix G ω) c ≠ 0 := (hpos c).ne'
    change (stationaryVec (envMatrix G ω) b / stationaryVec (envMatrix G ω) c *
        ω b ⟨⟨(b, c), e.down⟩, rfl⟩) *
      (stationaryVec (envMatrix G ω) u / stationaryVec (envMatrix G ω) b * walkProd G ω p) =
      stationaryVec (envMatrix G ω) u / stationaryVec (envMatrix G ω) c *
        (walkProd G ω p * ω b ⟨⟨(b, c), e.down⟩, rfl⟩)
    field_simp [hb, hc]

/-- **Closed-walk product invariance**: for every vertex `x`, closed directed walk
`w : TauCeti.ArrowWalk G.AdjHom x x`, and `ω ∈ posSimplexEnv G` on a nonempty strongly connected
digraph `G`, the reversed walk in `timeRevEnv G ω` has the exact same edge-weight product as `w`
in `ω`. -/
@[simp] theorem walkProd_timeRevEnv_reverseArrowWalk_eq [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} [DecidableRel G.Adj] (hconn : ∀ x y : V, TransGen G.Adj x y)
    {ω : Env G} (hω : ω ∈ posSimplexEnv G) {x : V} (w : TauCeti.ArrowWalk G.AdjHom x x) :
    walkProd G.reverse (timeRevEnv G ω) (reverseArrowWalk w) = walkProd G ω w := by
  rw [walkProd_timeRevEnv_reverseArrowWalk hconn hω w,
    div_self (stationaryVec_envMatrix_pos hconn hω x).ne', one_mul]

end WalkProducts

/-! ### Nontrivial concrete witnesses on `Fin 3` -/

section Fin3Witnesses

/-- Bidirected 3-cycle digraph on `Fin 3` (`Adj i j ↔ i ≠ j`), where each vertex has two outgoing
edges `i → i + 1` and `i → i + 2`. -/
def bidirCycleFin3 : Digraph (Fin 3) where Adj i j := i ≠ j

/-- Decidable adjacency on `bidirCycleFin3`. -/
instance instDecidableRelBidirCycleFin3Adj : DecidableRel bidirCycleFin3.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j))

/-- Definitional unfolding of `ProbabilityTheory.bidirCycleFin3`. -/
lemma bidirCycleFin3_def : bidirCycleFin3 = ⟨fun i j : Fin 3 ↦ i ≠ j⟩ := rfl

/-- Adjacency characterization for `bidirCycleFin3`. -/
@[simp] theorem bidirCycleFin3_adj (i j : Fin 3) : bidirCycleFin3.Adj i j ↔ i ≠ j := Iff.rfl

/-- Asymmetric environment on `bidirCycleFin3` assigning probability `2 / 3` to each clockwise step
`i → i + 1` and `1 / 3` to each counterclockwise step `i → i + 2`. -/
noncomputable def bidirCycleEnvFin3 : Env bidirCycleFin3 :=
  fun x ↦ WithLp.toLp 2 fun e ↦ if e.1.1.2 = x + 1 then (2 / 3 : ℝ) else (1 / 3 : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.bidirCycleEnvFin3`. -/
lemma bidirCycleEnvFin3_def :
    bidirCycleEnvFin3 = fun x ↦
      WithLp.toLp 2 fun e ↦ if e.1.1.2 = x + 1 then (2 / 3 : ℝ) else (1 / 3 : ℝ) := rfl

/-- Pointwise evaluation of `bidirCycleEnvFin3`. -/
@[simp] theorem bidirCycleEnvFin3_apply (x : Fin 3) (e : bidirCycleFin3.OutEdge x) :
    bidirCycleEnvFin3 x e = if e.1.1.2 = x + 1 then (2 / 3 : ℝ) else (1 / 3 : ℝ) := rfl

private lemma transGen_bidirCycleFin3 (x y : Fin 3) : TransGen bidirCycleFin3.Adj x y := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : bidirCycleFin3.Adj x (x + 1) := by fin_cases x <;> decide
    have h2 : bidirCycleFin3.Adj (x + 1) x := by fin_cases x <;> decide
    exact (TransGen.single h1).tail h2
  · exact TransGen.single hxy

/-- Concrete `[Nontrivial]` witness on `Fin 3` verifying positive and negative membership in
`posSimplexEnv`, zero and nonzero `divergence` weights, uniform `stationaryVec` `(1/3, 1/3, 1/3)`,
and strict non-reversibility (`timeRevEnv` swaps transition probabilities `2 / 3` and `1 / 3`). -/
theorem bidirCycleFin3_timeRevEnv_witness :
    bidirCycleEnvFin3 ∈ posSimplexEnv bidirCycleFin3 ∧
      (0 : Env bidirCycleFin3) ∉ posSimplexEnv bidirCycleFin3 ∧
      (∀ x : Fin 3, bidirCycleFin3.divergence (fun _ ↦ (1 : ℝ)) x = 0) ∧
      (∃ a : bidirCycleFin3.Edge → ℝ, ∃ x : Fin 3, bidirCycleFin3.divergence a x ≠ 0) ∧
      stationaryVec (envMatrix bidirCycleFin3 bidirCycleEnvFin3) = (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∧
      envMatrix bidirCycleFin3.reverse (timeRevEnv bidirCycleFin3 bidirCycleEnvFin3) 1 0 = 2 / 3 ∧
      envMatrix bidirCycleFin3 bidirCycleEnvFin3 1 0 = 1 / 3 := by
  have hmem : bidirCycleEnvFin3 ∈ posSimplexEnv bidirCycleFin3 := by
    refine ⟨fun x e ↦ ?_, fun x ↦ ?_⟩
    · rw [bidirCycleEnvFin3_apply]; split_ifs <;> norm_num
    · rw [← sum_envMatrix_row]
      fin_cases x <;>
        simp [Fin.sum_univ_three, envMatrix_def, bidirCycleEnvFin3_apply] <;> norm_num
  have hnotmem : (0 : Env bidirCycleFin3) ∉ posSimplexEnv bidirCycleFin3 := by
    intro h0
    have h01 : bidirCycleFin3.Adj 0 1 := by decide
    have hlt := h0.1 0 ⟨⟨(0, 1), h01⟩, rfl⟩; simp at hlt
  have hdiv0 : ∀ x : Fin 3, bidirCycleFin3.divergence (fun _ ↦ (1 : ℝ)) x = 0 := by
    rw [bidirCycleFin3.divergence_eq_zero_iff_isWeightBalanced]; intro x
    rw [Matrix.outWeight_def, Matrix.inWeight_def]
    fin_cases x <;> simp [Fin.sum_univ_three, Digraph.weightMatrix_def]
  have hdiv_ne : ∃ a : bidirCycleFin3.Edge → ℝ, ∃ x : Fin 3,
      bidirCycleFin3.divergence a x ≠ 0 := by
    refine ⟨fun e ↦ if e.1 = (0, 1) then 1 else 0, 0, ?_⟩
    rw [Digraph.divergence_def, ← Digraph.outWeight_weightMatrix, ← Digraph.inWeight_weightMatrix,
      Matrix.outWeight_def, Matrix.inWeight_def]
    simp [Fin.sum_univ_three, Digraph.weightMatrix_def]
  have hunif_prob : IsProbDist (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) :=
    ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
  have hunif_stat :
      IsStationaryMeasure (envMatrix bidirCycleFin3 bidirCycleEnvFin3)
        (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
    rw [isStationaryMeasure_iff]; ext j
    fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, envMatrix_def,
        bidirCycleEnvFin3_apply] <;> norm_num
  have hstat_eq :
      stationaryVec (envMatrix bidirCycleFin3 bidirCycleEnvFin3) =
        fun _ : Fin 3 ↦ (1 / 3 : ℝ) :=
    (eq_stationaryVec_envMatrix_of_isStationaryMeasure transGen_bidirCycleFin3 hmem
      hunif_stat hunif_prob).symm
  have hrev10 :
      envMatrix bidirCycleFin3.reverse (timeRevEnv bidirCycleFin3 bidirCycleEnvFin3) 1 0 =
        2 / 3 := by
    rw [envMatrix_timeRevEnv, hstat_eq]
    have h01 : bidirCycleFin3.Adj 0 1 := by decide
    rw [envMatrix_apply_of_adj _ _ h01, bidirCycleEnvFin3_apply]; norm_num
  have hfwd10 : envMatrix bidirCycleFin3 bidirCycleEnvFin3 1 0 = 1 / 3 := by
    have h10 : bidirCycleFin3.Adj 1 0 := by decide
    rw [envMatrix_apply_of_adj _ _ h10, bidirCycleEnvFin3_apply]; norm_num
  exact ⟨hmem, hnotmem, hdiv0, hdiv_ne, hstat_eq, hrev10, hfwd10⟩

end Fin3Witnesses
end ProbabilityTheory
