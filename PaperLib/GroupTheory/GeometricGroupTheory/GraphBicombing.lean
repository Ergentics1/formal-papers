module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphOneChain
public import PaperLib.GroupTheory.GeometricGroupTheory.SchreierGraph
public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
public import Mathlib.Data.Nat.Dist
public import Mathlib.Topology.Instances.Nat

/-!
# Globally Stable Graph Bicombings, Lazarovich's Bounds, and Graph End / Ray Invariants

This module develops rational bicombings on simple graphs `X : SimpleGraph V`, globally stable
bicombings (`GSB1`--`GSB5`), Lazarovich's $\ell^\infty$ and local $\ell^1$ lower-bound lemmas,
unconditional globally stable bicombings on trees and finite connected graphs, quasi-isometry
invariance of `SimpleGraph.endCount`, König's isometric geodesic ray lemma (with nonemptiness of
the sequential Gromov boundary), and Mineyev's bicombing predicate.

## Main declarations

- `SimpleGraph.geodesicInterval`, `SimpleGraph.edgeNbhd`, `SimpleGraph.edgeNbhdBall`: graph geodesic
  intervals $[x, y]$ and combinatorial $r$-edge neighborhoods $\mathcal{N}_r(A)$ and balls.
- `SimpleGraph.IsRatBicombing`, `SimpleGraph.IsQuasigeodesicBicombingWith`,
  `SimpleGraph.IsQuasigeodesicBicombing`, `SimpleGraph.IsEquivariantBicombing`,
  `SimpleGraph.IsAntisymmetricBicombing`, `SimpleGraph.HasBoundedDefectWith`,
  `SimpleGraph.HasBoundedDefect`, `SimpleGraph.IsGloballyStableBicombing`: axioms `(GSB1)`--`(GSB5)`
  and their bundled conjunction, together with Remark 3.2 (`l1Norm_le_mul_dist_of_boundedDefect`),
  Remark 3.4 (`geodesicAvgBicombing`), tree bicombings
  (`IsTree.isGloballyStableBicombing_geodesicAvgBicombing`), and finite-graph bicombings
  (`Connected.isGloballyStableBicombing_geodesicAvgBicombing_of_finite`).
- `SimpleGraph.exists_linfNorm_bound_of_bicombing`,
  `SimpleGraph.one_le_l1Norm_restrictUnoriented_edgeBall`,
  `SimpleGraph.exists_posCoeff_lower_bound_edgeBall_of_isQuasiTransitive`: Lazarovich's Section 3
  lemmas (uniform $\ell^\infty$ bound, local $\ell^1 \ge 1$ lower bound on balls of radius
  $2\delta_1 + 1$, and uniform positive single-dart weight lower bound $\lambda^{-1}$).
- `SimpleGraph.endEquivOfQuasiIsometry`, `SimpleGraph.endCount_eq_of_isQuasiIsometry`,
  `SimpleGraph.Connected.exists_isometric_ray`,
  `SimpleGraph.nonempty_gromovBoundary_withGraphDist_of_infinite`,
  `SimpleGraph.HasMineyevBicombing`: quasi-isometry invariance of ends, König geodesic rays,
  nonempty Gromov boundaries, and Mineyev's bicombing predicate.
-/

public section

namespace SimpleGraph

/-! ### 1. Geodesic Intervals and Combinatorial Edge Neighborhoods -/

section IntervalsAndNeighborhoods

variable {V : Type*} (X : SimpleGraph V)

/-- Graph geodesic interval $[x, y] = \{ z \in V \mid d_X(x, z) + d_X(z, y) = d_X(x, y) \}$. -/
@[expose] def geodesicInterval (x y : V) : Set V :=
  { z : V | X.dist x z + X.dist z y = X.dist x y }

lemma geodesicInterval_def (x y : V) :
    X.geodesicInterval x y = { z : V | X.dist x z + X.dist z y = X.dist x y } := rfl

@[simp, grind =] theorem mem_geodesicInterval_iff {x y z : V} :
    z ∈ X.geodesicInterval x y ↔ X.dist x z + X.dist z y = X.dist x y := Iff.rfl

theorem left_mem_geodesicInterval (x y : V) : x ∈ X.geodesicInterval x y := by simp

theorem right_mem_geodesicInterval (x y : V) : y ∈ X.geodesicInterval x y := by simp

/-- Symmetry $[x, y] = [y, x]$ of `SimpleGraph.geodesicInterval`. -/
theorem geodesicInterval_comm (x y : V) : X.geodesicInterval x y = X.geodesicInterval y x := by
  ext z; simp [SimpleGraph.dist_comm, add_comm]

/-- Combinatorial $r$-edge neighborhood $\mathcal{N}_r(A)$ consisting of all edges in `X.edgeSet`
both of whose endpoints lie at graph distance $\le r$ from a single vertex of `A`. -/
@[expose] def edgeNbhd (r : ℕ) (A : Set V) : Set (Sym2 V) :=
  { e ∈ X.edgeSet | ∃ a ∈ A, ∀ v ∈ e, X.dist a v ≤ r }

lemma edgeNbhd_def (r : ℕ) (A : Set V) :
    X.edgeNbhd r A = { e ∈ X.edgeSet | ∃ a ∈ A, ∀ v ∈ e, X.dist a v ≤ r } := rfl

@[simp, grind =] theorem mem_edgeNbhd_iff {r : ℕ} {A : Set V} {e : Sym2 V} :
    e ∈ X.edgeNbhd r A ↔ e ∈ X.edgeSet ∧ ∃ a ∈ A, ∀ v ∈ e, X.dist a v ≤ r := Iff.rfl

/-- Combinatorial $r$-edge ball $\mathcal{N}_r(\{z\})$ centered at a vertex `z : V`. -/
@[expose] def edgeNbhdBall (r : ℕ) (z : V) : Set (Sym2 V) := X.edgeNbhd r {z}

lemma edgeNbhdBall_def (r : ℕ) (z : V) : X.edgeNbhdBall r z = X.edgeNbhd r {z} := rfl

@[simp, grind =] theorem mem_edgeNbhdBall_iff {r : ℕ} {z : V} {e : Sym2 V} :
    e ∈ X.edgeNbhdBall r z ↔ e ∈ X.edgeSet ∧ ∀ v ∈ e, X.dist z v ≤ r := by simp [edgeNbhdBall_def]

variable {X}

/-- Every edge in `X.edgeNbhd r A` belongs to `X.edgeSet`. -/
theorem edgeNbhd_subset_edgeSet {r : ℕ} {A : Set V} : X.edgeNbhd r A ⊆ X.edgeSet := fun _ h ↦ h.1

/-- Monotonicity of `SimpleGraph.edgeNbhd` in both the radius `r` and vertex subset `A`. -/
theorem edgeNbhd_mono {r₁ r₂ : ℕ} {A₁ A₂ : Set V} (hr : r₁ ≤ r₂) (hA : A₁ ⊆ A₂) :
    X.edgeNbhd r₁ A₁ ⊆ X.edgeNbhd r₂ A₂ :=
  fun _ ⟨he, a, ha, hv⟩ ↦ ⟨he, a, hA ha, fun v hve ↦ (hv v hve).trans hr⟩

/-- Union distributivity of `SimpleGraph.edgeNbhd`. -/
theorem edgeNbhd_union (r : ℕ) (A B : Set V) :
    X.edgeNbhd r (A ∪ B) = X.edgeNbhd r A ∪ X.edgeNbhd r B := by
  ext e; simp only [mem_edgeNbhd_iff, Set.mem_union]
  exact ⟨fun ⟨he, a, hab, hv⟩ ↦ hab.elim (fun ha ↦ .inl ⟨he, a, ha, hv⟩)
      fun hb ↦ .inr ⟨he, a, hb, hv⟩,
    fun h ↦ h.elim (fun ⟨he, a, ha, hv⟩ ↦ ⟨he, a, .inl ha, hv⟩)
      fun ⟨he, a, hb, hv⟩ ↦ ⟨he, a, .inr hb, hv⟩⟩

/-- Graph automorphisms `f : X ≃g X` preserve `edgeNbhdBall r` via `Sym2.map f`. -/
theorem sym2_map_edgeBall (f : X ≃g X) (r : ℕ) (z : V) :
    Sym2.map f '' X.edgeNbhdBall r z = X.edgeNbhdBall r (f z) := by
  ext e'; constructor
  · rintro ⟨e, he_ball, rfl⟩; obtain ⟨he, hv⟩ := (X.mem_edgeNbhdBall_iff).mp he_ball
    induction e using Sym2.ind with | _ u v =>
      change s(f u, f v) ∈ X.edgeNbhdBall r (f z)
      refine (X.mem_edgeNbhdBall_iff).mpr ⟨f.map_rel_iff.mpr he, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · simpa using hv u (Sym2.mem_mk_left u v)
      · simpa using hv v (Sym2.mem_mk_right u v)
  · intro he'; obtain ⟨he'_ed, hv'⟩ := (X.mem_edgeNbhdBall_iff).mp he'
    induction e' using Sym2.ind with | _ u' v' =>
      refine ⟨s(f.symm u', f.symm v'), (X.mem_edgeNbhdBall_iff).mpr
        ⟨f.symm.map_rel_iff.mpr he'_ed, fun w hw ↦ ?_⟩, by simp⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · simpa using (f.symm.dist_eq (f z) u').trans_le (hv' u' (Sym2.mem_mk_left u' v'))
      · simpa using (f.symm.dist_eq (f z) v').trans_le (hv' v' (Sym2.mem_mk_right u' v'))

private lemma walk_dist_getVert {x y : V} {p : X.Walk x y} (hp : p.length = X.dist x y)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    X.dist (p.getVert i) (p.getVert j) = j - i := by
  have heq : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  have hsub := length_eq_dist_of_subwalk hp
    ((((p.drop i).isSubwalk_take (j - i)).trans (p.isSubwalk_drop i)).copy rfl heq rfl rfl)
  rw [← hsub, Walk.length_copy, Walk.take_length, Walk.drop_length, min_eq_left (by omega)]

/-- Every vertex on a shortest walk `p : X.Walk x y` (`p.length = X.dist x y`) lies in
`X.geodesicInterval x y`. -/
theorem mem_geodesicInterval_of_mem_support_of_length_eq_dist {x y z : V} {p : X.Walk x y}
    (hp : p.length = X.dist x y) (hz : z ∈ p.support) : z ∈ X.geodesicInterval x y := by
  classical
  have htake := length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hz)
  have hdrop := length_eq_dist_of_subwalk hp (p.isSubwalk_dropUntil hz)
  rw [X.mem_geodesicInterval_iff, ← htake, ← hdrop, ← Walk.length_append, Walk.take_spec, hp]

/-- On a connected graph, `[x, y]` equals the union of supports of all shortest walks from `x` to
`y`. -/
theorem Connected.geodesicInterval_eq_biUnion_geodesic_support (hconn : X.Connected) (x y : V) :
    X.geodesicInterval x y =
      ⋃ (p : X.Walk x y) (_ : p.length = X.dist x y), { z : V | z ∈ p.support } := by
  ext z; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_,
    fun ⟨_, hp, hz⟩ ↦ mem_geodesicInterval_of_mem_support_of_length_eq_dist hp hz⟩
  obtain ⟨p₁, hp₁⟩ := hconn.exists_walk_length_eq_dist x z
  obtain ⟨p₂, hp₂⟩ := hconn.exists_walk_length_eq_dist z y
  exact ⟨p₁.append p₂, by rw [Walk.length_append, hp₁, hp₂, (X.mem_geodesicInterval_iff).mp hz],
    (Walk.mem_support_append_iff p₁ p₂).mpr (.inl p₁.end_mem_support)⟩

/-- For `1 ≤ r`, every edge traversed by a walk `p` belongs to `X.edgeNbhd r {w | w ∈ p.support}`.
-/
theorem Walk.edges_subset_edgeNbhd_support {x y : V} (p : X.Walk x y) {r : ℕ} (hr : 1 ≤ r) :
    { e : Sym2 V | e ∈ p.edges } ⊆ X.edgeNbhd r { w : V | w ∈ p.support } := by
  induction p with
  | nil => simp
  | @cons u w y h q ih =>
    intro e he; simp only [Set.mem_ofPred_eq, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · refine ⟨h, u, by simp, fun v hv ↦ ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · simp
      · exact (dist_eq_one_iff_adj.mpr h).le.trans hr
    · exact edgeNbhd_mono le_rfl (fun _ hz ↦ List.mem_cons_of_mem _ hz) (ih hq)

private lemma finite_walk_reachable_le [LocallyFinite X] {A : Set V} (hA : A.Finite) :
    ∀ r : ℕ, { v : V | ∃ a ∈ A, ∃ p : X.Walk a v, p.length ≤ r }.Finite
  | 0 => hA.subset fun _ ⟨_, ha, p, hp⟩ ↦ (Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp)) ▸ ha
  | r + 1 => by
    have ih := finite_walk_reachable_le hA r
    refine (ih.union (ih.biUnion fun v _ ↦ (X.neighborSet v).toFinite)).subset ?_
    rintro v ⟨a, ha, p, hp⟩
    rcases hp0 : p.length with _ | k
    · exact .inl ⟨a, ha, p, by omega⟩
    · have hnil : ¬ p.reverse.Nil := by
        rw [Walk.not_nil_iff_lt_length, Walk.length_reverse]; omega
      let w := p.reverse.snd
      have hadj : X.Adj v w := p.reverse.adj_snd hnil
      let q : X.Walk a w := p.reverse.tail.reverse
      have hq_len : q.length ≤ r := by
        have ht := p.reverse.length_tail_add_one hnil
        rw [Walk.length_reverse] at ht ⊢; omega
      exact .inr (Set.mem_biUnion ⟨a, ha, q, hq_len⟩ hadj.symm)

/-- On a locally finite connected graph, every closed metric ball `{v | X.dist z v ≤ r}` is finite.
-/
theorem Connected.finite_dist_le [LocallyFinite X] (hconn : X.Connected) (z : V) (r : ℕ) :
    { v : V | X.dist z v ≤ r }.Finite := by
  refine (finite_walk_reachable_le (X := X) (Set.finite_singleton z) r).subset fun v hv ↦ ?_
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist z v; exact ⟨z, rfl, p, hp.trans_le hv⟩

/-- On a locally finite connected graph, `X.edgeNbhd r A` is finite for every finite `A : Set V`. -/
theorem Connected.finite_edgeNbhd [LocallyFinite X] (hconn : X.Connected) {A : Set V}
    (hA : A.Finite) (r : ℕ) : (X.edgeNbhd r A).Finite := by
  let B := ⋃ a ∈ A, { v : V | X.dist a v ≤ r }
  have hB : B.Finite := hA.biUnion fun a _ ↦ hconn.finite_dist_le a r
  refine ((hB.prod hB).image fun uv : V × V ↦ s(uv.1, uv.2)).subset ?_
  rintro e ⟨_, a, ha, hv⟩
  induction e using Sym2.ind with | _ u v =>
    exact ⟨(u, v), ⟨Set.mem_biUnion ha (hv u (Sym2.mem_mk_left u v)),
      Set.mem_biUnion ha (hv v (Sym2.mem_mk_right u v))⟩, rfl⟩

/-- On a locally finite connected graph, every edge ball `X.edgeNbhdBall r z` is finite. -/
theorem Connected.finite_edgeBall [LocallyFinite X] (hconn : X.Connected) (r : ℕ) (z : V) :
    (X.edgeNbhdBall r z).Finite := hconn.finite_edgeNbhd (Set.finite_singleton z) r

/-- On a locally finite connected quasi-transitive graph, edge balls of any fixed radius `r` have
uniformly bounded cardinality. -/
theorem Connected.exists_ncard_edgeBall_le_of_isQuasiTransitive [LocallyFinite X]
    (hconn : X.Connected) (hqt : X.IsQuasiTransitive) (r : ℕ) :
    ∃ M : ℕ, ∀ z : V, (X.edgeNbhdBall r z).ncard ≤ M := by
  classical
  let Q := MulAction.orbitRel.Quotient (X ≃g X) V
  have : Finite Q := hqt
  let : Fintype Q := Fintype.ofFinite Q
  refine ⟨Finset.univ.sup fun q : Q ↦ (X.edgeNbhdBall r q.out).ncard, fun z ↦ ?_⟩
  let qz : Q := Quotient.mk _ z
  obtain ⟨f, hf⟩ := Quotient.exact (Quotient.out_eq qz)
  have hf' : f z = qz.out := hf
  have hfz : f.symm qz.out = z := by rw [← hf', f.symm_apply_apply]
  have himg : Sym2.map f.symm '' X.edgeNbhdBall r qz.out = X.edgeNbhdBall r z := by
    rw [sym2_map_edgeBall, hfz]
  have hcard : (X.edgeNbhdBall r z).ncard ≤ (X.edgeNbhdBall r qz.out).ncard := by
    rw [← himg]; exact Set.ncard_image_le (hconn.finite_edgeBall r qz.out)
  exact hcard.trans (Finset.le_sup (f := fun q : Q ↦ (X.edgeNbhdBall r q.out).ncard)
    (Finset.mem_univ qz))

end IntervalsAndNeighborhoods

/-! ### 2. Globally Stable Bicombings `(GSB1)`--`(GSB5)` and Remark 3.2 -/

section BicombingDefs

variable {V : Type*} (X : SimpleGraph V)

/-- `(GSB1)`: `q : V → V → X.RatOneChain` is a rational bicombing if `∂(q x y) = y - x` for all
`x, y` and `q x x = 0` for all `x`. -/
@[expose] def IsRatBicombing (q : V → V → X.RatOneChain) : Prop :=
  (∀ x y : V, RatOneChain.boundary (q x y) = Finsupp.single y 1 - Finsupp.single x 1) ∧
    ∀ x : V, q x x = 0

lemma isRatBicombing_def (q : V → V → X.RatOneChain) :
    X.IsRatBicombing q =
      ((∀ x y : V, RatOneChain.boundary (q x y) = Finsupp.single y 1 - Finsupp.single x 1) ∧
        ∀ x : V, q x x = 0) := rfl

@[simp, grind =] theorem isRatBicombing_iff {q : V → V → X.RatOneChain} :
    X.IsRatBicombing q ↔
      (∀ x y : V, RatOneChain.boundary (q x y) = Finsupp.single y 1 - Finsupp.single x 1) ∧
        ∀ x : V, q x x = 0 := Iff.rfl

/-- Quantitative `(GSB2)`: `q` is `(δ₁, C₁)`-quasigeodesic if `0 ≤ C₁` and for all `x, y : V`,
`|\mathrm{supp}(q(x, y))| ⊆ \mathcal{N}_{\delta_1}(p)` for every shortest walk `p : X.Walk x y`
(`p.length = X.dist x y`), and `‖q x y‖₁ ≤ C₁ * X.dist x y`. -/
@[expose] def IsQuasigeodesicBicombingWith (δ₁ : ℕ) (C₁ : ℝ) (q : V → V → X.RatOneChain) : Prop :=
  0 ≤ C₁ ∧ ∀ x y : V,
    (∀ p : X.Walk x y, p.length = X.dist x y →
      ((q x y).unorientedSupport : Set (Sym2 V)) ⊆ X.edgeNbhd δ₁ { w : V | w ∈ p.support }) ∧
      (q x y).l1Norm ≤ C₁ * (X.dist x y : ℝ)

lemma isQuasigeodesicBicombingWith_def (δ₁ : ℕ) (C₁ : ℝ) (q : V → V → X.RatOneChain) :
    X.IsQuasigeodesicBicombingWith δ₁ C₁ q =
      (0 ≤ C₁ ∧ ∀ x y : V,
        (∀ p : X.Walk x y, p.length = X.dist x y →
          ((q x y).unorientedSupport : Set (Sym2 V)) ⊆ X.edgeNbhd δ₁ { w : V | w ∈ p.support }) ∧
          (q x y).l1Norm ≤ C₁ * (X.dist x y : ℝ)) := rfl

@[simp, grind =] theorem isQuasigeodesicBicombingWith_iff {δ₁ : ℕ} {C₁ : ℝ}
    {q : V → V → X.RatOneChain} :
    X.IsQuasigeodesicBicombingWith δ₁ C₁ q ↔
      0 ≤ C₁ ∧ ∀ x y : V,
        (∀ p : X.Walk x y, p.length = X.dist x y →
          ((q x y).unorientedSupport : Set (Sym2 V)) ⊆ X.edgeNbhd δ₁ { w : V | w ∈ p.support }) ∧
          (q x y).l1Norm ≤ C₁ * (X.dist x y : ℝ) := Iff.rfl

/-- `(GSB2)`: `q` is a quasigeodesic bicombing if it is `(δ₁, C₁)`-quasigeodesic for some
`(δ₁, C₁)`. -/
@[expose] def IsQuasigeodesicBicombing (q : V → V → X.RatOneChain) : Prop :=
  ∃ (δ₁ : ℕ) (C₁ : ℝ), X.IsQuasigeodesicBicombingWith δ₁ C₁ q

lemma isQuasigeodesicBicombing_def (q : V → V → X.RatOneChain) :
    X.IsQuasigeodesicBicombing q =
      ∃ (δ₁ : ℕ) (C₁ : ℝ), X.IsQuasigeodesicBicombingWith δ₁ C₁ q := rfl

@[simp, grind =] theorem isQuasigeodesicBicombing_iff {q : V → V → X.RatOneChain} :
    X.IsQuasigeodesicBicombing q ↔
      ∃ (δ₁ : ℕ) (C₁ : ℝ), X.IsQuasigeodesicBicombingWith δ₁ C₁ q := Iff.rfl

/-- `(GSB3)`: `q` is `G`-equivariant if `g • q(x, y) = q(g • x, g • y)` for all `g : G` and
`x, y : V`. -/
@[expose] def IsEquivariantBicombing (G : Type*) [Group G] [MulAction G V] [X.IsIsometricAction G]
    (q : V → V → X.RatOneChain) : Prop :=
  ∀ (g : G) (x y : V), RatOneChain.smulChain g (q x y) = q (g • x) (g • y)

lemma isEquivariantBicombing_def (G : Type*) [Group G] [MulAction G V] [X.IsIsometricAction G]
    (q : V → V → X.RatOneChain) :
    X.IsEquivariantBicombing G q =
      ∀ (g : G) (x y : V), RatOneChain.smulChain g (q x y) = q (g • x) (g • y) := rfl

@[simp, grind =] theorem isEquivariantBicombing_iff {G : Type*} [Group G] [MulAction G V]
    [X.IsIsometricAction G] {q : V → V → X.RatOneChain} :
    X.IsEquivariantBicombing G q ↔
      ∀ (g : G) (x y : V), RatOneChain.smulChain g (q x y) = q (g • x) (g • y) := Iff.rfl

/-- `(GSB4)`: `q` is antisymmetric if `q x y = -q y x` for all `x, y : V`. -/
@[expose] def IsAntisymmetricBicombing (q : V → V → X.RatOneChain) : Prop :=
  ∀ x y : V, q x y = -q y x

lemma isAntisymmetricBicombing_def (q : V → V → X.RatOneChain) :
    X.IsAntisymmetricBicombing q = ∀ x y : V, q x y = -q y x := rfl

@[simp, grind =] theorem isAntisymmetricBicombing_iff {q : V → V → X.RatOneChain} :
    X.IsAntisymmetricBicombing q ↔ ∀ x y : V, q x y = -q y x := Iff.rfl

/-- Quantitative `(GSB5)`: `q` has defect bounded by `D` (`0 ≤ D`) if
`‖q x y + q y z + q z x‖₁ ≤ D` for all `x, y, z : V`. -/
@[expose] def HasBoundedDefectWith (D : ℝ) (q : V → V → X.RatOneChain) : Prop :=
  0 ≤ D ∧ ∀ x y z : V, (q x y + q y z + q z x).l1Norm ≤ D

lemma hasBoundedDefectWith_def (D : ℝ) (q : V → V → X.RatOneChain) :
    X.HasBoundedDefectWith D q = (0 ≤ D ∧ ∀ x y z : V, (q x y + q y z + q z x).l1Norm ≤ D) := rfl

@[simp, grind =] theorem hasBoundedDefectWith_iff {D : ℝ} {q : V → V → X.RatOneChain} :
    X.HasBoundedDefectWith D q ↔ 0 ≤ D ∧ ∀ x y z : V, (q x y + q y z + q z x).l1Norm ≤ D := Iff.rfl

/-- `(GSB5)`: `q` has bounded defect if `X.HasBoundedDefectWith D q` holds for some `D : ℝ`. -/
@[expose] def HasBoundedDefect (q : V → V → X.RatOneChain) : Prop :=
  ∃ D : ℝ, X.HasBoundedDefectWith D q

lemma hasBoundedDefect_def (q : V → V → X.RatOneChain) :
    X.HasBoundedDefect q = ∃ D : ℝ, X.HasBoundedDefectWith D q := rfl

@[simp, grind =] theorem hasBoundedDefect_iff {q : V → V → X.RatOneChain} :
    X.HasBoundedDefect q ↔ ∃ D : ℝ, X.HasBoundedDefectWith D q := Iff.rfl

/-- Globally stable bicombing on `X`: a map `q : V → V → X.RatOneChain` satisfying
`(GSB1)`--`(GSB5)` with respect to the full automorphism group `X ≃g X`. -/
@[expose] def IsGloballyStableBicombing (q : V → V → X.RatOneChain) : Prop :=
  X.IsRatBicombing q ∧ X.IsQuasigeodesicBicombing q ∧ X.IsEquivariantBicombing (X ≃g X) q ∧
    X.IsAntisymmetricBicombing q ∧ X.HasBoundedDefect q

lemma isGloballyStableBicombing_def (q : V → V → X.RatOneChain) :
    X.IsGloballyStableBicombing q =
      (X.IsRatBicombing q ∧ X.IsQuasigeodesicBicombing q ∧ X.IsEquivariantBicombing (X ≃g X) q ∧
        X.IsAntisymmetricBicombing q ∧ X.HasBoundedDefect q) := rfl

@[simp, grind =] theorem isGloballyStableBicombing_iff {q : V → V → X.RatOneChain} :
    X.IsGloballyStableBicombing q ↔
      X.IsRatBicombing q ∧ X.IsQuasigeodesicBicombing q ∧ X.IsEquivariantBicombing (X ≃g X) q ∧
        X.IsAntisymmetricBicombing q ∧ X.HasBoundedDefect q := Iff.rfl

variable {X}

/-- Antisymmetry over `ℚ` forces vanishing on the diagonal: `q x x = 0`. -/
theorem IsAntisymmetricBicombing.diag_eq_zero {q : V → V → X.RatOneChain}
    (hanti : X.IsAntisymmetricBicombing q) (x : V) : q x x = 0 := by
  ext d; have h := congrArg (fun a ↦ a.signedCoeff d) (hanti x x)
  rw [RatOneChain.signedCoeff_neg] at h; rw [RatOneChain.signedCoeff_zero]; linarith

/-- Triangle-defect bound `‖q x z - q x y - q y z‖₁ ≤ D` for an antisymmetric bicombing of defect
`D`. -/
theorem HasBoundedDefectWith.l1Norm_sub_sub_le {D : ℝ} {q : V → V → X.RatOneChain}
    (hanti : X.IsAntisymmetricBicombing q) (hdef : X.HasBoundedDefectWith D q) (x y z : V) :
    (q x z - q x y - q y z).l1Norm ≤ D := by
  have h := hdef.2 x y z; rw [hanti z x, ← RatOneChain.l1Norm_neg] at h
  have heq : -(q x y + q y z + -q x z) = q x z - q x y - q y z := by abel
  rwa [heq] at h

/-- **Remark 3.2**: On a connected locally finite graph admitting a quasi-transitive isometric
action of `G`, any `G`-equivariant antisymmetric rational chain assignment `q` with bounded defect
`D` automatically satisfies a linear $\ell^1$ bound `‖q x y‖₁ ≤ C₁ * X.dist x y`. -/
theorem l1Norm_le_mul_dist_of_boundedDefect {G : Type*} [Group G] [MulAction G V]
    [X.IsIsometricAction G] [LocallyFinite X] (hconn : X.Connected)
    (hfin : Finite (MulAction.orbitRel.Quotient G V)) {D : ℝ} {q : V → V → X.RatOneChain}
    (heq : X.IsEquivariantBicombing G q) (hanti : X.IsAntisymmetricBicombing q)
    (hdef : X.HasBoundedDefectWith D q) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x y : V, (q x y).l1Norm ≤ C₁ * (X.dist x y : ℝ) := by
  classical
  let Q := MulAction.orbitRel.Quotient G V
  let : Fintype Q := Fintype.ofFinite Q
  let edgeSup : Q → NNReal := fun o ↦
    (X.neighborFinset o.out).sup fun w ↦ Real.toNNReal (q o.out w).l1Norm
  let M : ℝ := ((Finset.univ.sup edgeSup : NNReal) : ℝ)
  have hM_nn : 0 ≤ M := NNReal.coe_nonneg _
  have hadj_le : ∀ {u v : V}, X.Adj u v → (q u v).l1Norm ≤ M := by
    intro u v huv; let ou : Q := Quotient.mk _ u
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq ou)
    have hgu : g • u = ou.out := hg
    have hadj' : X.Adj ou.out (g • v) := by rw [← hgu]; exact (X.mulActionIso g).map_rel_iff.mpr huv
    have hnorm : (q u v).l1Norm = (q ou.out (g • v)).l1Norm := by
      rw [← hgu, ← heq g u v, RatOneChain.l1Norm_smulChain]
    rw [hnorm]
    have h1 : Real.toNNReal (q ou.out (g • v)).l1Norm ≤ edgeSup ou :=
      Finset.le_sup (f := fun w ↦ Real.toNNReal (q ou.out w).l1Norm)
        ((mem_neighborFinset X ou.out (g • v)).mpr hadj')
    have hle := NNReal.coe_le_coe.mpr (h1.trans (Finset.le_sup (Finset.mem_univ ou)))
    rwa [Real.coe_toNNReal _ (q ou.out (g • v)).l1Norm_nonneg] at hle
  refine ⟨M + D, add_nonneg hM_nn hdef.1, fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y; rw [← hp]
  have hwalk : ∀ {a b : V} (w : X.Walk a b), (q a b).l1Norm ≤ (M + D) * (w.length : ℝ) := by
    intro a b w; induction w with
    | nil => simp [hanti.diag_eq_zero]
    | @cons a c b hac w' ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have hdiff := hdef.l1Norm_sub_sub_le hanti a c b
      have htri : (q a b).l1Norm ≤ (q a c + q c b).l1Norm + (q a b - q a c - q c b).l1Norm := by
        have heq_ab : q a b = (q a c + q c b) + (q a b - q a c - q c b) := by abel
        nth_rw 1 [heq_ab]; exact RatOneChain.l1Norm_add_le _ _
      linarith [RatOneChain.l1Norm_add_le (q a c) (q c b), hadj_le hac, ih]
  exact hwalk p

end BicombingDefs

/-! ### 3. Remark 3.4 (Geodesic Average Bicombing) and Tree / Finite Models -/

section GeodesicAverageAndModels

variable {V : Type*} (X : SimpleGraph V)

/-- Set of all shortest walks (`p.length = X.dist x y`) from `x` to `y` in `X`. -/
@[expose] def geodesicWalkSet (x y : V) : Set (X.Walk x y) :=
  { p : X.Walk x y | p.length = X.dist x y }

lemma geodesicWalkSet_def (x y : V) :
    X.geodesicWalkSet x y = { p : X.Walk x y | p.length = X.dist x y } := rfl

@[simp, grind =] theorem mem_geodesicWalkSet_iff {x y : V} {p : X.Walk x y} :
    p ∈ X.geodesicWalkSet x y ↔ p.length = X.dist x y := Iff.rfl

/-- **Remark 3.4**: Canonical rational geodesic-average bicombing
$p(x, y) = \frac{1}{n(x, y)} \sum_{p \in \mathrm{Geo}(x, y)} [p]$ when `X.geodesicWalkSet x y` is
finite (and `0` otherwise). -/
noncomputable def geodesicAvgBicombing (x y : V) : X.RatOneChain := by
  classical
  exact if h : (X.geodesicWalkSet x y).Finite then
    (h.toFinset.card : ℚ)⁻¹ • ∑ p ∈ h.toFinset, RatOneChain.walkChain p
  else 0

variable {X}

lemma geodesicAvgBicombing_of_finite {x y : V} (h : (X.geodesicWalkSet x y).Finite) :
    X.geodesicAvgBicombing x y =
      (h.toFinset.card : ℚ)⁻¹ • ∑ p ∈ h.toFinset, RatOneChain.walkChain p := by
  unfold geodesicAvgBicombing; simp [h]

private lemma finite_walks_of_length [LocallyFinite X] :
    ∀ (n : ℕ) (x y : V), { p : X.Walk x y | p.length = n }.Finite
  | 0, x, y => by
    by_cases hxy : x = y
    · subst hxy; refine (Set.finite_singleton Walk.nil).subset fun p hp ↦ ?_
      cases p with | nil => rfl | cons _ _ => simp at hp
    · refine Set.finite_empty.subset fun p hp ↦ (hxy (Walk.eq_of_length_eq_zero hp)).elim
  | n + 1, x, y => by
    let S : Set (Σ w : X.neighborSet x, { q : X.Walk w.1 y // q.length = n }) := Set.univ
    have hfinS : S.Finite := by
      let _ : ∀ w : X.neighborSet x, Finite { q : X.Walk w.1 y // q.length = n } :=
        fun w ↦ (finite_walks_of_length n w.1 y).to_subtype
      exact Set.finite_univ
    refine (hfinS.image fun s ↦ Walk.cons s.1.2 s.2.1).subset fun p hp ↦ ?_
    cases p with
    | nil => simp at hp
    | @cons _ w _ hadj q =>
      simp only [Set.mem_ofPred_eq, Walk.length_cons, Nat.add_right_cancel_iff] at hp
      exact ⟨⟨⟨w, hadj⟩, ⟨q, hp⟩⟩, trivial, rfl⟩

/-- On a locally finite graph, `X.geodesicWalkSet x y` is finite for all `x, y : V`. -/
theorem finite_geodesicWalkSet [LocallyFinite X] (x y : V) : (X.geodesicWalkSet x y).Finite :=
  finite_walks_of_length (X.dist x y) x y

/-- On a connected locally finite graph, `X.geodesicAvgBicombing` satisfies `(GSB1)`. -/
theorem Connected.isRatBicombing_geodesicAvgBicombing [LocallyFinite X] (hconn : X.Connected) :
    X.IsRatBicombing X.geodesicAvgBicombing := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have hfin := X.finite_geodesicWalkSet x y
    rw [geodesicAvgBicombing_of_finite hfin, LinearMap.map_smul, map_sum]
    obtain ⟨p₀, hp₀⟩ := hconn.exists_walk_length_eq_dist x y
    have hne : hfin.toFinset.Nonempty := ⟨p₀, hfin.mem_toFinset.mpr hp₀⟩
    have hcard : (hfin.toFinset.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hsum : ∑ p ∈ hfin.toFinset, RatOneChain.boundary (RatOneChain.walkChain p) =
        (hfin.toFinset.card : ℚ) • (Finsupp.single y 1 - Finsupp.single x 1) := by
      rw [Finset.sum_congr rfl fun p _ ↦ RatOneChain.boundary_walkChain p, Finset.sum_const,
        Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · have hfin := X.finite_geodesicWalkSet x x
    rw [geodesicAvgBicombing_of_finite hfin]
    have hzero : ∑ p ∈ hfin.toFinset, RatOneChain.walkChain p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hlen : p.length = 0 := by simpa using hfin.mem_toFinset.mp hp
      cases p with | nil => rfl | cons _ _ => simp at hlen
    rw [hzero, smul_zero]

/-- On any simple graph, `X.geodesicAvgBicombing` is antisymmetric (`(GSB4)`). -/
theorem isAntisymmetricBicombing_geodesicAvgBicombing :
    X.IsAntisymmetricBicombing X.geodesicAvgBicombing := by
  classical
  intro x y
  let revEquiv : X.geodesicWalkSet y x ≃ X.geodesicWalkSet x y :=
    { toFun := fun p ↦ ⟨p.1.reverse, (X.mem_geodesicWalkSet_iff).mpr
        (by rw [Walk.length_reverse, SimpleGraph.dist_comm]; exact p.2)⟩
      invFun := fun p ↦ ⟨p.1.reverse, (X.mem_geodesicWalkSet_iff).mpr
        (by rw [Walk.length_reverse, SimpleGraph.dist_comm]; exact p.2)⟩
      left_inv := fun p ↦ Subtype.ext (Walk.reverse_reverse p.1)
      right_inv := fun p ↦ Subtype.ext (Walk.reverse_reverse p.1) }
  by_cases hxy : (X.geodesicWalkSet x y).Finite
  · have hyx : (X.geodesicWalkSet y x).Finite := by
      have : Finite (X.geodesicWalkSet x y) := hxy.to_subtype
      have : Finite (X.geodesicWalkSet y x) := Finite.of_equiv _ revEquiv.symm
      exact Set.toFinite _
    rw [geodesicAvgBicombing_of_finite hxy, geodesicAvgBicombing_of_finite hyx, ← smul_neg]
    let eFin : hyx.toFinset ≃ hxy.toFinset :=
      { toFun := fun p ↦ ⟨p.1.reverse, hxy.mem_toFinset.mpr
          ((X.mem_geodesicWalkSet_iff).mpr (by
            rw [Walk.length_reverse, SimpleGraph.dist_comm]; exact hyx.mem_toFinset.mp p.2))⟩
        invFun := fun p ↦ ⟨p.1.reverse, hyx.mem_toFinset.mpr
          ((X.mem_geodesicWalkSet_iff).mpr (by
            rw [Walk.length_reverse, SimpleGraph.dist_comm]; exact hxy.mem_toFinset.mp p.2))⟩
        left_inv := fun p ↦ Subtype.ext (Walk.reverse_reverse p.1)
        right_inv := fun p ↦ Subtype.ext (Walk.reverse_reverse p.1) }
    have hcard : hyx.toFinset.card = hxy.toFinset.card := by simpa using Fintype.card_congr eFin
    rw [hcard, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_bij (fun p _ ↦ p.reverse) (fun p hp ↦ (eFin.symm ⟨p, hp⟩).2)
      (fun p₁ _ p₂ _ h ↦ by simpa [Walk.reverse_reverse] using congrArg Walk.reverse h)
      (fun q hq ↦ ⟨q.reverse, (eFin ⟨q, hq⟩).2, Walk.reverse_reverse q⟩)
      (fun p _ ↦ by simp [RatOneChain.walkChain_reverse])
  · have hyx : ¬ (X.geodesicWalkSet y x).Finite := fun hyx ↦ hxy (by
      have : Finite (X.geodesicWalkSet y x) := hyx.to_subtype
      have : Finite (X.geodesicWalkSet x y) := Finite.of_equiv _ revEquiv
      exact Set.toFinite _)
    unfold geodesicAvgBicombing; simp [hxy, hyx]

private lemma walk_map_symm_map {V : Type*} {X : SimpleGraph V} (f : X ≃g X) {u v : V}
    (w : X.Walk u v) :
    ((w.map f.toHom).map f.symm.toHom).copy (f.symm_apply_apply u) (f.symm_apply_apply v) = w := by
  have hcomp : f.symm.toHom.comp f.toHom = Hom.id := by ext z; exact f.symm_apply_apply z
  have h1 : (w.map f.toHom).map f.symm.toHom =
      w.copy (f.symm_apply_apply u).symm (f.symm_apply_apply v).symm := by
    refine (Walk.map_map f.toHom f.symm.toHom w).trans ?_
    exact (Walk.map_eq_of_eq w Hom.id hcomp).trans (by simp)
  rw [h1]; simp

/-- On any simple graph, `X.geodesicAvgBicombing` is `(X ≃g X)`-equivariant (`(GSB3)`). -/
theorem isEquivariantBicombing_geodesicAvgBicombing :
    X.IsEquivariantBicombing (X ≃g X) X.geodesicAvgBicombing := by
  classical
  intro f x y
  let mapEquiv : X.geodesicWalkSet x y ≃ X.geodesicWalkSet (f x) (f y) :=
    { toFun := fun p ↦ ⟨p.1.map f.toHom, (X.mem_geodesicWalkSet_iff).mpr
        (by rw [Walk.length_map, f.dist_eq]; exact p.2)⟩
      invFun := fun p ↦ ⟨(p.1.map f.symm.toHom).copy (f.symm_apply_apply x)
        (f.symm_apply_apply y), (X.mem_geodesicWalkSet_iff).mpr
        (by rw [Walk.length_copy, Walk.length_map, ← f.dist_eq]; exact p.2)⟩
      left_inv := fun p ↦ Subtype.ext (walk_map_symm_map f p.1)
      right_inv := fun p ↦ Subtype.ext (by
        change (Walk.copy _ _ _).map f.toHom = p.1
        rw [Walk.map_copy]; exact walk_map_symm_map f.symm p.1) }
  change RatOneChain.smulChain f (X.geodesicAvgBicombing x y) = X.geodesicAvgBicombing (f x) (f y)
  by_cases hxy : (X.geodesicWalkSet x y).Finite
  · have hfxy : (X.geodesicWalkSet (f x) (f y)).Finite := by
      have : Finite (X.geodesicWalkSet x y) := hxy.to_subtype
      have : Finite (X.geodesicWalkSet (f x) (f y)) := Finite.of_equiv _ mapEquiv
      exact Set.toFinite _
    rw [RatOneChain.smulChain_def]
    have hiso : X.mulActionIso f = f := by ext v; rfl
    rw [hiso, geodesicAvgBicombing_of_finite hxy, geodesicAvgBicombing_of_finite hfxy,
      RatOneChain.mapIso_smul, RatOneChain.mapIso_sum]
    let eFin : hxy.toFinset ≃ hfxy.toFinset :=
      { toFun := fun p ↦ ⟨p.1.map f.toHom, hfxy.mem_toFinset.mpr
          ((mapEquiv ⟨p.1, hxy.mem_toFinset.mp p.2⟩).2)⟩
        invFun := fun q ↦ ⟨(q.1.map f.symm.toHom).copy (f.symm_apply_apply x)
          (f.symm_apply_apply y), hxy.mem_toFinset.mpr
          ((mapEquiv.symm ⟨q.1, hfxy.mem_toFinset.mp q.2⟩).2)⟩
        left_inv := fun p ↦ Subtype.ext (walk_map_symm_map f p.1)
        right_inv := fun q ↦ Subtype.ext (by
          change (Walk.copy _ _ _).map f.toHom = q.1
          rw [Walk.map_copy]; exact walk_map_symm_map f.symm q.1) }
    have hcard : hxy.toFinset.card = hfxy.toFinset.card := by simpa using Fintype.card_congr eFin
    rw [hcard]; congr 1
    exact Finset.sum_bij (fun p hp ↦ (eFin ⟨p, hp⟩).1) (fun p hp ↦ (eFin ⟨p, hp⟩).2)
      (fun p₁ hp₁ p₂ hp₂ h ↦ congrArg Subtype.val (eFin.injective (Subtype.ext h)))
      (fun q hq ↦ ⟨(eFin.symm ⟨q, hq⟩).1, (eFin.symm ⟨q, hq⟩).2,
        congrArg Subtype.val (eFin.apply_symm_apply ⟨q, hq⟩)⟩)
      (fun p _ ↦ RatOneChain.mapIso_walkChain f p)
  · have hfxy : ¬ (X.geodesicWalkSet (f x) (f y)).Finite := fun hfxy ↦ hxy (by
      have : Finite (X.geodesicWalkSet (f x) (f y)) := hfxy.to_subtype
      have : Finite (X.geodesicWalkSet x y) := Finite.of_equiv _ mapEquiv.symm
      exact Set.toFinite _)
    have h1 : X.geodesicAvgBicombing x y = 0 := by unfold geodesicAvgBicombing; simp [hxy]
    have h2 : X.geodesicAvgBicombing (f x) (f y) = 0 := by unfold geodesicAvgBicombing; simp [hfxy]
    rw [h1, h2, RatOneChain.smulChain_zero]

/-- On any simple graph, `(X.geodesicAvgBicombing x y).l1Norm ≤ X.dist x y`. -/
theorem l1Norm_geodesicAvgBicombing_le_dist (x y : V) :
    (X.geodesicAvgBicombing x y).l1Norm ≤ (X.dist x y : ℝ) := by
  by_cases hfin : (X.geodesicWalkSet x y).Finite
  · rw [geodesicAvgBicombing_of_finite hfin, RatOneChain.l1Norm_smul]
    by_cases h0 : hfin.toFinset.card = 0
    · simp [h0]
    · have hpos : (0 : ℝ) < (hfin.toFinset.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      rw [Rat.cast_inv, Rat.cast_natCast, abs_of_pos (inv_pos.mpr hpos)]
      calc (hfin.toFinset.card : ℝ)⁻¹ * (∑ p ∈ hfin.toFinset, RatOneChain.walkChain p).l1Norm
        _ ≤ (hfin.toFinset.card : ℝ)⁻¹ *
            ∑ p ∈ hfin.toFinset, (RatOneChain.walkChain p).l1Norm :=
          mul_le_mul_of_nonneg_left (RatOneChain.l1Norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
        _ ≤ (hfin.toFinset.card : ℝ)⁻¹ * ∑ _p ∈ hfin.toFinset, (X.dist x y : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_)
            (inv_nonneg.mpr hpos.le)
          have hgeo : p.length = X.dist x y := hfin.mem_toFinset.mp hp
          exact (RatOneChain.l1Norm_walkChain_le_length p).trans_eq (by exact_mod_cast hgeo)
        _ = (X.dist x y : ℝ) := by simp [Finset.sum_const, inv_mul_cancel_left₀ hpos.ne']
  · have h0 : X.geodesicAvgBicombing x y = 0 := by unfold geodesicAvgBicombing; simp [hfin]
    rw [h0, RatOneChain.l1Norm_zero]; exact Nat.cast_nonneg _

/-- On any combinatorial tree `X.IsTree`, the rational boundary operator
`RatOneChain.boundary : X.RatOneChain →ₗ[ℚ] (V →₀ ℚ)` is injective. -/
theorem IsTree.boundary_injective (hT : X.IsTree) :
    Function.Injective (RatOneChain.boundary (X := X)) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha; rw [LinearMap.mem_ker] at ha; by_contra hne
  have hor_ne : a.orientedSupport.Nonempty :=
    RatOneChain.orientedSupport_nonempty_iff_l1Norm_pos.mpr
      (lt_of_le_of_ne a.l1Norm_nonneg (Ne.symm (RatOneChain.l1Norm_eq_zero_iff.not.mpr hne)))
  obtain ⟨d₀, hd₀⟩ := hor_ne
  let o : V := d₀.fst
  let V_a : Finset V := a.orientedSupport.biUnion fun d ↦ {d.fst, d.snd}
  have hd₀_snd : d₀.snd ∈ V_a := Finset.mem_biUnion.mpr ⟨d₀, hd₀, by simp⟩
  obtain ⟨v, hv_mem, hv_max⟩ := V_a.exists_max_image (fun w ↦ X.dist o w) ⟨d₀.snd, hd₀_snd⟩
  have hv_ne_o : v ≠ o := fun hvo ↦ by
    subst hvo; have hle := hv_max d₀.snd hd₀_snd; rw [SimpleGraph.dist_self] at hle
    exact d₀.snd_ne_fst (hT.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)).symm
  let p : V := hT.treeParent o v
  have hp_child : hT.IsChild o p v := hT.isChild_treeParent hv_ne_o
  have hedge_of_mem : ∀ d ∈ a.orientedSupport, (v = d.fst ∨ v = d.snd) → d.edge = s(p, v) := by
    intro d hd hvd; rcases hvd with rfl | rfl
    · have hsnd_le := hv_max d.snd (Finset.mem_biUnion.mpr ⟨d, hd, by simp⟩)
      rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp d.adj with hc | hc
      · have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2; omega
      · change s(d.fst, d.snd) = s(p, d.fst); rw [hc.unique_parent hp_child]; exact Sym2.eq_swap
    · have hfst_le := hv_max d.fst (Finset.mem_biUnion.mpr ⟨d, hd, by simp⟩)
      rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp d.adj with hc | hc
      · change s(d.fst, d.snd) = s(p, d.snd); rw [hc.unique_parent hp_child]
      · have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2; omega
  obtain ⟨d_v, hd_v_or, hv_dv⟩ := Finset.mem_biUnion.mp hv_mem
  have hv_in : v = d_v.fst ∨ v = d_v.snd := by simpa using hv_dv
  have huniq : ∀ d ∈ a.orientedSupport, (v = d.fst ∨ v = d.snd) → d = d_v := by
    intro d hd hvd
    have hde := (hedge_of_mem d hd hvd).trans (hedge_of_mem d_v hd_v_or hv_in).symm
    rcases (dart_edge_eq_iff d d_v).mp hde with h | h
    · exact h
    · subst h; exact (RatOneChain.symm_notMem_orientedSupport hd_v_or hd).elim
  let evalAt : (V →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lapply v
  have hbd_sum : evalAt (RatOneChain.boundary a) =
      evalAt (a.posCoeff d_v • (Finsupp.single d_v.snd 1 - Finsupp.single d_v.fst 1)) := by
    rw [RatOneChain.boundary_eq_sum_orientedSupport, map_sum]
    refine Finset.sum_eq_single d_v (fun d hd hne_dv ↦ ?_) (fun hnot ↦ (hnot hd_v_or).elim)
    have hnv : ¬ (v = d.fst ∨ v = d.snd) := fun hv' ↦ hne_dv (huniq d hd hv')
    push Not at hnv; rw [Finsupp.lapply_apply]
    simp [Finsupp.single_eq_of_ne hnv.2, Finsupp.single_eq_of_ne hnv.1]
  have hpos_dv : 0 < a.posCoeff d_v := by
    rw [RatOneChain.posCoeff_eq_signedCoeff_of_mem_orientedSupport hd_v_or]
    exact RatOneChain.mem_orientedSupport_iff.mp hd_v_or
  rw [ha, map_zero, Finsupp.lapply_apply] at hbd_sum
  simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hbd_sum
  rcases hv_in with rfl | rfl
  · rw [Finsupp.single_eq_of_ne d_v.fst_ne_snd, Finsupp.single_eq_same] at hbd_sum; linarith
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne d_v.snd_ne_fst] at hbd_sum; linarith

/-- On any tree `hT : X.IsTree` (even without local finiteness), `X.geodesicWalkSet x y` is the
singleton `{hT.uniquePath x y}`, and `X.geodesicAvgBicombing x y = walkChain (hT.uniquePath x y)`.
-/
theorem IsTree.geodesicAvgBicombing_eq_walkChain_uniquePath (hT : X.IsTree) (x y : V) :
    X.geodesicAvgBicombing x y = RatOneChain.walkChain (hT.uniquePath x y) := by
  classical
  have hset : X.geodesicWalkSet x y = {hT.uniquePath x y} := by
    ext p; rw [X.mem_geodesicWalkSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hp ↦ hT.uniquePath_eq_of_isPath (p.isPath_of_length_eq_dist hp),
      fun h ↦ h ▸ hT.uniquePath_length_eq_dist x y⟩
  have hfin : (X.geodesicWalkSet x y).Finite := hset ▸ Set.finite_singleton _
  rw [geodesicAvgBicombing_of_finite hfin]
  have hto : hfin.toFinset = {hT.uniquePath x y} := by ext p; simp [hset]
  simp [hto]

/-- **standard Lean axioms Model 1 (Trees)**: Every combinatorial tree `hT : X.IsTree` admits a
globally stable
rational bicombing (`X.geodesicAvgBicombing`) with defect `0` (`HasBoundedDefectWith 0`) and
quasigeodesic constants `(δ₁, C₁) = (1, 1)`. -/
theorem IsTree.isGloballyStableBicombing_geodesicAvgBicombing (hT : X.IsTree) :
    X.IsGloballyStableBicombing X.geodesicAvgBicombing ∧
      X.HasBoundedDefectWith 0 X.geodesicAvgBicombing ∧
      X.IsQuasigeodesicBicombingWith 1 1 X.geodesicAvgBicombing := by
  have hrat : X.IsRatBicombing X.geodesicAvgBicombing := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [hT.geodesicAvgBicombing_eq_walkChain_uniquePath, RatOneChain.boundary_walkChain]
    · rw [hT.geodesicAvgBicombing_eq_walkChain_uniquePath, hT.uniquePath_self,
        RatOneChain.walkChain_nil]
  have hdef0 : X.HasBoundedDefectWith 0 X.geodesicAvgBicombing := by
    refine ⟨le_rfl, fun x y z ↦ ?_⟩
    have hzero : X.geodesicAvgBicombing x y + X.geodesicAvgBicombing y z +
        X.geodesicAvgBicombing z x = 0 := by
      apply hT.boundary_injective
      rw [map_add, map_add, map_zero, hrat.1 x y, hrat.1 y z, hrat.1 z x]; abel
    rw [hzero, RatOneChain.l1Norm_zero]
  have hqg : X.IsQuasigeodesicBicombingWith 1 1 X.geodesicAvgBicombing := by
    refine ⟨zero_le_one, fun x y ↦ ⟨fun p hp ↦ ?_, ?_⟩⟩
    · have hp_eq : p = hT.uniquePath x y :=
        hT.uniquePath_eq_of_isPath (p.isPath_of_length_eq_dist hp)
      rw [hT.geodesicAvgBicombing_eq_walkChain_uniquePath, ← hp_eq]
      exact (RatOneChain.unorientedSupport_walkChain_subset p).trans
        (p.edges_subset_edgeNbhd_support le_rfl)
    · simpa using X.l1Norm_geodesicAvgBicombing_le_dist x y
  exact ⟨⟨hrat, ⟨1, 1, hqg⟩, X.isEquivariantBicombing_geodesicAvgBicombing,
    X.isAntisymmetricBicombing_geodesicAvgBicombing, ⟨0, hdef0⟩⟩, hdef0, hqg⟩

/-- **standard Lean axioms Model 2 (Finite Connected Graphs)**: Every finite connected graph
(`[Finite V]`,
`hconn : X.Connected`) admits a globally stable rational bicombing (`X.geodesicAvgBicombing`). -/
theorem Connected.isGloballyStableBicombing_geodesicAvgBicombing_of_finite [Finite V]
    (hconn : X.Connected) : X.IsGloballyStableBicombing X.geodesicAvgBicombing := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : LocallyFinite X := fun _ ↦ Fintype.ofFinite _
  have hdist_le : ∀ u v : V, X.dist u v ≤ Fintype.card V := fun u v ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    rw [← hp]; exact (p.isPath_of_length_eq_dist hp).length_lt.le
  refine ⟨hconn.isRatBicombing_geodesicAvgBicombing, ⟨Fintype.card V, 1, zero_le_one, fun x y ↦
      ⟨fun p _ e he ↦ ⟨(X.geodesicAvgBicombing x y).unorientedSupport_subset_edgeSet he,
        x, p.start_mem_support, fun v _ ↦ hdist_le x v⟩,
        by simpa using X.l1Norm_geodesicAvgBicombing_le_dist x y⟩⟩,
    X.isEquivariantBicombing_geodesicAvgBicombing,
    X.isAntisymmetricBicombing_geodesicAvgBicombing,
    ⟨3 * (Fintype.card V : ℝ), by positivity, fun x y z ↦ ?_⟩⟩
  have h1 := (X.l1Norm_geodesicAvgBicombing_le_dist x y).trans (Nat.cast_le.mpr (hdist_le x y))
  have h2 := (X.l1Norm_geodesicAvgBicombing_le_dist y z).trans (Nat.cast_le.mpr (hdist_le y z))
  have h3 := (X.l1Norm_geodesicAvgBicombing_le_dist z x).trans (Nat.cast_le.mpr (hdist_le z x))
  linarith [RatOneChain.l1Norm_add_le (X.geodesicAvgBicombing x y + X.geodesicAvgBicombing y z)
    (X.geodesicAvgBicombing z x),
    RatOneChain.l1Norm_add_le (X.geodesicAvgBicombing x y) (X.geodesicAvgBicombing y z)]

/-- Non-vacuity and non-tautology witness on `completeGraph (Fin 2)`: `geodesicAvgBicombing` is a
globally stable bicombing, while the zero map fails `IsRatBicombing` (hence fails
`IsGloballyStableBicombing`). -/
theorem exists_and_not_isGloballyStableBicombing_completeGraph_fin2 :
    (∃ q : Fin 2 → Fin 2 → (completeGraph (Fin 2)).RatOneChain,
      (completeGraph (Fin 2)).IsGloballyStableBicombing q) ∧
    (∃ q : Fin 2 → Fin 2 → (completeGraph (Fin 2)).RatOneChain,
      ¬ (completeGraph (Fin 2)).IsGloballyStableBicombing q) := by
  have hconn : (completeGraph (Fin 2)).Connected := connected_top
  refine ⟨⟨_, hconn.isGloballyStableBicombing_geodesicAvgBicombing_of_finite⟩,
    ⟨fun _ _ ↦ 0, fun h ↦ ?_⟩⟩
  have h01 := h.1.1 0 1; rw [map_zero] at h01
  have heval := congrArg (fun b : Fin 2 →₀ ℚ ↦ b 1) h01; simp at heval

end GeodesicAverageAndModels

/-! ### 4. Uniform $\ell^\infty$ and Local $\ell^1$ Bicombing Bounds -/

section LazarovichSection3

variable {V : Type*} {X : SimpleGraph V}

/-- Quantitative uniform $\ell^\infty$ bound: for any `(δ₁, C₁)`-quasigeodesic, antisymmetric
rational chain map `q` with bounded defect `D` on a connected graph `X`,
`(q x y).linfNorm ≤ C₁ * (2 * δ₁ + 2) + 2 * D` for all `x, y : V`. -/
theorem linfNorm_le_of_bicombing (hconn : X.Connected) {δ₁ : ℕ} {C₁ D : ℝ}
    {q : V → V → X.RatOneChain} (hqg : X.IsQuasigeodesicBicombingWith δ₁ C₁ q)
    (hanti : X.IsAntisymmetricBicombing q) (hdef : X.HasBoundedDefectWith D q) (x y : V) :
    (q x y).linfNorm ≤ C₁ * (2 * (δ₁ : ℝ) + 2) + 2 * D := by
  have hB : 0 ≤ C₁ * (2 * (δ₁ : ℝ) + 2) + 2 * D := by
    have := hqg.1; have := hdef.1; positivity
  rw [RatOneChain.linfNorm_le_iff hB]; intro d
  by_cases hd : d ∈ (q x y).orientedSupport
  · let z : V := d.snd
    have hcutoff : ∀ w : V, ∃ w' : V, X.dist w' z ≤ δ₁ + 1 ∧ (q w w').signedCoeff d = 0 := by
      intro w; by_cases hw : δ₁ + 1 ≤ X.dist w z
      · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w z
        let k : ℕ := X.dist w z - (δ₁ + 1)
        have hk_le : k ≤ p.length := by omega
        refine ⟨p.getVert k, ?_, ?_⟩
        · have hd_wz := walk_dist_getVert hp hk_le le_rfl
          rw [p.getVert_length, hp] at hd_wz; omega
        · let p₁ : X.Walk w (p.getVert k) := p.take k
          have hp₁_geo : p₁.length = X.dist w (p.getVert k) :=
            length_eq_dist_of_subwalk hp (p.isSubwalk_take k)
          have hnot : d.edge ∉ X.edgeNbhd δ₁ { u : V | u ∈ p₁.support } := by
            rintro ⟨_, u, hu, hdist⟩
            obtain ⟨i, rfl, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu
            have hi_le_k : i ≤ k := by dsimp [p₁] at hi_le; rw [Walk.take_length] at hi_le; omega
            have hd_uz := walk_dist_getVert hp (hi_le_k.trans hk_le) le_rfl
            have hle_δ := hdist z (Sym2.mem_mk_right d.fst d.snd)
            dsimp [p₁] at hle_δ; rw [Walk.take_getVert, min_eq_right hi_le_k] at hle_δ
            rw [p.getVert_length, hp] at hd_uz; omega
          by_contra hne
          exact hnot ((hqg.2 w _).1 p₁ hp₁_geo
            (RatOneChain.dart_edge_mem_unorientedSupport_iff.mpr hne))
      · exact ⟨w, by omega, by rw [hanti.diag_eq_zero w, RatOneChain.signedCoeff_zero]⟩
    obtain ⟨x', hx'_dist, hx'_zero⟩ := hcutoff x
    obtain ⟨y', hy'_dist, hy'_zero⟩ := hcutoff y
    have hy'y_zero : (q y' y).signedCoeff d = 0 := by
      rw [hanti y' y, RatOneChain.signedCoeff_neg, hy'_zero, neg_zero]
    have hd_x'y' : X.dist x' y' ≤ 2 * δ₁ + 2 := by
      have htri := hconn.dist_triangle (u := x') (v := z) (w := y')
      have hzy' : X.dist z y' = X.dist y' z := SimpleGraph.dist_comm
      omega
    have hl1_x'y' : (q x' y').l1Norm ≤ C₁ * (2 * (δ₁ : ℝ) + 2) :=
      (hqg.2 x' y').2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hd_x'y') hqg.1)
    have hrem : (q x y - q x x' - q x' y' - q y' y).l1Norm ≤ 2 * D := by
      have h1 := hdef.l1Norm_sub_sub_le hanti x x' y
      have h2 := hdef.l1Norm_sub_sub_le hanti x' y' y
      have heq : q x y - q x x' - q x' y' - q y' y =
          (q x y - q x x' - q x' y) + (q x' y - q x' y' - q y' y) := by abel
      rw [heq]; linarith [RatOneChain.l1Norm_add_le
        (q x y - q x x' - q x' y) (q x' y - q x' y' - q y' y)]
    have hcoeff_rem := (q x y - q x x' - q x' y' - q y' y).abs_signedCoeff_le_l1Norm d
    simp only [RatOneChain.signedCoeff_sub, hx'_zero, hy'y_zero, sub_zero, Rat.cast_sub]
      at hcoeff_rem
    have hcoeff_x'y' := (q x' y').abs_signedCoeff_le_l1Norm d
    rw [RatOneChain.posCoeff_eq_signedCoeff_of_mem_orientedSupport hd]
    linarith [le_abs_self ((q x y).signedCoeff d : ℝ),
      abs_sub_abs_le_abs_sub ((q x y).signedCoeff d : ℝ) ((q x' y').signedCoeff d : ℝ)]
  · rw [RatOneChain.posCoeff_eq_zero_of_notMem_orientedSupport hd, Rat.cast_zero]; exact hB

/-- Every quasigeodesic, antisymmetric rational chain map `q` with bounded defect on a connected
graph `X` satisfies a uniform positive $\ell^\infty$ bound
`∃ B > 0, ∀ x y : V, (q x y).linfNorm ≤ B`. -/
theorem exists_linfNorm_bound_of_bicombing (hconn : X.Connected) {q : V → V → X.RatOneChain}
    (hqg : X.IsQuasigeodesicBicombing q) (hanti : X.IsAntisymmetricBicombing q)
    (hdef : X.HasBoundedDefect q) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : V, (q x y).linfNorm ≤ B := by
  obtain ⟨δ₁, C₁, hqg'⟩ := hqg; obtain ⟨D, hdef'⟩ := hdef
  refine ⟨C₁ * (2 * (δ₁ : ℝ) + 2) + 2 * D + 1, ?_, fun x y ↦ ?_⟩
  · have := hqg'.1; have := hdef'.1; positivity
  · linarith [linfNorm_le_of_bicombing hconn hqg' hanti hdef' x y]

/-- Local $\ell^1$ lower bound on edge balls of radius `ρ = 2 * δ₁ + 1`: for any
`(δ₁, C₁)`-quasigeodesic rational bicombing `q` on a connected graph `X`, and all `x ≠ y` and
`z ∈ X.geodesicInterval x y`, `1 ≤ ((q x y).restrictUnoriented (X.edgeNbhdBall ρ z)).l1Norm`. -/
theorem one_le_l1Norm_restrictUnoriented_edgeBall (hconn : X.Connected) {δ₁ : ℕ} {C₁ : ℝ}
    {q : V → V → X.RatOneChain} (hrat : X.IsRatBicombing q)
    (hqg : X.IsQuasigeodesicBicombingWith δ₁ C₁ q) {x y z : V} (hne : x ≠ y)
    (hz : z ∈ X.geodesicInterval x y) :
    1 ≤ ((q x y).restrictUnoriented (X.edgeNbhdBall (2 * δ₁ + 1) z)).l1Norm := by
  classical
  let ρ : ℕ := 2 * δ₁ + 1
  obtain ⟨p₁, hp₁⟩ := hconn.exists_walk_length_eq_dist x z
  obtain ⟨p₂, hp₂⟩ := hconn.exists_walk_length_eq_dist z y
  let p : X.Walk x y := p₁.append p₂
  have hp : p.length = X.dist x y := by
    rw [Walk.length_append, hp₁, hp₂, (X.mem_geodesicInterval_iff).mp hz]
  let a := q x y
  let E_z : Set (Sym2 V) := X.edgeNbhdBall ρ z
  let N₁ : Set (Sym2 V) := X.edgeNbhd δ₁ { w : V | w ∈ p₁.support }
  let N₂ : Set (Sym2 V) := X.edgeNbhd δ₁ { w : V | w ∈ p₂.support }
  let E_x : Set (Sym2 V) := N₁ \ E_z
  let E_y : Set (Sym2 V) := (N₂ \ E_z) \ E_x
  let a_z := a.restrictUnoriented E_z
  let a_x := a.restrictUnoriented E_x
  let a_y := a.restrictUnoriented E_y
  have hsupp_sub : (a.unorientedSupport : Set (Sym2 V)) ⊆ (E_z ∪ E_x) ∪ E_y := by
    intro e he; have hp_nbhd := (hqg.2 x y).1 p hp he
    have hp_supp : { w : V | w ∈ p.support } =
        { w : V | w ∈ p₁.support } ∪ { w : V | w ∈ p₂.support } := by
      ext w; simp [p, Walk.mem_support_append_iff]
    rw [hp_supp, edgeNbhd_union] at hp_nbhd
    by_cases hez : e ∈ E_z
    · exact .inl (.inl hez)
    · rcases hp_nbhd with h1 | h2
      · exact .inl (.inr ⟨h1, hez⟩)
      · exact if hex : e ∈ E_x then .inl (.inr hex) else .inr ⟨⟨h2, hez⟩, hex⟩
  have ha_decomp : a = a_z + a_x + a_y := by
    have hdisj₂ : Disjoint (E_z ∪ E_x) E_y := Set.disjoint_left.mpr fun e h h' ↦
      h.elim h'.1.2 h'.2
    rw [← a.restrictUnoriented_eq_self_of_subset hsupp_sub,
      a.restrictUnoriented_union_of_disjoint hdisj₂,
      a.restrictUnoriented_union_of_disjoint disjoint_sdiff_self_right]
  have hball_of_le : ∀ {e : Sym2 V} {w : V}, e ∈ X.edgeSet → (∀ u ∈ e, X.dist w u ≤ δ₁) →
      X.dist z w ≤ δ₁ → e ∈ E_z := fun {e w} he hd hzw ↦
    (X.mem_edgeNbhdBall_iff).mpr ⟨he, fun u hu ↦ by
      have htri := hconn.dist_triangle (u := z) (v := w) (w := u)
      have := hd u hu; omega⟩
  have hsep_edges : ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ N₁ \ E_z → e₂ ∈ N₂ \ E_z →
      ∀ v : V, v ∈ e₁ → v ∉ e₂ := by
    rintro e₁ e₂ ⟨⟨he₁, w₁, hw₁, hd₁⟩, hne₁⟩ ⟨⟨he₂, w₂, hw₂, hd₂⟩, hne₂⟩ v hv₁ hv₂
    have h_xz_w₁ := (X.mem_geodesicInterval_iff).mp
      (mem_geodesicInterval_of_mem_support_of_length_eq_dist hp₁ hw₁)
    have h_zy_w₂ := (X.mem_geodesicInterval_iff).mp
      (mem_geodesicInterval_of_mem_support_of_length_eq_dist hp₂ hw₂)
    have h_xy := (X.mem_geodesicInterval_iff).mp hz
    have htri_xy : X.dist x y ≤ X.dist x w₁ + X.dist w₁ w₂ + X.dist w₂ y := by
      linarith [hconn.dist_triangle (u := x) (v := w₁) (w := y),
        hconn.dist_triangle (u := w₁) (v := w₂) (w := y)]
    have h_w₁w₂ : X.dist w₁ w₂ ≤ 2 * δ₁ := by
      have htri := hconn.dist_triangle (u := w₁) (v := v) (w := w₂)
      have := hd₁ v hv₁; have := hd₂ v hv₂
      have hvw₂ : X.dist v w₂ = X.dist w₂ v := SimpleGraph.dist_comm
      omega
    by_cases hw₁z : X.dist z w₁ ≤ δ₁
    · exact hne₁ (hball_of_le he₁ hd₁ hw₁z)
    · have hzw₁ : X.dist z w₁ = X.dist w₁ z := SimpleGraph.dist_comm
      exact hne₂ (hball_of_le he₂ hd₂ (by omega))
  have hx_not_ey : ∀ ⦃e₂ : Sym2 V⦄, e₂ ∈ N₂ \ E_z → x ∉ e₂ := by
    rintro e₂ ⟨⟨he₂, w₂, hw₂, hd₂⟩, hne₂⟩ hx₂
    have h_zy_w₂ := (X.mem_geodesicInterval_iff).mp
      (mem_geodesicInterval_of_mem_support_of_length_eq_dist hp₂ hw₂)
    have h_xy := (X.mem_geodesicInterval_iff).mp hz
    have htri := hconn.dist_triangle (u := x) (v := w₂) (w := y)
    have hwx := hd₂ x hx₂; have hxw₂ : X.dist x w₂ = X.dist w₂ x := SimpleGraph.dist_comm
    exact hne₂ (hball_of_le he₂ hd₂ (by omega))
  have hy_not_ex : ∀ ⦃e₁ : Sym2 V⦄, e₁ ∈ N₁ \ E_z → y ∉ e₁ := by
    rintro e₁ ⟨⟨he₁, w₁, hw₁, hd₁⟩, hne₁⟩ hy₁
    have h_xz_w₁ := (X.mem_geodesicInterval_iff).mp
      (mem_geodesicInterval_of_mem_support_of_length_eq_dist hp₁ hw₁)
    have h_xy := (X.mem_geodesicInterval_iff).mp hz
    have htri := hconn.dist_triangle (u := x) (v := w₁) (w := y)
    have hwy := hd₁ y hy₁; have hzw₁ : X.dist z w₁ = X.dist w₁ z := SimpleGraph.dist_comm
    exact hne₁ (hball_of_le he₁ hd₁ (by omega))
  let b_x : V →₀ ℚ := RatOneChain.boundary a_x + Finsupp.single x 1
  let b_y : V →₀ ℚ := Finsupp.single y 1 - RatOneChain.boundary a_y
  have hbd_az : RatOneChain.boundary a_z = b_y - b_x := by
    have hbd : Finsupp.single y 1 - Finsupp.single x 1 =
        RatOneChain.boundary a_z + RatOneChain.boundary a_x + RatOneChain.boundary a_y := by
      rw [← hrat.1 x y]; change RatOneChain.boundary a = _; rw [ha_decomp, map_add, map_add]
    dsimp only [b_x, b_y]; apply sub_eq_zero.mp
    have h0 : RatOneChain.boundary a_z + RatOneChain.boundary a_x + RatOneChain.boundary a_y -
        (Finsupp.single y 1 - Finsupp.single x 1) = 0 := sub_eq_zero.mpr hbd.symm
    rw [← h0]; abel
  have hdisj_bx_by : Disjoint b_y.support b_x.support := by
    rw [Finset.disjoint_left]; intro v hvy hvx
    have hvy_cases : v = y ∨ v ∈ (RatOneChain.boundary a_y).support :=
      (Finset.mem_union.mp (Finsupp.support_sub hvy)).imp
        (fun h ↦ Finset.mem_singleton.mp (Finsupp.support_single_subset h)) (by simp)
    have hvx_cases : v ∈ (RatOneChain.boundary a_x).support ∨ v = x :=
      (Finset.mem_union.mp (Finsupp.support_add hvx)).imp id
        (fun h ↦ Finset.mem_singleton.mp (Finsupp.support_single_subset h))
    rcases hvy_cases with rfl | hvy_bd
    · rcases hvx_cases with hvx_bd | hyx
      · obtain ⟨e₁, he₁, hy₁⟩ :=
          RatOneChain.mem_support_boundary_imp_exists_unorientedSupport hvx_bd
        exact hy_not_ex (RatOneChain.mem_unorientedSupport_restrictUnoriented_iff.mp he₁).2 hy₁
      · exact hne hyx.symm
    · obtain ⟨e₂, he₂, hv₂⟩ :=
        RatOneChain.mem_support_boundary_imp_exists_unorientedSupport hvy_bd
      have he₂_mem : e₂ ∈ N₂ \ E_z :=
        ((RatOneChain.mem_unorientedSupport_restrictUnoriented_iff.mp he₂).2).1
      rcases hvx_cases with hvx_bd | rfl
      · obtain ⟨e₁, he₁, hv₁⟩ :=
          RatOneChain.mem_support_boundary_imp_exists_unorientedSupport hvx_bd
        exact hsep_edges (RatOneChain.mem_unorientedSupport_restrictUnoriented_iff.mp he₁).2
          he₂_mem v hv₁ hv₂
      · exact hx_not_ey he₂_mem hv₂
  have haug_bx : (1 : ℝ) ≤ zeroChainL1Norm b_x := by
    have h := zeroChainAugmentation_le_zeroChainL1Norm b_x
    have heq : zeroChainAugmentation b_x = 1 := by
      dsimp only [b_x]; rw [map_add, RatOneChain.zeroChainAugmentation_boundary_eq_zero,
        zeroChainAugmentation_single, zero_add]
    rwa [heq, Rat.cast_one] at h
  have haug_by : (1 : ℝ) ≤ zeroChainL1Norm b_y := by
    have h := zeroChainAugmentation_le_zeroChainL1Norm b_y
    have heq : zeroChainAugmentation b_y = 1 := by
      dsimp only [b_y]; rw [map_sub, zeroChainAugmentation_single,
        RatOneChain.zeroChainAugmentation_boundary_eq_zero, sub_zero]
    rwa [heq, Rat.cast_one] at h
  have hbd_norm : 2 ≤ zeroChainL1Norm (RatOneChain.boundary a_z) := by
    rw [hbd_az, zeroChainL1Norm_sub_of_disjoint hdisj_bx_by]; linarith
  linarith [a_z.zeroChainL1Norm_boundary_le_two_mul_l1Norm]

/-- **Corollary 3.7** (uniform ball-bound form): On a locally finite connected graph whose edge
balls of radius `2 * δ₁ + 1` have uniformly bounded cardinality, there exist `ρ : ℕ` and `λ > 0`
such that for all `x ≠ y` and `z ∈ X.geodesicInterval x y`, some oriented dart
`d ∈ (q x y).orientedSupport` with `d.edge ∈ X.edgeNbhdBall ρ z` has weight
`λ⁻¹ ≤ (q x y).posCoeff d`. -/
theorem exists_posCoeff_lower_bound_edgeBall [LocallyFinite X] (hconn : X.Connected)
    {q : V → V → X.RatOneChain} (hrat : X.IsRatBicombing q) (hqg : X.IsQuasigeodesicBicombing q)
    (hball : ∀ r : ℕ, ∃ M : ℕ, ∀ z : V, (X.edgeNbhdBall r z).ncard ≤ M) :
    ∃ (ρ : ℕ) (lam : ℝ), 0 < lam ∧ ∀ x y z : V, x ≠ y → z ∈ X.geodesicInterval x y →
      ∃ d ∈ (q x y).orientedSupport, d.edge ∈ X.edgeNbhdBall ρ z ∧
        lam⁻¹ ≤ ((q x y).posCoeff d : ℝ) := by
  obtain ⟨δ₁, C₁, hqg'⟩ := hqg
  let ρ : ℕ := 2 * δ₁ + 1
  obtain ⟨M, hM⟩ := hball ρ
  let lam : ℝ := max (M : ℝ) 1
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ρ, lam, hlam_pos, fun x y z hne hz ↦ ?_⟩
  let a_z := (q x y).restrictUnoriented (X.edgeNbhdBall ρ z)
  have hl1 : 1 ≤ a_z.l1Norm := one_le_l1Norm_restrictUnoriented_edgeBall hconn hrat hqg' hne hz
  obtain ⟨d, hd_mem, hd_le⟩ := a_z.exists_mem_orientedSupport_l1Norm_le_card_mul_posCoeff
    (zero_lt_one.trans_le hl1)
  obtain ⟨hd_q, hd_ball⟩ := RatOneChain.mem_orientedSupport_restrictUnoriented_iff.mp hd_mem
  have hcard_le : (a_z.orientedSupport.card : ℝ) ≤ lam := by
    rw [← a_z.card_unorientedSupport_eq_card_orientedSupport]
    have hsub : (a_z.unorientedSupport : Set (Sym2 V)) ⊆ X.edgeNbhdBall ρ z := fun e he ↦
      (RatOneChain.mem_unorientedSupport_restrictUnoriented_iff.mp he).2
    have hncard := (Set.ncard_le_ncard hsub (hconn.finite_edgeBall ρ z)).trans (hM z)
    rw [Set.ncard_coe_finset] at hncard
    exact (Nat.cast_le.mpr hncard).trans (le_max_left _ _)
  rw [RatOneChain.posCoeff_restrictUnoriented_of_mem hd_ball] at hd_le
  refine ⟨d, hd_q, hd_ball, (inv_le_iff_one_le_mul₀ hlam_pos).mpr ?_⟩
  rw [mul_comm]
  exact hl1.trans (hd_le.trans (mul_le_mul_of_nonneg_right hcard_le
    (Rat.cast_nonneg.mpr ((q x y).posCoeff_nonneg d))))

/-- Uniform positive single-dart weight lower bound on edge balls (quasi-transitive form): on a
locally finite connected quasi-transitive graph `X` carrying a globally stable rational bicombing
`q`, there exist `ρ : ℕ` and `λ > 0` such that for all `x ≠ y` and `z ∈ X.geodesicInterval x y`,
some `d ∈ (q x y).orientedSupport` in `X.edgeNbhdBall ρ z` satisfies `λ⁻¹ ≤ (q x y).posCoeff d`. -/
theorem exists_posCoeff_lower_bound_edgeBall_of_isQuasiTransitive [LocallyFinite X]
    (hconn : X.Connected) (hqt : X.IsQuasiTransitive) {q : V → V → X.RatOneChain}
    (hq : X.IsGloballyStableBicombing q) :
    ∃ (ρ : ℕ) (lam : ℝ), 0 < lam ∧ ∀ x y z : V, x ≠ y → z ∈ X.geodesicInterval x y →
      ∃ d ∈ (q x y).orientedSupport, d.edge ∈ X.edgeNbhdBall ρ z ∧
        lam⁻¹ ≤ ((q x y).posCoeff d : ℝ) :=
  exists_posCoeff_lower_bound_edgeBall hconn hq.1 hq.2.1
    (hconn.exists_ncard_edgeBall_le_of_isQuasiTransitive hqt)

end LazarovichSection3

/-! ### 5. Quasi-Isometry Invariance of `endCount`, König Geodesic Rays, and Mineyev's Predicate -/

section EndsRaysAndMineyev

section QIEndInvariance

variable {V W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}

private def closedBallSet (G : SimpleGraph V) (K : Set V) (r : ℕ) : Set V :=
  { v : V | ∃ u ∈ K, G.dist u v ≤ r }

private lemma subset_closedBallSet (G : SimpleGraph V) (K : Set V) (r : ℕ) :
    K ⊆ closedBallSet G K r := fun u hu ↦ ⟨u, hu, by simp⟩

private lemma closedBallSet_mono (G : SimpleGraph V) {K₁ K₂ : Set V} (h : K₁ ⊆ K₂) (r : ℕ) :
    closedBallSet G K₁ r ⊆ closedBallSet G K₂ r := fun _ ⟨u, hu, hd⟩ ↦ ⟨u, h hu, hd⟩

private lemma finite_closedBallSet [LocallyFinite X] (hX : X.Connected) {K : Set V}
    (hK : K.Finite) (r : ℕ) : (closedBallSet X K r).Finite :=
  (hK.biUnion fun u _ ↦ hX.finite_dist_le u r).subset fun _ ⟨_, hu, hd⟩ ↦ Set.mem_biUnion hu hd

private lemma finite_preimage_of_qi_embedding [LocallyFinite X] [Fact X.Connected]
    [Fact Y.Connected] {L C : ℝ} {f : X.WithGraphDist → Y.WithGraphDist}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) {K : Set W} (hK : K.Finite) :
    { v : V | (f (.ofVert v)).toVert ∈ K }.Finite := by
  classical
  by_cases hne : { v : V | (f (.ofVert v)).toVert ∈ K }.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    let R : ℝ := ((hK.toFinset.sup fun w ↦
      Real.toNNReal (Y.realDist (f (.ofVert v₀)).toVert w) : NNReal) : ℝ)
    refine ((Fact.out : X.Connected).finite_dist_le v₀ ⌈L * (R + C)⌉₊).subset fun v hv ↦ ?_
    have hwK : (f (.ofVert v)).toVert ∈ hK.toFinset := hK.mem_toFinset.mpr hv
    have hdY : Y.realDist (f (.ofVert v₀)).toVert (f (.ofVert v)).toVert ≤ R := by
      have h1 : Real.toNNReal (Y.realDist (f (.ofVert v₀)).toVert (f (.ofVert v)).toVert) ≤
          hK.toFinset.sup fun w ↦ Real.toNNReal (Y.realDist (f (.ofVert v₀)).toVert w) :=
        Finset.le_sup (f := fun w ↦ Real.toNNReal (Y.realDist (f (.ofVert v₀)).toVert w)) hwK
      have h2 := NNReal.coe_le_coe.mpr h1
      rwa [Real.coe_toNNReal _ (Y.realDist_nonneg _ _)] at h2
    have hlo := hf.le_dist (.ofVert v₀) (.ofVert v)
    rw [dist_withGraphDist, dist_withGraphDist] at hlo
    have hmul : L * (L⁻¹ * X.realDist v₀ v) ≤ L * (R + C) :=
      mul_le_mul_of_nonneg_left (by linarith) hf.pos.le
    rw [mul_inv_cancel_left₀ hf.pos.ne', realDist_def] at hmul
    exact Nat.cast_le.mp (hmul.trans (Nat.le_ceil _))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

private lemma walk_avoids_of_notMem_closedBallSet {K : Set W} {r : ℕ} {u v : W}
    (p : Y.Walk u v) (hlen : p.length ≤ r) (hu : u ∉ closedBallSet Y K r) :
    ∀ w ∈ p.support, w ∉ K := by
  classical
  intro w hw hwK
  have hdist : Y.dist w u ≤ r := by
    rw [SimpleGraph.dist_comm]
    exact (Y.dist_le (p.takeUntil w hw)).trans ((p.length_takeUntil_le_length hw).trans hlen)
  exact hu ⟨w, hwK, hdist⟩

private noncomputable def qiPullbackFinset [LocallyFinite X] [LocallyFinite Y]
    [Fact X.Connected] [Fact Y.Connected] {L C : ℝ} {f : X.WithGraphDist → Y.WithGraphDist}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) (K : Finset W) : Finset V :=
  (finite_preimage_of_qi_embedding hf
    (finite_closedBallSet (Fact.out : Y.Connected) K.finite_toSet ⌈L + C⌉₊)).toFinset

private lemma mem_qiPullbackFinset_iff [LocallyFinite X] [LocallyFinite Y]
    [Fact X.Connected] [Fact Y.Connected] {L C : ℝ} {f : X.WithGraphDist → Y.WithGraphDist}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) {K : Finset W} {v : V} :
    v ∈ qiPullbackFinset hf K ↔
      (f (.ofVert v)).toVert ∈ closedBallSet Y (K : Set W) ⌈L + C⌉₊ := by simp [qiPullbackFinset]

private lemma exists_component_of_qi_embedding [LocallyFinite X] [LocallyFinite Y]
    [Fact X.Connected] [Fact Y.Connected] {L C : ℝ} {f : X.WithGraphDist → Y.WithGraphDist}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) (e : X.end) (K : Finset W) :
    ∃ D : Y.ComponentCompl (K : Set W),
      (fun v : V ↦ (f (.ofVert v)).toVert) ''
        («end».component e (qiPullbackFinset hf K) : Set V) ⊆ (D : Set W) := by
  let P := qiPullbackFinset hf K
  obtain ⟨x, hx⟩ := («end».component e P).nonempty
  have hfx_not_ball : (f (.ofVert x)).toVert ∉ closedBallSet Y (K : Set W) ⌈L + C⌉₊ := fun h ↦
    («end».component e P).notMem_of_mem hx
      (Finset.mem_coe.mpr ((mem_qiPullbackFinset_iff hf).mpr h))
  have hfxK : (f (.ofVert x)).toVert ∉ (K : Set W) := fun h ↦
    hfx_not_ball (subset_closedBallSet Y (K : Set W) ⌈L + C⌉₊ h)
  refine ⟨Y.componentComplMk hfxK, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨q, hq⟩ := («end».component e P).exists_walk_mem hx hy
  have hwalk : ∀ {a b : V} (w : X.Walk a b),
      (∀ z ∈ w.support, z ∈ «end».component e P) →
      (f (.ofVert a)).toVert ∈ Y.componentComplMk hfxK →
      (f (.ofVert b)).toVert ∈ Y.componentComplMk hfxK := by
    intro a b w; induction w with
    | nil => intro _ ha; exact ha
    | @cons a c b hac w' ih =>
      intro hsup ha
      have ha_not : (f (.ofVert a)).toVert ∉ closedBallSet Y (K : Set W) ⌈L + C⌉₊ := fun h ↦
        («end».component e P).notMem_of_mem (hsup a (by simp))
          (Finset.mem_coe.mpr ((mem_qiPullbackFinset_iff hf).mpr h))
      have hd_ac : Y.dist (f (.ofVert a)).toVert (f (.ofVert c)).toVert ≤ ⌈L + C⌉₊ := by
        have hhi := hf.dist_le (.ofVert a) (.ofVert c)
        rw [dist_withGraphDist, dist_withGraphDist, realDist_eq_one_iff_adj.mpr hac, mul_one,
          realDist_def] at hhi
        exact Nat.cast_le.mp (hhi.trans (Nat.le_ceil _))
      obtain ⟨pY, hpY⟩ := (Fact.out : Y.Connected).exists_walk_length_eq_dist
        (f (.ofVert a)).toVert (f (.ofVert c)).toVert
      have hc : (f (.ofVert c)).toVert ∈ Y.componentComplMk hfxK :=
        ComponentCompl.mem_of_walk_avoiding ha pY
          (walk_avoids_of_notMem_closedBallSet pY (hpY.trans_le hd_ac) ha_not)
      exact ih (fun z hz ↦ hsup z (by simp [hz])) hc
  exact hwalk q hq (Y.componentComplMk_mem hfxK)

private noncomputable def endMapOfQIEmbedding [LocallyFinite X] [LocallyFinite Y]
    [Fact X.Connected] [Fact Y.Connected] {L C : ℝ} {f : X.WithGraphDist → Y.WithGraphDist}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) (e : X.end) : Y.end :=
  ⟨fun K ↦ (exists_component_of_qi_embedding hf e K.unop).choose, by
    intro K₂ K₁ hom
    have hK : K₁.unop ⊆ K₂.unop := CategoryTheory.le_of_op_hom hom
    have hP : qiPullbackFinset hf K₁.unop ⊆ qiPullbackFinset hf K₂.unop := fun v hv ↦
      (mem_qiPullbackFinset_iff hf).mpr
        (closedBallSet_mono Y (Finset.coe_subset.mpr hK) ⌈L + C⌉₊
          ((mem_qiPullbackFinset_iff hf).mp hv))
    obtain ⟨x, hx₂⟩ := («end».component e (qiPullbackFinset hf K₂.unop)).nonempty
    have hx₁ : x ∈ «end».component e (qiPullbackFinset hf K₁.unop) :=
      «end».component_subset_of_subset e hP hx₂
    exact (ComponentCompl.hom_eq_iff_not_disjoint _ (Finset.coe_subset.mpr hK) _).mpr
      (Set.not_disjoint_iff.mpr
        ⟨(f (.ofVert x)).toVert,
          (exists_component_of_qi_embedding hf e K₂.unop).choose_spec ⟨x, hx₂, rfl⟩,
          (exists_component_of_qi_embedding hf e K₁.unop).choose_spec ⟨x, hx₁, rfl⟩⟩)⟩

private lemma component_image_subset_endMapOfQIEmbedding [LocallyFinite X] [LocallyFinite Y]
    [Fact X.Connected] [Fact Y.Connected] {L C : ℝ} {f : X.WithGraphDist → Y.WithGraphDist}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) (e : X.end) (K : Finset W) :
    (fun v : V ↦ (f (.ofVert v)).toVert) ''
        («end».component e (qiPullbackFinset hf K) : Set V) ⊆
      («end».component (endMapOfQIEmbedding hf e) K : Set W) :=
  (exists_component_of_qi_embedding hf e K).choose_spec

private lemma endMapOfQIEmbedding_comp_eq_id [LocallyFinite X] [LocallyFinite Y]
    [Fact X.Connected] [Fact Y.Connected] {L₁ C₁ L₂ C₂ B : ℝ}
    {f : X.WithGraphDist → Y.WithGraphDist} {g : Y.WithGraphDist → X.WithGraphDist}
    (hf : Metric.IsQuasiIsometricEmbedding L₁ C₁ f) (hg : Metric.IsQuasiIsometricEmbedding L₂ C₂ g)
    (hgf : ∀ x : X.WithGraphDist, Dist.dist (g (f x)) x ≤ B) (e : X.end) :
    endMapOfQIEmbedding hg (endMapOfQIEmbedding hf e) = e := by
  classical
  refine «end».ext fun K ↦ ?_
  let r₀ : ℕ := ⌈B⌉₊
  let K_ext : Finset V :=
    (finite_closedBallSet (Fact.out : X.Connected) K.finite_toSet r₀).toFinset
  let K₁ : Finset W := qiPullbackFinset hg K
  let P : Finset V := qiPullbackFinset hf K₁ ∪ K_ext
  obtain ⟨x, hx⟩ := («end».component e P).nonempty
  have hx_P₁ : x ∈ «end».component e (qiPullbackFinset hf K₁) :=
    «end».component_subset_of_subset e Finset.subset_union_left hx
  have hx_not_ball : x ∉ closedBallSet X (K : Set V) r₀ := fun h ↦
    («end».component e P).notMem_of_mem hx
      (Finset.mem_coe.mpr (Finset.subset_union_right (by simpa [K_ext] using h)))
  have hfx_mem : (f (.ofVert x)).toVert ∈ «end».component (endMapOfQIEmbedding hf e) K₁ :=
    component_image_subset_endMapOfQIEmbedding hf e K₁ ⟨x, hx_P₁, rfl⟩
  have hgfx_mem : (g (.ofVert (f (.ofVert x)).toVert)).toVert ∈
      «end».component (endMapOfQIEmbedding hg (endMapOfQIEmbedding hf e)) K :=
    component_image_subset_endMapOfQIEmbedding hg _ K ⟨(f (.ofVert x)).toVert, hfx_mem, rfl⟩
  have hd_gfx : X.dist x (g (.ofVert (f (.ofVert x)).toVert)).toVert ≤ r₀ := by
    have h := hgf (.ofVert x); rw [WithGraphDist.ofVert_toVert]
    have h' : X.realDist x (g (f (.ofVert x))).toVert ≤ B := by
      simpa [dist_withGraphDist, realDist_comm] using h
    rw [realDist_def] at h'; exact Nat.cast_le.mp (h'.trans (Nat.le_ceil _))
  obtain ⟨pX, hpX⟩ := (Fact.out : X.Connected).exists_walk_length_eq_dist x
    (g (.ofVert (f (.ofVert x)).toVert)).toVert
  have hx_K : x ∈ «end».component e K :=
    «end».component_subset_of_subset e (fun u hu ↦ Finset.subset_union_right
      ((Set.Finite.mem_toFinset _).mpr (subset_closedBallSet X (K : Set V) r₀ hu))) hx
  have hgfx_rhs : (g (.ofVert (f (.ofVert x)).toVert)).toVert ∈ «end».component e K :=
    ComponentCompl.mem_of_walk_avoiding hx_K pX
      (walk_avoids_of_notMem_closedBallSet pX (hpX.trans_le hd_gfx) hx_not_ball)
  exact ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨_, hgfx_mem, hgfx_rhs⟩)

/-- Any `(L, C)`-quasi-isometry between the edge-path metric spaces of locally finite connected
graphs `X` and `Y` induces a canonical bijection `X.end ≃ Y.end` on their inverse-limit end spaces.
-/
noncomputable def endEquivOfQuasiIsometry [LocallyFinite X] [LocallyFinite Y]
    [Fact X.Connected] [Fact Y.Connected] {L C : ℝ} {f : X.WithGraphDist → Y.WithGraphDist}
    (hf : Metric.IsQuasiIsometry L C f) : X.end ≃ Y.end where
  toFun := endMapOfQIEmbedding hf.1
  invFun := endMapOfQIEmbedding hf.exists_quasiInverse.choose_spec.1.1
  left_inv := endMapOfQIEmbedding_comp_eq_id hf.1 hf.exists_quasiInverse.choose_spec.1.1
    hf.exists_quasiInverse.choose_spec.2.2
  right_inv := endMapOfQIEmbedding_comp_eq_id hf.exists_quasiInverse.choose_spec.1.1 hf.1
    hf.exists_quasiInverse.choose_spec.2.1

/-- **Quasi-isometry invariance of `SimpleGraph.endCount`**: If `X` and `Y` are locally finite
connected simple graphs and `f : X.WithGraphDist → Y.WithGraphDist` is an `(L, C)`-quasi-isometry,
then `X.endCount = Y.endCount`. -/
theorem endCount_eq_of_isQuasiIsometry [LocallyFinite X] [LocallyFinite Y]
    [Fact X.Connected] [Fact Y.Connected] {L C : ℝ} {f : X.WithGraphDist → Y.WithGraphDist}
    (hf : Metric.IsQuasiIsometry L C f) : X.endCount = Y.endCount := by
  have : Fact X.Preconnected := ⟨(Fact.out : X.Connected).preconnected⟩
  have : Fact Y.Preconnected := ⟨(Fact.out : Y.Connected).preconnected⟩
  rw [X.endCount_eq_enatCard_end, Y.endCount_eq_enatCard_end]
  exact ENat.card_congr (endEquivOfQuasiIsometry hf)

/-- Symmetric coarse-equivalence form of `endCount_eq_of_isQuasiIsometry`. -/
theorem endCount_eq_of_isQuasiIsometric [LocallyFinite X] [LocallyFinite Y]
    [Fact X.Connected] [Fact Y.Connected]
    (hqi : Metric.IsQuasiIsometric X.WithGraphDist Y.WithGraphDist) :
    X.endCount = Y.endCount := by
  obtain ⟨L, C, f, hf⟩ := hqi; exact endCount_eq_of_isQuasiIsometry hf

end QIEndInvariance

section KonigGeodesicRay

variable {V : Type*} {X : SimpleGraph V}

private def hasUnboundedGeodesicExt (X : SimpleGraph V) (o v : V) : Prop :=
  ∀ m : ℕ, ∃ w : V, X.dist o w = X.dist o v + m ∧ X.dist o v + X.dist v w = X.dist o w

private lemma hasUnboundedGeodesicExt_root [Infinite V] [LocallyFinite X] (hconn : X.Connected)
    (o : V) : hasUnboundedGeodesicExt X o o := by
  intro m
  have hnot_univ : { w : V | X.dist o w ≤ m } ≠ Set.univ := fun huniv ↦
    Set.infinite_univ (huniv ▸ hconn.finite_dist_le o m)
  obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr hnot_univ
  have hgt : m < X.dist o z := by simpa using hz
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o z
  have hm_le : m ≤ p.length := by rw [hp]; omega
  refine ⟨p.getVert m, ?_, by simp⟩
  simpa [p.getVert_zero] using walk_dist_getVert hp (Nat.zero_le m) hm_le

private lemma exists_step_hasUnboundedGeodesicExt [LocallyFinite X] (hconn : X.Connected)
    {o v : V} (hv : hasUnboundedGeodesicExt X o v) :
    ∃ u : V, X.Adj v u ∧ X.dist o u = X.dist o v + 1 ∧ hasUnboundedGeodesicExt X o u := by
  classical
  by_contra hnone; push Not at hnone
  let badBound : V → ℕ := fun u ↦
    if h : X.Adj v u ∧ X.dist o u = X.dist o v + 1 then
      (not_forall.mp (hnone u h.1 h.2)).choose
    else 0
  let M : ℕ := ((X.neighborFinset v).sup badBound) + 1
  obtain ⟨w, h_ow, h_ovw⟩ := hv M
  have h_vw : X.dist v w = M := by omega
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist v w
  have hM_pos : 1 ≤ q.length := by rw [hq, h_vw]; omega
  let u : V := q.getVert 1
  have hadj_vu : X.Adj v u := by
    simpa [q.getVert_zero, u] using q.adj_getVert_succ (i := 0) (by omega)
  have h_uw : X.dist u w = M - 1 := by
    have hd := walk_dist_getVert hq hM_pos le_rfl
    rw [q.getVert_length, hq, h_vw] at hd; exact hd
  have h_ou : X.dist o u = X.dist o v + 1 := by
    have h1 : X.dist o u ≤ X.dist o v + 1 := by
      have htri := hconn.dist_triangle (u := o) (v := v) (w := u)
      rw [dist_eq_one_iff_adj.mpr hadj_vu] at htri; exact htri
    have h2 := hconn.dist_triangle (u := o) (v := u) (w := w); omega
  have hm_le : badBound u ≤ (X.neighborFinset v).sup badBound :=
    Finset.le_sup (f := badBound) ((mem_neighborFinset X v u).mpr hadj_vu)
  let m₀ := (not_forall.mp (hnone u hadj_vu h_ou)).choose
  have hm₀_eq : badBound u = m₀ := by simp [badBound, hadj_vu, h_ou, m₀]
  have hm₀_lt : 1 + m₀ ≤ q.length := by rw [hq, h_vw]; omega
  let w' : V := q.getVert (1 + m₀)
  have h_uw' : X.dist u w' = m₀ := by
    simpa [u, w'] using walk_dist_getVert hq (Nat.le_add_right 1 m₀) hm₀_lt
  have h_w'w : X.dist w' w = M - (1 + m₀) := by
    have hd := walk_dist_getVert hq hm₀_lt le_rfl
    rw [q.getVert_length, hq, h_vw] at hd; exact hd
  have h_ow' : X.dist o w' = X.dist o u + m₀ := by
    have htri₁ := hconn.dist_triangle (u := o) (v := u) (w := w')
    have htri₂ := hconn.dist_triangle (u := o) (v := w') (w := w); omega
  exact (not_forall.mp (hnone u hadj_vu h_ou)).choose_spec ⟨w', h_ow', by rw [h_uw', h_ow']⟩

/-- **König's isometric geodesic ray theorem**: Every infinite locally finite connected simple
graph `X` admits an isometric geodesic ray `r : ℕ → V` starting at any prescribed basepoint `o : V`
(`r 0 = o` and `(X.dist (r i) (r j) : ℝ) = Dist.dist i j` for all `i, j : ℕ`, with exact `ℕ`
identity `X.dist (r i) (r j) = Nat.dist i j`). -/
theorem Connected.exists_isometric_ray [Infinite V] [LocallyFinite X] (hconn : X.Connected)
    (o : V) :
    ∃ r : ℕ → V, r 0 = o ∧ X.IsRay r ∧
      (∀ i j : ℕ, X.dist (r i) (r j) = Nat.dist i j) ∧
      ∀ i j : ℕ, (X.dist (r i) (r j) : ℝ) = Dist.dist i j := by
  let step : { v : V // hasUnboundedGeodesicExt X o v } →
      { v : V // hasUnboundedGeodesicExt X o v } :=
    fun s ↦ ⟨(exists_step_hasUnboundedGeodesicExt hconn s.2).choose,
      (exists_step_hasUnboundedGeodesicExt hconn s.2).choose_spec.2.2⟩
  let seq : ℕ → { v : V // hasUnboundedGeodesicExt X o v } :=
    Nat.rec ⟨o, hasUnboundedGeodesicExt_root hconn o⟩ fun _ s ↦ step s
  let r : ℕ → V := fun n ↦ (seq n).1
  have hadj : ∀ n : ℕ, X.Adj (r n) (r (n + 1)) := fun n ↦
    (exists_step_hasUnboundedGeodesicExt hconn (seq n).2).choose_spec.1
  have hdist_o : ∀ n : ℕ, X.dist o (r n) = n := by
    intro n; induction n with
    | zero => exact X.dist_self
    | succ n ih =>
      have h := (exists_step_hasUnboundedGeodesicExt hconn (seq n).2).choose_spec.2.1
      change X.dist o (r (n + 1)) = X.dist o (r n) + 1 at h; rw [h, ih]
  have hdist_le : ∀ i k : ℕ, X.dist (r i) (r (i + k)) ≤ k := by
    intro i k; induction k with
    | zero => simp
    | succ k ih =>
      have htri := hconn.dist_triangle (u := r i) (v := r (i + k)) (w := r (i + k + 1))
      rw [dist_eq_one_iff_adj.mpr (hadj (i + k))] at htri; rw [← Nat.add_assoc]; omega
  have hdist_ij : ∀ i j : ℕ, X.dist (r i) (r j) = Nat.dist i j := by
    intro i j; rcases le_total i j with hij | hji
    · have h1 : X.dist (r i) (r j) ≤ j - i := by
        simpa [Nat.add_sub_of_le hij] using hdist_le i (j - i)
      have h2 := hconn.dist_triangle (u := o) (v := r i) (w := r j)
      rw [hdist_o i, hdist_o j] at h2; rw [Nat.dist_eq_sub_of_le hij]; omega
    · rw [SimpleGraph.dist_comm, Nat.dist_comm, Nat.dist_eq_sub_of_le hji]
      have h1 : X.dist (r j) (r i) ≤ i - j := by
        simpa [Nat.add_sub_of_le hji] using hdist_le j (i - j)
      have h2 := hconn.dist_triangle (u := o) (v := r j) (w := r i)
      rw [hdist_o i, hdist_o j] at h2; omega
  have hdist_real : ∀ i j : ℕ, (X.dist (r i) (r j) : ℝ) = Dist.dist i j := by
    intro i j; rw [hdist_ij, Nat.dist_eq]
    rcases le_total i j with hij | hji
    · rw [Nat.dist_eq_sub_of_le hij, Nat.cast_sub hij, _root_.abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hji, Nat.cast_sub hji,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))]
  have hinj : Function.Injective r := fun i j hij ↦ by
    have h := hdist_ij i j; rw [hij, SimpleGraph.dist_self] at h
    exact Nat.eq_of_dist_eq_zero h.symm
  exact ⟨r, rfl, ⟨hinj, hadj⟩, hdist_ij, hdist_real⟩

/-- When an infinite locally finite connected graph `X` is Gromov hyperbolic (`X.WithGraphDist`),
its sequential Gromov boundary `Metric.GromovBoundary o` is nonempty for every basepoint `o`. -/
theorem nonempty_gromovBoundary_withGraphDist_of_infinite [Infinite V] [LocallyFinite X]
    [Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist] (o : X.WithGraphDist) :
    Nonempty (Metric.GromovBoundary o) := by
  obtain ⟨r, hr0, -, -, hdist⟩ := (Fact.out : X.Connected).exists_isometric_ray o.toVert
  let u : ℕ → X.WithGraphDist := fun n ↦ .ofVert (r n)
  have hu : Metric.IsGromovSeq o u := by
    intro M; refine ⟨⌈M⌉₊, fun m hm n hn ↦ ?_⟩
    have h0 : ∀ k : ℕ, Dist.dist o (u k) = (k : ℝ) := fun k ↦ by
      have h := hdist 0 k; rw [hr0, Nat.dist_eq, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg k)] at h
      simpa [u, dist_withGraphDist, realDist_def] using h
    have hmn : Dist.dist (u m) (u n) = |(m : ℝ) - (n : ℝ)| := by
      simpa [u, dist_withGraphDist, realDist_def, Nat.dist_eq] using hdist m n
    have hprod : Metric.gromovProduct o (u m) (u n) = (min m n : ℕ) := by
      rw [Metric.gromovProduct_eq, h0 m, h0 n, hmn]
      rcases le_total m n with hle | hle
      · rw [min_eq_left hle, _root_.abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]; ring
    rw [hprod]; exact (Nat.le_ceil M).trans (Nat.cast_le.mpr (le_min hm hn))
  exact ⟨Metric.GromovBoundary.mk u hu⟩

end KonigGeodesicRay

section MineyevBicombing

universe u

/-- **Mineyev's bicombing predicate**: every locally finite connected Gromov hyperbolic simple
graph `X` on a `Type u` vertex set admitting a quasi-transitive (cocompact) automorphism action
supports a globally stable rational bicombing. -/
@[expose] def HasMineyevBicombing : Prop :=
  ∀ {V : Type u} (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    [Metric.IsGromovHyperbolic X.WithGraphDist],
    X.IsQuasiTransitive → ∃ q : V → V → X.RatOneChain, X.IsGloballyStableBicombing q

lemma hasMineyevBicombing_def :
    HasMineyevBicombing.{u} =
      (∀ {V : Type u} (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
        [Metric.IsGromovHyperbolic X.WithGraphDist],
        X.IsQuasiTransitive → ∃ q : V → V → X.RatOneChain, X.IsGloballyStableBicombing q) := rfl

@[simp, grind =] theorem hasMineyevBicombing_iff :
    HasMineyevBicombing.{u} ↔
      ∀ {V : Type u} (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
        [Metric.IsGromovHyperbolic X.WithGraphDist],
        X.IsQuasiTransitive → ∃ q : V → V → X.RatOneChain, X.IsGloballyStableBicombing q :=
  Iff.rfl

/-- Conditional elimination of `HasMineyevBicombing` from any cocompact (`IsQuasiTransitiveAction`)
group action `G ↷ X` (for a group `G` in an arbitrary universe). -/
theorem HasMineyevBicombing.exists_isGloballyStableBicombing_of_action
    (hMin : HasMineyevBicombing.{u}) {V : Type u} (X : SimpleGraph V) [LocallyFinite X]
    [Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist] {G : Type*} [Group G]
    [MulAction G V] (hact : X.IsQuasiTransitiveAction G) :
    ∃ q : V → V → X.RatOneChain, X.IsGloballyStableBicombing q :=
  hMin X hact.isQuasiTransitive

end MineyevBicombing

end EndsRaysAndMineyev

end SimpleGraph
