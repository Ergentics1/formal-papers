module

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Matrix.Mul

/-!
# Distance-Regular and Distance-Transitive Simple Graphs

This module develops distance-regular and distance-transitive finite simple graphs
(`SimpleGraph V`) on top of `Mathlib`'s extended graph metric (`SimpleGraph.edist`,
`SimpleGraph.dist`) and diameter (`SimpleGraph.ediam`, `SimpleGraph.diam`):

1. **Intersection arrays (`SimpleGraph.IntersectionArray`)**: diameter-indexed arrays
   $(b_0, \dots, b_{\rho - 1}; c_1, \dots, c_\rho)$, totalized guarded accessors `bVal`, `cVal`,
   and $a_l = k - b_l - c_l$ (`aVal`), boundary vanishing, and reindexing
   (`IntersectionArray.cast`).
2. **Distance spheres, distance-$i$ graphs, and primitivity (`SimpleGraph.distSphere`,
   `SimpleGraph.distSphereFinset`, `SimpleGraph.distGraph`, `SimpleGraph.IsPrimitive`,
   `SimpleGraph.IsImprimitive`)**: `edist`-based spheres avoiding disconnected `dist = 0` junk
   values, finite sphere finsets without `[DecidableEq V]`, distance-$i$ graphs, primitivity
   dichotomy, isomorphism invariance, and `SimpleGraph.isoOfDistOnePerm`.
3. **Distance-regular graphs (`SimpleGraph.IsDistanceRegular`)**: neighbor-sphere counts
   `neighborSphereCount` and `neighborSphereFinset` without `[DecidableRel G.Adj]`, regularity,
   guarded laws (`cVal_spec`, `bVal_spec`, `aVal_spec`), $b_l + c_l + a_l = k$, $b_0 = k$,
   $c_1 = 1$, shortest-walk realization `Connected.exists_dist_eq_of_le_diam`, parameter uniqueness,
   and isomorphism invariance.
4. **Distance-transitive graphs (`SimpleGraph.IsDistanceTransitive`)**: isometry-orbit
   transitivity, isomorphism invariance, and
   `SimpleGraph.IsDistanceTransitive.exists_isDistanceRegular`.
5. **Non-vacuity and sharpness witnesses (`[Nontrivial]` carriers)**: positive witnesses on $K_3$
   (`⊤ : SimpleGraph (Fin 3)`, primitive) and $C_4$ (`cycleGraph 4`, distance-transitive and
   distance-regular yet imprimitive), and negative witnesses on `pathGraph 3` and
   `⊥ : SimpleGraph (Fin 3)`.
6. **Distance matrices and Bose–Mesner $Q$-polynomiality**: `SimpleGraph.distMatrix`,
   `SimpleGraph.Connected.sum_distMatrix`, `SimpleGraph.Connected.distMatrix_linear_eq_zero_iff`,
   `SimpleGraph.distMatrix_mul_apply`, the shared Bose–Mesner ordering predicate
   `PaperLib.SimpleGraph.QPolynomialOrdering`, and genuine dual-eigenmatrix $Q$-polynomiality
   `SimpleGraph.IsQPolynomial`.

## Main declarations

- `SimpleGraph.IntersectionArray`, `SimpleGraph.IntersectionArray.bVal`,
  `SimpleGraph.IntersectionArray.cVal`, `SimpleGraph.IntersectionArray.aVal`,
  `SimpleGraph.IntersectionArray.cast`
- `SimpleGraph.distSphere`, `SimpleGraph.distSphereFinset`, `SimpleGraph.distGraph`,
  `SimpleGraph.IsPrimitive`, `SimpleGraph.IsImprimitive`,
  `SimpleGraph.isImprimitive_iff_connected_and_not_isPrimitive`,
  `SimpleGraph.Connected.isPrimitive_iff`, `SimpleGraph.Connected.isImprimitive_iff`,
  `SimpleGraph.isoOfDistOnePerm`, `SimpleGraph.Connected.isoOfDistOnePerm`
- `SimpleGraph.neighborSphereCount`, `SimpleGraph.neighborSphereFinset`,
  `SimpleGraph.IsDistanceRegular`, `SimpleGraph.IsDistanceRegular.isRegularOfDegree`,
  `SimpleGraph.IsDistanceRegular.ediam_eq`, `SimpleGraph.IsDistanceRegular.cVal_spec`,
  `SimpleGraph.IsDistanceRegular.bVal_spec`, `SimpleGraph.IsDistanceRegular.aVal_spec`,
  `SimpleGraph.IsDistanceRegular.bVal_add_cVal_le`,
  `SimpleGraph.IsDistanceRegular.bVal_add_cVal_add_aVal`,
  `SimpleGraph.IsDistanceRegular.bVal_zero`, `SimpleGraph.IsDistanceRegular.cVal_one`,
  `SimpleGraph.Connected.exists_dist_eq_of_le_diam`, `SimpleGraph.IsDistanceRegular.unique`,
  `SimpleGraph.Iso.isDistanceRegular_iff`
- `SimpleGraph.IsDistanceTransitive`, `SimpleGraph.isDistanceTransitive_iff_connected_and_dist`,
  `SimpleGraph.Iso.isDistanceTransitive_iff`,
  `SimpleGraph.IsDistanceTransitive.exists_isDistanceRegular`
- `SimpleGraph.distMatrix`, `SimpleGraph.Connected.sum_distMatrix`,
  `SimpleGraph.Connected.distMatrix_linear_eq_zero_iff`, `SimpleGraph.distMatrix_mul_apply`,
  `SimpleGraph.distMatrix_one_mul_apply`, `PaperLib.SimpleGraph.QPolynomialOrdering`,
  `PaperLib.SimpleGraph.qPolynomialOrdering_def`, `SimpleGraph.IsQPolynomial`,
  `SimpleGraph.isQPolynomial_def`
- `SimpleGraph.completeThreeArray`, `SimpleGraph.isDistanceTransitive_top_fin_three`,
  `SimpleGraph.isDistanceRegular_top_fin_three`, `SimpleGraph.isPrimitive_top_fin_three`,
  `SimpleGraph.cycleFourArray`, `SimpleGraph.isDistanceTransitive_cycleGraph_four`,
  `SimpleGraph.isDistanceRegular_cycleGraph_four`, `SimpleGraph.isImprimitive_cycleGraph_four`,
  `SimpleGraph.not_isDistanceTransitive_pathGraph_three`,
  `SimpleGraph.not_isDistanceRegular_pathGraph_three`,
  `SimpleGraph.not_isDistanceTransitive_bot_fin_three`,
  `SimpleGraph.not_isDistanceRegular_bot_fin_three`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Intersection Arrays -/

section IntersectionArray

/-- The intersection array $(b_0, \dots, b_{\rho - 1}; c_1, \dots, c_\rho)$ of a graph of
diameter $\rho$, where `b ⟨l, _⟩` records $b_l$ ($l < \rho$) and `c ⟨l - 1, _⟩` records $c_l$
($1 \le l \le \rho$). -/
@[ext]
structure IntersectionArray (ρ : ℕ) where
  /-- Forward intersection parameters $b_0, \dots, b_{\rho - 1}$. -/
  b : Fin ρ → ℕ
  /-- Backward intersection parameters $c_1, \dots, c_\rho$, stored at index $l - 1$. -/
  c : Fin ρ → ℕ

namespace IntersectionArray

/-- Totalized forward intersection number $b_l$, returning `0` when `l ≥ ρ`. -/
def bVal {ρ : ℕ} (arr : IntersectionArray ρ) (l : ℕ) : ℕ :=
  if h : l < ρ then arr.b ⟨l, h⟩ else 0

/-- Definitional expansion of `IntersectionArray.bVal`. -/
theorem bVal_def {ρ : ℕ} (arr : IntersectionArray ρ) (l : ℕ) :
    arr.bVal l = if h : l < ρ then arr.b ⟨l, h⟩ else 0 := rfl

/-- Totalized backward intersection number $c_l$, returning `0` when `l = 0` or `l > ρ`. -/
def cVal {ρ : ℕ} (arr : IntersectionArray ρ) (l : ℕ) : ℕ :=
  if h₀ : 0 < l then if h : l ≤ ρ then arr.c ⟨l - 1, by omega⟩ else 0 else 0

/-- Definitional expansion of `IntersectionArray.cVal`. -/
theorem cVal_def {ρ : ℕ} (arr : IntersectionArray ρ) (l : ℕ) :
    arr.cVal l = if h₀ : 0 < l then if h : l ≤ ρ then arr.c ⟨l - 1, by omega⟩ else 0 else 0 :=
  rfl

/-- Totalized same-distance intersection number $a_l = k - b_l - c_l$ at valency `k`. -/
def aVal {ρ : ℕ} (arr : IntersectionArray ρ) (k l : ℕ) : ℕ :=
  k - arr.bVal l - arr.cVal l

/-- Definitional expansion of `IntersectionArray.aVal`. -/
theorem aVal_def {ρ : ℕ} (arr : IntersectionArray ρ) (k l : ℕ) :
    arr.aVal k l = k - arr.bVal l - arr.cVal l := rfl

/-- In-range evaluation of `bVal` for `l < ρ`. -/
@[simp] theorem bVal_eq_of_lt {ρ : ℕ} (arr : IntersectionArray ρ) {l : ℕ} (h : l < ρ) :
    arr.bVal l = arr.b ⟨l, h⟩ := by simp [bVal, h]

/-- Boundary vanishing of `bVal` at `l ≥ ρ`. -/
@[simp] theorem bVal_eq_zero_of_le {ρ : ℕ} (arr : IntersectionArray ρ) {l : ℕ} (h : ρ ≤ l) :
    arr.bVal l = 0 := by simp [bVal, Nat.not_lt.mpr h]

-- `@[simp]` omitted: subsumed by `bVal_eq_zero_of_le` (`simpNF`).
/-- Boundary vanishing $b_\rho = 0$ of `bVal` at the diameter `ρ`. -/
theorem bVal_self {ρ : ℕ} (arr : IntersectionArray ρ) : arr.bVal ρ = 0 :=
  arr.bVal_eq_zero_of_le le_rfl

/-- Boundary vanishing $c_0 = 0$ of `cVal`. -/
@[simp] theorem cVal_zero {ρ : ℕ} (arr : IntersectionArray ρ) : arr.cVal 0 = 0 := by
  simp [cVal]

/-- In-range evaluation of `cVal` for `1 ≤ l ≤ ρ`. -/
@[simp] theorem cVal_eq_of_pos_le {ρ : ℕ} (arr : IntersectionArray ρ) {l : ℕ} (h₀ : 0 < l)
    (h : l ≤ ρ) : arr.cVal l = arr.c ⟨l - 1, by omega⟩ := by simp [cVal, h₀, h]

/-- Out-of-range vanishing of `cVal` for `ρ < l`. -/
@[simp] theorem cVal_eq_zero_of_lt {ρ : ℕ} (arr : IntersectionArray ρ) {l : ℕ} (h : ρ < l) :
    arr.cVal l = 0 := by
  have h₀ : 0 < l := Nat.zero_lt_of_lt h
  simp [cVal, h₀, Nat.not_le.mpr h]

/-- Reindex an intersection array along an equality of diameter bounds `h : ρ₁ = ρ₂`. -/
def cast {ρ₁ ρ₂ : ℕ} (h : ρ₁ = ρ₂) (arr : IntersectionArray ρ₁) : IntersectionArray ρ₂ where
  b i := arr.b (i.cast h.symm)
  c i := arr.c (i.cast h.symm)

@[simp] theorem cast_rfl {ρ : ℕ} (arr : IntersectionArray ρ) : arr.cast rfl = arr := rfl

@[simp] theorem cast_b {ρ₁ ρ₂ : ℕ} (h : ρ₁ = ρ₂) (arr : IntersectionArray ρ₁) (i : Fin ρ₂) :
    (arr.cast h).b i = arr.b (i.cast h.symm) := rfl

@[simp] theorem cast_c {ρ₁ ρ₂ : ℕ} (h : ρ₁ = ρ₂) (arr : IntersectionArray ρ₁) (i : Fin ρ₂) :
    (arr.cast h).c i = arr.c (i.cast h.symm) := rfl

@[simp] theorem cast_bVal {ρ₁ ρ₂ : ℕ} (h : ρ₁ = ρ₂) (arr : IntersectionArray ρ₁) (l : ℕ) :
    (arr.cast h).bVal l = arr.bVal l := by subst h; rfl

@[simp] theorem cast_cVal {ρ₁ ρ₂ : ℕ} (h : ρ₁ = ρ₂) (arr : IntersectionArray ρ₁) (l : ℕ) :
    (arr.cast h).cVal l = arr.cVal l := by subst h; rfl

@[simp] theorem cast_aVal {ρ₁ ρ₂ : ℕ} (h : ρ₁ = ρ₂) (arr : IntersectionArray ρ₁) (k l : ℕ) :
    (arr.cast h).aVal k l = arr.aVal k l := by subst h; rfl

/-- Casting twice along consecutive diameter equalities composes by transitivity. -/
theorem cast_cast {ρ₁ ρ₂ ρ₃ : ℕ} (h₁ : ρ₁ = ρ₂) (h₂ : ρ₂ = ρ₃) (arr : IntersectionArray ρ₁) :
    (arr.cast h₁).cast h₂ = arr.cast (h₁.trans h₂) := by subst h₁ h₂; rfl

end IntersectionArray

end IntersectionArray

/-! ### 2. Distance Spheres, Distance-$i$ Graphs, and Primitivity -/

section DistanceSpheresAndGraphs

variable {V W : Type*}

/-- The distance-$i$ sphere $\Gamma_i(u) = \{v \in V \mid \mathrm{edist}_G(u, v) = i\}$ around
vertex `u` in `G`, defined via `SimpleGraph.edist` to avoid disconnected `dist = 0` junk values. -/
def distSphere (G : SimpleGraph V) (u : V) (i : ℕ) : Set V := {v : V | G.edist u v = i}

/-- Definitional expansion of `SimpleGraph.distSphere`. -/
theorem distSphere_def (G : SimpleGraph V) (u : V) (i : ℕ) :
    G.distSphere u i = {v : V | G.edist u v = i} := rfl

/-- Membership in `G.distSphere u i` is equivalent to `G.edist u v = i`. -/
@[simp, grind =] theorem mem_distSphere {G : SimpleGraph V} {u v : V} {i : ℕ} :
    v ∈ G.distSphere u i ↔ G.edist u v = i := Iff.rfl

/-- The distance-`0` sphere around `u` is the singleton `{u}`. -/
@[simp] theorem distSphere_zero (G : SimpleGraph V) (u : V) : G.distSphere u 0 = {u} := by
  ext v; simp only [mem_distSphere, Nat.cast_zero, edist_eq_zero_iff, Set.mem_singleton_iff]
  exact eq_comm

/-- The distance-`1` sphere around `u` coincides with `G.neighborSet u`. -/
theorem distSphere_one (G : SimpleGraph V) (u : V) : G.distSphere u 1 = G.neighborSet u := by
  ext v; simp

/-- When `v` is reachable from `u`, `v ∈ G.distSphere u i` holds iff `G.dist u v = i`. -/
theorem Reachable.mem_distSphere_iff {G : SimpleGraph V} {u v : V} (hr : G.Reachable u v)
    {i : ℕ} : v ∈ G.distSphere u i ↔ G.dist u v = i := by
  rw [mem_distSphere, ← hr.coe_dist_eq_edist, Nat.cast_inj]

/-- On a connected graph `G`, `v ∈ G.distSphere u i` holds iff `G.dist u v = i`. -/
theorem Connected.mem_distSphere_iff {G : SimpleGraph V} (hG : G.Connected) {u v : V} {i : ℕ} :
    v ∈ G.distSphere u i ↔ G.dist u v = i := (hG u v).mem_distSphere_iff

/-- Distinct distance spheres around the same center are disjoint. -/
theorem disjoint_distSphere (G : SimpleGraph V) (u : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (G.distSphere u i) (G.distSphere u j) := by
  rw [Set.disjoint_left]; intro w hi hj; rw [mem_distSphere] at hi hj
  exact hij (Nat.cast_injective (hi.symm.trans hj))

/-- Graph isomorphisms preserve and reflect membership in distance spheres. -/
theorem Iso.mem_distSphere_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {u v : V} {i : ℕ} : φ v ∈ H.distSphere (φ u) i ↔ v ∈ G.distSphere u i := by simp

/-- Graph isomorphisms map distance spheres onto distance spheres. -/
theorem Iso.image_distSphere {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (u : V) (i : ℕ) : φ '' G.distSphere u i = H.distSphere (φ u) i := by
  ext w; simp only [Set.mem_image, mem_distSphere]
  refine ⟨?_, fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩⟩
  · rintro ⟨v, hv, rfl⟩; simpa using hv
  · rw [← φ.edist_eq u (φ.symm w), φ.apply_symm_apply]; exact hw

/-- The finite distance-$i$ sphere $\Gamma_i(u)$ as a `Finset V` on a finite vertex type. -/
noncomputable def distSphereFinset [Fintype V] (G : SimpleGraph V) (u : V) (i : ℕ) : Finset V :=
  by classical exact Finset.univ.filter fun v ↦ G.edist u v = i

/-- Explicit `Finset.filter` characterization of `SimpleGraph.distSphereFinset`. -/
theorem distSphereFinset_def [Fintype V] (G : SimpleGraph V) (u : V) (i : ℕ) :
    G.distSphereFinset u i = Finset.univ.filter fun v ↦ G.edist u v = i := by
  ext v; simp [distSphereFinset]

/-- Membership in `G.distSphereFinset u i` is equivalent to `G.edist u v = i`. -/
@[simp, grind =] theorem mem_distSphereFinset [Fintype V] {G : SimpleGraph V} {u v : V} {i : ℕ} :
    v ∈ G.distSphereFinset u i ↔ G.edist u v = i := by simp [distSphereFinset]

/-- Coercing `G.distSphereFinset u i` to `Set V` gives `G.distSphere u i`. -/
theorem coe_distSphereFinset [Fintype V] (G : SimpleGraph V) (u : V) (i : ℕ) :
    (G.distSphereFinset u i : Set V) = G.distSphere u i := by ext v; simp

/-- The finite distance-`0` sphere around `u` is `{u}`. -/
@[simp] theorem distSphereFinset_zero [Fintype V] (G : SimpleGraph V) (u : V) :
    G.distSphereFinset u 0 = {u} := by
  rw [← Finset.coe_inj, coe_distSphereFinset, Finset.coe_singleton, distSphere_zero]

/-- When `v` is reachable from `u`, `v ∈ G.distSphereFinset u i` iff `G.dist u v = i`. -/
theorem Reachable.mem_distSphereFinset_iff [Fintype V] {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) {i : ℕ} : v ∈ G.distSphereFinset u i ↔ G.dist u v = i := by
  rw [mem_distSphereFinset, ← hr.coe_dist_eq_edist, Nat.cast_inj]

/-- On a connected finite graph `G`, `v ∈ G.distSphereFinset u i` iff `G.dist u v = i`. -/
theorem Connected.mem_distSphereFinset_iff [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} {i : ℕ} : v ∈ G.distSphereFinset u i ↔ G.dist u v = i :=
  (hG u v).mem_distSphereFinset_iff

/-- Graph isomorphisms transport `distSphereFinset` via `Finset.map`. -/
theorem Iso.distSphereFinset_map [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (u : V) (i : ℕ) :
    (G.distSphereFinset u i).map φ.toEquiv.toEmbedding = H.distSphereFinset (φ u) i := by
  rw [← Finset.coe_inj, Finset.coe_map, coe_distSphereFinset, coe_distSphereFinset]
  exact φ.image_distSphere u i

/-- Graph isomorphisms preserve cardinalities of distance spheres. -/
@[simp] theorem Iso.card_distSphereFinset [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (u : V) (i : ℕ) :
    (H.distSphereFinset (φ u) i).card = (G.distSphereFinset u i).card := by
  rw [← φ.distSphereFinset_map, Finset.card_map]

/-- The distance-$i$ graph $\Gamma_i$ on the same vertex set `V`, joining distinct vertices at
extended distance `i` in `G`. -/
def distGraph (G : SimpleGraph V) (i : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v = i
  symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, by rw [edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.distGraph`. -/
theorem distGraph_def (G : SimpleGraph V) (i : ℕ) :
    G.distGraph i =
      { Adj := fun u v ↦ u ≠ v ∧ G.edist u v = i
        symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, by rw [edist_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency in `G.distGraph i` holds iff `u ≠ v` and `G.edist u v = i`. -/
@[simp, grind =] theorem distGraph_adj {G : SimpleGraph V} {i : ℕ} {u v : V} :
    (G.distGraph i).Adj u v ↔ u ≠ v ∧ G.edist u v = i := Iff.rfl

/-- The distance-`0` graph `G.distGraph 0` is the edgeless graph `⊥`. -/
@[simp] theorem distGraph_zero (G : SimpleGraph V) : G.distGraph 0 = ⊥ := by ext u v; simp

/-- The distance-`1` graph `G.distGraph 1` coincides with `G`. -/
@[simp] theorem distGraph_one (G : SimpleGraph V) : G.distGraph 1 = G := by
  ext u v; simp only [distGraph_adj, Nat.cast_one, edist_eq_one_iff_adj, and_iff_right_iff_imp]
  exact Adj.ne

/-- On a connected graph `G`, adjacency in `G.distGraph i` holds iff `u ≠ v` and
`G.dist u v = i`. -/
theorem Connected.distGraph_adj_iff {G : SimpleGraph V} (hG : G.Connected) {i : ℕ} {u v : V} :
    (G.distGraph i).Adj u v ↔ u ≠ v ∧ G.dist u v = i := by
  rw [distGraph_adj, ← (hG u v).coe_dist_eq_edist, Nat.cast_inj]

/-- On a connected graph `G` with `1 ≤ i`, adjacency in `G.distGraph i` is `G.dist u v = i`. -/
theorem Connected.distGraph_adj_iff_of_pos {G : SimpleGraph V} (hG : G.Connected) {i : ℕ}
    (hi : 1 ≤ i) {u v : V} : (G.distGraph i).Adj u v ↔ G.dist u v = i := by
  rw [hG.distGraph_adj_iff, and_iff_right_iff_imp]; intro h rfl; simp only [dist_self] at h; omega

/-- A graph isomorphism `G ≃g H` induces `G.distGraph i ≃g H.distGraph i` for every `i : ℕ`. -/
def Iso.distGraph {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (i : ℕ) :
    G.distGraph i ≃g H.distGraph i where
  toEquiv := φ.toEquiv
  map_rel_iff' := by simp [φ.injective.eq_iff]

@[simp] theorem Iso.distGraph_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (i : ℕ) (u : V) : φ.distGraph i u = φ u := rfl

@[simp] theorem Iso.distGraph_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (i : ℕ) (w : W) : (φ.distGraph i).symm w = φ.symm w := rfl

/-- A simple graph `G` is *primitive* if it is connected and every distance-$i$ graph
`G.distGraph i` (`1 ≤ i ≤ G.ediam`) is connected. -/
def IsPrimitive (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ i : ℕ, 1 ≤ i → (i : ℕ∞) ≤ G.ediam → (G.distGraph i).Connected

/-- Definitional expansion of `SimpleGraph.IsPrimitive`. -/
theorem isPrimitive_def (G : SimpleGraph V) :
    G.IsPrimitive ↔
      G.Connected ∧ ∀ i : ℕ, 1 ≤ i → (i : ℕ∞) ≤ G.ediam → (G.distGraph i).Connected := Iff.rfl

/-- A simple graph `G` is *imprimitive* if it is connected and some distance-$i$ graph
`G.distGraph i` (`1 ≤ i ≤ G.ediam`) fails to be connected. -/
def IsImprimitive (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ i : ℕ, 1 ≤ i ∧ (i : ℕ∞) ≤ G.ediam ∧ ¬ (G.distGraph i).Connected

/-- Definitional expansion of `SimpleGraph.IsImprimitive`. -/
theorem isImprimitive_def (G : SimpleGraph V) :
    G.IsImprimitive ↔
      G.Connected ∧ ∃ i : ℕ, 1 ≤ i ∧ (i : ℕ∞) ≤ G.ediam ∧ ¬ (G.distGraph i).Connected := Iff.rfl

/-- Every primitive graph is connected. -/
theorem IsPrimitive.connected {G : SimpleGraph V} (h : G.IsPrimitive) : G.Connected := h.1

/-- Every imprimitive graph is connected. -/
theorem IsImprimitive.connected {G : SimpleGraph V} (h : G.IsImprimitive) : G.Connected := h.1

/-- A primitive graph cannot be imprimitive. -/
theorem IsPrimitive.not_isImprimitive {G : SimpleGraph V} (h : G.IsPrimitive) :
    ¬ G.IsImprimitive := by rintro ⟨_, i, hi₁, hi₂, hnot⟩; exact hnot (h.2 i hi₁ hi₂)

/-- An imprimitive graph cannot be primitive. -/
theorem IsImprimitive.not_isPrimitive {G : SimpleGraph V} (h : G.IsImprimitive) :
    ¬ G.IsPrimitive := fun hp ↦ hp.not_isImprimitive h

/-- A graph is imprimitive if and only if it is connected and not primitive. -/
theorem isImprimitive_iff_connected_and_not_isPrimitive {G : SimpleGraph V} :
    G.IsImprimitive ↔ G.Connected ∧ ¬ G.IsPrimitive := by
  refine ⟨fun h ↦ ⟨h.connected, h.not_isPrimitive⟩, fun ⟨hc, hnp⟩ ↦ ⟨hc, ?_⟩⟩
  rw [isPrimitive_def] at hnp; push Not at hnp; exact hnp hc

private lemma Connected.coe_diam_eq_ediam [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    (G.diam : ℕ∞) = G.ediam := by
  have := hG.nonempty; exact natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hG)

/-- Finite connected characterization of primitivity using `i ≤ G.diam`. -/
theorem Connected.isPrimitive_iff [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.IsPrimitive ↔ ∀ i : ℕ, 1 ≤ i → i ≤ G.diam → (G.distGraph i).Connected := by
  rw [isPrimitive_def, and_iff_right hG, ← hG.coe_diam_eq_ediam]; simp only [Nat.cast_le]

/-- Finite connected characterization of imprimitivity using `i ≤ G.diam`. -/
theorem Connected.isImprimitive_iff [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.IsImprimitive ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ G.diam ∧ ¬ (G.distGraph i).Connected := by
  rw [isImprimitive_def, and_iff_right hG, ← hG.coe_diam_eq_ediam]; simp only [Nat.cast_le]

/-- Graph isomorphisms preserve primitivity. -/
theorem Iso.isPrimitive_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.IsPrimitive ↔ H.IsPrimitive := by
  simp only [isPrimitive_def, φ.connected_iff, φ.ediam_eq]
  exact and_congr_right fun _ ↦ forall₃_congr fun i _ _ ↦ (φ.distGraph i).connected_iff

/-- Graph isomorphisms preserve imprimitivity. -/
theorem Iso.isImprimitive_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.IsImprimitive ↔ H.IsImprimitive := by
  simp only [isImprimitive_iff_connected_and_not_isPrimitive, φ.connected_iff, φ.isPrimitive_iff]

/-- Any vertex permutation preserving extended distance `1` defines a graph automorphism of `G`. -/
def isoOfDistOnePerm (G : SimpleGraph V) (π : Equiv.Perm V)
    (hπ : ∀ u v, G.edist u v = 1 ↔ G.edist (π u) (π v) = 1) : G ≃g G where
  toEquiv := π
  map_rel_iff' := fun {a b} ↦ by
    rw [← edist_eq_one_iff_adj, ← edist_eq_one_iff_adj]
    exact (hπ a b).symm

@[simp] theorem isoOfDistOnePerm_apply (G : SimpleGraph V) (π : Equiv.Perm V)
    (hπ : ∀ u v, G.edist u v = 1 ↔ G.edist (π u) (π v) = 1) (u : V) :
    G.isoOfDistOnePerm π hπ u = π u := rfl

@[simp] theorem isoOfDistOnePerm_symm_apply (G : SimpleGraph V) (π : Equiv.Perm V)
    (hπ : ∀ u v, G.edist u v = 1 ↔ G.edist (π u) (π v) = 1) (u : V) :
    (G.isoOfDistOnePerm π hπ).symm u = π.symm u := rfl

/-- On a connected graph `G`, any vertex permutation preserving natural-number distance `1`
defines a graph automorphism of `G`. -/
def Connected.isoOfDistOnePerm {G : SimpleGraph V} (hG : G.Connected) (π : Equiv.Perm V)
    (hπ : ∀ u v, G.dist u v = 1 ↔ G.dist (π u) (π v) = 1) : G ≃g G :=
  G.isoOfDistOnePerm π fun u v ↦ by
    rw [← (hG u v).coe_dist_eq_edist, ← (hG (π u) (π v)).coe_dist_eq_edist]
    exact_mod_cast hπ u v

@[simp] theorem Connected.isoOfDistOnePerm_apply {G : SimpleGraph V} (hG : G.Connected)
    (π : Equiv.Perm V) (hπ : ∀ u v, G.dist u v = 1 ↔ G.dist (π u) (π v) = 1) (u : V) :
    hG.isoOfDistOnePerm π hπ u = π u := rfl

@[simp] theorem Connected.isoOfDistOnePerm_symm_apply {G : SimpleGraph V} (hG : G.Connected)
    (π : Equiv.Perm V) (hπ : ∀ u v, G.dist u v = 1 ↔ G.dist (π u) (π v) = 1) (u : V) :
    (hG.isoOfDistOnePerm π hπ).symm u = π.symm u := rfl

end DistanceSpheresAndGraphs

/-! ### 3. Distance-Regular Graphs -/

section DistanceRegular

variable {V W : Type*}

/-- The number of neighbors of `v` lying in `G.distSphere u j`. -/
noncomputable def neighborSphereCount (G : SimpleGraph V) (u v : V) (j : ℕ) : ℕ :=
  (G.neighborSet v ∩ G.distSphere u j).ncard

/-- Definitional expansion of `SimpleGraph.neighborSphereCount`. -/
theorem neighborSphereCount_def (G : SimpleGraph V) (u v : V) (j : ℕ) :
    G.neighborSphereCount u v j = (G.neighborSet v ∩ G.distSphere u j).ncard := rfl

/-- The finite set of neighbors of `v` at extended distance `j` from `u`. -/
noncomputable def neighborSphereFinset [Fintype V] (G : SimpleGraph V) (u v : V) (j : ℕ) :
    Finset V :=
  by classical exact Finset.univ.filter fun w ↦ G.Adj v w ∧ G.edist u w = j

/-- Explicit `Finset.filter` characterization of `SimpleGraph.neighborSphereFinset`. -/
theorem neighborSphereFinset_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (j : ℕ) :
    G.neighborSphereFinset u v j = Finset.univ.filter fun w ↦ G.Adj v w ∧ G.edist u w = j := by
  ext w; simp [neighborSphereFinset]

/-- Membership in `G.neighborSphereFinset u v j` holds iff `G.Adj v w` and `G.edist u w = j`. -/
@[simp, grind =] theorem mem_neighborSphereFinset [Fintype V] {G : SimpleGraph V} {u v w : V}
    {j : ℕ} : w ∈ G.neighborSphereFinset u v j ↔ G.Adj v w ∧ G.edist u w = j := by
  simp [neighborSphereFinset]

/-- Coercing `G.neighborSphereFinset u v j` to `Set V` yields `G.neighborSet v ∩ G.distSphere u j`.
-/
theorem coe_neighborSphereFinset [Fintype V] (G : SimpleGraph V) (u v : V) (j : ℕ) :
    (G.neighborSphereFinset u v j : Set V) = G.neighborSet v ∩ G.distSphere u j := by ext w; simp

/-- `G.neighborSphereCount u v j` equals the `Finset.card` of `G.neighborSphereFinset u v j`. -/
theorem neighborSphereCount_eq_card_neighborSphereFinset [Fintype V] (G : SimpleGraph V)
    (u v : V) (j : ℕ) : G.neighborSphereCount u v j = (G.neighborSphereFinset u v j).card := by
  rw [neighborSphereCount, ← coe_neighborSphereFinset, Set.ncard_coe_finset]

/-- On a connected finite graph `G`, `w ∈ G.neighborSphereFinset u v j` iff `G.Adj v w` and
`G.dist u w = j`. -/
theorem Connected.mem_neighborSphereFinset_iff [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {u v w : V} {j : ℕ} :
    w ∈ G.neighborSphereFinset u v j ↔ G.Adj v w ∧ G.dist u w = j := by
  rw [mem_neighborSphereFinset, ← (hG u w).coe_dist_eq_edist, Nat.cast_inj]

/-- Graph isomorphisms transport `neighborSphereFinset` via `Finset.map`. -/
theorem Iso.neighborSphereFinset_map [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (u v : V) (j : ℕ) :
    (G.neighborSphereFinset u v j).map φ.toEquiv.toEmbedding =
      H.neighborSphereFinset (φ u) (φ v) j := by
  ext w; simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_neighborSphereFinset]
  refine ⟨?_, fun ⟨hadj, hed⟩ ↦ ⟨φ.symm w, ⟨?_, ?_⟩, φ.apply_symm_apply w⟩⟩
  · rintro ⟨z, ⟨hadj, hed⟩, rfl⟩
    exact ⟨φ.map_adj_iff.mpr hadj, by simpa using hed⟩
  · rwa [← φ.map_adj_iff, φ.apply_symm_apply]
  · rwa [← φ.edist_eq u (φ.symm w), φ.apply_symm_apply]

/-- Graph isomorphisms preserve `neighborSphereFinset` cardinalities. -/
@[simp] theorem Iso.card_neighborSphereFinset [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (u v : V) (j : ℕ) :
    (H.neighborSphereFinset (φ u) (φ v) j).card = (G.neighborSphereFinset u v j).card := by
  rw [← φ.neighborSphereFinset_map, Finset.card_map]

/-- Graph isomorphisms preserve `neighborSphereCount` (without finiteness assumptions). -/
@[simp] theorem Iso.neighborSphereCount_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u v : V) (j : ℕ) :
    H.neighborSphereCount (φ u) (φ v) j = G.neighborSphereCount u v j := by
  rw [neighborSphereCount, neighborSphereCount, ← φ.image_neighborSet, ← φ.image_distSphere,
    ← Set.image_inter φ.injective, Set.ncard_image_of_injective _ φ.injective]

/-- Every distance `l ≤ G.diam` in a connected graph `G` is realized by some pair `u, v : V`. -/
theorem Connected.exists_dist_eq_of_le_diam {G : SimpleGraph V} (hG : G.Connected)
    {l : ℕ} (hl : l ≤ G.diam) : ∃ u v : V, G.dist u v = l := by
  have := hG.nonempty
  obtain ⟨u, w, huw⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
  have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take l)
  rw [Walk.take_length, hp.trans huw, Nat.min_eq_left hl] at hsub
  exact ⟨u, p.getVert l, hsub.symm⟩

/-- A finite simple graph `G` is *distance-regular* of valency `k` and diameter `ρ` with
intersection array `arr : IntersectionArray ρ` if `G` is connected, `k`-regular, has diameter `ρ`,
and for any `u, v : V` at distance `i + 1` (resp. `i`), `v` has `arr.c i` neighbors at distance
`i` from `u` (resp. `arr.b i` neighbors at distance `i + 1` from `u`). -/
structure IsDistanceRegular [Fintype V] (G : SimpleGraph V) (k ρ : ℕ)
    (arr : IntersectionArray ρ) : Prop where
  /-- `G` is connected. -/
  connected : G.Connected
  /-- Every vertex of `G` has `k` neighbors. -/
  regular : ∀ v : V, (G.neighborSet v).ncard = k
  /-- The diameter of `G` equals `ρ`. -/
  diam_eq : G.diam = ρ
  /-- For `G.dist u v = i + 1`, `v` has `arr.c i` neighbors at distance `i` from `u`. -/
  c_spec : ∀ ⦃u v : V⦄ (i : Fin ρ), G.dist u v = i.val + 1 →
    G.neighborSphereCount u v i.val = arr.c i
  /-- For `G.dist u v = i`, `v` has `arr.b i` neighbors at distance `i + 1` from `u`. -/
  b_spec : ∀ ⦃u v : V⦄ (i : Fin ρ), G.dist u v = i.val →
    G.neighborSphereCount u v (i.val + 1) = arr.b i

/-- A distance-regular graph with a `LocallyFinite` instance is regular of degree `k`. -/
theorem IsDistanceRegular.isRegularOfDegree [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) :
    G.IsRegularOfDegree k := fun v ↦ (ncard_neighborSet G v).symm.trans (hG.regular v)

/-- The extended diameter of a distance-regular graph equals `(ρ : ℕ∞)`. -/
theorem IsDistanceRegular.ediam_eq [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) : G.ediam = ρ := by
  rw [← hG.connected.coe_diam_eq_ediam, hG.diam_eq]

/-- Totalized `cVal` specification for a distance-regular graph, guarded by `1 ≤ l`. -/
theorem IsDistanceRegular.cVal_spec [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) {u v : V} {l : ℕ}
    (hl : 1 ≤ l) (huv : G.dist u v = l) : G.neighborSphereCount u v (l - 1) = arr.cVal l := by
  have hle : l ≤ ρ := by
    rw [← hG.diam_eq, ← huv]; exact dist_le_diam (hG.ediam_eq ▸ ENat.natCast_ne_top ρ)
  have hsub : (⟨l - 1, by omega⟩ : Fin ρ).val + 1 = l := by simp; omega
  rw [arr.cVal_eq_of_pos_le hl hle]; exact hG.c_spec ⟨l - 1, by omega⟩ (huv.trans hsub.symm)

/-- Totalized `bVal` specification for a distance-regular graph (covering `l = ρ` as well). -/
theorem IsDistanceRegular.bVal_spec [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) {u v : V} {l : ℕ}
    (huv : G.dist u v = l) : G.neighborSphereCount u v (l + 1) = arr.bVal l := by
  by_cases hl : l < ρ
  · rw [arr.bVal_eq_of_lt hl]; exact hG.b_spec ⟨l, hl⟩ huv
  · have hge : ρ ≤ l := Nat.not_lt.mp hl
    rw [arr.bVal_eq_zero_of_le hge, neighborSphereCount]
    suffices h : G.distSphere u (l + 1) = ∅ by simp [h]
    ext w; simp only [mem_distSphere, Set.mem_empty_iff_false, iff_false]; intro hw
    have hed : G.edist u w ≤ ρ := hG.ediam_eq ▸ edist_le_ediam
    rw [hw] at hed; have : l + 1 ≤ ρ := Nat.cast_le.mp hed; omega

private lemma Connected.ncard_neighborSet_eq_neighborSphereCount_sum [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {u v : V} {l : ℕ} (hl : 1 ≤ l)
    (huv : G.dist u v = l) :
    (G.neighborSet v).ncard =
      G.neighborSphereCount u v (l - 1) + G.neighborSphereCount u v l +
        G.neighborSphereCount u v (l + 1) := by
  classical
  have := Fintype.ofFinite V
  let N : Finset V := Finset.univ.filter fun w ↦ G.Adj v w
  have hN : (N : Set V) = G.neighborSet v := by ext w; simp [N]
  have hN_card : (G.neighborSet v).ncard = N.card := by rw [← hN, Set.ncard_coe_finset]
  let s₁ := G.neighborSphereFinset u v (l - 1)
  let s₂ := G.neighborSphereFinset u v l
  let s₃ := G.neighborSphereFinset u v (l + 1)
  have hdisj23 : Disjoint s₂ s₃ := by
    rw [Finset.disjoint_left]; intro w hw2 hw3
    simp only [s₂, s₃, hG.mem_neighborSphereFinset_iff] at hw2 hw3; omega
  have hdisj123 : Disjoint s₁ (s₂ ∪ s₃) := by
    rw [Finset.disjoint_left]; intro w hw1 hw23
    simp only [Finset.mem_union, s₁, s₂, s₃, hG.mem_neighborSphereFinset_iff] at hw1 hw23; omega
  have hunion : N = s₁ ∪ (s₂ ∪ s₃) := by
    ext w
    simp only [N, s₁, s₂, s₃, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      hG.mem_neighborSphereFinset_iff]
    refine ⟨fun hadj ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
    rcases hadj.diff_dist_adj (u := u) with h | h | h
    · exact Or.inr (Or.inl ⟨hadj, h.trans huv⟩)
    · exact Or.inr (Or.inr ⟨hadj, h.trans (congrArg (· + 1) huv)⟩)
    · exact Or.inl ⟨hadj, h.trans (congrArg (· - 1) huv)⟩
  rw [hN_card, hunion, Finset.card_union_of_disjoint hdisj123,
    Finset.card_union_of_disjoint hdisj23, ← add_assoc,
    ← neighborSphereCount_eq_card_neighborSphereFinset,
    ← neighborSphereCount_eq_card_neighborSphereFinset,
    ← neighborSphereCount_eq_card_neighborSphereFinset]

/-- Boundary identity $b_0 = k$ for every distance-regular graph (including $\rho = 0$, where
$k = 0$ and $b_0 = 0$). -/
theorem IsDistanceRegular.bVal_zero [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) : arr.bVal 0 = k := by
  obtain ⟨u⟩ := hG.connected.nonempty
  have hb := hG.bVal_spec (u := u) (v := u) (l := 0) dist_self
  rw [← hb, neighborSphereCount, distSphere_one, Set.inter_self, hG.regular u]

/-- Boundary identity $c_1 = 1$ for every distance-regular graph of positive diameter `0 < ρ`. -/
theorem IsDistanceRegular.cVal_one [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) (hρ : 0 < ρ) :
    arr.cVal 1 = 1 := by
  have hd : 1 ≤ G.diam := hG.diam_eq.symm ▸ hρ
  obtain ⟨u, v, huv⟩ := hG.connected.exists_dist_eq_of_le_diam hd
  have hc := hG.cVal_spec (u := u) (v := v) (l := 1) le_rfl huv
  have hadj : G.Adj v u := (dist_eq_one_iff_adj.mp huv).symm
  rw [← hc, neighborSphereCount, Nat.sub_self, distSphere_zero,
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hadj), Set.ncard_singleton]

/-- Totalized `aVal` specification: whenever `G.dist u v = l`, `v` has `arr.aVal k l` neighbors
at distance `l` from `u`. -/
theorem IsDistanceRegular.aVal_spec [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) {u v : V} {l : ℕ}
    (huv : G.dist u v = l) : G.neighborSphereCount u v l = arr.aVal k l := by
  rw [IntersectionArray.aVal_def]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain rfl : u = v := hG.connected.dist_eq_zero_iff.mp huv
    have h0 : G.neighborSphereCount u u 0 = 0 := by
      rw [neighborSphereCount, distSphere_zero,
        Set.inter_singleton_eq_empty.mpr (G.notMem_neighborSet_self), Set.ncard_empty]
    rw [h0, hG.bVal_zero, IntersectionArray.cVal_zero, Nat.sub_self, Nat.zero_sub]
  · have hsum := hG.connected.ncard_neighborSet_eq_neighborSphereCount_sum hl huv
    rw [hG.regular v, hG.cVal_spec hl huv, hG.bVal_spec huv] at hsum; omega

/-- In a distance-regular graph of valency `k`, `arr.bVal l + arr.cVal l ≤ k` for all `l`. -/
theorem IsDistanceRegular.bVal_add_cVal_le [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) (l : ℕ) :
    arr.bVal l + arr.cVal l ≤ k := by
  by_cases hl : l ≤ ρ
  · obtain ⟨u, v, huv⟩ := hG.connected.exists_dist_eq_of_le_diam (hG.diam_eq.symm ▸ hl)
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · rw [hG.bVal_zero, IntersectionArray.cVal_zero]; exact Nat.le_refl k
    · have hsum := hG.connected.ncard_neighborSet_eq_neighborSphereCount_sum hpos huv
      rw [hG.regular v, hG.cVal_spec hpos huv, hG.bVal_spec huv] at hsum; omega
  · have hgt : ρ < l := Nat.lt_of_not_ge hl
    rw [arr.bVal_eq_zero_of_le hgt.le, arr.cVal_eq_zero_of_lt hgt]; exact Nat.zero_le k

/-- Sum identity $b_l + c_l + a_l = k$ for every `l : ℕ` in a distance-regular graph. -/
theorem IsDistanceRegular.bVal_add_cVal_add_aVal [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) (l : ℕ) :
    arr.bVal l + arr.cVal l + arr.aVal k l = k := by
  have hle := hG.bVal_add_cVal_le l; rw [IntersectionArray.aVal_def]; omega

/-- Transport `IsDistanceRegular` along an equality of diameters `hρ : ρ₁ = ρ₂`. -/
theorem IsDistanceRegular.cast [Fintype V] {G : SimpleGraph V} {k ρ₁ ρ₂ : ℕ}
    {arr : IntersectionArray ρ₁} (hG : G.IsDistanceRegular k ρ₁ arr) (hρ : ρ₁ = ρ₂) :
    G.IsDistanceRegular k ρ₂ (arr.cast hρ) := by subst hρ; exact hG

/-- Same-diameter uniqueness of valency and intersection array for a distance-regular graph. -/
theorem IsDistanceRegular.eq_of_isDistanceRegular [Fintype V] {G : SimpleGraph V}
    {k₁ k₂ ρ : ℕ} {arr₁ arr₂ : IntersectionArray ρ}
    (h₁ : G.IsDistanceRegular k₁ ρ arr₁) (h₂ : G.IsDistanceRegular k₂ ρ arr₂) :
    k₁ = k₂ ∧ arr₁ = arr₂ := by
  obtain ⟨v₀⟩ := h₁.connected.nonempty
  refine ⟨(h₁.regular v₀).symm.trans (h₂.regular v₀), ?_⟩
  ext i
  · obtain ⟨u, v, huv⟩ := h₁.connected.exists_dist_eq_of_le_diam (l := i.val)
      (by rw [h₁.diam_eq]; exact i.isLt.le)
    exact (h₁.b_spec i huv).symm.trans (h₂.b_spec i huv)
  · obtain ⟨u, v, huv⟩ := h₁.connected.exists_dist_eq_of_le_diam (l := i.val + 1)
      (by rw [h₁.diam_eq]; exact i.isLt)
    exact (h₁.c_spec i huv).symm.trans (h₂.c_spec i huv)

/-- Uniqueness of valency, diameter, and intersection array for a distance-regular graph. -/
theorem IsDistanceRegular.unique [Fintype V] {G : SimpleGraph V} {k₁ k₂ ρ₁ ρ₂ : ℕ}
    {arr₁ : IntersectionArray ρ₁} {arr₂ : IntersectionArray ρ₂}
    (h₁ : G.IsDistanceRegular k₁ ρ₁ arr₁) (h₂ : G.IsDistanceRegular k₂ ρ₂ arr₂) :
    k₁ = k₂ ∧ ∃ h : ρ₁ = ρ₂, arr₁.cast h = arr₂ := by
  have hρ : ρ₁ = ρ₂ := h₁.diam_eq.symm.trans h₂.diam_eq
  obtain ⟨hk, harr⟩ := (h₁.cast hρ).eq_of_isDistanceRegular h₂
  exact ⟨hk, hρ, harr⟩

private lemma Iso.isDistanceRegular [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {k ρ : ℕ} {arr : IntersectionArray ρ}
    (hG : G.IsDistanceRegular k ρ arr) : H.IsDistanceRegular k ρ arr where
  connected := φ.connected_iff.mp hG.connected
  regular w := by
    have hset : H.neighborSet w = φ '' G.neighborSet (φ.symm w) := by
      rw [φ.image_neighborSet, φ.apply_symm_apply]
    rw [hset, Set.ncard_image_of_injective _ φ.injective]; exact hG.regular (φ.symm w)
  diam_eq := φ.diam_eq.trans hG.diam_eq
  c_spec u' v' i huv := by
    have huv' : G.dist (φ.symm u') (φ.symm v') = i.val + 1 := by simpa using huv
    rw [← φ.symm.neighborSphereCount_eq u' v' i.val]; exact hG.c_spec i huv'
  b_spec u' v' i huv := by
    have huv' : G.dist (φ.symm u') (φ.symm v') = i.val := by simpa using huv
    rw [← φ.symm.neighborSphereCount_eq u' v' (i.val + 1)]; exact hG.b_spec i huv'

/-- Graph isomorphisms preserve distance-regularity with the same valency, diameter, and
intersection array. -/
theorem Iso.isDistanceRegular_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {k ρ : ℕ} {arr : IntersectionArray ρ} :
    G.IsDistanceRegular k ρ arr ↔ H.IsDistanceRegular k ρ arr :=
  ⟨φ.isDistanceRegular, φ.symm.isDistanceRegular⟩

end DistanceRegular

/-! ### 4. Distance-Transitive Graphs and Bridge to Distance-Regularity -/

section DistanceTransitive

variable {V W : Type*}

/-- A simple graph `G` is *distance-transitive* if it is connected and its automorphism group
acts transitively on ordered pairs of vertices at any fixed extended distance. -/
def IsDistanceTransitive (G : SimpleGraph V) : Prop :=
  G.Connected ∧
    ∀ ⦃u v u' v' : V⦄, G.edist u v = G.edist u' v' → ∃ φ : G ≃g G, φ u = u' ∧ φ v = v'

/-- Definitional expansion of `SimpleGraph.IsDistanceTransitive`. -/
theorem isDistanceTransitive_def (G : SimpleGraph V) :
    G.IsDistanceTransitive ↔
      G.Connected ∧
        ∀ ⦃u v u' v' : V⦄, G.edist u v = G.edist u' v' → ∃ φ : G ≃g G, φ u = u' ∧ φ v = v' :=
  Iff.rfl

/-- Every distance-transitive graph is connected. -/
theorem IsDistanceTransitive.connected {G : SimpleGraph V} (hG : G.IsDistanceTransitive) :
    G.Connected := hG.1

/-- Connected-graph distance-transitivity characterization in terms of `SimpleGraph.dist`. -/
theorem isDistanceTransitive_iff_connected_and_dist (G : SimpleGraph V) :
    G.IsDistanceTransitive ↔
      G.Connected ∧
        ∀ ⦃u v u' v' : V⦄, G.dist u v = G.dist u' v' → ∃ φ : G ≃g G, φ u = u' ∧ φ v = v' := by
  refine ⟨fun ⟨hc, htrans⟩ ↦ ⟨hc, fun u v u' v' hdist ↦ htrans ?_⟩,
    fun ⟨hc, htrans⟩ ↦ ⟨hc, fun u v u' v' hedist ↦ htrans ?_⟩⟩
  · rw [← (hc u v).coe_dist_eq_edist, ← (hc u' v').coe_dist_eq_edist, hdist]
  · rw [← (hc u v).coe_dist_eq_edist, ← (hc u' v').coe_dist_eq_edist] at hedist
    exact Nat.cast_injective hedist

/-- Every distance-transitive graph is vertex-transitive. -/
theorem IsDistanceTransitive.exists_iso_apply_eq {G : SimpleGraph V}
    (hG : G.IsDistanceTransitive) (u v : V) : ∃ φ : G ≃g G, φ u = v := by
  obtain ⟨φ, hu, _⟩ := hG.2 (u := u) (v := u) (u' := v) (v' := v) (by simp); exact ⟨φ, hu⟩

private lemma Iso.isDistanceTransitive {G : SimpleGraph V} {H : SimpleGraph W} (ψ : G ≃g H)
    (hG : G.IsDistanceTransitive) : H.IsDistanceTransitive := by
  refine ⟨ψ.connected_iff.mp hG.connected, fun u' v' u'' v'' hedist ↦ ?_⟩
  have hpre : G.edist (ψ.symm u') (ψ.symm v') = G.edist (ψ.symm u'') (ψ.symm v'') := by
    simpa using hedist
  obtain ⟨φ, hu, hv⟩ := hG.2 hpre
  exact ⟨ψ.symm.trans (φ.trans ψ), by simp [hu], by simp [hv]⟩

/-- Graph isomorphisms preserve distance-transitivity. -/
theorem Iso.isDistanceTransitive_iff {G : SimpleGraph V} {H : SimpleGraph W} (ψ : G ≃g H) :
    G.IsDistanceTransitive ↔ H.IsDistanceTransitive :=
  ⟨ψ.isDistanceTransitive, ψ.symm.isDistanceTransitive⟩

private lemma IsDistanceTransitive.neighborSphereCount_eq_of_dist {G : SimpleGraph V}
    (hG : G.IsDistanceTransitive) {u v u' v' : V} {d j : ℕ}
    (huv : G.dist u v = d) (hu'v' : G.dist u' v' = d) :
    G.neighborSphereCount u v j = G.neighborSphereCount u' v' j := by
  have hedist : G.edist u v = G.edist u' v' := by
    rw [← (hG.connected u v).coe_dist_eq_edist, ← (hG.connected u' v').coe_dist_eq_edist,
      huv, hu'v']
  obtain ⟨φ, hu, hv⟩ := hG.2 hedist
  have hcnt := φ.neighborSphereCount_eq u v j
  rw [hu, hv] at hcnt; exact hcnt.symm

/-- Every finite distance-transitive graph is distance-regular of diameter `G.diam`. -/
theorem IsDistanceTransitive.exists_isDistanceRegular [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceTransitive) : ∃ k arr, G.IsDistanceRegular k G.diam arr := by
  classical
  obtain ⟨v₀⟩ := hG.connected.nonempty
  have hb : ∀ i : Fin G.diam, ∃ u v : V, G.dist u v = i.val :=
    fun i ↦ hG.connected.exists_dist_eq_of_le_diam i.isLt.le
  have hc : ∀ i : Fin G.diam, ∃ u v : V, G.dist u v = i.val + 1 :=
    fun i ↦ hG.connected.exists_dist_eq_of_le_diam i.isLt
  refine ⟨(G.neighborSet v₀).ncard,
    { b := fun i ↦ G.neighborSphereCount (hb i).choose (hb i).choose_spec.choose (i.val + 1)
      c := fun i ↦ G.neighborSphereCount (hc i).choose (hc i).choose_spec.choose i.val },
    ⟨hG.connected, ?_, rfl, ?_, ?_⟩⟩
  · intro v; obtain ⟨φ, hφ⟩ := hG.exists_iso_apply_eq v₀ v
    rw [← hφ, ← φ.image_neighborSet, Set.ncard_image_of_injective _ φ.injective]
  · intro u v i huv
    exact hG.neighborSphereCount_eq_of_dist huv (hc i).choose_spec.choose_spec
  · intro u v i huv
    exact hG.neighborSphereCount_eq_of_dist huv (hb i).choose_spec.choose_spec

end DistanceTransitive

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Complete graphs on any `[Nonempty V]` vertex type are distance-transitive. -/
theorem isDistanceTransitive_top {V : Type*} [Nonempty V] :
    IsDistanceTransitive (⊤ : SimpleGraph V) := by
  classical
  refine ⟨connected_top, fun u v u' v' hedist ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    have hu'v' : u' = v' := by rwa [edist_self, eq_comm, edist_eq_zero_iff] at hedist
    subst hu'v'; let π := Equiv.swap u u'
    refine ⟨⟨π, fun {a b} ↦ by simp [π.injective.eq_iff]⟩, by simp [π], by simp [π]⟩
  · have hu'v' : u' ≠ v' := fun heq ↦ huv (by rwa [heq, edist_self, edist_eq_zero_iff] at hedist)
    let σ₁ := Equiv.swap u u'; let w := σ₁ v; let σ₂ := Equiv.swap w v'; let π := σ₁.trans σ₂
    refine ⟨⟨π, fun {a b} ↦ by simp [π.injective.eq_iff]⟩, ?_, ?_⟩
    · change σ₂ (σ₁ u) = u'
      have hwu' : u' ≠ w := fun heq ↦ huv (σ₁.injective (by simp [w, σ₁, ← heq]))
      simp [σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hwu' hu'v']
    · change σ₂ (σ₁ v) = v'; simp [σ₂, w]

/-- Complete graphs on any `[Nonempty V]` vertex type are primitive. -/
theorem isPrimitive_top {V : Type*} [Nonempty V] : IsPrimitive (⊤ : SimpleGraph V) := by
  refine ⟨connected_top, fun i hi₁ hi₂ ↦ ?_⟩
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [ediam_eq_zero_of_subsingleton] at hi₂
    have hi0 : i = 0 := by exact_mod_cast (le_antisymm hi₂ bot_le)
    omega
  · rw [ediam_top] at hi₂; have hi_le : i ≤ 1 := by exact_mod_cast hi₂
    have hi_eq : i = 1 := by omega
    subst hi_eq; rw [distGraph_one]; exact connected_top

private lemma ncard_neighborSet_top {V : Type*} [Fintype V] (v : V) :
    ((⊤ : SimpleGraph V).neighborSet v).ncard = Fintype.card V - 1 := by
  classical
  have hset : (⊤ : SimpleGraph V).neighborSet v = (({v}ᶜ : Finset V) : Set V) := by
    ext w; simp [ne_comm]
  rw [hset, Set.ncard_coe_finset, Finset.card_compl, Finset.card_singleton]

/-- Complete graphs on any `[Fintype V] [Nontrivial V]` vertex type are distance-regular of
valency `Fintype.card V - 1`, diameter `1`, and intersection array `(n - 1; 1)`. -/
theorem isDistanceRegular_top {V : Type*} [Fintype V] [Nontrivial V] :
    IsDistanceRegular (⊤ : SimpleGraph V) (Fintype.card V - 1) 1
      ⟨fun _ ↦ Fintype.card V - 1, fun _ ↦ 1⟩ := by
  refine ⟨connected_top, fun v ↦ ncard_neighborSet_top v, diam_top, ?_, ?_⟩
  · intro u v i huv; obtain rfl := Fin.eq_zero i
    have hadj : (⊤ : SimpleGraph V).Adj v u := (dist_eq_one_iff_adj.mp huv).symm
    rw [neighborSphereCount, Fin.val_zero, distSphere_zero,
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hadj), Set.ncard_singleton]
  · intro u v i huv; obtain rfl := Fin.eq_zero i
    obtain rfl : u = v := connected_top.dist_eq_zero_iff.mp huv
    rw [neighborSphereCount, Fin.val_zero, zero_add, distSphere_one, Set.inter_self]
    exact ncard_neighborSet_top u

/-- Intersection array `(2; 1)` of the triangle $K_3$ (`⊤ : SimpleGraph (Fin 3)`). -/
def completeThreeArray : IntersectionArray 1 where
  b _ := 2
  c _ := 1

/-- Positive `[Nontrivial]` witness: $K_3 = \top$ on `Fin 3` is distance-transitive. -/
theorem isDistanceTransitive_top_fin_three :
    IsDistanceTransitive (⊤ : SimpleGraph (Fin 3)) := isDistanceTransitive_top

/-- Positive `[Nontrivial]` witness: $K_3 = \top$ on `Fin 3` is distance-regular of valency `2`,
diameter `1`, and intersection array `(2; 1)`. -/
theorem isDistanceRegular_top_fin_three :
    IsDistanceRegular (⊤ : SimpleGraph (Fin 3)) 2 1 completeThreeArray := by
  simpa [completeThreeArray] using (isDistanceRegular_top (V := Fin 3))

/-- Positive `[Nontrivial]` witness: $K_3 = \top$ on `Fin 3` is primitive. -/
theorem isPrimitive_top_fin_three : IsPrimitive (⊤ : SimpleGraph (Fin 3)) := isPrimitive_top

/-- Intersection array `(2, 1; 1, 2)` of the $4$-cycle `cycleGraph 4`. -/
def cycleFourArray : IntersectionArray 2 where
  b i := if i.val = 0 then 2 else 1
  c i := if i.val = 0 then 1 else 2

private lemma edist_cycleGraph_four (u v : Fin 4) :
    (cycleGraph 4).edist u v =
      if u = v then 0 else if (cycleGraph 4).Adj u v then 1 else 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : (cycleGraph 4).Adj u v
    · simp [huv, hadj, -edist_cycleGraph]
    · simp only [huv, ↓reduceIte, hadj]
      refine le_antisymm ?_ ?_
      · have h1 : (cycleGraph 4).Adj u (u + 1) := by fin_cases u <;> decide
        have h2 : (cycleGraph 4).Adj (u + 1) (u + 2) := by fin_cases u <;> decide
        have hv : v = u + 2 := by fin_cases u <;> fin_cases v <;> revert huv hadj <;> decide
        rw [hv]; exact_mod_cast (Walk.cons h1 (Walk.cons h2 Walk.nil)).edist_le
      · by_contra! hlt
        rcases edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one hlt) with h | h
        · exact hadj h
        · exact huv h

/-- The extended diameter of `cycleGraph 4` is `2`. -/
theorem ediam_cycleGraph_four : (cycleGraph 4).ediam = 2 := by
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · rw [edist_cycleGraph_four]; split_ifs <;> decide
  · have h02 : (cycleGraph 4).edist 0 2 = 2 := by rw [edist_cycleGraph_four]; decide
    exact h02 ▸ edist_le_ediam

/-- The diameter of `cycleGraph 4` is `2`. -/
theorem diam_cycleGraph_four : (cycleGraph 4).diam = 2 := by
  rw [diam, ediam_cycleGraph_four, ENat.toNat_ofNat]

private def cycleFourRot (a : Fin 4) : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by intro u v; simp [cycleGraph_adj]

private lemma cycleFourRot_apply (a x : Fin 4) : cycleFourRot a x = x + a := rfl

private def cycleFourRefl : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.neg (Fin 4)
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

/-- Positive `[Nontrivial]` witness: `cycleGraph 4` is distance-transitive. -/
theorem isDistanceTransitive_cycleGraph_four : IsDistanceTransitive (cycleGraph 4) := by
  refine ⟨connected_cycleGraph_add_one, fun u v u' v' hdist ↦ ?_⟩
  by_cases hdiff : v - u = v' - u'
  · refine ⟨cycleFourRot (u' - u), ?_, ?_⟩
    · rw [cycleFourRot_apply, add_comm, sub_add_cancel]
    · rw [cycleFourRot_apply, sub_eq_add_neg, add_comm u' (-u), ← add_assoc, ← sub_eq_add_neg,
        hdiff, sub_add_cancel]
  · have h1 := (cycleFourRot (-u)).edist_eq u v
    have h2 := (cycleFourRot (-u')).edist_eq u' v'
    rw [cycleFourRot_apply, cycleFourRot_apply, add_neg_cancel, ← sub_eq_add_neg] at h1 h2
    have h0 : (cycleGraph 4).edist 0 (v - u) = (cycleGraph 4).edist 0 (v' - u') :=
      h1.trans (hdist.trans h2.symm)
    have hneg : -(v - u) = v' - u' := by
      rw [edist_cycleGraph_four, edist_cycleGraph_four] at h0
      generalize v - u = d at hdiff h0 ⊢; generalize v' - u' = d' at hdiff h0 ⊢
      fin_cases d <;> fin_cases d' <;> revert hdiff h0 <;> decide
    refine ⟨(cycleFourRot (-u)).trans (cycleFourRefl.trans (cycleFourRot u')), ?_, ?_⟩
    · change -(u + (-u)) + u' = u'; rw [add_neg_cancel, neg_zero, zero_add]
    · change -(v + (-u)) + u' = v'; rw [← sub_eq_add_neg v u, hneg, sub_add_cancel]

private lemma cycleFour_dist_zero (w : Fin 4) :
    (cycleGraph 4).dist 0 w =
      if 0 = w then 0 else if (cycleGraph 4).Adj 0 w then 1 else 2 := by
  rw [← Nat.cast_inj (R := ℕ∞), (connected_cycleGraph_add_one (0 : Fin 4) w).coe_dist_eq_edist,
    edist_cycleGraph_four]
  fin_cases w <;> decide

private lemma cycleFour_neighborSphereCount (w : Fin 4) (j : ℕ) :
    (cycleGraph 4).neighborSphereCount 0 w j =
      (Finset.univ.filter fun x : Fin 4 ↦ (cycleGraph 4).Adj w x ∧
        (if 0 = x then 0 else if (cycleGraph 4).Adj 0 x then 1 else 2) = j).card := by
  rw [neighborSphereCount_eq_card_neighborSphereFinset]
  have hset : (cycleGraph 4).neighborSphereFinset 0 w j =
      Finset.univ.filter fun x : Fin 4 ↦ (cycleGraph 4).Adj w x ∧
        (if 0 = x then 0 else if (cycleGraph 4).Adj 0 x then 1 else 2) = j := by
    ext x
    rw [connected_cycleGraph_add_one.mem_neighborSphereFinset_iff, Finset.mem_filter,
      eq_true (Finset.mem_univ x), true_and, cycleFour_dist_zero]
  rw [hset]

private lemma cycleFour_neighborSphereCount_shift (u v : Fin 4) (j : ℕ) :
    (cycleGraph 4).neighborSphereCount u v j =
      (cycleGraph 4).neighborSphereCount 0 (v - u) j := by
  have hcnt := ((cycleFourRot (-u)).neighborSphereCount_eq u v j).symm
  rwa [cycleFourRot_apply, cycleFourRot_apply, add_neg_cancel, ← sub_eq_add_neg] at hcnt

private lemma cycleFour_dist_shift (u v : Fin 4) :
    (cycleGraph 4).dist u v = (cycleGraph 4).dist 0 (v - u) := by
  have hd := ((cycleFourRot (-u)).dist_eq u v).symm
  rwa [cycleFourRot_apply, cycleFourRot_apply, add_neg_cancel, ← sub_eq_add_neg] at hd

/-- Positive `[Nontrivial]` witness: `cycleGraph 4` is distance-regular of valency `2`,
diameter `2`, and intersection array `(2, 1; 1, 2)`. -/
theorem isDistanceRegular_cycleGraph_four :
    IsDistanceRegular (cycleGraph 4) 2 2 cycleFourArray := by
  refine ⟨connected_cycleGraph_add_one, fun v ↦ ?_, diam_cycleGraph_four, ?_, ?_⟩
  · rw [ncard_neighborSet]; exact cycleGraph_degree_three_le (n := 1)
  · intro u v i huv
    rw [cycleFour_dist_shift, cycleFour_dist_zero] at huv
    rw [cycleFour_neighborSphereCount_shift, cycleFour_neighborSphereCount]
    generalize v - u = w at huv ⊢
    fin_cases i <;> fin_cases w <;> revert huv <;> decide
  · intro u v i huv
    rw [cycleFour_dist_shift, cycleFour_dist_zero] at huv
    rw [cycleFour_neighborSphereCount_shift, cycleFour_neighborSphereCount]
    generalize v - u = w at huv ⊢
    fin_cases i <;> fin_cases w <;> revert huv <;> decide

/-- In `(cycleGraph 4).distGraph 2`, `0` and `1` lie in different connected components
(opposite pairs `{0, 2}` and `{1, 3}`), so `(cycleGraph 4).distGraph 2` is not connected. -/
theorem not_connected_distGraph_two_cycleGraph_four :
    ¬ ((cycleGraph 4).distGraph 2).Connected := by
  intro hconn; obtain ⟨w⟩ := hconn (0 : Fin 4) (1 : Fin 4)
  have hparity : ∀ {x y : Fin 4}, ((cycleGraph 4).distGraph 2).Walk x y →
      x.val % 2 = y.val % 2 := by
    intro x y p
    induction p with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      have hab : a.val % 2 = b.val % 2 := by
        rw [distGraph_adj, edist_cycleGraph_four] at hadj
        fin_cases a <;> fin_cases b <;> revert hadj <;> decide
      exact hab.trans ih
  have h01 := hparity w; revert h01; decide

/-- Positive `[Nontrivial]` witness: `cycleGraph 4` is imprimitive, witnessing both
distance-regularity/distance-transitivity and failure of primitivity at `i = 2`. -/
theorem isImprimitive_cycleGraph_four : IsImprimitive (cycleGraph 4) := by
  refine ⟨connected_cycleGraph_add_one, 2, by decide, ?_,
    not_connected_distGraph_two_cycleGraph_four⟩
  rw [ediam_cycleGraph_four]; rfl

/-- Negative `[Nontrivial]` witness: `pathGraph 3` is not distance-regular for any parameters
(since $\deg(0) = 1 \ne 2 = \deg(1)$). -/
theorem not_isDistanceRegular_pathGraph_three (k ρ : ℕ) (arr : IntersectionArray ρ) :
    ¬ IsDistanceRegular (pathGraph 3) k ρ arr := by
  intro h
  have h0 := h.isRegularOfDegree 0; have h1 := h.isRegularOfDegree 1
  have hd0 : (pathGraph 3).degree 0 = 1 := by decide
  have hd1 : (pathGraph 3).degree 1 = 2 := by decide
  omega

/-- Negative `[Nontrivial]` witness: `pathGraph 3` is not distance-transitive. -/
theorem not_isDistanceTransitive_pathGraph_three : ¬ IsDistanceTransitive (pathGraph 3) := by
  intro h; obtain ⟨k, arr, hdr⟩ := h.exists_isDistanceRegular
  exact not_isDistanceRegular_pathGraph_three k (pathGraph 3).diam arr hdr

/-- Negative `[Nontrivial]` witness: `⊥` on any `[Fintype V] [Nontrivial V]` is not
distance-regular (not connected). -/
theorem not_isDistanceRegular_bot {V : Type*} [Fintype V] [Nontrivial V] (k ρ : ℕ)
    (arr : IntersectionArray ρ) : ¬ IsDistanceRegular (⊥ : SimpleGraph V) k ρ arr :=
  fun h ↦ not_connected_bot h.connected

/-- Negative `[Nontrivial]` witness: `⊥` on any `[Nontrivial V]` is not distance-transitive
(not connected). -/
theorem not_isDistanceTransitive_bot {V : Type*} [Nontrivial V] :
    ¬ IsDistanceTransitive (⊥ : SimpleGraph V) :=
  fun h ↦ not_connected_bot h.connected

/-- Concrete `[Nontrivial]` witness on `Fin 3`: `⊥ : SimpleGraph (Fin 3)` is not
distance-regular. -/
theorem not_isDistanceRegular_bot_fin_three (k ρ : ℕ) (arr : IntersectionArray ρ) :
    ¬ IsDistanceRegular (⊥ : SimpleGraph (Fin 3)) k ρ arr :=
  not_isDistanceRegular_bot k ρ arr

/-- Concrete `[Nontrivial]` witness on `Fin 3`: `⊥ : SimpleGraph (Fin 3)` is not
distance-transitive. -/
theorem not_isDistanceTransitive_bot_fin_three :
    ¬ IsDistanceTransitive (⊥ : SimpleGraph (Fin 3)) :=
  not_isDistanceTransitive_bot

end Witnesses

/-! ### 6. Distance Matrices and Bose–Mesner $Q$-Polynomiality -/

section BoseMesner

variable {V : Type*}

/-- The distance-$i$ adjacency matrix $A_i \in \mathbb{R}^{V \times V}$ of a simple graph `G`:
entry `(u, v)` is `1` when `G.edist u v = (i : ℕ∞)` and `0` otherwise. -/
noncomputable def distMatrix (G : SimpleGraph V) (i : ℕ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ by
    classical
    exact if G.edist u v = (i : ℕ∞) then 1 else 0

/-- Definitional expansion of `SimpleGraph.distMatrix`. -/
theorem distMatrix_def (G : SimpleGraph V) (i : ℕ) :
    G.distMatrix i =
      Matrix.of (fun u v ↦ by classical exact if G.edist u v = (i : ℕ∞) then 1 else 0) :=
  rfl

/-- Entry evaluation of `SimpleGraph.distMatrix`. -/
theorem distMatrix_apply (G : SimpleGraph V) (i : ℕ) (u v : V) :
    G.distMatrix i u v = by classical exact if G.edist u v = (i : ℕ∞) then 1 else 0 := rfl

/-- Entry `(u, v)` of `G.distMatrix i` equals `1` when `G.edist u v = i`. -/
@[simp] theorem distMatrix_apply_of_edist_eq {G : SimpleGraph V} {i : ℕ} {u v : V}
    (h : G.edist u v = (i : ℕ∞)) : G.distMatrix i u v = 1 := by
  classical
  simp [distMatrix_apply, h]

/-- Entry `(u, v)` of `G.distMatrix i` equals `0` when `G.edist u v ≠ i`. -/
@[simp] theorem distMatrix_apply_of_edist_ne {G : SimpleGraph V} {i : ℕ} {u v : V}
    (h : G.edist u v ≠ (i : ℕ∞)) : G.distMatrix i u v = 0 := by
  classical
  simp [distMatrix_apply, h]

/-- Every distance matrix `G.distMatrix i` is symmetric. -/
@[simp] theorem distMatrix_transpose (G : SimpleGraph V) (i : ℕ) :
    (G.distMatrix i).transpose = G.distMatrix i := by
  classical
  ext u v
  simp [Matrix.transpose_apply, distMatrix_apply, edist_comm]

/-- The distance-`0` matrix `G.distMatrix 0` is the identity matrix. -/
@[simp] theorem distMatrix_zero [DecidableEq V] (G : SimpleGraph V) :
    G.distMatrix 0 = (1 : Matrix V V ℝ) := by
  classical
  ext u v
  simp only [distMatrix_apply, Matrix.one_apply, Nat.cast_zero, edist_eq_zero_iff]

private lemma matrix_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Matrix V V ℝ) (u v : V) :
    (∑ i ∈ s, f i) u v = ∑ i ∈ s, f i u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Matrix.add_apply, ih, Finset.sum_insert ha]

/-- In a finite connected graph of diameter `ρ`, the distance matrices `A_0, ..., A_ρ` sum to the
all-ones matrix `J`. -/
theorem Connected.sum_distMatrix [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {ρ : ℕ}
    (hdiam : G.diam = ρ) :
    ∑ i : Fin (ρ + 1), G.distMatrix i.val = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  classical
  ext u v
  rw [matrix_sum_apply, Matrix.of_apply]
  have hed_le : G.edist u v ≤ (ρ : ℕ∞) := by
    have h1 : G.edist u v ≤ G.ediam := edist_le_ediam
    rw [← hconn.coe_diam_eq_ediam, hdiam] at h1
    exact h1
  have hed : G.edist u v = (G.dist u v : ℕ∞) := (hconn u v).coe_dist_eq_edist.symm
  have hle : G.dist u v ≤ ρ := by
    rw [hed] at hed_le
    exact_mod_cast hed_le
  rw [Finset.sum_eq_single ⟨G.dist u v, Nat.lt_succ_of_le hle⟩]
  · exact distMatrix_apply_of_edist_eq hed
  · intro j _ hjne
    have hne : G.edist u v ≠ (j.val : ℕ∞) := by
      rw [hed]
      intro heq
      exact hjne (Fin.ext (Nat.cast_injective heq).symm)
    exact distMatrix_apply_of_edist_ne hne
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- In a connected graph of diameter `ρ`, any linear combination `∑ i, c i • G.distMatrix i`
vanishes if and only if every coefficient `c i` is `0`. -/
theorem Connected.distMatrix_linear_eq_zero_iff {G : SimpleGraph V}
    (hconn : G.Connected) {ρ : ℕ} (hdiam : G.diam = ρ) (c : Fin (ρ + 1) → ℝ) :
    (∑ i : Fin (ρ + 1), c i • G.distMatrix i.val) = 0 ↔ ∀ i, c i = 0 := by
  classical
  constructor
  · intro hsum i
    obtain ⟨u, v, huv⟩ := hconn.exists_dist_eq_of_le_diam (l := i.val) (by rw [hdiam]; omega)
    have hed : G.edist u v = (i.val : ℕ∞) := by
      rw [← (hconn u v).coe_dist_eq_edist, huv]
    have h0 : (∑ j : Fin (ρ + 1), (c j • G.distMatrix j.val) u v) = 0 := by
      rw [← matrix_sum_apply, hsum, Matrix.zero_apply]
    rw [Finset.sum_eq_single i] at h0
    · simp only [Matrix.smul_apply, smul_eq_mul, distMatrix_apply_of_edist_eq hed, mul_one] at h0
      exact h0
    · intro j _ hji
      have hne : G.edist u v ≠ (j.val : ℕ∞) := by
        rw [hed]; intro heq; exact hji (Fin.ext (Nat.cast_injective heq).symm)
      simp [Matrix.smul_apply, distMatrix_apply_of_edist_ne hne]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  · intro hc
    simp [hc]

/-- Entry `(u, v)` of `G.distMatrix i * G.distMatrix j` counts vertices `w` at distance `i` from `u`
and distance `j` from `v`. -/
theorem distMatrix_mul_apply [Fintype V] (G : SimpleGraph V) (i j : ℕ) (u v : V) :
    (G.distMatrix i * G.distMatrix j) u v =
      ((Finset.univ.filter fun w : V ↦
          G.edist u w = (i : ℕ∞) ∧ G.edist w v = (j : ℕ∞)).card : ℝ) := by
  classical
  rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [distMatrix_apply]
  by_cases h1 : G.edist u w = (i : ℕ∞) <;> by_cases h2 : G.edist w v = (j : ℕ∞) <;>
    simp [h1, h2]

/-- Entry `(u, v)` of `G.distMatrix 1 * G.distMatrix j` equals the neighbor-sphere count
`G.neighborSphereCount v u j` (cast to `ℝ`). -/
theorem distMatrix_one_mul_apply [Fintype V] (G : SimpleGraph V) (j : ℕ) (u v : V) :
    (G.distMatrix 1 * G.distMatrix j) u v = (G.neighborSphereCount v u j : ℝ) := by
  classical
  rw [distMatrix_mul_apply, neighborSphereCount_eq_card_neighborSphereFinset]
  congr 1
  refine congrArg Finset.card ?_
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborSphereFinset,
    Nat.cast_one, edist_eq_one_iff_adj, edist_comm]

end BoseMesner

end SimpleGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section QPolynomialOrdering

variable {V : Type*}

/-- Bose–Mesner $Q$-polynomial ordering condition on primitive idempotents `E` and dual eigenmatrix
`Q` of a finite simple graph `G` of diameter `ρ`. -/
def QPolynomialOrdering [Fintype V] (G : SimpleGraph V) (ρ : ℕ)
    (E : Fin (ρ + 1) → Matrix V V ℝ) (Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ) : Prop :=
  (∀ j, E j ≠ 0) ∧
  (∀ j, (E j).transpose = E j) ∧
  (∀ j k, E j * E k = if j = k then E j else 0) ∧
  (∑ j, E j = G.distMatrix 0) ∧
  (E ⟨0, Nat.zero_lt_succ ρ⟩ =
    ((Fintype.card V : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))) ∧
  (∀ j, (Fintype.card V : ℝ) • E j =
    ∑ i : Fin (ρ + 1), Q i j • G.distMatrix i.val) ∧
  (∀ hρ : 0 < ρ, ∀ j : Fin (ρ + 1),
    ∃ q : Polynomial ℝ, q.natDegree = j.val ∧
      ∀ i : Fin (ρ + 1), Q i j = q.eval (Q i ⟨1, Nat.succ_lt_succ hρ⟩))

/-- Definitional expansion of `PaperLib.SimpleGraph.QPolynomialOrdering`. -/
theorem qPolynomialOrdering_def [Fintype V] (G : SimpleGraph V) (ρ : ℕ)
    (E : Fin (ρ + 1) → Matrix V V ℝ) (Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ) :
    QPolynomialOrdering G ρ E Q ↔
      (∀ j, E j ≠ 0) ∧
      (∀ j, (E j).transpose = E j) ∧
      (∀ j k, E j * E k = if j = k then E j else 0) ∧
      (∑ j, E j = G.distMatrix 0) ∧
      (E ⟨0, Nat.zero_lt_succ ρ⟩ =
        ((Fintype.card V : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))) ∧
      (∀ j, (Fintype.card V : ℝ) • E j =
        ∑ i : Fin (ρ + 1), Q i j • G.distMatrix i.val) ∧
      (∀ hρ : 0 < ρ, ∀ j : Fin (ρ + 1),
        ∃ q : Polynomial ℝ, q.natDegree = j.val ∧
          ∀ i : Fin (ρ + 1), Q i j = q.eval (Q i ⟨1, Nat.succ_lt_succ hρ⟩)) := Iff.rfl

end QPolynomialOrdering

end PaperLib.SimpleGraph

namespace SimpleGraph

section BoseMesner

variable {V : Type*}

/-- Genuine Bose–Mesner / dual-eigenmatrix **$Q$-polynomiality** of a finite connected simple graph
`G` of diameter `ρ`: there exist `ρ + 1` pairwise orthogonal nonzero symmetric idempotents
`E : Fin (ρ + 1) → Matrix V V ℝ` summing to `G.distMatrix 0` (the identity matrix `I`) with
`E 0 = (|V|⁻¹) • J`, expressing `|V| • E j = ∑ i, Q i j • G.distMatrix i` in the distance-matrix
basis (so `Q` is the second eigenmatrix of `G`'s Bose–Mesner algebra), such that when `0 < ρ`,
every column `Q · j` is an exact degree-`j` polynomial evaluated at the generator column `Q · 1`. -/
def IsQPolynomial [Fintype V] (G : SimpleGraph V) (ρ : ℕ) : Prop :=
  G.Connected ∧ G.diam = ρ ∧
    ∃ (E : Fin (ρ + 1) → Matrix V V ℝ) (Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ),
      PaperLib.SimpleGraph.QPolynomialOrdering G ρ E Q

/-- Definitional expansion of `SimpleGraph.IsQPolynomial`. -/
theorem isQPolynomial_def [Fintype V] (G : SimpleGraph V) (ρ : ℕ) :
    G.IsQPolynomial ρ ↔
      G.Connected ∧ G.diam = ρ ∧
        ∃ (E : Fin (ρ + 1) → Matrix V V ℝ) (Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ),
          (∀ j, E j ≠ 0) ∧
          (∀ j, (E j).transpose = E j) ∧
          (∀ j k, E j * E k = if j = k then E j else 0) ∧
          (∑ j, E j = G.distMatrix 0) ∧
          (E ⟨0, Nat.zero_lt_succ ρ⟩ =
            ((Fintype.card V : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))) ∧
          (∀ j, (Fintype.card V : ℝ) • E j =
            ∑ i : Fin (ρ + 1), Q i j • G.distMatrix i.val) ∧
          (∀ hρ : 0 < ρ, ∀ j : Fin (ρ + 1),
            ∃ q : Polynomial ℝ, q.natDegree = j.val ∧
              ∀ i : Fin (ρ + 1), Q i j = q.eval (Q i ⟨1, Nat.succ_lt_succ hρ⟩)) := Iff.rfl

end BoseMesner

end SimpleGraph
