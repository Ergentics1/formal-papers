module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.GroupTheory.GTree.Axis
public import TauCeti.GroupTheory.GTree.Line
public import TauCeti.GroupTheory.LyndonLength.Basic

import TauCeti.GroupTheory.GTree.FixedPoint

/-!
# Convex Projections, Translation Axes, and Based Lyndon Length Functions

Nearest-point projections onto nonempty convex vertex sets in Serre trees, minimal displacement
sets and hyperbolic translation axes for group actions on trees (`TauCeti.GTree`), the power law,
the disjoint minimal-set translation formula, and based `TauCeti.LyndonLength` functions.

## Main declarations

* `TauCeti.SerreGraph.setDist`, `TauCeti.SerreGraph.pointSetDist`,
  `TauCeti.SerreGraph.IsTree.reducedPath`, `TauCeti.SerreGraph.Path.vertexSet`,
  `TauCeti.SerreGraph.IsTree.isConvex_vertexSet`, `TauCeti.SerreGraph.IsTree.proj`,
  `TauCeti.SerreGraph.IsTree.existsUnique_gate`, `TauCeti.SerreGraph.IsTree.proj_aut_smul`,
  `TauCeti.SerreGraph.IsTree.existsUnique_bridge_pair`.
* `TauCeti.GTree.darts_reducedPath_smul`, `TauCeti.GTree.minSet`,
  `TauCeti.GTree.isConvex_minSet`, `TauCeti.GTree.projMinSet`,
  `TauCeti.GTree.dist_smul_eq_translationLength_add_two_mul`,
  `TauCeti.GTree.projMinSet_mem_vertexSet_reducedPath`, `TauCeti.GTree.dist_smul_mod_two`,
  `TauCeti.GTree.mem_minSet_iff_isReduced_comp`.
* `TauCeti.GTree.IsHyperbolic.axisEquiv`,
  `TauCeti.GTree.IsHyperbolic.minSet_subset_of_invariant_convex`,
  `TauCeti.GTree.IsHyperbolic.eq_minSet_of_isometric_int`,
  `TauCeti.GTree.IsHyperbolic.minSet_zpow`.
* `TauCeti.GTree.isHyperbolic_mul_of_disjoint_minSet`,
  `TauCeti.GTree.translationLength_mul_of_disjoint_minSet`,
  `TauCeti.GTree.bridge_subset_minSet_mul_of_disjoint_minSet`,
  `TauCeti.GTree.basedLyndonLength`, `TauCeti.GTree.basedLyndonLength_doubled_gromovProduct`,
  `TauCeti.GTree.isFree_basedLyndonLength_iff_isHyperbolic`.
-/

public section
open scoped Pointwise
universe u v w

namespace TauCeti.SerreGraph
section SetDist
variable (Γ : SerreGraph.{u, v})
/-- Set-to-set path distance `inf {d(a, b) | a ∈ A, b ∈ B}` between vertex sets `A, B ⊆ Γ.V`. -/
noncomputable def setDist (A B : Set Γ.V) : ℕ := sInf {n : ℕ | ∃ a ∈ A, ∃ b ∈ B, Γ.dist a b = n}

/-- Point-to-set path distance `d(x, C) = d({x}, C)` from a vertex `x` to `C ⊆ Γ.V`. -/
noncomputable def pointSetDist (x : Γ.V) (C : Set Γ.V) : ℕ := Γ.setDist {x} C

/-- Definitional unfolding of `TauCeti.SerreGraph.setDist`. -/
theorem setDist_def (A B : Set Γ.V) :
    Γ.setDist A B = sInf {n : ℕ | ∃ a ∈ A, ∃ b ∈ B, Γ.dist a b = n} := (rfl)

/-- Definitional unfolding of `TauCeti.SerreGraph.pointSetDist`. -/
theorem pointSetDist_def (x : Γ.V) (C : Set Γ.V) : Γ.pointSetDist x C = Γ.setDist {x} C := (rfl)

/-- Expresses `Γ.pointSetDist x C` as the infimum of `{Γ.dist x y | y ∈ C}`. -/
theorem pointSetDist_eq_sInf (x : Γ.V) (C : Set Γ.V) :
    Γ.pointSetDist x C = sInf {n : ℕ | ∃ y ∈ C, Γ.dist x y = n} := by
  simp [pointSetDist_def, setDist_def]

/-- Symmetry of set-to-set distance: `Γ.setDist A B = Γ.setDist B A`. -/
theorem setDist_comm (A B : Set Γ.V) : Γ.setDist A B = Γ.setDist B A := by
  rw [setDist_def, setDist_def]; congr 1; ext n; exact
    ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, (Γ.dist_comm a b).symm.trans h⟩,
      fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, (Γ.dist_comm b a).symm.trans h⟩⟩
variable {Γ} {A B : Set Γ.V} {a b : Γ.V}
/-- The set-to-set distance `Γ.setDist A B` is bounded above by `Γ.dist a b` for `a ∈ A, b ∈ B`. -/
theorem setDist_le_dist (ha : a ∈ A) (hb : b ∈ B) : Γ.setDist A B ≤ Γ.dist a b :=
  Nat.sInf_le (s := {n : ℕ | ∃ a ∈ A, ∃ b ∈ B, Γ.dist a b = n}) ⟨a, ha, b, hb, rfl⟩

/-- For nonempty vertex sets `A, B ⊆ Γ.V`, `Γ.setDist A B` is attained by some pair `a ∈ A`,
`b ∈ B`. -/
theorem exists_mem_dist_eq_setDist (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, Γ.dist a b = Γ.setDist A B :=
  Nat.sInf_mem (s := {n : ℕ | ∃ a ∈ A, ∃ b ∈ B, Γ.dist a b = n})
    ⟨_, hA.some, hA.some_mem, hB.some, hB.some_mem, rfl⟩
end SetDist

section ReducedPath
variable {Γ : SerreGraph.{u, v}} {a b c v : Γ.V}
/-- The unique reduced path `[a, b]` from `a` to `b` in a Serre tree. -/
noncomputable def IsTree.reducedPath (hT : Γ.IsTree) (a b : Γ.V) : Γ.Path a b :=
  (hT.existsUnique_isReduced a b).choose

/-- Definitional unfolding of `TauCeti.SerreGraph.IsTree.reducedPath`. -/
theorem IsTree.reducedPath_def (hT : Γ.IsTree) (a b : Γ.V) :
    hT.reducedPath a b = (hT.existsUnique_isReduced a b).choose := (rfl)

/-- The canonical geodesic `hT.reducedPath a b` is reduced. -/
@[simp] theorem IsTree.reducedPath_isReduced (hT : Γ.IsTree) (a b : Γ.V) :
    Path.IsReduced Γ (hT.reducedPath a b) := (hT.existsUnique_isReduced a b).choose_spec.1

/-- Every reduced path from `a` to `b` in a Serre tree equals `hT.reducedPath a b`. -/
theorem IsTree.eq_reducedPath_of_isReduced (hT : Γ.IsTree) {p : Γ.Path a b}
    (hp : Path.IsReduced Γ p) : p = hT.reducedPath a b :=
  (hT.existsUnique_isReduced a b).choose_spec.2 p hp

/-- The length of `hT.reducedPath a b` equals the path distance `Γ.dist a b`. -/
@[simp] theorem IsTree.length_reducedPath_eq_dist (hT : Γ.IsTree) (a b : Γ.V) :
    (hT.reducedPath a b).length = Γ.dist a b :=
  (hT.isAcyclic.dist_eq_length (hT.reducedPath_isReduced a b)).symm

/-- The reduced path from a vertex `a` to itself is `Quiver.Path.nil`. -/
@[simp] theorem IsTree.reducedPath_self (hT : Γ.IsTree) (a : Γ.V) :
    hT.reducedPath a a = Quiver.Path.nil :=
  (hT.eq_reducedPath_of_isReduced (Path.isReduced_nil Γ a)).symm

/-- Reversing `hT.reducedPath a b` gives `hT.reducedPath b a`. -/
@[simp] theorem IsTree.reducedPath_reverse (hT : Γ.IsTree) (a b : Γ.V) :
    (hT.reducedPath a b).reverse = hT.reducedPath b a :=
  hT.eq_reducedPath_of_isReduced ((Path.isReduced_reverse Γ _).mpr (hT.reducedPath_isReduced a b))

/-- The set of vertices visited by a path `p : Γ.Path a b`. -/
def Path.vertexSet (Γ : SerreGraph.{u, v}) {a b : Γ.V} (p : Γ.Path a b) : Set Γ.V :=
  {v | v = a ∨ ∃ e ∈ Path.darts Γ p, Γ.tgt e = v}

/-- Definitional unfolding of `TauCeti.SerreGraph.Path.vertexSet`. -/
theorem Path.vertexSet_def (Γ : SerreGraph.{u, v}) {a b : Γ.V} (p : Γ.Path a b) :
    Path.vertexSet Γ p = {v | v = a ∨ ∃ e ∈ Path.darts Γ p, Γ.tgt e = v} := (rfl)

/-- Membership characterization of `TauCeti.SerreGraph.Path.vertexSet`. -/
@[simp, grind =] theorem Path.mem_vertexSet_iff (p : Γ.Path a b) (v : Γ.V) :
    v ∈ Path.vertexSet Γ p ↔ v = a ∨ ∃ e ∈ Path.darts Γ p, Γ.tgt e = v := Iff.rfl

/-- The starting vertex `a` of `p : Γ.Path a b` lies in `Path.vertexSet Γ p`. -/
theorem Path.start_mem_vertexSet (p : Γ.Path a b) : a ∈ Path.vertexSet Γ p := Or.inl rfl

/-- The terminal vertex `b` of `p : Γ.Path a b` lies in `Path.vertexSet Γ p`. -/
theorem Path.end_mem_vertexSet (p : Γ.Path a b) : b ∈ Path.vertexSet Γ p := by
  cases p with | nil => exact Or.inl rfl | cons _ e => exact Or.inr ⟨e.1, by simp, e.2.2⟩

/-- The target vertex of every dart along `p` lies in `Path.vertexSet Γ p`. -/
theorem Path.tgt_mem_vertexSet (p : Γ.Path a b) {e : Γ.E} (he : e ∈ Path.darts Γ p) :
    Γ.tgt e ∈ Path.vertexSet Γ p := Or.inr ⟨e, he, rfl⟩

/-- The source vertex of every dart along `p` lies in `Path.vertexSet Γ p`. -/
theorem Path.src_mem_vertexSet (p : Γ.Path a b) {e : Γ.E} (he : e ∈ Path.darts Γ p) :
    Γ.src e ∈ Path.vertexSet Γ p := by
  obtain ⟨q, _, rfl⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ p he
  cases q with | nil => exact Or.inl rfl | cons _ f => exact Or.inr ⟨f.1, by simp, f.2.2⟩

/-- The vertex set of a concatenated path `p.comp q` is the union of the vertex sets of `p` and
`q`. -/
theorem Path.vertexSet_comp (p : Γ.Path a b) (q : Γ.Path b c) :
    Path.vertexSet Γ (p.comp q) = Path.vertexSet Γ p ∪ Path.vertexSet Γ q := by
  ext v; simp only [Path.mem_vertexSet_iff, Path.darts_comp, List.mem_append, Set.mem_union]
  refine ⟨fun h ↦ h.elim (fun h ↦ Or.inl (Or.inl h)) fun ⟨e, he, ht⟩ ↦
    he.elim (fun h ↦ Or.inl (Or.inr ⟨e, h, ht⟩)) fun h ↦ Or.inr (Or.inr ⟨e, h, ht⟩), ?_⟩
  rintro ((rfl | ⟨e, he, rfl⟩) | (rfl | ⟨e, he, rfl⟩))
  · exact Or.inl rfl
  · exact Or.inr ⟨e, Or.inl he, rfl⟩
  · exact (Path.end_mem_vertexSet p).imp id fun ⟨e, he, h⟩ ↦ ⟨e, Or.inl he, h⟩
  · exact Or.inr ⟨e, Or.inr he, rfl⟩

/-- Reversing a path preserves its vertex set. -/
@[simp] theorem Path.vertexSet_reverse (p : Γ.Path a b) :
    Path.vertexSet Γ p.reverse = Path.vertexSet Γ p := by
  have sub : ∀ {x y : Γ.V} (q : Γ.Path x y), Path.vertexSet Γ q.reverse ⊆ Path.vertexSet Γ q := by
    rintro x y q v (rfl | ⟨e, he, rfl⟩)
    · exact Path.end_mem_vertexSet q
    · rw [Path.darts_reverse, List.mem_map] at he; obtain ⟨f, hf, rfl⟩ := he
      exact Γ.tgt_rev f ▸ Path.src_mem_vertexSet q (List.mem_reverse.mp hf)
  exact (sub p).antisymm (by simpa only [Quiver.Path.reverse_reverse] using sub p.reverse)
namespace Path
/-- Finite subtype instance for the vertex set of a path. -/
instance instFiniteVertexSet (p : Γ.Path a b) : Finite ↥(Path.vertexSet Γ p) := by
  have h : Path.vertexSet Γ p = {x | x ∈ a :: (Path.darts Γ p).map Γ.tgt} := by ext v; simp
  exact h ▸ (List.finite_toSet _).to_subtype
end Path
private theorem Path.exists_split_of_mem_vertexSet (p : Γ.Path a b) (hv : v ∈ Path.vertexSet Γ p) :
    ∃ (q : Γ.Path a v) (r : Γ.Path v b), p = q.comp r := by
  rcases hv with rfl | ⟨e, he, rfl⟩
  · exact ⟨.nil, p, (Quiver.Path.nil_comp p).symm⟩
  · obtain ⟨q, r, rfl⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ p he
    exact ⟨q.cons (Γ.dart e), r, rfl⟩

/-- In a Serre tree, the vertex set of `[a, b]` is convex. -/
theorem IsTree.isConvex_vertexSet (hT : Γ.IsTree) (a b : Γ.V) :
    Γ.IsConvex (Path.vertexSet Γ (hT.reducedPath a b)) :=
  isConvex_iff.mpr fun x hx y hy r hr e he ↦ by
    obtain ⟨p₁, _, hs₁⟩ := Path.exists_split_of_mem_vertexSet (hT.reducedPath a b) hx
    obtain ⟨p₂, _, hs₂⟩ := Path.exists_split_of_mem_vertexSet (hT.reducedPath a b) hy
    have hsub := Path.darts_reduce_sublist Γ (p₁.reverse.comp p₂)
    rw [hT.isAcyclic.eq_of_isReduced (Path.isReduced_reduce Γ _) hr] at hsub
    have he' := hsub.subset he; rw [Path.darts_comp, List.mem_append] at he'
    exact he'.elim (fun h ↦ by
      rw [hs₁, Path.vertexSet_comp, ← Path.vertexSet_reverse p₁]
      exact Or.inl (Path.src_mem_vertexSet p₁.reverse h)) fun h ↦ by
      rw [hs₂, Path.vertexSet_comp]; exact Or.inl (Path.src_mem_vertexSet p₂ h)
end ReducedPath

section ConvexProjection
variable {Γ : SerreGraph.{u, v}} {C C₁ C₂ : Set Γ.V}
private theorem IsTree.exists_gate (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty)
    (x : Γ.V) : ∃ p ∈ C, (∀ e ∈ Path.darts Γ (hT.reducedPath x p), Γ.src e ∉ C) ∧
      ∀ y ∈ C, (hT.reducedPath x p).comp (hT.reducedPath p y) = hT.reducedPath x y := by
  obtain ⟨a, ha, p, hp, q, hq, hqC⟩ :=
    (Γ.connected_iff.mp hT.connected).2.exists_isReduced_path (Set.singleton_nonempty x) hne
  obtain rfl : a = x := Set.mem_singleton_iff.mp ha
  obtain rfl : q = hT.reducedPath a p := hT.eq_reducedPath_of_isReduced hq
  exact ⟨p, hp, fun e he ↦ (hqC e he).2, fun y hy ↦ hT.eq_reducedPath_of_isReduced
    (hC.isReduced_comp hp hy (hT.reducedPath_isReduced a p)
      (fun e he ↦ (hqC e (List.mem_of_mem_getLast? he)).2) (hT.reducedPath_isReduced p y))⟩

/-- Nearest-point projection `π_C(x)` onto a nonempty convex vertex subset `C ⊆ Γ.V`. -/
noncomputable def IsTree.proj (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty) (x : Γ.V) :
    Γ.V := (hT.exists_gate hC hne x).choose

/-- The nearest-point projection `hT.proj hC hne x` belongs to `C`. -/
theorem IsTree.proj_mem (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty) (x : Γ.V) :
    hT.proj hC hne x ∈ C := (hT.exists_gate hC hne x).choose_spec.1

/-- Every dart along the reduced path from `x` to `hT.proj hC hne x` has source outside `C`. -/
theorem IsTree.src_notMem_of_mem_darts_reducedPath_proj (hT : Γ.IsTree) (hC : Γ.IsConvex C)
    (hne : C.Nonempty) (x : Γ.V) {e : Γ.E}
    (he : e ∈ Path.darts Γ (hT.reducedPath x (hT.proj hC hne x))) : Γ.src e ∉ C :=
  (hT.exists_gate hC hne x).choose_spec.2.1 e he

/-- For any `y ∈ C`, the reduced path from `x` to `y` factors through `hT.proj hC hne x`. -/
theorem IsTree.reducedPath_proj_comp (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty)
    (x : Γ.V) {y : Γ.V} (hy : y ∈ C) :
    (hT.reducedPath x (hT.proj hC hne x)).comp (hT.reducedPath (hT.proj hC hne x) y) =
      hT.reducedPath x y := (hT.exists_gate hC hne x).choose_spec.2.2 y hy

/-- Gate distance identity `d(x, y) = d(x, π_C(x)) + d(π_C(x), y)` for `y ∈ C`. -/
theorem IsTree.dist_eq_add_dist_proj (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty)
    (x y : Γ.V) (hy : y ∈ C) :
    Γ.dist x y = Γ.dist x (hT.proj hC hne x) + Γ.dist (hT.proj hC hne x) y := by
  simpa only [Quiver.Path.length_comp, hT.length_reducedPath_eq_dist] using
    congrArg Quiver.Path.length (hT.reducedPath_proj_comp hC hne x hy).symm

/-- The distance from `x` to `hT.proj hC hne x` equals `Γ.pointSetDist x C`. -/
theorem IsTree.dist_proj_eq_pointSetDist (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty)
    (x : Γ.V) : Γ.dist x (hT.proj hC hne x) = Γ.pointSetDist x C := by
  rw [pointSetDist_def]
  refine (Γ.setDist_le_dist (Set.mem_singleton x) (hT.proj_mem hC hne x)).antisymm' ?_
  obtain ⟨a, ha, y, hy, hd⟩ := Γ.exists_mem_dist_eq_setDist (Set.singleton_nonempty x) hne
  obtain rfl := Set.mem_singleton_iff.mp ha; rw [← hd, hT.dist_eq_add_dist_proj hC hne a y hy]
  exact Nat.le_add_right _ _

/-- Nearest-point characterization of `hT.proj hC hne x` among vertices of `C`. -/
theorem IsTree.eq_proj_iff_dist_le (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty)
    {x p : Γ.V} : p = hT.proj hC hne x ↔ p ∈ C ∧ ∀ y ∈ C, Γ.dist x p ≤ Γ.dist x y := by
  refine ⟨fun h ↦ h ▸ ⟨hT.proj_mem hC hne x, fun y hy ↦ ?_⟩, fun ⟨hp, hle⟩ ↦ ?_⟩
  · rw [hT.dist_eq_add_dist_proj hC hne x y hy]; exact Nat.le_add_right _ _
  · have := hle _ (hT.proj_mem hC hne x); have := hT.dist_eq_add_dist_proj hC hne x p hp
    exact ((dist_eq_zero_iff (hT.nonempty_path _ _)).mp (by omega : Γ.dist _ p = 0)).symm

/-- Gate characterization of `hT.proj hC hne x` among vertices of `C`. -/
theorem IsTree.eq_proj_iff_gate (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty)
    {x p : Γ.V} :
    p = hT.proj hC hne x ↔ p ∈ C ∧ ∀ y ∈ C, Γ.dist x y = Γ.dist x p + Γ.dist p y := by
  refine ⟨fun h ↦ h ▸ ⟨hT.proj_mem hC hne x, fun y hy ↦ hT.dist_eq_add_dist_proj hC hne x y hy⟩,
    fun ⟨hp, hg⟩ ↦ (hT.eq_proj_iff_dist_le hC hne).mpr ⟨hp, fun y hy ↦ ?_⟩⟩
  rw [hg y hy]; exact Nat.le_add_right _ _

/-- Existence and uniqueness of the nearest vertex in a nonempty convex subset `C` to `x`. -/
theorem IsTree.existsUnique_dist_eq_pointSetDist (hT : Γ.IsTree) (hC : Γ.IsConvex C)
    (hne : C.Nonempty) (x : Γ.V) : ∃! p : Γ.V, p ∈ C ∧ Γ.dist x p = Γ.pointSetDist x C :=
  ⟨hT.proj hC hne x, ⟨hT.proj_mem hC hne x, hT.dist_proj_eq_pointSetDist hC hne x⟩,
    fun _ ⟨hp, hdp⟩ ↦ (hT.eq_proj_iff_dist_le hC hne).mpr
      ⟨hp, fun _ hy ↦ hdp.le.trans (Γ.setDist_le_dist (Set.mem_singleton x) hy)⟩⟩

/-- Existence and uniqueness of the gate of `x` in a nonempty convex subset `C`. -/
theorem IsTree.existsUnique_gate (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty) (x : Γ.V) :
    ∃! p : Γ.V, p ∈ C ∧ ∀ y ∈ C, Γ.dist x y = Γ.dist x p + Γ.dist p y :=
  ⟨hT.proj hC hne x, ⟨hT.proj_mem hC hne x, fun y hy ↦ hT.dist_eq_add_dist_proj hC hne x y hy⟩,
    fun _ hp ↦ (hT.eq_proj_iff_gate hC hne).mpr hp⟩

/-- The projection `hT.proj hC hne x` equals `x` if and only if `x ∈ C`. -/
@[simp] theorem IsTree.proj_eq_self_iff (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty)
    {x : Γ.V} : hT.proj hC hne x = x ↔ x ∈ C :=
  ⟨fun h ↦ h ▸ hT.proj_mem hC hne x,
    fun hx ↦ ((hT.eq_proj_iff_dist_le hC hne).mpr ⟨hx, fun _ _ ↦ by simp⟩).symm⟩

/-- The projection `hT.proj hC hne` fixes every vertex `x ∈ C`. -/
@[simp] theorem IsTree.proj_of_mem (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty)
    {x : Γ.V} (hx : x ∈ C) : hT.proj hC hne x = x := (hT.proj_eq_self_iff hC hne).mpr hx

/-- Idempotence of nearest-point projection onto a nonempty convex subset. -/
@[simp] theorem IsTree.proj_idem (hT : Γ.IsTree) (hC : Γ.IsConvex C) (hne : C.Nonempty) (x : Γ.V) :
    hT.proj hC hne (hT.proj hC hne x) = hT.proj hC hne x :=
  hT.proj_of_mem hC hne (hT.proj_mem hC hne x)

private theorem IsTree.reducedPath_comp_of_mem_vertexSet (hT : Γ.IsTree) {a b v : Γ.V}
    (hv : v ∈ Path.vertexSet Γ (hT.reducedPath a b)) :
    (hT.reducedPath a v).comp (hT.reducedPath v b) = hT.reducedPath a b := by
  obtain ⟨q, r, hqr⟩ := Path.exists_split_of_mem_vertexSet (hT.reducedPath a b) hv
  have hred := hqr ▸ hT.reducedPath_isReduced a b
  exact (hT.eq_reducedPath_of_isReduced (hred.of_comp_left Γ)) ▸
    (hT.eq_reducedPath_of_isReduced (hred.of_comp_right Γ)) ▸ hqr.symm

private theorem IsTree.mem_vertexSet_reducedPath_iff_dist (hT : Γ.IsTree) {a b v : Γ.V} :
    v ∈ Path.vertexSet Γ (hT.reducedPath a b) ↔ Γ.dist a b = Γ.dist a v + Γ.dist v b := by
  refine ⟨fun hv ↦ ?_, fun hd ↦ ?_⟩
  · simpa only [Quiver.Path.length_comp, hT.length_reducedPath_eq_dist] using
      congrArg Quiver.Path.length (hT.reducedPath_comp_of_mem_vertexSet hv).symm
  · have hC := hT.isConvex_vertexSet a b
    have hne : (Path.vertexSet Γ (hT.reducedPath a b)).Nonempty := ⟨a, Path.start_mem_vertexSet _⟩
    have hpa := hT.dist_eq_add_dist_proj hC hne v a (Path.start_mem_vertexSet _)
    have hpb := hT.dist_eq_add_dist_proj hC hne v b (Path.end_mem_vertexSet _)
    have := dist_triangle (hT.nonempty_path a (hT.proj hC hne v)) (hT.nonempty_path _ b)
    rw [dist_comm v a, dist_comm (hT.proj hC hne v) a] at hpa
    have hvp : v = hT.proj hC hne v := (dist_eq_zero_iff (hT.nonempty_path _ _)).mp (by omega)
    exact hvp.symm ▸ hT.proj_mem hC hne v

private theorem IsTree.dist_between_of_mem_vertexSet (hT : Γ.IsTree) {a b u v : Γ.V}
    (hu : u ∈ Path.vertexSet Γ (hT.reducedPath a b))
    (hv : v ∈ Path.vertexSet Γ (hT.reducedPath a b)) :
    Γ.dist u v = ((Γ.dist a u : ℤ) - Γ.dist a v).natAbs := by
  have hu' : u ∈ Path.vertexSet Γ (hT.reducedPath a v) ∪ Path.vertexSet Γ (hT.reducedPath v b) := by
    rwa [← Path.vertexSet_comp, hT.reducedPath_comp_of_mem_vertexSet hv]
  rcases hu' with huv | hvb
  · have := hT.mem_vertexSet_reducedPath_iff_dist.mp huv; omega
  · have := hT.mem_vertexSet_reducedPath_iff_dist.mp hv
    have := hT.mem_vertexSet_reducedPath_iff_dist.mp hu
    have := hT.mem_vertexSet_reducedPath_iff_dist.mp hvb; rw [dist_comm u v]; omega

private theorem IsTree.exists_dist_eq_and_add_eq (hT : Γ.IsTree) (a b : Γ.V) {k : ℕ}
    (hk : k ≤ Γ.dist a b) : ∃ v : Γ.V, Γ.dist a v = k ∧ Γ.dist a b = Γ.dist a v + Γ.dist v b := by
  have hsp : ∀ {x y : Γ.V} (p : Γ.Path x y), ∀ n ≤ p.length,
      ∃ (v : Γ.V) (q : Γ.Path x v) (r : Γ.Path v y), p = q.comp r ∧ q.length = n := by
    intro x y p; induction p with
    | nil => intro n hn; obtain rfl := Nat.eq_zero_of_le_zero hn; exact ⟨x, .nil, .nil, rfl, rfl⟩
    | @cons c d p e ih =>
      intro n hn; rw [Quiver.Path.length_cons] at hn
      if hle : n ≤ p.length then
        obtain ⟨v, q, r, rfl, hq⟩ := ih n hle
        exact ⟨v, q, r.cons e, (Quiver.Path.comp_cons q r e).symm, hq⟩
      else obtain rfl : n = p.length + 1 := by omega
           exact ⟨d, p.cons e, .nil, rfl, rfl⟩
  rw [← hT.length_reducedPath_eq_dist] at hk
  obtain ⟨v, q, r, hqr, hq⟩ := hsp (hT.reducedPath a b) k hk
  have hred := hqr ▸ hT.reducedPath_isReduced a b
  have h1 := hT.isAcyclic.dist_eq_length (hred.of_comp_left Γ)
  have h2 := hT.isAcyclic.dist_eq_length (hred.of_comp_right Γ)
  have hl := congrArg Quiver.Path.length hqr
  rw [Quiver.Path.length_comp, hT.length_reducedPath_eq_dist] at hl
  exact ⟨v, h1.trans hq, by omega⟩

/-- Graph automorphisms preserve convexity of vertex subsets. -/
theorem Aut.isConvex_smul (φ : Γ.Aut) (hC : Γ.IsConvex C) : Γ.IsConvex (φ • C) :=
  isConvex_iff.mpr fun a ha b hb p hp e he ↦ by
    rcases Set.mem_smul_set.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases Set.mem_smul_set.mp hb with ⟨b₀, hb₀, rfl⟩
    let q : Γ.Path a₀ b₀ := (φ⁻¹.smulPath p).cast (inv_smul_smul φ a₀) (inv_smul_smul φ b₀)
    have hq : Path.IsReduced Γ q :=
      (Path.isReduced_cast Γ _ _ _).mpr ((Aut.isReduced_smulPath φ⁻¹ p).mpr hp)
    have heq : φ⁻¹ • e ∈ Path.darts Γ q := by
      rw [Path.darts_cast, Aut.darts_smulPath]; exact List.mem_map_of_mem he
    refine Set.mem_smul_set.mpr ⟨Γ.src (φ⁻¹ • e), isConvex_iff.mp hC a₀ ha₀ b₀ hb₀ q hq _ heq, ?_⟩
    rw [Aut.src_smul, smul_inv_smul]

/-- Equivariance of nearest-point projection onto a convex subset under graph automorphisms. -/
theorem IsTree.proj_aut_smul (hT : Γ.IsTree) (φ : Γ.Aut) (hC : Γ.IsConvex C) (hne : C.Nonempty)
    (x : Γ.V) : hT.proj (φ.isConvex_smul hC) hne.smul_set (φ • x) = φ • hT.proj hC hne x := by
  symm; refine (hT.eq_proj_iff_gate (φ.isConvex_smul hC) hne.smul_set).mpr
    ⟨Set.mem_smul_set.mpr ⟨_, hT.proj_mem hC hne x, rfl⟩, fun y' hy' ↦ ?_⟩
  rcases Set.mem_smul_set.mp hy' with ⟨y, hy, rfl⟩
  simp only [Aut.dist_smul]; exact hT.dist_eq_add_dist_proj hC hne x y hy

/-- Nearest-point projection onto a `φ`-invariant convex subset commutes with `φ`. -/
theorem IsTree.proj_aut_smul_of_invariant (hT : Γ.IsTree) (φ : Γ.Aut) (hC : Γ.IsConvex C)
    (hne : C.Nonempty) (hinv : φ • C = C) (x : Γ.V) :
    hT.proj hC hne (φ • x) = φ • hT.proj hC hne x := by
  symm; refine (hT.eq_proj_iff_gate hC hne).mpr ⟨?_, fun y hy ↦ ?_⟩
  · exact Eq.mp (congrArg (φ • hT.proj hC hne x ∈ ·) hinv)
      (Set.mem_smul_set.mpr ⟨hT.proj hC hne x, hT.proj_mem hC hne x, rfl⟩)
  · rcases Set.mem_smul_set.mp (hinv.symm ▸ hy) with ⟨y₀, hy₀, rfl⟩
    simp only [Aut.dist_smul]; exact hT.dist_eq_add_dist_proj hC hne x y₀ hy₀

private theorem IsTree.exists_disjoint_bridge (hT : Γ.IsTree) (hd : Disjoint C₁ C₂)
    (hC₁ : Γ.IsConvex C₁) (hC₂ : Γ.IsConvex C₂) (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty) :
    ∃ c₁ ∈ C₁, ∃ c₂ ∈ C₂, (∀ e ∈ Path.darts Γ (hT.reducedPath c₁ c₂), Γ.tgt e ∉ C₁ ∧ Γ.src e ∉ C₂) ∧
      ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, (hT.reducedPath x₁ c₁).comp
        ((hT.reducedPath c₁ c₂).comp (hT.reducedPath c₂ x₂)) = hT.reducedPath x₁ x₂ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, q, hq, hqC⟩ :=
    (Γ.connected_iff.mp hT.connected).2.exists_isReduced_path hne₁ hne₂
  obtain rfl : q = hT.reducedPath c₁ c₂ := hT.eq_reducedPath_of_isReduced hq
  have hd_ne : Path.darts Γ (hT.reducedPath c₁ c₂) ≠ [] :=
    fun h ↦ Set.disjoint_left.mp hd hc₁ ((Path.eq_of_darts_eq_nil _ _ h) ▸ hc₂)
  refine ⟨c₁, hc₁, c₂, hc₂, hqC, fun x₁ hx₁ x₂ hx₂ ↦ hT.eq_reducedPath_of_isReduced ?_⟩
  refine (Path.isReduced_comp_iff Γ _ _).mpr ⟨hT.reducedPath_isReduced x₁ c₁,
    hC₂.isReduced_comp hc₂ hx₂ (hT.reducedPath_isReduced c₁ c₂)
      (fun e he ↦ (hqC e (List.mem_of_mem_getLast? he)).2) (hT.reducedPath_isReduced c₂ x₂),
    fun e he f hf hfe ↦ ?_⟩
  rw [Path.darts_comp, List.head?_append_of_ne_nil _ hd_ne] at hf
  have hf_not := (hqC f (List.mem_of_mem_head? hf)).1; rw [hfe, Γ.tgt_rev] at hf_not
  exact hf_not (isConvex_iff.mp hC₁ x₁ hx₁ c₁ hc₁ _ (hT.reducedPath_isReduced x₁ c₁) e
    (List.mem_of_mem_getLast? he))

/-- The set-to-set distance between disjoint nonempty vertex sets in a tree is positive. -/
theorem IsTree.setDist_pos_of_disjoint (hT : Γ.IsTree) (hd : Disjoint C₁ C₂) (hne₁ : C₁.Nonempty)
    (hne₂ : C₂.Nonempty) : 0 < Γ.setDist C₁ C₂ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hmin⟩ := Γ.exists_mem_dist_eq_setDist hne₁ hne₂
  rw [← hmin]; refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  exact Set.disjoint_left.mp hd hc₁ (((dist_eq_zero_iff (hT.nonempty_path c₁ c₂)).mp h0) ▸ hc₂)

/-- Existence and uniqueness of the shortest bridge pair between disjoint nonempty convex
subsets. -/
theorem IsTree.existsUnique_bridge_pair (hT : Γ.IsTree) (hd : Disjoint C₁ C₂)
    (hC₁ : Γ.IsConvex C₁) (hC₂ : Γ.IsConvex C₂) (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty) :
    ∃! p : Γ.V × Γ.V, p.1 ∈ C₁ ∧ p.2 ∈ C₂ ∧ Γ.dist p.1 p.2 = Γ.setDist C₁ C₂ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, _, hdecomp⟩ := hT.exists_disjoint_bridge hd hC₁ hC₂ hne₁ hne₂
  have hdist : ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂,
      Γ.dist x₁ x₂ = Γ.dist x₁ c₁ + Γ.dist c₁ c₂ + Γ.dist c₂ x₂ := fun x₁ hx₁ x₂ hx₂ ↦ by
    simpa only [Quiver.Path.length_comp, hT.length_reducedPath_eq_dist, add_assoc] using
      congrArg Quiver.Path.length (hdecomp x₁ hx₁ x₂ hx₂).symm
  have hset : Γ.dist c₁ c₂ = Γ.setDist C₁ C₂ := by
    refine (Γ.setDist_le_dist hc₁ hc₂).antisymm' ?_
    obtain ⟨x₁, hx₁, x₂, hx₂, hmin⟩ := Γ.exists_mem_dist_eq_setDist hne₁ hne₂
    rw [← hmin, hdist x₁ hx₁ x₂ hx₂]; omega
  refine ⟨(c₁, c₂), ⟨hc₁, hc₂, hset⟩, fun ⟨x₁, x₂⟩ ⟨hx₁, hx₂, hxdist⟩ ↦ ?_⟩
  dsimp only at hx₁ hx₂ hxdist; have heq := hdist x₁ hx₁ x₂ hx₂; rw [hxdist, hset] at heq
  exact Prod.ext ((dist_eq_zero_iff (hT.nonempty_path _ _)).mp (by omega : Γ.dist x₁ c₁ = 0))
    ((dist_eq_zero_iff (hT.nonempty_path _ _)).mp (by omega : Γ.dist c₂ x₂ = 0)).symm

private theorem IsTree.bridge_pair_eq (hT : Γ.IsTree) (hd : Disjoint C₁ C₂) (hC₁ : Γ.IsConvex C₁)
    (hC₂ : Γ.IsConvex C₂) (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty) {c₁ c₂ : Γ.V} (hc₁ : c₁ ∈ C₁)
    (hc₂ : c₂ ∈ C₂) (hdist : Γ.dist c₁ c₂ = Γ.setDist C₁ C₂) :
    (∀ e ∈ Path.darts Γ (hT.reducedPath c₁ c₂), Γ.tgt e ∉ C₁ ∧ Γ.src e ∉ C₂) ∧
      ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, (hT.reducedPath x₁ c₁).comp
        ((hT.reducedPath c₁ c₂).comp (hT.reducedPath c₂ x₂)) = hT.reducedPath x₁ x₂ := by
  obtain ⟨c₁', hc₁', c₂', hc₂', hqC, hdecomp⟩ := hT.exists_disjoint_bridge hd hC₁ hC₂ hne₁ hne₂
  have hc'_dist : Γ.dist c₁' c₂' = Γ.setDist C₁ C₂ := by
    refine (Γ.setDist_le_dist hc₁' hc₂').antisymm' ?_
    have hc := congrArg Quiver.Path.length (hdecomp c₁ hc₁ c₂ hc₂)
    simp only [Quiver.Path.length_comp, hT.length_reducedPath_eq_dist] at hc; omega
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hT.existsUnique_bridge_pair hd hC₁ hC₂ hne₁ hne₂).unique
    ⟨hc₁, hc₂, hdist⟩ ⟨hc₁', hc₂', hc'_dist⟩)
  exact ⟨hqC, hdecomp⟩

/-- Every reduced path between disjoint nonempty convex subsets `C₁` and `C₂` factors through their
unique shortest bridge `[c₁, c₂]`. -/
theorem IsTree.bridge_reducedPath_comp (hT : Γ.IsTree) (hd : Disjoint C₁ C₂) (hC₁ : Γ.IsConvex C₁)
    (hC₂ : Γ.IsConvex C₂) (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty) {c₁ c₂ x₁ x₂ : Γ.V}
    (hc₁ : c₁ ∈ C₁) (hc₂ : c₂ ∈ C₂) (hdist : Γ.dist c₁ c₂ = Γ.setDist C₁ C₂)
    (hx₁ : x₁ ∈ C₁) (hx₂ : x₂ ∈ C₂) :
    (hT.reducedPath x₁ c₁).comp ((hT.reducedPath c₁ c₂).comp (hT.reducedPath c₂ x₂)) =
      hT.reducedPath x₁ x₂ := (hT.bridge_pair_eq hd hC₁ hC₂ hne₁ hne₂ hc₁ hc₂ hdist).2 x₁ hx₁ x₂ hx₂

/-- Distance decomposition across the shortest bridge `[c₁, c₂]` between disjoint nonempty convex
subsets `C₁` and `C₂`. -/
theorem IsTree.bridge_dist_eq (hT : Γ.IsTree) (hd : Disjoint C₁ C₂) (hC₁ : Γ.IsConvex C₁)
    (hC₂ : Γ.IsConvex C₂) (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty) {c₁ c₂ x₁ x₂ : Γ.V}
    (hc₁ : c₁ ∈ C₁) (hc₂ : c₂ ∈ C₂) (hdist : Γ.dist c₁ c₂ = Γ.setDist C₁ C₂)
    (hx₁ : x₁ ∈ C₁) (hx₂ : x₂ ∈ C₂) :
    Γ.dist x₁ x₂ = Γ.dist x₁ c₁ + Γ.setDist C₁ C₂ + Γ.dist c₂ x₂ := by
  simpa only [Quiver.Path.length_comp, hT.length_reducedPath_eq_dist, hdist, add_assoc] using
    congrArg Quiver.Path.length
      (hT.bridge_reducedPath_comp hd hC₁ hC₂ hne₁ hne₂ hc₁ hc₂ hdist hx₁ hx₂).symm

/-- Projecting any vertex of `C₂` onto a disjoint nonempty convex subset `C₁` yields the left
bridge endpoint `c₁`. -/
theorem IsTree.proj_left_eq_of_bridge (hT : Γ.IsTree) (hd : Disjoint C₁ C₂) (hC₁ : Γ.IsConvex C₁)
    (hC₂ : Γ.IsConvex C₂) (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty) {c₁ c₂ x₂ : Γ.V}
    (hc₁ : c₁ ∈ C₁) (hc₂ : c₂ ∈ C₂) (hdist : Γ.dist c₁ c₂ = Γ.setDist C₁ C₂) (hx₂ : x₂ ∈ C₂) :
    hT.proj hC₁ hne₁ x₂ = c₁ := by
  symm; refine (hT.eq_proj_iff_gate hC₁ hne₁).mpr ⟨hc₁, fun x₁ hx₁ ↦ ?_⟩
  have h1 := hT.bridge_dist_eq hd hC₁ hC₂ hne₁ hne₂ hc₁ hc₂ hdist hx₁ hx₂
  have h2 := hT.bridge_dist_eq hd hC₁ hC₂ hne₁ hne₂ hc₁ hc₂ hdist hc₁ hx₂
  rw [dist_self, zero_add] at h2; rw [dist_comm x₂ x₁, dist_comm x₂ c₁, dist_comm c₁ x₁]; omega

/-- Projecting any vertex of `C₁` onto a disjoint nonempty convex subset `C₂` yields the right
bridge endpoint `c₂`. -/
theorem IsTree.proj_right_eq_of_bridge (hT : Γ.IsTree) (hd : Disjoint C₁ C₂) (hC₁ : Γ.IsConvex C₁)
    (hC₂ : Γ.IsConvex C₂) (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty) {c₁ c₂ x₁ : Γ.V}
    (hc₁ : c₁ ∈ C₁) (hc₂ : c₂ ∈ C₂) (hdist : Γ.dist c₁ c₂ = Γ.setDist C₁ C₂) (hx₁ : x₁ ∈ C₁) :
    hT.proj hC₂ hne₂ x₁ = c₂ := by
  symm; refine (hT.eq_proj_iff_gate hC₂ hne₂).mpr ⟨hc₂, fun x₂ hx₂ ↦ ?_⟩
  have h1 := hT.bridge_dist_eq hd hC₁ hC₂ hne₁ hne₂ hc₁ hc₂ hdist hx₁ hx₂
  have h2 := hT.bridge_dist_eq hd hC₁ hC₂ hne₁ hne₂ hc₁ hc₂ hdist hx₁ hc₂
  rw [dist_self, add_zero] at h2; omega

private theorem IsTree.isConvex_of_isometric_int (hT : Γ.IsTree) {S : Set Γ.V} (α : ℤ → Γ.V)
    (hS : Set.range α = S) (hiso : ∀ m n : ℤ, Γ.dist (α m) (α n) = (m - n).natAbs) :
    Γ.IsConvex S :=
  isConvex_iff.mpr fun a ha b hb r hr e he ↦ by
    rw [← hS] at ha hb; rcases ha with ⟨m, rfl⟩; rcases hb with ⟨n, rfl⟩
    obtain rfl := hT.eq_reducedPath_of_isReduced hr; have hv := Path.src_mem_vertexSet _ he
    have hd := hT.mem_vertexSet_reducedPath_iff_dist.mp hv; rw [hiso m n] at hd
    let k : ℤ := if m ≤ n then m + Γ.dist (α m) (Γ.src e) else m - Γ.dist (α m) (Γ.src e)
    have hk1 : Γ.dist (α m) (α k) = Γ.dist (α m) (Γ.src e) := by
      rw [hiso]; dsimp only [k]; split_ifs <;> omega
    have hk_mem : α k ∈ Path.vertexSet Γ (hT.reducedPath (α m) (α n)) := by
      rw [hT.mem_vertexSet_reducedPath_iff_dist, hiso, hiso, hiso]
      dsimp only [k]; split_ifs <;> omega
    have := hT.dist_between_of_mem_vertexSet hv hk_mem
    rw [(dist_eq_zero_iff (hT.nonempty_path _ _)).mp (by omega : Γ.dist (Γ.src e) (α k) = 0),
      ← hS]; exact ⟨k, rfl⟩

private theorem IsTree.two_mul_dist_proj_vertexSet (hT : Γ.IsTree) (o x y : Γ.V) :
    (Γ.dist o x : ℤ) + Γ.dist o y - Γ.dist x y =
      2 * (Γ.dist o
        (hT.proj (hT.isConvex_vertexSet o x) ⟨o, Path.start_mem_vertexSet _⟩ y) : ℤ) := by
  have hC := hT.isConvex_vertexSet o x
  have hne : (Path.vertexSet Γ (hT.reducedPath o x)).Nonempty := ⟨o, Path.start_mem_vertexSet _⟩
  have hox := hT.mem_vertexSet_reducedPath_iff_dist.mp (hT.proj_mem hC hne y)
  have hoy := hT.dist_eq_add_dist_proj hC hne y o (Path.start_mem_vertexSet _)
  have hxy := hT.dist_eq_add_dist_proj hC hne y x (Path.end_mem_vertexSet _)
  rw [dist_comm y o, dist_comm (hT.proj hC hne y) o] at hoy; rw [dist_comm y x] at hxy; omega

private theorem IsTree.lyndon_ultrametric (hT : Γ.IsTree) (o x y z : Γ.V)
    (hlt : (Γ.dist o x : ℤ) + Γ.dist o z - Γ.dist x z <
      (Γ.dist o x : ℤ) + Γ.dist o y - Γ.dist x y) :
    (Γ.dist o x : ℤ) + Γ.dist o z - Γ.dist x z = (Γ.dist o y : ℤ) + Γ.dist o z - Γ.dist y z := by
  have hCx := hT.isConvex_vertexSet o x; have hCy := hT.isConvex_vertexSet o y
  have hne_x : (Path.vertexSet Γ (hT.reducedPath o x)).Nonempty := ⟨o, Path.start_mem_vertexSet _⟩
  have hne_y : (Path.vertexSet Γ (hT.reducedPath o y)).Nonempty := ⟨o, Path.start_mem_vertexSet _⟩
  generalize hp_eq : hT.proj hCx hne_x y = p; generalize hq_eq : hT.proj hCx hne_x z = q
  generalize hr_eq : hT.proj hCy hne_y z = r
  rw [hT.two_mul_dist_proj_vertexSet o x z, hT.two_mul_dist_proj_vertexSet o x y, hp_eq, hq_eq]
    at hlt
  rw [hT.two_mul_dist_proj_vertexSet o x z, hT.two_mul_dist_proj_vertexSet o y z, hq_eq, hr_eq]
  have hp_Cx : p ∈ Path.vertexSet Γ (hT.reducedPath o x) := hp_eq ▸ hT.proj_mem hCx hne_x y
  have hq_Cx : q ∈ Path.vertexSet Γ (hT.reducedPath o x) := hq_eq ▸ hT.proj_mem hCx hne_x z
  have hr_Cy : r ∈ Path.vertexSet Γ (hT.reducedPath o y) := hr_eq ▸ hT.proj_mem hCy hne_y z
  have hp_Cy : p ∈ Path.vertexSet Γ (hT.reducedPath o y) := by
    have h := hp_eq ▸ hT.dist_eq_add_dist_proj hCx hne_x y o (Path.start_mem_vertexSet _)
    rw [dist_comm y o, dist_comm p o, dist_comm y p] at h
    exact hT.mem_vertexSet_reducedPath_iff_dist.mpr (by omega)
  have hq_op : q ∈ Path.vertexSet Γ (hT.reducedPath o p) := by
    have hq_u : q ∈ Path.vertexSet Γ (hT.reducedPath o p) ∪ Path.vertexSet Γ (hT.reducedPath p x) :=
      by rwa [← Path.vertexSet_comp, hT.reducedPath_comp_of_mem_vertexSet hp_Cx]
    refine hq_u.resolve_right fun hq_px ↦ ?_
    have := hT.mem_vertexSet_reducedPath_iff_dist.mp hp_Cx
    have := hT.mem_vertexSet_reducedPath_iff_dist.mp hq_px
    have := hT.mem_vertexSet_reducedPath_iff_dist.mp hq_Cx; omega
  have hq_Cy : q ∈ Path.vertexSet Γ (hT.reducedPath o y) := by
    rw [← hT.reducedPath_comp_of_mem_vertexSet hp_Cy, Path.vertexSet_comp]; exact Or.inl hq_op
  have hr_u : r ∈ Path.vertexSet Γ (hT.reducedPath o p) ∪ Path.vertexSet Γ (hT.reducedPath p y) :=
    by rwa [← Path.vertexSet_comp, hT.reducedPath_comp_of_mem_vertexSet hp_Cy]
  rcases hr_u with hr_op | hr_py
  · have hr_Cx : r ∈ Path.vertexSet Γ (hT.reducedPath o x) := by
      rw [← hT.reducedPath_comp_of_mem_vertexSet hp_Cx, Path.vertexSet_comp]; exact Or.inl hr_op
    have := hq_eq ▸ hT.dist_eq_add_dist_proj hCx hne_x z r hr_Cx
    have := hr_eq ▸ hT.dist_eq_add_dist_proj hCy hne_y z q hq_Cy
    obtain rfl : q = r := (dist_eq_zero_iff (hT.nonempty_path q r)).mp (by omega); rfl
  · exfalso
    have hzp_r := hr_eq ▸ hT.dist_eq_add_dist_proj hCy hne_y z p hp_Cy
    have hzp_q := hq_eq ▸ hT.dist_eq_add_dist_proj hCx hne_x z p hp_Cx
    have hzq_r := hr_eq ▸ hT.dist_eq_add_dist_proj hCy hne_y z q hq_Cy
    have := hT.mem_vertexSet_reducedPath_iff_dist.mp hp_Cy
    have := hT.mem_vertexSet_reducedPath_iff_dist.mp hr_Cy
    have := hT.mem_vertexSet_reducedPath_iff_dist.mp hr_py
    have := hT.mem_vertexSet_reducedPath_iff_dist.mp hq_op
    have := dist_triangle (hT.nonempty_path o q) (hT.nonempty_path q r)
    rw [dist_comm r q] at hzq_r; rw [dist_comm r p] at hzp_r; omega
end ConvexProjection
end TauCeti.SerreGraph

namespace TauCeti.GTree
open SerreGraph _root_.MulAction
section MinSet
variable {G : Type w} [Group G] (T : GTree.{u, v} G)
/-- Minimal displacement set `Min_T(g) = {v : T.V | d(v, g • v) = ℓ(g)}` of `g : G`. -/
def minSet (g : G) : Set T.V := {v : T.V | T.dist v (g • v) = T.translationLength g}

/-- Definitional unfolding of `TauCeti.GTree.minSet`. -/
theorem minSet_def (g : G) :
    T.minSet g = {v : T.V | T.dist v (g • v) = T.translationLength g} := (rfl)
variable {T}
/-- Acting by `g : G` maps the dart list of the reduced path from `a` to `b` to the dart list of
the reduced path from `g • a` to `g • b`. -/
theorem darts_reducedPath_smul (g : G) (a b : T.V) :
    Path.darts T.toSerreGraph (T.isTree.reducedPath (g • a) (g • b)) =
      (Path.darts T.toSerreGraph (T.isTree.reducedPath a b)).map (g • ·) := by
  have hq : T.smulPath g (T.isTree.reducedPath a b) = T.isTree.reducedPath (g • a) (g • b) :=
    T.isTree.eq_reducedPath_of_isReduced
      ((T.isReduced_smulPath g _).mpr (T.isTree.reducedPath_isReduced a b))
  rw [← hq]; exact T.darts_smulPath g (T.isTree.reducedPath a b)

/-- Membership characterization of `TauCeti.GTree.minSet`. -/
@[simp, grind =] theorem mem_minSet_iff {g : G} {v : T.V} :
    v ∈ T.minSet g ↔ T.dist v (g • v) = T.translationLength g := Iff.rfl

variable (T) in
/-- Every group element `g : G` has a nonempty minimal displacement set `T.minSet g`. -/
theorem minSet_nonempty (g : G) : (T.minSet g).Nonempty :=
  T.exists_dist_eq_translationLength g

variable (T) in
/-- The minimal displacement set of `1 : G` is `Set.univ`. -/
@[simp] theorem minSet_one : T.minSet 1 = Set.univ := by ext v; simp

variable (T) in
/-- Inversion preserves minimal displacement sets: `T.minSet g⁻¹ = T.minSet g`. -/
@[simp] theorem minSet_inv (g : G) : T.minSet g⁻¹ = T.minSet g := by
  ext v; simp only [mem_minSet_iff, translationLength_inv]
  rw [← T.dist_smul g, smul_inv_smul, dist_comm]

variable (T) in
/-- Conjugation translates minimal displacement sets: `T.minSet (h * g * h⁻¹) = h • T.minSet g`. -/
theorem minSet_conj (g h : G) : T.minSet (h * g * h⁻¹) = h • T.minSet g := by
  ext v; simp only [mem_minSet_iff, translationLength_conj, Set.mem_smul_set]
  refine ⟨fun hv ↦ ⟨h⁻¹ • v, ?_, smul_inv_smul h v⟩, ?_⟩
  · simpa only [mul_smul, smul_inv_smul] using (T.dist_smul h (h⁻¹ • v) (g • h⁻¹ • v)).symm.trans
      (by simpa only [mul_smul, smul_inv_smul] using hv)
  · rintro ⟨w, hw, rfl⟩; simpa only [mul_smul, inv_smul_smul, dist_smul] using hw

/-- Any element commuting with `g` preserves membership in `T.minSet g`. -/
theorem smul_mem_minSet_iff {g h : G} (hg : Commute g h) {v : T.V} :
    h • v ∈ T.minSet g ↔ v ∈ T.minSet g := by
  simp only [mem_minSet_iff]; rw [← mul_smul, hg.eq, mul_smul, T.dist_smul]

/-- Action by `g` preserves membership in `T.minSet g`. -/
theorem g_smul_mem_minSet_iff {g : G} {v : T.V} :
    g • v ∈ T.minSet g ↔ v ∈ T.minSet g := smul_mem_minSet_iff (Commute.refl g)

variable (T) in
/-- The minimal displacement set `T.minSet g` is `g`-invariant. -/
theorem smul_minSet_self (g : G) : g • T.minSet g = T.minSet g := by
  simpa using (T.minSet_conj g g).symm

/-- For an elliptic element `g`, `T.minSet g` equals the fixed-point set
`MulAction.fixedBy T.V g`. -/
theorem IsElliptic.minSet_eq_fixedBy {g : G} (hg : T.IsElliptic g) :
    T.minSet g = fixedBy T.V g := by
  ext v; rw [mem_minSet_iff, translationLength_eq_zero_iff.mpr hg,
    dist_eq_zero_iff (T.nonempty_path _ _), mem_fixedBy, eq_comm]
end MinSet

section BridgeAndAxis
variable {G : Type w} [Group G] {T : GTree.{u, v} G}
private theorem no_backtrack_of_mem_minSet {g : G} {x : T.V} (hx : x ∈ T.minSet g) :
    ∀ e ∈ (Path.darts T.toSerreGraph (T.isTree.reducedPath x (g • x))).getLast?,
      ∀ f ∈ (Path.darts T.toSerreGraph (T.isTree.reducedPath x (g • x))).head?,
        g • f ≠ T.rev e := fun e he f hf hef ↦ by
  have aux : ∀ {z : T.V} (hz : z = g • x) (p : T.Path x z), Path.IsReduced T.toSerreGraph p →
      e ∈ (Path.darts T.toSerreGraph p).getLast? → f ∈ (Path.darts T.toSerreGraph p).head? →
      False := by
    rintro z hz (_ | @⟨y, _, q, e_hom⟩) hp he hf
    · simp at hf
    · have he_eq : e = e_hom.1 := by simpa [Path.darts_cons, eq_comm] using he
      have hq_red := hp.of_cons T.toSerreGraph
      cases hq0 : q.length with
      | zero =>
        obtain rfl : y = x := (Quiver.Path.eq_of_length_zero q hq0).symm
        rw [Quiver.Path.eq_nil_of_length_zero q hq0] at hf
        simp only [Path.darts_cons, Path.darts_nil, List.nil_append, List.head?_cons,
          Option.mem_def, Option.some.injEq] at hf
        rw [← hf, he_eq] at hef; exact T.smul_ne_rev g e_hom.1 hef
      | succ k =>
        obtain ⟨x', f_hom, q', rfl, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp q).mp (by omega)
        have hf_eq : f = f_hom.1 := by
          rw [Path.darts_cons, Path.darts_comp, Path.darts_toPath] at hf; simpa [eq_comm] using hf
        have hgx' : g • x' = y := by
          rw [← f_hom.2.2, ← T.tgt_smul, ← hf_eq, hef, he_eq, T.tgt_rev, e_hom.2.1]
        have hd1 : T.dist x (g • x) = k + 2 := by
          rw [← hz, T.isTree.isAcyclic.dist_eq_length hp, Quiver.Path.length_cons, hq0]
        have hd2 : T.dist x' (g • x') = k := by
          rw [hgx', T.isTree.isAcyclic.dist_eq_length (hq_red.of_comp_right T.toSerreGraph)]; omega
        have := T.translationLength_le g x'; rw [mem_minSet_iff] at hx; omega
  exact aux rfl _ (T.isTree.reducedPath_isReduced _ _) he hf

private theorem isReduced_three_piece {g : G} {C : Set T.V} (hC : T.IsConvex C)
    {a p : T.V} (hpC : p ∈ C) (hgpC : g • p ∈ C) (hinv : ∀ v, g • v ∈ C ↔ v ∈ C)
    (hfix : p = g • p → ∀ v : T.V, g • v = v → v ∈ C)
    (ha : ∀ e ∈ (Path.darts T.toSerreGraph (T.isTree.reducedPath a p)).getLast?, T.src e ∉ C) :
    Path.IsReduced T.toSerreGraph ((T.isTree.reducedPath a p).comp
      ((T.isTree.reducedPath p (g • p)).comp (T.isTree.reducedPath (g • p) (g • a)))) := by
  have hright : Path.IsReduced T.toSerreGraph
      ((T.isTree.reducedPath p (g • p)).comp (T.isTree.reducedPath (g • p) (g • a))) := by
    rw [← Path.isReduced_reverse, Quiver.Path.reverse_comp,
      T.isTree.reducedPath_reverse, T.isTree.reducedPath_reverse]
    refine hC.isReduced_comp hgpC hpC (T.isTree.reducedPath_isReduced _ _) (fun e he ↦ ?_)
      (T.isTree.reducedPath_isReduced _ _)
    rw [darts_reducedPath_smul, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at he
    obtain ⟨e₀, he₀, rfl⟩ := he; rw [T.src_smul, hinv]; exact ha e₀ he₀
  refine (Path.isReduced_comp_iff _ _ _).mpr
    ⟨T.isTree.reducedPath_isReduced a p, hright, fun e he f hf hfe ↦ ?_⟩
  if hpeq : p = g • p then
    have hnil : Path.darts T.toSerreGraph (T.isTree.reducedPath p (g • p)) = [] :=
      List.length_eq_zero_iff.mp ((Path.length_darts _ _).trans
        (by rw [T.isTree.length_reducedPath_eq_dist, ← hpeq, dist_self]))
    rw [Option.mem_def] at he
    rw [Path.darts_comp, hnil, List.nil_append, ← T.isTree.reducedPath_reverse (g • a) (g • p),
      Path.darts_reverse, darts_reducedPath_smul] at hf
    simp only [List.head?_map, List.head?_reverse, List.getLast?_map, he, Option.map_some,
      Option.mem_some_iff] at hf
    exact ha e he (hfix hpeq (T.src e) (by rw [← T.src_smul, T.rev_injective (hf.trans hfe)]))
  else
    have hd_ne : Path.darts T.toSerreGraph (T.isTree.reducedPath p (g • p)) ≠ [] :=
      fun h ↦ hpeq (Path.eq_of_darts_eq_nil _ _ h)
    rw [Path.darts_comp, List.head?_append_of_ne_nil _ hd_ne] at hf
    have hfC := hC.tgt_mem hpC hgpC (T.isTree.reducedPath_isReduced _ _) (List.mem_of_mem_head? hf)
    rw [hfe, T.tgt_rev] at hfC; exact ha e he hfC

private theorem reducedPath_bridge_of_invariant_convex {g : G} {A : Set T.V} (hA : T.IsConvex A)
    (hne : A.Nonempty) (hinv : ∀ a, g • a ∈ A ↔ a ∈ A) {L : ℕ} (hL : ∀ a ∈ A, T.dist a (g • a) = L)
    (hfix : L = 0 → ∀ v : T.V, g • v = v → v ∈ A) (x : T.V) :
    let p := T.isTree.proj hA hne x
    (T.isTree.reducedPath x p).comp ((T.isTree.reducedPath p (g • p)).comp
      (T.isTree.reducedPath (g • p) (g • x))) = T.isTree.reducedPath x (g • x) := by
  intro p; have hpA := T.isTree.proj_mem hA hne x
  exact T.isTree.eq_reducedPath_of_isReduced (isReduced_three_piece hA hpA ((hinv p).mpr hpA) hinv
    (fun hpeq ↦ hfix (by rw [← hL p hpA, ← hpeq, dist_self])) fun e he ↦
      T.isTree.src_notMem_of_mem_darts_reducedPath_proj hA hne x (List.mem_of_mem_getLast? he))

private theorem IsHyperbolic.exists_rawAxis_eq_minSet {g : G} (hg : T.IsHyperbolic g) :
    ∃ α : ℤ → T.V, Set.range α = T.minSet g ∧
      (∀ m n : ℤ, T.dist (α m) (α n) = (m - n).natAbs) ∧
      (∀ k m : ℤ, g ^ k • α m = α (m + k * T.translationLength g)) := by
  set L := T.translationLength g; have hL : 0 < L := translationLength_pos_iff.mpr hg
  obtain ⟨y, hy⟩ := T.minSet_nonempty g; have hy_len : T.dist y (g • y) = L := mem_minSet_iff.mp hy
  have hpow : ∀ k : ℕ, T.dist y (g ^ k • y) = k * L := fun k ↦ by
    rw [dist_pow_smul_eq_mul (T.isTree.reducedPath_isReduced y (g • y))
      (no_backtrack_of_mem_minSet hy) k, hy_len]
  let vAt : ℕ → T.V := fun r ↦ if hr : r ≤ T.dist y (g • y) then
      (T.isTree.exists_dist_eq_and_add_eq y (g • y) hr).choose else y
  have hvAt : ∀ r < L, T.dist y (vAt r) = r ∧ T.dist (vAt r) (g • y) = L - r := fun r hr ↦ by
    have hr' : r ≤ T.dist y (g • y) := by omega
    dsimp only [vAt]; rw [dite_eq_left hr']
    obtain ⟨h1, h2⟩ := (T.isTree.exists_dist_eq_and_add_eq y (g • y) hr').choose_spec; omega
  let α : ℤ → T.V := fun m ↦ g ^ (m / (L : ℤ)) • vAt (m % (L : ℤ)).toNat
  have hzpow : ∀ k m : ℤ, g ^ k • α m = α (m + k * L) := fun k m ↦ by
    have hdiv : (m + k * L) / (L : ℤ) = k + m / (L : ℤ) := by
      rw [add_comm m, mul_comm k, Int.mul_add_ediv_left _ _ (by omega)]
    dsimp only [α]; rw [hdiv, Int.add_mul_emod_self_right, zpow_add, mul_smul]
  have hseg : ∀ (K q r : ℕ), r < L → q < K →
      g ^ q • vAt r ∈ Path.vertexSet T.toSerreGraph (T.isTree.reducedPath y (g ^ K • y)) ∧
        T.dist y (g ^ q • vAt r) = q * L + r := fun K q r hr hq ↦ by
    obtain ⟨hd1, hd2⟩ := hvAt r hr
    have hqw : T.dist (g ^ q • y) (g ^ q • vAt r) = r := by rw [dist_smul, hd1]
    have hwq1 : T.dist (g ^ q • vAt r) (g ^ (q + 1) • y) = L - r := by
      rw [pow_succ, mul_smul, dist_smul, hd2]
    have hq1K : T.dist (g ^ (q + 1) • y) (g ^ K • y) = (K - (q + 1)) * L := by
      rw [show g ^ K • y = g ^ (q + 1) • g ^ (K - (q + 1)) • y by
        rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hq], dist_smul, hpow]
    have := dist_triangle (T.nonempty_path y (g ^ q • y)) (T.nonempty_path _ (g ^ q • vAt r))
    have := dist_triangle (T.nonempty_path (g ^ q • vAt r) (g ^ (q + 1) • y))
      (T.nonempty_path _ (g ^ K • y))
    have := dist_triangle (T.nonempty_path y (g ^ q • vAt r)) (T.nonempty_path _ (g ^ K • y))
    have hsum : (q + 1 + (K - (q + 1))) * L = K * L := by rw [Nat.add_sub_of_le hq]
    rw [add_mul, add_mul, one_mul] at hsum; have := hpow q; have := hpow K
    exact ⟨T.isTree.mem_vertexSet_reducedPath_iff_dist.mpr (by omega), by omega⟩
  have hiso : ∀ m n : ℤ, T.dist (α m) (α n) = (m - n).natAbs := fun m n ↦ by
    have hL_pos : (0 : ℤ) < L := by omega
    set q₀ : ℤ := min (m / (L : ℤ)) (n / (L : ℤ))
    have hm_nn : 0 ≤ m - q₀ * L := by
      have : q₀ * L ≤ (m / L) * L := Int.mul_le_mul_of_nonneg_right (min_le_left _ _) hL_pos.le
      have := Int.ediv_mul_le m (ne_of_gt hL_pos); omega
    have hn_nn : 0 ≤ n - q₀ * L := by
      have : q₀ * L ≤ (n / L) * L := Int.mul_le_mul_of_nonneg_right (min_le_right _ _) hL_pos.le
      have := Int.ediv_mul_le n (ne_of_gt hL_pos); omega
    set m' : ℕ := (m - q₀ * L).toNat; set n' : ℕ := (n - q₀ * L).toNat
    have hm' := Int.toNat_of_nonneg hm_nn; have hn' := Int.toNat_of_nonneg hn_nn
    let K : ℕ := max (m' / L) (n' / L) + 1
    have hα_eq : ∀ (x : ℤ) (x' : ℕ), (x' : ℤ) = x - q₀ * L →
        α x = g ^ q₀ • g ^ (x' / L) • vAt (x' % L) := fun x x' hx' ↦ by
      rw [show x = (x' : ℤ) + q₀ * L by omega, ← hzpow q₀ x']; dsimp only [α]
      rw [← Int.natCast_ediv, zpow_natCast, ← Int.natCast_emod, Int.toNat_natCast]
    rw [hα_eq m m' hm', hα_eq n n' hn', dist_smul]
    obtain ⟨hm_s, hm_d⟩ := hseg K (m' / L) (m' % L) (Nat.mod_lt _ hL)
      (Nat.lt_succ_of_le (le_max_left _ _))
    obtain ⟨hn_s, hn_d⟩ := hseg K (n' / L) (n' % L) (Nat.mod_lt _ hL)
      (Nat.lt_succ_of_le (le_max_right _ _))
    rw [T.isTree.dist_between_of_mem_vertexSet hm_s hn_s, hm_d, hn_d,
      Nat.div_add_mod', Nat.div_add_mod']; omega
  have hsmul1 : ∀ m : ℤ, g • α m = α (m + L) := fun m ↦ by simpa using hzpow 1 m
  let A := Set.range α; have hA_conv := T.isTree.isConvex_of_isometric_int α rfl hiso
  have hA_ne : A.Nonempty := ⟨α 0, 0, rfl⟩
  have hA_inv : ∀ a, g • a ∈ A ↔ a ∈ A := fun a ↦
    ⟨fun ⟨m, hm⟩ ↦ ⟨m - L, by
      have hgm := congrArg (g⁻¹ • ·) hm; rw [inv_smul_smul] at hgm
      rw [← hgm, ← zpow_neg_one, hzpow (-1) m]; congr 1; omega⟩,
     fun ⟨m, hm⟩ ↦ hm ▸ ⟨m + L, (hsmul1 m).symm⟩⟩
  have hA_len : ∀ a ∈ A, T.dist a (g • a) = L := by rintro _ ⟨m, rfl⟩; rw [hsmul1 m, hiso]; omega
  refine ⟨α, Set.ext fun x ↦ ⟨fun hx ↦ mem_minSet_iff.mpr (hA_len x hx), fun hx ↦ ?_⟩, hiso, hzpow⟩
  have hc := congrArg Quiver.Path.length (reducedPath_bridge_of_invariant_convex hA_conv hA_ne
    hA_inv hA_len (fun h0 ↦ (Nat.ne_of_gt hL h0).elim) x)
  simp only [Quiver.Path.length_comp, T.isTree.length_reducedPath_eq_dist] at hc
  rw [hA_len _ (T.isTree.proj_mem hA_conv hA_ne x), dist_smul,
    dist_comm (T.isTree.proj hA_conv hA_ne x) x, mem_minSet_iff.mp hx] at hc
  have hxp : x = T.isTree.proj hA_conv hA_ne x :=
    (dist_eq_zero_iff (T.nonempty_path _ _)).mp (by omega)
  exact hxp.symm ▸ T.isTree.proj_mem hA_conv hA_ne x

variable (T) in
/-- Every minimal displacement set `T.minSet g` is convex in `T`. -/
theorem isConvex_minSet (g : G) : T.IsConvex (T.minSet g) := by
  if hg : T.IsHyperbolic g then
    obtain ⟨α, hrange, hiso, -⟩ := hg.exists_rawAxis_eq_minSet
    exact T.isTree.isConvex_of_isometric_int α hrange hiso
  else rw [(not_isHyperbolic_iff.mp hg).minSet_eq_fixedBy]; exact T.isConvex_fixedBy g

variable (T) in
/-- Nearest-point projection onto `T.minSet g`. -/
noncomputable def projMinSet (g : G) (x : T.V) : T.V :=
  T.isTree.proj (T.isConvex_minSet g) (T.minSet_nonempty g) x

/-- Definitional unfolding of `TauCeti.GTree.projMinSet`. -/
theorem projMinSet_def (g : G) (x : T.V) :
    T.projMinSet g x = T.isTree.proj (T.isConvex_minSet g) (T.minSet_nonempty g) x := (rfl)

/-- The projection `T.projMinSet g x` belongs to `T.minSet g`. -/
theorem projMinSet_mem (g : G) (x : T.V) : T.projMinSet g x ∈ T.minSet g :=
  T.isTree.proj_mem (T.isConvex_minSet g) (T.minSet_nonempty g) x

/-- The displacement of `T.projMinSet g x` under `g` equals `T.translationLength g`. -/
@[simp] theorem dist_projMinSet_smul (g : G) (x : T.V) :
    T.dist (T.projMinSet g x) (g • T.projMinSet g x) = T.translationLength g :=
  mem_minSet_iff.mp (T.projMinSet_mem g x)

/-- The projection `T.projMinSet g x` fixes `x` if and only if `x ∈ T.minSet g`. -/
@[simp] theorem projMinSet_eq_self_iff {g : G} {x : T.V} :
    T.projMinSet g x = x ↔ x ∈ T.minSet g :=
  T.isTree.proj_eq_self_iff (T.isConvex_minSet g) (T.minSet_nonempty g)

/-- Nearest-point projection onto `T.minSet g` is `g`-equivariant. -/
theorem g_smul_projMinSet (g : G) (x : T.V) : g • T.projMinSet g x = T.projMinSet g (g • x) :=
  (T.isTree.proj_aut_smul_of_invariant (T.action g) (T.isConvex_minSet g)
    (T.minSet_nonempty g) (T.smul_minSet_self g) x).symm

private theorem reducedPath_projMinSet_comp (g : G) (x : T.V) :
    (T.isTree.reducedPath x (T.projMinSet g x)).comp
      ((T.isTree.reducedPath (T.projMinSet g x) (g • T.projMinSet g x)).comp
        (T.isTree.reducedPath (g • T.projMinSet g x) (g • x))) = T.isTree.reducedPath x (g • x) :=
  reducedPath_bridge_of_invariant_convex (T.isConvex_minSet g) (T.minSet_nonempty g)
    (fun _ ↦ g_smul_mem_minSet_iff) (fun _ ha ↦ mem_minSet_iff.mp ha)
    (fun h0 v hv ↦ by rw [mem_minSet_iff, h0, hv, dist_self]) x

/-- Bridge formula `d(x, g • x) = ℓ(g) + 2 d(x, π_{Min_T(g)}(x))`. -/
theorem dist_smul_eq_translationLength_add_two_mul (g : G) (x : T.V) :
    T.dist x (g • x) = T.translationLength g + 2 * T.dist x (T.projMinSet g x) := by
  have hc := congrArg Quiver.Path.length (reducedPath_projMinSet_comp g x)
  simp only [Quiver.Path.length_comp, T.isTree.length_reducedPath_eq_dist] at hc
  rw [T.dist_projMinSet_smul g x, dist_smul, dist_comm (T.projMinSet g x) x] at hc; omega

/-- Bridge formula expressed in terms of point-to-set distance `T.pointSetDist x (T.minSet g)`. -/
theorem dist_smul_eq_translationLength_add_two_mul_pointSetDist (g : G) (x : T.V) :
    T.dist x (g • x) = T.translationLength g + 2 * T.pointSetDist x (T.minSet g) := by
  rw [T.dist_smul_eq_translationLength_add_two_mul g x, projMinSet_def,
    T.isTree.dist_proj_eq_pointSetDist]

/-- The projection `T.projMinSet g x` lies on `[x, g • x]`. -/
theorem projMinSet_mem_vertexSet_reducedPath (g : G) (x : T.V) :
    T.projMinSet g x ∈ Path.vertexSet T.toSerreGraph (T.isTree.reducedPath x (g • x)) := by
  rw [← reducedPath_projMinSet_comp g x, Path.vertexSet_comp]
  exact Or.inl (Path.end_mem_vertexSet _)

/-- Displacement parity: `d(x, g • x) ≡ ℓ(g) (mod 2)` for every vertex `x : T.V`. -/
theorem dist_smul_mod_two (g : G) (x : T.V) :
    T.dist x (g • x) % 2 = T.translationLength g % 2 := by
  rw [T.dist_smul_eq_translationLength_add_two_mul g x, Nat.add_mul_mod_self_left]

/-- A vertex `x` lies in `T.minSet g` iff the last dart of `[x, g • x]` does not cancel with the
`g`-translate of its first dart. -/
theorem mem_minSet_iff_no_backtrack {g : G} {x : T.V} :
    x ∈ T.minSet g ↔ ∀ e ∈ (Path.darts T.toSerreGraph (T.isTree.reducedPath x (g • x))).getLast?,
      ∀ f ∈ (Path.darts T.toSerreGraph (T.isTree.reducedPath x (g • x))).head?,
        g • f ≠ T.rev e := by
  refine ⟨no_backtrack_of_mem_minSet, fun hno ↦ ?_⟩
  have hpow2 := dist_pow_smul_eq_mul (T.isTree.reducedPath_isReduced x (g • x)) hno 2
  generalize hp_eq : T.projMinSet g x = p
  have hp1 : T.dist p (g • p) = T.translationLength g := hp_eq ▸ T.dist_projMinSet_smul g x
  have hp2 : T.dist (g • p) (g ^ 2 • p) = T.translationLength g := by
    rw [sq, mul_smul, dist_smul, hp1]
  have := dist_triangle (T.nonempty_path x p) (T.nonempty_path p (g ^ 2 • x))
  have := dist_triangle (T.nonempty_path p (g • p)) (T.nonempty_path (g • p) (g ^ 2 • x))
  have ht3 := dist_triangle (T.nonempty_path (g • p) (g ^ 2 • p))
    (T.nonempty_path (g ^ 2 • p) (g ^ 2 • x))
  rw [dist_smul, dist_comm p x] at ht3
  have hbr := hp_eq ▸ T.dist_smul_eq_translationLength_add_two_mul g x
  rw [mem_minSet_iff, hbr]; omega

/-- No-backtracking characterization of `T.minSet g` via concatenation of `[x, g • x]` and
`[g • x, g • g • x]`. -/
theorem mem_minSet_iff_isReduced_comp {g : G} {x : T.V} :
    x ∈ T.minSet g ↔ Path.IsReduced T.toSerreGraph
      ((T.isTree.reducedPath x (g • x)).comp (T.isTree.reducedPath (g • x) (g • g • x))) := by
  rw [mem_minSet_iff_no_backtrack, Path.isReduced_comp_iff]
  refine ⟨fun h ↦ ⟨T.isTree.reducedPath_isReduced _ _, T.isTree.reducedPath_isReduced _ _,
      fun e he f' hf' ↦ ?_⟩, fun ⟨_, _, h⟩ e he f hf ↦ h e he (g • f) ?_⟩
  · rw [darts_reducedPath_smul, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hf'
    obtain ⟨f, hf, rfl⟩ := hf'; exact h e he f hf
  · rw [darts_reducedPath_smul, List.head?_map, Option.mem_def, Option.map_eq_some_iff]
    exact ⟨f, hf, rfl⟩

private noncomputable def IsHyperbolic.axisEquivAux {g : G} (hg : T.IsHyperbolic g) :
    {e : ℤ ≃ ↥(T.minSet g) // (∀ m n : ℤ, T.dist (e m).1 (e n).1 = (m - n).natAbs) ∧
      (∀ k m : ℤ, g ^ k • (e m).1 = (e (m + k * T.translationLength g)).1)} := by
  classical
  let hs := hg.exists_rawAxis_eq_minSet
  have hm : ∀ m : ℤ, hs.choose m ∈ T.minSet g :=
    fun m ↦ (Set.ext_iff.mp hs.choose_spec.1 _).mp ⟨m, rfl⟩
  have hinj : Function.Injective fun m : ℤ ↦ (⟨hs.choose m, hm m⟩ : ↥(T.minSet g)) :=
    fun m n h ↦ by
      have hd := hs.choose_spec.2.1 m n
      rw [show hs.choose m = hs.choose n from congrArg Subtype.val h, dist_self] at hd; omega
  exact ⟨Equiv.ofBijective _ ⟨hinj, fun x ↦
      let ⟨m, h⟩ := (Set.ext_iff.mp hs.choose_spec.1 x.1).mpr x.2; ⟨m, Subtype.ext h⟩⟩,
    fun m n ↦ hs.choose_spec.2.1 m n, fun k m ↦ hs.choose_spec.2.2 k m⟩

/-- Isometric bijection `ℤ ≃ ↥(T.minSet g)` parameterizing the translation axis of a hyperbolic
element `g`. -/
noncomputable def IsHyperbolic.axisEquiv {g : G} (hg : T.IsHyperbolic g) : ℤ ≃ ↥(T.minSet g) :=
  hg.axisEquivAux.1

/-- `hg.axisEquiv` is an isometry from `ℤ` onto the translation axis `T.minSet g`. -/
theorem IsHyperbolic.dist_axisEquiv {g : G} (hg : T.IsHyperbolic g) (m n : ℤ) :
    T.dist (hg.axisEquiv m).1 (hg.axisEquiv n).1 = (m - n).natAbs := hg.axisEquivAux.2.1 m n

/-- Integer powers `g ^ k` act on `hg.axisEquiv` by translation by `k * T.translationLength g`. -/
theorem IsHyperbolic.zpow_smul_axisEquiv {g : G} (hg : T.IsHyperbolic g) (k m : ℤ) :
    g ^ k • (hg.axisEquiv m).1 = (hg.axisEquiv (m + k * T.translationLength g)).1 :=
  hg.axisEquivAux.2.2 k m

/-- Acting by `g` shifts `hg.axisEquiv m` by `T.translationLength g`. -/
@[simp] theorem IsHyperbolic.smul_axisEquiv {g : G} (hg : T.IsHyperbolic g) (m : ℤ) :
    g • (hg.axisEquiv m).1 = (hg.axisEquiv (m + T.translationLength g)).1 := by
  simpa using hg.zpow_smul_axisEquiv 1 m

/-- Minimality of the hyperbolic axis: every nonempty `⟨g⟩`-invariant convex subset contains
`T.minSet g`. -/
theorem IsHyperbolic.minSet_subset_of_invariant_convex {g : G} (hg : T.IsHyperbolic g)
    {S : Set T.V} (hne : S.Nonempty) (hS : T.IsConvex S)
    (hinv : ∀ (n : ℤ), ∀ v ∈ S, g ^ n • v ∈ S) : T.minSet g ⊆ S := by
  obtain ⟨s, hs⟩ := hne; let p := T.projMinSet g s
  have hgs : g • s ∈ S := by simpa using hinv 1 s hs
  have hp_seg : Path.vertexSet T.toSerreGraph (T.isTree.reducedPath p (g • p)) ⊆ S := fun v hv ↦ by
    have hv' : v ∈ Path.vertexSet T.toSerreGraph (T.isTree.reducedPath s (g • s)) := by
      rw [← reducedPath_projMinSet_comp g s, Path.vertexSet_comp, Path.vertexSet_comp]
      exact Or.inr (Or.inl hv)
    exact hv'.elim (fun h ↦ h ▸ hs)
      fun ⟨e, he, h⟩ ↦ h ▸ hS.tgt_mem hs hgs (T.isTree.reducedPath_isReduced _ _) he
  have hL_pos' : 0 < (T.translationLength g : ℤ) :=
    Int.natCast_pos.mpr (translationLength_pos_iff.mpr hg)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, (hg.axisEquiv m₀).1 = p :=
    ⟨hg.axisEquiv.symm ⟨p, T.projMinSet_mem g s⟩, by simp⟩
  intro x hx
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (hg.axisEquiv m).1 = x := ⟨hg.axisEquiv.symm ⟨x, hx⟩, by simp⟩
  have hm_decomp : m = (m₀ + (m - m₀) % (T.translationLength g : ℤ)) +
      ((m - m₀) / (T.translationLength g : ℤ)) * (T.translationLength g : ℤ) := by
    have := Int.mul_ediv_add_emod (m - m₀) (T.translationLength g : ℤ)
    have := mul_comm (T.translationLength g : ℤ) ((m - m₀) / (T.translationLength g : ℤ)); omega
  have := Int.emod_nonneg (m - m₀) (ne_of_gt hL_pos')
  have := le_of_lt (Int.emod_lt_of_pos (m - m₀) hL_pos')
  rw [← hm, hm_decomp, ← hg.zpow_smul_axisEquiv]; refine hinv _ _ (hp_seg ?_)
  rw [T.isTree.mem_vertexSet_reducedPath_iff_dist, ← hm₀, hg.smul_axisEquiv,
    hg.dist_axisEquiv, hg.dist_axisEquiv, hg.dist_axisEquiv]; omega

/-- Uniqueness of the `⟨g⟩`-invariant `ℤ`-isometric axis of a hyperbolic element `g`. -/
theorem IsHyperbolic.eq_minSet_of_isometric_int {g : G} (hg : T.IsHyperbolic g)
    {S : Set T.V} (hinv : ∀ (n : ℤ), ∀ v ∈ S, g ^ n • v ∈ S) (β : ℤ ≃ ↥S)
    (hβ : ∀ m n : ℤ, T.dist (β m).1 (β n).1 = (m - n).natAbs) : S = T.minSet g := by
  have hrange : Set.range (fun m : ℤ ↦ (β m).1) = S := by
    ext v; exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ (β m).2, fun hv ↦ ⟨β.symm ⟨v, hv⟩, by simp⟩⟩
  have hsub := hg.minSet_subset_of_invariant_convex ⟨(β 0).1, (β 0).2⟩
    (T.isTree.isConvex_of_isometric_int _ hrange hβ) hinv
  refine Set.Subset.antisymm ?_ hsub
  let f : ℤ → ℤ := fun m ↦ β.symm ⟨(hg.axisEquiv m).1, hsub (hg.axisEquiv m).2⟩
  have hf_iso : ∀ m n : ℤ, (f m - f n).natAbs = (m - n).natAbs := fun m n ↦ by
    have h1 := hβ (f m) (f n); simp only [f, Equiv.apply_symm_apply] at h1
    exact h1.symm.trans (hg.dist_axisEquiv m n)
  have hf_surj : Function.Surjective f := by
    rcases Int.natAbs_eq_iff.mp (hf_iso 1 0) with _ | _
    · have hform : ∀ m : ℤ, f m = f 0 + m := fun m ↦ by
        rcases Int.natAbs_eq_iff.mp (hf_iso m 0) with _ | _ <;>
          rcases Int.natAbs_eq_iff.mp (hf_iso m 1) with _ | _ <;> omega
      exact fun k ↦ ⟨k - f 0, by rw [hform]; omega⟩
    · have hform : ∀ m : ℤ, f m = f 0 - m := fun m ↦ by
        rcases Int.natAbs_eq_iff.mp (hf_iso m 0) with _ | _ <;>
          rcases Int.natAbs_eq_iff.mp (hf_iso m 1) with _ | _ <;> omega
      exact fun k ↦ ⟨f 0 - k, by rw [hform]; omega⟩
  intro x hx; obtain ⟨m, hm⟩ := hf_surj (β.symm ⟨x, hx⟩)
  exact (show (hg.axisEquiv m).1 = x by simpa [f] using congrArg Subtype.val (congrArg β hm)) ▸
    (hg.axisEquiv m).2
end BridgeAndAxis

section PowerLaw
variable {G : Type w} [Group G] {T : GTree.{u, v} G}
private theorem zpow_smul_mem_minSet_iff (g : G) (k : ℤ) {v : T.V} :
    g ^ k • v ∈ T.minSet g ↔ v ∈ T.minSet g :=
  smul_mem_minSet_iff (Commute.zpow_right (Commute.refl g) k)

/-- Every hyperbolic element on a `G`-tree has infinite order. -/
theorem IsHyperbolic.not_isOfFinOrder {g : G} (hg : T.IsHyperbolic g) : ¬ IsOfFinOrder g := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨n, hn, hpow⟩
  have hlen := congrArg T.translationLength hpow
  rw [T.translationLength_pow, translationLength_one, mul_eq_zero] at hlen
  have := translationLength_pos_iff.mpr hg; omega

/-- Nonzero integer powers of a hyperbolic element share its translation axis. -/
theorem IsHyperbolic.minSet_zpow {g : G} (hg : T.IsHyperbolic g) {n : ℤ} (hn : n ≠ 0) :
    T.minSet (g ^ n) = T.minSet g := by
  have hgn : T.IsHyperbolic (g ^ n) := isHyperbolic_zpow_iff.mpr ⟨hg, hn⟩
  refine Set.Subset.antisymm
    (hgn.minSet_subset_of_invariant_convex (T.minSet_nonempty g) (T.isConvex_minSet g)
      fun k v hv ↦ by rw [← zpow_mul]; exact (zpow_smul_mem_minSet_iff g (n * k)).mpr hv)
    (hg.minSet_subset_of_invariant_convex (T.minSet_nonempty (g ^ n)) (T.isConvex_minSet (g ^ n))
      fun k v hv ↦ (smul_mem_minSet_iff (Commute.zpow_zpow_self g n k)).mpr hv)
end PowerLaw

section DisjointMinSetAndLyndon
variable {G : Type w} [Group G] {T : GTree.{u, v} G}
private theorem disjoint_bridge_four_piece_reduced {g h : G}
    (hd : Disjoint (T.minSet g) (T.minSet h)) {cg ch : T.V}
    (hcg : cg ∈ T.minSet g) (hch : ch ∈ T.minSet h)
    (hdist : T.dist cg ch = T.setDist (T.minSet g) (T.minSet h)) :
    let P0 := ((T.isTree.reducedPath (h⁻¹ • ch) ch).comp (T.isTree.reducedPath ch cg)).comp
      ((T.isTree.reducedPath cg (g • cg)).comp (T.isTree.reducedPath (g • cg) (g • ch)))
    (P0.cast rfl (by simp [mul_smul] : g • ch = (g * h) • h⁻¹ • ch)) =
        T.isTree.reducedPath (h⁻¹ • ch) ((g * h) • h⁻¹ • ch) ∧
      h⁻¹ • ch ∈ T.minSet (g * h) := by
  intro P0; have hCg := T.isConvex_minSet g; have hCh := T.isConvex_minSet h
  have hhq := (T.isTree.bridge_pair_eq hd hCg hCh (T.minSet_nonempty g) (T.minSet_nonempty h)
    hcg hch hdist).1
  have hc_ne : cg ≠ ch := fun heq ↦ Set.disjoint_left.mp hd hcg (heq ▸ hch)
  have hx₀ : h⁻¹ • ch ∈ T.minSet h := by
    rw [← T.minSet_inv h] at hch ⊢; exact g_smul_mem_minSet_iff.mpr hch
  have hd_ne : Path.darts T.toSerreGraph (T.isTree.reducedPath cg ch) ≠ [] :=
    fun hem ↦ hc_ne (Path.eq_of_darts_eq_nil _ _ hem)
  have hd_rev_ne : Path.darts T.toSerreGraph (T.isTree.reducedPath ch cg) ≠ [] :=
    fun hem ↦ hc_ne.symm (Path.eq_of_darts_eq_nil _ _ hem)
  have h3g := isReduced_three_piece hCg hcg (g_smul_mem_minSet_iff.mpr hcg)
    (fun _ ↦ g_smul_mem_minSet_iff)
    (fun hpeq v hv ↦ by
      rw [mem_minSet_iff, ← mem_minSet_iff.mp hcg, ← hpeq, hv, dist_self, dist_self])
    fun e he ↦ by
      have hm := List.mem_of_mem_getLast? he
      rw [← T.isTree.reducedPath_reverse cg ch, Path.darts_reverse, List.mem_map] at hm
      obtain ⟨e₀, he₀, rfl⟩ := hm; rw [T.src_rev]; exact (hhq e₀ (List.mem_reverse.mp he₀)).1
  have h3h := isReduced_three_piece hCh hch (g_smul_mem_minSet_iff.mpr hch)
    (fun _ ↦ g_smul_mem_minSet_iff)
    (fun hpeq v hv ↦ by
      rw [mem_minSet_iff, ← mem_minSet_iff.mp hch, ← hpeq, hv, dist_self, dist_self])
    fun e he ↦ (hhq e (List.mem_of_mem_getLast? he)).2
  have hP1_red : Path.IsReduced T.toSerreGraph
      ((T.isTree.reducedPath (h⁻¹ • ch) ch).comp (T.isTree.reducedPath ch cg)) := by
    rw [← Path.isReduced_reverse, Quiver.Path.reverse_comp,
      T.isTree.reducedPath_reverse, T.isTree.reducedPath_reverse]
    exact hCh.isReduced_comp hch hx₀ (T.isTree.reducedPath_isReduced _ _)
      (fun e he ↦ (hhq e (List.mem_of_mem_getLast? he)).2) (T.isTree.reducedPath_isReduced _ _)
  have hP_red : Path.IsReduced T.toSerreGraph P0 := by
    refine (Path.isReduced_comp_iff _ _ _).mpr ⟨hP1_red, h3g.of_comp_right _, fun e he f hf ↦ ?_⟩
    rw [Path.darts_comp, List.getLast?_append_of_ne_nil _ hd_rev_ne] at he
    exact ((Path.isReduced_comp_iff _ _ _).mp h3g).2.2 e he f hf
  have hPe : (P0.cast rfl (by simp [mul_smul] : g • ch = (g * h) • h⁻¹ • ch)) =
      T.isTree.reducedPath (h⁻¹ • ch) ((g * h) • h⁻¹ • ch) :=
    T.isTree.eq_reducedPath_of_isReduced ((Path.isReduced_cast _ _ _ _).mpr hP_red)
  refine ⟨hPe, mem_minSet_iff_no_backtrack.mpr ?_⟩
  rw [← hPe, Path.darts_cast]; intro e he f hf hfe
  have hd_gbr_ne : Path.darts T.toSerreGraph (T.isTree.reducedPath (g • cg) (g • ch)) ≠ [] := by
    rw [darts_reducedPath_smul]; simpa using hd_ne
  have hP2_ne : Path.darts T.toSerreGraph
      ((T.isTree.reducedPath cg (g • cg)).comp (T.isTree.reducedPath (g • cg) (g • ch))) ≠ [] := by
    rw [Path.darts_comp]; simp [hd_gbr_ne]
  have hP1_ne : Path.darts T.toSerreGraph
      ((T.isTree.reducedPath (h⁻¹ • ch) ch).comp (T.isTree.reducedPath ch cg)) ≠ [] := by
    rw [Path.darts_comp]; simp [hd_rev_ne]
  dsimp only [P0] at he hf
  rw [Path.darts_comp, List.getLast?_append_of_ne_nil _ hP2_ne, Path.darts_comp,
    List.getLast?_append_of_ne_nil _ hd_gbr_ne, darts_reducedPath_smul, List.getLast?_map,
    Option.mem_def, Option.map_eq_some_iff] at he
  obtain ⟨e₀, he₀, rfl⟩ := he; rw [mul_smul, rev_smul, smul_left_cancel_iff] at hfe
  rw [Path.darts_comp, List.head?_append_of_ne_nil _ hP1_ne] at hf
  refine ((Path.isReduced_comp_iff _ _ _).mp h3h).2.2 e₀ he₀ (h • f) ?_ hfe
  have hd0 := darts_reducedPath_smul h (h⁻¹ • ch) ch; rw [smul_inv_smul] at hd0
  rw [Path.darts_comp, hd0, darts_reducedPath_smul h ch cg, ← List.map_append, ← Path.darts_comp,
    List.head?_map, Option.mem_def, Option.map_eq_some_iff]
  exact ⟨f, hf, rfl⟩

/-- Disjoint minimal-set translation formula:
`ℓ(g * h) = ℓ(g) + ℓ(h) + 2 d(Min_T(g), Min_T(h))`. -/
theorem translationLength_mul_of_disjoint_minSet {g h : G}
    (hd : Disjoint (T.minSet g) (T.minSet h)) :
    T.translationLength (g * h) =
      T.translationLength g + T.translationLength h + 2 * T.setDist (T.minSet g) (T.minSet h) := by
  obtain ⟨⟨cg, ch⟩, ⟨hcg, hch, hdist⟩, _⟩ :=
    T.isTree.existsUnique_bridge_pair hd (T.isConvex_minSet g) (T.isConvex_minSet h)
      (T.minSet_nonempty g) (T.minSet_nonempty h)
  dsimp only at hcg hch hdist
  obtain ⟨hPe, hx₀_min⟩ := disjoint_bridge_four_piece_reduced hd hcg hch hdist
  rw [← mem_minSet_iff.mp hx₀_min, ← T.isTree.length_reducedPath_eq_dist, ← hPe,
    ← Path.length_darts, Path.darts_cast, Path.length_darts]
  simp only [Quiver.Path.length_comp, T.isTree.length_reducedPath_eq_dist]
  have hch_len : T.dist (h⁻¹ • ch) ch = T.translationLength h := by
    rw [dist_comm, ← T.translationLength_inv h, ← mem_minSet_iff, T.minSet_inv]; exact hch
  rw [hch_len, dist_comm ch cg, hdist, mem_minSet_iff.mp hcg, dist_smul, hdist]; omega

/-- Products of elements with disjoint minimal displacement sets are hyperbolic. -/
theorem isHyperbolic_mul_of_disjoint_minSet {g h : G} (hd : Disjoint (T.minSet g) (T.minSet h)) :
    T.IsHyperbolic (g * h) := by
  rw [← translationLength_pos_iff, translationLength_mul_of_disjoint_minSet hd]
  have := T.isTree.setDist_pos_of_disjoint hd (T.minSet_nonempty g) (T.minSet_nonempty h); omega

/-- Every vertex on the shortest bridge `[c_g, c_h]` between disjoint minimal sets lies in
`T.minSet (g * h)`. -/
theorem bridge_subset_minSet_mul_of_disjoint_minSet {g h : G}
    (hd : Disjoint (T.minSet g) (T.minSet h)) {cg ch : T.V}
    (hcg : cg ∈ T.minSet g) (hch : ch ∈ T.minSet h)
    (hdist : T.dist cg ch = T.setDist (T.minSet g) (T.minSet h)) :
    Path.vertexSet T.toSerreGraph (T.isTree.reducedPath cg ch) ⊆ T.minSet (g * h) := by
  obtain ⟨hPe, hx₀_min⟩ := disjoint_bridge_four_piece_reduced hd hcg hch hdist
  have hgh_min : (g * h) • h⁻¹ • ch ∈ T.minSet (g * h) := g_smul_mem_minSet_iff.mpr hx₀_min
  intro v hv
  have hv_red : v ∈ Path.vertexSet T.toSerreGraph
      (T.isTree.reducedPath (h⁻¹ • ch) ((g * h) • h⁻¹ • ch)) := by
    rw [← T.isTree.reducedPath_reverse ch cg, Path.vertexSet_reverse] at hv
    rw [← hPe, Path.mem_vertexSet_iff, Path.darts_cast, ← Path.mem_vertexSet_iff,
      Path.vertexSet_comp, Path.vertexSet_comp]; exact Or.inl (Or.inr hv)
  rcases hv_red with rfl | ⟨e, he, rfl⟩
  · exact hx₀_min
  · exact (T.isConvex_minSet (g * h)).tgt_mem hx₀_min hgh_min
      (T.isTree.reducedPath_isReduced _ _) he

variable (T) in
/-- Based Lyndon length function `L_{T, v₀}(g) = d_T(v₀, g • v₀)` at basepoint `v₀ : T.V`. -/
noncomputable def basedLyndonLength (v₀ : T.V) : TauCeti.LyndonLength G ℤ where
  toFun g := (T.dist v₀ (g • v₀) : ℤ)
  map_one' := by simp
  map_inv' g := by rw [← T.dist_smul g, smul_inv_smul, dist_comm]
  eq_of_lt' g f h hlt := by
    have hd : ∀ a b : G, T.dist v₀ ((a⁻¹ * b) • v₀) = T.dist (a • v₀) (b • v₀) := fun a b ↦ by
      rw [← T.dist_smul a, mul_smul, smul_inv_smul]
    rw [hd g h, hd g f] at hlt; rw [hd g h, hd f h]
    exact T.isTree.lyndon_ultrametric v₀ (g • v₀) (f • v₀) (h • v₀) hlt

/-- Definitional unfolding of `TauCeti.GTree.basedLyndonLength`. -/
theorem basedLyndonLength_def (v₀ : T.V) :
    (T.basedLyndonLength v₀ : G → ℤ) = fun g ↦ (T.dist v₀ (g • v₀) : ℤ) := (rfl)

/-- Evaluation formula for `TauCeti.GTree.basedLyndonLength`. -/
@[simp, grind =] theorem basedLyndonLength_apply (v₀ : T.V) (g : G) :
    T.basedLyndonLength v₀ g = (T.dist v₀ (g • v₀) : ℤ) := (rfl)

/-- Doubled Gromov product identity expressing `L(g) + L(f) - L(g⁻¹ * f)` as twice the distance
from `v₀` to the projection of `f • v₀` onto `[v₀, g • v₀]`. -/
theorem basedLyndonLength_doubled_gromovProduct (v₀ : T.V) (g f : G) :
    T.basedLyndonLength v₀ g + T.basedLyndonLength v₀ f - T.basedLyndonLength v₀ (g⁻¹ * f) =
      2 * (T.dist v₀ (T.isTree.proj (T.isTree.isConvex_vertexSet v₀ (g • v₀))
        ⟨v₀, Path.start_mem_vertexSet _⟩ (f • v₀)) : ℤ) := by
  simp only [basedLyndonLength_apply]
  rw [show T.dist v₀ ((g⁻¹ * f) • v₀) = T.dist (g • v₀) (f • v₀) by
    rw [← T.dist_smul g, mul_smul, smul_inv_smul]]
  exact T.isTree.two_mul_dist_proj_vertexSet v₀ (g • v₀) (f • v₀)

/-- The based Lyndon length function `T.basedLyndonLength v₀` is free if and only if every
nontrivial element of `G` acts hyperbolically on `T`. -/
theorem isFree_basedLyndonLength_iff_isHyperbolic (v₀ : T.V) :
    (T.basedLyndonLength v₀).IsFree ↔ ∀ g : G, g ≠ 1 → T.IsHyperbolic g := by
  refine ⟨fun hfree g hg ↦ ?_, fun hhyp ↦ ?_⟩
  · by_contra hnot
    have hell : T.IsElliptic g := not_isHyperbolic_iff.mp hnot
    have hell2 : T.IsElliptic (g ^ 2) := by simpa only [zpow_ofNat] using hell.zpow 2
    have hsub : T.minSet g ⊆ T.minSet (g ^ 2) := by
      rw [hell.minSet_eq_fixedBy, hell2.minSet_eq_fixedBy]; intro v hv
      rw [mem_fixedBy] at hv ⊢; rw [sq, mul_smul, hv, hv]
    have hle_dist : T.pointSetDist v₀ (T.minSet (g ^ 2)) ≤ T.pointSetDist v₀ (T.minSet g) := by
      rw [pointSetDist_def, pointSetDist_def]
      obtain ⟨a, ha, y, hy, hdy⟩ := T.exists_mem_dist_eq_setDist (Set.singleton_nonempty v₀)
        (T.minSet_nonempty g)
      obtain rfl := Set.mem_singleton_iff.mp ha
      exact hdy ▸ T.setDist_le_dist (Set.mem_singleton a) (hsub hy)
    have hlt := hfree.lt_map_sq g hg; simp only [basedLyndonLength_apply] at hlt
    rw [T.dist_smul_eq_translationLength_add_two_mul_pointSetDist g v₀,
      T.dist_smul_eq_translationLength_add_two_mul_pointSetDist (g ^ 2) v₀,
      translationLength_eq_zero_iff.mpr hell, translationLength_eq_zero_iff.mpr hell2] at hlt
    omega
  · refine ⟨fun g f ↦ ⟨(T.dist v₀ (T.isTree.proj (T.isTree.isConvex_vertexSet v₀ (g • v₀))
        ⟨v₀, Path.start_mem_vertexSet _⟩ (f • v₀)) : ℤ), ?_⟩, fun g hg ↦ ?_⟩
    · rw [LyndonLength.coe_eq_gromovProduct_iff, two_nsmul, ← two_mul]
      exact (T.basedLyndonLength_doubled_gromovProduct v₀ g f).symm
    · have hgh : T.IsHyperbolic g := hhyp g hg
      have := translationLength_pos_iff.mpr hgh
      have hmin_eq : T.minSet (g ^ 2) = T.minSet g := by
        simpa only [zpow_ofNat] using hgh.minSet_zpow (n := 2) (by decide)
      simp only [basedLyndonLength_apply]
      rw [T.dist_smul_eq_translationLength_add_two_mul_pointSetDist g v₀,
        T.dist_smul_eq_translationLength_add_two_mul_pointSetDist (g ^ 2) v₀,
        T.translationLength_pow g 2, hmin_eq]; omega

/-- The based Lyndon length function `T.basedLyndonLength v₀` is free if and only if `G` acts
freely on the vertices of `T`. -/
theorem isFree_basedLyndonLength_iff_free (v₀ : T.V) :
    (T.basedLyndonLength v₀).IsFree ↔ ∀ (g : G) (v : T.V), g • v = v → g = 1 := by
  rw [T.isFree_basedLyndonLength_iff_isHyperbolic v₀]
  exact ⟨fun h g v hv ↦ by by_contra hg; exact isHyperbolic_iff.mp (h g hg) v hv,
    fun h g hg ↦ isHyperbolic_iff.mpr fun v hv ↦ hg (h g v hv)⟩
end DisjointMinSetAndLyndon

section Witnesses
/-- Nontrivial `G`-tree on `SerreGraph.segment` (`Bool` vertices) with trivial action. -/
@[expose] def trivialSegment (G : Type w) [Group G] : GTree.{0, 0} G where
  toSerreGraph := SerreGraph.segment
  isTree := SerreGraph.segment_isTree
  action := 1
  action_smul_ne_rev _ e := by rw [MonoidHom.one_apply]; exact (SerreGraph.segment.rev_ne e).symm

/-- Nontriviality of the vertex set of `trivialSegment G`. -/
instance instNontrivialTrivialSegmentV (G : Type w) [Group G] : Nontrivial (trivialSegment G).V :=
  inferInstanceAs (Nontrivial Bool)

/-- Nontriviality of the vertex set of `GTree.line`. -/
instance instNontrivialLineV : Nontrivial line.V := inferInstanceAs (Nontrivial ℤ)

/-- Positive non-vacuity witness on `GTree.line`. -/
theorem exists_nontrivial_hyperbolic_and_isFree_basedLyndonLength :
    Nontrivial (Multiplicative ℤ) ∧ Nontrivial line.V ∧
      line.IsHyperbolic (Multiplicative.ofAdd (1 : ℤ)) ∧
      (line.basedLyndonLength (lineVertexEquiv.symm 0)).IsFree :=
  ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩, inferInstance,
    line_isHyperbolic (by decide),
    (line.isFree_basedLyndonLength_iff_isHyperbolic _).mpr fun _ hg ↦ line_isHyperbolic hg⟩

/-- Negative non-tautology witness on `trivialSegment (Multiplicative (ZMod 2))`. -/
theorem exists_nontrivial_not_isFree_basedLyndonLength :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      Nontrivial (trivialSegment (Multiplicative (ZMod 2))).V ∧
      ∃ (v₀ : (trivialSegment (Multiplicative (ZMod 2))).V) (g : Multiplicative (ZMod 2)),
        g ≠ 1 ∧ (trivialSegment (Multiplicative (ZMod 2))).IsElliptic g ∧
        ¬ ((trivialSegment (Multiplicative (ZMod 2))).basedLyndonLength v₀).IsFree := by
  let v₀ : (trivialSegment (Multiplicative (ZMod 2))).V := true
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩, inferInstance,
    v₀, Multiplicative.ofAdd 1, by decide, isElliptic_iff.mpr ⟨v₀, rfl⟩, ?_⟩
  rw [(trivialSegment (Multiplicative (ZMod 2))).isFree_basedLyndonLength_iff_free]; push Not
  exact ⟨Multiplicative.ofAdd 1, v₀, rfl, by decide⟩
end Witnesses
end TauCeti.GTree
