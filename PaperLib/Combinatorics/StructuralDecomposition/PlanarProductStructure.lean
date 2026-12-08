module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.PlanarProductProofs

/-!
# Planar Graph Product Structure Theorems

This module develops the canonical path-graph predicate `SimpleGraph.IsPathGraph`, proves general
clique upper bounds in strong products with path graphs and complete graphs together with
unconditional base cases and sharpness counterexamples under standard Lean axioms, and proves
the three **Planar Graph Product Structure** theorems on finite Wagner-planar simple graphs
along with their consequences for topologically planar graphs:

1. **Canonical path-graph predicate (`def:sd_is_path_graph`, `prop:sd_is_path_graph_basic`)**:
   - `SimpleGraph.IsPathGraph` characterizes simple graphs isomorphic to `SimpleGraph.pathGraph n`
     for some `n ≥ 1`, equipped with `isPathGraph_def` and `@[simp, grind =] isPathGraph_iff`.
   - Isomorphism invariance, nonemptiness, finiteness, tree/acyclicity structure, treewidth bound
     `G.treewidth ≤ 1`, and triangle-freeness `G.CliqueFree 3`.
2. **Strong-product clique bounds, base cases, and sharpness under standard Lean axioms
   (`prop:sd_strong_prod_clique_and_sharpness`)**:
   - Coordinate projections of any finite clique `s` in `G ⊠ H` form cliques in `G` and `H` with
     `s.card ≤ (s.image Prod.fst).card * (s.image Prod.snd).card`.
   - Whenever `H.treewidth ≤ k` and `P.IsPathGraph`, `completeGraph (Fin N) ⊑ H ⊠ P` forces
     `N ≤ (k + 1) * 2`, and `completeGraph (Fin N) ⊑ (H ⊠ P) ⊠ completeGraph (Fin c)` forces
     `N ≤ (k + 1) * 2 * c`.
   - Sharpness counterexamples when Wagner planarity is dropped: $K_{15}$, $K_{21}$, and $K_{25}$
     are non-Wagner-planar (`not_isWagnerPlanar_completeGraph_of_five_le`) and cannot be contained
     in `H ⊠ P` with `H.treewidth ≤ 6`, `(H ⊠ P) ⊠ K₂` with `H.treewidth ≤ 4`, or
     `(H ⊠ P) ⊠ K₃` with `H.treewidth ≤ 3`, respectively, for any path graph `P`.
   - Unconditional base cases: `G ⊑ G ⊠ pathGraph 1` for every graph `G`, yielding the product
     decomposition with `H.treewidth ≤ 1` for every finite acyclic graph (forest).
3. **Planar Graph Product Structure theorems and topological corollaries
   (`thm:sd_planar_product_structure_six`, `thm:sd_planar_product_structure_four`,
   `thm:sd_planar_product_structure_three`, `cor:sd_planar_product_structure_topological`)**:
   - Ueckerdt–Wood–Yi (2022, Theorem 1): every finite Wagner-planar graph is contained in
     `H ⊠ pathGraph n` for some finite `H` with `H.treewidth ≤ 6` and `1 ≤ n`.
   - Dujmović, in Ueckerdt–Wood–Yi (2022, Theorem 3): every finite Wagner-planar graph is
     contained in `(H ⊠ pathGraph n) ⊠ completeGraph (Fin 2)` for some finite `H` with
     `H.treewidth ≤ 4` and `1 ≤ n`.
   - Dujmović–Joret–Micek–Morin–Ueckerdt–Wood (2020, Theorem 15): every finite Wagner-planar
     graph is contained in `(H ⊠ pathGraph n) ⊠ completeGraph (Fin 3)` for some finite `H` with
     `H.treewidth ≤ 3` and `1 ≤ n`.
   - Universe-polymorphic transfers to `IsPathGraph` in `Type u` for both Wagner-planar and
     topologically planar finite graphs.

## Main declarations

* `SimpleGraph.IsPathGraph`, `SimpleGraph.isPathGraph_pathGraph`,
  `SimpleGraph.Iso.isPathGraph_iff`, `SimpleGraph.IsPathGraph.isTree`,
  `SimpleGraph.IsPathGraph.treewidth_le_one`, `SimpleGraph.IsPathGraph.cliqueFree_three`
* `SimpleGraph.IsClique.image_fst_of_strongProd`, `SimpleGraph.IsClique.image_snd_of_strongProd`,
  `SimpleGraph.IsClique.image_fst_and_snd_card_of_strongProd`,
  `SimpleGraph.card_le_of_contained_strongProd_pathGraph`,
  `SimpleGraph.card_le_of_contained_strongProd_pathGraph_completeGraph`
* `SimpleGraph.not_isWagnerPlanar_completeGraph_of_five_le`,
  `SimpleGraph.not_contained_strongProd_pathGraph_completeGraph_fin15`,
  `SimpleGraph.not_contained_strongProd_pathGraph_completeGraph_two_fin21`,
  `SimpleGraph.not_contained_strongProd_pathGraph_completeGraph_three_fin25`,
  `SimpleGraph.contained_strongProd_pathGraph_one`,
  `SimpleGraph.IsAcyclic.exists_strongProd_pathGraph_treewidth_le_one`
* `SimpleGraph.IsWagnerPlanar.exists_strongProd_pathGraph_treewidth_le_six`,
  `SimpleGraph.IsWagnerPlanar.exists_strongProd_pathGraph_completeGraph_two_treewidth_le_four`,
  `SimpleGraph.IsWagnerPlanar.exists_strongProd_pathGraph_completeGraph_three_treewidth_le_three`
* `SimpleGraph.IsWagnerPlanar.exists_strongProd_isPathGraph_treewidth_le_six`,
  `IsWagnerPlanar.exists_strongProd_isPathGraph_completeGraph_two_treewidth_le_four`,
  `IsWagnerPlanar.exists_strongProd_isPathGraph_completeGraph_three_treewidth_le_three`
* `SimpleGraph.IsTopologicallyPlanar.exists_strongProd_isPathGraph_treewidth_le_six`,
  `IsTopologicallyPlanar.exists_strongProd_isPathGraph_completeGraph_two_treewidth_le_four`,
  `IsTopologicallyPlanar.exists_strongProd_isPathGraph_completeGraph_three_treewidth_le_three`
-/

public section

namespace SimpleGraph

open PaperLib.GrundyDomination (strongProd_adj)
open scoped SimpleGraph

universe u

/-! ### 1. Canonical Path-Graph Predicate -/

section PathGraphPredicate

/-- A simple graph `G` on `V` is a **path graph** if it is isomorphic to `SimpleGraph.pathGraph n`
for some positive integer `n ≥ 1`. -/
def IsPathGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g pathGraph n)

lemma isPathGraph_def {V : Type*} (G : SimpleGraph V) :
    G.IsPathGraph = (∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g pathGraph n)) := by rfl

@[simp, grind =]
lemma isPathGraph_iff {V : Type*} {G : SimpleGraph V} :
    G.IsPathGraph ↔ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g pathGraph n) := by rfl

/-- For every `n ≥ 1`, the canonical `n`-vertex path `pathGraph n` satisfies `IsPathGraph`. -/
theorem isPathGraph_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).IsPathGraph :=
  ⟨n, hn, ⟨Iso.refl⟩⟩

/-- Being a path graph is invariant under graph isomorphism. -/
theorem Iso.isPathGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsPathGraph ↔ H.IsPathGraph :=
  ⟨fun ⟨n, hn, ⟨f⟩⟩ ↦ ⟨n, hn, ⟨e.symm.trans f⟩⟩,
    fun ⟨n, hn, ⟨f⟩⟩ ↦ ⟨n, hn, ⟨e.trans f⟩⟩⟩

/-- Every path graph has a nonempty vertex type. -/
theorem IsPathGraph.nonempty {V : Type*} {G : SimpleGraph V} (hG : G.IsPathGraph) :
    Nonempty V := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hG
  exact ⟨e.symm ⟨0, hn⟩⟩

/-- Every path graph has a finite vertex type. -/
theorem IsPathGraph.finite {V : Type*} {G : SimpleGraph V} (hG : G.IsPathGraph) :
    Finite V := by
  obtain ⟨n, _, ⟨e⟩⟩ := hG
  exact Finite.of_equiv (Fin n) e.toEquiv.symm

/-- Every path graph is a tree (connected and acyclic). -/
theorem IsPathGraph.isTree {V : Type*} {G : SimpleGraph V} (hG : G.IsPathGraph) :
    G.IsTree := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hG
  exact e.isTree_iff.mpr (isTree_pathGraph.mpr (by omega))

/-- Every path graph is acyclic. -/
theorem IsPathGraph.isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsPathGraph) :
    G.IsAcyclic :=
  hG.isTree.isAcyclic

/-- Every path graph on a finite vertex type has treewidth at most `1`. -/
theorem IsPathGraph.treewidth_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPathGraph) : G.treewidth ≤ 1 :=
  treewidth_le_one_iff_isAcyclic.mpr hG.isAcyclic

/-- Every path graph is triangle-free (`CliqueFree 3`). -/
theorem IsPathGraph.cliqueFree_three {V : Type*} {G : SimpleGraph V} (hG : G.IsPathGraph) :
    G.CliqueFree 3 :=
  hG.isAcyclic.cliqueFree_three

end PathGraphPredicate

/-! ### 2. Strong-Product Clique Bounds, Base Cases, and Sharpness -/

section StrongProdCliquesAndSharpness

/-- The first-coordinate projection of a finite clique in `G ⊠ H` is a clique in `G`. -/
theorem IsClique.image_fst_of_strongProd {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {s : Finset (V × W)}
    (hs : (G ⊠ H).IsClique (s : Set (V × W))) :
    G.IsClique ((s.image Prod.fst : Finset V) : Set V) := by
  intro u₁ hu₁ u₂ hu₂ hne
  rw [Finset.mem_coe, Finset.mem_image] at hu₁ hu₂
  obtain ⟨p₁, hp₁, rfl⟩ := hu₁
  obtain ⟨p₂, hp₂, rfl⟩ := hu₂
  have hpne : p₁ ≠ p₂ := fun hp ↦ hne (congrArg Prod.fst hp)
  have hadj := hs (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hp₂) hpne
  rcases (strongProd_adj.mp hadj).2.1 with hfst | hadj₁
  · exact absurd hfst hne
  · exact hadj₁

/-- The second-coordinate projection of a finite clique in `G ⊠ H` is a clique in `H`. -/
theorem IsClique.image_snd_of_strongProd {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {s : Finset (V × W)}
    (hs : (G ⊠ H).IsClique (s : Set (V × W))) :
    H.IsClique ((s.image Prod.snd : Finset W) : Set W) := by
  intro w₁ hw₁ w₂ hw₂ hne
  rw [Finset.mem_coe, Finset.mem_image] at hw₁ hw₂
  obtain ⟨p₁, hp₁, rfl⟩ := hw₁
  obtain ⟨p₂, hp₂, rfl⟩ := hw₂
  have hpne : p₁ ≠ p₂ := fun hp ↦ hne (congrArg Prod.snd hp)
  have hadj := hs (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hp₂) hpne
  rcases (strongProd_adj.mp hadj).2.2 with hsnd | hadj₂
  · exact absurd hsnd hne
  · exact hadj₂

/-- For any finite clique `s` in `G ⊠ H`, its coordinate projections `s.image Prod.fst` and
`s.image Prod.snd` are cliques in `G` and `H` satisfying
`s.card ≤ (s.image Prod.fst).card * (s.image Prod.snd).card`. -/
theorem IsClique.image_fst_and_snd_card_of_strongProd {V W : Type*}
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {s : Finset (V × W)} (hs : (G ⊠ H).IsClique (s : Set (V × W))) :
    G.IsClique ((s.image Prod.fst : Finset V) : Set V) ∧
      H.IsClique ((s.image Prod.snd : Finset W) : Set W) ∧
      s.card ≤ (s.image Prod.fst).card * (s.image Prod.snd).card := by
  refine ⟨hs.image_fst_of_strongProd, hs.image_snd_of_strongProd, ?_⟩
  calc
    s.card ≤ ((s.image Prod.fst) ×ˢ (s.image Prod.snd)).card :=
      Finset.card_le_card Finset.subset_product
    _ = (s.image Prod.fst).card * (s.image Prod.snd).card := Finset.card_product _ _

private lemma card_le_two_of_cliqueFree_three {U : Type*} {P : SimpleGraph U}
    (hP : P.CliqueFree 3) {s : Finset U} (hs : P.IsClique (s : Set U)) : s.card ≤ 2 := by
  by_contra! hlt
  obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  exact hP t ⟨hs.subset (Finset.coe_subset.mpr hts), hcard⟩

private lemma card_le_of_isClique_strongProd_pathGraph {W U : Type*} [Finite W]
    {H : SimpleGraph W} {P : SimpleGraph U} {k : ℕ} (hH : H.treewidth ≤ k) (hP : P.IsPathGraph)
    {s : Finset (W × U)} (hs : (H ⊠ P).IsClique (s : Set (W × U))) : s.card ≤ (k + 1) * 2 := by
  classical
  obtain ⟨hs₁, hs₂, hcard⟩ := hs.image_fst_and_snd_card_of_strongProd
  exact hcard.trans
    (Nat.mul_le_mul ((treewidth_le_iff_hasTreewidthLe.mp hH).card_le_of_isClique hs₁)
      (card_le_two_of_cliqueFree_three hP.cliqueFree_three hs₂))

/-- If a finite graph `H` has `H.treewidth ≤ k`, `P` is a path graph, and `completeGraph (Fin N)`
is contained in `H ⊠ P`, then `N ≤ (k + 1) * 2`. -/
theorem card_le_of_contained_strongProd_pathGraph {W U : Type*} [Finite W]
    {H : SimpleGraph W} {P : SimpleGraph U} {k N : ℕ} (hH : H.treewidth ≤ k) (hP : P.IsPathGraph)
    (hcont : completeGraph (Fin N) ⊑ H ⊠ P) : N ≤ (k + 1) * 2 := by
  obtain ⟨f⟩ := hcont
  have hcl := isNClique_map_copy_top f
  simpa [hcl.card_eq] using card_le_of_isClique_strongProd_pathGraph hH hP hcl.isClique

/-- If a finite graph `H` has `H.treewidth ≤ k`, `P` is a path graph, and `completeGraph (Fin N)`
is contained in `(H ⊠ P) ⊠ completeGraph (Fin c)`, then `N ≤ (k + 1) * 2 * c`. -/
theorem card_le_of_contained_strongProd_pathGraph_completeGraph {W U : Type*} [Finite W]
    {H : SimpleGraph W} {P : SimpleGraph U} {k c N : ℕ} (hH : H.treewidth ≤ k)
    (hP : P.IsPathGraph) (hcont : completeGraph (Fin N) ⊑ (H ⊠ P) ⊠ completeGraph (Fin c)) :
    N ≤ (k + 1) * 2 * c := by
  classical
  obtain ⟨f⟩ := hcont
  let s : Finset ((W × U) × Fin c) := Finset.univ.map f.toEmbedding
  have hcl : ((H ⊠ P) ⊠ completeGraph (Fin c)).IsNClique (Fintype.card (Fin N)) s :=
    isNClique_map_copy_top f
  obtain ⟨hs₁₂, _, hcard⟩ := hcl.isClique.image_fst_and_snd_card_of_strongProd
  have h₁₂ := card_le_of_isClique_strongProd_pathGraph hH hP hs₁₂
  have h₃ : (s.image Prod.snd).card ≤ c := by simpa using Finset.card_le_univ (s.image Prod.snd)
  have hN : N = s.card := by simpa using hcl.card_eq.symm
  exact hN ▸ hcard.trans (Nat.mul_le_mul h₁₂ h₃)

/-- Every complete graph `completeGraph (Fin n)` with `5 ≤ n` fails to be Wagner-planar. -/
theorem not_isWagnerPlanar_completeGraph_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ¬ (completeGraph (Fin n)).IsWagnerPlanar := by
  intro hG
  have hmin : IsMinor (completeGraph (Fin 5)) (completeGraph (Fin n)) :=
    IsMinor.of_injective_of_adj (f := Fin.castLE hn) (Fin.castLE_injective _)
      fun _ _ hne ↦ (Fin.castLE_injective _).ne hne
  exact (isWagnerPlanar_iff (completeGraph (Fin n))).mp hG |>.1 hmin

/-- Sharpness counterexample for the treewidth-`6` product structure bound when Wagner planarity
is dropped: $K_{15}$ cannot be contained in `H ⊠ P` whenever `H.treewidth ≤ 6` and
`P.IsPathGraph`. -/
theorem not_contained_strongProd_pathGraph_completeGraph_fin15 {W U : Type*} [Finite W]
    {H : SimpleGraph W} {P : SimpleGraph U} (hH : H.treewidth ≤ 6) (hP : P.IsPathGraph) :
    ¬ (completeGraph (Fin 15) ⊑ H ⊠ P) := by
  intro hcont; have := card_le_of_contained_strongProd_pathGraph hH hP hcont; omega

/-- Sharpness counterexample for the treewidth-`4` times $K_2$ product structure bound when Wagner
planarity is dropped: $K_{21}$ cannot be contained in `(H ⊠ P) ⊠ completeGraph (Fin 2)` whenever
`H.treewidth ≤ 4` and `P.IsPathGraph`. -/
theorem not_contained_strongProd_pathGraph_completeGraph_two_fin21 {W U : Type*} [Finite W]
    {H : SimpleGraph W} {P : SimpleGraph U} (hH : H.treewidth ≤ 4) (hP : P.IsPathGraph) :
    ¬ (completeGraph (Fin 21) ⊑ (H ⊠ P) ⊠ completeGraph (Fin 2)) := by
  intro hcont; have := card_le_of_contained_strongProd_pathGraph_completeGraph hH hP hcont; omega

/-- Sharpness counterexample for the treewidth-`3` times $K_3$ product structure bound when Wagner
planarity is dropped: $K_{25}$ cannot be contained in `(H ⊠ P) ⊠ completeGraph (Fin 3)` whenever
`H.treewidth ≤ 3` and `P.IsPathGraph`. -/
theorem not_contained_strongProd_pathGraph_completeGraph_three_fin25 {W U : Type*} [Finite W]
    {H : SimpleGraph W} {P : SimpleGraph U} (hH : H.treewidth ≤ 3) (hP : P.IsPathGraph) :
    ¬ (completeGraph (Fin 25) ⊑ (H ⊠ P) ⊠ completeGraph (Fin 3)) := by
  intro hcont; have := card_le_of_contained_strongProd_pathGraph_completeGraph hH hP hcont; omega

/-- Base-case embedding: every simple graph `G` is contained in `G ⊠ pathGraph 1` via
`v ↦ (v, 0)`. -/
theorem contained_strongProd_pathGraph_one {V : Type*} (G : SimpleGraph V) :
    G ⊑ G ⊠ pathGraph 1 := by
  refine ⟨Copy.mk ⟨fun v ↦ (v, (0 : Fin 1)), fun {u v} hadj ↦ ?_⟩ fun u v h ↦ ?_⟩
  · exact strongProd_adj.mpr ⟨fun h ↦ G.ne_of_adj hadj (congrArg Prod.fst h),
      Or.inr hadj, Or.inl rfl⟩
  · exact congrArg Prod.fst h

/-- Unconditional product structure base case (proved under standard Lean axioms): every finite
acyclic simple graph (forest) `G` is contained in `H ⊠ pathGraph n` for a finite graph `H` in the
same universe with `H.treewidth ≤ 1` and `1 ≤ n`. -/
theorem IsAcyclic.exists_strongProd_pathGraph_treewidth_le_one
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (n : ℕ),
      1 ≤ n ∧ H.treewidth ≤ 1 ∧ (G ⊑ H ⊠ pathGraph n) :=
  ⟨V, inferInstance, G, 1, le_rfl, treewidth_le_one_iff_isAcyclic.mpr hG,
    contained_strongProd_pathGraph_one G⟩

end StrongProdCliquesAndSharpness

/-! ### 3. Planar Graph Product Structure Theorems and Consequences -/

section PlanarProductStructure

/-- **Planar Graph Product Structure Theorem — Treewidth `6` Bound** (Torsten Ueckerdt,
David R. Wood, and Wendy Yi, "An improved planar graph product structure theorem",
*Electron. J. Combin.* 29(2):P2.51, 2022, Theorem 1): every finite Wagner-planar simple graph `G`
is contained in `H ⊠ pathGraph n` for some finite graph `H` of treewidth at most `6` and some
path `pathGraph n` with `1 ≤ n`. -/
theorem IsWagnerPlanar.exists_strongProd_pathGraph_treewidth_le_six
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (n : ℕ),
      1 ≤ n ∧ H.treewidth ≤ 6 ∧ (G ⊑ H ⊠ pathGraph n) :=
  PaperLib.ProductStructure.exists_strongProd_pathGraph_treewidth_le_six_proved hG

/-- **Planar Graph Product Structure Theorem — Treewidth `4` Times $K_2$ Bound** (Vida Dujmović,
in Torsten Ueckerdt, David R. Wood, and Wendy Yi, "An improved planar graph product structure
theorem", *Electron. J. Combin.* 29(2):P2.51, 2022, Theorem 3): every finite Wagner-planar simple
graph `G` is contained in `(H ⊠ pathGraph n) ⊠ completeGraph (Fin 2)` for some finite graph `H`
of treewidth at most `4` and some path `pathGraph n` with `1 ≤ n`. -/
theorem IsWagnerPlanar.exists_strongProd_pathGraph_completeGraph_two_treewidth_le_four
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (n : ℕ),
      1 ≤ n ∧ H.treewidth ≤ 4 ∧ (G ⊑ (H ⊠ pathGraph n) ⊠ completeGraph (Fin 2)) :=
  PaperLib.ProductStructure.exists_strongProd_pathGraph_completeGraph_two_treewidth_le_four_proved
    hG

/-- **Planar Graph Product Structure Theorem — Treewidth `3` Times $K_3$ Bound** (Vida Dujmović,
Gwenaël Joret, Piotr Micek, Pat Morin, Torsten Ueckerdt, and David R. Wood, "Planar graphs have
bounded queue-number", *J. ACM* 67(4), Art. 22, 2020, Theorem 15): every finite Wagner-planar
simple graph `G` is contained in `(H ⊠ pathGraph n) ⊠ completeGraph (Fin 3)` for some finite
graph `H` of treewidth at most `3` and some path `pathGraph n` with `1 ≤ n`. -/
theorem IsWagnerPlanar.exists_strongProd_pathGraph_completeGraph_three_treewidth_le_three
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (n : ℕ),
      1 ≤ n ∧ H.treewidth ≤ 3 ∧ (G ⊑ (H ⊠ pathGraph n) ⊠ completeGraph (Fin 3)) := by
  open PaperLib.ProductStructure in
  exact exists_strongProd_pathGraph_completeGraph_three_treewidth_le_three_proved hG

private def uliftPathGraph (n : ℕ) : SimpleGraph (ULift.{u} (Fin n)) :=
  (pathGraph n).comap Equiv.ulift

private def uliftPathGraphIso (n : ℕ) : uliftPathGraph.{u} n ≃g pathGraph n :=
  Iso.comap Equiv.ulift (pathGraph n)

private lemma isPathGraph_uliftPathGraph {n : ℕ} (hn : 1 ≤ n) :
    (uliftPathGraph.{u} n).IsPathGraph :=
  ⟨n, hn, ⟨uliftPathGraphIso.{u} n⟩⟩

/-- Every finite Wagner-planar simple graph `G` in `Type u` is contained in `H ⊠ P` for finite
graphs `H` and `P` in `Type u` satisfying `H.treewidth ≤ 6` and `P.IsPathGraph`. -/
theorem IsWagnerPlanar.exists_strongProd_isPathGraph_treewidth_le_six
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W)
      (U : Type u) (_ : Finite U) (P : SimpleGraph U),
      H.treewidth ≤ 6 ∧ P.IsPathGraph ∧ (G ⊑ H ⊠ P) := by
  obtain ⟨W, hW, H, n, hn, htw, hcont⟩ := hG.exists_strongProd_pathGraph_treewidth_le_six
  refine ⟨W, hW, H, ULift.{u} (Fin n), inferInstance, uliftPathGraph.{u} n, htw,
    isPathGraph_uliftPathGraph hn, ?_⟩
  exact (isContained_congr_right
    (Iso.strongProdCongr Iso.refl (uliftPathGraphIso.{u} n).symm)).mp hcont

/-- Every finite Wagner-planar simple graph `G` in `Type u` is contained in
`(H ⊠ P) ⊠ completeGraph (Fin 2)` for finite graphs `H` and `P` in `Type u` satisfying
`H.treewidth ≤ 4` and `P.IsPathGraph`. -/
theorem IsWagnerPlanar.exists_strongProd_isPathGraph_completeGraph_two_treewidth_le_four
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W)
      (U : Type u) (_ : Finite U) (P : SimpleGraph U),
      H.treewidth ≤ 4 ∧ P.IsPathGraph ∧ (G ⊑ (H ⊠ P) ⊠ completeGraph (Fin 2)) := by
  obtain ⟨W, hW, H, n, hn, htw, hcont⟩ :=
    hG.exists_strongProd_pathGraph_completeGraph_two_treewidth_le_four
  refine ⟨W, hW, H, ULift.{u} (Fin n), inferInstance, uliftPathGraph.{u} n, htw,
    isPathGraph_uliftPathGraph hn, ?_⟩
  have e : (H ⊠ pathGraph n) ⊠ completeGraph (Fin 2) ≃g
      (H ⊠ uliftPathGraph.{u} n) ⊠ completeGraph (Fin 2) :=
    Iso.strongProdCongr (Iso.strongProdCongr Iso.refl (uliftPathGraphIso.{u} n).symm) Iso.refl
  exact (isContained_congr_right e).mp hcont

/-- Every finite Wagner-planar simple graph `G` in `Type u` is contained in
`(H ⊠ P) ⊠ completeGraph (Fin 3)` for finite graphs `H` and `P` in `Type u` satisfying
`H.treewidth ≤ 3` and `P.IsPathGraph`. -/
theorem IsWagnerPlanar.exists_strongProd_isPathGraph_completeGraph_three_treewidth_le_three
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W)
      (U : Type u) (_ : Finite U) (P : SimpleGraph U),
      H.treewidth ≤ 3 ∧ P.IsPathGraph ∧ (G ⊑ (H ⊠ P) ⊠ completeGraph (Fin 3)) := by
  obtain ⟨W, hW, H, n, hn, htw, hcont⟩ :=
    hG.exists_strongProd_pathGraph_completeGraph_three_treewidth_le_three
  refine ⟨W, hW, H, ULift.{u} (Fin n), inferInstance, uliftPathGraph.{u} n, htw,
    isPathGraph_uliftPathGraph hn, ?_⟩
  have e : (H ⊠ pathGraph n) ⊠ completeGraph (Fin 3) ≃g
      (H ⊠ uliftPathGraph.{u} n) ⊠ completeGraph (Fin 3) :=
    Iso.strongProdCongr (Iso.strongProdCongr Iso.refl (uliftPathGraphIso.{u} n).symm) Iso.refl
  exact (isContained_congr_right e).mp hcont

/-- Every finite topologically planar simple graph `G` in `Type u` is contained in `H ⊠ P` for
finite graphs `H` and `P` in `Type u` satisfying `H.treewidth ≤ 6` and `P.IsPathGraph`. -/
theorem IsTopologicallyPlanar.exists_strongProd_isPathGraph_treewidth_le_six
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W)
      (U : Type u) (_ : Finite U) (P : SimpleGraph U),
      H.treewidth ≤ 6 ∧ P.IsPathGraph ∧ (G ⊑ H ⊠ P) :=
  hG.isWagnerPlanar.exists_strongProd_isPathGraph_treewidth_le_six

/-- Every finite topologically planar simple graph `G` in `Type u` is contained in
`(H ⊠ P) ⊠ completeGraph (Fin 2)` for finite graphs `H` and `P` in `Type u` satisfying
`H.treewidth ≤ 4` and `P.IsPathGraph`. -/
theorem IsTopologicallyPlanar.exists_strongProd_isPathGraph_completeGraph_two_treewidth_le_four
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W)
      (U : Type u) (_ : Finite U) (P : SimpleGraph U),
      H.treewidth ≤ 4 ∧ P.IsPathGraph ∧ (G ⊑ (H ⊠ P) ⊠ completeGraph (Fin 2)) :=
  hG.isWagnerPlanar.exists_strongProd_isPathGraph_completeGraph_two_treewidth_le_four

/-- Every finite topologically planar simple graph `G` in `Type u` is contained in
`(H ⊠ P) ⊠ completeGraph (Fin 3)` for finite graphs `H` and `P` in `Type u` satisfying
`H.treewidth ≤ 3` and `P.IsPathGraph`. -/
theorem IsTopologicallyPlanar.exists_strongProd_isPathGraph_completeGraph_three_treewidth_le_three
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W)
      (U : Type u) (_ : Finite U) (P : SimpleGraph U),
      H.treewidth ≤ 3 ∧ P.IsPathGraph ∧ (G ⊑ (H ⊠ P) ⊠ completeGraph (Fin 3)) :=
  hG.isWagnerPlanar.exists_strongProd_isPathGraph_completeGraph_three_treewidth_le_three

end PlanarProductStructure

end SimpleGraph
