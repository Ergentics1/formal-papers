module

public import PaperLib.Combinatorics.GeneralPosition.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Metric Characterizations, Isometric Covers, Partitions, and Bipartite General Position

This module develops structural and metric characterizations of general position sets in simple
graphs, the isometric-cover upper bound, component-partition characterizations, bipartite
independence, and isometric embeddings into Cartesian products and cycles:

1. **Metric characterizations (`SimpleGraph.isPositionable_iff_edist_ne`,
   `SimpleGraph.Preconnected.isGeneralPositionSet_iff_dist_lt`)**:
   equivalence between `IsPositionable` / `IsGeneralPositionSet` and avoidance of triangle
   equality in `edist` (and `dist` on reachable/preconnected graphs).
2. **Isometric maps and covers (`SimpleGraph.generalPositionNumber_le_of_forall_edist_eq`,
   `SimpleGraph.generalPositionNumber_le_sum_of_isometricCover`)**:
   preservation of general position sets along distance-preserving maps and isometric subgraphs,
   and the isometric-cover inequality $\mathrm{gp}(G) \le \sum_i \mathrm{gp}(H_i)$.
3. **Component-partition characterization and bipartite graphs
   (`SimpleGraph.IsDistanceConstantPartition`, `SimpleGraph.IsIntransitiveDistancePartition`,
   `SimpleGraph.Connected.isGeneralPositionSet_iff_isClique_and_isIntransitiveDistancePartition`,
   `SimpleGraph.Connected.isIndepSet_of_isBipartite_of_three_le_ncard`)**:
   characterization of general position sets in connected graphs via clique components forming an
   intransitive distance-constant partition, independence of general position sets of size at least
   `3` in connected bipartite graphs, and a disconnected sharpness counterexample $K_2 \sqcup K_1$.
4. **Product-layer and cycle-arc isometries
   (`SimpleGraph.edist_boxProdLeft`, `SimpleGraph.edist_prod_map_of_edist_eq`,
   `SimpleGraph.edist_induce_prod_of_edist_eq`, `SimpleGraph.isConvexSet_Icc_pathGraph`,
   `SimpleGraph.edist_pathGraph_cycleGraph_add`)**:
   isometricity of layers and Cartesian products of isometric maps/subsets, convexity of intervals
   in `pathGraph n`, and isometric embeddings of paths of order $m \le \lfloor s/2 \rfloor + 1$ into
   `cycleGraph s`.

## Main declarations

- **Metric characterizations**: `SimpleGraph.isPositionable_of_not_reachable`,
  `SimpleGraph.isPositionable_iff_edist_ne`, `SimpleGraph.isPositionable_iff_dist_ne`,
  `SimpleGraph.Preconnected.isPositionable_iff_dist_ne`,
  `SimpleGraph.Preconnected.isPositionable_iff_dist_lt`,
  `SimpleGraph.isGeneralPositionSet_iff_edist_ne`,
  `SimpleGraph.Preconnected.isGeneralPositionSet_iff_dist_ne`,
  `SimpleGraph.Preconnected.isGeneralPositionSet_iff_dist_lt`,
  `SimpleGraph.Preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt`.
- **Isometric embeddings & covers**: `SimpleGraph.isPositionable_preimage_of_forall_edist_eq`,
  `SimpleGraph.isGeneralPositionSet_image_iff_of_forall_edist_eq`,
  `SimpleGraph.isGeneralPositionSet_preimage_of_forall_edist_eq`,
  `SimpleGraph.generalPositionNumber_le_of_forall_edist_eq`,
  `SimpleGraph.Subgraph.isGeneralPositionSet_preimage_of_edist_eq`,
  `SimpleGraph.Subgraph.ncard_inter_le_generalPositionNumber_of_edist_eq`,
  `SimpleGraph.ncard_inter_le_generalPositionNumber_of_edist_eq`,
  `SimpleGraph.generalPositionNumber_le_sum_of_isometricCover`,
  `SimpleGraph.generalPositionNumber_le_sum_of_isometricSet_cover`.
- **Partitions & bipartite graphs**: `SimpleGraph.inducedComponentPartition`,
  `SimpleGraph.inducedComponentPartition_def`, `SimpleGraph.mem_inducedComponentPartition_iff`,
  `SimpleGraph.IsDistanceConstantPartition`, `SimpleGraph.isDistanceConstantPartition_def`,
  `SimpleGraph.isDistanceConstantPartition_iff`, `SimpleGraph.IsIntransitiveDistancePartition`,
  `SimpleGraph.isIntransitiveDistancePartition_def`,
  `SimpleGraph.isIntransitiveDistancePartition_iff`,
  `SimpleGraph.Connected.isGeneralPositionSet_iff_isClique_and_isIntransitiveDistancePartition`,
  `SimpleGraph.Connected.isIndepSet_of_isBipartite_of_three_le_ncard`,
  `SimpleGraph.Connected.isIndepSet_of_isBipartite_of_three_le_generalPositionNumber`,
  `SimpleGraph.exists_isBipartite_disconnected_three_le_not_isIndepSet`.
- **Product & cycle isometries**: `SimpleGraph.Reachable.dist_boxProd_eq`,
  `SimpleGraph.Connected.dist_boxProd_eq`, `SimpleGraph.edist_boxProdLeft`,
  `SimpleGraph.edist_boxProdRight`, `SimpleGraph.edist_prod_map_of_edist_eq`,
  `SimpleGraph.induceProdIsoBoxProd`, `SimpleGraph.induceProdIsoBoxProd_apply`,
  `SimpleGraph.induceProdIsoBoxProd_symm_apply`, `SimpleGraph.edist_induce_prod_of_edist_eq`,
  `SimpleGraph.isConvexSet_Icc_pathGraph`, `SimpleGraph.edist_induce_Icc_pathGraph`,
  `SimpleGraph.edist_pathGraph_cycleGraph_add`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Metric Characterizations of General Position -/

section MetricChar

variable {V : Type*} {G : SimpleGraph V}

/-- Unreachable pairs are vacuously `X`-positionable for every subset `X`. -/
theorem isPositionable_of_not_reachable {X : Set V} {u v : V} (h : ¬ G.Reachable u v) :
    G.IsPositionable X u v :=
  fun p ↦ (h ⟨p⟩).elim

/-- For reachable vertices `u` and `v`, `u` and `v` are `X`-positionable iff no vertex
`x ∈ X \ {u, v}` satisfies `G.edist u v = G.edist u x + G.edist x v`. -/
theorem isPositionable_iff_edist_ne {X : Set V} {u v : V} (hr : G.Reachable u v) :
    G.IsPositionable X u v ↔
      ∀ x ∈ X, x ≠ u → x ≠ v → G.edist u v ≠ G.edist u x + G.edist x v := by
  rw [isPositionable_iff_walk]
  refine ⟨fun h x hxX hxu hxv hsum ↦ ?_, fun h p hlen x hxsupp hxX ↦ ?_⟩
  · have hne_uv : G.edist u v ≠ ⊤ := edist_ne_top_iff_reachable.mpr hr
    have hne_ux : G.edist u x ≠ ⊤ := fun ht ↦ hne_uv (by simp [hsum, ht])
    have hne_xv : G.edist x v ≠ ⊤ := fun ht ↦ hne_uv (by simp [hsum, ht])
    obtain ⟨p₁, hp₁⟩ := exists_walk_of_edist_ne_top hne_ux
    obtain ⟨p₂, hp₂⟩ := exists_walk_of_edist_ne_top hne_xv
    have hlen : ((p₁.append p₂).length : ℕ∞) = G.edist u v := by
      rw [Walk.length_append, Nat.cast_add, hp₁, hp₂, ← hsum]
    have hmem : x ∈ (p₁.append p₂).support :=
      (Walk.mem_support_append_iff p₁ p₂).mpr (Or.inl p₁.end_mem_support)
    rcases h (p₁.append p₂) hlen x hmem hxX with rfl | rfl
    · exact hxu rfl
    · exact hxv rfl
  · by_contra hne
    push Not at hne
    obtain ⟨p₁, p₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hxsupp
    have hsum : G.edist u v = G.edist u x + G.edist x v := by
      refine le_antisymm G.edist_triangle ?_
      calc G.edist u x + G.edist x v
          ≤ (p₁.length : ℕ∞) + (p₂.length : ℕ∞) := add_le_add (edist_le p₁) (edist_le p₂)
        _ = ((p₁.append p₂).length : ℕ∞) := by rw [Walk.length_append, Nat.cast_add]
        _ = G.edist u v := hlen
    exact h x hxX hne.1 hne.2 hsum

/-- Integer-distance characterization of `X`-positionability for reachable pairs, guarding
reachability through intermediate vertices. -/
theorem isPositionable_iff_dist_ne {X : Set V} {u v : V} (hr : G.Reachable u v) :
    G.IsPositionable X u v ↔
      ∀ x ∈ X, x ≠ u → x ≠ v → G.Reachable u x → G.Reachable x v →
        G.dist u v ≠ G.dist u x + G.dist x v := by
  rw [isPositionable_iff_edist_ne hr]
  refine ⟨fun h x hxX hxu hxv hux hxvR heq ↦ ?_, fun h x hxX hxu hxv heq ↦ ?_⟩
  · apply h x hxX hxu hxv
    rw [← hr.coe_dist_eq_edist, ← hux.coe_dist_eq_edist, ← hxvR.coe_dist_eq_edist,
      ← Nat.cast_add, heq]
  · have hne_uv : G.edist u v ≠ ⊤ := edist_ne_top_iff_reachable.mpr hr
    have hux : G.Reachable u x :=
      reachable_of_edist_ne_top (fun ht ↦ hne_uv (by simp [heq, ht]))
    have hxvR : G.Reachable x v :=
      reachable_of_edist_ne_top (fun ht ↦ hne_uv (by simp [heq, ht]))
    apply h x hxX hxu hxv hux hxvR
    rw [← hr.coe_dist_eq_edist, ← hux.coe_dist_eq_edist, ← hxvR.coe_dist_eq_edist,
      ← Nat.cast_add] at heq
    exact Nat.cast_injective heq

/-- In a preconnected graph, `u` and `v` are `X`-positionable iff no vertex `x ∈ X \ {u, v}`
satisfies `G.dist u v = G.dist u x + G.dist x v`. -/
theorem Preconnected.isPositionable_iff_dist_ne (hG : G.Preconnected) {X : Set V} {u v : V} :
    G.IsPositionable X u v ↔
      ∀ x ∈ X, x ≠ u → x ≠ v → G.dist u v ≠ G.dist u x + G.dist x v := by
  rw [SimpleGraph.isPositionable_iff_dist_ne (hG u v)]
  refine ⟨fun h x hx hxu hxv ↦ h x hx hxu hxv (hG u x) (hG x v),
    fun h x hx hxu hxv _ _ ↦ h x hx hxu hxv⟩

/-- In a preconnected graph, `u` and `v` are `X`-positionable iff `G.dist u v < G.dist u x +
G.dist x v` for every `x ∈ X \ {u, v}`. -/
theorem Preconnected.isPositionable_iff_dist_lt (hG : G.Preconnected) {X : Set V} {u v : V} :
    G.IsPositionable X u v ↔
      ∀ x ∈ X, x ≠ u → x ≠ v → G.dist u v < G.dist u x + G.dist x v := by
  rw [hG.isPositionable_iff_dist_ne]
  refine ⟨fun h x hx hxu hxv ↦ lt_of_le_of_ne ((hG u x).dist_triangle_left v) (h x hx hxu hxv),
    fun h x hx hxu hxv ↦ Nat.ne_of_lt (h x hx hxu hxv)⟩

/-- Extended-distance characterization of `SimpleGraph.IsGeneralPositionSet`. -/
theorem isGeneralPositionSet_iff_edist_ne {X : Set V} :
    G.IsGeneralPositionSet X ↔
      ∀ ⦃u v x : V⦄, u ∈ X → v ∈ X → x ∈ X → G.Reachable u v → x ≠ u → x ≠ v →
        G.edist u v ≠ G.edist u x + G.edist x v := by
  refine ⟨fun h u v x hu hv hx hr hxu hxv ↦ ?_, fun h u v hu hv ↦ ?_⟩
  · exact (isPositionable_iff_edist_ne hr).mp (h hu hv) x hx hxu hxv
  · by_cases hr : G.Reachable u v
    · exact (isPositionable_iff_edist_ne hr).mpr fun x hx hxu hxv ↦ h hu hv hx hr hxu hxv
    · exact isPositionable_of_not_reachable hr

/-- In a preconnected graph, `X` is a general position set iff `G.dist u v ≠ G.dist u x +
G.dist x v` for all `u, v, x ∈ X` with `x ≠ u` and `x ≠ v`. -/
theorem Preconnected.isGeneralPositionSet_iff_dist_ne (hG : G.Preconnected) {X : Set V} :
    G.IsGeneralPositionSet X ↔
      ∀ ⦃u v x : V⦄, u ∈ X → v ∈ X → x ∈ X → x ≠ u → x ≠ v →
        G.dist u v ≠ G.dist u x + G.dist x v := by
  refine ⟨fun h u v x hu hv hx ↦ (hG.isPositionable_iff_dist_ne).mp (h hu hv) x hx, ?_⟩
  exact fun h u v hu hv ↦ hG.isPositionable_iff_dist_ne.mpr fun x hx ↦ h hu hv hx

/-- In a preconnected graph, `X` is a general position set iff `G.dist u v < G.dist u x +
G.dist x v` for all `u, v, x ∈ X` with `x ≠ u` and `x ≠ v`. -/
theorem Preconnected.isGeneralPositionSet_iff_dist_lt (hG : G.Preconnected) {X : Set V} :
    G.IsGeneralPositionSet X ↔
      ∀ ⦃u v x : V⦄, u ∈ X → v ∈ X → x ∈ X → x ≠ u → x ≠ v →
        G.dist u v < G.dist u x + G.dist x v := by
  rw [hG.isGeneralPositionSet_iff_dist_ne]
  refine ⟨fun h u v x hu hv hx hxu hxv ↦ ?_, fun h u v x hu hv hx hxu hxv ↦ ?_⟩
  · exact lt_of_le_of_ne ((hG u x).dist_triangle_left v) (h hu hv hx hxu hxv)
  · exact Nat.ne_of_lt (h hu hv hx hxu hxv)

/-- In a preconnected graph, `X` is a general position set iff `G.dist u v < G.dist u x +
G.dist x v` for all pairwise distinct `u, v, x ∈ X`. -/
theorem Preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt (hG : G.Preconnected)
    {X : Set V} :
    G.IsGeneralPositionSet X ↔
      ∀ ⦃u v x : V⦄, u ∈ X → v ∈ X → x ∈ X → u ≠ v → u ≠ x → v ≠ x →
        G.dist u v < G.dist u x + G.dist x v := by
  rw [hG.isGeneralPositionSet_iff_dist_lt]
  refine ⟨fun h u v x hu hv hx _ hux hvx ↦ h hu hv hx hux.symm hvx.symm, ?_⟩
  intro h u v x hu hv hx hxu hxv
  rcases eq_or_ne u v with rfl | huv
  · rw [dist_self]
    have hpos : 0 < G.dist u x := (hG u x).pos_dist_of_ne hxu.symm
    omega
  · exact h hu hv hx huv hxu.symm hxv.symm

end MetricChar

/-! ### 2. Isometric Embeddings and Isometric Cover Bound -/

section IsometricCover

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma injective_of_forall_edist_eq {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v)) :
    Function.Injective f := fun u v huv ↦ by
  rw [← G.edist_eq_zero_iff, hf u v, huv, H.edist_self]

private lemma reachable_iff_of_forall_edist_eq {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v)) {u v : V} :
    G.Reachable u v ↔ H.Reachable (f u) (f v) := by
  rw [← edist_ne_top_iff_reachable, ← edist_ne_top_iff_reachable, hf u v]

/-- Pulling back `X : Set W` along an isometric map `f : V → W` preserves positionability. -/
theorem isPositionable_preimage_of_forall_edist_eq {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v))
    {X : Set W} {u v : V} (h : H.IsPositionable X (f u) (f v)) :
    G.IsPositionable (f ⁻¹' X) u v := by
  by_cases hr : G.Reachable u v
  · rw [isPositionable_iff_edist_ne hr]
    have hrH : H.Reachable (f u) (f v) := (reachable_iff_of_forall_edist_eq hf).mp hr
    have hH := (isPositionable_iff_edist_ne hrH).mp h
    have hinj := injective_of_forall_edist_eq hf
    intro x hx hxu hxv
    rw [hf u v, hf u x, hf x v]
    exact hH (f x) hx (fun heq ↦ hxu (hinj heq)) (fun heq ↦ hxv (hinj heq))
  · exact isPositionable_of_not_reachable hr

/-- Isometric maps preserve and reflect general position sets under direct image. -/
theorem isGeneralPositionSet_image_iff_of_forall_edist_eq {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v)) {Y : Set V} :
    H.IsGeneralPositionSet (f '' Y) ↔ G.IsGeneralPositionSet Y := by
  rw [isGeneralPositionSet_iff_edist_ne, isGeneralPositionSet_iff_edist_ne]
  have hinj := injective_of_forall_edist_eq hf
  refine ⟨fun h u v x hu hv hx hr hxu hxv ↦ ?_, fun h a b c ha hb hc hr hca hcb ↦ ?_⟩
  · rw [hf u v, hf u x, hf x v]
    exact h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨x, hx, rfl⟩
      ((reachable_iff_of_forall_edist_eq hf).mp hr)
      (fun heq ↦ hxu (hinj heq)) (fun heq ↦ hxv (hinj heq))
  · rcases ha with ⟨u, hu, rfl⟩
    rcases hb with ⟨v, hv, rfl⟩
    rcases hc with ⟨x, hx, rfl⟩
    rw [← hf u v, ← hf u x, ← hf x v]
    exact h hu hv hx ((reachable_iff_of_forall_edist_eq hf).mpr hr)
      (fun heq ↦ hca (congrArg f heq)) (fun heq ↦ hcb (congrArg f heq))

/-- Preimages of general position sets under isometric graph maps are general position sets. -/
theorem isGeneralPositionSet_preimage_of_forall_edist_eq {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v))
    {X : Set W} (hX : H.IsGeneralPositionSet X) :
    G.IsGeneralPositionSet (f ⁻¹' X) :=
  (isGeneralPositionSet_image_iff_of_forall_edist_eq hf).mp
    (hX.subset (Set.image_preimage_subset f X))

/-- If `G` admits an isometric map into a finite graph `H`, then
`G.generalPositionNumber ≤ H.generalPositionNumber`. -/
theorem generalPositionNumber_le_of_forall_edist_eq [Finite W] {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v)) :
    G.generalPositionNumber ≤ H.generalPositionNumber := by
  have hinj := injective_of_forall_edist_eq hf
  have _ : Finite V := Finite.of_injective f hinj
  obtain ⟨S, hS, hcard⟩ := G.exists_isGeneralPositionSet_ncard_eq
  rw [← hcard, ← Set.ncard_image_of_injective S hinj]
  have himg := (isGeneralPositionSet_image_iff_of_forall_edist_eq hf).mpr hS
  exact himg.ncard_le_generalPositionNumber

/-- Preimages of general position sets in an isometric subgraph are general position sets in the
subgraph. -/
private theorem Subgraph.isGeneralPositionSet_preimage_of_edist_eq {K : G.Subgraph}
    (hK : ∀ u v : K.verts, K.coe.edist u v = G.edist u.1 v.1)
    {X : Set V} (hX : G.IsGeneralPositionSet X) :
    K.coe.IsGeneralPositionSet (Subtype.val ⁻¹' X) :=
  isGeneralPositionSet_preimage_of_forall_edist_eq hK hX

/-- Any general position set `X` intersects an isometric subgraph `K` in at most
`K.coe.generalPositionNumber` vertices. -/
theorem Subgraph.ncard_inter_le_generalPositionNumber_of_edist_eq [Finite V] {K : G.Subgraph}
    (hK : ∀ u v : K.verts, K.coe.edist u v = G.edist u.1 v.1)
    {X : Set V} (hX : G.IsGeneralPositionSet X) :
    (X ∩ K.verts).ncard ≤ K.coe.generalPositionNumber := by
  have himg : (Subtype.val '' (Subtype.val ⁻¹' X : Set K.verts) : Set V) = X ∩ K.verts := by
    ext v
    simp [and_comm]
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (K.isGeneralPositionSet_preimage_of_edist_eq hK hX).ncard_le_generalPositionNumber

/-- Any general position set `X` intersects an isometric subset `S` in at most
`(G.induce S).generalPositionNumber` vertices. -/
theorem ncard_inter_le_generalPositionNumber_of_edist_eq [Finite V] {S : Set V}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1)
    {X : Set V} (hX : G.IsGeneralPositionSet X) :
    (X ∩ S).ncard ≤ (G.induce S).generalPositionNumber := by
  have himg : (Subtype.val '' (Subtype.val ⁻¹' X : Set S) : Set V) = X ∩ S := by
    ext v
    simp [and_comm]
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (isGeneralPositionSet_preimage_of_forall_edist_eq hS hX).ncard_le_generalPositionNumber

/-- **Isometric Cover Bound**: if a finite graph `G` is covered by isometric subgraphs
`H i` (`i : ι`), then `G.generalPositionNumber ≤ ∑ i, (H i).coe.generalPositionNumber`. -/
theorem generalPositionNumber_le_sum_of_isometricCover [Finite V] (G : SimpleGraph V)
    {ι : Type*} [Fintype ι] (H : ι → G.Subgraph)
    (hiso : ∀ i, ∀ u v : (H i).verts, (H i).coe.edist u v = G.edist u.1 v.1)
    (hcov : (⋃ i : ι, (H i).verts) = Set.univ) :
    G.generalPositionNumber ≤ ∑ i : ι, (H i).coe.generalPositionNumber := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨X, hX, hcard⟩ := G.exists_isGeneralPositionSet_ncard_eq
  let Xf : Finset V := X.toFinite.toFinset
  have hXf : (Xf : Set V) = X := X.toFinite.coe_toFinset
  have hsub : Xf ⊆ Finset.univ.biUnion fun i : ι ↦ Xf ∩ ((H i).verts.toFinite.toFinset) := by
    intro v hv
    have hvU : v ∈ ⋃ i : ι, (H i).verts := hcov ▸ Set.mem_univ v
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hvU
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hv, ((H i).verts.toFinite.mem_toFinset).mpr hi⟩⟩
  calc G.generalPositionNumber
      = X.ncard := hcard.symm
    _ = Xf.card := by rw [← hXf, Set.ncard_coe_finset]
    _ ≤ (Finset.univ.biUnion fun i : ι ↦ Xf ∩ (H i).verts.toFinite.toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : ι, (Xf ∩ (H i).verts.toFinite.toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ i : ι, (H i).coe.generalPositionNumber := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcoe : ((Xf ∩ (H i).verts.toFinite.toFinset : Finset V) : Set V) =
            X ∩ (H i).verts := by
          ext v
          simp [Xf]
        rw [← Set.ncard_coe_finset, hcoe]
        exact (H i).ncard_inter_le_generalPositionNumber_of_edist_eq (hiso i) hX

private def induceTopIsoInduce (G : SimpleGraph V) (S : Set V) :
    ((⊤ : G.Subgraph).induce S).coe ≃g G.induce S where
  toFun p := ⟨p.1, p.2⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := ⟨fun h ↦ ⟨a.2, b.2, h⟩, fun h ↦ h.2.2⟩

/-- Isometric-cover bound formulated for an indexed cover by isometric vertex subsets. -/
theorem generalPositionNumber_le_sum_of_isometricSet_cover [Finite V] (G : SimpleGraph V)
    {ι : Type*} [Fintype ι] (S : ι → Set V)
    (hiso : ∀ i, ∀ u v : S i, (G.induce (S i)).edist u v = G.edist u.1 v.1)
    (hcov : (⋃ i : ι, S i) = Set.univ) :
    G.generalPositionNumber ≤ ∑ i : ι, (G.induce (S i)).generalPositionNumber := by
  let H : ι → G.Subgraph := fun i ↦ (⊤ : G.Subgraph).induce (S i)
  have hHis : ∀ i, ∀ u v : (H i).verts, (H i).coe.edist u v = G.edist u.1 v.1 := by
    intro i u v
    let e : (H i).coe ≃g G.induce (S i) := induceTopIsoInduce G (S i)
    calc (H i).coe.edist u v
        = (G.induce (S i)).edist (e u) (e v) := (e.edist_eq u v).symm
      _ = G.edist (e u).1 (e v).1 := hiso i (e u) (e v)
      _ = G.edist u.1 v.1 := rfl
  have hHcov : (⋃ i : ι, (H i).verts) = Set.univ := by simpa [H] using hcov
  refine (G.generalPositionNumber_le_sum_of_isometricCover H hHis hHcov).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (induceTopIsoInduce G (S i)).generalPositionNumber_eq

end IsometricCover

/-! ### 3. Component-Partition Characterization and Bipartite Independence -/

section PartitionAndBipartite

variable {V : Type*} {G : SimpleGraph V}

/-- The partition of `S : Set V` into the vertex sets of the connected components of
`G.induce S`. -/
@[expose] def inducedComponentPartition (G : SimpleGraph V) (S : Set V) : Set (Set V) :=
  Set.range fun c : (G.induce S).ConnectedComponent ↦ (Subtype.val '' c.supp : Set V)

/-- Definitional expansion of `SimpleGraph.inducedComponentPartition`. -/
lemma inducedComponentPartition_def (G : SimpleGraph V) (S : Set V) :
    G.inducedComponentPartition S =
      Set.range fun c : (G.induce S).ConnectedComponent ↦ (Subtype.val '' c.supp : Set V) :=
  rfl

/-- Membership characterization for `SimpleGraph.inducedComponentPartition`. -/
@[simp, grind =]
theorem mem_inducedComponentPartition_iff {S A : Set V} :
    A ∈ G.inducedComponentPartition S ↔
      ∃ c : (G.induce S).ConnectedComponent, Subtype.val '' c.supp = A :=
  Iff.rfl

private lemma inducedComponentPartition_isPartition (G : SimpleGraph V) (S : Set V) :
    (∀ A ∈ G.inducedComponentPartition S, A.Nonempty) ∧
      (G.inducedComponentPartition S).PairwiseDisjoint id ∧
      ⋃₀ (G.inducedComponentPartition S) = S := by
  refine ⟨?_, ?_, ?_⟩
  · rintro A ⟨c, rfl⟩
    obtain ⟨v, hv⟩ := c.nonempty_supp
    exact ⟨v.1, v, hv, rfl⟩
  · rintro A ⟨c₁, rfl⟩ B ⟨c₂, rfl⟩ hne
    rw [Function.onFun, id_def, Set.disjoint_left]
    rintro x ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
    obtain rfl : u₁ = u₂ := Subtype.ext heq.symm
    have hcc : c₁ = c₂ := ConnectedComponent.eq_of_common_vertex hu₁ hu₂
    exact hne (congrArg (fun c ↦ Subtype.val '' c.supp) hcc)
  · ext v
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨A, ⟨c, rfl⟩, u, _, rfl⟩
      exact u.2
    · let c := (G.induce S).connectedComponentMk ⟨v, hv⟩
      exact ⟨Subtype.val '' c.supp, ⟨c, rfl⟩, ⟨v, hv⟩, rfl, rfl⟩

/-- A family `P : Set (Set V)` is a *distance-constant partition* of `S : Set V` in `G` if `P`
partitions `S` into nonempty pairwise disjoint parts such that `G.edist u v` depends only on the
parts containing `u` and `v` for distinct parts. -/
def IsDistanceConstantPartition (G : SimpleGraph V) (S : Set V) (P : Set (Set V)) : Prop :=
  ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S) ∧
    ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
      ∀ ⦃u₁ u₂ v₁ v₂ : V⦄, u₁ ∈ A → u₂ ∈ A → v₁ ∈ B → v₂ ∈ B →
        G.edist u₁ v₁ = G.edist u₂ v₂

/-- Definitional expansion of `SimpleGraph.IsDistanceConstantPartition`. -/
lemma isDistanceConstantPartition_def (G : SimpleGraph V) (S : Set V) (P : Set (Set V)) :
    G.IsDistanceConstantPartition S P ↔
      ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S) ∧
        ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
          ∀ ⦃u₁ u₂ v₁ v₂ : V⦄, u₁ ∈ A → u₂ ∈ A → v₁ ∈ B → v₂ ∈ B →
            G.edist u₁ v₁ = G.edist u₂ v₂ :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsDistanceConstantPartition`. -/
@[simp, grind =]
theorem isDistanceConstantPartition_iff {S : Set V} {P : Set (Set V)} :
    G.IsDistanceConstantPartition S P ↔
      ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S) ∧
        ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
          ∀ ⦃u₁ u₂ v₁ v₂ : V⦄, u₁ ∈ A → u₂ ∈ A → v₁ ∈ B → v₂ ∈ B →
            G.edist u₁ v₁ = G.edist u₂ v₂ :=
  Iff.rfl

/-- A distance-constant partition `P` of `S` in `G` is *intransitive* if no three distinct parts
`A, B, C ∈ P` satisfy `G.edist a c = G.edist a b + G.edist b c` for representatives
`a ∈ A`, `b ∈ B`, `c ∈ C`. -/
def IsIntransitiveDistancePartition (G : SimpleGraph V) (S : Set V) (P : Set (Set V)) : Prop :=
  G.IsDistanceConstantPartition S P ∧
    ∀ ⦃A B C : Set V⦄, A ∈ P → B ∈ P → C ∈ P → A ≠ B → B ≠ C → A ≠ C →
      ∀ ⦃a b c : V⦄, a ∈ A → b ∈ B → c ∈ C →
        G.edist a c ≠ G.edist a b + G.edist b c

/-- Definitional expansion of `SimpleGraph.IsIntransitiveDistancePartition`. -/
lemma isIntransitiveDistancePartition_def (G : SimpleGraph V) (S : Set V) (P : Set (Set V)) :
    G.IsIntransitiveDistancePartition S P ↔
      G.IsDistanceConstantPartition S P ∧
        ∀ ⦃A B C : Set V⦄, A ∈ P → B ∈ P → C ∈ P → A ≠ B → B ≠ C → A ≠ C →
          ∀ ⦃a b c : V⦄, a ∈ A → b ∈ B → c ∈ C →
            G.edist a c ≠ G.edist a b + G.edist b c :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsIntransitiveDistancePartition`. -/
@[simp, grind =]
theorem isIntransitiveDistancePartition_iff {S : Set V} {P : Set (Set V)} :
    G.IsIntransitiveDistancePartition S P ↔
      G.IsDistanceConstantPartition S P ∧
        ∀ ⦃A B C : Set V⦄, A ∈ P → B ∈ P → C ∈ P → A ≠ B → B ≠ C → A ≠ C →
          ∀ ⦃a b c : V⦄, a ∈ A → b ∈ B → c ∈ C →
            G.edist a c ≠ G.edist a b + G.edist b c :=
  Iff.rfl

private lemma isClique_component_of_isGeneralPositionSet {S : Set V}
    (hS : G.IsGeneralPositionSet S) :
    ∀ A ∈ G.inducedComponentPartition S, G.IsClique A := by
  rintro A ⟨c, rfl⟩ u hu v hv huv
  rcases hu with ⟨u', hu', rfl⟩
  rcases hv with ⟨v', hv', rfl⟩
  have hne : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
  have hreach : (G.induce S).Reachable u' v' :=
    ConnectedComponent.reachable_of_mem_supp c hu' hv'
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  by_contra hadj
  cases p with
  | nil => exact hne rfl
  | @cons _ w _ h01 q =>
    cases q with
    | nil => exact hadj h01
    | @cons _ z _ h12 r =>
      have hne_uz : u' ≠ z := by
        rintro rfl
        have hlt : r.length < (Walk.cons h01 (Walk.cons h12 r)).length := by simp
        have hle := dist_le r
        omega
      have hnadj_uz : ¬ (G.induce S).Adj u' z := by
        intro hadj_uz
        have hle := dist_le (Walk.cons hadj_uz r)
        have hlt : (Walk.cons hadj_uz r).length < (Walk.cons h01 (Walk.cons h12 r)).length := by
          simp
        omega
      have h01' : G.Adj u'.1 w.1 := h01
      have h12' : G.Adj w.1 z.1 := h12
      have hne_uz' : u'.1 ≠ z.1 := fun h ↦ hne_uz (Subtype.ext h)
      have hnadj_uz' : ¬ G.Adj u'.1 z.1 := fun hadj_uz ↦ hnadj_uz hadj_uz
      have hed : G.edist u'.1 z.1 = 2 :=
        edist_eq_two_iff.mpr
          ⟨hne_uz', hnadj_uz', ⟨w.1, G.mem_commonNeighbors.mpr ⟨h01', h12'.symm⟩⟩⟩
      have hgp := isGeneralPositionSet_iff_edist_ne.mp hS u'.2 z.2 w.2
        ((Adj.reachable h01').trans (Adj.reachable h12')) h01'.ne.symm h12'.ne
      rw [hed, edist_eq_one_iff_adj.mpr h01', edist_eq_one_iff_adj.mpr h12'] at hgp
      exact hgp rfl

private lemma dist_eq_of_mem_component_of_isGeneralPositionSet (hG : G.Connected) {S : Set V}
    (hS : G.IsGeneralPositionSet S)
    (hcl : ∀ A ∈ G.inducedComponentPartition S, G.IsClique A)
    {c₁ c₂ : (G.induce S).ConnectedComponent} (hc : c₁ ≠ c₂)
    {u₁ u₂ v : S} (hu₁ : u₁ ∈ c₁.supp) (hu₂ : u₂ ∈ c₁.supp) (hv : v ∈ c₂.supp) :
    G.dist u₁.1 v.1 = G.dist u₂.1 v.1 := by
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · rfl
  · have hA : G.IsClique (Subtype.val '' c₁.supp) := hcl _ ⟨c₁, rfl⟩
    have hadj : G.Adj u₁.1 u₂.1 :=
      hA ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩ (fun h ↦ hne (Subtype.ext h))
    have huv₁ : u₁.1 ≠ v.1 :=
      fun h ↦ hc (ConnectedComponent.eq_of_common_vertex hu₁ (Subtype.ext h ▸ hv))
    have huv₂ : u₂.1 ≠ v.1 :=
      fun h ↦ hc (ConnectedComponent.eq_of_common_vertex hu₂ (Subtype.ext h ▸ hv))
    have hd₁ : G.dist u₁.1 u₂.1 = 1 := dist_eq_one_iff_adj.mpr hadj
    have hd₂ : G.dist u₂.1 u₁.1 = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    have ht₁ : G.dist u₁.1 v.1 ≤ 1 + G.dist u₂.1 v.1 := hd₁ ▸ hG.dist_triangle
    have ht₂ : G.dist u₂.1 v.1 ≤ 1 + G.dist u₁.1 v.1 := hd₂ ▸ hG.dist_triangle
    have hdist_gp := hG.preconnected.isGeneralPositionSet_iff_dist_ne.mp hS
    by_contra hneq
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have heq : G.dist u₂.1 v.1 = G.dist u₂.1 u₁.1 + G.dist u₁.1 v.1 := by omega
      exact hdist_gp u₂.2 v.2 u₁.2 (fun h ↦ hne (Subtype.ext h)) huv₁ heq
    · have heq : G.dist u₁.1 v.1 = G.dist u₁.1 u₂.1 + G.dist u₂.1 v.1 := by omega
      exact hdist_gp u₁.2 v.2 u₂.2 (fun h ↦ hne (Subtype.ext h.symm)) huv₂ heq

/-- **Anand–Chandran–Changat–Klavžar–Thomas Characterization**: in a connected graph `G`,
`S : Set V` is a general position set if and only if every connected component of `G.induce S` is a
clique in `G` and the component vertex sets form an intransitive distance-constant partition of
`S`. -/
theorem Connected.isGeneralPositionSet_iff_isClique_and_isIntransitiveDistancePartition
    (hG : G.Connected) {S : Set V} :
    G.IsGeneralPositionSet S ↔
      (∀ A ∈ G.inducedComponentPartition S, G.IsClique A) ∧
        G.IsIntransitiveDistancePartition S (G.inducedComponentPartition S) := by
  refine ⟨fun hS ↦ ?_, fun ⟨hcl, hidp⟩ ↦ ?_⟩
  · have hcl : ∀ A ∈ G.inducedComponentPartition S, G.IsClique A :=
      isClique_component_of_isGeneralPositionSet hS
    refine ⟨hcl, ⟨inducedComponentPartition_isPartition G S, ?_⟩, ?_⟩
    · intro A B hA hB hne u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂
      rcases hA with ⟨c₁, rfl⟩
      rcases hB with ⟨c₂, rfl⟩
      have hc : c₁ ≠ c₂ := fun h ↦ hne (congrArg (fun c ↦ Subtype.val '' c.supp) h)
      rcases hu₁ with ⟨u₁', hu₁', rfl⟩
      rcases hu₂ with ⟨u₂', hu₂', rfl⟩
      rcases hv₁ with ⟨v₁', hv₁', rfl⟩
      rcases hv₂ with ⟨v₂', hv₂', rfl⟩
      have h₁ := dist_eq_of_mem_component_of_isGeneralPositionSet hG hS hcl hc hu₁' hu₂' hv₁'
      have h₂ := dist_eq_of_mem_component_of_isGeneralPositionSet hG hS hcl hc.symm hv₁' hv₂' hu₂'
      have heq : G.dist u₁'.1 v₁'.1 = G.dist u₂'.1 v₂'.1 := by
        rw [h₁, G.dist_comm (u := u₂'.1) (v := v₁'.1), h₂, G.dist_comm]
      rw [← (hG u₁'.1 v₁'.1).coe_dist_eq_edist, ← (hG u₂'.1 v₂'.1).coe_dist_eq_edist, heq]
    · intro A B C hA hB hC hAB hBC hAC a b c ha hb hc
      have hpart := inducedComponentPartition_isPartition G S
      have hsub : ∀ {X : Set V}, X ∈ G.inducedComponentPartition S → X ⊆ S := by
        rintro X ⟨cx, rfl⟩ x ⟨x', _, rfl⟩
        exact x'.2
      have hdisjAB : Disjoint A B := hpart.2.1 hA hB hAB
      have hdisjBC : Disjoint B C := hpart.2.1 hB hC hBC
      have hab : a ≠ b := fun heq ↦ Set.disjoint_left.mp hdisjAB ha (heq ▸ hb)
      have hbc : b ≠ c := fun heq ↦ Set.disjoint_left.mp hdisjBC hb (heq ▸ hc)
      exact (isGeneralPositionSet_iff_edist_ne.mp hS)
        (hsub hA ha) (hsub hC hc) (hsub hB hb) (hG a c) hab.symm hbc
  · rw [isGeneralPositionSet_iff_edist_ne]
    intro u v x hu hv hx _ hxu hxv heq
    let cu := (G.induce S).connectedComponentMk ⟨u, hu⟩
    let cv := (G.induce S).connectedComponentMk ⟨v, hv⟩
    let cx := (G.induce S).connectedComponentMk ⟨x, hx⟩
    let Au : Set V := Subtype.val '' cu.supp
    let Av : Set V := Subtype.val '' cv.supp
    let Ax : Set V := Subtype.val '' cx.supp
    have hAu : Au ∈ G.inducedComponentPartition S := ⟨cu, rfl⟩
    have hAv : Av ∈ G.inducedComponentPartition S := ⟨cv, rfl⟩
    have hAx : Ax ∈ G.inducedComponentPartition S := ⟨cx, rfl⟩
    have huA : u ∈ Au := ⟨⟨u, hu⟩, rfl, rfl⟩
    have hvA : v ∈ Av := ⟨⟨v, hv⟩, rfl, rfl⟩
    have hxA : x ∈ Ax := ⟨⟨x, hx⟩, rfl, rfl⟩
    by_cases hux_c : cu = cx
    · have hAxu : Ax = Au := congrArg (fun c ↦ Subtype.val '' c.supp) hux_c.symm
      have hxAu : x ∈ Au := hAxu ▸ hxA
      have hadj_ux : G.Adj u x := hcl Au hAu huA hxAu hxu.symm
      have hed_ux : G.edist u x = 1 := edist_eq_one_iff_adj.mpr hadj_ux
      by_cases huv_c : cu = cv
      · have hAvu : Av = Au := congrArg (fun c ↦ Subtype.val '' c.supp) huv_c.symm
        have hvAu : v ∈ Au := hAvu ▸ hvA
        have hadj_xv : G.Adj x v := hcl Au hAu hxAu hvAu hxv
        have hed_xv : G.edist x v = 1 := edist_eq_one_iff_adj.mpr hadj_xv
        rw [hed_ux, hed_xv] at heq
        have hle : G.edist u v ≤ 1 := by
          rcases eq_or_ne u v with rfl | huv
          · simp
          · rw [edist_eq_one_iff_adj.mpr (hcl Au hAu huA hvAu huv)]
        rw [heq] at hle
        exact absurd hle (by decide)
      · have hne : Au ≠ Av := fun h ↦ by
          have hvAu : v ∈ Au := h ▸ hvA
          rcases hvAu with ⟨v', hv', heqv⟩
          have hveq : (⟨v, hv⟩ : S) = v' := Subtype.ext heqv.symm
          exact huv_c (ConnectedComponent.eq_of_common_vertex (hveq ▸ hv') rfl)
        have hdc := hidp.1.2 hAu hAv hne huA hxAu hvA hvA
        rw [hed_ux, hdc] at heq
        have hne_top : G.edist x v ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hG x v)
        have hne_eq : G.edist x v ≠ 1 + G.edist x v := by
          intro h1
          have hdist : G.dist x v = 1 + G.dist x v := by
            have := congrArg ENat.toNat h1
            rwa [ENat.toNat_add (by simp) hne_top, ENat.toNat_one] at this
          omega
        exact hne_eq heq
    · by_cases hxv_c : cx = cv
      · have hAxv : Ax = Av := congrArg (fun c ↦ Subtype.val '' c.supp) hxv_c
        have hxAv : x ∈ Av := hAxv ▸ hxA
        have hadj_xv : G.Adj x v := hcl Av hAv hxAv hvA hxv
        have hed_xv : G.edist x v = 1 := edist_eq_one_iff_adj.mpr hadj_xv
        have hne : Au ≠ Av := fun h ↦ by
          have huAv : u ∈ Av := h.symm ▸ huA
          rcases huAv with ⟨u', hu', hequ⟩
          have hueq : (⟨u, hu⟩ : S) = u' := Subtype.ext hequ.symm
          exact hux_c ((ConnectedComponent.eq_of_common_vertex rfl (hueq ▸ hu')).trans hxv_c.symm)
        have hdc := hidp.1.2 hAu hAv hne huA huA hvA hxAv
        rw [hed_xv, hdc] at heq
        have hne_top : G.edist u x ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hG u x)
        have hne_eq : G.edist u x ≠ G.edist u x + 1 := by
          intro h1
          have hdist : G.dist u x = G.dist u x + 1 := by
            have := congrArg ENat.toNat h1
            rwa [ENat.toNat_add hne_top (by simp), ENat.toNat_one] at this
          omega
        exact hne_eq heq
      · by_cases huv_c : cu = cv
        · have hAvu : Av = Au := congrArg (fun c ↦ Subtype.val '' c.supp) huv_c.symm
          have hvAu : v ∈ Au := hAvu ▸ hvA
          have hle : G.edist u v ≤ 1 := by
            rcases eq_or_ne u v with rfl | huv
            · simp
            · rw [edist_eq_one_iff_adj.mpr (hcl Au hAu huA hvAu huv)]
          have hpos1 : 1 ≤ G.edist u x := Order.one_le_iff_pos.mpr (edist_pos_of_ne hxu.symm)
          have hpos2 : 1 ≤ G.edist x v := Order.one_le_iff_pos.mpr (edist_pos_of_ne hxv)
          have hge : 2 ≤ G.edist u x + G.edist x v := by
            calc (2 : ℕ∞) = 1 + 1 := rfl
              _ ≤ G.edist u x + G.edist x v := add_le_add hpos1 hpos2
          rw [← heq] at hge
          exact absurd (hge.trans hle) (by decide)
        · have hne_ux : Au ≠ Ax := fun h ↦ by
            rcases (h.symm ▸ huA : u ∈ Ax) with ⟨u', hu', hequ⟩
            have hueq : (⟨u, hu⟩ : S) = u' := Subtype.ext hequ.symm
            exact hux_c (ConnectedComponent.eq_of_common_vertex rfl (hueq ▸ hu'))
          have hne_xv : Ax ≠ Av := fun h ↦ by
            rcases (h ▸ hxA : x ∈ Av) with ⟨x', hx', heqx⟩
            have hxeq : (⟨x, hx⟩ : S) = x' := Subtype.ext heqx.symm
            exact hxv_c (ConnectedComponent.eq_of_common_vertex rfl (hxeq ▸ hx'))
          have hne_uv : Au ≠ Av := fun h ↦ by
            rcases (h.symm ▸ huA : u ∈ Av) with ⟨u', hu', hequ⟩
            have hueq : (⟨u, hu⟩ : S) = u' := Subtype.ext hequ.symm
            exact huv_c (ConnectedComponent.eq_of_common_vertex rfl (hueq ▸ hu'))
          exact hidp.2 hAu hAx hAv hne_ux hne_xv hne_uv huA hxA hvA heq

private lemma coloring_fin_two_even_length_iff (c : G.Coloring (Fin 2)) {x y : V}
    (p : G.Walk x y) : Even p.length ↔ c x = c y := by
  induction p with
  | nil => simp
  | @cons a b d hab q ih =>
    have hne : c a ≠ c b := c.valid hab
    rw [Walk.length_cons, Nat.even_add_one, ih]
    simp only [Fin.ext_iff, ne_eq] at hne ⊢
    have ha := (c a).isLt
    have hb := (c b).isLt
    have hd := (c d).isLt
    omega

private lemma exists_mem_ne_two_of_three_le_ncard {S : Set V} (h3 : 3 ≤ S.ncard) (u v : V) :
    ∃ w ∈ S, w ≠ u ∧ w ≠ v := by
  classical
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  let Sf : Finset V := hfin.toFinset
  have hcard : 3 ≤ Sf.card := by simpa [Sf, Set.ncard_eq_toFinset_card S hfin] using h3
  have hsdiff : 0 < (Sf \ ({u, v} : Finset V)).card := by
    have hle : Sf.card ≤ (Sf \ ({u, v} : Finset V)).card + ({u, v} : Finset V).card :=
      Finset.card_le_card_sdiff_add_card
    have hpair : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiff
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
  exact ⟨w, hfin.mem_toFinset.mp hw.1, fun h ↦ hw.2 (Or.inl h), fun h ↦ hw.2 (Or.inr h)⟩

/-- In a connected bipartite graph, any general position set of cardinality at least `3` is an
independent set. -/
theorem Connected.isIndepSet_of_isBipartite_of_three_le_ncard (hG : G.Connected)
    (hB : G.IsBipartite) {S : Set V} (hS : G.IsGeneralPositionSet S) (h3 : 3 ≤ S.ncard) :
    G.IsIndepSet S := by
  obtain ⟨c⟩ := hB
  obtain ⟨hcl, hidp⟩ :=
    (hG.isGeneralPositionSet_iff_isClique_and_isIntransitiveDistancePartition).mp hS
  intro u hu v hv _ hadj
  obtain ⟨w, hw, hwu, hwv⟩ := exists_mem_ne_two_of_three_le_ncard h3 u v
  let cu := (G.induce S).connectedComponentMk ⟨u, hu⟩
  let cw := (G.induce S).connectedComponentMk ⟨w, hw⟩
  have hAu : Subtype.val '' cu.supp ∈ G.inducedComponentPartition S := ⟨cu, rfl⟩
  have huA : u ∈ Subtype.val '' cu.supp := ⟨⟨u, hu⟩, rfl, rfl⟩
  have hvA : v ∈ Subtype.val '' cu.supp := by
    refine ⟨⟨v, hv⟩, ?_, rfl⟩
    have hadjS : (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    exact (ConnectedComponent.mem_supp_iff _ _).mpr
      (ConnectedComponent.connectedComponentMk_eq_of_adj hadjS).symm
  by_cases hcw : cw = cu
  · have hwA : w ∈ Subtype.val '' cu.supp := ⟨⟨w, hw⟩, by simp [cw, ← hcw], rfl⟩
    have huw : G.Adj u w := hcl _ hAu huA hwA hwu.symm
    have hvw : G.Adj v w := hcl _ hAu hvA hwA hwv.symm
    have h1 := c.valid hadj
    have h2 := c.valid huw
    have h3' := c.valid hvw
    simp only [Fin.ext_iff, ne_eq] at h1 h2 h3'
    have cu_lt := (c u).isLt
    have cv_lt := (c v).isLt
    have cw_lt := (c w).isLt
    omega
  · have hne : Subtype.val '' cu.supp ≠ Subtype.val '' cw.supp := fun h ↦ by
      rcases (h ▸ huA : u ∈ Subtype.val '' cw.supp) with ⟨u', hu', heq⟩
      have hueq : (⟨u, hu⟩ : S) = u' := Subtype.ext heq.symm
      exact hcw (ConnectedComponent.eq_of_common_vertex rfl (hueq ▸ hu')).symm
    have hAw : Subtype.val '' cw.supp ∈ G.inducedComponentPartition S := ⟨cw, rfl⟩
    have hwA : w ∈ Subtype.val '' cw.supp := ⟨⟨w, hw⟩, rfl, rfl⟩
    have hed : G.edist u w = G.edist v w := hidp.1.2 hAu hAw hne huA hvA hwA hwA
    have hdist : G.dist u w = G.dist v w := congrArg ENat.toNat hed
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v w
    have hev : Even p.length ↔ Even q.length := by rw [hp, hq, hdist]
    rw [coloring_fin_two_even_length_iff c p, coloring_fin_two_even_length_iff c q] at hev
    have hcu_eq_cv : c u = c v := by
      have hu_lt := (c u).isLt
      have hv_lt := (c v).isLt
      have hw_lt := (c w).isLt
      simp only [Fin.ext_iff] at hev ⊢
      omega
    exact c.valid hadj hcu_eq_cv

/-- In a connected bipartite graph with `3 ≤ G.generalPositionNumber`, every general position set
of cardinality `G.generalPositionNumber` is an independent set. -/
theorem Connected.isIndepSet_of_isBipartite_of_three_le_generalPositionNumber
    (hG : G.Connected) (hB : G.IsBipartite) (hgp : 3 ≤ G.generalPositionNumber)
    {S : Set V} (hS : G.IsGeneralPositionSet S) (hcard : S.ncard = G.generalPositionNumber) :
    G.IsIndepSet S :=
  hG.isIndepSet_of_isBipartite_of_three_le_ncard hB hS (hcard ▸ hgp)

private lemma not_mem_support_two_of_fromEdgeSet_zero_one {u v : Fin 3}
    (p : (SimpleGraph.fromEdgeSet ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3)))).Walk u v)
    (hu : u ≠ 2) : ∀ x ∈ p.support, x ≠ 2 := by
  induction p with
  | nil => simpa using hu
  | @cons a b c hab q ih =>
    have hadj : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
      have h' : ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ a ≠ b := by
        simpa [fromEdgeSet, Sym2.eq_iff] using hab
      exact h'.1
    have hb2 : b ≠ 2 := by rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih hb2 x hx

private lemma eq_two_of_walk_fromEdgeSet_zero_one {v : Fin 3}
    (p : (SimpleGraph.fromEdgeSet ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3)))).Walk 2 v) :
    v = 2 := by
  cases p with
  | nil => rfl
  | @cons _ b _ hab _ =>
    simp [fromEdgeSet] at hab

/-- Sharpness witness for `SimpleGraph.Connected.isIndepSet_of_isBipartite_of_three_le_ncard`:
the disconnected bipartite graph $K_2 \sqcup K_1$ on `Fin 3` satisfies
`G.IsBipartite` and `3 ≤ G.generalPositionNumber`, yet its `gp`-set `Set.univ` is not an
independent set. -/
theorem exists_isBipartite_disconnected_three_le_not_isIndepSet :
    ∃ G : SimpleGraph (Fin 3),
      G.IsBipartite ∧ ¬ G.Connected ∧ 3 ≤ G.generalPositionNumber ∧
        ∃ S : Set (Fin 3), G.IsGeneralPositionSet S ∧ S.ncard = G.generalPositionNumber ∧
          ¬ G.IsIndepSet S := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)}
  have h01_adj : G.Adj 0 1 := by simp [G, fromEdgeSet]
  have hB : G.IsBipartite := by
    refine ⟨Coloring.mk (fun i ↦ if i = 0 then 0 else 1) ?_⟩
    intro u v huv
    have h01 : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
      have h' : ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧ u ≠ v := by
        simpa [G, fromEdgeSet, Sym2.eq_iff] using huv
      exact h'.1
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hnotConn : ¬ G.Connected := by
    intro hconn
    obtain ⟨p⟩ := hconn 0 2
    exact not_mem_support_two_of_fromEdgeSet_zero_one p (by decide) 2 p.end_mem_support rfl
  have hS : G.IsGeneralPositionSet Set.univ := by
    rw [isGeneralPositionSet_iff_edist_ne]
    intro u v x _ _ _ hr hxu hxv heq
    obtain ⟨p⟩ := hr
    by_cases hx2 : x = 2
    · subst hx2
      by_cases hu2 : u = 2
      · exact hxu hu2.symm
      · have hnr : ¬ G.Reachable u 2 := fun ⟨q⟩ ↦
          not_mem_support_two_of_fromEdgeSet_zero_one q hu2 2 q.end_mem_support rfl
        have htop : G.edist u 2 = ⊤ := edist_eq_top_of_not_reachable hnr
        rw [htop, top_add] at heq
        exact edist_ne_top_iff_reachable.mpr ⟨p⟩ heq
    · have hu2 : u ≠ 2 := by
        rintro rfl
        obtain rfl : v = 2 := eq_two_of_walk_fromEdgeSet_zero_one p
        have hnr : ¬ G.Reachable 2 x := fun ⟨q⟩ ↦
          hx2 (eq_two_of_walk_fromEdgeSet_zero_one q)
        rw [edist_self, edist_eq_top_of_not_reachable hnr, top_add] at heq
        exact (by decide : (0 : ℕ∞) ≠ ⊤) heq
      have hv2 : v ≠ 2 := by
        rintro rfl
        exact not_mem_support_two_of_fromEdgeSet_zero_one p hu2 2 p.end_mem_support rfl
      have huv : u = v := Fin.ext (by omega)
      subst huv
      rw [G.edist_self] at heq
      have hpos : 1 ≤ G.edist u x := Order.one_le_iff_pos.mpr (edist_pos_of_ne hxu.symm)
      have hge : 1 ≤ G.edist u x + G.edist x u := le_trans hpos le_self_add
      rw [← heq] at hge
      exact absurd hge (by decide)
  have hcard : (Set.univ : Set (Fin 3)).ncard = G.generalPositionNumber := by
    refine le_antisymm hS.ncard_le_generalPositionNumber ?_
    simpa [Set.ncard_univ] using G.generalPositionNumber_le_card
  have h3 : 3 ≤ G.generalPositionNumber := by
    simp [← hcard, Set.ncard_univ]
  have hnotIndep : ¬ G.IsIndepSet Set.univ := fun hind ↦
    hind trivial trivial (by decide) h01_adj
  exact ⟨G, hB, hnotConn, h3, Set.univ, hS, hcard, hnotIndep⟩

end PartitionAndBipartite

/-! ### 4. Product-Layer and Cycle-Arc Isometries -/

section ProductAndCycleIsometry

/-- Integer distance on a Cartesian box product `G □ H` splits additively on reachable pairs. -/
theorem Reachable.dist_boxProd_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V × W} (h₁ : G.Reachable x.1 y.1) (h₂ : H.Reachable x.2 y.2) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have hr : (G □ H).Reachable x y := reachable_boxProd.mpr ⟨h₁, h₂⟩
  have hcast : (((G □ H).dist x y : ℕ) : ℕ∞) = ((G.dist x.1 y.1 + H.dist x.2 y.2 : ℕ) : ℕ∞) := by
    rw [hr.coe_dist_eq_edist, edist_boxProd, Nat.cast_add,
      ← h₁.coe_dist_eq_edist, ← h₂.coe_dist_eq_edist]
  exact Nat.cast_injective hcast

/-- Integer distance on a Cartesian box product of connected graphs splits additively. -/
theorem Connected.dist_boxProd_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (x y : V × W) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 :=
  Reachable.dist_boxProd_eq (hG x.1 y.1) (hH x.2 y.2)

/-- Every `G`-layer `G.boxProdLeft H w` preserves extended shortest-path distances into `G □ H`. -/
theorem edist_boxProdLeft {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (w : W)
    (u v : V) : G.edist u v = (G □ H).edist (G.boxProdLeft H w u) (G.boxProdLeft H w v) := by
  simp [edist_boxProd]

/-- Every `H`-layer `G.boxProdRight H v` preserves extended shortest-path distances into
`G □ H`. -/
theorem edist_boxProdRight {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (v : V)
    (u w : W) : H.edist u w = (G □ H).edist (G.boxProdRight H v u) (G.boxProdRight H v w) := by
  simp [edist_boxProd]

/-- The Cartesian product `Prod.map f g` of two extended-distance-preserving maps is
extended-distance-preserving on the box product. -/
theorem edist_prod_map_of_edist_eq {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {f : V₁ → W₁}
    {g : V₂ → W₂} (hf : ∀ u v : V₁, G₁.edist u v = H₁.edist (f u) (f v))
    (hg : ∀ u v : V₂, G₂.edist u v = H₂.edist (g u) (g v)) (x y : V₁ × V₂) :
    (G₁ □ G₂).edist x y = (H₁ □ H₂).edist (Prod.map f g x) (Prod.map f g y) := by
  rw [edist_boxProd, edist_boxProd, Prod.map_apply, Prod.map_apply, hf x.1 y.1, hg x.2 y.2]

/-- Canonical graph isomorphism `(G □ H).induce (S ×ˢ T) ≃g G.induce S □ H.induce T`. -/
@[expose] def induceProdIsoBoxProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set V) (T : Set W) :
    (G □ H).induce (S ×ˢ T) ≃g (G.induce S) □ (H.induce T) where
  toFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  invFun q := ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    simp [boxProd_adj, Subtype.ext_iff]

@[simp, grind =]
theorem induceProdIsoBoxProd_apply {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set V) (T : Set W) (p : (S ×ˢ T : Set (V × W))) :
    induceProdIsoBoxProd G H S T p = (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩) :=
  rfl

@[simp, grind =]
theorem induceProdIsoBoxProd_symm_apply {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set V) (T : Set W) (q : S × T) :
    ((induceProdIsoBoxProd G H S T).symm q : V × W) = (q.1.1, q.2.1) :=
  rfl

/-- The Cartesian product `S ×ˢ T` of two isometric subsets is an isometric subset of `G □ H`. -/
theorem edist_induce_prod_of_edist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set V} {T : Set W}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1)
    (hT : ∀ u v : T, (H.induce T).edist u v = H.edist u.1 v.1) (u v : (S ×ˢ T : Set (V × W))) :
    ((G □ H).induce (S ×ˢ T)).edist u v = (G □ H).edist u.1 v.1 := by
  rw [← (induceProdIsoBoxProd G H S T).edist_eq u v, edist_boxProd, edist_boxProd,
    induceProdIsoBoxProd_apply, induceProdIsoBoxProd_apply, hS _ _, hT _ _]

/-- Every closed order interval `Set.Icc a b` in `pathGraph n` is geodesically convex. -/
theorem isConvexSet_Icc_pathGraph (n : ℕ) (a b : Fin n) :
    IsConvexSet (pathGraph n) (Set.Icc a b) := by
  rw [isConvexSet_iff_edist_add_edist]
  intro u v hu hv _ z hsum
  simp only [edist_pathGraph] at hsum
  have hnat : ((z : ℕ) - u + (u - z)) + ((v : ℕ) - z + (z - v)) = (v : ℕ) - u + (u - v) := by
    exact_mod_cast hsum
  rcases hu with ⟨hau, hub⟩
  rcases hv with ⟨hav, hbv⟩
  change a.val ≤ u.val at hau
  change u.val ≤ b.val at hub
  change a.val ≤ v.val at hav
  change v.val ≤ b.val at hbv
  refine ⟨?_, ?_⟩ <;> omega

/-- Every closed order interval `Set.Icc a b` in `pathGraph n` preserves `edist`. -/
theorem edist_induce_Icc_pathGraph (n : ℕ) (a b : Fin n) (u v : Set.Icc a b) :
    ((pathGraph n).induce (Set.Icc a b)).edist u v = (pathGraph n).edist u.1 v.1 :=
  (isConvexSet_Icc_pathGraph n a b).edist_induce u v

/-- Any path `pathGraph m` of order `m ≤ s / 2 + 1` embeds isometrically into `cycleGraph s`
(`0 < s`) via cyclic translation `i ↦ off + i`. -/
theorem edist_pathGraph_cycleGraph_add {m s : ℕ} (hs : 0 < s) (hm : m ≤ s / 2 + 1)
    (off : Fin s) (u v : Fin m) :
    (pathGraph m).edist u v =
      (cycleGraph s).edist (off + Fin.castLE (hm.trans (by omega)) u)
        (off + Fin.castLE (hm.trans (by omega)) v) := by
  rw [edist_pathGraph, edist_cycleGraph_eq_min]
  congr 1
  have : NeZero s := ⟨hs.ne'⟩
  let u' : Fin s := Fin.castLE (hm.trans (by omega)) u
  let v' : Fin s := Fin.castLE (hm.trans (by omega)) v
  have hsub1 : (off + u') - (off + v') = u' - v' := add_sub_add_left_eq_sub u' v' off
  have hsub2 : (off + v') - (off + u') = v' - u' := add_sub_add_left_eq_sub v' u' off
  change (v : ℕ) - u + (u - v) =
      min ((off + u') - (off + v')).val ((off + v') - (off + u')).val
  rw [hsub1, hsub2]
  have hu_val : u'.val = u.val := rfl
  have hv_val : v'.val = v.val := rfl
  have hu_lt : u'.val < s / 2 + 1 := u.isLt.trans_le hm
  have hv_lt : v'.val < s / 2 + 1 := v.isLt.trans_le hm
  rcases le_total u'.val v'.val with huv | hvu
  · have h1 : (v' - u').val = v'.val - u'.val := Fin.coe_sub_iff_le.mpr huv
    have h2 : v'.val - u'.val ≤ (u' - v').val := by
      rcases eq_or_ne u' v' with heq | hne
      · simp [heq]
      · have hlt : u' < v' := lt_of_le_of_ne (show u' ≤ v' from huv) hne
        rw [Fin.coe_sub_iff_lt.mpr hlt]
        omega
    rw [min_eq_right (h1 ▸ h2), h1, hu_val, hv_val]
    have huv' : u.val ≤ v.val := huv
    omega
  · have h1 : (u' - v').val = u'.val - v'.val := Fin.coe_sub_iff_le.mpr hvu
    have h2 : u'.val - v'.val ≤ (v' - u').val := by
      rcases eq_or_ne v' u' with heq | hne
      · simp [heq]
      · have hlt : v' < u' := lt_of_le_of_ne (show v' ≤ u' from hvu) hne
        rw [Fin.coe_sub_iff_lt.mpr hlt]
        omega
    rw [min_eq_left (h1 ▸ h2), h1, hu_val, hv_val]
    have hvu' : v.val ≤ u.val := hvu
    omega

end ProductAndCycleIsometry

end SimpleGraph
