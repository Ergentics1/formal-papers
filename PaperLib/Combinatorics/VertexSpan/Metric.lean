module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Dist

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Metric Bridges, Standard Graph Constructions, and Radii for Vertex Span

This module develops finite connected metric bridges for `SimpleGraph.eccent`, `SimpleGraph.radius`,
and `SimpleGraph.diam`, introduces canonical `SimpleGraph` constructions for wheels, star
recognition, and unit-leaf coronas $G \circ K_1$, and establishes exact shortest-path distances,
antipodal automorphisms, eccentricities, and radii for paths, cycles, binary hypercubes, binary
Hamming graphs, complete bipartite graphs, and complete graphs.

## Main declarations

* Metric bridges: `SimpleGraph.Connected.edist_ne_top`, `SimpleGraph.Connected.eccent_ne_top`,
  `SimpleGraph.Connected.radius_ne_top`, `SimpleGraph.Connected.ediam_ne_top`,
  `SimpleGraph.Connected.coe_toNat_eccent`, `SimpleGraph.Connected.coe_toNat_radius`,
  `SimpleGraph.Connected.dist_le_toNat_eccent`, `SimpleGraph.Connected.exists_dist_eq_toNat_eccent`,
  `SimpleGraph.Connected.toNat_radius_le_toNat_eccent`,
  `SimpleGraph.Connected.exists_mem_center_toNat_eccent_eq`,
  `SimpleGraph.Connected.toNat_eccent_eq_sSup_range_dist`,
  `SimpleGraph.Connected.toNat_radius_eq_sInf_range_toNat_eccent`,
  `SimpleGraph.Connected.diam_eq_sSup_range_toNat_eccent`, `SimpleGraph.Iso.eccent_eq`,
  `SimpleGraph.Iso.radius_eq`, `SimpleGraph.Iso.toNat_radius_eq`, `SimpleGraph.Iso.ediam_eq`,
  `SimpleGraph.Iso.diam_eq`, `SimpleGraph.IsUniversal.eccent_eq_one`,
  `SimpleGraph.IsUniversal.radius_eq_one`, `SimpleGraph.IsUniversal.toNat_radius_eq_one`,
  `SimpleGraph.degree_eq_card_sub_one_iff_isUniversal`.
* Constructions: `SimpleGraph.IsWheel`, `SimpleGraph.isStar_iff_exists_starGraph`,
  `SimpleGraph.coronaK1`, `SimpleGraph.radius_coronaK1`,
  `SimpleGraph.Connected.toNat_radius_coronaK1`.
* Standard classes: `SimpleGraph.dist_pathGraph_eq_natDist`, `SimpleGraph.eccent_pathGraph`,
  `SimpleGraph.radius_pathGraph`, `SimpleGraph.cycleDist`, `SimpleGraph.dist_cycleGraph`,
  `SimpleGraph.cycleAntipodeIso`, `SimpleGraph.dist_cycleGraph_cycleAntipodeIso`,
  `SimpleGraph.eccent_cycleGraph`, `SimpleGraph.radius_cycleGraph`,
  `SimpleGraph.hypercubeComplementIso`, `SimpleGraph.dist_hypercubeGraph_complement`,
  `SimpleGraph.radius_hypercubeGraph`, `SimpleGraph.uniformHammingTwoComplementIso`,
  `SimpleGraph.dist_uniformHammingGraph_two_complement`,
  `SimpleGraph.radius_uniformHammingGraph_two`, `SimpleGraph.connected_completeBipartiteGraph`,
  `SimpleGraph.eccent_completeBipartiteGraph`, `SimpleGraph.radius_completeBipartiteGraph`,
  `SimpleGraph.completeBipartiteShiftIso`, `SimpleGraph.dist_completeBipartiteGraph_shiftIso`,
  `SimpleGraph.radius_top_eq_one`, `SimpleGraph.toNat_radius_top_eq_one`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Finite connected eccentricity, radius, and diameter bridges -/

section MetricBridges

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- In a connected graph, the extended distance between any two vertices is finite. -/
theorem Connected.edist_ne_top (hG : G.Connected) (u v : V) : G.edist u v ≠ ⊤ :=
  edist_ne_top_iff_reachable.mpr (hG u v)

/-- In a finite connected graph, every vertex has finite eccentricity. -/
theorem Connected.eccent_ne_top [Finite V] (hG : G.Connected) (u : V) : G.eccent u ≠ ⊤ := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  exact hv ▸ hG.edist_ne_top u v

/-- A finite connected graph has finite radius. -/
theorem Connected.radius_ne_top [Finite V] (hG : G.Connected) : G.radius ≠ ⊤ :=
  have := hG.nonempty; G.radius_ne_top_iff.mpr hG

/-- A finite connected graph has finite extended diameter. -/
theorem Connected.ediam_ne_top [Finite V] (hG : G.Connected) : G.ediam ≠ ⊤ :=
  have := hG.nonempty; G.connected_iff_ediam_ne_top.mp hG

/-- Casting the `ℕ`-valued eccentricity to `ℕ∞` recovers `G.eccent u` on a finite connected
graph. -/
theorem Connected.coe_toNat_eccent [Finite V] (hG : G.Connected) (u : V) :
    ((G.eccent u).toNat : ℕ∞) = G.eccent u :=
  ENat.natCast_toNat (hG.eccent_ne_top u)

/-- Casting the `ℕ`-valued radius to `ℕ∞` recovers `G.radius` on a finite connected graph. -/
theorem Connected.coe_toNat_radius [Finite V] (hG : G.Connected) :
    (G.radius.toNat : ℕ∞) = G.radius :=
  ENat.natCast_toNat hG.radius_ne_top

/-- In a finite connected graph, every distance from `u` is at most `(G.eccent u).toNat`. -/
theorem Connected.dist_le_toNat_eccent [Finite V] (hG : G.Connected) (u v : V) :
    G.dist u v ≤ (G.eccent u).toNat :=
  ENat.toNat_le_toNat G.edist_le_eccent (hG.eccent_ne_top u)

/-- In a finite connected graph, every vertex attains its `ℕ`-valued eccentricity. -/
theorem Connected.exists_dist_eq_toNat_eccent [Finite V] (hG : G.Connected) (u : V) :
    ∃ v, G.dist u v = (G.eccent u).toNat := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  exact ⟨v, Nat.cast_injective (by rw [(hG u v).coe_dist_eq_edist, hv, hG.coe_toNat_eccent])⟩

/-- In a finite connected graph, `G.radius.toNat ≤ (G.eccent u).toNat` for every vertex `u`. -/
theorem Connected.toNat_radius_le_toNat_eccent [Finite V] (hG : G.Connected) (u : V) :
    G.radius.toNat ≤ (G.eccent u).toNat :=
  ENat.toNat_le_toNat G.radius_le_eccent (hG.eccent_ne_top u)

/-- Every connected graph has a center vertex with `(G.eccent u).toNat = G.radius.toNat`. -/
theorem Connected.exists_mem_center_toNat_eccent_eq (hG : G.Connected) :
    ∃ u ∈ G.center, (G.eccent u).toNat = G.radius.toNat := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
  exact ⟨u, hu, congrArg ENat.toNat hu⟩

/-- In a finite connected graph, `(G.eccent u).toNat = sSup (Set.range (G.dist u))`. -/
theorem Connected.toNat_eccent_eq_sSup_range_dist [Finite V] (hG : G.Connected) (u : V) :
    (G.eccent u).toNat = sSup (Set.range (G.dist u)) := by
  have hbdd : BddAbove (Set.range (G.dist u)) :=
    ⟨(G.eccent u).toNat, by rintro _ ⟨v, rfl⟩; exact hG.dist_le_toNat_eccent u v⟩
  obtain ⟨v₀, hv₀⟩ := hG.exists_dist_eq_toNat_eccent u
  exact le_antisymm (hv₀ ▸ le_csSup hbdd ⟨v₀, rfl⟩)
    (csSup_le ⟨G.dist u u, u, rfl⟩ (by rintro _ ⟨v, rfl⟩; exact hG.dist_le_toNat_eccent u v))

/-- In a finite connected graph, `G.radius.toNat = sInf (Set.range fun u ↦ (G.eccent u).toNat)`. -/
theorem Connected.toNat_radius_eq_sInf_range_toNat_eccent [Finite V] (hG : G.Connected) :
    G.radius.toNat = sInf (Set.range fun u ↦ (G.eccent u).toNat) := by
  obtain ⟨u₀, -, hu₀⟩ := hG.exists_mem_center_toNat_eccent_eq
  exact le_antisymm
    (le_csInf ⟨(G.eccent u₀).toNat, u₀, rfl⟩
      (by rintro _ ⟨u, rfl⟩; exact hG.toNat_radius_le_toNat_eccent u))
    (hu₀ ▸ csInf_le (OrderBot.bddBelow _) ⟨u₀, rfl⟩)

/-- In a finite connected graph, `G.diam = sSup (Set.range fun u ↦ (G.eccent u).toNat)`. -/
theorem Connected.diam_eq_sSup_range_toNat_eccent [Finite V] (hG : G.Connected) :
    G.diam = sSup (Set.range fun u ↦ (G.eccent u).toNat) := by
  have : Nonempty V := hG.nonempty
  have hle : ∀ u, (G.eccent u).toNat ≤ G.diam := fun u ↦
    ENat.toNat_le_toNat G.eccent_le_ediam hG.ediam_ne_top
  have hbdd : BddAbove (Set.range fun u ↦ (G.eccent u).toNat) :=
    ⟨G.diam, by rintro _ ⟨u, rfl⟩; exact hle u⟩
  obtain ⟨u₀, hu₀⟩ := G.exists_eccent_eq_ediam_of_finite
  have hu₀' : (G.eccent u₀).toNat = G.diam := congrArg ENat.toNat hu₀
  exact le_antisymm (hu₀' ▸ le_csSup hbdd ⟨u₀, rfl⟩)
    (csSup_le ⟨(G.eccent u₀).toNat, u₀, rfl⟩ (by rintro _ ⟨u, rfl⟩; exact hle u))

/-- Graph isomorphisms preserve vertex eccentricities. -/
@[simp] theorem Iso.eccent_eq (f : G ≃g H) (u : V) : H.eccent (f u) = G.eccent u := by
  rw [eccent, eccent, ← f.surjective.iSup_comp (H.edist (f u))]
  exact iSup_congr fun v ↦ f.edist_eq u v

/-- Graph isomorphisms preserve graph radius. -/
theorem Iso.radius_eq (f : G ≃g H) : H.radius = G.radius := by
  rw [radius, radius, ← f.surjective.iInf_comp H.eccent]
  exact iInf_congr fun u ↦ f.eccent_eq u

/-- Graph isomorphisms preserve `ℕ`-valued graph radius. -/
theorem Iso.toNat_radius_eq (f : G ≃g H) : H.radius.toNat = G.radius.toNat :=
  congrArg ENat.toNat f.radius_eq

/-- Graph isomorphisms preserve extended graph diameter. -/
theorem Iso.ediam_eq (f : G ≃g H) : H.ediam = G.ediam := by
  rw [ediam, ediam, ← f.surjective.iSup_comp H.eccent]
  exact iSup_congr fun u ↦ f.eccent_eq u

/-- Graph isomorphisms preserve `ℕ`-valued graph diameter. -/
theorem Iso.diam_eq (f : G ≃g H) : H.diam = G.diam :=
  congrArg ENat.toNat f.ediam_eq

/-- On a nontrivial vertex type, every universal vertex has eccentricity `1`. -/
theorem IsUniversal.eccent_eq_one [Nontrivial V] {u : V} (hu : G.IsUniversal u) :
    G.eccent u = 1 :=
  (G.eccent_eq_one_iff u).mpr fun _ hne ↦ hu hne

/-- A graph on a nontrivial vertex type containing a universal vertex has radius `1`. -/
theorem IsUniversal.radius_eq_one [Nontrivial V] {u : V} (hu : G.IsUniversal u) :
    G.radius = 1 :=
  le_antisymm (G.radius_le_eccent.trans_eq hu.eccent_eq_one)
    (Order.one_le_iff_ne_zero.mpr G.radius_ne_zero_of_nontrivial)

/-- A graph on a nontrivial vertex type containing a universal vertex has `ℕ`-valued radius `1`. -/
theorem IsUniversal.toNat_radius_eq_one [Nontrivial V] {u : V} (hu : G.IsUniversal u) :
    G.radius.toNat = 1 := by
  rw [hu.radius_eq_one, ENat.toNat_one]

/-- On a finite graph, a vertex has degree `|V| - 1` if and only if it is universal. -/
theorem degree_eq_card_sub_one_iff_isUniversal [Fintype V] [DecidableRel G.Adj] {v : V} :
    G.degree v = Fintype.card V - 1 ↔ G.IsUniversal v := by
  classical
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
  have hcard : (Finset.univ.erase v : Finset V).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [← card_neighborFinset_eq_degree, ← hcard]
  refine ⟨fun heq w hne ↦ ?_, fun huniv ↦ ?_⟩
  · have hfin : G.neighborFinset v = Finset.univ.erase v :=
      Finset.eq_of_subset_of_card_le hsub heq.ge
    exact (G.mem_neighborFinset v w).mp <|
      hfin ▸ Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ w⟩
  · congr 1; ext w
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.ne.symm, fun h ↦ huniv h.symm⟩

end MetricBridges

/-! ### Wheel graphs, stars, and unit-leaf coronas -/

section WheelStarCorona

/-- Adjacency characterization of `SimpleGraph.wheelGraph`. -/
@[grind =] theorem wheelGraph_adj {m : ℕ} {u v : Option (Fin m)} :
    (wheelGraph m).Adj u v ↔
      match u, v with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some i, some j => (cycleGraph m).Adj i j := Iff.rfl

/-- The hub vertex `none` of `SimpleGraph.wheelGraph m` is universal. -/
theorem isUniversal_wheelGraph_none (m : ℕ) : (wheelGraph m).IsUniversal none := fun v hv ↦ by
  cases v with | none => exact (hv rfl).elim | some _ => trivial

/-- For `1 ≤ m`, the wheel graph `SimpleGraph.wheelGraph m` has radius `1`. -/
theorem radius_wheelGraph {m : ℕ} (hm : 1 ≤ m) : (wheelGraph m).radius = 1 := by
  have : Nontrivial (Option (Fin m)) := ⟨none, some ⟨0, hm⟩, by simp⟩
  exact (isUniversal_wheelGraph_none m).radius_eq_one

/-- For `1 ≤ m`, the wheel graph `SimpleGraph.wheelGraph m` has `ℕ`-valued radius `1`. -/
theorem toNat_radius_wheelGraph {m : ℕ} (hm : 1 ≤ m) : (wheelGraph m).radius.toNat = 1 := by
  rw [radius_wheelGraph hm, ENat.toNat_one]

/-- For `3 ≤ m`, `SimpleGraph.wheelGraph m` contains a triangle and is not bipartite. -/
theorem not_isBipartite_wheelGraph {m : ℕ} (hm : 3 ≤ m) : ¬ (wheelGraph m).IsBipartite := by
  rintro ⟨c⟩
  have : NeZero m := ⟨by omega⟩
  have h01 : (wheelGraph m).Adj (some (0 : Fin m)) (some (1 : Fin m)) := by
    simpa [wheelGraph_adj] using TauCeti.cycleGraph_adj_add_one hm (0 : Fin m)
  have h0 : c none ≠ c (some (0 : Fin m)) := c.valid (by simp)
  have h1 : c none ≠ c (some (1 : Fin m)) := c.valid (by simp)
  have h2 : c (some (0 : Fin m)) ≠ c (some (1 : Fin m)) := c.valid h01
  generalize c none = a at h0 h1
  generalize c (some (0 : Fin m)) = b at h0 h2
  generalize c (some (1 : Fin m)) = d at h1 h2
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all

/-- Predicate asserting that `G` is isomorphic to `SimpleGraph.wheelGraph m` with `3 ≤ m`. -/
def IsWheel {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ Nonempty (G ≃g wheelGraph m)

@[simp, grind =] theorem isWheel_iff {V : Type*} {G : SimpleGraph V} :
    G.IsWheel ↔ ∃ m : ℕ, 3 ≤ m ∧ Nonempty (G ≃g wheelGraph m) := Iff.rfl

/-- Every `SimpleGraph.wheelGraph m` with `3 ≤ m` satisfies `SimpleGraph.IsWheel`. -/
theorem isWheel_wheelGraph {m : ℕ} (hm : 3 ≤ m) : (wheelGraph m).IsWheel := ⟨m, hm, ⟨Iso.refl⟩⟩

/-- `SimpleGraph.IsWheel` is invariant under graph isomorphism. -/
theorem IsWheel.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsWheel) (e : G ≃g H) : H.IsWheel :=
  let ⟨m, hm, ⟨f⟩⟩ := hG; ⟨m, hm, ⟨e.symm.trans f⟩⟩

/-- Every wheel graph is connected. -/
theorem IsWheel.connected {V : Type*} {G : SimpleGraph V} (hG : G.IsWheel) : G.Connected :=
  let ⟨m, _, ⟨f⟩⟩ := hG; f.connected_iff.mpr (connected_wheelGraph m)

/-- Every wheel graph has a finite vertex type. -/
theorem IsWheel.finite {V : Type*} {G : SimpleGraph V} (hG : G.IsWheel) : Finite V :=
  let ⟨m, _, ⟨f⟩⟩ := hG; Finite.of_equiv (Option (Fin m)) f.symm.toEquiv

/-- Every wheel graph has a nontrivial vertex type. -/
theorem IsWheel.nontrivial {V : Type*} {G : SimpleGraph V} (hG : G.IsWheel) : Nontrivial V := by
  obtain ⟨m, hm, ⟨f⟩⟩ := hG
  exact ⟨f.symm none, f.symm (some ⟨0, by omega⟩),
    fun h ↦ Option.some_ne_none _ (f.symm.injective h).symm⟩

/-- Every wheel graph has radius `1`. -/
theorem IsWheel.radius_eq_one {V : Type*} {G : SimpleGraph V} (hG : G.IsWheel) : G.radius = 1 :=
  let ⟨_, hm, ⟨f⟩⟩ := hG; f.radius_eq.symm.trans (radius_wheelGraph (by omega))

/-- Every wheel graph has `ℕ`-valued radius `1`. -/
theorem IsWheel.toNat_radius_eq_one {V : Type*} {G : SimpleGraph V} (hG : G.IsWheel) :
    G.radius.toNat = 1 := by
  rw [hG.radius_eq_one, ENat.toNat_one]

/-- No wheel graph is bipartite. -/
theorem IsWheel.not_isBipartite {V : Type*} {G : SimpleGraph V} (hG : G.IsWheel) :
    ¬ G.IsBipartite := by
  obtain ⟨_, hm, ⟨f⟩⟩ := hG
  rintro ⟨c⟩; exact not_isBipartite_wheelGraph hm ⟨c.comp f.symm.toHom⟩

/-- A simple graph satisfies `SimpleGraph.IsStar` iff it equals `SimpleGraph.starGraph r` for some
center `r`. -/
theorem isStar_iff_exists_starGraph {V : Type*} {G : SimpleGraph V} :
    G.IsStar ↔ ∃ r : V, G = starGraph r := by
  rw [isStar_iff_exists_center_adj_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, fun u v ↦ ?_⟩⟩
  · ext u v; rw [hr u v, starGraph_adj]
  · rw [hr, starGraph_adj]

/-- Every `SimpleGraph.starGraph r` satisfies `SimpleGraph.IsStar`. -/
theorem isStar_starGraph {V : Type*} (r : V) : (starGraph r).IsStar :=
  isStar_iff_exists_starGraph.mpr ⟨r, rfl⟩

/-- `SimpleGraph.IsStar` is invariant under graph isomorphism. -/
theorem IsStar.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsStar) (e : G ≃g H) : H.IsStar := by
  obtain ⟨r, rfl⟩ := isStar_iff_exists_starGraph.mp hG
  refine isStar_iff_exists_starGraph.mpr ⟨e r, ?_⟩
  ext x y
  have hrel : H.Adj x y ↔ (starGraph r).Adj (e.symm x) (e.symm y) := by
    simpa using (e.symm.map_rel_iff (a := x) (b := y)).symm
  have hsymm : ∀ w : W, e.symm w = r ↔ w = e r := fun w ↦ e.toEquiv.symm_apply_eq
  rw [hrel, starGraph_adj, starGraph_adj]
  simp [e.symm.injective.ne_iff, hsymm]

/-- Every star graph is connected. -/
theorem IsStar.connected {V : Type*} {G : SimpleGraph V} (hG : G.IsStar) : G.Connected :=
  hG.isTree.connected

/-- Every star graph on a nontrivial vertex type has radius `1`. -/
theorem IsStar.radius_eq_one {V : Type*} [Nontrivial V] {G : SimpleGraph V} (hG : G.IsStar) :
    G.radius = 1 :=
  let ⟨_, hr⟩ := isStar_iff_exists_starGraph.mp hG; hr ▸ isUniversal_starGraph_self.radius_eq_one

/-- Every star graph on a nontrivial vertex type has `ℕ`-valued radius `1`. -/
theorem IsStar.toNat_radius_eq_one {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsStar) : G.radius.toNat = 1 := by
  rw [hG.radius_eq_one, ENat.toNat_one]

/-- Every star graph is bipartite. -/
theorem IsStar.isBipartite {V : Type*} {G : SimpleGraph V} (hG : G.IsStar) : G.IsBipartite :=
  let ⟨r, hr⟩ := isStar_iff_exists_starGraph.mp hG; hr ▸ IsBipartite.starGraph r

/-- The unit-leaf corona $G \circ K_1$ on `V ⊕ V`, attaching a pendant leaf `.inr v` to each
base vertex `.inl v` while preserving all edges of `G` on the base copy. -/
def coronaK1 {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr b => a = b
    | .inr a, .inl b => a = b
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with | inl a => exact G.loopless.irrefl a h | inr _ => exact h⟩

/-- Definitional expansion of `SimpleGraph.coronaK1`. -/
theorem coronaK1_def {V : Type*} (G : SimpleGraph V) :
    G.coronaK1 =
      { Adj := fun u v ↦
          match u, v with
          | .inl a, .inl b => G.Adj a b
          | .inl a, .inr b => a = b
          | .inr a, .inl b => a = b
          | .inr _, .inr _ => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
        loopless := ⟨fun u h ↦ by
          cases u with | inl a => exact G.loopless.irrefl a h | inr _ => exact h⟩ } :=
  rfl

@[simp, grind =] theorem coronaK1_adj_inl_inl {V : Type*} (G : SimpleGraph V) (a b : V) :
    G.coronaK1.Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl

@[simp, grind =] theorem coronaK1_adj_inl_inr {V : Type*} (G : SimpleGraph V) (a b : V) :
    G.coronaK1.Adj (.inl a) (.inr b) ↔ a = b := Iff.rfl

@[simp, grind =] theorem coronaK1_adj_inr_inl {V : Type*} (G : SimpleGraph V) (a b : V) :
    G.coronaK1.Adj (.inr a) (.inl b) ↔ a = b := Iff.rfl

@[simp] theorem not_coronaK1_adj_inr_inr {V : Type*} (G : SimpleGraph V) (a b : V) :
    ¬ G.coronaK1.Adj (.inr a) (.inr b) := id

/-- Decidable adjacency for `SimpleGraph.coronaK1`. -/
instance instDecidableRelCoronaK1Adj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] : DecidableRel G.coronaK1.Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G.Adj a b))
  | .inl a, .inr b => inferInstanceAs (Decidable (a = b))
  | .inr a, .inl b => inferInstanceAs (Decidable (a = b))
  | .inr _, .inr _ => isFalse id

private def coronaK1InlHom {V : Type*} (G : SimpleGraph V) : G →g G.coronaK1 where
  toFun := Sum.inl
  map_rel' h := h

/-- The unit-leaf corona `G.coronaK1` of a connected graph `G` is connected. -/
theorem Connected.coronaK1 {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    G.coronaK1.Connected := by
  have hbase : ∀ a b : V, G.coronaK1.Reachable (.inl a) (.inl b) := fun a b ↦
    (hG a b).map (coronaK1InlHom G)
  have hleaf : ∀ a : V, G.coronaK1.Reachable (.inr a) (.inl a) := fun a ↦ Adj.reachable (by simp)
  refine connected_iff _ |>.mpr ⟨fun x y ↦ ?_, hG.nonempty.map Sum.inl⟩
  cases x with
  | inl a =>
    cases y with
    | inl b => exact hbase a b
    | inr b => exact (hbase a b).trans (hleaf b).symm
  | inr a =>
    cases y with
    | inl b => exact (hleaf a).trans (hbase a b)
    | inr b => exact ((hleaf a).trans (hbase a b)).trans (hleaf b).symm

private lemma edist_proj_le_walk_length_coronaK1 {V : Type*} {G : SimpleGraph V}
    {x y : V ⊕ V} (w : G.coronaK1.Walk x y) :
    G.edist (Sum.elim id id x) (Sum.elim id id y) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj w' ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        calc G.edist a (Sum.elim id id z)
            ≤ G.edist a b + G.edist b (Sum.elim id id z) := G.edist_triangle
          _ = 1 + G.edist b (Sum.elim id id z) := by
              rw [edist_eq_one_iff_adj.mpr ((coronaK1_adj_inl_inl G a b).mp hadj)]
          _ ≤ 1 + w'.length := add_le_add_right ih 1
          _ = w'.length + 1 := add_comm _ _
      | inr b => obtain rfl : a = b := hadj; exact ih.trans le_self_add
    | inr a =>
      cases v with
      | inl b => obtain rfl : a = b := hadj; exact ih.trans le_self_add
      | inr b => exact False.elim hadj

private lemma edist_coronaK1_inr_eq {V : Type*} (G : SimpleGraph V) (a : V) {y : V ⊕ V}
    (hy : y ≠ .inr a) :
    G.coronaK1.edist (.inr a) y = G.coronaK1.edist (.inl a) y + 1 := by
  refine le_antisymm ?_ ?_
  · calc G.coronaK1.edist (.inr a) y
        ≤ G.coronaK1.edist (.inr a) (.inl a) + G.coronaK1.edist (.inl a) y :=
          G.coronaK1.edist_triangle
      _ = 1 + G.coronaK1.edist (.inl a) y := by rw [edist_eq_one_iff_adj.mpr (by simp)]
      _ = G.coronaK1.edist (.inl a) y + 1 := add_comm _ _
  · refine le_iInf fun w ↦ ?_
    cases w with
    | nil => exact (hy rfl).elim
    | @cons _ v _ hadj w' =>
      cases v with
      | inl b =>
        have hab : a = b := (coronaK1_adj_inr_inl G a b).mp hadj
        subst hab
        simpa [Walk.length_cons] using add_le_add_left (edist_le w') 1
      | inr b => exact False.elim hadj

/-- Base-to-base extended distance in `G.coronaK1` equals extended distance in `G`. -/
@[simp, grind =] theorem edist_coronaK1_inl_inl {V : Type*} (G : SimpleGraph V) (a b : V) :
    G.coronaK1.edist (.inl a) (.inl b) = G.edist a b := by
  refine le_antisymm ((coronaK1InlHom G).edist_le a b) ?_
  exact le_iInf fun w ↦ by simpa using edist_proj_le_walk_length_coronaK1 w

/-- Leaf-to-base extended distance in `G.coronaK1` equals `G.edist a b + 1`. -/
@[simp, grind =] theorem edist_coronaK1_inr_inl {V : Type*} (G : SimpleGraph V) (a b : V) :
    G.coronaK1.edist (.inr a) (.inl b) = G.edist a b + 1 := by
  rw [edist_coronaK1_inr_eq G a Sum.inl_ne_inr, edist_coronaK1_inl_inl]

/-- Base-to-leaf extended distance in `G.coronaK1` equals `G.edist a b + 1`. -/
@[simp, grind =] theorem edist_coronaK1_inl_inr {V : Type*} (G : SimpleGraph V) (a b : V) :
    G.coronaK1.edist (.inl a) (.inr b) = G.edist a b + 1 := by
  rw [edist_comm, edist_coronaK1_inr_inl, edist_comm]

/-- Leaf-to-leaf extended distance between distinct leaves in `G.coronaK1` equals
`G.edist a b + 2`. -/
theorem edist_coronaK1_inr_inr_of_ne {V : Type*} (G : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    G.coronaK1.edist (.inr a) (.inr b) = G.edist a b + 2 := by
  rw [edist_coronaK1_inr_eq G a (Sum.inr_injective.ne hab.symm), edist_coronaK1_inl_inr, add_assoc]
  rfl

/-- Base-to-base `ℕ`-valued distance in `G.coronaK1` equals `G.dist a b`. -/
@[simp, grind =] theorem dist_coronaK1_inl_inl {V : Type*} (G : SimpleGraph V) (a b : V) :
    G.coronaK1.dist (.inl a) (.inl b) = G.dist a b := by
  rw [dist, edist_coronaK1_inl_inl, dist]

/-- Base-to-leaf `ℕ`-valued distance in `G.coronaK1` for reachable vertices equals
`G.dist a b + 1`. -/
theorem dist_coronaK1_inl_inr {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Reachable a b) :
    G.coronaK1.dist (.inl a) (.inr b) = G.dist a b + 1 := by
  rw [dist, edist_coronaK1_inl_inr,
    ENat.toNat_add (edist_ne_top_iff_reachable.mpr h) ENat.one_ne_top, ENat.toNat_one, dist]

/-- Leaf-to-base `ℕ`-valued distance in `G.coronaK1` for reachable vertices equals
`G.dist a b + 1`. -/
theorem dist_coronaK1_inr_inl {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Reachable a b) :
    G.coronaK1.dist (.inr a) (.inl b) = G.dist a b + 1 := by
  rw [dist_comm, dist_coronaK1_inl_inr h.symm, dist_comm]

/-- Leaf-to-leaf `ℕ`-valued distance between distinct reachable leaves in `G.coronaK1` equals
`G.dist a b + 2`. -/
theorem dist_coronaK1_inr_inr_of_ne {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Reachable a b)
    (hab : a ≠ b) :
    G.coronaK1.dist (.inr a) (.inr b) = G.dist a b + 2 := by
  rw [dist, edist_coronaK1_inr_inr_of_ne G hab,
    ENat.toNat_add (edist_ne_top_iff_reachable.mpr h) (by simp), dist]
  rfl

private lemma iSup_add_const_enat {ι : Type*} [Nonempty ι] (f : ι → ℕ∞) (c : ℕ∞) :
    (⨆ i, (f i + c)) = (⨆ i, f i) + c := by
  refine le_antisymm (iSup_le fun i ↦ add_le_add_left (le_iSup f i) c) ?_
  by_cases hc : c = ⊤
  · subst hc; obtain ⟨i₀⟩ := ‹Nonempty ι›; exact le_iSup_of_le i₀ (by simp)
  · by_cases hf : (⨆ i, f i) = ⊤
    · rw [hf, top_add]
      refine le_of_forall_lt fun b hb ↦ ?_
      obtain ⟨i, hi⟩ := lt_iSup_iff.mp (hf ▸ hb)
      exact lt_of_lt_of_le hi (le_iSup_of_le i le_self_add)
    · obtain ⟨i₀, hi₀⟩ := ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.mpr hf)
      exact hi₀ ▸ le_iSup (fun i ↦ f i + c) i₀

/-- Every base vertex `.inl u` in `G.coronaK1` has eccentricity `G.eccent u + 1`. -/
theorem eccent_coronaK1_inl {V : Type*} (G : SimpleGraph V) (u : V) :
    G.coronaK1.eccent (.inl u) = G.eccent u + 1 := by
  have : Nonempty V := ⟨u⟩
  rw [eccent, iSup_sum]
  simp only [edist_coronaK1_inl_inl, edist_coronaK1_inl_inr]
  rw [iSup_add_const_enat]
  exact sup_eq_right.mpr le_self_add

/-- On a nontrivial vertex type, every leaf `.inr u` in `G.coronaK1` has eccentricity
`G.eccent u + 2`. -/
theorem eccent_coronaK1_inr {V : Type*} [Nontrivial V] (G : SimpleGraph V) (u : V) :
    G.coronaK1.eccent (.inr u) = G.eccent u + 2 := by
  have : Nonempty V := ⟨u⟩
  refine le_antisymm ?_ ?_
  · rw [eccent_le_iff]
    rintro (v | v)
    · rw [edist_coronaK1_inr_inl]
      exact add_le_add G.edist_le_eccent (by decide : (1 : ℕ∞) ≤ 2)
    · rcases eq_or_ne u v with rfl | hne
      · simp
      · rw [edist_coronaK1_inr_inr_of_ne G hne]; exact add_le_add_left G.edist_le_eccent 2
  · rw [eccent, ← iSup_add_const_enat]
    refine iSup_le fun v ↦ ?_
    rcases eq_or_ne u v with rfl | hne
    · obtain ⟨w, hw⟩ := exists_ne u
      calc G.edist u u + 2 = 2 := by simp
        _ ≤ G.edist u w + 2 := by simp
        _ = G.coronaK1.edist (.inr u) (.inr w) := (edist_coronaK1_inr_inr_of_ne G hw.symm).symm
        _ ≤ G.coronaK1.eccent (.inr u) := G.coronaK1.edist_le_eccent
    · exact (edist_coronaK1_inr_inr_of_ne G hne) ▸ G.coronaK1.edist_le_eccent

/-- On a subsingleton vertex type, the unique leaf `.inr u` in `G.coronaK1` has eccentricity `1`. -/
theorem eccent_coronaK1_inr_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V)
    (u : V) : G.coronaK1.eccent (.inr u) = 1 := by
  refine le_antisymm (G.coronaK1.eccent_le_iff _ _ |>.mpr ?_) ?_
  · rintro (v | v) <;> (obtain rfl := Subsingleton.elim u v; simp)
  · calc (1 : ℕ∞) = G.coronaK1.edist (.inr u) (.inl u) := by simp
      _ ≤ G.coronaK1.eccent (.inr u) := G.coronaK1.edist_le_eccent

/-- The extended radius of `G.coronaK1` equals `G.radius + 1`. -/
theorem radius_coronaK1 {V : Type*} (G : SimpleGraph V) : G.coronaK1.radius = G.radius + 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [radius_eq_top_of_isEmpty, radius_eq_top_of_isEmpty, top_add]
  · have hle_inr : ∀ u : V, G.eccent u + 1 ≤ G.coronaK1.eccent (.inr u) := fun u ↦ by
      rw [eccent, ← iSup_add_const_enat]
      exact iSup_le fun v ↦ (edist_coronaK1_inr_inl G u v) ▸ G.coronaK1.edist_le_eccent
    obtain ⟨u₀, hu₀⟩ := G.exists_eccent_eq_radius
    refine le_antisymm
      (G.coronaK1.radius_le_eccent.trans_eq (by rw [eccent_coronaK1_inl, hu₀]))
      (le_iInf fun x ↦ ?_)
    cases x with
    | inl u => rw [eccent_coronaK1_inl]; exact add_le_add_left G.radius_le_eccent 1
    | inr u => exact (add_le_add_left G.radius_le_eccent 1).trans (hle_inr u)

/-- On a finite connected graph, `G.coronaK1.radius.toNat = G.radius.toNat + 1`. -/
theorem Connected.toNat_radius_coronaK1 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : G.coronaK1.radius.toNat = G.radius.toNat + 1 := by
  rw [radius_coronaK1, ENat.toNat_add hG.radius_ne_top ENat.one_ne_top, ENat.toNat_one]

end WheelStarCorona

/-! ### Exact distances, antipodal automorphisms, and radii for standard graph classes -/

section PathGraph

/-- Natural-number distance on `SimpleGraph.pathGraph n` expressed via `Nat.dist`. -/
theorem dist_pathGraph_eq_natDist {n : ℕ} (i j : Fin n) :
    (pathGraph n).dist i j = Nat.dist i.val j.val := by
  rw [dist_pathGraph, Nat.dist]; omega

/-- Exact eccentricity of a vertex `i : Fin n` in `SimpleGraph.pathGraph n`. -/
theorem eccent_pathGraph {n : ℕ} (i : Fin n) :
    (pathGraph n).eccent i = ↑(max i.val (n - 1 - i.val)) := by
  refine le_antisymm
    (eccent_le_iff _ _ |>.mpr fun j ↦ by rw [edist_pathGraph, Nat.cast_le]; omega) ?_
  rcases le_total i.val (n - 1 - i.val) with h | h
  · rw [max_eq_right h]
    calc (↑(n - 1 - i.val) : ℕ∞) = (pathGraph n).edist i ⟨n - 1, by omega⟩ := by
          rw [edist_pathGraph]; congr 1; dsimp only; omega
      _ ≤ (pathGraph n).eccent i := (pathGraph n).edist_le_eccent
  · rw [max_eq_left h]
    calc (↑i.val : ℕ∞) = (pathGraph n).edist i ⟨0, by omega⟩ := by simp [edist_pathGraph]
      _ ≤ (pathGraph n).eccent i := (pathGraph n).edist_le_eccent

/-- For `1 ≤ n`, the path graph `SimpleGraph.pathGraph n` has radius `⌊n / 2⌋`. -/
theorem radius_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).radius = ↑(n / 2) := by
  refine le_antisymm ?_ (le_iInf fun i ↦ by rw [eccent_pathGraph, Nat.cast_le]; omega)
  let mid : Fin n := ⟨n / 2, by omega⟩
  calc (pathGraph n).radius
      ≤ (pathGraph n).eccent mid := (pathGraph n).radius_le_eccent
    _ = ↑(max mid.val (n - 1 - mid.val)) := eccent_pathGraph mid
    _ = ↑(n / 2) := by congr 1; dsimp [mid]; omega

/-- For `1 ≤ n`, the `ℕ`-valued radius of `SimpleGraph.pathGraph n` is `n / 2`. -/
theorem toNat_radius_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).radius.toNat = n / 2 := by
  rw [radius_pathGraph hn, ENat.toNat_natCast]

/-- Every path graph `SimpleGraph.pathGraph n` is bipartite. -/
theorem isBipartite_pathGraph (n : ℕ) : (pathGraph n).IsBipartite := by
  refine ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} hadj hcol ↦ ?_⟩
  have hstep := pathGraph_adj.mp hadj
  have hmod := Fin.mk.inj hcol
  omega

end PathGraph

section CycleGraph

/-- Circular shortest-path distance on `Fin n`: `min (j - i).val (i - j).val`. -/
def cycleDist (n : ℕ) (i j : Fin n) : ℕ := min (j - i).val (i - j).val

/-- Definitional expansion of `SimpleGraph.cycleDist`. -/
theorem cycleDist_def (n : ℕ) (i j : Fin n) :
    cycleDist n i j = min (j - i).val (i - j).val := rfl

@[simp, grind =] theorem cycleDist_self {n : ℕ} (i : Fin n) : cycleDist n i i = 0 := by
  have : NeZero n := i.neZero; simp [cycleDist]

/-- Circular distance is symmetric. -/
theorem cycleDist_comm {n : ℕ} (i j : Fin n) : cycleDist n i j = cycleDist n j i :=
  Nat.min_comm _ _

/-- Every pair of vertices in `Fin n` has circular distance at most `n / 2`. -/
theorem cycleDist_le_half {n : ℕ} (i j : Fin n) : cycleDist n i j ≤ n / 2 := by
  rcases eq_or_ne i j with rfl | hne
  · simp
  · rw [cycleDist]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Fin.coe_sub_iff_le.mpr hlt.le; have h2 := Fin.coe_sub_iff_lt.mpr hlt; omega
    · have h1 := Fin.coe_sub_iff_le.mpr hgt.le; have h2 := Fin.coe_sub_iff_lt.mpr hgt; omega

/-- For `1 ≤ n`, the cycle graph `SimpleGraph.cycleGraph n` is connected. -/
theorem connected_cycleGraph {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

private lemma cycleDist_zero_step_le {n : ℕ} [NeZero n] (x : Fin n) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
      min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := by
  have hn : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1; simp [Subsingleton.elim x 0]
  · have h2 : 1 < n := by omega
    have hneg : ∀ y : Fin n, (-y).val = if y.val = 0 then 0 else n - y.val := fun y ↦ by
      rw [Fin.val_neg]; split_ifs with h1 h2 h2
      · rfl
      · exact (h2 (by simp [h1])).elim
      · exact (h1 (Fin.ext h2)).elim
      · rfl
    have hadd : (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
      rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt h2]
      by_cases h : x.val + 1 < n
      · simp [h, Nat.mod_eq_of_lt h]
      · have hlast : x.val + 1 = n := by omega
        simp [hlast]
    rw [hneg x, hneg (x + 1), hadd]
    by_cases h : x.val + 1 < n
    · have hne : x.val + 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      by_cases hx0 : x.val = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
    · have hlast : x.val + 1 = n := by omega
      have hx0 : x.val ≠ 0 := by omega
      simp only [h, hx0, ↓reduceIte]
      omega

private lemma cycleDist_le_walk_length {n : ℕ} {i j : Fin n} (w : (cycleGraph n).Walk i j) :
    cycleDist n i j ≤ w.length := by
  have : NeZero n := i.neZero
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have h := (cycleDist_zero_step_le (c - (a + 1))).1
      have hsub : c - (a + 1) + 1 = c - a := by abel
      have hneg1 : -(c - a) = a - c := by abel
      have hneg2 : -(c - (a + 1)) = a + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)
    · have h := (cycleDist_zero_step_le (c - (b + 1))).2
      have hsub : c - (b + 1) + 1 = c - b := by abel
      have hneg1 : -(c - b) = b - c := by abel
      have hneg2 : -(c - (b + 1)) = b + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)

private lemma exists_walk_cycleGraph_add_nat {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (k : ℕ) (i : Fin n), ∃ w : (cycleGraph n).Walk i (i + Fin.ofNat n k), w.length = k
  | 0, i => ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
  | k + 1, i => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_add_nat hn k (i + 1)
    have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
    have hEq : i + 1 + Fin.ofNat n k = i + Fin.ofNat n (k + 1) := by
      rw [add_assoc]; congr 1; ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.add_mod_mod, Nat.add_comm 1 k]
    exact ⟨(Walk.cons hadj w').copy rfl hEq, by simp [hw']⟩

/-- Exact extended shortest-path distance in `SimpleGraph.cycleGraph n`. -/
@[simp, grind =] theorem edist_cycleGraph {n : ℕ} (i j : Fin n) :
    (cycleGraph n).edist i j = cycleDist n i j := by
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (cycleDist_le_walk_length w))
  match n with
  | 0 => exact i.elim0
  | 1 => obtain rfl := Subsingleton.elim i j; simp
  | 2 =>
    rw [cycleGraph_two_eq_top]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · rw [edist_top_of_ne hne, cycleDist]; fin_cases i <;> fin_cases j <;> simp_all
  | m + 3 =>
    have hn : 3 ≤ m + 3 := by omega
    have h1 : (cycleGraph (m + 3)).edist i j ≤ (j - i).val := by
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (j - i).val i
      have hEq : i + Fin.ofNat (m + 3) (j - i).val = j := by
        have hfin : Fin.ofNat (m + 3) (j - i).val = j - i := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq)).trans_eq (by simp [hw])
    have h2 : (cycleGraph (m + 3)).edist i j ≤ (i - j).val := by
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (i - j).val j
      have hEq : j + Fin.ofNat (m + 3) (i - j).val = i := by
        have hfin : Fin.ofNat (m + 3) (i - j).val = i - j := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq).reverse).trans_eq (by simp [hw])
    exact le_min h1 h2

/-- Exact `ℕ`-valued shortest-path distance in `SimpleGraph.cycleGraph n`. -/
@[simp, grind =] theorem dist_cycleGraph {n : ℕ} (i j : Fin n) :
    (cycleGraph n).dist i j = cycleDist n i j := by
  rw [dist, edist_cycleGraph, ENat.toNat_natCast]

/-- Antipodal rotation automorphism of `SimpleGraph.cycleGraph n`, shifting each vertex by
`Fin.ofNat n (n / 2)`. -/
def cycleAntipodeIso (n : ℕ) [NeZero n] : cycleGraph n ≃g cycleGraph n where
  toFun i := i + Fin.ofNat n (n / 2)
  invFun i := i - Fin.ofNat n (n / 2)
  left_inv i := add_sub_cancel_right i _
  right_inv i := sub_add_cancel i _
  map_rel_iff' {a b} := by
    by_cases hn1 : n = 1
    · subst hn1; simp [cycleGraph_one_eq_bot]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := NeZero.ne n; omega⟩
      simp only [Equiv.coe_fn_mk, cycleGraph_adj, add_sub_add_right_eq_sub]

@[simp, grind =] theorem cycleAntipodeIso_apply (n : ℕ) [NeZero n] (i : Fin n) :
    cycleAntipodeIso n i = i + Fin.ofNat n (n / 2) := rfl

@[simp, grind =] theorem cycleAntipodeIso_symm_apply (n : ℕ) [NeZero n] (i : Fin n) :
    (cycleAntipodeIso n).symm i = i - Fin.ofNat n (n / 2) := rfl

/-- Every vertex in `SimpleGraph.cycleGraph n` is at distance `n / 2` from its image under
`SimpleGraph.cycleAntipodeIso n`. -/
theorem dist_cycleGraph_cycleAntipodeIso {n : ℕ} [NeZero n] (i : Fin n) :
    (cycleGraph n).dist i (cycleAntipodeIso n i) = n / 2 := by
  have hn : 0 < n := NeZero.pos n
  rw [dist_cycleGraph, cycleDist, cycleAntipodeIso_apply]
  have h1 : (i + Fin.ofNat n (n / 2) - i).val = n / 2 := by
    rw [add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (i - (i + Fin.ofNat n (n / 2))).val = (-Fin.ofNat n (n / 2)).val := by
    congr 1; abel
  rw [h1, h2, Fin.val_neg, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  split_ifs with h0
  · have hv := congrArg Fin.val h0
    simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega : n / 2 < n)] at hv
    simp [hv]
  · omega

/-- Every vertex `i : Fin n` in `SimpleGraph.cycleGraph n` has eccentricity `⌊n / 2⌋`. -/
theorem eccent_cycleGraph {n : ℕ} (i : Fin n) : (cycleGraph n).eccent i = ↑(n / 2) := by
  have : NeZero n := i.neZero
  refine le_antisymm (eccent_le_iff _ _ |>.mpr fun j ↦ by
    rw [edist_cycleGraph, Nat.cast_le]; exact cycleDist_le_half i j) ?_
  calc (↑(n / 2) : ℕ∞) = ↑((cycleGraph n).dist i (cycleAntipodeIso n i)) := by
        rw [dist_cycleGraph_cycleAntipodeIso]
    _ = (cycleGraph n).edist i (cycleAntipodeIso n i) := by rw [dist_cycleGraph, edist_cycleGraph]
    _ ≤ (cycleGraph n).eccent i := (cycleGraph n).edist_le_eccent

/-- For `1 ≤ n`, the cycle graph `SimpleGraph.cycleGraph n` has radius `⌊n / 2⌋`. -/
theorem radius_cycleGraph {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).radius = ↑(n / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [radius, eccent_cycleGraph]

/-- For `1 ≤ n`, the `ℕ`-valued radius of `SimpleGraph.cycleGraph n` is `n / 2`. -/
theorem toNat_radius_cycleGraph {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).radius.toNat = n / 2 := by
  rw [radius_cycleGraph hn, ENat.toNat_natCast]

end CycleGraph

section HypercubeAndHamming

/-- Bitwise complement involution `x ↦ fun i ↦ !x i` on `SimpleGraph.hypercubeGraph n`. -/
def hypercubeComplementIso (n : ℕ) : hypercubeGraph n ≃g hypercubeGraph n where
  toFun x i := !x i
  invFun x i := !x i
  left_inv x := funext fun i ↦ Bool.not_not (x i)
  right_inv x := funext fun i ↦ Bool.not_not (x i)
  map_rel_iff' {x y} := by
    have hinj : ∀ a b : Bool, ((!a) = (!b)) ↔ a = b := by decide
    simp only [Equiv.coe_fn_mk, hypercubeGraph_adj, ne_eq, hinj]

@[simp, grind =] theorem hypercubeComplementIso_apply (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    hypercubeComplementIso n x i = !x i := rfl

@[simp, grind =] theorem hypercubeComplementIso_symm (n : ℕ) :
    (hypercubeComplementIso n).symm = hypercubeComplementIso n := rfl

/-- Every vertex of `SimpleGraph.hypercubeGraph n` is at distance `n` from its complement. -/
theorem dist_hypercubeGraph_complement (n : ℕ) (x : Fin n → Bool) :
    (hypercubeGraph n).dist x (hypercubeComplementIso n x) = n := by
  rw [dist_hypercubeGraph, hammingDist]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i ≠ hypercubeComplementIso n x i) =
      Finset.univ := by ext i; simp
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- Every vertex of `SimpleGraph.hypercubeGraph n` has eccentricity `n`. -/
theorem eccent_hypercubeGraph (n : ℕ) (x : Fin n → Bool) : (hypercubeGraph n).eccent x = n := by
  refine le_antisymm (eccent_le_iff _ _ |>.mpr fun y ↦ by
    rw [edist_hypercubeGraph, Nat.cast_le]
    exact hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)) ?_
  calc (n : ℕ∞) = ↑((hypercubeGraph n).dist x (hypercubeComplementIso n x)) := by
        rw [dist_hypercubeGraph_complement]
    _ = (hypercubeGraph n).edist x (hypercubeComplementIso n x) := by
        rw [dist_hypercubeGraph, edist_hypercubeGraph]
    _ ≤ (hypercubeGraph n).eccent x := (hypercubeGraph n).edist_le_eccent

/-- The $n$-dimensional hypercube graph `SimpleGraph.hypercubeGraph n` has radius `n`. -/
theorem radius_hypercubeGraph (n : ℕ) : (hypercubeGraph n).radius = n := by
  simp [radius, eccent_hypercubeGraph]

/-- The `ℕ`-valued radius of `SimpleGraph.hypercubeGraph n` is `n`. -/
theorem toNat_radius_hypercubeGraph (n : ℕ) : (hypercubeGraph n).radius.toNat = n := by
  rw [radius_hypercubeGraph, ENat.toNat_natCast]

/-- Coordinatewise complement involution `x ↦ fun i ↦ 1 - x i` on
`SimpleGraph.uniformHammingGraph n 2`. -/
def uniformHammingTwoComplementIso (n : ℕ) :
    uniformHammingGraph n 2 ≃g uniformHammingGraph n 2 where
  toFun x i := 1 - x i
  invFun x i := 1 - x i
  left_inv x := funext fun i ↦ by dsimp; generalize x i = a; fin_cases a <;> rfl
  right_inv x := funext fun i ↦ by dsimp; generalize x i = a; fin_cases a <;> rfl
  map_rel_iff' {x y} := by
    have hinj : ∀ a b : Fin 2, 1 - a = 1 - b ↔ a = b := by decide
    simp only [Equiv.coe_fn_mk, uniformHammingGraph_adj, ne_eq, hinj]

@[simp, grind =]
theorem uniformHammingTwoComplementIso_apply (n : ℕ) (x : Fin n → Fin 2) (i : Fin n) :
    uniformHammingTwoComplementIso n x i = 1 - x i := rfl

@[simp, grind =] theorem uniformHammingTwoComplementIso_symm (n : ℕ) :
    (uniformHammingTwoComplementIso n).symm = uniformHammingTwoComplementIso n := rfl

/-- Every vertex in `SimpleGraph.uniformHammingGraph n 2` is at distance `n` from its complement. -/
theorem dist_uniformHammingGraph_two_complement (n : ℕ) (x : Fin n → Fin 2) :
    (uniformHammingGraph n 2).dist x (uniformHammingTwoComplementIso n x) = n := by
  rw [dist_uniformHammingGraph, hammingDist]
  have hne : ∀ a : Fin 2, a ≠ 1 - a := by decide
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i ≠ uniformHammingTwoComplementIso n x i) =
      Finset.univ := Finset.filter_true_of_mem fun i _ ↦ hne (x i)
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- Every vertex of `SimpleGraph.uniformHammingGraph n 2` has eccentricity `n`. -/
theorem eccent_uniformHammingGraph_two (n : ℕ) (x : Fin n → Fin 2) :
    (uniformHammingGraph n 2).eccent x = n := by
  rw [← (uniformHammingGraphTwoIsoHypercubeGraph n).eccent_eq x, eccent_hypercubeGraph]

/-- The binary Hamming graph `SimpleGraph.uniformHammingGraph n 2` has radius `n`. -/
theorem radius_uniformHammingGraph_two (n : ℕ) : (uniformHammingGraph n 2).radius = n :=
  (uniformHammingGraphTwoIsoHypercubeGraph n).radius_eq.symm.trans (radius_hypercubeGraph n)

/-- The `ℕ`-valued radius of `SimpleGraph.uniformHammingGraph n 2` is `n`. -/
theorem toNat_radius_uniformHammingGraph_two (n : ℕ) :
    (uniformHammingGraph n 2).radius.toNat = n := by
  rw [radius_uniformHammingGraph_two, ENat.toNat_natCast]

end HypercubeAndHamming

section CompleteBipartiteAndTop

/-- `completeBipartiteGraph α β` is connected whenever both parts are nonempty. -/
theorem connected_completeBipartiteGraph {α β : Type*} [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).Connected := by
  obtain ⟨a₀⟩ := ‹Nonempty α›; obtain ⟨b₀⟩ := ‹Nonempty β›
  refine connected_iff _ |>.mpr ⟨fun x y ↦ ?_, ⟨.inl a₀⟩⟩
  have hto : ∀ v : α ⊕ β, (completeBipartiteGraph α β).Reachable v (.inr b₀) := fun v ↦ by
    cases v with
    | inl a => exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    | inr b =>
      exact (Adj.reachable (Or.inr ⟨rfl, rfl⟩) :
        (completeBipartiteGraph α β).Reachable (.inr b) (.inl a₀)).trans
        (Adj.reachable (Or.inl ⟨rfl, rfl⟩))
  exact (hto x).trans (hto y).symm

@[simp] theorem edist_completeBipartiteGraph_inl_inr {α β : Type*} (a : α) (b : β) :
    (completeBipartiteGraph α β).edist (.inl a) (.inr b) = 1 :=
  edist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, rfl⟩)

@[simp] theorem edist_completeBipartiteGraph_inr_inl {α β : Type*} (b : β) (a : α) :
    (completeBipartiteGraph α β).edist (.inr b) (.inl a) = 1 :=
  edist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, rfl⟩)

/-- Extended distance between distinct left vertices in `completeBipartiteGraph α β` is `2`. -/
theorem edist_completeBipartiteGraph_inl_inl_of_ne {α β : Type*} [Nonempty β] {a₁ a₂ : α}
    (h : a₁ ≠ a₂) : (completeBipartiteGraph α β).edist (.inl a₁) (.inl a₂) = 2 := by
  obtain ⟨b⟩ := ‹Nonempty β›
  exact edist_eq_two_iff.mpr
    ⟨Sum.inl_injective.ne h, by simp, ⟨.inr b, by simp [mem_commonNeighbors]⟩⟩

/-- Extended distance between distinct right vertices in `completeBipartiteGraph α β` is `2`. -/
theorem edist_completeBipartiteGraph_inr_inr_of_ne {α β : Type*} [Nonempty α] {b₁ b₂ : β}
    (h : b₁ ≠ b₂) : (completeBipartiteGraph α β).edist (.inr b₁) (.inr b₂) = 2 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact edist_eq_two_iff.mpr
    ⟨Sum.inr_injective.ne h, by simp, ⟨.inl a, by simp [mem_commonNeighbors]⟩⟩

@[simp] theorem dist_completeBipartiteGraph_inl_inr {α β : Type*} (a : α) (b : β) :
    (completeBipartiteGraph α β).dist (.inl a) (.inr b) = 1 := by
  rw [dist, edist_completeBipartiteGraph_inl_inr, ENat.toNat_one]

@[simp] theorem dist_completeBipartiteGraph_inr_inl {α β : Type*} (b : β) (a : α) :
    (completeBipartiteGraph α β).dist (.inr b) (.inl a) = 1 := by
  rw [dist, edist_completeBipartiteGraph_inr_inl, ENat.toNat_one]

/-- Distance between distinct left vertices in `completeBipartiteGraph α β` is `2`. -/
theorem dist_completeBipartiteGraph_inl_inl_of_ne {α β : Type*} [Nonempty β] {a₁ a₂ : α}
    (h : a₁ ≠ a₂) : (completeBipartiteGraph α β).dist (.inl a₁) (.inl a₂) = 2 := by
  rw [dist, edist_completeBipartiteGraph_inl_inl_of_ne h]; rfl

/-- Distance between distinct right vertices in `completeBipartiteGraph α β` is `2`. -/
theorem dist_completeBipartiteGraph_inr_inr_of_ne {α β : Type*} [Nonempty α] {b₁ b₂ : β}
    (h : b₁ ≠ b₂) : (completeBipartiteGraph α β).dist (.inr b₁) (.inr b₂) = 2 := by
  rw [dist, edist_completeBipartiteGraph_inr_inr_of_ne h]; rfl

/-- When both parts are nontrivial, every vertex of `completeBipartiteGraph α β` has
eccentricity `2`. -/
theorem eccent_completeBipartiteGraph {α β : Type*} [Nontrivial α] [Nontrivial β] (v : α ⊕ β) :
    (completeBipartiteGraph α β).eccent v = 2 := by
  refine le_antisymm (eccent_le_iff _ _ |>.mpr fun w ↦ ?_) ?_
  · cases v with
    | inl a₁ =>
      cases w with
      | inl a₂ =>
        rcases eq_or_ne a₁ a₂ with rfl | hne
        · simp
        · rw [edist_completeBipartiteGraph_inl_inl_of_ne hne]
      | inr b => rw [edist_completeBipartiteGraph_inl_inr]; decide
    | inr b₁ =>
      cases w with
      | inl a => rw [edist_completeBipartiteGraph_inr_inl]; decide
      | inr b₂ =>
        rcases eq_or_ne b₁ b₂ with rfl | hne
        · simp
        · rw [edist_completeBipartiteGraph_inr_inr_of_ne hne]
  · cases v with
    | inl a =>
      obtain ⟨a', ha'⟩ := exists_ne a
      calc (2 : ℕ∞) = (completeBipartiteGraph α β).edist (.inl a) (.inl a') :=
            (edist_completeBipartiteGraph_inl_inl_of_ne ha'.symm).symm
        _ ≤ (completeBipartiteGraph α β).eccent (.inl a) :=
            (completeBipartiteGraph α β).edist_le_eccent
    | inr b =>
      obtain ⟨b', hb'⟩ := exists_ne b
      calc (2 : ℕ∞) = (completeBipartiteGraph α β).edist (.inr b) (.inr b') :=
            (edist_completeBipartiteGraph_inr_inr_of_ne hb'.symm).symm
        _ ≤ (completeBipartiteGraph α β).eccent (.inr b) :=
            (completeBipartiteGraph α β).edist_le_eccent

/-- When both parts are nontrivial, `completeBipartiteGraph α β` has radius `2`. -/
theorem radius_completeBipartiteGraph {α β : Type*} [Nontrivial α] [Nontrivial β] :
    (completeBipartiteGraph α β).radius = 2 := by
  simp [radius, eccent_completeBipartiteGraph]

/-- When both parts are nontrivial, `(completeBipartiteGraph α β).radius.toNat = 2`. -/
theorem toNat_radius_completeBipartiteGraph {α β : Type*} [Nontrivial α] [Nontrivial β] :
    (completeBipartiteGraph α β).radius.toNat = 2 := by
  rw [radius_completeBipartiteGraph]; rfl

/-- On a nontrivial vertex type, the complete graph `⊤` has radius `1`. -/
theorem radius_top_eq_one {V : Type*} [Nontrivial V] : (⊤ : SimpleGraph V).radius = 1 := by
  obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
  exact (IsUniversal.top (v := v)).radius_eq_one

/-- On a nontrivial vertex type, the complete graph `⊤` has `ℕ`-valued radius `1`. -/
theorem toNat_radius_top_eq_one {V : Type*} [Nontrivial V] :
    (⊤ : SimpleGraph V).radius.toNat = 1 := by
  rw [radius_top_eq_one, ENat.toNat_one]

end CompleteBipartiteAndTop

end SimpleGraph

end

public section

namespace SimpleGraph

private lemma exists_derangement_of_nontrivial (α : Type*) [Nontrivial α] :
    ∃ e : α ≃ α, ∀ x : α, e x ≠ x := by
  rcases finite_or_infinite α with hfin | hinf
  · let _ : Fintype α := Fintype.ofFinite α
    let e := Fintype.equivFin α
    have hcard : 2 ≤ Fintype.card α := Fintype.one_lt_card
    have : NeZero (Fintype.card α) := ⟨by omega⟩
    let shift : Fin (Fintype.card α) ≃ Fin (Fintype.card α) := Equiv.addRight 1
    refine ⟨e.trans (shift.trans e.symm), fun x hx ↦ ?_⟩
    have hx' : e x + 1 = e x := by simpa [shift] using congrArg e hx
    have h1 : (1 : Fin (Fintype.card α)) = 0 := by simpa using hx'
    have h1v := congrArg Fin.val h1
    rw [Fin.val_one' (Fintype.card α), Nat.mod_eq_of_lt (by omega), Fin.val_zero] at h1v
    omega
  · have hmk : Cardinal.mk (α × Bool) = Cardinal.mk α := by
      rw [Cardinal.mk_prod, Cardinal.lift_id', Cardinal.mk_bool, Cardinal.lift_ofNat]
      exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk α)
        (le_trans (by norm_num) (Cardinal.aleph0_le_mk α)) (by norm_num)
    obtain ⟨e⟩ := Cardinal.eq.mp hmk.symm
    let bnot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    let flip : α × Bool ≃ α × Bool := Equiv.prodCongr (Equiv.refl α) bnot
    refine ⟨e.trans (flip.trans e.symm), fun x hx ↦ ?_⟩
    have hx' : flip (e x) = e x := by simpa using congrArg e hx
    have hbool : (!(e x).2) = (e x).2 := congrArg Prod.snd hx'
    exact Bool.not_ne_self (e x).2 hbool

private noncomputable def nontrivialDerangement (α : Type*) [Nontrivial α] : α ≃ α :=
  (exists_derangement_of_nontrivial α).choose

private lemma nontrivialDerangement_ne {α : Type*} [Nontrivial α] (x : α) :
    nontrivialDerangement α x ≠ x :=
  (exists_derangement_of_nontrivial α).choose_spec x

/-- A part-preserving fixed-point-free automorphism of `completeBipartiteGraph α β` when both
parts are nontrivial, moving every vertex to a distinct vertex in its own part (distance `2`). -/
noncomputable def completeBipartiteShiftIso (α β : Type*) [Nontrivial α] [Nontrivial β] :
    completeBipartiteGraph α β ≃g completeBipartiteGraph α β :=
  completeBipartiteGraphCongr (nontrivialDerangement α) (nontrivialDerangement β)

/-- Every vertex of `completeBipartiteGraph α β` (`[Nontrivial α] [Nontrivial β]`) is at
distance `2` from its image under `SimpleGraph.completeBipartiteShiftIso α β`. -/
theorem dist_completeBipartiteGraph_shiftIso {α β : Type*} [Nontrivial α] [Nontrivial β]
    (v : α ⊕ β) :
    (completeBipartiteGraph α β).dist v (completeBipartiteShiftIso α β v) = 2 := by
  cases v with
  | inl a => exact dist_completeBipartiteGraph_inl_inl_of_ne (nontrivialDerangement_ne a).symm
  | inr b => exact dist_completeBipartiteGraph_inr_inr_of_ne (nontrivialDerangement_ne b).symm

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` non-vacuity witness for `SimpleGraph.IsWheel`. -/
theorem isWheel_wheelGraph_three : (wheelGraph 3).IsWheel := isWheel_wheelGraph (by decide)

/-- Negative `[Nontrivial]` non-tautology witness for `SimpleGraph.IsWheel`. -/
theorem not_isWheel_pathGraph_four : ¬ (pathGraph 4).IsWheel :=
  fun h ↦ h.not_isBipartite (isBipartite_pathGraph 4)

/-- Positive `[Nontrivial]` non-vacuity witness for `SimpleGraph.IsStar`. -/
theorem isStar_starGraph_fin_three : (starGraph (0 : Fin 3)).IsStar :=
  isStar_starGraph (0 : Fin 3)

/-- Negative `[Nontrivial]` non-tautology witness for `SimpleGraph.IsStar`. -/
theorem not_isStar_cycleGraph_four : ¬ (cycleGraph 4).IsStar := by
  intro h
  have h1 : (cycleGraph 4).radius = 1 := h.radius_eq_one
  rw [radius_cycleGraph (by decide)] at h1
  norm_num at h1

/-- Connectedness-sharpness witness for `SimpleGraph.Connected.toNat_radius_coronaK1` on the
disconnected graph `(⊥ : SimpleGraph (Fin 2))`. -/
theorem toNat_radius_coronaK1_bot_fin_two_ne :
    (⊥ : SimpleGraph (Fin 2)).coronaK1.radius.toNat ≠
      (⊥ : SimpleGraph (Fin 2)).radius.toNat + 1 := by
  rw [radius_coronaK1, radius_bot, top_add, ENat.toNat_top]
  decide

end Witnesses

end SimpleGraph
