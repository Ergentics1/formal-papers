module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.SimpleGraph.DegenerateMixing

/-!
# Odd Colorings, Parity Recoloring, and Adjacent Triangles

Theory of odd vertex colorings, the odd chromatic number $\chi_o(G)$, parity-based
punctured-neighborhood recoloring lemmas, triangles and graphs without adjacent triangles,
degree-$2$ neighbor counts ($k_i$-vertices), and unique complementary neighbors of degree-$2$
vertices on canonical `SimpleGraph` carriers.

## Main declarations

- **Odd colorings**: `SimpleGraph.colorClassSubFinset`, `SimpleGraph.colorClassNeighbors`,
  `SimpleGraph.HasOddColorAt`, `SimpleGraph.AdmitsOddColorAt`, `SimpleGraph.IsOddColoring`,
  `SimpleGraph.OddColorable`, `SimpleGraph.oddChromaticNumber`, `SimpleGraph.oddColorable_iff`,
  `SimpleGraph.oddChromaticNumber_spec`, `SimpleGraph.oddChromaticNumber_le_iff`,
  `SimpleGraph.le_oddChromaticNumber_iff`, `SimpleGraph.OddColorable.mono`,
  `SimpleGraph.OddColorable.colorable`, `SimpleGraph.Iso.isOddColoring_iff`,
  `SimpleGraph.Iso.oddColorable_iff`, `SimpleGraph.Iso.oddChromaticNumber_eq`,
  `SimpleGraph.oddColorable_iff_forall_connectedComponent`, `SimpleGraph.oddChromaticNumber_top`.
- **Parity recoloring**: `SimpleGraph.exists_odd_colorClassSubFinset_of_odd`,
  `SimpleGraph.admitsOddColorAt_of_odd_degree`, `SimpleGraph.admitsOddColorAt_of_degree_two_iff_ne`,
  `SimpleGraph.oddColorWitness`, `SimpleGraph.oddColorWitness_spec`,
  `SimpleGraph.admitsOddColorAt_update_of_ne`,
  `SimpleGraph.admitsOddColorAt_update_neighbor_of_ne_oddColorWitness`,
  `SimpleGraph.hasOddColorAt_update_neighbor_of_not_admitsOddColorAt`,
  `SimpleGraph.ne_and_admitsOddColorAt_update_two_vertex`,
  `SimpleGraph.admitsOddColorAt_update_neighbor_of_two_odd_colors`.
- **Triangles, $k_i$-vertices & degree-$2$ neighbors**: `SimpleGraph.IsThreeCycle`,
  `SimpleGraph.AdjacentThreeCycles`, `SimpleGraph.HasNoAdjacentTriangles`,
  `SimpleGraph.hasNoAdjacentTriangles_iff_unique_common_neighbor`,
  `SimpleGraph.HasNoAdjacentTriangles.subdivideEdge`, `SimpleGraph.twoNeighborFinset`,
  `SimpleGraph.twoNeighborCount`, `SimpleGraph.IsKiVertex`, `SimpleGraph.otherNeighbor`,
  `SimpleGraph.oddColorWitness_erase_eq_otherNeighbor`, plus concrete `[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph (IsProperColoring)

/-! ### 1. Color-Class Neighborhoods and Odd Colorings -/

section OddColoringDefs
variable {V W C : Type*}

/-- The subset of a finite vertex set `s` assigned color `α` by `c`. -/
def colorClassSubFinset [DecidableEq C] (s : Finset V) (c : V → C) (α : C) : Finset V :=
  s.filter (fun u ↦ c u = α)

lemma colorClassSubFinset_def [DecidableEq C] (s : Finset V) (c : V → C) (α : C) :
    colorClassSubFinset s c α = s.filter (fun u ↦ c u = α) := rfl

@[simp, grind =] lemma mem_colorClassSubFinset_iff [DecidableEq C] {s : Finset V} {c : V → C}
    {α : C} {u : V} : u ∈ colorClassSubFinset s c α ↔ u ∈ s ∧ c u = α := Finset.mem_filter

/-- The finite set of neighbors of `v` in `G` receiving color `α` under `c`. -/
def colorClassNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) (α : C) : Finset V := (G.neighborFinset v).filter (fun u ↦ c u = α)

lemma colorClassNeighbors_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) (α : C) :
    G.colorClassNeighbors c v α = (G.neighborFinset v).filter (fun u ↦ c u = α) := rfl

@[simp, grind =] lemma mem_colorClassNeighbors_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {c : V → C} {v u : V} {α : C} :
    u ∈ G.colorClassNeighbors c v α ↔ G.Adj v u ∧ c u = α := by simp [colorClassNeighbors]

lemma colorClassNeighbors_eq_colorClassSubFinset (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] (c : V → C) (v : V) (α : C) :
    G.colorClassNeighbors c v α = colorClassSubFinset (G.neighborFinset v) c α := rfl

/-- Color `α` appears an odd number of times in the open neighborhood of `v` under `c`. -/
def HasOddColorAt (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) (α : C) : Prop := Odd (G.colorClassNeighbors c v α).card

lemma hasOddColorAt_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) (α : C) :
    G.HasOddColorAt c v α = Odd (G.colorClassNeighbors c v α).card := rfl

@[simp, grind =] lemma hasOddColorAt_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} {v : V} {α : C} :
    G.HasOddColorAt c v α ↔ Odd (G.colorClassNeighbors c v α).card := Iff.rfl

/-- Vertex `v` satisfies the odd-coloring condition under `c`: if `v` is non-isolated, then some
color appears an odd number of times in its open neighborhood. -/
def AdmitsOddColorAt (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) : Prop := 0 < G.degree v → ∃ α : C, G.HasOddColorAt c v α

lemma admitsOddColorAt_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) :
    G.AdmitsOddColorAt c v = (0 < G.degree v → ∃ α : C, G.HasOddColorAt c v α) := rfl

@[simp, grind =] lemma admitsOddColorAt_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} {v : V} :
    G.AdmitsOddColorAt c v ↔ (0 < G.degree v → ∃ α : C, G.HasOddColorAt c v α) := Iff.rfl

lemma HasOddColorAt.admitsOddColorAt {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} {v : V} {α : C} (h : G.HasOddColorAt c v α) :
    G.AdmitsOddColorAt c v := fun _ ↦ ⟨α, h⟩

lemma admitsOddColorAt_of_degree_eq_zero {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (c : V → C) {v : V} (hv : G.degree v = 0) :
    G.AdmitsOddColorAt c v := fun hpos ↦ absurd (hv ▸ hpos) (lt_irrefl 0)

/-- An *odd coloring* of `G` is a proper vertex coloring in which every non-isolated vertex admits
a color appearing an odd number of times in its open neighborhood. -/
def IsOddColoring (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) : Prop := IsProperColoring G c ∧ ∀ v : V, G.AdmitsOddColorAt c v

lemma isOddColoring_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) :
    G.IsOddColoring c = (IsProperColoring G c ∧ ∀ v : V, G.AdmitsOddColorAt c v) := rfl

@[simp, grind =] lemma isOddColoring_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} :
    G.IsOddColoring c ↔ IsProperColoring G c ∧ ∀ v : V, G.AdmitsOddColorAt c v := Iff.rfl

lemma IsOddColoring.isProperColoring {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} (hc : G.IsOddColoring c) : IsProperColoring G c := hc.1

lemma IsOddColoring.admitsOddColorAt {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} (hc : G.IsOddColoring c) (v : V) :
    G.AdmitsOddColorAt c v := hc.2 v

/-- `SimpleGraph.colorClassNeighbors` is independent of the `DecidableRel G.Adj` instance. -/
theorem colorClassNeighbors_congr_decidable (G : SimpleGraph V) [Fintype V] [DecidableEq C]
    (c : V → C) (v : V) (α : C) (d₁ d₂ : DecidableRel G.Adj) :
    @colorClassNeighbors V C G _ d₁ _ c v α = @colorClassNeighbors V C G _ d₂ _ c v α := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- `SimpleGraph.HasOddColorAt` is independent of the `DecidableRel G.Adj` instance. -/
theorem hasOddColorAt_congr_decidable (G : SimpleGraph V) [Fintype V] [DecidableEq C]
    (c : V → C) (v : V) (α : C) (d₁ d₂ : DecidableRel G.Adj) :
    @HasOddColorAt V C G _ d₁ _ c v α ↔ @HasOddColorAt V C G _ d₂ _ c v α := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- `SimpleGraph.AdmitsOddColorAt` is independent of the `DecidableRel G.Adj` instance. -/
theorem admitsOddColorAt_congr_decidable (G : SimpleGraph V) [Fintype V] [DecidableEq C]
    (c : V → C) (v : V) (d₁ d₂ : DecidableRel G.Adj) :
    @AdmitsOddColorAt V C G _ d₁ _ c v ↔ @AdmitsOddColorAt V C G _ d₂ _ c v := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- `SimpleGraph.IsOddColoring` is independent of the `DecidableRel G.Adj` instance. -/
theorem isOddColoring_congr_decidable (G : SimpleGraph V) [Fintype V] [DecidableEq C]
    (c : V → C) (d₁ d₂ : DecidableRel G.Adj) :
    @IsOddColoring V C G _ d₁ _ c ↔ @IsOddColoring V C G _ d₂ _ c := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma isOddColoring_congr_inst (G : SimpleGraph V) [DecidableEq C] (c : V → C)
    (f₁ f₂ : Fintype V) (d₁ d₂ : DecidableRel G.Adj) :
    @IsOddColoring V C G f₁ d₁ _ c ↔ @IsOddColoring V C G f₂ d₂ _ c := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl

/-- A finite simple graph `G` is *odd `k`-colorable* if it admits an odd coloring using `Fin k`
(independent of `Fintype` and `DecidableRel` instances). -/
def OddColorable (G : SimpleGraph V) [Finite V] (k : ℕ) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∃ c : V → Fin k, G.IsOddColoring c

lemma oddColorable_def (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.OddColorable k = (let _ : Fintype V := Fintype.ofFinite V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∃ c : V → Fin k, G.IsOddColoring c) := rfl

/-- Characterization of `SimpleGraph.OddColorable` with respect to any `Fintype V` and
`DecidableRel G.Adj`. -/
theorem oddColorable_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ} :
    G.OddColorable k ↔ ∃ c : V → Fin k, G.IsOddColoring c := by
  rw [oddColorable_def]; exact exists_congr fun c ↦ isOddColoring_congr_inst G c _ _ _ _

/-- The *odd chromatic number* $\chi_o(G)$ of a finite simple graph `G`: the smallest natural number
`k` for which `G` is odd `k`-colorable. -/
noncomputable def oddChromaticNumber (G : SimpleGraph V) [Finite V] : ℕ :=
  sInf {k : ℕ | G.OddColorable k}

lemma oddChromaticNumber_def (G : SimpleGraph V) [Finite V] :
    G.oddChromaticNumber = sInf {k : ℕ | G.OddColorable k} := rfl

/-- Every finite simple graph on `V` is odd `|V|`-colorable. -/
theorem oddColorable_card (G : SimpleGraph V) [Fintype V] : G.OddColorable (Fintype.card V) := by
  classical
  refine oddColorable_iff.mpr
    ⟨Fintype.equivFin V, fun _ _ huv h ↦ huv.ne ((Fintype.equivFin V).injective h), fun v hv ↦ ?_⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree v ▸ hv)
  have hsub : G.colorClassNeighbors (Fintype.equivFin V) v (Fintype.equivFin V u) = {u} := by
    ext x; simp only [mem_colorClassNeighbors_iff, Finset.mem_singleton, Equiv.apply_eq_iff_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (G.mem_neighborFinset v u).mp hu, h⟩⟩
  exact ⟨Fintype.equivFin V u, by simp [hasOddColorAt_iff, hsub]⟩

/-- Every finite simple graph `G` is odd `G.oddChromaticNumber`-colorable. -/
theorem oddChromaticNumber_spec (G : SimpleGraph V) [Finite V] :
    G.OddColorable G.oddChromaticNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {k : ℕ | G.OddColorable k}) ⟨Fintype.card V, G.oddColorable_card⟩

/-- If `G` is odd `k`-colorable, then `G.oddChromaticNumber ≤ k`. -/
theorem oddChromaticNumber_le {G : SimpleGraph V} [Finite V] {k : ℕ} (hk : G.OddColorable k) :
    G.oddChromaticNumber ≤ k := Nat.sInf_le hk

/-- Monotonicity of `SimpleGraph.OddColorable` in the number of colors. -/
theorem OddColorable.mono {G : SimpleGraph V} [Finite V] {k l : ℕ}
    (hk : G.OddColorable k) (hkl : k ≤ l) : G.OddColorable l := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨c, hc⟩ := oddColorable_iff.mp hk
  refine oddColorable_iff.mpr ⟨Fin.castLE hkl ∘ c,
    fun _ _ huv h ↦ hc.isProperColoring huv (Fin.castLE_injective hkl h), fun v hv ↦ ?_⟩
  obtain ⟨α, hα⟩ := hc.admitsOddColorAt v hv
  have heq : G.colorClassNeighbors (Fin.castLE hkl ∘ c) v (Fin.castLE hkl α) =
      G.colorClassNeighbors c v α := by ext x; simp [(Fin.castLE_injective hkl).eq_iff]
  exact ⟨Fin.castLE hkl α, by rwa [hasOddColorAt_iff, heq]⟩

/-- `G.oddChromaticNumber ≤ k` if and only if `G` is odd `k`-colorable. -/
theorem oddChromaticNumber_le_iff {G : SimpleGraph V} [Finite V] {k : ℕ} :
    G.oddChromaticNumber ≤ k ↔ G.OddColorable k :=
  ⟨fun h ↦ G.oddChromaticNumber_spec.mono h, oddChromaticNumber_le⟩

/-- `k ≤ G.oddChromaticNumber` if and only if `G` is not odd `l`-colorable for any `l < k`. -/
theorem le_oddChromaticNumber_iff {G : SimpleGraph V} [Finite V] {k : ℕ} :
    k ≤ G.oddChromaticNumber ↔ ∀ l < k, ¬ G.OddColorable l :=
  ⟨fun hk _ hlt hl ↦ absurd (oddChromaticNumber_le hl) (not_le_of_gt (hlt.trans_le hk)),
    fun h ↦ not_lt.mp fun hlt ↦ h _ hlt G.oddChromaticNumber_spec⟩

/-- The odd chromatic number of a finite simple graph never exceeds its vertex count. -/
theorem oddChromaticNumber_le_card (G : SimpleGraph V) [Fintype V] :
    G.oddChromaticNumber ≤ Fintype.card V := oddChromaticNumber_le G.oddColorable_card

/-- Every odd `k`-colorable graph is `k`-colorable. -/
theorem OddColorable.colorable {G : SimpleGraph V} [Finite V] {k : ℕ} (h : G.OddColorable k) :
    G.Colorable k := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨c, hc⟩ := oddColorable_iff.mp h; exact ⟨hc.isProperColoring.toColoring⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsOddColoring`. -/
theorem Iso.isOddColoring_iff {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableEq C] (e : G ≃g H) (c : W → C) :
    G.IsOddColoring (c ∘ e) ↔ H.IsOddColoring c := by
  have hcard : ∀ (v : V) (α : C),
      (H.colorClassNeighbors c (e v) α).card = (G.colorClassNeighbors (c ∘ e) v α).card := by
    intro v α
    have hmap : H.colorClassNeighbors c (e v) α =
        (G.colorClassNeighbors (c ∘ e) v α).map e.toEquiv.toEmbedding := by
      ext w; simp only [mem_colorClassNeighbors_iff, Finset.mem_map, RelIso.coe_fn_toEquiv,
        Function.Embedding.coeFn_mk, Function.comp_apply]
      exact ⟨fun ⟨hadj, hcw⟩ ↦ ⟨e.symm w, ⟨by simpa using e.symm.map_adj_iff.mpr hadj,
          by simpa using hcw⟩, e.apply_symm_apply w⟩,
        fun ⟨u, ⟨hadj, hcu⟩, hw⟩ ↦ hw ▸ ⟨e.map_adj_iff.mpr hadj, hcu⟩⟩
    rw [hmap, Finset.card_map]
  refine ⟨fun hG ↦ ⟨fun u v huv ↦ by simpa using hG.isProperColoring (e.symm.map_adj_iff.mpr huv),
    fun w hw ↦ ?_⟩, fun hH ↦ ⟨fun _ _ huv ↦ hH.isProperColoring (e.map_adj_iff.mpr huv),
    fun v hv ↦ ?_⟩⟩
  · obtain ⟨α, hα⟩ := hG.admitsOddColorAt (e.symm w) (by simpa [e.symm.degree_eq w] using hw)
    exact ⟨α, by rw [hasOddColorAt_iff, ← e.apply_symm_apply w, hcard]; exact hα⟩
  · obtain ⟨α, hα⟩ := hH.admitsOddColorAt (e v) (by simpa [e.degree_eq v] using hv)
    exact ⟨α, by rwa [hasOddColorAt_iff, ← hcard v α]⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.OddColorable`. -/
theorem Iso.oddColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} [Finite V] [Finite W]
    (e : G ≃g H) (k : ℕ) : G.OddColorable k ↔ H.OddColorable k := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [G.oddColorable_iff, H.oddColorable_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, (e.isOddColoring_iff (c ∘ e.symm)).mp ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ e, (e.isOddColoring_iff c).mpr hc⟩⟩
  convert hc using 1; ext v; simp

/-- Graph isomorphisms preserve `SimpleGraph.oddChromaticNumber`. -/
theorem Iso.oddChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} [Finite V] [Finite W]
    (e : G ≃g H) : G.oddChromaticNumber = H.oddChromaticNumber := by
  simp only [oddChromaticNumber_def]; congr 1; ext k; exact e.oddColorable_iff k

/-- Every simple graph on an empty vertex type is odd `k`-colorable for every `k : ℕ`. -/
theorem oddColorable_of_isEmpty (G : SimpleGraph V) [Finite V] [IsEmpty V] (k : ℕ) :
    G.OddColorable k := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [oddColorable_iff]; exact ⟨isEmptyElim, fun u ↦ isEmptyElim u, fun v ↦ isEmptyElim v⟩

private lemma connectedComponent_induce_degree_and_colorClass {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] (comp : G.ConnectedComponent)
    [Fintype {v : V | G.connectedComponentMk v = comp}]
    (col₁ : V → C) (col₂ : {v : V | G.connectedComponentMk v = comp} → C)
    (hagree : ∀ x, col₂ x = col₁ x.1) (x : {v : V | G.connectedComponentMk v = comp}) :
    (G.induce {v : V | G.connectedComponentMk v = comp}).degree x = G.degree x.1 ∧
      ∀ α : C,
        ((G.induce {v : V | G.connectedComponentMk v = comp}).colorClassNeighbors col₂ x α).card =
          (G.colorClassNeighbors col₁ x.1 α).card := by
  have hmapN : G.neighborFinset x.1 =
      ((G.induce {v : V | G.connectedComponentMk v = comp}).neighborFinset x).map
        (Function.Embedding.subtype _) := by
    ext u; simp only [mem_neighborFinset, Finset.mem_map, Function.Embedding.coe_subtype,
      Subtype.exists]
    exact ⟨fun hadj ↦ ⟨u, (ConnectedComponent.sound (Adj.reachable hadj.symm)).trans x.2, hadj,
      rfl⟩, fun ⟨_, _, hadj, hu⟩ ↦ hu ▸ hadj⟩
  refine ⟨by rw [← G.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    hmapN, Finset.card_map], fun α ↦ ?_⟩
  have hmapC : G.colorClassNeighbors col₁ x.1 α =
      ((G.induce {v : V | G.connectedComponentMk v = comp}).colorClassNeighbors col₂ x α).map
        (Function.Embedding.subtype _) := by
    ext u; simp only [mem_colorClassNeighbors_iff, Finset.mem_map, Function.Embedding.coe_subtype,
      Subtype.exists]
    exact ⟨fun ⟨hadj, hcu⟩ ↦
      have hu := (ConnectedComponent.sound (Adj.reachable hadj.symm)).trans x.2
      ⟨u, hu, ⟨hadj, (hagree ⟨u, hu⟩).trans hcu⟩, rfl⟩,
      fun ⟨u, hu, ⟨hadj, hcu⟩, hux⟩ ↦ hux ▸ ⟨hadj, (hagree ⟨u, hu⟩).symm.trans hcu⟩⟩
  rw [hmapC, Finset.card_map]

/-- A finite simple graph is odd `k`-colorable if and only if each of its connected components is
odd `k`-colorable. -/
theorem oddColorable_iff_forall_connectedComponent (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.OddColorable k ↔
      ∀ c : G.ConnectedComponent,
        (G.induce {v : V | G.connectedComponentMk v = c}).OddColorable k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hG comp ↦ ?_, fun hcomps ↦ ?_⟩
  · obtain ⟨col, hcol⟩ := oddColorable_iff.mp hG
    refine oddColorable_iff.mpr ⟨fun x ↦ col x.1, fun _ _ hxy ↦ hcol.isProperColoring hxy,
      fun x hx ↦ ?_⟩
    have hcc := connectedComponent_induce_degree_and_colorClass comp col (fun y ↦ col y.1)
      (fun _ ↦ rfl) x
    obtain ⟨α, hα⟩ := hcol.admitsOddColorAt x.1 (hcc.1 ▸ hx)
    exact ⟨α, by rwa [hasOddColorAt_iff, hcc.2 α]⟩
  · choose f hf using fun comp ↦ oddColorable_iff.mp (hcomps comp)
    have hcast : ∀ {c₁ c₂ : G.ConnectedComponent} (hc : c₁ = c₂) (v : V)
        (hv : G.connectedComponentMk v = c₁), f c₁ ⟨v, hv⟩ = f c₂ ⟨v, hv.trans hc⟩ := by
      rintro c _ rfl _ _; rfl
    refine oddColorable_iff.mpr ⟨fun v ↦ f (G.connectedComponentMk v) ⟨v, rfl⟩, fun u v huv ↦ ?_,
      fun v hv ↦ ?_⟩
    · have hcomp : G.connectedComponentMk v = G.connectedComponentMk u :=
        ConnectedComponent.sound (Adj.reachable huv.symm)
      simpa only [hcast hcomp v rfl] using
        (hf (G.connectedComponentMk u)).isProperColoring (u := ⟨u, rfl⟩) (v := ⟨v, hcomp⟩) huv
    · set comp := G.connectedComponentMk v
      have hcc := connectedComponent_induce_degree_and_colorClass comp
        (fun w ↦ f (G.connectedComponentMk w) ⟨w, rfl⟩) (f comp)
        (fun ⟨w, hw⟩ ↦ (hcast hw w rfl).symm) ⟨v, rfl⟩
      obtain ⟨α, hα⟩ := (hf comp).admitsOddColorAt ⟨v, rfl⟩ (hcc.1.symm ▸ hv)
      exact ⟨α, by rwa [hasOddColorAt_iff, ← hcc.2 α]⟩

/-- Every proper coloring of a complete graph `⊤` is injective. -/
theorem IsProperColoring.injective_of_top {c : V → C}
    (hc : IsProperColoring (⊤ : SimpleGraph V) c) : Function.Injective c :=
  fun _ _ huv ↦ by_contra fun hne ↦ hc hne huv

/-- The odd chromatic number of the complete graph on a finite type `V` equals `Fintype.card V`. -/
theorem oddChromaticNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).oddChromaticNumber = Fintype.card V := by
  classical
  apply le_antisymm (oddChromaticNumber_le_card ⊤)
  obtain ⟨c, hc⟩ := oddColorable_iff.mp (oddChromaticNumber_spec (⊤ : SimpleGraph V))
  simpa using Fintype.card_le_of_injective c
    (SimpleGraph.IsProperColoring.injective_of_top hc.isProperColoring)

/-- The complete graph $K_7$ on `Fin 7` has odd chromatic number `7`. -/
theorem oddChromaticNumber_top_fin_seven :
    (⊤ : SimpleGraph (Fin 7)).oddChromaticNumber = 7 := by
  simpa using oddChromaticNumber_top (V := Fin 7)
end OddColoringDefs

/-! ### 2. Parity and Punctured-Neighborhood Recoloring Toolkit -/

section ParityRecoloring
variable {V C : Type*}

private lemma even_sum_of_forall_even {ι : Type*} (t : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ t, Even (f i)) : Even (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- If a finite vertex set `s` has odd cardinality, then for any coloring `c : V → C` some color
appears an odd number of times on `s`. -/
theorem exists_odd_colorClassSubFinset_of_odd [DecidableEq C] {s : Finset V} {c : V → C}
    (hs : Odd s.card) : ∃ α : C, Odd (colorClassSubFinset s c α).card := by
  by_contra hall; push Not at hall
  have hsum : s.card = ∑ α ∈ s.image c, (colorClassSubFinset s c α).card := by
    simpa [colorClassSubFinset_def] using Finset.card_eq_sum_card_image c s
  exact (Nat.not_even_iff_odd.mpr hs)
    (hsum ▸ even_sum_of_forall_even (s.image c) _ fun α _ ↦ hall α)

/-- Any vertex of odd degree satisfies `SimpleGraph.AdmitsOddColorAt` under every coloring. -/
theorem admitsOddColorAt_of_odd_degree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (c : V → C) {v : V} (hv : Odd (G.degree v)) :
    G.AdmitsOddColorAt c v := fun _ ↦ by
  obtain ⟨α, hα⟩ := exists_odd_colorClassSubFinset_of_odd (c := c)
    (by rwa [G.card_neighborFinset_eq_degree] : Odd (G.neighborFinset v).card)
  exact ⟨α, by rwa [hasOddColorAt_iff, colorClassNeighbors_eq_colorClassSubFinset]⟩

/-- The open neighborhood of a degree-$2$ vertex `w` with neighbors `u ≠ v` is `{u, v}`. -/
theorem neighborFinset_eq_pair_of_degree_two {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] {w u v : V} (hd : G.degree w = 2) (hu : G.Adj w u) (hv : G.Adj w v)
    (huv : u ≠ v) : G.neighborFinset w = {u, v} := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx.elim (· ▸ (G.mem_neighborFinset w u).mpr hu) (· ▸ (G.mem_neighborFinset w v).mpr hv)
  · rw [G.card_neighborFinset_eq_degree, hd, Finset.card_pair huv]

/-- A degree-$2$ vertex `w` with distinct neighbors `u, v` admits an odd color under `c` if and
only if `u` and `v` receive distinct colors. -/
theorem admitsOddColorAt_of_degree_two_iff_ne {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {c : V → C} {w u v : V} (hd : G.degree w = 2)
    (hu : G.Adj w u) (hv : G.Adj w v) (huv : u ≠ v) : G.AdmitsOddColorAt c w ↔ c u ≠ c v := by
  classical
  have hN : G.neighborFinset w = {u, v} := neighborFinset_eq_pair_of_degree_two hd hu hv huv
  refine ⟨fun hadm heq ↦ ?_, fun hne ↦ HasOddColorAt.admitsOddColorAt (α := c u) ?_⟩
  · obtain ⟨α, hα⟩ := hadm (by omega)
    rw [hasOddColorAt_iff, colorClassNeighbors_def, hN] at hα
    by_cases hαu : c u = α
    · have hf : ({u, v} : Finset V).filter (fun x ↦ c x = α) = {u, v} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          and_iff_left_iff_imp]; rintro (rfl | rfl); exacts [hαu, heq.symm.trans hαu]
      rw [hf, Finset.card_pair huv] at hα; exact (Nat.not_odd_iff_even.mpr even_two) hα
    · have hf : ({u, v} : Finset V).filter (fun x ↦ c x = α) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl); exacts [hαu, fun h ↦ hαu (heq.trans h)]
      rw [hf, Finset.card_empty] at hα; exact (Nat.not_odd_iff_even.mpr Even.zero) hα
  · have hf : ({u, v} : Finset V).filter (fun x ↦ c x = c u) = {u} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hcx⟩ ↦ hx.elim id fun h ↦ absurd (h ▸ hcx).symm hne,
        fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩
    rw [hasOddColorAt_iff, colorClassNeighbors_def, hN, hf, Finset.card_singleton]; exact odd_one

/-- Canonical choice of a color appearing an odd number of times in `s` under `c`, defaulting to
`d` if every color occurs evenly often in `s`. -/
noncomputable def oddColorWitness [DecidableEq C] (s : Finset V) (c : V → C) (d : C) : C := by
  classical exact if h : ∃ α : C, Odd (colorClassSubFinset s c α).card then h.choose else d

lemma oddColorWitness_def [DecidableEq C] (s : Finset V) (c : V → C) (d : C) :
    oddColorWitness s c d = (by classical
      exact if h : ∃ α : C, Odd (colorClassSubFinset s c α).card then h.choose else d) := rfl

/-- Whenever some color appears oddly often in `s` under `c`, `oddColorWitness s c d` is such a
color. -/
theorem oddColorWitness_spec [DecidableEq C] {s : Finset V} {c : V → C} {d : C}
    (h : ∃ α : C, Odd (colorClassSubFinset s c α).card) :
    Odd (colorClassSubFinset s c (oddColorWitness s c d)).card := by
  classical
  rw [oddColorWitness_def, dite_eq_left h]; exact h.choose_spec

/-- Recoloring `w` to `α` leaves the `β`-colored neighborhood of `v` unchanged whenever `β` differs
from both `c w` and `α`. -/
theorem colorClassNeighbors_update_of_ne {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [DecidableEq C] {c : V → C} {v w : V} {α β : C} (hcw : c w ≠ β) (hα : α ≠ β) :
    G.colorClassNeighbors (Function.update c w α) v β = G.colorClassNeighbors c v β := by
  ext u; simp only [mem_colorClassNeighbors_iff]
  by_cases hu : u = w; · subst hu; simp [hcw, hα]
  · simp [Function.update_of_ne hu]

/-- Recoloring `w` to `α` preserves `HasOddColorAt` for any `β` distinct from `c w` and `α`. -/
theorem hasOddColorAt_update_of_ne {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [DecidableEq C] {c : V → C} {v w : V} {α β : C} (hcw : c w ≠ β) (hα : α ≠ β) :
    G.HasOddColorAt (Function.update c w α) v β ↔ G.HasOddColorAt c v β := by
  rw [hasOddColorAt_iff, hasOddColorAt_iff, colorClassNeighbors_update_of_ne hcw hα]

/-- If `β` is an odd-multiplicity color at `v` distinct from `c w` and `α`, then `v` still admits
an odd color after recoloring `w` to `α`. -/
theorem admitsOddColorAt_update_of_ne {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [DecidableEq C] {c : V → C} {v w : V} {α β : C}
    (h : G.HasOddColorAt c v β) (hcw : c w ≠ β) (hα : α ≠ β) :
    G.AdmitsOddColorAt (Function.update c w α) v :=
  ((hasOddColorAt_update_of_ne hcw hα).mpr h).admitsOddColorAt

private lemma admitsOddColorAt_update_self {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [DecidableEq C] (c : V → C) (w : V) (α : C) :
    G.AdmitsOddColorAt (Function.update c w α) w ↔ G.AdmitsOddColorAt c w := by
  have hcol : ∀ β : C, G.colorClassNeighbors (Function.update c w α) w β =
      G.colorClassNeighbors c w β := fun β ↦ by
    ext u; simp only [mem_colorClassNeighbors_iff]
    exact and_congr_right fun hadj ↦ by rw [Function.update_of_ne hadj.ne.symm]
  simp only [admitsOddColorAt_iff, hasOddColorAt_iff, hcol]

private lemma colorClassNeighbors_update_eq_insert {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq C] {c : V → C} {z w : V} {α : C}
    (hzw : G.Adj z w) : G.colorClassNeighbors (Function.update c w α) z α =
      insert w (colorClassSubFinset ((G.neighborFinset z).erase w) c α) := by
  ext u; simp only [mem_colorClassNeighbors_iff, Finset.mem_insert, mem_colorClassSubFinset_iff,
    Finset.mem_erase, mem_neighborFinset]
  by_cases hu : u = w; · subst hu; simp [hzw]
  · simp [hu]

private lemma colorClassNeighbors_update_of_ne_color {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq C] {c : V → C} {z w : V} {α γ : C}
    (hγα : γ ≠ α) : G.colorClassNeighbors (Function.update c w α) z γ =
      colorClassSubFinset ((G.neighborFinset z).erase w) c γ := by
  ext u; simp only [mem_colorClassNeighbors_iff, mem_colorClassSubFinset_iff, Finset.mem_erase,
    mem_neighborFinset]
  by_cases hu : u = w; · subst hu; simp [hγα.symm]
  · simp [hu]

/-- **Universal single-neighbor update lemma**: if `z` is adjacent to `w` and the new color `α`
for `w` avoids `oddColorWitness ((G.neighborFinset z).erase w) c d`, then `z` admits an odd color
under `Function.update c w α`. -/
theorem admitsOddColorAt_update_neighbor_of_ne_oddColorWitness {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq C] {c : V → C} {z w : V} {α d : C}
    (hzw : G.Adj z w) (hα : α ≠ oddColorWitness ((G.neighborFinset z).erase w) c d) :
    G.AdmitsOddColorAt (Function.update c w α) z := by
  set s := (G.neighborFinset z).erase w
  by_cases hex : ∃ γ : C, Odd (colorClassSubFinset s c γ).card
  · refine HasOddColorAt.admitsOddColorAt (α := oddColorWitness s c d) ?_
    rw [hasOddColorAt_iff, colorClassNeighbors_update_of_ne_color hα.symm]
    exact oddColorWitness_spec hex
  · push Not at hex
    have hnotmem : w ∉ colorClassSubFinset s c α := fun hm ↦
      (Finset.mem_erase.mp (mem_colorClassSubFinset_iff.mp hm).1).1 rfl
    refine HasOddColorAt.admitsOddColorAt (α := α) ?_
    rw [hasOddColorAt_iff, colorClassNeighbors_update_eq_insert hzw,
      Finset.card_insert_of_notMem hnotmem]
    exact (hex α).add_one

/-- **Parity flip lemma**: if `¬ G.AdmitsOddColorAt c x`, `G.Adj x w`, and `α ≠ c w`, then both
`c w` and `α` have odd multiplicity at `x` under `Function.update c w α`. -/
theorem hasOddColorAt_update_neighbor_of_not_admitsOddColorAt {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq C] {c : V → C} {x w : V} {α : C}
    (hx : ¬ G.AdmitsOddColorAt c x) (hxw : G.Adj x w) (hα : α ≠ c w) :
    G.HasOddColorAt (Function.update c w α) x (c w) ∧
      G.HasOddColorAt (Function.update c w α) x α := by
  set s := (G.neighborFinset x).erase w
  have hall_even : ∀ γ : C, Even (G.colorClassNeighbors c x γ).card := fun γ ↦
    Nat.not_odd_iff_even.mp fun hodd ↦ hx fun _ ↦ ⟨γ, hodd⟩
  have hnotmem : ∀ γ : C, w ∉ colorClassSubFinset s c γ := fun _ hm ↦
    (Finset.mem_erase.mp (mem_colorClassSubFinset_iff.mp hm).1).1 rfl
  have hself : Function.update c w (c w) = c := Function.update_eq_self w c
  constructor
  · have hcw_even : Even (G.colorClassNeighbors c x (c w)).card := hall_even (c w)
    have hins : G.colorClassNeighbors c x (c w) = insert w (colorClassSubFinset s c (c w)) := by
      simpa [hself] using colorClassNeighbors_update_eq_insert (c := c) (α := c w) hxw
    rw [hins, Finset.card_insert_of_notMem (hnotmem (c w))] at hcw_even
    rw [hasOddColorAt_iff, colorClassNeighbors_update_of_ne_color hα.symm]
    exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hcw_even)
  · have hα_even : Even (G.colorClassNeighbors c x α).card := hall_even α
    have heq : G.colorClassNeighbors c x α = colorClassSubFinset s c α := by
      simpa [hself] using colorClassNeighbors_update_of_ne_color (c := c) (z := x) (w := w) hα
    rw [heq] at hα_even
    rw [hasOddColorAt_iff, colorClassNeighbors_update_eq_insert hxw,
      Finset.card_insert_of_notMem (hnotmem α)]
    exact hα_even.add_one

/-- **Degree-$2$ vertex repair lemma**: recoloring a degree-$2$ vertex `w` with distinct differently
colored neighbors `u, v` outside `{c u, c v}` and their punctured odd-color witnesses preserves
properness at `w` and `AdmitsOddColorAt` at `w`, `u`, and `v`. -/
theorem ne_and_admitsOddColorAt_update_two_vertex {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq C] {c : V → C} {w u v : V} {β d : C}
    (hd : G.degree w = 2) (hu : G.Adj w u) (hv : G.Adj w v) (huv : u ≠ v) (hcuv : c u ≠ c v)
    (hβ : β ∉ ({c u, c v, oddColorWitness ((G.neighborFinset u).erase w) c d,
      oddColorWitness ((G.neighborFinset v).erase w) c d} : Finset C)) :
    β ≠ c u ∧ β ≠ c v ∧ G.AdmitsOddColorAt (Function.update c w β) w ∧
      G.AdmitsOddColorAt (Function.update c w β) u ∧
      G.AdmitsOddColorAt (Function.update c w β) v := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hβ
  rcases hβ with ⟨hβu, hβv, hβwu, hβwv⟩
  exact ⟨hβu, hβv, (admitsOddColorAt_update_self c w β).mpr
      ((admitsOddColorAt_of_degree_two_iff_ne hd hu hv huv).mpr hcuv),
    admitsOddColorAt_update_neighbor_of_ne_oddColorWitness hu.symm hβwu,
    admitsOddColorAt_update_neighbor_of_ne_oddColorWitness hv.symm hβwv⟩

/-- **Two-odd-colors preservation lemma**: if `x` has two distinct odd-multiplicity colors
`α₁ ≠ α₂` both different from `c w`, then recoloring `w` to *any* color `β` preserves
`AdmitsOddColorAt` at `x`. -/
theorem admitsOddColorAt_update_neighbor_of_two_odd_colors {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq C] {c : V → C} {x w : V} {α₁ α₂ : C}
    (hne : α₁ ≠ α₂) (h₁ : G.HasOddColorAt c x α₁) (h₂ : G.HasOddColorAt c x α₂)
    (hcw₁ : c w ≠ α₁) (hcw₂ : c w ≠ α₂) (β : C) :
    G.AdmitsOddColorAt (Function.update c w β) x := by
  by_cases hβ : β = α₁
  · exact admitsOddColorAt_update_of_ne h₂ hcw₂ (hβ ▸ hne)
  · exact admitsOddColorAt_update_of_ne h₁ hcw₁ hβ
end ParityRecoloring

/-! ### 3. Triangles, Adjacent Triangles, $k_i$-Vertices, and Degree-$2$ Complementary Neighbors -/

section TrianglesAndKiVertices
variable {V W C : Type*}

/-- A finite vertex set `s` forms a *triangle* ($3$-cycle) in `G` if `|s| = 3` and `(s : Set V)` is
pairwise adjacent. -/
def IsThreeCycle (G : SimpleGraph V) (s : Finset V) : Prop :=
  s.card = 3 ∧ (s : Set V).Pairwise G.Adj

lemma isThreeCycle_def (G : SimpleGraph V) (s : Finset V) :
    G.IsThreeCycle s = (s.card = 3 ∧ (s : Set V).Pairwise G.Adj) := rfl

@[simp, grind =] lemma isThreeCycle_iff {G : SimpleGraph V} {s : Finset V} :
    G.IsThreeCycle s ↔ s.card = 3 ∧ (s : Set V).Pairwise G.Adj := Iff.rfl

/-- Two triangles `s₁` and `s₂` in `G` are *adjacent* if they are distinct and share an edge. -/
def AdjacentThreeCycles (G : SimpleGraph V) (s₁ s₂ : Finset V) : Prop :=
  let _ : DecidableEq V := Classical.decEq V
  G.IsThreeCycle s₁ ∧ G.IsThreeCycle s₂ ∧ s₁ ≠ s₂ ∧ 2 ≤ (s₁ ∩ s₂).card

lemma adjacentThreeCycles_def (G : SimpleGraph V) (s₁ s₂ : Finset V) :
    G.AdjacentThreeCycles s₁ s₂ = (let _ : DecidableEq V := Classical.decEq V
      G.IsThreeCycle s₁ ∧ G.IsThreeCycle s₂ ∧ s₁ ≠ s₂ ∧ 2 ≤ (s₁ ∩ s₂).card) := rfl

lemma adjacentThreeCycles_iff [DecidableEq V] {G : SimpleGraph V} {s₁ s₂ : Finset V} :
    G.AdjacentThreeCycles s₁ s₂ ↔
      G.IsThreeCycle s₁ ∧ G.IsThreeCycle s₂ ∧ s₁ ≠ s₂ ∧ 2 ≤ (s₁ ∩ s₂).card := by
  rw [adjacentThreeCycles_def]; cases Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- A simple graph `G` has *no adjacent triangles* if no two distinct triangles share an edge. -/
def HasNoAdjacentTriangles (G : SimpleGraph V) : Prop :=
  ∀ s₁ s₂ : Finset V, ¬ G.AdjacentThreeCycles s₁ s₂

lemma hasNoAdjacentTriangles_def (G : SimpleGraph V) :
    G.HasNoAdjacentTriangles = ∀ s₁ s₂ : Finset V, ¬ G.AdjacentThreeCycles s₁ s₂ := rfl

@[simp, grind =] lemma hasNoAdjacentTriangles_iff {G : SimpleGraph V} :
    G.HasNoAdjacentTriangles ↔ ∀ s₁ s₂ : Finset V, ¬ G.AdjacentThreeCycles s₁ s₂ := Iff.rfl

/-- A simple graph has no adjacent triangles if and only if every pair of adjacent vertices has at
most one common neighbor. -/
theorem hasNoAdjacentTriangles_iff_unique_common_neighbor {G : SimpleGraph V} :
    G.HasNoAdjacentTriangles ↔
      ∀ ⦃u v w₁ w₂ : V⦄, G.Adj u v → G.Adj u w₁ → G.Adj v w₁ → G.Adj u w₂ → G.Adj v w₂ →
        w₁ = w₂ := by
  classical
  refine ⟨fun hG u v w₁ w₂ huv hu₁ hv₁ hu₂ hv₂ ↦ by_contra fun h12 ↦ ?_, fun huniq s₁ s₂ hadj ↦ ?_⟩
  · have htri : ∀ {w : V}, G.Adj u w → G.Adj v w → G.IsThreeCycle ({u, v, w} : Finset V) := by
      intro w huw hvw
      refine ⟨by rw [Finset.card_insert_of_notMem, Finset.card_pair hvw.ne]; simp [huv.ne, huw.ne],
        fun a ha b hb hab ↦ ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      exacts [absurd rfl hab, huv, huw, huv.symm, absurd rfl hab, hvw, huw.symm, hvw.symm,
        absurd rfl hab]
    have hne : ({u, v, w₁} : Finset V) ≠ {u, v, w₂} := fun heq ↦ by
      have hmem : w₁ ∈ ({u, v, w₂} : Finset V) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl; exacts [hu₁.ne rfl, hv₁.ne rfl, h12 rfl]
    have hsub : ({u, v} : Finset V) ⊆ ({u, v, w₁} : Finset V) ∩ {u, v, w₂} := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp
    exact hG {u, v, w₁} {u, v, w₂} (adjacentThreeCycles_iff.mpr ⟨htri hu₁ hv₁, htri hu₂ hv₂, hne,
      by simpa [Finset.card_pair huv.ne] using Finset.card_le_card hsub⟩)
  · obtain ⟨h₁, h₂, hne, hinter⟩ := adjacentThreeCycles_iff.mp hadj
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two hinter)
    have hu₁ := (Finset.mem_inter.mp hu).1; have hv₁ := (Finset.mem_inter.mp hv).1
    have hu₂ := (Finset.mem_inter.mp hu).2; have hv₂ := (Finset.mem_inter.mp hv).2
    have hex_third : ∀ {s : Finset V}, G.IsThreeCycle s → u ∈ s → v ∈ s →
        ∃ w ∈ s, s = {u, v, w} ∧ G.Adj u w ∧ G.Adj v w := by
      intro s hs hus hvs
      obtain ⟨w, hw⟩ : (s \ {u, v}).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [hs.1, Finset.card_pair huv] at hle; omega
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      refine ⟨w, hw.1, (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm,
        hs.2 hus hw.1 (Ne.symm hw.2.1), hs.2 hvs hw.1 (Ne.symm hw.2.2)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx.elim (fun h ↦ h ▸ hus) fun h ↦ h.elim (fun h ↦ h ▸ hvs) (fun h ↦ h ▸ hw.1)
      · rw [hs.1, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hw.2.2)]
        simp [huv, Ne.symm hw.2.1]
    obtain ⟨w₁, _, hs₁, huw₁, hvw₁⟩ := hex_third h₁ hu₁ hv₁
    obtain ⟨w₂, _, hs₂, huw₂, hvw₂⟩ := hex_third h₂ hu₂ hv₂
    exact hne (hs₁.trans ((huniq (h₁.2 hu₁ hv₁ huv) huw₁ hvw₁ huw₂ hvw₂) ▸ hs₂.symm))

/-- Having no adjacent triangles is hereditary under spanning subgraphs. -/
theorem HasNoAdjacentTriangles.mono {G H : SimpleGraph V}
    (hG : G.HasNoAdjacentTriangles) (hHG : H ≤ G) : H.HasNoAdjacentTriangles := by
  rw [hasNoAdjacentTriangles_iff_unique_common_neighbor] at hG ⊢
  exact fun _ _ _ _ huv hu₁ hv₁ hu₂ hv₂ ↦ hG (hHG huv) (hHG hu₁) (hHG hv₁) (hHG hu₂) (hHG hv₂)

/-- Having no adjacent triangles is hereditary under induced subgraphs. -/
theorem HasNoAdjacentTriangles.induce {G : SimpleGraph V}
    (hG : G.HasNoAdjacentTriangles) (S : Set V) : (G.induce S).HasNoAdjacentTriangles := by
  rw [hasNoAdjacentTriangles_iff_unique_common_neighbor] at hG ⊢
  exact fun _ _ _ _ huv hu₁ hv₁ hu₂ hv₂ ↦ Subtype.ext (hG huv hu₁ hv₁ hu₂ hv₂)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasNoAdjacentTriangles`. -/
theorem Iso.hasNoAdjacentTriangles_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasNoAdjacentTriangles ↔ H.HasNoAdjacentTriangles := by
  rw [hasNoAdjacentTriangles_iff_unique_common_neighbor,
    hasNoAdjacentTriangles_iff_unique_common_neighbor]
  exact ⟨fun hG _ _ _ _ huv hu₁ hv₁ hu₂ hv₂ ↦ e.symm.injective <|
      hG (e.symm.map_adj_iff.mpr huv) (e.symm.map_adj_iff.mpr hu₁) (e.symm.map_adj_iff.mpr hv₁)
        (e.symm.map_adj_iff.mpr hu₂) (e.symm.map_adj_iff.mpr hv₂),
    fun hH _ _ _ _ huv hu₁ hv₁ hu₂ hv₂ ↦ e.injective <|
      hH (e.map_adj_iff.mpr huv) (e.map_adj_iff.mpr hu₁) (e.map_adj_iff.mpr hv₁)
        (e.map_adj_iff.mpr hu₂) (e.map_adj_iff.mpr hv₂)⟩

/-- Elementary edge subdivision preserves `SimpleGraph.HasNoAdjacentTriangles`. -/
theorem HasNoAdjacentTriangles.subdivideEdge {G : SimpleGraph V}
    (hG : G.HasNoAdjacentTriangles) (e : Sym2 V) :
    (G.subdivideEdge e).HasNoAdjacentTriangles := by
  have hno : ∀ {x y : V} {p : Unit}, (G.subdivideEdge e).Adj (Sum.inl x) (Sum.inr p) →
      (G.subdivideEdge e).Adj (Sum.inl y) (Sum.inr p) →
      ¬ (G.subdivideEdge e).Adj (Sum.inl x) (Sum.inl y) := fun hx hy hxy ↦ by
    rw [subdivideEdge_adj_inl_inr] at hx hy; rw [subdivideEdge_adj_inl_inl] at hxy
    rcases e with ⟨a, b⟩; simp only [Sym2.mem_iff] at hx hy; apply hxy.2
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [absurd rfl hxy.1.ne, rfl, Sym2.eq_swap, absurd rfl hxy.1.ne]
  rw [hasNoAdjacentTriangles_iff_unique_common_neighbor] at hG ⊢
  intro a b c₁ c₂ hab ha₁ hb₁ ha₂ hb₂
  rcases a with x | p <;> rcases b with y | q <;> rcases c₁ with z₁ | r₁
  · rcases c₂ with z₂ | r₂
    · rw [subdivideEdge_adj_inl_inl] at hab ha₁ hb₁ ha₂ hb₂
      exact congrArg Sum.inl (hG hab.1 ha₁.1 hb₁.1 ha₂.1 hb₂.1)
    · exact (hno ha₂ hb₂ hab).elim
  · exact (hno ha₁ hb₁ hab).elim
  · exact (hno hab hb₁.symm ha₁).elim
  · exact (subdivideEdge_adj_inr_inr G e q r₁ hb₁).elim
  · exact (hno hab.symm ha₁.symm hb₁).elim
  · exact (subdivideEdge_adj_inr_inr G e p r₁ ha₁).elim
  · exact (subdivideEdge_adj_inr_inr G e p q hab).elim
  · exact (subdivideEdge_adj_inr_inr G e p q hab).elim

/-- The complete graph $K_7$ contains adjacent triangles. -/
theorem not_hasNoAdjacentTriangles_top_fin_seven :
    ¬ (⊤ : SimpleGraph (Fin 7)).HasNoAdjacentTriangles := by
  rw [hasNoAdjacentTriangles_iff_unique_common_neighbor]; intro h
  exact absurd (h (u := (0 : Fin 7)) (v := 1) (w₁ := 2) (w₂ := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- The finite set of degree-$2$ neighbors of a vertex `v` in `G`. -/
def twoNeighborFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun u ↦ G.degree u = 2)

lemma twoNeighborFinset_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.twoNeighborFinset v = (G.neighborFinset v).filter (fun u ↦ G.degree u = 2) := rfl

@[simp, grind =] lemma mem_twoNeighborFinset_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {v u : V} :
    u ∈ G.twoNeighborFinset v ↔ G.Adj v u ∧ G.degree u = 2 := by simp [twoNeighborFinset]

/-- The number of degree-$2$ neighbors of `v` in `G`. -/
def twoNeighborCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : ℕ :=
  (G.twoNeighborFinset v).card

lemma twoNeighborCount_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.twoNeighborCount v = (G.twoNeighborFinset v).card := rfl

/-- The number of degree-$2$ neighbors of `v` is at most the degree of `v`. -/
theorem twoNeighborCount_le_degree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.twoNeighborCount v ≤ G.degree v :=
  G.card_neighborFinset_eq_degree v ▸ Finset.card_filter_le _ _

/-- Vertex `v` is a *$k_i$-vertex* in `G` if `G.degree v = k` and `G.twoNeighborCount v = i`. -/
def IsKiVertex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k i : ℕ) (v : V) : Prop :=
  G.degree v = k ∧ G.twoNeighborCount v = i

lemma isKiVertex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k i : ℕ) (v : V) :
    G.IsKiVertex k i v = (G.degree v = k ∧ G.twoNeighborCount v = i) := rfl

@[simp, grind =] lemma isKiVertex_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k i : ℕ} {v : V} : G.IsKiVertex k i v ↔ G.degree v = k ∧ G.twoNeighborCount v = i := Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.twoNeighborCount`. -/
theorem Iso.twoNeighborCount_eq {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    H.twoNeighborCount (e v) = G.twoNeighborCount v := by
  have hmap : H.twoNeighborFinset (e v) = (G.twoNeighborFinset v).map e.toEquiv.toEmbedding := by
    ext w; simp only [mem_twoNeighborFinset_iff, Finset.mem_map, RelIso.coe_fn_toEquiv,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hadj, hdeg⟩ ↦ ⟨e.symm w, ⟨by simpa using e.symm.map_adj_iff.mpr hadj,
        by simpa [e.symm.degree_eq w] using hdeg⟩, e.apply_symm_apply w⟩,
      fun ⟨u, ⟨hadj, hdeg⟩, hw⟩ ↦
        hw ▸ ⟨e.map_adj_iff.mpr hadj, by simpa [e.degree_eq u] using hdeg⟩⟩
  rw [twoNeighborCount_def, twoNeighborCount_def, hmap, Finset.card_map]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsKiVertex`. -/
theorem Iso.isKiVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k i : ℕ) (v : V) :
    H.IsKiVertex k i (e v) ↔ G.IsKiVertex k i v := by
  rw [SimpleGraph.isKiVertex_iff, SimpleGraph.isKiVertex_iff, e.degree_eq v,
    e.twoNeighborCount_eq v]

private lemma exists_otherNeighbor {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {w u : V} (hd : G.degree w = 2) (hu : G.Adj w u) : ∃ v : V, G.Adj w v ∧ v ≠ u := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset w).erase u).card by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr hu),
      G.card_neighborFinset_eq_degree, hd]; decide)
  exact ⟨v, (G.mem_neighborFinset w v).mp (Finset.mem_of_mem_erase hv), (Finset.mem_erase.mp hv).1⟩

/-- For a degree-$2$ vertex `w` and neighbor `u`, the unique neighbor of `w` distinct from `u`. -/
noncomputable def otherNeighbor (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {w u : V} (hd : G.degree w = 2) (hu : G.Adj w u) : V :=
  Exists.choose (p := fun v ↦ G.Adj w v ∧ v ≠ u) (by exact exists_otherNeighbor hd hu)

/-- `G.otherNeighbor hd hu` is adjacent to `w`. -/
theorem otherNeighbor_adj {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {w u : V} (hd : G.degree w = 2) (hu : G.Adj w u) : G.Adj w (G.otherNeighbor hd hu) :=
  (Exists.choose_spec (p := fun v ↦ G.Adj w v ∧ v ≠ u) (exists_otherNeighbor hd hu)).1

/-- `G.otherNeighbor hd hu` is distinct from `u`. -/
theorem otherNeighbor_ne {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {w u : V} (hd : G.degree w = 2) (hu : G.Adj w u) : G.otherNeighbor hd hu ≠ u :=
  (Exists.choose_spec (p := fun v ↦ G.Adj w v ∧ v ≠ u) (exists_otherNeighbor hd hu)).2

/-- The open neighborhood of a degree-$2$ vertex `w` is `{u, G.otherNeighbor hd hu}`. -/
theorem neighborFinset_eq_pair_otherNeighbor {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] {w u : V} (hd : G.degree w = 2) (hu : G.Adj w u) :
    G.neighborFinset w = {u, G.otherNeighbor hd hu} :=
  neighborFinset_eq_pair_of_degree_two hd hu (otherNeighbor_adj hd hu)
    (otherNeighbor_ne hd hu).symm

/-- Any neighbor `v ≠ u` of a degree-$2$ vertex `w` equals `G.otherNeighbor hd hu`. -/
theorem otherNeighbor_eq_of_adj {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {w u v : V} (hd : G.degree w = 2) (hu : G.Adj w u) (hv : G.Adj w v) (hvu : v ≠ u) :
    G.otherNeighbor hd hu = v := by
  classical
  have hmem : v ∈ ({u, G.otherNeighbor hd hu} : Finset V) := by
    rw [← neighborFinset_eq_pair_otherNeighbor hd hu]; exact (G.mem_neighborFinset w v).mpr hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.elim (fun h ↦ absurd h hvu) Eq.symm

/-- For a degree-$2$ vertex `w` with neighbor `u`, the punctured odd-color witness of
`(G.neighborFinset w).erase u` is unconditionally the color of `G.otherNeighbor hd hu`. -/
theorem oddColorWitness_erase_eq_otherNeighbor {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq C] {w u : V} (hd : G.degree w = 2)
    (hu : G.Adj w u) (c : V → C) (d : C) :
    oddColorWitness ((G.neighborFinset w).erase u) c d = c (G.otherNeighbor hd hu) := by
  set v := G.otherNeighbor hd hu
  have herase : (G.neighborFinset w).erase u = {v} := by
    rw [neighborFinset_eq_pair_otherNeighbor hd hu,
      Finset.erase_insert (Finset.notMem_singleton.mpr (otherNeighbor_ne hd hu).symm)]
  have hf : colorClassSubFinset ({v} : Finset V) c (c v) = {v} := by
    ext x; simp only [mem_colorClassSubFinset_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ rfl⟩⟩
  have hodd := oddColorWitness_spec (d := d)
    ⟨c v, by rw [hf, Finset.card_singleton]; exact odd_one⟩
  rw [herase]; by_contra hne
  have he : colorClassSubFinset ({v} : Finset V) c (oddColorWitness ({v} : Finset V) c d) = ∅ := by
    ext x; simp only [mem_colorClassSubFinset_iff, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]; rintro rfl; exact Ne.symm hne
  rw [he, Finset.card_empty] at hodd; exact (Nat.not_odd_iff_even.mpr Even.zero) hodd
end TrianglesAndKiVertices

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses
/-- Positive witness for `SimpleGraph.IsOddColoring` on `Fin 2`. -/
theorem isOddColoring_top_fin_two_id :
    (⊤ : SimpleGraph (Fin 2)).IsOddColoring (id : Fin 2 → Fin 2) := by
  refine ⟨fun _ _ huv h ↦ huv h, fun v _ ↦ ⟨1 - v, ?_⟩⟩
  rw [hasOddColorAt_iff]; fin_cases v <;> decide

/-- Negative witness for `SimpleGraph.IsOddColoring` on `Fin 2`. -/
theorem not_isOddColoring_top_fin_two_const :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsOddColoring (fun _ : Fin 2 ↦ (0 : Fin 2)) :=
  fun hc ↦ hc.isProperColoring (u := (0 : Fin 2)) (v := 1) (by decide) rfl

/-- Positive witness for `SimpleGraph.OddColorable` on `Fin 3`. -/
theorem oddColorable_top_fin_three : (⊤ : SimpleGraph (Fin 3)).OddColorable 3 := by
  simpa using oddColorable_card (⊤ : SimpleGraph (Fin 3))

/-- Negative witness for `SimpleGraph.OddColorable` on `Fin 3`. -/
theorem not_oddColorable_top_fin_three_two : ¬ (⊤ : SimpleGraph (Fin 3)).OddColorable 2 := by
  intro h; have hle := oddChromaticNumber_le h; rw [oddChromaticNumber_top] at hle; simp at hle

/-- Separation witness on `Fin 3`: $P_3$ admits a proper $2$-coloring that is not odd, and is not
odd $2$-colorable. -/
theorem exists_proper_not_isOddColoring_fin_three :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (c : Fin 3 → Fin 2),
      IsProperColoring G c ∧ ¬ G.IsOddColoring c ∧ ¬ G.OddColorable 2 := by
  let G : SimpleGraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 2)}
  let c : Fin 3 → Fin 2 := fun i ↦ if i = 1 then 1 else 0
  have hdeg1 : G.degree 1 = 2 := by decide
  have h10 : G.Adj 1 0 := by decide
  have h12 : G.Adj 1 2 := by decide
  refine ⟨G, inferInstance, c, fun u v huv ↦ ?_, fun hc ↦ ?_, fun h2 ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all [G, c]
  · exact ((admitsOddColorAt_of_degree_two_iff_ne hdeg1 h10 h12 (by decide)).mp
      (hc.admitsOddColorAt 1)) rfl
  · obtain ⟨c', hc'⟩ := oddColorable_iff.mp h2
    have h01 : (c' 0).val ≠ (c' 1).val := Fin.val_ne_of_ne (hc'.isProperColoring h10.symm)
    have h21 : (c' 2).val ≠ (c' 1).val := Fin.val_ne_of_ne (hc'.isProperColoring h12.symm)
    have h02 : (c' 0).val ≠ (c' 2).val := Fin.val_ne_of_ne
      ((admitsOddColorAt_of_degree_two_iff_ne hdeg1 h10 h12 (by decide)).mp
        (hc'.admitsOddColorAt 1))
    have := (c' 0).isLt; have := (c' 1).isLt; have := (c' 2).isLt; omega

/-- Positive witness for `SimpleGraph.HasNoAdjacentTriangles` on `Fin 3`. -/
theorem hasNoAdjacentTriangles_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).HasNoAdjacentTriangles := by
  rw [hasNoAdjacentTriangles_iff_unique_common_neighbor]
  intro u v w₁ w₂ huv hu₁ hv₁ hu₂ hv₂
  fin_cases u <;> fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> simp_all

/-- Negative witness for `SimpleGraph.HasNoAdjacentTriangles` on `Fin 4`. -/
theorem not_hasNoAdjacentTriangles_top_fin_four :
    ¬ (⊤ : SimpleGraph (Fin 4)).HasNoAdjacentTriangles := by
  rw [hasNoAdjacentTriangles_iff_unique_common_neighbor]; intro h
  exact absurd (h (u := (0 : Fin 4)) (v := 1) (w₁ := 2) (w₂ := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- Positive witness for `SimpleGraph.IsKiVertex` on `Fin 3`. -/
theorem isKiVertex_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsKiVertex 2 2 0 := by
  rw [isKiVertex_iff]; constructor <;> decide

/-- Negative witness for `SimpleGraph.IsKiVertex` on `Fin 3`. -/
theorem not_isKiVertex_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsKiVertex 2 1 0 :=
  fun h ↦ absurd h.2 (by decide)
end Witnesses

end SimpleGraph
