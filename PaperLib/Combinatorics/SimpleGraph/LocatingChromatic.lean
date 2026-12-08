module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.DegenerateMixing

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Locating Colorings and the Locating-Chromatic Number of Simple Graphs

This module develops locating vertex colorings and the locating-chromatic number $\chi_L(G)$ on
canonical `Mathlib` `SimpleGraph` carriers, together with foundational lower bounds, twin and
leaf-neighbor bounds, exact evaluations on complete graphs, stars, and paths, metric and
connectivity bridges for complete joins and Frucht--Harary coronas, and nontrivial separation
witnesses:

1. **Color-class distances and color codes**: `SimpleGraph.colorClassEDist` (defined via
   `sInf (G.edist v '' {u : V | c u = a})` without bounded-`iInf` defaults),
   `SimpleGraph.colorClassDist`, and `SimpleGraph.colorCode`, with zero-distance, adjacency,
   connectedness, and isomorphism invariance lemmas.
2. **Locating colorings, colorability, and locating-chromatic number**:
   `SimpleGraph.IsLocatingColoring`, `SimpleGraph.LocatingColorable`, and
   `SimpleGraph.locatingChromaticNumber`, with surjective-compression, finite-existence,
   monotonicity, chromatic lower bound `G.chromaticNumber ≤ G.locatingChromaticNumber`, and
   isomorphism invariance lemmas.
3. **Foundational bounds, twins, endpoints, and canonical families**: characterizations of
   $\chi_L(G) = 1$ (`Subsingleton V`) and $\chi_L(G) = 2$ on connected graphs (`Nat.card V = 2`),
   the twin color-separation theorem (`IsLocatingColoring.ne_of_edist_eq`), the leaf-neighbor
   lower bound `(G.leafNeighbors v).ncard + 1 ≤ G.locatingChromaticNumber`, exact formulas for
   `⊤`, `starGraph r`, `pathGraph 2`, and `pathGraph n` (`3 ≤ n`), and `[Nontrivial]` witnesses.
4. **Metric and isomorphism bridges for joins and coronas**: exact `edist` formulas on
   `G.corona H` and `G.join H`, connectivity of `G.join H`, and unit-fiber corona bridges
   linking `G.corona (⊤ : SimpleGraph (Fin 1))ᶜ` and `G.corona (⊥ : SimpleGraph Unit)`.

## Main declarations

- `SimpleGraph.colorClassEDist`, `SimpleGraph.colorClassDist`, `SimpleGraph.colorCode`.
- `SimpleGraph.IsLocatingColoring`, `SimpleGraph.LocatingColorable`,
  `SimpleGraph.locatingChromaticNumber`, `SimpleGraph.locatingChromaticNumber_spec`,
  `SimpleGraph.locatingChromaticNumber_exists_surjective`,
  `SimpleGraph.chromaticNumber_le_locatingChromaticNumber`.
- `SimpleGraph.locatingChromaticNumber_eq_one_iff`,
  `SimpleGraph.Connected.locatingChromaticNumber_eq_two_iff`,
  `SimpleGraph.Connected.three_le_locatingChromaticNumber_of_three_le_card`,
  `SimpleGraph.locatingChromaticNumber_top`, `SimpleGraph.IsLocatingColoring.ne_of_edist_eq`,
  `SimpleGraph.edist_eq_of_isLeaf_adj`,
  `SimpleGraph.Connected.ncard_leafNeighbors_add_one_le_locatingChromaticNumber`,
  `SimpleGraph.locatingChromaticNumber_starGraph`, `SimpleGraph.locatingChromaticNumber_pathGraph`.
- `SimpleGraph.edist_corona_base_base`, `SimpleGraph.edist_corona_base_fiber`,
  `SimpleGraph.edist_corona_fiber_base`, `SimpleGraph.edist_corona_inr_inr_of_ne_fst`,
  `SimpleGraph.edist_corona_inr_inr_same_fst`, `SimpleGraph.edist_join_inl_inl`,
  `SimpleGraph.edist_join_inl_inr`, `SimpleGraph.edist_join_inr_inl`,
  `SimpleGraph.edist_join_inr_inr`, `SimpleGraph.Connected.join_right`,
  `SimpleGraph.Connected.join_left`, `SimpleGraph.coronaComplTopFinOneIsoUnit`,
  `SimpleGraph.locatingChromaticNumber_corona_compl_top_fin_one_eq`,
  `SimpleGraph.locatingChromaticNumber_corona_bot_eq_compl_top`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph (IsProperColoring)

/-! ### 1. Color-Class Distances and Color Codes -/

section ColorClassDistances

variable {V W α : Type*}

/-- Extended distance in `G` from a vertex `v` to the color class `{u : V | c u = a}` of color
`a` under `c`, returning `⊤` when color `a` is unreachable from `v` or unused. -/
noncomputable def colorClassEDist (G : SimpleGraph V) (c : V → α) (v : V) (a : α) : ℕ∞ :=
  sInf (G.edist v '' {u : V | c u = a})

/-- Definitional expansion of `SimpleGraph.colorClassEDist`. -/
theorem colorClassEDist_def (G : SimpleGraph V) (c : V → α) (v : V) (a : α) :
    G.colorClassEDist c v a = sInf (G.edist v '' {u : V | c u = a}) := rfl

@[simp, grind =] theorem colorClassEDist_self (G : SimpleGraph V) (c : V → α) (v : V) :
    G.colorClassEDist c v (c v) = 0 :=
  le_antisymm (sInf_le ⟨v, rfl, G.edist_self⟩) zero_le

/-- Every vertex has extended distance at least `1` to any color class other than its own color. -/
theorem one_le_colorClassEDist_of_ne {G : SimpleGraph V} {c : V → α} {v : V} {a : α}
    (hne : c v ≠ a) : 1 ≤ G.colorClassEDist c v a := by
  refine le_sInf ?_
  rintro _ ⟨u, hu, rfl⟩
  have hvu : v ≠ u := fun h ↦ hne (h ▸ hu)
  exact Order.one_le_iff_pos.mpr (edist_pos_of_ne hvu)

/-- Extended color-class distance equals `0` if and only if `v` itself has color `a`. -/
theorem colorClassEDist_eq_zero_iff {G : SimpleGraph V} {c : V → α} {v : V} {a : α} :
    G.colorClassEDist c v a = 0 ↔ c v = a := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ colorClassEDist_self G c v⟩
  by_contra hne
  have h1 := one_le_colorClassEDist_of_ne (G := G) hne
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- If color `a` has an empty color class `{u : V | c u = a} = ∅`, then `colorClassEDist` is `⊤`. -/
theorem colorClassEDist_eq_top_of_empty {G : SimpleGraph V} {c : V → α} {v : V} {a : α}
    (h : {u : V | c u = a} = ∅) : G.colorClassEDist c v a = ⊤ := by
  rw [colorClassEDist_def, h, Set.image_empty, sInf_empty]

/-- If color `a` does not lie in `Set.range c`, then `colorClassEDist` equals `⊤`. -/
theorem colorClassEDist_eq_top_of_notMem_range {G : SimpleGraph V} {c : V → α} {v : V} {a : α}
    (ha : a ∉ Set.range c) : G.colorClassEDist c v a = ⊤ :=
  colorClassEDist_eq_top_of_empty (Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ha ⟨u, hu⟩)

/-- Upper bound on `colorClassEDist` from any witness vertex `u` of color `a`. -/
theorem colorClassEDist_le_edist {G : SimpleGraph V} {c : V → α} {v u : V} {a : α}
    (hu : c u = a) : G.colorClassEDist c v a ≤ G.edist v u :=
  sInf_le ⟨u, hu, rfl⟩

/-- A vertex adjacent to a vertex `u` of color `a ≠ c v` has extended distance `1` to color `a`. -/
theorem colorClassEDist_eq_one_of_adj {G : SimpleGraph V} {c : V → α} {v u : V} {a : α}
    (hvu : G.Adj v u) (hu : c u = a) (hv : c v ≠ a) : G.colorClassEDist c v a = 1 :=
  le_antisymm ((colorClassEDist_le_edist hu).trans_eq (edist_eq_one_iff_adj.mpr hvu))
    (one_le_colorClassEDist_of_ne hv)

/-- In a connected graph, `G.colorClassEDist c v a < ⊤` whenever `a ∈ Set.range c`. -/
theorem Connected.colorClassEDist_lt_top_of_mem {G : SimpleGraph V} (hG : G.Connected)
    (c : V → α) (v : V) {a : α} (ha : a ∈ Set.range c) : G.colorClassEDist c v a < ⊤ := by
  obtain ⟨u, hu⟩ := ha
  exact (colorClassEDist_le_edist hu).trans_lt
    (lt_top_iff_ne_top.mpr (edist_ne_top_iff_reachable.mpr (hG v u)))

/-- Graph isomorphisms preserve extended color-class distances under precomposition. -/
theorem Iso.colorClassEDist_comp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : W → α) (v : V) (a : α) : G.colorClassEDist (c ∘ e) v a = H.colorClassEDist c (e v) a := by
  rw [colorClassEDist_def, colorClassEDist_def]
  congr 1; ext d
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨e u, hu, h ▸ e.edist_eq v u⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨e.symm w, by simpa using hw,
      h ▸ by simpa using (e.edist_eq v (e.symm w)).symm⟩⟩

/-- Natural-number distance in `G` from a vertex `v` to the color class of `a` under `c`
(taking the totalized value `0` when the extended distance is `⊤`). -/
noncomputable def colorClassDist (G : SimpleGraph V) (c : V → α) (v : V) (a : α) : ℕ :=
  (G.colorClassEDist c v a).toNat

/-- Definitional expansion of `SimpleGraph.colorClassDist`. -/
theorem colorClassDist_def (G : SimpleGraph V) (c : V → α) (v : V) (a : α) :
    G.colorClassDist c v a = (G.colorClassEDist c v a).toNat := rfl

/-- On a connected graph, casting `G.colorClassDist c v a` to `ℕ∞` recovers `colorClassEDist`
for every used color `a ∈ Set.range c`. -/
theorem Connected.coe_colorClassDist_eq_colorClassEDist {G : SimpleGraph V} (hG : G.Connected)
    (c : V → α) (v : V) {a : α} (ha : a ∈ Set.range c) :
    (G.colorClassDist c v a : ℕ∞) = G.colorClassEDist c v a :=
  ENat.natCast_toNat (hG.colorClassEDist_lt_top_of_mem c v ha).ne

/-- On a connected graph, `G.colorClassDist c v a` equals `sInf (G.dist v '' {u : V | c u = a})`. -/
theorem Connected.colorClassDist_eq_sInf_dist {G : SimpleGraph V} (hG : G.Connected)
    (c : V → α) (v : V) (a : α) :
    G.colorClassDist c v a = sInf (G.dist v '' {u : V | c u = a}) := by
  by_cases ha : a ∈ Set.range c
  · obtain ⟨u₀, hu₀⟩ := ha
    have hne : (G.dist v '' {u : V | c u = a}).Nonempty := ⟨G.dist v u₀, u₀, hu₀, rfl⟩
    let m : ℕ := sInf (G.dist v '' {u : V | c u = a})
    obtain ⟨u₁, hu₁, hdist1⟩ := Nat.sInf_mem hne
    have hE : G.colorClassEDist c v a = (m : ℕ∞) := by
      refine le_antisymm ?_ ?_
      · exact (colorClassEDist_le_edist hu₁).trans_eq
          ((hG v u₁).coe_dist_eq_edist.symm.trans (congrArg Nat.cast hdist1))
      · refine le_sInf ?_
        rintro _ ⟨u, hu, rfl⟩
        rw [← (hG v u).coe_dist_eq_edist, Nat.cast_le]
        exact Nat.sInf_le ⟨u, hu, rfl⟩
    rw [colorClassDist_def, hE, ENat.toNat_natCast]
  · have hemp : {u : V | c u = a} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ha ⟨u, hu⟩
    rw [colorClassDist_def, colorClassEDist_eq_top_of_empty hemp, ENat.toNat_top, hemp,
      Set.image_empty, Nat.sInf_empty]

/-- The **color code** of a vertex `v` with respect to coloring `c` in `G`: the function sending
each color `a : α` to the extended distance `G.colorClassEDist c v a`. -/
noncomputable def colorCode (G : SimpleGraph V) (c : V → α) (v : V) (a : α) : ℕ∞ :=
  G.colorClassEDist c v a

/-- Definitional expansion of `SimpleGraph.colorCode`. -/
theorem colorCode_def (G : SimpleGraph V) (c : V → α) (v : V) :
    G.colorCode c v = G.colorClassEDist c v := rfl

@[simp, grind =] theorem colorCode_apply (G : SimpleGraph V) (c : V → α) (v : V) (a : α) :
    G.colorCode c v a = G.colorClassEDist c v a := rfl

/-- Graph isomorphisms preserve color codes under precomposition. -/
theorem Iso.colorCode_comp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : W → α) (v : V) : G.colorCode (c ∘ e) v = H.colorCode c (e v) :=
  funext fun a ↦ e.colorClassEDist_comp c v a

end ColorClassDistances

/-! ### 2. Locating Colorings, Colorability, and Locating-Chromatic Number -/

section LocatingColoring

variable {V W α β : Type*}

/-- A coloring `c : V → α` is a **locating coloring** of `G` if it is a proper vertex coloring
whose color codes `G.colorCode c : V → α → ℕ∞` distinguish all vertices. -/
def IsLocatingColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  IsProperColoring G c ∧ Function.Injective (G.colorCode c)

/-- Definitional expansion of `SimpleGraph.IsLocatingColoring`. -/
theorem isLocatingColoring_def (G : SimpleGraph V) (c : V → α) :
    G.IsLocatingColoring c = (IsProperColoring G c ∧ Function.Injective (G.colorCode c)) := rfl

@[simp, grind =] theorem isLocatingColoring_iff {G : SimpleGraph V} {c : V → α} :
    G.IsLocatingColoring c ↔ IsProperColoring G c ∧ Function.Injective (G.colorCode c) :=
  Iff.rfl

/-- A locating coloring is in particular a proper coloring. -/
theorem IsLocatingColoring.isProperColoring {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingColoring c) : IsProperColoring G c := hc.1

/-- The color-code map of a locating coloring is injective. -/
theorem IsLocatingColoring.injective_colorCode {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingColoring c) : Function.Injective (G.colorCode c) := hc.2

/-- Distinct vertices under a locating coloring differ in extended distance to some color class. -/
theorem IsLocatingColoring.exists_colorClassEDist_ne {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingColoring c) {u v : V} (huv : u ≠ v) :
    ∃ a : α, G.colorClassEDist c u a ≠ G.colorClassEDist c v a := by
  by_contra h; push Not at h; exact huv (hc.injective_colorCode (funext h))

private lemma colorClassEDist_comp_injective (G : SimpleGraph V) (c : V → α)
    {f : α → β} (hf : Function.Injective f) (v : V) (a : α) :
    G.colorClassEDist (f ∘ c) v (f a) = G.colorClassEDist c v a := by
  rw [colorClassEDist_def, colorClassEDist_def]
  congr 1
  ext d
  simp [hf.eq_iff]

/-- Postcomposing a locating coloring with an injective color map yields a locating coloring. -/
theorem IsLocatingColoring.comp_injective {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsLocatingColoring (f ∘ c) := by
  refine ⟨fun _ _ hadj ↦ hf.ne (hc.isProperColoring hadj), fun u v huv ↦ ?_⟩
  refine hc.injective_colorCode (funext fun a ↦ ?_)
  have heq := congrFun huv (f a)
  simpa only [colorCode_apply, colorClassEDist_comp_injective G c hf] using heq

/-- Postcomposition with an injective map `f : α → β` preserves and reflects locating colorings. -/
theorem isLocatingColoring_comp_iff_of_injective {G : SimpleGraph V} {c : V → α}
    {f : α → β} (hf : Function.Injective f) :
    G.IsLocatingColoring (f ∘ c) ↔ G.IsLocatingColoring c := by
  refine ⟨fun hfc ↦ ⟨fun _ _ hadj heq ↦ hfc.isProperColoring hadj (congrArg f heq),
      fun u v huv ↦ hfc.injective_colorCode (funext fun b ↦ ?_)⟩,
    fun hc ↦ hc.comp_injective hf⟩
  by_cases hb : ∃ a : α, f a = b
  · obtain ⟨a, rfl⟩ := hb
    simp only [colorCode_apply, colorClassEDist_comp_injective G c hf]
    exact congrFun huv a
  · have hnot : b ∉ Set.range (f ∘ c) := fun ⟨w, hw⟩ ↦ hb ⟨c w, hw⟩
    rw [colorCode_apply, colorCode_apply, colorClassEDist_eq_top_of_notMem_range hnot,
      colorClassEDist_eq_top_of_notMem_range hnot]

/-- Graph isomorphisms preserve and reflect locating colorings under precomposition. -/
theorem Iso.isLocatingColoring_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : W → α) : G.IsLocatingColoring (c ∘ e) ↔ H.IsLocatingColoring c := by
  refine ⟨fun hG ↦ ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩,
      fun hH ↦ ⟨fun _ _ hadj ↦ hH.isProperColoring (e.map_adj_iff.mpr hadj), fun u v huv ↦ ?_⟩⟩
  · have hadj : G.Adj (e.symm x) (e.symm y) := e.symm.map_adj_iff.mpr hxy
    simpa using hG.isProperColoring hadj
  · have hcode : G.colorCode (c ∘ e) (e.symm x) = G.colorCode (c ∘ e) (e.symm y) := by
      rw [e.colorCode_comp, e.colorCode_comp, e.apply_symm_apply, e.apply_symm_apply, hxy]
    exact e.symm.injective (hG.injective_colorCode hcode)
  · rw [e.colorCode_comp, e.colorCode_comp] at huv
    exact e.injective (hH.injective_colorCode huv)

/-- Every injective map `c : V → α` is a locating coloring of `G`. -/
theorem isLocatingColoring_of_injective (G : SimpleGraph V) {c : V → α}
    (hc : Function.Injective c) : G.IsLocatingColoring c := by
  refine ⟨fun _ _ hadj ↦ hc.ne (G.ne_of_adj hadj), fun u v huv ↦ ?_⟩
  have heq : G.colorClassEDist c v (c u) = 0 := by
    have := congrFun huv (c u)
    simpa using this.symm
  exact hc ((colorClassEDist_eq_zero_iff.mp heq).symm)

/-- On a connected graph, a surjective coloring `c` is locating iff it is proper and
`G.colorClassDist c` is injective. -/
theorem Connected.isLocatingColoring_iff_dist {G : SimpleGraph V} (hG : G.Connected)
    {c : V → α} (hc : Function.Surjective c) :
    G.IsLocatingColoring c ↔ IsProperColoring G c ∧ Function.Injective (G.colorClassDist c) := by
  refine and_congr_right fun _ ↦ ⟨fun hinj u v huv ↦ hinj (funext fun a ↦ ?_),
      fun hinj u v huv ↦ hinj (funext fun a ↦ ?_)⟩
  · rw [colorCode_apply, colorCode_apply, ← hG.coe_colorClassDist_eq_colorClassEDist c u (hc a),
      ← hG.coe_colorClassDist_eq_colorClassEDist c v (hc a)]
    exact congrArg Nat.cast (congrFun huv a)
  · have heq := congrFun huv a
    rw [colorCode_apply, colorCode_apply, ← hG.coe_colorClassDist_eq_colorClassEDist c u (hc a),
      ← hG.coe_colorClassDist_eq_colorClassEDist c v (hc a)] at heq
    exact Nat.cast_injective heq

/-- Predicate asserting that `G` admits a locating `k`-coloring using `Fin k`. -/
def LocatingColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, G.IsLocatingColoring c

/-- Definitional expansion of `SimpleGraph.LocatingColorable`. -/
theorem locatingColorable_def (G : SimpleGraph V) (k : ℕ) :
    G.LocatingColorable k = (∃ c : V → Fin k, G.IsLocatingColoring c) := rfl

@[simp, grind =] theorem locatingColorable_iff {G : SimpleGraph V} {k : ℕ} :
    G.LocatingColorable k ↔ ∃ c : V → Fin k, G.IsLocatingColoring c := Iff.rfl

/-- Locating colorability is monotone in the number of available colors. -/
theorem LocatingColorable.mono {G : SimpleGraph V} {k l : ℕ} (h : G.LocatingColorable k)
    (hkl : k ≤ l) : G.LocatingColorable l :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hkl ∘ c, hc.comp_injective (Fin.castLE_injective hkl)⟩

/-- Every locating `k`-colorable graph is `k`-colorable. -/
theorem LocatingColorable.colorable {G : SimpleGraph V} {k : ℕ} (h : G.LocatingColorable k) :
    G.Colorable k :=
  let ⟨_, hc⟩ := h; ⟨hc.isProperColoring.toColoring⟩

/-- Compressing a locating `k`-coloring onto its image yields a surjective locating `l`-coloring
with `l ≤ k`. -/
theorem LocatingColorable.exists_surjective {G : SimpleGraph V} {k : ℕ}
    (h : G.LocatingColorable k) :
    ∃ l ≤ k, ∃ c : V → Fin l, G.IsLocatingColoring c ∧ Function.Surjective c := by
  classical
  obtain ⟨c, hc⟩ := h
  let S : Finset (Fin k) := Finset.univ.filter fun a ↦ ∃ v : V, c v = a
  let l : ℕ := S.card
  let e : S ≃ Fin l := S.equivFin
  let c' : V → Fin l := fun v ↦ e ⟨c v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl⟩⟩
  let f : Fin l → Fin k := fun j ↦ (e.symm j).1
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hfc : f ∘ c' = c := funext fun v ↦ congrArg Subtype.val (e.symm_apply_apply _)
  refine ⟨l, (Finset.card_filter_le _ _).trans (by simp), c',
    (isLocatingColoring_comp_iff_of_injective hf).mp (hfc ▸ hc), fun j ↦ ?_⟩
  obtain ⟨v, hv⟩ := (Finset.mem_filter.mp (e.symm j).2).2
  exact ⟨v, hf (by simpa only [Function.comp_apply] using (congrFun hfc v).trans hv)⟩

/-- Every finite simple graph is locating `Nat.card V`-colorable. -/
theorem locatingColorable_card_of_finite [Finite V] (G : SimpleGraph V) :
    G.LocatingColorable (Nat.card V) :=
  ⟨Finite.equivFin V, isLocatingColoring_of_injective G (Finite.equivFin V).injective⟩

/-- Graph isomorphisms preserve and reflect locating `k`-colorability. -/
theorem Iso.locatingColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.LocatingColorable k ↔ H.LocatingColorable k :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, (e.symm.isLocatingColoring_comp_iff c).mpr hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ e, (e.isLocatingColoring_comp_iff c).mpr hc⟩⟩

/-- The **locating-chromatic number** $\chi_L(G)$ of a simple graph `G`: the smallest natural
number `k` such that `G` admits a locating `k`-coloring (taking `0` if none exists). -/
noncomputable def locatingChromaticNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.LocatingColorable k}

/-- Definitional expansion of `SimpleGraph.locatingChromaticNumber`. -/
theorem locatingChromaticNumber_def (G : SimpleGraph V) :
    G.locatingChromaticNumber = sInf {k : ℕ | G.LocatingColorable k} := rfl

/-- Every finite graph admits a locating coloring with `G.locatingChromaticNumber` colors. -/
theorem locatingChromaticNumber_spec [Finite V] (G : SimpleGraph V) :
    G.LocatingColorable G.locatingChromaticNumber :=
  Nat.sInf_mem (s := {k : ℕ | G.LocatingColorable k})
    ⟨Nat.card V, G.locatingColorable_card_of_finite⟩

/-- If `G` is locating `k`-colorable, then `G.locatingChromaticNumber ≤ k`. -/
theorem locatingChromaticNumber_le {G : SimpleGraph V} {k : ℕ} (hk : G.LocatingColorable k) :
    G.locatingChromaticNumber ≤ k :=
  Nat.sInf_le hk

/-- Every finite graph admits a surjective locating coloring with `G.locatingChromaticNumber`
colors. -/
theorem locatingChromaticNumber_exists_surjective [Finite V] (G : SimpleGraph V) :
    ∃ c : V → Fin G.locatingChromaticNumber, G.IsLocatingColoring c ∧ Function.Surjective c := by
  obtain ⟨l, hle, c, hc, hsurj⟩ := G.locatingChromaticNumber_spec.exists_surjective
  have heq : l = G.locatingChromaticNumber := le_antisymm hle (locatingChromaticNumber_le ⟨c, hc⟩)
  subst heq
  exact ⟨c, hc, hsurj⟩

/-- On a finite graph, `G.locatingChromaticNumber ≤ k` holds iff `G` is locating `k`-colorable. -/
theorem locatingChromaticNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.locatingChromaticNumber ≤ k ↔ G.LocatingColorable k :=
  ⟨fun h ↦ G.locatingChromaticNumber_spec.mono h, locatingChromaticNumber_le⟩

/-- On a finite graph, `k ≤ G.locatingChromaticNumber` holds iff `G` is not locating `l`-colorable
for any `l < k`. -/
theorem le_locatingChromaticNumber_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.locatingChromaticNumber ↔ ∀ l < k, ¬ G.LocatingColorable l :=
  ⟨fun hk _ hlt hl ↦ absurd (locatingChromaticNumber_le hl) (not_le_of_gt (hlt.trans_le hk)),
    fun h ↦ not_lt.mp fun hlt ↦ h _ hlt G.locatingChromaticNumber_spec⟩

/-- The locating-chromatic number of a finite graph is at most `Nat.card V`. -/
theorem locatingChromaticNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.locatingChromaticNumber ≤ Nat.card V :=
  locatingChromaticNumber_le G.locatingColorable_card_of_finite

/-- The locating-chromatic number of a finite graph is at most `Fintype.card V`. -/
theorem locatingChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.locatingChromaticNumber ≤ Fintype.card V := by
  simpa only [Nat.card_eq_fintype_card] using G.locatingChromaticNumber_le_natCard

/-- The ordinary chromatic number never exceeds the locating-chromatic number on a finite graph. -/
theorem chromaticNumber_le_locatingChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.locatingChromaticNumber :=
  chromaticNumber_le_iff_colorable.mpr G.locatingChromaticNumber_spec.colorable

/-- Graph isomorphisms preserve the locating-chromatic number. -/
theorem Iso.locatingChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.locatingChromaticNumber = H.locatingChromaticNumber :=
  congrArg sInf (Set.ext fun k ↦ e.locatingColorable_iff k)

end LocatingColoring

/-! ### 3. Foundational Bounds, Twins, Endpoints, and Canonical Families -/

section BoundsAndFamilies

variable {V α : Type*}

/-- Every finite graph on a nonempty vertex type has locating-chromatic number at least `1`. -/
theorem one_le_locatingChromaticNumber_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.locatingChromaticNumber := by
  obtain ⟨c, _⟩ := G.locatingChromaticNumber_spec
  exact Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ c (Classical.arbitrary V))

/-- A finite nonempty graph has locating-chromatic number `1` if and only if its vertex type is a
subsingleton (`|V| = 1`). -/
theorem locatingChromaticNumber_eq_one_iff [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.locatingChromaticNumber = 1 ↔ Subsingleton V := by
  refine ⟨fun h1 ↦ ⟨fun u v ↦ ?_⟩, fun hsub ↦ ?_⟩
  · obtain ⟨c, hc⟩ := locatingChromaticNumber_le_iff.mp h1.le
    refine hc.injective_colorCode (funext fun a ↦ ?_)
    have hu : c u = a := Subsingleton.elim (c u) a
    have hv : c v = a := Subsingleton.elim (c v) a
    have hcu : G.colorClassEDist c u a = 0 := hu ▸ colorClassEDist_self G c u
    have hcv : G.colorClassEDist c v a = 0 := hv ▸ colorClassEDist_self G c v
    rw [colorCode_apply, colorCode_apply, hcu, hcv]
  · have hle : G.locatingChromaticNumber ≤ 1 := by
      simpa [Nat.card_unique] using G.locatingChromaticNumber_le_natCard
    exact le_antisymm hle (one_le_locatingChromaticNumber_of_nonempty G)

/-- Every finite graph on a nontrivial vertex type has locating-chromatic number at least `2`. -/
theorem two_le_locatingChromaticNumber_of_nontrivial [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    2 ≤ G.locatingChromaticNumber := by
  have h1 := one_le_locatingChromaticNumber_of_nonempty G
  have hne : G.locatingChromaticNumber ≠ 1 :=
    fun h ↦ not_subsingleton V ((locatingChromaticNumber_eq_one_iff G).mp h)
  omega

/-- A connected finite graph with at least `2` vertices has locating-chromatic number `2` if and
only if it has exactly `2` vertices. -/
theorem Connected.locatingChromaticNumber_eq_two_iff [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Nat.card V) : G.locatingChromaticNumber = 2 ↔ Nat.card V = 2 := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun h2 ↦ ?_, fun hcard ↦ ?_⟩
  · obtain ⟨c, hc⟩ := locatingChromaticNumber_le_iff.mp h2.le
    have hnbr : ∀ x : V, ∃ y : V, G.Adj x y := fun x ↦ by
      obtain ⟨y, hxy⟩ := exists_ne x
      obtain ⟨p⟩ := hG.preconnected x y
      cases p with
      | nil => exact absurd rfl hxy
      | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
    have hinj : Function.Injective c := fun u v huv ↦ by
      refine hc.injective_colorCode (funext fun a ↦ ?_)
      by_cases hau : a = c u
      · subst hau
        rw [colorCode_apply, colorCode_apply, colorClassEDist_self, huv, colorClassEDist_self]
      · obtain ⟨u', hu'⟩ := hnbr u
        obtain ⟨v', hv'⟩ := hnbr v
        have hcu' : c u' = a := by
          have h1 := Fin.val_ne_of_ne (hc.isProperColoring hu').symm
          have h2 := Fin.val_ne_of_ne hau
          exact Fin.ext (by omega)
        have hcv' : c v' = a := by
          have h1 := Fin.val_ne_of_ne (hc.isProperColoring hv').symm
          have h2 := Fin.val_ne_of_ne (huv ▸ hau : a ≠ c v)
          exact Fin.ext (by omega)
        rw [colorCode_apply, colorCode_apply, colorClassEDist_eq_one_of_adj hu' hcu' (Ne.symm hau),
          colorClassEDist_eq_one_of_adj hv' hcv' (fun h ↦ hau (huv.trans h).symm)]
    have hle := Nat.card_le_card_of_injective c hinj
    rw [Nat.card_fin] at hle
    omega
  · exact le_antisymm (hcard ▸ G.locatingChromaticNumber_le_natCard)
      (two_le_locatingChromaticNumber_of_nontrivial G)

/-- Every connected finite graph with at least `3` vertices has locating-chromatic number at least
`3`. -/
theorem Connected.three_le_locatingChromaticNumber_of_three_le_card [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 3 ≤ Nat.card V) :
    3 ≤ G.locatingChromaticNumber := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have h2 := two_le_locatingChromaticNumber_of_nontrivial G
  have hne : G.locatingChromaticNumber ≠ 2 := by
    intro heq
    have := (hG.locatingChromaticNumber_eq_two_iff (by omega)).mp heq
    omega
  omega

/-- The locating-chromatic number of any finite complete graph `⊤` equals `Fintype.card V`. -/
theorem locatingChromaticNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).locatingChromaticNumber = Fintype.card V := by
  refine le_antisymm (locatingChromaticNumber_le_card _) ?_
  have hle := chromaticNumber_le_locatingChromaticNumber (⊤ : SimpleGraph V)
  rw [chromaticNumber_top, Nat.cast_le] at hle
  exact hle

/-- **Metric twin separation**: if two distinct vertices `u ≠ v` have identical extended distances
to every third vertex `w ∉ {u, v}`, then every locating coloring assigns them distinct colors. -/
theorem IsLocatingColoring.ne_of_edist_eq {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingColoring c) {u v : V} (huv : u ≠ v)
    (hdist : ∀ w : V, w ≠ u → w ≠ v → G.edist u w = G.edist v w) : c u ≠ c v := by
  intro heq
  apply huv
  refine hc.injective_colorCode (funext fun a ↦ ?_)
  by_cases ha : a = c u
  · subst ha
    rw [colorCode_apply, colorCode_apply, colorClassEDist_self, heq, colorClassEDist_self]
  · rw [colorCode_apply, colorCode_apply, colorClassEDist_def, colorClassEDist_def]
    congr 1
    ext d
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hcw, rfl⟩
      have hwu : w ≠ u := fun h ↦ ha (hcw.symm.trans (congrArg c h))
      have hwv : w ≠ v := fun h ↦ ha (hcw.symm.trans ((congrArg c h).trans heq.symm))
      exact ⟨w, hcw, (hdist w hwu hwv).symm⟩
    · rintro ⟨w, hcw, rfl⟩
      have hwu : w ≠ u := fun h ↦ ha (hcw.symm.trans (congrArg c h))
      have hwv : w ≠ v := fun h ↦ ha (hcw.symm.trans ((congrArg c h).trans heq.symm))
      exact ⟨w, hcw, hdist w hwu hwv⟩

private lemma edist_isLeaf_adj_eq {G : SimpleGraph V} {v u w : V}
    (hvu : G.Adj v u) (hu : G.IsLeaf u) (hwu : w ≠ u) : G.edist u w = 1 + G.edist v w := by
  refine le_antisymm ?_ ?_
  · calc G.edist u w
        ≤ G.edist u v + G.edist v w := G.edist_triangle
      _ = 1 + G.edist v w := by rw [edist_eq_one_iff_adj.mpr hvu.symm]
  · refine le_iInf fun p ↦ ?_
    cases p with
    | nil => exact (hwu rfl).elim
    | @cons _ x _ hux p' =>
      have hxv : x = v := hu.eq_of_adj hux hvu.symm
      subst hxv
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact add_le_add (edist_le p') le_rfl

/-- Any two leaves adjacent to a common vertex `v` have equal extended distances to every third
vertex `w ∉ {u₁, u₂}`. -/
theorem edist_eq_of_isLeaf_adj {G : SimpleGraph V} {v u₁ u₂ : V} (hu₁ : G.Adj v u₁)
    (hl₁ : G.IsLeaf u₁) (hu₂ : G.Adj v u₂) (hl₂ : G.IsLeaf u₂) :
    ∀ w : V, w ≠ u₁ → w ≠ u₂ → G.edist u₁ w = G.edist u₂ w :=
  fun _ hw₁ hw₂ ↦ (edist_isLeaf_adj_eq hu₁ hl₁ hw₁).trans (edist_isLeaf_adj_eq hu₂ hl₂ hw₂).symm

/-- For any vertex `v` in a finite connected graph `G`, the locating-chromatic number is at least
`(G.leafNeighbors v).ncard + 1`. -/
theorem Connected.ncard_leafNeighbors_add_one_le_locatingChromaticNumber [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    (G.leafNeighbors v).ncard + 1 ≤ G.locatingChromaticNumber := by
  obtain ⟨c, hc, hsurj⟩ := G.locatingChromaticNumber_exists_surjective
  obtain ⟨hprop, hinj_dist⟩ := (hG.isLocatingColoring_iff_dist hsurj).mp hc
  have hinjOn : Set.InjOn c (insert v (G.leafNeighbors v)) := by
    intro x hx y hy hxy
    rcases hx with rfl | hx_leaf
    · rcases hy with rfl | hy_leaf
      · rfl
      · exact (hprop hy_leaf.1 hxy).elim
    · rcases hy with rfl | hy_leaf
      · exact (hprop hx_leaf.1 hxy.symm).elim
      · refine hinj_dist (funext fun a ↦ ?_)
        by_cases ha : a = c x
        · subst ha
          have hx0 : G.colorClassEDist c x (c x) = 0 := colorClassEDist_self G c x
          have hy0 : G.colorClassEDist c y (c x) = 0 := hxy ▸ colorClassEDist_self G c y
          rw [← Nat.cast_inj (R := ℕ∞), hG.coe_colorClassDist_eq_colorClassEDist c x (hsurj _),
            hG.coe_colorClassDist_eq_colorClassEDist c y (hsurj _), hx0, hy0]
        · rw [hG.colorClassDist_eq_sInf_dist, hG.colorClassDist_eq_sInf_dist]
          congr 1
          ext d
          simp only [Set.mem_image, Set.mem_ofPred_eq]
          have heq_dist : ∀ w : V, c w = a → G.dist x w = G.dist y w := fun w hcw ↦ by
            have hwx : w ≠ x := fun h ↦ ha (hcw.symm.trans (congrArg c h))
            have hwy : w ≠ y := fun h ↦ ha (hcw.symm.trans ((congrArg c h).trans hxy.symm))
            exact Nat.cast_injective <| by
              rw [(hG x w).coe_dist_eq_edist, (hG y w).coe_dist_eq_edist]
              exact edist_eq_of_isLeaf_adj hx_leaf.1 hx_leaf.2 hy_leaf.1 hy_leaf.2 w hwx hwy
          exact ⟨fun ⟨w, hcw, hw⟩ ↦ ⟨w, hcw, (heq_dist w hcw).symm.trans hw⟩,
            fun ⟨w, hcw, hw⟩ ↦ ⟨w, hcw, (heq_dist w hcw).trans hw⟩⟩
  have hv_notMem : v ∉ G.leafNeighbors v := fun hv ↦ G.loopless.irrefl v hv.1
  calc (G.leafNeighbors v).ncard + 1
      = (insert v (G.leafNeighbors v)).ncard := (Set.ncard_insert_of_notMem hv_notMem).symm
    _ = (c '' insert v (G.leafNeighbors v)).ncard := hinjOn.ncard_image.symm
    _ ≤ (Set.univ : Set (Fin G.locatingChromaticNumber)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
    _ = G.locatingChromaticNumber := by rw [Set.ncard_univ, Nat.card_fin]

/-- The locating-chromatic number of any finite star graph `starGraph r` equals `Fintype.card V`. -/
theorem locatingChromaticNumber_starGraph [Fintype V] (r : V) :
    (starGraph r).locatingChromaticNumber = Fintype.card V := by
  refine le_antisymm (locatingChromaticNumber_le_card _) ?_
  have hleaves : (starGraph r).leafNeighbors r = ({r}ᶜ : Set V) := by
    ext w
    rw [mem_leafNeighbors_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hadj, _⟩ ↦ (starGraph_adj.mp hadj).1.symm, fun hwr ↦ ?_⟩
    refine ⟨starGraph_center_adj (Ne.symm hwr),
      isLeaf_iff.mpr ⟨r, starGraph_center_adj' (Ne.symm hwr), ?_⟩⟩
    intro u hu
    exact (starGraph_adj.mp hu).2.resolve_left hwr
  have hle := (connected_starGraph r).ncard_leafNeighbors_add_one_le_locatingChromaticNumber r
  rw [hleaves, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card] at hle
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-- The locating-chromatic number of `pathGraph 2` (`K_2`) equals `2`. -/
theorem locatingChromaticNumber_pathGraph_two : (pathGraph 2).locatingChromaticNumber = 2 := by
  rw [pathGraph_two_eq_top, locatingChromaticNumber_top, Fintype.card_fin]

private def pathLocatingColoring (n : ℕ) (i : Fin n) : Fin 3 :=
  if i.val = 0 then 0 else if i.val % 2 = 1 then 1 else 2

private lemma isProperColoring_pathLocatingColoring (n : ℕ) :
    IsProperColoring (pathGraph n) (pathLocatingColoring n) := by
  intro u v huv
  rw [pathGraph_adj] at huv
  simp only [pathLocatingColoring]
  split_ifs with h1 h2 h3 h4 <;> intro h <;> have hval := congrArg Fin.val h <;> dsimp at hval <;>
    omega

private lemma pathLocatingColoring_eq_zero_iff {n : ℕ} (i : Fin n) :
    pathLocatingColoring n i = 0 ↔ i.val = 0 := by
  simp only [pathLocatingColoring]
  split_ifs with h1 h2
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1

/-- The locating-chromatic number of any finite path graph `pathGraph n` with `3 ≤ n` equals `3`. -/
theorem locatingChromaticNumber_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).locatingChromaticNumber = 3 := by
  refine le_antisymm ?_ ?_
  · refine locatingChromaticNumber_le ⟨pathLocatingColoring n,
      isProperColoring_pathLocatingColoring n, fun u v huv ↦ ?_⟩
    have h0 := congrFun huv 0
    have hset : {w : Fin n | pathLocatingColoring n w = 0} = {⟨0, by omega⟩} := by
      ext w
      rw [Set.mem_ofPred_eq, pathLocatingColoring_eq_zero_iff, Set.mem_singleton_iff, Fin.ext_iff]
    rw [colorCode_apply, colorCode_apply, colorClassEDist_def, colorClassEDist_def, hset,
      Set.image_singleton, Set.image_singleton, csInf_singleton, csInf_singleton, edist_pathGraph,
      edist_pathGraph] at h0
    have hval : (u.val : ℕ∞) = (v.val : ℕ∞) := by simpa using h0
    exact Fin.ext (Nat.cast_injective hval)
  · exact (connected_pathGraph.mpr (by omega)).three_le_locatingChromaticNumber_of_three_le_card
      (by simpa using hn)

/-! #### Concrete `[Nontrivial]` Witnesses -/

/-- Positive `[Nontrivial (Fin 3)]` witness for `IsLocatingColoring`: `pathGraph 3` admits a
surjective locating `3`-coloring. -/
theorem exists_nontrivial_isLocatingColoring :
    Nontrivial (Fin 3) ∧
      ∃ c : Fin 3 → Fin 3, (pathGraph 3).IsLocatingColoring c ∧ Function.Surjective c := by
  refine ⟨inferInstance, ?_⟩
  have h3 : (pathGraph 3).locatingChromaticNumber = 3 :=
    locatingChromaticNumber_pathGraph (by decide)
  have hloc := (pathGraph 3).locatingChromaticNumber_exists_surjective
  rwa [h3] at hloc

/-- Negative `[Nontrivial (Fin 3)]` witness separating `IsProperColoring` from
`IsLocatingColoring`: alternating `2`-coloring of `pathGraph 3` is proper and surjective, yet not
locating because the endpoints `0` and `2` share the same color code. -/
theorem exists_nontrivial_isProperColoring_not_isLocatingColoring :
    let c : Fin 3 → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
    Nontrivial (Fin 3) ∧ IsProperColoring (pathGraph 3) c ∧ Function.Surjective c ∧
      ¬ (pathGraph 3).IsLocatingColoring c := by
  refine ⟨inferInstance, fun u v huv ↦ ?_, fun a ↦ ?_, fun hc ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
  · fin_cases a
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · have hne : (0 : Fin 3) ≠ 2 := by decide
    have htwin : ∀ w : Fin 3, w ≠ 0 → w ≠ 2 →
        (pathGraph 3).edist 0 w = (pathGraph 3).edist 2 w := fun w hw0 hw2 ↦ by
      fin_cases w <;> first | exact absurd rfl hw0 | exact absurd rfl hw2 | simp [edist_pathGraph]
    exact hc.ne_of_edist_eq hne htwin rfl

/-- Negative locating-colorability witness on `pathGraph 3`: `pathGraph 3` is not locating
`2`-colorable. -/
theorem not_locatingColorable_pathGraph_three_two : ¬ (pathGraph 3).LocatingColorable 2 := by
  rw [← locatingChromaticNumber_le_iff, locatingChromaticNumber_pathGraph (by decide)]
  decide

/-- Concrete `[Nontrivial (Fin 4)]` witness for stars:
`(starGraph (0 : Fin 4)).locatingChromaticNumber = 4` while
`(starGraph (0 : Fin 4)).chromaticNumber = 2`. -/
theorem locatingChromaticNumber_starGraph_fin_four_witness :
    Nontrivial (Fin 4) ∧
      (starGraph (0 : Fin 4)).locatingChromaticNumber = 4 ∧
      (starGraph (0 : Fin 4)).chromaticNumber = 2 := by
  refine ⟨inferInstance, by rw [locatingChromaticNumber_starGraph, Fintype.card_fin], ?_⟩
  refine le_antisymm ?_
    (two_le_chromaticNumber_of_adj (starGraph_center_adj (by decide : (0 : Fin 4) ≠ 1)))
  exact chromaticNumber_le_iff_colorable.mpr (IsBipartite.starGraph (r := (0 : Fin 4)))

end BoundsAndFamilies

/-! ### 4. Metric and Isomorphism Bridges for Graph Joins and Coronas -/

section JoinAndCoronaBridges

variable {V W : Type*}

private lemma edist_proj_le_walk_length_corona {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ (V × W)} (p : (G.corona H).Walk x y) :
    G.edist (Sum.elim id Prod.fst x) (Sum.elim id Prod.fst y) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj p' ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rcases a with u | ⟨u, w₁⟩ <;> rcases b with v | ⟨v, w₂⟩
    · calc G.edist u (Sum.elim id Prod.fst c)
          ≤ G.edist u v + G.edist v (Sum.elim id Prod.fst c) := G.edist_triangle
        _ = 1 + G.edist v (Sum.elim id Prod.fst c) := by
            rw [edist_eq_one_iff_adj.mpr (corona_adj_inl_inl.mp hadj)]
        _ ≤ 1 + p'.length := add_le_add_right ih 1
        _ = p'.length + 1 := add_comm _ _
    · obtain rfl : u = v := corona_adj_inl_inr.mp hadj
      exact ih.trans le_self_add
    · obtain rfl : u = v := corona_adj_inr_inl.mp hadj
      exact ih.trans le_self_add
    · obtain ⟨rfl, _⟩ := corona_adj_inr_inr.mp hadj
      exact ih.trans le_self_add

/-- Base-to-base extended distance in `G.corona H` coincides with extended distance in `G`. -/
@[simp]
theorem edist_corona_base_base (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) :
    (G.corona H).edist (.inl u) (.inl v) = G.edist u v :=
  le_antisymm ((Embedding.coronaInl G H).toHom.edist_le u v)
    (le_iInf fun p ↦ by simpa using edist_proj_le_walk_length_corona p)

private lemma edist_corona_walk_inr_inl_ge {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ (V × W)} (p : (G.corona H).Walk x y) :
    ∀ {u v : V} {w : W}, x = .inr (u, w) → y = .inl v → G.edist u v + 1 ≤ p.length := by
  induction p with
  | nil => intro u v w hx hy; exact (Sum.inl_ne_inr (hy.symm.trans hx)).elim
  | @cons a b c hadj p' ih =>
    intro u v w hx hy
    subst hx hy
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rcases b with u' | ⟨u', w'⟩
    · obtain rfl : u = u' := corona_adj_inr_inl.mp hadj
      exact add_le_add ((edist_corona_base_base G H u v).symm.le.trans (edist_le p')) le_rfl
    · obtain ⟨rfl, _⟩ := corona_adj_inr_inr.mp hadj
      exact (ih rfl rfl).trans le_self_add

/-- Fiber-to-base extended distance in `G.corona H` equals `G.edist u v + 1`. -/
@[simp]
theorem edist_corona_fiber_base (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) (v : V) :
    (G.corona H).edist (.inr (u, w)) (.inl v) = G.edist u v + 1 := by
  refine le_antisymm ?_ (le_iInf fun p ↦ edist_corona_walk_inr_inl_ge p rfl rfl)
  calc (G.corona H).edist (.inr (u, w)) (.inl v)
      ≤ (G.corona H).edist (.inr (u, w)) (.inl u) + (G.corona H).edist (.inl u) (.inl v) :=
        (G.corona H).edist_triangle
    _ = 1 + G.edist u v := by
        have h1 : (G.corona H).edist (.inr (u, w)) (.inl u) = 1 :=
          edist_eq_one_iff_adj.mpr (corona_adj_inr_inl.mpr rfl)
        rw [h1, edist_corona_base_base]
    _ = G.edist u v + 1 := add_comm _ _

/-- Base-to-fiber extended distance in `G.corona H` equals `G.edist u v + 1`. -/
@[simp]
theorem edist_corona_base_fiber (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) (w : W) :
    (G.corona H).edist (.inl u) (.inr (v, w)) = G.edist u v + 1 := by
  rw [edist_comm, edist_corona_fiber_base, edist_comm]

private lemma edist_corona_walk_inr_inr_ge {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ (V × W)} (p : (G.corona H).Walk x y) :
    ∀ {u v : V} {w₁ w₂ : W},
      u ≠ v → x = .inr (u, w₁) → y = .inr (v, w₂) → G.edist u v + 2 ≤ p.length := by
  induction p with
  | nil =>
    intro u v w₁ w₂ huv hx hy
    exact (huv (Prod.mk.inj (Sum.inr.inj (hx.symm.trans hy))).1).elim
  | @cons a b c hadj p' ih =>
    intro u v w₁ w₂ huv hx hy
    subst hx hy
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rcases b with u' | ⟨u', w'⟩
    · obtain rfl : u = u' := corona_adj_inr_inl.mp hadj
      have hge := (edist_corona_base_fiber G H u v w₂).symm.le.trans (edist_le p')
      calc G.edist u v + 2
          = (G.edist u v + 1) + 1 := by rw [add_assoc]; rfl
        _ ≤ p'.length + 1 := add_le_add hge le_rfl
    · obtain ⟨rfl, _⟩ := corona_adj_inr_inr.mp hadj
      exact (ih huv rfl rfl).trans le_self_add

/-- Extended distance between vertices in distinct fibers of `G.corona H` equals
`G.edist u v + 2`. -/
theorem edist_corona_inr_inr_of_ne_fst (G : SimpleGraph V) (H : SimpleGraph W) {u v : V}
    (huv : u ≠ v) (w₁ w₂ : W) :
    (G.corona H).edist (.inr (u, w₁)) (.inr (v, w₂)) = G.edist u v + 2 := by
  refine le_antisymm ?_ (le_iInf fun p ↦ edist_corona_walk_inr_inr_ge p huv rfl rfl)
  calc (G.corona H).edist (.inr (u, w₁)) (.inr (v, w₂))
      ≤ (G.corona H).edist (.inr (u, w₁)) (.inl v) +
          (G.corona H).edist (.inl v) (.inr (v, w₂)) := (G.corona H).edist_triangle
    _ = (G.edist u v + 1) + 1 := by
        have h1 : (G.corona H).edist (.inl v) (.inr (v, w₂)) = 1 :=
          edist_eq_one_iff_adj.mpr (corona_adj_inl_inr.mpr rfl)
        rw [edist_corona_fiber_base, h1]
    _ = G.edist u v + 2 := by rw [add_assoc]; rfl

/-- Left-to-right extended distance in a complete join `G.join H` is always `1`. -/
@[simp]
theorem edist_join_inl_inr (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) :
    (G.join H).edist (.inl u) (.inr w) = 1 :=
  edist_eq_one_iff_adj.mpr (join_adj_inl_inr u w)

/-- Right-to-left extended distance in a complete join `G.join H` is always `1`. -/
@[simp]
theorem edist_join_inr_inl (G : SimpleGraph V) (H : SimpleGraph W) (w : W) (u : V) :
    (G.join H).edist (.inr w) (.inl u) = 1 :=
  edist_eq_one_iff_adj.mpr (join_adj_inr_inl w u)

/-- Left-summand extended distance in `G.join H` when `W` is nonempty equals
`min (G.edist u₁ u₂) 2`. -/
theorem edist_join_inl_inl [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) (u₁ u₂ : V) :
    (G.join H).edist (.inl u₁) (.inl u₂) = min (G.edist u₁ u₂) 2 := by
  obtain ⟨w⟩ := ‹Nonempty W›
  have hle : (G.join H).edist (.inl u₁) (.inl u₂) ≤ min (G.edist u₁ u₂) 2 := by
    refine le_min ((Embedding.joinInl : G ↪g G.join H).toHom.edist_le u₁ u₂) ?_
    calc (G.join H).edist (.inl u₁) (.inl u₂)
        ≤ (G.join H).edist (.inl u₁) (.inr w) + (G.join H).edist (.inr w) (.inl u₂) :=
          (G.join H).edist_triangle
      _ = 2 := by simp; rfl
  refine le_antisymm hle ?_
  by_cases heq : u₁ = u₂
  · subst heq; simp
  · by_cases hadj : G.Adj u₁ u₂
    · rw [edist_eq_one_iff_adj.mpr (join_adj_inl.mpr hadj),
        edist_eq_one_iff_adj.mpr hadj]
      simp
    · have hgt : (1 : ℕ∞) < (G.join H).edist (.inl u₁) (.inl u₂) := by
        refine lt_of_le_of_ne ?_ ?_
        · exact Order.one_le_iff_pos.mpr (edist_pos_of_ne (Sum.inl_injective.ne heq))
        · intro h1
          exact hadj (join_adj_inl.mp (edist_eq_one_iff_adj.mp h1.symm))
      have h2 : (2 : ℕ∞) ≤ (G.join H).edist (.inl u₁) (.inl u₂) :=
        Order.add_one_le_of_lt hgt
      exact (min_le_right _ _).trans h2

/-- Right-summand extended distance in `G.join H` when `V` is nonempty equals
`min (H.edist w₁ w₂) 2`. -/
theorem edist_join_inr_inr [Nonempty V] (G : SimpleGraph V) (H : SimpleGraph W) (w₁ w₂ : W) :
    (G.join H).edist (.inr w₁) (.inr w₂) = min (H.edist w₁ w₂) 2 := by
  have hiso := (Iso.joinComm (G := G) (H := H)).edist_eq (.inr w₁) (.inr w₂)
  simpa using hiso.symm.trans (edist_join_inl_inl H G w₁ w₂)

/-- Same-fiber extended distance in `G.corona H` agrees with left-summand extended distance in
the cone `H.join (⊤ : SimpleGraph Unit)`. -/
theorem edist_corona_inr_inr_same_fst (G : SimpleGraph V) (H : SimpleGraph W) (u : V)
    (w₁ w₂ : W) :
    (G.corona H).edist (.inr (u, w₁)) (.inr (u, w₂)) =
      (H.join (⊤ : SimpleGraph Unit)).edist (.inl w₁) (.inl w₂) := by
  rw [edist_join_inl_inl]
  have hle : (G.corona H).edist (.inr (u, w₁)) (.inr (u, w₂)) ≤ min (H.edist w₁ w₂) 2 := by
    refine le_min ((Embedding.coronaFiber G H u).toHom.edist_le w₁ w₂) ?_
    calc (G.corona H).edist (.inr (u, w₁)) (.inr (u, w₂))
        ≤ (G.corona H).edist (.inr (u, w₁)) (.inl u) +
            (G.corona H).edist (.inl u) (.inr (u, w₂)) := (G.corona H).edist_triangle
      _ = 2 := by
          rw [edist_corona_fiber_base, edist_corona_base_fiber, edist_self]; rfl
  refine le_antisymm hle ?_
  by_cases heq : w₁ = w₂
  · subst heq; simp
  · by_cases hadj : H.Adj w₁ w₂
    · have h1 : (G.corona H).edist (.inr (u, w₁)) (.inr (u, w₂)) = 1 :=
        edist_eq_one_iff_adj.mpr (corona_adj_inr_inr.mpr ⟨rfl, hadj⟩)
      rw [h1, edist_eq_one_iff_adj.mpr hadj]
      simp
    · have hgt : (1 : ℕ∞) < (G.corona H).edist (.inr (u, w₁)) (.inr (u, w₂)) := by
        refine lt_of_le_of_ne ?_ ?_
        · exact Order.one_le_iff_pos.mpr
            (edist_pos_of_ne (fun h ↦ heq (Prod.mk.inj (Sum.inr.inj h)).2))
        · intro h1
          exact hadj (corona_adj_inr_inr.mp (edist_eq_one_iff_adj.mp h1.symm)).2
      exact (min_le_right _ _).trans (Order.add_one_le_of_lt hgt)

private lemma connected_join_of_nonempty [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : (G.join H).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hr : ∀ x : V ⊕ W, (G.join H).Reachable x (.inr w₀)
    | .inl u => Adj.reachable (join_adj_inl_inr u w₀)
    | .inr w => (Adj.reachable (join_adj_inr_inl w v₀)).trans
        (Adj.reachable (join_adj_inl_inr v₀ w₀))
  exact ⟨fun x y ↦ (hr x).trans (hr y).symm⟩

/-- Joining a connected graph `G` with any graph `H` on a nonempty vertex type yields a connected
graph. -/
protected theorem Connected.join_right {G : SimpleGraph V} (hG : G.Connected)
    (H : SimpleGraph W) [Nonempty W] : (G.join H).Connected := by
  have : Nonempty V := hG.nonempty
  exact connected_join_of_nonempty G H

/-- Joining any graph `G` on a nonempty vertex type with a connected graph `H` yields a connected
graph. -/
protected theorem Connected.join_left {H : SimpleGraph W} (hH : H.Connected)
    (G : SimpleGraph V) [Nonempty V] : (G.join H).Connected := by
  have : Nonempty W := hH.nonempty
  exact connected_join_of_nonempty G H

/-- Canonical graph isomorphism identifying `G.corona (⊤ : SimpleGraph (Fin 1))ᶜ` with
`G.corona (⊥ : SimpleGraph Unit)`. -/
def coronaComplTopFinOneIsoUnit (G : SimpleGraph V) :
    G.corona (⊤ : SimpleGraph (Fin 1))ᶜ ≃g G.corona (⊥ : SimpleGraph Unit) :=
  (coronaBotIsoCoronaComplTop G (Fin 1)).symm.trans <| Iso.coronaCongr Iso.refl
    { toFun := fun _ ↦ (), invFun := fun _ ↦ 0,
      left_inv := fun i ↦ Subsingleton.elim 0 i, right_inv := fun _ ↦ rfl,
      map_rel_iff' := fun {a b} ↦ by rw [Subsingleton.elim a b]; simp }

@[simp] theorem coronaComplTopFinOneIsoUnit_apply_inl (G : SimpleGraph V) (v : V) :
    G.coronaComplTopFinOneIsoUnit (.inl v) = .inl v := rfl

@[simp] theorem coronaComplTopFinOneIsoUnit_apply_inr (G : SimpleGraph V) (v : V) (i : Fin 1) :
    G.coronaComplTopFinOneIsoUnit (.inr (v, i)) = .inr (v, ()) := rfl

@[simp] theorem coronaComplTopFinOneIsoUnit_symm_apply_inl (G : SimpleGraph V) (v : V) :
    G.coronaComplTopFinOneIsoUnit.symm (.inl v) = .inl v := rfl

@[simp] theorem coronaComplTopFinOneIsoUnit_symm_apply_inr
    (G : SimpleGraph V) (v : V) (u : Unit) :
    G.coronaComplTopFinOneIsoUnit.symm (.inr (v, u)) = .inr (v, 0) := rfl

/-- Locating-chromatic invariance between `G.corona (⊤ : SimpleGraph (Fin 1))ᶜ` and
`G.corona (⊥ : SimpleGraph Unit)`. -/
theorem locatingChromaticNumber_corona_compl_top_fin_one_eq (G : SimpleGraph V) :
    (G.corona (⊤ : SimpleGraph (Fin 1))ᶜ).locatingChromaticNumber =
      (G.corona (⊥ : SimpleGraph Unit)).locatingChromaticNumber :=
  G.coronaComplTopFinOneIsoUnit.locatingChromaticNumber_eq

/-- Locating-chromatic invariance between `G.corona (⊥ : SimpleGraph W)` and
`G.corona (⊤ : SimpleGraph W)ᶜ`. -/
theorem locatingChromaticNumber_corona_bot_eq_compl_top (G : SimpleGraph V) (W : Type*) :
    (G.corona (⊥ : SimpleGraph W)).locatingChromaticNumber =
      (G.corona (⊤ : SimpleGraph W)ᶜ).locatingChromaticNumber :=
  (coronaBotIsoCoronaComplTop G W).locatingChromaticNumber_eq

end JoinAndCoronaBridges

end SimpleGraph
