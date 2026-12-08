module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Girth

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic

/-!
# Vertex and Edge Ramsey Arrows, Chromatic Bounds, and Multicolor Graph Ramsey Numbers

This module develops vertex-Ramsey and edge-Ramsey arrow relations on `SimpleGraph`, their
functoriality under graph containment (`⊑`) and graph isomorphism (`≃g`), chromatic-number
specializations, extended-girth obstructions (`SimpleGraph.egirth`), chromatic sum and product
inequalities under vertex partitions and edge labelings, the Erdős–Szekeres binomial upper bound
for cliques and independent sets, and the finiteness and threshold characterization of two-color
and multicolor graph Ramsey numbers.

## Main declarations

- `SimpleGraph.IsVertexRamsey`, `SimpleGraph.IsEdgeRamsey`, `SimpleGraph.IsEdgeRamsey₂`:
  vertex-Ramsey, multicolor edge-Ramsey, and two-color edge-Ramsey arrow predicates.
- `SimpleGraph.edgeRamseyNumber`, `SimpleGraph.edgeRamseyNumber₂`: multicolor and two-color graph
  Ramsey numbers realized as `sInf` over complete graphs `⊤ : SimpleGraph (Fin N)`.
- `SimpleGraph.Copy.isContained_labelGraph_pullback`,
  `SimpleGraph.EdgeLabeling.labelGraph_compRight_of_injective`,
  `SimpleGraph.TopEdgeLabeling.labelGraph_one_eq_compl`: monochromatic color-class pullback
  containment, injective palette relabeling invariance, and two-color complement identity.
- `SimpleGraph.isVertexRamsey_completeGraph_fin_two_iff_not_colorable`,
  `SimpleGraph.isVertexRamsey_completeGraph_fin_two_iff_le_chromaticNumber`: equivalence between
  vertex-Ramsey arrows for `K₂` and non-colorability or lower bounds on `chromaticNumber`.
- `SimpleGraph.IsVertexRamsey.egirth_le`, `SimpleGraph.IsEdgeRamsey.egirth_le`: extended-girth
  monochromatic forcing obstructions.
- `SimpleGraph.colorable_sum_of_forall_induce_colorable`,
  `SimpleGraph.colorable_prod_of_edgeLabeling`: subadditivity and submultiplicativity of
  colorability across induced vertex partitions and edge labelings.
- `SimpleGraph.isVertexRamsey_top_of_sum_lt`, `SimpleGraph.exists_top_isEdgeRamsey₂`,
  `SimpleGraph.exists_top_isEdgeRamsey`: vertex pigeonhole threshold and two-color and multicolor
  graph Ramsey theorems.
- `SimpleGraph.edgeRamseyNumber_le_iff`, `SimpleGraph.edgeRamseyNumber₂_le_iff`,
  `SimpleGraph.edgeRamseyNumber₂_completeGraph_le_choose`: threshold equivalences and Erdős–Szekeres
  binomial bound for graph Ramsey numbers.
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. Vertex-Ramsey, Edge-Ramsey, and Graph Ramsey Number Definitions -/

section Defs

/-- A simple graph `G` on `V` is vertex-Ramsey for a `κ`-indexed family of target graphs `H` if
every vertex coloring `c : V → κ` admits a color `i : κ` and a copy `f : Copy (H i) G` whose image
is monochromatic of color `i`. -/
def IsVertexRamsey {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) : Prop :=
  ∀ c : V → κ, ∃ (i : κ) (f : Copy (H i) G), ∀ w : W i, c (f w) = i

/-- Definitional unfolding of `SimpleGraph.IsVertexRamsey`. -/
lemma isVertexRamsey_def {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) :
    G.IsVertexRamsey H =
      (∀ c : V → κ, ∃ (i : κ) (f : Copy (H i) G), ∀ w : W i, c (f w) = i) := by rfl

/-- Characterization of `SimpleGraph.IsVertexRamsey` via monochromatic target copies. -/
@[simp, grind =] lemma isVertexRamsey_iff {V κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} :
    G.IsVertexRamsey H ↔
      ∀ c : V → κ, ∃ (i : κ) (f : Copy (H i) G), ∀ w : W i, c (f w) = i := by rfl

/-- A simple graph `G` on `V` is edge-Ramsey for a `κ`-indexed family of target graphs `H` if every
edge labeling `C : G.EdgeLabeling κ` admits a color `i : κ` whose monochromatic subgraph
`C.labelGraph i` contains a copy of `H i`. -/
def IsEdgeRamsey {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) : Prop :=
  ∀ C : G.EdgeLabeling κ, ∃ i : κ, H i ⊑ C.labelGraph i

/-- Definitional unfolding of `SimpleGraph.IsEdgeRamsey`. -/
lemma isEdgeRamsey_def {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) :
    G.IsEdgeRamsey H = (∀ C : G.EdgeLabeling κ, ∃ i : κ, H i ⊑ C.labelGraph i) := by rfl

/-- Characterization of `SimpleGraph.IsEdgeRamsey` via monochromatic target containment. -/
@[simp, grind =] lemma isEdgeRamsey_iff {V κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} :
    G.IsEdgeRamsey H ↔ ∀ C : G.EdgeLabeling κ, ∃ i : κ, H i ⊑ C.labelGraph i := by rfl

/-- Two-color edge-Ramsey arrow predicate: every `Fin 2`-edge-labeling `C` of `G` yields a copy of
`H₀` in `C.labelGraph 0` or a copy of `H₁` in `C.labelGraph 1`. -/
def IsEdgeRamsey₂ {V W₀ W₁ : Type*} (G : SimpleGraph V)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) : Prop :=
  ∀ C : G.EdgeLabeling (Fin 2), H₀ ⊑ C.labelGraph 0 ∨ H₁ ⊑ C.labelGraph 1

/-- Definitional unfolding of `SimpleGraph.IsEdgeRamsey₂`. -/
lemma isEdgeRamsey₂_def {V W₀ W₁ : Type*} (G : SimpleGraph V)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    G.IsEdgeRamsey₂ H₀ H₁ =
      (∀ C : G.EdgeLabeling (Fin 2), H₀ ⊑ C.labelGraph 0 ∨ H₁ ⊑ C.labelGraph 1) := by rfl

/-- Characterization of `SimpleGraph.IsEdgeRamsey₂` via monochromatic target containment in color
`0` or `1`. -/
@[simp, grind =] lemma isEdgeRamsey₂_iff {V W₀ W₁ : Type*} {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    G.IsEdgeRamsey₂ H₀ H₁ ↔
      ∀ C : G.EdgeLabeling (Fin 2), H₀ ⊑ C.labelGraph 0 ∨ H₁ ⊑ C.labelGraph 1 := by rfl

/-- Equivalence between `SimpleGraph.IsEdgeRamsey` over `Fin 2` via `Fin.cases` and
`SimpleGraph.IsEdgeRamsey₂` for target vertex types in a common universe. -/
theorem isEdgeRamsey_fin_two_iff {V : Type*} {W₀ W₁ : Type u} {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    G.IsEdgeRamsey (W := Fin.cases (motive := fun _ ↦ Type u) W₀ (fun _ : Fin 1 ↦ W₁))
      (Fin.cases H₀ (fun _ ↦ H₁)) ↔ G.IsEdgeRamsey₂ H₀ H₁ := by
  rw [isEdgeRamsey_iff, isEdgeRamsey₂_iff]
  refine forall_congr' fun C ↦ ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    refine Fin.cases Or.inl (fun j ↦ ?_) i hi
    rw [Subsingleton.elim j 0]
    exact Or.inr
  · rintro (h₀ | h₁)
    exacts [⟨0, h₀⟩, ⟨1, h₁⟩]

/-- The multicolor graph Ramsey number of a `κ`-indexed family of target graphs `H`, defined as the
least `N : ℕ` for which `⊤ : SimpleGraph (Fin N)` is edge-Ramsey for `H`. -/
noncomputable def edgeRamseyNumber {κ : Type*} {W : κ → Type*} (H : ∀ i, SimpleGraph (W i)) : ℕ :=
  sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey H}

/-- Definitional unfolding of `SimpleGraph.edgeRamseyNumber`. -/
lemma edgeRamseyNumber_def {κ : Type*} {W : κ → Type*} (H : ∀ i, SimpleGraph (W i)) :
    edgeRamseyNumber H = sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey H} := by rfl

/-- The two-color graph Ramsey number of target graphs `H₀` and `H₁`, defined as the least `N : ℕ`
for which `⊤ : SimpleGraph (Fin N)` satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
noncomputable def edgeRamseyNumber₂ {W₀ W₁ : Type*} (H₀ : SimpleGraph W₀)
    (H₁ : SimpleGraph W₁) : ℕ :=
  sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ H₀ H₁}

/-- Definitional unfolding of `SimpleGraph.edgeRamseyNumber₂`. -/
lemma edgeRamseyNumber₂_def {W₀ W₁ : Type*} (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    edgeRamseyNumber₂ H₀ H₁ =
      sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ H₀ H₁} := by rfl

end Defs

/-! ### 2. Functoriality, Chromatic Specialization, Girth Obstructions, and Witnesses -/

section FunctorialityAndGirth

/-- Pulling an edge labeling `C : G'.EdgeLabeling κ` back along a copy `g : Copy G G'` yields
`(C.pullback g.toHom).labelGraph i ⊑ C.labelGraph i` for every color `i : κ`. -/
theorem Copy.isContained_labelGraph_pullback {V V' κ : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (g : Copy G G') (C : G'.EdgeLabeling κ) (i : κ) :
    (C.pullback g.toHom).labelGraph i ⊑ C.labelGraph i := by
  refine ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, g.injective⟩⟩
  rw [EdgeLabeling.labelGraph_adj] at hxy ⊢
  exact ⟨g.toHom.map_adj hxy.1, hxy.2⟩

/-- Postcomposing an edge labeling `C : G.EdgeLabeling κ` with an injective palette map
`f : κ → κ'` preserves the `i`-th monochromatic subgraph:
`(C.compRight f).labelGraph (f i) = C.labelGraph i`. -/
theorem EdgeLabeling.labelGraph_compRight_of_injective {V κ κ' : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling κ) {f : κ → κ'} (hf : Function.Injective f) (i : κ) :
    (C.compRight f).labelGraph (f i) = C.labelGraph i := by
  ext x y
  simp only [EdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_apply, hf.eq_iff]

/-- In a `Fin 2`-edge-labeling `C : TopEdgeLabeling V (Fin 2)` of the complete graph, the
color-`1` monochromatic subgraph is the complement of the color-`0` monochromatic subgraph. -/
theorem TopEdgeLabeling.labelGraph_one_eq_compl {V : Type*} (C : TopEdgeLabeling V (Fin 2)) :
    C.labelGraph 1 = (C.labelGraph 0)ᶜ := by
  ext x y
  rw [TopEdgeLabeling.labelGraph_adj, compl_adj, TopEdgeLabeling.labelGraph_adj, not_exists]
  refine ⟨fun ⟨hne, h1⟩ ↦ ⟨hne, fun _ h0 ↦ one_ne_zero (h1.symm.trans h0)⟩,
    fun ⟨hne, h0⟩ ↦ ⟨hne, ?_⟩⟩
  have hne0 : C.get x y hne ≠ 0 := h0 hne
  omega

/-- A graph `G` is vertex-Ramsey for `H` if and only if for every vertex coloring `c : V → κ`,
some color class `{v | c v = i}` induces a subgraph containing a copy of `H i`. -/
theorem isVertexRamsey_iff_exists_isContained_induce {V κ : Type*} {W : κ → Type*}
    (G : SimpleGraph V) (H : ∀ i, SimpleGraph (W i)) :
    G.IsVertexRamsey H ↔ ∀ c : V → κ, ∃ i : κ, H i ⊑ G.induce {v | c v = i} := by
  rw [isVertexRamsey_iff]
  refine forall_congr' fun c ↦ exists_congr fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    exact ⟨⟨⟨fun w ↦ ⟨f w, hf w⟩, fun hadj ↦ f.toHom.map_adj hadj⟩,
      fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩⟩
  · rintro ⟨g⟩
    exact ⟨(Copy.induce G {v | c v = i}).comp g, fun w ↦ (g w).2⟩

/-- A graph `G` is vertex-Ramsey for `k` copies of `K₂` (`⊤ : SimpleGraph (Fin 2)`) if and only if
`G` is not properly `k`-colorable. -/
theorem isVertexRamsey_completeGraph_fin_two_iff_not_colorable {V : Type*} {G : SimpleGraph V}
    {k : ℕ} :
    G.IsVertexRamsey (fun _ : Fin k ↦ (⊤ : SimpleGraph (Fin 2))) ↔ ¬ G.Colorable k := by
  rw [isVertexRamsey_iff]
  refine ⟨fun h ⟨C⟩ ↦ ?_, fun hnc c ↦ ?_⟩
  · obtain ⟨i, f, hf⟩ := h C
    exact C.valid (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1))
      ((hf 0).trans (hf 1).symm)
  · by_contra! hc
    refine hnc ⟨Coloring.mk c fun {v w} hadj hcvw ↦ ?_⟩
    let g : Copy (⊤ : SimpleGraph (Fin 2)) G :=
      ⟨⟨fun x ↦ if x = 0 then v else w, by
          intro x y hxy; fin_cases x <;> fin_cases y
          exacts [(hxy rfl).elim, hadj, hadj.symm, (hxy rfl).elim]⟩, by
        intro x y hxy; fin_cases x <;> fin_cases y
        exacts [rfl, (G.ne_of_adj hadj hxy).elim, (G.ne_of_adj hadj hxy.symm).elim, rfl]⟩
    obtain ⟨x, hx⟩ := hc (c v) g
    fin_cases x
    exacts [hx rfl, hx hcvw.symm]

/-- A graph `G` is vertex-Ramsey for `k` copies of `K₂` (`⊤ : SimpleGraph (Fin 2)`) if and only if
its chromatic number satisfies `(k + 1 : ℕ∞) ≤ G.chromaticNumber`. -/
theorem isVertexRamsey_completeGraph_fin_two_iff_le_chromaticNumber {V : Type*}
    {G : SimpleGraph V} {k : ℕ} :
    G.IsVertexRamsey (fun _ : Fin k ↦ (⊤ : SimpleGraph (Fin 2))) ↔
      (k + 1 : ℕ∞) ≤ G.chromaticNumber := by
  rw [isVertexRamsey_completeGraph_fin_two_iff_not_colorable, ← chromaticNumber_le_iff_colorable,
    not_le, ENat.add_one_le_iff (ENat.natCast_ne_top k)]

/-- Upward monotonicity of `SimpleGraph.IsVertexRamsey` in the host graph under `G ⊑ G'`. -/
theorem IsContained.isVertexRamsey {V V' κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : ∀ i, SimpleGraph (W i)} (h : G ⊑ G') (hR : G.IsVertexRamsey H) :
    G'.IsVertexRamsey H := by
  obtain ⟨g⟩ := h
  rw [isVertexRamsey_iff] at hR ⊢
  intro c
  obtain ⟨i, f, hf⟩ := hR (c ∘ g)
  exact ⟨i, g.comp f, hf⟩

/-- Downward monotonicity of `SimpleGraph.IsVertexRamsey` in the target family under
`H' i ⊑ H i`. -/
theorem IsVertexRamsey.mono_target {V κ : Type*} {W W' : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (hR : G.IsVertexRamsey H)
    (hH : ∀ i, H' i ⊑ H i) : G.IsVertexRamsey H' := by
  rw [isVertexRamsey_iff] at hR ⊢
  intro c
  obtain ⟨i, f, hf⟩ := hR c
  obtain ⟨g⟩ := hH i
  exact ⟨i, f.comp g, fun w ↦ hf (g w)⟩

/-- Invariance of `SimpleGraph.IsVertexRamsey` under graph isomorphism of the host graph. -/
theorem Iso.isVertexRamsey_iff {V V' κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : ∀ i, SimpleGraph (W i)} (e : G ≃g G') :
    G.IsVertexRamsey H ↔ G'.IsVertexRamsey H :=
  ⟨e.isContained.isVertexRamsey, e.isContained'.isVertexRamsey⟩

/-- Invariance of `SimpleGraph.IsVertexRamsey` under componentwise graph isomorphisms of the target
family. -/
theorem isVertexRamsey_iff_of_target_iso {V κ : Type*} {W W' : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (e : ∀ i, H i ≃g H' i) :
    G.IsVertexRamsey H ↔ G.IsVertexRamsey H' :=
  ⟨fun h ↦ h.mono_target fun i ↦ (e i).isContained',
    fun h ↦ h.mono_target fun i ↦ (e i).isContained⟩

/-- Upward monotonicity of `SimpleGraph.IsEdgeRamsey` in the host graph under `G ⊑ G'`. -/
theorem IsContained.isEdgeRamsey {V V' κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : ∀ i, SimpleGraph (W i)} (h : G ⊑ G') (hR : G.IsEdgeRamsey H) :
    G'.IsEdgeRamsey H := by
  obtain ⟨g⟩ := h
  rw [isEdgeRamsey_iff] at hR ⊢
  intro C
  obtain ⟨i, hi⟩ := hR (C.pullback g.toHom)
  exact ⟨i, hi.trans (g.isContained_labelGraph_pullback C i)⟩

/-- Downward monotonicity of `SimpleGraph.IsEdgeRamsey` in the target family under `H' i ⊑ H i`. -/
theorem IsEdgeRamsey.mono_target {V κ : Type*} {W W' : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (hR : G.IsEdgeRamsey H)
    (hH : ∀ i, H' i ⊑ H i) : G.IsEdgeRamsey H' := by
  rw [isEdgeRamsey_iff] at hR ⊢
  intro C
  obtain ⟨i, hi⟩ := hR C
  exact ⟨i, (hH i).trans hi⟩

/-- Invariance of `SimpleGraph.IsEdgeRamsey` under graph isomorphism of the host graph. -/
theorem Iso.isEdgeRamsey_iff {V V' κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : ∀ i, SimpleGraph (W i)} (e : G ≃g G') :
    G.IsEdgeRamsey H ↔ G'.IsEdgeRamsey H :=
  ⟨e.isContained.isEdgeRamsey, e.isContained'.isEdgeRamsey⟩

/-- Invariance of `SimpleGraph.IsEdgeRamsey` under componentwise graph isomorphisms of the target
family. -/
theorem isEdgeRamsey_iff_of_target_iso {V κ : Type*} {W W' : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (e : ∀ i, H i ≃g H' i) :
    G.IsEdgeRamsey H ↔ G.IsEdgeRamsey H' :=
  ⟨fun h ↦ h.mono_target fun i ↦ (e i).isContained',
    fun h ↦ h.mono_target fun i ↦ (e i).isContained⟩

/-- Upward monotonicity of `SimpleGraph.IsEdgeRamsey₂` in the host graph under `G ⊑ G'`. -/
theorem IsContained.isEdgeRamsey₂ {V V' W₀ W₁ : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (h : G ⊑ G') (hR : G.IsEdgeRamsey₂ H₀ H₁) :
    G'.IsEdgeRamsey₂ H₀ H₁ := by
  obtain ⟨g⟩ := h
  rw [isEdgeRamsey₂_iff] at hR ⊢
  intro C
  rcases hR (C.pullback g.toHom) with h₀ | h₁
  exacts [Or.inl (h₀.trans (g.isContained_labelGraph_pullback C 0)),
    Or.inr (h₁.trans (g.isContained_labelGraph_pullback C 1))]

/-- Downward monotonicity of `SimpleGraph.IsEdgeRamsey₂` in both target graphs. -/
theorem IsEdgeRamsey₂.mono_target {V W₀ W₀' W₁ W₁' : Type*} {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (hR : G.IsEdgeRamsey₂ H₀ H₁) (h₀ : H₀' ⊑ H₀) (h₁ : H₁' ⊑ H₁) :
    G.IsEdgeRamsey₂ H₀' H₁' := by
  rw [isEdgeRamsey₂_iff] at hR ⊢
  intro C
  rcases hR C with hC₀ | hC₁
  exacts [Or.inl (h₀.trans hC₀), Or.inr (h₁.trans hC₁)]

/-- Invariance of `SimpleGraph.IsEdgeRamsey₂` under graph isomorphism of the host graph. -/
theorem Iso.isEdgeRamsey₂_iff {V V' W₀ W₁ : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (e : G ≃g G') :
    G.IsEdgeRamsey₂ H₀ H₁ ↔ G'.IsEdgeRamsey₂ H₀ H₁ :=
  ⟨e.isContained.isEdgeRamsey₂, e.isContained'.isEdgeRamsey₂⟩

/-- Invariance of `SimpleGraph.IsEdgeRamsey₂` under graph isomorphisms of both target graphs. -/
theorem isEdgeRamsey₂_iff_of_target_iso {V W₀ W₀' W₁ W₁' : Type*} {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (e₀ : H₀ ≃g H₀') (e₁ : H₁ ≃g H₁') :
    G.IsEdgeRamsey₂ H₀ H₁ ↔ G.IsEdgeRamsey₂ H₀' H₁' :=
  ⟨fun h ↦ h.mono_target e₀.isContained' e₁.isContained',
    fun h ↦ h.mono_target e₀.isContained e₁.isContained⟩

/-- Symmetry of `SimpleGraph.IsEdgeRamsey₂` under swapping the two target graphs. -/
theorem IsEdgeRamsey₂.symm {V W₀ W₁ : Type*} {G : SimpleGraph V} {H₀ : SimpleGraph W₀}
    {H₁ : SimpleGraph W₁} (h : G.IsEdgeRamsey₂ H₀ H₁) : G.IsEdgeRamsey₂ H₁ H₀ := by
  rw [isEdgeRamsey₂_iff] at h ⊢
  intro C
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have he0 : (C.compRight e).labelGraph 0 = C.labelGraph 1 := by
    simpa [e] using C.labelGraph_compRight_of_injective e.injective 1
  have he1 : (C.compRight e).labelGraph 1 = C.labelGraph 0 := by
    simpa [e] using C.labelGraph_compRight_of_injective e.injective 0
  rcases h (C.compRight e) with h₀ | h₁
  exacts [Or.inr (he0 ▸ h₀), Or.inl (he1 ▸ h₁)]

/-- Extended-girth obstruction for `SimpleGraph.IsVertexRamsey`: if every target vertex type `W j`
is nonempty and `G` is vertex-Ramsey for `H`, then `G.egirth ≤ (H i).egirth` for every color `i`. -/
theorem IsVertexRamsey.egirth_le {V κ : Type*} {W : κ → Type*} [∀ j, Nonempty (W j)]
    {G : SimpleGraph V} {H : ∀ j, SimpleGraph (W j)} (hR : G.IsVertexRamsey H) (i : κ) :
    G.egirth ≤ (H i).egirth := by
  obtain ⟨j, f, hf⟩ := isVertexRamsey_iff.mp hR (fun _ ↦ i)
  obtain ⟨w₀⟩ := ‹∀ j, Nonempty (W j)› j
  obtain rfl : i = j := hf w₀
  exact f.isContained.egirth_le

/-- Extended-girth obstruction for `SimpleGraph.IsEdgeRamsey`: if every target graph `H j` has at
least one edge (`H j ≠ ⊥`) and `G` is edge-Ramsey for `H`, then `G.egirth ≤ (H i).egirth` for every
color `i`. -/
theorem IsEdgeRamsey.egirth_le {V κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {H : ∀ j, SimpleGraph (W j)} (hR : G.IsEdgeRamsey H) (hbot : ∀ j, H j ≠ ⊥) (i : κ) :
    G.egirth ≤ (H i).egirth := by
  let C : G.EdgeLabeling κ := fun _ ↦ i
  obtain ⟨j, hj⟩ := isEdgeRamsey_iff.mp hR C
  by_cases hij : j = i
  · subst hij
    exact (hj.mono_right C.labelGraph_le).egirth_le
  · have hbotGraph : C.labelGraph j = ⊥ := by
      ext x y
      rw [EdgeLabeling.labelGraph_adj]
      simp only [bot_adj, iff_false, not_exists]
      exact fun _ hC ↦ hij hC.symm
    exact False.elim (free_bot (hbot j) (hbotGraph ▸ hj))

private lemma pathGraph_three_isContained_of_adj {H : SimpleGraph (Fin 3)} {a b c : Fin 3}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hac : a ≠ c) : pathGraph 3 ⊑ H := by
  let f : Fin 3 → Fin 3 := fun x ↦ if x = 0 then a else if x = 1 then b else c
  have hinj : Function.Injective f := by
    intro x y hxy; fin_cases x <;> fin_cases y
    exacts [rfl, (hab.ne hxy).elim, (hac hxy).elim, (hab.ne hxy.symm).elim, rfl, (hbc.ne hxy).elim,
      (hac hxy.symm).elim, (hbc.ne hxy.symm).elim, rfl]
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hinj⟩⟩
  fin_cases x <;> fin_cases y
  exacts [((by decide : ¬ (pathGraph 3).Adj 0 0) hxy).elim, hab,
    ((by decide : ¬ (pathGraph 3).Adj 0 2) hxy).elim, hab.symm,
    ((by decide : ¬ (pathGraph 3).Adj 1 1) hxy).elim, hbc,
    ((by decide : ¬ (pathGraph 3).Adj 2 0) hxy).elim, hbc.symm,
    ((by decide : ¬ (pathGraph 3).Adj 2 2) hxy).elim]

private lemma not_pathGraph_three_isContained_of_forall_not_adj {H : SimpleGraph (Fin 3)}
    {v : Fin 3} (hv : ∀ y, ¬ H.Adj v y) : ¬ (pathGraph 3 ⊑ H) := by
  rintro ⟨f⟩
  obtain ⟨x, rfl⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩).2 v
  have ⟨x', hx'⟩ : ∃ x' : Fin 3, (pathGraph 3).Adj x x' := by
    fin_cases x
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
  exact hv (f x') (f.toHom.map_adj hx')

/-- Positive witness on `Fin 3`: `K₃` is vertex-Ramsey for two copies of `K₂`. -/
theorem isVertexRamsey_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) := by
  rw [isVertexRamsey_completeGraph_fin_two_iff_le_chromaticNumber, chromaticNumber_top,
    Fintype.card_fin]
  rfl

/-- Negative witness on `Fin 3`: the `3`-vertex path `pathGraph 3` is not vertex-Ramsey for two
copies of `K₂`. -/
theorem not_isVertexRamsey_pathGraph_three :
    ¬ (pathGraph 3).IsVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) := by
  rw [isVertexRamsey_completeGraph_fin_two_iff_not_colorable, not_not]
  exact (isAcyclic_pathGraph 3).colorable_two

/-- Negative witness on `Fin 3`: `⊥` on `Fin 3` is not vertex-Ramsey for two copies of `K₂`. -/
theorem not_isVertexRamsey_bot_fin_three :
    ¬ (⊥ : SimpleGraph (Fin 3)).IsVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) :=
  fun h ↦ not_isVertexRamsey_pathGraph_three ((Copy.ofLE _ _ bot_le).isContained.isVertexRamsey h)

/-- Positive witness on `Fin 3`: `K₃` is edge-Ramsey for two copies of `pathGraph 3`. -/
theorem isEdgeRamsey_top_fin_three_pathGraph_three :
    (⊤ : SimpleGraph (Fin 3)).IsEdgeRamsey (fun _ : Fin 2 ↦ pathGraph 3) := by
  rw [isEdgeRamsey_iff]
  intro C
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  by_cases h1 : C ⟨s(0, 1), h01⟩ = C ⟨s(1, 2), h12⟩
  · exact ⟨C ⟨s(0, 1), h01⟩, pathGraph_three_isContained_of_adj
      ((EdgeLabeling.labelGraph_adj 0 1).mpr ⟨h01, rfl⟩)
      ((EdgeLabeling.labelGraph_adj 1 2).mpr ⟨h12, h1.symm⟩) (by decide)⟩
  · by_cases h2 : C ⟨s(0, 2), h02⟩ = C ⟨s(0, 1), h01⟩
    · exact ⟨C ⟨s(0, 1), h01⟩, pathGraph_three_isContained_of_adj
        (((EdgeLabeling.labelGraph_adj 0 1).mpr ⟨h01, rfl⟩).symm)
        ((EdgeLabeling.labelGraph_adj 0 2).mpr ⟨h02, h2⟩) (by decide)⟩
    · have h3 : C ⟨s(0, 2), h02⟩ = C ⟨s(1, 2), h12⟩ := by omega
      exact ⟨C ⟨s(1, 2), h12⟩, pathGraph_three_isContained_of_adj
        ((EdgeLabeling.labelGraph_adj 0 2).mpr ⟨h02, h3⟩)
        (((EdgeLabeling.labelGraph_adj 1 2).mpr ⟨h12, rfl⟩).symm) (by decide)⟩

/-- Negative witness on `Fin 3`: the `3`-vertex path `pathGraph 3` is not edge-Ramsey for two
copies of `pathGraph 3`. -/
theorem not_isEdgeRamsey_pathGraph_three :
    ¬ (pathGraph 3).IsEdgeRamsey (fun _ : Fin 2 ↦ pathGraph 3) := by
  rw [isEdgeRamsey_iff]
  intro h
  let C : (pathGraph 3).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if u = 0 ∨ v = 0 then 0 else 1)
      (fun u v _ ↦ by simp only [or_comm])
  obtain ⟨i, hi⟩ := h C
  fin_cases i
  · refine not_pathGraph_three_isContained_of_forall_not_adj (v := 2) (fun y hy ↦ ?_) hi
    obtain ⟨hadj, hC⟩ := (EdgeLabeling.labelGraph_adj 2 y).mp hy
    change C.get 2 y hadj = 0 at hC
    rw [EdgeLabeling.get_mk] at hC
    fin_cases y
    exacts [(by decide : ¬ (pathGraph 3).Adj 2 0) hadj,
      (by decide : ¬ ((if (2 : Fin 3) = 0 ∨ (1 : Fin 3) = 0 then (0 : Fin 2) else 1) = 0)) hC,
      (by decide : ¬ (pathGraph 3).Adj 2 2) hadj]
  · refine not_pathGraph_three_isContained_of_forall_not_adj (v := 0) (fun y hy ↦ ?_) hi
    obtain ⟨hadj, hC⟩ := (EdgeLabeling.labelGraph_adj 0 y).mp hy
    change C.get 0 y hadj = 1 at hC
    rw [EdgeLabeling.get_mk] at hC
    fin_cases y <;> revert hC <;> decide

/-- Positive witness on `Fin 3`: `K₃` satisfies `IsEdgeRamsey₂` for `(pathGraph 3, pathGraph 3)`. -/
theorem isEdgeRamsey₂_top_fin_three_pathGraph_three :
    (⊤ : SimpleGraph (Fin 3)).IsEdgeRamsey₂ (pathGraph 3) (pathGraph 3) :=
  isEdgeRamsey₂_iff.mpr fun C ↦ (isEdgeRamsey_iff.mp isEdgeRamsey_top_fin_three_pathGraph_three
    C).elim fun i hi ↦ by fin_cases i; exacts [Or.inl hi, Or.inr hi]

/-- Negative witness on `Fin 3`: `pathGraph 3` fails `IsEdgeRamsey₂` for
`(pathGraph 3, pathGraph 3)`. -/
theorem not_isEdgeRamsey₂_pathGraph_three :
    ¬ (pathGraph 3).IsEdgeRamsey₂ (pathGraph 3) (pathGraph 3) :=
  fun h ↦ not_isEdgeRamsey_pathGraph_three (isEdgeRamsey_iff.mpr fun C ↦
    (isEdgeRamsey₂_iff.mp h C).elim (⟨0, ·⟩) (⟨1, ·⟩))

/-- Positive witness on `Fin 3`: `K₃` is edge-Ramsey for two copies of `K₂`. -/
theorem isEdgeRamsey_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsEdgeRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) :=
  isEdgeRamsey_top_fin_three_pathGraph_three.mono_target fun _ ↦ ⟨⟨⟨Fin.castLEEmb (by decide),
    fun {x y} ↦ by fin_cases x <;> fin_cases y <;> decide⟩, (Fin.castLEEmb (by decide)).injective⟩⟩

/-- Negative witness on `Fin 3`: `⊥` on `Fin 3` is not edge-Ramsey for two copies of `K₂`. -/
theorem not_isEdgeRamsey_bot_fin_three :
    ¬ (⊥ : SimpleGraph (Fin 3)).IsEdgeRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) := by
  intro h
  obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp h (fun _ ↦ 0)
  exact free_bot (fun htop ↦ (htop ▸ by decide : (⊥ : SimpleGraph (Fin 2)).Adj 0 1))
    (hi.mono_right (EdgeLabeling.labelGraph_le _))

/-- Positive witness on `Fin 3`: `K₃` satisfies `IsEdgeRamsey₂` for `(K₂, K₂)`. -/
theorem isEdgeRamsey₂_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) :=
  isEdgeRamsey₂_iff.mpr fun C ↦ (isEdgeRamsey_iff.mp isEdgeRamsey_top_fin_three C).elim
    fun i hi ↦ by fin_cases i; exacts [Or.inl hi, Or.inr hi]

/-- Negative witness on `Fin 3`: `⊥` on `Fin 3` fails `IsEdgeRamsey₂` for `(K₂, K₂)`. -/
theorem not_isEdgeRamsey₂_bot_fin_three :
    ¬ (⊥ : SimpleGraph (Fin 3)).IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) :=
  fun h ↦ not_isEdgeRamsey_bot_fin_three (isEdgeRamsey_iff.mpr fun C ↦
    (isEdgeRamsey₂_iff.mp h C).elim (⟨0, ·⟩) (⟨1, ·⟩))

/-- Positive and negative separation witness for `SimpleGraph.IsVertexRamsey` on `Fin 3`. -/
theorem exists_nontrivial_isVertexRamsey_separation :
    Nontrivial (Fin 3) ∧
      (∃ G : SimpleGraph (Fin 3), G.IsVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)))) ∧
      (∃ G : SimpleGraph (Fin 3), ¬ G.IsVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)))) :=
  ⟨inferInstance, ⟨⊤, isVertexRamsey_top_fin_three⟩,
    ⟨pathGraph 3, not_isVertexRamsey_pathGraph_three⟩⟩

/-- Positive and negative separation witness for `SimpleGraph.IsEdgeRamsey` on `Fin 3`. -/
theorem exists_nontrivial_isEdgeRamsey_separation :
    Nontrivial (Fin 3) ∧
      (∃ G : SimpleGraph (Fin 3), G.IsEdgeRamsey (fun _ : Fin 2 ↦ pathGraph 3)) ∧
      (∃ G : SimpleGraph (Fin 3), ¬ G.IsEdgeRamsey (fun _ : Fin 2 ↦ pathGraph 3)) :=
  ⟨inferInstance, ⟨⊤, isEdgeRamsey_top_fin_three_pathGraph_three⟩,
    ⟨pathGraph 3, not_isEdgeRamsey_pathGraph_three⟩⟩

end FunctorialityAndGirth

/-! ### 3. Chromatic Sum and Product Inequalities -/

section ChromaticSumAndProduct

/-- Subadditivity of colorability across a finite vertex partition: if `c : V → κ` partitions the
vertices of `G` and each induced subgraph `G.induce {v | c v = i}` is `d i`-colorable, then `G` is
`(∑ i, d i)`-colorable. -/
theorem colorable_sum_of_forall_induce_colorable {V κ : Type*} [Fintype κ] {G : SimpleGraph V}
    (c : V → κ) (d : κ → ℕ) (hd : ∀ i, (G.induce {v | c v = i}).Colorable (d i)) :
    G.Colorable (∑ i, d i) := by
  let Cᵢ : ∀ i, (G.induce {v | c v = i}).Coloring (Fin (d i)) := fun i ↦ (hd i).some
  let Φ : G.Coloring (Σ i : κ, Fin (d i)) :=
    Coloring.mk (fun v ↦ ⟨c v, Cᵢ (c v) ⟨v, rfl⟩⟩) fun {v w} hadj hEq ↦ by
      have hfst : c w = c v := (congrArg Sigma.fst hEq).symm
      have hval {u : V} {i : κ} (hu : c u = i) :
          (⟨c u, Cᵢ (c u) ⟨u, rfl⟩⟩ : Σ j : κ, Fin (d j)) = ⟨i, Cᵢ i ⟨u, hu⟩⟩ := by
        subst hu; rfl
      rw [hval (u := w) hfst, Sigma.mk.inj_iff, heq_eq_eq] at hEq
      have hadjInd : (G.induce {u | c u = c v}).Adj ⟨v, rfl⟩ ⟨w, hfst⟩ := hadj
      exact (Cᵢ (c v)).valid hadjInd hEq.2
  simpa [Fintype.card_sigma, Fintype.card_fin] using Φ.colorable

/-- Contrapositive chromatic sum principle: if `G` is not `(∑ i, d i)`-colorable, then for every
vertex coloring `c : V → κ` there exists a color `i : κ` whose induced color class is not
`d i`-colorable. -/
theorem exists_not_colorable_induce_of_not_colorable_sum {V κ : Type*} [Fintype κ]
    {G : SimpleGraph V} (c : V → κ) (d : κ → ℕ) (hG : ¬ G.Colorable (∑ i, d i)) :
    ∃ i, ¬ (G.induce {v | c v = i}).Colorable (d i) := by
  contrapose! hG
  exact colorable_sum_of_forall_induce_colorable c d hG

/-- Submultiplicativity of colorability across a finite edge labeling: if `C : G.EdgeLabeling κ`
labels the edges of `G` and each monochromatic subgraph `C.labelGraph i` is `d i`-colorable, then
`G` is `(∏ i, d i)`-colorable. -/
theorem colorable_prod_of_edgeLabeling {V κ : Type*} [Fintype κ] {G : SimpleGraph V}
    (C : G.EdgeLabeling κ) (d : κ → ℕ) (hd : ∀ i, (C.labelGraph i).Colorable (d i)) :
    G.Colorable (∏ i, d i) := by
  classical
  let Cᵢ : ∀ i, (C.labelGraph i).Coloring (Fin (d i)) := fun i ↦ (hd i).some
  let Φ : G.Coloring (∀ i : κ, Fin (d i)) :=
    Coloring.mk (fun v i ↦ Cᵢ i v) fun {v w} hadj hEq ↦ by
      let i : κ := C ⟨s(v, w), hadj⟩
      exact (Cᵢ i).valid ((EdgeLabeling.labelGraph_adj v w).mpr ⟨hadj, rfl⟩) (congrFun hEq i)
  simpa [Fintype.card_pi, Fintype.card_fin] using Φ.colorable

/-- Contrapositive chromatic product principle: if `G` is not `(∏ i, d i)`-colorable, then for
every edge labeling `C : G.EdgeLabeling κ` there exists a color `i : κ` whose monochromatic
subgraph `C.labelGraph i` is not `d i`-colorable. -/
theorem exists_not_colorable_labelGraph_of_not_colorable_prod {V κ : Type*} [Fintype κ]
    {G : SimpleGraph V} (C : G.EdgeLabeling κ) (d : κ → ℕ) (hG : ¬ G.Colorable (∏ i, d i)) :
    ∃ i, ¬ (C.labelGraph i).Colorable (d i) := by
  contrapose! hG
  exact colorable_prod_of_edgeLabeling C d hG

end ChromaticSumAndProduct

/-! ### 4. Erdős–Szekeres Binomial Bound and Multicolor Graph Ramsey Theorem -/

section ErdosSzekeresAndRamsey

/-- Pigeonhole threshold for vertex-Ramsey arrows on complete graphs: if `V`, `κ`, and each `W i`
are finite with each `W i` nonempty, and `∑ i, (Nat.card (W i) - 1) < Nat.card V`, then
`⊤ : SimpleGraph V` is vertex-Ramsey for `H`. -/
theorem isVertexRamsey_top_of_sum_lt {V κ : Type*} [Finite V] [Fintype κ]
    {W : κ → Type*} [∀ i, Finite (W i)] [∀ i, Nonempty (W i)]
    (H : ∀ i, SimpleGraph (W i)) (hN : ∑ i, (Nat.card (W i) - 1) < Nat.card V) :
    (⊤ : SimpleGraph V).IsVertexRamsey H := by
  classical
  cases nonempty_fintype V
  have hW : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  rw [isVertexRamsey_iff_exists_isContained_induce]
  intro c
  have hcardV : Nat.card V = ∑ i : κ, Fintype.card {v : V // c v = i} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv c),
      Fintype.card_sigma]
  rw [hcardV] at hN
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hN
  have hpos : 0 < Fintype.card (W i) := Fintype.card_pos
  have hle : Fintype.card (W i) ≤ Fintype.card {v : V // c v = i} := by
    rw [Nat.card_eq_fintype_card] at hi; omega
  refine ⟨i, ?_⟩
  rw [induce_eq_top.mpr (.top _)]
  exact isContained_top_iff.mpr (Function.Embedding.nonempty_of_card_le hle)

/-- Two-color Erdős–Szekeres edge-Ramsey bound for complete graphs: if `1 ≤ s`, `1 ≤ t`, and
`(s + t - 2).choose (s - 1) ≤ N`, then `⊤ : SimpleGraph (Fin N)` is two-color edge-Ramsey for
`(⊤ : SimpleGraph (Fin s), ⊤ : SimpleGraph (Fin t))`. -/
theorem isEdgeRamsey₂_top_completeGraph_of_choose_le {s t N : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hN : (s + t - 2).choose (s - 1) ≤ N) :
    (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) := by
  rw [isEdgeRamsey₂_iff]
  intro C
  have h' : ((s - 1) + (t - 1)).choose (s - 1) ≤ (Finset.univ : Finset (Fin N)).card := by
    simpa [show (s - 1) + (t - 1) = s + t - 2 by omega] using hN
  rcases (C.labelGraph 0).exists_isNClique_or_isNIndepSet_of_choose_le (s - 1) (t - 1)
      Finset.univ h' with ⟨A, -, hA⟩ | ⟨B, -, hB⟩
  · have hAs : (C.labelGraph 0).IsNClique s A := Nat.sub_add_cancel hs ▸ hA
    exact Or.inl ((not_cliqueFree_iff_top_isContained s).mp hAs.not_cliqueFree)
  · have hBt : (C.labelGraph 0).IsNIndepSet t B := Nat.sub_add_cancel ht ▸ hB
    have hB1 : (C.labelGraph 1).IsNClique t B := by
      rw [TopEdgeLabeling.labelGraph_one_eq_compl]
      exact (C.labelGraph 0).isNClique_compl.mpr hBt
    exact Or.inr ((not_cliqueFree_iff_top_isContained t).mp hB1.not_cliqueFree)

/-- Two-color graph Ramsey theorem: for any pair of finite simple graphs `H₀` and `H₁`, there
exists `N : ℕ` such that `⊤ : SimpleGraph (Fin N)` is two-color edge-Ramsey for `(H₀, H₁)`. -/
theorem exists_top_isEdgeRamsey₂ {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ∃ N : ℕ, (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ H₀ H₁ := by
  cases nonempty_fintype W₀
  cases nonempty_fintype W₁
  let s : ℕ := max 1 (Fintype.card W₀)
  let t : ℕ := max 1 (Fintype.card W₁)
  refine ⟨(s + t - 2).choose (s - 1), ?_⟩
  have htop := isEdgeRamsey₂_top_completeGraph_of_choose_le
    (le_max_left 1 (Fintype.card W₀)) (le_max_left 1 (Fintype.card W₁)) le_rfl
  exact htop.mono_target
    (isContained_top_iff.mpr (Function.Embedding.nonempty_of_card_le (by simp)))
    (isContained_top_iff.mpr (Function.Embedding.nonempty_of_card_le (by simp)))

private lemma exists_top_isEdgeRamsey_fin :
    ∀ (r : ℕ) {W : Fin r → Type*} [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)),
      ∃ N : ℕ, (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey H
  | 0, _, _, _ => ⟨2, isEdgeRamsey_iff.mpr fun C ↦ Fin.elim0 (C ⟨s(0, 1), by decide⟩)⟩
  | r + 1, W, _, H => by
    obtain ⟨M, hM⟩ := exists_top_isEdgeRamsey_fin r (fun j : Fin r ↦ H j.succ)
    obtain ⟨N, hN⟩ := exists_top_isEdgeRamsey₂ (H 0) (⊤ : SimpleGraph (Fin M))
    refine ⟨N, isEdgeRamsey_iff.mpr fun C ↦ ?_⟩
    let C₂ : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin 2) :=
      C.compRight (fun i ↦ if i = 0 then 0 else 1)
    rcases isEdgeRamsey₂_iff.mp hN C₂ with h₀ | h₁
    · have hlg0 : C₂.labelGraph 0 = C.labelGraph 0 := by
        ext x y
        simp only [C₂, EdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_apply,
          ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not]
      exact ⟨0, hlg0 ▸ h₀⟩
    · obtain ⟨g⟩ := h₁
      let g' : Copy (⊤ : SimpleGraph (Fin M)) (⊤ : SimpleGraph (Fin N)) :=
        (Copy.ofLE _ _ C₂.labelGraph_le).comp g
      have hne0 : ∀ e : (⊤ : SimpleGraph (Fin M)).edgeSet, C (g'.toHom.mapEdgeSet e) ≠ 0 := by
        rintro ⟨e, he⟩
        induction e using Sym2.inductionOn with | hf x y =>
        obtain ⟨_, hC₂⟩ := (EdgeLabeling.labelGraph_adj (g x) (g y)).mp (g.toHom.map_adj he)
        simp only [C₂, EdgeLabeling.compRight_apply, ite_eq_right_iff, zero_ne_one,
          imp_false] at hC₂
        exact hC₂
      let CM : (⊤ : SimpleGraph (Fin M)).EdgeLabeling (Fin r) :=
        fun e ↦ (C (g'.toHom.mapEdgeSet e)).pred (hne0 e)
      obtain ⟨j, hj⟩ := isEdgeRamsey_iff.mp hM CM
      have hsub : CM.labelGraph j ⊑ C.labelGraph j.succ := by
        refine ⟨⟨⟨g', fun {x y} hxy ↦ ?_⟩, g'.injective⟩⟩
        obtain ⟨hadjM, hCM⟩ := (EdgeLabeling.labelGraph_adj x y).mp hxy
        refine (EdgeLabeling.labelGraph_adj (g' x) (g' y)).mpr
          ⟨g'.toHom.map_adj hadjM, hCM ▸ (Fin.succ_pred _ _).symm⟩
      exact ⟨j.succ, hj.trans hsub⟩

/-- Multicolor graph Ramsey theorem: for any finite color type `κ` and any `κ`-indexed family `H`
of finite simple graphs, there exists `N : ℕ` such that `⊤ : SimpleGraph (Fin N)` is edge-Ramsey
for `H`. -/
theorem exists_top_isEdgeRamsey {κ : Type*} [Finite κ] {W : κ → Type*} [∀ i, Finite (W i)]
    (H : ∀ i, SimpleGraph (W i)) :
    ∃ N : ℕ, (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey H := by
  cases nonempty_fintype κ
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  obtain ⟨N, hN⟩ := exists_top_isEdgeRamsey_fin (Fintype.card κ) (fun j ↦ H (e.symm j))
  refine ⟨N, isEdgeRamsey_iff.mpr fun C ↦ ?_⟩
  obtain ⟨j, hj⟩ := isEdgeRamsey_iff.mp hN (C.compRight e)
  have hlg : (C.compRight e).labelGraph j = C.labelGraph (e.symm j) := by
    simpa using C.labelGraph_compRight_of_injective e.injective (e.symm j)
  exact ⟨e.symm j, hlg ▸ hj⟩

/-- Attainment of the multicolor graph Ramsey number: for finite `κ` and finite target graphs `H`,
`⊤ : SimpleGraph (Fin (edgeRamseyNumber H))` is edge-Ramsey for `H`. -/
theorem isEdgeRamsey_top_edgeRamseyNumber {κ : Type*} [Finite κ] {W : κ → Type*}
    [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    (⊤ : SimpleGraph (Fin (edgeRamseyNumber H))).IsEdgeRamsey H := by
  rw [edgeRamseyNumber_def]
  exact Nat.sInf_mem (s := {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey H})
    (exists_top_isEdgeRamsey H)

/-- Threshold characterization of `SimpleGraph.edgeRamseyNumber`: for finite `κ` and finite target
graphs `H`, `edgeRamseyNumber H ≤ N` if and only if `⊤ : SimpleGraph (Fin N)` is edge-Ramsey for
`H`. -/
@[simp, grind =]
theorem edgeRamseyNumber_le_iff {κ : Type*} [Finite κ] {W : κ → Type*} [∀ i, Finite (W i)]
    {H : ∀ i, SimpleGraph (W i)} {N : ℕ} :
    edgeRamseyNumber H ≤ N ↔ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey H := by
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  exact (isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩).isEdgeRamsey
    (isEdgeRamsey_top_edgeRamseyNumber H)

/-- Attainment of the two-color graph Ramsey number: for finite target graphs `H₀` and `H₁`,
`⊤ : SimpleGraph (Fin (edgeRamseyNumber₂ H₀ H₁))` satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
theorem isEdgeRamsey₂_top_edgeRamseyNumber₂ {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    (⊤ : SimpleGraph (Fin (edgeRamseyNumber₂ H₀ H₁))).IsEdgeRamsey₂ H₀ H₁ := by
  rw [edgeRamseyNumber₂_def]
  exact Nat.sInf_mem (s := {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ H₀ H₁})
    (exists_top_isEdgeRamsey₂ H₀ H₁)

/-- Threshold characterization of `SimpleGraph.edgeRamseyNumber₂`: for finite target graphs `H₀`
and `H₁`, `edgeRamseyNumber₂ H₀ H₁ ≤ N` if and only if `⊤ : SimpleGraph (Fin N)` satisfies
`IsEdgeRamsey₂ H₀ H₁`. -/
@[simp, grind =] theorem edgeRamseyNumber₂_le_iff {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {N : ℕ} :
    edgeRamseyNumber₂ H₀ H₁ ≤ N ↔ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ H₀ H₁ := by
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  exact (isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩).isEdgeRamsey₂
    (isEdgeRamsey₂_top_edgeRamseyNumber₂ H₀ H₁)

/-- Consistency between `SimpleGraph.edgeRamseyNumber` over `Fin 2` via `Fin.cases` and
`SimpleGraph.edgeRamseyNumber₂` for finite target vertex types in a common universe. -/
theorem edgeRamseyNumber_fin_two {W₀ W₁ : Type u} [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    edgeRamseyNumber (W := Fin.cases (motive := fun _ ↦ Type u) W₀ (fun _ : Fin 1 ↦ W₁))
      (Fin.cases H₀ (fun _ ↦ H₁)) = edgeRamseyNumber₂ H₀ H₁ := by
  have : ∀ i : Fin 2, Finite (Fin.cases (motive := fun _ ↦ Type u) W₀ (fun _ : Fin 1 ↦ W₁) i) :=
    Fin.cases ‹Finite W₀› (fun _ ↦ ‹Finite W₁›)
  apply le_antisymm
  · rw [edgeRamseyNumber_le_iff, isEdgeRamsey_fin_two_iff]
    exact isEdgeRamsey₂_top_edgeRamseyNumber₂ H₀ H₁
  · rw [edgeRamseyNumber₂_le_iff, ← isEdgeRamsey_fin_two_iff]
    exact isEdgeRamsey_top_edgeRamseyNumber _

/-- Symmetry of the two-color graph Ramsey number `SimpleGraph.edgeRamseyNumber₂`. -/
theorem edgeRamseyNumber₂_comm {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    edgeRamseyNumber₂ H₀ H₁ = edgeRamseyNumber₂ H₁ H₀ := by
  apply le_antisymm
  · exact edgeRamseyNumber₂_le_iff.mpr (isEdgeRamsey₂_top_edgeRamseyNumber₂ H₁ H₀).symm
  · exact edgeRamseyNumber₂_le_iff.mpr (isEdgeRamsey₂_top_edgeRamseyNumber₂ H₀ H₁).symm

/-- Erdős–Szekeres binomial upper bound for clique Ramsey numbers: for `1 ≤ s` and `1 ≤ t`,
`edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t))` is at most
`(s + t - 2).choose (s - 1)`. -/
theorem edgeRamseyNumber₂_completeGraph_le_choose {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) ≤
      (s + t - 2).choose (s - 1) :=
  edgeRamseyNumber₂_le_iff.mpr (isEdgeRamsey₂_top_completeGraph_of_choose_le hs ht le_rfl)

end ErdosSzekeresAndRamsey

end SimpleGraph
