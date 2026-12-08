module

public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity

/-!
# Indexed Strong Products, Isomorphisms, and Factor Layers

This module develops arbitrary indexed strong products `PaperLib.SimpleGraph.piStrongProd` on
dependent vertex families, canonical structural graph isomorphisms, factor-layer embeddings and
induced-layer isomorphisms for the binary strong product `G ⊠ H`, non-completeness inheritance,
and concrete finite-graph witnesses on canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- **Indexed strong products**: `PaperLib.SimpleGraph.piStrongProd`,
  `PaperLib.SimpleGraph.piStrongProd_def`, `PaperLib.SimpleGraph.piStrongProd_adj`,
  `PaperLib.SimpleGraph.instDecidableRelPiStrongProdAdj`, `PaperLib.SimpleGraph.piStrongProd_mono`,
  `PaperLib.SimpleGraph.piStrongProd_top`, `PaperLib.SimpleGraph.closedNeighborSet_piStrongProd`.
- **Canonical strong-product isomorphisms**: `PaperLib.SimpleGraph.piStrongProd_eq_top_of_isEmpty`,
  `PaperLib.SimpleGraph.Iso.piStrongProdUnique`, `PaperLib.SimpleGraph.Iso.piStrongProdFinTwo`,
  `PaperLib.SimpleGraph.Iso.piStrongProdFinSucc`, `PaperLib.SimpleGraph.Iso.piStrongProdCongr`,
  `PaperLib.SimpleGraph.Iso.strongPowEquivPiStrongProd`.
- **Factor embeddings and layer isomorphisms**: `PaperLib.SimpleGraph.strongProd_adj_left`,
  `PaperLib.SimpleGraph.strongProd_adj_right`, `PaperLib.SimpleGraph.strongProdLeft`,
  `PaperLib.SimpleGraph.strongProdRight`, `PaperLib.SimpleGraph.strongProdLayerLeftIso`,
  `PaperLib.SimpleGraph.strongProdLayerRightIso`,
  `PaperLib.SimpleGraph.strongProdLayerLeftIso_apply`,
  `PaperLib.SimpleGraph.strongProdLayerLeftIso_symm_apply`,
  `PaperLib.SimpleGraph.strongProdLayerRightIso_apply`,
  `PaperLib.SimpleGraph.strongProdLayerRightIso_symm_apply`.
- **Non-completeness inheritance**: `PaperLib.SimpleGraph.strongProd_ne_top_of_ne_top_left`,
  `PaperLib.SimpleGraph.strongProd_ne_top_of_ne_top_right`,
  `PaperLib.SimpleGraph.strongProd_eq_top_iff`,
  `PaperLib.SimpleGraph.piStrongProd_ne_top_of_ne_top`,
  `PaperLib.SimpleGraph.piStrongProd_eq_top_iff`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.strongProd_pathGraph_two_three_ne_top`.
-/

public section

open SimpleGraph
open PaperLib.GrundyDomination (strongProd_adj)

namespace PaperLib.SimpleGraph

/-! ### 1. Indexed Strong Products -/

section PiStrongProd

variable {ι : Type*} {V : ι → Type*}

/-- The **indexed strong product** $\boxtimes_{i \in \iota} G_i$ of a family of simple graphs
`G : ∀ i, SimpleGraph (V i)`: two distinct tuples `x, y : ∀ i, V i` are adjacent iff at every
coordinate `i`, either `x i = y i` or `(G i).Adj (x i) (y i)`. -/
@[expose]
def piStrongProd (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (∀ i, V i) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ (G i).Adj (x i) (y i)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun i ↦ (h i).imp Eq.symm (G i).adj_symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.piStrongProd`. -/
lemma piStrongProd_def (G : ∀ i, SimpleGraph (V i)) (x y : ∀ i, V i) :
    (piStrongProd G).Adj x y = (x ≠ y ∧ ∀ i, x i = y i ∨ (G i).Adj (x i) (y i)) :=
  rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.piStrongProd`. -/
@[simp, grind =]
lemma piStrongProd_adj {G : ∀ i, SimpleGraph (V i)} {x y : ∀ i, V i} :
    (piStrongProd G).Adj x y ↔ x ≠ y ∧ ∀ i, x i = y i ∨ (G i).Adj (x i) (y i) :=
  Iff.rfl

/-- Adjacency in `PaperLib.SimpleGraph.piStrongProd` is decidable over a finite index type when
vertex equality and factor adjacencies are decidable. -/
instance instDecidableRelPiStrongProdAdj [Fintype ι] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (piStrongProd G).Adj := fun x y ↦
  inferInstanceAs <| Decidable (x ≠ y ∧ ∀ i, x i = y i ∨ (G i).Adj (x i) (y i))

/-- Subgraph monotonicity of `PaperLib.SimpleGraph.piStrongProd`. -/
theorem piStrongProd_mono {G H : ∀ i, SimpleGraph (V i)} (h : ∀ i, G i ≤ H i) :
    piStrongProd G ≤ piStrongProd H := fun _ _ ⟨hne, hadj⟩ ↦
  ⟨hne, fun i ↦ (hadj i).imp id fun hG ↦ h i hG⟩

/-- The indexed strong product of complete graphs is the complete graph on the dependent
product vertex type. -/
@[simp]
theorem piStrongProd_top : piStrongProd (fun i : ι ↦ (⊤ : SimpleGraph (V i))) = ⊤ := by
  ext x y
  simp only [piStrongProd_adj, top_adj]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun _ ↦ em _⟩⟩

/-- Closed neighborhoods in `PaperLib.SimpleGraph.piStrongProd G` factor as the dependent product
of factor closed neighborhoods: $N_{\boxtimes G_i}[x] = \prod_{i \in \iota} N_{G_i}[x_i]$. -/
theorem closedNeighborSet_piStrongProd (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    (piStrongProd G).closedNeighborSet x = Set.univ.pi fun i ↦ (G i).closedNeighborSet (x i) := by
  ext y
  simp only [mem_closedNeighborSet, piStrongProd_adj, Set.mem_pi, Set.mem_univ, forall_true_left]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp [hyx, Ne.symm hyx, eq_comm]

end PiStrongProd

/-! ### 2. Canonical Structural Isomorphisms -/

section CanonicalIsos

/-- Over an empty index type, `PaperLib.SimpleGraph.piStrongProd G` equals the complete graph `⊤`
on the singleton product type `∀ i, V i`. -/
@[simp]
theorem piStrongProd_eq_top_of_isEmpty {ι : Type*} [IsEmpty ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) : piStrongProd G = ⊤ := by
  ext x y
  simp [Subsingleton.elim x y]

/-- Canonical graph isomorphism $\boxtimes_{i \in \iota} G_i \simeq_g G_{\mathrm{default}}$ over a
pointed singleton index type `[Unique ι]`. -/
@[expose, simps!, simps toEquiv]
def Iso.piStrongProdUnique {ι : Type*} [Unique ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) : piStrongProd G ≃g G default where
  toEquiv := Equiv.piUnique V
  map_rel_iff' {x y} := by
    simp only [piStrongProd_adj, Equiv.piUnique_apply, ne_eq]
    refine ⟨fun hadj ↦ ⟨fun h ↦ hadj.ne (congrArg (fun f ↦ f default) h), fun i ↦ ?_⟩,
      fun ⟨hne, hcoord⟩ ↦ ?_⟩
    · rw [Unique.eq_default i]
      exact Or.inr hadj
    · rcases hcoord default with h0 | h0
      · exact False.elim (hne (funext fun i ↦ by rw [Unique.eq_default i]; exact h0))
      · exact h0

/-- Canonical graph isomorphism $\boxtimes_{i \in \mathrm{Fin}\, 2} G_i \simeq_g G_0 \boxtimes G_1$
identifying the binary indexed strong product with the binary strong product. -/
@[expose, simps!, simps toEquiv]
def Iso.piStrongProdFinTwo {V : Fin 2 → Type*} (G : ∀ i : Fin 2, SimpleGraph (V i)) :
    piStrongProd G ≃g G 0 ⊠ G 1 where
  toEquiv := piFinTwoEquiv V
  map_rel_iff' {x y} := by
    simp only [piFinTwoEquiv_apply, strongProd_adj, piStrongProd_adj]
    have hne : (x 0, x 1) ≠ (y 0, y 1) ↔ x ≠ y := not_congr
      ⟨fun h ↦ funext <| Fin.forall_fin_two.mpr (Prod.mk.inj h), fun h ↦ h ▸ rfl⟩
    rw [hne, Fin.forall_fin_two]

/-- Canonical graph isomorphism
$\boxtimes_{i=0}^k G_i \simeq_g G_0 \boxtimes \boxtimes_{j=0}^{k-1} G_{j+1}$ splitting off
coordinate `0`. -/
@[expose, simps!, simps toEquiv]
def Iso.piStrongProdFinSucc (k : ℕ) {V : Fin (k + 1) → Type*}
    (G : ∀ i : Fin (k + 1), SimpleGraph (V i)) :
    piStrongProd G ≃g G 0 ⊠ piStrongProd (Fin.tail G) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := Prod.ext rfl (funext fun j ↦ Fin.cons_succ p.1 p.2 j)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, strongProd_adj, piStrongProd_adj]
    constructor
    · rintro ⟨hne, h0, htail⟩
      refine ⟨fun heq ↦ hne (Prod.ext (congrFun heq 0) (congrArg Fin.tail heq)), fun i ↦ ?_⟩
      refine Fin.cases h0 (fun j ↦ ?_) i
      rcases htail with hteq | ⟨_, htcoord⟩
      · exact Or.inl (congrFun hteq j)
      · exact htcoord j
    · rintro ⟨hne, hcoord⟩
      have hpair : (u 0, Fin.tail u) ≠ (v 0, Fin.tail v) := fun hp ↦ hne <| by
        have hp0 : u 0 = v 0 := congrArg Prod.fst hp
        have hpt : Fin.tail u = Fin.tail v := congrArg Prod.snd hp
        rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, hp0, hpt]
      refine ⟨hpair, hcoord 0, ?_⟩
      by_cases hteq : Fin.tail u = Fin.tail v
      · exact Or.inl hteq
      · exact Or.inr ⟨hteq, fun j ↦ hcoord j.succ⟩

/-- Congruence graph isomorphism
$(\forall i, G_i \simeq_g H_i) \to
\boxtimes_{i \in \iota} G_i \simeq_g \boxtimes_{i \in \iota} H_i$. -/
@[expose, simps!, simps toEquiv]
def Iso.piStrongProdCongr {ι : Type*} {V W : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {H : ∀ i, SimpleGraph (W i)} (e : ∀ i, G i ≃g H i) :
    piStrongProd G ≃g piStrongProd H where
  toEquiv := Equiv.piCongrRight fun i ↦ (e i).toEquiv
  map_rel_iff' {x y} := by
    change (piStrongProd H).Adj (fun i ↦ e i (x i)) (fun i ↦ e i (y i)) ↔
      (piStrongProd G).Adj x y
    simp only [piStrongProd_adj, ne_eq, funext_iff, EmbeddingLike.apply_eq_iff_eq]
    exact Iff.and Iff.rfl (forall_congr' fun i ↦ or_congr Iff.rfl (e i).map_rel_iff)

/-- Canonical identification $G^{\boxtimes k} \simeq_g \boxtimes_{i \in \mathrm{Fin}\, k} G$ between
the $k$-fold strong power and the constant indexed strong product on `Fin k`. -/
@[expose, simps!, simps toEquiv]
def Iso.strongPowEquivPiStrongProd {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    strongPow G k ≃g piStrongProd (fun _ : Fin k ↦ G) where
  toEquiv := Equiv.refl (Fin k → V)
  map_rel_iff' := Iff.rfl

end CanonicalIsos

/-! ### 3. Factor Embeddings, Induced Layers, and Non-Completeness -/

section FactorLayersAndNonCompleteness

variable {V W : Type*}

/-- Adjacency characterization within a left factor layer of `G ⊠ H`. -/
theorem strongProd_adj_left {G : SimpleGraph V} {H : SimpleGraph W} {a₁ a₂ : V} {h : W} :
    (G ⊠ H).Adj (a₁, h) (a₂, h) ↔ G.Adj a₁ a₂ := by
  rw [strongProd_adj_iff_three_cases]
  simp

/-- Adjacency characterization within a right factor layer of `G ⊠ H`. -/
theorem strongProd_adj_right {G : SimpleGraph V} {H : SimpleGraph W} {g : V} {b₁ b₂ : W} :
    (G ⊠ H).Adj (g, b₁) (g, b₂) ↔ H.Adj b₁ b₂ := by
  rw [strongProd_adj_iff_three_cases]
  simp [and_comm]

/-- Canonical graph embedding $G \hookrightarrow_g G \boxtimes H$ into the `G`-layer through `h`,
sending `a ↦ (a, h)`. -/
@[expose, simps]
def strongProdLeft (G : SimpleGraph V) (H : SimpleGraph W) (h : W) : G ↪g G ⊠ H where
  toFun a := (a, h)
  inj' _ _ := congrArg Prod.fst
  map_rel_iff' {_ _} := strongProd_adj_left

/-- Canonical graph embedding $H \hookrightarrow_g G \boxtimes H$ into the `H`-layer through `g`,
sending `b ↦ (g, b)`. -/
@[expose, simps]
def strongProdRight (G : SimpleGraph V) (H : SimpleGraph W) (g : V) : H ↪g G ⊠ H where
  toFun b := (g, b)
  inj' _ _ := congrArg Prod.snd
  map_rel_iff' {_ _} := strongProd_adj_right

/-- Canonical graph isomorphism between the `G`-layer `(G ⊠ H).induce {p : V × W | p.2 = h}`
and `G`. -/
@[expose]
def strongProdLayerLeftIso (G : SimpleGraph V) (H : SimpleGraph W) (h : W) :
    (G ⊠ H).induce {p : V × W | p.2 = h} ≃g G where
  toFun p := p.1.1
  invFun g := ⟨(g, h), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    have hp : p.1 = (p.1.1, h) := Prod.ext rfl p.2
    have hq : q.1 = (q.1.1, h) := Prod.ext rfl q.2
    change G.Adj p.1.1 q.1.1 ↔ (G ⊠ H).Adj p.1 q.1
    rw [hp, hq, strongProd_adj_left]

/-- Evaluation of `PaperLib.SimpleGraph.strongProdLayerLeftIso`. -/
@[simp]
theorem strongProdLayerLeftIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (h : W)
    (p : {p : V × W | p.2 = h}) : strongProdLayerLeftIso G H h p = p.1.1 :=
  rfl

/-- Inverse evaluation of `PaperLib.SimpleGraph.strongProdLayerLeftIso`. -/
@[simp]
theorem strongProdLayerLeftIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W) (h : W)
    (g : V) : (strongProdLayerLeftIso G H h).symm g = ⟨(g, h), rfl⟩ :=
  rfl

/-- Canonical graph isomorphism between the `H`-layer `(G ⊠ H).induce {p : V × W | p.1 = g}`
and `H`. -/
@[expose]
def strongProdLayerRightIso (G : SimpleGraph V) (H : SimpleGraph W) (g : V) :
    (G ⊠ H).induce {p : V × W | p.1 = g} ≃g H where
  toFun p := p.1.2
  invFun h := ⟨(g, h), rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.2.symm rfl)
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    have hp : p.1 = (g, p.1.2) := Prod.ext p.2 rfl
    have hq : q.1 = (g, q.1.2) := Prod.ext q.2 rfl
    change H.Adj p.1.2 q.1.2 ↔ (G ⊠ H).Adj p.1 q.1
    rw [hp, hq, strongProd_adj_right]

/-- Evaluation of `PaperLib.SimpleGraph.strongProdLayerRightIso`. -/
@[simp]
theorem strongProdLayerRightIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (g : V)
    (p : {p : V × W | p.1 = g}) : strongProdLayerRightIso G H g p = p.1.2 :=
  rfl

/-- Inverse evaluation of `PaperLib.SimpleGraph.strongProdLayerRightIso`. -/
@[simp]
theorem strongProdLayerRightIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W) (g : V)
    (h : W) : (strongProdLayerRightIso G H g).symm h = ⟨(g, h), rfl⟩ :=
  rfl

/-- If `W` is nonempty and `G` is not complete, then `G ⊠ H` is not complete. -/
theorem strongProd_ne_top_of_ne_top_left {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty W]
    (hG : G ≠ ⊤) : G ⊠ H ≠ ⊤ := by
  intro htop
  apply hG
  ext a₁ a₂
  simp only [top_adj]
  refine ⟨G.ne_of_adj, fun hne ↦ ?_⟩
  obtain ⟨h⟩ := ‹Nonempty W›
  have hadj : (G ⊠ H).Adj (a₁, h) (a₂, h) := by
    rw [htop, top_adj]
    exact fun hp ↦ hne (congrArg Prod.fst hp)
  exact strongProd_adj_left.mp hadj

/-- If `V` is nonempty and `H` is not complete, then `G ⊠ H` is not complete. -/
theorem strongProd_ne_top_of_ne_top_right {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty V]
    (hH : H ≠ ⊤) : G ⊠ H ≠ ⊤ := by
  intro htop
  apply hH
  ext b₁ b₂
  simp only [top_adj]
  refine ⟨H.ne_of_adj, fun hne ↦ ?_⟩
  obtain ⟨g⟩ := ‹Nonempty V›
  have hadj : (G ⊠ H).Adj (g, b₁) (g, b₂) := by
    rw [htop, top_adj]
    exact fun hp ↦ hne (congrArg Prod.snd hp)
  exact strongProd_adj_right.mp hadj

/-- Over nonempty vertex sets, `G ⊠ H` is complete if and only if both `G` and `H` are
complete. -/
theorem strongProd_eq_top_iff {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty V] [Nonempty W] :
    G ⊠ H = ⊤ ↔ G = ⊤ ∧ H = ⊤ :=
  ⟨fun h ↦ ⟨by_contra fun hG ↦ strongProd_ne_top_of_ne_top_left hG h,
      by_contra fun hH ↦ strongProd_ne_top_of_ne_top_right hH h⟩,
    fun ⟨hG, hH⟩ ↦ hG ▸ hH ▸ top_strongProd_top⟩

/-- If every factor vertex type `V i` is nonempty and some factor `G i₀` is not complete, then
`PaperLib.SimpleGraph.piStrongProd G` is not complete. -/
theorem piStrongProd_ne_top_of_ne_top {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {i₀ : ι} (hne : ∀ i, Nonempty (V i)) (hG : G i₀ ≠ ⊤) :
    piStrongProd G ≠ ⊤ := by
  classical
  intro htop
  apply hG
  ext u v
  simp only [top_adj]
  refine ⟨(G i₀).ne_of_adj, fun huv ↦ ?_⟩
  let z : ∀ i, V i := fun i ↦ Classical.choice (hne i)
  let x : ∀ i, V i := Function.update z i₀ u
  let y : ∀ i, V i := Function.update z i₀ v
  have hxy : x ≠ y := fun heq ↦ huv <| by
    have hcoord := congrFun heq i₀
    simpa [x, y] using hcoord
  have hadj : (piStrongProd G).Adj x y := by
    rw [htop, top_adj]
    exact hxy
  rcases (piStrongProd_adj.mp hadj).2 i₀ with heq | hadj₀
  · exact False.elim (huv (by simpa [x, y] using heq))
  · exact by simpa [x, y] using hadj₀

/-- When every factor vertex type `V i` is nonempty, `PaperLib.SimpleGraph.piStrongProd G` is
complete if and only if every factor `G i` is complete. -/
theorem piStrongProd_eq_top_iff {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    (hne : ∀ i, Nonempty (V i)) : piStrongProd G = ⊤ ↔ ∀ i, G i = ⊤ :=
  ⟨fun h i ↦ by_contra fun hG ↦ piStrongProd_ne_top_of_ne_top hne hG h,
    fun h ↦ by
      have hfun : G = fun i ↦ (⊤ : SimpleGraph (V i)) := funext h
      rw [hfun, piStrongProd_top]⟩

end FactorLayersAndNonCompleteness

/-! ### 4. Concrete Strong-Product Witnesses -/

section ConcreteWitnesses

/-- Non-completeness witness: the strong product `pathGraph 2 ⊠ pathGraph 3` is not complete. -/
theorem strongProd_pathGraph_two_three_ne_top : pathGraph 2 ⊠ pathGraph 3 ≠ ⊤ := by
  refine strongProd_ne_top_of_ne_top_right fun htop ↦ ?_
  have hadj : (pathGraph 3).Adj 0 2 := by rw [htop, top_adj]; decide
  rw [pathGraph_adj] at hadj
  omega

/- Positive and negative adjacency witness on `pathGraph 2 ⊠ pathGraph 3`: `(0, 0)` and
`(1, 1)` are diagonally adjacent, `(0, 0)` and `(0, 2)` are distinct and non-adjacent, and the
product is non-complete. -/
example :
    (pathGraph 2 ⊠ pathGraph 3).Adj (0, 0) (1, 1) ∧
      ¬ (pathGraph 2 ⊠ pathGraph 3).Adj (0, 0) (0, 2) ∧
      pathGraph 2 ⊠ pathGraph 3 ≠ ⊤ := by
  refine ⟨?_, ?_, strongProd_pathGraph_two_three_ne_top⟩
  · refine ⟨by decide, Or.inr ?_, Or.inr ?_⟩ <;> simp [pathGraph_adj]
  · intro hadj
    have h02 := (strongProd_adj.mp hadj).2.2
    rcases h02 with h02 | h02
    · exact absurd h02 (by decide)
    · rw [pathGraph_adj] at h02
      exact absurd h02 (by decide)

/- Layer isomorphism and embedding witness on `pathGraph 2 ⊠ pathGraph 3`: the layer
induced on `{p : Fin 2 × Fin 3 | p.2 = 0}` is isomorphic to `pathGraph 2`, and `strongProdLeft`
sends adjacent vertices `0` and `1` to adjacent pairs `(0, 0)` and `(1, 0)`. -/
example :
    Nonempty ((pathGraph 2 ⊠ pathGraph 3).induce {p : Fin 2 × Fin 3 | p.2 = 0} ≃g pathGraph 2) ∧
      (pathGraph 2 ⊠ pathGraph 3).Adj
        (strongProdLeft (pathGraph 2) (pathGraph 3) 0 0)
        (strongProdLeft (pathGraph 2) (pathGraph 3) 0 1) := by
  refine ⟨⟨strongProdLayerLeftIso (pathGraph 2) (pathGraph 3) 0⟩, ?_⟩
  simp only [strongProdLeft_apply]
  exact strongProd_adj_left.mpr (pathGraph_adj.mpr (Or.inl rfl))

/- Dependent `Fin 3` witness for `PaperLib.SimpleGraph.piStrongProd` on the family
`i ↦ pathGraph (i.1 + 2)` (`P₂`, `P₃`, `P₄`): `(0, 0, 0)` and `(1, 1, 1)` are adjacent,
`(0, 0, 0)` and `(0, 2, 0)` are non-adjacent, and the indexed strong product is non-complete. -/
example :
    let G : ∀ i : Fin 3, SimpleGraph (Fin (i.1 + 2)) := fun i ↦ pathGraph (i.1 + 2)
    (piStrongProd G).Adj (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ¬ (piStrongProd G).Adj (fun _ ↦ 0) (fun i ↦ if i = 1 then 2 else 0) ∧
      piStrongProd G ≠ ⊤ := by
  intro G
  have hadj : (piStrongProd G).Adj (fun _ ↦ 0) (fun _ ↦ 1) := by
    refine ⟨fun heq ↦ ?_, fun i ↦ Or.inr (pathGraph_adj.mpr (Or.inl ?_))⟩
    · have h0 := congrFun heq 0
      simp at h0
    · simp
  have hnot : ¬ (piStrongProd G).Adj (fun _ ↦ 0) (fun i ↦ if i = 1 then 2 else 0) := by
    intro h
    have h1 := (piStrongProd_adj.mp h).2 1
    simp only [↓reduceIte] at h1
    change (0 : Fin 3) = 2 ∨ (pathGraph 3).Adj 0 2 at h1
    rcases h1 with h02 | h02
    · exact absurd h02 (by decide)
    · rw [pathGraph_adj] at h02
      exact absurd h02 (by decide)
  have hne_top : piStrongProd G ≠ ⊤ := by
    refine piStrongProd_ne_top_of_ne_top (i₀ := (1 : Fin 3)) (fun i ↦ ⟨0⟩) fun htop ↦ ?_
    have h02 : (pathGraph 3).Adj 0 2 := by
      change (G 1).Adj 0 2
      rw [htop, top_adj]
      decide
    rw [pathGraph_adj] at h02
    exact absurd h02 (by decide)
  exact ⟨hadj, hnot, hne_top⟩

end ConcreteWitnesses

end PaperLib.SimpleGraph
