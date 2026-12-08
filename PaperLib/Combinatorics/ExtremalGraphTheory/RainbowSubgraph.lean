module

public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Rainbow Subgraphs, Three-Graph Multiplicity, and the Rainbow Triangle Product Problem

This module develops reusable extremal graph theory for **rainbow subgraphs** in indexed families
of simple graphs on a common vertex set, specializing to three-graph **rainbow-triangle-free**
triples `(G₁, G₂, G₃)`, edge color-multiplicity double counting, the 3-colored matching bound under
complete edge coverage, the extremal constant `rainbowTriangleGamma`, and the canonical asymptotic
rainbow-triangle edge-product conjecture.

1. **General rainbow copies and rainbow cliques**: the predicates `SimpleGraph.HasRainbowCopy`,
   `SimpleGraph.RainbowFree`, and `SimpleGraph.RainbowCliqueFree`, together with monotonicity in
   both arguments, transport across graph isomorphisms, vertex equivalences, and color-index
   equivalences, the pigeonhole bound `Nat.card ι < r.choose 2 → RainbowCliqueFree r G`, and the
   dominated/constant `CliqueFree` and Turán-graph bounds.
2. **Three-graph rainbow triangles**: the symmetric relation
   `SimpleGraph.RainbowTriangleFree G₁ G₂ G₃`, its exact equivalence with
   `RainbowCliqueFree 3 ![G₁, G₂, G₃]`, full `S₃` permutation invariance, subgraph
   anti-monotonicity, vertex-equivalence invariance, Mantel three-copy attainment on
   `turanGraph n 2` with `(turanGraph n 2).edgeSet.ncard = n ^ 2 / 4`, and concrete benchmarks on
   `Fin 3`.
3. **Three-graph color multiplicity and the 3-colored matching bound**: the multiplicity function
   `SimpleGraph.edgeColorCount`, multiplicity strata `SimpleGraph.coloredEdgesOfMult`, exact
   double-counting identities for vertex-pair partitions and edge-count sums, the overlap graphs
   `SimpleGraph.atLeastTwoColorGraph` and `SimpleGraph.threeColorGraph`, and the structural theorem
   that when `RainbowTriangleFree G₁ G₂ G₃` and `G₁ ⊔ G₂ ⊔ G₃ = ⊤`, no 3-colored edge can share an
   endpoint with another `≥ 2`-colored edge — forcing `threeColorGraph G₁ G₂ G₃` to have maximum
   degree at most `1`, pairwise disjoint edges (forming a `Subgraph.IsMatching` on its support),
   and at most `|V| / 2` edges.
4. **The extremal constant `rainbowTriangleGamma` and the product conjecture**: the degree-6
   polynomial `SimpleGraph.rainbowTrianglePoly`, its supremum `SimpleGraph.rainbowTriangleGamma` on
   `[0, 1]`, the unique maximizer `SimpleGraph.rainbowTriangleMaximizer ∈ (0.7927, 0.7928)`, sharp
   rational bounds `1 / 52 < rainbowTriangleGamma < 1 / 51` (alongside
   `rainbowTrianglePoly (729 / 1000) < 1 / 52`), and the canonical open conjecture
   `SimpleGraph.RainbowTriangleProductConjecture` with its `Filter.atTop` `ε`-characterization and
   universe-polymorphic `Fintype` transfer.

## Main declarations

- `SimpleGraph.HasRainbowCopy`, `SimpleGraph.hasRainbowCopy_def`, `SimpleGraph.hasRainbowCopy_iff`,
  `SimpleGraph.hasRainbowCopy_bot`, `SimpleGraph.HasRainbowCopy.mono`,
  `SimpleGraph.HasRainbowCopy.of_le_left`, `SimpleGraph.hasRainbowCopy_congr`,
  `SimpleGraph.hasRainbowCopy_congr_left`, `SimpleGraph.hasRainbowCopy_map_iff`,
  `SimpleGraph.hasRainbowCopy_comap_iff`, `SimpleGraph.hasRainbowCopy_reindex_iff`
- `SimpleGraph.RainbowFree`, `SimpleGraph.rainbowFree_def`,
  `SimpleGraph.rainbowFree_iff_not_hasRainbowCopy`, `SimpleGraph.RainbowFree.mono`,
  `SimpleGraph.RainbowFree.of_le_left`, `SimpleGraph.rainbowFree_congr`
- `SimpleGraph.RainbowCliqueFree`, `SimpleGraph.rainbowCliqueFree_def`,
  `SimpleGraph.rainbowCliqueFree_iff`, `SimpleGraph.RainbowCliqueFree.mono`,
  `SimpleGraph.RainbowCliqueFree.mono_nat`, `SimpleGraph.rainbowCliqueFree_reindex_iff`,
  `SimpleGraph.rainbowCliqueFree_map_iff`, `SimpleGraph.rainbowCliqueFree_of_natCard_lt_choose`,
  `SimpleGraph.rainbowCliqueFree_of_card_lt_choose`, `SimpleGraph.rainbowCliqueFree_of_cliqueFree`,
  `SimpleGraph.rainbowCliqueFree_const_of_cliqueFree`, `SimpleGraph.rainbowCliqueFree_turanGraph`
- `SimpleGraph.ncard_edgeSet_eq_card_edgeFinset`, `SimpleGraph.ncard_edgeSet_map`
- `SimpleGraph.RainbowTriangleFree`, `SimpleGraph.rainbowTriangleFree_def`,
  `SimpleGraph.rainbowTriangleFree_iff`, `SimpleGraph.hasRainbowCopy_top_three_iff`,
  `SimpleGraph.rainbowCliqueFree_three_iff`, `SimpleGraph.RainbowTriangleFree.swap₁₂`,
  `SimpleGraph.RainbowTriangleFree.swap₂₃`, `SimpleGraph.RainbowTriangleFree.swap₁₃`,
  `SimpleGraph.RainbowTriangleFree.rotate`, `SimpleGraph.RainbowTriangleFree.symm_perm`,
  `SimpleGraph.RainbowTriangleFree.mono`, `SimpleGraph.rainbowTriangleFree_map_iff`,
  `SimpleGraph.rainbowTriangleFree_comap_iff`, `SimpleGraph.rainbowTriangleFree_congr`,
  `SimpleGraph.rainbowTriangleFree_turanGraph_two`, `SimpleGraph.ncard_edgeSet_turanGraph_two`,
  `SimpleGraph.ncard_edgeSet_turanGraph_two_pow_three`,
  `SimpleGraph.rainbowTriangleFree_top_top_bot`,
  `SimpleGraph.not_rainbowTriangleFree_edge_fin_three`
- `SimpleGraph.edgeColorCount`, `SimpleGraph.edgeColorCount_def`,
  `SimpleGraph.edgeColorCount_le_three`, `SimpleGraph.edgeColorCount_self_eq_zero`,
  `SimpleGraph.edgeColorCount_mk_ite`, `SimpleGraph.edgeColorCount_mk_eq_zero_iff`,
  `SimpleGraph.one_le_edgeColorCount_mk_iff`, `SimpleGraph.two_le_edgeColorCount_mk_iff`,
  `SimpleGraph.edgeColorCount_mk_eq_three_iff`, `SimpleGraph.coloredEdgesOfMult`,
  `SimpleGraph.coloredEdgesOfMult_def`, `SimpleGraph.mem_coloredEdgesOfMult`,
  `SimpleGraph.sum_ncard_coloredEdgesOfMult`, `SimpleGraph.sum_ncard_edgeSet_eq_coloredEdgesOfMult`,
  `SimpleGraph.ncard_coloredEdgesOfMult_zero_eq_zero_of_sup_eq_top`,
  `SimpleGraph.sum_ncard_pos_coloredEdgesOfMult_of_sup_eq_top`
- `SimpleGraph.atLeastTwoColorGraph`, `SimpleGraph.atLeastTwoColorGraph_def`,
  `SimpleGraph.atLeastTwoColorGraph_adj`, `SimpleGraph.threeColorGraph`,
  `SimpleGraph.threeColorGraph_def`, `SimpleGraph.threeColorGraph_adj`,
  `SimpleGraph.ncard_edgeSet_atLeastTwoColorGraph`, `SimpleGraph.ncard_edgeSet_threeColorGraph`,
  `SimpleGraph.not_atLeastTwoColorGraph_adj_of_threeColorGraph_adj`,
  `SimpleGraph.eq_of_threeColorGraph_adj`, `SimpleGraph.degree_threeColorGraph_le_one`,
  `SimpleGraph.pairwise_disjoint_edgeSet_threeColorGraph`,
  `SimpleGraph.isMatching_supportSubgraph_threeColorGraph`,
  `SimpleGraph.two_mul_ncard_edgeSet_threeColorGraph_le`,
  `SimpleGraph.ncard_edgeSet_threeColorGraph_le_div_two`,
  `SimpleGraph.two_mul_ncard_coloredEdgesOfMult_three_le`
- `SimpleGraph.rainbowTrianglePoly`, `SimpleGraph.rainbowTrianglePoly_def`,
  `SimpleGraph.rainbowTrianglePoly_eq`, `SimpleGraph.continuous_rainbowTrianglePoly`,
  `SimpleGraph.rainbowTrianglePoly_nonneg`, `SimpleGraph.rainbowTriangleGamma`,
  `SimpleGraph.rainbowTriangleGamma_def`, `SimpleGraph.rainbowTrianglePoly_le_rainbowTriangleGamma`,
  `SimpleGraph.le_rainbowTriangleGamma_iff`, `SimpleGraph.rainbowTriangleGamma_le_iff`,
  `SimpleGraph.rainbowTriangleMaximizer`, `SimpleGraph.rainbowTriangleMaximizer_mem_Icc`,
  `SimpleGraph.rainbowTriangleMaximizer_mem_Ioo`,
  `SimpleGraph.rainbowTrianglePoly_rainbowTriangleMaximizer`,
  `SimpleGraph.isMaxOn_rainbowTrianglePoly`, `SimpleGraph.eq_rainbowTriangleMaximizer_of_isMaxOn`,
  `SimpleGraph.inv_52_lt_rainbowTriangleGamma`, `SimpleGraph.rainbowTriangleGamma_lt_inv_51`,
  `SimpleGraph.rainbowTrianglePoly_729_lt_inv_52`
- `SimpleGraph.RainbowTriangleProductConjecture`,
  `SimpleGraph.rainbowTriangleProductConjecture_def`,
  `SimpleGraph.rainbowTriangleProductConjecture_iff_eventually`,
  `SimpleGraph.RainbowTriangleProductConjecture.exists_isLittleO_univ`,
  `SimpleGraph.RainbowTriangleProductConjecture.eventually_le_univ`

## References

- P. Keevash, M. Saks, B. Sudakov, and J. Verstraëte, *Multicolour Turán problems*, Adv. in Appl.
  Math. **33** (2004), 238–262.
- R. Aharoni, M. DeVos, S. González Hermosillo de la Maza, A. Montejano, and R. Šámal, *A rainbow
  version of Mantel's Theorem*, Adv. Comb. (2020), Paper No. 2.
- P. Frankl, *Graphs without rainbow triangles*, arXiv:2203.07768 (2022).
- P. Frankl, E. Győri, Z. He, Z. Lv, N. Salia, C. Tompkins, K. Varga, and X. Zhu, *Some remarks
  on graphs without rainbow triangles*, arXiv:2204.07567 (2022).
-/

public section

namespace SimpleGraph

/-! ### 1. General Rainbow Copies and Cliques -/

section RainbowCopy

/-- On a finite vertex type `V`, `G.edgeSet.ncard` agrees with `G.edgeFinset.card`. -/
@[simp, grind =]
theorem ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- A family of graphs `G : ι → SimpleGraph V` on a common vertex set `V` contains a **rainbow
copy** of a pattern graph `H : SimpleGraph W` if there exist an injective vertex embedding
`f : W ↪ V` and an injective edge-color assignment `c : H.edgeSet → ι` such that every edge `e` of
`H` maps under `f` to an edge of `G (c e)`. -/
def HasRainbowCopy {W V ι : Type*} (H : SimpleGraph W) (G : ι → SimpleGraph V) : Prop :=
  ∃ (f : W ↪ V) (c : H.edgeSet → ι),
    Function.Injective c ∧ ∀ e : H.edgeSet, Sym2.map f e.1 ∈ (G (c e)).edgeSet

/-- Definitional unfolding of `SimpleGraph.HasRainbowCopy`. -/
theorem hasRainbowCopy_def {W V ι : Type*} (H : SimpleGraph W) (G : ι → SimpleGraph V) :
    HasRainbowCopy H G =
      (∃ (f : W ↪ V) (c : H.edgeSet → ι),
        Function.Injective c ∧ ∀ e : H.edgeSet, Sym2.map f e.1 ∈ (G (c e)).edgeSet) := by
  rfl

/-- Logical equivalence unfolding `SimpleGraph.HasRainbowCopy`. -/
theorem hasRainbowCopy_iff {W V ι : Type*} {H : SimpleGraph W} {G : ι → SimpleGraph V} :
    HasRainbowCopy H G ↔
      ∃ (f : W ↪ V) (c : H.edgeSet → ι),
        Function.Injective c ∧ ∀ e : H.edgeSet, Sym2.map f e.1 ∈ (G (c e)).edgeSet := by
  rfl

/-- An edgeless graph `⊥ : SimpleGraph W` has a rainbow copy in `G` if and only if `W` embeds
injectively into `V`. -/
@[simp, grind =]
theorem hasRainbowCopy_bot {W V ι : Type*} (G : ι → SimpleGraph V) :
    HasRainbowCopy (⊥ : SimpleGraph W) G ↔ Nonempty (W ↪ V) := by
  refine ⟨fun ⟨f, _, _, _⟩ ↦ ⟨f⟩, fun ⟨f⟩ ↦ ⟨f, ?_, ?_, ?_⟩⟩ <;> rintro ⟨e, he⟩ <;> simp at he

/-- Monotonicity of `HasRainbowCopy` under enlarging each host graph in the family. -/
theorem HasRainbowCopy.mono {W V ι : Type*} {H : SimpleGraph W} {G G' : ι → SimpleGraph V}
    (h : HasRainbowCopy H G) (hle : ∀ i, G i ≤ G' i) : HasRainbowCopy H G' := by
  rcases h with ⟨f, c, hc, he⟩
  exact ⟨f, c, hc, fun e ↦ edgeSet_mono (hle (c e)) (he e)⟩

/-- Anti-monotonicity of `HasRainbowCopy` in the pattern graph: any subgraph `H' ≤ H` of a rainbow
copy is also a rainbow copy. -/
theorem HasRainbowCopy.of_le_left {W V ι : Type*} {H H' : SimpleGraph W}
    {G : ι → SimpleGraph V} (hle : H' ≤ H) (h : HasRainbowCopy H G) : HasRainbowCopy H' G := by
  rcases h with ⟨f, c, hc, he⟩
  let inc : H'.edgeSet → H.edgeSet := fun e ↦ ⟨e.1, edgeSet_mono hle e.2⟩
  have hinc : Function.Injective inc := fun _ _ h₁₂ ↦ Subtype.ext (Subtype.mk.inj h₁₂)
  exact ⟨f, c ∘ inc, hc.comp hinc, fun e ↦ he (inc e)⟩

private lemma hasRainbowCopy_of_iso_aux {W W' V V' ι ι' : Type*}
    {A : SimpleGraph W} {B : SimpleGraph W'} {F₁ : ι → SimpleGraph V} {F₂ : ι' → SimpleGraph V'}
    (φH : B ≃g A) (φV : V ≃ V') (φι : ι ≃ ι')
    (hF : ∀ i u v, (F₁ i).Adj u v ↔ (F₂ (φι i)).Adj (φV u) (φV v)) :
    HasRainbowCopy A F₁ → HasRainbowCopy B F₂ := by
  rintro ⟨f, c, hc, he⟩
  let edgeMap : B.edgeSet → A.edgeSet := fun e ↦
    ⟨Sym2.map φH e.1, by
      rcases e with ⟨e, heB⟩
      induction e using Sym2.ind with | _ x y => exact φH.map_rel_iff.mpr heB⟩
  have hedge : Function.Injective edgeMap := fun _ _ h₁₂ ↦
    Subtype.ext (Sym2.map.injective φH.injective (Subtype.mk.inj h₁₂))
  refine ⟨(φH.toEquiv.toEmbedding.trans f).trans φV.toEmbedding, φι ∘ c ∘ edgeMap,
    φι.injective.comp (hc.comp hedge), fun e ↦ ?_⟩
  have heA := he (edgeMap e)
  rcases e with ⟨e, heB⟩
  induction e using Sym2.ind with
  | _ x y =>
    simp only [edgeMap, Sym2.map_mk, mem_edgeSet, Function.comp_apply,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at heA ⊢
    exact (hF _ _ _).mp heA

/-- Combined invariance of `HasRainbowCopy` under a pattern graph isomorphism `eH : H ≃g H'`, a
host vertex equivalence `eV : V ≃ V'`, and an index equivalence `eι : ι ≃ ι'`. -/
theorem hasRainbowCopy_congr {W W' V V' ι ι' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {G : ι → SimpleGraph V} {G' : ι' → SimpleGraph V'}
    (eH : H ≃g H') (eV : V ≃ V') (eι : ι ≃ ι')
    (hG : ∀ i u v, (G i).Adj u v ↔ (G' (eι i)).Adj (eV u) (eV v)) :
    HasRainbowCopy H G ↔ HasRainbowCopy H' G' :=
  ⟨hasRainbowCopy_of_iso_aux eH.symm eV eι hG,
    hasRainbowCopy_of_iso_aux eH eV.symm eι.symm fun j u' v' ↦ by
      simpa using (hG (eι.symm j) (eV.symm u') (eV.symm v')).symm⟩

/-- Pattern isomorphism invariance of `HasRainbowCopy`. -/
theorem hasRainbowCopy_congr_left {W W' V ι : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {G : ι → SimpleGraph V} (e : H ≃g H') :
    HasRainbowCopy H G ↔ HasRainbowCopy H' G :=
  hasRainbowCopy_congr e (Equiv.refl V) (Equiv.refl ι) (fun _ _ _ ↦ Iff.rfl)

/-- Host vertex equivalence invariance of `HasRainbowCopy` under `SimpleGraph.map`. -/
theorem hasRainbowCopy_map_iff {W V V' ι : Type*} {H : SimpleGraph W} {G : ι → SimpleGraph V}
    (e : V ≃ V') :
    HasRainbowCopy H (fun i ↦ (G i).map e.toEmbedding) ↔ HasRainbowCopy H G :=
  (hasRainbowCopy_congr Iso.refl e (Equiv.refl ι) fun i u v ↦
    (Iso.map e (G i)).map_rel_iff (a := u) (b := v) |>.symm).symm

/-- Host vertex equivalence invariance of `HasRainbowCopy` under `SimpleGraph.comap`. -/
theorem hasRainbowCopy_comap_iff {W V V' ι : Type*} {H : SimpleGraph W} {G : ι → SimpleGraph V'}
    (e : V ≃ V') :
    HasRainbowCopy H (fun i ↦ (G i).comap e) ↔ HasRainbowCopy H G :=
  hasRainbowCopy_congr Iso.refl e (Equiv.refl ι) (fun _ _ _ ↦ Iff.rfl)

/-- Index equivalence invariance of `HasRainbowCopy`. -/
theorem hasRainbowCopy_reindex_iff {W V ι ι' : Type*} {H : SimpleGraph W} {G : ι' → SimpleGraph V}
    (e : ι ≃ ι') :
    HasRainbowCopy H (fun i ↦ G (e i)) ↔ HasRainbowCopy H G :=
  hasRainbowCopy_congr Iso.refl (Equiv.refl V) e (fun _ _ _ ↦ Iff.rfl)

/-- A family of graphs `G : ι → SimpleGraph V` is **`H`-rainbow-free** if it contains no rainbow
copy of `H`. -/
def RainbowFree {W V ι : Type*} (H : SimpleGraph W) (G : ι → SimpleGraph V) : Prop :=
  ¬ HasRainbowCopy H G

/-- Definitional unfolding of `SimpleGraph.RainbowFree`. -/
theorem rainbowFree_def {W V ι : Type*} (H : SimpleGraph W) (G : ι → SimpleGraph V) :
    RainbowFree H G = ¬ HasRainbowCopy H G := by
  rfl

@[simp, grind =]
theorem rainbowFree_iff_not_hasRainbowCopy {W V ι : Type*} {H : SimpleGraph W}
    {G : ι → SimpleGraph V} :
    RainbowFree H G ↔ ¬ HasRainbowCopy H G := by
  rfl

/-- Subgraph anti-monotonicity of `RainbowFree`: if `G'` is `H`-rainbow-free and `G i ≤ G' i` for
every `i`, then `G` is `H`-rainbow-free. -/
theorem RainbowFree.mono {W V ι : Type*} {H : SimpleGraph W} {G G' : ι → SimpleGraph V}
    (h : RainbowFree H G') (hle : ∀ i, G i ≤ G' i) : RainbowFree H G :=
  fun hcopy ↦ h (hcopy.mono hle)

/-- Monotonicity of `RainbowFree` under enlarging the forbidden pattern graph `H ≤ H'`. -/
theorem RainbowFree.of_le_left {W V ι : Type*} {H H' : SimpleGraph W} {G : ι → SimpleGraph V}
    (hle : H ≤ H') (h : RainbowFree H G) : RainbowFree H' G :=
  fun hcopy ↦ h (hcopy.of_le_left hle)

/-- Combined isomorphism and equivalence invariance of `RainbowFree`. -/
theorem rainbowFree_congr {W W' V V' ι ι' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {G : ι → SimpleGraph V} {G' : ι' → SimpleGraph V'}
    (eH : H ≃g H') (eV : V ≃ V') (eι : ι ≃ ι')
    (hG : ∀ i u v, (G i).Adj u v ↔ (G' (eι i)).Adj (eV u) (eV v)) :
    RainbowFree H G ↔ RainbowFree H' G' :=
  not_congr (hasRainbowCopy_congr eH eV eι hG)

/-- A family of graphs `G : ι → SimpleGraph V` is **rainbow-`r`-clique-free** if it contains no
rainbow copy of the complete graph `K_r` (`⊤ : SimpleGraph (Fin r)`). -/
def RainbowCliqueFree {V ι : Type*} (r : ℕ) (G : ι → SimpleGraph V) : Prop :=
  RainbowFree (⊤ : SimpleGraph (Fin r)) G

/-- Definitional unfolding of `SimpleGraph.RainbowCliqueFree`. -/
theorem rainbowCliqueFree_def {V ι : Type*} (r : ℕ) (G : ι → SimpleGraph V) :
    RainbowCliqueFree r G = RainbowFree (⊤ : SimpleGraph (Fin r)) G := by
  rfl

@[simp, grind =]
theorem rainbowCliqueFree_iff {V ι : Type*} {r : ℕ} {G : ι → SimpleGraph V} :
    RainbowCliqueFree r G ↔ ¬ HasRainbowCopy (⊤ : SimpleGraph (Fin r)) G := by
  rfl

/-- Subgraph anti-monotonicity of `RainbowCliqueFree`. -/
theorem RainbowCliqueFree.mono {V ι : Type*} {r : ℕ} {G G' : ι → SimpleGraph V}
    (h : RainbowCliqueFree r G') (hle : ∀ i, G i ≤ G' i) : RainbowCliqueFree r G :=
  RainbowFree.mono h hle

/-- Monotonicity of `RainbowCliqueFree` in the clique order `r ≤ s`. -/
theorem RainbowCliqueFree.mono_nat {V ι : Type*} {r s : ℕ} {G : ι → SimpleGraph V}
    (hrs : r ≤ s) (h : RainbowCliqueFree r G) : RainbowCliqueFree s G := by
  rintro ⟨f, c, hc, he⟩
  apply h
  let castEmb : Fin r ↪ Fin s := Fin.castLEEmb hrs
  let edgeCast : (⊤ : SimpleGraph (Fin r)).edgeSet → (⊤ : SimpleGraph (Fin s)).edgeSet := fun e ↦
    ⟨Sym2.map castEmb e.1, by
      rcases e with ⟨e, he_top⟩
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.map_mk, mem_edgeSet, top_adj, ne_eq, castEmb.injective.eq_iff] at he_top ⊢
        exact he_top⟩
  have hedge : Function.Injective edgeCast := fun _ _ h₁₂ ↦
    Subtype.ext (Sym2.map.injective castEmb.injective (Subtype.mk.inj h₁₂))
  refine ⟨castEmb.trans f, c ∘ edgeCast, hc.comp hedge, fun e ↦ ?_⟩
  rcases e with ⟨e, he_top⟩
  induction e using Sym2.ind with
  | _ x y => simpa [edgeCast] using he (edgeCast ⟨s(x, y), he_top⟩)

/-- Index equivalence invariance of `RainbowCliqueFree`. -/
theorem rainbowCliqueFree_reindex_iff {V ι ι' : Type*} {r : ℕ} {G : ι' → SimpleGraph V}
    (e : ι ≃ ι') :
    RainbowCliqueFree r (fun i ↦ G (e i)) ↔ RainbowCliqueFree r G := by
  rw [rainbowCliqueFree_iff, rainbowCliqueFree_iff, hasRainbowCopy_reindex_iff]

/-- Host vertex equivalence invariance of `RainbowCliqueFree` under `SimpleGraph.map`. -/
theorem rainbowCliqueFree_map_iff {V V' ι : Type*} {r : ℕ} {G : ι → SimpleGraph V}
    (e : V ≃ V') :
    RainbowCliqueFree r (fun i ↦ (G i).map e.toEmbedding) ↔ RainbowCliqueFree r G := by
  rw [rainbowCliqueFree_iff, rainbowCliqueFree_iff, hasRainbowCopy_map_iff]

/-- **Pigeonhole bound for rainbow cliques.** If a finite index type `ι` has strictly fewer than
`r.choose 2` colors (`Nat.card ι < r.choose 2`), then every `ι`-indexed graph family `G` is
automatically `RainbowCliqueFree r G`. -/
theorem rainbowCliqueFree_of_natCard_lt_choose {V ι : Type*} [Finite ι] {r : ℕ}
    {G : ι → SimpleGraph V} (hcard : Nat.card ι < r.choose 2) : RainbowCliqueFree r G := by
  rintro ⟨_, c, hc, -⟩
  have hle : Nat.card (⊤ : SimpleGraph (Fin r)).edgeSet ≤ Nat.card ι :=
    Nat.card_le_card_of_injective c hc
  rw [Nat.card_coe_set_eq, (⊤ : SimpleGraph (Fin r)).ncard_edgeSet_eq_card_edgeFinset,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hle
  omega

/-- `Fintype` pigeonhole bound for rainbow cliques: if `Fintype.card ι < r.choose 2`, then every
`ι`-indexed family `G` satisfies `RainbowCliqueFree r G`. -/
theorem rainbowCliqueFree_of_card_lt_choose {V ι : Type*} [Fintype ι] {r : ℕ}
    {G : ι → SimpleGraph V} (hcard : Fintype.card ι < r.choose 2) : RainbowCliqueFree r G :=
  rainbowCliqueFree_of_natCard_lt_choose (by simpa [Nat.card_eq_fintype_card] using hcard)

/-- **Dominated-family bound for rainbow cliques.** If every graph `G i` is contained in a single
`r`-clique-free graph `H₀`, then the family `G` is `RainbowCliqueFree r G`. -/
theorem rainbowCliqueFree_of_cliqueFree {V ι : Type*} {r : ℕ} {G : ι → SimpleGraph V}
    {H₀ : SimpleGraph V} (hH₀ : H₀.CliqueFree r) (hG : ∀ i, G i ≤ H₀) :
    RainbowCliqueFree r G := by
  classical
  rintro ⟨f, c, -, he⟩
  refine hH₀ (Finset.univ.map f) ⟨?_, by simp⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨a, -, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, -, rfl⟩
  have hab : a ≠ b := fun h ↦ hxy (congrArg f h)
  let e : (⊤ : SimpleGraph (Fin r)).edgeSet := ⟨s(a, b), by simp [hab]⟩
  simpa [e] using edgeSet_mono (hG (c e)) (he e)

/-- Any constant family repeating an `r`-clique-free graph `H₀` is `RainbowCliqueFree r`. -/
theorem rainbowCliqueFree_const_of_cliqueFree {V ι : Type*} {r : ℕ} {H₀ : SimpleGraph V}
    (hH₀ : H₀.CliqueFree r) : RainbowCliqueFree r (fun _ : ι ↦ H₀) :=
  rainbowCliqueFree_of_cliqueFree hH₀ (fun _ ↦ le_rfl)

/-- For every `r > 0`, any constant family of copies of the Turán graph `turanGraph n r` is
rainbow-`(r + 1)`-clique-free. -/
theorem rainbowCliqueFree_turanGraph {ι : Type*} (n : ℕ) {r : ℕ} (hr : 0 < r) :
    RainbowCliqueFree (r + 1) (fun _ : ι ↦ turanGraph n r) :=
  rainbowCliqueFree_const_of_cliqueFree (turanGraph_cliqueFree hr)

end RainbowCopy

/-! ### 2. Three-Graph Rainbow Triangles -/

section RainbowTriangle

/-- Mapping a graph along an injective vertex embedding preserves `edgeSet.ncard`. -/
@[simp, grind =]
theorem ncard_edgeSet_map {V W : Type*} (G : SimpleGraph V) (f : V ↪ W) :
    (G.map f).edgeSet.ncard = G.edgeSet.ncard := by
  symm
  refine Set.ncard_congr (fun x _ ↦ Sym2.map f x) (fun x hx ↦ ?_)
    (fun _ _ _ _ hxy ↦ Sym2.map.injective f.injective hxy) (fun y hy ↦ ?_)
  · induction x using Sym2.ind with
    | _ u v => exact ⟨f.injective.ne (G.ne_of_adj hx), u, v, hx, rfl, rfl⟩
  · induction y using Sym2.ind with
    | _ u' v' =>
      rcases hy with ⟨_, u, v, huv, rfl, rfl⟩
      exact ⟨s(u, v), huv, rfl⟩

/-- Three graphs `G₁, G₂, G₃` on a common vertex set `V` are **rainbow-triangle-free** if there are
no vertices `u, v, w : V` with `G₁.Adj u v`, `G₂.Adj v w`, and `G₃.Adj u w`. -/
def RainbowTriangleFree {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) : Prop :=
  ∀ ⦃u v w : V⦄, G₁.Adj u v → G₂.Adj v w → ¬ G₃.Adj u w

/-- Definitional unfolding of `SimpleGraph.RainbowTriangleFree`. -/
theorem rainbowTriangleFree_def {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) :
    RainbowTriangleFree G₁ G₂ G₃ = (∀ ⦃u v w : V⦄, G₁.Adj u v → G₂.Adj v w → ¬ G₃.Adj u w) := by
  rfl

@[simp, grind =]
theorem rainbowTriangleFree_iff {V : Type*} {G₁ G₂ G₃ : SimpleGraph V} :
    RainbowTriangleFree G₁ G₂ G₃ ↔ ¬ ∃ u v w : V, G₁.Adj u v ∧ G₂.Adj v w ∧ G₃.Adj u w :=
  ⟨fun h ⟨_, _, _, h₁, h₂, h₃⟩ ↦ h h₁ h₂ h₃, fun h _ _ _ h₁ h₂ h₃ ↦ h ⟨_, _, _, h₁, h₂, h₃⟩⟩

private lemma mem_edgeSet_top_fin_three_iff (e : Sym2 (Fin 3)) :
    e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(0, 2) := by
  induction e using Sym2.ind with | _ x y => fin_cases x <;> fin_cases y <;> decide

/-- A three-graph family `![G₁, G₂, G₃]` contains a rainbow `K₃` if and only if there exist
vertices `u, v, w : V` with `G₁.Adj u v`, `G₂.Adj v w`, and `G₃.Adj u w`. -/
@[simp, grind =]
theorem hasRainbowCopy_top_three_iff {V : Type*} {G₁ G₂ G₃ : SimpleGraph V} :
    HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) ![G₁, G₂, G₃] ↔
      ∃ u v w : V, G₁.Adj u v ∧ G₂.Adj v w ∧ G₃.Adj u w := by
  constructor
  · rintro ⟨f, c, hc, he⟩
    let e₀₁ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
    let e₁₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
    let e₀₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩
    have h01_12 : c e₀₁ ≠ c e₁₂ := fun h ↦ by have heq := hc h; revert heq; decide
    have h12_02 : c e₁₂ ≠ c e₀₂ := fun h ↦ by have heq := hc h; revert heq; decide
    have h01_02 : c e₀₁ ≠ c e₀₂ := fun h ↦ by have heq := hc h; revert heq; decide
    have he₀₁ : (![G₁, G₂, G₃] (c e₀₁)).Adj (f 0) (f 1) := by simpa [e₀₁] using he e₀₁
    have he₁₂ : (![G₁, G₂, G₃] (c e₁₂)).Adj (f 1) (f 2) := by simpa [e₁₂] using he e₁₂
    have he₀₂ : (![G₁, G₂, G₃] (c e₀₂)).Adj (f 0) (f 2) := by simpa [e₀₂] using he e₀₂
    generalize c e₀₁ = a, c e₁₂ = b, c e₀₂ = d at h01_12 h12_02 h01_02 he₀₁ he₁₂ he₀₂
    fin_cases a <;> fin_cases b <;> fin_cases d
    all_goals try contradiction
    · exact ⟨f 0, f 1, f 2, he₀₁, he₁₂, he₀₂⟩
    · exact ⟨f 1, f 0, f 2, he₀₁.symm, he₀₂, he₁₂⟩
    · exact ⟨f 2, f 1, f 0, he₁₂.symm, he₀₁.symm, he₀₂.symm⟩
    · exact ⟨f 2, f 0, f 1, he₀₂.symm, he₀₁, he₁₂.symm⟩
    · exact ⟨f 1, f 2, f 0, he₁₂, he₀₂.symm, he₀₁.symm⟩
    · exact ⟨f 0, f 2, f 1, he₀₂, he₁₂.symm, he₀₁⟩
  · rintro ⟨u, v, w, huv, hvw, huw⟩
    have hne_uv : u ≠ v := G₁.ne_of_adj huv
    have hne_vw : v ≠ w := G₂.ne_of_adj hvw
    have hne_uw : u ≠ w := G₃.ne_of_adj huw
    let f : Fin 3 ↪ V :=
      ⟨![u, v, w], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [hne_uv.symm, hne_vw.symm, hne_uw.symm]⟩
    let c₀ : Sym2 (Fin 3) → Fin 3 := fun e ↦
      if e = s(0, 1) then 0 else if e = s(1, 2) then 1 else 2
    have hc : Function.Injective (fun e : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦ c₀ e.1) := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hceq
      apply Subtype.ext
      rcases (mem_edgeSet_top_fin_three_iff e₁).mp he₁ with rfl | rfl | rfl <;>
        rcases (mem_edgeSet_top_fin_three_iff e₂).mp he₂ with rfl | rfl | rfl
      all_goals dsimp only at hceq; try rfl
      all_goals exfalso; revert hceq; decide
    refine ⟨f, fun e ↦ c₀ e.1, hc, ?_⟩
    rintro ⟨e, he⟩
    rcases (mem_edgeSet_top_fin_three_iff e).mp he with rfl | rfl | rfl
    · have hc0 : c₀ s(0, 1) = 0 := by decide
      dsimp only
      rw [hc0]
      exact huv
    · have hc1 : c₀ s(1, 2) = 1 := by decide
      dsimp only
      rw [hc1]
      exact hvw
    · have hc2 : c₀ s(0, 2) = 2 := by decide
      dsimp only
      rw [hc2]
      exact huw

/-- Exact equivalence between `RainbowCliqueFree 3 ![G₁, G₂, G₃]` and
`RainbowTriangleFree G₁ G₂ G₃`. -/
@[grind =]
theorem rainbowCliqueFree_three_iff {V : Type*} {G₁ G₂ G₃ : SimpleGraph V} :
    RainbowCliqueFree 3 ![G₁, G₂, G₃] ↔ RainbowTriangleFree G₁ G₂ G₃ := by
  simp

/-- Transposition symmetry of `RainbowTriangleFree` swapping the first two graphs. -/
theorem RainbowTriangleFree.swap₁₂ {V : Type*} {G₁ G₂ G₃ : SimpleGraph V}
    (h : RainbowTriangleFree G₁ G₂ G₃) : RainbowTriangleFree G₂ G₁ G₃ :=
  fun _ _ _ h₂ h₁ h₃ ↦ h h₁.symm h₂.symm h₃.symm

/-- Transposition symmetry of `RainbowTriangleFree` swapping the last two graphs. -/
theorem RainbowTriangleFree.swap₂₃ {V : Type*} {G₁ G₂ G₃ : SimpleGraph V}
    (h : RainbowTriangleFree G₁ G₂ G₃) : RainbowTriangleFree G₁ G₃ G₂ :=
  fun _ _ _ h₁ h₃ h₂ ↦ h h₁.symm h₂ h₃

/-- Transposition symmetry of `RainbowTriangleFree` swapping the first and third graphs. -/
theorem RainbowTriangleFree.swap₁₃ {V : Type*} {G₁ G₂ G₃ : SimpleGraph V}
    (h : RainbowTriangleFree G₁ G₂ G₃) : RainbowTriangleFree G₃ G₂ G₁ :=
  fun _ _ _ h₃ h₂ h₁ ↦ h h₁ h₂.symm h₃

/-- Cyclic 3-cycle symmetry of `RainbowTriangleFree`. -/
theorem RainbowTriangleFree.rotate {V : Type*} {G₁ G₂ G₃ : SimpleGraph V}
    (h : RainbowTriangleFree G₁ G₂ G₃) : RainbowTriangleFree G₂ G₃ G₁ :=
  h.swap₁₂.swap₂₃

/-- Full `S₃` permutation invariance of `RainbowTriangleFree`. -/
theorem RainbowTriangleFree.symm_perm {V : Type*} (G : Fin 3 → SimpleGraph V)
    (σ : Equiv.Perm (Fin 3)) :
    RainbowTriangleFree (G (σ 0)) (G (σ 1)) (G (σ 2)) ↔ RainbowTriangleFree (G 0) (G 1) (G 2) := by
  have hvec : ∀ F : Fin 3 → SimpleGraph V, ![F 0, F 1, F 2] = F := fun F ↦ by
    ext i; fin_cases i <;> rfl
  rw [← rainbowCliqueFree_three_iff, ← rainbowCliqueFree_three_iff,
    hvec (fun i ↦ G (σ i)), hvec G, rainbowCliqueFree_reindex_iff σ]

/-- Subgraph anti-monotonicity of `RainbowTriangleFree` across all three graphs. -/
theorem RainbowTriangleFree.mono {V : Type*} {G₁ G₂ G₃ G₁' G₂' G₃' : SimpleGraph V}
    (h : RainbowTriangleFree G₁' G₂' G₃') (h₁ : G₁ ≤ G₁') (h₂ : G₂ ≤ G₂') (h₃ : G₃ ≤ G₃') :
    RainbowTriangleFree G₁ G₂ G₃ :=
  fun _ _ _ ha₁ ha₂ ha₃ ↦ h (h₁ ha₁) (h₂ ha₂) (h₃ ha₃)

/-- Invariance of `RainbowTriangleFree` under a shared vertex equivalence via `SimpleGraph.map`. -/
theorem rainbowTriangleFree_map_iff {V W : Type*} {G₁ G₂ G₃ : SimpleGraph V} (e : V ≃ W) :
    RainbowTriangleFree (G₁.map e.toEmbedding) (G₂.map e.toEmbedding) (G₃.map e.toEmbedding) ↔
      RainbowTriangleFree G₁ G₂ G₃ := by
  have hmap : ![G₁.map e.toEmbedding, G₂.map e.toEmbedding, G₃.map e.toEmbedding] =
      fun i ↦ (![G₁, G₂, G₃] i).map e.toEmbedding := by ext i; fin_cases i <;> rfl
  rw [← rainbowCliqueFree_three_iff, ← rainbowCliqueFree_three_iff, hmap,
    rainbowCliqueFree_map_iff e]

/-- Invariance of `RainbowTriangleFree` under a shared vertex equivalence via
`SimpleGraph.comap`. -/
theorem rainbowTriangleFree_comap_iff {V W : Type*} {G₁ G₂ G₃ : SimpleGraph W} (e : V ≃ W) :
    RainbowTriangleFree (G₁.comap e) (G₂.comap e) (G₃.comap e) ↔
      RainbowTriangleFree G₁ G₂ G₃ := by
  refine ⟨fun h u v w h₁ h₂ h₃ ↦ ?_, fun h _ _ _ h₁ h₂ h₃ ↦ h h₁ h₂ h₃⟩
  exact h (u := e.symm u) (v := e.symm v) (w := e.symm w)
    (by simpa [comap_adj] using h₁) (by simpa [comap_adj] using h₂) (by simpa [comap_adj] using h₃)

/-- General vertex-bijection invariance of `RainbowTriangleFree` across two vertex types. -/
theorem rainbowTriangleFree_congr {V W : Type*} {G₁ G₂ G₃ : SimpleGraph V}
    {H₁ H₂ H₃ : SimpleGraph W} (e : V ≃ W)
    (h₁ : ∀ u v, G₁.Adj u v ↔ H₁.Adj (e u) (e v))
    (h₂ : ∀ u v, G₂.Adj u v ↔ H₂.Adj (e u) (e v))
    (h₃ : ∀ u v, G₃.Adj u v ↔ H₃.Adj (e u) (e v)) :
    RainbowTriangleFree G₁ G₂ G₃ ↔ RainbowTriangleFree H₁ H₂ H₃ := by
  have he₁ : G₁ = H₁.comap e := by ext u v; exact h₁ u v
  have he₂ : G₂ = H₂.comap e := by ext u v; exact h₂ u v
  have he₃ : G₃ = H₃.comap e := by ext u v; exact h₃ u v
  rw [he₁, he₂, he₃, rainbowTriangleFree_comap_iff]

/-- **Mantel three-copy attainment.** Three identical copies of the bipartite Turán graph
`turanGraph n 2` on `n` vertices contain no rainbow triangle. -/
theorem rainbowTriangleFree_turanGraph_two (n : ℕ) :
    RainbowTriangleFree (turanGraph n 2) (turanGraph n 2) (turanGraph n 2) := by
  intro _ _ _ huv hvw huw
  rw [turanGraph_adj] at huv hvw huw
  omega

/-- Exact edge count of the bipartite Mantel–Turán graph `turanGraph n 2`:
`(turanGraph n 2).edgeSet.ncard = n ^ 2 / 4`. -/
theorem ncard_edgeSet_turanGraph_two (n : ℕ) :
    (turanGraph n 2).edgeSet.ncard = n ^ 2 / 4 := by
  rw [(turanGraph n 2).ncard_edgeSet_eq_card_edgeFinset]
  exact turanNumber_two

/-- Three copies of `turanGraph n 2` achieve edge-count product `(n ^ 2 / 4) ^ 3`. -/
theorem ncard_edgeSet_turanGraph_two_pow_three (n : ℕ) :
    (turanGraph n 2).edgeSet.ncard ^ 3 = (n ^ 2 / 4) ^ 3 := by
  rw [ncard_edgeSet_turanGraph_two]

/-- Positive benchmark: two complete graphs and one empty graph never form a rainbow triangle. -/
theorem rainbowTriangleFree_top_top_bot (V : Type*) :
    RainbowTriangleFree (⊤ : SimpleGraph V) ⊤ ⊥ :=
  fun _ _ _ _ _ h₃ ↦ h₃

/-- Negative benchmark on `Fin 3`: three single-edge graphs on `{0, 1}`, `{1, 2}`, and `{0, 2}`
form a rainbow triangle. -/
theorem not_rainbowTriangleFree_edge_fin_three :
    ¬ RainbowTriangleFree (SimpleGraph.edge (0 : Fin 3) 1)
        (SimpleGraph.edge 1 2) (SimpleGraph.edge 0 2) := fun h ↦
  h ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)
    ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)
    ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)

end RainbowTriangle

/-! ### 3. Three-Graph Edge Multiplicity and the 3-Colored Matching Bound -/

section EdgeMultiplicity

/-- The color multiplicity of an unordered pair `e : Sym2 V` across three graphs `G₁, G₂, G₃`,
counting how many of `G₁.edgeSet`, `G₂.edgeSet`, `G₃.edgeSet` contain `e` (`0, 1, 2`, or `3`). -/
noncomputable def edgeColorCount {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) (e : Sym2 V) : ℕ :=
  G₁.edgeSet.indicator (fun _ ↦ 1) e + G₂.edgeSet.indicator (fun _ ↦ 1) e +
    G₃.edgeSet.indicator (fun _ ↦ 1) e

/-- Definitional unfolding of `SimpleGraph.edgeColorCount`. -/
theorem edgeColorCount_def {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) (e : Sym2 V) :
    edgeColorCount G₁ G₂ G₃ e =
      G₁.edgeSet.indicator (fun _ ↦ 1) e + G₂.edgeSet.indicator (fun _ ↦ 1) e +
        G₃.edgeSet.indicator (fun _ ↦ 1) e := by
  rfl

/-- Every unordered pair has color multiplicity at most `3` across three graphs. -/
theorem edgeColorCount_le_three {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) (e : Sym2 V) :
    edgeColorCount G₁ G₂ G₃ e ≤ 3 := by
  classical
  rw [edgeColorCount_def, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> omega

/-- Diagonal pairs `s(v, v)` have color multiplicity `0` in any three simple graphs. -/
@[simp, grind =]
theorem edgeColorCount_self_eq_zero {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) (v : V) :
    edgeColorCount G₁ G₂ G₃ s(v, v) = 0 := by
  simp [edgeColorCount_def]

/-- Indicator sum formula for `edgeColorCount G₁ G₂ G₃ s(u, v)` under decidable adjacency. -/
theorem edgeColorCount_mk_ite {V : Type*} (G₁ G₂ G₃ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj] (u v : V) :
    edgeColorCount G₁ G₂ G₃ s(u, v) =
      (if G₁.Adj u v then 1 else 0) + (if G₂.Adj u v then 1 else 0) +
        (if G₃.Adj u v then 1 else 0) := by
  classical
  rw [edgeColorCount_def, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
  simp only [mem_edgeSet]

@[simp, grind =]
theorem edgeColorCount_mk_eq_zero_iff {V : Type*} {G₁ G₂ G₃ : SimpleGraph V} {u v : V} :
    edgeColorCount G₁ G₂ G₃ s(u, v) = 0 ↔ ¬ G₁.Adj u v ∧ ¬ G₂.Adj u v ∧ ¬ G₃.Adj u v := by
  classical
  rw [edgeColorCount_mk_ite]
  split_ifs <;> simp_all

@[simp, grind =]
theorem one_le_edgeColorCount_mk_iff {V : Type*} {G₁ G₂ G₃ : SimpleGraph V} {u v : V} :
    1 ≤ edgeColorCount G₁ G₂ G₃ s(u, v) ↔ G₁.Adj u v ∨ G₂.Adj u v ∨ G₃.Adj u v := by
  classical
  rw [edgeColorCount_mk_ite]
  split_ifs <;> simp_all

@[simp, grind =]
theorem two_le_edgeColorCount_mk_iff {V : Type*} {G₁ G₂ G₃ : SimpleGraph V} {u v : V} :
    2 ≤ edgeColorCount G₁ G₂ G₃ s(u, v) ↔
      (G₁.Adj u v ∧ G₂.Adj u v) ∨ (G₁.Adj u v ∧ G₃.Adj u v) ∨ (G₂.Adj u v ∧ G₃.Adj u v) := by
  classical
  rw [edgeColorCount_mk_ite]
  split_ifs <;> simp_all

@[simp, grind =]
theorem edgeColorCount_mk_eq_three_iff {V : Type*} {G₁ G₂ G₃ : SimpleGraph V} {u v : V} :
    edgeColorCount G₁ G₂ G₃ s(u, v) = 3 ↔ G₁.Adj u v ∧ G₂.Adj u v ∧ G₃.Adj u v := by
  classical
  rw [edgeColorCount_mk_ite]
  split_ifs <;> simp_all

/-- The set of non-diagonal vertex pairs of exact color multiplicity `t` across `G₁, G₂, G₃`. -/
def coloredEdgesOfMult {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) (t : ℕ) : Set (Sym2 V) :=
  {e | ¬ e.IsDiag ∧ edgeColorCount G₁ G₂ G₃ e = t}

/-- Definitional unfolding of `SimpleGraph.coloredEdgesOfMult`. -/
theorem coloredEdgesOfMult_def {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) (t : ℕ) :
    coloredEdgesOfMult G₁ G₂ G₃ t = {e | ¬ e.IsDiag ∧ edgeColorCount G₁ G₂ G₃ e = t} := by
  rfl

@[simp, grind =]
theorem mem_coloredEdgesOfMult {V : Type*} {G₁ G₂ G₃ : SimpleGraph V} {t : ℕ} {e : Sym2 V} :
    e ∈ coloredEdgesOfMult G₁ G₂ G₃ t ↔ ¬ e.IsDiag ∧ edgeColorCount G₁ G₂ G₃ e = t := by
  rfl

private lemma ncard_coloredEdgesOfMult_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ G₃ : SimpleGraph V) (t : ℕ)
    [DecidablePred fun e : Sym2 V ↦ edgeColorCount G₁ G₂ G₃ e = t] :
    (coloredEdgesOfMult G₁ G₂ G₃ t).ncard =
      ((⊤ : SimpleGraph V).edgeFinset.filter fun e ↦ edgeColorCount G₁ G₂ G₃ e = t).card := by
  have hset : coloredEdgesOfMult G₁ G₂ G₃ t =
      (((⊤ : SimpleGraph V).edgeFinset.filter fun e ↦ edgeColorCount G₁ G₂ G₃ e = t) :
        Set (Sym2 V)) := by
    ext e
    simp [coloredEdgesOfMult]
  rw [hset, Set.ncard_coe_finset]

/-- **Pair-multiplicity partition identity.** On a finite vertex set `V`, the four multiplicity
classes `t = 0, 1, 2, 3` partition all `(Fintype.card V).choose 2` unordered pairs of distinct
vertices. -/
theorem sum_ncard_coloredEdgesOfMult {V : Type*} [Fintype V] (G₁ G₂ G₃ : SimpleGraph V) :
    (coloredEdgesOfMult G₁ G₂ G₃ 0).ncard + (coloredEdgesOfMult G₁ G₂ G₃ 1).ncard +
      (coloredEdgesOfMult G₁ G₂ G₃ 2).ncard + (coloredEdgesOfMult G₁ G₂ G₃ 3).ncard =
      (Fintype.card V).choose 2 := by
  classical
  have hmaps : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      edgeColorCount G₁ G₂ G₃ e ∈ ({0, 1, 2, 3} : Finset ℕ) := by
    intro e _
    have hle := edgeColorCount_le_three G₁ G₂ G₃ e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [card_edgeFinset_top_eq_card_choose_two] at hfib
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton] at hfib
  simp only [ncard_coloredEdgesOfMult_eq_card_filter]
  omega

/-- **Double-counting identity for edge multiplicities.** On a finite vertex set `V`, the sum of
edge counts across `G₁, G₂, G₃` equals `|E₁| + 2 |E₂| + 3 |E₃|` where `E_t` is the set of
`t`-colored pairs. -/
theorem sum_ncard_edgeSet_eq_coloredEdgesOfMult {V : Type*} [Finite V]
    (G₁ G₂ G₃ : SimpleGraph V) :
    G₁.edgeSet.ncard + G₂.edgeSet.ncard + G₃.edgeSet.ncard =
      (coloredEdgesOfMult G₁ G₂ G₃ 1).ncard + 2 * (coloredEdgesOfMult G₁ G₂ G₃ 2).ncard +
        3 * (coloredEdgesOfMult G₁ G₂ G₃ 3).ncard := by
  classical
  cases nonempty_fintype V
  have hedge_sum : ∀ H : SimpleGraph V, H.edgeSet.ncard =
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, H.edgeSet.indicator (fun _ ↦ 1) e := by
    intro H
    rw [H.ncard_edgeSet_eq_card_edgeFinset]
    have hsub : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset.filter (· ∈ H.edgeSet) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeFinset, Finset.mem_filter, mem_edgeSet, top_adj, ne_eq]
        exact ⟨fun he ↦ ⟨H.ne_of_adj he, he⟩, fun h ↦ h.2⟩
    rw [hsub, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Set.indicator_apply]
  have htotal : G₁.edgeSet.ncard + G₂.edgeSet.ncard + G₃.edgeSet.ncard =
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, edgeColorCount G₁ G₂ G₃ e := by
    rw [hedge_sum G₁, hedge_sum G₂, hedge_sum G₃, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    rfl
  have hmaps : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      edgeColorCount G₁ G₂ G₃ e ∈ ({0, 1, 2, 3} : Finset ℕ) := by
    intro e _
    have hle := edgeColorCount_le_three G₁ G₂ G₃ e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [htotal, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ t : ℕ,
      (∑ e ∈ (⊤ : SimpleGraph V).edgeFinset with edgeColorCount G₁ G₂ G₃ e = t,
        edgeColorCount G₁ G₂ G₃ e) = t * (coloredEdgesOfMult G₁ G₂ G₃ t).ncard := by
    intro t
    rw [ncard_coloredEdgesOfMult_eq_card_filter, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.mp he).2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, hterm]
  omega

/-- When every distinct pair of vertices belongs to at least one of `G₁, G₂, G₃`
(`G₁ ⊔ G₂ ⊔ G₃ = ⊤`), there are zero `0`-colored non-diagonal pairs. -/
theorem ncard_coloredEdgesOfMult_zero_eq_zero_of_sup_eq_top {V : Type*}
    {G₁ G₂ G₃ : SimpleGraph V} (hcov : G₁ ⊔ G₂ ⊔ G₃ = ⊤) :
    (coloredEdgesOfMult G₁ G₂ G₃ 0).ncard = 0 := by
  have hempty : coloredEdgesOfMult G₁ G₂ G₃ 0 = ∅ := by
    ext e
    simp only [mem_coloredEdgesOfMult, Set.mem_empty_iff_false, iff_false, not_and]
    intro hdiag hc
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hdiag
      have htop : (G₁ ⊔ G₂ ⊔ G₃).Adj u v := hcov.symm ▸ huv
      rw [edgeColorCount_mk_eq_zero_iff] at hc
      simp only [sup_adj] at htop
      tauto
  rw [hempty, Set.ncard_empty]

/-- Under complete edge coverage `G₁ ⊔ G₂ ⊔ G₃ = ⊤`, the sizes of the `1`-, `2`-, and `3`-colored
edge sets sum to `(Fintype.card V).choose 2`. -/
theorem sum_ncard_pos_coloredEdgesOfMult_of_sup_eq_top {V : Type*} [Fintype V]
    {G₁ G₂ G₃ : SimpleGraph V} (hcov : G₁ ⊔ G₂ ⊔ G₃ = ⊤) :
    (coloredEdgesOfMult G₁ G₂ G₃ 1).ncard + (coloredEdgesOfMult G₁ G₂ G₃ 2).ncard +
      (coloredEdgesOfMult G₁ G₂ G₃ 3).ncard = (Fintype.card V).choose 2 := by
  have hsum := sum_ncard_coloredEdgesOfMult G₁ G₂ G₃
  rw [ncard_coloredEdgesOfMult_zero_eq_zero_of_sup_eq_top hcov, zero_add] at hsum
  exact hsum

/-- The graph of edges belonging to at least two of `G₁, G₂, G₃`. -/
def atLeastTwoColorGraph {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) : SimpleGraph V :=
  (G₁ ⊓ G₂) ⊔ (G₁ ⊓ G₃) ⊔ (G₂ ⊓ G₃)

/-- Definitional unfolding of `SimpleGraph.atLeastTwoColorGraph`. -/
theorem atLeastTwoColorGraph_def {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) :
    atLeastTwoColorGraph G₁ G₂ G₃ = (G₁ ⊓ G₂) ⊔ (G₁ ⊓ G₃) ⊔ (G₂ ⊓ G₃) := by
  rfl

@[simp, grind =]
theorem atLeastTwoColorGraph_adj {V : Type*} {G₁ G₂ G₃ : SimpleGraph V} {u v : V} :
    (atLeastTwoColorGraph G₁ G₂ G₃).Adj u v ↔
      (G₁.Adj u v ∧ G₂.Adj u v) ∨ (G₁.Adj u v ∧ G₃.Adj u v) ∨ (G₂.Adj u v ∧ G₃.Adj u v) := by
  simp [atLeastTwoColorGraph, or_assoc]

/-- The graph of edges belonging to all three of `G₁, G₂, G₃`. -/
def threeColorGraph {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) : SimpleGraph V :=
  G₁ ⊓ G₂ ⊓ G₃

/-- Definitional unfolding of `SimpleGraph.threeColorGraph`. -/
theorem threeColorGraph_def {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) :
    threeColorGraph G₁ G₂ G₃ = G₁ ⊓ G₂ ⊓ G₃ := by
  rfl

@[simp, grind =]
theorem threeColorGraph_adj {V : Type*} {G₁ G₂ G₃ : SimpleGraph V} {u v : V} :
    (threeColorGraph G₁ G₂ G₃).Adj u v ↔ G₁.Adj u v ∧ G₂.Adj u v ∧ G₃.Adj u v := by
  simp [threeColorGraph, and_assoc]

/-- Every 3-colored edge is in particular `≥ 2`-colored. -/
theorem threeColorGraph_le_atLeastTwoColorGraph {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) :
    threeColorGraph G₁ G₂ G₃ ≤ atLeastTwoColorGraph G₁ G₂ G₃ := by
  intro u v h
  rw [threeColorGraph_adj] at h
  exact atLeastTwoColorGraph_adj.mpr (Or.inl ⟨h.1, h.2.1⟩)

/-- The edge set of `threeColorGraph G₁ G₂ G₃` is precisely `coloredEdgesOfMult G₁ G₂ G₃ 3`. -/
theorem edgeSet_threeColorGraph {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) :
    (threeColorGraph G₁ G₂ G₃).edgeSet = coloredEdgesOfMult G₁ G₂ G₃ 3 := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeSet, threeColorGraph_adj, mem_coloredEdgesOfMult, Sym2.mk_isDiag_iff,
      edgeColorCount_mk_eq_three_iff]
    exact ⟨fun h ↦ ⟨G₁.ne_of_adj h.1, h⟩, fun h ↦ h.2⟩

/-- The edge count of `threeColorGraph G₁ G₂ G₃` equals `(coloredEdgesOfMult G₁ G₂ G₃ 3).ncard`. -/
theorem ncard_edgeSet_threeColorGraph {V : Type*} (G₁ G₂ G₃ : SimpleGraph V) :
    (threeColorGraph G₁ G₂ G₃).edgeSet.ncard = (coloredEdgesOfMult G₁ G₂ G₃ 3).ncard := by
  rw [edgeSet_threeColorGraph]

/-- On a finite vertex set `V`, the number of edges of `atLeastTwoColorGraph G₁ G₂ G₃` is the sum
of the numbers of `2`-colored and `3`-colored pairs. -/
theorem ncard_edgeSet_atLeastTwoColorGraph {V : Type*} [Finite V] (G₁ G₂ G₃ : SimpleGraph V) :
    (atLeastTwoColorGraph G₁ G₂ G₃).edgeSet.ncard =
      (coloredEdgesOfMult G₁ G₂ G₃ 2).ncard + (coloredEdgesOfMult G₁ G₂ G₃ 3).ncard := by
  have hunion : (atLeastTwoColorGraph G₁ G₂ G₃).edgeSet =
      coloredEdgesOfMult G₁ G₂ G₃ 2 ∪ coloredEdgesOfMult G₁ G₂ G₃ 3 := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, atLeastTwoColorGraph_adj, Set.mem_union, mem_coloredEdgesOfMult,
        Sym2.mk_isDiag_iff]
      rw [← two_le_edgeColorCount_mk_iff]
      have hle := edgeColorCount_le_three G₁ G₂ G₃ s(u, v)
      constructor
      · intro h2
        have hne : u ≠ v := by rintro rfl; simp at h2
        exact (Nat.eq_or_lt_of_le h2).elim
          (fun h ↦ Or.inl ⟨hne, h.symm⟩) (fun h ↦ Or.inr ⟨hne, by omega⟩)
      · rintro (⟨_, h2⟩ | ⟨_, h3⟩) <;> omega
  have hdisj : Disjoint (coloredEdgesOfMult G₁ G₂ G₃ 2) (coloredEdgesOfMult G₁ G₂ G₃ 3) := by
    rw [Set.disjoint_left]
    intro e h2 h3
    rw [mem_coloredEdgesOfMult] at h2 h3
    omega
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- **Disjointness of 3-colored edges from `≥ 2`-colored edges.** If `G₁, G₂, G₃` are
rainbow-triangle-free and cover all pairs (`G₁ ⊔ G₂ ⊔ G₃ = ⊤`), then any 3-colored edge `{u, v}` is
non-incident to every other `≥ 2`-colored edge `{v, w}` (`w ≠ u`). -/
theorem not_atLeastTwoColorGraph_adj_of_threeColorGraph_adj {V : Type*}
    {G₁ G₂ G₃ : SimpleGraph V} (hrtf : RainbowTriangleFree G₁ G₂ G₃)
    (hcov : G₁ ⊔ G₂ ⊔ G₃ = ⊤) {u v w : V}
    (huv : (threeColorGraph G₁ G₂ G₃).Adj u v) (hwu : w ≠ u) :
    ¬ (atLeastTwoColorGraph G₁ G₂ G₃).Adj v w := by
  intro hvw
  rcases threeColorGraph_adj.mp huv with ⟨huv₁, huv₂, huv₃⟩
  have huw_top : (G₁ ⊔ G₂ ⊔ G₃).Adj u w := hcov.symm ▸ hwu.symm
  simp only [sup_adj] at huw_top
  rcases huw_top with (huw₁ | huw₂) | huw₃ <;>
    rcases atLeastTwoColorGraph_adj.mp hvw with ⟨hvw₁, hvw₂⟩ | ⟨hvw₁, hvw₃⟩ | ⟨hvw₂, hvw₃⟩
  · exact hrtf.swap₁₃ huv₃ hvw₂ huw₁
  · exact hrtf.swap₁₃.swap₁₂ huv₂ hvw₃ huw₁
  · exact hrtf.swap₁₃ huv₃ hvw₂ huw₁
  · exact hrtf.swap₂₃.swap₁₂ huv₃ hvw₁ huw₂
  · exact hrtf.swap₂₃ huv₁ hvw₃ huw₂
  · exact hrtf.swap₂₃ huv₁ hvw₃ huw₂
  · exact hrtf huv₁ hvw₂ huw₃
  · exact hrtf.swap₁₂ huv₂ hvw₁ huw₃
  · exact hrtf huv₁ hvw₂ huw₃

/-- Under `RainbowTriangleFree G₁ G₂ G₃` and `G₁ ⊔ G₂ ⊔ G₃ = ⊤`, no two distinct 3-colored edges
can share a vertex. -/
theorem eq_of_threeColorGraph_adj {V : Type*} {G₁ G₂ G₃ : SimpleGraph V}
    (hrtf : RainbowTriangleFree G₁ G₂ G₃) (hcov : G₁ ⊔ G₂ ⊔ G₃ = ⊤) {u v w : V}
    (huv : (threeColorGraph G₁ G₂ G₃).Adj u v) (hvw : (threeColorGraph G₁ G₂ G₃).Adj v w) :
    w = u := by
  by_contra hwu
  exact not_atLeastTwoColorGraph_adj_of_threeColorGraph_adj hrtf hcov huv hwu
    (threeColorGraph_le_atLeastTwoColorGraph G₁ G₂ G₃ hvw)

/-- Under `RainbowTriangleFree G₁ G₂ G₃` and `G₁ ⊔ G₂ ⊔ G₃ = ⊤`, every vertex has degree at most
`1` in `threeColorGraph G₁ G₂ G₃`. -/
theorem degree_threeColorGraph_le_one {V : Type*} [Fintype V] {G₁ G₂ G₃ : SimpleGraph V}
    [DecidableRel (threeColorGraph G₁ G₂ G₃).Adj]
    (hrtf : RainbowTriangleFree G₁ G₂ G₃) (hcov : G₁ ⊔ G₂ ⊔ G₃ = ⊤) (v : V) :
    (threeColorGraph G₁ G₂ G₃).degree v ≤ 1 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_le_one_iff]
  intro u w hu hw
  rw [mem_neighborFinset] at hu hw
  exact (eq_of_threeColorGraph_adj hrtf hcov hu.symm hw).symm

/-- Under `RainbowTriangleFree G₁ G₂ G₃` and `G₁ ⊔ G₂ ⊔ G₃ = ⊤`, distinct edges of
`threeColorGraph G₁ G₂ G₃` are pairwise vertex-disjoint. -/
theorem pairwise_disjoint_edgeSet_threeColorGraph {V : Type*} {G₁ G₂ G₃ : SimpleGraph V}
    (hrtf : RainbowTriangleFree G₁ G₂ G₃) (hcov : G₁ ⊔ G₂ ⊔ G₃ = ⊤) :
    (threeColorGraph G₁ G₂ G₃).edgeSet.Pairwise
      (fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V)) := by
  intro e₁ he₁ e₂ he₂ hne
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      rw [mem_edgeSet] at he₁ he₂
      have hv₁' : v = x₁ ∨ v = y₁ := by simpa using hv₁
      have hv₂' : v = x₂ ∨ v = y₂ := by simpa using hv₂
      rcases hv₁' with rfl | rfl <;> rcases hv₂' with rfl | rfl
      · exact hne (congrArg (s(v, ·)) (eq_of_threeColorGraph_adj hrtf hcov he₁.symm he₂).symm)
      · exact hne ((eq_of_threeColorGraph_adj hrtf hcov he₁.symm he₂.symm) ▸ Sym2.eq_swap)
      · exact hne ((eq_of_threeColorGraph_adj hrtf hcov he₁ he₂) ▸ Sym2.eq_swap)
      · exact hne (congrArg (s(·, v)) (eq_of_threeColorGraph_adj hrtf hcov he₁ he₂.symm).symm)

/-- Under `RainbowTriangleFree G₁ G₂ G₃` and `G₁ ⊔ G₂ ⊔ G₃ = ⊤`, the canonical support subgraph of
`threeColorGraph G₁ G₂ G₃` is a matching in the sense of `SimpleGraph.Subgraph.IsMatching`. -/
theorem isMatching_supportSubgraph_threeColorGraph {V : Type*} {G₁ G₂ G₃ : SimpleGraph V}
    (hrtf : RainbowTriangleFree G₁ G₂ G₃) (hcov : G₁ ⊔ G₂ ⊔ G₃ = ⊤) :
    ({ verts := (threeColorGraph G₁ G₂ G₃).support
       Adj := (threeColorGraph G₁ G₂ G₃).Adj
       adj_sub := fun h ↦ h
       edge_vert := fun h ↦ ⟨_, h⟩
       symm := ⟨fun _ _ h ↦ h.symm⟩ } : Subgraph (threeColorGraph G₁ G₂ G₃)).IsMatching := by
  rintro v ⟨u, hvu⟩
  exact ⟨u, hvu, fun w hvw ↦ eq_of_threeColorGraph_adj hrtf hcov hvu.symm hvw⟩

/-- **3-colored matching bound (twice edge count).** Under `RainbowTriangleFree G₁ G₂ G₃` and
`G₁ ⊔ G₂ ⊔ G₃ = ⊤` on a finite vertex set `V`, twice the number of 3-colored edges is at most
`Fintype.card V`. -/
theorem two_mul_ncard_edgeSet_threeColorGraph_le {V : Type*} [Fintype V]
    {G₁ G₂ G₃ : SimpleGraph V} (hrtf : RainbowTriangleFree G₁ G₂ G₃)
    (hcov : G₁ ⊔ G₂ ⊔ G₃ = ⊤) :
    2 * (threeColorGraph G₁ G₂ G₃).edgeSet.ncard ≤ Fintype.card V := by
  classical
  rw [(threeColorGraph G₁ G₂ G₃).ncard_edgeSet_eq_card_edgeFinset,
    ← (threeColorGraph G₁ G₂ G₃).sum_degrees_eq_twice_card_edges]
  calc
    ∑ v : V, (threeColorGraph G₁ G₂ G₃).degree v ≤ ∑ _v : V, 1 :=
      Finset.sum_le_sum fun v _ ↦ degree_threeColorGraph_le_one hrtf hcov v
    _ = Fintype.card V := by simp

/-- **3-colored matching bound.** Under `RainbowTriangleFree G₁ G₂ G₃` and `G₁ ⊔ G₂ ⊔ G₃ = ⊤` on a
finite vertex set `V`, the number of 3-colored edges is at most `Fintype.card V / 2`. -/
theorem ncard_edgeSet_threeColorGraph_le_div_two {V : Type*} [Fintype V]
    {G₁ G₂ G₃ : SimpleGraph V} (hrtf : RainbowTriangleFree G₁ G₂ G₃)
    (hcov : G₁ ⊔ G₂ ⊔ G₃ = ⊤) :
    (threeColorGraph G₁ G₂ G₃).edgeSet.ncard ≤ Fintype.card V / 2 := by
  have h := two_mul_ncard_edgeSet_threeColorGraph_le hrtf hcov
  omega

/-- Twice `(coloredEdgesOfMult G₁ G₂ G₃ 3).ncard` is at most `Fintype.card V` under
`RainbowTriangleFree G₁ G₂ G₃` and `G₁ ⊔ G₂ ⊔ G₃ = ⊤`. -/
theorem two_mul_ncard_coloredEdgesOfMult_three_le {V : Type*} [Fintype V]
    {G₁ G₂ G₃ : SimpleGraph V} (hrtf : RainbowTriangleFree G₁ G₂ G₃)
    (hcov : G₁ ⊔ G₂ ⊔ G₃ = ⊤) :
    2 * (coloredEdgesOfMult G₁ G₂ G₃ 3).ncard ≤ Fintype.card V := by
  rw [← ncard_edgeSet_threeColorGraph]
  exact two_mul_ncard_edgeSet_threeColorGraph_le hrtf hcov

end EdgeMultiplicity

/-! ### 4. Extremal Constant `rainbowTriangleGamma` and the Product Conjecture -/

section RainbowTriangleGamma

/-- The asymptotic edge-product density polynomial
`(x ^ 2 / 2) * (x ^ 2 / 2 + (1 - x) ^ 2 / 2) * (x * (1 - x) + (1 - x) ^ 2 / 2)` for two-part
rainbow-triangle-free graph triples with part ratio `x : 1 - x`. -/
noncomputable def rainbowTrianglePoly (x : ℝ) : ℝ :=
  (x ^ 2 / 2) * (x ^ 2 / 2 + (1 - x) ^ 2 / 2) * (x * (1 - x) + (1 - x) ^ 2 / 2)

/-- Definitional unfolding of `SimpleGraph.rainbowTrianglePoly`. -/
theorem rainbowTrianglePoly_def (x : ℝ) :
    rainbowTrianglePoly x =
      (x ^ 2 / 2) * (x ^ 2 / 2 + (1 - x) ^ 2 / 2) * (x * (1 - x) + (1 - x) ^ 2 / 2) := by
  rfl

/-- Factored form `x ^ 2 * (1 - x ^ 2) * (2 * x ^ 2 - 2 * x + 1) / 8` of
`SimpleGraph.rainbowTrianglePoly`. -/
theorem rainbowTrianglePoly_eq (x : ℝ) :
    rainbowTrianglePoly x = x ^ 2 * (1 - x ^ 2) * (2 * x ^ 2 - 2 * x + 1) / 8 := by
  rw [rainbowTrianglePoly_def]; ring

/-- Continuity of `SimpleGraph.rainbowTrianglePoly` on `ℝ`. -/
@[fun_prop]
theorem continuous_rainbowTrianglePoly : Continuous rainbowTrianglePoly := by
  unfold rainbowTrianglePoly; fun_prop

/-- Nonnegativity of `SimpleGraph.rainbowTrianglePoly` on the unit interval `[0, 1]`. -/
theorem rainbowTrianglePoly_nonneg {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ rainbowTrianglePoly x := by
  rcases hx with ⟨hx0, hx1⟩
  rw [rainbowTrianglePoly_def]
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  positivity

/-- The extremal asymptotic edge-product density constant
`γ = sup_{x ∈ [0, 1]} rainbowTrianglePoly x` for rainbow-triangle-free triples of graphs. -/
noncomputable def rainbowTriangleGamma : ℝ :=
  sSup (rainbowTrianglePoly '' Set.Icc 0 1)

/-- Definitional unfolding of `SimpleGraph.rainbowTriangleGamma`. -/
theorem rainbowTriangleGamma_def :
    rainbowTriangleGamma = sSup (rainbowTrianglePoly '' Set.Icc 0 1) := by
  rfl

private lemma bddAbove_image_rainbowTrianglePoly :
    BddAbove (rainbowTrianglePoly '' Set.Icc 0 1) :=
  (isCompact_Icc.image continuous_rainbowTrianglePoly).bddAbove

private lemma nonempty_image_rainbowTrianglePoly :
    (rainbowTrianglePoly '' Set.Icc 0 1).Nonempty :=
  ⟨rainbowTrianglePoly 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- Upper bound `rainbowTrianglePoly x ≤ rainbowTriangleGamma` for every `x ∈ [0, 1]`. -/
theorem rainbowTrianglePoly_le_rainbowTriangleGamma {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    rainbowTrianglePoly x ≤ rainbowTriangleGamma :=
  le_csSup bddAbove_image_rainbowTrianglePoly ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `rainbowTriangleGamma` on `[0, 1]`. -/
theorem rainbowTriangleGamma_le_iff {c : ℝ} :
    rainbowTriangleGamma ≤ c ↔ ∀ x ∈ Set.Icc 0 1, rainbowTrianglePoly x ≤ c := by
  rw [rainbowTriangleGamma_def, csSup_le_iff bddAbove_image_rainbowTrianglePoly
    nonempty_image_rainbowTrianglePoly, Set.forall_mem_image]

private noncomputable def rainbowTriangleDerivFactor (x : ℝ) : ℝ :=
  -6 * x ^ 4 + 5 * x ^ 3 + 2 * x ^ 2 - 3 * x + 1

private lemma continuous_rainbowTriangleDerivFactor : Continuous rainbowTriangleDerivFactor := by
  unfold rainbowTriangleDerivFactor; fun_prop

private lemma hasDerivAt_rainbowTriangleDerivFactor (x : ℝ) :
    HasDerivAt rainbowTriangleDerivFactor
      (-(6 * x * (2 * x - 1) ^ 2 + (3 * x - 5 / 3) ^ 2 + 2 / 9)) x := by
  have hd := (((((hasDerivAt_pow 4 x).const_mul (-6 : ℝ)).add
    ((hasDerivAt_pow 3 x).const_mul 5)).add
    ((hasDerivAt_pow 2 x).const_mul 2)).sub
    ((hasDerivAt_id x).const_mul 3)).add (hasDerivAt_const x (1 : ℝ))
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · unfold rainbowTriangleDerivFactor; simp
  · push_cast; ring

private lemma strictAntiOn_rainbowTriangleDerivFactor :
    StrictAntiOn rainbowTriangleDerivFactor (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    continuous_rainbowTriangleDerivFactor.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := hx
  rw [(hasDerivAt_rainbowTriangleDerivFactor x).deriv]
  have h1 : 0 ≤ 6 * x * (2 * x - 1) ^ 2 := by positivity
  linarith [sq_nonneg (3 * x - 5 / 3)]

private lemma rainbowTriangleDerivFactor_7927_pos :
    0 < rainbowTriangleDerivFactor (7927 / 10000) := by
  unfold rainbowTriangleDerivFactor; norm_num

private lemma rainbowTriangleDerivFactor_7928_neg :
    rainbowTriangleDerivFactor (7928 / 10000) < 0 := by
  unfold rainbowTriangleDerivFactor; norm_num

private lemma exists_root_rainbowTriangleDerivFactor :
    ∃ x ∈ Set.Icc ((7927 : ℝ) / 10000) (7928 / 10000), rainbowTriangleDerivFactor x = 0 :=
  intermediate_value_Icc' (by norm_num) continuous_rainbowTriangleDerivFactor.continuousOn
    ⟨rainbowTriangleDerivFactor_7928_neg.le, rainbowTriangleDerivFactor_7927_pos.le⟩

/-- The unique maximizer `x₀ ∈ [0, 1]` of `SimpleGraph.rainbowTrianglePoly`, given as the unique
positive root of `-6 * x ^ 4 + 5 * x ^ 3 + 2 * x ^ 2 - 3 * x + 1 = 0` (`x₀ ≈ 0.79274`). -/
noncomputable def rainbowTriangleMaximizer : ℝ :=
  exists_root_rainbowTriangleDerivFactor.choose

private lemma rainbowTriangleMaximizer_spec :
    rainbowTriangleMaximizer ∈ Set.Icc ((7927 : ℝ) / 10000) (7928 / 10000) ∧
      rainbowTriangleDerivFactor rainbowTriangleMaximizer = 0 :=
  exists_root_rainbowTriangleDerivFactor.choose_spec

/-- Tight open-interval enclosure `0.7927 < rainbowTriangleMaximizer < 0.7928`. -/
theorem rainbowTriangleMaximizer_mem_Ioo :
    (7927 : ℝ) / 10000 < rainbowTriangleMaximizer ∧
      rainbowTriangleMaximizer < 7928 / 10000 := by
  rcases rainbowTriangleMaximizer_spec with ⟨⟨hle1, hle2⟩, hroot⟩
  refine ⟨lt_of_le_of_ne hle1 fun h ↦ ?_, lt_of_le_of_ne hle2 fun h ↦ ?_⟩
  · have hpos := rainbowTriangleDerivFactor_7927_pos; rw [h, hroot] at hpos; exact lt_irrefl 0 hpos
  · have hneg := rainbowTriangleDerivFactor_7928_neg
    rw [← h, hroot] at hneg
    exact lt_irrefl 0 hneg

/-- The maximizer `rainbowTriangleMaximizer` lies in `[0, 1]`. -/
theorem rainbowTriangleMaximizer_mem_Icc : rainbowTriangleMaximizer ∈ Set.Icc 0 1 := by
  rcases rainbowTriangleMaximizer_mem_Ioo with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_rainbowTrianglePoly (x : ℝ) :
    HasDerivAt rainbowTrianglePoly (x * rainbowTriangleDerivFactor x / 4) x := by
  have hd := ((((((hasDerivAt_pow 6 x).const_mul (-2 : ℝ)).add
    ((hasDerivAt_pow 5 x).const_mul 2)).add
    (hasDerivAt_pow 4 x)).sub
    ((hasDerivAt_pow 3 x).const_mul 2)).add
    (hasDerivAt_pow 2 x)).mul_const (1 / 8 : ℝ)
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · rw [rainbowTrianglePoly_def]; simp; ring
  · unfold rainbowTriangleDerivFactor; push_cast; ring

private lemma strictMonoOn_rainbowTrianglePoly_Icc :
    StrictMonoOn rainbowTrianglePoly (Set.Icc 0 rainbowTriangleMaximizer) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 rainbowTriangleMaximizer)
    continuous_rainbowTrianglePoly.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_rainbowTrianglePoly x).deriv]
  have hx0 : 0 < x := hx.1
  have hg_pos : 0 < rainbowTriangleDerivFactor x := by
    rw [← rainbowTriangleMaximizer_spec.2]
    exact strictAntiOn_rainbowTriangleDerivFactor hx0.le (hx0.trans hx.2).le hx.2
  positivity

private lemma strictAntiOn_rainbowTrianglePoly_Icc :
    StrictAntiOn rainbowTrianglePoly (Set.Icc rainbowTriangleMaximizer 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc rainbowTriangleMaximizer 1)
    continuous_rainbowTrianglePoly.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_rainbowTrianglePoly x).deriv]
  have hx₀_pos : 0 < rainbowTriangleMaximizer := by linarith [rainbowTriangleMaximizer_mem_Ioo.1]
  have hx_pos : 0 < x := hx₀_pos.trans hx.1
  have hg_neg : rainbowTriangleDerivFactor x < 0 := by
    rw [← rainbowTriangleMaximizer_spec.2]
    exact strictAntiOn_rainbowTriangleDerivFactor hx₀_pos.le hx_pos.le hx.1
  nlinarith

private lemma rainbowTrianglePoly_lt_of_ne {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hne : x ≠ rainbowTriangleMaximizer) :
    rainbowTrianglePoly x < rainbowTrianglePoly rainbowTriangleMaximizer := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_rainbowTrianglePoly_Icc ⟨hx.1, hlt.le⟩
      ⟨rainbowTriangleMaximizer_mem_Icc.1, le_rfl⟩ hlt
  · exact strictAntiOn_rainbowTrianglePoly_Icc ⟨le_rfl, rainbowTriangleMaximizer_mem_Icc.2⟩
      ⟨hgt.le, hx.2⟩ hgt

/-- `rainbowTriangleMaximizer` maximizes `rainbowTrianglePoly` on `[0, 1]`. -/
theorem isMaxOn_rainbowTrianglePoly :
    IsMaxOn rainbowTrianglePoly (Set.Icc 0 1) rainbowTriangleMaximizer := by
  intro x hx
  by_cases hne : x = rainbowTriangleMaximizer
  · rw [hne]; exact le_rfl
  · exact (rainbowTrianglePoly_lt_of_ne hx hne).le

/-- Evaluating `rainbowTrianglePoly` at `rainbowTriangleMaximizer` yields `rainbowTriangleGamma`. -/
theorem rainbowTrianglePoly_rainbowTriangleMaximizer :
    rainbowTrianglePoly rainbowTriangleMaximizer = rainbowTriangleGamma :=
  le_antisymm (rainbowTrianglePoly_le_rainbowTriangleGamma rainbowTriangleMaximizer_mem_Icc)
    (rainbowTriangleGamma_le_iff.mpr isMaxOn_rainbowTrianglePoly)

/-- **Uniqueness of the maximizer.** Any `x ∈ [0, 1]` attaining `rainbowTrianglePoly x =
rainbowTriangleGamma` equals `rainbowTriangleMaximizer`. -/
theorem eq_rainbowTriangleMaximizer_of_isMaxOn {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hmax : rainbowTrianglePoly x = rainbowTriangleGamma) :
    x = rainbowTriangleMaximizer := by
  by_contra hne
  have hlt := rainbowTrianglePoly_lt_of_ne hx hne
  rw [hmax, rainbowTrianglePoly_rainbowTriangleMaximizer] at hlt
  exact lt_irrefl _ hlt

/-- Lower-bound characterization of `rainbowTriangleGamma` via attainment on `[0, 1]`. -/
theorem le_rainbowTriangleGamma_iff {c : ℝ} :
    c ≤ rainbowTriangleGamma ↔ ∃ x ∈ Set.Icc 0 1, c ≤ rainbowTrianglePoly x := by
  refine ⟨fun hc ↦ ⟨rainbowTriangleMaximizer, rainbowTriangleMaximizer_mem_Icc, ?_⟩, ?_⟩
  · rwa [rainbowTrianglePoly_rainbowTriangleMaximizer]
  · rintro ⟨x, hx, hcx⟩
    exact hcx.trans (rainbowTrianglePoly_le_rainbowTriangleGamma hx)

/-- **Sharp lower bound `1 / 52 < rainbowTriangleGamma`** (strictly exceeding Mantel's three-copy
density `1 / 64`), witnessed at `x = 4 / 5`. -/
theorem inv_52_lt_rainbowTriangleGamma : (1 : ℝ) / 52 < rainbowTriangleGamma := by
  have hval : (1 : ℝ) / 52 < rainbowTrianglePoly (4 / 5) := by
    rw [rainbowTrianglePoly_def]; norm_num
  exact hval.trans_le (rainbowTrianglePoly_le_rainbowTriangleGamma ⟨by norm_num, by norm_num⟩)

/-- **Sharp upper bound `rainbowTriangleGamma < 1 / 51`**, proved via the enclosure
`rainbowTriangleMaximizer ∈ (0.7927, 0.7928)`. -/
theorem rainbowTriangleGamma_lt_inv_51 : rainbowTriangleGamma < (1 : ℝ) / 51 := by
  rw [← rainbowTrianglePoly_rainbowTriangleMaximizer, rainbowTrianglePoly_eq]
  rcases rainbowTriangleMaximizer_mem_Ioo with ⟨ha, hb⟩
  set x₀ := rainbowTriangleMaximizer
  have h1 : x₀ ^ 2 ≤ (7928 / 10000 : ℝ) ^ 2 := by nlinarith
  have h2 : 1 - x₀ ^ 2 ≤ 1 - (7927 / 10000 : ℝ) ^ 2 := by nlinarith
  have h3 : 2 * x₀ ^ 2 - 2 * x₀ + 1 ≤ 2 * (7928 / 10000 : ℝ) ^ 2 - 2 * (7928 / 10000) + 1 := by
    nlinarith
  have h2_nonneg : 0 ≤ 1 - x₀ ^ 2 := by nlinarith
  have h3_nonneg : 0 ≤ 2 * x₀ ^ 2 - 2 * x₀ + 1 := by nlinarith [sq_nonneg (x₀ - 1), sq_nonneg x₀]
  have hprod12 : x₀ ^ 2 * (1 - x₀ ^ 2) ≤ (7928 / 10000 : ℝ) ^ 2 * (1 - (7927 / 10000) ^ 2) :=
    mul_le_mul h1 h2 h2_nonneg (by norm_num)
  have hprod123 : x₀ ^ 2 * (1 - x₀ ^ 2) * (2 * x₀ ^ 2 - 2 * x₀ + 1) ≤
      (7928 / 10000 : ℝ) ^ 2 * (1 - (7927 / 10000) ^ 2) *
        (2 * (7928 / 10000) ^ 2 - 2 * (7928 / 10000) + 1) :=
    mul_le_mul hprod12 h3 h3_nonneg (by norm_num)
  have hdiv : x₀ ^ 2 * (1 - x₀ ^ 2) * (2 * x₀ ^ 2 - 2 * x₀ + 1) / 8 ≤
      (7928 / 10000 : ℝ) ^ 2 * (1 - (7927 / 10000) ^ 2) *
        (2 * (7928 / 10000) ^ 2 - 2 * (7928 / 10000) + 1) / 8 :=
    div_le_div_of_nonneg_right hprod123 (by norm_num)
  exact hdiv.trans_lt (by norm_num)

/-- Evaluating `rainbowTrianglePoly` at `0.729` gives strictly less than `1 / 52`, confirming that
`0.729` does not witness `rainbowTriangleGamma > 1 / 52`. -/
theorem rainbowTrianglePoly_729_lt_inv_52 : rainbowTrianglePoly (729 / 1000) < (1 : ℝ) / 52 := by
  rw [rainbowTrianglePoly_def]; norm_num

/-! ### 5. The Rainbow Triangle Edge-Product Conjecture -/

/-- **Rainbow Triangle Edge-Product Conjecture** (Frankl–Győri–He–Lv–Salia–Tompkins–Varga–Zhu,
*Some remarks on graphs without rainbow triangles*, arXiv:2204.07567, 2022). There exists an
asymptotically vanishing error function `o : ℕ → ℝ` (`o =o[Filter.atTop] 1`) such that for every
`n`-vertex ground set `V` and every rainbow-triangle-free triple `(G₁, G₂, G₃)` on `V`,
`e(G₁) * e(G₂) * e(G₃) ≤ rainbowTriangleGamma * n ^ 6 * (1 + o n)`. -/
def RainbowTriangleProductConjecture : Prop :=
  ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
    ∀ (n : ℕ) (V : Type) [Fintype V] (G₁ G₂ G₃ : SimpleGraph V),
      Fintype.card V = n → RainbowTriangleFree G₁ G₂ G₃ →
        ((G₁.edgeSet.ncard * G₂.edgeSet.ncard * G₃.edgeSet.ncard : ℕ) : ℝ) ≤
          rainbowTriangleGamma * (n : ℝ) ^ 6 * (1 + o n)

/-- Definitional unfolding of `SimpleGraph.RainbowTriangleProductConjecture`. -/
theorem rainbowTriangleProductConjecture_def :
    RainbowTriangleProductConjecture =
      (∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
        ∀ (n : ℕ) (V : Type) [Fintype V] (G₁ G₂ G₃ : SimpleGraph V),
          Fintype.card V = n → RainbowTriangleFree G₁ G₂ G₃ →
            ((G₁.edgeSet.ncard * G₂.edgeSet.ncard * G₃.edgeSet.ncard : ℕ) : ℝ) ≤
              rainbowTriangleGamma * (n : ℝ) ^ 6 * (1 + o n)) := by
  rfl

private lemma ncard_edgeSet_le_sq_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Fintype.card V) ^ 2 := by
  classical
  rw [G.ncard_edgeSet_eq_card_edgeFinset]
  calc
    G.edgeFinset.card ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
    _ = Fintype.card V * (Fintype.card V - 1) / 2 := Nat.choose_two_right _
    _ ≤ Fintype.card V * Fintype.card V :=
      (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = (Fintype.card V) ^ 2 := (sq _).symm

/-- Equivalence of `RainbowTriangleProductConjecture` with the `ε`-eventual formulation along
`Filter.atTop`. -/
theorem rainbowTriangleProductConjecture_iff_eventually :
    RainbowTriangleProductConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (V : Type) [Fintype V] (G₁ G₂ G₃ : SimpleGraph V),
          Fintype.card V = n → RainbowTriangleFree G₁ G₂ G₃ →
            ((G₁.edgeSet.ncard * G₂.edgeSet.ncard * G₃.edgeSet.ncard : ℕ) : ℝ) ≤
              (rainbowTriangleGamma + ε) * (n : ℝ) ^ 6 := by
  have hγ_pos : 0 < rainbowTriangleGamma := by linarith [inv_52_lt_rainbowTriangleGamma]
  constructor
  · rintro ⟨o, ho, hbound⟩ ε hε
    filter_upwards [ho.bound (div_pos hε hγ_pos)] with n hn V _ G₁ G₂ G₃ hcard hrtf
    simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hn
    have hon : o n ≤ ε / rainbowTriangleGamma := (le_abs_self (o n)).trans hn
    have hmul : rainbowTriangleGamma * (1 + o n) ≤ rainbowTriangleGamma + ε := by
      have h1 := mul_le_mul_of_nonneg_left hon hγ_pos.le
      rw [mul_div_cancel₀ _ hγ_pos.ne'] at h1
      linarith
    have hn6 : (0 : ℝ) ≤ (n : ℝ) ^ 6 := by positivity
    calc
      ((G₁.edgeSet.ncard * G₂.edgeSet.ncard * G₃.edgeSet.ncard : ℕ) : ℝ)
          ≤ rainbowTriangleGamma * (n : ℝ) ^ 6 * (1 + o n) := hbound n V G₁ G₂ G₃ hcard hrtf
      _ = rainbowTriangleGamma * (1 + o n) * (n : ℝ) ^ 6 := by ring
      _ ≤ (rainbowTriangleGamma + ε) * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hmul hn6
  · intro hev
    let S : ℕ → Set ℕ := fun n ↦
      {p : ℕ | ∃ G₁ G₂ G₃ : SimpleGraph (Fin n), RainbowTriangleFree G₁ G₂ G₃ ∧
        p = G₁.edgeSet.ncard * G₂.edgeSet.ncard * G₃.edgeSet.ncard}
    have hS_nonempty : ∀ n, (S n).Nonempty := fun n ↦
      ⟨0, ⊥, ⊥, ⊥, fun _ _ _ h _ _ ↦ False.elim h, by simp⟩
    have hS_bdd : ∀ n, BddAbove (S n) := fun n ↦ by
      refine ⟨n ^ 6, ?_⟩
      rintro p ⟨G₁, G₂, G₃, -, rfl⟩
      have h1 : G₁.edgeSet.ncard ≤ n ^ 2 := by simpa using ncard_edgeSet_le_sq_card G₁
      have h2 : G₂.edgeSet.ncard ≤ n ^ 2 := by simpa using ncard_edgeSet_le_sq_card G₂
      have h3 : G₃.edgeSet.ncard ≤ n ^ 2 := by simpa using ncard_edgeSet_le_sq_card G₃
      calc
        G₁.edgeSet.ncard * G₂.edgeSet.ncard * G₃.edgeSet.ncard
            ≤ n ^ 2 * n ^ 2 * n ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = n ^ 6 := by ring
    let M : ℕ → ℕ := fun n ↦ sSup (S n)
    let o : ℕ → ℝ := fun n ↦
      if n = 0 then 0 else max 0 ((M n : ℝ) / (rainbowTriangleGamma * (n : ℝ) ^ 6) - 1)
    refine ⟨o, ?_, ?_⟩
    · rw [Asymptotics.isLittleO_iff]
      intro δ hδ
      filter_upwards [hev (δ * rainbowTriangleGamma) (mul_pos hδ hγ_pos),
        Filter.eventually_ge_atTop 1] with n hn hn1
      have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < rainbowTriangleGamma * (n : ℝ) ^ 6 := by positivity
      obtain ⟨G₁, G₂, G₃, hrtf, hMeq⟩ := Nat.sSup_mem (hS_nonempty n) (hS_bdd n)
      have hM_le : (M n : ℝ) ≤
          (rainbowTriangleGamma + δ * rainbowTriangleGamma) * (n : ℝ) ^ 6 := by
        change ((sSup (S n) : ℕ) : ℝ) ≤ _
        rw [hMeq]
        exact hn (Fin n) G₁ G₂ G₃ (Fintype.card_fin n) hrtf
      have hdiv_le : (M n : ℝ) / (rainbowTriangleGamma * (n : ℝ) ^ 6) - 1 ≤ δ := by
        rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]; linarith
      have ho_nonneg : 0 ≤ o n := by simp [o, hn0]
      have ho_le : o n ≤ δ := by simp only [o, hn0, ↓reduceIte, max_le_iff]; exact ⟨hδ.le, hdiv_le⟩
      simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg ho_nonneg]
      exact ho_le
    · intro n V _ G₁ G₂ G₃ hcard hrtf
      rcases eq_or_ne n 0 with rfl | hn0
      · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
        have he0 : G₁.edgeSet = ∅ := by
          ext e; induction e using Sym2.ind with | _ u _ => exact False.elim (hEmpty.false u)
        simp [he0]
      · let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
        have hmem : G₁.edgeSet.ncard * G₂.edgeSet.ncard * G₃.edgeSet.ncard ∈ S n :=
          ⟨G₁.map e.toEmbedding, G₂.map e.toEmbedding, G₃.map e.toEmbedding,
            (rainbowTriangleFree_map_iff e).mpr hrtf, by
              rw [ncard_edgeSet_map, ncard_edgeSet_map, ncard_edgeSet_map]⟩
        have hcast_M : ((G₁.edgeSet.ncard * G₂.edgeSet.ncard * G₃.edgeSet.ncard : ℕ) : ℝ) ≤
            (M n : ℝ) := by exact_mod_cast le_csSup (hS_bdd n) hmem
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hden_pos : 0 < rainbowTriangleGamma * (n : ℝ) ^ 6 := by positivity
        have ho_ge : (M n : ℝ) / (rainbowTriangleGamma * (n : ℝ) ^ 6) - 1 ≤ o n := by
          simp [o, hn0]
        have h2 : (M n : ℝ) ≤ (1 + o n) * (rainbowTriangleGamma * (n : ℝ) ^ 6) :=
          (div_le_iff₀ hden_pos).mp (by linarith)
        linarith

/-- Universe-polymorphic transfer for `RainbowTriangleProductConjecture` via `Fintype.equivFin`:
the `Type 0` conjecture yields the same asymptotic bound for finite vertex types `V : Type u` in
every universe `u`. -/
theorem RainbowTriangleProductConjecture.exists_isLittleO_univ.{u}
    (hconj : RainbowTriangleProductConjecture) :
    ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ (n : ℕ) (V : Type u) [Fintype V] (G₁ G₂ G₃ : SimpleGraph V),
        Fintype.card V = n → RainbowTriangleFree G₁ G₂ G₃ →
          ((G₁.edgeSet.ncard * G₂.edgeSet.ncard * G₃.edgeSet.ncard : ℕ) : ℝ) ≤
            rainbowTriangleGamma * (n : ℝ) ^ 6 * (1 + o n) := by
  rcases hconj with ⟨o, ho, hbound⟩
  refine ⟨o, ho, fun n V _ G₁ G₂ G₃ hcard hrtf ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have h0 := hbound n (Fin (Fintype.card V))
    (G₁.map e.toEmbedding) (G₂.map e.toEmbedding) (G₃.map e.toEmbedding)
    (by simp [hcard]) ((rainbowTriangleFree_map_iff e).mpr hrtf)
  rwa [ncard_edgeSet_map, ncard_edgeSet_map, ncard_edgeSet_map] at h0

/-- Universe-polymorphic `ε`-eventual consequence of `RainbowTriangleProductConjecture` for finite
vertex types `V : Type u` in any universe `u`. -/
theorem RainbowTriangleProductConjecture.eventually_le_univ.{u}
    (hconj : RainbowTriangleProductConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (V : Type u) [Fintype V] (G₁ G₂ G₃ : SimpleGraph V),
        Fintype.card V = n → RainbowTriangleFree G₁ G₂ G₃ →
          ((G₁.edgeSet.ncard * G₂.edgeSet.ncard * G₃.edgeSet.ncard : ℕ) : ℝ) ≤
            (rainbowTriangleGamma + ε) * (n : ℝ) ^ 6 := by
  filter_upwards [rainbowTriangleProductConjecture_iff_eventually.mp hconj ε hε] with
    n hn V _ G₁ G₂ G₃ hcard hrtf
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have h0 := hn (Fin (Fintype.card V))
    (G₁.map e.toEmbedding) (G₂.map e.toEmbedding) (G₃.map e.toEmbedding)
    (by simp [hcard]) ((rainbowTriangleFree_map_iff e).mpr hrtf)
  rwa [ncard_edgeSet_map, ncard_edgeSet_map, ncard_edgeSet_map] at h0

end RainbowTriangleGamma

end SimpleGraph

end
