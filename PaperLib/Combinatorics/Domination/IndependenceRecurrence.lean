module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.Domination.Independence
public import PaperLib.Combinatorics.SimpleGraph.IndependenceRecurrence
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.PathCover.Neighborhood
import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Independence Polynomial Deletion Recurrences and Path Graph Reflections

Natural-coefficient independence polynomials $I_{\mathbb{N}}(G; x) \in \mathbb{N}[x]$, their
coefficientwise cast to `SimpleGraph.independencePolynomial` in $\mathbb{Z}[x]$, almost-additivity
of `Polynomial.reverse` on $\mathbb{N}[x]$, the Gutman–Harary / Arocha vertex and
closed-neighborhood deletion recurrence, and the Hopkins–Staton closed forms for ordinary and
reflected path graph independence polynomials.

## Main declarations

- **Reflection on $\mathbb{N}[x]$**: `Polynomial.natDegree_add_eq_left_of_natDegree_le`,
  `Polynomial.reverse_add_of_natDegree_le`.
- **Natural independence polynomial**: `SimpleGraph.natIndependencePolynomial`,
  `SimpleGraph.natIndependencePolynomial_def`,
  `SimpleGraph.natIndependencePolynomial_eq_sum_indepSetCount`,
  `SimpleGraph.coeff_natIndependencePolynomial`,
  `SimpleGraph.map_intCast_natIndependencePolynomial`,
  `SimpleGraph.map_intCast_reverse_natIndependencePolynomial`,
  `SimpleGraph.coeff_zero_natIndependencePolynomial` (while
  `SimpleGraph.coeff_zero_independencePolynomial` is imported from
  `PaperLib.Combinatorics.Domination.Independence`),
  `SimpleGraph.natIndependencePolynomial_ne_zero` (while
  `SimpleGraph.independencePolynomial_ne_zero` is imported from
  `PaperLib.Combinatorics.SimpleGraph.IndependenceRecurrence`),
  `SimpleGraph.natDegree_natIndependencePolynomial` (while
  `SimpleGraph.natDegree_independencePolynomial_eq_indepNum` is imported from
  `PaperLib.Combinatorics.SimpleGraph.IndependenceRecurrence`),
  `SimpleGraph.natDegree_reverse_natIndependencePolynomial`,
  `SimpleGraph.natDegree_reverse_independencePolynomial`,
  `SimpleGraph.Iso.natIndependencePolynomial_eq`,
  `SimpleGraph.natIndependencePolynomial_isEmpty`,
  `SimpleGraph.natIndependencePolynomial_sum`.
- **Deletion recurrence**: `SimpleGraph.natIndependencePolynomial_eq_deleteVertex_add` (while
  `SimpleGraph.independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood` is
  imported from `PaperLib.Combinatorics.SimpleGraph.IndependenceRecurrence`).
- **Path graph closed forms and reflections**:
  `SimpleGraph.natIndependencePolynomial_pathGraph_zero`,
  `SimpleGraph.natIndependencePolynomial_pathGraph_one` (with
  `SimpleGraph.independencePolynomial_pathGraph_one`,
  `SimpleGraph.independencePolynomial_pathGraph_succ_succ`, and
  `PaperLib.SimpleGraph.indepSetCount_pathGraph` imported from
  `PaperLib.Combinatorics.Domination.Independence`, and `PaperLib.SimpleGraph.indepNum_pathGraph`
  imported from `PaperLib.Combinatorics.SimpleGraph.PathCover.Neighborhood`),
  `SimpleGraph.natIndependencePolynomial_pathGraph_succ_succ`,
  `SimpleGraph.natDegree_natIndependencePolynomial_pathGraph`,
  `SimpleGraph.coeff_reverse_natIndependencePolynomial_pathGraph_even`,
  `SimpleGraph.coeff_reverse_natIndependencePolynomial_pathGraph_odd`,
  `SimpleGraph.reverse_natIndependencePolynomial_pathGraph_even_eq_sum`,
  `SimpleGraph.reverse_natIndependencePolynomial_pathGraph_odd_eq_sum`,
  `SimpleGraph.natIndependencePolynomial_pathGraph_four`,
  `SimpleGraph.reverse_natIndependencePolynomial_pathGraph_four`.
-/

public section

open scoped Polynomial

/-! ### 1. Degree and Reflection of Sums in `ℕ[X]` -/

namespace Polynomial

/-- Adding a polynomial of smaller or equal natural degree in `ℕ[X]` cannot cancel the leading
term, so `(p + q).natDegree = p.natDegree`. -/
theorem natDegree_add_eq_left_of_natDegree_le {p q : ℕ[X]} (hle : q.natDegree ≤ p.natDegree) :
    (p + q).natDegree = p.natDegree := by
  refine le_antisymm ((natDegree_add_le p q).trans (Nat.max_eq_left hle).le) ?_
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_add]
    have hlead : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
    omega

/-- Almost-additivity of `Polynomial.reverse` on `ℕ[X]`: when `q.natDegree ≤ p.natDegree`,
`(p + q).reverse = p.reverse + X ^ (p.natDegree - q.natDegree) * q.reverse`. -/
theorem reverse_add_of_natDegree_le {p q : ℕ[X]} (hle : q.natDegree ≤ p.natDegree) :
    (p + q).reverse = p.reverse + Polynomial.X ^ (p.natDegree - q.natDegree) * q.reverse := by
  rw [reverse, natDegree_add_eq_left_of_natDegree_le hle, reflect_add]
  have hq : reflect p.natDegree q = Polynomial.X ^ (p.natDegree - q.natDegree) * q.reverse := by
    have hmul := reflect_mul (1 : ℕ[X]) q (F := p.natDegree - q.natDegree) (G := q.natDegree)
      (by simp) le_rfl
    rwa [Nat.sub_add_cancel hle, one_mul, reflect_one, ← reverse] at hmul
  rw [← reverse, hq]

end Polynomial

/-! ### 2. Natural Independence Polynomial and General Properties -/

namespace SimpleGraph

open PaperLib.SimpleGraph

section General

variable {V W : Type*}

/-- The **natural independence polynomial** $I_{\mathbb{N}}(G; x) = \sum_{I \in \mathcal{I}(G)}
x^{|I|} \in \mathbb{N}[x]$ of a finite simple graph `G`. -/
@[expose]
noncomputable def natIndependencePolynomial [Fintype V] (G : SimpleGraph V) : ℕ[X] :=
  ∑ I ∈ G.indepFinsets, Polynomial.X ^ I.card

/-- Definitional unfolding of `SimpleGraph.natIndependencePolynomial`. -/
theorem natIndependencePolynomial_def [Fintype V] (G : SimpleGraph V) :
    G.natIndependencePolynomial = ∑ I ∈ G.indepFinsets, Polynomial.X ^ I.card := rfl

/-- Mapping `SimpleGraph.natIndependencePolynomial` along `Int.ofNatHom : ℕ →+* ℤ` recovers
`SimpleGraph.independencePolynomial`. -/
@[simp]
theorem map_intCast_natIndependencePolynomial [Fintype V] (G : SimpleGraph V) :
    G.natIndependencePolynomial.map Int.ofNatHom = G.independencePolynomial := by
  rw [natIndependencePolynomial_def, independencePolynomial_def, Polynomial.map_sum]
  simp

private lemma intOfNatHom_injective : Function.Injective Int.ofNatHom :=
  fun _ _ h ↦ Int.ofNat.inj h

/-- Size-stratified expansion $I_{\mathbb{N}}(G; x) = \sum_{i = 0}^{|V|} i_i(G)\,x^i$ of
`SimpleGraph.natIndependencePolynomial` in terms of `SimpleGraph.nIndepSetCount`. -/
theorem natIndependencePolynomial_eq_sum_indepSetCount [Fintype V] (G : SimpleGraph V) :
    G.natIndependencePolynomial =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C (G.nIndepSetCount i) * Polynomial.X ^ i := by
  apply Polynomial.map_injective Int.ofNatHom intOfNatHom_injective
  rw [map_intCast_natIndependencePolynomial, independencePolynomial_eq_sum_indepSetCount,
    Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Int.ofNatHom]

/-- The degree-`k` coefficient of `SimpleGraph.natIndependencePolynomial` is
`G.nIndepSetCount k`. -/
@[simp, grind =]
theorem coeff_natIndependencePolynomial [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.natIndependencePolynomial.coeff k = G.nIndepSetCount k := by
  apply intOfNatHom_injective
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff k) G.map_intCast_natIndependencePolynomial
  simpa [Int.ofNatHom] using h

/-- The constant coefficient `[x^0] I_ℕ(G; x)` is `1` (contributed by `∅`). -/
theorem coeff_zero_natIndependencePolynomial [Fintype V] (G : SimpleGraph V) :
    G.natIndependencePolynomial.coeff 0 = 1 := by
  simp

/-- `SimpleGraph.natIndependencePolynomial` is nonzero for every finite graph `G`. -/
theorem natIndependencePolynomial_ne_zero [Fintype V] (G : SimpleGraph V) :
    G.natIndependencePolynomial ≠ 0 := by
  intro h
  have hc := G.coeff_zero_natIndependencePolynomial
  rw [h, Polynomial.coeff_zero] at hc
  exact zero_ne_one hc

/-- The natural degree of `G.natIndependencePolynomial` equals the independence number
`G.indepNum`. -/
@[simp]
theorem natDegree_natIndependencePolynomial [Fintype V] (G : SimpleGraph V) :
    G.natIndependencePolynomial.natDegree = G.indepNum := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_natIndependencePolynomial, indepSetCount_eq_card_indepSetFinset,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    have hns := mem_indepSetFinset_iff.mp hs
    have hcard := hns.card_eq
    have hle := hns.isIndepSet.card_le_indepNum
    omega
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_natIndependencePolynomial, indepSetCount_eq_card_indepSetFinset]
    exact Finset.card_pos.mpr ⟨s, mem_indepSetFinset_iff.mpr hs⟩ |>.ne'

/-- Mapping `G.natIndependencePolynomial.reverse` along `Int.ofNatHom` yields
`G.independencePolynomial.reverse`. -/
@[simp]
theorem map_intCast_reverse_natIndependencePolynomial [Fintype V] (G : SimpleGraph V) :
    G.natIndependencePolynomial.reverse.map Int.ofNatHom = G.independencePolynomial.reverse := by
  rw [Polynomial.reverse, Polynomial.reverse, ← Polynomial.reflect_map,
    map_intCast_natIndependencePolynomial, natDegree_natIndependencePolynomial,
    natDegree_independencePolynomial_eq_indepNum]

/-- Because `G.natIndependencePolynomial` has constant term `1`, its polynomial reflection also has
natural degree `G.indepNum`. -/
@[simp]
theorem natDegree_reverse_natIndependencePolynomial [Fintype V] (G : SimpleGraph V) :
    G.natIndependencePolynomial.reverse.natDegree = G.indepNum := by
  have htrail : G.natIndependencePolynomial.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp))
  rw [Polynomial.reverse_natDegree, htrail, Nat.sub_zero, natDegree_natIndependencePolynomial]

/-- Because `G.independencePolynomial` has constant term `1`, its polynomial reflection in `ℤ[X]`
has natural degree `G.indepNum`. -/
@[simp]
theorem natDegree_reverse_independencePolynomial [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial.reverse.natDegree = G.indepNum := by
  rw [← map_intCast_reverse_natIndependencePolynomial,
    Polynomial.natDegree_map_eq_of_injective intOfNatHom_injective,
    natDegree_reverse_natIndependencePolynomial]

/-- Isomorphic finite graphs have identical natural independence polynomials. -/
theorem Iso.natIndependencePolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.natIndependencePolynomial = H.natIndependencePolynomial := by
  apply Polynomial.map_injective Int.ofNatHom intOfNatHom_injective
  rw [map_intCast_natIndependencePolynomial, map_intCast_natIndependencePolynomial,
    e.independencePolynomial_eq]

/-- On an empty vertex type, `SimpleGraph.natIndependencePolynomial` equals `1`. -/
@[simp]
theorem natIndependencePolynomial_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.natIndependencePolynomial = 1 := by
  apply Polynomial.map_injective Int.ofNatHom intOfNatHom_injective
  simp

/-- Multiplicativity of `SimpleGraph.natIndependencePolynomial` across binary disjoint sums
`G ⊕g H`. -/
@[simp]
theorem natIndependencePolynomial_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).natIndependencePolynomial =
      G.natIndependencePolynomial * H.natIndependencePolynomial := by
  apply Polynomial.map_injective Int.ofNatHom intOfNatHom_injective
  rw [map_intCast_natIndependencePolynomial, Polynomial.map_mul,
    map_intCast_natIndependencePolynomial, map_intCast_natIndependencePolynomial,
    independencePolynomial_sum]

end General

/-! ### 3. Vertex and Closed-Neighborhood Deletion Recurrence -/

section DeletionRecurrence

variable {V : Type*}

private def subtypeNeEmbIndep (v : V) : {w : V // w ≠ v} ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private def closedNeighborComplEmbIndep (G : SimpleGraph V) (v : V) :
    {w : V // w ∉ G.closedNeighborSet v} ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private lemma notMem_map_subtypeNeEmbIndep {v : V} (T : Finset {w : V // w ≠ v}) :
    v ∉ T.map (subtypeNeEmbIndep v) := by
  simp only [Finset.mem_map, subtypeNeEmbIndep, Function.Embedding.coeFn_mk, not_exists, not_and]
  rintro ⟨w, hw⟩ _ heq
  exact hw heq

private lemma notMem_map_closedNeighborComplEmbIndep {G : SimpleGraph V} {v : V}
    (U : Finset {w : V // w ∉ G.closedNeighborSet v}) :
    v ∉ U.map (closedNeighborComplEmbIndep G v) := by
  simp only [Finset.mem_map, closedNeighborComplEmbIndep, Function.Embedding.coeFn_mk, not_exists,
    not_and]
  rintro ⟨w, hw⟩ _ heq
  exact hw (heq ▸ G.self_mem_closedNeighborSet v)

/-- **Gutman–Harary / Arocha vertex and closed-neighborhood deletion recurrence** in `ℕ[X]`: for
every finite graph `G` and vertex `v`,
$$I_{\mathbb{N}}(G; x) = I_{\mathbb{N}}(G - v; x) + x\,I_{\mathbb{N}}(G - N[v]; x).$$ -/
theorem natIndependencePolynomial_eq_deleteVertex_add [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype {w : V // w ≠ v}] [Fintype {w : V // w ∉ G.closedNeighborSet v}] :
    G.natIndependencePolynomial =
      (G.deleteVertex v).natIndependencePolynomial +
        Polynomial.X * (G.deleteClosedNeighborhood v).natIndependencePolynomial := by
  classical
  rw [natIndependencePolynomial_def, natIndependencePolynomial_def, natIndependencePolynomial_def,
    Finset.mul_sum]
  have hpart : G.indepFinsets =
      G.indepFinsets.filter (fun I ↦ v ∉ I) ∪ G.indepFinsets.filter (fun I ↦ v ∈ I) := by
    ext I
    by_cases hv : v ∈ I <;> simp [hv]
  have hdisj : Disjoint (G.indepFinsets.filter fun I ↦ v ∉ I)
      (G.indepFinsets.filter fun I ↦ v ∈ I) :=
    Finset.disjoint_filter.mpr fun _ _ hnot hmem ↦ hnot hmem
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine (Finset.sum_bij (fun T _ ↦ T.map (subtypeNeEmbIndep v)) ?_ ?_ ?_ ?_).symm
    · intro T hT
      have hTind := ((G.deleteVertex v).mem_indepFinsets T).mp hT
      refine Finset.mem_filter.mpr ⟨(G.mem_indepFinsets _).mpr ?_,
        notMem_map_subtypeNeEmbIndep T⟩
      intro a ha b hb hab hadj
      rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
      exact hTind hx hy (fun h ↦ hab (congrArg Subtype.val h)) hadj
    · intro T₁ _ T₂ _ heq
      exact Finset.map_injective (subtypeNeEmbIndep v) heq
    · intro I hI
      obtain ⟨hIind, hvI⟩ := Finset.mem_filter.mp hI
      have hGind := (G.mem_indepFinsets I).mp hIind
      refine ⟨I.preimage (subtypeNeEmbIndep v) (subtypeNeEmbIndep v).injective.injOn, ?_, ?_⟩
      · rw [mem_indepFinsets]
        intro x hx y hy hxy hadj
        exact hGind (by simpa [subtypeNeEmbIndep] using hx)
          (by simpa [subtypeNeEmbIndep] using hy) (Subtype.coe_ne_coe.mpr hxy) hadj
      · ext w
        by_cases hwv : w = v
        · subst hwv
          exact iff_of_false (notMem_map_subtypeNeEmbIndep _) hvI
        · simp [subtypeNeEmbIndep, hwv]
    · intro T _
      rw [Finset.card_map]
  · refine (Finset.sum_bij
      (fun U _ ↦ insert v (U.map (closedNeighborComplEmbIndep G v))) ?_ ?_ ?_ ?_).symm
    · intro U hU
      have hUind := ((G.deleteClosedNeighborhood v).mem_indepFinsets U).mp hU
      refine Finset.mem_filter.mpr ⟨(G.mem_indepFinsets _).mpr ?_, Finset.mem_insert_self _ _⟩
      intro a ha b hb hab hadj
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha'
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
        · exact hab rfl
        · rcases Finset.mem_map.mp hb' with ⟨y, _, rfl⟩
          exact y.2 ((G.mem_closedNeighborSet a y.1).mpr (Or.inr hadj))
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
        · rcases Finset.mem_map.mp ha' with ⟨x, _, rfl⟩
          exact x.2 ((G.mem_closedNeighborSet b x.1).mpr (Or.inr hadj.symm))
        · rcases Finset.mem_map.mp ha' with ⟨x, hx, rfl⟩
          rcases Finset.mem_map.mp hb' with ⟨y, hy, rfl⟩
          exact hUind hx hy (fun h ↦ hab (congrArg Subtype.val h)) hadj
    · intro U₁ _ U₂ _ heq
      apply Finset.map_injective (closedNeighborComplEmbIndep G v)
      ext w
      by_cases hwv : w = v
      · subst hwv
        exact iff_of_false (notMem_map_closedNeighborComplEmbIndep _)
          (notMem_map_closedNeighborComplEmbIndep _)
      · have hiff := Finset.ext_iff.mp heq w
        simpa [hwv] using hiff
    · intro I hI
      obtain ⟨hIind, hvI⟩ := Finset.mem_filter.mp hI
      have hGind := (G.mem_indepFinsets I).mp hIind
      let f := closedNeighborComplEmbIndep G v
      refine ⟨(I.erase v).preimage f f.injective.injOn, ?_, ?_⟩
      · rw [mem_indepFinsets]
        intro x hx y hy hxy hadj
        have hx' : x.1 ∈ I.erase v := Finset.mem_preimage.mp (Finset.mem_coe.mp hx)
        have hy' : y.1 ∈ I.erase v := Finset.mem_preimage.mp (Finset.mem_coe.mp hy)
        exact hGind (Finset.erase_subset v I hx') (Finset.erase_subset v I hy')
          (Subtype.coe_ne_coe.mpr hxy) hadj
      · ext w
        by_cases hwv : w = v
        · subst hwv
          simp [hvI]
        · simp only [Finset.mem_insert, hwv, false_or, Finset.mem_map, Finset.mem_preimage,
            Finset.mem_erase, f, closedNeighborComplEmbIndep, Function.Embedding.coeFn_mk]
          refine ⟨fun ⟨⟨_u, _⟩, ⟨_, huI⟩, huw⟩ ↦ huw ▸ huI, fun hwI ↦ ?_⟩
          have hnadj : ¬ G.Adj v w := hGind hvI hwI (Ne.symm hwv)
          have hnotcl : w ∉ G.closedNeighborSet v := by
            rw [mem_closedNeighborSet]
            exact not_or.mpr ⟨hwv, hnadj⟩
          exact ⟨⟨w, hnotcl⟩, ⟨hwv, hwI⟩, rfl⟩
    · intro U _
      rw [Finset.card_insert_of_notMem (notMem_map_closedNeighborComplEmbIndep U),
        Finset.card_map, pow_succ']

end DeletionRecurrence

/-! ### 4. Path Graph Independence Polynomials and Reflections -/

section PathGraph

/-- The natural independence polynomial of the empty path graph `pathGraph 0` is `1`. -/
theorem natIndependencePolynomial_pathGraph_zero :
    (pathGraph 0).natIndependencePolynomial = 1 :=
  natIndependencePolynomial_isEmpty (pathGraph 0)

/-- The natural independence polynomial of `pathGraph 1` is `1 + X`. -/
@[simp]
theorem natIndependencePolynomial_pathGraph_one :
    (pathGraph 1).natIndependencePolynomial = 1 + Polynomial.X := by
  have hset : (pathGraph 1).indepFinsets = {∅, {0}} := by
    ext I
    simp only [mem_indepFinsets, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, ?_⟩
    · by_cases h0 : (0 : Fin 1) ∈ I
      · right
        ext x
        fin_cases x
        simpa using h0
      · left
        ext x
        fin_cases x
        simpa using h0
    · rintro (rfl | rfl) <;> simp [IsIndepSet]
  rw [natIndependencePolynomial_def, hset, Finset.sum_pair (by decide)]
  simp

private def pathGraphSuccSuccDeleteZeroIso (n : ℕ) :
    (pathGraph (n + 2)).deleteVertex 0 ≃g pathGraph (n + 1) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.val - 1, by
        have _hx0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
        omega⟩
      invFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; apply Fin.ext
        have hx0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
        dsimp only [Fin.val_succ]
        omega
      right_inv := fun i ↦ by
        apply Fin.ext
        dsimp only [Fin.val_succ]
        omega }
  map_rel_iff' {x y} := by
    have hx0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
    have hy0 : y.1.val ≠ 0 := fun h ↦ y.2 (Fin.ext h)
    simp only [Equiv.coe_fn_mk, pathGraph_adj, deleteVertex_adj]
    omega

private def pathGraphSuccSuccDeleteClosedZeroIso (n : ℕ) :
    (pathGraph (n + 2)).deleteClosedNeighborhood 0 ≃g pathGraph n where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.val - 2, by
        have hx2 : 2 ≤ x.1.val := by
          by_contra hlt
          apply x.2
          rw [mem_closedNeighborSet, Fin.ext_iff, pathGraph_adj, Fin.val_zero]
          omega
        omega⟩
      invFun := fun i ↦ ⟨⟨i.val + 2, by omega⟩, fun h ↦ by
        rw [mem_closedNeighborSet, Fin.ext_iff, pathGraph_adj, Fin.val_zero] at h
        dsimp only at h
        omega⟩
      left_inv := fun x ↦ by
        have hx2 : 2 ≤ x.1.val := by
          by_contra hlt
          apply x.2
          rw [mem_closedNeighborSet, Fin.ext_iff, pathGraph_adj, Fin.val_zero]
          omega
        apply Subtype.ext; apply Fin.ext
        dsimp only
        omega
      right_inv := fun i ↦ by
        apply Fin.ext
        dsimp only
        omega }
  map_rel_iff' {x y} := by
    have hx2 : 2 ≤ x.1.val := by
      by_contra hlt
      apply x.2
      rw [mem_closedNeighborSet, Fin.ext_iff, pathGraph_adj, Fin.val_zero]
      omega
    have hy2 : 2 ≤ y.1.val := by
      by_contra hlt
      apply y.2
      rw [mem_closedNeighborSet, Fin.ext_iff, pathGraph_adj, Fin.val_zero]
      omega
    simp only [Equiv.coe_fn_mk, pathGraph_adj, deleteClosedNeighborhood_adj]
    omega

/-- Two-term Fibonacci-type recurrence for `SimpleGraph.natIndependencePolynomial` on path graphs:
$$I_{\mathbb{N}}(P_{n+2}; x) = I_{\mathbb{N}}(P_{n+1}; x) + x\,I_{\mathbb{N}}(P_n; x).$$ -/
theorem natIndependencePolynomial_pathGraph_succ_succ (n : ℕ) :
    (pathGraph (n + 2)).natIndependencePolynomial =
      (pathGraph (n + 1)).natIndependencePolynomial +
        Polynomial.X * (pathGraph n).natIndependencePolynomial := by
  classical
  rw [(pathGraph (n + 2)).natIndependencePolynomial_eq_deleteVertex_add 0,
    (pathGraphSuccSuccDeleteZeroIso n).natIndependencePolynomial_eq,
    (pathGraphSuccSuccDeleteClosedZeroIso n).natIndependencePolynomial_eq]

/-- The natural degree of `(pathGraph n).natIndependencePolynomial` is `(n + 1) / 2`. -/
theorem natDegree_natIndependencePolynomial_pathGraph (n : ℕ) :
    (pathGraph n).natIndependencePolynomial.natDegree = (n + 1) / 2 := by
  rw [natDegree_natIndependencePolynomial, indepNum_pathGraph]

/-- Coefficients of the reflected independence polynomial of an even-order path graph `P_{2k}`:
for all `k j : ℕ`,
$$[x^j]\,R[I_{\mathbb{N}}(P_{2k}; x)] = \binom{k + j + 1}{2j + 1}.$$ -/
theorem coeff_reverse_natIndependencePolynomial_pathGraph_even (k j : ℕ) :
    (pathGraph (2 * k)).natIndependencePolynomial.reverse.coeff j =
      (k + j + 1).choose (2 * j + 1) := by
  have hdeg : (pathGraph (2 * k)).natIndependencePolynomial.natDegree = k := by
    rw [natDegree_natIndependencePolynomial_pathGraph]
    omega
  by_cases hjk : j ≤ k
  · rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hjk, coeff_natIndependencePolynomial,
      indepSetCount_pathGraph]
    have h1 : 2 * k + 1 - (k - j) = k + j + 1 := by omega
    have h2 : k - j = (k + j + 1) - (2 * j + 1) := by omega
    rw [h1, h2, Nat.choose_symm (by omega)]
  · have hlt : (pathGraph (2 * k)).natIndependencePolynomial.reverse.natDegree < j := by
      rw [natDegree_reverse_natIndependencePolynomial, indepNum_pathGraph]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
      Nat.choose_eq_zero_of_lt (by omega : k + j + 1 < 2 * j + 1)]

/-- Coefficients of the reflected independence polynomial of an odd-order path graph `P_{2k+1}`:
for all `k j : ℕ`,
$$[x^j]\,R[I_{\mathbb{N}}(P_{2k+1}; x)] = \binom{k + j + 1}{2j}.$$ -/
theorem coeff_reverse_natIndependencePolynomial_pathGraph_odd (k j : ℕ) :
    (pathGraph (2 * k + 1)).natIndependencePolynomial.reverse.coeff j =
      (k + j + 1).choose (2 * j) := by
  have hdeg : (pathGraph (2 * k + 1)).natIndependencePolynomial.natDegree = k + 1 := by
    rw [natDegree_natIndependencePolynomial_pathGraph]
    omega
  by_cases hjk : j ≤ k + 1
  · rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hjk, coeff_natIndependencePolynomial,
      indepSetCount_pathGraph]
    have h1 : 2 * k + 1 + 1 - (k + 1 - j) = k + j + 1 := by omega
    have h2 : k + 1 - j = (k + j + 1) - 2 * j := by omega
    rw [h1, h2, Nat.choose_symm (by omega)]
  · have hlt : (pathGraph (2 * k + 1)).natIndependencePolynomial.reverse.natDegree < j := by
      rw [natDegree_reverse_natIndependencePolynomial, indepNum_pathGraph]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
      Nat.choose_eq_zero_of_lt (by omega : k + j + 1 < 2 * j)]

/-- Polynomial expansion of the reflected independence polynomial of `pathGraph (2 * k)`:
$$R[I_{\mathbb{N}}(P_{2k}; x)] = \sum_{j = 0}^{k} \binom{k + j + 1}{2j + 1} x^j.$$ -/
theorem reverse_natIndependencePolynomial_pathGraph_even_eq_sum (k : ℕ) :
    (pathGraph (2 * k)).natIndependencePolynomial.reverse =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((k + j + 1).choose (2 * j + 1)) * Polynomial.X ^ j := by
  ext j
  rw [coeff_reverse_natIndependencePolynomial_pathGraph_even, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  by_cases hj : j < k + 1
  · simp [hj]
  · simp [hj, Nat.choose_eq_zero_of_lt (by omega : k + j + 1 < 2 * j + 1)]

/-- Polynomial expansion of the reflected independence polynomial of `pathGraph (2 * k + 1)`:
$$R[I_{\mathbb{N}}(P_{2k+1}; x)] = \sum_{j = 0}^{k + 1} \binom{k + j + 1}{2j} x^j.$$ -/
theorem reverse_natIndependencePolynomial_pathGraph_odd_eq_sum (k : ℕ) :
    (pathGraph (2 * k + 1)).natIndependencePolynomial.reverse =
      ∑ j ∈ Finset.range (k + 2),
        Polynomial.C ((k + j + 1).choose (2 * j)) * Polynomial.X ^ j := by
  ext j
  rw [coeff_reverse_natIndependencePolynomial_pathGraph_odd, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  by_cases hj : j < k + 2
  · simp [hj]
  · simp [hj, Nat.choose_eq_zero_of_lt (by omega : k + j + 1 < 2 * j)]

/-! ### 5. Explicit Evaluation on `P_4` -/

/-- Explicit evaluation on `pathGraph 4`: $I_{\mathbb{N}}(P_4; x) = 1 + 4x + 3x^2$. -/
theorem natIndependencePolynomial_pathGraph_four :
    (pathGraph 4).natIndependencePolynomial =
      1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  rw [natIndependencePolynomial_pathGraph_succ_succ 2,
    natIndependencePolynomial_pathGraph_succ_succ 1,
    natIndependencePolynomial_pathGraph_succ_succ 0,
    natIndependencePolynomial_pathGraph_one,
    natIndependencePolynomial_pathGraph_zero]
  ring

/-- Explicit evaluation on `pathGraph 4`: $R[I_{\mathbb{N}}(P_4; x)] = 3 + 4x + x^2$. -/
theorem reverse_natIndependencePolynomial_pathGraph_four :
    (pathGraph 4).natIndependencePolynomial.reverse =
      3 + 4 * Polynomial.X + Polynomial.X ^ 2 := by
  have h := reverse_natIndependencePolynomial_pathGraph_even_eq_sum 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty] at h
  have hc0 : Nat.choose 3 1 = 3 := by decide
  have hc1 : Nat.choose 4 3 = 4 := by decide
  have hc2 : Nat.choose 5 5 = 1 := by decide
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, hc0, hc1, hc2, map_ofNat, map_one] at h
  calc
    (pathGraph 4).natIndependencePolynomial.reverse =
        0 + 3 * Polynomial.X ^ 0 + 4 * Polynomial.X ^ 1 + 1 * Polynomial.X ^ 2 := h
    _ = 3 + 4 * Polynomial.X + Polynomial.X ^ 2 := by ring

end PathGraph

end SimpleGraph
