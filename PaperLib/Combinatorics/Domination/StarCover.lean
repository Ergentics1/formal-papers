module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.Hall.Finite

/-!
# Hall Matching Bounds, Spanning Star Covers, and Maximum Matching Sizes

Extremal comparisons between the domination number `SimpleGraph.dominationNumber`, the independence
number `SimpleGraph.indepNum`, and the maximum matching size `SimpleGraph.maxMatchingSize`,
Hall's external-neighbor matching and spanning star-forest covers for graphs without isolated
vertices, and additivity / canonical evaluations of `SimpleGraph.maxMatchingSize`.

## Main declarations

- **Independent domination bound**:
  `SimpleGraph.maximal_isIndepSet_iff_isIndepSet_and_isDominatingSet`,
  `SimpleGraph.dominationNumber_le_indepNum_of_fintype`.
- **Hall external-neighbor matching and spanning star-forest cover**:
  `SimpleGraph.HasNoIsolatedVertices.exists_adj_notMem_of_card_eq_dominationNumber`,
  `SimpleGraph.HasNoIsolatedVertices.card_le_card_finsetNeighborFinset_sdiff`,
  `SimpleGraph.HasNoIsolatedVertices.card_le_card_biUnion_neighborFinset_sdiff`,
  `SimpleGraph.HasNoIsolatedVertices.exists_injective_adj_notMem`,
  `SimpleGraph.HasNoIsolatedVertices.dominationNumber_le_maxMatchingSize`,
  `SimpleGraph.starGraphOptionFinIsoFin`,
  `SimpleGraph.HasNoIsolatedVertices.exists_spanning_sigmaGraph_starGraph`,
  `SimpleGraph.HasNoIsolatedVertices.exists_spanning_sigmaGraph_starGraph_option`.
- **Additivity, induced subadditivity, and canonical evaluations of `maxMatchingSize`**:
  `SimpleGraph.Embedding.maxMatchingSize_le`,
  `SimpleGraph.maxMatchingSize_bot`, `SimpleGraph.maxMatchingSize_of_subsingleton`,
  `SimpleGraph.maxMatchingSize_induce_le`,
  `SimpleGraph.maxMatchingSize_induce_add_le_of_disjoint`,
  `SimpleGraph.maxMatchingSize_induce_add_compl_le`,
  `SimpleGraph.maxMatchingSize_sum`, `SimpleGraph.maxMatchingSize_sigmaGraph`,
  `SimpleGraph.maxMatchingSize_starGraph`, `SimpleGraph.maxMatchingSize_starGraph_of_nontrivial`,
  `SimpleGraph.maxMatchingSize_starGraph_fin`, `SimpleGraph.maxMatchingSize_starGraph_option_fin`,
  `SimpleGraph.maxMatchingSize_completeBipartiteGraph`,
  `SimpleGraph.maxMatchingSize_pathGraph`, `SimpleGraph.maxMatchingSize_cycleGraph`,
  `SimpleGraph.maxMatchingSize_top`.
- **Sharpness and hypothesis-necessity witnesses**:
  `SimpleGraph.maxMatchingSize_lt_dominationNumber_bot_fin_two`,
  `SimpleGraph.dominationNumber_lt_maxMatchingSize_completeGraph_fin_four`,
  `SimpleGraph.dominationNumber_eq_maxMatchingSize_lt_indepNum_starGraph_fin_four`,
  `SimpleGraph.dominationNumber_eq_maxMatchingSize_pathGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Maximal Independent Sets and the Independent Domination Bound -/

section IndepDomination

variable {V : Type*}

private lemma isDominatingSet_of_maximal_isIndepSet {G : SimpleGraph V} {S : Set V}
    (hS : Maximal G.IsIndepSet S) : G.IsDominatingSet S := by
  refine isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_
  by_contra hno
  push Not at hno
  have hins : G.IsIndepSet (insert u S) := by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · exact hno b hb
    · exact fun hadj ↦ hno a ha hadj.symm
    · exact hS.prop ha hb hab
  exact hu (hS.le_of_ge hins (Set.subset_insert u S) (Set.mem_insert u S))

/-- A vertex subset of a simple graph is a maximal independent set if and only if it is both an
independent set and a dominating set. -/
theorem maximal_isIndepSet_iff_isIndepSet_and_isDominatingSet {G : SimpleGraph V} {S : Set V} :
    Maximal G.IsIndepSet S ↔ G.IsIndepSet S ∧ G.IsDominatingSet S := by
  refine ⟨fun hS ↦ ⟨hS.prop, isDominatingSet_of_maximal_isIndepSet hS⟩, fun ⟨hI, hD⟩ ↦ ?_⟩
  rw [isMaximalIndepSet_iff]
  refine ⟨hI, fun T hT hST u huT ↦ ?_⟩
  by_contra huS
  obtain ⟨v, hvS, huv⟩ := (isDominatingSet_iff.mp hD u).resolve_left huS
  exact hT huT (hST hvS) huv.ne huv

/-- The domination number of any finite simple graph is at most its independence number:
$\gamma(G) \le \alpha(G)$. -/
theorem dominationNumber_le_indepNum_of_fintype [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.indepNum := by
  obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
  exact (G.dominationNumber_le_of_isDominatingSet
    (isDominatingSet_of_maximal_isIndepSet (hS.isMaximalIndepSet S))).trans_eq
    (G.maximumIndepSet_card_eq_indepNum S hS)

end IndepDomination

/-! ### 2. Hall External-Neighbor Matching and Spanning Star-Forest Cover -/

section HallStarCover

variable {V : Type*}

private lemma card_le_maxMatchingSize_of_disjoint_edges {ι : Type*} [Fintype ι] [Fintype V]
    {G : SimpleGraph V} (u v : ι → V) (hadj : ∀ i, G.Adj (u i) (v i))
    (hdisj : ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (s(u i, v i) : Set V) (s(u j, v j) : Set V)) :
    Fintype.card ι ≤ G.maxMatchingSize := by
  let emb : ι ↪ Sym2 V :=
    ⟨fun i ↦ s(u i, v i), fun i j heq ↦ by
      by_contra hij
      have hmem : u i ∈ (s(u j, v j) : Set V) := by
        have h1 : s(u i, v i) = s(u j, v j) := heq
        rw [← h1]
        exact Sym2.mem_mk_left (u i) (v i)
      exact Set.disjoint_left.mp (hdisj hij) (Sym2.mem_mk_left (u i) (v i)) hmem⟩
  let M : Finset (Sym2 V) := Finset.univ.map emb
  have hM : G.IsMatchingSet (M : Set (Sym2 V)) := by
    rw [G.isMatchingSet_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨i, -, rfl⟩
      exact G.mem_edgeSet.mpr (hadj i)
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨i, -, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨j, -, rfl⟩
      exact hdisj fun hij ↦ hne (congrArg emb hij)
  simpa [M] using hM.card_le_maxMatchingSize

/-- In a finite graph without isolated vertices, every vertex of a minimum dominating set `D` has
at least one neighbor outside `D`. -/
theorem HasNoIsolatedVertices.exists_adj_notMem_of_card_eq_dominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) (hcard : D.card = G.dominationNumber)
    {v : V} (hv : v ∈ D) :
    ∃ w : V, w ∉ D ∧ G.Adj v w := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨w₀, hvw₀⟩ := hasNoIsolatedVertices_iff.mp hG v
  have hw₀D : w₀ ∈ D := by
    by_contra hw₀
    exact hno w₀ hw₀ hvw₀
  have hw₀_erase : w₀ ∈ D.erase v := Finset.mem_erase.mpr ⟨hvw₀.ne.symm, hw₀D⟩
  have hdom_erase : G.IsDominatingSet ((D.erase v : Finset V) : Set V) := by
    refine isDominatingSet_iff.mpr fun z ↦ or_iff_not_imp_left.mpr fun hz ↦ ?_
    rw [Finset.mem_coe, Finset.mem_erase, not_and_or, not_not] at hz
    rcases hz with rfl | hzD
    · exact ⟨w₀, Finset.mem_coe.mpr hw₀_erase, hvw₀⟩
    · obtain ⟨u, huD, hzu⟩ := (isDominatingSet_iff.mp hD z).resolve_left hzD
      have huv : u ≠ v := fun heq ↦ hno z hzD (heq ▸ hzu.symm)
      exact ⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv, huD⟩), hzu⟩
  have hle := G.dominationNumber_le_of_isDominatingSet hdom_erase
  have hlt : (D.erase v).card < D.card := Finset.card_erase_lt_of_mem hv
  omega

/-- Hall's marriage condition from any minimum dominating set `D` into `V \ D` in a finite graph
without isolated vertices, stated with `SimpleGraph.finsetNeighborFinset`. -/
theorem HasNoIsolatedVertices.card_le_card_finsetNeighborFinset_sdiff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) (hcard : D.card = G.dominationNumber)
    {S : Finset V} (hSD : S ⊆ D) :
    S.card ≤ (G.finsetNeighborFinset S \ D).card := by
  by_contra hlt
  push Not at hlt
  set T : Finset V := G.finsetNeighborFinset S \ D
  set D' : Finset V := (D \ S) ∪ T
  have hdom' : G.IsDominatingSet (D' : Set V) := by
    refine isDominatingSet_iff.mpr fun z ↦ or_iff_not_imp_left.mpr fun hz ↦ ?_
    have hz_not_sdiff : z ∉ D \ S := fun h ↦ hz (Finset.mem_coe.mpr (Finset.mem_union_left T h))
    have hz_not_T : z ∉ T := fun h ↦ hz (Finset.mem_coe.mpr (Finset.mem_union_right (D \ S) h))
    by_cases hzD : z ∈ D
    · have hzS : z ∈ S := by
        by_contra hzS
        exact hz_not_sdiff (Finset.mem_sdiff.mpr ⟨hzD, hzS⟩)
      obtain ⟨w, hwD, hzw⟩ :=
        hG.exists_adj_notMem_of_card_eq_dominationNumber hD hcard (hSD hzS)
      have hwT : w ∈ T := Finset.mem_sdiff.mpr
        ⟨(G.mem_finsetNeighborFinset S w).mpr ⟨z, hzS, hzw⟩, hwD⟩
      exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right (D \ S) hwT), hzw⟩
    · obtain ⟨u, huD, hzu⟩ := (isDominatingSet_iff.mp hD z).resolve_left hzD
      have huS : u ∉ S := fun huS ↦ hz_not_T <| Finset.mem_sdiff.mpr
        ⟨(G.mem_finsetNeighborFinset S z).mpr ⟨u, huS, hzu.symm⟩, hzD⟩
      exact ⟨u, Finset.mem_coe.mpr
        (Finset.mem_union_left T (Finset.mem_sdiff.mpr ⟨huD, huS⟩)), hzu⟩
  have hle := G.dominationNumber_le_of_isDominatingSet hdom'
  have hcard_D' : D'.card ≤ (D \ S).card + T.card := Finset.card_union_le (D \ S) T
  have hcard_sdiff : (D \ S).card + S.card = D.card := Finset.card_sdiff_add_card_eq_card hSD
  omega

/-- Hall's marriage condition from any minimum dominating set `D` into `V \ D` in a finite graph
without isolated vertices, stated directly with `(S.biUnion fun v ↦ G.neighborFinset v) \ D`. -/
theorem HasNoIsolatedVertices.card_le_card_biUnion_neighborFinset_sdiff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)] (hG : G.HasNoIsolatedVertices)
    {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) (hcard : D.card = G.dominationNumber)
    {S : Finset V} (hSD : S ⊆ D) :
    S.card ≤ ((S.biUnion fun v ↦ G.neighborFinset v) \ D).card := by
  rw [← G.finsetNeighborFinset_def S]
  exact hG.card_le_card_finsetNeighborFinset_sdiff hD hcard hSD

/-- In a finite graph without isolated vertices, every minimum dominating set `D` admits an
injective map `f : D → V` matching each `d : D` to an adjacent vertex `f d ∉ D`. -/
theorem HasNoIsolatedVertices.exists_injective_adj_notMem [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) (hcard : D.card = G.dominationNumber) :
    ∃ f : D → V, Function.Injective f ∧ ∀ d : D, f d ∉ D ∧ G.Adj d.1 (f d) := by
  classical
  let t : D → Finset V := fun d ↦ G.neighborFinset d.1 \ D
  have hHall : ∀ s : Finset D, s.card ≤ (s.biUnion t).card := fun s ↦ by
    let S : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSD : S ⊆ D := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨d, _, rfl⟩
      exact d.2
    have heq : s.biUnion t = G.finsetNeighborFinset S \ D := by
      ext w
      simp only [t, S, Finset.mem_biUnion, Finset.mem_sdiff, mem_neighborFinset,
        mem_finsetNeighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨d, hds, hadj, hwD⟩ ↦ ⟨⟨d.1, ⟨d, hds, rfl⟩, hadj⟩, hwD⟩,
        fun ⟨⟨_, ⟨d, hds, rfl⟩, hadj⟩, hwD⟩ ↦ ⟨d, hds, hadj, hwD⟩⟩
    rw [heq, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    exact hG.card_le_card_finsetNeighborFinset_sdiff hD hcard hSD
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  refine ⟨f, hfinj, fun d ↦ ?_⟩
  have hmem := hft d
  rw [Finset.mem_sdiff, mem_neighborFinset] at hmem
  exact ⟨hmem.2, hmem.1⟩

/-- In any finite simple graph without isolated vertices, the domination number is at most the
maximum matching size: $\gamma(G) \le \nu(G)$. -/
theorem HasNoIsolatedVertices.dominationNumber_le_maxMatchingSize [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.dominationNumber ≤ G.maxMatchingSize := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨f, hfinj, hf⟩ := hG.exists_injective_adj_notMem hD hcard
  have hle : Fintype.card D ≤ G.maxMatchingSize :=
    card_le_maxMatchingSize_of_disjoint_edges Subtype.val f (fun d ↦ (hf d).2) fun d₁ d₂ hne ↦ by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rw [SetLike.mem_coe, Sym2.mem_iff] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
      · exact hne (Subtype.ext h)
      · exact (hf d₂).1 (h ▸ d₁.2)
      · exact (hf d₁).1 (h.symm ▸ d₂.2)
      · exact hne (hfinj h)
  simpa [hcard] using hle

/-- Canonical graph isomorphism between the `n`-leaf star `starGraph (none : Option (Fin n))` and
`starGraph (0 : Fin (n + 1))`. -/
def starGraphOptionFinIsoFin (n : ℕ) :
    starGraph (none : Option (Fin n)) ≃g starGraph (0 : Fin (n + 1)) where
  toEquiv := (finSuccEquiv n).symm
  map_rel_iff' {x y} := by
    rcases x with _ | i <;> rcases y with _ | j <;>
      simp [starGraph_adj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

@[simp]
lemma starGraphOptionFinIsoFin_apply_none (n : ℕ) :
    starGraphOptionFinIsoFin n none = 0 := rfl

@[simp]
lemma starGraphOptionFinIsoFin_apply_some (n : ℕ) (i : Fin n) :
    starGraphOptionFinIsoFin n (some i) = i.succ := rfl

@[simp]
lemma starGraphOptionFinIsoFin_symm_apply_zero (n : ℕ) :
    (starGraphOptionFinIsoFin n).symm 0 = none := by
  simp [starGraphOptionFinIsoFin]

@[simp]
lemma starGraphOptionFinIsoFin_symm_apply_succ (n : ℕ) (i : Fin n) :
    (starGraphOptionFinIsoFin n).symm i.succ = some i := by
  simp [starGraphOptionFinIsoFin]

private noncomputable def starGraphIsoOptionFin {U : Type*} [Fintype U] (r : U) :
    starGraph r ≃g starGraph (none : Option (Fin (Fintype.card U - 1))) := by
  classical
  have hcard : Fintype.card {u : U // u ≠ r} = Fintype.card U - 1 := Fintype.card_subtype_compl _
  let e : {u : U // u ≠ r} ≃ Fin (Fintype.card U - 1) := Fintype.equivFinOfCardEq hcard
  refine
    { toFun := fun u ↦ if h : u = r then none else some (e ⟨u, h⟩)
      invFun := fun
        | none => r
        | some i => (e.symm i).1
      left_inv := fun u ↦ by
        by_cases h : u = r <;> simp [h]
      right_inv := fun x ↦ by
        rcases x with _ | i
        · simp
        · simp [(e.symm i).2]
      map_rel_iff' := fun {u v} ↦ by
        by_cases hu : u = r <;> by_cases hv : v = r <;>
          simp [hu, hv, Ne.symm, starGraph_adj] }

/-- **Spanning star-forest cover (`Option (Fin (m i))` model).** Every finite simple graph `G`
without isolated vertices admits a spanning subgraph `H ≤ G` isomorphic to an indexed disjoint
union of `G.dominationNumber` stars, each having at least one leaf (`1 ≤ m i`). -/
theorem HasNoIsolatedVertices.exists_spanning_sigmaGraph_starGraph_option [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    ∃ (m : Fin G.dominationNumber → ℕ) (H : SimpleGraph V),
      (∀ i, 1 ≤ m i) ∧ H ≤ G ∧
        Nonempty (H ≃g sigmaGraph fun i ↦ starGraph (none : Option (Fin (m i)))) := by
  classical
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨f, hfinj, hf⟩ := hG.exists_injective_adj_notMem hD hcard
  let c : V → D := fun v ↦
    if hv : v ∈ D then ⟨v, hv⟩
    else if hex : ∃ d : D, f d = v then hex.choose
    else ⟨((isDominatingSet_iff.mp hD v).resolve_left hv).choose,
      ((isDominatingSet_iff.mp hD v).resolve_left hv).choose_spec.1⟩
  have hc_coe : ∀ d : D, c d.1 = d := fun d ↦ by
    dsimp only [c]
    split_ifs with hv <;> first | rfl | exact absurd d.2 hv
  have hc_f : ∀ d : D, c (f d) = d := fun d ↦ by
    dsimp only [c]
    split_ifs with hv hex
    · exact absurd hv (hf d).1
    · exact hfinj hex.choose_spec
    · exact absurd ⟨d, rfl⟩ hex
  have hc_adj : ∀ v : V, v ≠ (c v).1 → G.Adj (c v).1 v := fun v hne ↦ by
    dsimp only [c] at hne ⊢
    split_ifs at hne ⊢ with hv hex
    · exact absurd rfl hne
    · generalize hd_eq : hex.choose = d₀
      have hfd : f d₀ = v := hd_eq ▸ hex.choose_spec
      rw [← hfd]
      exact (hf d₀).2
    · exact ((isDominatingSet_iff.mp hD v).resolve_left hv).choose_spec.2.symm
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ c u = c v ∧ u ≠ v ∧ (u = (c u).1 ∨ v = (c u).1)
      symm := ⟨fun u v ⟨hc, hne, hor⟩ ↦ ⟨hc.symm, hne.symm, hc ▸ hor.symm⟩⟩
      loopless := ⟨fun u ⟨_, hne, _⟩ ↦ hne rfl⟩ }
  have hHG : H ≤ G := by
    intro u v ⟨hcuv, hne, hor⟩
    rcases hor with hu | hv
    · have hvc : v ≠ (c v).1 := by
        rw [← hcuv, ← hu]
        exact hne.symm
      simpa [← hcuv, ← hu] using hc_adj v hvc
    · have huc : u ≠ (c u).1 := by
        rw [← hv]
        exact hne
      exact (hv ▸ hc_adj u huc).symm
  let W : D → Type _ := fun d ↦ {v : V // c v = d}
  let r : ∀ d : D, W d := fun d ↦ ⟨d.1, hc_coe d⟩
  let hiso₁ : sigmaGraph (fun d : D ↦ starGraph (r d)) ≃g H :=
    { toEquiv := Equiv.sigmaFiberEquiv c
      map_rel_iff' := by
        rintro ⟨d₁, ⟨u, hu⟩⟩ ⟨d₂, ⟨v, hv⟩⟩
        change H.Adj u v ↔
          (sigmaGraph fun d : D ↦ starGraph (r d)).Adj ⟨d₁, ⟨u, hu⟩⟩ ⟨d₂, ⟨v, hv⟩⟩
        rw [sigmaGraph_adj_mk]
        dsimp only [H, r]
        constructor
        · rintro ⟨hcuv, hne, hor⟩
          have hd : d₁ = d₂ := hu.symm.trans (hcuv.trans hv)
          subst hd
          refine ⟨rfl, starGraph_adj.mpr ⟨Subtype.coe_ne_coe.mp hne, ?_⟩⟩
          rw [hu] at hor
          exact hor.imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)
        · rintro ⟨rfl, hadj⟩
          rcases starGraph_adj.mp hadj with ⟨hne, hor⟩
          have hor' : u = d₁.1 ∨ v = d₁.1 :=
            hor.imp (congrArg Subtype.val) (congrArg Subtype.val)
          exact ⟨hu.trans hv.symm, Subtype.coe_ne_coe.mpr hne, hu.symm ▸ hor'⟩ }
  let eD : Fin G.dominationNumber ≃ D :=
    (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let m : Fin G.dominationNumber → ℕ := fun i ↦ Fintype.card (W (eD i)) - 1
  have hm : ∀ i : Fin G.dominationNumber, 1 ≤ m i := fun i ↦ by
    let d := eD i
    let x₁ : W d := r d
    let x₂ : W d := ⟨f d, hc_f d⟩
    have hne : x₁ ≠ x₂ := fun h ↦ by
      have hval : d.1 = f d := congrArg Subtype.val h
      exact (hf d).1 (hval ▸ d.2)
    have : Nontrivial (W d) := ⟨⟨x₁, x₂, hne⟩⟩
    have hgt : 1 < Fintype.card (W d) := Fintype.one_lt_card
    change 1 ≤ Fintype.card (W d) - 1
    omega
  let hiso₂ : sigmaGraph (fun d : D ↦ starGraph (r d)) ≃g
      sigmaGraph (fun i : Fin G.dominationNumber ↦ starGraph (none : Option (Fin (m i)))) :=
    sigmaGraphCongrIso eD.symm fun d ↦ by
      have heq : eD (eD.symm d) = d := eD.apply_symm_apply d
      have hm_eq : Fintype.card (W d) - 1 = m (eD.symm d) := by simp [m, heq]
      exact (starGraphIsoOptionFin (r d)).trans <|
        { toEquiv := Equiv.optionCongr (finCongr hm_eq)
          map_rel_iff' := fun {a b} ↦ by
            rcases a with _ | j <;> rcases b with _ | k <;> simp [starGraph_adj] }
  exact ⟨m, H, hm, hHG, ⟨hiso₁.symm.trans hiso₂⟩⟩

/-- **Spanning star-forest cover (`Fin (m i + 1)` model).** Every finite simple graph `G` without
isolated vertices admits a spanning subgraph `H ≤ G` isomorphic to an indexed disjoint union of
`G.dominationNumber` stars `starGraph (0 : Fin (m i + 1))` with `1 ≤ m i`. -/
theorem HasNoIsolatedVertices.exists_spanning_sigmaGraph_starGraph [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    ∃ (m : Fin G.dominationNumber → ℕ) (H : SimpleGraph V),
      (∀ i, 1 ≤ m i) ∧ H ≤ G ∧
        Nonempty (H ≃g sigmaGraph fun i ↦ starGraph (0 : Fin (m i + 1))) := by
  obtain ⟨m, H, hm, hHG, ⟨hiso⟩⟩ := hG.exists_spanning_sigmaGraph_starGraph_option
  refine ⟨m, H, hm, hHG, ⟨hiso.trans (sigmaGraphCongrIso (Equiv.refl _) fun i ↦
    starGraphOptionFinIsoFin (m i))⟩⟩

end HallStarCover

/-! ### 3. Disjoint-Union Additivity, Induced Subadditivity, and Canonical Evaluations -/

section MaxMatchingSize

variable {V W : Type*}

private lemma isMatchingSet_map_of_injective_adj {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : Function.Injective f) (hadj : ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (f u) (f v))
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    H.IsMatchingSet ((M.map ⟨Sym2.map f, Sym2.map.injective hf⟩ : Finset (Sym2 W)) :
      Set (Sym2 W)) := by
  rw [H.isMatchingSet_iff]
  have hM' := (G.isMatchingSet_iff (M : Set (Sym2 V))).mp hM
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ a b =>
    exact H.mem_edgeSet.mpr (hadj (G.mem_edgeSet.mp (hM'.1 he)))
  · intro x₁ hx₁ x₂ hx₂ hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx₁) with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx₂) with ⟨e₂, he₂, rfl⟩
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    have hd := Set.disjoint_left.mp
      (hM'.2 he₁ he₂ fun h ↦ hne (congrArg (Sym2.map f) h))
    simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, SetLike.mem_coe, Sym2.mem_iff] at hw₁ hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
    · exact hd (Sym2.mem_mk_left a₁ b₁) (hf h ▸ Sym2.mem_mk_left a₂ b₂)
    · exact hd (Sym2.mem_mk_left a₁ b₁) (hf h ▸ Sym2.mem_mk_right a₂ b₂)
    · exact hd (Sym2.mem_mk_right a₁ b₁) (hf h ▸ Sym2.mem_mk_left a₂ b₂)
    · exact hd (Sym2.mem_mk_right a₁ b₁) (hf h ▸ Sym2.mem_mk_right a₂ b₂)

private lemma add_maxMatchingSize_le_of_disjoint_hom {V₁ V₂ U : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype U]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {K : SimpleGraph U}
    {f₁ : V₁ → U} {f₂ : V₂ → U}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hadj₁ : ∀ ⦃a b : V₁⦄, G₁.Adj a b → K.Adj (f₁ a) (f₁ b))
    (hadj₂ : ∀ ⦃a b : V₂⦄, G₂.Adj a b → K.Adj (f₂ a) (f₂ b))
    (hdisj : ∀ (x : V₁) (y : V₂), f₁ x ≠ f₂ y) :
    G₁.maxMatchingSize + G₂.maxMatchingSize ≤ K.maxMatchingSize := by
  classical
  obtain ⟨M₁, hM₁, hcard₁⟩ := G₁.exists_isMatchingSet_card_eq_maxMatchingSize
  obtain ⟨M₂, hM₂, hcard₂⟩ := G₂.exists_isMatchingSet_card_eq_maxMatchingSize
  let i₁ : Sym2 V₁ ↪ Sym2 U := ⟨Sym2.map f₁, Sym2.map.injective hf₁⟩
  let i₂ : Sym2 V₂ ↪ Sym2 U := ⟨Sym2.map f₂, Sym2.map.injective hf₂⟩
  have hK₁ := isMatchingSet_map_of_injective_adj hf₁ hadj₁ hM₁
  have hK₂ := isMatchingSet_map_of_injective_adj hf₂ hadj₂ hM₂
  have hK₁' := (K.isMatchingSet_iff _).mp hK₁
  have hK₂' := (K.isMatchingSet_iff _).mp hK₂
  have hvdisj : ∀ e₁ ∈ M₁.map i₁, ∀ e₂ ∈ M₂.map i₂, Disjoint (e₁ : Set U) (e₂ : Set U) := by
    intro e₁ he₁ e₂ he₂
    rcases Finset.mem_map.mp he₁ with ⟨x₁, -, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨x₂, -, rfl⟩
    induction x₁ using Sym2.ind with | _ a₁ b₁ =>
    induction x₂ using Sym2.ind with | _ a₂ b₂ =>
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    simp only [i₁, i₂, Function.Embedding.coeFn_mk, Sym2.map_mk, SetLike.mem_coe,
      Sym2.mem_iff] at hu₁ hu₂
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with h | h <;> exact hdisj _ _ h
  have hmdisj : Disjoint (M₁.map i₁) (M₂.map i₂) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ u v =>
    exact Set.disjoint_left.mp (hvdisj s(u, v) he₁ s(u, v) he₂)
      (Sym2.mem_mk_left u v) (Sym2.mem_mk_left u v)
  let M : Finset (Sym2 U) := M₁.map i₁ ∪ M₂.map i₂
  have hM : K.IsMatchingSet (M : Set (Sym2 U)) := by
    rw [K.isMatchingSet_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with he₁ | he₂
      · exact hK₁'.1 he₁
      · exact hK₂'.1 he₂
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he₁) with he₁L | he₁R <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp he₂) with he₂L | he₂R
      · exact hK₁'.2 he₁L he₂L hne
      · exact hvdisj e₁ he₁L e₂ he₂R
      · exact (hvdisj e₂ he₂L e₁ he₁R).symm
      · exact hK₂'.2 he₁R he₂R hne
  calc
    G₁.maxMatchingSize + G₂.maxMatchingSize
        = (M₁.map i₁).card + (M₂.map i₂).card := by simp [hcard₁, hcard₂]
    _ = M.card := (Finset.card_union_of_disjoint hmdisj).symm
    _ ≤ K.maxMatchingSize := hM.card_le_maxMatchingSize

/-- Graph embeddings preserve matchings and therefore cannot decrease `maxMatchingSize`. -/
theorem Embedding.maxMatchingSize_le [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) :
    G.maxMatchingSize ≤ H.maxMatchingSize := by
  obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  have hH := isMatchingSet_map_of_injective_adj f.injective (fun _ _ hadj ↦ f.map_adj_iff.mpr hadj)
    hM
  simpa [hcard] using hH.card_le_maxMatchingSize

/-- The edgeless graph on any finite vertex type has maximum matching size `0`. -/
@[simp]
theorem maxMatchingSize_bot [Fintype V] : (⊥ : SimpleGraph V).maxMatchingSize = 0 :=
  Nat.eq_zero_of_le_zero <| maxMatchingSize_le_iff.mpr fun M hM ↦ by
    have hsub := ((⊥ : SimpleGraph V).isMatchingSet_iff (M : Set (Sym2 V))).mp hM |>.1
    have hempty : M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      simpa using hsub (Finset.mem_coe.mpr he)
    simp [hempty]

/-- Every graph on a subsingleton vertex type has maximum matching size `0`. -/
theorem maxMatchingSize_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    G.maxMatchingSize = 0 := by
  have h2 := G.two_mul_maxMatchingSize_le_card
  have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  omega

/-- Restricting to an induced subgraph does not increase `maxMatchingSize`. -/
theorem maxMatchingSize_induce_le [Fintype V] (G : SimpleGraph V) (S : Set V) [Fintype S] :
    (G.induce S).maxMatchingSize ≤ G.maxMatchingSize :=
  (Embedding.induce S).maxMatchingSize_le

/-- For disjoint vertex subsets `A` and `B`, the sum of maximum matching sizes on `G[A]` and
`G[B]` is at most `G.maxMatchingSize`. -/
theorem maxMatchingSize_induce_add_le_of_disjoint [Fintype V] (G : SimpleGraph V)
    {A B : Set V} [Fintype A] [Fintype B] (hAB : Disjoint A B) :
    (G.induce A).maxMatchingSize + (G.induce B).maxMatchingSize ≤ G.maxMatchingSize :=
  add_maxMatchingSize_le_of_disjoint_hom Subtype.val_injective Subtype.val_injective
    (fun _ _ h ↦ h) (fun _ _ h ↦ h) fun a b heq ↦
      Set.disjoint_left.mp hAB a.2 (heq ▸ b.2)

/-- For any vertex subset `S`, the sum of maximum matching sizes on `G[S]` and `G[Sᶜ]` is at most
`G.maxMatchingSize`. -/
theorem maxMatchingSize_induce_add_compl_le [Fintype V] (G : SimpleGraph V)
    (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)] :
    (G.induce S).maxMatchingSize + (G.induce (Sᶜ : Set V)).maxMatchingSize ≤ G.maxMatchingSize :=
  G.maxMatchingSize_induce_add_le_of_disjoint disjoint_compl_right

/-- Maximum matching size is additive across binary disjoint sums:
$\nu(G \oplus H) = \nu(G) + \nu(H)$. -/
@[simp]
theorem maxMatchingSize_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).maxMatchingSize = G.maxMatchingSize + H.maxMatchingSize := by
  refine le_antisymm ?_
    (add_maxMatchingSize_le_of_disjoint_hom Sum.inl_injective Sum.inr_injective
      (fun _ _ h ↦ sum_adj_inl.mpr h) (fun _ _ h ↦ sum_adj_inr.mpr h) fun _ _ ↦ Sum.inl_ne_inr)
  classical
  rw [maxMatchingSize_le_iff]
  intro M hM
  have hM' := ((G ⊕g H).isMatchingSet_iff (M : Set (Sym2 (V ⊕ W)))).mp hM
  let f₁ : Sym2 V → Sym2 (V ⊕ W) := Sym2.map Sum.inl
  let f₂ : Sym2 W → Sym2 (V ⊕ W) := Sym2.map Sum.inr
  have hf₁ : Function.Injective f₁ := Sym2.map.injective Sum.inl_injective
  have hf₂ : Function.Injective f₂ := Sym2.map.injective Sum.inr_injective
  let i₁ : Sym2 V ↪ Sym2 (V ⊕ W) := ⟨f₁, hf₁⟩
  let i₂ : Sym2 W ↪ Sym2 (V ⊕ W) := ⟨f₂, hf₂⟩
  let M₁ : Finset (Sym2 V) := M.preimage f₁ hf₁.injOn
  let M₂ : Finset (Sym2 W) := M.preimage f₂ hf₂.injOn
  have hdisj : Disjoint (M₁.map i₁) (M₂.map i₂) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_map.mp he₁ with ⟨x₁, -, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨x₂, -, heq⟩
    induction x₁ using Sym2.ind with | _ a₁ b₁ =>
    induction x₂ using Sym2.ind with | _ a₂ b₂ =>
    simp [i₁, i₂, f₁, f₂] at heq
  have hunion : M = M₁.map i₁ ∪ M₂.map i₂ := by
    ext e
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · induction e using Sym2.ind with | _ x y =>
      have hadj : (G ⊕g H).Adj x y := (G ⊕g H).mem_edgeSet.mp (hM'.1 he)
      rcases x with u | u <;> rcases y with v | v
      · exact Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨s(u, v), Finset.mem_preimage.mpr he, rfl⟩)
      · simp at hadj
      · simp at hadj
      · exact Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨s(u, v), Finset.mem_preimage.mpr he, rfl⟩)
    · rcases Finset.mem_union.mp he with he₁ | he₂
      · rcases Finset.mem_map.mp he₁ with ⟨x, hx, rfl⟩
        exact Finset.mem_preimage.mp hx
      · rcases Finset.mem_map.mp he₂ with ⟨x, hx, rfl⟩
        exact Finset.mem_preimage.mp hx
  have hM₁ : G.IsMatchingSet (M₁ : Set (Sym2 V)) := by
    rw [G.isMatchingSet_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      have he' : f₁ e ∈ M := Finset.mem_preimage.mp (Finset.mem_coe.mp he)
      induction e using Sym2.ind with | _ a b =>
      have hadj : (G ⊕g H).Adj (.inl a) (.inl b) := (G ⊕g H).mem_edgeSet.mp (hM'.1 he')
      exact G.mem_edgeSet.mpr (sum_adj_inl.mp hadj)
    · intro e₁ he₁ e₂ he₂ hne
      have he₁' : f₁ e₁ ∈ M := Finset.mem_preimage.mp (Finset.mem_coe.mp he₁)
      have he₂' : f₁ e₂ ∈ M := Finset.mem_preimage.mp (Finset.mem_coe.mp he₂)
      have hd := Set.disjoint_left.mp (hM'.2 he₁' he₂' (hf₁.ne hne))
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have h₁ : (Sum.inl v : V ⊕ W) ∈ (f₁ s(a₁, b₁) : Set (V ⊕ W)) := by
        rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> simp [f₁]
      have h₂ : (Sum.inl v : V ⊕ W) ∈ (f₁ s(a₂, b₂) : Set (V ⊕ W)) := by
        rcases Sym2.mem_iff.mp hv₂ with rfl | rfl <;> simp [f₁]
      exact hd h₁ h₂
  have hM₂ : H.IsMatchingSet (M₂ : Set (Sym2 W)) := by
    rw [H.isMatchingSet_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      have he' : f₂ e ∈ M := Finset.mem_preimage.mp (Finset.mem_coe.mp he)
      induction e using Sym2.ind with | _ a b =>
      have hadj : (G ⊕g H).Adj (.inr a) (.inr b) := (G ⊕g H).mem_edgeSet.mp (hM'.1 he')
      exact H.mem_edgeSet.mpr (sum_adj_inr.mp hadj)
    · intro e₁ he₁ e₂ he₂ hne
      have he₁' : f₂ e₁ ∈ M := Finset.mem_preimage.mp (Finset.mem_coe.mp he₁)
      have he₂' : f₂ e₂ ∈ M := Finset.mem_preimage.mp (Finset.mem_coe.mp he₂)
      have hd := Set.disjoint_left.mp (hM'.2 he₁' he₂' (hf₂.ne hne))
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have h₁ : (Sum.inr w : V ⊕ W) ∈ (f₂ s(a₁, b₁) : Set (V ⊕ W)) := by
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> simp [f₂]
      have h₂ : (Sum.inr w : V ⊕ W) ∈ (f₂ s(a₂, b₂) : Set (V ⊕ W)) := by
        rcases Sym2.mem_iff.mp hw₂ with rfl | rfl <;> simp [f₂]
      exact hd h₁ h₂
  calc
    M.card = (M₁.map i₁ ∪ M₂.map i₂).card := congrArg Finset.card hunion
    _ = M₁.card + M₂.card := by rw [Finset.card_union_of_disjoint hdisj, Finset.card_map,
      Finset.card_map]
    _ ≤ G.maxMatchingSize + H.maxMatchingSize :=
      Nat.add_le_add hM₁.card_le_maxMatchingSize hM₂.card_le_maxMatchingSize

/-- Maximum matching size is additive across finite indexed disjoint unions:
$\nu(\bigsqcup_i G_i) = \sum_i \nu(G_i)$. -/
@[simp]
theorem maxMatchingSize_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).maxMatchingSize = ∑ i : ι, (G i).maxMatchingSize := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (U : α → Type _) [∀ i, Fintype (U i)] (H : ∀ i, SimpleGraph (U i)),
        (sigmaGraph H).maxMatchingSize = ∑ i : α, (H i).maxMatchingSize)
    ?_ ?_ ?_ ι W G
  · intro α β _ e ih U _ H
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have heq := maxMatchingSize_congr (sigmaGraphCongrIso e fun i ↦
      (Iso.refl : H (e i) ≃g H (e i)))
    rw [← heq, ih (fun i ↦ U (e i)) (fun i ↦ H (e i))]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · intro U _ H
    simpa using maxMatchingSize_of_subsingleton (sigmaGraph H)
  · intro α _ ih U _ H
    rw [maxMatchingSize_congr (sigmaGraphOptionIso H), maxMatchingSize_sum,
      ih (fun i ↦ U (some i)) (fun i ↦ H (some i)), Fintype.sum_option]

/-- Maximum matching size of `starGraph r` on any finite vertex type `V`: `0` when `|V| ≤ 1` and
`1` when `2 ≤ |V|`. -/
theorem maxMatchingSize_starGraph [Fintype V] (r : V) :
    (starGraph r).maxMatchingSize = if Fintype.card V ≤ 1 then 0 else 1 := by
  split_ifs with hcard
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    exact maxMatchingSize_of_subsingleton (starGraph r)
  · refine le_antisymm ?_ ?_
    · refine maxMatchingSize_le_iff.mpr fun M hM ↦ Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
      have hsub := ((starGraph r).isMatchingSet_iff (M : Set (Sym2 V))).mp hM |>.1
      have hmem_r : ∀ {e : Sym2 V}, e ∈ M → r ∈ e := fun {e} he ↦ by
        induction e using Sym2.ind with | _ a b =>
        rcases (starGraph_adj.mp ((starGraph r).mem_edgeSet.mp (hsub he))).2 with ha | hb
        · rw [ha]; exact Sym2.mem_mk_left r b
        · rw [hb]; exact Sym2.mem_mk_right a r
      exact hM.eq_of_mem he₁ he₂ (hmem_r he₁) (hmem_r he₂)
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hvr⟩ := exists_ne r
      simpa using card_le_maxMatchingSize_of_disjoint_edges (fun _ : Unit ↦ r) (fun _ ↦ v)
        (fun _ ↦ starGraph_center_adj hvr.symm) fun _ _ hne ↦ absurd (Subsingleton.elim _ _) hne

/-- On any nontrivial finite vertex type, `starGraph r` has maximum matching size `1`. -/
theorem maxMatchingSize_starGraph_of_nontrivial [Fintype V] [Nontrivial V] (r : V) :
    (starGraph r).maxMatchingSize = 1 := by
  have hgt : 1 < Fintype.card V := Fintype.one_lt_card
  rw [maxMatchingSize_starGraph]
  split_ifs <;> omega

/-- Maximum matching size of the `n`-leaf star `starGraph (0 : Fin (n + 1))`. -/
@[simp]
theorem maxMatchingSize_starGraph_fin (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).maxMatchingSize = if n = 0 then 0 else 1 := by
  rw [maxMatchingSize_starGraph, Fintype.card_fin]
  split_ifs <;> omega

/-- Maximum matching size of the `n`-leaf star `starGraph (none : Option (Fin n))`. -/
@[simp]
theorem maxMatchingSize_starGraph_option_fin (n : ℕ) :
    (starGraph (none : Option (Fin n))).maxMatchingSize = if n = 0 then 0 else 1 := by
  rw [maxMatchingSize_congr (starGraphOptionFinIsoFin n), maxMatchingSize_starGraph_fin]

/-- Maximum matching size of a finite complete bipartite graph `completeBipartiteGraph α β`:
$\nu(K_{\alpha, \beta}) = \min(|\alpha|, |\beta|)$. -/
@[simp]
theorem maxMatchingSize_completeBipartiteGraph (α β : Type*) [Fintype α] [Fintype β] :
    (completeBipartiteGraph α β).maxMatchingSize = min (Fintype.card α) (Fintype.card β) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [le_min_iff]
    refine ⟨maxMatchingSize_le_iff.mpr fun M hM ↦ ?_,
      maxMatchingSize_le_iff.mpr fun M hM ↦ ?_⟩
    · have hsub := ((completeBipartiteGraph α β).isMatchingSet_iff _).mp hM |>.1
      have hex : ∀ e : M, ∃ a : α, (Sum.inl a : α ⊕ β) ∈ e.1 := fun e ↦ by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ x y =>
        have hadj : (completeBipartiteGraph α β).Adj x y :=
          (completeBipartiteGraph α β).mem_edgeSet.mp (hsub he)
        rcases x with a | b <;> rcases y with a' | b'
        · simp at hadj
        · exact ⟨a, Sym2.mem_mk_left _ _⟩
        · exact ⟨a', Sym2.mem_mk_right _ _⟩
        · simp at hadj
      choose φ hφ using hex
      have hφ_inj : Function.Injective φ := fun e₁ e₂ heq ↦ Subtype.ext <|
        hM.eq_of_mem e₁.2 e₂.2 (hφ e₁) (heq ▸ hφ e₂)
      simpa using Fintype.card_le_of_injective φ hφ_inj
    · have hsub := ((completeBipartiteGraph α β).isMatchingSet_iff _).mp hM |>.1
      have hex : ∀ e : M, ∃ b : β, (Sum.inr b : α ⊕ β) ∈ e.1 := fun e ↦ by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ x y =>
        have hadj : (completeBipartiteGraph α β).Adj x y :=
          (completeBipartiteGraph α β).mem_edgeSet.mp (hsub he)
        rcases x with a | b <;> rcases y with a' | b'
        · simp at hadj
        · exact ⟨b', Sym2.mem_mk_right _ _⟩
        · exact ⟨b, Sym2.mem_mk_left _ _⟩
        · simp at hadj
      choose ψ hψ using hex
      have hψ_inj : Function.Injective ψ := fun e₁ e₂ heq ↦ Subtype.ext <|
        hM.eq_of_mem e₁.2 e₂.2 (hψ e₁) (heq ▸ hψ e₂)
      simpa using Fintype.card_le_of_injective ψ hψ_inj
  · set k := min (Fintype.card α) (Fintype.card β)
    let eα := Fintype.equivFin α
    let eβ := Fintype.equivFin β
    let fα : Fin k ↪ α :=
      ⟨fun i ↦ eα.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left _ _)⟩,
        fun i j h ↦ Fin.ext <| Fin.mk.inj <| eα.symm.injective h⟩
    let fβ : Fin k ↪ β :=
      ⟨fun i ↦ eβ.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right _ _)⟩,
        fun i j h ↦ Fin.ext <| Fin.mk.inj <| eβ.symm.injective h⟩
    simpa using card_le_maxMatchingSize_of_disjoint_edges
      (fun i : Fin k ↦ (Sum.inl (fα i) : α ⊕ β)) (fun i ↦ Sum.inr (fβ i))
      (fun _ ↦ by simp) fun i j hij ↦ by
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        rw [SetLike.mem_coe, Sym2.mem_iff] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
        · exact hij (fα.injective (Sum.inl.inj h))
        · exact Sum.inl_ne_inr h
        · exact Sum.inr_ne_inl h
        · exact hij (fβ.injective (Sum.inr.inj h))

/-- Maximum matching size of the path graph `pathGraph n`: $\nu(P_n) = \lfloor n / 2 \rfloor$. -/
@[simp]
theorem maxMatchingSize_pathGraph (n : ℕ) : (pathGraph n).maxMatchingSize = n / 2 := by
  refine le_antisymm ?_ ?_
  · have h2 := (pathGraph n).two_mul_maxMatchingSize_le_card
    rw [Fintype.card_fin] at h2
    omega
  · set k := n / 2
    let u : Fin k → Fin n := fun i ↦ ⟨2 * i.1, by omega⟩
    let v : Fin k → Fin n := fun i ↦ ⟨2 * i.1 + 1, by omega⟩
    simpa using card_le_maxMatchingSize_of_disjoint_edges u v
      (fun _ ↦ pathGraph_adj.mpr (Or.inl rfl)) fun i j hij ↦ by
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        rw [SetLike.mem_coe, Sym2.mem_iff] at hx₁ hx₂
        apply hij
        apply Fin.ext
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
          · have hv := congrArg Fin.val h
            dsimp [u, v] at hv
            omega

/-- Maximum matching size of the cycle graph `cycleGraph n`: $\nu(C_n) = \lfloor n / 2 \rfloor$. -/
@[simp]
theorem maxMatchingSize_cycleGraph (n : ℕ) : (cycleGraph n).maxMatchingSize = n / 2 := by
  refine le_antisymm ?_ ?_
  · have h2 := (cycleGraph n).two_mul_maxMatchingSize_le_card
    rw [Fintype.card_fin] at h2
    omega
  · calc
      n / 2 = (pathGraph n).maxMatchingSize := (maxMatchingSize_pathGraph n).symm
      _ ≤ (cycleGraph n).maxMatchingSize := maxMatchingSize_mono pathGraph_le_cycleGraph

/-- Maximum matching size of the complete graph `⊤` on a finite vertex type `V`:
$\nu(K_V) = \lfloor |V| / 2 \rfloor$. -/
@[simp]
theorem maxMatchingSize_top [Fintype V] :
    (⊤ : SimpleGraph V).maxMatchingSize = Fintype.card V / 2 := by
  let e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    Iso.completeGraph (Fintype.equivFin V)
  rw [maxMatchingSize_congr e]
  refine le_antisymm ?_ ?_
  · have h2 := (⊤ : SimpleGraph (Fin (Fintype.card V))).two_mul_maxMatchingSize_le_card
    rw [Fintype.card_fin] at h2
    omega
  · calc
      Fintype.card V / 2 = (pathGraph (Fintype.card V)).maxMatchingSize :=
        (maxMatchingSize_pathGraph _).symm
      _ ≤ (⊤ : SimpleGraph (Fin (Fintype.card V))).maxMatchingSize :=
        maxMatchingSize_mono le_top

end MaxMatchingSize

/-! ### 4. Sharpness and Hypothesis-Necessity Witnesses -/

section Witnesses

/-- Hypothesis-necessity witness for
`SimpleGraph.HasNoIsolatedVertices.dominationNumber_le_maxMatchingSize`: on $\overline{K_2}$,
isolated vertices occur and $\nu(\overline{K_2}) = 0 < 2 = \gamma(\overline{K_2})$. -/
theorem maxMatchingSize_lt_dominationNumber_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).HasNoIsolatedVertices ∧
      (⊥ : SimpleGraph (Fin 2)).dominationNumber = 2 ∧
      (⊥ : SimpleGraph (Fin 2)).maxMatchingSize = 0 ∧
      (⊥ : SimpleGraph (Fin 2)).maxMatchingSize < (⊥ : SimpleGraph (Fin 2)).dominationNumber := by
  refine ⟨fun h ↦ ?_, dominationNumber_bot_fin_two, maxMatchingSize_bot, ?_⟩
  · obtain ⟨w, hadj⟩ := hasNoIsolatedVertices_iff.mp h 0
    exact (bot_adj 0 w).mp hadj
  · rw [dominationNumber_bot_fin_two, maxMatchingSize_bot]
    omega

/-- Strict inequality witness for `dominationNumber_le_maxMatchingSize` (and equality witness for
`dominationNumber_le_indepNum` with $\alpha < \nu$): on $K_4$, `HasNoIsolatedVertices` holds and
$\gamma(K_4) = 1 < 2 = \nu(K_4)$. -/
theorem dominationNumber_lt_maxMatchingSize_completeGraph_fin_four :
    (completeGraph (Fin 4)).HasNoIsolatedVertices ∧
      (completeGraph (Fin 4)).dominationNumber = 1 ∧
      (completeGraph (Fin 4)).maxMatchingSize = 2 ∧
      (completeGraph (Fin 4)).dominationNumber < (completeGraph (Fin 4)).maxMatchingSize := by
  have hnoiso : (completeGraph (Fin 4)).HasNoIsolatedVertices :=
    hasNoIsolatedVertices_iff.mpr fun v ↦ ⟨v + 1, by simp⟩
  have hdom : (completeGraph (Fin 4)).dominationNumber = 1 := by
    refine le_antisymm ?_ (completeGraph (Fin 4)).one_le_dominationNumber_of_nonempty
    refine (completeGraph (Fin 4)).dominationNumber_le_of_isDominatingSet (S := {0}) ?_
    refine isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_
    have hu0 : u ≠ 0 := by simpa using hu
    exact ⟨0, Finset.mem_singleton_self 0, hu0⟩
  have hmatch : (completeGraph (Fin 4)).maxMatchingSize = 2 := by
    change (⊤ : SimpleGraph (Fin 4)).maxMatchingSize = 2
    rw [maxMatchingSize_top, Fintype.card_fin]
  exact ⟨hnoiso, hdom, hmatch, by omega⟩

/-- Tightness witness for `dominationNumber_le_maxMatchingSize` and strictness witness for
`dominationNumber_le_indepNum` on the four-vertex claw $K_{1, 3}$ (`starGraph (0 : Fin 4)`):
$\gamma(K_{1, 3}) = \nu(K_{1, 3}) = 1 < 3 = \alpha(K_{1, 3})$. -/
theorem dominationNumber_eq_maxMatchingSize_lt_indepNum_starGraph_fin_four :
    (starGraph (0 : Fin 4)).HasNoIsolatedVertices ∧
      (starGraph (0 : Fin 4)).dominationNumber = 1 ∧
      (starGraph (0 : Fin 4)).maxMatchingSize = 1 ∧
      (starGraph (0 : Fin 4)).indepNum = 3 := by
  have hnoiso : (starGraph (0 : Fin 4)).HasNoIsolatedVertices :=
    hasNoIsolatedVertices_iff.mpr fun v ↦ by
      by_cases hv : v = 0
      · subst hv
        exact ⟨1, starGraph_center_adj (by decide)⟩
      · exact ⟨0, starGraph_center_adj' (Ne.symm hv)⟩
  have hdom : (starGraph (0 : Fin 4)).dominationNumber = 1 := by
    refine le_antisymm ?_ (starGraph (0 : Fin 4)).one_le_dominationNumber_of_nonempty
    refine (starGraph (0 : Fin 4)).dominationNumber_le_of_isDominatingSet (S := {0}) ?_
    refine isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_
    have hu0 : u ≠ 0 := by simpa using hu
    exact ⟨0, Finset.mem_singleton_self 0, starGraph_center_adj' hu0.symm⟩
  have hmatch : (starGraph (0 : Fin 4)).maxMatchingSize = 1 := by simp
  have hind : (starGraph (0 : Fin 4)).indepNum = 3 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨I, hI⟩ := (starGraph (0 : Fin 4)).maximumIndepSet_exists
      rw [← (starGraph (0 : Fin 4)).maximumIndepSet_card_eq_indepNum I hI]
      by_cases h0 : (0 : Fin 4) ∈ I
      · have hsub : I ⊆ {0} := fun x hx ↦ by
          by_contra hx0
          have hne : (0 : Fin 4) ≠ x := Ne.symm (by simpa using hx0)
          exact hI.isIndepSet h0 hx hne (starGraph_center_adj hne)
        have hle : I.card ≤ ({0} : Finset (Fin 4)).card := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
      · have hsub : I ⊆ ({0} : Finset (Fin 4))ᶜ := fun x hx ↦ by
          rw [Finset.mem_compl, Finset.mem_singleton]
          exact fun h ↦ h0 (h ▸ hx)
        have hle : I.card ≤ (({0} : Finset (Fin 4))ᶜ).card := Finset.card_le_card hsub
        have hc : (({0} : Finset (Fin 4))ᶜ).card = 3 := by decide
        omega
    · let L : Finset (Fin 4) := {1, 2, 3}
      have hL : (starGraph (0 : Fin 4)).IsIndepSet (L : Set (Fin 4)) := by
        intro a ha b hb hab
        fin_cases a <;> fin_cases b <;> simp_all [L, starGraph_adj]
      have hcard : L.card = 3 := by decide
      have hle := hL.card_le_indepNum
      rwa [hcard] at hle
  exact ⟨hnoiso, hdom, hmatch, hind⟩

/-- Simultaneous tightness witness on the four-vertex path $P_4$: `HasNoIsolatedVertices` holds and
$\gamma(P_4) = \nu(P_4) = \alpha(P_4) = 2$. -/
theorem dominationNumber_eq_maxMatchingSize_pathGraph_four :
    (pathGraph 4).HasNoIsolatedVertices ∧
      (pathGraph 4).dominationNumber = 2 ∧
      (pathGraph 4).maxMatchingSize = 2 ∧
      (pathGraph 4).indepNum = 2 := by
  have hnoiso : (pathGraph 4).HasNoIsolatedVertices :=
    hasNoIsolatedVertices_iff.mpr fun v ↦
      if hv : v.val = 0 then ⟨1, pathGraph_adj.mpr (Or.inl (by omega))⟩
      else ⟨⟨v.val - 1, by omega⟩, pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩
  have hmatch : (pathGraph 4).maxMatchingSize = 2 := maxMatchingSize_pathGraph 4
  have hdom : (pathGraph 4).dominationNumber = 2 := by
    refine le_antisymm (hnoiso.dominationNumber_le_maxMatchingSize.trans_eq hmatch) ?_
    obtain ⟨D, hD, hcard⟩ := (pathGraph 4).exists_isDominatingSet_card_eq_dominationNumber
    have hpos : 1 ≤ (pathGraph 4).dominationNumber :=
      (pathGraph 4).one_le_dominationNumber_of_nonempty
    rw [← hcard] at hpos ⊢
    by_contra hlt
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (show D.card = 1 by omega)
    rw [(pathGraph 4).isDominatingSet_iff] at hD
    have hnot : ∀ u : Fin 4, u ∉ ({v} : Finset (Fin 4)) → (pathGraph 4).Adj u v := fun u hu ↦ by
      obtain ⟨w, hw, hadj⟩ := (hD u).resolve_left hu
      rw [Finset.mem_coe, Finset.mem_singleton] at hw
      exact hw ▸ hadj
    fin_cases v
    · have hadj := hnot 3 (by simp); simp [pathGraph_adj] at hadj
    · have hadj := hnot 3 (by simp); simp [pathGraph_adj] at hadj
    · have hadj := hnot 0 (by simp); simp [pathGraph_adj] at hadj
    · have hadj := hnot 0 (by simp); simp [pathGraph_adj] at hadj
  have hind : (pathGraph 4).indepNum = 2 := by
    refine le_antisymm ?_ (hdom ▸ (pathGraph 4).dominationNumber_le_indepNum_of_fintype)
    obtain ⟨I, hI⟩ := (pathGraph 4).maximumIndepSet_exists
    rw [← (pathGraph 4).maximumIndepSet_card_eq_indepNum I hI]
    have hcard₁ : (I.filter fun x : Fin 4 ↦ x.val < 2).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haI, ha2⟩
        rcases Finset.mem_filter.mp hb with ⟨hbI, hb2⟩
        by_contra hab
        have hne : a.val ≠ b.val := Fin.val_ne_of_ne hab
        exact hI.isIndepSet haI hbI hab (pathGraph_adj.mpr (by omega))
    have hcard₂ : (I.filter fun x : Fin 4 ↦ ¬ x.val < 2).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haI, ha2⟩
        rcases Finset.mem_filter.mp hb with ⟨hbI, hb2⟩
        by_contra hab
        have hne : a.val ≠ b.val := Fin.val_ne_of_ne hab
        have ha4 := a.isLt; have hb4 := b.isLt
        exact hI.isIndepSet haI hbI hab (pathGraph_adj.mpr (by omega))
    have hunion : I = (I.filter fun x : Fin 4 ↦ x.val < 2) ∪
        (I.filter fun x : Fin 4 ↦ ¬ x.val < 2) := Finset.ext fun x ↦
      ⟨fun hxI ↦ if hx : x.val < 2 then
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, hx⟩)
        else
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, hx⟩),
       fun hx ↦ (Finset.mem_union.mp hx).elim
         (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1)⟩
    have hle := Finset.card_union_le
      (I.filter fun x : Fin 4 ↦ x.val < 2) (I.filter fun x : Fin 4 ↦ ¬ x.val < 2)
    rw [← hunion] at hle
    omega
  exact ⟨hnoiso, hdom, hmatch, hind⟩

end Witnesses

end SimpleGraph
