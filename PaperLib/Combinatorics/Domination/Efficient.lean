module

public import PaperLib.Combinatorics.Additive.MaximalSumFree
public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.GroupTheory.Complement

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Efficient and Efficient Open Domination, Subset Direct Sums, and Cayley Graphs

Theory of efficient dominating sets ($1$-perfect codes), efficient open dominating sets (total
$1$-perfect codes), subset direct sums in additive groups, setwise translation periodicity via
`AddAction.stabilizer`, Sands' coprime multiplier theorem, and efficient (open) domination on
Cayley and circulant graphs.

## Main declarations

- **Efficient and efficient open domination**: `IsEfficientDominatingSet`,
  `IsEfficientDominatingSet.isDominatingSet`, `Iso.isEfficientDominatingSet_image_iff`,
  `isEfficientDominatingSet_iff_existsUnique_closedNeighborSet`,
  `decidableIsEfficientDominatingSetCoe`, `isEfficientDominatingSet_bot_univ`,
  `isEfficientDominatingSet_top_singleton`,
  `card_eq_of_isEfficientDominatingSet_of_isRegularOfDegree`,
  `isEfficientDominatingSet_cycleGraph_three_singleton_zero`,
  `not_isEfficientDominatingSet_cycleGraph_three_pair`,
  `not_isEfficientDominatingSet_cycleGraph_four_zero_two`, `IsEfficientOpenDominatingSet`,
  `IsEfficientOpenDominatingSet.isDominatingSet`, `Iso.isEfficientOpenDominatingSet_image_iff`,
  `decidableIsEfficientOpenDominatingSetCoe`,
  `card_eq_of_isEfficientOpenDominatingSet_of_isRegularOfDegree`,
  `IsEfficientOpenDominatingSet.existsUnique_mem_edgesWithin`,
  `IsEfficientOpenDominatingSet.isMatchingSet_edgesWithin`,
  `IsEfficientOpenDominatingSet.isRegularOfDegree_induce_one`,
  `IsEfficientOpenDominatingSet.even_card`, `isEfficientOpenDominatingSet_cycleGraph_four_zero_one`,
  `not_isEfficientOpenDominatingSet_cycleGraph_four_zero_two`.
- **Subset direct sums and translation stabilizers**: `IsComplement.symm_set`,
  `isComplement_comm_set`, `IsComplement.add_singleton_right`, `IsComplement.add_singleton_left`,
  `isComplement_iff_add_eq_and_sub_inter`, `isComplement_iff_add_eq_and_ncard_mul`,
  `isComplement_coe_iff_add_eq_and_card_mul`, `isComplement_iff_sub_inter_and_ncard_mul`,
  `isComplement_coe_iff_sub_inter_and_card_mul`, `IsComplement.univ_pi`,
  `isComplement_univ_pi_iff`, `Set.IsMulPeriodic`, `Set.IsAddPeriodic`,
  `Set.isMulPeriodic_iff_not_isMulAperiodic`, `Set.isAddPeriodic_iff_not_isAddAperiodic`,
  `MulAction.coe_stabilizer_subset_of_one_mem`, `AddAction.coe_stabilizer_subset_of_zero_mem`,
  `image_mk_add_coe`, `isComplement_iff_quotient_of_le_stabilizer`,
  `isComplement_iff_quotient_stabilizer`, `IsComplement.zsmul_left`,
  `IsComplement.injOn_zsmul_left`, `IsComplement.zsmul_right`, `IsComplement.injOn_zsmul_right`.
- **Cayley and circulant graph bridges**: `addCayley_eq_circulantGraph`, `addCayley_adj_of_symm`,
  `circulantGraph_adj_of_symm`, `isRegularOfDegree_addCayley`, `isRegularOfDegree_circulantGraph`,
  `isEfficientDominatingSet_addCayley_iff_isComplement`,
  `isEfficientDominatingSet_circulantGraph_iff_isComplement`,
  `isEfficientOpenDominatingSet_addCayley_iff_isComplement`,
  `isEfficientOpenDominatingSet_circulantGraph_iff_isComplement`.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Efficient Dominating Sets and Efficient Open Dominating Sets -/

namespace SimpleGraph

section EfficientDomination

variable {V W : Type*}

private lemma existsUnique_mem_coe_iff_card_filter (D : Finset V) (P : V → Prop)
    [DecidablePred P] : (∃! d, d ∈ (D : Set V) ∧ P d) ↔ (D.filter P).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun ⟨d, ⟨hdD, hdP⟩, huniq⟩ ↦ ⟨d, Finset.ext fun x ↦ ?_⟩, fun ⟨d, hflt⟩ ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hxD, hxP⟩ ↦ huniq x ⟨hxD, hxP⟩, fun hxd ↦ hxd ▸ ⟨hdD, hdP⟩⟩
  · have hd := Finset.mem_filter.mp (hflt ▸ Finset.mem_singleton_self d)
    refine ⟨d, ⟨hd.1, hd.2⟩, fun x ⟨hxD, hxP⟩ ↦ ?_⟩
    have hx : x ∈ D.filter P := Finset.mem_filter.mpr ⟨hxD, hxP⟩
    rwa [hflt, Finset.mem_singleton] at hx

/-- A vertex set `D` is an **efficient dominating set** ($1$-perfect code) of `G` if `D` is an
independent set and every vertex outside `D` has a unique neighbor in `D`. -/
def IsEfficientDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsIndepSet D ∧ ∀ v, v ∉ D → ∃! d, d ∈ D ∧ G.Adj v d

lemma isEfficientDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    G.IsEfficientDominatingSet D = (G.IsIndepSet D ∧ ∀ v, v ∉ D → ∃! d, d ∈ D ∧ G.Adj v d) := rfl

@[grind =] lemma isEfficientDominatingSet_iff (G : SimpleGraph V) (D : Set V) :
    G.IsEfficientDominatingSet D ↔ G.IsIndepSet D ∧ ∀ v, v ∉ D → ∃! d, d ∈ D ∧ G.Adj v d :=
  Iff.rfl

/-- An efficient dominating set is independent. -/
lemma IsEfficientDominatingSet.isIndepSet {G : SimpleGraph V} {D : Set V}
    (hD : G.IsEfficientDominatingSet D) : G.IsIndepSet D := hD.1

/-- Every vertex outside an efficient dominating set `D` has a unique neighbor in `D`. -/
lemma IsEfficientDominatingSet.existsUnique_adj {G : SimpleGraph V} {D : Set V}
    (hD : G.IsEfficientDominatingSet D) {v : V} (hv : v ∉ D) : ∃! d, d ∈ D ∧ G.Adj v d := hD.2 v hv

/-- Every efficient dominating set is a dominating set. -/
theorem IsEfficientDominatingSet.isDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : G.IsEfficientDominatingSet D) : G.IsDominatingSet D :=
  isDominatingSet_iff.mpr fun _ ↦ or_iff_not_imp_left.mpr fun hv ↦ (hD.existsUnique_adj hv).exists

/-- `D` is an efficient dominating set of `G` iff every vertex `v` has a unique element of `D` in
its closed neighborhood `G.closedNeighborSet v`. -/
theorem isEfficientDominatingSet_iff_existsUnique_closedNeighborSet {G : SimpleGraph V}
    {D : Set V} :
    G.IsEfficientDominatingSet D ↔ ∀ v, ∃! d, d ∈ D ∧ d ∈ G.closedNeighborSet v := by
  refine ⟨fun ⟨hind, hex⟩ v ↦ ?_, fun h ↦ ⟨fun u hu w hw huw hadj ↦
    huw ((h u).unique ⟨hu, G.self_mem_closedNeighborSet u⟩
      ⟨hw, (G.mem_closedNeighborSet u w).mpr (Or.inr hadj)⟩), fun v hv ↦ ?_⟩⟩
  · by_cases hv : v ∈ D
    · refine ⟨v, ⟨hv, G.self_mem_closedNeighborSet v⟩, fun d ⟨hdD, hdN⟩ ↦ ?_⟩
      exact ((G.mem_closedNeighborSet v d).mp hdN).elim id fun hadj ↦
        False.elim (hind hv hdD (G.ne_of_adj hadj) hadj)
    · obtain ⟨d, ⟨hdD, hadj⟩, huniq⟩ := hex v hv
      refine ⟨d, ⟨hdD, (G.mem_closedNeighborSet v d).mpr (Or.inr hadj)⟩, fun d' ⟨hd'D, hd'N⟩ ↦ ?_⟩
      exact ((G.mem_closedNeighborSet v d').mp hd'N).elim (fun hdv ↦ absurd (hdv ▸ hd'D) hv)
        fun hadj' ↦ huniq d' ⟨hd'D, hadj'⟩
  · obtain ⟨d, ⟨hdD, hdN⟩, huniq⟩ := h v
    exact ((G.mem_closedNeighborSet v d).mp hdN).elim (fun hdv ↦ absurd (hdv ▸ hdD) hv)
      fun hadj ↦ ⟨d, ⟨hdD, hadj⟩, fun d' ⟨hd'D, hadj'⟩ ↦
        huniq d' ⟨hd'D, (G.mem_closedNeighborSet v d').mpr (Or.inr hadj')⟩⟩

/-- Graph isomorphisms preserve and reflect efficient dominating sets. -/
theorem Iso.isEfficientDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    H.IsEfficientDominatingSet (e '' D) ↔ G.IsEfficientDominatingSet D := by
  simp only [isEfficientDominatingSet_iff_existsUnique_closedNeighborSet]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨y, ⟨⟨d, hdD, rfl⟩, hyN⟩, huniq⟩ := h (e v)
    have hdN : d ∈ G.closedNeighborSet v := by
      have hyN' : e d ∈ e '' G.closedNeighborSet v := by rwa [e.image_closedNeighborSet]
      rcases hyN' with ⟨u, huN, hud⟩; exact e.injective hud ▸ huN
    refine ⟨d, ⟨hdD, hdN⟩, fun d' ⟨hd'D, hd'N⟩ ↦ e.injective (huniq (e d') ⟨⟨d', hd'D, rfl⟩, ?_⟩)⟩
    rw [← e.image_closedNeighborSet]; exact ⟨d', hd'N, rfl⟩
  · obtain ⟨d, ⟨hdD, hdN⟩, huniq⟩ := h (e.symm w)
    refine ⟨e d, ⟨⟨d, hdD, rfl⟩, ?_⟩, ?_⟩
    · have hmem : e d ∈ e '' G.closedNeighborSet (e.symm w) := ⟨d, hdN, rfl⟩
      rwa [e.image_closedNeighborSet, e.apply_symm_apply] at hmem
    · rintro _ ⟨⟨d', hd'D, rfl⟩, hd'N⟩; congr 1
      have hmem : e.symm (e d') ∈ e.symm '' H.closedNeighborSet w := ⟨e d', hd'N, rfl⟩
      rw [e.symm.image_closedNeighborSet, e.symm_apply_apply] at hmem
      exact huniq d' ⟨hd'D, hmem⟩

/-- Decidability of `IsEfficientDominatingSet` for a finset in a finite decidable graph. -/
instance decidableIsEfficientDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) : Decidable (G.IsEfficientDominatingSet (D : Set V)) :=
  decidable_of_iff' (∀ v : V, (D.filter fun d ↦ d = v ∨ G.Adj v d).card = 1) <| by
    rw [isEfficientDominatingSet_iff_existsUnique_closedNeighborSet]
    exact forall_congr' fun v ↦ by
      simpa only [mem_closedNeighborSet] using
        existsUnique_mem_coe_iff_card_filter D fun d ↦ d = v ∨ G.Adj v d

/-- The full vertex set `Set.univ` is an efficient dominating set of the edgeless graph `⊥`. -/
@[simp] lemma isEfficientDominatingSet_bot_univ :
    (⊥ : SimpleGraph V).IsEfficientDominatingSet Set.univ :=
  isEfficientDominatingSet_iff_existsUnique_closedNeighborSet.mpr fun v ↦
    ⟨v, by simp, fun _ hd ↦ by simpa using hd.2⟩

/-- Every singleton `{v}` is an efficient dominating set of the complete graph `⊤`. -/
@[simp] lemma isEfficientDominatingSet_top_singleton (v : V) :
    (⊤ : SimpleGraph V).IsEfficientDominatingSet {v} :=
  isEfficientDominatingSet_iff_existsUnique_closedNeighborSet.mpr fun _ ↦
    ⟨v, by simp, fun _ hd ↦ by simpa using hd.1⟩

/-- In a finite `k`-regular graph `G`, any efficient dominating finset `D` satisfies
`|V| = (k + 1) * |D|`. -/
theorem card_eq_of_isEfficientDominatingSet_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) {D : Finset V}
    (hD : G.IsEfficientDominatingSet (D : Set V)) : Fintype.card V = (k + 1) * D.card := by
  classical
  have huniq := isEfficientDominatingSet_iff_existsUnique_closedNeighborSet.mp hD
  let f : V → Finset V := fun d ↦ insert d (G.neighborFinset d)
  have hmem : ∀ d v : V, v ∈ f d ↔ d ∈ G.closedNeighborSet v := fun d v ↦ by
    simp [f, mem_closedNeighborSet, eq_comm, adj_comm]
  have huniv : D.biUnion f = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦ by
    obtain ⟨d, ⟨hdD, hdN⟩, -⟩ := huniq v
    exact Finset.mem_biUnion.mpr ⟨d, hdD, (hmem d v).mpr hdN⟩
  have hdisj : (D : Set V).PairwiseDisjoint f := fun d₁ hd₁ d₂ hd₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne ((huniq v).unique ⟨hd₁, (hmem d₁ v).mp hv₁⟩ ⟨hd₂, (hmem d₂ v).mp hv₂⟩)
  have hcard : ∀ d : V, (f d).card = k + 1 := fun d ↦ by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self d),
      G.card_neighborFinset_eq_degree d, hreg d]
  rw [← Finset.card_univ, ← huniv, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun d _ ↦ hcard d, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Positive witness: `{0}` is an efficient dominating set of `cycleGraph 3`. -/
theorem isEfficientDominatingSet_cycleGraph_three_singleton_zero :
    (cycleGraph 3).IsEfficientDominatingSet (({0} : Finset (Fin 3)) : Set (Fin 3)) := by decide

/-- Negative witness: `{0, 1}` is not an efficient dominating set of `cycleGraph 3`. -/
theorem not_isEfficientDominatingSet_cycleGraph_three_pair :
    ¬ (cycleGraph 3).IsEfficientDominatingSet (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by decide

/-- Negative witness: `{0, 2}` is not an efficient dominating set of `cycleGraph 4`. -/
theorem not_isEfficientDominatingSet_cycleGraph_four_zero_two :
    ¬ (cycleGraph 4).IsEfficientDominatingSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by decide

/-- A vertex set `D` is an **efficient open dominating set** (total $1$-perfect code) of `G` if
every vertex in `G` has a unique open neighbor in `D`. -/
def IsEfficientOpenDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v, ∃! d, d ∈ D ∧ G.Adj v d

lemma isEfficientOpenDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    G.IsEfficientOpenDominatingSet D = ∀ v, ∃! d, d ∈ D ∧ G.Adj v d := rfl

@[grind =] lemma isEfficientOpenDominatingSet_iff (G : SimpleGraph V) (D : Set V) :
    G.IsEfficientOpenDominatingSet D ↔ ∀ v, ∃! d, d ∈ D ∧ G.Adj v d := Iff.rfl

/-- Every efficient open dominating set is a dominating set. -/
theorem IsEfficientOpenDominatingSet.isDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : G.IsEfficientOpenDominatingSet D) : G.IsDominatingSet D :=
  isDominatingSet_iff.mpr fun v ↦ Or.inr (hD v).exists

/-- Graph isomorphisms preserve and reflect efficient open dominating sets. -/
theorem Iso.isEfficientOpenDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    H.IsEfficientOpenDominatingSet (e '' D) ↔ G.IsEfficientOpenDominatingSet D := by
  simp only [isEfficientOpenDominatingSet_iff]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨y, ⟨⟨d, hdD, rfl⟩, hadj⟩, huniq⟩ := h (e v)
    exact ⟨d, ⟨hdD, e.map_adj_iff.mp hadj⟩, fun d' ⟨hd'D, hadj'⟩ ↦
      e.injective (huniq (e d') ⟨⟨d', hd'D, rfl⟩, e.map_adj_iff.mpr hadj'⟩)⟩
  · obtain ⟨d, ⟨hdD, hadj⟩, huniq⟩ := h (e.symm w)
    refine ⟨e d, ⟨⟨d, hdD, rfl⟩, by simpa using e.map_adj_iff.mpr hadj⟩, ?_⟩
    rintro _ ⟨⟨d', hd'D, rfl⟩, hadj'⟩; congr 1
    exact huniq d' ⟨hd'D, e.map_adj_iff.mp (by simpa using hadj')⟩

/-- Decidability of `IsEfficientOpenDominatingSet` for a finset in a finite decidable graph. -/
instance decidableIsEfficientOpenDominatingSetCoe [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    Decidable (G.IsEfficientOpenDominatingSet (D : Set V)) :=
  decidable_of_iff' (∀ v : V, (D.filter fun d ↦ G.Adj v d).card = 1) <| by
    rw [isEfficientOpenDominatingSet_iff]
    exact forall_congr' fun v ↦ existsUnique_mem_coe_iff_card_filter D fun d ↦ G.Adj v d

/-- In a finite `k`-regular graph `G`, any efficient open dominating finset `D` satisfies
`|V| = k * |D|`. -/
theorem card_eq_of_isEfficientOpenDominatingSet_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) {D : Finset V}
    (hD : G.IsEfficientOpenDominatingSet (D : Set V)) : Fintype.card V = k * D.card := by
  classical
  let f : V → Finset V := fun d ↦ G.neighborFinset d
  have huniv : D.biUnion f = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦ by
    obtain ⟨d, ⟨hdD, hadj⟩, -⟩ := hD v
    exact Finset.mem_biUnion.mpr ⟨d, hdD, (G.mem_neighborFinset d v).mpr hadj.symm⟩
  have hdisj : (D : Set V).PairwiseDisjoint f := fun d₁ hd₁ d₂ hd₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne ((hD v).unique ⟨hd₁, ((G.mem_neighborFinset d₁ v).mp hv₁).symm⟩
        ⟨hd₂, ((G.mem_neighborFinset d₂ v).mp hv₂).symm⟩)
  rw [← Finset.card_univ, ← huniv, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun d _ ↦ (G.card_neighborFinset_eq_degree d).trans (hreg d),
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Every vertex of an efficient open dominating set `D` belongs to a unique edge of `G` with both
endpoints in `D`. -/
theorem IsEfficientOpenDominatingSet.existsUnique_mem_edgesWithin {G : SimpleGraph V} {D : Set V}
    (hD : G.IsEfficientOpenDominatingSet D) :
    ∀ u ∈ D, ∃! e, e ∈ {e ∈ G.edgeSet | (e : Set V) ⊆ D} ∧ u ∈ e := by
  intro u hu
  obtain ⟨d, ⟨hdD, hadj⟩, huniq⟩ := hD u
  refine ⟨s(u, d), ⟨⟨G.mem_edgeSet.mpr hadj, ?_⟩, Sym2.mem_mk_left u d⟩, ?_⟩
  · intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  · rintro e ⟨⟨heE, heD⟩, hue⟩
    induction e with | h a b =>
    rw [mem_edgeSet] at heE
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · rw [huniq b ⟨heD (Sym2.mem_mk_right u b), heE⟩]
    · rw [huniq a ⟨heD (Sym2.mem_mk_left a u), heE.symm⟩, Sym2.eq_swap]

/-- For an efficient open dominating set `D`, the edges of `G` contained in `D` form a matching. -/
theorem IsEfficientOpenDominatingSet.isMatchingSet_edgesWithin {G : SimpleGraph V} {D : Set V}
    (hD : G.IsEfficientOpenDominatingSet D) :
    G.IsMatchingSet {e ∈ G.edgeSet | (e : Set V) ⊆ D} := by
  rw [isMatchingSet_iff]
  exact ⟨fun _ h ↦ h.1, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦
    hne ((hD.existsUnique_mem_edgesWithin u (he₁.2 hu₁)).unique ⟨he₁, hu₁⟩ ⟨he₂, hu₂⟩)⟩

/-- An efficient open dominating finset `D` induces a `1`-regular subgraph `G.induce D`. -/
theorem IsEfficientOpenDominatingSet.isRegularOfDegree_induce_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Finset V} (hD : G.IsEfficientOpenDominatingSet (D : Set V)) :
    (G.induce (D : Set V)).IsRegularOfDegree 1 := by
  classical
  intro x
  obtain ⟨d, ⟨hdD, hadj⟩, huniq⟩ := hD x.1
  have hnb : (G.induce (D : Set V)).neighborFinset x = {⟨d, hdD⟩} := by
    ext y
    simp only [mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype, Finset.mem_singleton,
      Subtype.ext_iff]
    exact ⟨fun hy ↦ huniq y.1 ⟨y.2, hy⟩, fun hy ↦ hy ▸ hadj⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Every finite efficient open dominating set has even cardinality. -/
theorem IsEfficientOpenDominatingSet.even_card {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsEfficientOpenDominatingSet (D : Set V)) : Even D.card := by
  classical
  have hreg := hD.isRegularOfDegree_induce_one
  have hsum := (G.induce (D : Set V)).sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun x _ ↦ hreg x, Finset.sum_const, Finset.card_univ] at hsum
  simp only [Finset.coe_sort_coe, Fintype.card_coe, smul_eq_mul, mul_one] at hsum
  exact ⟨(G.induce (D : Set V)).edgeFinset.card, by omega⟩

/-- Positive witness: `{0, 1}` is an efficient open dominating set of `cycleGraph 4`. -/
theorem isEfficientOpenDominatingSet_cycleGraph_four_zero_one :
    (cycleGraph 4).IsEfficientOpenDominatingSet (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
  decide

/-- Negative witness: `{0, 2}` is not an efficient open dominating set of `cycleGraph 4`. -/
theorem not_isEfficientOpenDominatingSet_cycleGraph_four_zero_two :
    ¬ (cycleGraph 4).IsEfficientOpenDominatingSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
  decide

end EfficientDomination
end SimpleGraph

/-! ### 2. Subset Direct Sums, Translation Stabilizers, Product Factorization, and Sands' Theorem -/

namespace Set
section GroupPeriodic
variable {G : Type*} [Group G]

/-- A subset `M` of a group `G` is **multiplicatively periodic** if its left-translation stabilizer
`MulAction.stabilizer G M` is nontrivial (`≠ ⊥`). -/
@[to_additive
/-- A subset `M` of an additive group `G` is **additively periodic** if its translation stabilizer
`AddAction.stabilizer G M` is nontrivial (`≠ ⊥`). -/]
def IsMulPeriodic (M : Set G) : Prop := MulAction.stabilizer G M ≠ ⊥

@[to_additive]
lemma isMulPeriodic_def (M : Set G) : IsMulPeriodic M = (MulAction.stabilizer G M ≠ ⊥) := rfl

@[to_additive (attr := simp, grind =)]
lemma isMulPeriodic_iff {M : Set G} : IsMulPeriodic M ↔ MulAction.stabilizer G M ≠ ⊥ := Iff.rfl

/-- `Set.IsMulPeriodic M` holds iff `M` is not multiplicatively aperiodic (`¬ M.IsMulAperiodic`). -/
@[to_additive
/-- `Set.IsAddPeriodic M` holds iff `M` is not additively aperiodic (`¬ M.IsAddAperiodic`). -/]
theorem isMulPeriodic_iff_not_isMulAperiodic {M : Set G} :
    M.IsMulPeriodic ↔ ¬ M.IsMulAperiodic := by
  rw [isMulPeriodic_iff, isMulAperiodic_iff]

end GroupPeriodic
end Set

namespace MulAction
section StabilizerSubset
variable {G : Type*} [Group G]

/-- Whenever `1 ∈ M`, the translation stabilizer `MulAction.stabilizer G M` is contained in `M`. -/
@[to_additive
/-- Whenever `0 ∈ M`, the translation stabilizer `AddAction.stabilizer G M` is contained in `M`. -/]
lemma coe_stabilizer_subset_of_one_mem {M : Set G} (h1 : (1 : G) ∈ M) :
    (MulAction.stabilizer G M : Set G) ⊆ M := fun g hg ↦ by
  have hg' : g • M = M := MulAction.mem_stabilizer_iff.mp hg
  have hmem : g * (1 : G) ∈ g • M := ⟨1, h1, rfl⟩
  rwa [mul_one, hg'] at hmem

end StabilizerSubset
end MulAction

namespace QuotientAddGroup

/-- Adding an additive subgroup `A` on the right does not change the quotient image in `G ⧸ A`. -/
lemma image_mk_add_coe {G : Type*} [AddCommGroup G] (A : AddSubgroup G) (D : Set G) :
    (QuotientAddGroup.mk : G → G ⧸ A) '' (D + (A : Set G)) =
      (QuotientAddGroup.mk : G → G ⧸ A) '' D := by
  refine Set.Subset.antisymm ?_ (Set.image_mono fun d hd ↦ ⟨d, hd, 0, A.zero_mem, add_zero d⟩)
  rintro _ ⟨_, ⟨d, hd, a, ha, rfl⟩, rfl⟩
  exact ⟨d, hd, by rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff a).mpr ha, add_zero]⟩

end QuotientAddGroup

namespace AddSubgroup
section AbelianComplement
variable {G : Type*} [AddCommGroup G]

/-- In an abelian group, subset direct-sum complementation `IsComplement M N` is symmetric. -/
theorem IsComplement.symm_set {M N : Set G} (h : IsComplement M N) : IsComplement N M := by
  have heq : (fun x : N × M ↦ (x.1 : G) + (x.2 : G)) =
      (fun x : M × N ↦ (x.1 : G) + (x.2 : G)) ∘ Equiv.prodComm N M :=
    funext fun x ↦ add_comm (x.1 : G) (x.2 : G)
  rw [IsComplement, heq]; exact h.comp (Equiv.prodComm N M).bijective

/-- Commutativity of subset direct-sum complementation `IsComplement M N` in an abelian group. -/
theorem isComplement_comm_set {M N : Set G} : IsComplement M N ↔ IsComplement N M :=
  ⟨IsComplement.symm_set, IsComplement.symm_set⟩

private lemma isComplement_vadd_left {M N : Set G} (h : IsComplement M N) (g : G) :
    IsComplement (g +ᵥ M) N := by
  let eM : M ≃ (g +ᵥ M : Set G) :=
    { toFun := fun m ↦ ⟨g + m.1, ⟨m.1, m.2, rfl⟩⟩
      invFun := fun m' ↦ ⟨-g + m'.1, by
        rcases m'.2 with ⟨m, hm, hm_eq⟩; have h_eq : g + m = m'.1 := hm_eq
        rwa [← h_eq, neg_add_cancel_left]⟩
      left_inv := fun m ↦ Subtype.ext (neg_add_cancel_left g m.1)
      right_inv := fun m' ↦ Subtype.ext (add_neg_cancel_left g m'.1) }
  have heq : (fun x : (g +ᵥ M : Set G) × N ↦ (x.1 : G) + (x.2 : G)) ∘
      (Equiv.prodCongr eM (Equiv.refl N)) =
      (Equiv.addLeft g) ∘ (fun x : M × N ↦ (x.1 : G) + (x.2 : G)) :=
    funext fun x ↦ add_assoc g (x.1 : G) (x.2 : G)
  rw [IsComplement, ← (Equiv.prodCongr eM (Equiv.refl N)).bijective_comp, heq]
  exact (Equiv.addLeft g).bijective.comp h

private lemma isComplement_vadd_right {M N : Set G} (h : IsComplement M N) (g : G) :
    IsComplement M (g +ᵥ N) := (isComplement_vadd_left h.symm_set g).symm_set

/-- Adding `{g}` on the right of `N` preserves `IsComplement M N` in an abelian group. -/
theorem IsComplement.add_singleton_right {M N : Set G} (h : IsComplement M N) (g : G) :
    IsComplement M (N + {g}) :=
  (show N + ({g} : Set G) = g +ᵥ N by rw [add_comm, Set.singleton_add]; rfl) ▸
    isComplement_vadd_right h g

/-- Adding `{g}` on the left of `M` preserves `IsComplement M N` in an abelian group. -/
theorem IsComplement.add_singleton_left {M N : Set G} (h : IsComplement M N) (g : G) :
    IsComplement ({g} + M) N :=
  (show ({g} : Set G) + M = g +ᵥ M by rw [Set.singleton_add]; rfl) ▸
    isComplement_vadd_left h g

private lemma add_surjective_iff_add_eq_univ {M N : Set G} :
    Function.Surjective (fun x : M × N ↦ (x.1 : G) + (x.2 : G)) ↔ M + N = Set.univ := by
  rw [Set.eq_univ_iff_forall]; refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨⟨m, n⟩, rfl⟩ := h g; exact ⟨m.1, m.2, n.1, n.2, rfl⟩
  · obtain ⟨m, hm, n, hn, rfl⟩ := h g; exact ⟨(⟨m, hm⟩, ⟨n, hn⟩), rfl⟩

private lemma add_injective_iff_sub_inter_eq_zero {M N : Set G} (hM : M.Nonempty)
    (hN : N.Nonempty) :
    Function.Injective (fun x : M × N ↦ (x.1 : G) + (x.2 : G)) ↔ (M - M) ∩ (N - N) = {0} := by
  have h0mem : (0 : G) ∈ (M - M) ∩ (N - N) := by
    obtain ⟨m₀, hm₀⟩ := hM; obtain ⟨n₀, hn₀⟩ := hN
    exact ⟨⟨m₀, hm₀, m₀, hm₀, sub_self m₀⟩, ⟨n₀, hn₀, n₀, hn₀, sub_self n₀⟩⟩
  refine ⟨fun hinj ↦ Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr h0mem),
    fun hinter x y hxy ↦ ?_⟩
  · rcases hx with ⟨⟨m₁, hm₁, m₂, hm₂, rfl⟩, ⟨n₁, hn₁, n₂, hn₂, hsub⟩⟩
    have heq : m₁ + n₂ = m₂ + n₁ := by
      rw [add_comm m₂ n₁]; exact sub_eq_sub_iff_add_eq_add.mp hsub.symm
    have hprod := hinj (a₁ := (⟨m₁, hm₁⟩, ⟨n₂, hn₂⟩)) (a₂ := (⟨m₂, hm₂⟩, ⟨n₁, hn₁⟩)) heq
    exact sub_eq_zero.mpr (congrArg (fun p : M × N ↦ (p.1 : G)) hprod)
  · have hxy' : (x.1 : G) + (x.2 : G) = (y.1 : G) + (y.2 : G) := hxy
    have hsub : (x.1 : G) - (y.1 : G) = (y.2 : G) - (x.2 : G) := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (y.2 : G)]; exact hxy'
    have hmem : (x.1 : G) - (y.1 : G) ∈ (M - M) ∩ (N - N) :=
      ⟨⟨x.1.1, x.1.2, y.1.1, y.1.2, rfl⟩, ⟨y.2.1, y.2.2, x.2.1, x.2.2, hsub.symm⟩⟩
    rw [hinter, Set.mem_singleton_iff] at hmem
    have hx1 : (x.1 : G) = (y.1 : G) := sub_eq_zero.mp hmem
    exact Prod.ext (Subtype.ext hx1) (Subtype.ext <| add_left_cancel (hx1 ▸ hxy'))

/-- Vuza's characterization of subset direct sums in an abelian group: `IsComplement M N` holds iff
`M + N = Set.univ` and `(M - M) ∩ (N - N) = {0}`. -/
theorem isComplement_iff_add_eq_and_sub_inter {M N : Set G} :
    IsComplement M N ↔ M + N = Set.univ ∧ (M - M) ∩ (N - N) = {0} := by
  refine ⟨fun h ↦ ⟨h.add_eq,
    (add_injective_iff_sub_inter_eq_zero h.nonempty_left h.nonempty_right).mp h.1⟩, fun ⟨s, i⟩ ↦ ?_⟩
  have h0 : (0 : G) ∈ (M - M) ∩ (N - N) := i ▸ Set.mem_singleton 0
  rcases h0.1 with ⟨m₀, hm₀, -, -, -⟩; rcases h0.2 with ⟨n₀, hn₀, -, -, -⟩
  exact ⟨(add_injective_iff_sub_inter_eq_zero ⟨m₀, hm₀⟩ ⟨n₀, hn₀⟩).mpr i,
    add_surjective_iff_add_eq_univ.mpr s⟩

omit [AddCommGroup G] in
private lemma card_prod_eq_ncard_mul (M N : Set G) [Fintype M] [Fintype N] :
    Fintype.card (M × N) = M.ncard * N.ncard := by
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]

/-- In a finite abelian group, `IsComplement M N` holds iff `M + N = Set.univ` and
`Nat.card G = M.ncard * N.ncard`. -/
theorem isComplement_iff_add_eq_and_ncard_mul [Finite G] {M N : Set G} :
    IsComplement M N ↔ M + N = Set.univ ∧ Nat.card G = M.ncard * N.ncard := by
  cases nonempty_fintype G; classical
  rw [IsComplement, Fintype.bijective_iff_surjective_and_card, add_surjective_iff_add_eq_univ,
    card_prod_eq_ncard_mul, Nat.card_eq_fintype_card, eq_comm (b := Fintype.card G)]

/-- `Finset` form of `AddSubgroup.isComplement_iff_add_eq_and_ncard_mul`. -/
theorem isComplement_coe_iff_add_eq_and_card_mul [Fintype G] [DecidableEq G] {M N : Finset G} :
    IsComplement (M : Set G) (N : Set G) ↔
      M + N = Finset.univ ∧ Fintype.card G = M.card * N.card := by
  rw [isComplement_iff_add_eq_and_ncard_mul, ← Finset.coe_add, ← Finset.coe_univ, Finset.coe_inj,
    Nat.card_eq_fintype_card, Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- In a finite abelian group, `IsComplement M N` holds iff `(M - M) ∩ (N - N) = {0}` and
`Nat.card G = M.ncard * N.ncard`. -/
theorem isComplement_iff_sub_inter_and_ncard_mul [Finite G] {M N : Set G} :
    IsComplement M N ↔ (M - M) ∩ (N - N) = {0} ∧ Nat.card G = M.ncard * N.ncard := by
  cases nonempty_fintype G; classical
  refine ⟨fun h ↦ ⟨(isComplement_iff_add_eq_and_sub_inter.mp h).2,
    by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, h.card_mul_card]⟩, fun ⟨hinter, hmul⟩ ↦ ?_⟩
  have h0 : (0 : G) ∈ (M - M) ∩ (N - N) := hinter ▸ Set.mem_singleton 0
  rcases h0.1 with ⟨m₀, hm₀, -, -, -⟩; rcases h0.2 with ⟨n₀, hn₀, -, -, -⟩
  rw [IsComplement, Fintype.bijective_iff_injective_and_card, card_prod_eq_ncard_mul,
    ← Nat.card_eq_fintype_card, hmul]
  exact ⟨(add_injective_iff_sub_inter_eq_zero ⟨m₀, hm₀⟩ ⟨n₀, hn₀⟩).mpr hinter, rfl⟩

/-- `Finset` form of `AddSubgroup.isComplement_iff_sub_inter_and_ncard_mul`. -/
theorem isComplement_coe_iff_sub_inter_and_card_mul [Fintype G] [DecidableEq G] {M N : Finset G} :
    IsComplement (M : Set G) (N : Set G) ↔
      (M - M) ∩ (N - N) = {0} ∧ Fintype.card G = M.card * N.card := by
  rw [isComplement_iff_sub_inter_and_ncard_mul, ← Finset.coe_sub, ← Finset.coe_sub,
    ← Finset.coe_inter, ← Finset.coe_singleton, Finset.coe_inj, Nat.card_eq_fintype_card,
    Set.ncard_coe_finset, Set.ncard_coe_finset]

end AbelianComplement

/-! #### Cartesian Product Complement Factorization -/

section PiFactorization

/-- Coordinatewise product of subset direct-sum complements is a complement of `Set.univ.pi S`. -/
theorem IsComplement.univ_pi {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)]
    {S D : ∀ i, Set (G i)} (h : ∀ i, IsComplement (S i) (D i)) :
    IsComplement (Set.univ.pi S) (Set.univ.pi D) := by
  refine ⟨fun x y hxy ↦ ?_, fun g ↦ ?_⟩
  · have hcoord : ∀ i, (⟨x.1.1 i, x.1.2 i trivial⟩ : S i) = ⟨y.1.1 i, y.1.2 i trivial⟩ ∧
        (⟨x.2.1 i, x.2.2 i trivial⟩ : D i) = ⟨y.2.1 i, y.2.2 i trivial⟩ := fun i ↦ by
      have hi : (x.1.1 i + x.2.1 i : G i) = y.1.1 i + y.2.1 i := congrFun hxy i
      have hp := (h i).1 (a₁ := (⟨x.1.1 i, x.1.2 i trivial⟩, ⟨x.2.1 i, x.2.2 i trivial⟩))
        (a₂ := (⟨y.1.1 i, y.1.2 i trivial⟩, ⟨y.2.1 i, y.2.2 i trivial⟩)) hi
      exact Prod.ext_iff.mp hp
    exact Prod.ext (Subtype.ext <| funext fun i ↦ congrArg Subtype.val (hcoord i).1)
      (Subtype.ext <| funext fun i ↦ congrArg Subtype.val (hcoord i).2)
  · choose p hp using fun i ↦ (h i).2 (g i)
    exact ⟨(⟨fun i ↦ (p i).1.1, fun i _ ↦ (p i).1.2⟩,
      ⟨fun i ↦ (p i).2.1, fun i _ ↦ (p i).2.2⟩), funext hp⟩

/-- A Cartesian product `Set.univ.pi S` in `∀ i, G i` admits a direct-sum complement iff every
coordinate factor `S i` admits a direct-sum complement in `G i`. -/
theorem isComplement_univ_pi_iff {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)]
    {S : ∀ i, Set (G i)} :
    (∃ D : Set (∀ i, G i), IsComplement (Set.univ.pi S) D) ↔
      ∀ i, ∃ Dᵢ : Set (G i), IsComplement (S i) Dᵢ := by
  classical
  refine ⟨fun ⟨D, hD⟩ i ↦ ?_, fun h ↦ ?_⟩
  · let Bᵢ : Set (G i) := {u : G i | ∃ s ∈ Set.univ.pi S, Function.update (-s) i u ∈ D}
    refine ⟨Bᵢ, ?_, ?_⟩
    · rintro ⟨⟨s₁, hs₁⟩, ⟨u₁, t₁, ht₁, hd₁⟩⟩ ⟨⟨s₂, hs₂⟩, ⟨u₂, t₂, ht₂, hd₂⟩⟩ hsum
      dsimp only at hsum
      have hmem_pi : ∀ {t : ∀ j, G j} {s : G i}, t ∈ Set.univ.pi S → s ∈ S i →
          Function.update t i s ∈ Set.univ.pi S := fun {t s} ht hs j _ ↦ by
        by_cases hj : j = i
        · subst hj; simpa using hs
        · rw [Function.update_of_ne hj]; exact ht j trivial
      have heq : Function.update t₁ i s₁ + Function.update (-t₁) i u₁ =
          Function.update t₂ i s₂ + Function.update (-t₂) i u₂ := funext fun j ↦ by
        simp only [Pi.add_apply]
        by_cases hj : j = i
        · subst hj; simpa using hsum
        · simp [Function.update_of_ne hj]
      have hprod := hD.1
        (a₁ := (⟨Function.update t₁ i s₁, hmem_pi ht₁ hs₁⟩, ⟨Function.update (-t₁) i u₁, hd₁⟩))
        (a₂ := (⟨Function.update t₂ i s₂, hmem_pi ht₂ hs₂⟩, ⟨Function.update (-t₂) i u₂, hd₂⟩))
        heq
      have hs_eq : s₁ = s₂ := by simpa using congrFun (congrArg (fun p ↦ p.1.1) hprod) i
      have hu_eq : u₁ = u₂ := by simpa using congrFun (congrArg (fun p ↦ p.2.1) hprod) i
      exact Prod.ext (Subtype.ext hs_eq) (Subtype.ext hu_eq)
    · intro x
      obtain ⟨⟨⟨s, hs⟩, ⟨d, hd⟩⟩, hsd⟩ := hD.2 (Function.update 0 i x)
      have hd_eq : Function.update (-s) i (d i) = d := funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj, Pi.neg_apply]
          have hj0 : s j + d j = 0 := by simpa [Function.update_of_ne hj] using congrFun hsd j
          exact (eq_neg_of_add_eq_zero_right hj0).symm
      exact ⟨(⟨s i, hs i trivial⟩, ⟨d i, s, hs, hd_eq.symm ▸ hd⟩), by simpa using congrFun hsd i⟩
  · choose D hD using h; exact ⟨Set.univ.pi D, IsComplement.univ_pi hD⟩

end PiFactorization

/-! #### Quotient Reduction Along Translation Stabilizers -/

section QuotientReduction

variable {G : Type*} [AddCommGroup G]

/-- Quotient reduction for subset direct sums along a subgroup `A ≤ AddAction.stabilizer G M`. -/
theorem isComplement_iff_quotient_of_le_stabilizer {M D : Set G} {A : AddSubgroup G}
    (hA : A ≤ AddAction.stabilizer G M) :
    IsComplement M D ↔
      IsComplement ((QuotientAddGroup.mk : G → G ⧸ A) '' M)
        ((QuotientAddGroup.mk : G → G ⧸ A) '' (D + (A : Set G))) ∧
      (A : Set G) ∩ (D - D) = {0} := by
  let π : G →+ G ⧸ A := QuotientAddGroup.mk' A
  have hπ : (QuotientAddGroup.mk : G → G ⧸ A) = π := rfl
  rw [QuotientAddGroup.image_mk_add_coe, hπ, isComplement_iff_add_eq_and_sub_inter,
    isComplement_iff_add_eq_and_sub_inter]
  have hstab : ∀ {a m : G}, a ∈ A → m ∈ M → a + m ∈ M := fun {a m} ha hm ↦ by
    have ha' : a +ᵥ M = M := AddAction.mem_stabilizer_iff.mp (hA ha)
    exact ha' ▸ ⟨m, hm, rfl⟩
  refine ⟨fun ⟨hsum, hinter⟩ ↦ ?_, fun ⟨⟨hqsum, hqinter⟩, hAD⟩ ↦ ?_⟩
  · have h0 : (0 : G) ∈ (M - M) ∩ (D - D) := hinter ▸ Set.mem_singleton 0
    rcases h0.1 with ⟨m₀, hm₀, -, -, -⟩; rcases h0.2 with ⟨d₀, hd₀, -, -, -⟩
    have hAD : (A : Set G) ∩ (D - D) = {0} :=
      Set.Subset.antisymm (fun x ⟨hxA, hxD⟩ ↦ by
        have hmem : x ∈ (M - M) ∩ (D - D) :=
          ⟨⟨x + m₀, hstab hxA hm₀, m₀, hm₀, add_sub_cancel_right x m₀⟩, hxD⟩
        rwa [hinter] at hmem)
        (Set.singleton_subset_iff.mpr ⟨A.zero_mem, ⟨d₀, hd₀, d₀, hd₀, sub_self d₀⟩⟩)
    refine ⟨⟨Set.eq_univ_iff_forall.mpr fun q ↦ ?_, ?_⟩, hAD⟩
    · obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
      rcases (hsum ▸ Set.mem_univ g : g ∈ M + D) with ⟨m, hm, d, hd, rfl⟩
      exact ⟨π m, ⟨m, hm, rfl⟩, π d, ⟨d, hd, rfl⟩, (map_add π m d).symm⟩
    · refine Set.Subset.antisymm (fun q hq ↦ ?_) (Set.singleton_subset_iff.mpr
        ⟨⟨π m₀, ⟨m₀, hm₀, rfl⟩, π m₀, ⟨m₀, hm₀, rfl⟩, sub_self _⟩,
         ⟨π d₀, ⟨d₀, hd₀, rfl⟩, π d₀, ⟨d₀, hd₀, rfl⟩, sub_self _⟩⟩)
      rcases hq with ⟨⟨_, ⟨m₁, hm₁, rfl⟩, _, ⟨m₂, hm₂, rfl⟩, rfl⟩,
        ⟨_, ⟨d₁, hd₁, rfl⟩, _, ⟨d₂, hd₂, rfl⟩, hqd⟩⟩
      dsimp only at hqd ⊢
      have haA : (d₁ - d₂) - (m₁ - m₂) ∈ A := (QuotientAddGroup.eq_zero_iff _).mp <| by
        change π ((d₁ - d₂) - (m₁ - m₂)) = 0; rw [map_sub, map_sub, map_sub, hqd, sub_self]
      have hd0 : d₁ - d₂ ∈ (M - M) ∩ (D - D) :=
        ⟨⟨((d₁ - d₂) - (m₁ - m₂)) + m₁, hstab haA hm₁, m₂, hm₂, by abel_nf⟩,
          ⟨d₁, hd₁, d₂, hd₂, rfl⟩⟩
      rw [hinter, Set.mem_singleton_iff] at hd0
      rw [← hqd, ← map_sub, hd0, map_zero]; rfl
  · have hq0 : (0 : G ⧸ A) ∈ ((π '' M) - (π '' M)) ∩ ((π '' D) - (π '' D)) :=
      hqinter ▸ Set.mem_singleton 0
    rcases hq0.1 with ⟨_, ⟨m₀, hm₀, rfl⟩, -, -, -⟩; rcases hq0.2 with ⟨_, ⟨d₀, hd₀, rfl⟩, -, -, -⟩
    refine ⟨Set.eq_univ_iff_forall.mpr fun g ↦ ?_,
      Set.Subset.antisymm (fun x ⟨hxM, hxD⟩ ↦ ?_) (Set.singleton_subset_iff.mpr
        ⟨⟨m₀, hm₀, m₀, hm₀, sub_self m₀⟩, ⟨d₀, hd₀, d₀, hd₀, sub_self d₀⟩⟩)⟩
    · rcases (hqsum ▸ Set.mem_univ (π g) : π g ∈ (π '' M) + (π '' D)) with
        ⟨_, ⟨m, hm, rfl⟩, _, ⟨d, hd, rfl⟩, hmd⟩
      dsimp only at hmd
      have haA : g - (m + d) ∈ A := (QuotientAddGroup.eq_zero_iff _).mp <| by
        change π (g - (m + d)) = 0; rw [map_sub, map_add, hmd, sub_self]
      exact ⟨(g - (m + d)) + m, hstab haA hm, d, hd, by abel_nf⟩
    · rcases hxM with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      rcases hxD with ⟨d₁, hd₁, d₂, hd₂, hmd_eq⟩
      dsimp only at hmd_eq
      have hπ0 : π (m₁ - m₂) ∈ ((π '' M) - (π '' M)) ∩ ((π '' D) - (π '' D)) :=
        ⟨⟨π m₁, ⟨m₁, hm₁, rfl⟩, π m₂, ⟨m₂, hm₂, rfl⟩, (map_sub π m₁ m₂).symm⟩,
         hmd_eq ▸ ⟨π d₁, ⟨d₁, hd₁, rfl⟩, π d₂, ⟨d₂, hd₂, rfl⟩, (map_sub π d₁ d₂).symm⟩⟩
      rw [hqinter, Set.mem_singleton_iff] at hπ0
      have hxAD : m₁ - m₂ ∈ (A : Set G) ∩ (D - D) :=
        ⟨(QuotientAddGroup.eq_zero_iff _).mp hπ0, ⟨d₁, hd₁, d₂, hd₂, hmd_eq⟩⟩
      rwa [hAD] at hxAD

/-- Quotient reduction for subset direct sums modulo the full translation stabilizer
`AddAction.stabilizer G M`. -/
theorem isComplement_iff_quotient_stabilizer {M D : Set G} :
    IsComplement M D ↔
      IsComplement ((QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G M) '' M)
        ((QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G M) ''
          (D + (AddAction.stabilizer G M : Set G))) ∧
      (AddAction.stabilizer G M : Set G) ∩ (D - D) = {0} :=
  isComplement_iff_quotient_of_le_stabilizer le_rfl

end QuotientReduction

/-! #### Sands' Coprime Multiplier Theorem -/

section SandsMultiplier

variable {G : Type*} [AddCommGroup G] [Finite G]

private lemma card_left_eq_of_isComplement {M M' N : Set G} (h₁ : IsComplement M N)
    (h₂ : IsComplement M' N) : Nat.card M' = Nat.card M := by
  have hNpos : 0 < Nat.card N := by
    by_contra h0
    have hN0 : Nat.card N = 0 := Nat.eq_zero_of_not_pos h0
    exact Nat.ne_of_gt (Nat.card_pos (α := G)) (by simpa [hN0] using h₁.card_mul_card.symm)
  exact Nat.mul_right_cancel hNpos (h₂.card_mul_card.trans h₁.card_mul_card.symm)

private lemma isComplement_neg_left {M N : Set G} (h : IsComplement M N) :
    IsComplement (-M) N := by
  obtain ⟨hinter, hmul⟩ := isComplement_iff_sub_inter_and_ncard_mul.mp h
  rw [isComplement_iff_sub_inter_and_ncard_mul]
  have hsub : (-M) - (-M) = M - M := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨-b, Set.mem_neg.mp hb, -a, Set.mem_neg.mp ha, by abel_nf⟩
    · rintro ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      exact ⟨-m₂, Set.neg_mem_neg.mpr hm₂, -m₁, Set.neg_mem_neg.mpr hm₁, by abel_nf⟩
  have hncard : (-M).ncard = M.ncard := by
    have himg : (-M) = (Equiv.neg G) '' M := by ext x; simp [Equiv.neg_apply]
    rw [himg, Set.ncard_image_of_injective M (Equiv.neg G).injective]
  rw [hsub, hncard]; exact ⟨hinter, hmul⟩

private lemma isComplement_nsmul_prime_left {M N : Set G} (h : IsComplement M N) {p : ℕ}
    (hp : p.Prime) (hndvd : ¬ p ∣ Nat.card M) : IsComplement ((p • ·) '' M) N := by
  cases nonempty_fintype G; classical
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp_ne : NeZero p := ⟨hp.ne_zero⟩
  let eqv : G ≃ M × N := (Equiv.ofBijective (fun x : M × N ↦ (x.1 : G) + (x.2 : G)) h).symm
  have heqv_add : ∀ z : G, ((eqv z).1 : G) + ((eqv z).2 : G) = z := eqv.symm_apply_apply
  have hsum_univ : ((p • ·) '' M) + N = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
    let X := {t : (ZMod p → M) × N // (∑ i : ZMod p, (t.1 i : G)) + (t.2 : G) = y}
    have hsplit : ∀ g : ZMod p → M,
        (∑ i : ZMod p, (g i : G)) = (g 0 : G) + ∑ j : {i : ZMod p // i ≠ 0}, (g j.1 : G) :=
      fun g ↦ Fintype.sum_eq_add_sum_subtype_ne (fun i : ZMod p ↦ (g i : G)) 0
    let eX : ({i : ZMod p // i ≠ 0} → M) ≃ X :=
      { toFun := fun f ↦
          let s : G := ∑ j : {i : ZMod p // i ≠ 0}, (f j : G)
          ⟨(fun i ↦ if hi : i = 0 then (eqv (y - s)).1 else f ⟨i, hi⟩, (eqv (y - s)).2), by
            rw [hsplit]
            have h0_eq : ((if hi : (0 : ZMod p) = 0 then (eqv (y - s)).1 else f ⟨0, hi⟩ : M) : G) =
                ((eqv (y - s)).1 : G) := by
              split_ifs with h0
              · rfl
              · exact absurd rfl h0
            have hs_eq : (∑ j : {i : ZMod p // i ≠ 0},
                ((if hi : j.1 = 0 then (eqv (y - s)).1 else f ⟨j.1, hi⟩ : M) : G)) = s :=
              Finset.sum_congr rfl fun j _ ↦ by
                split_ifs with hi
                · exact absurd hi j.2
                · rfl
            rw [h0_eq, hs_eq]
            calc ((eqv (y - s)).1 : G) + s + ((eqv (y - s)).2 : G)
                = (((eqv (y - s)).1 : G) + ((eqv (y - s)).2 : G)) + s := by abel
              _ = (y - s) + s := by rw [heqv_add]
              _ = y := sub_add_cancel y s⟩
        invFun := fun t j ↦ t.1.1 j.1
        left_inv := fun f ↦ funext fun j ↦ by
          dsimp only
          split_ifs with hi
          · exact absurd hi j.2
          · rfl
        right_inv := fun t ↦ by
          let s : G := ∑ j : {i : ZMod p // i ≠ 0}, (t.1.1 j.1 : G)
          have hpair : eqv (y - s) = (t.1.1 0, t.1.2) := by
            apply eqv.symm.injective; rw [eqv.symm_apply_apply]
            have ht : (∑ i : ZMod p, (t.1.1 i : G)) + (t.1.2 : G) = y := t.2
            rw [hsplit t.1.1] at ht; symm
            change ((t.1.1 0 : G) + (t.1.2 : G)) = y - s
            rw [eq_sub_iff_add_eq]
            calc ((t.1.1 0 : G) + (t.1.2 : G)) + s
                = (t.1.1 0 : G) + (∑ j : {i : ZMod p // i ≠ 0}, (t.1.1 j.1 : G)) + (t.1.2 : G) :=
                  by abel
              _ = y := ht
          refine Subtype.ext <| Prod.ext (funext fun i ↦ ?_) (by simp [s, hpair])
          by_cases hi : i = 0
          · subst hi; simp [s, hpair]
          · simp [hi] }
    have hX_ndvd : ¬ p ∣ Fintype.card X := by
      rw [← Fintype.card_congr eX, Fintype.card_fun, ← Nat.card_eq_fintype_card (α := M)]
      exact mt hp.dvd_of_dvd_pow hndvd
    have hshift : ∀ (g : ZMod p → M) (c : ZMod p),
        (∑ i : ZMod p, (g (i + c) : G)) = ∑ i : ZMod p, (g i : G) := fun g c ↦
      Equiv.sum_comp (Equiv.addRight c) fun i : ZMod p ↦ (g i : G)
    let σ : Equiv.Perm X :=
      { toFun := fun t ↦ ⟨(fun i ↦ t.1.1 (i + 1), t.1.2), by rw [hshift, t.2]⟩
        invFun := fun t ↦ ⟨(fun i ↦ t.1.1 (i - 1), t.1.2), by
          simp only [sub_eq_add_neg]; rw [hshift, t.2]⟩
        left_inv := fun t ↦ Subtype.ext <| Prod.ext (funext fun i ↦ by simp) rfl
        right_inv := fun t ↦ Subtype.ext <| Prod.ext (funext fun i ↦ by simp) rfl }
    have hσ_iter : ∀ (r : ℕ) (t : X),
        ((σ ^ r) t).1.1 = (fun i ↦ t.1.1 (i + (r : ZMod p))) ∧ ((σ ^ r) t).1.2 = t.1.2 := by
      intro r; induction r with
      | zero => intro t; simp
      | succ r ih =>
        intro t; rw [pow_succ, Equiv.Perm.mul_apply]
        obtain ⟨ih1, ih2⟩ := ih (σ t)
        refine ⟨funext fun i ↦ ?_, ih2⟩
        simpa [σ, Nat.cast_add, add_comm (1 : ZMod p), add_assoc] using congrFun ih1 i
    have hσ_pow : σ ^ (p ^ 1) = 1 := by
      ext t : 1; rw [pow_one, Equiv.Perm.one_apply]
      obtain ⟨h1, h2⟩ := hσ_iter p t
      refine Subtype.ext <| Prod.ext (funext fun i ↦ ?_) h2
      simpa [ZMod.natCast_self] using congrFun h1 i
    obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime hX_ndvd hσ_pow
    have hx_step : ∀ i : ZMod p, x.1.1 (i + 1) = x.1.1 i := fun i ↦
      congrFun (congrArg (fun t : X ↦ t.1.1) hx) i
    have hx_nat : ∀ r : ℕ, x.1.1 (r : ZMod p) = x.1.1 0 := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.cast_add, Nat.cast_one, hx_step, ih]
    have hx_const : ∀ i : ZMod p, x.1.1 i = x.1.1 0 := fun i ↦ by
      rw [← ZMod.natCast_zmod_val i, hx_nat]
    have hy_eq : p • (x.1.1 0 : G) + (x.1.2 : G) = y := by
      have hx2 := x.2
      rwa [Finset.sum_congr rfl fun i _ ↦ congrArg Subtype.val (hx_const i), Finset.sum_const,
        Finset.card_univ, ZMod.card] at hx2
    exact ⟨p • (x.1.1 0 : G), ⟨(x.1.1 0 : G), (x.1.1 0).2, rfl⟩, (x.1.2 : G), x.1.2.2, hy_eq⟩
  have hle1 : Nat.card G ≤ ((p • ·) '' M).ncard * N.ncard := by
    rw [Nat.card_eq_fintype_card, ← card_prod_eq_ncard_mul]
    exact Fintype.card_le_of_surjective _ (add_surjective_iff_add_eq_univ.mpr hsum_univ)
  have hle2 : ((p • ·) '' M).ncard * N.ncard ≤ Nat.card G :=
    calc ((p • ·) '' M).ncard * N.ncard
        ≤ M.ncard * N.ncard := Nat.mul_le_mul_right _ (Set.ncard_image_le M.toFinite)
      _ = Nat.card M * Nat.card N := by rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      _ = Nat.card G := h.card_mul_card
  exact isComplement_iff_add_eq_and_ncard_mul.mpr ⟨hsum_univ, le_antisymm hle1 hle2⟩

private lemma isComplement_nsmul_left :
    ∀ (k : ℕ) {M N : Set G}, k ≠ 0 → IsComplement M N → k.Coprime (Nat.card M) →
      IsComplement ((k • ·) '' M) N := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro M N hk0 h hk_cop
    by_cases hk1 : k = 1
    · subst hk1
      have himg : ((1 : ℕ) • ·) '' M = M := Set.ext fun x ↦
        ⟨fun ⟨m, hm, hmx⟩ ↦ by dsimp only at hmx; rw [one_nsmul] at hmx; exact hmx ▸ hm,
         fun hx ↦ ⟨x, hx, one_nsmul x⟩⟩
      rwa [himg]
    · let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime hk1
      obtain ⟨q, hkq⟩ := k.minFac_dvd
      have hq0 : q ≠ 0 := fun h0 ↦ hk0 (by rw [hkq, h0, mul_zero])
      have hq_lt : q < k := calc
        q = 1 * q := (one_mul q).symm
        _ < p * q := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hq0)
        _ = k := hkq.symm
      rw [hkq] at hk_cop
      have hq_comp := ih q hq_lt hq0 h (Nat.coprime_mul_iff_left.mp hk_cop).2
      have hp_ndvd : ¬ p ∣ Nat.card ((q • ·) '' M) := by
        rw [card_left_eq_of_isComplement h hq_comp]
        exact hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hk_cop).1
      have hpq_comp := isComplement_nsmul_prime_left hq_comp hp hp_ndvd
      have himg : (p • ·) '' ((q • ·) '' M) = (k • ·) '' M := by
        rw [Set.image_image, hkq]; congr 1; ext m; exact (mul_smul p q m).symm
      rwa [← himg]

/-- **Sands' Coprime Multiplier Theorem (left factor)**: in a finite abelian group `G`, if
`IsComplement M N` and `k : ℤ` is coprime to `Nat.card M`, then `IsComplement ((k • ·) '' M) N`. -/
theorem IsComplement.zsmul_left {M N : Set G} (h : IsComplement M N) {k : ℤ}
    (hk : IsCoprime k (Nat.card M : ℤ)) : IsComplement ((k • ·) '' M) N := by
  by_cases hM1 : Nat.card M = 1
  · obtain ⟨m₀, rfl⟩ := Set.ncard_eq_one.mp (Nat.card_coe_set_eq M ▸ hM1)
    rw [isComplement_singleton_left.mp h, Set.image_singleton]; exact isComplement_singleton_univ
  · have hk0 : k ≠ 0 := fun hk_zero ↦ by
      subst hk_zero
      exact hM1 (by simpa using Int.isUnit_iff_natAbs_eq.mp (isCoprime_zero_left.mp hk))
    have hcop_nat : k.natAbs.Coprime (Nat.card M) := by
      let d := k.natAbs.gcd (Nat.card M)
      have hd_k : (d : ℤ) ∣ k :=
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans (Int.natAbs_dvd.mpr dvd_rfl)
      have hd_M : (d : ℤ) ∣ (Nat.card M : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      simpa [d] using Int.isUnit_iff_natAbs_eq.mp (hk.isUnit_of_dvd' hd_k hd_M)
    have hnat_comp := isComplement_nsmul_left k.natAbs (Int.natAbs_ne_zero.mpr hk0) h hcop_nat
    by_cases hknonneg : 0 ≤ k
    · have himg : (k • ·) '' M = (k.natAbs • ·) '' M := by
        nth_rw 1 [← Int.natAbs_of_nonneg hknonneg]; congr 1; ext m; exact natCast_zsmul m k.natAbs
      rwa [himg]
    · push Not at hknonneg
      have hk_eq : k = -(k.natAbs : ℤ) := by omega
      have hkm : ∀ m : G, k • m = -(k.natAbs • m) := fun m ↦ by
        nth_rw 1 [hk_eq]; rw [neg_zsmul, natCast_zsmul]
      have himg : (k • ·) '' M = -((k.natAbs • ·) '' M) := by
        ext x; rw [Set.mem_image, Set.mem_neg, Set.mem_image]
        exact ⟨fun ⟨m, hm, hmx⟩ ↦ ⟨m, hm, by rw [← hmx, hkm, neg_neg]⟩,
          fun ⟨m, hm, hmx⟩ ↦ ⟨m, hm, by rw [hkm, hmx, neg_neg]⟩⟩
      rw [himg]; exact isComplement_neg_left hnat_comp

/-- Under the hypotheses of Sands' theorem, scalar multiplication `(k • ·)` is injective on `M`. -/
theorem IsComplement.injOn_zsmul_left {M N : Set G} (h : IsComplement M N) {k : ℤ}
    (hk : IsCoprime k (Nat.card M : ℤ)) : Set.InjOn (k • · : G → G) M := by
  cases nonempty_fintype G; classical
  have hcard := card_left_eq_of_isComplement h (h.zsmul_left hk)
  let MF : Finset G := M.toFinset
  have hMF : (MF.image (k • · : G → G)).card = MF.card := by
    have h1 : ((MF.image (k • · : G → G) : Finset G) : Set G) = (k • ·) '' M := by
      rw [Finset.coe_image, Set.coe_toFinset]
    rw [← Set.ncard_coe_finset, h1, ← Nat.card_coe_set_eq, hcard, Nat.card_coe_set_eq,
      ← Set.coe_toFinset M, Set.ncard_coe_finset]
  simpa [MF] using Finset.card_image_iff.mp hMF

/-- **Sands' Coprime Multiplier Theorem (right factor)**: in a finite abelian group `G`, if
`IsComplement M N` and `k : ℤ` is coprime to `Nat.card N`, then `IsComplement M ((k • ·) '' N)`. -/
theorem IsComplement.zsmul_right {M N : Set G} (h : IsComplement M N) {k : ℤ}
    (hk : IsCoprime k (Nat.card N : ℤ)) : IsComplement M ((k • ·) '' N) :=
  (h.symm_set.zsmul_left hk).symm_set

/-- Under the hypotheses of Sands' right-factor theorem, `(k • ·)` is injective on `N`. -/
theorem IsComplement.injOn_zsmul_right {M N : Set G} (h : IsComplement M N) {k : ℤ}
    (hk : IsCoprime k (Nat.card N : ℤ)) : Set.InjOn (k • · : G → G) N :=
  h.symm_set.injOn_zsmul_left hk

end SandsMultiplier
end AddSubgroup

/-! ### 3. Cayley and Circulant Graph Domination Bridges -/

namespace SimpleGraph
section CayleyCirculant

/-- Over an abelian group `G`, the additive Cayley graph `addCayley S` coincides with the circulant
graph `circulantGraph S`. -/
theorem addCayley_eq_circulantGraph {G : Type*} [AddCommGroup G] (S : Set G) :
    addCayley S = circulantGraph S := by
  ext u v; simp only [addCayley_adj, circulantGraph_adj, neg_add_eq_sub]; rw [or_comm]

/-- For a loop-free (`0 ∉ S`) symmetric (`-S = S`) generating set in an additive group `G`,
adjacency in `addCayley S` reduces to `-u + v ∈ S`. -/
theorem addCayley_adj_of_symm {G : Type*} [AddGroup G] {S : Set G} (h0 : (0 : G) ∉ S)
    (hsym : -S = S) (u v : G) : (addCayley S).Adj u v ↔ -u + v ∈ S := by
  rw [addCayley_adj, show -v + u = -(-u + v) by simp [neg_add_rev], ← Set.mem_neg, hsym, or_self]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun huv ↦ h0 (by simpa [huv] using h), h⟩⟩

/-- For a loop-free (`0 ∉ S`) symmetric (`-S = S`) jump set in an abelian group `G`, adjacency in
`circulantGraph S` reduces to `u - v ∈ S`. -/
theorem circulantGraph_adj_of_symm {G : Type*} [AddCommGroup G] {S : Set G} (h0 : (0 : G) ∉ S)
    (hsym : -S = S) (u v : G) : (circulantGraph S).Adj u v ↔ u - v ∈ S := by
  rw [← addCayley_eq_circulantGraph, addCayley_adj_of_symm h0 hsym,
    show -u + v = -(u - v) by abel, ← Set.mem_neg, hsym]

/-- A finite abelian Cayley graph `addCayley S` with `0 ∉ S` and `-S = S` is `S.card`-regular. -/
theorem isRegularOfDegree_addCayley {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} [DecidableRel (addCayley (S : Set G)).Adj] (h0 : (0 : G) ∉ S)
    (hsym : -(S : Set G) = (S : Set G)) :
    (addCayley (S : Set G)).IsRegularOfDegree S.card := by
  classical
  intro u
  have hnb : (addCayley (S : Set G)).neighborFinset u =
      S.map ⟨fun s ↦ u + s, add_right_injective u⟩ := Finset.ext fun v ↦ by
    simp only [mem_neighborFinset, addCayley_adj_of_symm (by simpa using h0) hsym, Finset.mem_coe,
      Finset.mem_map]
    exact ⟨fun hv ↦ ⟨-u + v, hv, add_neg_cancel_left u v⟩,
      fun ⟨s, hs, hsv⟩ ↦ hsv ▸ (neg_add_cancel_left u s).symm ▸ hs⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map]

/-- A finite abelian circulant graph `circulantGraph S` with `0 ∉ S` and `-S = S` is
`S.card`-regular. -/
private theorem isRegularOfDegree_circulantGraph {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} [DecidableRel (circulantGraph (S : Set G)).Adj] (h0 : (0 : G) ∉ S)
    (hsym : -(S : Set G) = (S : Set G)) :
    (circulantGraph (S : Set G)).IsRegularOfDegree S.card := by
  classical
  intro u
  have hnb : (circulantGraph (S : Set G)).neighborFinset u =
      S.map ⟨fun s ↦ u - s, fun a b hab ↦ sub_right_inj.mp hab⟩ := Finset.ext fun v ↦ by
    simp only [mem_neighborFinset, circulantGraph_adj_of_symm (by simpa using h0) hsym,
      Finset.mem_coe, Finset.mem_map]
    exact ⟨fun hv ↦ ⟨u - v, hv, sub_sub_self u v⟩,
      fun ⟨s, hs, hsv⟩ ↦ hsv ▸ (sub_sub_cancel u s).symm ▸ hs⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map]

private lemma existsUnique_mem_iff_subtype {α : Type*} {D : Set α} {P Q : α → Prop}
    (hPQ : ∀ d, P d ↔ Q d) : (∃! d, d ∈ D ∧ P d) ↔ ∃! d : D, Q d.1 :=
  ⟨fun ⟨d, ⟨hdD, hdP⟩, huniq⟩ ↦ ⟨⟨d, hdD⟩, (hPQ d).mp hdP,
    fun d' hd'Q ↦ Subtype.ext (huniq d'.1 ⟨d'.2, (hPQ d'.1).mpr hd'Q⟩)⟩,
   fun ⟨d, hdQ, huniq⟩ ↦ ⟨d.1, ⟨d.2, (hPQ d.1).mpr hdQ⟩,
    fun d' ⟨hd'D, hd'P⟩ ↦ congrArg Subtype.val (huniq ⟨d', hd'D⟩ ((hPQ d').mp hd'P))⟩⟩

/-- For a symmetric generating set `S` (`-S = S`) in an abelian group `G`, `D` is an efficient
dominating set of `addCayley S` iff `AddSubgroup.IsComplement (insert 0 S) D`. -/
theorem isEfficientDominatingSet_addCayley_iff_isComplement {G : Type*} [AddCommGroup G]
    {S D : Set G} (hsym : -S = S) :
    (addCayley S).IsEfficientDominatingSet D ↔ AddSubgroup.IsComplement (insert 0 S) D := by
  rw [isEfficientDominatingSet_iff_existsUnique_closedNeighborSet,
    AddSubgroup.isComplement_iff_existsUnique_add_neg_mem]
  refine forall_congr' fun v ↦
    existsUnique_mem_iff_subtype (Q := fun x ↦ v + -x ∈ insert (0 : G) S) fun d ↦ ?_
  rw [mem_closedNeighborSet, addCayley_adj, Set.mem_insert_iff, ← sub_eq_add_neg,
    show -v + d = -(v - d) by abel, ← Set.mem_neg, hsym, show -d + v = v - d by abel, or_self]
  refine ⟨fun h ↦ h.elim (fun hdv ↦ Or.inl (hdv ▸ sub_self d)) (fun hS ↦ Or.inr hS.2), ?_⟩
  rintro (h0 | hS)
  · exact Or.inl (sub_eq_zero.mp h0).symm
  · exact (Classical.em (d = v)).imp id fun hvd ↦ ⟨Ne.symm hvd, hS⟩

/-- Circulant-graph specialization of `isEfficientDominatingSet_addCayley_iff_isComplement`. -/
theorem isEfficientDominatingSet_circulantGraph_iff_isComplement {G : Type*} [AddCommGroup G]
    {S D : Set G} (hsym : -S = S) :
    (circulantGraph S).IsEfficientDominatingSet D ↔ AddSubgroup.IsComplement (insert 0 S) D := by
  rw [← addCayley_eq_circulantGraph, isEfficientDominatingSet_addCayley_iff_isComplement hsym]

/-- For a loop-free (`0 ∉ S`) symmetric (`-S = S`) generating set in an abelian group `G`, `D` is
an efficient open dominating set of `addCayley S` iff `AddSubgroup.IsComplement S D`. -/
theorem isEfficientOpenDominatingSet_addCayley_iff_isComplement {G : Type*} [AddCommGroup G]
    {S D : Set G} (h0 : (0 : G) ∉ S) (hsym : -S = S) :
    (addCayley S).IsEfficientOpenDominatingSet D ↔ AddSubgroup.IsComplement S D := by
  rw [isEfficientOpenDominatingSet_iff, AddSubgroup.isComplement_iff_existsUnique_add_neg_mem]
  refine forall_congr' fun v ↦
    existsUnique_mem_iff_subtype (Q := fun x ↦ v + -x ∈ S) fun d ↦ ?_
  rw [addCayley_adj_of_symm h0 hsym, show -v + d = -(v + -d) by abel, ← Set.mem_neg, hsym]

/-- Circulant-graph specialization of `isEfficientOpenDominatingSet_addCayley_iff_isComplement`. -/
theorem isEfficientOpenDominatingSet_circulantGraph_iff_isComplement {G : Type*} [AddCommGroup G]
    {S D : Set G} (h0 : (0 : G) ∉ S) (hsym : -S = S) :
    (circulantGraph S).IsEfficientOpenDominatingSet D ↔ AddSubgroup.IsComplement S D := by
  rw [← addCayley_eq_circulantGraph,
    isEfficientOpenDominatingSet_addCayley_iff_isComplement h0 hsym]

end CayleyCirculant
end SimpleGraph
