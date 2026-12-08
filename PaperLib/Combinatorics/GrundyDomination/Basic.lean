module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley

/-!
# Strong Graph Products, Grundy Domination, and Total Grundy Domination

Reusable Layer-3 foundations for the strong product `G ⊠ H`, Grundy domination
$\gamma_{\mathrm{gr}}(G)$ (closed neighborhood sequences), total Grundy domination
$\gamma_{\mathrm{gr}}^t(G)$ (open neighborhood sequences), and the canonical open product
conjectures on Mathlib `SimpleGraph` carriers.

## Main declarations

- **Strong product**: `PaperLib.GrundyDomination.strongProd` (`⊠`), `strongProd_def`,
  `PaperLib.GrundyDomination.strongProd_adj`, `strongProd_adj_iff_three_cases`,
  `strongProd_eq_boxProd_sup_tensorProd`, `closedNeighborSet_strongProd`,
  `ncard_closedNeighborSet_strongProd`, `ncard_neighborSet_strongProd`, `Iso.strongProdComm`,
  `Iso.strongProdAssoc`, `Iso.strongProdCongr`, `Iso.strongProdSumDistrib`, `bot_strongProd_adj`,
  `strongProd_bot_adj`, `top_strongProd_top`.
- **Grundy domination**: `SimpleGraph.grundyFootprint`, `IsGrundySeq`, `grundyDominationNumber`,
  `grundyDominationNumber_bot`/`top`/`sum`/`pathGraph`/`eq_natCard_iff_eq_bot`,
  `grundyDominationNumber_mul_le_strongProd`, `grundyDominationNumber_top_strongProd`,
  `grundyDominationNumber_strongProd_top`, `grundyDominationNumber_bot_strongProd`,
  `grundyDominationNumber_strongProd_bot`, `grundyDominationNumber_sum_strongProd`.
- **Total Grundy domination**: `SimpleGraph.totalGrundyFootprint`, `IsTotalGrundySeq`,
  `totalGrundyDominationNumber`, `totalGrundyDominationNumber_bot`/`top`/`sum`, `nonIsolatedSet`,
  `totalGrundyDominationNumber_induce_nonIsolatedSet`, `nonIsolatedSet_tensorProd`,
  `Iso.induceNonIsolatedSetTensorProdIso`, `neighborSet_tensorProd`,
  `totalGrundyDominationNumber_mul_le_tensorProd`.
- **Open conjectures**: `SimpleGraph.GrundyStrongProductConjecture`,
  `grundyStrongProductConjecture_iff_le_mul`, `SimpleGraph.TotalGrundyDirectProductConjecture`,
  `totalGrundyDirectProductConjecture_iff_noIsolated`.
-/

@[expose] public section

namespace PaperLib.GrundyDomination

section StrongProdDef

variable {V W : Type*}

/-- The **strong product** $G \boxtimes H$ of simple graphs `G` and `H`: two distinct pairs are
adjacent iff each coordinate is equal or adjacent in its factor. -/
def strongProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦
    ⟨hne.symm, h1.imp Eq.symm G.adj_symm, h2.imp Eq.symm H.adj_symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `PaperLib.GrundyDomination.strongProd`. -/
@[simp, grind =] lemma strongProd_adj {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (strongProd G H).Adj x y ↔
      x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2) := Iff.rfl

end StrongProdDef

end PaperLib.GrundyDomination

namespace SimpleGraph

open PaperLib.GrundyDomination (strongProd strongProd_adj)

/-! ### 1. Strong Product of Simple Graphs -/

section StrongProd

variable {U V V' V₁ V₂ W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : SimpleGraph W} {H' : SimpleGraph W'}
  {I : SimpleGraph U}

/-- Scoped infix notation `G ⊠ H` for the strong product `PaperLib.GrundyDomination.strongProd`. -/
scoped infixl:70 (name := paperLibStrongProd) " ⊠ " => PaperLib.GrundyDomination.strongProd

lemma strongProd_def (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    (PaperLib.GrundyDomination.strongProd G H).Adj x y =
      (x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)) := rfl

/-- Three-case adjacency characterization of the strong product `G ⊠ H`. -/
theorem strongProd_adj_iff_three_cases {p q : V × W} :
    (G ⊠ H).Adj p q ↔ (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨
      (G.Adj p.1 q.1 ∧ H.Adj p.2 q.2) := by
  refine ⟨fun ⟨hne, h1, h2⟩ ↦ by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    first | exact absurd (Prod.ext h1 h2) hne | tauto, ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩)
  · exact ⟨fun h ↦ H.ne_of_adj h2 (congrArg Prod.snd h), Or.inl h1, Or.inr h2⟩
  · exact ⟨fun h ↦ G.ne_of_adj h1 (congrArg Prod.fst h), Or.inr h1, Or.inl h2⟩
  · exact ⟨fun h ↦ G.ne_of_adj h1 (congrArg Prod.fst h), Or.inr h1, Or.inr h2⟩

/-- The strong product equals the supremum of the Cartesian (box) and tensor products. -/
theorem strongProd_eq_boxProd_sup_tensorProd (G : SimpleGraph V) (H : SimpleGraph W) :
    G ⊠ H = (G □ H) ⊔ G.tensorProd H := by
  ext p q; rw [strongProd_adj_iff_three_cases, sup_adj, boxProd_adj, tensorProd_adj]; tauto

/-- Adjacency in `G ⊠ H` is decidable when equality and factor adjacencies are decidable. -/
instance instDecidableRelStrongProdAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G ⊠ H).Adj := fun x y ↦
  inferInstanceAs <| Decidable (x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2))

/-- Closed neighborhoods in `G ⊠ H` factor as $N_{G \boxtimes H}[(u, v)] = N_G[u] \times N_H[v]$. -/
theorem closedNeighborSet_strongProd (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    (G ⊠ H).closedNeighborSet p = G.closedNeighborSet p.1 ×ˢ H.closedNeighborSet p.2 := by
  ext q; simp only [mem_closedNeighborSet, strongProd_adj, Set.mem_prod]
  by_cases hqp : q = p
  · subst hqp; simp
  · simp [hqp, Ne.symm hqp, eq_comm]

/-- Cardinality of a closed neighborhood in a strong product. -/
theorem ncard_closedNeighborSet_strongProd (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    ((G ⊠ H).closedNeighborSet p).ncard =
      (G.closedNeighborSet p.1).ncard * (H.closedNeighborSet p.2).ncard := by
  rw [closedNeighborSet_strongProd, Set.ncard_prod]

/-- In a finite graph, $|N(v)| + 1 = |N[v]|$. -/
theorem ncard_neighborSet_add_one_eq_ncard_closedNeighborSet [Finite V]
    (G : SimpleGraph V) (v : V) : (G.neighborSet v).ncard + 1 = (G.closedNeighborSet v).ncard := by
  rw [closedNeighborSet_def, Set.ncard_insert_of_notMem G.notMem_neighborSet_self (Set.toFinite _)]

/-- Cardinality of an open neighborhood in a finite strong product. -/
theorem ncard_neighborSet_strongProd [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    ((G ⊠ H).neighborSet p).ncard =
      (G.closedNeighborSet p.1).ncard * (H.closedNeighborSet p.2).ncard - 1 := by
  have h1 := ncard_neighborSet_add_one_eq_ncard_closedNeighborSet (G ⊠ H) p
  rw [ncard_closedNeighborSet_strongProd] at h1; omega

/-- Commutativity isomorphism for the strong product of simple graphs. -/
@[simps!, simps toEquiv] def Iso.strongProdComm : G ⊠ H ≃g H ⊠ G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by simp only [strongProd_adj, Equiv.prodComm_apply, ne_eq, Prod.swap_inj]; tauto

/-- Associativity isomorphism for the strong product of simple graphs. -/
@[simps!, simps toEquiv] def Iso.strongProdAssoc : (G ⊠ H) ⊠ I ≃g G ⊠ (H ⊠ I) where
  toEquiv := Equiv.prodAssoc V W U
  map_rel_iff' := by simp only [strongProd_adj, Equiv.prodAssoc_apply, ne_eq, Prod.ext_iff]; tauto

/-- Congruence isomorphism for the strong product of simple graphs. -/
@[simps!, simps toEquiv] def Iso.strongProdCongr (f : G ≃g G') (g : H ≃g H') :
    G ⊠ H ≃g G' ⊠ H' where
  toEquiv := f.toEquiv.prodCongr g.toEquiv
  map_rel_iff' {x y} := by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
    simp [strongProd_adj, Prod.ext_iff, f.map_rel_iff, g.map_rel_iff]

/-- Left distributivity of the strong product over the disjoint sum of graphs. -/
@[simps!, simps toEquiv] def Iso.strongProdSumDistrib (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (H : SimpleGraph W) : (G₁ ⊕g G₂) ⊠ H ≃g (G₁ ⊠ H) ⊕g (G₂ ⊠ H) where
  toEquiv := Equiv.sumProdDistrib V₁ V₂ W
  map_rel_iff' {x y} := by
    rcases x with ⟨u | u, a⟩ <;> rcases y with ⟨v | v, b⟩ <;> simp [strongProd_adj, Prod.ext_iff]

lemma bot_strongProd_adj {x y : V × W} :
    ((⊥ : SimpleGraph V) ⊠ H).Adj x y ↔ x.1 = y.1 ∧ H.Adj x.2 y.2 := by
  rw [strongProd_adj_iff_three_cases]; simp

lemma strongProd_bot_adj {x y : V × W} :
    (G ⊠ (⊥ : SimpleGraph W)).Adj x y ↔ G.Adj x.1 y.1 ∧ x.2 = y.2 := by
  rw [strongProd_adj_iff_three_cases]; simp [and_comm]

/-- The strong product of two complete graphs is the complete graph on the product vertex set. -/
@[simp] theorem top_strongProd_top : (⊤ : SimpleGraph V) ⊠ (⊤ : SimpleGraph W) = ⊤ := by
  ext x y; simp only [strongProd_adj, top_adj]; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, em _, em _⟩⟩

end StrongProd

/-! ### Internal Neighborhood-Sequence Engine -/

section SeqEngine

variable {V W : Type*}

private def seqFootprint (N : V → Set V) (S : List V) (i : Fin S.length) : Set V :=
  N S[i] \ ⋃ (j : Fin S.length) (_ : j < i), N S[j]

private def IsSeqGrundy (N : V → Set V) (S : List V) : Prop :=
  ∀ i : Fin S.length, (seqFootprint N S i).Nonempty

private noncomputable def seqGrundyNum (N : V → Set V) : ℕ :=
  sSup {k : ℕ | ∃ S : List V, IsSeqGrundy N S ∧ S.length = k}

private lemma mem_seqFootprint_iff (N : V → Set V) (S : List V) (i : Fin S.length) (v : V) :
    v ∈ seqFootprint N S i ↔ v ∈ N S[i] ∧ ∀ j : Fin S.length, j < i → v ∉ N S[j] := by
  simp [seqFootprint]

private lemma mem_biUnion_list_iff (N : V → Set V) (S : List V) (v : V) :
    v ∈ (⋃ u ∈ {u | u ∈ S}, N u) ↔ ∃ i : Fin S.length, v ∈ N S[i] := by
  rw [Set.mem_iUnion₂]
  exact ⟨fun ⟨_, hu, hv⟩ ↦ let ⟨i, hi, hg⟩ := List.getElem_of_mem hu; ⟨⟨i, hi⟩, hg ▸ hv⟩,
    fun ⟨i, hv⟩ ↦ ⟨S[i], List.getElem_mem _, hv⟩⟩

private lemma seqFootprint_eq_sdiff_biUnion_take (N : V → Set V) (S : List V) (i : Fin S.length) :
    seqFootprint N S i = N S[i] \ ⋃ v ∈ {v | v ∈ S.take i}, N v := by
  ext v; simp only [mem_seqFootprint_iff, Set.mem_sdiff, mem_biUnion_list_iff, not_exists]
  refine and_congr_right fun _ ↦ ⟨fun h k hk ↦ ?_, fun h j hj hm ↦
    h ⟨j.1, by rw [List.length_take]; exact lt_min hj j.2⟩ (by simpa [List.getElem_take] using hm)⟩
  have hlt : k.1 < i.1 := lt_of_lt_of_le k.2 (List.length_take_le _ _)
  exact h ⟨k.1, lt_trans hlt i.2⟩ hlt (by simpa [List.getElem_take] using hk)

private lemma pairwiseDisjoint_seqFootprint (N : V → Set V) (S : List V) :
    Pairwise fun i j : Fin S.length ↦ Disjoint (seqFootprint N S i) (seqFootprint N S j) := by
  intro i j hij; rw [Set.disjoint_left]; intro v hvi hvj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ((mem_seqFootprint_iff N S j v).mp hvj).2 i hlt ((mem_seqFootprint_iff N S i v).mp hvi).1
  · exact ((mem_seqFootprint_iff N S i v).mp hvi).2 j hgt ((mem_seqFootprint_iff N S j v).mp hvj).1

private lemma iUnion_seqFootprint_eq_biUnion (N : V → Set V) (S : List V) :
    (⋃ i : Fin S.length, seqFootprint N S i) = ⋃ v ∈ {v | v ∈ S}, N v := by
  classical
  ext v; rw [Set.mem_iUnion, mem_biUnion_list_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, Set.sdiff_subset hi⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  let A : Finset (Fin S.length) := Finset.univ.filter fun j ↦ v ∈ N S[j]
  have hA : A.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact ⟨A.min' hA, (mem_seqFootprint_iff N S (A.min' hA) v).mpr
    ⟨(Finset.mem_filter.mp (A.min'_mem hA)).2, fun k hk hkv ↦
      not_lt_of_ge (A.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkv⟩)) hk⟩⟩

private lemma ncard_biUnion_eq_sum_ncard_seqFootprint [Finite V] (N : V → Set V) (S : List V) :
    (⋃ v ∈ {v | v ∈ S}, N v).ncard = ∑ i : Fin S.length, (seqFootprint N S i).ncard := by
  classical
  have hbi : ∀ s : Finset (Fin S.length), (⋃ i ∈ s, seqFootprint N S i).ncard =
      ∑ i ∈ s, (seqFootprint N S i).ncard := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih,
        Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
      exact Set.disjoint_iUnion₂_right.mpr fun j hj ↦
        pairwiseDisjoint_seqFootprint N S (ne_of_mem_of_not_mem hj ha).symm
  rw [← iUnion_seqFootprint_eq_biUnion]; simpa using hbi Finset.univ

private lemma isSeqGrundy_take {N : V → Set V} {S : List V} (hS : IsSeqGrundy N S) (n : ℕ) :
    IsSeqGrundy N (S.take n) := fun i ↦ by
  have hi : i.1 < S.length := by have := i.2; simp at this; omega
  obtain ⟨w, hw⟩ := hS ⟨i.1, hi⟩; rw [mem_seqFootprint_iff] at hw
  exact ⟨w, (mem_seqFootprint_iff N (S.take n) i w).mpr ⟨by simpa [List.getElem_take] using hw.1,
    fun j hj ↦ by simpa [List.getElem_take] using hw.2 ⟨j.1, lt_trans hj hi⟩ hj⟩⟩

private lemma isSeqGrundy_concat_iff (N : V → Set V) (S : List V) (v : V) :
    IsSeqGrundy N (S ++ [v]) ↔ IsSeqGrundy N S ∧ (N v \ ⋃ u ∈ {u | u ∈ S}, N u).Nonempty := by
  refine ⟨fun h ↦ ⟨by simpa only [List.take_left] using isSeqGrundy_take h S.length, ?_⟩,
    fun ⟨hS, hv⟩ i ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h ⟨S.length, by simp⟩; rw [seqFootprint_eq_sdiff_biUnion_take] at hw
    exact ⟨w, by simpa only [Fin.getElem_fin, List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_singleton, List.take_left] using hw⟩
  · by_cases hi : i.1 < S.length
    · obtain ⟨w, hw⟩ := hS ⟨i.1, hi⟩; rw [mem_seqFootprint_iff] at hw
      exact ⟨w, (mem_seqFootprint_iff N (S ++ [v]) i w).mpr
        ⟨by simpa [List.getElem_append_left hi] using hw.1, fun j hj ↦ by
          simpa [List.getElem_append_left (lt_trans hj hi)] using hw.2 ⟨j.1, lt_trans hj hi⟩ hj⟩⟩
    · have hieq : i.1 = S.length := by have := i.2; simp at this; omega
      rw [seqFootprint_eq_sdiff_biUnion_take]
      simpa only [Fin.getElem_fin, show (S ++ [v])[i.1]'i.2 = v by simp [hieq],
        show (S ++ [v]).take i.1 = S by rw [hieq]; exact List.take_left] using hv

private lemma isSeqGrundy_nodup {N : V → Set V} {S : List V} (hS : IsSeqGrundy N S) : S.Nodup := by
  rw [List.nodup_iff_injective_getElem]; intro i j hij; dsimp only at hij; by_contra hne
  have step : ∀ {a b : Fin S.length}, a < b → S[a] = S[b] → False := fun {a b} hab heq ↦
    let ⟨_, hw⟩ := hS b
    ((mem_seqFootprint_iff ..).mp hw).2 a hab (heq ▸ ((mem_seqFootprint_iff ..).mp hw).1)
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ step h hij) (fun h ↦ step h hij.symm)

private lemma isSeqGrundy_length_le_natCard [Finite V] {N : V → Set V} {S : List V}
    (hS : IsSeqGrundy N S) : S.length ≤ Nat.card V := by
  simpa using Nat.card_le_card_of_injective (fun i : Fin S.length ↦ S[i])
    (List.nodup_iff_injective_getElem.mp (isSeqGrundy_nodup hS))

private lemma bddAbove_seqGrundy_lengths [Finite V] (N : V → Set V) :
    BddAbove {k : ℕ | ∃ S : List V, IsSeqGrundy N S ∧ S.length = k} :=
  ⟨Nat.card V, fun _ ⟨_, hS, hlen⟩ ↦ hlen ▸ isSeqGrundy_length_le_natCard hS⟩

private lemma seqGrundyNum_le_iff [Finite V] (N : V → Set V) (n : ℕ) :
    seqGrundyNum N ≤ n ↔ ∀ S : List V, IsSeqGrundy N S → S.length ≤ n := by
  rw [seqGrundyNum, csSup_le_iff (bddAbove_seqGrundy_lengths N) ⟨0, [], fun i ↦ Fin.elim0 i, rfl⟩]
  exact ⟨fun h S hS ↦ h S.length ⟨S, hS, rfl⟩, fun h _ ⟨S, hS, hlen⟩ ↦ hlen ▸ h S hS⟩

private lemma exists_isSeqGrundy_length_eq [Finite V] (N : V → Set V) :
    ∃ S : List V, IsSeqGrundy N S ∧ S.length = seqGrundyNum N :=
  Nat.sSup_mem (s := {k : ℕ | ∃ S : List V, IsSeqGrundy N S ∧ S.length = k})
    ⟨0, [], fun i ↦ Fin.elim0 i, rfl⟩ (bddAbove_seqGrundy_lengths N)

private lemma isSeqGrundy_map_of_inj {N₁ : V → Set V} {N₂ : W → Set W} (ι : V → W)
    (hinj : Function.Injective ι) (hι : ∀ v, N₂ (ι v) = ι '' N₁ v) {S : List V}
    (hS : IsSeqGrundy N₁ S) : IsSeqGrundy N₂ (S.map ι) := fun i ↦ by
  have hi : i.1 < S.length := by simpa using i.2
  obtain ⟨w, hw⟩ := hS ⟨i.1, hi⟩; rw [mem_seqFootprint_iff] at hw
  refine ⟨ι w, (mem_seqFootprint_iff N₂ (S.map ι) i (ι w)).mpr ⟨?_, fun j hj hmem ↦ ?_⟩⟩
  · simpa only [Fin.getElem_fin, List.getElem_map, hι] using Set.mem_image_of_mem ι hw.1
  · simp only [Fin.getElem_fin, List.getElem_map, hι] at hmem
    obtain ⟨u, hu, heu⟩ := hmem; exact hw.2 ⟨j.1, lt_trans hj hi⟩ hj (hinj heu ▸ hu)

private lemma equiv_symm_image {N₁ : V → Set V} {N₂ : W → Set W} (e : V ≃ W)
    (he : ∀ v, e '' N₁ v = N₂ (e v)) (w : W) : e.symm '' N₂ w = N₁ (e.symm w) := by
  rw [← e.apply_symm_apply w, ← he (e.symm w), Set.image_image]; simp

private lemma isSeqGrundy_map_iff_of_equiv {N₁ : V → Set V} {N₂ : W → Set W} (e : V ≃ W)
    (he : ∀ v, e '' N₁ v = N₂ (e v)) (S : List V) :
    IsSeqGrundy N₂ (S.map e) ↔ IsSeqGrundy N₁ S :=
  ⟨fun h ↦ (by simp [List.map_map] : (S.map e).map e.symm = S) ▸
      isSeqGrundy_map_of_inj e.symm e.symm.injective (fun w ↦ (equiv_symm_image e he w).symm) h,
   isSeqGrundy_map_of_inj e e.injective fun v ↦ (he v).symm⟩

private lemma seqGrundyNum_eq_of_equiv {N₁ : V → Set V} {N₂ : W → Set W} (e : V ≃ W)
    (he : ∀ v, e '' N₁ v = N₂ (e v)) : seqGrundyNum N₁ = seqGrundyNum N₂ := by
  rw [seqGrundyNum, seqGrundyNum]; congr 1; ext k
  exact ⟨fun ⟨S, hS, hl⟩ ↦ ⟨S.map e, (isSeqGrundy_map_iff_of_equiv e he S).mpr hS, by simp [hl]⟩,
    fun ⟨T, hT, hl⟩ ↦ ⟨T.map e.symm,
      (isSeqGrundy_map_iff_of_equiv e.symm (equiv_symm_image e he) T).mpr hT, by simp [hl]⟩⟩

private lemma isSeqGrundy_sum_proj_step {α β : Type*} {Nα : α → Set α} {Nβ : β → Set β}
    (ι : α → β) (p : β → Option α) (hp : ∀ y a, p y = some a → y = ι a)
    (hN : ∀ a, Nβ (ι a) = ι '' Nα a) {U₀ : List β} {a : α}
    (h : (Nβ (ι a) \ ⋃ y ∈ {y | y ∈ U₀}, Nβ y).Nonempty) :
    (Nα a \ ⋃ x ∈ {x | x ∈ U₀.filterMap p}, Nα x).Nonempty := by
  obtain ⟨_, hz_in, hz_not⟩ := h; rw [hN] at hz_in; obtain ⟨u, hu, rfl⟩ := hz_in
  refine ⟨u, hu, fun hmem ↦ hz_not ?_⟩
  rw [Set.mem_iUnion₂] at hmem ⊢; obtain ⟨x, hx, hux⟩ := hmem
  simp only [Set.mem_ofPred_eq, List.mem_filterMap] at hx; obtain ⟨y, hy, hyx⟩ := hx
  exact ⟨ι x, hp y x hyx ▸ hy, by rw [hN]; exact Set.mem_image_of_mem ι hux⟩

private lemma seqGrundyNum_sum [Finite V] [Finite W] {N₁ : V → Set V} {N₂ : W → Set W}
    {N : V ⊕ W → Set (V ⊕ W)} (hL : ∀ v, N (Sum.inl v) = Sum.inl '' N₁ v)
    (hR : ∀ w, N (Sum.inr w) = Sum.inr '' N₂ w) :
    seqGrundyNum N = seqGrundyNum N₁ + seqGrundyNum N₂ := by
  refine le_antisymm ((seqGrundyNum_le_iff N _).mpr fun U hU ↦ ?_) ?_
  · let pL : V ⊕ W → Option V := fun x ↦ match x with | .inl v => some v | .inr _ => none
    let pR : V ⊕ W → Option W := fun x ↦ match x with | .inl _ => none | .inr w => some w
    have hProj : IsSeqGrundy N₁ (U.filterMap pL) ∧ IsSeqGrundy N₂ (U.filterMap pR) ∧
        (U.filterMap pL).length + (U.filterMap pR).length = U.length := by
      induction U using List.reverseRecOn with
      | nil => exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, rfl⟩
      | append_singleton U₀ x ih =>
        rw [isSeqGrundy_concat_iff] at hU; obtain ⟨hS, hT, hlen⟩ := ih hU.1
        rcases x with v | w
        · simp only [List.filterMap_append, show [Sum.inl v].filterMap pL = [v] from rfl,
            show [Sum.inl v].filterMap pR = [] from rfl, List.append_nil, List.length_append,
            List.length_singleton]
          exact ⟨(isSeqGrundy_concat_iff N₁ _ v).mpr ⟨hS, isSeqGrundy_sum_proj_step Sum.inl pL
            (fun y a hy ↦ by cases y <;> simp_all [pL]) hL hU.2⟩, hT, by omega⟩
        · simp only [List.filterMap_append, show [Sum.inr w].filterMap pL = [] from rfl,
            show [Sum.inr w].filterMap pR = [w] from rfl, List.append_nil, List.length_append,
            List.length_singleton]
          exact ⟨hS, (isSeqGrundy_concat_iff N₂ _ w).mpr ⟨hT, isSeqGrundy_sum_proj_step Sum.inr pR
            (fun y a hy ↦ by cases y <;> simp_all [pR]) hR hU.2⟩, by omega⟩
    rw [← hProj.2.2]
    exact Nat.add_le_add (le_csSup (bddAbove_seqGrundy_lengths N₁) ⟨_, hProj.1, rfl⟩)
      (le_csSup (bddAbove_seqGrundy_lengths N₂) ⟨_, hProj.2.1, rfl⟩)
  · obtain ⟨S, hS, hSlen⟩ := exists_isSeqGrundy_length_eq N₁
    obtain ⟨T, hT, hTlen⟩ := exists_isSeqGrundy_length_eq N₂
    have hApp : IsSeqGrundy N (S.map Sum.inl ++ T.map Sum.inr) := by
      clear hTlen; induction T using List.reverseRecOn with
      | nil => simpa using isSeqGrundy_map_of_inj Sum.inl Sum.inl_injective hL hS
      | append_singleton T₀ w ih =>
        rw [List.map_append, List.map_singleton, ← List.append_assoc, isSeqGrundy_concat_iff]
        rw [isSeqGrundy_concat_iff] at hT; obtain ⟨b, hb_in, hb_not⟩ := hT.2
        refine ⟨ih hT.1, Sum.inr b, by rw [hR]; exact Set.mem_image_of_mem _ hb_in, fun hmem ↦ ?_⟩
        rw [Set.mem_iUnion₂] at hmem; obtain ⟨x, hx, hbx⟩ := hmem
        simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_map] at hx
        rcases hx with ⟨_, _, rfl⟩ | ⟨y, hy, rfl⟩
        · rw [hL] at hbx; rcases hbx with ⟨_, _, h⟩; exact absurd h (by simp)
        · rw [hR] at hbx; rcases hbx with ⟨b', hb', h⟩
          exact hb_not (Set.mem_biUnion hy (Sum.inr.inj h ▸ hb'))
    simpa [seqGrundyNum, hSlen, hTlen] using le_csSup (bddAbove_seqGrundy_lengths N) ⟨_, hApp, rfl⟩

private lemma seqGrundyNum_mul_le_prod [Finite V] [Finite W] {N₁ : V → Set V} {N₂ : W → Set W}
    {N : V × W → Set (V × W)} (hP : ∀ p, N p = N₁ p.1 ×ˢ N₂ p.2) :
    seqGrundyNum N₁ * seqGrundyNum N₂ ≤ seqGrundyNum N := by
  have hApp : ∀ {U₀ : List (V × W)}, IsSeqGrundy N U₀ → ∀ {u a : V}, a ∈ N₁ u →
      (∀ p ∈ U₀, a ∉ N₁ p.1) → ∀ {T : List W}, IsSeqGrundy N₂ T →
      IsSeqGrundy N (U₀ ++ T.map fun v ↦ (u, v)) := fun {U₀} hU₀ {u a} ha_in ha_not {T} hT ↦ by
    induction T using List.reverseRecOn with
    | nil => simpa using hU₀
    | append_singleton T₀ v ih =>
      rw [List.map_append, List.map_singleton, ← List.append_assoc, isSeqGrundy_concat_iff]
      rw [isSeqGrundy_concat_iff] at hT; obtain ⟨b, hb_in, hb_not⟩ := hT.2
      refine ⟨ih hT.1, (a, b), by rw [hP]; exact ⟨ha_in, hb_in⟩, fun hmem ↦ ?_⟩
      rw [Set.mem_iUnion₂] at hmem; obtain ⟨p, hp, habp⟩ := hmem; rw [hP] at habp
      simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_map] at hp
      rcases hp with hp | ⟨y, hy, rfl⟩
      · exact ha_not p hp habp.1
      · exact hb_not (Set.mem_biUnion hy habp.2)
  obtain ⟨S, hS, hSlen⟩ := exists_isSeqGrundy_length_eq N₁
  obtain ⟨T, hT, hTlen⟩ := exists_isSeqGrundy_length_eq N₂
  have hU : IsSeqGrundy N (S.flatMap fun u ↦ T.map fun v ↦ (u, v)) := by
    clear hSlen; induction S using List.reverseRecOn with
    | nil => exact fun i ↦ Fin.elim0 i
    | append_singleton S₀ u ih =>
      rw [List.flatMap_append, List.flatMap_singleton]; rw [isSeqGrundy_concat_iff] at hS
      obtain ⟨a, ha_in, ha_not⟩ := hS.2
      refine hApp (ih hS.1) ha_in (fun p hp ha' ↦ ?_) hT
      simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨x, hx, _, _, rfl⟩ := hp; exact ha_not (Set.mem_biUnion hx ha')
  simpa [seqGrundyNum, List.length_flatMap, List.map_const', hSlen, hTlen] using
    le_csSup (bddAbove_seqGrundy_lengths N) ⟨_, hU, rfl⟩

end SeqEngine

/-! ### 2. Grundy Domination (Closed Neighborhood Sequences) -/

section GrundyDomination

variable {V V₁ V₂ W : Type*}

/-- The **Grundy footprint** of position `i` in `S`: $N[S_i] \setminus \bigcup_{j < i} N[S_j]$. -/
def grundyFootprint (G : SimpleGraph V) (S : List V) (i : Fin S.length) : Set V :=
  G.closedNeighborSet S[i] \ ⋃ (j : Fin S.length) (_ : j < i), G.closedNeighborSet S[j]

lemma grundyFootprint_def (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.grundyFootprint S i =
      G.closedNeighborSet S[i] \ ⋃ (j : Fin S.length) (_ : j < i), G.closedNeighborSet S[j] := rfl

@[simp, grind =] lemma mem_grundyFootprint_iff (G : SimpleGraph V) (S : List V)
    (i : Fin S.length) (v : V) : v ∈ G.grundyFootprint S i ↔
      v ∈ G.closedNeighborSet S[i] ∧ ∀ j : Fin S.length, j < i → v ∉ G.closedNeighborSet S[j] :=
  mem_seqFootprint_iff G.closedNeighborSet S i v

lemma grundyFootprint_subset_closedNeighborSet (G : SimpleGraph V) (S : List V)
    (i : Fin S.length) : G.grundyFootprint S i ⊆ G.closedNeighborSet S[i] := Set.sdiff_subset

lemma grundyFootprint_eq_sdiff_setClosedNeighborSet_take (G : SimpleGraph V) (S : List V)
    (i : Fin S.length) :
    G.grundyFootprint S i = G.closedNeighborSet S[i] \ G.setClosedNeighborSet {v | v ∈ S.take i} :=
  G.setClosedNeighborSet_eq_biUnion_closedNeighborSet _ ▸
    seqFootprint_eq_sdiff_biUnion_take G.closedNeighborSet S i

lemma pairwiseDisjoint_grundyFootprint (G : SimpleGraph V) (S : List V) :
    Pairwise fun i j : Fin S.length ↦ Disjoint (G.grundyFootprint S i) (G.grundyFootprint S j) :=
  pairwiseDisjoint_seqFootprint G.closedNeighborSet S

/-- The footprints along `S` partition its closed neighborhood $N[\widehat{S}]$. -/
theorem iUnion_grundyFootprint_eq_setClosedNeighborSet (G : SimpleGraph V) (S : List V) :
    (⋃ i : Fin S.length, G.grundyFootprint S i) = G.setClosedNeighborSet {v | v ∈ S} :=
  G.setClosedNeighborSet_eq_biUnion_closedNeighborSet _ ▸
    iUnion_seqFootprint_eq_biUnion G.closedNeighborSet S

/-- In a finite graph, $|N[\widehat{S}]|$ equals the sum of footprint cardinalities along `S`. -/
theorem ncard_setClosedNeighborSet_eq_sum_ncard_grundyFootprint [Finite V]
    (G : SimpleGraph V) (S : List V) :
    (G.setClosedNeighborSet {v | v ∈ S}).ncard =
      ∑ i : Fin S.length, (G.grundyFootprint S i).ncard :=
  G.setClosedNeighborSet_eq_biUnion_closedNeighborSet _ ▸
    ncard_biUnion_eq_sum_ncard_seqFootprint G.closedNeighborSet S

/-- A vertex sequence `S` is a **Grundy dominating sequence** (closed neighborhood sequence) of `G`
if every position `i` has a nonempty Grundy footprint $N[S_i] \setminus \bigcup_{j < i} N[S_j]$. -/
def IsGrundySeq (G : SimpleGraph V) (S : List V) : Prop :=
  ∀ i : Fin S.length, (G.grundyFootprint S i).Nonempty

lemma isGrundySeq_def (G : SimpleGraph V) (S : List V) :
    G.IsGrundySeq S = ∀ i : Fin S.length, (G.grundyFootprint S i).Nonempty := rfl

@[simp, grind =] lemma isGrundySeq_iff (G : SimpleGraph V) (S : List V) :
    G.IsGrundySeq S ↔ ∀ i : Fin S.length, (G.grundyFootprint S i).Nonempty := Iff.rfl

lemma isGrundySeq_nil (G : SimpleGraph V) : G.IsGrundySeq [] := fun i ↦ Fin.elim0 i

lemma isGrundySeq_singleton (G : SimpleGraph V) (v : V) : G.IsGrundySeq [v] := fun i ↦
  ⟨v, (mem_grundyFootprint_iff G [v] i v).mpr
    ⟨by simp [Fin.eq_zero i], fun j hj ↦ by have : j.1 < i.1 := hj; have : i.1 < 1 := i.2; omega⟩⟩

lemma isGrundySeq_concat_iff (G : SimpleGraph V) (S : List V) (v : V) :
    G.IsGrundySeq (S ++ [v]) ↔
      G.IsGrundySeq S ∧ (G.closedNeighborSet v \ G.setClosedNeighborSet {u | u ∈ S}).Nonempty :=
  G.setClosedNeighborSet_eq_biUnion_closedNeighborSet _ ▸
    isSeqGrundy_concat_iff G.closedNeighborSet S v

lemma IsGrundySeq.take {G : SimpleGraph V} {S : List V} (hS : G.IsGrundySeq S) (n : ℕ) :
    G.IsGrundySeq (S.take n) := isSeqGrundy_take hS n

/-- Every Grundy dominating sequence consists of pairwise distinct vertices. -/
theorem IsGrundySeq.nodup {G : SimpleGraph V} {S : List V} (hS : G.IsGrundySeq S) : S.Nodup :=
  isSeqGrundy_nodup hS

/-- In a finite graph, every Grundy dominating sequence has length at most `Nat.card V`. -/
theorem IsGrundySeq.length_le_natCard [Finite V] {G : SimpleGraph V} {S : List V}
    (hS : G.IsGrundySeq S) : S.length ≤ Nat.card V := isSeqGrundy_length_le_natCard hS

/-- Graph isomorphisms preserve Grundy dominating sequences. -/
theorem Iso.isGrundySeq_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : List V) : H.IsGrundySeq (S.map e) ↔ G.IsGrundySeq S :=
  isSeqGrundy_map_iff_of_equiv e.toEquiv e.image_closedNeighborSet S

/-- Positive witness for `SimpleGraph.IsGrundySeq` on the nontrivial graph `pathGraph 2`. -/
theorem exists_isGrundySeq_nontrivial :
    ∃ S : List (Fin 2), S ≠ [] ∧ (pathGraph 2).IsGrundySeq S :=
  ⟨[0], List.cons_ne_nil _ _, (pathGraph 2).isGrundySeq_singleton 0⟩

/-- Negative witness for `SimpleGraph.IsGrundySeq` on `pathGraph 2`: `[0, 1]` has distinct vertices
yet fails the Grundy footprint condition. -/
theorem exists_not_isGrundySeq_nontrivial :
    ∃ S : List (Fin 2), S.Nodup ∧ ¬ (pathGraph 2).IsGrundySeq S := by
  refine ⟨[0, 1], by decide, fun h ↦ ?_⟩
  obtain ⟨_, hw⟩ := h ⟨1, by decide⟩
  have hnot := ((mem_grundyFootprint_iff ..).mp hw).2 ⟨0, by decide⟩ (by decide)
  rw [pathGraph_two_eq_top, closedNeighborSet_top] at hnot; exact hnot trivial

/-- The **Grundy domination number** $\gamma_{\mathrm{gr}}(G)$: the supremum of lengths of Grundy
dominating sequences in `G`. -/
noncomputable def grundyDominationNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : List V, G.IsGrundySeq S ∧ S.length = k}

lemma grundyDominationNumber_def (G : SimpleGraph V) :
    G.grundyDominationNumber = sSup {k : ℕ | ∃ S : List V, G.IsGrundySeq S ∧ S.length = k} := rfl

lemma bddAbove_grundySeq_lengths [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : List V, G.IsGrundySeq S ∧ S.length = k} :=
  bddAbove_seqGrundy_lengths G.closedNeighborSet

lemma IsGrundySeq.length_le_grundyDominationNumber [Finite V] {G : SimpleGraph V} {S : List V}
    (hS : G.IsGrundySeq S) : S.length ≤ G.grundyDominationNumber :=
  le_csSup (bddAbove_grundySeq_lengths G) ⟨S, hS, rfl⟩

lemma grundyDominationNumber_le_iff [Finite V] (G : SimpleGraph V) (n : ℕ) :
    G.grundyDominationNumber ≤ n ↔ ∀ S : List V, G.IsGrundySeq S → S.length ≤ n :=
  seqGrundyNum_le_iff G.closedNeighborSet n

/-- Every finite graph admits a Grundy dominating sequence attaining $\gamma_{\mathrm{gr}}(G)$. -/
theorem exists_isGrundySeq_length_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : List V, G.IsGrundySeq S ∧ S.length = G.grundyDominationNumber :=
  exists_isSeqGrundy_length_eq G.closedNeighborSet

lemma grundyDominationNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.grundyDominationNumber ≤ Nat.card V :=
  (grundyDominationNumber_le_iff G _).mpr fun _ hS ↦ hS.length_le_natCard

lemma grundyDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.grundyDominationNumber ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using grundyDominationNumber_le_natCard G

lemma one_le_grundyDominationNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.grundyDominationNumber :=
  let ⟨v⟩ := ‹Nonempty V›; (G.isGrundySeq_singleton v).length_le_grundyDominationNumber

lemma grundyDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.grundyDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero ((grundyDominationNumber_le_natCard G).trans_eq Nat.card_of_isEmpty)

@[grind =] lemma grundyDominationNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.grundyDominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by have := G.one_le_grundyDominationNumber; omega,
    fun _ ↦ G.grundyDominationNumber_of_isEmpty⟩

/-- Every maximum-length Grundy dominating sequence of a finite graph dominates the entire vertex
set. -/
theorem IsGrundySeq.isDominatingSet_of_length_eq [Finite V] {G : SimpleGraph V} {S : List V}
    (hS : G.IsGrundySeq S) (hlen : S.length = G.grundyDominationNumber) :
    G.IsDominatingSet {v : V | v ∈ S} := by
  refine isDominatingSet_iff.mpr fun v ↦ or_iff_not_imp_left.mpr fun hv ↦ ?_
  by_contra hnot
  have hnot_mem : v ∉ G.setClosedNeighborSet {u : V | u ∈ S} := fun hm ↦ by
    rw [mem_setClosedNeighborSet] at hm
    exact hm.elim hv fun ⟨u, hu, huv⟩ ↦ hnot ⟨u, hu, huv.symm⟩
  have hS' : G.IsGrundySeq (S ++ [v]) :=
    (G.isGrundySeq_concat_iff S v).mpr ⟨hS, v, Or.inl rfl, hnot_mem⟩
  have hle := hS'.length_le_grundyDominationNumber
  simp only [List.length_append, List.length_singleton] at hle
  omega

/-- Graph isomorphisms preserve the Grundy domination number. -/
theorem Iso.grundyDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.grundyDominationNumber = H.grundyDominationNumber :=
  seqGrundyNum_eq_of_equiv e.toEquiv e.image_closedNeighborSet

/-- The edgeless graph on a finite vertex set has Grundy domination number `Nat.card V`. -/
theorem grundyDominationNumber_bot [Finite V] :
    (⊥ : SimpleGraph V).grundyDominationNumber = Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine le_antisymm (grundyDominationNumber_le_natCard ⊥) ?_
  let S : List V := (Finset.univ : Finset V).toList
  have hS : (⊥ : SimpleGraph V).IsGrundySeq S := fun i ↦
    ⟨S[i], (mem_grundyFootprint_iff ⊥ S i S[i]).mpr ⟨by simp, fun j hj hmem ↦ by
      rw [closedNeighborSet_bot, Set.mem_singleton_iff] at hmem
      exact (ne_of_lt hj) (List.nodup_iff_injective_getElem.mp (Finset.nodup_toList _) hmem.symm)⟩⟩
  simpa [S, Nat.card_eq_fintype_card] using hS.length_le_grundyDominationNumber

/-- Every nonempty finite complete graph has Grundy domination number `1`. -/
theorem grundyDominationNumber_top [Finite V] [Nonempty V] :
    (⊤ : SimpleGraph V).grundyDominationNumber = 1 := by
  refine le_antisymm ((grundyDominationNumber_le_iff ⊤ 1).mpr fun S hS ↦ ?_)
    (one_le_grundyDominationNumber ⊤)
  by_contra hlt; obtain ⟨_, hw⟩ := hS ⟨1, by omega⟩
  have hnot :=
    ((mem_grundyFootprint_iff ..).mp hw).2 ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  rw [closedNeighborSet_top] at hnot; exact hnot trivial

/-- The empty complete graph has Grundy domination number `0`. -/
@[simp] theorem grundyDominationNumber_top_of_isEmpty [IsEmpty V] :
    (⊤ : SimpleGraph V).grundyDominationNumber = 0 := grundyDominationNumber_of_isEmpty ⊤

/-- The Grundy domination number is additive over disjoint unions of finite graphs. -/
theorem grundyDominationNumber_sum [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).grundyDominationNumber = G.grundyDominationNumber + H.grundyDominationNumber :=
  seqGrundyNum_sum (fun v ↦ by ext (u | w) <;> simp [mem_closedNeighborSet])
    (fun w ↦ by ext (u | z) <;> simp [mem_closedNeighborSet])

/-- A finite graph attains $\gamma_{\mathrm{gr}}(G) = |V|$ iff it is edgeless. -/
theorem grundyDominationNumber_eq_natCard_iff_eq_bot [Finite V] (G : SimpleGraph V) :
    G.grundyDominationNumber = Nat.card V ↔ G = ⊥ := by
  classical
  refine ⟨fun hcard ↦ ?_, fun hbot ↦ hbot ▸ grundyDominationNumber_bot⟩
  by_contra hne
  obtain ⟨u, v, huv⟩ : ∃ u v : V, G.Adj u v := by
    by_contra h; push Not at h; exact hne (by ext u v; simp [h u v])
  obtain ⟨S, hS, hSlen⟩ := exists_isGrundySeq_length_eq G
  have : Fintype V := Fintype.ofFinite V
  have hu : u ∈ S := List.mem_toFinset.mp <| (Finset.eq_univ_of_card S.toFinset (by
    rw [List.toFinset_card_of_nodup hS.nodup, hSlen, hcard, Nat.card_eq_fintype_card])) ▸
      Finset.mem_univ u
  let A : Finset (Fin S.length) := Finset.univ.filter fun i ↦ ∃ w : V, G.Adj S[i] w
  have hA : A.Nonempty := let ⟨i, hi, hget⟩ := List.getElem_of_mem hu
    ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hget ▸ huv⟩⟩
  let i₀ := A.min' hA; obtain ⟨w, hw⟩ := (Finset.mem_filter.mp (A.min'_mem hA)).2
  have hmin : ∀ j : Fin S.length, j < i₀ → ∀ z : V, ¬ G.Adj S[j] z := fun j hj z hjs ↦
    not_lt_of_ge (A.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hjs⟩)) hj
  have htwo : 2 ≤ (G.grundyFootprint S i₀).ncard := by
    have hnc := Set.ncard_le_ncard (s := ({S[i₀], w} : Set V)) (t := G.grundyFootprint S i₀)
      (Set.pair_subset_iff.mpr
        ⟨(mem_grundyFootprint_iff G S i₀ S[i₀]).mpr ⟨Or.inl rfl, fun j hj hmem ↦ hmem.elim
          (fun heq ↦ (ne_of_lt hj) (List.nodup_iff_injective_getElem.mp hS.nodup heq.symm))
          (hmin j hj S[i₀])⟩,
         (mem_grundyFootprint_iff G S i₀ w).mpr ⟨Or.inr hw, fun j hj hmem ↦ hmem.elim
          (fun heq ↦ hmin j hj S[i₀] (heq ▸ hw.symm)) (hmin j hj w)⟩⟩) (Set.toFinite _)
    rwa [Set.ncard_pair (G.ne_of_adj hw)] at hnc
  have hsplit := (Finset.add_sum_erase Finset.univ (fun i ↦ (G.grundyFootprint S i).ncard)
    (Finset.mem_univ i₀)).symm
  have herase : S.length - 1 ≤ ∑ i ∈ Finset.univ.erase i₀, (G.grundyFootprint S i).ncard :=
    (by simp : S.length - 1 = ∑ _i ∈ Finset.univ.erase i₀, 1).trans_le
      (Finset.sum_le_sum fun i _ ↦ (Set.ncard_pos (Set.toFinite _)).mpr (hS i))
  have hle : ∑ i : Fin S.length, (G.grundyFootprint S i).ncard ≤ Nat.card V :=
    (ncard_setClosedNeighborSet_eq_sum_ncard_grundyFootprint G S) ▸
      (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (Set.ncard_univ V)
  have := Fin.pos i₀; omega

/-- Every path graph `pathGraph n` with `n ≥ 2` vertices has Grundy domination number `n - 1`. -/
theorem grundyDominationNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).grundyDominationNumber = n - 1 := by
  refine le_antisymm ?_ ?_
  · have hne : pathGraph n ≠ ⊥ := fun h ↦ by
      have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := pathGraph_adj.mpr (Or.inl rfl)
      rw [h] at hadj; exact hadj
    have hle := grundyDominationNumber_le_natCard (pathGraph n)
    have hneq := mt (grundyDominationNumber_eq_natCard_iff_eq_bot (pathGraph n)).mp hne
    simp only [Nat.card_fin] at hle hneq; omega
  · let S : List (Fin n) := List.ofFn fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩
    have hS : (pathGraph n).IsGrundySeq S := fun i ↦ by
      have hi : i.1 < n - 1 := by simpa [S] using i.2
      refine ⟨⟨i.1 + 1, by omega⟩, (mem_grundyFootprint_iff (pathGraph n) S i _).mpr
        ⟨Or.inr (pathGraph_adj.mpr (Or.inl (by simp [S]))), fun j hj hmem ↦ ?_⟩⟩
      have hval : S[j].1 = j.1 := by simp [S]
      rcases hmem with heq | hadj
      · have := congrArg Fin.val heq; simp only [hval] at this; omega
      · rw [mem_neighborSet, pathGraph_adj] at hadj; simp only [hval] at hadj; omega
    simpa [S] using hS.length_le_grundyDominationNumber

/-- The 2-vertex path graph `pathGraph 2` has Grundy domination number `1`. -/
@[simp] theorem grundyDominationNumber_pathGraph_two : (pathGraph 2).grundyDominationNumber = 1 :=
  grundyDominationNumber_pathGraph (by decide)

/-- The 1-vertex path graph `pathGraph 1` has Grundy domination number `1`. -/
@[simp] theorem grundyDominationNumber_pathGraph_one :
    (pathGraph 1).grundyDominationNumber = 1 := by
  rw [show pathGraph 1 = ⊤ by ext u v; fin_cases u; fin_cases v; simp, grundyDominationNumber_top]

/-- **Supermultiplicativity of the Grundy domination number under strong products**:
$\gamma_{\mathrm{gr}}(G) \cdot \gamma_{\mathrm{gr}}(H) \le \gamma_{\mathrm{gr}}(G \boxtimes H)$. -/
theorem grundyDominationNumber_mul_le_strongProd [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.grundyDominationNumber * H.grundyDominationNumber ≤ (G ⊠ H).grundyDominationNumber :=
  seqGrundyNum_mul_le_prod (closedNeighborSet_strongProd G H)

/-- Strong product with `⊤` on the left preserves multiplicativity of $\gamma_{\mathrm{gr}}$. -/
theorem grundyDominationNumber_top_strongProd [Finite V] [Finite W] (H : SimpleGraph W) :
    ((⊤ : SimpleGraph V) ⊠ H).grundyDominationNumber =
      (⊤ : SimpleGraph V).grundyDominationNumber * H.grundyDominationNumber := by
  by_cases hne : Nonempty V
  · rw [grundyDominationNumber_top, one_mul]
    refine le_antisymm ((grundyDominationNumber_le_iff _ _).mpr fun U hU ↦ ?_)
      (by simpa [grundyDominationNumber_top] using
        grundyDominationNumber_mul_le_strongProd (⊤ : SimpleGraph V) H)
    have hmap : H.IsGrundySeq (U.map Prod.snd) := fun i ↦ by
      have hi : i.1 < U.length := by simpa using i.2
      obtain ⟨⟨_, b⟩, hab⟩ := hU ⟨i.1, hi⟩
      rw [mem_grundyFootprint_iff, closedNeighborSet_strongProd, closedNeighborSet_top] at hab
      exact ⟨b, (mem_grundyFootprint_iff H (U.map Prod.snd) i b).mpr
        ⟨by simpa using hab.1.2, fun j hj hmem ↦ by
          have hnot := hab.2 ⟨j.1, lt_trans hj hi⟩ hj
          rw [closedNeighborSet_strongProd, closedNeighborSet_top] at hnot
          exact hnot ⟨trivial, by simpa using hmem⟩⟩⟩
    simpa using hmap.length_le_grundyDominationNumber
  · have : IsEmpty V := not_nonempty_iff.mp hne; simp [grundyDominationNumber_of_isEmpty]

/-- Strong product with `⊤` on the right preserves multiplicativity of $\gamma_{\mathrm{gr}}$. -/
theorem grundyDominationNumber_strongProd_top [Finite V] [Finite W] (G : SimpleGraph V) :
    (G ⊠ (⊤ : SimpleGraph W)).grundyDominationNumber =
      G.grundyDominationNumber * (⊤ : SimpleGraph W).grundyDominationNumber := by
  rw [(Iso.strongProdComm (G := G) (H := ⊤)).grundyDominationNumber_eq,
    grundyDominationNumber_top_strongProd, mul_comm]

/-- The Grundy domination number distributes additively over disjoint sums in a strong product. -/
theorem grundyDominationNumber_sum_strongProd [Finite V₁] [Finite V₂] [Finite W]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (H : SimpleGraph W) :
    ((G₁ ⊕g G₂) ⊠ H).grundyDominationNumber =
      (G₁ ⊠ H).grundyDominationNumber + (G₂ ⊠ H).grundyDominationNumber := by
  rw [(Iso.strongProdSumDistrib G₁ G₂ H).grundyDominationNumber_eq, grundyDominationNumber_sum]

/-- Strong product with `⊥` on the left scales $\gamma_{\mathrm{gr}}$ by `Nat.card V`. -/
theorem grundyDominationNumber_bot_strongProd [Finite V] [Finite W] (H : SimpleGraph W) :
    ((⊥ : SimpleGraph V) ⊠ H).grundyDominationNumber = Nat.card V * H.grundyDominationNumber := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let iso : (⊥ : SimpleGraph V) ≃g (⊥ : SimpleGraph (Fin n)) := ⟨e, by simp⟩
  rw [Nat.card_congr e, Nat.card_fin, (Iso.strongProdCongr iso Iso.refl).grundyDominationNumber_eq]
  suffices ∀ m : ℕ, ((⊥ : SimpleGraph (Fin m)) ⊠ H).grundyDominationNumber =
      m * H.grundyDominationNumber from this n
  intro m; induction m with
  | zero => simp [grundyDominationNumber_of_isEmpty]
  | succ k ih =>
    let eSum : (⊥ : SimpleGraph (Fin (k + 1))) ≃g
        (⊥ : SimpleGraph (Fin k)) ⊕g (⊥ : SimpleGraph (Fin 1)) :=
      ⟨finSumFinEquiv.symm, by
        intro a b; cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp⟩
    let eUnit : ((⊥ : SimpleGraph (Fin 1)) ⊠ H) ≃g H :=
      ⟨Equiv.uniqueProd W (Fin 1), by
        rintro ⟨a, _⟩ ⟨b, _⟩; rw [bot_strongProd_adj]; simp [Subsingleton.elim a b]⟩
    rw [(Iso.strongProdCongr eSum Iso.refl).grundyDominationNumber_eq,
      grundyDominationNumber_sum_strongProd, ih, eUnit.grundyDominationNumber_eq, add_mul, one_mul]

/-- Strong product with `⊥` on the right scales $\gamma_{\mathrm{gr}}$ by `Nat.card W`. -/
theorem grundyDominationNumber_strongProd_bot [Finite V] [Finite W] (G : SimpleGraph V) :
    (G ⊠ (⊥ : SimpleGraph W)).grundyDominationNumber = G.grundyDominationNumber * Nat.card W := by
  rw [(Iso.strongProdComm (G := G) (H := ⊥)).grundyDominationNumber_eq,
    grundyDominationNumber_bot_strongProd, mul_comm]

end GrundyDomination

/-! ### 3. Total Grundy Domination (Open Neighborhood Sequences) -/

section TotalGrundyDomination

variable {V W : Type*}

/-- The **total Grundy footprint** of position `i` in `S`:
$N(S_i) \setminus \bigcup_{j < i} N(S_j)$. -/
def totalGrundyFootprint (G : SimpleGraph V) (S : List V) (i : Fin S.length) : Set V :=
  G.neighborSet S[i] \ ⋃ (j : Fin S.length) (_ : j < i), G.neighborSet S[j]

lemma totalGrundyFootprint_def (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.totalGrundyFootprint S i =
      G.neighborSet S[i] \ ⋃ (j : Fin S.length) (_ : j < i), G.neighborSet S[j] := rfl

@[simp, grind =] lemma mem_totalGrundyFootprint_iff (G : SimpleGraph V) (S : List V)
    (i : Fin S.length) (v : V) : v ∈ G.totalGrundyFootprint S i ↔
      v ∈ G.neighborSet S[i] ∧ ∀ j : Fin S.length, j < i → v ∉ G.neighborSet S[j] :=
  mem_seqFootprint_iff G.neighborSet S i v

lemma totalGrundyFootprint_subset_neighborSet (G : SimpleGraph V) (S : List V)
    (i : Fin S.length) : G.totalGrundyFootprint S i ⊆ G.neighborSet S[i] := Set.sdiff_subset

lemma totalGrundyFootprint_eq_sdiff_setNeighborSet_take (G : SimpleGraph V) (S : List V)
    (i : Fin S.length) :
    G.totalGrundyFootprint S i = G.neighborSet S[i] \ G.setNeighborSet {v | v ∈ S.take i} :=
  seqFootprint_eq_sdiff_biUnion_take G.neighborSet S i

/-- A vertex sequence `S` is a **total Grundy dominating sequence** (open neighborhood sequence) of
`G` if every position `i` has a nonempty open-neighborhood footprint. -/
def IsTotalGrundySeq (G : SimpleGraph V) (S : List V) : Prop :=
  ∀ i : Fin S.length, (G.totalGrundyFootprint S i).Nonempty

lemma isTotalGrundySeq_def (G : SimpleGraph V) (S : List V) :
    G.IsTotalGrundySeq S = ∀ i : Fin S.length, (G.totalGrundyFootprint S i).Nonempty := rfl

@[simp, grind =] lemma isTotalGrundySeq_iff (G : SimpleGraph V) (S : List V) :
    G.IsTotalGrundySeq S ↔ ∀ i : Fin S.length, (G.totalGrundyFootprint S i).Nonempty := Iff.rfl

lemma isTotalGrundySeq_nil (G : SimpleGraph V) : G.IsTotalGrundySeq [] := fun i ↦ Fin.elim0 i

lemma isTotalGrundySeq_singleton_iff (G : SimpleGraph V) (v : V) :
    G.IsTotalGrundySeq [v] ↔ (G.neighborSet v).Nonempty :=
  ⟨fun h ↦ let ⟨w, hw⟩ := h ⟨0, Nat.zero_lt_one⟩;
      ⟨w, (mem_totalGrundyFootprint_iff ..).mp hw |>.1⟩,
    fun ⟨w, hw⟩ i ↦ ⟨w, (mem_totalGrundyFootprint_iff G [v] i w).mpr
      ⟨by simpa [Fin.eq_zero i] using hw,
       fun j hj ↦ by have : j.1 < i.1 := hj; have : i.1 < 1 := i.2; omega⟩⟩⟩

lemma isTotalGrundySeq_concat_iff (G : SimpleGraph V) (S : List V) (v : V) :
    G.IsTotalGrundySeq (S ++ [v]) ↔
      G.IsTotalGrundySeq S ∧ (G.neighborSet v \ G.setNeighborSet {u | u ∈ S}).Nonempty :=
  isSeqGrundy_concat_iff G.neighborSet S v

lemma IsTotalGrundySeq.take {G : SimpleGraph V} {S : List V} (hS : G.IsTotalGrundySeq S) (n : ℕ) :
    G.IsTotalGrundySeq (S.take n) := isSeqGrundy_take hS n

/-- Every total Grundy dominating sequence consists of pairwise distinct vertices. -/
theorem IsTotalGrundySeq.nodup {G : SimpleGraph V} {S : List V} (hS : G.IsTotalGrundySeq S) :
    S.Nodup := isSeqGrundy_nodup hS

/-- In a finite graph, every total Grundy dominating sequence has length at most `Nat.card V`. -/
theorem IsTotalGrundySeq.length_le_natCard [Finite V] {G : SimpleGraph V} {S : List V}
    (hS : G.IsTotalGrundySeq S) : S.length ≤ Nat.card V := isSeqGrundy_length_le_natCard hS

private lemma iso_image_neighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    e '' G.neighborSet v = H.neighborSet (e v) := by
  ext w
  exact ⟨fun ⟨_, hu, hwu⟩ ↦ hwu ▸ (by simpa [mem_neighborSet, e.map_rel_iff] using hu),
    fun hw ↦ ⟨e.symm w, by simpa [mem_neighborSet, ← e.map_rel_iff] using hw, e.apply_symm_apply w⟩⟩

/-- Graph isomorphisms preserve total Grundy dominating sequences. -/
theorem Iso.isTotalGrundySeq_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : List V) : H.IsTotalGrundySeq (S.map e) ↔ G.IsTotalGrundySeq S :=
  isSeqGrundy_map_iff_of_equiv e.toEquiv (iso_image_neighborSet e) S

/-- Positive witness for `SimpleGraph.IsTotalGrundySeq` on the nontrivial graph `⊤` on `Fin 2`. -/
theorem exists_isTotalGrundySeq_nontrivial :
    ∃ S : List (Fin 2), S ≠ [] ∧ (⊤ : SimpleGraph (Fin 2)).IsTotalGrundySeq S := by
  refine ⟨[0, 1], List.cons_ne_nil _ _, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨1, (mem_totalGrundyFootprint_iff ..).mpr ⟨by decide, fun _ hj ↦ absurd hj (by simp)⟩⟩
  · refine ⟨0, (mem_totalGrundyFootprint_iff ..).mpr ⟨by decide, fun j hj hmem ↦ ?_⟩⟩
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp hj); subst hj0; simp at hmem

/-- Negative witness for `SimpleGraph.IsTotalGrundySeq` on the nontrivial graph `⊥` on `Fin 2`. -/
theorem exists_not_isTotalGrundySeq_nontrivial :
    ∃ S : List (Fin 2), S ≠ [] ∧ ¬ (⊥ : SimpleGraph (Fin 2)).IsTotalGrundySeq S :=
  ⟨[0], List.cons_ne_nil _ _, fun h ↦ by rw [isTotalGrundySeq_singleton_iff] at h; simp at h⟩

/-- The **total Grundy domination number** $\gamma_{\mathrm{gr}}^t(G)$: the supremum of lengths
of total Grundy dominating sequences in `G`. -/
noncomputable def totalGrundyDominationNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : List V, G.IsTotalGrundySeq S ∧ S.length = k}

lemma totalGrundyDominationNumber_def (G : SimpleGraph V) :
    G.totalGrundyDominationNumber =
      sSup {k : ℕ | ∃ S : List V, G.IsTotalGrundySeq S ∧ S.length = k} := rfl

lemma bddAbove_totalGrundySeq_lengths [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : List V, G.IsTotalGrundySeq S ∧ S.length = k} :=
  bddAbove_seqGrundy_lengths G.neighborSet

lemma IsTotalGrundySeq.length_le_totalGrundyDominationNumber [Finite V] {G : SimpleGraph V}
    {S : List V} (hS : G.IsTotalGrundySeq S) : S.length ≤ G.totalGrundyDominationNumber :=
  le_csSup (bddAbove_totalGrundySeq_lengths G) ⟨S, hS, rfl⟩

lemma totalGrundyDominationNumber_le_iff [Finite V] (G : SimpleGraph V) (n : ℕ) :
    G.totalGrundyDominationNumber ≤ n ↔ ∀ S : List V, G.IsTotalGrundySeq S → S.length ≤ n :=
  seqGrundyNum_le_iff G.neighborSet n

/-- Every finite graph admits a total Grundy dominating sequence attaining
$\gamma_{\mathrm{gr}}^t(G)$. -/
theorem exists_isTotalGrundySeq_length_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : List V, G.IsTotalGrundySeq S ∧ S.length = G.totalGrundyDominationNumber :=
  exists_isSeqGrundy_length_eq G.neighborSet

lemma totalGrundyDominationNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.totalGrundyDominationNumber ≤ Nat.card V :=
  (totalGrundyDominationNumber_le_iff G _).mpr fun _ hS ↦ hS.length_le_natCard

/-- Graph isomorphisms preserve the total Grundy domination number. -/
theorem Iso.totalGrundyDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.totalGrundyDominationNumber = H.totalGrundyDominationNumber :=
  seqGrundyNum_eq_of_equiv e.toEquiv (iso_image_neighborSet e)

/-- Every edgeless graph has total Grundy domination number `0`. -/
@[simp] theorem totalGrundyDominationNumber_bot :
    (⊥ : SimpleGraph V).totalGrundyDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero <| csSup_le ⟨0, [], isTotalGrundySeq_nil ⊥, rfl⟩ fun _ ⟨S, hS, hl⟩ ↦ by
    cases S with
    | nil => exact hl.symm.le
    | cons _ _ =>
      exact absurd ((mem_totalGrundyFootprint_iff ..).mp (hS ⟨0, Nat.zero_lt_succ _⟩).choose_spec).1
        (by simp)

/-- Every nontrivial finite complete graph has total Grundy domination number `2`. -/
theorem totalGrundyDominationNumber_top [Finite V] [Nontrivial V] :
    (⊤ : SimpleGraph V).totalGrundyDominationNumber = 2 := by
  refine le_antisymm ((totalGrundyDominationNumber_le_iff ⊤ 2).mpr fun S hS ↦ ?_) ?_
  · by_contra hlt
    have h01 : S[0]'(by omega) ≠ S[1]'(by omega) := fun heq ↦ by
      have := List.nodup_iff_injective_getElem.mp hS.nodup (a₁ := ⟨0, by omega⟩)
        (a₂ := ⟨1, by omega⟩) heq
      simp at this
    obtain ⟨w, hw⟩ := hS ⟨2, by omega⟩; rw [mem_totalGrundyFootprint_iff] at hw
    by_cases hw0 : S[0]'(by omega) = w
    · exact hw.2 ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        (by simpa [mem_neighborSet, ← hw0] using h01)
    · exact hw.2 ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        (by simpa [mem_neighborSet] using Ne.symm hw0)
  · obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hseq : (⊤ : SimpleGraph V).IsTotalGrundySeq [u, v] := fun i ↦ by
      fin_cases i
      · exact ⟨v, (mem_totalGrundyFootprint_iff ..).mpr
          ⟨by simpa [mem_neighborSet] using huv.symm, fun _ hj ↦ absurd hj (by simp)⟩⟩
      · refine ⟨u, (mem_totalGrundyFootprint_iff ..).mpr
          ⟨by simpa [mem_neighborSet] using huv, fun j hj hmem ↦ ?_⟩⟩
        have hj0 : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp hj); subst hj0; simp at hmem
    exact hseq.length_le_totalGrundyDominationNumber

/-- The total Grundy domination number is additive over disjoint unions of finite graphs. -/
theorem totalGrundyDominationNumber_sum [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).totalGrundyDominationNumber =
      G.totalGrundyDominationNumber + H.totalGrundyDominationNumber :=
  seqGrundyNum_sum neighborSet_sum_inl neighborSet_sum_inr

/-- The set of non-isolated vertices of `G`, i.e. vertices incident to at least one edge. -/
def nonIsolatedSet (G : SimpleGraph V) : Set V := {v : V | ∃ w : V, G.Adj v w}

lemma nonIsolatedSet_def (G : SimpleGraph V) : G.nonIsolatedSet = {v : V | ∃ w : V, G.Adj v w} :=
  rfl

@[simp, grind =] lemma mem_nonIsolatedSet (G : SimpleGraph V) (v : V) :
    v ∈ G.nonIsolatedSet ↔ ∃ w : V, G.Adj v w := Iff.rfl

/-- Removing isolated vertices preserves $\gamma_{\mathrm{gr}}^t(G)$ for finite graphs. -/
theorem totalGrundyDominationNumber_induce_nonIsolatedSet [Finite V] (G : SimpleGraph V) :
    (G.induce G.nonIsolatedSet).totalGrundyDominationNumber = G.totalGrundyDominationNumber := by
  refine le_antisymm ((totalGrundyDominationNumber_le_iff _ _).mpr fun S hS ↦ ?_)
    ((totalGrundyDominationNumber_le_iff _ _).mpr fun S hS ↦ ?_)
  · have hmap : G.IsTotalGrundySeq (S.map Subtype.val) :=
      isSeqGrundy_map_of_inj Subtype.val Subtype.val_injective (fun v ↦ by
        ext w; exact ⟨fun hw ↦ ⟨⟨w, v.1, hw.symm⟩, hw, rfl⟩, fun ⟨_, hu, hwu⟩ ↦ hwu ▸ hu⟩) hS
    simpa using hmap.length_le_totalGrundyDominationNumber
  · let S' : List G.nonIsolatedSet := List.ofFn fun i : Fin S.length ↦
      ⟨S[i], let ⟨w, hw⟩ := hS i; ⟨w, (mem_totalGrundyFootprint_iff ..).mp hw |>.1⟩⟩
    have hS' : (G.induce G.nonIsolatedSet).IsTotalGrundySeq S' := fun i ↦ by
      have hi : i.1 < S.length := by simpa [S'] using i.2
      obtain ⟨w, hw⟩ := hS ⟨i.1, hi⟩; rw [mem_totalGrundyFootprint_iff] at hw
      exact ⟨⟨w, S[i.1], hw.1.symm⟩, (mem_totalGrundyFootprint_iff _ S' i _).mpr
        ⟨by simpa [S', mem_neighborSet] using hw.1, fun j hj hmemj ↦
          hw.2 ⟨j.1, lt_trans hj hi⟩ hj (by simpa [S', mem_neighborSet] using hmemj)⟩⟩
    simpa [S'] using hS'.length_le_totalGrundyDominationNumber

/-- The non-isolated vertices of a tensor product factor as a Cartesian product. -/
theorem nonIsolatedSet_tensorProd (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProd H).nonIsolatedSet = G.nonIsolatedSet ×ˢ H.nonIsolatedSet := by
  ext ⟨u, v⟩; simp only [mem_nonIsolatedSet, tensorProd_adj, Set.mem_prod, Prod.exists]
  exact ⟨fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha, hb⟩⟩

/-- Induced subgraph on the non-isolated vertices commutes with the tensor product. -/
@[simps!] def Iso.induceNonIsolatedSetTensorProdIso (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProd H).induce (G.tensorProd H).nonIsolatedSet ≃g
      (G.induce G.nonIsolatedSet).tensorProd (H.induce H.nonIsolatedSet) where
  toFun p := (⟨p.1.1, ((nonIsolatedSet_tensorProd G H).subset p.2).1⟩,
    ⟨p.1.2, ((nonIsolatedSet_tensorProd G H).subset p.2).2⟩)
  invFun q := ⟨(q.1.1, q.2.1), (nonIsolatedSet_tensorProd G H).symm.subset ⟨q.1.2, q.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Open neighborhoods in the tensor product factor as
$N_{G \times H}(u, v) = N_G(u) \times N_H(v)$. -/
theorem neighborSet_tensorProd (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    (G.tensorProd H).neighborSet p = G.neighborSet p.1 ×ˢ H.neighborSet p.2 := by
  ext ⟨a, b⟩; simp

/-- **Supermultiplicativity of the total Grundy domination number under tensor products**:
$\gamma_{\mathrm{gr}}^t(G) \gamma_{\mathrm{gr}}^t(H) \le \gamma_{\mathrm{gr}}^t(G \times H)$. -/
theorem totalGrundyDominationNumber_mul_le_tensorProd [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.totalGrundyDominationNumber * H.totalGrundyDominationNumber ≤
      (G.tensorProd H).totalGrundyDominationNumber :=
  seqGrundyNum_mul_le_prod (neighborSet_tensorProd G H)

end TotalGrundyDomination

/-! ### 4. Canonical Open Conjectures on Product Multiplicativity -/

section OpenConjectures

variable {V W : Type*}

/-- The **Grundy Domination Strong Product Conjecture** (Brešar et al., 2016): for all finite
simple graphs `G₁` and `G₂`,
$\gamma_{\mathrm{gr}}(G_1 \boxtimes G_2) = \gamma_{\mathrm{gr}}(G_1)\gamma_{\mathrm{gr}}(G_2)$. -/
def GrundyStrongProductConjecture : Prop :=
  ∀ (U₁ U₂ : Type) [Finite U₁] [Finite U₂] (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂),
    (G₁ ⊠ G₂).grundyDominationNumber = G₁.grundyDominationNumber * G₂.grundyDominationNumber

lemma grundyStrongProductConjecture_def :
    GrundyStrongProductConjecture =
      ∀ (U₁ U₂ : Type) [Finite U₁] [Finite U₂] (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂),
        (G₁ ⊠ G₂).grundyDominationNumber =
          G₁.grundyDominationNumber * G₂.grundyDominationNumber := rfl

@[simp, grind =] lemma grundyStrongProductConjecture_iff :
    GrundyStrongProductConjecture ↔
      ∀ (U₁ U₂ : Type) [Finite U₁] [Finite U₂] (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂),
        (G₁ ⊠ G₂).grundyDominationNumber =
          G₁.grundyDominationNumber * G₂.grundyDominationNumber := Iff.rfl

/-- Universe-polymorphic elimination of `SimpleGraph.GrundyStrongProductConjecture`. -/
theorem GrundyStrongProductConjecture.grundyDominationNumber_strongProd [Finite V] [Finite W]
    (h : GrundyStrongProductConjecture) (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).grundyDominationNumber = G.grundyDominationNumber * H.grundyDominationNumber := by
  obtain ⟨m, ⟨eV⟩⟩ := Finite.exists_equiv_fin V; obtain ⟨n, ⟨eW⟩⟩ := Finite.exists_equiv_fin W
  let iV : G ≃g G.comap eV.symm := ⟨eV, by simp⟩; let iW : H ≃g H.comap eW.symm := ⟨eW, by simp⟩
  rw [(Iso.strongProdCongr iV iW).grundyDominationNumber_eq, iV.grundyDominationNumber_eq,
    iW.grundyDominationNumber_eq]
  exact h (Fin m) (Fin n) _ _

/-- By supermultiplicativity, the Grundy strong product conjecture is equivalent to the upper
bound $\gamma_{\mathrm{gr}}(G_1 \boxtimes G_2) \le
\gamma_{\mathrm{gr}}(G_1)\gamma_{\mathrm{gr}}(G_2)$. -/
theorem grundyStrongProductConjecture_iff_le_mul :
    GrundyStrongProductConjecture ↔
      ∀ (U₁ U₂ : Type) [Finite U₁] [Finite U₂] (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂),
        (G₁ ⊠ G₂).grundyDominationNumber ≤
          G₁.grundyDominationNumber * G₂.grundyDominationNumber :=
  ⟨fun h U₁ U₂ _ _ G₁ G₂ ↦ (h U₁ U₂ G₁ G₂).le,
    fun h U₁ U₂ _ _ G₁ G₂ ↦ le_antisymm (h U₁ U₂ G₁ G₂)
      (grundyDominationNumber_mul_le_strongProd G₁ G₂)⟩

/-- The **Total Grundy Domination Direct Product Conjecture**: for all finite simple graphs
`G₁` and `G₂`,
$\gamma_{\mathrm{gr}}^t(G_1 \times G_2) =
\gamma_{\mathrm{gr}}^t(G_1)\gamma_{\mathrm{gr}}^t(G_2)$. -/
def TotalGrundyDirectProductConjecture : Prop :=
  ∀ (U₁ U₂ : Type) [Finite U₁] [Finite U₂] (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂),
    (G₁.tensorProd G₂).totalGrundyDominationNumber =
      G₁.totalGrundyDominationNumber * G₂.totalGrundyDominationNumber

lemma totalGrundyDirectProductConjecture_def :
    TotalGrundyDirectProductConjecture =
      ∀ (U₁ U₂ : Type) [Finite U₁] [Finite U₂] (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂),
        (G₁.tensorProd G₂).totalGrundyDominationNumber =
          G₁.totalGrundyDominationNumber * G₂.totalGrundyDominationNumber := rfl

@[simp, grind =] lemma totalGrundyDirectProductConjecture_iff :
    TotalGrundyDirectProductConjecture ↔
      ∀ (U₁ U₂ : Type) [Finite U₁] [Finite U₂] (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂),
        (G₁.tensorProd G₂).totalGrundyDominationNumber =
          G₁.totalGrundyDominationNumber * G₂.totalGrundyDominationNumber := Iff.rfl

/-- Universe-polymorphic elimination of `SimpleGraph.TotalGrundyDirectProductConjecture`. -/
theorem TotalGrundyDirectProductConjecture.totalGrundyDominationNumber_tensorProd
    [Finite V] [Finite W] (h : TotalGrundyDirectProductConjecture)
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProd H).totalGrundyDominationNumber =
      G.totalGrundyDominationNumber * H.totalGrundyDominationNumber := by
  obtain ⟨m, ⟨eV⟩⟩ := Finite.exists_equiv_fin V; obtain ⟨n, ⟨eW⟩⟩ := Finite.exists_equiv_fin W
  let iV : G ≃g G.comap eV.symm := ⟨eV, by simp⟩; let iW : H ≃g H.comap eW.symm := ⟨eW, by simp⟩
  rw [(Iso.tensorProdCongr iV iW).totalGrundyDominationNumber_eq, iV.totalGrundyDominationNumber_eq,
    iW.totalGrundyDominationNumber_eq]
  exact h (Fin m) (Fin n) _ _

/-- The Total Grundy Domination Direct Product Conjecture is equivalent to its restriction to
finite graphs without isolated vertices. -/
theorem totalGrundyDirectProductConjecture_iff_noIsolated :
    TotalGrundyDirectProductConjecture ↔
      ∀ (U₁ U₂ : Type) [Finite U₁] [Finite U₂] (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂),
        (∀ v : U₁, (G₁.neighborSet v).Nonempty) → (∀ w : U₂, (G₂.neighborSet w).Nonempty) →
          (G₁.tensorProd G₂).totalGrundyDominationNumber =
            G₁.totalGrundyDominationNumber * G₂.totalGrundyDominationNumber := by
  refine ⟨fun h U₁ U₂ _ _ G₁ G₂ _ _ ↦ h U₁ U₂ G₁ G₂, fun h U₁ U₂ _ _ G₁ G₂ ↦ ?_⟩
  rw [← totalGrundyDominationNumber_induce_nonIsolatedSet (G₁.tensorProd G₂),
    (Iso.induceNonIsolatedSetTensorProdIso G₁ G₂).totalGrundyDominationNumber_eq,
    h G₁.nonIsolatedSet G₂.nonIsolatedSet (G₁.induce G₁.nonIsolatedSet)
      (G₂.induce G₂.nonIsolatedSet) (fun ⟨v, w, h⟩ ↦ ⟨⟨w, v, h.symm⟩, h⟩)
      (fun ⟨w, z, h⟩ ↦ ⟨⟨z, w, h.symm⟩, h⟩),
    totalGrundyDominationNumber_induce_nonIsolatedSet G₁,
    totalGrundyDominationNumber_induce_nonIsolatedSet G₂]

end OpenConjectures

end SimpleGraph
