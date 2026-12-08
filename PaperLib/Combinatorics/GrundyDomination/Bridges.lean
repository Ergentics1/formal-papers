module

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.GrundyDomination.Hypergraph
public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing

/-!
# Cross-Product Equivalences and Zero Forcing Product Bounds for Grundy Domination

Reusable Layer-3 bridges connecting graph Grundy domination $\gamma_{\mathrm{gr}}$, total Grundy
domination $\gamma_{\mathrm{gr}}^t$, hypergraph Grundy covering $\rho_{\mathrm{gr}}$, and zero
forcing $Z$: closed/open neighborhood hypergraphs, co-bipartite doubles, hypergraph duality and
Levi incidence graph (`Hypergraph.leviGraph`) product splits, the Brešar et al. (2017) five-way
product conjecture equivalence, the bound $|V(G)| \le \gamma_{\mathrm{gr}}(G) + Z(G)$, and the
Huang–Chang–Yeh (2010) strong-product zero forcing upper bound.

## Main declarations

- **Neighborhood hypergraphs & co-bipartite double** (`SimpleGraph`):
  `closedNeighborhoodHypergraph`, `closedNeighborhoodHypergraphStrongProdIso`,
  `grundyCoveringNumber_closedNeighborhoodHypergraph`, `openNeighborhoodHypergraph`,
  `openNeighborhoodHypergraphTensorProdIso`, `grundyCoveringNumber_openNeighborhoodHypergraph`,
  `coBipartiteDouble`, `coBipartiteDouble_grundyDominationNumber_eq`,
  `totalGrundyDominationNumber_tensorProd_le_coBipartiteDouble_strongProd`.
- **Dual, Levi bridges & product equivalences** (`Hypergraph`): `dual`, `dual_finite_vertexSet`,
  `hasNonemptyEdges_dual`, `isEdgeCovering_dual`, `grundyCoveringNumber_dual`,
  `totalGrundyDominationNumber_leviGraph`, `totalGrundyDominationNumber_leviGraph_eq_two_mul`,
  `totalGrundyDominationNumber_leviGraph_tensorProd`, `product_grundy_multiplicativity_tfae`,
  `strongProd_grundy_imp_directProd_totalGrundy`, `directProd_totalGrundy_imp_hypergraphProd`,
  `hypergraphProd_imp_strongProd_grundy`, `strongProd_grundy_iff_directProd_totalGrundy`,
  `strongProd_grundy_iff_hypergraphProd`, `directProd_totalGrundy_iff_hypergraphProd`.
- **Zero forcing bounds** (`SimpleGraph`): `IsZGrundySeq.isGrundySeq`,
  `zGrundyDominationNumber_le_grundyDominationNumber`,
  `natCard_le_grundyDominationNumber_add_zeroForcingNumber`,
  `card_le_grundyDominationNumber_add_zeroForcingNumber`, `isZeroForcingSet_strongProd_union_prod`,
  `zeroForcingNumber_mul_le_natCard_mul_add`, `zeroForcingNumber_strongProd_add_mul_le`,
  `zeroForcingNumber_strongProd_le`, `intCast_zeroForcingNumber_strongProd_le`,
  `zGrundyDominationNumber_mul_le_strongProd`.
-/

@[expose] public section

open scoped SimpleGraph Hypergraph

/-! ### 1. Neighborhood Hypergraphs and Co-Bipartite Double Realization -/

namespace SimpleGraph

section NeighborhoodHypergraphs

variable {V W : Type*}

private lemma mapSet_univ_prod_range {N₁ : V → Set V} {N₂ : W → Set W} {N : V × W → Set (V × W)}
    (hN : ∀ p : V × W, N p = N₁ p.1 ×ˢ N₂ p.2)
    (e : V(Hypergraph.mk Set.univ (Set.range N) (fun _ _ ↦ Set.subset_univ _)) ≃
      V((Hypergraph.mk Set.univ (Set.range N₁) (fun _ _ ↦ Set.subset_univ _)).prod
        (Hypergraph.mk Set.univ (Set.range N₂) (fun _ _ ↦ Set.subset_univ _))))
    (he : ∀ x, (e x).1 = x.1) :
    Hypergraph.mapSet e '' Set.range N =
      E((Hypergraph.mk Set.univ (Set.range N₁) (fun _ _ ↦ Set.subset_univ _)).prod
        (Hypergraph.mk Set.univ (Set.range N₂) (fun _ _ ↦ Set.subset_univ _))) := by
  have hmap : ∀ s : Set (V × W), Hypergraph.mapSet e s = s := fun s ↦ by
    ext p; rw [Hypergraph.mem_mapSet_iff]
    exact ⟨fun ⟨x, hx, hxp⟩ ↦ (hxp ▸ he x) ▸ hx, fun hp ↦ ⟨⟨p, trivial⟩, hp, he ⟨p, trivial⟩⟩⟩
  ext f; simp only [Set.mem_image, hmap, Hypergraph.mem_prod_edgeSet_iff, Set.mem_range]
  exact ⟨fun ⟨_, ⟨⟨u, w⟩, huw⟩, hf⟩ ↦ ⟨N₁ u, ⟨u, rfl⟩, N₂ w, ⟨w, rfl⟩, hf ▸ huw ▸ (hN (u, w)).symm⟩,
    fun ⟨_, ⟨u, hu⟩, _, ⟨w, hw⟩, hf⟩ ↦ ⟨N (u, w), ⟨(u, w), rfl⟩, hf ▸ hu ▸ hw ▸ hN (u, w)⟩⟩

private lemma grundyCoveringNumber_range_eq [Finite V] (N : V → Set V) (IsSeq : List V → Prop)
    (num : ℕ) (hle : ∀ n, num ≤ n ↔ ∀ S, IsSeq S → S.length ≤ n)
    (hmem : ∀ S, IsSeq S → S.length ≤ num)
    (hseq : ∀ S, IsSeq S ↔ ∀ i : Fin S.length,
      ∃ w, w ∈ N S[i] ∧ ∀ j : Fin S.length, j < i → w ∉ N S[j]) :
    (Hypergraph.mk Set.univ (Set.range N) (fun _ _ ↦ Set.subset_univ _)).grundyCoveringNumber =
      num := by
  let H : Hypergraph V := ⟨Set.univ, Set.range N, fun _ _ ↦ Set.subset_univ _⟩
  refine le_antisymm ((H.grundyCoveringNumber_le_iff Set.finite_univ).mpr fun S hS ↦ ?_)
    ((hle _).mpr fun S hS ↦ ?_)
  · let T : List V := List.ofFn fun i : Fin S.length ↦
      Classical.choose (hS.1 S[i] (List.getElem_mem i.2))
    have hTlen : T.length = S.length := List.length_ofFn
    have hTget : ∀ (k : ℕ) (hk : k < S.length), N (T[k]'(hTlen.symm ▸ hk)) = S[k] := fun k hk ↦ by
      simpa [T] using Classical.choose_spec (hS.1 S[k] (List.getElem_mem hk))
    refine hTlen ▸ hmem T ((hseq T).mpr fun i ↦ ?_)
    have hi : i.1 < S.length := hTlen ▸ i.2; obtain ⟨w, hw⟩ := hS.2 ⟨i.1, hi⟩
    obtain ⟨hwi, -, hall⟩ := (H.mem_grundyEdgeFootprint_iff S ⟨i.1, hi⟩ w).mp hw
    exact ⟨w, by simpa [Fin.getElem_fin, hTget i.1 hi] using hwi, fun j hj ↦ by
      simpa [Fin.getElem_fin, hTget j.1 (lt_trans hj hi)] using hall ⟨j.1, lt_trans hj hi⟩ hj⟩
  · have hT : H.IsGrundyEdgeSeq (S.map N) :=
      ⟨fun _ he ↦ let ⟨v, _, hv⟩ := List.mem_map.mp he; ⟨v, hv⟩, fun i ↦ by
        have hi : i.1 < S.length := by simpa using i.2
        obtain ⟨w, hwi, hall⟩ := (hseq S).mp hS ⟨i.1, hi⟩
        exact ⟨w, (H.mem_grundyEdgeFootprint_iff (S.map N) i w).mpr
          ⟨by simpa [Fin.getElem_fin] using hwi, trivial, fun j hj ↦ by
            simpa [Fin.getElem_fin] using hall ⟨j.1, lt_trans hj hi⟩ hj⟩⟩⟩
    simpa using hT.length_le_grundyCoveringNumber Set.finite_univ

/-- The **closed neighborhood hypergraph** $\mathcal{N}[G]$ of `G`: vertex set `Set.univ` and
hyperedges `{G.closedNeighborSet v | v : V}`. -/
def closedNeighborhoodHypergraph (G : SimpleGraph V) : Hypergraph V :=
  ⟨Set.univ, Set.range G.closedNeighborSet, fun _ _ ↦ Set.subset_univ _⟩

@[simp] theorem closedNeighborhoodHypergraph_vertexSet (G : SimpleGraph V) :
    V(G.closedNeighborhoodHypergraph) = Set.univ := rfl

theorem closedNeighborhoodHypergraph_edgeSet (G : SimpleGraph V) :
    E(G.closedNeighborhoodHypergraph) = Set.range G.closedNeighborSet := rfl

@[simp, grind =] lemma mem_closedNeighborhoodHypergraph_edgeSet_iff (G : SimpleGraph V)
    {e : Set V} : e ∈ E(G.closedNeighborhoodHypergraph) ↔ ∃ v : V, G.closedNeighborSet v = e :=
  Iff.rfl

/-- Every hyperedge of `G.closedNeighborhoodHypergraph` is nonempty. -/
theorem hasNonemptyEdges_closedNeighborhoodHypergraph (G : SimpleGraph V) :
    G.closedNeighborhoodHypergraph.HasNonemptyEdges :=
  fun _ ⟨v, hv⟩ ↦ hv ▸ ⟨v, G.self_mem_closedNeighborSet v⟩

/-- `G.closedNeighborhoodHypergraph` is edge-covering. -/
theorem isEdgeCovering_closedNeighborhoodHypergraph (G : SimpleGraph V) :
    G.closedNeighborhoodHypergraph.IsEdgeCovering :=
  (Hypergraph.isEdgeCovering_iff_forall_mem _).mpr fun v _ ↦
    ⟨G.closedNeighborSet v, ⟨v, rfl⟩, G.self_mem_closedNeighborSet v⟩

/-- Canonical hypergraph isomorphism
$\mathcal{N}[G \boxtimes H] \cong \mathcal{N}[G] \times \mathcal{N}[H]$. -/
def closedNeighborhoodHypergraphStrongProdIso (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).closedNeighborhoodHypergraph.Iso
      (G.closedNeighborhoodHypergraph.prod H.closedNeighborhoodHypergraph) where
  toEquiv := ⟨fun x ↦ ⟨x.1, trivial, trivial⟩, fun y ↦ ⟨y.1, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_edgeSet' := by exact mapSet_univ_prod_range (G.closedNeighborSet_strongProd H) _ (fun _ ↦ rfl)

lemma closedNeighborhoodHypergraphStrongProdIso_toEquiv_apply (G : SimpleGraph V)
    (H : SimpleGraph W) (x : V((G ⊠ H).closedNeighborhoodHypergraph)) :
    ((G.closedNeighborhoodHypergraphStrongProdIso H).toEquiv x).1 = x.1 := rfl

/-- For every finite simple graph `G`, $\rho_{\mathrm{gr}}(\mathcal{N}[G]) =
\gamma_{\mathrm{gr}}(G)$. -/
theorem grundyCoveringNumber_closedNeighborhoodHypergraph [Finite V] (G : SimpleGraph V) :
    G.closedNeighborhoodHypergraph.grundyCoveringNumber = G.grundyDominationNumber :=
  grundyCoveringNumber_range_eq G.closedNeighborSet G.IsGrundySeq G.grundyDominationNumber
    G.grundyDominationNumber_le_iff (fun _ h ↦ h.length_le_grundyDominationNumber)
    (fun S ↦ by simp [isGrundySeq_iff, Set.Nonempty, mem_grundyFootprint_iff])

/-- The **open neighborhood hypergraph** $\mathcal{N}(G)$ of `G`: vertex set `Set.univ` and
hyperedges `{G.neighborSet v | v : V}`. -/
def openNeighborhoodHypergraph (G : SimpleGraph V) : Hypergraph V :=
  ⟨Set.univ, Set.range G.neighborSet, fun _ _ ↦ Set.subset_univ _⟩

@[simp] theorem openNeighborhoodHypergraph_vertexSet (G : SimpleGraph V) :
    V(G.openNeighborhoodHypergraph) = Set.univ := rfl

theorem openNeighborhoodHypergraph_edgeSet (G : SimpleGraph V) :
    E(G.openNeighborhoodHypergraph) = Set.range G.neighborSet := rfl

@[simp, grind =] lemma mem_openNeighborhoodHypergraph_edgeSet_iff (G : SimpleGraph V)
    {e : Set V} : e ∈ E(G.openNeighborhoodHypergraph) ↔ ∃ v : V, G.neighborSet v = e := Iff.rfl

/-- Canonical hypergraph isomorphism
$\mathcal{N}(G \times H) \cong \mathcal{N}(G) \times \mathcal{N}(H)$. -/
def openNeighborhoodHypergraphTensorProdIso (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProd H).openNeighborhoodHypergraph.Iso
      (G.openNeighborhoodHypergraph.prod H.openNeighborhoodHypergraph) where
  toEquiv := ⟨fun x ↦ ⟨x.1, trivial, trivial⟩, fun y ↦ ⟨y.1, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_edgeSet' := by exact mapSet_univ_prod_range (G.neighborSet_tensorProd H) _ (fun _ ↦ rfl)

lemma openNeighborhoodHypergraphTensorProdIso_toEquiv_apply (G : SimpleGraph V)
    (H : SimpleGraph W) (x : V((G.tensorProd H).openNeighborhoodHypergraph)) :
    ((G.openNeighborhoodHypergraphTensorProdIso H).toEquiv x).1 = x.1 := rfl

/-- For every finite simple graph `G`, $\rho_{\mathrm{gr}}(\mathcal{N}(G)) =
\gamma_{\mathrm{gr}}^t(G)$. -/
theorem grundyCoveringNumber_openNeighborhoodHypergraph [Finite V] (G : SimpleGraph V) :
    G.openNeighborhoodHypergraph.grundyCoveringNumber = G.totalGrundyDominationNumber :=
  grundyCoveringNumber_range_eq G.neighborSet G.IsTotalGrundySeq G.totalGrundyDominationNumber
    G.totalGrundyDominationNumber_le_iff (fun _ h ↦ h.length_le_totalGrundyDominationNumber)
    (fun S ↦ by simp [isTotalGrundySeq_iff, Set.Nonempty, mem_totalGrundyFootprint_iff])

/-- The **co-bipartite double** of `G`: the graph on `V ⊕ V` in which both copies are cliques and
`Sum.inl u ~ Sum.inr v` iff `G.Adj u v`. -/
def coBipartiteDouble (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | Sum.inl u, Sum.inl v => u ≠ v | Sum.inr u, Sum.inr v => u ≠ v
    | Sum.inl u, Sum.inr v => G.Adj u v | Sum.inr u, Sum.inl v => G.Adj u v
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h.symm⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h rfl⟩

lemma coBipartiteDouble_def (G : SimpleGraph V) :
    G.coBipartiteDouble.Adj = fun x y ↦ match x, y with
      | Sum.inl u, Sum.inl v => u ≠ v | Sum.inr u, Sum.inr v => u ≠ v
      | Sum.inl u, Sum.inr v => G.Adj u v | Sum.inr u, Sum.inl v => G.Adj u v := rfl

@[simp, grind =] lemma coBipartiteDouble_adj_inl_inl {G : SimpleGraph V} {u v : V} :
    G.coBipartiteDouble.Adj (Sum.inl u) (Sum.inl v) ↔ u ≠ v := Iff.rfl

@[simp, grind =] lemma coBipartiteDouble_adj_inr_inr {G : SimpleGraph V} {u v : V} :
    G.coBipartiteDouble.Adj (Sum.inr u) (Sum.inr v) ↔ u ≠ v := Iff.rfl

@[simp, grind =] lemma coBipartiteDouble_adj_inl_inr {G : SimpleGraph V} {u v : V} :
    G.coBipartiteDouble.Adj (Sum.inl u) (Sum.inr v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =] lemma coBipartiteDouble_adj_inr_inl {G : SimpleGraph V} {u v : V} :
    G.coBipartiteDouble.Adj (Sum.inr u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

private def coBipartiteDoubleSwapIso (G : SimpleGraph V) :
    G.coBipartiteDouble ≃g G.coBipartiteDouble where
  toEquiv := Equiv.sumComm V V
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp

private lemma mem_closedNeighborSet_coBipartiteDouble_inl_inl {G : SimpleGraph V} (u v : V) :
    Sum.inl v ∈ G.coBipartiteDouble.closedNeighborSet (Sum.inl u) :=
  (em (v = u)).elim (fun h ↦ Or.inl (congrArg Sum.inl h)) (fun h ↦ Or.inr (Ne.symm h))

private lemma mem_closedNeighborSet_coBipartiteDouble_inr_inr {G : SimpleGraph V} (u v : V) :
    Sum.inr v ∈ G.coBipartiteDouble.closedNeighborSet (Sum.inr u) :=
  (em (v = u)).elim (fun h ↦ Or.inl (congrArg Sum.inr h)) (fun h ↦ Or.inr (Ne.symm h))

private lemma mem_closedNeighborSet_coBipartiteDouble_inl_inr {G : SimpleGraph V} (u v : V) :
    Sum.inr v ∈ G.coBipartiteDouble.closedNeighborSet (Sum.inl u) ↔ G.Adj u v := by simp

private lemma coBipartiteDouble_prefix_isTotalGrundySeq {G : SimpleGraph V}
    (hG : ∀ v, (G.neighborSet v).Nonempty) {S : List (V ⊕ V)}
    (hS : G.coBipartiteDouble.IsGrundySeq S) {p : ℕ} (hp : p ≤ S.length) (U : List V)
    (hUlen : U.length = p) (hU : ∀ (k : ℕ) (hk : k < p),
      S[k]'(lt_of_lt_of_le hk hp) = Sum.inl (U[k]'(hUlen.symm ▸ hk))) :
    G.IsTotalGrundySeq U := fun i ↦ by
  have hi : i.1 < p := hUlen ▸ i.2
  by_cases hi0 : i.1 = 0
  · obtain ⟨w, hw⟩ := hG U[i]
    exact ⟨w, (G.mem_totalGrundyFootprint_iff U i w).mpr
      ⟨hw, fun j hj ↦ by have : j.1 < i.1 := hj; omega⟩⟩
  · have hiS : i.1 < S.length := lt_of_lt_of_le hi hp
    have h0p : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hi
    obtain ⟨x, hx⟩ := hS ⟨i.1, hiS⟩
    have hxi := (G.coBipartiteDouble.mem_grundyFootprint_iff S ⟨i.1, hiS⟩ x).mp hx
    rcases x with v | y
    · have hnot := hxi.2 ⟨0, lt_of_lt_of_le h0p hp⟩ (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi0))
      rw [Fin.getElem_fin, hU 0 h0p] at hnot
      exact absurd (mem_closedNeighborSet_coBipartiteDouble_inl_inl _ v) hnot
    · refine ⟨y, (G.mem_totalGrundyFootprint_iff U i y).mpr ⟨?_, fun j hj hmem ↦ ?_⟩⟩
      · simpa [Fin.getElem_fin, hU i.1 hi, mem_closedNeighborSet_coBipartiteDouble_inl_inr]
          using hxi.1
      · have hnot := hxi.2 ⟨j.1, lt_of_lt_of_le (lt_trans hj hi) hp⟩ hj
        rw [Fin.getElem_fin, hU j.1 (lt_trans hj hi)] at hnot
        exact hnot ((mem_closedNeighborSet_coBipartiteDouble_inl_inr _ y).mpr hmem)

private lemma coBipartiteDouble_grundySeq_inl_length_le [Finite V] {G : SimpleGraph V}
    (hG : ∀ v, (G.neighborSet v).Nonempty) {S : List (V ⊕ V)}
    (hS : G.coBipartiteDouble.IsGrundySeq S) (hne : 0 < S.length) (h0 : ∃ u₀ : V, S[0] = .inl u₀) :
    S.length ≤ G.totalGrundyDominationNumber := by
  classical
  have hcoverL : ∀ (i : Fin S.length), 0 < i.1 →
      ∀ v : V, Sum.inl v ∉ G.coBipartiteDouble.grundyFootprint S i := fun i hi v hv ↦ by
    obtain ⟨u₀, hu₀⟩ := h0
    have hnot := ((G.coBipartiteDouble.mem_grundyFootprint_iff S i _).mp hv).2
      ⟨0, hne⟩ (Fin.mk_lt_mk.mpr hi)
    simp only [Fin.getElem_fin, hu₀] at hnot
    exact hnot (mem_closedNeighborSet_coBipartiteDouble_inl_inl u₀ v)
  by_cases hhasR : ∃ i : Fin S.length, ∃ w : V, S[i] = Sum.inr w
  · let A : Finset (Fin S.length) := Finset.univ.filter fun i ↦ ∃ w : V, S[i] = Sum.inr w
    have hA : A.Nonempty := let ⟨i, hw⟩ := hhasR; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    let p : Fin S.length := A.min' hA
    obtain ⟨wp, hwp⟩ := (Finset.mem_filter.mp (A.min'_mem hA)).2
    have hp_pos : 0 < p.1 := (Nat.eq_zero_or_pos p.1).elim (fun hp0 ↦ by
      obtain ⟨u₀, hu₀⟩ := h0; have : S[p] = .inl u₀ := by simpa [Fin.getElem_fin, hp0] using hu₀
      rw [hwp] at this; exact absurd this (by simp)) id
    have hlen : S.length = p.1 + 1 := by
      by_contra hne_len; have hp1 : p.1 + 1 < S.length := Nat.lt_of_le_of_ne p.2 (Ne.symm hne_len)
      obtain ⟨v | v, hx⟩ := hS ⟨p.1 + 1, hp1⟩
      · exact hcoverL ⟨p.1 + 1, hp1⟩ (Nat.succ_pos _) v hx
      · have hnotp := ((G.coBipartiteDouble.mem_grundyFootprint_iff S ⟨p.1 + 1, hp1⟩ _).mp hx).2
          p (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p.1))
        rw [hwp] at hnotp; exact hnotp (mem_closedNeighborSet_coBipartiteDouble_inr_inr wp v)
    have hlt_p : ∀ i : Fin p.1, ∃ u : V, S[i.1]'(lt_trans i.2 p.2) = Sum.inl u := fun i ↦ by
      cases hSi : S[i.1]'(lt_trans i.2 p.2) with
      | inl u => exact ⟨u, rfl⟩
      | inr w => exact absurd (A.min'_le ⟨i.1, lt_trans i.2 p.2⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hSi⟩)) (not_le_of_gt (Fin.mk_lt_mk.mpr i.2))
    let U : List V := List.ofFn fun i : Fin p.1 ↦ Classical.choose (hlt_p i)
    have hUlen : U.length = p.1 := List.length_ofFn
    have hUget : ∀ (k : ℕ) (hk : k < p.1),
        S[k]'(lt_trans hk p.2) = Sum.inl (U[k]'(hUlen.symm ▸ hk)) := fun k hk ↦ by
      simpa [U] using Classical.choose_spec (hlt_p ⟨k, hk⟩)
    obtain ⟨v | z, hxp⟩ := hS p
    · exact absurd hxp (hcoverL p hp_pos v)
    · obtain ⟨vz, hvz⟩ := hG z
      have hU_ext : G.IsTotalGrundySeq (U ++ [vz]) := (G.isTotalGrundySeq_concat_iff U vz).mpr
        ⟨coBipartiteDouble_prefix_isTotalGrundySeq hG hS p.2.le U hUlen hUget,
          ⟨z, hvz.symm, fun hmem ↦ by
            obtain ⟨_, huU, huz⟩ := (G.mem_setNeighborSet _ _).mp hmem
            obtain ⟨j, hjU, rfl⟩ := List.getElem_of_mem huU
            have hjp : j < p.1 := hUlen ▸ hjU
            have hnot := ((G.coBipartiteDouble.mem_grundyFootprint_iff S p _).mp hxp).2
              ⟨j, lt_trans hjp p.2⟩ (Fin.mk_lt_mk.mpr hjp)
            rw [Fin.getElem_fin, hUget j hjp] at hnot
            exact hnot ((mem_closedNeighborSet_coBipartiteDouble_inl_inr _ z).mpr huz)⟩⟩
      exact (by simp [hUlen, hlen] : (U ++ [vz]).length = S.length) ▸
        hU_ext.length_le_totalGrundyDominationNumber
  · push Not at hhasR
    have hall : ∀ i : Fin S.length, ∃ u : V, S[i.1] = Sum.inl u := fun i ↦ by
      cases hSi : S[i] with | inl u => exact ⟨u, rfl⟩ | inr w => exact absurd hSi (hhasR i w)
    let U : List V := List.ofFn fun i : Fin S.length ↦ Classical.choose (hall i)
    have hUlen : U.length = S.length := List.length_ofFn
    exact hUlen ▸ (coBipartiteDouble_prefix_isTotalGrundySeq hG hS le_rfl U hUlen
      (fun k hk ↦ by simpa [U] using Classical.choose_spec (hall ⟨k, hk⟩))
      ).length_le_totalGrundyDominationNumber

/-- For every finite isolate-free simple graph `G`,
$\gamma_{\mathrm{gr}}(\mathrm{coBip}(G)) \le \gamma_{\mathrm{gr}}^t(G)$. -/
theorem coBipartiteDouble_grundyDominationNumber_le [Finite V] (G : SimpleGraph V)
    (hG : ∀ v, (G.neighborSet v).Nonempty) :
    G.coBipartiteDouble.grundyDominationNumber ≤ G.totalGrundyDominationNumber := by
  refine (G.coBipartiteDouble.grundyDominationNumber_le_iff _).mpr fun S hS ↦ ?_
  cases hlen : S.length with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hne : 0 < S.length := by omega
    cases h0 : S[0] with
    | inl u₀ => simpa [hlen] using coBipartiteDouble_grundySeq_inl_length_le hG hS hne ⟨u₀, h0⟩
    | inr u₀ =>
      let e := coBipartiteDoubleSwapIso G
      simpa [hlen] using coBipartiteDouble_grundySeq_inl_length_le hG
        ((e.isGrundySeq_map_iff S).mpr hS) (by simpa using hne)
        ⟨u₀, by simp [e, coBipartiteDoubleSwapIso, h0]⟩

/-- For every finite isolate-free simple graph `G`,
$\gamma_{\mathrm{gr}}(\mathrm{coBip}(G)) = \gamma_{\mathrm{gr}}^t(G)$. -/
theorem coBipartiteDouble_grundyDominationNumber_eq [Finite V] (G : SimpleGraph V)
    (hG : ∀ v, (G.neighborSet v).Nonempty) :
    G.coBipartiteDouble.grundyDominationNumber = G.totalGrundyDominationNumber := by
  refine le_antisymm (G.coBipartiteDouble_grundyDominationNumber_le hG)
    ((G.totalGrundyDominationNumber_le_iff _).mpr fun S hS ↦ ?_)
  have hmap : G.coBipartiteDouble.IsGrundySeq (S.map Sum.inl) := fun i ↦ by
    have hi : i.1 < S.length := by simpa using i.2
    obtain ⟨w, hw⟩ := hS ⟨i.1, hi⟩
    obtain ⟨hwi, hall⟩ := (G.mem_totalGrundyFootprint_iff S ⟨i.1, hi⟩ w).mp hw
    refine ⟨Sum.inr w, (G.coBipartiteDouble.mem_grundyFootprint_iff (S.map Sum.inl) i _).mpr
      ⟨by simpa [Fin.getElem_fin, mem_closedNeighborSet_coBipartiteDouble_inl_inr] using hwi,
        fun j hj hmem ↦ hall ⟨j.1, lt_trans hj hi⟩ hj (by
          simpa [Fin.getElem_fin, mem_closedNeighborSet_coBipartiteDouble_inl_inr] using hmem)⟩⟩
  simpa using hmap.length_le_grundyDominationNumber

/-- Every total Grundy sequence of `G.tensorProd H` lifts to a Grundy sequence of
`G.coBipartiteDouble ⊠ H.coBipartiteDouble` of the same length. -/
theorem totalGrundyDominationNumber_tensorProd_le_coBipartiteDouble_strongProd
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProd H).totalGrundyDominationNumber ≤
      (G.coBipartiteDouble ⊠ H.coBipartiteDouble).grundyDominationNumber := by
  refine ((G.tensorProd H).totalGrundyDominationNumber_le_iff _).mpr fun S hS ↦ ?_
  let f : V × W → (V ⊕ V) × (W ⊕ W) := fun p ↦ (Sum.inl p.1, Sum.inl p.2)
  have hmap : (G.coBipartiteDouble ⊠ H.coBipartiteDouble).IsGrundySeq (S.map f) := fun i ↦ by
    have hi : i.1 < S.length := by simpa using i.2
    obtain ⟨⟨u', w'⟩, h⟩ := hS ⟨i.1, hi⟩
    obtain ⟨h1, h2⟩ := ((G.tensorProd H).mem_totalGrundyFootprint_iff S ⟨i.1, hi⟩ (u', w')).mp h
    rw [mem_neighborSet, tensorProd_adj] at h1
    refine ⟨(Sum.inr u', Sum.inr w'),
      ((G.coBipartiteDouble ⊠ H.coBipartiteDouble).mem_grundyFootprint_iff (S.map f) i _).mpr
        ⟨by rw [Fin.getElem_fin, List.getElem_map, closedNeighborSet_strongProd]
            exact ⟨(mem_closedNeighborSet_coBipartiteDouble_inl_inr _ _).mpr h1.1,
              (mem_closedNeighborSet_coBipartiteDouble_inl_inr _ _).mpr h1.2⟩,
          fun j hj hmem ↦ by
            rw [Fin.getElem_fin, List.getElem_map, closedNeighborSet_strongProd] at hmem
            exact h2 ⟨j.1, lt_trans hj hi⟩ hj (by simpa [mem_neighborSet, tensorProd_adj] using
              ⟨(mem_closedNeighborSet_coBipartiteDouble_inl_inr _ _).mp hmem.1,
               (mem_closedNeighborSet_coBipartiteDouble_inl_inr _ _).mp hmem.2⟩)⟩⟩
  simpa using hmap.length_le_grundyDominationNumber

/-- Positive witness on `pathGraph 2` for `coBipartiteDouble`. -/
theorem coBipartiteDouble_adj_pathGraph_two :
    (pathGraph 2).coBipartiteDouble.Adj (Sum.inl 0) (Sum.inr 1) := by simp [pathGraph_adj]

/-- Negative witness on `⊥ : SimpleGraph (Fin 2)` for `coBipartiteDouble`. -/
theorem not_coBipartiteDouble_adj_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).coBipartiteDouble.Adj (Sum.inl 0) (Sum.inr 1) := by simp

/-- Exact evaluation on `⊤ : SimpleGraph (Fin 2)`: $\gamma_{\mathrm{gr}}(\mathrm{coBip}(K_2))=2$. -/
theorem coBipartiteDouble_grundyDominationNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).coBipartiteDouble.grundyDominationNumber = 2 := by
  rw [coBipartiteDouble_grundyDominationNumber_eq (⊤ : SimpleGraph (Fin 2))
    (fun v ↦ ⟨1 - v, by fin_cases v <;> decide⟩), totalGrundyDominationNumber_top]

end NeighborhoodHypergraphs

end SimpleGraph

/-! ### 2. Hypergraph Dual, Levi Incidence Graph, and Product Conjecture Equivalences -/

namespace Hypergraph

section DualAndLevi

variable {V V₁ V₂ : Type*}

/-- The **dual hypergraph** $\mathcal{H}^*$ of `H`: vertex set `Set.univ : Set E(H)` and hyperedges
`{e : E(H) | (v : V) ∈ (e : Set V)}` indexed by `v : V(H)`. -/
def dual (H : Hypergraph V) : Hypergraph E(H) :=
  ⟨Set.univ, Set.range fun v : V(H) ↦ {e : E(H) | (v : V) ∈ (e : Set V)},
    fun _ _ ↦ Set.subset_univ _⟩

@[simp] theorem dual_vertexSet (H : Hypergraph V) : V(H.dual) = Set.univ := rfl

theorem dual_edgeSet (H : Hypergraph V) :
    E(H.dual) = Set.range fun v : V(H) ↦ {e : E(H) | (v : V) ∈ (e : Set V)} := rfl

@[simp, grind =] lemma mem_dual_edgeSet_iff (H : Hypergraph V) {s : Set E(H)} :
    s ∈ E(H.dual) ↔ ∃ v : V(H), {e : E(H) | (v : V) ∈ (e : Set V)} = s := Iff.rfl

/-- If `V(H)` is finite, then `V(H.dual)` is finite. -/
theorem dual_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) : V(H.dual).Finite :=
  Set.finite_univ_iff.mpr (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype

/-- The dual of an edge-covering hypergraph has nonempty hyperedges. -/
theorem hasNonemptyEdges_dual {H : Hypergraph V} (hcov : H.IsEdgeCovering) :
    H.dual.HasNonemptyEdges := fun _ ⟨v, hv⟩ ↦
  let ⟨e, he, hve⟩ := (isEdgeCovering_iff_forall_mem H).mp hcov v.1 v.2; hv ▸ ⟨⟨e, he⟩, hve⟩

/-- The dual of a hypergraph with nonempty hyperedges is edge-covering. -/
theorem isEdgeCovering_dual {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    H.dual.IsEdgeCovering :=
  (isEdgeCovering_iff_forall_mem _).mpr fun e _ ↦ let ⟨v, hve⟩ := hne e.1 e.2
    ⟨{f : E(H) | v ∈ (f : Set V)}, ⟨⟨v, H.mem_vertexSet_of_mem_edgeSet e.2 hve⟩, rfl⟩, hve⟩

/-- **Transpose symmetry of hypergraph Grundy covering**: for every hypergraph `H` with finite
vertex set, $\rho_{\mathrm{gr}}(\mathcal{H}^*) = \rho_{\mathrm{gr}}(\mathcal{H})$. -/
theorem grundyCoveringNumber_dual {H : Hypergraph V} (hV : V(H).Finite) :
    H.dual.grundyCoveringNumber = H.grundyCoveringNumber := by
  have hV' : V(H.dual).Finite := dual_finite_vertexSet hV
  refine le_antisymm ?_ ?_
  · rw [grundyCoveringNumber_le_iff hV']
    intro S hS
    choose e he using fun i : Fin S.length ↦ hS.2 i
    choose v hv using fun i : Fin S.length ↦
      (mem_dual_edgeSet_iff H).mp (hS.1 S[i] (List.getElem_mem i.2))
    let T : List (Set V) :=
      List.ofFn fun i : Fin S.length ↦ (e ⟨S.length - 1 - i.1, by omega⟩ : Set V)
    have hTget : ∀ (m : ℕ) (hm : m < T.length),
        T[m] = (e ⟨S.length - 1 - m, by simp [T] at hm; omega⟩ : Set V) := fun m hm ↦ by
      simp [T]
    have hT : H.IsGrundyEdgeSeq T := by
      refine ⟨fun f hf ↦ ?_, fun i ↦ ?_⟩
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hf
        rw [hTget m hm]; exact (e _).2
      · have hi : i.1 < S.length := by simpa [T] using i.2
        let idx : Fin S.length := ⟨S.length - 1 - i.1, by omega⟩
        refine ⟨(v idx : V), (mem_grundyEdgeFootprint_iff H T i (v idx : V)).mpr
          ⟨?_, (v idx).2, fun j hj hmem ↦ ?_⟩⟩
        · have hmem' : e idx ∈ S[idx] :=
            ((mem_grundyEdgeFootprint_iff H.dual S idx (e idx)).mp (he idx)).1
          rw [← hv idx] at hmem'
          simpa [Fin.getElem_fin, hTget i.1 i.2] using hmem'
        · have hj' : j.1 < S.length := by simpa [T] using j.2
          let jdx : Fin S.length := ⟨S.length - 1 - j.1, by omega⟩
          have hlt : idx < jdx := Fin.mk_lt_mk.mpr (by have : j.1 < i.1 := hj; omega)
          have hnot :=
            ((mem_grundyEdgeFootprint_iff H.dual S jdx (e jdx)).mp (he jdx)).2.2 idx hlt
          rw [← hv idx] at hnot
          rw [Fin.getElem_fin, hTget j.1 j.2] at hmem
          exact hnot hmem
    simpa [T] using hT.length_le_grundyCoveringNumber hV
  · rw [grundyCoveringNumber_le_iff hV]
    intro S hS
    choose w hw using fun i : Fin S.length ↦ hS.2 i
    let T : List (Set E(H)) :=
      List.ofFn fun i : Fin S.length ↦
        {e : E(H) | w ⟨S.length - 1 - i.1, by omega⟩ ∈ (e : Set V)}
    have hTget : ∀ (m : ℕ) (hm : m < T.length),
        T[m] = {e : E(H) | w ⟨S.length - 1 - m, by simp [T] at hm; omega⟩ ∈ (e : Set V)} :=
      fun m hm ↦ by simp [T]
    have hT : H.dual.IsGrundyEdgeSeq T := by
      refine ⟨fun f hf ↦ ?_, fun i ↦ ?_⟩
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hf
        have hm' : m < S.length := by simpa [T] using hm
        let idx : Fin S.length := ⟨S.length - 1 - m, by omega⟩
        rw [hTget m hm]
        exact ⟨⟨w idx, ((mem_grundyEdgeFootprint_iff H S idx (w idx)).mp (hw idx)).2.1⟩, rfl⟩
      · have hi : i.1 < S.length := by simpa [T] using i.2
        let idx : Fin S.length := ⟨S.length - 1 - i.1, by omega⟩
        let eidx : E(H) := ⟨S[idx], hS.1 S[idx] (List.getElem_mem idx.2)⟩
        refine ⟨eidx, (mem_grundyEdgeFootprint_iff H.dual T i eidx).mpr
          ⟨?_, trivial, fun j hj hmem ↦ ?_⟩⟩
        · rw [Fin.getElem_fin, hTget i.1 i.2]
          exact ((mem_grundyEdgeFootprint_iff H S idx (w idx)).mp (hw idx)).1
        · have hj' : j.1 < S.length := by simpa [T] using j.2
          let jdx : Fin S.length := ⟨S.length - 1 - j.1, by omega⟩
          have hlt : idx < jdx := Fin.mk_lt_mk.mpr (by have : j.1 < i.1 := hj; omega)
          rw [Fin.getElem_fin, hTget j.1 j.2] at hmem
          exact ((mem_grundyEdgeFootprint_iff H S jdx (w jdx)).mp (hw jdx)).2.2 idx hlt hmem
    simpa [T] using hT.length_le_grundyCoveringNumber hV'

private def bipGraph {A C : Type*} (R : A → C → Prop) : SimpleGraph (A ⊕ C) where
  Adj | Sum.inl a, Sum.inr c => R a c | Sum.inr c, Sum.inl a => R a c | _, _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩

private lemma bip_proj_step {α β γ : Type*} {G : SimpleGraph γ} {R : α → β → Prop}
    (ι₁ : α → γ) (ι₂ : β → γ) (p : γ → Option α) (hp : ∀ z a, p z = some a → z = ι₁ a)
    (hR : ∀ a b, G.Adj (ι₁ a) (ι₂ b) ↔ R a b) {S₀ : List γ} {a : α} {b : β}
    (h1 : G.Adj (ι₁ a) (ι₂ b)) (h2 : ι₂ b ∉ G.setNeighborSet {u | u ∈ S₀}) :
    ¬ {b' : β | R a b'} ⊆ ⋃ f ∈ (S₀.filterMap p).map fun x ↦ {b' : β | R x b'}, f := fun hsub ↦ by
  obtain ⟨_, hf, hbf⟩ := Set.mem_iUnion₂.mp (hsub ((hR a b).mp h1))
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hf; obtain ⟨z, hzS, hza⟩ := List.mem_filterMap.mp ha'
  exact h2 ((SimpleGraph.mem_setNeighborSet G _ _).mpr
    ⟨ι₁ a', (hp z a' hza) ▸ hzS, (hR a' b).mpr hbf⟩)

private lemma totalGrundyDominationNumber_bipartite_eq {A C : Type*} [Finite A] [Finite C]
    (R : A → C → Prop) (G : SimpleGraph (A ⊕ C))
    (hLL : ∀ a₁ a₂, ¬ G.Adj (Sum.inl a₁) (Sum.inl a₂))
    (hRR : ∀ c₁ c₂, ¬ G.Adj (Sum.inr c₁) (Sum.inr c₂))
    (hLR : ∀ a c, G.Adj (Sum.inl a) (Sum.inr c) ↔ R a c) :
    G.totalGrundyDominationNumber =
      (Hypergraph.mk Set.univ (Set.range fun a : A ↦ {c : C | R a c})
        (fun _ _ ↦ Set.subset_univ _)).grundyCoveringNumber +
      (Hypergraph.mk Set.univ (Set.range fun c : C ↦ {a : A | R a c})
        (fun _ _ ↦ Set.subset_univ _)).grundyCoveringNumber := by
  let HA : Hypergraph C := ⟨Set.univ, Set.range fun a : A ↦ {c : C | R a c},
    fun _ _ ↦ Set.subset_univ _⟩
  let HC : Hypergraph A := ⟨Set.univ, Set.range fun c : C ↦ {a : A | R a c},
    fun _ _ ↦ Set.subset_univ _⟩
  have hRL : ∀ c a, G.Adj (Sum.inr c) (Sum.inl a) ↔ R a c := fun c a ↦ by rw [G.adj_comm, hLR]
  refine le_antisymm ((G.totalGrundyDominationNumber_le_iff _).mpr fun S hS ↦ ?_) ?_
  · let pA : A ⊕ C → Option A := fun x ↦ match x with | .inl a => some a | .inr _ => none
    let pC : A ⊕ C → Option C := fun x ↦ match x with | .inl _ => none | .inr c => some c
    have hProj : HA.IsGrundyEdgeSeq ((S.filterMap pA).map fun a ↦ {c : C | R a c}) ∧
        HC.IsGrundyEdgeSeq ((S.filterMap pC).map fun c ↦ {a : A | R a c}) ∧
        (S.filterMap pA).length + (S.filterMap pC).length = S.length := by
      induction S using List.reverseRecOn with
      | nil => exact ⟨HA.isGrundyEdgeSeq_nil, HC.isGrundyEdgeSeq_nil, rfl⟩
      | append_singleton S₀ x ih =>
        rw [SimpleGraph.isTotalGrundySeq_concat_iff] at hS
        obtain ⟨hA, hC, hlen⟩ := ih hS.1; obtain ⟨y, hy_in, hy_not⟩ := hS.2
        rcases x with a | c <;> rcases y with a' | c'
        · exact absurd hy_in (hLL a a')
        · simp only [List.filterMap_append, show [Sum.inl a].filterMap pA = [a] from rfl,
            show [Sum.inl a].filterMap pC = [] from rfl, List.append_nil, List.map_append,
            List.map_singleton, List.length_append, List.length_singleton]
          exact ⟨(HA.isGrundyEdgeSeq_concat_iff _ _).mpr ⟨hA, ⟨a, rfl⟩,
            bip_proj_step Sum.inl Sum.inr pA (fun z _ h ↦ by cases z <;> simp_all [pA])
              hLR hy_in hy_not⟩, hC, by omega⟩
        · simp only [List.filterMap_append, show [Sum.inr c].filterMap pA = [] from rfl,
            show [Sum.inr c].filterMap pC = [c] from rfl, List.append_nil, List.map_append,
            List.map_singleton, List.length_append, List.length_singleton]
          exact ⟨hA, (HC.isGrundyEdgeSeq_concat_iff _ _).mpr ⟨hC, ⟨c, rfl⟩,
            bip_proj_step Sum.inr Sum.inl pC (fun z _ h ↦ by cases z <;> simp_all [pC])
              hRL hy_in hy_not⟩, by omega⟩
        · exact absurd hy_in (hRR c c')
    rw [← hProj.2.2]
    have h1 := hProj.1.length_le_grundyCoveringNumber (hV := Set.finite_univ)
    have h2 := hProj.2.1.length_le_grundyCoveringNumber (hV := Set.finite_univ)
    simp only [List.length_map] at h1 h2; exact Nat.add_le_add h1 h2
  · obtain ⟨TA, hTA, hTA_len⟩ := HA.exists_isGrundyEdgeSeq_length_eq Set.finite_univ
    obtain ⟨TC, hTC, hTC_len⟩ := HC.exists_isGrundyEdgeSeq_length_eq Set.finite_univ
    let LA : List A := List.ofFn fun i : Fin TA.length ↦
      Classical.choose (hTA.1 TA[i] (List.getElem_mem i.2))
    let LC : List C := List.ofFn fun i : Fin TC.length ↦
      Classical.choose (hTC.1 TC[i] (List.getElem_mem i.2))
    have hLAlen : LA.length = TA.length := List.length_ofFn
    have hLClen : LC.length = TC.length := List.length_ofFn
    have hLA : ∀ (k : ℕ) (hk : k < TA.length), {c | R (LA[k]'(hLAlen.symm ▸ hk)) c} = TA[k] :=
      fun k hk ↦ by simpa [LA] using Classical.choose_spec (hTA.1 TA[k] (List.getElem_mem hk))
    have hLC : ∀ (k : ℕ) (hk : k < TC.length), {a | R a (LC[k]'(hLClen.symm ▸ hk))} = TC[k] :=
      fun k hk ↦ by simpa [LC] using Classical.choose_spec (hTC.1 TC[k] (List.getElem_mem hk))
    let S : List (A ⊕ C) := LA.map Sum.inl ++ LC.map Sum.inr
    have hmapL : (LA.map (Sum.inl : A → A ⊕ C)).length = TA.length := by simp [hLAlen]
    have hSL : ∀ (k : ℕ) (hk : k < TA.length) (hkS : k < S.length),
        S[k] = Sum.inl (LA[k]'(hLAlen.symm ▸ hk)) := fun k hk _ ↦ by
      simp [S, List.getElem_append_left (hmapL.symm ▸ hk)]
    have hSR : ∀ (k : ℕ) (hk₁ : TA.length ≤ k) (hk₂ : k - TA.length < TC.length)
        (hkS : k < S.length), S[k] = Sum.inr (LC[k - TA.length]'(hLClen.symm ▸ hk₂)) :=
      fun k hk₁ _ _ ↦ by simp [S, List.getElem_append_right (hmapL.symm ▸ hk₁), hmapL]
    have hS : G.IsTotalGrundySeq S := fun i ↦ by
      by_cases hi : i.1 < TA.length
      · obtain ⟨c, hc⟩ := hTA.2 ⟨i.1, hi⟩
        obtain ⟨hci, -, hall⟩ := (HA.mem_grundyEdgeFootprint_iff TA ⟨i.1, hi⟩ c).mp hc
        exact ⟨Sum.inr c, (G.mem_totalGrundyFootprint_iff S i _).mpr
          ⟨by rw [Fin.getElem_fin, hSL i.1 hi i.2, SimpleGraph.mem_neighborSet, hLR]
              simpa [← hLA i.1 hi] using hci,
           fun j hj ↦ by
              rw [Fin.getElem_fin, hSL j.1 (lt_trans hj hi) j.2, SimpleGraph.mem_neighborSet, hLR]
              simpa [← hLA j.1 (lt_trans hj hi)] using hall ⟨j.1, lt_trans hj hi⟩ hj⟩⟩
      · have hk : i.1 - TA.length < TC.length := by
          have : i.1 < TA.length + TC.length := by simpa [S, hLAlen, hLClen] using i.2
          omega
        obtain ⟨a, ha⟩ := hTC.2 ⟨i.1 - TA.length, hk⟩
        obtain ⟨hai, -, hall⟩ := (HC.mem_grundyEdgeFootprint_iff TC ⟨i.1 - TA.length, hk⟩ a).mp ha
        refine ⟨Sum.inl a, (G.mem_totalGrundyFootprint_iff S i _).mpr ⟨?_, fun j hj ↦ ?_⟩⟩
        · rw [Fin.getElem_fin, hSR i.1 (Nat.le_of_not_lt hi) hk i.2, SimpleGraph.mem_neighborSet,
            hRL]; simpa [← hLC (i.1 - TA.length) hk] using hai
        · by_cases hjL : j.1 < TA.length
          · rw [Fin.getElem_fin, hSL j.1 hjL j.2, SimpleGraph.mem_neighborSet]; exact hLL _ a
          · have hkj : j.1 - TA.length < i.1 - TA.length := by have : j.1 < i.1 := hj; omega
            rw [Fin.getElem_fin, hSR j.1 (Nat.le_of_not_lt hjL) (lt_trans hkj hk) j.2,
              SimpleGraph.mem_neighborSet, hRL]
            simpa [← hLC (j.1 - TA.length) (lt_trans hkj hk)] using
              hall ⟨j.1 - TA.length, lt_trans hkj hk⟩ (Fin.mk_lt_mk.mpr hkj)
    exact (by simp [S, hLAlen, hLClen, hTA_len, hTC_len] :
      S.length = HA.grundyCoveringNumber + HC.grundyCoveringNumber) ▸
      hS.length_le_totalGrundyDominationNumber

/-- Every finite-vertex hypergraph `H` satisfies
$\gamma_{\mathrm{gr}}^t(B(\mathcal{H})) = \rho_{\mathrm{gr}}(\mathcal{H}) +
\rho_{\mathrm{gr}}(\mathcal{H}^*)$, where `H.leviGraph` is its Levi incidence bipartite graph. -/
theorem totalGrundyDominationNumber_leviGraph {H : Hypergraph V} (hV : V(H).Finite) :
    H.leviGraph.totalGrundyDominationNumber =
      H.grundyCoveringNumber + H.dual.grundyCoveringNumber := by
  have : Finite V(H) := hV.to_subtype
  have : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
  rw [totalGrundyDominationNumber_bipartite_eq (fun (v : V(H)) (e : E(H)) ↦ (v : V) ∈ (e : Set V))
    H.leviGraph (fun _ _ ↦ not_leviGraph_adj_inl_inl) (fun _ _ ↦ not_leviGraph_adj_inr_inr)
    (fun _ _ ↦ leviGraph_adj_inl_inr)]
  let HC : Hypergraph V(H) := ⟨Set.univ,
    Set.range fun e : E(H) ↦ {v : V(H) | (v : V) ∈ (e : Set V)}, fun _ _ ↦ Set.subset_univ _⟩
  let eqV : V(HC) ≃ V(H) := Equiv.Set.univ V(H)
  have hmap : ∀ {f : Set V}, f ⊆ V(H) → mapSet eqV {v : V(H) | (v : V) ∈ f} = f := fun hf ↦ by
    ext x; rw [mem_mapSet_iff]
    exact ⟨fun ⟨⟨_, _⟩, hv, hvx⟩ ↦ hvx ▸ hv, fun hx ↦ ⟨⟨⟨x, hf hx⟩, trivial⟩, hx, rfl⟩⟩
  let φ : HC.Iso H :=
    ⟨eqV, by
      ext f; simp only [Set.mem_image, HC, Set.mem_range]
      exact ⟨fun ⟨_, ⟨e, he⟩, hf⟩ ↦
          hf ▸ he ▸ (hmap (H.subset_vertexSet_of_mem_edgeSet e.2)).symm ▸ e.2,
        fun hf ↦ ⟨_, ⟨⟨f, hf⟩, rfl⟩, hmap (H.subset_vertexSet_of_mem_edgeSet hf)⟩⟩⟩
  rw [φ.grundyCoveringNumber_eq, add_comm]; rfl

/-- Every finite-vertex hypergraph `H` satisfies
$\gamma_{\mathrm{gr}}^t(B(\mathcal{H})) = 2\,\rho_{\mathrm{gr}}(\mathcal{H})$. -/
theorem totalGrundyDominationNumber_leviGraph_eq_two_mul {H : Hypergraph V} (hV : V(H).Finite) :
    H.leviGraph.totalGrundyDominationNumber = 2 * H.grundyCoveringNumber := by
  rw [totalGrundyDominationNumber_leviGraph hV, grundyCoveringNumber_dual hV, two_mul]

private lemma grundyCoveringNumber_prod_setSystem {α₁ α₂ β₁ β₂ : Type*}
    (H₁ : Hypergraph α₁) (H₂ : Hypergraph α₂) (e₁ : β₁ ≃ V(H₁)) (e₂ : β₂ ≃ V(H₂)) {ι₁ ι₂ : Type*}
    (R₁ : ι₁ → β₁ → Prop) (R₂ : ι₂ → β₂ → Prop)
    (hE₁ : E(H₁) = Set.range fun i₁ : ι₁ ↦ {x : α₁ | ∃ b₁ : β₁, R₁ i₁ b₁ ∧ (e₁ b₁ : α₁) = x})
    (hE₂ : E(H₂) = Set.range fun i₂ : ι₂ ↦ {x : α₂ | ∃ b₂ : β₂, R₂ i₂ b₂ ∧ (e₂ b₂ : α₂) = x}) :
    (Hypergraph.mk Set.univ (Set.range fun p : ι₁ × ι₂ ↦ {q : β₁ × β₂ | R₁ p.1 q.1 ∧ R₂ p.2 q.2})
      (fun _ _ ↦ Set.subset_univ _)).grundyCoveringNumber = (H₁.prod H₂).grundyCoveringNumber := by
  let K : Hypergraph (β₁ × β₂) := ⟨Set.univ,
    Set.range fun p : ι₁ × ι₂ ↦ {q : β₁ × β₂ | R₁ p.1 q.1 ∧ R₂ p.2 q.2},
    fun _ _ ↦ Set.subset_univ _⟩
  let eqV : V(K) ≃ V(H₁.prod H₂) :=
    ⟨fun x ↦ ⟨((e₁ x.1.1 : α₁), (e₂ x.1.2 : α₂)), (e₁ x.1.1).2, (e₂ x.1.2).2⟩,
      fun y ↦ ⟨(e₁.symm ⟨y.1.1, y.2.1⟩, e₂.symm ⟨y.1.2, y.2.2⟩), trivial⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext <| Prod.ext (by simp) (by simp),
      fun ⟨⟨a₁, a₂⟩, ha₁, ha₂⟩ ↦ Subtype.ext <| Prod.ext
        (congrArg Subtype.val (e₁.apply_symm_apply ⟨a₁, ha₁⟩))
        (congrArg Subtype.val (e₂.apply_symm_apply ⟨a₂, ha₂⟩))⟩
  have hmap : ∀ (i₁ : ι₁) (i₂ : ι₂), mapSet eqV {q : β₁ × β₂ | R₁ i₁ q.1 ∧ R₂ i₂ q.2} =
      {x : α₁ | ∃ b₁ : β₁, R₁ i₁ b₁ ∧ (e₁ b₁ : α₁) = x} ×ˢ
      {x : α₂ | ∃ b₂ : β₂, R₂ i₂ b₂ ∧ (e₂ b₂ : α₂) = x} := fun i₁ i₂ ↦ by
    ext ⟨a₁, a₂⟩
    simp only [mem_mapSet_iff, Set.mem_prod, Set.mem_ofPred_eq, eqV, Equiv.coe_fn_mk, Prod.mk.injEq]
    exact ⟨fun ⟨⟨⟨b₁, b₂⟩, _⟩, ⟨h1, h2⟩, ha₁, ha₂⟩ ↦ ⟨⟨b₁, h1, ha₁⟩, ⟨b₂, h2, ha₂⟩⟩,
      fun ⟨⟨b₁, h1, ha₁⟩, ⟨b₂, h2, ha₂⟩⟩ ↦ ⟨⟨(b₁, b₂), trivial⟩, ⟨h1, h2⟩, ha₁, ha₂⟩⟩
  let φ : K.Iso (H₁.prod H₂) :=
    ⟨eqV, by
      ext f; simp only [Set.mem_image, K, Set.mem_range, mem_prod_edgeSet_iff, hE₁, hE₂]
      exact ⟨fun ⟨_, ⟨⟨i₁, i₂⟩, hi⟩, hf⟩ ↦
          ⟨_, ⟨i₁, rfl⟩, _, ⟨i₂, rfl⟩, hf ▸ hi ▸ (hmap i₁ i₂).symm⟩,
        fun ⟨_, ⟨i₁, h1⟩, _, ⟨i₂, h2⟩, hf⟩ ↦ ⟨_, ⟨(i₁, i₂), rfl⟩, hf ▸ h1 ▸ h2 ▸ hmap i₁ i₂⟩⟩⟩
  exact φ.grundyCoveringNumber_eq

private lemma edgeSet_eq_range_subtype (H : Hypergraph V) :
    E(H) = Set.range fun e : E(H) ↦ {x : V | ∃ v : V(H), (v : V) ∈ (e : Set V) ∧ (v : V) = x} := by
  have hset : ∀ {e : Set V}, e ⊆ V(H) →
      {x : V | ∃ v : V(H), (v : V) ∈ e ∧ (v : V) = x} = e := fun he ↦ by
    ext x; exact ⟨fun ⟨_, hv, h⟩ ↦ h ▸ hv, fun hx ↦ ⟨⟨x, he hx⟩, hx, rfl⟩⟩
  ext f; simp only [Set.mem_range]
  exact ⟨fun hf ↦ ⟨⟨f, hf⟩, hset (H.subset_vertexSet_of_mem_edgeSet hf)⟩,
    fun ⟨e, he⟩ ↦ he ▸ (hset (H.subset_vertexSet_of_mem_edgeSet e.2)).symm ▸ e.2⟩

private lemma dual_edgeSet_eq_range_equiv (H : Hypergraph V) :
    E(H.dual) = Set.range fun v : V(H) ↦
      {e : E(H) |
        ∃ f : E(H), (v : V) ∈ (f : Set V) ∧ ((Equiv.Set.univ E(H)).symm f : E(H)) = e} := by
  ext s; simp only [mem_dual_edgeSet_iff, Set.mem_range]
  refine exists_congr fun v ↦ ?_
  rw [show {e : E(H) | (v : V) ∈ (e : Set V)} =
    {e : E(H) | ∃ f : E(H), (v : V) ∈ (f : Set V) ∧ ((Equiv.Set.univ E(H)).symm f : E(H)) = e} by
      ext e; simp]

/-- For any two hypergraphs `H₁` and `H₂` with finite vertex sets, the total Grundy domination
number of `H₁.leviGraph.tensorProd H₂.leviGraph` splits into the four hypergraph product terms
involving `H₁`, `H₂`, and their duals. -/
theorem totalGrundyDominationNumber_leviGraph_tensorProd
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (h₁ : V(H₁).Finite) (h₂ : V(H₂).Finite) :
    (H₁.leviGraph.tensorProd H₂.leviGraph).totalGrundyDominationNumber =
      (H₁.prod H₂).grundyCoveringNumber + (H₁.dual.prod H₂.dual).grundyCoveringNumber +
        (H₁.prod H₂.dual).grundyCoveringNumber + (H₁.dual.prod H₂).grundyCoveringNumber := by
  have : Finite V(H₁) := h₁.to_subtype; have : Finite V(H₂) := h₂.to_subtype
  have : Finite E(H₁) := (H₁.finite_edgeSet_of_finite_vertexSet h₁).to_subtype
  have : Finite E(H₂) := (H₂.finite_edgeSet_of_finite_vertexSet h₂).to_subtype
  let Reven : (V(H₁) × V(H₂)) → (E(H₁) × E(H₂)) → Prop :=
    fun v e ↦ (v.1 : V₁) ∈ (e.1 : Set V₁) ∧ (v.2 : V₂) ∈ (e.2 : Set V₂)
  let Rodd : (V(H₁) × E(H₂)) → (E(H₁) × V(H₂)) → Prop :=
    fun x y ↦ (x.1 : V₁) ∈ (y.1 : Set V₁) ∧ (y.2 : V₂) ∈ (x.2 : Set V₂)
  let isoSplit : H₁.leviGraph.tensorProd H₂.leviGraph ≃g (bipGraph Reven ⊕g bipGraph Rodd) :=
    { toFun
        | (.inl v₁, .inl v₂) => .inl (.inl (v₁, v₂)) | (.inr e₁, .inr e₂) => .inl (.inr (e₁, e₂))
        | (.inl v₁, .inr e₂) => .inr (.inl (v₁, e₂)) | (.inr e₁, .inl v₂) => .inr (.inr (e₁, v₂))
      invFun
        | .inl (.inl (v₁, v₂)) => (.inl v₁, .inl v₂) | .inl (.inr (e₁, e₂)) => (.inr e₁, .inr e₂)
        | .inr (.inl (v₁, e₂)) => (.inl v₁, .inr e₂) | .inr (.inr (e₁, v₂)) => (.inr e₁, .inl v₂)
      left_inv := fun ⟨x, y⟩ ↦ by cases x <;> cases y <;> rfl
      right_inv := fun z ↦ by rcases z with (x | x) | (x | x) <;> rfl
      map_rel_iff' {p q} := by
        rcases p with ⟨x₁ | e₁, x₂ | e₂⟩ <;> rcases q with ⟨y₁ | f₁, y₂ | f₂⟩ <;>
          simp [bipGraph, Reven, Rodd] }
  let in₁ (v : V(H₁)) (e : E(H₁)) : Prop := (v : V₁) ∈ (e : Set V₁)
  let in₂ (v : V(H₂)) (e : E(H₂)) : Prop := (v : V₂) ∈ (e : Set V₂)
  rw [isoSplit.totalGrundyDominationNumber_eq, SimpleGraph.totalGrundyDominationNumber_sum,
    totalGrundyDominationNumber_bipartite_eq Reven (bipGraph Reven)
      (fun _ _ ↦ id) (fun _ _ ↦ id) (fun _ _ ↦ Iff.rfl),
    totalGrundyDominationNumber_bipartite_eq Rodd (bipGraph Rodd)
      (fun _ _ ↦ id) (fun _ _ ↦ id) (fun _ _ ↦ Iff.rfl),
    grundyCoveringNumber_prod_setSystem H₁.dual H₂.dual (Equiv.Set.univ E(H₁)).symm
      (Equiv.Set.univ E(H₂)).symm in₁ in₂ (dual_edgeSet_eq_range_equiv H₁)
      (dual_edgeSet_eq_range_equiv H₂),
    grundyCoveringNumber_prod_setSystem H₁ H₂ (Equiv.refl V(H₁)) (Equiv.refl V(H₂))
      (fun e v ↦ in₁ v e) (fun e v ↦ in₂ v e)
      (edgeSet_eq_range_subtype H₁) (edgeSet_eq_range_subtype H₂),
    grundyCoveringNumber_prod_setSystem H₁.dual H₂ (Equiv.Set.univ E(H₁)).symm (Equiv.refl V(H₂))
      in₁ (fun e v ↦ in₂ v e) (dual_edgeSet_eq_range_equiv H₁) (edgeSet_eq_range_subtype H₂),
    grundyCoveringNumber_prod_setSystem H₁ H₂.dual (Equiv.refl V(H₁)) (Equiv.Set.univ E(H₂)).symm
      (fun e v ↦ in₁ v e) in₂ (edgeSet_eq_range_subtype H₁) (dual_edgeSet_eq_range_equiv H₂)]
  omega

/-- Nontrivial witness on `Fin 2` for `Hypergraph.dual` and `Hypergraph.leviGraph`. -/
theorem exists_dual_leviGraph_witness_fin_two :
    ∃ H : Hypergraph (Fin 2), V(H) = Set.univ ∧ H.HasNonemptyEdges ∧ H.IsEdgeCovering ∧
      H.dual.HasNonemptyEdges ∧ H.dual.IsEdgeCovering ∧
      H.leviGraph.totalGrundyDominationNumber =
        H.grundyCoveringNumber + H.dual.grundyCoveringNumber := by
  let H : Hypergraph (Fin 2) := ⟨Set.univ, {{0}, {1}}, fun _ _ ↦ Set.subset_univ _⟩
  have hne : H.HasNonemptyEdges := fun _ h ↦ h.elim (fun h ↦ h ▸ ⟨0, rfl⟩) (fun h ↦ h ▸ ⟨1, rfl⟩)
  have hcov : H.IsEdgeCovering := (isEdgeCovering_iff_forall_mem H).mpr fun v _ ↦ by
    fin_cases v
    · exact ⟨{0}, Or.inl rfl, rfl⟩
    · exact ⟨{1}, Or.inr rfl, rfl⟩
  exact ⟨H, rfl, hne, hcov, hasNonemptyEdges_dual hcov, isEdgeCovering_dual hne,
    totalGrundyDominationNumber_leviGraph Set.finite_univ⟩

end DualAndLevi

section ProductConjectureEquivalences

/-- **Brešar et al. (2017) implication (1) ⇒ (2)**: the strong-product Grundy domination conjecture
implies the direct-product total Grundy domination conjecture. -/
theorem strongProd_grundy_imp_directProd_totalGrundy :
    SimpleGraph.GrundyStrongProductConjecture → SimpleGraph.TotalGrundyDirectProductConjecture := by
  intro h; rw [SimpleGraph.totalGrundyDirectProductConjecture_iff_noIsolated]
  intro U₁ U₂ _ _ G₁ G₂ hG₁ hG₂
  refine le_antisymm ?_ (G₁.totalGrundyDominationNumber_mul_le_tensorProd G₂)
  calc (G₁.tensorProd G₂).totalGrundyDominationNumber
      ≤ (G₁.coBipartiteDouble ⊠ G₂.coBipartiteDouble).grundyDominationNumber :=
        G₁.totalGrundyDominationNumber_tensorProd_le_coBipartiteDouble_strongProd G₂
    _ = G₁.coBipartiteDouble.grundyDominationNumber *
          G₂.coBipartiteDouble.grundyDominationNumber :=
        h.grundyDominationNumber_strongProd G₁.coBipartiteDouble G₂.coBipartiteDouble
    _ ≤ G₁.totalGrundyDominationNumber * G₂.totalGrundyDominationNumber :=
        Nat.mul_le_mul (G₁.coBipartiteDouble_grundyDominationNumber_le hG₁)
          (G₂.coBipartiteDouble_grundyDominationNumber_le hG₂)

/-- **Brešar et al. (2017) implication (2) ⇒ (4)**: the direct-product total Grundy domination
conjecture implies the hypergraph Grundy product conjecture. -/
theorem directProd_totalGrundy_imp_hypergraphProd :
    SimpleGraph.TotalGrundyDirectProductConjecture → Hypergraph.GrundyProductConjecture := by
  intro h V₁ V₂ H₁ H₂ h₁ h₂
  have : Finite V(H₁) := h₁.to_subtype; have : Finite V(H₂) := h₂.to_subtype
  have : Finite E(H₁) := (H₁.finite_edgeSet_of_finite_vertexSet h₁).to_subtype
  have : Finite E(H₂) := (H₂.finite_edgeSet_of_finite_vertexSet h₂).to_subtype
  have hmul := h.totalGrundyDominationNumber_tensorProd H₁.leviGraph H₂.leviGraph
  rw [totalGrundyDominationNumber_leviGraph_tensorProd h₁ h₂,
    totalGrundyDominationNumber_leviGraph h₁, totalGrundyDominationNumber_leviGraph h₂,
    Nat.add_mul, Nat.mul_add, Nat.mul_add] at hmul
  have h11 := grundyCoveringNumber_mul_le_prod h₁ h₂
  have h22 := grundyCoveringNumber_mul_le_prod (dual_finite_vertexSet h₁) (dual_finite_vertexSet h₂)
  have h12 := grundyCoveringNumber_mul_le_prod h₁ (dual_finite_vertexSet h₂)
  have h21 := grundyCoveringNumber_mul_le_prod (dual_finite_vertexSet h₁) h₂; omega

/-- **Brešar et al. (2017) implication (4) ⇒ (1)**: the hypergraph Grundy product conjecture implies
the strong-product Grundy domination conjecture. -/
theorem hypergraphProd_imp_strongProd_grundy :
    Hypergraph.GrundyProductConjecture → SimpleGraph.GrundyStrongProductConjecture := by
  intro h U₁ U₂ _ _ G₁ G₂
  rw [← G₁.grundyCoveringNumber_closedNeighborhoodHypergraph,
    ← G₂.grundyCoveringNumber_closedNeighborhoodHypergraph,
    ← (G₁ ⊠ G₂).grundyCoveringNumber_closedNeighborhoodHypergraph,
    (G₁.closedNeighborhoodHypergraphStrongProdIso G₂).grundyCoveringNumber_eq]
  exact h.grundyCoveringNumber_prod Set.finite_univ Set.finite_univ

/-- **Brešar–Bujtás–Gologranc–Klavžar–Košmrlj–Marc–Patkós–Tuza–Vizer (2017) Five-Way Equivalence**:
all five product multiplicativity conjectures (strong-product Grundy domination, general and
isolate-free direct-product total Grundy domination, and general and edge-covering nonempty-edge
hypergraph Grundy covering) are pairwise logically equivalent. -/
theorem product_grundy_multiplicativity_tfae :
    List.TFAE
      [ SimpleGraph.GrundyStrongProductConjecture,
        SimpleGraph.TotalGrundyDirectProductConjecture,
        ∀ (U₁ U₂ : Type) [Finite U₁] [Finite U₂] (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂),
          (∀ v : U₁, (G₁.neighborSet v).Nonempty) → (∀ w : U₂, (G₂.neighborSet w).Nonempty) →
            (G₁.tensorProd G₂).totalGrundyDominationNumber =
              G₁.totalGrundyDominationNumber * G₂.totalGrundyDominationNumber,
        Hypergraph.GrundyProductConjecture,
        Hypergraph.GrundyProductConjectureCovering ] := by
  tfae_have 1 → 2 := strongProd_grundy_imp_directProd_totalGrundy
  tfae_have 2 ↔ 3 := SimpleGraph.totalGrundyDirectProductConjecture_iff_noIsolated
  tfae_have 2 → 4 := directProd_totalGrundy_imp_hypergraphProd
  tfae_have 4 ↔ 5 := grundyProductConjecture_iff_covering
  tfae_have 4 → 1 := hypergraphProd_imp_strongProd_grundy
  tfae_finish

/-- Equivalence between `GrundyStrongProductConjecture` and `TotalGrundyDirectProductConjecture`. -/
theorem strongProd_grundy_iff_directProd_totalGrundy :
    SimpleGraph.GrundyStrongProductConjecture ↔ SimpleGraph.TotalGrundyDirectProductConjecture :=
  product_grundy_multiplicativity_tfae.out 1 2

/-- Equivalence between `GrundyStrongProductConjecture` and `Hypergraph.GrundyProductConjecture`. -/
theorem strongProd_grundy_iff_hypergraphProd :
    SimpleGraph.GrundyStrongProductConjecture ↔ Hypergraph.GrundyProductConjecture :=
  product_grundy_multiplicativity_tfae.out 1 4

/-- Equivalence between `TotalGrundyDirectProductConjecture` and `GrundyProductConjecture`. -/
theorem directProd_totalGrundy_iff_hypergraphProd :
    SimpleGraph.TotalGrundyDirectProductConjecture ↔ Hypergraph.GrundyProductConjecture :=
  product_grundy_multiplicativity_tfae.out 2 4

end ProductConjectureEquivalences

end Hypergraph

/-! ### 3. Grundy–Zero Forcing Bound and Huang–Chang–Yeh Strong-Product Upper Bound -/

namespace SimpleGraph

open PaperLib.GrundyDomination (strongProd_adj)

section GrundyZeroForcingBound

variable {V : Type*}

/-- Every Z-Grundy dominating sequence is a Grundy dominating sequence. -/
theorem IsZGrundySeq.isGrundySeq {G : SimpleGraph V} {S : List V} (hS : G.IsZGrundySeq S) :
    G.IsGrundySeq S := fun i ↦ by
  obtain ⟨w, hw⟩ := hS i; obtain ⟨hadj, hall⟩ := (G.mem_zGrundyFootprint_iff S i w).mp hw
  exact ⟨w, (G.mem_grundyFootprint_iff S i w).mpr
    ⟨Or.inr hadj, fun j hj hmem ↦ hmem.elim (hall j hj).1 (hall j hj).2⟩⟩

/-- **Brešar et al. (2017) Z-Grundy / Grundy inequality**:
$\gamma_{\mathrm{gr}}^Z(G) \le \gamma_{\mathrm{gr}}(G)$ for every finite simple graph `G`. -/
theorem zGrundyDominationNumber_le_grundyDominationNumber [Finite V] (G : SimpleGraph V) :
    G.zGrundyDominationNumber ≤ G.grundyDominationNumber :=
  let ⟨_, hS, hlen⟩ := G.exists_isZGrundySeq_length_eq
  hlen ▸ hS.isGrundySeq.length_le_grundyDominationNumber

/-- **Brešar et al. (2017) Grundy–Zero Forcing lower bound**:
$|V(G)| \le \gamma_{\mathrm{gr}}(G) + Z(G)$ for every finite simple graph `G`. -/
theorem natCard_le_grundyDominationNumber_add_zeroForcingNumber [Finite V] (G : SimpleGraph V) :
    Nat.card V ≤ G.grundyDominationNumber + G.zeroForcingNumber := by
  have := G.zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  have := G.zGrundyDominationNumber_le_grundyDominationNumber; omega

/-- `Fintype.card` form of `SimpleGraph.natCard_le_grundyDominationNumber_add_zeroForcingNumber`. -/
theorem card_le_grundyDominationNumber_add_zeroForcingNumber [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.grundyDominationNumber + G.zeroForcingNumber := by
  simpa [Nat.card_eq_fintype_card] using G.natCard_le_grundyDominationNumber_add_zeroForcingNumber

end GrundyZeroForcingBound

section StrongProductZeroForcingUpperBound

variable {V W : Type*}

private lemma length_flatMap_map {α β γ : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → γ) :
    (l₁.flatMap fun a ↦ l₂.map (f a)).length = l₁.length * l₂.length := by
  induction l₁ with | nil => simp | cons _ _ ih => simp [ih, Nat.add_mul, Nat.add_comm]

private lemma getElem_flatMap_map {α β γ : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → γ)
    (k : ℕ) (hk : k < (l₁.flatMap fun a ↦ l₂.map (f a)).length)
    (hq : k / l₂.length < l₁.length) (hr : k % l₂.length < l₂.length) :
    (l₁.flatMap fun a ↦ l₂.map (f a))[k] = f l₁[k / l₂.length] l₂[k % l₂.length] := by
  induction l₁ generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    have hpos : 0 < l₂.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
    by_cases hkl : k < l₂.length
    · simp [List.flatMap_cons, List.getElem_append_left, hkl, Nat.div_eq_of_lt hkl,
        Nat.mod_eq_of_lt hkl]
    · have hle : l₂.length ≤ k := Nat.le_of_not_lt hkl
      have hdiv : k / l₂.length = (k - l₂.length) / l₂.length + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hle]; exact Nat.add_div_right _ hpos
      have hmod : k % l₂.length = (k - l₂.length) % l₂.length := by
        conv_lhs => rw [← Nat.sub_add_cancel hle]; exact Nat.add_mod_right _ l₂.length
      have hk' : k - l₂.length < (as.flatMap fun x ↦ l₂.map (f x)).length := by
        rw [List.flatMap_cons, List.length_append, List.length_map] at hk; omega
      simp only [List.flatMap_cons]; rw [List.getElem_append_right (by simpa using hle)]
      simp only [List.length_map, hdiv, hmod, List.getElem_cons_succ,
        ih (k - l₂.length) hk' (by simp only [List.length_cons] at hq; omega) (hmod ▸ hr)]

private lemma mul_add_lt_mul {q a b j : ℕ} (hab : a < b) (hj : j < q) : a * q + j < b * q :=
  lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hj _)
    (Nat.mul_le_mul_right q hab)

private lemma eq_of_nodup_map_snd {α : Type*} {L : List (α × α)} (hnodup : (L.map Prod.snd).Nodup)
    {a b : ℕ} (ha : a < L.length) (hb : b < L.length) (heq : L[a].2 = L[b].2) : a = b :=
  congrArg Fin.val <| List.nodup_iff_injective_getElem.mp hnodup
    (a₁ := ⟨a, by simp [ha]⟩) (a₂ := ⟨b, by simp [hb]⟩) (by simpa using heq)

private lemma notMem_forcingPrefix_of_nodup {α : Type*} {B : Set α} {L : List (α × α)}
    (hnodup : (L.map Prod.snd).Nodup) {i i' : ℕ} (hi' : i' < L.length) (hle : i ≤ i')
    (hB : L[i'].2 ∉ B) : L[i'].2 ∉ forcingPrefix B L i := fun h ↦ h.elim hB fun htake ↦ by
  obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp htake
  obtain ⟨r, hr, rfl⟩ := List.mem_take_iff_getElem.mp hp
  have hri : r < i := lt_of_lt_of_le hr (min_le_left _ _)
  have hreq := eq_of_nodup_map_snd hnodup (lt_of_lt_of_le hr (min_le_right _ _)) hi' hpeq; omega

private lemma exists_getElem_snd_of_univ {α : Type*} {B : Set α} {L : List (α × α)}
    (huniv : B ∪ {v | v ∈ L.map Prod.snd} = Set.univ) {x : α} (hx : x ∉ B) :
    ∃ (i : ℕ) (hi : i < L.length), L[i].2 = x := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (((Set.eq_univ_iff_forall.mp huniv) x).resolve_left hx)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; exact ⟨i, hi, rfl⟩

private lemma mem_take_prodForcing_iff {L₁ : List (V × V)} {L₂ : List (W × W)} (k : ℕ) (x : V × W) :
    let L : List ((V × W) × (V × W)) :=
      L₁.flatMap fun p₁ ↦ L₂.map fun p₂ ↦ ((p₁.1, p₂.1), (p₁.2, p₂.2))
    x ∈ (L.take k).map Prod.snd ↔
      ∃ (i : ℕ) (hi : i < L₁.length) (j : ℕ) (hj : j < L₂.length),
        i * L₂.length + j < k ∧ L₁[i].2 = x.1 ∧ L₂[j].2 = x.2 := by
  intro L; have hLlen : L.length = L₁.length * L₂.length := length_flatMap_map L₁ L₂ _
  simp only [List.mem_map, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨p, ⟨m, hm, hp⟩, rfl⟩
    have hmL : m < L.length := lt_of_lt_of_le hm (min_le_right k L.length)
    have hpos : 0 < L₂.length := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [hLlen, h0, mul_zero] at hmL; exact Nat.not_lt_zero m hmL
    have hq : m / L₂.length < L₁.length :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm L₁.length L₂.length ▸ hLlen ▸ hmL)
    have hr : m % L₂.length < L₂.length := Nat.mod_lt _ hpos
    have hget := getElem_flatMap_map L₁ L₂ (fun p₁ p₂ ↦ ((p₁.1, p₂.1), (p₁.2, p₂.2))) m hmL hq hr
    refine ⟨m / L₂.length, hq, m % L₂.length, hr, ?_, by rw [← hp, hget], by rw [← hp, hget]⟩
    have hdm := Nat.div_add_mod m L₂.length
    rw [mul_comm] at hdm; have hmk : m < k := lt_of_lt_of_le hm (min_le_left _ _); omega
  · rintro ⟨i, hi, j, hj, hlt, h1, h2⟩
    let m : ℕ := i * L₂.length + j; have hmL : m < L.length := hLlen.symm ▸ mul_add_lt_mul hi hj
    have hpos : 0 < L₂.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hj
    have hm' : m = j + L₂.length * i := by rw [mul_comm, add_comm]
    have hdiv : m / L₂.length = i := by
      rw [hm', Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, zero_add]
    have hmod : m % L₂.length = j := by rw [hm', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    refine ⟨L[m], ⟨m, lt_min hlt hmL, rfl⟩, ?_⟩
    rw [getElem_flatMap_map L₁ L₂ _ m hmL (hdiv.symm ▸ hi) (hmod.symm ▸ hj)]
    exact Prod.ext (by simpa [hdiv] using h1) (by simpa [hmod] using h2)

/-- **Huang–Chang–Yeh (2010) zero forcing set construction on strong products**: if `B_G` is a zero
forcing set of `G` and `B_H` is a zero forcing set of `H`, then
`(B_G ×ˢ Set.univ) ∪ (Set.univ ×ˢ B_H)` is a zero forcing set of `G ⊠ H`. -/
theorem isZeroForcingSet_strongProd_union_prod [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {B_G : Set V} {B_H : Set W}
    (hG : G.IsZeroForcingSet B_G) (hH : H.IsZeroForcingSet B_H) :
    (G ⊠ H).IsZeroForcingSet ((B_G ×ˢ Set.univ) ∪ (Set.univ ×ˢ B_H)) := by
  obtain ⟨L₁, hL₁, hnodup₁, _, huniv₁, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hG
  obtain ⟨L₂, hL₂, hnodup₂, _, huniv₂, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hH
  let B : Set (V × W) := (B_G ×ˢ Set.univ) ∪ (Set.univ ×ˢ B_H)
  let L : List ((V × W) × (V × W)) :=
    L₁.flatMap fun p₁ ↦ L₂.map fun p₂ ↦ ((p₁.1, p₂.1), (p₁.2, p₂.2))
  have hLlen : L.length = L₁.length * L₂.length := length_flatMap_map L₁ L₂ _
  have hforce : (G ⊠ H).IsForcingSeq B L := fun k ↦ by
    have hk_mul : k.1 < L₁.length * L₂.length := hLlen ▸ k.2
    have hpos : 0 < L₂.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk_mul
    let i : ℕ := k.1 / L₂.length; let j : ℕ := k.1 % L₂.length
    have hi : i < L₁.length := Nat.div_lt_of_lt_mul (Nat.mul_comm L₁.length L₂.length ▸ hk_mul)
    have hj : j < L₂.length := Nat.mod_lt _ hpos
    have hk_eq : i * L₂.length + j = k.1 := by
      have := Nat.div_add_mod k.1 L₂.length; rw [mul_comm]; exact this
    rw [show L[k] = ((L₁[i].1, L₂[j].1), (L₁[i].2, L₂[j].2)) by
      simpa [Fin.getElem_fin] using getElem_flatMap_map L₁ L₂ _ k.1 k.2 hi hj]
    have hzf₁ := hL₁ ⟨i, hi⟩; have hzf₂ := hL₂ ⟨j, hj⟩; dsimp only at hzf₁ hzf₂ ⊢
    refine ⟨?_, ?_, strongProd_adj_iff_three_cases.mpr (.inr (.inr ⟨hzf₁.2.2.1, hzf₂.2.2.1⟩)), ?_⟩
    · by_cases hgB : L₁[i].1 ∈ B_G
      · exact Or.inl (Or.inl ⟨hgB, trivial⟩)
      · by_cases hhB : L₂[j].1 ∈ B_H
        · exact Or.inl (Or.inr ⟨trivial, hhB⟩)
        · obtain ⟨p₁, hp₁, hgp₁⟩ := List.mem_map.mp (hzf₁.1.resolve_left hgB)
          obtain ⟨i₀, hi₀, rfl⟩ := List.mem_take_iff_getElem.mp hp₁
          obtain ⟨j₀, hj₀, hhp₂⟩ := exists_getElem_snd_of_univ huniv₂ hhB
          exact Or.inr ((mem_take_prodForcing_iff k.1 _).mpr
            ⟨i₀, lt_of_lt_of_le hi₀ (min_le_right _ _), j₀, hj₀,
              (mul_add_lt_mul (lt_of_lt_of_le hi₀ (min_le_left _ _)) hj₀).trans_le (by omega),
              hgp₁, hhp₂⟩)
    · rintro ((⟨huB, -⟩ | ⟨-, hwB⟩) | htake)
      · exact hzf₁.2.1 (Or.inl huB)
      · exact hzf₂.2.1 (Or.inl hwB)
      · obtain ⟨i₀, hi₀, j₀, hj₀, hlt, h1, h2⟩ := (mem_take_prodForcing_iff k.1 _).mp htake
        rw [eq_of_nodup_map_snd hnodup₁ hi₀ hi h1, eq_of_nodup_map_snd hnodup₂ hj₀ hj h2] at hlt
        omega
    · rintro ⟨x, y⟩ hadj hnot
      have hxB : x ∉ B_G := fun h ↦ hnot (Or.inl (Or.inl ⟨h, trivial⟩))
      have hyB : y ∉ B_H := fun h ↦ hnot (Or.inl (Or.inr ⟨trivial, h⟩))
      obtain ⟨i', hi', hxp₁⟩ := exists_getElem_snd_of_univ huniv₁ hxB
      obtain ⟨j', hj', hyp₂⟩ := exists_getElem_snd_of_univ huniv₂ hyB
      have hk_le : k.1 ≤ i' * L₂.length + j' := by
        by_contra hlt; push Not at hlt
        exact hnot (Or.inr ((mem_take_prodForcing_iff k.1 (x, y)).mpr
          ⟨i', hi', j', hj', hlt, hxp₁, hyp₂⟩))
      have hi_le : i ≤ i' := by
        by_contra hlt; push Not at hlt
        exact absurd (mul_add_lt_mul hlt hj') (not_lt_of_ge (by omega))
      have hx_notP : x ∉ forcingPrefix B_G L₁ i :=
        hxp₁ ▸ notMem_forcingPrefix_of_nodup hnodup₁ hi' hi_le (hxp₁.symm ▸ hxB)
      have hx_eq : x = L₁[i].2 := (strongProd_adj.mp hadj).2.1.elim
        (fun hgx ↦ by dsimp only at hgx; exact absurd (hgx ▸ hzf₁.1) hx_notP)
        (fun hgx ↦ hzf₁.2.2.2 x hgx hx_notP)
      have hj_le : j ≤ j' := by
        rw [eq_of_nodup_map_snd hnodup₁ hi' hi (hxp₁.trans hx_eq)] at hk_le; omega
      have hy_notP : y ∉ forcingPrefix B_H L₂ j :=
        hyp₂ ▸ notMem_forcingPrefix_of_nodup hnodup₂ hj' hj_le (hyp₂.symm ▸ hyB)
      exact Prod.ext hx_eq ((strongProd_adj.mp hadj).2.2.elim
        (fun hhy ↦ by dsimp only at hhy; exact absurd (hhy ▸ hzf₂.1) hy_notP)
        (fun hhy ↦ hzf₂.2.2.2 y hhy hy_notP))
  refine isZeroForcingSet_of_isForcingSeq hforce ?_
  ext ⟨u, w⟩; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Set.mem_prod,
    and_true, true_and]
  by_cases hu : u ∈ B_G; · exact Or.inl (Or.inl hu)
  by_cases hw : w ∈ B_H; · exact Or.inl (Or.inr hw)
  obtain ⟨i', hi', rfl⟩ := exists_getElem_snd_of_univ huniv₁ hu
  obtain ⟨j', hj', rfl⟩ := exists_getElem_snd_of_univ huniv₂ hw
  exact Or.inr <| List.mem_map.mpr ⟨((L₁[i'].1, L₂[j'].1), (L₁[i'].2, L₂[j'].2)),
    List.mem_flatMap.mpr ⟨L₁[i'], List.getElem_mem hi',
      List.mem_map.mpr ⟨L₂[j'], List.getElem_mem hj', rfl⟩⟩, rfl⟩

/-- Guard inequality ensuring non-clamping `ℕ`-subtraction in the Huang–Chang–Yeh strong-product
zero forcing upper bound. -/
theorem zeroForcingNumber_mul_le_natCard_mul_add (G : SimpleGraph V) (H : SimpleGraph W) :
    G.zeroForcingNumber * H.zeroForcingNumber ≤
      Nat.card V * H.zeroForcingNumber + Nat.card W * G.zeroForcingNumber :=
  (Nat.mul_le_mul_right H.zeroForcingNumber G.zeroForcingNumber_le_natCard).trans
    (Nat.le_add_right _ _)

/-- **Huang–Chang–Yeh (2010) Strong-Product Zero Forcing Upper Bound (additive `ℕ` form)**:
$Z(G \boxtimes H) + Z(G)\,Z(H) \le |V(G)|\,Z(H) + |V(H)|\,Z(G)$. -/
theorem zeroForcingNumber_strongProd_add_mul_le [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).zeroForcingNumber + G.zeroForcingNumber * H.zeroForcingNumber ≤
      Nat.card V * H.zeroForcingNumber + Nat.card W * G.zeroForcingNumber := by
  obtain ⟨B_G, hG, hcardG⟩ := G.exists_isZeroForcingSet_ncard_eq
  obtain ⟨B_H, hH, hcardH⟩ := H.exists_isZeroForcingSet_ncard_eq
  have hle := (G ⊠ H).zeroForcingNumber_le_of_isZeroForcingSet
    (isZeroForcingSet_strongProd_union_prod hG hH)
  have hinc := Set.ncard_union_add_ncard_inter (B_G ×ˢ (Set.univ : Set W))
    ((Set.univ : Set V) ×ˢ B_H) (Set.toFinite _) (Set.toFinite _)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Set.ncard_prod, Set.ncard_prod,
    Set.ncard_prod, Set.ncard_univ, Set.ncard_univ, hcardG, hcardH] at hinc
  exact (Nat.add_le_add_right hle _).trans_eq
    (by rw [hinc, add_comm, mul_comm G.zeroForcingNumber])

/-- **Huang–Chang–Yeh (2010) Strong-Product Zero Forcing Upper Bound (`ℕ`-subtraction form)**
(guarded against underflow by `SimpleGraph.zeroForcingNumber_mul_le_natCard_mul_add`). -/
theorem zeroForcingNumber_strongProd_le [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).zeroForcingNumber ≤
      Nat.card V * H.zeroForcingNumber + Nat.card W * G.zeroForcingNumber -
        G.zeroForcingNumber * H.zeroForcingNumber :=
  Nat.le_sub_of_add_le (zeroForcingNumber_strongProd_add_mul_le G H)

/-- **Huang–Chang–Yeh (2010) Strong-Product Zero Forcing Upper Bound (`ℤ` form)**. -/
theorem intCast_zeroForcingNumber_strongProd_le [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ((G ⊠ H).zeroForcingNumber : ℤ) ≤
      (Nat.card V : ℤ) * (H.zeroForcingNumber : ℤ) +
        (Nat.card W : ℤ) * (G.zeroForcingNumber : ℤ) -
        (G.zeroForcingNumber : ℤ) * (H.zeroForcingNumber : ℤ) := by
  have h := zeroForcingNumber_strongProd_add_mul_le G H; zify at h; omega

/-- **Supermultiplicativity of the Z-Grundy domination number under strong products**:
$\gamma_{\mathrm{gr}}^Z(G)\,\gamma_{\mathrm{gr}}^Z(H) \le \gamma_{\mathrm{gr}}^Z(G \boxtimes H)$,
equivalent via Z-Grundy duality to the Huang–Chang–Yeh zero forcing upper bound. -/
theorem zGrundyDominationNumber_mul_le_strongProd [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.zGrundyDominationNumber * H.zGrundyDominationNumber ≤
      (G ⊠ H).zGrundyDominationNumber := by
  have hG := G.zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  have hH := H.zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  have hGH := (G ⊠ H).zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  rw [Nat.card_prod] at hGH
  have hHCY := zeroForcingNumber_strongProd_add_mul_le G H
  zify at hG hH hGH hHCY
  nlinarith

end StrongProductZeroForcingUpperBound

end SimpleGraph
