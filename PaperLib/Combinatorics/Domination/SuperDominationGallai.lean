module

public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.SimpleGraph.SuperDomination.Basic

/-!
# Complement Dualities, Bollobás–Cockayne, and Gallai-Type Bounds

Complement dualities for independence/vertex cover, domination/enclavelessness, and open
irredundance/super domination, together with Bollobás–Cockayne's theorem on open irredundant
$\gamma$-sets, the unconditional Gallai-type lower bound $|V| + |V_0| \le \gamma(G) +
\Gamma_{\mathrm{sp}}(G)$, Ore's theorem, equality criteria, and separation witnesses on the bull
graph, $P_6$, and $K_1$.

## Main declarations

- **Isolate-freedom & isolated-vertex decomposition**: `SimpleGraph.IsIsolateFree`,
  `SimpleGraph.isIsolateFree_iff`, `SimpleGraph.isIsolateFree_iff_forall_degree_pos`,
  `SimpleGraph.Iso.isIsolateFree_iff`, `SimpleGraph.isolatedFinset`,
  `SimpleGraph.isIsolateFree_induce_nonempty_neighborSet`, `SimpleGraph.isolatedSplitIso`.
- **Complement dualities**: `SimpleGraph.isIndepSet_maximal_compl_iff_minimal_isVertexCover`,
  `SimpleGraph.indepNum_add_vertexCoverNum_enat`, `SimpleGraph.indepNum_add_vertexCoverNum`,
  `SimpleGraph.isOpenIrredundantSet_iff_isSuperDominatingSet_compl`,
  `SimpleGraph.isMaximalOpenIrredundantSet_iff_isMinimalSuperDominatingSet_compl`,
  `SimpleGraph.superDominationNumber_add_upperOpenIrredundanceNumber`,
  `SimpleGraph.upperSuperDominationNumber_add_openIrredundanceNumber`.
- **Bollobás–Cockayne (1979)**:
  `SimpleGraph.IsIsolateFree.exists_isOpenIrredundantSet_dominationNumber`.
- **Gallai-type bounds, Ore's theorem & equality criteria**:
  `SimpleGraph.isMaximalOpenIrredundantSet_of_isDominatingSet_of_isOpenIrredundantSet`,
  `SimpleGraph.isMinimalSuperDominatingSet_compl_of_isDominatingSet_of_isOpenIrredundantSet`,
  `SimpleGraph.IsIsolateFree.card_le_dominationNumber_add_upperSuperDominationNumber`,
  `SimpleGraph.card_add_isolated_le_dominationNumber_add_upperSuperDominationNumber`,
  `SimpleGraph.card_le_dominationNumber_add_upperSuperDominationNumber`,
  `SimpleGraph.enclavelessNumber_le_upperSuperDominationNumber`,
  `SimpleGraph.openIrredundanceNumber_le_dominationNumber`,
  `SimpleGraph.IsIsolateFree.isDominatingSet_compl_of_isMinimalDominatingSet`,
  `SimpleGraph.IsIsolateFree.dominationNumber_add_upperDominationNumber_le_card`,
  `SimpleGraph.IsIsolateFree.two_mul_dominationNumber_le_card`,
  `IsIsolateFree.dominationNumber_add_upperSuperDominationNumber_eq_card_of_isMinimalDominatingSet`,
  `SimpleGraph.dominationNumber_add_upperSuperDominationNumber_eq_card_iff`,
  `SimpleGraph.dominationNumber_add_upperSuperDominationNumber_eq_card_of_isDominatingSet_compl`,
  `SimpleGraph.dominationNumber_eq_one_of_universal`,
  `SimpleGraph.upperSuperDominationNumber_eq_card_sub_one_of_universal`,
  `SimpleGraph.dominationNumber_add_upperSuperDominationNumber_eq_card_of_universal`.
- **Nontrivial witnesses**: `SimpleGraph.bullGraph_strict_inequalities`,
  `SimpleGraph.pathSix_equality_criteria_separation`, `SimpleGraph.k1_universal_boundary_witness`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Isolate-Freedom and Isolated-Vertex Decomposition -/

section IsolatedVertices

variable {V W : Type*}

/-- A graph `G` is **isolate-free** if every vertex has at least one neighbor. -/
def IsIsolateFree (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.neighborSet v).Nonempty

lemma isIsolateFree_def (G : SimpleGraph V) :
    G.IsIsolateFree ↔ ∀ v : V, (G.neighborSet v).Nonempty := Iff.rfl

@[simp, grind =]
lemma isIsolateFree_iff (G : SimpleGraph V) :
    G.IsIsolateFree ↔ ∀ v : V, ∃ w : V, G.Adj v w := Iff.rfl

lemma isIsolateFree_iff_forall_degree_pos (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] :
    G.IsIsolateFree ↔ ∀ v : V, 0 < G.degree v := by
  rw [isIsolateFree_def]
  refine forall_congr' fun v ↦ ?_
  rw [degree, Finset.card_pos]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, by simpa using hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, by simpa using hw⟩⟩

lemma Iso.isIsolateFree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.IsIsolateFree ↔ G.IsIsolateFree := by
  simp only [SimpleGraph.isIsolateFree_iff]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (e v)
    exact ⟨e.symm y, e.map_adj_iff.mp (by simpa using hy)⟩
  · obtain ⟨u, hu⟩ := h (e.symm w)
    exact ⟨e u, by simpa using e.map_adj_iff.mpr hu⟩

lemma isIsolateFree_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.IsIsolateFree :=
  fun v ↦ isEmptyElim v

lemma isIsolateFree_top [Nontrivial V] : (⊤ : SimpleGraph V).IsIsolateFree := fun v ↦
  let ⟨w, hw⟩ := exists_ne v; ⟨w, hw.symm⟩

lemma not_isIsolateFree_bot [Nonempty V] : ¬ (⊥ : SimpleGraph V).IsIsolateFree := by
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨_, hadj⟩ := h v
  exact hadj

/-- The finset of isolated vertices of a finite graph `G`. -/
noncomputable def isolatedFinset [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ ¬ (G.neighborSet v).Nonempty

lemma isolatedFinset_def [Fintype V] (G : SimpleGraph V) :
    G.isolatedFinset = by classical exact Finset.univ.filter fun v ↦ ¬ (G.neighborSet v).Nonempty :=
  rfl

@[simp, grind =]
lemma mem_isolatedFinset [Fintype V] (G : SimpleGraph V) (v : V) :
    v ∈ G.isolatedFinset ↔ G.neighborSet v = ∅ := by
  classical simp [isolatedFinset]

lemma coe_isolatedFinset [Fintype V] (G : SimpleGraph V) :
    (G.isolatedFinset : Set V) = {v : V | G.neighborSet v = ∅} := by
  ext v; simp

lemma isolatedFinset_eq_empty_iff [Fintype V] (G : SimpleGraph V) :
    G.isolatedFinset = ∅ ↔ G.IsIsolateFree := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_isolatedFinset,
    ← Set.nonempty_iff_ne_empty, isIsolateFree_def]

lemma isolatedFinset_card_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.isolatedFinset.card = 0 ↔ G.IsIsolateFree := by
  rw [Finset.card_eq_zero, isolatedFinset_eq_empty_iff]

lemma IsIsolateFree.isolatedFinset_eq_empty [Fintype V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) : G.isolatedFinset = ∅ :=
  G.isolatedFinset_eq_empty_iff.mpr hG

/-- Removing all isolated vertices from a graph yields an isolate-free induced subgraph. -/
theorem isIsolateFree_induce_nonempty_neighborSet (G : SimpleGraph V) :
    (G.induce {v : V | (G.neighborSet v).Nonempty}).IsIsolateFree := by
  rintro ⟨v, w, hvw⟩
  exact ⟨⟨w, v, hvw.symm⟩, hvw⟩

/-- Every finite graph splits as the disjoint sum of the edgeless graph on its isolated vertices
and the isolate-free induced subgraph on its non-isolated vertices. -/
noncomputable def isolatedSplitIso [Fintype V] (G : SimpleGraph V) :
    G ≃g (⊥ : SimpleGraph G.isolatedFinset) ⊕g
      G.induce {v : V | (G.neighborSet v).Nonempty} := by
  classical
  refine
    { toFun := fun v ↦
        if hv : v ∈ G.isolatedFinset then .inl ⟨v, hv⟩
        else .inr ⟨v, Set.nonempty_iff_ne_empty.mpr fun h ↦
          hv ((G.mem_isolatedFinset v).mpr h)⟩
      invFun := fun
        | .inl x => x.1
        | .inr y => y.1
      left_inv := fun v ↦ by by_cases hv : v ∈ G.isolatedFinset <;> simp [hv]
      right_inv := ?_
      map_rel_iff' := ?_ }
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩) <;> dsimp only
    · by_cases h : x ∈ G.isolatedFinset
      · simp [h]
      · exact absurd hx h
    · by_cases h : y ∈ G.isolatedFinset
      · exact absurd ((G.mem_isolatedFinset y).mp h) (Set.nonempty_iff_ne_empty.mp hy)
      · simp [h]
  · intro u v
    by_cases hu : u ∈ G.isolatedFinset <;> by_cases hv : v ∈ G.isolatedFinset
    · simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, sum_adj_inl, bot_adj, false_iff]
      intro huv
      exact Set.eq_empty_iff_forall_notMem.mp ((G.mem_isolatedFinset u).mp hu) v huv
    · simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte]
      refine ⟨fun h ↦ by simp at h, fun huv ↦ ?_⟩
      exact absurd huv (fun h ↦
        Set.eq_empty_iff_forall_notMem.mp ((G.mem_isolatedFinset u).mp hu) v h)
    · simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte]
      refine ⟨fun h ↦ by simp at h, fun huv ↦ ?_⟩
      exact absurd huv (fun h ↦
        Set.eq_empty_iff_forall_notMem.mp ((G.mem_isolatedFinset v).mp hv) u h.symm)
    · simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, sum_adj_inr, induce_adj]

end IsolatedVertices

/-! ### 2. Complement Dualities -/

section ComplementDualities

variable {V : Type*}

/-- Complementation induces a bijection between maximal independent sets and minimal vertex
covers of `G`. -/
theorem isIndepSet_maximal_compl_iff_minimal_isVertexCover (G : SimpleGraph V) (S : Set V) :
    Maximal G.IsIndepSet S ↔ Minimal G.IsVertexCover Sᶜ := by
  refine ⟨fun ⟨hS, hmax⟩ ↦ ⟨isVertexCover_compl.mpr hS, fun T hT hTS ↦ ?_⟩,
    fun ⟨hS, hmin⟩ ↦ ⟨isVertexCover_compl.mp hS, fun T hT hST ↦ ?_⟩⟩
  · have hsub : S ⊆ Tᶜ := Set.subset_compl_comm.mp hTS
    exact Set.compl_subset_comm.mp (hmax (isIndepSet_compl_iff_isVertexCover.mpr hT) hsub)
  · have hsub : Tᶜ ⊆ Sᶜ := Set.compl_subset_compl.mpr hST
    exact Set.compl_subset_compl.mp (hmin (isVertexCover_compl.mpr hT) hsub)

/-- Gallai's identity (1959) in `ℕ∞`: $\alpha(G) + \beta(G) = |V|$ for every finite graph `G`. -/
theorem indepNum_add_vertexCoverNum_enat [Finite V] (G : SimpleGraph V) :
    (G.indepNum : ℕ∞) + G.vertexCoverNum = Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
    have hcard : S.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum S hS
    have hvc : G.IsVertexCover (S : Set V)ᶜ := isVertexCover_compl.mpr hS.isIndepSet
    have hle := hvc.vertexCoverNum_le
    have hcompl : ((S : Set V)ᶜ).encard = ((Fintype.card V - S.card : ℕ) : ℕ∞) := by
      rw [← Finset.coe_compl, Set.encard_coe_eq_coe_finsetCard, Finset.card_compl]
    have hle' : (S.card : ℕ∞) + G.vertexCoverNum ≤ Fintype.card V := by
      grw [hle, hcompl, ← Nat.cast_add, Nat.add_sub_cancel' S.card_le_univ]
    simpa [hcard, Nat.card_eq_fintype_card] using hle'
  · obtain ⟨C, hCenc, hC⟩ := G.vertexCoverNum_exists
    let I : Finset V := Cᶜ.toFinset
    have hI : G.IsIndepSet (I : Set V) := by
      simpa [I] using isIndepSet_compl_iff_isVertexCover.mpr hC
    have hIcard : I.card ≤ G.indepNum := hI.card_le_indepNum
    have hsum : (I : Set V).encard + C.encard = ENat.card V := by
      rw [show (I : Set V) = Cᶜ by simp [I]]
      have hdisj : Disjoint Cᶜ C := disjoint_compl_left
      rw [← Set.encard_union_eq hdisj, Set.compl_union_self, Set.encard_univ]
    have hIenc : (I : Set V).encard = (I.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard I
    rw [ENat.card_eq_coe_natCard] at hsum
    grw [← hsum, hCenc, hIenc, hIcard, add_comm]

/-- Gallai's identity (1959) in `ℕ`: $\alpha(G) + \beta(G) = |V|$ for every finite graph `G`. -/
theorem indepNum_add_vertexCoverNum [Fintype V] (G : SimpleGraph V) :
    G.indepNum + G.vertexCoverNum.toNat = Fintype.card V := by
  have h := G.indepNum_add_vertexCoverNum_enat
  rw [Nat.card_eq_fintype_card, ← ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite,
    ← Nat.cast_add] at h
  exact Nat.cast_injective h

/-- A vertex set `S` is open irredundant iff its complement `Sᶜ` is super dominating. -/
theorem isOpenIrredundantSet_iff_isSuperDominatingSet_compl (G : SimpleGraph V) (S : Set V) :
    IsOpenIrredundantSet G S ↔ IsSuperDominatingSet G Sᶜ := by
  rw [isOpenIrredundantSet_iff, isSuperDominatingSet_iff_hasExternalPrivateNeighbor_compl]
  simp only [Set.mem_compl_iff, not_not, adj_comm]

/-- A vertex set `S` is maximal open irredundant iff `Sᶜ` is minimal super dominating. -/
theorem isMaximalOpenIrredundantSet_iff_isMinimalSuperDominatingSet_compl (G : SimpleGraph V)
    (S : Set V) : IsMaximalOpenIrredundantSet G S ↔ IsMinimalSuperDominatingSet G Sᶜ := by
  rw [isMaximalOpenIrredundantSet_def, isMinimalSuperDominatingSet_def,
    isOpenIrredundantSet_iff_isSuperDominatingSet_compl]
  refine and_congr_right fun _ ↦ ⟨fun h T hT hTS ↦ ?_, fun h T hT hST ↦ ?_⟩
  · have hTc : IsOpenIrredundantSet G Tᶜ :=
      (G.isOpenIrredundantSet_iff_isSuperDominatingSet_compl Tᶜ).mpr (by simpa using hT)
    simp [← h Tᶜ hTc (Set.subset_compl_comm.mp hTS)]
  · exact compl_inj_iff.mp (h Tᶜ ((G.isOpenIrredundantSet_iff_isSuperDominatingSet_compl T).mp hT)
      (Set.compl_subset_compl.mpr hST))

/-- Gallai-type identity for super domination and upper open irredundance:
$\gamma_{\mathrm{sp}}(G) + \mathrm{OIR}(G) = |V|$. -/
theorem superDominationNumber_add_upperOpenIrredundanceNumber [Fintype V] (G : SimpleGraph V) :
    superDominationNumber G + upperOpenIrredundanceNumber G = Fintype.card V := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_isOpenIrredundantSet_card_eq_upperOpenIrredundanceNumber G
    have hsup : IsSuperDominatingSet G (Sᶜ : Finset V) := by
      simpa only [Finset.coe_compl] using
        (G.isOpenIrredundantSet_iff_isSuperDominatingSet_compl S).mp hS
    have hle := superDominationNumber_le_of_isSuperDominatingSet hsup
    have hsum := Finset.card_add_card_compl S
    omega
  · obtain ⟨D, hD, hcard⟩ := exists_isSuperDominatingSet_card_eq_superDominationNumber G
    have hOI : IsOpenIrredundantSet G (Dᶜ : Finset V) :=
      (G.isOpenIrredundantSet_iff_isSuperDominatingSet_compl _).mpr (by simpa)
    have hle := card_le_upperOpenIrredundanceNumber hOI
    have hsum := Finset.card_add_card_compl D
    omega

/-- Gallai-type identity for upper super domination and open irredundance:
$\Gamma_{\mathrm{sp}}(G) + \mathrm{oir}(G) = |V|$. -/
theorem upperSuperDominationNumber_add_openIrredundanceNumber [Fintype V] (G : SimpleGraph V) :
    upperSuperDominationNumber G + openIrredundanceNumber G = Fintype.card V := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨D, hD, hcard⟩ :=
      exists_isMinimalSuperDominatingSet_card_eq_upperSuperDominationNumber G
    have hmax : IsMaximalOpenIrredundantSet G (Dᶜ : Finset V) :=
      (G.isMaximalOpenIrredundantSet_iff_isMinimalSuperDominatingSet_compl _).mpr (by simpa)
    have hle := openIrredundanceNumber_le_of_isMaximalOpenIrredundantSet hmax
    have hsum := Finset.card_add_card_compl D
    omega
  · obtain ⟨S, hS, hcard⟩ := exists_isMaximalOpenIrredundantSet_card_eq_openIrredundanceNumber G
    have hmin : IsMinimalSuperDominatingSet G (Sᶜ : Finset V) := by
      simpa only [Finset.coe_compl] using
        (G.isMaximalOpenIrredundantSet_iff_isMinimalSuperDominatingSet_compl S).mp hS
    have hle := card_le_upperSuperDominationNumber hmin
    have hsum := Finset.card_add_card_compl S
    omega

end ComplementDualities

/-! ### 3. Bollobás–Cockayne Theorem (1979) -/

section BollobasCockayne

variable {V : Type*}

/-- **Bollobás–Cockayne (1979)**: every finite isolate-free graph admits a minimum dominating set
that is also open irredundant. -/
theorem IsIsolateFree.exists_isOpenIrredundantSet_dominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.IsIsolateFree) :
    ∃ D : Finset V,
      G.IsDominatingSet (D : Set V) ∧ D.card = G.dominationNumber ∧
        IsOpenIrredundantSet G (D : Set V) := by
  classical
  let ℱ : Finset (Finset V) :=
    Finset.univ.filter fun D : Finset V ↦
      G.IsDominatingSet (D : Set V) ∧ D.card = G.dominationNumber
  have hℱne : ℱ.Nonempty := by
    obtain ⟨D, hdom, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom, hcard⟩⟩
  let edgeFilter (D : Finset V) : Finset (Sym2 V) :=
    Finset.univ.filter fun e : Sym2 V ↦ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ D
  let eCount (D : Finset V) : ℕ := (edgeFilter D).card
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image ℱ eCount hℱne
  have hDprop := (Finset.mem_filter.mp hDmem).2
  refine ⟨D, hDprop.1, hDprop.2, ?_⟩
  by_contra hnot
  rw [isOpenIrredundantSet_iff] at hnot
  push Not at hnot
  obtain ⟨v, hvD, hv⟩ := hnot
  by_cases hnbr : ∃ u ∈ D.erase v, G.Adj v u
  · obtain ⟨u, hu, hvu⟩ := hnbr
    let D₀ : Finset V := D.erase v
    have hD₀dom : G.IsDominatingSet (D₀ : Set V) :=
      isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ by
        by_cases hxv : x = v
        · subst hxv; exact ⟨u, hu, hvu⟩
        · have hxD : x ∉ (D : Set V) := fun h ↦ hx (Finset.mem_erase.mpr ⟨hxv, h⟩)
          obtain ⟨y, hyD, hxy⟩ := (isDominatingSet_iff.mp hDprop.1 x).resolve_left hxD
          by_cases hyv : y = v
          · subst hyv
            obtain ⟨z, hzD, hxz, hzv⟩ := hv x hxD hxy.symm
            exact ⟨z, Finset.mem_erase.mpr ⟨hzv, hzD⟩, hxz⟩
          · exact ⟨y, Finset.mem_erase.mpr ⟨hyv, hyD⟩, hxy⟩
    have hle := G.dominationNumber_le_of_isDominatingSet hD₀dom
    have hcard0 : D₀.card = D.card - 1 := Finset.card_erase_of_mem hvD
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨v, hvD⟩
    omega
  · obtain ⟨w, hvw⟩ := hG v
    have hwv : w ≠ v := (G.ne_of_adj hvw).symm
    have hwD : w ∉ D := fun hwD ↦ hnbr ⟨w, Finset.mem_erase.mpr ⟨hwv, hwD⟩, hvw⟩
    let D' : Finset V := insert w (D.erase v)
    have hD'card : D'.card = G.dominationNumber := by
      have hw_er : w ∉ D.erase v := fun h ↦ hwD (Finset.mem_erase.mp h).2
      rw [Finset.card_insert_of_notMem hw_er, Finset.card_erase_of_mem hvD, hDprop.2]
      rw [← hDprop.2]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hvD⟩)
    have hD'dom : G.IsDominatingSet (D' : Set V) :=
      isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ by
        by_cases hxv : x = v
        · subst hxv; exact ⟨w, Finset.mem_insert_self w _, hvw⟩
        · have hxD : x ∉ (D : Set V) := fun h ↦
            hx (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, h⟩))
          obtain ⟨y, hyD, hxy⟩ := (isDominatingSet_iff.mp hDprop.1 x).resolve_left hxD
          by_cases hyv : y = v
          · subst hyv
            obtain ⟨z, hzD, hxz, hzv⟩ := hv x hxD hxy.symm
            exact ⟨z, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzv, hzD⟩), hxz⟩
          · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyv, hyD⟩), hxy⟩
    have hD'mem : D' ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD'dom, hD'card⟩
    have hsub : edgeFilter D ⊆ edgeFilter D' := by
      intro e he
      obtain ⟨heG, heD⟩ := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG, fun a ha ↦ ?_⟩
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, heD a ha⟩)
      rintro rfl
      induction e using Sym2.ind with | _ x y =>
      have hxy : G.Adj x y := heG
      simp only [Sym2.mem_iff] at ha
      rcases ha with rfl | rfl
      · exact hnbr ⟨y, Finset.mem_erase.mpr ⟨(G.ne_of_adj hxy).symm, heD y (by simp)⟩, hxy⟩
      · exact hnbr ⟨x, Finset.mem_erase.mpr ⟨G.ne_of_adj hxy, heD x (by simp)⟩, hxy.symm⟩
    obtain ⟨z, hzD, hwz, hzv⟩ := hv w hwD hvw
    have hs_mem : s(w, z) ∈ edgeFilter D' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz, fun a ha ↦ ?_⟩
      simp only [Sym2.mem_iff] at ha
      rcases ha with ha | ha
      · rw [ha]; exact Finset.mem_insert_self w _
      · rw [ha]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzv, hzD⟩)
    have hs_nmem : s(w, z) ∉ edgeFilter D := fun h ↦
      hwD ((Finset.mem_filter.mp h).2.2 w (by simp))
    have hlt : eCount D < eCount D' := Finset.card_lt_card ⟨hsub, fun h ↦ hs_nmem (h hs_mem)⟩
    exact Nat.not_lt_of_ge (hDmax D' hD'mem) hlt

end BollobasCockayne

/-! ### 4. Gallai-Type Bounds, Ore's Theorem, and Equality Criteria -/

section GallaiBounds

variable {V : Type*}

/-- Every set that is both dominating and open irredundant is maximal open irredundant. -/
theorem isMaximalOpenIrredundantSet_of_isDominatingSet_of_isOpenIrredundantSet
    {G : SimpleGraph V} {S : Set V} (hD : G.IsDominatingSet S) (hOI : IsOpenIrredundantSet G S) :
    IsMaximalOpenIrredundantSet G S := by
  refine (isMaximalOpenIrredundantSet_iff_not_insert G S).mpr ⟨hOI, fun x hx hins ↦ ?_⟩
  obtain ⟨u, huins, _, huniq⟩ :=
    (isOpenIrredundantSet_iff G (insert x S)).mp hins x (Set.mem_insert x S)
  have huS : u ∉ S := fun hu ↦ huins (Set.mem_insert_of_mem x hu)
  obtain ⟨w, hwS, huw⟩ := (isDominatingSet_iff.mp hD u).resolve_left huS
  have hwx : w = x := huniq w (Set.mem_insert_of_mem x hwS) huw
  exact hx (hwx ▸ hwS)

/-- If `S` is both dominating and open irredundant, then `Sᶜ` is minimal super dominating. -/
theorem isMinimalSuperDominatingSet_compl_of_isDominatingSet_of_isOpenIrredundantSet
    {G : SimpleGraph V} {S : Set V} (hD : G.IsDominatingSet S) (hOI : IsOpenIrredundantSet G S) :
    IsMinimalSuperDominatingSet G Sᶜ :=
  (G.isMaximalOpenIrredundantSet_iff_isMinimalSuperDominatingSet_compl S).mp
    (isMaximalOpenIrredundantSet_of_isDominatingSet_of_isOpenIrredundantSet hD hOI)

/-- Gallai-type lower bound for finite isolate-free graphs:
$|V| \le \gamma(G) + \Gamma_{\mathrm{sp}}(G)$. -/
theorem IsIsolateFree.card_le_dominationNumber_add_upperSuperDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.IsIsolateFree) :
    Fintype.card V ≤ G.dominationNumber + upperSuperDominationNumber G := by
  classical
  obtain ⟨S, hdom, hcard, hOI⟩ := hG.exists_isOpenIrredundantSet_dominationNumber
  have hmin : IsMinimalSuperDominatingSet G (Sᶜ : Finset V) := by
    simpa only [Finset.coe_compl] using
      isMinimalSuperDominatingSet_compl_of_isDominatingSet_of_isOpenIrredundantSet hdom hOI
  have hle := card_le_upperSuperDominationNumber hmin
  have hsum := Finset.card_add_card_compl S
  omega

/-- Unconditional Gallai-type lower bound with isolated vertices:
$|V| + |V_0| \le \gamma(G) + \Gamma_{\mathrm{sp}}(G)$. -/
theorem card_add_isolated_le_dominationNumber_add_upperSuperDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    Fintype.card V + G.isolatedFinset.card ≤
      G.dominationNumber + upperSuperDominationNumber G := by
  classical
  let H := G.induce {v : V | (G.neighborSet v).Nonempty}
  have hH : H.IsIsolateFree := G.isIsolateFree_induce_nonempty_neighborSet
  let e := G.isolatedSplitIso
  have hcardV :
      Fintype.card V =
        G.isolatedFinset.card + Fintype.card {v : V | (G.neighborSet v).Nonempty} := by
    have h := Fintype.card_congr e.toEquiv
    rw [Fintype.card_sum, Fintype.card_coe] at h
    exact h
  have hdom : G.dominationNumber = G.isolatedFinset.card + H.dominationNumber := by
    rw [e.dominationNumber_eq, dominationNumber_sum, dominationNumber_bot, Fintype.card_coe]
  have hΓsp :
      upperSuperDominationNumber G = G.isolatedFinset.card + upperSuperDominationNumber H := by
    rw [PaperLib.SimpleGraph.Iso.upperSuperDominationNumber_eq e, upperSuperDominationNumber_sum,
      upperSuperDominationNumber_bot, Fintype.card_coe]
  have hbound := hH.card_le_dominationNumber_add_upperSuperDominationNumber
  omega

/-- Unconditional Gallai-type lower bound: $|V| \le \gamma(G) + \Gamma_{\mathrm{sp}}(G)$. -/
theorem card_le_dominationNumber_add_upperSuperDominationNumber [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.dominationNumber + upperSuperDominationNumber G := by
  have h := G.card_add_isolated_le_dominationNumber_add_upperSuperDominationNumber
  omega

/-- For every finite graph, $\Psi(G) \le \Gamma_{\mathrm{sp}}(G)$. -/
theorem enclavelessNumber_le_upperSuperDominationNumber [Fintype V] (G : SimpleGraph V) :
    enclavelessNumber G ≤ upperSuperDominationNumber G := by
  have hsum := enclavelessNumber_add_dominationNumber G
  have hbound := G.card_le_dominationNumber_add_upperSuperDominationNumber
  omega

/-- For every finite graph, $\mathrm{oir}(G) \le \gamma(G)$. -/
theorem openIrredundanceNumber_le_dominationNumber [Fintype V] (G : SimpleGraph V) :
    openIrredundanceNumber G ≤ G.dominationNumber := by
  have hsum := G.upperSuperDominationNumber_add_openIrredundanceNumber
  have hbound := G.card_le_dominationNumber_add_upperSuperDominationNumber
  omega

/-- **Ore (1962)**: in an isolate-free graph, the complement of every minimal dominating set is
also a dominating set. -/
theorem IsIsolateFree.isDominatingSet_compl_of_isMinimalDominatingSet {G : SimpleGraph V}
    (hG : G.IsIsolateFree) {M : Set V} (hM : IsMinimalDominatingSet G M) :
    G.IsDominatingSet Mᶜ := by
  rw [isMinimalDominatingSet_iff_not_sdiff] at hM
  refine isDominatingSet_iff.mpr fun v ↦ or_iff_not_imp_left.mpr fun hv ↦ ?_
  have hvM : v ∈ M := by simpa using hv
  have hnot := hM.2 v hvM
  rw [isDominatingSet_iff] at hnot
  push Not at hnot
  obtain ⟨x, hxns, hxno⟩ := hnot
  by_cases hxv : x = v
  · subst hxv
    obtain ⟨w, hxw⟩ := hG x
    refine ⟨w, fun hwM ↦ ?_, hxw⟩
    exact hxno w ⟨hwM, fun h ↦ G.ne_of_adj hxw h.symm⟩ hxw
  · have hxM : x ∉ M := fun h ↦ hxns ⟨h, hxv⟩
    obtain ⟨y, hyM, hxy⟩ := (isDominatingSet_iff.mp hM.1 x).resolve_left hxM
    have hyv : y = v := by_contra fun hne ↦ hxno y ⟨hyM, hne⟩ hxy
    exact ⟨x, hxM, hyv ▸ hxy.symm⟩

/-- **Ore (1962)**: for every finite isolate-free graph, $\gamma(G) + \Gamma(G) \le |V|$. -/
theorem IsIsolateFree.dominationNumber_add_upperDominationNumber_le_card [Fintype V]
    {G : SimpleGraph V} (hG : G.IsIsolateFree) :
    G.dominationNumber + upperDominationNumber G ≤ Fintype.card V := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_isMinimalDominatingSet_card_eq_upperDominationNumber G
  have hdom : G.IsDominatingSet (Mᶜ : Finset V) := by
    simpa only [Finset.coe_compl] using hG.isDominatingSet_compl_of_isMinimalDominatingSet hM
  have hle := G.dominationNumber_le_of_isDominatingSet hdom
  have hsum := Finset.card_add_card_compl M
  omega

/-- **Ore (1962)**: for every finite isolate-free graph, $2\gamma(G) \le |V|$. -/
theorem IsIsolateFree.two_mul_dominationNumber_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) : 2 * G.dominationNumber ≤ Fintype.card V := by
  have h1 := dominationNumber_le_upperDominationNumber G
  have h2 := hG.dominationNumber_add_upperDominationNumber_le_card
  omega

/-- Equality criterion (a): in a finite isolate-free graph, if some $\Gamma_{\mathrm{sp}}$-set
is also minimal dominating, then $\gamma(G) + \Gamma_{\mathrm{sp}}(G) = |V|$. -/
theorem
    IsIsolateFree.dominationNumber_add_upperSuperDominationNumber_eq_card_of_isMinimalDominatingSet
    [Fintype V] {G : SimpleGraph V} (hG : G.IsIsolateFree)
    (hD : ∃ D : Finset V,
      IsMinimalSuperDominatingSet G (D : Set V) ∧ D.card = upperSuperDominationNumber G ∧
        IsMinimalDominatingSet G (D : Set V)) :
    G.dominationNumber + upperSuperDominationNumber G = Fintype.card V := by
  classical
  obtain ⟨D, _, hDcard, hDmin⟩ := hD
  have hdom : G.IsDominatingSet (Dᶜ : Finset V) := by
    simpa only [Finset.coe_compl] using hG.isDominatingSet_compl_of_isMinimalDominatingSet hDmin
  have hle := G.dominationNumber_le_of_isDominatingSet hdom
  have hbound := hG.card_le_dominationNumber_add_upperSuperDominationNumber
  have hsum := Finset.card_add_card_compl D
  omega

/-- Equality criterion (b): for any finite graph `G`, $\gamma(G) + \Gamma_{\mathrm{sp}}(G) = |V|$
iff `G` admits a $\Gamma_{\mathrm{sp}}$-set `D` such that both `D` and `Dᶜ` dominate `G`. -/
theorem dominationNumber_add_upperSuperDominationNumber_eq_card_iff [Fintype V]
    {G : SimpleGraph V} :
    G.dominationNumber + upperSuperDominationNumber G = Fintype.card V ↔
      ∃ D : Finset V,
        IsMinimalSuperDominatingSet G (D : Set V) ∧ D.card = upperSuperDominationNumber G ∧
          G.IsDominatingSet (D : Set V) ∧ G.IsDominatingSet (D : Set V)ᶜ := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨D, _, hDcard, _, hDcdom⟩ ↦ ?_⟩
  · have hbound := G.card_add_isolated_le_dominationNumber_add_upperSuperDominationNumber
    have hG : G.IsIsolateFree := G.isolatedFinset_card_eq_zero_iff.mp (by omega)
    obtain ⟨S, hSdom, hScard, hSOI⟩ := hG.exists_isOpenIrredundantSet_dominationNumber
    have hmin : IsMinimalSuperDominatingSet G (Sᶜ : Finset V) := by
      simpa only [Finset.coe_compl] using
        isMinimalSuperDominatingSet_compl_of_isDominatingSet_of_isOpenIrredundantSet hSdom hSOI
    refine ⟨Sᶜ, hmin, ?_, hmin.1.isDominatingSet, by simpa⟩
    have hsum := Finset.card_add_card_compl S
    omega
  · have hDcdom' : G.IsDominatingSet (Dᶜ : Finset V) := by simpa using hDcdom
    have hle := G.dominationNumber_le_of_isDominatingSet hDcdom'
    have hbound := G.card_le_dominationNumber_add_upperSuperDominationNumber
    have hsum := Finset.card_add_card_compl D
    omega

/-- Sufficient direction of equality criterion (b): if `G` admits a $\Gamma_{\mathrm{sp}}$-set
`D` such that both `D` and `Dᶜ` dominate `G`, then $\gamma(G) + \Gamma_{\mathrm{sp}}(G) = |V|$. -/
theorem dominationNumber_add_upperSuperDominationNumber_eq_card_of_isDominatingSet_compl
    [Fintype V] {G : SimpleGraph V}
    (hD : ∃ D : Finset V,
      IsMinimalSuperDominatingSet G (D : Set V) ∧ D.card = upperSuperDominationNumber G ∧
        G.IsDominatingSet (D : Set V) ∧ G.IsDominatingSet (D : Set V)ᶜ) :
    G.dominationNumber + upperSuperDominationNumber G = Fintype.card V :=
  dominationNumber_add_upperSuperDominationNumber_eq_card_iff.mpr hD

/-- A finite graph with a universal vertex has domination number `1`. -/
theorem dominationNumber_eq_one_of_universal [Fintype V] {G : SimpleGraph V} {u : V}
    (hu : ∀ v : V, v = u ∨ G.Adj u v) : G.dominationNumber = 1 := by
  let _ : Nonempty V := ⟨u⟩
  refine le_antisymm ?_ G.one_le_dominationNumber_of_nonempty
  refine (G.dominationNumber_le_of_isDominatingSet (S := {u})
    (isDominatingSet_iff.mpr fun v ↦ ?_)).trans_eq (Finset.card_singleton u)
  rcases hu v with rfl | huv
  · exact Or.inl (by simp)
  · exact Or.inr ⟨u, by simp, huv.symm⟩

/-- A finite graph on at least two vertices with a universal vertex satisfies
$\Gamma_{\mathrm{sp}}(G) = |V| - 1$. -/
theorem upperSuperDominationNumber_eq_card_sub_one_of_universal [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {u : V} (hu : ∀ v : V, v = u ∨ G.Adj u v) :
    upperSuperDominationNumber G = Fintype.card V - 1 := by
  obtain ⟨v, hvu⟩ := exists_ne u
  have huv : G.Adj u v := (hu v).resolve_left hvu
  have hOI : IsOpenIrredundantSet G (({u} : Finset V) : Set V) := by
    rw [isOpenIrredundantSet_iff]
    intro x hx
    have hxu : x = u := by simpa using hx
    subst hxu
    exact ⟨v, by simpa using hvu, huv, fun w hw _ ↦ by simpa using hw⟩
  have hdom : G.IsDominatingSet (({u} : Finset V) : Set V) :=
    isDominatingSet_iff.mpr fun x ↦ (hu x).elim
      (fun hxu ↦ Or.inl (by simp [hxu])) fun hux ↦ Or.inr ⟨u, by simp, hux.symm⟩
  have hmax : IsMaximalOpenIrredundantSet G (({u} : Finset V) : Set V) :=
    isMaximalOpenIrredundantSet_of_isDominatingSet_of_isOpenIrredundantSet hdom hOI
  have hoir_le := (openIrredundanceNumber_le_of_isMaximalOpenIrredundantSet hmax).trans_eq
    (Finset.card_singleton u)
  have hoir_ge : 1 ≤ openIrredundanceNumber G := by
    obtain ⟨S, hSmax, hScard⟩ := exists_isMaximalOpenIrredundantSet_card_eq_openIrredundanceNumber G
    by_contra hlt
    have h0 : S.card = 0 := by omega
    rw [Finset.card_eq_zero.mp h0, Finset.coe_empty] at hSmax
    exact Set.singleton_ne_empty u (hSmax.2 {u} (by simpa using hOI) (Set.empty_subset _))
  have hsum := G.upperSuperDominationNumber_add_openIrredundanceNumber
  omega

/-- Equality criterion (c): a finite graph on at least two vertices with a universal vertex
satisfies $\gamma(G) + \Gamma_{\mathrm{sp}}(G) = |V|$. -/
theorem dominationNumber_add_upperSuperDominationNumber_eq_card_of_universal [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} {u : V} (hu : ∀ v : V, v = u ∨ G.Adj u v) :
    G.dominationNumber + upperSuperDominationNumber G = Fintype.card V := by
  rw [dominationNumber_eq_one_of_universal hu,
    upperSuperDominationNumber_eq_card_sub_one_of_universal hu]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

end GallaiBounds

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- Strict inequalities on the bull graph ($|V| = 5$): connected and isolate-free with
$\gamma = 2$, $\Psi = 3$, $\mathrm{oir} = 1$, $\Gamma_{\mathrm{sp}} = 4$, giving
$\gamma + \Gamma_{\mathrm{sp}} = 6 > 5$, $\Gamma_{\mathrm{sp}} = 4 > 3 = \Psi$, and
$\mathrm{oir} = 1 < 2 = \gamma$. -/
theorem bullGraph_strict_inequalities :
    let bull : SimpleGraph (Fin 5) :=
      { Adj := fun i j ↦
          (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
          (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
          (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2)
        symm := ⟨by
          rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
        loopless := ⟨by
          rintro i (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
            ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp at h⟩ }
    bull.Connected ∧ bull.IsIsolateFree ∧
      bull.dominationNumber = 2 ∧ enclavelessNumber bull = 3 ∧
      openIrredundanceNumber bull = 1 ∧ upperSuperDominationNumber bull = 4 ∧
      Fintype.card (Fin 5) < bull.dominationNumber + upperSuperDominationNumber bull ∧
      enclavelessNumber bull < upperSuperDominationNumber bull ∧
      openIrredundanceNumber bull < bull.dominationNumber := by
  intro bull
  have hreach : ∀ v : Fin 5, bull.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp [bull])
    · exact Adj.reachable (by simp [bull])
    · exact (Adj.reachable (by simp [bull] : bull.Adj 0 1)).trans
        (Adj.reachable (by simp [bull] : bull.Adj 1 3))
    · exact (Adj.reachable (by simp [bull] : bull.Adj 0 2)).trans
        (Adj.reachable (by simp [bull] : bull.Adj 2 4))
  have hconn : bull.Connected := ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hiso : bull.IsIsolateFree := fun v ↦ by
    fin_cases v
    · exact ⟨1, by simp [bull]⟩
    · exact ⟨0, by simp [bull]⟩
    · exact ⟨0, by simp [bull]⟩
    · exact ⟨1, by simp [bull]⟩
    · exact ⟨2, by simp [bull]⟩
  have hdom12 : bull.IsDominatingSet (({1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
    rw [isDominatingSet_iff]
    intro v
    fin_cases v
    · exact Or.inr ⟨1, by simp, by simp [bull]⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨1, by simp, by simp [bull]⟩
    · exact Or.inr ⟨2, by simp, by simp [bull]⟩
  have hdom : bull.dominationNumber = 2 := by
    refine le_antisymm
      ((bull.dominationNumber_le_of_isDominatingSet hdom12).trans_eq (by decide)) ?_
    obtain ⟨S, hSdom, hScard⟩ := bull.exists_isDominatingSet_card_eq_dominationNumber
    have hpos : 1 ≤ S.card := hScard ▸ bull.one_le_dominationNumber_of_nonempty
    by_contra hlt
    have h1 : S.card = 1 := by omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [isDominatingSet_iff] at hSdom
    fin_cases a
    · obtain ⟨v, hv, hadj⟩ := (hSdom 3).resolve_left (by simp)
      have hv0 : v = 0 := by simpa using hv
      simp [hv0, bull] at hadj
    · obtain ⟨v, hv, hadj⟩ := (hSdom 4).resolve_left (by simp)
      have hv1 : v = 1 := by simpa using hv
      simp [hv1, bull] at hadj
    · obtain ⟨v, hv, hadj⟩ := (hSdom 3).resolve_left (by simp)
      have hv2 : v = 2 := by simpa using hv
      simp [hv2, bull] at hadj
    · obtain ⟨v, hv, hadj⟩ := (hSdom 0).resolve_left (by simp)
      have hv3 : v = 3 := by simpa using hv
      simp [hv3, bull] at hadj
    · obtain ⟨v, hv, hadj⟩ := (hSdom 0).resolve_left (by simp)
      have hv4 : v = 4 := by simpa using hv
      simp [hv4, bull] at hadj
  have hΨ : enclavelessNumber bull = 3 := by
    have hsum := enclavelessNumber_add_dominationNumber bull
    simp only [Fintype.card_fin] at hsum; omega
  have hOI0 : IsOpenIrredundantSet bull (({0} : Finset (Fin 5)) : Set (Fin 5)) := by
    rw [isOpenIrredundantSet_iff]
    intro x hx
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    exact ⟨1, by simp, by simp [bull], fun w hw _ ↦ by simpa using hw⟩
  have hmax0 : IsMaximalOpenIrredundantSet bull (({0} : Finset (Fin 5)) : Set (Fin 5)) := by
    rw [isMaximalOpenIrredundantSet_iff_not_insert]
    refine ⟨hOI0, fun x hx hins ↦ ?_⟩
    rw [isOpenIrredundantSet_iff] at hins
    fin_cases x
    · exact hx (by simp)
    · obtain ⟨v, hv, huv, huniq⟩ := hins 0 (by simp)
      fin_cases v <;> simp [bull] at hv huv
      exact absurd (huniq 1 (by simp) (by simp [bull])) (by decide)
    · obtain ⟨v, hv, huv, huniq⟩ := hins 0 (by simp)
      fin_cases v <;> simp [bull] at hv huv
      exact absurd (huniq 2 (by simp) (by simp [bull])) (by decide)
    · obtain ⟨v, hv, huv, huniq⟩ := hins 3 (by simp)
      fin_cases v <;> simp [bull] at hv huv
      exact absurd (huniq 0 (by simp) (by simp [bull])) (by decide)
    · obtain ⟨v, hv, huv, huniq⟩ := hins 4 (by simp)
      fin_cases v <;> simp [bull] at hv huv
      exact absurd (huniq 0 (by simp) (by simp [bull])) (by decide)
  have hoir : openIrredundanceNumber bull = 1 := by
    refine le_antisymm
      ((openIrredundanceNumber_le_of_isMaximalOpenIrredundantSet hmax0).trans_eq
        (Finset.card_singleton 0)) ?_
    obtain ⟨S, hSmax, hScard⟩ :=
      exists_isMaximalOpenIrredundantSet_card_eq_openIrredundanceNumber bull
    by_contra hlt
    have h0 : S.card = 0 := by omega
    rw [Finset.card_eq_zero.mp h0, Finset.coe_empty] at hSmax
    exact Set.singleton_ne_empty 0 (hSmax.2 {0} (by simpa using hOI0) (Set.empty_subset _))
  have hΓsp : upperSuperDominationNumber bull = 4 := by
    have hsum := bull.upperSuperDominationNumber_add_openIrredundanceNumber
    simp only [Fintype.card_fin] at hsum; omega
  refine ⟨hconn, hiso, hdom, hΨ, hoir, hΓsp, ?_, ?_, ?_⟩ <;> simp [hdom, hΨ, hoir, hΓsp]

/-- Separation of equality criteria on $P_6$ (`Fin 6`): $\gamma(P_6) = 2$,
$\Gamma_{\mathrm{sp}}(P_6) = 4$, and $D = \{0, 2, 3, 5\}$ is a $\Gamma_{\mathrm{sp}}$-set such
that both $D$ and $D^c$ dominate $P_6$, yet $D$ is not minimal dominating (as $\{0, 3, 5\}$
already dominates). -/
theorem pathSix_equality_criteria_separation :
    let P6 : SimpleGraph (Fin 6) :=
      { Adj := fun i j ↦ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun i h ↦ by omega⟩ }
    let D : Finset (Fin 6) := {0, 2, 3, 5}
    P6.dominationNumber = 2 ∧ upperSuperDominationNumber P6 = 4 ∧
      IsMinimalSuperDominatingSet P6 (D : Set (Fin 6)) ∧
      D.card = upperSuperDominationNumber P6 ∧
      P6.IsDominatingSet (D : Set (Fin 6)) ∧
      P6.IsDominatingSet (Dᶜ : Finset (Fin 6)) ∧
      ¬ IsMinimalDominatingSet P6 (D : Set (Fin 6)) := by
  intro P6 D
  have hDc_eq : (Dᶜ : Finset (Fin 6)) = {1, 4} := by decide
  have hDc_dom : P6.IsDominatingSet ((Dᶜ : Finset (Fin 6)) : Set (Fin 6)) := by
    rw [hDc_eq, isDominatingSet_iff]
    intro v
    fin_cases v
    · exact Or.inr ⟨1, by simp, by simp [P6]⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨1, by simp, by simp [P6]⟩
    · exact Or.inr ⟨4, by simp, by simp [P6]⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨4, by simp, by simp [P6]⟩
  have hDc_OI : IsOpenIrredundantSet P6 ((Dᶜ : Finset (Fin 6)) : Set (Fin 6)) := by
    rw [hDc_eq, isOpenIrredundantSet_iff]
    intro u hu
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact ⟨0, by simp, by simp [P6], fun w hw _ ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl <;> simp_all [P6]⟩
    · exact ⟨5, by simp, by simp [P6], fun w hw _ ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl <;> simp_all [P6]⟩
  have hD_min : IsMinimalSuperDominatingSet P6 (D : Set (Fin 6)) := by
    have hcomp : ((Dᶜ : Finset (Fin 6)) : Set (Fin 6))ᶜ = (D : Set (Fin 6)) := by
      rw [Finset.coe_compl, compl_compl]
    rw [← hcomp]
    exact isMinimalSuperDominatingSet_compl_of_isDominatingSet_of_isOpenIrredundantSet
      hDc_dom hDc_OI
  have hdom : P6.dominationNumber = 2 := by
    refine le_antisymm
      ((P6.dominationNumber_le_of_isDominatingSet hDc_dom).trans_eq (by rw [hDc_eq]; decide)) ?_
    obtain ⟨S, hSdom, hScard⟩ := P6.exists_isDominatingSet_card_eq_dominationNumber
    have hpos : 1 ≤ S.card := hScard ▸ P6.one_le_dominationNumber_of_nonempty
    by_contra hlt
    have h1 : S.card = 1 := by omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [isDominatingSet_iff] at hSdom
    fin_cases a
    · obtain ⟨v, hv, hadj⟩ := (hSdom 5).resolve_left (by simp)
      have hva : v = 0 := by simpa using hv
      simp [hva, P6] at hadj
    · obtain ⟨v, hv, hadj⟩ := (hSdom 5).resolve_left (by simp)
      have hva : v = 1 := by simpa using hv
      simp [hva, P6] at hadj
    · obtain ⟨v, hv, hadj⟩ := (hSdom 5).resolve_left (by simp)
      have hva : v = 2 := by simpa using hv
      simp [hva, P6] at hadj
    · obtain ⟨v, hv, hadj⟩ := (hSdom 0).resolve_left (by simp)
      have hva : v = 3 := by simpa using hv
      simp [hva, P6] at hadj
    · obtain ⟨v, hv, hadj⟩ := (hSdom 0).resolve_left (by simp)
      have hva : v = 4 := by simpa using hv
      simp [hva, P6] at hadj
    · obtain ⟨v, hv, hadj⟩ := (hSdom 0).resolve_left (by simp)
      have hva : v = 5 := by simpa using hv
      simp [hva, P6] at hadj
  have hD_card : D.card = 4 := by decide
  have hoir : 2 ≤ openIrredundanceNumber P6 := by
    obtain ⟨S, hSmax, hScard⟩ :=
      exists_isMaximalOpenIrredundantSet_card_eq_openIrredundanceNumber P6
    rw [← hScard]
    by_contra hlt
    have hle1 : S.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty] at hSmax
      have h0_oi : IsOpenIrredundantSet P6 ({0} : Set (Fin 6)) := by
        rw [isOpenIrredundantSet_iff]
        intro u hu
        subst hu
        exact ⟨1, by simp, by simp [P6], fun w hw _ ↦ by simpa using hw⟩
      exact Set.singleton_ne_empty 0 (hSmax.2 {0} h0_oi (Set.empty_subset _))
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      subst ha
      have not_ext : ∀ b : Fin 6, b ≠ a →
          ¬ IsOpenIrredundantSet P6 (({a, b} : Finset (Fin 6)) : Set (Fin 6)) := fun b hba hOI ↦ by
        have h := (isMaximalOpenIrredundantSet_iff_not_insert P6 {a}).mp
          (by simpa using hSmax) |>.2 b (by simpa using hba)
        rw [Finset.coe_insert, Finset.coe_singleton, Set.pair_comm] at hOI
        exact h hOI
      let _ : DecidableRel P6.Adj := fun i j ↦
        inferInstanceAs (Decidable ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val)))
      fin_cases a
      · exact not_ext 4 (by decide) (by decide)
      · exact not_ext 4 (by decide) (by decide)
      · exact not_ext 5 (by decide) (by decide)
      · exact not_ext 0 (by decide) (by decide)
      · exact not_ext 1 (by decide) (by decide)
      · exact not_ext 1 (by decide) (by decide)
  have hΓsp : upperSuperDominationNumber P6 = 4 := by
    refine le_antisymm ?_ (hD_card ▸ card_le_upperSuperDominationNumber hD_min)
    have hsum := P6.upperSuperDominationNumber_add_openIrredundanceNumber
    simp only [Fintype.card_fin] at hsum; omega
  have hnotmin : ¬ IsMinimalDominatingSet P6 (D : Set (Fin 6)) := by
    rw [isMinimalDominatingSet_iff_not_sdiff]
    intro h
    refine h.2 2 (by simp [D]) (isDominatingSet_iff.mpr fun v ↦ ?_)
    fin_cases v
    · exact Or.inl (by simp [D])
    · exact Or.inr ⟨0, by simp [D], by simp [P6]⟩
    · exact Or.inr ⟨3, by simp [D], by simp [P6]⟩
    · exact Or.inl (by simp [D])
    · exact Or.inr ⟨3, by simp [D], by simp [P6]⟩
    · exact Or.inl (by simp [D])
  exact ⟨hdom, hΓsp, hD_min, hD_card.trans hΓsp.symm, hD_min.1.isDominatingSet, hDc_dom, hnotmin⟩

/-- Boundary behavior on $K_1$: the single-vertex graph has a universal vertex `0`, with
$\gamma(K_1) = 1$, $\Gamma_{\mathrm{sp}}(K_1) = 1$, and $\gamma(K_1) + \Gamma_{\mathrm{sp}}(K_1) =
2 > 1 = |V(K_1)|$. -/
theorem k1_universal_boundary_witness :
    let K1 : SimpleGraph (Fin 1) := ⊥
    (∀ v : Fin 1, v = 0 ∨ K1.Adj 0 v) ∧
      K1.dominationNumber = 1 ∧ upperSuperDominationNumber K1 = 1 ∧
      Fintype.card (Fin 1) < K1.dominationNumber + upperSuperDominationNumber K1 := by
  intro K1
  have huniv : ∀ v : Fin 1, v = 0 ∨ K1.Adj 0 v := fun v ↦ Or.inl (Fin.eq_zero v)
  have hdom : K1.dominationNumber = 1 := dominationNumber_eq_one_of_universal huniv
  have hΓsp : upperSuperDominationNumber K1 = 1 := by simp [K1]
  exact ⟨huniv, hdom, hΓsp, by simp [hdom, hΓsp]⟩

end Witnesses

end SimpleGraph
