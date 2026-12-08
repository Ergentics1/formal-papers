module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.MConnectivity

/-!
# Preservation Operations for Planar $\mathcal{R}_2$-Connectivity (`IsMConnected`)

This module establishes the fundamental preservation operations for spanning
$\mathcal{R}_2$-connected graphs (`SimpleGraph.IsMConnected`):

1. Spanning supergraphs (`IsMConnected.of_le`, `IsMConnected.addEdge`),
2. Unions overlapping on $\ge 2$ vertices (`isRigidityConnected_sup_of_card_inter_ge_two`),
3. Cleavage across $2$-separators (`IsMConnected.cleave_twoSep`),
4. $2$-sums along $2$-separators (`isMConnected_of_twoSum`),
5. Rank invariance under induced subgraphs (`rk_induce_eq_rk_image`, `rk_eq_rk_induce_preimage`).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

section MConnPreservation

variable {V : Type*} [Fintype V]

/-- Adding edges to a spanning `IsMConnected` graph preserves `IsMConnected`. -/
theorem IsMConnected.of_le {H G : SimpleGraph V} (hHG : H ≤ G) (hH : H.IsMConnected) :
    G.IsMConnected := by
  classical
  have h4 := hH.four_le_card
  have hno : ∀ v : V, ∃ u : V, G.Adj v u := fun v ↦ by
    obtain ⟨u, huv⟩ := hH.2 v; exact ⟨u, hHG huv⟩
  rw [isMConnected_iff_rk_add_ge h4 hno]
  intro X hXG hXne hCne
  have hHE : H.edgeSet ⊆ G.edgeSet := fun e he ↦ edgeSet_mono hHG he
  have hrk_eq : ∀ S : Set (Sym2 V), S ⊆ H.edgeSet →
      (H.rigidityMatroid 2).rk S = (G.rigidityMatroid 2).rk S := fun S hSH ↦ by
    rw [← rigidityMatroid_restrict_of_le hHG 2, Matroid.restrict_rk_eq _ hSH]
  by_cases hXH : (X ∩ H.edgeSet).Nonempty
  · by_cases hCH : ((G.edgeSet \ X) ∩ H.edgeSet).Nonempty
    · have h1 := (isMConnected_iff_rk_add_ge h4 hH.2).mp hH (X ∩ H.edgeSet)
        Set.inter_subset_right hXH
        (by
          convert hCH using 1
          ext e; simp only [Set.mem_sdiff, Set.mem_inter_iff]
          exact ⟨fun ⟨heH, hnot⟩ ↦ ⟨⟨hHE heH, fun heX ↦ hnot ⟨heX, heH⟩⟩, heH⟩,
            fun ⟨⟨_, hnot⟩, heH⟩ ↦ ⟨heH, fun ⟨heX, _⟩ ↦ hnot heX⟩⟩)
      have hdiff : H.edgeSet \ (X ∩ H.edgeSet) = (G.edgeSet \ X) ∩ H.edgeSet := by
        ext e; simp only [Set.mem_sdiff, Set.mem_inter_iff]
        exact ⟨fun ⟨heH, hnot⟩ ↦ ⟨⟨hHE heH, fun heX ↦ hnot ⟨heX, heH⟩⟩, heH⟩,
          fun ⟨⟨_, hnot⟩, heH⟩ ↦ ⟨heH, fun ⟨heX, _⟩ ↦ hnot heX⟩⟩
      rw [hdiff, hrk_eq _ Set.inter_subset_right, hrk_eq _ Set.inter_subset_right] at h1
      have hm1 := (G.rigidityMatroid 2).rk_mono (Set.inter_subset_left (s := X) (t := H.edgeSet))
      have hm2 := (G.rigidityMatroid 2).rk_mono
        (Set.inter_subset_left (s := G.edgeSet \ X) (t := H.edgeSet))
      omega
    · have hsub : H.edgeSet ⊆ X := by
        intro e heH
        by_contra hnotX
        exact hCH ⟨e, ⟨hHE heH, hnotX⟩, heH⟩
      have hrkX : 2 * Fintype.card V - 3 ≤ (G.rigidityMatroid 2).rk X := by
        have := (G.rigidityMatroid 2).rk_mono hsub
        rw [← hrk_eq H.edgeSet Set.Subset.rfl, ← H.rigidityMatroid_ground 2,
          Matroid.rk_ground, ← rigidityRank_def, hH.rigidityRank_eq] at this
        exact this
      obtain ⟨e, heC⟩ := hCne
      have hrkC : 1 ≤ (G.rigidityMatroid 2).rk (G.edgeSet \ X) := by
        have hle := card_le_rk_of_lamanSparse (G := G) Set.sdiff_subset (I := {e})
          (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr heC)
          (isLamanSparse_fromEdgeSet_of_card_le_three (G := G)
            (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr heC.1) (by simp))
        simpa using hle
      omega
  · have hsub : H.edgeSet ⊆ G.edgeSet \ X := by
      intro e heH
      refine ⟨hHE heH, fun heX ↦ hXH ⟨e, heX, heH⟩⟩
    have hrkC : 2 * Fintype.card V - 3 ≤ (G.rigidityMatroid 2).rk (G.edgeSet \ X) := by
      have := (G.rigidityMatroid 2).rk_mono hsub
      rw [← hrk_eq H.edgeSet Set.Subset.rfl, ← H.rigidityMatroid_ground 2,
        Matroid.rk_ground, ← rigidityRank_def, hH.rigidityRank_eq] at this
      exact this
    obtain ⟨e, heX⟩ := hXne
    have hrkX : 1 ≤ (G.rigidityMatroid 2).rk X := by
      have hle := card_le_rk_of_lamanSparse (G := G) hXG (I := {e})
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr heX)
        (isLamanSparse_fromEdgeSet_of_card_le_three (G := G)
          (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr (hXG heX)) (by simp))
      simpa using hle
    omega

/-- Adding a single edge to an `IsMConnected` graph preserves `IsMConnected`. -/
theorem IsMConnected.addEdge {G : SimpleGraph V} (hG : G.IsMConnected) (u v : V) :
    (G.addEdge u v).IsMConnected :=
  hG.of_le fun _ _ hadj ↦ (G.addEdge_adj u v _ _).mpr (Or.inl hadj)

end MConnPreservation

section InducedRank

variable {V : Type*} [Finite V]

/-- For any vertex subset `W` and edge set `S ⊆ (G.induce W).edgeSet`, the rank of `S` in
`(G.induce W).rigidityMatroid 2` equals the rank of `Sym2.map Subtype.val '' S` in
`G.rigidityMatroid 2`. -/
theorem rk_induce_eq_rk_image {G : SimpleGraph V} {W : Set V}
    {S : Set (Sym2 ↥W)} (hS : S ⊆ (G.induce W).edgeSet) :
    ((G.induce W).rigidityMatroid 2).rk S =
      (G.rigidityMatroid 2).rk (Sym2.map Subtype.val '' S) := by
  classical
  let HW := G.induce W
  let f : Sym2 ↥W → Sym2 V := Sym2.map Subtype.val
  have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  have hfS_sub : f '' S ⊆ G.edgeSet := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.inductionOn with
    | _ x y => exact G.mem_edgeSet.mpr (hS he)
  have hle1 : (HW.rigidityMatroid 2).rk S ≤ (G.rigidityMatroid 2).rk (f '' S) := by
    have hemp : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 ↥W)) : Set (Sym2 ↥W))).IsLamanSparse :=
      isLamanSparse_fromEdgeSet_of_card_le_three (G := HW) (by simp) (by simp)
    obtain ⟨I, _, hIS, hIsp, hIcard⟩ :=
      exists_lamanSparse_basis_superset (G := HW) hS (J := ∅) (by simp) hemp
    have hIf_sub : ((I.image f : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ f '' S := by
      rw [Finset.coe_image]; exact Set.image_mono hIS
    have hIf_sp :
        (SimpleGraph.fromEdgeSet ((I.image f : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse := by
      rw [isLamanSparse_fromEdgeSet_iff (G := G) (hIf_sub.trans hfS_sub)]
      intro U hU
      let UW : Finset ↥W := I.biUnion fun e ↦ e.toFinset.filter fun x ↦ x.1 ∈ U
      have hUW_le : UW.card ≤ U.card := by
        rw [← Finset.card_image_of_injective UW Subtype.val_injective]
        refine Finset.card_le_card fun v hv ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_filter.mp hx').2
      have hsub_f : ((I.image f).filter fun e ↦ e.toFinset ⊆ U) ⊆
          (I.filter fun e ↦ e.toFinset ⊆ UW).image f := by
        intro e' he'
        obtain ⟨he'I, he'U⟩ := Finset.mem_filter.mp he'
        obtain ⟨e, heI, rfl⟩ := Finset.mem_image.mp he'I
        refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heI, fun x hx ↦ ?_⟩, rfl⟩
        have hxU : x.1 ∈ U := he'U (Sym2.mem_toFinset.mpr
          (Sym2.mem_map.mpr ⟨x, Sym2.mem_toFinset.mp hx, rfl⟩))
        exact Finset.mem_biUnion.mpr ⟨e, heI, Finset.mem_filter.mpr ⟨hx, hxU⟩⟩
      by_cases hUW2 : 2 ≤ UW.card
      · have h1 := Finset.card_le_card hsub_f
        have h2 := Finset.card_image_le (f := f) (s := I.filter fun e ↦ e.toFinset ⊆ UW)
        have h3 := (isLamanSparse_fromEdgeSet_iff (G := HW) (hIS.trans hS)).mp hIsp UW hUW2
        omega
      · have hemp_f : ((I.image f).filter fun e ↦ e.toFinset ⊆ U) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e' he'
          obtain ⟨e, heF, _⟩ := Finset.mem_image.mp (hsub_f he')
          obtain ⟨heI, heUW⟩ := Finset.mem_filter.mp heF
          have hnd := HW.not_isDiag_of_mem_edgeSet (hS (hIS heI))
          induction e using Sym2.inductionOn with
          | _ a b =>
            have hab : a ≠ b := by simpa using hnd
            have ha : a ∈ UW := heUW (Sym2.mem_toFinset.mpr (by simp))
            have hb : b ∈ UW := heUW (Sym2.mem_toFinset.mpr (by simp))
            have h2 : ({a, b} : Finset ↥W) ⊆ UW := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hle := Finset.card_le_card h2
            rw [Finset.card_pair hab] at hle
            omega
        rw [hemp_f, Finset.card_empty]
        omega
    have hcard_f : (I.image f).card = I.card := Finset.card_image_of_injective I hf_inj
    have hle := card_le_rk_of_lamanSparse (G := G) hfS_sub hIf_sub hIf_sp
    omega
  have hle2 : (G.rigidityMatroid 2).rk (f '' S) ≤ (HW.rigidityMatroid 2).rk S := by
    have hemp : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
      isLamanSparse_fromEdgeSet_of_card_le_three (G := G) (by simp) (by simp)
    obtain ⟨J, _, hJS, hJsp, hJcard⟩ :=
      exists_lamanSparse_basis_superset (G := G) hfS_sub (J := ∅) (by simp) hemp
    let I : Finset (Sym2 ↥W) := (Set.toFinite (f ⁻¹' (J : Set (Sym2 V)))).toFinset
    have hIf_eq : I.image f = J := by
      ext e'
      simp only [I, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe]
      exact ⟨fun ⟨_, he, heq⟩ ↦ heq ▸ he, fun heJ ↦ by
        obtain ⟨e, _, rfl⟩ := hJS heJ; exact ⟨e, heJ, rfl⟩⟩
    have hIS : (I : Set (Sym2 ↥W)) ⊆ S := by
      intro e he
      have heJ : f e ∈ J := by simpa [I] using he
      obtain ⟨e₀, he₀, heq⟩ := hJS heJ
      rw [← hf_inj heq]
      exact he₀
    have hIsp : (SimpleGraph.fromEdgeSet (I : Set (Sym2 ↥W))).IsLamanSparse := by
      rw [isLamanSparse_fromEdgeSet_iff (G := HW) (hIS.trans hS)]
      intro U hU
      let U' : Finset V := U.image Subtype.val
      have hU'_card : U'.card = U.card := Finset.card_image_of_injective U Subtype.val_injective
      have hsub_j : (I.filter fun e ↦ e.toFinset ⊆ U).image f ⊆
          J.filter fun e ↦ e.toFinset ⊆ U' := by
        intro e' he'
        obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp he'
        obtain ⟨heI, heU⟩ := Finset.mem_filter.mp heF
        refine Finset.mem_filter.mpr ⟨hIf_eq ▸ Finset.mem_image_of_mem f heI, fun v hv ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hv)
        exact Finset.mem_image_of_mem Subtype.val (heU (Sym2.mem_toFinset.mpr hx))
      have h1 := Finset.card_le_card hsub_j
      rw [Finset.card_image_of_injective _ hf_inj] at h1
      have h2 := (isLamanSparse_fromEdgeSet_iff (G := G) (hJS.trans hfS_sub)).mp hJsp U' (by omega)
      omega
    have hIcard : I.card = J.card := by rw [← hIf_eq, Finset.card_image_of_injective I hf_inj]
    have hle := card_le_rk_of_lamanSparse (G := HW) hS hIS hIsp
    omega
  dsimp only [HW, f] at hle1 hle2
  omega

/-- For any vertex subset `W` and edge set `T ⊆ G.edgeSet` whose endpoints all lie in `W`,
the rank of `T` in `G.rigidityMatroid 2` equals the rank of `Sym2.map Subtype.val ⁻¹' T` in
`(G.induce W).rigidityMatroid 2`. -/
theorem rk_eq_rk_induce_preimage {G : SimpleGraph V} {W : Set V}
    {T : Set (Sym2 V)} (hTG : T ⊆ G.edgeSet) (hTW : ∀ e ∈ T, ∀ u ∈ e, u ∈ W) :
    (G.rigidityMatroid 2).rk T =
      ((G.induce W).rigidityMatroid 2).rk (Sym2.map Subtype.val ⁻¹' T) := by
  have hsub : Sym2.map (Subtype.val : ↥W → V) ⁻¹' T ⊆ (G.induce W).edgeSet := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b => exact G.mem_edgeSet.mp (hTG he)
  have him : Sym2.map (Subtype.val : ↥W → V) '' (Sym2.map Subtype.val ⁻¹' T) = T := by
    refine Set.Subset.antisymm (Set.image_preimage_subset _ _) fun e he ↦ ?_
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ha : a ∈ W := hTW _ he a (by simp)
      have hb : b ∈ W := hTW _ he b (by simp)
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by simpa using he, rfl⟩
  rw [rk_induce_eq_rk_image hsub, him]

end InducedRank

section MConnPreservation

variable {V : Type*} [Fintype V]

/-- **Union Lemma**: if `H₁` and `H₂` are $\mathcal{R}_2$-connected graphs on `V` whose
non-isolated vertex sets share at least `2` vertices, then `H₁ ⊔ H₂` is
$\mathcal{R}_2$-connected. -/
theorem isRigidityConnected_sup_of_card_inter_ge_two [DecidableEq V] {H₁ H₂ : SimpleGraph V}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h₁ : H₁.IsRigidityConnected 2) (h₂ : H₂.IsRigidityConnected 2)
    (hinter : 2 ≤ (edgeVertices H₁.edgeFinset ∩ edgeVertices H₂.edgeFinset).card) :
    (H₁ ⊔ H₂).IsRigidityConnected 2 := by
  classical
  let G := H₁ ⊔ H₂
  have h1le : H₁ ≤ G := le_sup_left
  have h2le : H₂ ≤ G := le_sup_right
  have hE_union : G.edgeSet = H₁.edgeSet ∪ H₂.edgeSet := edgeSet_sup H₁ H₂
  have hE2 : 2 ≤ Nat.card G.edgeSet := by
    have hle : H₁.edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card fun e he ↦ mem_edgeFinset.mpr (edgeSet_mono h1le (mem_edgeFinset.mp he))
    have h1 := h₁.1
    rw [Nat.card_eq_fintype_card, card_edgeSet] at h1 ⊢
    omega
  refine ⟨hE2, ?_⟩
  -- Every pair in H₁ is CircuitRel in G, and every pair in H₂ is CircuitRel in G
  have hrel1 : ∀ e ∈ H₁.edgeSet, ∀ f ∈ H₁.edgeSet, (G.rigidityMatroid 2).CircuitRel e f := by
    intro e he f hf
    have h := (Matroid.connected_iff_forall_circuitRel.mp h₁.2) e
      (by rwa [H₁.rigidityMatroid_ground 2]) f (by rwa [H₁.rigidityMatroid_ground 2])
    by_cases hef : e = f
    · exact hef ▸ Matroid.circuitRel_refl
        (by rw [G.rigidityMatroid_ground 2]; exact edgeSet_mono h1le he)
    · obtain ⟨C, hC, heC, hfC⟩ := (Matroid.circuitRel_iff_of_ne hef).mp h
      rw [← rigidityMatroid_restrict_of_le h1le 2,
        Matroid.restrict_isCircuit_iff (hR := edgeSet_mono h1le)] at hC
      exact hC.1.circuitRel heC hfC
  have hrel2 : ∀ e ∈ H₂.edgeSet, ∀ f ∈ H₂.edgeSet, (G.rigidityMatroid 2).CircuitRel e f := by
    intro e he f hf
    have h := (Matroid.connected_iff_forall_circuitRel.mp h₂.2) e
      (by rwa [H₂.rigidityMatroid_ground 2]) f (by rwa [H₂.rigidityMatroid_ground 2])
    by_cases hef : e = f
    · exact hef ▸ Matroid.circuitRel_refl
        (by rw [G.rigidityMatroid_ground 2]; exact edgeSet_mono h2le he)
    · obtain ⟨C, hC, heC, hfC⟩ := (Matroid.circuitRel_iff_of_ne hef).mp h
      rw [← rigidityMatroid_restrict_of_le h2le 2,
        Matroid.restrict_isCircuit_iff (hR := edgeSet_mono h2le)] at hC
      exact hC.1.circuitRel heC hfC
  -- Show there is at least one cross-CircuitRel edge pair between H₁ and H₂
  have hcross : ∃ e₁ ∈ H₁.edgeSet, ∃ e₂ ∈ H₂.edgeSet, (G.rigidityMatroid 2).CircuitRel e₁ e₂ := by
    by_cases hsh : (H₁.edgeSet ∩ H₂.edgeSet).Nonempty
    · obtain ⟨e, he1, he2⟩ := hsh
      exact ⟨e, he1, e, he2,
        Matroid.circuitRel_refl (by rw [G.rigidityMatroid_ground 2]; exact edgeSet_mono h1le he1)⟩
    · have hdisj : Disjoint H₁.edgeSet H₂.edgeSet := Set.disjoint_iff_inter_eq_empty.mpr
        (Set.not_nonempty_iff_eq_empty.mp hsh)
      by_contra hno
      push Not at hno
      -- Then H₁.edgeSet is a separator of G.rigidityMatroid 2
      have hsep : (G.rigidityMatroid 2).IsSeparator H₁.edgeSet := by
        rw [Matroid.isSeparator_iff_circuitRel_closed]
        refine ⟨by rw [G.rigidityMatroid_ground 2]; exact edgeSet_mono h1le,
          fun e f he1 hrel ↦ ?_⟩
        have hfG : f ∈ G.edgeSet := by
          rw [← G.rigidityMatroid_ground 2]; exact hrel.mem_ground_right
        rw [hE_union] at hfG
        rcases hfG with hf1 | hf2
        · exact hf1
        · exact (hno e he1 f hf2 hrel).elim
      have hadd := (Matroid.isSeparator_iff_rk_add_rk_compl_eq_rank.mp hsep).2
      rw [G.rigidityMatroid_ground 2, hE_union,
        Set.union_sdiff_cancel_left (Set.disjoint_iff.mp hdisj)] at hadd
      have hsp1 := isRigidOn_edgeVertices_of_isRigidityConnected h₁
      have hsp2 := isRigidOn_edgeVertices_of_isRigidityConnected h₂
      have hsp1_4 := hsp1.1
      have hsp2_4 := hsp2.1
      have hrk1 : (G.rigidityMatroid 2).rk H₁.edgeSet =
          2 * (edgeVertices H₁.edgeFinset).card - 3 := by
        rw [← Matroid.restrict_rk_eq (G.rigidityMatroid 2) Set.Subset.rfl,
          rigidityMatroid_restrict_of_le h1le 2]
        have : H₁.edgeSet = (H₁.rigidityMatroid 2).E := (H₁.rigidityMatroid_ground 2).symm
        rw [this, Matroid.rk_ground, ← rigidityRank_def,
          ← rigidityRank_induce_eq_of_edgeSet_subset (G := H₁) (S := edgeVertices H₁.edgeFinset)
            (Finset.Subset.refl _), hsp1.2.2]
      have hrk2 : (G.rigidityMatroid 2).rk H₂.edgeSet =
          2 * (edgeVertices H₂.edgeFinset).card - 3 := by
        rw [← Matroid.restrict_rk_eq (G.rigidityMatroid 2) Set.Subset.rfl,
          rigidityMatroid_restrict_of_le h2le 2]
        have : H₂.edgeSet = (H₂.rigidityMatroid 2).E := (H₂.rigidityMatroid_ground 2).symm
        rw [this, Matroid.rk_ground, ← rigidityRank_def,
          ← rigidityRank_induce_eq_of_edgeSet_subset (G := H₂) (S := edgeVertices H₂.edgeFinset)
            (Finset.Subset.refl _), hsp2.2.2]
      let U := edgeVertices H₁.edgeFinset ∪ edgeVertices H₂.edgeFinset
      have hU2 : 2 ≤ U.card := by
        have := Finset.card_le_card (Finset.subset_union_left (s₁ := edgeVertices H₁.edgeFinset)
          (s₂ := edgeVertices H₂.edgeFinset))
        dsimp only [U]; omega
      have hrkG : (G.rigidityMatroid 2).rank ≤ 2 * U.card - 3 := by
        rw [← Matroid.rk_ground, G.rigidityMatroid_ground 2]
        refine rk_le_two_mul_card_sub_three Set.Subset.rfl hU2 fun e he u hu ↦ ?_
        rw [hE_union] at he
        rcases he with he1 | he2
        · exact Finset.mem_union_left _ (mem_edgeVertices.mpr ⟨e, mem_edgeFinset.mpr he1, hu⟩)
        · exact Finset.mem_union_right _ (mem_edgeVertices.mpr ⟨e, mem_edgeFinset.mpr he2, hu⟩)
      have hcu := Finset.card_union_add_card_inter
        (edgeVertices H₁.edgeFinset) (edgeVertices H₂.edgeFinset)
      dsimp only [U] at hrkG ⊢
      omega
  obtain ⟨e₁, he₁, e₂, he₂, hrel12⟩ := hcross
  refine Matroid.connected_of_forall_circuitRel fun e he f hf ↦ ?_
  rw [G.rigidityMatroid_ground 2, hE_union] at he hf
  rcases he with he1 | he2 <;> rcases hf with hf1 | hf2
  · exact hrel1 e he1 f hf1
  · exact (hrel1 e he1 e₁ he₁).trans (hrel12.trans (hrel2 e₂ he₂ f hf2))
  · exact (hrel2 e he2 e₂ he₂).trans (hrel12.symm.trans (hrel1 e₁ he₁ f hf1))
  · exact hrel2 e he2 f hf2

/-- **Cleavage Lemma** for `IsMConnected`: if `G` is `IsMConnected` and `(A, B, p, q)` is a
$2$-separator of `G`, then `(G + pq)[A]` and `(G + pq)[B]` are both `IsMConnected`. -/
theorem IsMConnected.cleave_twoSep [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsMConnected) {A B : Finset V} {p q : V} (hsep : IsTwoSep G A B p q) :
    ((G.addEdge p q).induce (A : Set V)).IsMConnected ∧
      ((G.addEdge p q).induce (B : Set V)).IsMConnected := by
  classical
  have hcleave_left : ∀ {A B : Finset V} {p q : V}, IsTwoSep G A B p q →
      ((G.addEdge p q).induce (A : Set V)).IsMConnected := by
    intro A B p q ⟨hAB_u, hAB_i, hpq, hA3, hB3, hno_cross⟩
    have hpA : p ∈ A := (Finset.mem_inter.mp (hAB_i.symm ▸ Finset.mem_insert_self p {q})).1
    have hqA : q ∈ A :=
      (Finset.mem_inter.mp (hAB_i.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
    have hpB : p ∈ B := (Finset.mem_inter.mp (hAB_i.symm ▸ Finset.mem_insert_self p {q})).2
    have hqB : q ∈ B :=
      (Finset.mem_inter.mp (hAB_i.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
    have hA4 : 4 ≤ A.card := by
      have hlt : 2 < A.card := by omega
      obtain ⟨x, hxA, hxpq⟩ : ∃ x ∈ A, x ∉ ({p, q} : Finset V) := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card hall
        rw [Finset.card_pair hpq] at hle; omega
      have hdeg := hG.three_le_degree x
      have hxB : x ∉ B := fun hxB' ↦ hxpq (hAB_i ▸ Finset.mem_inter.mpr ⟨hxA, hxB'⟩)
      have hnb_sub : G.neighborFinset x ⊆ A.erase x := by
        intro y hy
        have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
        refine Finset.mem_erase.mpr ⟨hxy.ne.symm, ?_⟩
        by_contra hyA
        have hyB : y ∈ B := (Finset.mem_union.mp (hAB_u.symm ▸ Finset.mem_univ y)).resolve_left hyA
        exact hno_cross x hxA hxB y hyB hyA hxy
      have hle := Finset.card_le_card hnb_sub
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hxA] at hle
      omega
    have hB4 : 4 ≤ B.card := by
      obtain ⟨y, hyB, hypq⟩ : ∃ y ∈ B, y ∉ ({p, q} : Finset V) := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card hall
        rw [Finset.card_pair hpq] at hle; omega
      have hdeg := hG.three_le_degree y
      have hyA : y ∉ A := fun hyA' ↦ hypq (hAB_i ▸ Finset.mem_inter.mpr ⟨hyA', hyB⟩)
      have hnb_sub : G.neighborFinset y ⊆ B.erase y := by
        intro x hx
        have hyx : G.Adj y x := (G.mem_neighborFinset y x).mp hx
        refine Finset.mem_erase.mpr ⟨hyx.ne.symm, ?_⟩
        by_contra hxB
        have hxA : x ∈ A := (Finset.mem_union.mp (hAB_u.symm ▸ Finset.mem_univ x)).resolve_right hxB
        exact hno_cross x hxA hxB y hyB hyA hyx.symm
      have hle := Finset.card_le_card hnb_sub
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hyB] at hle
      omega
    let Gp := G.addEdge p q
    let HA := Gp.induce (A : Set V)
    have hcardA : Fintype.card ↥(A : Set V) = A.card :=
      Fintype.card_of_subtype A fun _ ↦ Finset.mem_coe
    have hnoA : ∀ v : ↥(A : Set V), ∃ u : ↥(A : Set V), HA.Adj v u := by
      intro v
      by_cases hvp : v.1 = p
      · exact ⟨⟨q, hqA⟩, by
          change Gp.Adj v.1 q; rw [hvp]; exact (G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩)⟩
      · by_cases hvq : v.1 = q
        · exact ⟨⟨p, hpA⟩, by
            change Gp.Adj v.1 p; rw [hvq]
            exact (G.addEdge_adj p q q p).mpr (Or.inr ⟨hpq.symm, Sym2.eq_swap⟩)⟩
        · obtain ⟨u, huv⟩ := hG.2 v.1
          have hvA : v.1 ∈ A := Finset.mem_coe.mp v.2
          have hvB : v.1 ∉ B := fun h ↦ by
            have := hAB_i ▸ Finset.mem_inter.mpr ⟨hvA, h⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
          have huA : u ∈ A := by
            by_contra huA'
            have huB : u ∈ B :=
              (Finset.mem_union.mp (hAB_u.symm ▸ Finset.mem_univ u)).resolve_left huA'
            exact hno_cross v.1 hvA hvB u huB huA' huv
          exact ⟨⟨u, huA⟩, by change Gp.Adj v.1 u; exact (G.addEdge_adj p q _ _).mpr (Or.inl huv)⟩
    rw [isMConnected_iff_rk_add_ge (by omega) hnoA]
    -- Lift rank inequalities to Gp via the embedding ι : ↥(A : Set V) ↪ V
    let f : Sym2 ↥(A : Set V) → Sym2 V := Sym2.map Subtype.val
    have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
    have hlift_rk : ∀ S : Set (Sym2 ↥(A : Set V)), S ⊆ HA.edgeSet →
        (HA.rigidityMatroid 2).rk S = (Gp.rigidityMatroid 2).rk (f '' S) :=
      fun _ hS ↦ rk_induce_eq_rk_image hS
    intro X hX hXne hCne
    -- WLOG s(⟨p,hpA⟩, ⟨q,hqA⟩) ∈ X (otherwise swap X and HA.edgeSet \ X)
    let epq_A : Sym2 ↥(A : Set V) := s(⟨p, hpA⟩, ⟨q, hqA⟩)
    have hepq_HA : epq_A ∈ HA.edgeSet := by
      change Gp.Adj p q; exact (G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩)
    have hcore : ∀ X₀ Y₀ : Set (Sym2 ↥(A : Set V)),
        X₀ ⊆ HA.edgeSet → Y₀ ⊆ HA.edgeSet → Disjoint X₀ Y₀ → X₀ ∪ Y₀ = HA.edgeSet →
        epq_A ∈ X₀ → Y₀.Nonempty →
        2 * A.card - 2 ≤ (HA.rigidityMatroid 2).rk X₀ + (HA.rigidityMatroid 2).rk Y₀ := by
      intro X₀ Y₀ hX₀ hY₀ hdisj hU hepqX hY₀ne
      have hY₀_not_pq : s(p, q) ∉ f '' Y₀ := by
        rintro ⟨e, heY, hfe⟩
        have : e = epq_A := hf_inj hfe
        subst this
        exact Set.disjoint_left.mp hdisj hepqX heY
      have hY₀_sub_G : f '' Y₀ ⊆ G.edgeSet := by
        rintro _ ⟨e, heY, rfl⟩
        have hne : f e ≠ s(p, q) := fun heq ↦ hY₀_not_pq ⟨e, heY, heq⟩
        induction e using Sym2.inductionOn with
        | _ x y =>
          have hadj : Gp.Adj x.1 y.1 := hY₀ heY
          rcases (G.addEdge_adj p q x.1 y.1).mp hadj with h1 | ⟨_, h2⟩
          · exact h1
          · exact (hne h2).elim
      let E₂ : Set (Sym2 V) := f '' Y₀
      let E₁ : Set (Sym2 V) := G.edgeSet \ E₂
      have hE₂_ne : E₂.Nonempty := hY₀ne.image f
      have hE₁_ne : E₁.Nonempty := by
        obtain ⟨y, hyB, hypq⟩ : ∃ y ∈ B, y ∉ ({p, q} : Finset V) := by
          by_contra hall; push Not at hall
          have hle := Finset.card_le_card hall
          rw [Finset.card_pair hpq] at hle; omega
        obtain ⟨z, hyz⟩ := hG.2 y
        refine ⟨s(y, z), G.mem_edgeSet.mpr hyz, ?_⟩
        rintro ⟨e, _, hfe⟩
        have hyA : y ∈ A := by
          have : y ∈ f e := hfe ▸ by simp
          simp only [f, Sym2.mem_map] at this
          rcases this with ⟨w, _, rfl⟩
          exact Finset.mem_coe.mp w.2
        exact hypq (hAB_i ▸ Finset.mem_inter.mpr ⟨hyA, hyB⟩)
      have hG_bound := (isMConnected_iff_rk_add_ge hG.four_le_card hG.2).mp hG E₂
        hY₀_sub_G hE₂_ne hE₁_ne
      -- Bound rk_Gp E₁ using submodularity on EB⁺ := (Gp.edgeFinsetOn B) and FX := f '' X₀
      let EBp : Set (Sym2 V) := (Gp.edgeFinsetOn B : Set (Sym2 V))
      let FX : Set (Sym2 V) := f '' X₀
      have hE₁_sub_u : E₁ ⊆ EBp ∪ FX := by
        intro e ⟨heG, henot2⟩
        induction e using Sym2.inductionOn with
        | _ x y =>
          have hxy : G.Adj x y := G.mem_edgeSet.mp heG
          by_cases hxA : x ∈ A
          · by_cases hyA : y ∈ A
            · right
              have hxy_HA : s(⟨x, hxA⟩, ⟨y, hyA⟩) ∈ HA.edgeSet := by
                change Gp.Adj x y; exact (G.addEdge_adj p q x y).mpr (Or.inl hxy)
              rw [← hU] at hxy_HA
              rcases hxy_HA with h1 | h2
              · exact ⟨s(⟨x, hxA⟩, ⟨y, hyA⟩), h1, rfl⟩
              · exact (henot2 ⟨s(⟨x, hxA⟩, ⟨y, hyA⟩), h2, rfl⟩).elim
            · left
              have hyB : y ∈ B :=
                (Finset.mem_union.mp (hAB_u.symm ▸ Finset.mem_univ y)).resolve_left hyA
              have hxB : x ∈ B := by
                by_contra hxB'; exact hno_cross x hxA hxB' y hyB hyA hxy
              exact Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
                ⟨(G.addEdge_adj p q x y).mpr (Or.inl hxy), hxB, hyB⟩)
          · left
            have hxB : x ∈ B :=
              (Finset.mem_union.mp (hAB_u.symm ▸ Finset.mem_univ x)).resolve_left hxA
            have hyB : y ∈ B := by
              by_cases hyA : y ∈ A
              · by_contra hyB'; exact hno_cross y hyA hyB' x hxB hxA hxy.symm
              · exact (Finset.mem_union.mp (hAB_u.symm ▸ Finset.mem_univ y)).resolve_left hyA
            exact Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
              ⟨(G.addEdge_adj p q x y).mpr (Or.inl hxy), hxB, hyB⟩)
      have hpq_inter : s(p, q) ∈ EBp ∩ FX := by
        refine ⟨Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
          ⟨(G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩), hpB, hqB⟩),
          ⟨epq_A, hepqX, rfl⟩⟩
      have hGp_le : G ≤ Gp := fun _ _ hadj ↦ (G.addEdge_adj p q _ _).mpr (Or.inl hadj)
      have hsubm := (Gp.rigidityMatroid 2).rk_inter_add_rk_union_le
        ((Gp.rigidityMatroid 2).isRkFinite_set EBp) ((Gp.rigidityMatroid 2).isRkFinite_set FX)
      have hrk_inter1 : 1 ≤ (Gp.rigidityMatroid 2).rk (EBp ∩ FX) := by
        have hle := card_le_rk_of_lamanSparse (G := Gp)
          (Set.inter_subset_left.trans fun e he ↦
            mem_edgeFinset.mp (Gp.edgeFinsetOn_subset_edgeFinset B (Finset.mem_coe.mp he)))
          (I := {s(p, q)})
          (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hpq_inter)
          (isLamanSparse_fromEdgeSet_of_card_le_three (G := Gp)
            (by
              rw [Finset.coe_singleton]
              exact Set.singleton_subset_iff.mpr
                (Gp.mem_edgeSet.mpr ((G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩))))
            (by simp))
        simpa using hle
      have hrk_EBp : (Gp.rigidityMatroid 2).rk EBp ≤ 2 * B.card - 3 :=
        rk_le_two_mul_card_sub_three (G := Gp)
          (fun e he ↦ mem_edgeFinset.mp
            (Gp.edgeFinsetOn_subset_edgeFinset B (Finset.mem_coe.mp he)))
          (by omega) (fun e he u hu ↦ by
            induction e using Sym2.inductionOn with
            | _ a b =>
              obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp he)
              simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption)
      have hrk_E1_le : (G.rigidityMatroid 2).rk E₁ ≤ (Gp.rigidityMatroid 2).rk (EBp ∪ FX) := by
        have h1 : (G.rigidityMatroid 2).rk E₁ = (Gp.rigidityMatroid 2).rk E₁ := by
          rw [← rigidityMatroid_restrict_of_le hGp_le 2,
            Matroid.restrict_rk_eq _ Set.sdiff_subset]
        rw [h1]
        exact (Gp.rigidityMatroid 2).rk_mono hE₁_sub_u
      have hrk_E2_eq : (G.rigidityMatroid 2).rk E₂ = (HA.rigidityMatroid 2).rk Y₀ := by
        rw [hlift_rk Y₀ hY₀, ← rigidityMatroid_restrict_of_le hGp_le 2,
          Matroid.restrict_rk_eq _ hY₀_sub_G]
      rw [hlift_rk X₀ hX₀]
      have hcu := Finset.card_union_add_card_inter A B
      rw [hAB_u, hAB_i, Finset.card_univ, Finset.card_pair hpq] at hcu
      dsimp only [FX, E₁] at hsubm hrk_inter1 hrk_E1_le ⊢
      omega
    rw [hcardA]
    by_cases hepq : epq_A ∈ X
    · exact hcore X (HA.edgeSet \ X) hX Set.sdiff_subset disjoint_sdiff_self_right
        (Set.union_sdiff_cancel hX) hepq hCne
    · have hepqC : epq_A ∈ HA.edgeSet \ X := ⟨hepq_HA, hepq⟩
      have h := hcore (HA.edgeSet \ X) X Set.sdiff_subset hX disjoint_sdiff_self_left
        (by rw [Set.union_comm]; exact Set.union_sdiff_cancel hX) hepqC hXne
      omega
  refine ⟨hcleave_left hsep, hcleave_left ⟨?_, ?_, hsep.2.2.1, hsep.2.2.2.2.1, hsep.2.2.2.1, ?_⟩⟩
  · rw [Finset.union_comm]; exact hsep.1
  · rw [Finset.inter_comm]; exact hsep.2.1
  · intro u huB huA v hvA hvB huv
    exact hsep.2.2.2.2.2 v hvA hvB u huB huA huv.symm

/-- **2-Sum Lemma** for `IsMConnected`: if `(A, B, p, q)` is a $2$-separator of `G` and both
`(G + pq)[A]` and `(G + pq)[B]` are `IsMConnected`, then `G` is `IsMConnected`. -/
theorem isMConnected_of_twoSum [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} {p q : V}
    (hsep : IsTwoSep G A B p q)
    (hA : ((G.addEdge p q).induce (A : Set V)).IsMConnected)
    (hB : ((G.addEdge p q).induce (B : Set V)).IsMConnected) :
    G.IsMConnected := by
  classical
  -- Prove G_no := G.deleteEdges {s(p, q)} is IsMConnected, then apply IsMConnected.of_le
  let Gno := G.deleteEdges {s(p, q)}
  suffices hGno : Gno.IsMConnected from hGno.of_le (G.deleteEdges_le _)
  obtain ⟨hAB_u, hAB_i, hpq, _, _, hno_cross⟩ := hsep
  have hpA : p ∈ A := (Finset.mem_inter.mp (hAB_i.symm ▸ Finset.mem_insert_self p {q})).1
  have hqA : q ∈ A :=
    (Finset.mem_inter.mp (hAB_i.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
  have hpB : p ∈ B := (Finset.mem_inter.mp (hAB_i.symm ▸ Finset.mem_insert_self p {q})).2
  have hqB : q ∈ B :=
    (Finset.mem_inter.mp (hAB_i.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
  have hcardA : Fintype.card ↥(A : Set V) = A.card :=
    Fintype.card_of_subtype A fun _ ↦ Finset.mem_coe
  have hcardB : Fintype.card ↥(B : Set V) = B.card :=
    Fintype.card_of_subtype B fun _ ↦ Finset.mem_coe
  have hA4 : 4 ≤ A.card := hcardA ▸ hA.four_le_card
  have hB4 : 4 ≤ B.card := hcardB ▸ hB.four_le_card
  have hcu : A.card + B.card = Fintype.card V + 2 := by
    have h1 := Finset.card_union_add_card_inter A B
    rw [hAB_u, hAB_i, Finset.card_univ, Finset.card_pair hpq] at h1; exact h1.symm
  have hV4 : 4 ≤ Fintype.card V := by omega
  let Gp := G.addEdge p q
  have hGno_Gp : Gno.addEdge p q = Gp := by
    ext x y
    simp only [Gno, Gp, addEdge_adj, deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (h1 | h2)
      · by_cases heq : s(x, y) = s(p, q)
        · exact Or.inr ⟨h1.ne, heq⟩
        · exact Or.inl ⟨h1, heq⟩
      · exact Or.inr h2
  have hGno_le_Gp : Gno ≤ Gp := (G.deleteEdges_le _).trans fun _ _ h ↦
    (G.addEdge_adj p q _ _).mpr (Or.inl h)
  -- Every vertex has a neighbor in Gno (since deg in HA or HB is ≥ 3)
  have hno : ∀ v : V, ∃ u : V, Gno.Adj v u := by
    intro v
    by_cases hvA : v ∈ A
    · have h3 := hA.three_le_degree ⟨v, hvA⟩
      have hgt : 1 < (((G.addEdge p q).induce (A : Set V)).neighborFinset ⟨v, hvA⟩).card := by
        rw [card_neighborFinset_eq_degree]; omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp hgt
      have h1 : Gp.Adj v u₁.1 :=
        (((G.addEdge p q).induce (A : Set V)).mem_neighborFinset _ _).mp hu₁
      have h2 : Gp.Adj v u₂.1 :=
        (((G.addEdge p q).induce (A : Set V)).mem_neighborFinset _ _).mp hu₂
      by_cases heq1 : s(v, u₁.1) = s(p, q)
      · have hne2 : s(v, u₂.1) ≠ s(p, q) := by
          intro heq2; rw [← heq1] at heq2
          simp only [Sym2.eq_iff] at heq2
          rcases heq2 with ⟨_, h⟩ | ⟨h1', _⟩
          · exact hne12 (Subtype.ext h.symm)
          · exact h1.ne h1'
        refine ⟨u₂.1, ?_⟩
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨((G.addEdge_adj p q v u₂.1).mp h2).resolve_right (fun ⟨_, h⟩ ↦ hne2 h), hne2⟩
      · refine ⟨u₁.1, ?_⟩
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨((G.addEdge_adj p q v u₁.1).mp h1).resolve_right (fun ⟨_, h⟩ ↦ heq1 h), heq1⟩
    · have hvB : v ∈ B := (Finset.mem_union.mp (hAB_u.symm ▸ Finset.mem_univ v)).resolve_left hvA
      obtain ⟨u, hu⟩ := hB.2 ⟨v, hvB⟩
      have hvu : Gp.Adj v u.1 := hu
      have hne_pq : s(v, u.1) ≠ s(p, q) := by
        intro heq; simp only [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hvA (by assumption)
      refine ⟨u.1, ?_⟩
      rw [deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨((G.addEdge_adj p q v u.1).mp hvu).resolve_right (fun ⟨_, h⟩ ↦ hne_pq h), hne_pq⟩
  rw [isMConnected_iff_rk_add_ge hV4 hno]
  -- Map rank of edge sets on A / B between induced graphs HA/HB and Gp
  let HA := Gp.induce (A : Set V)
  let HB := Gp.induce (B : Set V)
  let M := Gp.rigidityMatroid 2
  have hrk_Gno_eq : ∀ S : Set (Sym2 V), S ⊆ Gno.edgeSet →
      (Gno.rigidityMatroid 2).rk S = M.rk S := fun S hS ↦ by
    rw [← rigidityMatroid_restrict_of_le hGno_le_Gp 2, Matroid.restrict_rk_eq _ hS]
  have hM_side : ∀ {W : Finset V}, (Gp.induce (W : Set V)).IsMConnected →
      ∀ X Y : Set (Sym2 V),
        X ⊆ (Gp.edgeFinsetOn W : Set (Sym2 V)) → Y ⊆ (Gp.edgeFinsetOn W : Set (Sym2 V)) →
        Disjoint X Y → X ∪ Y = (Gp.edgeFinsetOn W : Set (Sym2 V)) →
        X.Nonempty → Y.Nonempty →
        2 * W.card - 2 ≤ M.rk X + M.rk Y := by
    intro W hW X Y hXW hYW hdisj hU hXne hYne
    let HW := Gp.induce (W : Set V)
    let f : Sym2 ↥(W : Set V) → Sym2 V := Sym2.map Subtype.val
    have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
    have hpre : ∀ S : Set (Sym2 V), S ⊆ (Gp.edgeFinsetOn W : Set (Sym2 V)) →
        f '' (f ⁻¹' S) = S ∧ f ⁻¹' S ⊆ HW.edgeSet ∧
          M.rk S = (HW.rigidityMatroid 2).rk (f ⁻¹' S) := by
      intro S hSW
      have hfim : f '' (f ⁻¹' S) = S := by
        refine Set.Subset.antisymm (Set.image_preimage_subset _ _) fun e he ↦ ?_
        have heW := Finset.mem_coe.mp (hSW he)
        induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp heW
          exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by simpa [f] using he, rfl⟩
      have hsub : f ⁻¹' S ⊆ HW.edgeSet := by
        intro e he
        have heW := Finset.mem_coe.mp (hSW he)
        induction e using Sym2.inductionOn with
        | _ a b => exact (edgeFinsetOn_mk_mem.mp heW).1
      have hrk : M.rk S = (HW.rigidityMatroid 2).rk (f ⁻¹' S) := by
        have hSG : S ⊆ Gp.edgeSet := hSW.trans fun e he ↦
          mem_edgeFinset.mp (Gp.edgeFinsetOn_subset_edgeFinset W (Finset.mem_coe.mp he))
        exact rk_eq_rk_induce_preimage (G := Gp) (W := (W : Set V)) hSG fun e he u hu ↦ by
          induction e using Sym2.inductionOn with
          | _ a b =>
            obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp (hSW he))
            simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
      exact ⟨hfim, hsub, hrk⟩
    obtain ⟨hXim, hXsub, hXrk⟩ := hpre X hXW
    obtain ⟨hYim, hYsub, hYrk⟩ := hpre Y hYW
    have hXne' : (f ⁻¹' X).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.image_empty] at hXim; exact hXne.ne_empty hXim.symm
    have hYne' : (f ⁻¹' Y).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.image_empty] at hYim; exact hYne.ne_empty hYim.symm
    have hcompl : HW.edgeSet \ (f ⁻¹' X) = f ⁻¹' Y := by
      ext e
      simp only [Set.mem_sdiff, Set.mem_preimage]
      constructor
      · rintro ⟨heHW, hnotX⟩
        have hfe : f e ∈ (Gp.edgeFinsetOn W : Set (Sym2 V)) := by
          induction e using Sym2.inductionOn with
          | _ a b => exact Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr ⟨heHW, a.2, b.2⟩)
        rw [← hU] at hfe
        exact hfe.resolve_left hnotX
      · intro heY
        exact ⟨hYsub heY, fun heX ↦ Set.disjoint_left.mp hdisj heX heY⟩
    have hcardW : Fintype.card ↥(W : Set V) = W.card :=
      Fintype.card_of_subtype W fun _ ↦ Finset.mem_coe
    have hbound := (isMConnected_iff_rk_add_ge hW.four_le_card hW.2).mp hW
      (f ⁻¹' X) hXsub hXne' (hcompl ▸ hYne')
    rw [hcompl, hcardW, ← hXrk, ← hYrk] at hbound
    exact hbound
  have hM_full_minus_pq : ∀ {W : Finset V}, (Gp.induce (W : Set V)).IsMConnected →
      p ∈ W → q ∈ W →
      M.rk ((Gp.edgeFinsetOn W : Set (Sym2 V)) \ {s(p, q)}) = 2 * W.card - 3 := by
    intro W hW hpW hqW
    let HW := Gp.induce (W : Set V)
    let S := (Gp.edgeFinsetOn W : Set (Sym2 V)) \ {s(p, q)}
    have hpq_W : s(p, q) ∈ (Gp.edgeFinsetOn W : Set (Sym2 V)) :=
      Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
        ⟨(G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩), hpW, hqW⟩)
    have hSne : S.Nonempty := by
      have hcardW : Fintype.card ↥(W : Set V) = W.card :=
        Fintype.card_of_subtype W fun _ ↦ Finset.mem_coe
      have h4W : 4 ≤ W.card := hcardW ▸ hW.four_le_card
      obtain ⟨x, hxW, hxpq⟩ : ∃ x ∈ W, x ∉ ({p, q} : Finset V) := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card hall
        rw [Finset.card_pair hpq] at hle; omega
      obtain ⟨y, hxy⟩ := hW.2 ⟨x, hxW⟩
      refine ⟨s(x, y.1), Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr ⟨hxy, hxW, y.2⟩), ?_⟩
      intro heq; rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hxpq (by simp)
    have hbound := hM_side hW S {s(p, q)} Set.sdiff_subset (Set.singleton_subset_iff.mpr hpq_W)
      disjoint_sdiff_self_left (Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hpq_W))
      hSne (Set.singleton_nonempty _)
    have hrk1 : M.rk {s(p, q)} ≤ 1 := by
      have := M.rk_insert_le (M.isRkFinite_set ∅) s(p, q)
      simpa using this
    have hcardW : Fintype.card ↥(W : Set V) = W.card :=
      Fintype.card_of_subtype W fun _ ↦ Finset.mem_coe
    have h4W : 4 ≤ W.card := hcardW ▸ hW.four_le_card
    have hle : M.rk S ≤ 2 * W.card - 3 :=
      rk_le_two_mul_card_sub_three (G := Gp)
        (Set.sdiff_subset.trans fun e he ↦
          mem_edgeFinset.mp (Gp.edgeFinsetOn_subset_edgeFinset W (Finset.mem_coe.mp he)))
        (by omega) fun e he u hu ↦ by
          induction e using Sym2.inductionOn with
          | _ a b =>
            obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp he.1)
            simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
    dsimp only [S] at hbound hle ⊢
    omega
  -- Partition Gno.edgeSet into EA_no and EB_no
  let EA_no : Set (Sym2 V) := (Gp.edgeFinsetOn A : Set (Sym2 V)) \ {s(p, q)}
  let EB_no : Set (Sym2 V) := (Gp.edgeFinsetOn B : Set (Sym2 V)) \ {s(p, q)}
  have hE_split : Gno.edgeSet = EA_no ∪ EB_no := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Gno, EA_no, EB_no, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_union, Finset.mem_coe, edgeFinsetOn_mk_mem, Gp, addEdge_adj, mem_edgeSet]
      constructor
      · rintro ⟨hxy, hne⟩
        by_cases hxA : x ∈ A
        · by_cases hyA : y ∈ A
          · exact Or.inl ⟨⟨Or.inl hxy, hxA, hyA⟩, hne⟩
          · have hyB : y ∈ B :=
              (Finset.mem_union.mp (hAB_u.symm ▸ Finset.mem_univ y)).resolve_left hyA
            have hxB : x ∈ B := by by_contra hxB'; exact hno_cross x hxA hxB' y hyB hyA hxy
            exact Or.inr ⟨⟨Or.inl hxy, hxB, hyB⟩, hne⟩
        · have hxB : x ∈ B :=
            (Finset.mem_union.mp (hAB_u.symm ▸ Finset.mem_univ x)).resolve_left hxA
          have hyB : y ∈ B := by
            by_cases hyA : y ∈ A
            · by_contra hyB'; exact hno_cross y hyA hyB' x hxB hxA hxy.symm
            · exact (Finset.mem_union.mp (hAB_u.symm ▸ Finset.mem_univ y)).resolve_left hyA
          exact Or.inr ⟨⟨Or.inl hxy, hxB, hyB⟩, hne⟩
      · rintro (⟨⟨h1 | ⟨_, h2⟩, _, _⟩, hne⟩ | ⟨⟨h1 | ⟨_, h2⟩, _, _⟩, hne⟩)
        · exact ⟨h1, hne⟩
        · exact (hne h2).elim
        · exact ⟨h1, hne⟩
        · exact (hne h2).elim
  have hEA_disj_EB : Disjoint EA_no EB_no := by
    rw [Set.disjoint_left]
    intro e heA heB
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨h1, hne⟩ := heA
      obtain ⟨h2, _⟩ := heB
      obtain ⟨hxy, hxA, hyA⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp h1)
      obtain ⟨_, hxB, hyB⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp h2)
      have hx : x ∈ ({p, q} : Finset V) := hAB_i ▸ Finset.mem_inter.mpr ⟨hxA, hxB⟩
      have hy : y ∈ ({p, q} : Finset V) := hAB_i ▸ Finset.mem_inter.mpr ⟨hyA, hyB⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      apply hne
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy.ne rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy.ne rfl).elim
  intro E₁ hE₁_sub hE₁_ne hE₂_ne
  let E₂ := Gno.edgeSet \ E₁
  rw [hrk_Gno_eq E₁ hE₁_sub, hrk_Gno_eq E₂ Set.sdiff_subset]
  let A₁ := E₁ ∩ EA_no
  let A₂ := E₂ ∩ EA_no
  let B₁ := E₁ ∩ EB_no
  let B₂ := E₂ ∩ EB_no
  have hE₁_eq : E₁ = A₁ ∪ B₁ := by
    ext e; simp only [A₁, B₁, Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun he ↦ (hE_split ▸ hE₁_sub he).imp (⟨he, ·⟩) (⟨he, ·⟩),
      fun h ↦ h.elim (·.1) (·.1)⟩
  have hE₂_eq : E₂ = A₂ ∪ B₂ := by
    ext e; simp only [A₂, B₂, E₂, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨heG, hnot⟩ ↦ (hE_split ▸ heG).imp (⟨⟨heG, hnot⟩, ·⟩) (⟨⟨heG, hnot⟩, ·⟩),
      fun h ↦ h.elim (·.1) (·.1)⟩
  have hA_part : A₁ ∪ A₂ = EA_no ∧ Disjoint A₁ A₂ := by
    refine ⟨?_, Set.disjoint_left.mpr fun e h1 h2 ↦ h2.1.2 h1.1⟩
    ext e; simp only [A₁, A₂, E₂, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases he1 : e ∈ E₁
      · exact Or.inl ⟨he1, h⟩
      · exact Or.inr ⟨⟨hE_split.symm ▸ Or.inl h, he1⟩, h⟩
  have hB_part : B₁ ∪ B₂ = EB_no ∧ Disjoint B₁ B₂ := by
    refine ⟨?_, Set.disjoint_left.mpr fun e h1 h2 ↦ h2.1.2 h1.1⟩
    ext e; simp only [B₁, B₂, E₂, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases he1 : e ∈ E₁
      · exact Or.inl ⟨he1, h⟩
      · exact Or.inr ⟨⟨hE_split.symm ▸ Or.inr h, he1⟩, h⟩
  have hEA_Gp : EA_no ⊆ Gp.edgeSet := Set.sdiff_subset.trans fun e he ↦
    mem_edgeFinset.mp (Gp.edgeFinsetOn_subset_edgeFinset A (Finset.mem_coe.mp he))
  have hEB_Gp : EB_no ⊆ Gp.edgeSet := Set.sdiff_subset.trans fun e he ↦
    mem_edgeFinset.mp (Gp.edgeFinsetOn_subset_edgeFinset B (Finset.mem_coe.mp he))
  have hpq_Gp : s(p, q) ∈ Gp.edgeSet :=
    Gp.mem_edgeSet.mpr ((G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩))
  have hpq_EA : s(p, q) ∈ (Gp.edgeFinsetOn A : Set (Sym2 V)) :=
    Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
      ⟨(G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩), hpA, hqA⟩)
  have hpq_EB : s(p, q) ∈ (Gp.edgeFinsetOn B : Set (Sym2 V)) :=
    Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
      ⟨(G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩), hpB, hqB⟩)
  -- Helper: when one side is empty on one partition part
  have hside_empty : ∀ {W₁ W₂ : Finset V} {F₁ F₂ : Set (Sym2 V)}
      (hW₁ : (Gp.induce (W₁ : Set V)).IsMConnected) (hW₂ : (Gp.induce (W₂ : Set V)).IsMConnected)
      (_hW₁p : p ∈ W₁) (_hW₁q : q ∈ W₁) (_hW₂p : p ∈ W₂) (_hW₂q : q ∈ W₂)
      (hinterW : W₁ ∩ W₂ = {p, q}) (hcardW : W₁.card + W₂.card = Fintype.card V + 2),
      let EW₁ := (Gp.edgeFinsetOn W₁ : Set (Sym2 V)) \ {s(p, q)}
      let EW₂ := (Gp.edgeFinsetOn W₂ : Set (Sym2 V)) \ {s(p, q)}
      F₁ ⊆ EW₂ → F₂ ⊆ EW₂ → Disjoint F₁ F₂ → F₁ ∪ F₂ = EW₂ → F₂.Nonempty →
      2 * Fintype.card V - 2 ≤ M.rk (EW₁ ∪ F₁) + M.rk F₂ := by
    intro W₁ W₂ F₁ F₂ hW₁ hW₂ hp1 hq1 hp2 hq2 hinterW hcardW EW₁ EW₂ hF₁ hF₂ hdisjF hUF hF₂ne
    have hEW₁_rk := hM_full_minus_pq hW₁ hp1 hq1
    have hF₂_bound : 2 * W₂.card - 2 ≤ M.rk (insert s(p, q) F₁) + M.rk F₂ := by
      refine hM_side hW₂ (insert s(p, q) F₁) F₂
        (Set.insert_subset (Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
          ⟨(G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩), hp2, hq2⟩))
          (hF₁.trans Set.sdiff_subset))
        (hF₂.trans Set.sdiff_subset)
        (Set.disjoint_insert_left.mpr ⟨fun hm ↦ (hF₂ hm).2 rfl, hdisjF⟩)
        (by rw [Set.insert_union, hUF, Set.insert_eq, Set.union_comm,
              Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr
                (edgeFinsetOn_mk_mem.mpr
                  ⟨(G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩), hp2, hq2⟩)))])
        (Set.insert_nonempty _ _) hF₂ne
    -- Glue basis of EW₁ with basis of insert s(p, q) F₁ containing s(p, q)
    have hEW₁_Gp : EW₁ ⊆ Gp.edgeSet := Set.sdiff_subset.trans fun e he ↦
      mem_edgeFinset.mp (Gp.edgeFinsetOn_subset_edgeFinset W₁ (Finset.mem_coe.mp he))
    have hF₁_Gp : F₁ ⊆ Gp.edgeSet := hF₁.trans (Set.sdiff_subset.trans fun e he ↦
      mem_edgeFinset.mp (Gp.edgeFinsetOn_subset_edgeFinset W₂ (Finset.mem_coe.mp he)))
    have hemp_sp : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
      isLamanSparse_fromEdgeSet_of_card_le_three (G := Gp) (by simp) (by simp)
    obtain ⟨I₁, _, hI₁_sub, hI₁_sp, hI₁_card⟩ :=
      exists_lamanSparse_basis_superset (G := Gp) hEW₁_Gp (J := ∅) (by simp) hemp_sp
    have hsing_sp :
        (SimpleGraph.fromEdgeSet (({s(p, q)} : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
      isLamanSparse_fromEdgeSet_of_card_le_three (G := Gp)
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hpq_Gp) (by simp)
    obtain ⟨I₂, hpq_I₂, hI₂_sub, hI₂_sp, hI₂_card⟩ :=
      exists_lamanSparse_basis_superset (G := Gp) (Set.insert_subset hpq_Gp hF₁_Gp)
        (J := {s(p, q)})
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        hsing_sp
    have hpq_mem_I₂ : s(p, q) ∈ I₂ := hpq_I₂ (Finset.mem_singleton_self _)
    have hI₂_er_sub : ((I₂.erase s(p, q) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ F₁ := by
      intro e he
      obtain ⟨hne, he2⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp he)
      exact (Set.mem_insert_iff.mp (hI₂_sub he2)).resolve_left hne
    have hI₁_W1 : ∀ e ∈ I₁, ∀ u ∈ e, u ∈ W₁ := fun e he u hu ↦ by
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp (hI₁_sub he).1)
        simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
    have hI₂_W2 : ∀ e ∈ I₂, ∀ u ∈ e, u ∈ W₂ := fun e he u hu ↦ by
      rcases Set.mem_insert_iff.mp (hI₂_sub he) with rfl | heF1
      · simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
      · induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp (hF₁ heF1).1)
          simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
    have hglue := isLamanSparse_edge_glue (G := Gp) hpq (hinterW ▸ Finset.Subset.refl _)
      (hI₁_sub.trans hEW₁_Gp) (hI₂_sub.trans (Set.insert_subset hpq_Gp hF₁_Gp))
      hI₁_W1 hI₂_W2 hI₁_sp hI₂_sp hpq_mem_I₂
    have hdisj_I : Disjoint I₁ (I₂.erase s(p, q)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := hI₁_sub he1
      have h2 := hF₁ (hI₂_er_sub (Finset.mem_coe.mpr he2))
      have hne := Gp.not_isDiag_of_mem_edgeSet (hEW₁_Gp h1)
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hab : a ≠ b := by simpa using hne
        have ha : a ∈ ({p, q} : Finset V) :=
          hinterW ▸ Finset.mem_inter.mpr
            ⟨hI₁_W1 _ he1 a (by simp), hI₂_W2 _ (Finset.mem_of_mem_erase he2) a (by simp)⟩
        have hb : b ∈ ({p, q} : Finset V) :=
          hinterW ▸ Finset.mem_inter.mpr
            ⟨hI₁_W1 _ he1 b (by simp), hI₂_W2 _ (Finset.mem_of_mem_erase he2) b (by simp)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        apply h1.2
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
    have hle := card_le_rk_of_lamanSparse (G := Gp) (Set.union_subset hEW₁_Gp hF₁_Gp)
      (by rw [Finset.coe_union]; exact Set.union_subset_union hI₁_sub hI₂_er_sub) hglue
    rw [Finset.card_union_of_disjoint hdisj_I, Finset.card_erase_of_mem hpq_mem_I₂,
      hI₁_card, hI₂_card, hEW₁_rk] at hle
    have hpos : 1 ≤ M.rk (insert s(p, q) F₁) := by
      change 1 ≤ (Gp.rigidityMatroid 2).rk (insert s(p, q) F₁)
      rw [← hI₂_card]; exact Finset.card_pos.mpr ⟨s(p, q), hpq_mem_I₂⟩
    dsimp only [M] at *
    omega
  -- Case split on whether any of A₁, A₂, B₁, B₂ is empty
  by_cases hA₂_ne : A₂.Nonempty
  · by_cases hB₂_ne : B₂.Nonempty
    · by_cases hA₁_ne : A₁.Nonempty
      · by_cases hB₁_ne : B₁.Nonempty
        · -- All four A₁, A₂, B₁, B₂ are nonempty! Apply Edge-Glue Dichotomy to E₁ and E₂
          have hA_on : ∀ F : Set (Sym2 V), F ⊆ EA_no → ∀ e ∈ F, ∀ u ∈ e, u ∈ A :=
            fun F hF e he u hu ↦ by
            induction e using Sym2.inductionOn with
            | _ a b =>
              obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp (hF he).1)
              simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
          have hB_on : ∀ F : Set (Sym2 V), F ⊆ EB_no → ∀ e ∈ F, ∀ u ∈ e, u ∈ B :=
            fun F hF e he u hu ↦ by
            induction e using Sym2.inductionOn with
            | _ a b =>
              obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp (hF he).1)
              simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
          have hdic1 := rk_union_edge_glue_dichotomy (G := G) hpq (hAB_i ▸ Finset.Subset.refl _)
            (Set.inter_subset_right.trans hEA_Gp) (Set.inter_subset_right.trans hEB_Gp)
            (hA_on A₁ Set.inter_subset_right) (hB_on B₁ Set.inter_subset_right)
            (fun hm ↦ hm.2.2 rfl) (fun hm ↦ hm.2.2 rfl)
          have hdic2 := rk_union_edge_glue_dichotomy (G := G) hpq (hAB_i ▸ Finset.Subset.refl _)
            (Set.inter_subset_right.trans hEA_Gp) (Set.inter_subset_right.trans hEB_Gp)
            (hA_on A₂ Set.inter_subset_right) (hB_on B₂ Set.inter_subset_right)
            (fun hm ↦ hm.2.2 rfl) (fun hm ↦ hm.2.2 rfl)
          have hA_ins1 : 2 * A.card - 2 ≤ M.rk (insert s(p, q) A₁) + M.rk A₂ :=
            hM_side hA (insert s(p, q) A₁) A₂
              (Set.insert_subset hpq_EA (Set.inter_subset_right.trans Set.sdiff_subset))
              (Set.inter_subset_right.trans Set.sdiff_subset)
              (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hm.2.2 rfl, hA_part.2⟩)
              (by rw [Set.insert_union, hA_part.1, Set.insert_eq, Set.union_comm,
                    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hpq_EA)])
              (Set.insert_nonempty _ _) hA₂_ne
          have hA_ins2 : 2 * A.card - 2 ≤ M.rk A₁ + M.rk (insert s(p, q) A₂) := by
            have h := hM_side hA (insert s(p, q) A₂) A₁
              (Set.insert_subset hpq_EA (Set.inter_subset_right.trans Set.sdiff_subset))
              (Set.inter_subset_right.trans Set.sdiff_subset)
              (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hm.2.2 rfl, hA_part.2.symm⟩)
              (by rw [Set.insert_union, Set.union_comm A₂ A₁, hA_part.1, Set.insert_eq,
                    Set.union_comm,
                    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hpq_EA)])
              (Set.insert_nonempty _ _) hA₁_ne
            omega
          have hB_ins1 : 2 * B.card - 2 ≤ M.rk (insert s(p, q) B₁) + M.rk B₂ :=
            hM_side hB (insert s(p, q) B₁) B₂
              (Set.insert_subset hpq_EB (Set.inter_subset_right.trans Set.sdiff_subset))
              (Set.inter_subset_right.trans Set.sdiff_subset)
              (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hm.2.2 rfl, hB_part.2⟩)
              (by rw [Set.insert_union, hB_part.1, Set.insert_eq, Set.union_comm,
                    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hpq_EB)])
              (Set.insert_nonempty _ _) hB₂_ne
          have hB_ins2 : 2 * B.card - 2 ≤ M.rk B₁ + M.rk (insert s(p, q) B₂) := by
            have h := hM_side hB (insert s(p, q) B₂) B₁
              (Set.insert_subset hpq_EB (Set.inter_subset_right.trans Set.sdiff_subset))
              (Set.inter_subset_right.trans Set.sdiff_subset)
              (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hm.2.2 rfl, hB_part.2.symm⟩)
              (by rw [Set.insert_union, Set.union_comm B₂ B₁, hB_part.1, Set.insert_eq,
                    Set.union_comm,
                    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hpq_EB)])
              (Set.insert_nonempty _ _) hB₁_ne
            omega
          have hA_le1 := M.rk_insert_le (M.isRkFinite_set A₁) s(p, q)
          have hB_le1 := M.rk_insert_le (M.isRkFinite_set B₁) s(p, q)
          rw [hE₁_eq, hE₂_eq]
          dsimp only [M, Gp, A₁, A₂, B₁, B₂] at *
          rcases hdic1 with h1 | ⟨hspA1, hspB1, h1⟩ <;>
            rcases hdic2 with h2 | ⟨hspA2, hspB2, h2⟩ <;> omega
        · have hB₁_emp : B₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hB₁_ne
          have hB₂_full : B₂ = EB_no := by rw [← hB_part.1, hB₁_emp, Set.empty_union]
          rw [hE₁_eq, hE₂_eq, hB₁_emp, Set.union_empty, hB₂_full, Set.union_comm A₂ EB_no]
          have hse := hside_empty hB hA hpB hqB hpA hqA (by rw [Finset.inter_comm]; exact hAB_i)
            (by omega) (F₁ := A₂) (F₂ := A₁) Set.inter_subset_right Set.inter_subset_right
            hA_part.2.symm (by rw [Set.union_comm]; exact hA_part.1) hA₁_ne
          dsimp only [M, EB_no] at hse ⊢
          omega
      · have hA₁_emp : A₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hA₁_ne
        have hA₂_full : A₂ = EA_no := by rw [← hA_part.1, hA₁_emp, Set.empty_union]
        have hB₁_ne : B₁.Nonempty := by
          rw [hE₁_eq, hA₁_emp, Set.empty_union] at hE₁_ne; exact hE₁_ne
        rw [hE₁_eq, hE₂_eq, hA₁_emp, Set.empty_union, hA₂_full]
        have hse := hside_empty hA hB hpA hqA hpB hqB hAB_i hcu (F₁ := B₂) (F₂ := B₁)
          Set.inter_subset_right Set.inter_subset_right
          hB_part.2.symm (by rw [Set.union_comm]; exact hB_part.1) hB₁_ne
        dsimp only [M, EA_no] at hse ⊢
        omega
    · have hB₂_emp : B₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hB₂_ne
      have hB₁_full : B₁ = EB_no := by rw [← hB_part.1, hB₂_emp, Set.union_empty]
      rw [hE₁_eq, hE₂_eq, hB₂_emp, Set.union_empty, hB₁_full, Set.union_comm A₁ EB_no]
      exact hside_empty hB hA hpB hqB hpA hqA (by rw [Finset.inter_comm]; exact hAB_i) (by omega)
        (F₁ := A₁) (F₂ := A₂) Set.inter_subset_right Set.inter_subset_right
        hA_part.2 hA_part.1 hA₂_ne
  · have hA₂_emp : A₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hA₂_ne
    have hA₁_full : A₁ = EA_no := by rw [← hA_part.1, hA₂_emp, Set.union_empty]
    have hB₂_ne : B₂.Nonempty := by
      have hE₂ne' : E₂.Nonempty := hE₂_ne
      rw [hE₂_eq, hA₂_emp, Set.empty_union] at hE₂ne'; exact hE₂ne'
    rw [hE₁_eq, hE₂_eq, hA₂_emp, Set.empty_union, hA₁_full]
    exact hside_empty hA hB hpA hqA hpB hqB hAB_i hcu (F₁ := B₁) (F₂ := B₂)
      Set.inter_subset_right Set.inter_subset_right hB_part.2 hB_part.1 hB₂_ne

end MConnPreservation

end SimpleGraph
