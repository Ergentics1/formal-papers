module

public import PaperLib.Combinatorics.PowerDomination.Basic
public import PaperLib.Combinatorics.PowerDomination.Reversal

/-!
# Minimal Power Dominating Sets, Upper Power Domination Number, and Decompositions

Reusable extensions of graph power domination (`PaperLib.Combinatorics.PowerDomination.Basic`)
on canonical Mathlib `SimpleGraph` carriers: complement-singleton criteria, disjoint-union and
connected-component decompositions for domination and power domination, inclusion-minimal and
minimum power dominating sets, the upper power domination number $\overline{\gamma_P}(G)$,
closed-form evaluations on edgeless, complete, path, and star graphs, and vertex inclusion in
minimal dominating sets.

## Main declarations

- **Complement-singleton criteria**:
  `SimpleGraph.isDominatingSet_compl_singleton_of_not_isIsolated`,
  `SimpleGraph.isPowerDominatingSet_compl_singleton_of_not_isIsolated`.
- **Disjoint unions & connected components**:
  `SimpleGraph.preimage_sigmaMk_setClosedNeighborSet`,
  `SimpleGraph.isPowerDominatingSet_sigmaGraph_iff`,
  `SimpleGraph.isPowerDominatingSet_connectedComponents_iff`,
  `SimpleGraph.isDominatingSet_connectedComponents_iff`,
  `SimpleGraph.isPowerDominatingSet_sum_iff`,
  `SimpleGraph.powerDomNumber_sum`.
- **Minimal & minimum power dominating sets and $\overline{\gamma_P}(G)$**:
  `SimpleGraph.IsMinimalPowerDominatingSet`, `SimpleGraph.isMinimalPowerDominatingSet_def`,
  `SimpleGraph.isMinimalPowerDominatingSet_iff`,
  `SimpleGraph.isMinimalPowerDominatingSet_iff_diff_singleton`,
  `SimpleGraph.Iso.isMinimalPowerDominatingSet_image_iff`,
  `SimpleGraph.IsMinimumPowerDominatingSet`, `SimpleGraph.isMinimumPowerDominatingSet_def`,
  `SimpleGraph.isMinimumPowerDominatingSet_iff`,
  `SimpleGraph.isMinimumPowerDominatingSet_iff_ncard_eq`,
  `SimpleGraph.exists_isMinimumPowerDominatingSet`,
  `SimpleGraph.Iso.isMinimumPowerDominatingSet_image_iff`,
  `SimpleGraph.IsMinimumPowerDominatingSet.isMinimalPowerDominatingSet`,
  `SimpleGraph.IsPowerDominatingSet.exists_subset_isMinimalPowerDominatingSet`,
  `SimpleGraph.upperPowerDomNumber`, `SimpleGraph.upperPowerDomNumber_def`,
  `SimpleGraph.bddAbove_minimalPowerDominating_ncard`,
  `SimpleGraph.IsMinimalPowerDominatingSet.ncard_le_upperPowerDomNumber`,
  `SimpleGraph.exists_isMinimalPowerDominatingSet_ncard_eq`,
  `SimpleGraph.upperPowerDomNumber_le_iff`,
  `SimpleGraph.powerDomNumber_le_upperPowerDomNumber`,
  `SimpleGraph.upperPowerDomNumber_le_natCard`,
  `SimpleGraph.Iso.upperPowerDomNumber_eq`.
- **Standard evaluations, witnesses & minimal dominating vertex inclusion**:
  `SimpleGraph.isPowerDominatingSet_bot_iff`, `SimpleGraph.powerDomNumber_bot`,
  `SimpleGraph.upperPowerDomNumber_bot`, `SimpleGraph.isPowerDominatingSet_top_iff`,
  `SimpleGraph.powerDomNumber_top`, `SimpleGraph.upperPowerDomNumber_top`,
  `SimpleGraph.powerDomNumber_pathGraph`, `SimpleGraph.isPowerDominatingSet_starGraph_center`,
  `SimpleGraph.powerDomNumber_starGraph`,
  `SimpleGraph.not_isPowerDominatingSet_starGraph_three_leaf`,
  `SimpleGraph.exists_isMinimalDominatingSet_mem`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Complement-Singleton Criteria -/

section ComplementSingleton

variable {V : Type*}

/-- If `v` is not an isolated vertex of `G`, then `{v}ᶜ` is a dominating set of `G`. -/
theorem isDominatingSet_compl_singleton_of_not_isIsolated {G : SimpleGraph V} {v : V}
    (hv : ¬ G.IsIsolated v) : G.IsDominatingSet ({v}ᶜ : Set V) := by
  obtain ⟨u, huv⟩ := exists_adj_iff_not_isIsolated.mpr hv
  rw [isDominatingSet_iff]
  intro w
  by_cases hwv : w = v
  · subst hwv
    exact Or.inr ⟨u, fun humem ↦ (G.ne_of_adj huv) (Set.mem_singleton_iff.mp humem).symm, huv⟩
  · exact Or.inl hwv

/-- If `v` is not an isolated vertex of `G`, then `{v}ᶜ` is a power dominating set of `G`. -/
theorem isPowerDominatingSet_compl_singleton_of_not_isIsolated {G : SimpleGraph V} {v : V}
    (hv : ¬ G.IsIsolated v) : G.IsPowerDominatingSet ({v}ᶜ : Set V) :=
  (isDominatingSet_compl_singleton_of_not_isIsolated hv).isPowerDominatingSet

end ComplementSingleton

/-! ### 2. Disjoint Unions and Connected Components -/

section DisjointUnions

/-- Taking closed neighborhoods on an indexed disjoint union `sigmaGraph G` commutes with taking
fibers `Sigma.mk i ⁻¹' ·`. -/
theorem preimage_sigmaMk_setClosedNeighborSet {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) (i : ι) :
    Sigma.mk i ⁻¹' (sigmaGraph G).setClosedNeighborSet S =
      (G i).setClosedNeighborSet (Sigma.mk i ⁻¹' S) := by
  ext u; simp only [Set.mem_preimage, mem_setClosedNeighborSet]
  refine or_congr_right ⟨fun ⟨⟨j, v⟩, hvS, hadj⟩ ↦ ?_, fun ⟨v, hvS, hadj⟩ ↦ ?_⟩
  · obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G v u).mp hadj
    exact ⟨v, hvS, hadj'⟩
  · exact ⟨⟨i, v⟩, hvS, (sigmaGraph_adj_mk_mk G v u).mpr hadj⟩

/-- A subset `S` is a power dominating set of `sigmaGraph G` if and only if each fiber
`Sigma.mk i ⁻¹' S` is a power dominating set of `G i`. -/
@[simp high, grind =]
theorem isPowerDominatingSet_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) :
    (sigmaGraph G).IsPowerDominatingSet S ↔
      ∀ i, (G i).IsPowerDominatingSet (Sigma.mk i ⁻¹' S) := by
  rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_sigmaGraph_iff]
  exact forall_congr' fun i ↦ by
    rw [preimage_sigmaMk_setClosedNeighborSet, isPowerDominatingSet_iff_isZeroForcingSet]

/-- A subset `S` is a power dominating set of `G` if and only if its intersection with every
connected component `c` is a power dominating set of `c.toSimpleGraph`. -/
theorem isPowerDominatingSet_connectedComponents_iff {V : Type*}
    (G : SimpleGraph V) (S : Set V) :
    G.IsPowerDominatingSet S ↔
      ∀ c : G.ConnectedComponent,
        c.toSimpleGraph.IsPowerDominatingSet ((Subtype.val : c → V) ⁻¹' S) := by
  let e := G.connectedComponentSigmaIso
  rw [← e.isPowerDominatingSet_image_iff S, isPowerDominatingSet_sigmaGraph_iff]
  refine forall_congr' fun c ↦ ?_
  have hpre : Sigma.mk c ⁻¹' (e '' S) = (Subtype.val : c → V) ⁻¹' S := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨v, hv, heq⟩ ↦ ?_, fun hx ↦ ⟨x.1, hx, ?_⟩⟩
    · have hsymm := congrArg e.symm heq
      rw [e.symm_apply_apply, connectedComponentSigmaIso_symm_apply] at hsymm
      exact hsymm ▸ hv
    · exact e.symm.injective (by simp [e])
  rw [hpre]

/-- A subset `S` is a dominating set of `G` if and only if its intersection with every connected
component `c` is a dominating set of `c.toSimpleGraph`. -/
theorem isDominatingSet_connectedComponents_iff {V : Type*}
    (G : SimpleGraph V) (S : Set V) :
    G.IsDominatingSet S ↔
      ∀ c : G.ConnectedComponent,
        c.toSimpleGraph.IsDominatingSet ((Subtype.val : c → V) ⁻¹' S) := by
  let e := G.connectedComponentSigmaIso
  rw [← e.isDominatingSet_image_iff S, isDominatingSet_sigmaGraph_iff]
  refine forall_congr' fun c ↦ ?_
  have hpre : Sigma.mk c ⁻¹' (e '' S) = (Subtype.val : c → V) ⁻¹' S := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨v, hv, heq⟩ ↦ ?_, fun hx ↦ ⟨x.1, hx, ?_⟩⟩
    · have hsymm := congrArg e.symm heq
      rw [e.symm_apply_apply, connectedComponentSigmaIso_symm_apply] at hsymm
      exact hsymm ▸ hv
    · exact e.symm.injective (by simp [e])
  rw [hpre]

private lemma preimage_inl_setClosedNeighborSet {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    Sum.inl ⁻¹' (G ⊕g H).setClosedNeighborSet S = G.setClosedNeighborSet (Sum.inl ⁻¹' S) := by
  ext u; simp only [Set.mem_preimage, mem_setClosedNeighborSet]
  refine or_congr_right ⟨fun ⟨z, hzS, hadj⟩ ↦ ?_, fun ⟨v, hvS, hadj⟩ ↦ ?_⟩
  · rcases z with v | v
    · exact ⟨v, hzS, sum_adj_inl.mp hadj⟩
    · simp at hadj
  · exact ⟨.inl v, hvS, sum_adj_inl.mpr hadj⟩

private lemma preimage_inr_setClosedNeighborSet {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    Sum.inr ⁻¹' (G ⊕g H).setClosedNeighborSet S = H.setClosedNeighborSet (Sum.inr ⁻¹' S) := by
  ext w; simp only [Set.mem_preimage, mem_setClosedNeighborSet]
  refine or_congr_right ⟨fun ⟨z, hzS, hadj⟩ ↦ ?_, fun ⟨v, hvS, hadj⟩ ↦ ?_⟩
  · rcases z with v | v
    · simp at hadj
    · exact ⟨v, hzS, sum_adj_inr.mp hadj⟩
  · exact ⟨.inr v, hvS, sum_adj_inr.mpr hadj⟩

/-- A subset `S` is a power dominating set of `G ⊕g H` if and only if its left and right preimages
are power dominating sets of `G` and `H`. -/
@[simp high, grind =]
theorem isPowerDominatingSet_sum_iff {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    (G ⊕g H).IsPowerDominatingSet S ↔
      G.IsPowerDominatingSet (Sum.inl ⁻¹' S) ∧ H.IsPowerDominatingSet (Sum.inr ⁻¹' S) := by
  rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_sum_iff,
    preimage_inl_setClosedNeighborSet, preimage_inr_setClosedNeighborSet,
    isPowerDominatingSet_iff_isZeroForcingSet, isPowerDominatingSet_iff_isZeroForcingSet]

/-- The power domination number is additive over binary disjoint sums of finite graphs:
$\gamma_P(G \oplus H) = \gamma_P(G) + \gamma_P(H)$. -/
theorem powerDomNumber_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).powerDomNumber = G.powerDomNumber + H.powerDomNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hcard₁⟩ := G.exists_isPowerDominatingSet_ncard_eq
    obtain ⟨S₂, hS₂, hcard₂⟩ := H.exists_isPowerDominatingSet_ncard_eq
    let S : Set (V ⊕ W) := Sum.inl '' S₁ ∪ Sum.inr '' S₂
    have hpre₁ : Sum.inl ⁻¹' S = S₁ := by ext x; simp [S]
    have hpre₂ : Sum.inr ⁻¹' S = S₂ := by ext y; simp [S]
    have hS : (G ⊕g H).IsPowerDominatingSet S :=
      (isPowerDominatingSet_sum_iff G H S).mpr ⟨hpre₁ ▸ hS₁, hpre₂ ▸ hS₂⟩
    have hdisj : Disjoint (Sum.inl '' S₁ : Set (V ⊕ W)) (Sum.inr '' S₂) :=
      Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h)
    refine ((G ⊕g H).powerDomNumber_le_of_isPowerDominatingSet hS).trans_eq ?_
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective S₁ Sum.inl_injective,
      Set.ncard_image_of_injective S₂ Sum.inr_injective, hcard₁, hcard₂]
  · obtain ⟨S, hS, hcard⟩ := (G ⊕g H).exists_isPowerDominatingSet_ncard_eq
    obtain ⟨h₁, h₂⟩ := (isPowerDominatingSet_sum_iff G H S).mp hS
    have hS_eq : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
      ext (x | y) <;> simp
    have hdisj :
        Disjoint (Sum.inl '' (Sum.inl ⁻¹' S) : Set (V ⊕ W)) (Sum.inr '' (Sum.inr ⁻¹' S)) :=
      Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h)
    rw [← hcard, hS_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    exact Nat.add_le_add (G.powerDomNumber_le_of_isPowerDominatingSet h₁)
      (H.powerDomNumber_le_of_isPowerDominatingSet h₂)

end DisjointUnions

/-! ### 3. Minimal and Minimum Power Dominating Sets and $\overline{\gamma_P}(G)$ -/

section Parameters

variable {V W : Type*}

/-- A vertex subset `S` of `G` is a **minimal power dominating set** if `S` is a power dominating
set and no proper subset `T ⊂ S` is a power dominating set. -/
def IsMinimalPowerDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsPowerDominatingSet S ∧ ∀ T, T ⊂ S → ¬ G.IsPowerDominatingSet T

lemma isMinimalPowerDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalPowerDominatingSet S =
      (G.IsPowerDominatingSet S ∧ ∀ T, T ⊂ S → ¬ G.IsPowerDominatingSet T) := rfl

@[grind =]
lemma isMinimalPowerDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalPowerDominatingSet S ↔
      G.IsPowerDominatingSet S ∧ ∀ T, T ⊂ S → ¬ G.IsPowerDominatingSet T := Iff.rfl

/-- A set `S` is a minimal power dominating set of `G` if and only if `S` is a power dominating
set and removing any single vertex `v ∈ S` destroys the power dominating property. -/
theorem isMinimalPowerDominatingSet_iff_diff_singleton (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalPowerDominatingSet S ↔
      G.IsPowerDominatingSet S ∧ ∀ v ∈ S, ¬ G.IsPowerDominatingSet (S \ {v}) := by
  refine ⟨fun ⟨hS, hmin⟩ ↦ ⟨hS, fun v hv ↦ hmin (S \ {v})
      ⟨Set.sdiff_subset, Set.not_subset.mpr ⟨v, hv, by simp⟩⟩⟩,
    fun ⟨hS, hdiff⟩ ↦ ⟨hS, fun T hTS hT ↦ ?_⟩⟩
  obtain ⟨v, hvS, hvT⟩ := Set.exists_of_ssubset hTS
  exact hdiff v hvS (hT.mono (Set.subset_sdiff_singleton hTS.subset hvT))

/-- Graph isomorphisms preserve and reflect minimal power dominating sets under direct image. -/
lemma Iso.isMinimalPowerDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsMinimalPowerDominatingSet (e '' S) ↔ G.IsMinimalPowerDominatingSet S := by
  simp only [isMinimalPowerDominatingSet_iff_diff_singleton, e.isPowerDominatingSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hnot := h (e v) (Set.mem_image_of_mem e hv)
    rwa [← Set.image_singleton, ← Set.image_sdiff e.injective,
      e.isPowerDominatingSet_image_iff] at hnot
  · obtain ⟨v, hv, rfl⟩ := hw
    rw [← Set.image_singleton, ← Set.image_sdiff e.injective, e.isPowerDominatingSet_image_iff]
    exact h v hv

/-- A vertex subset `S` of `G` is a **minimum power dominating set** if `S` is a power dominating
set and every power dominating set `T` satisfies `S.ncard ≤ T.ncard`. -/
def IsMinimumPowerDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsPowerDominatingSet S ∧ ∀ T, G.IsPowerDominatingSet T → S.ncard ≤ T.ncard

lemma isMinimumPowerDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMinimumPowerDominatingSet S =
      (G.IsPowerDominatingSet S ∧ ∀ T, G.IsPowerDominatingSet T → S.ncard ≤ T.ncard) := rfl

@[grind =]
lemma isMinimumPowerDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMinimumPowerDominatingSet S ↔
      G.IsPowerDominatingSet S ∧ ∀ T, G.IsPowerDominatingSet T → S.ncard ≤ T.ncard := Iff.rfl

/-- A set `S` is a minimum power dominating set if and only if it is a power dominating set of
cardinality equal to `G.powerDomNumber`. -/
theorem isMinimumPowerDominatingSet_iff_ncard_eq {G : SimpleGraph V} {S : Set V} :
    G.IsMinimumPowerDominatingSet S ↔
      G.IsPowerDominatingSet S ∧ S.ncard = G.powerDomNumber :=
  ⟨fun hS ↦ ⟨hS.1, le_antisymm
      (let ⟨T, hT, hcard⟩ := G.exists_isPowerDominatingSet_ncard_eq; hcard ▸ hS.2 T hT)
      (G.powerDomNumber_le_of_isPowerDominatingSet hS.1)⟩,
    fun ⟨hS, hcard⟩ ↦
      ⟨hS, fun _ hT ↦ hcard.symm ▸ G.powerDomNumber_le_of_isPowerDominatingSet hT⟩⟩

/-- Every graph admits a minimum power dominating set. -/
theorem exists_isMinimumPowerDominatingSet (G : SimpleGraph V) :
    ∃ S : Set V, G.IsMinimumPowerDominatingSet S :=
  let ⟨S, hS, hcard⟩ := G.exists_isPowerDominatingSet_ncard_eq
  ⟨S, isMinimumPowerDominatingSet_iff_ncard_eq.mpr ⟨hS, hcard⟩⟩

/-- Graph isomorphisms preserve and reflect minimum power dominating sets under direct image. -/
lemma Iso.isMinimumPowerDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsMinimumPowerDominatingSet (e '' S) ↔ G.IsMinimumPowerDominatingSet S := by
  rw [isMinimumPowerDominatingSet_iff_ncard_eq, isMinimumPowerDominatingSet_iff_ncard_eq,
    e.isPowerDominatingSet_image_iff, Set.ncard_image_of_injective S e.injective,
    e.powerDomNumber_eq]

/-- Every minimum power dominating set in a finite graph is an inclusion-minimal power dominating
set. -/
theorem IsMinimumPowerDominatingSet.isMinimalPowerDominatingSet [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsMinimumPowerDominatingSet S) :
    G.IsMinimalPowerDominatingSet S :=
  ⟨hS.1, fun T hTS hT ↦
    absurd (hS.2 T hT) (not_le_of_gt (Set.ncard_lt_ncard hTS (Set.toFinite S)))⟩

/-- Every power dominating set in a finite graph contains an inclusion-minimal power dominating
subset. -/
theorem IsPowerDominatingSet.exists_subset_isMinimalPowerDominatingSet [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsPowerDominatingSet S) :
    ∃ T, T ⊆ S ∧ G.IsMinimalPowerDominatingSet T := by
  generalize hn : S.ncard = n
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hmin : G.IsMinimalPowerDominatingSet S
    · exact ⟨S, Set.Subset.rfl, hmin⟩
    · rw [isMinimalPowerDominatingSet_iff, not_and, not_forall] at hmin
      obtain ⟨T, hTS⟩ := hmin hS; rw [not_imp, not_not] at hTS
      obtain ⟨U, hUT, hU⟩ := ih T.ncard (hn ▸ Set.ncard_lt_ncard hTS.1 (Set.toFinite S)) hTS.2 rfl
      exact ⟨U, hUT.trans hTS.1.subset, hU⟩

/-- The **upper power domination number** $\overline{\gamma_P}(G)$ of a graph `G`: the maximum
cardinality of an inclusion-minimal power dominating set of `G` (meaningful for `[Finite V]`,
where `Set.ncard` agrees with finite cardinality). -/
noncomputable def upperPowerDomNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, G.IsMinimalPowerDominatingSet S ∧ S.ncard = k}

lemma upperPowerDomNumber_def (G : SimpleGraph V) :
    G.upperPowerDomNumber =
      sSup {k : ℕ | ∃ S : Set V, G.IsMinimalPowerDominatingSet S ∧ S.ncard = k} := rfl

lemma bddAbove_minimalPowerDominating_ncard [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : Set V, G.IsMinimalPowerDominatingSet S ∧ S.ncard = k} :=
  ⟨Nat.card V, fun _ ⟨S, _, hk⟩ ↦
    hk ▸ (Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)).trans_eq (Set.ncard_univ V)⟩

/-- Every minimal power dominating set in a finite graph has cardinality at most
`SimpleGraph.upperPowerDomNumber`. -/
lemma IsMinimalPowerDominatingSet.ncard_le_upperPowerDomNumber [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsMinimalPowerDominatingSet S) :
    S.ncard ≤ G.upperPowerDomNumber :=
  le_csSup G.bddAbove_minimalPowerDominating_ncard ⟨S, hS, rfl⟩

/-- Every finite graph admits a minimal power dominating set attaining
`SimpleGraph.upperPowerDomNumber`. -/
theorem exists_isMinimalPowerDominatingSet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsMinimalPowerDominatingSet S ∧ S.ncard = G.upperPowerDomNumber :=
  let ⟨S₀, _, hS₀⟩ := G.isPowerDominatingSet_univ.exists_subset_isMinimalPowerDominatingSet
  Nat.sSup_mem (s := {k : ℕ | ∃ S : Set V, G.IsMinimalPowerDominatingSet S ∧ S.ncard = k})
    ⟨S₀.ncard, S₀, hS₀, rfl⟩ G.bddAbove_minimalPowerDominating_ncard

/-- Upper-bound characterization of `SimpleGraph.upperPowerDomNumber` on finite graphs. -/
lemma upperPowerDomNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.upperPowerDomNumber ≤ k ↔
      ∀ S : Set V, G.IsMinimalPowerDominatingSet S → S.ncard ≤ k :=
  ⟨fun hk _ hS ↦ hS.ncard_le_upperPowerDomNumber.trans hk, fun h ↦
    let ⟨S₀, _, hS₀⟩ := G.isPowerDominatingSet_univ.exists_subset_isMinimalPowerDominatingSet
    csSup_le ⟨S₀.ncard, S₀, hS₀, rfl⟩ fun _ ⟨S, hS, hm⟩ ↦ hm ▸ h S hS⟩

/-- On any finite graph, $\gamma_P(G) \le \overline{\gamma_P}(G)$. -/
theorem powerDomNumber_le_upperPowerDomNumber [Finite V] (G : SimpleGraph V) :
    G.powerDomNumber ≤ G.upperPowerDomNumber := by
  obtain ⟨S, hS⟩ := G.exists_isMinimumPowerDominatingSet
  exact (isMinimumPowerDominatingSet_iff_ncard_eq.mp hS).2 ▸
    hS.isMinimalPowerDominatingSet.ncard_le_upperPowerDomNumber

/-- On any finite graph, $\overline{\gamma_P}(G) \le |V(G)|$. -/
lemma upperPowerDomNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.upperPowerDomNumber ≤ Nat.card V :=
  G.upperPowerDomNumber_le_iff.mpr fun S _ ↦
    (Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)).trans_eq (Set.ncard_univ V)

/-- Graph isomorphisms preserve `SimpleGraph.upperPowerDomNumber`. -/
lemma Iso.upperPowerDomNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.upperPowerDomNumber = H.upperPowerDomNumber := by
  rw [upperPowerDomNumber_def, upperPowerDomNumber_def]; congr 1; ext k
  exact ⟨fun ⟨S, hS, hk⟩ ↦ ⟨e '' S, (e.isMinimalPowerDominatingSet_image_iff S).mpr hS,
      (Set.ncard_image_of_injective S e.injective).trans hk⟩,
    fun ⟨T, hT, hk⟩ ↦ ⟨e.symm '' T, (e.symm.isMinimalPowerDominatingSet_image_iff T).mpr hT,
      (Set.ncard_image_of_injective T e.symm.injective).trans hk⟩⟩

end Parameters

/-! ### 4. Standard Evaluations, Witnesses, and Minimal Dominating Vertex Inclusion -/

section Evaluations

variable {V : Type*}

/-- On the edgeless graph `⊥`, a vertex set `S` is a power dominating set if and only if
`S = Set.univ`. -/
theorem isPowerDominatingSet_bot_iff (S : Set V) :
    (⊥ : SimpleGraph V).IsPowerDominatingSet S ↔ S = Set.univ := by
  have hnbhd : (⊥ : SimpleGraph V).setClosedNeighborSet S = S := by ext v; simp
  have hstalled : (⊥ : SimpleGraph V).IsStalledZeroForcingSet S :=
    ((⊥ : SimpleGraph V).isStalledZeroForcingSet_iff_forall_not_zeroForces S).mpr
      fun _ _ hf ↦ hf.2.2.1
  rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff, hnbhd,
    ((⊥ : SimpleGraph V).isStalledZeroForcingSet_iff_zeroForcingClosure_eq S).mp hstalled]

/-- The edgeless graph on any vertex type `V` has power domination number `Nat.card V`. -/
theorem powerDomNumber_bot :
    (⊥ : SimpleGraph V).powerDomNumber = Nat.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).powerDomNumber_le_natCard ?_
  obtain ⟨S, hS, hcard⟩ := (⊥ : SimpleGraph V).exists_isPowerDominatingSet_ncard_eq
  rw [← hcard, (isPowerDominatingSet_bot_iff S).mp hS, Set.ncard_univ]

/-- The edgeless graph on a finite vertex type `V` has upper power domination number
`Nat.card V`. -/
theorem upperPowerDomNumber_bot [Finite V] :
    (⊥ : SimpleGraph V).upperPowerDomNumber = Nat.card V :=
  le_antisymm (⊥ : SimpleGraph V).upperPowerDomNumber_le_natCard
    ((powerDomNumber_bot (V := V)).symm.trans_le
      (⊥ : SimpleGraph V).powerDomNumber_le_upperPowerDomNumber)

/-- On a nonempty complete graph `⊤`, a vertex set `S` is a power dominating set if and only if
`S` is nonempty. -/
theorem isPowerDominatingSet_top_iff [Nonempty V] (S : Set V) :
    (⊤ : SimpleGraph V).IsPowerDominatingSet S ↔ S.Nonempty := by
  refine ⟨fun hS ↦ Set.nonempty_iff_ne_empty.mpr fun hempty ↦
      not_isEmpty_of_nonempty V (((⊤ : SimpleGraph V).isPowerDominatingSet_empty_iff).mp
        (hempty ▸ hS)),
    fun ⟨v, hv⟩ ↦ ?_⟩
  have hdom : (⊤ : SimpleGraph V).IsDominatingSet ({v} : Set V) :=
    ((⊤ : SimpleGraph V).isDominatingSet_iff_setClosedNeighborSet_eq_univ {v}).mpr <| by
      rw [setClosedNeighborSet_singleton, closedNeighborSet_top]
  exact hdom.isPowerDominatingSet.mono (Set.singleton_subset_iff.mpr hv)

/-- Every nonempty finite complete graph has power domination number `1`. -/
theorem powerDomNumber_top [Finite V] [Nonempty V] :
    (⊤ : SimpleGraph V).powerDomNumber = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_powerDomNumber
  simpa using (⊤ : SimpleGraph V).powerDomNumber_le_of_isPowerDominatingSet
    ((isPowerDominatingSet_top_iff {v}).mpr (Set.singleton_nonempty v))

/-- Every nonempty finite complete graph has upper power domination number `1`. -/
theorem upperPowerDomNumber_top [Finite V] [Nonempty V] :
    (⊤ : SimpleGraph V).upperPowerDomNumber = 1 := by
  refine le_antisymm ((⊤ : SimpleGraph V).upperPowerDomNumber_le_iff.mpr fun S hS ↦ ?_)
    ((powerDomNumber_top (V := V)).symm.trans_le
      (⊤ : SimpleGraph V).powerDomNumber_le_upperPowerDomNumber)
  obtain ⟨v, hv⟩ := (isPowerDominatingSet_top_iff S).mp hS.1
  have hsub : ({v} : Set V) ⊆ S := Set.singleton_subset_iff.mpr hv
  have heq : ({v} : Set V) = S := hsub.eq_of_not_ssubset fun hssub ↦
    hS.2 {v} hssub ((isPowerDominatingSet_top_iff {v}).mpr (Set.singleton_nonempty v))
  rw [← heq, Set.ncard_singleton]

/-- Every nonempty path graph `pathGraph n` (`1 ≤ n`) has power domination number `1`. -/
theorem powerDomNumber_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).powerDomNumber = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact le_antisymm
    ((pathGraph n).powerDomNumber_le_zeroForcingNumber.trans_eq
      (zeroForcingNumber_pathGraph hn))
    (pathGraph n).one_le_powerDomNumber

/-- In any star graph `starGraph c`, the singleton `{c}` containing the center is a power
dominating set. -/
theorem isPowerDominatingSet_starGraph_center (c : V) :
    (starGraph c).IsPowerDominatingSet ({c} : Set V) := by
  have hdom : (starGraph c).IsDominatingSet ({c} : Set V) :=
    isDominatingSet_iff.mpr fun u ↦ by
      by_cases huc : u = c
      · exact Or.inl huc
      · exact Or.inr ⟨c, Set.mem_singleton c, starGraph_center_adj' (Ne.symm huc)⟩
  exact hdom.isPowerDominatingSet

/-- Every finite star graph `starGraph c` has power domination number `1`. -/
private theorem powerDomNumber_starGraph [Finite V] (c : V) :
    (starGraph c).powerDomNumber = 1 := by
  have : Nonempty V := ⟨c⟩
  refine le_antisymm ?_ (starGraph c).one_le_powerDomNumber
  simpa using (starGraph c).powerDomNumber_le_of_isPowerDominatingSet
    (isPowerDominatingSet_starGraph_center c)

/-- On the claw $K_{1,3}$ (`starGraph (none : Option (Fin 3))`), a single leaf `{some 0}` is not
a power dominating set (its closed neighborhood `{some 0, none}` stalls because the center `none`
still has two uncolored leaf neighbors `some 1` and `some 2`). -/
theorem not_isPowerDominatingSet_starGraph_three_leaf :
    ¬ (starGraph (none : Option (Fin 3))).IsPowerDominatingSet
        ({some 0} : Set (Option (Fin 3))) := by
  rw [isPowerDominatingSet_iff_isZeroForcingSet]
  let G := starGraph (none : Option (Fin 3))
  let B : Set (Option (Fin 3)) := G.setClosedNeighborSet {some 0}
  have h1 : some 1 ∉ B := by simp [B, G, starGraph_adj]
  have h2 : some 2 ∉ B := by simp [B, G, starGraph_adj]
  have hstalled : G.IsStalledZeroForcingSet B := by
    rw [isStalledZeroForcingSet_iff_two_uncolored_neighbors]
    rintro (_ | _) _
    · exact Or.inr ⟨some 1, some 2, by decide, h1, h2,
        starGraph_center_adj (by decide), starGraph_center_adj (by decide)⟩
    · refine Or.inl fun w hadj ↦ ?_
      have hwn : w = none := ((starGraph_adj.mp hadj).2).resolve_left (by simp)
      subst hwn
      exact (G.mem_setClosedNeighborSet {some 0} none).mpr
        (Or.inr ⟨some 0, Set.mem_singleton _, starGraph_center_adj' (by decide)⟩)
  exact hstalled.isFailedZeroForcingSet_of_ne_univ fun huniv ↦ h1 (huniv ▸ Set.mem_univ _)

/-- Every vertex `v` of a finite graph `G` belongs to at least one inclusion-minimal dominating set
of `G` (constructed by greedily extending `{v}` to a maximal independent set). -/
theorem exists_isMinimalDominatingSet_mem [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ S : Set V, G.IsDominatingSet S ∧ (∀ T, T ⊂ S → ¬ G.IsDominatingSet T) ∧ v ∈ S := by
  have hind : ∀ (m : ℕ) (I : Set V), G.IsIndepSet I → v ∈ I → (Iᶜ : Set V).ncard = m →
      ∃ S : Set V, G.IsIndepSet S ∧ G.IsDominatingSet S ∧ v ∈ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro I hI hvI hm
      by_cases hdom : G.IsDominatingSet I
      · exact ⟨I, hI, hdom, hvI⟩
      · rw [isDominatingSet_iff] at hdom
        push Not at hdom
        obtain ⟨w, hwI, hwnadj⟩ := hdom
        let I' : Set V := insert w I
        have hI' : G.IsIndepSet I' := by
          intro x hx y hy hxy
          rcases Set.mem_insert_iff.mp hx with rfl | hxI <;>
            rcases Set.mem_insert_iff.mp hy with rfl | hyI
          · exact absurd rfl hxy
          · exact hwnadj y hyI
          · exact fun hadj ↦ hwnadj x hxI hadj.symm
          · exact hI hxI hyI hxy
        have hssub : (I'ᶜ : Set V) ⊂ (Iᶜ : Set V) :=
          ⟨Set.compl_subset_compl.mpr (Set.subset_insert w I),
            fun hsub ↦ hsub hwI (Set.mem_insert w I)⟩
        have hlt : (I'ᶜ : Set V).ncard < m :=
          hm ▸ Set.ncard_lt_ncard hssub (Set.toFinite _)
        exact ih _ hlt I' hI' (Set.mem_insert_of_mem w hvI) rfl
  obtain ⟨S, hSindep, hSdom, hvS⟩ :=
    hind (({v}ᶜ : Set V).ncard) {v} (Set.pairwise_singleton _ _) (Set.mem_singleton v) rfl
  refine ⟨S, hSdom, fun T hTS hTdom ↦ ?_, hvS⟩
  obtain ⟨u, huS, huT⟩ := Set.exists_of_ssubset hTS
  obtain ⟨z, hzT, hadj⟩ := (isDominatingSet_iff.mp hTdom u).resolve_left huT
  exact hSindep huS (hTS.subset hzT) (G.ne_of_adj hadj) hadj

end Evaluations

end SimpleGraph
