module

public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Twin

/-!
# Fault-Tolerant Metric Dimension, Edge Metric Dimension, and Twin Bounds

This module extends `PaperLib.Combinatorics.SimpleGraph.MetricDimension` with metric bases,
fault-tolerant metric generators and dimension, edge metric generators and dimension,
fault-tolerant edge metric generators and dimension, the bipartite metric-to-edge-metric domination
theorems of Kelenc--Toshi--Škrekovski--Yero, and twin equivalence classes with their metric and
edge-metric dimension bounds.

## Main declarations

* `SimpleGraph.IsMetricBasis`, `SimpleGraph.exists_isMetricBasis`,
  `SimpleGraph.IsMetricBasis.ncard_le_of_isMetricGenerator`.
* `SimpleGraph.IsFaultTolerantMetricGenerator`, `SimpleGraph.faultTolerantMetricDim`,
  `SimpleGraph.IsFaultTolerantMetricBasis`, `SimpleGraph.exists_isFaultTolerantMetricBasis`,
  `SimpleGraph.IsFaultTolerantMetricBasis.ncard_le_of_isFaultTolerantMetricGenerator`,
  `SimpleGraph.isFaultTolerantMetricGenerator_iff_exists_two`,
  `SimpleGraph.metricDim_add_one_le_faultTolerantMetricDim`.
* `SimpleGraph.IsEdgeMetricGenerator`, `SimpleGraph.edgeMetricDim`,
  `SimpleGraph.IsEdgeMetricBasis`, `SimpleGraph.exists_isEdgeMetricBasis`,
  `SimpleGraph.IsEdgeMetricBasis.ncard_le_of_isEdgeMetricGenerator`,
  `SimpleGraph.edgeMetricDim_le_mixedMetricDim`,
  `SimpleGraph.edgeMetricDim_eq_zero_of_subsingleton_edgeSet`,
  `SimpleGraph.one_le_edgeMetricDim_of_nontrivial_edgeSet`.
* `SimpleGraph.IsFaultTolerantEdgeMetricGenerator`, `SimpleGraph.faultTolerantEdgeMetricDim`,
  `SimpleGraph.IsFaultTolerantEdgeMetricBasis`,
  `SimpleGraph.exists_isFaultTolerantEdgeMetricBasis`,
  `SimpleGraph.IsFaultTolerantEdgeMetricBasis.ncard_le_of_isFaultTolerantEdgeMetricGenerator`,
  `SimpleGraph.isFaultTolerantEdgeMetricGenerator_iff_exists_two`,
  `SimpleGraph.edgeMetricDim_add_one_le_faultTolerantEdgeMetricDim`.
* `SimpleGraph.Connected.isEdgeMetricGenerator_of_isBipartite`,
  `SimpleGraph.Connected.isFaultTolerantEdgeMetricGenerator_of_isBipartite`,
  `SimpleGraph.Connected.edgeMetricDim_le_metricDim_of_isBipartite`,
  `SimpleGraph.Connected.faultTolerantEdgeMetricDim_le_faultTolerantMetricDim_of_isBipartite`.
* `SimpleGraph.IsTwin`,
  `SimpleGraph.twinSwapIso`, `SimpleGraph.IsTwinVertex`, `SimpleGraph.twinVertices`,
  `SimpleGraph.twinSetoid`, `SimpleGraph.IsTwinSet`, `SimpleGraph.twinSets`,
  `SimpleGraph.isTwinSet_iff_maximal`, `SimpleGraph.pairwiseDisjoint_twinSets`,
  `SimpleGraph.sUnion_twinSets`, `SimpleGraph.CliqueFree.isTwin_iff_isFalseTwin`.
* `SimpleGraph.ncard_twinVertices_sub_ncard_twinSets_le_metricDim`,
  `SimpleGraph.ncard_twinVertices_le_faultTolerantMetricDim`,
  `SimpleGraph.faultTolerantMetricDim_eq_two_mul_of_forall_ncard_eq_two`,
  `SimpleGraph.Connected.exists_common_neighbor_of_isTwin`,
  `SimpleGraph.Connected.ncard_twinVertices_sub_ncard_twinSets_le_edgeMetricDim`,
  `SimpleGraph.Connected.ncard_twinVertices_le_faultTolerantEdgeMetricDim`.
* Witnesses: `SimpleGraph.completeGraph_fin_two_witness`, `SimpleGraph.starGraph_fin_four_witness`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Metric Bases, Fault-Tolerant Metric Dimension, and Edge Metric Dimension -/

section MetricAndEdgeMetric

variable {V W : Type*}

private lemma ft_iff_exists_two {α : Type*} {d : V → α → ℕ∞} {F : Set V} :
    ((∀ ⦃x y : α⦄, x ≠ y → ∃ v ∈ F, d v x ≠ d v y) ∧
        ∀ u ∈ F, ∀ ⦃x y : α⦄, x ≠ y → ∃ v ∈ F \ {u}, d v x ≠ d v y) ↔
      ∀ ⦃x y : α⦄, x ≠ y → ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧ d u x ≠ d u y ∧ d v x ≠ d v y := by
  refine ⟨fun ⟨h1, h2⟩ x y hxy ↦ ?_, fun htwo ↦ ⟨fun x y hxy ↦ ?_, fun w _ x y hxy ↦ ?_⟩⟩
  · obtain ⟨u, huF, hu⟩ := h1 hxy; obtain ⟨v, ⟨hvF, hvu⟩, hv⟩ := h2 u huF hxy
    exact ⟨u, huF, v, hvF, Ne.symm hvu, hu, hv⟩
  · obtain ⟨u, huF, -, -, -, hu, -⟩ := htwo hxy; exact ⟨u, huF, hu⟩
  · obtain ⟨u, huF, v, hvF, huv, hu, hv⟩ := htwo hxy
    by_cases huw : u = w
    · exact ⟨v, ⟨hvF, fun h ↦ huv (huw.trans h.symm)⟩, hv⟩
    · exact ⟨u, ⟨huF, huw⟩, hu⟩

private lemma ft_mono {α : Type*} {d : V → α → ℕ∞} {F T : Set V} (hFT : F ⊆ T)
    (hF : (∀ ⦃x y : α⦄, x ≠ y → ∃ v ∈ F, d v x ≠ d v y) ∧
      ∀ u ∈ F, ∀ ⦃x y : α⦄, x ≠ y → ∃ v ∈ F \ {u}, d v x ≠ d v y) :
    (∀ ⦃x y : α⦄, x ≠ y → ∃ v ∈ T, d v x ≠ d v y) ∧
      ∀ u ∈ T, ∀ ⦃x y : α⦄, x ≠ y → ∃ v ∈ T \ {u}, d v x ≠ d v y := by
  rw [ft_iff_exists_two] at hF ⊢
  intro x y hxy; obtain ⟨u, huF, v, hvF, huv, hu, hv⟩ := hF hxy
  exact ⟨u, hFT huF, v, hFT hvF, huv, hu, hv⟩

private lemma ft_connected_iff_exists_two_dist {α : Type*} (ed : V → α → ℕ∞) (nd : V → α → ℕ)
    (hcast : ∀ v x, (nd v x : ℕ∞) = ed v x) {F : Set V} :
    ((∀ ⦃x y : α⦄, x ≠ y → ∃ v ∈ F, ed v x ≠ ed v y) ∧
        ∀ u ∈ F, ∀ ⦃x y : α⦄, x ≠ y → ∃ v ∈ F \ {u}, ed v x ≠ ed v y) ↔
      ∀ ⦃x y : α⦄, x ≠ y → ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧ nd u x ≠ nd u y ∧ nd v x ≠ nd v y := by
  rw [ft_iff_exists_two]
  refine forall₃_congr fun x y _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
    exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_ <;>
    rw [← hcast, ← hcast, Nat.cast_injective.ne_iff]

private lemma exists_finset_card_eq_sInf [Finite V] {P : Set V → Prop} (huniv : P Set.univ) :
    ∃ S : Finset V, S.card = sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ P (S : Set V)} ∧
      P (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset V, S.card = k ∧ P (S : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using huniv⟩

private lemma iso_dim_sInf_eq {P : Set V → Prop} {Q : Set W → Prop} (f : V ≃ W)
    (hiff : ∀ S : Set V, Q (f '' S) ↔ P S) :
    sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ P (S : Set V)} =
      sInf {k : ℕ | ∃ T : Finset W, T.card = k ∧ Q (T : Set W)} := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact (hiff S).mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective, ?_⟩
    rw [Finset.coe_image, ← hiff, ← Set.image_comp]; simpa using hT

private lemma iso_ft_iff {P : Set V → Prop} {Q : Set W → Prop} (f : V ≃ W)
    (hiff : ∀ S : Set V, Q (f '' S) ↔ P S) (F : Set V) :
    (Q (f '' F) ∧ ∀ w ∈ f '' F, Q ((f '' F) \ {w})) ↔ (P F ∧ ∀ u ∈ F, P (F \ {u})) := by
  simp only [hiff, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr Iff.rfl (forall₂_congr fun u _ ↦ ?_)
  rw [← Set.image_singleton, ← Set.image_sdiff f.injective, hiff]

private lemma iso_basis_iff {P : Set V → Prop} {Q : Set W → Prop} (f : V ≃ W)
    (hiff : ∀ S : Set V, Q (f '' S) ↔ P S) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (S : Set V) :
    ((f '' S).Finite ∧ Q (f '' S) ∧ (f '' S).ncard = d₂) ↔ (S.Finite ∧ P S ∧ S.ncard = d₁) := by
  simp [Set.finite_image_iff f.injective.injOn, hiff,
    Set.ncard_image_of_injective S f.injective, hd]

/-- A vertex subset `S` is a *metric basis* of `G` if `S` is finite, is a metric generator of
`G`, and satisfies `S.ncard = G.metricDim`. -/
def IsMetricBasis (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Finite ∧ G.IsMetricGenerator S ∧ S.ncard = G.metricDim
theorem isMetricBasis_def (G : SimpleGraph V) (S : Set V) :
    G.IsMetricBasis S ↔ S.Finite ∧ G.IsMetricGenerator S ∧ S.ncard = G.metricDim := Iff.rfl
@[grind =] theorem isMetricBasis_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMetricBasis S ↔ S.Finite ∧ G.IsMetricGenerator S ∧ S.ncard = G.metricDim := Iff.rfl

theorem isMetricBasis_coe_finset_iff {G : SimpleGraph V} {S : Finset V} :
    G.IsMetricBasis (S : Set V) ↔ G.IsMetricGenerator (S : Set V) ∧ S.card = G.metricDim := by
  simp [isMetricBasis_def, S.finite_toSet]

/-- Every finite simple graph admits a metric basis. -/
theorem exists_isMetricBasis [Finite V] (G : SimpleGraph V) : ∃ S : Set V, G.IsMetricBasis S :=
  let ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  ⟨S, isMetricBasis_coe_finset_iff.mpr ⟨hS, hcard⟩⟩

/-- Any finite metric generator has cardinality at least that of any metric basis. -/
theorem IsMetricBasis.ncard_le_of_isMetricGenerator {G : SimpleGraph V} {S T : Set V}
    (hS : G.IsMetricBasis S) (hT_fin : T.Finite) (hT : G.IsMetricGenerator T) :
    S.ncard ≤ T.ncard := by
  rw [hS.2.2, ← hT_fin.coe_toFinset, Set.ncard_coe_finset]
  exact metricDim_le_of_isMetricGenerator (by simpa using hT)

theorem Iso.isMetricBasis_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {S : Set V} :
    H.IsMetricBasis (f '' S) ↔ G.IsMetricBasis S :=
  iso_basis_iff f.toEquiv (fun _ ↦ f.isMetricGenerator_iff) f.metricDim_eq S

/-- A vertex subset `F` is a *fault-tolerant metric generator* of `G` if `F` is a metric generator
and `F \ {u}` remains a metric generator for every `u ∈ F`. -/
def IsFaultTolerantMetricGenerator (G : SimpleGraph V) (F : Set V) : Prop :=
  G.IsMetricGenerator F ∧ ∀ u ∈ F, G.IsMetricGenerator (F \ {u})
theorem isFaultTolerantMetricGenerator_def (G : SimpleGraph V) (F : Set V) :
    G.IsFaultTolerantMetricGenerator F ↔
      G.IsMetricGenerator F ∧ ∀ u ∈ F, G.IsMetricGenerator (F \ {u}) := Iff.rfl
@[grind =] theorem isFaultTolerantMetricGenerator_iff (G : SimpleGraph V) (F : Set V) :
    G.IsFaultTolerantMetricGenerator F ↔
      G.IsMetricGenerator F ∧ ∀ u ∈ F, G.IsMetricGenerator (F \ {u}) := Iff.rfl

/-- Unconditional two-witness characterization of fault-tolerant metric generators. -/
theorem isFaultTolerantMetricGenerator_iff_exists_two (G : SimpleGraph V) (F : Set V) :
    G.IsFaultTolerantMetricGenerator F ↔
      ∀ ⦃x y : V⦄, x ≠ y →
        ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧ G.edist u x ≠ G.edist u y ∧ G.edist v x ≠ G.edist v y := by
  simpa only [isFaultTolerantMetricGenerator_def, isMetricGenerator_def] using ft_iff_exists_two

theorem Connected.isFaultTolerantMetricGenerator_iff_dist {G : SimpleGraph V}
    (hconn : G.Connected) (F : Set V) :
    G.IsFaultTolerantMetricGenerator F ↔
      (∀ ⦃x y : V⦄, x ≠ y → ∃ v ∈ F, G.dist v x ≠ G.dist v y) ∧
        ∀ u ∈ F, ∀ ⦃x y : V⦄, x ≠ y → ∃ v ∈ F \ {u}, G.dist v x ≠ G.dist v y := by
  simp only [isFaultTolerantMetricGenerator_def, hconn.isMetricGenerator_iff_dist]

theorem Connected.isFaultTolerantMetricGenerator_iff_exists_two_dist {G : SimpleGraph V}
    (hconn : G.Connected) (F : Set V) :
    G.IsFaultTolerantMetricGenerator F ↔
      ∀ ⦃x y : V⦄, x ≠ y →
        ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧ G.dist u x ≠ G.dist u y ∧ G.dist v x ≠ G.dist v y :=
  ft_connected_iff_exists_two_dist G.edist G.dist (fun v x ↦ (hconn v x).coe_dist_eq_edist)

/-- Every fault-tolerant metric generator is a metric generator. -/
theorem IsFaultTolerantMetricGenerator.isMetricGenerator {G : SimpleGraph V} {F : Set V}
    (hF : G.IsFaultTolerantMetricGenerator F) : G.IsMetricGenerator F := hF.1

/-- Any superset of a fault-tolerant metric generator is a fault-tolerant metric generator. -/
theorem IsFaultTolerantMetricGenerator.mono {G : SimpleGraph V} {F T : Set V} (hFT : F ⊆ T)
    (hF : G.IsFaultTolerantMetricGenerator F) : G.IsFaultTolerantMetricGenerator T :=
  ft_mono hFT hF

/-- The full vertex set `Set.univ` is always a fault-tolerant metric generator. -/
theorem isFaultTolerantMetricGenerator_univ (G : SimpleGraph V) :
    G.IsFaultTolerantMetricGenerator (Set.univ : Set V) := by
  rw [isFaultTolerantMetricGenerator_iff_exists_two]
  intro x y hxy
  exact ⟨x, Set.mem_univ x, y, Set.mem_univ y, hxy,
    by rw [edist_self]; exact (edist_pos_of_ne hxy).ne,
    by rw [edist_self]; exact (edist_pos_of_ne hxy.symm).ne.symm⟩

/-- The *fault-tolerant metric dimension* `G.faultTolerantMetricDim` of a simple graph `G`. -/
noncomputable def faultTolerantMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset V, F.card = k ∧ G.IsFaultTolerantMetricGenerator (F : Set V)}
theorem faultTolerantMetricDim_def (G : SimpleGraph V) :
    G.faultTolerantMetricDim =
      sInf {k : ℕ | ∃ F : Finset V, F.card = k ∧ G.IsFaultTolerantMetricGenerator (F : Set V)} :=
  rfl

/-- A vertex subset `F` is a *fault-tolerant metric basis* of `G` if `F` is finite, is a
fault-tolerant metric generator, and satisfies `F.ncard = G.faultTolerantMetricDim`. -/
def IsFaultTolerantMetricBasis (G : SimpleGraph V) (F : Set V) : Prop :=
  F.Finite ∧ G.IsFaultTolerantMetricGenerator F ∧ F.ncard = G.faultTolerantMetricDim
theorem isFaultTolerantMetricBasis_def (G : SimpleGraph V) (F : Set V) :
    G.IsFaultTolerantMetricBasis F ↔
      F.Finite ∧ G.IsFaultTolerantMetricGenerator F ∧ F.ncard = G.faultTolerantMetricDim := Iff.rfl
@[grind =] theorem isFaultTolerantMetricBasis_iff (G : SimpleGraph V) (F : Set V) :
    G.IsFaultTolerantMetricBasis F ↔
      F.Finite ∧ G.IsFaultTolerantMetricGenerator F ∧ F.ncard = G.faultTolerantMetricDim := Iff.rfl

theorem isFaultTolerantMetricBasis_coe_finset_iff {G : SimpleGraph V} {F : Finset V} :
    G.IsFaultTolerantMetricBasis (F : Set V) ↔
      G.IsFaultTolerantMetricGenerator (F : Set V) ∧ F.card = G.faultTolerantMetricDim := by
  simp [isFaultTolerantMetricBasis_def, F.finite_toSet]

/-- Every finite graph admits a finite fault-tolerant metric generator of cardinality
`G.faultTolerantMetricDim`. -/
theorem exists_finset_card_eq_faultTolerantMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ F : Finset V,
      F.card = G.faultTolerantMetricDim ∧ G.IsFaultTolerantMetricGenerator (F : Set V) :=
  exists_finset_card_eq_sInf G.isFaultTolerantMetricGenerator_univ
/-- Any finite fault-tolerant metric generator `F` satisfies `G.faultTolerantMetricDim ≤ F.card`. -/
theorem faultTolerantMetricDim_le_of_isFaultTolerantMetricGenerator {G : SimpleGraph V}
    {F : Finset V} (hF : G.IsFaultTolerantMetricGenerator (F : Set V)) :
    G.faultTolerantMetricDim ≤ F.card := Nat.sInf_le ⟨F, rfl, hF⟩
/-- The fault-tolerant metric dimension of a finite graph is at most `Fintype.card V`. -/
theorem faultTolerantMetricDim_le_card [Fintype V] (G : SimpleGraph V) :
    G.faultTolerantMetricDim ≤ Fintype.card V :=
  (faultTolerantMetricDim_le_of_isFaultTolerantMetricGenerator (F := Finset.univ)
    (by simpa using G.isFaultTolerantMetricGenerator_univ)).trans_eq Finset.card_univ
/-- On any finite nontrivial simple graph, `G.metricDim + 1 ≤ G.faultTolerantMetricDim`. -/
theorem metricDim_add_one_le_faultTolerantMetricDim [Finite V] [Nontrivial V]
    (G : SimpleGraph V) : G.metricDim + 1 ≤ G.faultTolerantMetricDim := by
  classical
  obtain ⟨F, hcard, hF⟩ := G.exists_finset_card_eq_faultTolerantMetricDim
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V; obtain ⟨u, huF, -⟩ := hF.1 hxy
  have hle : G.metricDim ≤ (F.erase u).card :=
    metricDim_le_of_isMetricGenerator (by rw [Finset.coe_erase]; exact hF.2 u huF)
  have hce : (F.erase u).card + 1 = F.card := Finset.card_erase_add_one huF
  omega
/-- Every finite nontrivial simple graph has fault-tolerant metric dimension at least `2`. -/
theorem two_le_faultTolerantMetricDim_of_nontrivial [Finite V] [Nontrivial V]
    (G : SimpleGraph V) : 2 ≤ G.faultTolerantMetricDim :=
  (Nat.succ_le_succ (one_le_metricDim_of_nontrivial G)).trans
    (metricDim_add_one_le_faultTolerantMetricDim G)
theorem Iso.isFaultTolerantMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {F : Set V} :
    H.IsFaultTolerantMetricGenerator (f '' F) ↔ G.IsFaultTolerantMetricGenerator F :=
  iso_ft_iff f.toEquiv (fun _ ↦ f.isMetricGenerator_iff) F
/-- Graph isomorphisms preserve fault-tolerant metric dimension. -/
theorem Iso.faultTolerantMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.faultTolerantMetricDim = H.faultTolerantMetricDim :=
  iso_dim_sInf_eq f.toEquiv (fun _ ↦ f.isFaultTolerantMetricGenerator_iff)
theorem Iso.isFaultTolerantMetricBasis_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {F : Set V} :
    H.IsFaultTolerantMetricBasis (f '' F) ↔ G.IsFaultTolerantMetricBasis F :=
  iso_basis_iff f.toEquiv (fun _ ↦ f.isFaultTolerantMetricGenerator_iff)
    f.faultTolerantMetricDim_eq F

/-- A vertex subset `S` is an *edge metric generator* of `G` if every pair of distinct edges
`e₁ ≠ e₂` in `G.edgeSet` is distinguished by `G.edgeEDist v` for some `v ∈ S`. -/
def IsEdgeMetricGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → ∃ v ∈ S, G.edgeEDist v e₁.1 ≠ G.edgeEDist v e₂.1
theorem isEdgeMetricGenerator_def (G : SimpleGraph V) (S : Set V) :
    G.IsEdgeMetricGenerator S ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → ∃ v ∈ S, G.edgeEDist v e₁.1 ≠ G.edgeEDist v e₂.1 :=
  Iff.rfl

theorem isEdgeMetricGenerator_iff (G : SimpleGraph V) (S : Set V) :
    G.IsEdgeMetricGenerator S ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, (∀ v ∈ S, G.edgeEDist v e₁.1 = G.edgeEDist v e₂.1) → e₁ = e₂ := by
  refine ⟨fun h e₁ e₂ heq ↦ by_contra fun hne ↦ let ⟨v, hv, hd⟩ := h hne; hd (heq v hv),
    fun h e₁ e₂ hne ↦ by_contra fun hn ↦ by push Not at hn; exact hne (h hn)⟩

theorem Connected.isEdgeMetricGenerator_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (S : Set V) :
    G.IsEdgeMetricGenerator S ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → ∃ v ∈ S, G.edgeDist v e₁.1 ≠ G.edgeDist v e₂.1 := by
  refine forall₃_congr fun e₁ e₂ _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [← hconn.coe_edgeDist_eq_edgeEDist v e₁.1, ← hconn.coe_edgeDist_eq_edgeEDist v e₂.1,
    Nat.cast_injective.ne_iff]

/-- Any superset of an edge metric generator is an edge metric generator. -/
theorem IsEdgeMetricGenerator.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsEdgeMetricGenerator S) : G.IsEdgeMetricGenerator T := fun _ _ he ↦
  let ⟨v, hv, hdiff⟩ := hS he; ⟨v, hST hv, hdiff⟩

/-- Every mixed metric generator of `G` is in particular an edge metric generator of `G`. -/
theorem IsMixedMetricGenerator.isEdgeMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMixedMetricGenerator S) : G.IsEdgeMetricGenerator S := fun _ _ he ↦
  let ⟨v, hv, hdiff⟩ := hS (Sum.inr_injective.ne he); ⟨v, hv, by simpa using hdiff⟩

/-- The full vertex set `Set.univ` is always an edge metric generator of `G`. -/
theorem isEdgeMetricGenerator_univ (G : SimpleGraph V) :
    G.IsEdgeMetricGenerator (Set.univ : Set V) :=
  (G.isMixedMetricGenerator_univ).isEdgeMetricGenerator

/-- The *edge metric dimension* `G.edgeMetricDim` of a simple graph `G`. -/
noncomputable def edgeMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsEdgeMetricGenerator (S : Set V)}
theorem edgeMetricDim_def (G : SimpleGraph V) :
    G.edgeMetricDim =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsEdgeMetricGenerator (S : Set V)} := rfl

/-- A vertex subset `S` is an *edge metric basis* of `G` if `S` is finite, is an edge metric
generator of `G`, and satisfies `S.ncard = G.edgeMetricDim`. -/
def IsEdgeMetricBasis (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Finite ∧ G.IsEdgeMetricGenerator S ∧ S.ncard = G.edgeMetricDim
theorem isEdgeMetricBasis_def (G : SimpleGraph V) (S : Set V) :
    G.IsEdgeMetricBasis S ↔ S.Finite ∧ G.IsEdgeMetricGenerator S ∧ S.ncard = G.edgeMetricDim :=
  Iff.rfl
@[grind =] theorem isEdgeMetricBasis_iff (G : SimpleGraph V) (S : Set V) :
    G.IsEdgeMetricBasis S ↔ S.Finite ∧ G.IsEdgeMetricGenerator S ∧ S.ncard = G.edgeMetricDim :=
  Iff.rfl

theorem isEdgeMetricBasis_coe_finset_iff {G : SimpleGraph V} {S : Finset V} :
    G.IsEdgeMetricBasis (S : Set V) ↔
      G.IsEdgeMetricGenerator (S : Set V) ∧ S.card = G.edgeMetricDim := by
  simp [isEdgeMetricBasis_def, S.finite_toSet]

/-- Every finite graph admits a finite edge metric generator of cardinality `G.edgeMetricDim`. -/
theorem exists_finset_card_eq_edgeMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = G.edgeMetricDim ∧ G.IsEdgeMetricGenerator (S : Set V) :=
  exists_finset_card_eq_sInf G.isEdgeMetricGenerator_univ
/-- Any finite edge metric generator `S` satisfies `G.edgeMetricDim ≤ S.card`. -/
theorem edgeMetricDim_le_of_isEdgeMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsEdgeMetricGenerator (S : Set V)) : G.edgeMetricDim ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩
/-- On any finite graph, the edge metric dimension is at most the mixed metric dimension. -/
theorem edgeMetricDim_le_mixedMetricDim [Finite V] (G : SimpleGraph V) :
    G.edgeMetricDim ≤ G.mixedMetricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
  exact (edgeMetricDim_le_of_isEdgeMetricGenerator hS.isEdgeMetricGenerator).trans_eq hcard
/-- The edge metric dimension of a finite graph is at most `Fintype.card V`. -/
theorem edgeMetricDim_le_card [Fintype V] (G : SimpleGraph V) : G.edgeMetricDim ≤ Fintype.card V :=
  (edgeMetricDim_le_of_isEdgeMetricGenerator (S := Finset.univ)
    (by simpa using G.isEdgeMetricGenerator_univ)).trans_eq Finset.card_univ
/-- A graph with at most one edge has edge metric dimension `0`. -/
theorem edgeMetricDim_eq_zero_of_subsingleton_edgeSet (G : SimpleGraph V)
    [Subsingleton G.edgeSet] : G.edgeMetricDim = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hgen : G.IsEdgeMetricGenerator ((∅ : Finset V) : Set V) := fun e₁ e₂ hne ↦
    (hne (Subsingleton.elim e₁ e₂)).elim
  exact (edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans_eq Finset.card_empty
/-- A finite graph with at least two edges has edge metric dimension at least `1`. -/
theorem one_le_edgeMetricDim_of_nontrivial_edgeSet [Finite V] (G : SimpleGraph V)
    [Nontrivial G.edgeSet] : 1 ≤ G.edgeMetricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  obtain ⟨e₁, e₂, he⟩ := exists_pair_ne G.edgeSet; obtain ⟨v, hv, -⟩ := hS he
  exact hcard ▸ Finset.card_pos.mpr ⟨v, hv⟩
theorem Iso.isEdgeMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : H.IsEdgeMetricGenerator (f '' S) ↔ G.IsEdgeMetricGenerator S := by
  refine ⟨fun h e₁ e₂ he ↦ ?_, fun h e₁ e₂ he ↦ ?_⟩
  · obtain ⟨w, ⟨v, hv, rfl⟩, hdiff⟩ := h (f.mapEdgeSet.injective.ne he)
    exact ⟨v, hv, by simpa [Iso.mapEdgeSet] using hdiff⟩
  · obtain ⟨v, hv, hdiff⟩ := h (f.mapEdgeSet.symm.injective.ne he)
    refine ⟨f v, Set.mem_image_of_mem f hv, ?_⟩
    have h1 := congrArg Subtype.val (f.mapEdgeSet.apply_symm_apply e₁)
    have h2 := congrArg Subtype.val (f.mapEdgeSet.apply_symm_apply e₂)
    change _ ≠ _; rw [← h1, ← h2]
    simpa [Iso.mapEdgeSet] using hdiff
/-- Graph isomorphisms preserve edge metric dimension. -/
theorem Iso.edgeMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.edgeMetricDim = H.edgeMetricDim :=
  iso_dim_sInf_eq f.toEquiv (fun _ ↦ f.isEdgeMetricGenerator_iff)
theorem Iso.isEdgeMetricBasis_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : H.IsEdgeMetricBasis (f '' S) ↔ G.IsEdgeMetricBasis S :=
  iso_basis_iff f.toEquiv (fun _ ↦ f.isEdgeMetricGenerator_iff) f.edgeMetricDim_eq S

/-- A vertex subset `F` is a *fault-tolerant edge metric generator* of `G` if `F` is an edge
metric generator and `F \ {v}` remains an edge metric generator for every `v ∈ F`. -/
def IsFaultTolerantEdgeMetricGenerator (G : SimpleGraph V) (F : Set V) : Prop :=
  G.IsEdgeMetricGenerator F ∧ ∀ v ∈ F, G.IsEdgeMetricGenerator (F \ {v})
theorem isFaultTolerantEdgeMetricGenerator_def (G : SimpleGraph V) (F : Set V) :
    G.IsFaultTolerantEdgeMetricGenerator F ↔
      G.IsEdgeMetricGenerator F ∧ ∀ v ∈ F, G.IsEdgeMetricGenerator (F \ {v}) := Iff.rfl
@[grind =] theorem isFaultTolerantEdgeMetricGenerator_iff (G : SimpleGraph V) (F : Set V) :
    G.IsFaultTolerantEdgeMetricGenerator F ↔
      G.IsEdgeMetricGenerator F ∧ ∀ v ∈ F, G.IsEdgeMetricGenerator (F \ {v}) := Iff.rfl

/-- Unconditional two-witness characterization of fault-tolerant edge metric generators. -/
theorem isFaultTolerantEdgeMetricGenerator_iff_exists_two (G : SimpleGraph V) (F : Set V) :
    G.IsFaultTolerantEdgeMetricGenerator F ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
        ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧
          G.edgeEDist u e₁.1 ≠ G.edgeEDist u e₂.1 ∧ G.edgeEDist v e₁.1 ≠ G.edgeEDist v e₂.1 := by
  simpa only [isFaultTolerantEdgeMetricGenerator_def, isEdgeMetricGenerator_def] using
    ft_iff_exists_two

theorem Connected.isFaultTolerantEdgeMetricGenerator_iff_dist {G : SimpleGraph V}
    (hconn : G.Connected) (F : Set V) :
    G.IsFaultTolerantEdgeMetricGenerator F ↔
      (∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → ∃ v ∈ F, G.edgeDist v e₁.1 ≠ G.edgeDist v e₂.1) ∧
        ∀ u ∈ F, ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
          ∃ v ∈ F \ {u}, G.edgeDist v e₁.1 ≠ G.edgeDist v e₂.1 := by
  simp only [isFaultTolerantEdgeMetricGenerator_def, hconn.isEdgeMetricGenerator_iff_dist]

theorem Connected.isFaultTolerantEdgeMetricGenerator_iff_exists_two_dist {G : SimpleGraph V}
    (hconn : G.Connected) (F : Set V) :
    G.IsFaultTolerantEdgeMetricGenerator F ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
        ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧
          G.edgeDist u e₁.1 ≠ G.edgeDist u e₂.1 ∧ G.edgeDist v e₁.1 ≠ G.edgeDist v e₂.1 :=
  ft_connected_iff_exists_two_dist
    (fun v (e : G.edgeSet) ↦ G.edgeEDist v e.1)
    (fun v (e : G.edgeSet) ↦ G.edgeDist v e.1)
    (fun v e ↦ hconn.coe_edgeDist_eq_edgeEDist v e.1)

/-- Every fault-tolerant edge metric generator is an edge metric generator. -/
theorem IsFaultTolerantEdgeMetricGenerator.isEdgeMetricGenerator {G : SimpleGraph V} {F : Set V}
    (hF : G.IsFaultTolerantEdgeMetricGenerator F) : G.IsEdgeMetricGenerator F := hF.1

/-- Any superset of a fault-tolerant edge metric generator is a fault-tolerant edge metric
generator. -/
theorem IsFaultTolerantEdgeMetricGenerator.mono {G : SimpleGraph V} {F T : Set V} (hFT : F ⊆ T)
    (hF : G.IsFaultTolerantEdgeMetricGenerator F) : G.IsFaultTolerantEdgeMetricGenerator T :=
  ft_mono hFT hF

private lemma exists_mem_notMem_of_ne_edgeSet {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) : ∃ u : V, u ∈ e₁.1 ∧ u ∉ e₂.1 := by
  rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ a b =>
    induction s₂ using Sym2.ind with
    | _ c d =>
      by_contra hnot; push Not at hnot
      obtain rfl | rfl := Sym2.mem_iff.mp (hnot a (by simp)) <;>
        obtain rfl | rfl := Sym2.mem_iff.mp (hnot b (by simp))
      · exact hs₁.ne rfl
      · exact hne rfl
      · exact hne (Subtype.ext Sym2.eq_swap)
      · exact hs₁.ne rfl

/-- The full vertex set `Set.univ` is always a fault-tolerant edge metric generator of `G`. -/
theorem isFaultTolerantEdgeMetricGenerator_univ (G : SimpleGraph V) :
    G.IsFaultTolerantEdgeMetricGenerator (Set.univ : Set V) := by
  rw [isFaultTolerantEdgeMetricGenerator_iff_exists_two]
  intro e₁ e₂ he
  obtain ⟨u, hu1, hu2⟩ := exists_mem_notMem_of_ne_edgeSet he
  obtain ⟨v, hv2, hv1⟩ := exists_mem_notMem_of_ne_edgeSet he.symm
  refine ⟨u, Set.mem_univ u, v, Set.mem_univ v, fun h ↦ hv1 (h ▸ hu1), ?_, ?_⟩
  · rw [(G.edgeEDist_eq_zero_iff).mpr hu1]
    exact fun h0 ↦ hu2 ((G.edgeEDist_eq_zero_iff).mp h0.symm)
  · rw [(G.edgeEDist_eq_zero_iff).mpr hv2]
    exact fun h0 ↦ hv1 ((G.edgeEDist_eq_zero_iff).mp h0)

/-- The *fault-tolerant edge metric dimension* `G.faultTolerantEdgeMetricDim` of `G`. -/
noncomputable def faultTolerantEdgeMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset V, F.card = k ∧ G.IsFaultTolerantEdgeMetricGenerator (F : Set V)}
theorem faultTolerantEdgeMetricDim_def (G : SimpleGraph V) :
    G.faultTolerantEdgeMetricDim =
      sInf {k : ℕ |
        ∃ F : Finset V, F.card = k ∧ G.IsFaultTolerantEdgeMetricGenerator (F : Set V)} := rfl

/-- A vertex subset `F` is a *fault-tolerant edge metric basis* of `G` if `F` is finite, is a
fault-tolerant edge metric generator, and satisfies `F.ncard = G.faultTolerantEdgeMetricDim`. -/
def IsFaultTolerantEdgeMetricBasis (G : SimpleGraph V) (F : Set V) : Prop :=
  F.Finite ∧ G.IsFaultTolerantEdgeMetricGenerator F ∧ F.ncard = G.faultTolerantEdgeMetricDim
theorem isFaultTolerantEdgeMetricBasis_def (G : SimpleGraph V) (F : Set V) :
    G.IsFaultTolerantEdgeMetricBasis F ↔
      F.Finite ∧ G.IsFaultTolerantEdgeMetricGenerator F ∧
        F.ncard = G.faultTolerantEdgeMetricDim := Iff.rfl
@[grind =] theorem isFaultTolerantEdgeMetricBasis_iff (G : SimpleGraph V) (F : Set V) :
    G.IsFaultTolerantEdgeMetricBasis F ↔
      F.Finite ∧ G.IsFaultTolerantEdgeMetricGenerator F ∧
        F.ncard = G.faultTolerantEdgeMetricDim := Iff.rfl

theorem isFaultTolerantEdgeMetricBasis_coe_finset_iff {G : SimpleGraph V}
    {F : Finset V} :
    G.IsFaultTolerantEdgeMetricBasis (F : Set V) ↔
      G.IsFaultTolerantEdgeMetricGenerator (F : Set V) ∧
        F.card = G.faultTolerantEdgeMetricDim := by
  simp [isFaultTolerantEdgeMetricBasis_def, F.finite_toSet]

/-- Every finite graph admits a finite fault-tolerant edge metric generator of cardinality
`G.faultTolerantEdgeMetricDim`. -/
theorem exists_finset_card_eq_faultTolerantEdgeMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ F : Finset V, F.card = G.faultTolerantEdgeMetricDim ∧
      G.IsFaultTolerantEdgeMetricGenerator (F : Set V) :=
  exists_finset_card_eq_sInf G.isFaultTolerantEdgeMetricGenerator_univ
/-- Any finite fault-tolerant edge metric generator `F` satisfies
`G.faultTolerantEdgeMetricDim ≤ F.card`. -/
theorem faultTolerantEdgeMetricDim_le_of_isFaultTolerantEdgeMetricGenerator {G : SimpleGraph V}
    {F : Finset V} (hF : G.IsFaultTolerantEdgeMetricGenerator (F : Set V)) :
    G.faultTolerantEdgeMetricDim ≤ F.card := Nat.sInf_le ⟨F, rfl, hF⟩
/-- The fault-tolerant edge metric dimension of a finite graph is at most `Fintype.card V`. -/
theorem faultTolerantEdgeMetricDim_le_card [Fintype V] (G : SimpleGraph V) :
    G.faultTolerantEdgeMetricDim ≤ Fintype.card V :=
  (faultTolerantEdgeMetricDim_le_of_isFaultTolerantEdgeMetricGenerator (F := Finset.univ)
    (by simpa using G.isFaultTolerantEdgeMetricGenerator_univ)).trans_eq Finset.card_univ
/-- A graph with at most one edge has fault-tolerant edge metric dimension `0`. -/
theorem faultTolerantEdgeMetricDim_eq_zero_of_subsingleton_edgeSet (G : SimpleGraph V)
    [Subsingleton G.edgeSet] : G.faultTolerantEdgeMetricDim = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hgen : G.IsFaultTolerantEdgeMetricGenerator ((∅ : Finset V) : Set V) :=
    ⟨fun e₁ e₂ hne ↦ (hne (Subsingleton.elim e₁ e₂)).elim, fun _ hv ↦ by simp at hv⟩
  exact (faultTolerantEdgeMetricDim_le_of_isFaultTolerantEdgeMetricGenerator hgen).trans_eq
    Finset.card_empty
/-- On any finite graph with at least two edges,
`G.edgeMetricDim + 1 ≤ G.faultTolerantEdgeMetricDim`. -/
theorem edgeMetricDim_add_one_le_faultTolerantEdgeMetricDim [Finite V] (G : SimpleGraph V)
    [Nontrivial G.edgeSet] : G.edgeMetricDim + 1 ≤ G.faultTolerantEdgeMetricDim := by
  classical
  obtain ⟨F, hcard, hF⟩ := G.exists_finset_card_eq_faultTolerantEdgeMetricDim
  obtain ⟨e₁, e₂, he⟩ := exists_pair_ne G.edgeSet; obtain ⟨u, huF, -⟩ := hF.1 he
  have hle : G.edgeMetricDim ≤ (F.erase u).card :=
    edgeMetricDim_le_of_isEdgeMetricGenerator (by rw [Finset.coe_erase]; exact hF.2 u huF)
  have hce : (F.erase u).card + 1 = F.card := Finset.card_erase_add_one huF
  omega
/-- Every finite graph with at least two edges has fault-tolerant edge metric dimension at
least `2`. -/
theorem two_le_faultTolerantEdgeMetricDim_of_nontrivial_edgeSet [Finite V] (G : SimpleGraph V)
    [Nontrivial G.edgeSet] : 2 ≤ G.faultTolerantEdgeMetricDim :=
  (Nat.succ_le_succ (one_le_edgeMetricDim_of_nontrivial_edgeSet G)).trans
    (edgeMetricDim_add_one_le_faultTolerantEdgeMetricDim G)
theorem Iso.isFaultTolerantEdgeMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {F : Set V} :
    H.IsFaultTolerantEdgeMetricGenerator (f '' F) ↔ G.IsFaultTolerantEdgeMetricGenerator F :=
  iso_ft_iff f.toEquiv (fun _ ↦ f.isEdgeMetricGenerator_iff) F
/-- Graph isomorphisms preserve fault-tolerant edge metric dimension. -/
theorem Iso.faultTolerantEdgeMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.faultTolerantEdgeMetricDim = H.faultTolerantEdgeMetricDim :=
  iso_dim_sInf_eq f.toEquiv (fun _ ↦ f.isFaultTolerantEdgeMetricGenerator_iff)
theorem Iso.isFaultTolerantEdgeMetricBasis_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {F : Set V} :
    H.IsFaultTolerantEdgeMetricBasis (f '' F) ↔ G.IsFaultTolerantEdgeMetricBasis F :=
  iso_basis_iff f.toEquiv (fun _ ↦ f.isFaultTolerantEdgeMetricGenerator_iff)
    f.faultTolerantEdgeMetricDim_eq F

end MetricAndEdgeMetric

/-! ### 2. Bipartite Metric-to-Edge-Metric Theorems -/

section Bipartite

variable {V : Type*}

private lemma bool_pair_eq_of_ne {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

private lemma dist_eq_edgeDist_or_add_one_of_adj {G : SimpleGraph V} (w : V) {a b : V}
    (hadj : G.Adj a b) :
    G.dist w a = G.edgeDist w s(a, b) ∨ G.dist w a = G.edgeDist w s(a, b) + 1 := by
  rw [edgeDist_mk]
  by_cases hreach : G.Reachable w a
  · have hdiff := hadj.diff_dist_adj (u := w); omega
  · have hreachb : ¬ G.Reachable w b := fun hb ↦ hreach (hb.trans hadj.symm.reachable)
    rw [dist_eq_zero_of_not_reachable hreach, dist_eq_zero_of_not_reachable hreachb]; omega

private lemma Connected.dist_eq_of_edgeDist_eq_of_color_eq {G : SimpleGraph V}
    (hconn : G.Connected) (c : G.Coloring Bool) {w x₁ x₂ y₁ y₂ : V}
    (hx : G.Adj x₁ x₂) (hy : G.Adj y₁ y₂) (hcol : c x₁ = c y₁)
    (hdist : G.edgeDist w s(x₁, x₂) = G.edgeDist w s(y₁, y₂)) :
    G.dist w x₁ = G.dist w y₁ := by
  have hx_mem := dist_eq_edgeDist_or_add_one_of_adj w hx
  have hy_mem := dist_eq_edgeDist_or_add_one_of_adj w hy
  rw [hdist] at hx_mem
  have hev : ∀ z : V, Even (G.dist w z) ↔ c w = c z := fun z ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w z
    rw [← hp]; simpa using c.even_length_iff_congr p
  have heven : Even (G.dist w x₁) ↔ Even (G.dist w y₁) := by rw [hev x₁, hev y₁, hcol]
  rcases hx_mem with h1 | h1 <;> rcases hy_mem with h2 | h2
  · exact h1.trans h2.symm
  · exfalso; rw [h1, h2, Nat.even_add_one] at heven; tauto
  · exfalso; rw [h1, h2, Nat.even_add_one] at heven; tauto
  · exact h1.trans h2.symm

/-- On a connected bipartite simple graph, every metric generator is an edge metric generator. -/
theorem Connected.isEdgeMetricGenerator_of_isBipartite {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) {S : Set V} (hS : G.IsMetricGenerator S) :
    G.IsEdgeMetricGenerator S := by
  obtain ⟨c2⟩ := hbip
  let c : G.Coloring Bool := recolorOfEquiv G finTwoEquiv c2
  rw [hconn.isEdgeMetricGenerator_iff_dist]; rw [hconn.isMetricGenerator_iff_dist] at hS
  intro e₁ e₂ he; by_contra hnot; push Not at hnot
  rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ x₁ x₂ =>
    induction s₂ using Sym2.ind with
    | _ y₁ y₂ =>
      have hx : G.Adj x₁ x₂ := hs₁; have hy : G.Adj y₁ y₂ := hs₂
      have hres : ∀ ⦃a b : V⦄, (∀ w ∈ S, G.dist w a = G.dist w b) → a = b := fun a b hab ↦
        by_contra fun hne ↦ let ⟨w, hwS, hd⟩ := hS hne; hd (hab w hwS)
      rcases bool_pair_eq_of_ne (c.valid hx) (c.valid hy) with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · have hx1 := hres fun w hw ↦
          hconn.dist_eq_of_edgeDist_eq_of_color_eq c hx hy hc1 (hnot w hw)
        have hx2 := hres fun w hw ↦
          hconn.dist_eq_of_edgeDist_eq_of_color_eq c hx.symm hy.symm hc2
            (by simpa only [Sym2.eq_swap] using hnot w hw)
        exact he (Subtype.ext (by dsimp only; rw [hx1, hx2]))
      · have hx1 := hres fun w hw ↦
          hconn.dist_eq_of_edgeDist_eq_of_color_eq c hx hy.symm hc1
            (by simpa only [Sym2.eq_swap] using hnot w hw)
        have hx2 := hres fun w hw ↦
          hconn.dist_eq_of_edgeDist_eq_of_color_eq c hx.symm hy hc2
            (by simpa only [Sym2.eq_swap] using hnot w hw)
        exact he (Subtype.ext (by dsimp only; rw [hx1, hx2, Sym2.eq_swap]))

/-- On a connected bipartite simple graph, every fault-tolerant metric generator is a
fault-tolerant edge metric generator. -/
theorem Connected.isFaultTolerantEdgeMetricGenerator_of_isBipartite {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {F : Set V}
    (hF : G.IsFaultTolerantMetricGenerator F) : G.IsFaultTolerantEdgeMetricGenerator F :=
  ⟨hconn.isEdgeMetricGenerator_of_isBipartite hbip hF.1,
    fun u hu ↦ hconn.isEdgeMetricGenerator_of_isBipartite hbip (hF.2 u hu)⟩

/-- On any finite connected bipartite simple graph, `G.edgeMetricDim ≤ G.metricDim`. -/
theorem Connected.edgeMetricDim_le_metricDim_of_isBipartite [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) : G.edgeMetricDim ≤ G.metricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  exact (edgeMetricDim_le_of_isEdgeMetricGenerator
    (hconn.isEdgeMetricGenerator_of_isBipartite hbip hS)).trans_eq hcard

/-- On any finite connected bipartite simple graph,
`G.faultTolerantEdgeMetricDim ≤ G.faultTolerantMetricDim`. -/
theorem Connected.faultTolerantEdgeMetricDim_le_faultTolerantMetricDim_of_isBipartite [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) :
    G.faultTolerantEdgeMetricDim ≤ G.faultTolerantMetricDim := by
  obtain ⟨F, hcard, hF⟩ := G.exists_finset_card_eq_faultTolerantMetricDim
  exact (faultTolerantEdgeMetricDim_le_of_isFaultTolerantEdgeMetricGenerator
    (hconn.isFaultTolerantEdgeMetricGenerator_of_isBipartite hbip hF)).trans_eq hcard

end Bipartite

/-! ### 3. Twin Vertices, Twin Equivalence Classes, and Swap Automorphism -/

section Twins

variable {V W : Type*}

/-- Two vertices `u` and `v` are *twins* in `G` if they are either false twins or true twins. -/
def IsTwin (G : SimpleGraph V) (u v : V) : Prop := G.IsFalseTwin u v ∨ G.IsTrueTwin u v
theorem isTwin_def (G : SimpleGraph V) (u v : V) :
    G.IsTwin u v ↔ G.IsFalseTwin u v ∨ G.IsTrueTwin u v := Iff.rfl
@[grind =] theorem isTwin_iff (G : SimpleGraph V) (u v : V) :
    G.IsTwin u v ↔ G.IsFalseTwin u v ∨ G.IsTrueTwin u v := Iff.rfl
theorem IsTwin.ne {G : SimpleGraph V} {u v : V} (h : G.IsTwin u v) : u ≠ v :=
  h.elim IsFalseTwin.ne IsTrueTwin.ne
theorem IsTwin.symm {G : SimpleGraph V} {u v : V} (h : G.IsTwin u v) : G.IsTwin v u :=
  h.elim (fun h' ↦ Or.inl h'.symm) (fun h' ↦ Or.inr h'.symm)

/-- Two distinct vertices `u` and `v` are twins iff they have identical adjacencies to every
third vertex `w ∉ {u, v}`. -/
theorem isTwin_iff_forall_adj_of_ne (G : SimpleGraph V) (u v : V) :
    G.IsTwin u v ↔ u ≠ v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) :=
  areTwins_iff_isFalseTwin_or_isTrueTwin.symm

/-- In a triangle-free graph, any vertex `u` with at least two distinct neighbors can only have
false twins. -/
theorem CliqueFree.isTwin_iff_isFalseTwin {G : SimpleGraph V} (hcf : G.CliqueFree 3) {u v : V}
    (hdeg : ∃ a b : V, a ≠ b ∧ G.Adj u a ∧ G.Adj u b) : G.IsTwin u v ↔ G.IsFalseTwin u v := by
  refine ⟨fun h ↦ h.elim id fun ht ↦ ?_, Or.inl⟩
  exfalso; obtain ⟨a, b, hab, hua, hub⟩ := hdeg
  obtain ⟨w, hwu, hwv, huw⟩ : ∃ w : V, w ≠ u ∧ w ≠ v ∧ G.Adj u w := by
    by_cases hav : a = v
    · exact ⟨b, hub.ne.symm, fun h ↦ hab (hav.trans h.symm), hub⟩
    · exact ⟨a, hua.ne.symm, hav, hua⟩
  have hvw : G.Adj v w :=
    ((isTwin_iff_forall_adj_of_ne G u v).mp (Or.inr ht)).2 w hwu hwv |>.mp huw
  classical
  exact hcf {u, v, w} (is3Clique_triple_iff.mpr ⟨ht.adj, huw, hvw⟩)

private lemma adj_swap_of_isTwin [DecidableEq V] {G : SimpleGraph V} {u v : V} (ht : G.IsTwin u v)
    {a b : V} (hadj : G.Adj a b) : G.Adj (Equiv.swap u v a) (Equiv.swap u v b) := by
  obtain ⟨-, hall⟩ := (isTwin_iff_forall_adj_of_ne G u v).mp ht
  by_cases hau : a = u
  · subst hau; rw [Equiv.swap_apply_left]
    by_cases hbv : b = v
    · subst hbv; rw [Equiv.swap_apply_right]; exact hadj.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hadj.ne.symm hbv]; exact (hall b hadj.ne.symm hbv).mp hadj
  · by_cases hav : a = v
    · subst hav; rw [Equiv.swap_apply_right]
      by_cases hbu : b = u
      · subst hbu; rw [Equiv.swap_apply_left]; exact hadj.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hbu hadj.ne.symm]; exact (hall b hbu hadj.ne.symm).mpr hadj
    · rw [Equiv.swap_apply_of_ne_of_ne hau hav]
      by_cases hbu : b = u
      · subst hbu; rw [Equiv.swap_apply_left]; exact ((hall a hau hav).mp hadj.symm).symm
      · by_cases hbv : b = v
        · subst hbv; rw [Equiv.swap_apply_right]; exact ((hall a hau hav).mpr hadj.symm).symm
        · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]; exact hadj

/-- The graph automorphism swapping `u` and `v` and fixing all other vertices, whenever `u = v`
or `G.IsTwin u v`. -/
noncomputable def twinSwapIso {G : SimpleGraph V} {u v : V} (h : u = v ∨ G.IsTwin u v) :
    G ≃g G where
  toEquiv := by classical exact Equiv.swap u v
  map_rel_iff' := by
    classical
    intro a b; rcases h with rfl | ht
    · simp
    · exact ⟨fun h' ↦ by simpa using adj_swap_of_isTwin ht h', adj_swap_of_isTwin ht⟩

@[simp] theorem twinSwapIso_apply_left {G : SimpleGraph V} {u v : V} (h : u = v ∨ G.IsTwin u v) :
    twinSwapIso h u = v := by classical exact Equiv.swap_apply_left u v
@[simp] theorem twinSwapIso_apply_right {G : SimpleGraph V} {u v : V} (h : u = v ∨ G.IsTwin u v) :
    twinSwapIso h v = u := by classical exact Equiv.swap_apply_right u v
@[simp] theorem twinSwapIso_apply_of_ne {G : SimpleGraph V} {u v a : V} (h : u = v ∨ G.IsTwin u v)
    (hau : a ≠ u) (hav : a ≠ v) : twinSwapIso h a = a := by
  classical exact Equiv.swap_apply_of_ne_of_ne hau hav
@[simp] theorem twinSwapIso_symm {G : SimpleGraph V} {u v : V} (h : u = v ∨ G.IsTwin u v) :
    (twinSwapIso h).symm = twinSwapIso h := by
  classical
  ext a; change (Equiv.swap u v).symm a = Equiv.swap u v a; simp

/-- A vertex `u` is a *twin vertex* of `G` if there exists `v` such that `G.IsTwin u v`. -/
def IsTwinVertex (G : SimpleGraph V) (u : V) : Prop := ∃ v : V, G.IsTwin u v
theorem isTwinVertex_def (G : SimpleGraph V) (u : V) :
    G.IsTwinVertex u ↔ ∃ v : V, G.IsTwin u v := Iff.rfl
theorem isTwinVertex_iff (G : SimpleGraph V) (u : V) :
    G.IsTwinVertex u ↔ ∃ v : V, G.IsTwin u v := Iff.rfl

/-- The set of all twin vertices of `G`. -/
def twinVertices (G : SimpleGraph V) : Set V := {u : V | G.IsTwinVertex u}
theorem twinVertices_def (G : SimpleGraph V) : G.twinVertices = {u : V | G.IsTwinVertex u} := rfl
@[simp, grind =] theorem mem_twinVertices (G : SimpleGraph V) (u : V) :
    u ∈ G.twinVertices ↔ G.IsTwinVertex u := Iff.rfl

private lemma isTwin_trans_of_ne {G : SimpleGraph V} {u v w : V} (huv : G.IsTwin u v)
    (hvw : G.IsTwin v w) (huw : u ≠ w) : G.IsTwin u w := by
  rw [isTwin_iff_forall_adj_of_ne]; refine ⟨huw, fun z hzu hzw ↦ ?_⟩
  obtain ⟨-, hall1⟩ := (isTwin_iff_forall_adj_of_ne G u v).mp huv
  obtain ⟨-, hall2⟩ := (isTwin_iff_forall_adj_of_ne G v w).mp hvw
  by_cases hzv : z = v
  · subst hzv; rcases huv with huvf | huvt <;> rcases hvw with hvwf | hvwt
    · exact ⟨fun h ↦ (huvf.not_adj h).elim, fun h ↦ (hvwf.not_adj h.symm).elim⟩
    · exfalso
      have h1 : G.Adj u w := (hall1 w huw.symm hvwt.ne.symm).mpr hvwt.adj
      exact huvf.not_adj ((hall2 u huvf.ne huw).mpr h1.symm).symm
    · exfalso
      have h1 : G.Adj w u := (hall2 u huvt.ne huw).mp huvt.adj.symm
      exact hvwf.not_adj ((hall1 w huw.symm hvwf.ne.symm).mp h1.symm)
    · exact ⟨fun _ ↦ hvwt.adj.symm, fun _ ↦ huvt.adj⟩
  · exact (hall1 z hzu hzv).trans (hall2 z hzv hzw)

/-- The twin equivalence relation `u = v ∨ G.IsTwin u v` on `V`. -/
def twinSetoid (G : SimpleGraph V) : Setoid V where
  r u v := u = v ∨ G.IsTwin u v
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun ht ↦ Or.inr ht.symm)
      trans := by
        rintro u v w (rfl | huv) (rfl | hvw)
        · exact Or.inl rfl
        · exact Or.inr hvw
        · exact Or.inr huv
        · exact by_cases (fun huw : u = w ↦ Or.inl huw)
            fun huw ↦ Or.inr (isTwin_trans_of_ne huv hvw huw) }

theorem twinSetoid_iff (G : SimpleGraph V) (u v : V) :
    G.twinSetoid.r u v ↔ u = v ∨ G.IsTwin u v := Iff.rfl

/-- A vertex subset `C` is a *twin set* (or *twin class*) of `G` if it is the
`twinSetoid`-equivalence class of some twin vertex `u`. -/
def IsTwinSet (G : SimpleGraph V) (C : Set V) : Prop :=
  ∃ u : V, G.IsTwinVertex u ∧ C = {v : V | G.twinSetoid.r u v}
theorem isTwinSet_def (G : SimpleGraph V) (C : Set V) :
    G.IsTwinSet C ↔ ∃ u : V, G.IsTwinVertex u ∧ C = {v : V | G.twinSetoid.r u v} := Iff.rfl
theorem isTwinSet_iff (G : SimpleGraph V) (C : Set V) :
    G.IsTwinSet C ↔ ∃ u : V, G.IsTwinVertex u ∧ C = {v : V | G.twinSetoid.r u v} := Iff.rfl

/-- The family of all twin sets (equivalence classes of size at least `2`) of `G`. -/
def twinSets (G : SimpleGraph V) : Set (Set V) := {C : Set V | G.IsTwinSet C}
theorem twinSets_def (G : SimpleGraph V) : G.twinSets = {C : Set V | G.IsTwinSet C} := rfl
@[simp, grind =] theorem mem_twinSets (G : SimpleGraph V) (C : Set V) :
    C ∈ G.twinSets ↔ G.IsTwinSet C := Iff.rfl

/-- A set `C` is a twin set of `G` iff `C` has at least two distinct vertices, is pairwise twin,
and is inclusion-maximal among pairwise-twin sets. -/
theorem isTwinSet_iff_maximal (G : SimpleGraph V) (C : Set V) :
    G.IsTwinSet C ↔
      (∃ u ∈ C, ∃ v ∈ C, u ≠ v) ∧ C.Pairwise G.IsTwin ∧
        ∀ D : Set V, D.Pairwise G.IsTwin → C ⊆ D → D = C := by
  constructor
  · rintro ⟨u, ⟨v, huv⟩, rfl⟩
    have huC : u ∈ {w : V | G.twinSetoid.r u w} := G.twinSetoid.refl u
    refine ⟨⟨u, huC, v, Or.inr huv, huv.ne⟩,
      fun x hx y hy hxy ↦ (G.twinSetoid.trans (G.twinSetoid.symm hx) hy).resolve_left hxy,
      fun D hD hsub ↦ Set.Subset.antisymm (fun d hd ↦ ?_) hsub⟩
    by_cases hdu : d = u
    · exact hdu ▸ huC
    · exact Or.inr (hD (hsub huC) hd (Ne.symm hdu))
  · rintro ⟨⟨u, huC, v, hvC, huv⟩, hpair, hmax⟩
    have hD_pair : ({w : V | G.twinSetoid.r u w} : Set V).Pairwise G.IsTwin :=
      fun x hx y hy hxy ↦ (G.twinSetoid.trans (G.twinSetoid.symm hx) hy).resolve_left hxy
    have hCD : C ⊆ {w : V | G.twinSetoid.r u w} := fun x hx ↦ by
      by_cases hxu : x = u
      · exact hxu ▸ G.twinSetoid.refl u
      · exact Or.inr (hpair huC hx (Ne.symm hxu))
    exact ⟨u, ⟨v, hpair huC hvC huv⟩, (hmax _ hD_pair hCD).symm⟩

/-- Distinct twin sets of `G` are pairwise disjoint. -/
theorem pairwiseDisjoint_twinSets (G : SimpleGraph V) : G.twinSets.PairwiseDisjoint id := by
  rintro C₁ ⟨u₁, -, rfl⟩ C₂ ⟨u₂, -, rfl⟩ hne
  dsimp only [Function.onFun, id_eq]; rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne
  have h12 : G.twinSetoid.r u₁ u₂ := G.twinSetoid.trans hx₁ (G.twinSetoid.symm hx₂)
  ext y; exact ⟨fun hy ↦ G.twinSetoid.trans (G.twinSetoid.symm h12) hy,
    fun hy ↦ G.twinSetoid.trans h12 hy⟩

/-- The union of all twin sets of `G` equals `G.twinVertices`. -/
theorem sUnion_twinSets (G : SimpleGraph V) : ⋃₀ G.twinSets = G.twinVertices := by
  ext x; refine ⟨?_, fun hx ↦ ⟨{v : V | G.twinSetoid.r x v}, ⟨x, hx, rfl⟩, G.twinSetoid.refl x⟩⟩
  rintro ⟨C, ⟨u, ⟨v, huv⟩, rfl⟩, hxC⟩
  rcases hxC with rfl | hux; exacts [⟨v, huv⟩, ⟨u, hux.symm⟩]

/-- Every twin set of a finite graph has cardinality at least `2`. -/
theorem two_le_ncard_of_mem_twinSets [Finite V] {G : SimpleGraph V} {C : Set V}
    (hC : C ∈ G.twinSets) : 2 ≤ C.ncard := by
  obtain ⟨u, ⟨v, huv⟩, rfl⟩ := hC
  have hsub : ({u, v} : Set V) ⊆ {w : V | G.twinSetoid.r u w} := fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hxv
    · exact G.twinSetoid.refl _
    · rw [Set.mem_singleton_iff.mp hxv]; exact Or.inr huv
  simpa [Set.ncard_pair huv.ne] using Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma sum_ncard_inter_twinSets_eq [Finite V] (G : SimpleGraph V) (S : Set V) :
    ∑ C ∈ (Set.toFinite G.twinSets).toFinset, (S ∩ C).ncard = (S ∩ G.twinVertices).ncard := by
  classical
  set T := (Set.toFinite G.twinSets).toFinset
  have hpart : (T : Set (Set V)) = G.twinSets := Set.Finite.coe_toFinset _
  have hdisj : (T : Set (Set V)).PairwiseDisjoint fun C ↦ (Set.toFinite (S ∩ C)).toFinset := by
    intro C₁ hC₁ C₂ hC₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx₁ hx₂; rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    exact Set.disjoint_left.mp (G.pairwiseDisjoint_twinSets (hpart ▸ hC₁) (hpart ▸ hC₂) hne)
      hx₁.2 hx₂.2
  have hbi : ((T.biUnion fun C ↦ (Set.toFinite (S ∩ C)).toFinset : Finset V) : Set V) =
      S ∩ G.twinVertices := by
    ext x; simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Set.Finite.mem_toFinset,
      Set.mem_inter_iff]
    rw [← G.sUnion_twinSets, Set.mem_sUnion, ← hpart]
    exact ⟨fun ⟨C, hC, hxS, hxC⟩ ↦ ⟨hxS, C, hC, hxC⟩, fun ⟨hxS, C, hC, hxC⟩ ↦ ⟨C, hC, hxS, hxC⟩⟩
  rw [← hbi, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← Set.ncard_coe_finset (Set.toFinite (S ∩ C)).toFinset, Set.Finite.coe_toFinset]

/-- On any finite graph, the number of twin sets is at most the number of twin vertices. -/
theorem ncard_twinSets_le_ncard_twinVertices [Finite V] (G : SimpleGraph V) :
    G.twinSets.ncard ≤ G.twinVertices.ncard := by
  classical
  set T := (Set.toFinite G.twinSets).toFinset
  have hpart : (T : Set (Set V)) = G.twinSets := Set.Finite.coe_toFinset _
  have hsum : ∑ C ∈ T, C.ncard = G.twinVertices.ncard := by
    simpa [Set.univ_inter] using sum_ncard_inter_twinSets_eq G Set.univ
  have h1 : ∀ C ∈ T, 1 ≤ C.ncard := fun C hC ↦
    le_trans (by decide : 1 ≤ 2) (two_le_ncard_of_mem_twinSets (hpart ▸ Finset.mem_coe.mpr hC))
  rw [← hpart, Set.ncard_coe_finset, ← hsum]
  simpa [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum h1

theorem Iso.isTwin_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (u v : V) :
    H.IsTwin (f u) (f v) ↔ G.IsTwin u v := by
  simp only [isTwin_def, f.isFalseTwin_iff, f.isTrueTwin_iff]
theorem Iso.isTwinVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (u : V) :
    H.IsTwinVertex (f u) ↔ G.IsTwinVertex u := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨f.symm w, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨f v, (f.isTwin_iff u v).mpr hv⟩⟩
  rw [← f.apply_symm_apply w, f.isTwin_iff] at hw; exact hw
theorem Iso.image_twinVertices {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    f '' G.twinVertices = H.twinVertices := by
  ext w; refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩; exact (f.isTwinVertex_iff u).mpr hu
  · exact ⟨f.symm w, (f.isTwinVertex_iff (f.symm w)).mp (by simpa using hw), f.apply_symm_apply w⟩
private lemma iso_image_twinClass {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (u : V) :
    f '' {v : V | G.twinSetoid.r u v} = {w : W | H.twinSetoid.r (f u) w} := by
  ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, twinSetoid_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, (rfl | huv), rfl⟩; exacts [Or.inl rfl, Or.inr ((f.isTwin_iff u v).mpr huv)]
  · rintro (rfl | htw)
    · exact ⟨u, Or.inl rfl, rfl⟩
    · rw [← f.apply_symm_apply w, f.isTwin_iff] at htw
      exact ⟨f.symm w, Or.inr htw, f.apply_symm_apply w⟩
theorem Iso.twinSets_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    (fun C : Set V ↦ f '' C) '' G.twinSets = H.twinSets := by
  ext D; refine ⟨?_, ?_⟩
  · rintro ⟨C, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨f u, (f.isTwinVertex_iff u).mpr hu, iso_image_twinClass f u⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨{v : V | G.twinSetoid.r (f.symm w) v},
      ⟨f.symm w, (f.isTwinVertex_iff (f.symm w)).mp (by simpa using hw), rfl⟩, ?_⟩
    simpa using iso_image_twinClass f (f.symm w)
theorem Iso.ncard_twinVertices_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.twinVertices.ncard = H.twinVertices.ncard := by
  rw [← f.image_twinVertices, Set.ncard_image_of_injective _ f.injective]
theorem Iso.ncard_twinSets_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.twinSets.ncard = H.twinSets.ncard := by
  rw [← f.twinSets_eq, Set.ncard_image_of_injective _ f.injective.image_injective]

end Twins

/-! ### 4. Twin Bounds for Metric, Fault-Tolerant, and Edge Metric Dimensions -/

section TwinBounds

variable {V : Type*}

private lemma twinSwapIso_image_eq {G : SimpleGraph V} {S : Set V} {u v : V}
    (ht : G.IsTwin u v) (hu : u ∈ S) (hv : v ∉ S) :
    twinSwapIso (Or.inr ht) '' S = (S \ {u}) ∪ {v} := by
  let ψ : G ≃g G := twinSwapIso (Or.inr ht)
  ext x; simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hwS, rfl⟩
    by_cases hwu : w = u
    · subst hwu; right; simp
    · have hwv : w ≠ v := fun h ↦ hv (h ▸ hwS)
      left; exact ⟨by simpa [hwu, hwv] using hwS, by simp [hwu, hwv]⟩
  · rintro (⟨hxS, hxu⟩ | rfl)
    · have hxv : x ≠ v := fun h ↦ hv (h ▸ hxS)
      exact ⟨x, hxS, by simp [hxu, hxv]⟩
    · exact ⟨u, hu, by simp⟩

private lemma ncard_twinVertices_sub_ncard_twinSets_le_of_inter_pair_nonempty [Finite V]
    {G : SimpleGraph V} {S : Set V}
    (hinter : ∀ ⦃u v : V⦄, G.IsTwin u v → (S ∩ {u, v}).Nonempty) :
    G.twinVertices.ncard - G.twinSets.ncard ≤ S.ncard := by
  classical
  let hfinT := Set.toFinite G.twinSets; let T := hfinT.toFinset
  have hpart : (T : Set (Set V)) = G.twinSets := hfinT.coe_toFinset
  have hC_ge : ∀ C ∈ T, C.ncard - 1 ≤ (S ∩ C).ncard := by
    intro C hC; have hC' : C ∈ G.twinSets := hpart ▸ Finset.mem_coe.mpr hC
    have hsub_le : (C \ S).ncard ≤ 1 := by
      rw [Set.ncard_le_one_iff_eq]; by_contra hne
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hne (Or.inl hemp)
      by_cases hex : ∃ b ∈ C \ S, b ≠ a
      · obtain ⟨b, hb, hba⟩ := hex
        obtain ⟨z, hzS, hzab⟩ :=
          hinter (((isTwinSet_iff_maximal G C).mp hC').2.1 ha.1 hb.1 hba.symm)
        rcases hzab with rfl | rfl
        · exact ha.2 hzS
        · exact hb.2 hzS
      · push Not at hex; exact hne (Or.inr ⟨a, Set.eq_singleton_iff_unique_mem.mpr ⟨ha, hex⟩⟩)
    have hsum : (S ∩ C).ncard + (C \ S).ncard = C.ncard := by
      rw [Set.inter_comm, Set.ncard_inter_add_ncard_sdiff_eq_ncard C S (Set.toFinite C)]
    omega
  have hsum_C : ∑ C ∈ T, C.ncard = G.twinVertices.ncard := by
    simpa [Set.univ_inter] using sum_ncard_inter_twinSets_eq G Set.univ
  have hsum_SC : ∑ C ∈ T, (S ∩ C).ncard ≤ S.ncard := by
    rw [sum_ncard_inter_twinSets_eq]
    exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite S)
  have hsum_sub : ∑ C ∈ T, (C.ncard - 1) + T.card = ∑ C ∈ T, C.ncard := by
    have h1 : T.card = ∑ _C ∈ T, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have h2 := two_le_ncard_of_mem_twinSets (hpart ▸ Finset.mem_coe.mpr hC); omega
  have hle_sum := Finset.sum_le_sum hC_ge
  have hcardT : T.card = G.twinSets.ncard := by rw [← hpart, Set.ncard_coe_finset]
  omega

private lemma twinVertices_subset_of_ft {G : SimpleGraph V} {P : Set V → Prop} {F : Set V}
    (h1 : P F) (h2 : ∀ u ∈ F, P (F \ {u}))
    (hinter : ∀ ⦃S : Set V⦄, P S → ∀ ⦃u v : V⦄, G.IsTwin u v → (S ∩ {u, v}).Nonempty) :
    G.twinVertices ⊆ F := by
  intro u ⟨v, huv⟩; by_contra huF
  by_cases hvF : v ∈ F
  · obtain ⟨w, ⟨_, hwu⟩, hmem⟩ := hinter (h2 v hvF) huv
    rcases hmem with rfl | rfl <;> contradiction
  · obtain ⟨w, hwF, hmem⟩ := hinter h1 huv
    rcases hmem with rfl | rfl <;> contradiction

/-- Any metric generator contains at least one vertex from every pair of twins. -/
theorem IsMetricGenerator.inter_pair_nonempty_of_isTwin {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMetricGenerator S) {u v : V} (ht : G.IsTwin u v) : (S ∩ {u, v}).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨w, hwS, hdiff⟩ := hS ht.ne
  have hwu : w ≠ u := fun h ↦ Set.notMem_empty w (hemp ▸ ⟨hwS, by simp [h]⟩)
  have hwv : w ≠ v := fun h ↦ Set.notMem_empty w (hemp ▸ ⟨hwS, by simp [h]⟩)
  let ψ : G ≃g G := twinSwapIso (Or.inr ht)
  exact hdiff (by simpa [ψ, hwu, hwv] using (ψ.edist_eq w u).symm)

/-- Replacing one twin `u` by its twin `v ∉ S` preserves metric generators. -/
theorem IsMetricGenerator.diff_singleton_union_of_isTwin {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMetricGenerator S) {u v : V} (ht : G.IsTwin u v) (hv : v ∉ S) :
    G.IsMetricGenerator ((S \ {u}) ∪ {v}) := by
  by_cases hu : u ∈ S
  · exact (twinSwapIso_image_eq ht hu hv) ▸ (twinSwapIso (Or.inr ht)).isMetricGenerator_iff.mpr hS
  · exact hS.mono (fun x hx ↦ Or.inl ⟨hx, fun h ↦ hu (h ▸ hx)⟩)

/-- Replacing a twin `u ∈ S` by `v ∉ S` in a metric basis yields another metric basis. -/
theorem IsMetricBasis.diff_singleton_union_of_isTwin {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMetricBasis S) {u v : V} (ht : G.IsTwin u v) (hu : u ∈ S) (hv : v ∉ S) :
    G.IsMetricBasis ((S \ {u}) ∪ {v}) :=
  (twinSwapIso_image_eq ht hu hv) ▸ (twinSwapIso (Or.inr ht)).isMetricBasis_iff.mpr hS

/-- Every fault-tolerant metric generator contains all twin vertices of `G`. -/
theorem IsFaultTolerantMetricGenerator.twinVertices_subset {G : SimpleGraph V} {F : Set V}
    (hF : G.IsFaultTolerantMetricGenerator F) : G.twinVertices ⊆ F :=
  twinVertices_subset_of_ft hF.1 hF.2 fun _ hS _ _ ht ↦ hS.inter_pair_nonempty_of_isTwin ht

/-- On any finite graph, `G.twinVertices.ncard - G.twinSets.ncard ≤ G.metricDim`. -/
theorem ncard_twinVertices_sub_ncard_twinSets_le_metricDim [Finite V] (G : SimpleGraph V) :
    G.twinVertices.ncard - G.twinSets.ncard ≤ G.metricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  simpa [Set.ncard_coe_finset, hcard] using
    ncard_twinVertices_sub_ncard_twinSets_le_of_inter_pair_nonempty
      fun _ _ ht ↦ hS.inter_pair_nonempty_of_isTwin ht

/-- On any finite graph, `G.twinVertices.ncard ≤ G.metricDim + G.twinSets.ncard`. -/
theorem ncard_twinVertices_le_metricDim_add_ncard_twinSets [Finite V] (G : SimpleGraph V) :
    G.twinVertices.ncard ≤ G.metricDim + G.twinSets.ncard := by
  have h := ncard_twinVertices_sub_ncard_twinSets_le_metricDim G; omega

/-- On any finite graph, `G.twinVertices.ncard ≤ G.faultTolerantMetricDim`. -/
theorem ncard_twinVertices_le_faultTolerantMetricDim [Finite V] (G : SimpleGraph V) :
    G.twinVertices.ncard ≤ G.faultTolerantMetricDim := by
  obtain ⟨F, hcard, hF⟩ := G.exists_finset_card_eq_faultTolerantMetricDim
  simpa [Set.ncard_coe_finset, hcard] using Set.ncard_le_ncard hF.twinVertices_subset F.finite_toSet

/-- If every twin set of a finite graph `G` has cardinality `2` and
`G.metricDim = G.twinSets.ncard`, then `G.twinVertices` is a fault-tolerant metric generator. -/
theorem isFaultTolerantMetricGenerator_twinVertices_of_forall_ncard_eq_two [Finite V]
    {G : SimpleGraph V} (hcard : ∀ C ∈ G.twinSets, C.ncard = 2)
    (hdim : G.metricDim = G.twinSets.ncard) :
    G.IsFaultTolerantMetricGenerator G.twinVertices := by
  classical
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_metricDim
  set T := (Set.toFinite G.twinSets).toFinset
  have hpart : (T : Set (Set V)) = G.twinSets := Set.Finite.coe_toFinset _
  have hC_ge : ∀ C ∈ T, 1 ≤ ((S : Set V) ∩ C).ncard := by
    intro C hC; have hC' : C ∈ G.twinSets := hpart ▸ Finset.mem_coe.mpr hC
    obtain ⟨u, huC, v, hvC, huv⟩ := ((isTwinSet_iff_maximal G C).mp hC').1
    obtain ⟨z, hzS, hzab⟩ :=
      hS.inter_pair_nonempty_of_isTwin (((isTwinSet_iff_maximal G C).mp hC').2.1 huC hvC huv)
    exact (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨z, hzS, by rcases hzab with rfl | rfl <;> assumption⟩
  have hsum_SC : ∑ C ∈ T, ((S : Set V) ∩ C).ncard = ((S : Set V) ∩ G.twinVertices).ncard :=
    sum_ncard_inter_twinSets_eq G (S : Set V)
  have hsum_le : ((S : Set V) ∩ G.twinVertices).ncard ≤ S.card := by
    simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard Set.inter_subset_left S.finite_toSet
  have hTcard : T.card = S.card := by rw [← Set.ncard_coe_finset T, hpart, ← hdim, hScard]
  have hsum_eq : ∑ C ∈ T, ((S : Set V) ∩ C).ncard = T.card := by
    have hle : T.card ≤ ∑ C ∈ T, ((S : Set V) ∩ C).ncard := by
      simpa [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum hC_ge
    omega
  have hS_sub : (S : Set V) ⊆ G.twinVertices := by
    have hinter_eq : (S : Set V) ∩ G.twinVertices = (S : Set V) :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left
        (by rw [← hsum_SC, hsum_eq, hTcard, Set.ncard_coe_finset]) S.finite_toSet
    exact hinter_eq ▸ Set.inter_subset_right
  have hC_eq_one : ∀ C ∈ T, ((S : Set V) ∩ C).ncard = 1 := by
    by_contra hnot; push Not at hnot; obtain ⟨C₀, hC₀T, hne⟩ := hnot
    have hlt := Finset.sum_lt_sum hC_ge ⟨C₀, hC₀T, lt_of_le_of_ne (hC_ge C₀ hC₀T) hne.symm⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt; omega
  refine ⟨hS.mono hS_sub, fun u hu ↦ ?_⟩
  by_cases huS : u ∈ (S : Set V)
  · rw [← G.sUnion_twinSets] at hu; obtain ⟨C, hCT_mem, huC⟩ := Set.mem_sUnion.mp hu
    obtain ⟨v, hvC, hvu⟩ : ∃ v ∈ C, v ≠ u := by
      by_contra hnone; push Not at hnone
      have hle := Set.ncard_le_ncard (fun w hw ↦ hnone w hw) (Set.finite_singleton u)
      simp [hcard C hCT_mem] at hle
    have hv_notS : v ∉ (S : Set V) := by
      intro hvS
      have hsub2 : ({u, v} : Set V) ⊆ (S : Set V) ∩ C := fun w hw ↦ by
        rcases Set.mem_insert_iff.mp hw with rfl | hwv
        · exact ⟨huS, huC⟩
        · rw [Set.mem_singleton_iff.mp hwv]; exact ⟨hvS, hvC⟩
      have hle2 := Set.ncard_le_ncard hsub2 (Set.toFinite _)
      rw [Set.ncard_pair hvu.symm, hC_eq_one C (Finset.mem_coe.mp (hpart.symm ▸ hCT_mem))] at hle2
      omega
    have htwin : G.IsTwin u v := ((isTwinSet_iff_maximal G C).mp hCT_mem).2.1 huC hvC hvu.symm
    refine (hS.diff_singleton_union_of_isTwin htwin hv_notS).mono ?_
    rintro w (⟨hwS, hwu⟩ | rfl)
    · exact ⟨hS_sub hwS, hwu⟩
    · exact ⟨G.sUnion_twinSets ▸ Set.mem_sUnion.mpr ⟨C, hCT_mem, hvC⟩, hvu⟩
  · exact hS.mono fun w hw ↦ ⟨hS_sub hw, fun hwu ↦ huS (hwu ▸ hw)⟩

/-- If every twin set of a finite graph `G` has cardinality `2` and
`G.metricDim = G.twinSets.ncard`, then `G.faultTolerantMetricDim = 2 * G.twinSets.ncard`. -/
theorem faultTolerantMetricDim_eq_two_mul_of_forall_ncard_eq_two [Finite V] {G : SimpleGraph V}
    (hcard : ∀ C ∈ G.twinSets, C.ncard = 2) (hdim : G.metricDim = G.twinSets.ncard) :
    G.faultTolerantMetricDim = 2 * G.twinSets.ncard := by
  classical
  let hfinT := Set.toFinite G.twinSets; let T := hfinT.toFinset
  have hpart : (T : Set (Set V)) = G.twinSets := hfinT.coe_toFinset
  have hsum : ∑ C ∈ T, C.ncard = G.twinVertices.ncard := by
    simpa [Set.univ_inter] using sum_ncard_inter_twinSets_eq G Set.univ
  have hsum2 : ∑ C ∈ T, C.ncard = ∑ _C ∈ T, 2 :=
    Finset.sum_congr rfl fun C hC ↦ hcard C (hpart ▸ hC)
  have htw_card : G.twinVertices.ncard = 2 * G.twinSets.ncard := by
    rw [← hsum, hsum2, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset T, hpart, mul_comm]
  apply le_antisymm
  · have hft := isFaultTolerantMetricGenerator_twinVertices_of_forall_ncard_eq_two hcard hdim
    have hcoe : ((Set.toFinite G.twinVertices).toFinset : Set V) = G.twinVertices :=
      Set.Finite.coe_toFinset _
    have hle := faultTolerantMetricDim_le_of_isFaultTolerantMetricGenerator (by rwa [hcoe])
    rwa [← Set.ncard_coe_finset (Set.toFinite G.twinVertices).toFinset, hcoe, htw_card] at hle
  · rw [← htw_card]; exact ncard_twinVertices_le_faultTolerantMetricDim G

/-- Unconditional swap replacement for edge metric generators. -/
theorem IsEdgeMetricGenerator.diff_singleton_union_of_isTwin {G : SimpleGraph V} {S : Set V}
    (hS : G.IsEdgeMetricGenerator S) {u v : V} (ht : G.IsTwin u v) (hv : v ∉ S) :
    G.IsEdgeMetricGenerator ((S \ {u}) ∪ {v}) := by
  by_cases hu : u ∈ S
  · exact (twinSwapIso_image_eq ht hu hv) ▸
      (twinSwapIso (Or.inr ht)).isEdgeMetricGenerator_iff.mpr hS
  · exact hS.mono (fun x hx ↦ Or.inl ⟨hx, fun h ↦ hu (h ▸ hx)⟩)

/-- Replacing a twin `u ∈ S` by `v ∉ S` in an edge metric basis yields another edge metric
basis. -/
theorem IsEdgeMetricBasis.diff_singleton_union_of_isTwin {G : SimpleGraph V} {S : Set V}
    (hS : G.IsEdgeMetricBasis S) {u v : V} (ht : G.IsTwin u v) (hu : u ∈ S) (hv : v ∉ S) :
    G.IsEdgeMetricBasis ((S \ {u}) ∪ {v}) :=
  (twinSwapIso_image_eq ht hu hv) ▸ (twinSwapIso (Or.inr ht)).isEdgeMetricBasis_iff.mpr hS

private lemma exists_common_neighbor_aux {G : SimpleGraph V} {u v a w : V}
    (ht : G.IsTwin u v) (ha : a = u ∨ a = v) (hwu : w ≠ u) (hwv : w ≠ v) (p : G.Walk a w) :
    ∃ x : V, x ≠ u ∧ x ≠ v ∧ G.Adj u x ∧ G.Adj v x := by
  induction p with
  | nil => rcases ha with rfl | rfl; exacts [(hwu rfl).elim, (hwv rfl).elim]
  | @cons a b w hadj q ih =>
    by_cases hbu : b = u; · exact ih (Or.inl hbu) hwu hwv
    · by_cases hbv : b = v; · exact ih (Or.inr hbv) hwu hwv
      · obtain ⟨-, hall⟩ := (isTwin_iff_forall_adj_of_ne G u v).mp ht
        rcases ha with rfl | rfl
        · exact ⟨b, hbu, hbv, hadj, (hall b hbu hbv).mp hadj⟩
        · exact ⟨b, hbu, hbv, (hall b hbu hbv).mpr hadj, hadj⟩

private lemma exists_three_ne_of_three_le_natCard (h : 3 ≤ Nat.card V) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hfin : Finite V := by
    by_contra hinf; rw [not_finite_iff_infinite] at hinf
    have h0 := @Nat.card_eq_zero_of_infinite V hinf; omega
  let _ : Fintype V := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card] at h
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card V)
  exact ⟨a, b, c, hab, hbc, hac⟩

/-- In a connected graph on at least `3` vertices, every pair of twins `u, v` has a common
neighbor `x ∉ {u, v}`. -/
theorem Connected.exists_common_neighbor_of_isTwin {G : SimpleGraph V} (hconn : G.Connected)
    (h3 : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c) {u v : V} (ht : G.IsTwin u v) :
    ∃ x : V, x ≠ u ∧ x ≠ v ∧ G.Adj u x ∧ G.Adj v x := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ := h3
  obtain ⟨w, hwu, hwv⟩ : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_cases hau : a = u
    · subst hau; by_cases hbv : b = v
      · subst hbv; exact ⟨c, hac.symm, hbc.symm⟩
      · exact ⟨b, hab.symm, hbv⟩
    · by_cases hav : a = v
      · subst hav; by_cases hbu : b = u
        · subst hbu; exact ⟨c, hbc.symm, hac.symm⟩
        · exact ⟨b, hbu, hab.symm⟩
      · exact ⟨a, hau, hav⟩
  obtain ⟨p⟩ := hconn u w; exact exists_common_neighbor_aux ht (Or.inl rfl) hwu hwv p

theorem Connected.exists_common_neighbor_of_isTwin_of_natCard {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) {u v : V} (ht : G.IsTwin u v) :
    ∃ x : V, x ≠ u ∧ x ≠ v ∧ G.Adj u x ∧ G.Adj v x :=
  hconn.exists_common_neighbor_of_isTwin (exists_three_ne_of_three_le_natCard hcard) ht

theorem Connected.exists_common_neighbor_of_isTwin_of_card [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {u v : V} (ht : G.IsTwin u v) :
    ∃ x : V, x ≠ u ∧ x ≠ v ∧ G.Adj u x ∧ G.Adj v x :=
  hconn.exists_common_neighbor_of_isTwin_of_natCard
    (by simpa [Nat.card_eq_fintype_card] using hcard) ht

/-- In a connected graph on at least `3` vertices, any edge metric generator intersects every
pair of twins `{u, v}`. -/
theorem Connected.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin {G : SimpleGraph V}
    (hconn : G.Connected) (h3 : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c) {S : Set V}
    (hS : G.IsEdgeMetricGenerator S) {u v : V} (ht : G.IsTwin u v) :
    (S ∩ {u, v}).Nonempty := by
  obtain ⟨x, hxu, hxv, hux, hvx⟩ := hconn.exists_common_neighbor_of_isTwin h3 ht
  let e₁ : G.edgeSet := ⟨s(u, x), hux⟩; let e₂ : G.edgeSet := ⟨s(v, x), hvx⟩
  have he : e₁ ≠ e₂ := fun h ↦ by
    have hmem : u ∈ e₂.1 := by rw [← congrArg Subtype.val h]; simp [e₁]
    rcases Sym2.mem_iff.mp (by simpa [e₂] using hmem) with rfl | rfl; exacts [ht.ne rfl, hxu rfl]
  obtain ⟨z, hzS, hdiff⟩ := hS he
  by_cases hzu : z = u
  · exact ⟨z, hzS, by simp [hzu]⟩
  · by_cases hzv : z = v
    · exact ⟨z, hzS, by simp [hzv]⟩
    · exfalso; let ψ : G ≃g G := twinSwapIso (Or.inr ht)
      have hmap : e₁.1.map ψ = e₂.1 := by simp [e₁, e₂, ψ, hxu, hxv]
      have hdist_eq : G.edgeEDist z e₂.1 = G.edgeEDist z e₁.1 := by
        rw [← hmap]; simpa [ψ, hzu, hzv] using ψ.edgeEDist_map z e₁.1
      exact hdiff hdist_eq.symm

/-- In a connected graph on at least `3` vertices, any edge metric basis intersects every pair
of twins `{u, v}` in at least `1` vertex. -/
theorem Connected.one_le_ncard_inter_of_isEdgeMetricBasis_of_isTwin {G : SimpleGraph V}
    (hconn : G.Connected) (h3 : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c) {S : Set V}
    (hS : G.IsEdgeMetricBasis S) {u v : V} (ht : G.IsTwin u v) : 1 ≤ (S ∩ {u, v}).ncard :=
  (Set.ncard_pos (hS.1.inter_of_left _)).mpr
    (hconn.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin h3 hS.2.1 ht)

/-- In a connected graph on at least `3` vertices, every fault-tolerant edge metric generator
contains all twin vertices of `G`. -/
theorem Connected.twinVertices_subset_of_isFaultTolerantEdgeMetricGenerator {G : SimpleGraph V}
    (hconn : G.Connected) (h3 : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c) {F : Set V}
    (hF : G.IsFaultTolerantEdgeMetricGenerator F) : G.twinVertices ⊆ F :=
  twinVertices_subset_of_ft hF.1 hF.2
    fun _ hS _ _ ht ↦ hconn.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin h3 hS ht

/-- On any finite connected graph of order at least `3`,
`G.twinVertices.ncard - G.twinSets.ncard ≤ G.edgeMetricDim`. -/
theorem Connected.ncard_twinVertices_sub_ncard_twinSets_le_edgeMetricDim [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) :
    G.twinVertices.ncard - G.twinSets.ncard ≤ G.edgeMetricDim := by
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  have h3 := exists_three_ne_of_three_le_natCard hcard
  simpa [Set.ncard_coe_finset, hScard] using
    ncard_twinVertices_sub_ncard_twinSets_le_of_inter_pair_nonempty
      fun _ _ ht ↦ hconn.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin h3 hS ht
theorem Connected.ncard_twinVertices_sub_ncard_twinSets_le_edgeMetricDim_of_card [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.twinVertices.ncard - G.twinSets.ncard ≤ G.edgeMetricDim :=
  hconn.ncard_twinVertices_sub_ncard_twinSets_le_edgeMetricDim
    (by simpa [Nat.card_eq_fintype_card] using hcard)
/-- On any finite connected graph of order at least `3`,
`G.twinVertices.ncard ≤ G.faultTolerantEdgeMetricDim`. -/
theorem Connected.ncard_twinVertices_le_faultTolerantEdgeMetricDim [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) :
    G.twinVertices.ncard ≤ G.faultTolerantEdgeMetricDim := by
  obtain ⟨F, hFcard, hF⟩ := G.exists_finset_card_eq_faultTolerantEdgeMetricDim
  have hsub := hconn.twinVertices_subset_of_isFaultTolerantEdgeMetricGenerator
    (exists_three_ne_of_three_le_natCard hcard) hF
  simpa [Set.ncard_coe_finset, hFcard] using Set.ncard_le_ncard hsub F.finite_toSet
theorem Connected.ncard_twinVertices_le_faultTolerantEdgeMetricDim_of_card [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.twinVertices.ncard ≤ G.faultTolerantEdgeMetricDim :=
  hconn.ncard_twinVertices_le_faultTolerantEdgeMetricDim
    (by simpa [Nat.card_eq_fintype_card] using hcard)

end TwinBounds

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma subsingleton_edgeSet_completeGraph_fin_two :
    Subsingleton (completeGraph (Fin 2)).edgeSet := by
  refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hs : ∀ x y : Fin 2, x ≠ y → s(x, y) = s(0, 1) := fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | rfl | exact Sym2.eq_swap
      have h1 : (completeGraph (Fin 2)).Adj a b := by simpa using he₁
      have h2 : (completeGraph (Fin 2)).Adj c d := by simpa using he₂
      dsimp only; rw [hs a b h1.ne, hs c d h2.ne]

theorem isTwin_completeGraph_fin_two_zero_one : (completeGraph (Fin 2)).IsTwin (0 : Fin 2) 1 :=
  Or.inr (isTrueTwin_top_iff.mpr (by decide))
theorem edgeMetricDim_completeGraph_fin_two : (completeGraph (Fin 2)).edgeMetricDim = 0 :=
  let _ := subsingleton_edgeSet_completeGraph_fin_two
  edgeMetricDim_eq_zero_of_subsingleton_edgeSet _
theorem faultTolerantEdgeMetricDim_completeGraph_fin_two :
    (completeGraph (Fin 2)).faultTolerantEdgeMetricDim = 0 :=
  let _ := subsingleton_edgeSet_completeGraph_fin_two
  faultTolerantEdgeMetricDim_eq_zero_of_subsingleton_edgeSet _
/-- Sharpness witness on `completeGraph (Fin 2)` showing `3 ≤ Fintype.card V` is required in
the edge-metric twin bounds. -/
theorem completeGraph_fin_two_witness :
    (completeGraph (Fin 2)).Connected ∧ (completeGraph (Fin 2)).IsTwin (0 : Fin 2) 1 ∧
      (completeGraph (Fin 2)).edgeMetricDim = 0 ∧
      (completeGraph (Fin 2)).faultTolerantEdgeMetricDim = 0 :=
  ⟨connected_top, isTwin_completeGraph_fin_two_zero_one,
    edgeMetricDim_completeGraph_fin_two, faultTolerantEdgeMetricDim_completeGraph_fin_two⟩

private lemma isTwin_starGraph_fin_four {u v : Fin 4} (hu : u ≠ 0 := by decide)
    (hv : v ≠ 0 := by decide) (huv : u ≠ v := by decide) :
    (starGraph (0 : Fin 4)).IsTwin u v :=
  Or.inl (isFalseTwin_iff_neighborSet_eq.mpr ⟨huv, Set.ext fun w ↦ by
    by_cases hw0 : w = 0 <;> simp [mem_neighborSet, starGraph_adj, hu, hv, hw0]⟩)

private lemma isMetricGenerator_starGraph_fin_four_pair {u v : Fin 4}
    (hu : u ≠ 0 := by decide) (hv : v ≠ 0 := by decide) (huv : u ≠ v := by decide) :
    (starGraph (0 : Fin 4)).IsMetricGenerator ({u, v} : Set (Fin 4)) := by
  rw [(connected_starGraph 0).isMetricGenerator_iff_dist]
  have hdist_r : ∀ a : Fin 4, a ≠ 0 → (starGraph (0 : Fin 4)).dist a 0 = 1 :=
    fun a ha ↦ dist_eq_one_iff_adj.mpr (starGraph_center_adj' ha.symm)
  have hdist_leaf : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b →
      (starGraph (0 : Fin 4)).dist a b = 2 := fun a b ha hb hab ↦ by
    have hle : (starGraph (0 : Fin 4)).dist a b ≤ 2 := dist_le
      (Walk.cons (starGraph_center_adj' ha.symm) (Walk.cons (starGraph_center_adj hb.symm) .nil))
    have hlt := (connected_starGraph 0).one_lt_dist_of_ne_of_not_adj hab
      (by simp [starGraph_adj, ha, hb])
    omega
  intro x y hxy
  by_cases hx : x ∈ ({u, v} : Set (Fin 4))
  · exact ⟨x, hx, by rw [dist_self]; exact ((connected_starGraph 0).pos_dist_of_ne hxy).ne⟩
  · by_cases hy : y ∈ ({u, v} : Set (Fin 4))
    · exact ⟨y, hy, by
        rw [dist_self]; exact ((connected_starGraph 0).pos_dist_of_ne hxy.symm).ne.symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx hy
      by_cases hx0 : x = 0
      · have hy0 : y ≠ 0 := hx0 ▸ hxy.symm
        exact ⟨u, by simp, by
          rw [hx0, hdist_r u hu, hdist_leaf u y hu hy0 (fun h ↦ hy.1 h.symm)]; decide⟩
      · have hy0 : y = 0 := by
          by_contra hy0
          have hcard5 : ({0, u, v, x, y} : Finset (Fin 4)).card = 5 := by
            rw [Finset.card_insert_of_notMem (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨hu.symm, hv.symm, fun h ↦ hx0 h.symm, fun h ↦ hy0 h.symm⟩),
              Finset.card_insert_of_notMem (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨huv, fun h ↦ hx.1 h.symm, fun h ↦ hy.1 h.symm⟩),
              Finset.card_insert_of_notMem (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h ↦ hx.2 h.symm, fun h ↦ hy.2 h.symm⟩),
              Finset.card_pair hxy]
          have hle4 :=
            (Finset.card_le_univ ({0, u, v, x, y} : Finset (Fin 4))).trans_eq (Fintype.card_fin 4)
          omega
        exact ⟨u, by simp, by
          rw [hy0, hdist_leaf u x hu hx0 (fun h ↦ hx.1 h.symm), hdist_r u hu]; decide⟩

private lemma two_le_card_of_three_pairs {S : Finset (Fin 4)}
    (h12 : ((S : Set (Fin 4)) ∩ {1, 2}).Nonempty)
    (h13 : ((S : Set (Fin 4)) ∩ {1, 3}).Nonempty)
    (h23 : ((S : Set (Fin 4)) ∩ {2, 3}).Nonempty) : 2 ≤ S.card := by
  by_contra hlt; have hle1 : S.card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨w, hw⟩
  obtain ⟨a, haS, ha12⟩ := h12; have haw : a = w := Finset.mem_singleton.mp (hw haS)
  obtain ⟨b, hbS, hb13⟩ := h13; have hbw : b = w := Finset.mem_singleton.mp (hw hbS)
  obtain ⟨c, hcS, hc23⟩ := h23; have hcw : c = w := Finset.mem_singleton.mp (hw hcS)
  rcases ha12 with rfl | rfl
  · rcases hc23 with h | h <;> rw [← haw, h] at hcw <;> exact absurd hcw (by decide)
  · rcases hb13 with h | h <;> rw [← haw, h] at hbw <;> exact absurd hbw (by decide)

private lemma twinVertices_starGraph_fin_four :
    ({1, 2, 3} : Set (Fin 4)) ⊆ (starGraph (0 : Fin 4)).twinVertices := by
  intro u hu; rcases hu with rfl | rfl | rfl
  · exact ⟨2, isTwin_starGraph_fin_four⟩
  · exact ⟨1, isTwin_starGraph_fin_four⟩
  · exact ⟨1, isTwin_starGraph_fin_four⟩

/-- Exact metric dimension of `starGraph (0 : Fin 4)` (`K_{1,3}`). -/
theorem metricDim_starGraph_fin_four : (starGraph (0 : Fin 4)).metricDim = 2 := by
  apply le_antisymm
  · have hgen := isMetricGenerator_starGraph_fin_four_pair (u := 1) (v := 2)
    exact (metricDim_le_of_isMetricGenerator (S := {1, 2}) (by simpa using hgen)).trans_eq
      (by decide)
  · obtain ⟨S, hcard, hS⟩ := (starGraph (0 : Fin 4)).exists_finset_card_eq_metricDim; rw [← hcard]
    exact two_le_card_of_three_pairs
      (hS.inter_pair_nonempty_of_isTwin (isTwin_starGraph_fin_four (u := 1) (v := 2)))
      (hS.inter_pair_nonempty_of_isTwin (isTwin_starGraph_fin_four (u := 1) (v := 3)))
      (hS.inter_pair_nonempty_of_isTwin (isTwin_starGraph_fin_four (u := 2) (v := 3)))

/-- Exact edge metric dimension of `starGraph (0 : Fin 4)` (`K_{1,3}`). -/
theorem edgeMetricDim_starGraph_fin_four : (starGraph (0 : Fin 4)).edgeMetricDim = 2 := by
  apply le_antisymm
  · exact ((connected_starGraph 0).edgeMetricDim_le_metricDim_of_isBipartite
      (IsBipartite.starGraph 0)).trans_eq metricDim_starGraph_fin_four
  · obtain ⟨S, hcard, hS⟩ := (starGraph (0 : Fin 4)).exists_finset_card_eq_edgeMetricDim
    have hc := connected_starGraph (0 : Fin 4)
    have h3 : ∃ a b c : Fin 4, a ≠ b ∧ b ≠ c ∧ a ≠ c := ⟨0, 1, 2, by decide, by decide, by decide⟩
    rw [← hcard]; exact two_le_card_of_three_pairs
      (hc.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin h3 hS
        (isTwin_starGraph_fin_four (u := 1) (v := 2)))
      (hc.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin h3 hS
        (isTwin_starGraph_fin_four (u := 1) (v := 3)))
      (hc.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin h3 hS
        (isTwin_starGraph_fin_four (u := 2) (v := 3)))

/-- Exact fault-tolerant metric dimension of `starGraph (0 : Fin 4)` (`K_{1,3}`). -/
theorem faultTolerantMetricDim_starGraph_fin_four :
    (starGraph (0 : Fin 4)).faultTolerantMetricDim = 3 := by
  have h12 := isMetricGenerator_starGraph_fin_four_pair (u := 1) (v := 2)
  have h13 := isMetricGenerator_starGraph_fin_four_pair (u := 1) (v := 3)
  have h23 := isMetricGenerator_starGraph_fin_four_pair (u := 2) (v := 3)
  have hft : (starGraph (0 : Fin 4)).IsFaultTolerantMetricGenerator
      (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    refine ⟨h12.mono (by rintro x (rfl | rfl) <;> simp), fun u hu ↦ ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact h23.mono (by rintro x (rfl | rfl) <;> simp)
    · exact h13.mono (by rintro x (rfl | rfl) <;> simp)
    · exact h12.mono (by rintro x (rfl | rfl) <;> simp)
  apply le_antisymm
  · exact (faultTolerantMetricDim_le_of_isFaultTolerantMetricGenerator hft).trans_eq (by decide)
  · obtain ⟨F, hcard, hF⟩ := (starGraph (0 : Fin 4)).exists_finset_card_eq_faultTolerantMetricDim
    exact hcard ▸ le_trans (by decide : 3 ≤ ({1, 2, 3} : Finset (Fin 4)).card)
      (Finset.card_le_card fun x hx ↦
        hF.twinVertices_subset (twinVertices_starGraph_fin_four (by simpa using hx)))

/-- Exact fault-tolerant edge metric dimension of `starGraph (0 : Fin 4)` (`K_{1,3}`). -/
theorem faultTolerantEdgeMetricDim_starGraph_fin_four :
    (starGraph (0 : Fin 4)).faultTolerantEdgeMetricDim = 3 := by
  apply le_antisymm
  · exact
      ((connected_starGraph 0).faultTolerantEdgeMetricDim_le_faultTolerantMetricDim_of_isBipartite
        (IsBipartite.starGraph 0)).trans_eq faultTolerantMetricDim_starGraph_fin_four
  · obtain ⟨F, hcard, hF⟩ :=
      (starGraph (0 : Fin 4)).exists_finset_card_eq_faultTolerantEdgeMetricDim
    have h3 : ∃ a b c : Fin 4, a ≠ b ∧ b ≠ c ∧ a ≠ c := ⟨0, 1, 2, by decide, by decide, by decide⟩
    exact hcard ▸ le_trans (by decide : 3 ≤ ({1, 2, 3} : Finset (Fin 4)).card)
      (Finset.card_le_card fun x hx ↦
        (connected_starGraph 0).twinVertices_subset_of_isFaultTolerantEdgeMetricGenerator h3 hF
          (twinVertices_starGraph_fin_four (by simpa using hx)))

/-- Joint witness on `starGraph (0 : Fin 4)` (`K_{1,3}`) realizing all four dimensions on a
connected bipartite graph. -/
theorem starGraph_fin_four_witness :
    (starGraph (0 : Fin 4)).Connected ∧ (starGraph (0 : Fin 4)).IsBipartite ∧
      (starGraph (0 : Fin 4)).metricDim = 2 ∧ (starGraph (0 : Fin 4)).edgeMetricDim = 2 ∧
      (starGraph (0 : Fin 4)).faultTolerantMetricDim = 3 ∧
      (starGraph (0 : Fin 4)).faultTolerantEdgeMetricDim = 3 :=
  ⟨connected_starGraph 0, IsBipartite.starGraph 0, metricDim_starGraph_fin_four,
    edgeMetricDim_starGraph_fin_four, faultTolerantMetricDim_starGraph_fin_four,
    faultTolerantEdgeMetricDim_starGraph_fin_four⟩

end Witnesses

end SimpleGraph
