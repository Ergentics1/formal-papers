module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle

import Mathlib.Tactic.FinCases

/-!
# Dominating Bicliques, $K \oplus S$ Graphs, and Biclique–Stable Decompositions

Reusable simple-graph theory for induced paths (`SimpleGraph.HasInducedPath`), bicliques
(`SimpleGraph.IsBiclique`, `SimpleGraph.IsBicliqueSet`), connected biclique sets
(`SimpleGraph.IsConnBicliqueSet`), graphs of type $K \oplus S$ (`SimpleGraph.IsTypeKS`), the
Liu–Zhou (1994) dominating-biclique characterization of finite $(P_6, C_6)$-free bipartite graphs,
and recursive vertex partitions into connected $K \oplus S$ induced subgraphs on canonical Mathlib
`SimpleGraph` carriers.

## Main declarations

* **Induced paths**: `HasInducedPath`, `hasInducedPath_def`, `hasInducedPath_iff`,
  `hasInducedPath_iff_isIndContained`, `HasInducedPath.of_embedding`, `Iso.hasInducedPath_iff`,
  `HasInducedPath.of_induce`, `hasInducedPath_induce_iff`, `HasInducedPath.induce_mono`,
  `HasInducedPath.self`, `HasInducedPath.card_le`, `HasInducedPath.le_card`,
  `pathGraphEmbeddingOfLE`, `pathGraphEmbeddingOfLE_def`, `pathGraphEmbeddingOfLE_apply`,
  `HasInducedPath.mono_le`, `not_hasInducedPath_of_le`, `isCograph_iff_not_hasInducedPath_four`,
  `IsCograph.not_hasInducedPath_of_four_le`, `hasInducedPath_six_of_tuple`,
  `hasInducedCycle_six_of_tuple`.
* **Bicliques and $K \oplus S$ graphs**: `IsBiclique`, `isBiclique_def`, `isBiclique_iff`,
  `IsBiclique.symm`, `isBiclique_comm`, `Embedding.isBiclique_image_iff`,
  `Iso.isBiclique_image_iff`, `isBiclique_induce_iff`, `isBiclique_preimage_induce_iff`,
  `IsBiclique.nontrivial_union`, `IsBiclique.connected_induce`, `IsBicliqueSet`,
  `isBicliqueSet_def`, `isBicliqueSet_iff`, `IsBiclique.isBicliqueSet`, `IsBicliqueSet.nonempty`,
  `IsBicliqueSet.nontrivial`, `IsBicliqueSet.two_le_ncard`, `IsBicliqueSet.connected_induce`,
  `Embedding.isBicliqueSet_image_iff`, `Iso.isBicliqueSet_image_iff`, `isBicliqueSet_induce_iff`,
  `isBicliqueSet_preimage_induce_iff`, `IsConnBicliqueSet`, `isConnBicliqueSet_def`,
  `isConnBicliqueSet_iff`, `isConnBicliqueSet_singleton`, `IsBicliqueSet.isConnBicliqueSet`,
  `IsConnBicliqueSet.nonempty`, `IsConnBicliqueSet.connected_induce`,
  `Embedding.isConnBicliqueSet_image_iff`, `Iso.isConnBicliqueSet_image_iff`,
  `isConnBicliqueSet_induce_iff`, `isConnBicliqueSet_iff_isBicliqueSet_of_nontrivial`,
  `isConnBicliqueSet_iff_connected_and_completeBipartite`, `IsTypeKS`, `isTypeKS_def`,
  `isTypeKS_iff`, `Iso.isTypeKS_iff`, `IsIndepSet.isDominatingSet_of_compl_of_no_isolated`,
  `Connected.isDominatingSet_of_disjoint_union_isIndepSet`, `Connected.not_isIsolated`,
  `Connected.isTypeKS_iff_exists_isConnBicliqueSet`, `Connected.isTypeKS_iff_exists_isBicliqueSet`,
  `Connected.exists_dominating_isConnBicliqueSet_of_isTypeKS`,
  `Connected.exists_dominating_isBicliqueSet_of_isTypeKS`.
* **Liu–Zhou theorem & $K \oplus S$ decompositions**:
  `not_exists_dominating_isConnBicliqueSet_of_le_cycleGraph_six`,
  `not_exists_dominating_isConnBicliqueSet_pathGraph_six`,
  `not_exists_dominating_isConnBicliqueSet_cycleGraph_six`,
  `IsBipartiteWith.exists_dominating_isBiclique_of_connected`,
  `IsBipartite.exists_dominating_isBiclique_of_connected`,
  `IsBipartite.exists_dominating_isConnBicliqueSet_of_connected`,
  `not_hasInducedPath_six_and_not_hasInducedCycle_six_of_forall_induce`,
  `IsBipartite.not_hasInducedPath_six_and_not_hasInducedCycle_six_iff`,
  `IsBipartite.not_hasInducedPath_six_and_not_hasInducedCycle_six_iff'`,
  `IsBipartite.tfae_not_hasInducedPath_six_and_not_hasInducedCycle_six`,
  `IsBipartite.exists_ks_partition_nontrivial`, `IsBipartite.exists_ks_partition`,
  `IsBipartite.exists_biclique_stable_partition_nontrivial`, `isTypeKS_cycleGraph_four`,
  `isTypeKS_pathGraph_five`, `not_isCograph_pathGraph_five`, `not_isTypeKS_pathGraph_six`,
  `not_isTypeKS_cycleGraph_six`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Induced Paths and Hereditary Monotonicity -/

section InducedPaths

variable {V W : Type*}

/-- A simple graph `G` has an **induced `k`-path** if `pathGraph k` embeds into `G`. -/
def HasInducedPath (G : SimpleGraph V) (k : ℕ) : Prop := Nonempty (pathGraph k ↪g G)

/-- Definitional expansion of `SimpleGraph.HasInducedPath`. -/
theorem hasInducedPath_def (G : SimpleGraph V) (k : ℕ) :
    G.HasInducedPath k = Nonempty (pathGraph k ↪g G) := rfl

/-- Logical characterization of `SimpleGraph.HasInducedPath`. -/
@[simp, grind =] theorem hasInducedPath_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasInducedPath k ↔ Nonempty (pathGraph k ↪g G) := Iff.rfl

/-- `G.HasInducedPath k` agrees with Mathlib's induced containment `pathGraph k ⊴ G`. -/
theorem hasInducedPath_iff_isIndContained (G : SimpleGraph V) (k : ℕ) :
    G.HasInducedPath k ↔ pathGraph k ⊴ G := Iff.rfl

/-- An induced `k`-path pushes forward along any induced graph embedding. -/
theorem HasInducedPath.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : G.HasInducedPath k) (f : G ↪g H) : H.HasInducedPath k :=
  let ⟨e⟩ := h; ⟨f.comp e⟩

/-- Graph isomorphisms preserve and reflect induced `k`-paths. -/
theorem Iso.hasInducedPath_iff {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G ≃g H) : G.HasInducedPath k ↔ H.HasInducedPath k :=
  ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ h.of_embedding e.symm.toEmbedding⟩

/-- An induced `k`-path in `G.induce s` yields an induced `k`-path in `G`. -/
theorem HasInducedPath.of_induce {G : SimpleGraph V} {s : Set V} {k : ℕ}
    (h : (G.induce s).HasInducedPath k) : G.HasInducedPath k :=
  h.of_embedding (Embedding.induce s)

/-- `G.induce s` has an induced `k`-path iff some `f : pathGraph k ↪g G` has range in `s`. -/
theorem hasInducedPath_induce_iff {G : SimpleGraph V} {s : Set V} {k : ℕ} :
    (G.induce s).HasInducedPath k ↔ ∃ f : pathGraph k ↪g G, Set.range f ⊆ s := by
  refine ⟨fun ⟨g⟩ ↦ ⟨(Embedding.induce s).comp g, ?_⟩, fun ⟨f, hf⟩ ↦ ⟨{
    toFun := fun i ↦ ⟨f i, hf ⟨i, rfl⟩⟩
    inj' := fun i j hij ↦ f.injective (congrArg Subtype.val hij)
    map_rel_iff' := f.map_adj_iff }⟩⟩
  rintro _ ⟨i, rfl⟩; exact (g i).2

/-- Monotonicity of induced `k`-paths with respect to inclusion of vertex subsets. -/
theorem HasInducedPath.induce_mono {G : SimpleGraph V} {s t : Set V} {k : ℕ}
    (hst : s ⊆ t) (h : (G.induce s).HasInducedPath k) : (G.induce t).HasInducedPath k :=
  h.of_embedding (G.induceHomOfLE hst)

/-- Every path graph `pathGraph k` contains itself as an induced `k`-path. -/
theorem HasInducedPath.self (k : ℕ) : (pathGraph k).HasInducedPath k := ⟨Embedding.refl⟩

/-- If a `Fintype` graph `G` has an induced `k`-path, then `k ≤ Fintype.card V`. -/
theorem HasInducedPath.card_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasInducedPath k) : k ≤ Fintype.card V := by
  obtain ⟨f⟩ := h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

/-- If a finite graph `G` has an induced `k`-path, then `k ≤ Nat.card V`. -/
theorem HasInducedPath.le_card [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasInducedPath k) : k ≤ Nat.card V := by
  cases nonempty_fintype V; simpa only [Nat.card_eq_fintype_card] using h.card_le

/-- Canonical prefix induced embedding `pathGraph m ↪g pathGraph n` via `Fin.castLE h`. -/
def pathGraphEmbeddingOfLE {m n : ℕ} (h : m ≤ n) : pathGraph m ↪g pathGraph n where
  toEmbedding := Fin.castLEEmb h
  map_rel_iff' := by simp [pathGraph_adj]

/-- Definitional expansion of `SimpleGraph.pathGraphEmbeddingOfLE`. -/
theorem pathGraphEmbeddingOfLE_def {m n : ℕ} (h : m ≤ n) :
    pathGraphEmbeddingOfLE h =
      { toEmbedding := Fin.castLEEmb h, map_rel_iff' := by simp [pathGraph_adj] } := rfl

/-- Evaluation of `SimpleGraph.pathGraphEmbeddingOfLE` on `i : Fin m`. -/
@[simp, grind =] theorem pathGraphEmbeddingOfLE_apply {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    pathGraphEmbeddingOfLE h i = Fin.castLE h i := rfl

/-- Downward monotonicity of `SimpleGraph.HasInducedPath` for `m ≤ n`. -/
theorem HasInducedPath.mono_le {G : SimpleGraph V} {m n : ℕ} (h : m ≤ n)
    (hn : G.HasInducedPath n) : G.HasInducedPath m :=
  let ⟨f⟩ := hn; ⟨f.comp (pathGraphEmbeddingOfLE h)⟩

/-- Contrapositive monotonicity: if `m ≤ n` and `¬ G.HasInducedPath m`, then
`¬ G.HasInducedPath n`. -/
theorem not_hasInducedPath_of_le {G : SimpleGraph V} {m n : ℕ} (h : m ≤ n)
    (hm : ¬ G.HasInducedPath m) : ¬ G.HasInducedPath n :=
  fun hn ↦ hm (hn.mono_le h)

/-- A simple graph `G` is a cograph (`P₄`-free) if and only if `¬ G.HasInducedPath 4`. -/
theorem isCograph_iff_not_hasInducedPath_four {G : SimpleGraph V} :
    G.IsCograph ↔ ¬ G.HasInducedPath 4 := by
  rw [isCograph_iff, hasInducedPath_iff, not_nonempty_iff]

/-- Every cograph avoids all induced paths of order `k ≥ 4`. -/
theorem IsCograph.not_hasInducedPath_of_four_le {G : SimpleGraph V} (hG : G.IsCograph) {k : ℕ}
    (hk : 4 ≤ k) : ¬ G.HasInducedPath k :=
  not_hasInducedPath_of_le hk (isCograph_iff_not_hasInducedPath_four.mp hG)

private def embeddingOfTwinFree {G : SimpleGraph V} {H : SimpleGraph (Fin 6)} (f : Fin 6 → V)
    (htwin : ∀ i j : Fin 6, (∀ k : Fin 6, H.Adj i k ↔ H.Adj j k) → i = j)
    (hadj : ∀ i j : Fin 6, G.Adj (f i) (f j) ↔ H.Adj i j) : H ↪g G :=
  ⟨⟨f, fun i j hij ↦ htwin i j fun k ↦ by rw [← hadj i k, ← hadj j k, hij]⟩, hadj _ _⟩

/-- Six vertices `v₀ ~ v₁ ~ v₂ ~ v₃ ~ v₄ ~ v₅` with no same-parity edges and no chords yield an
induced `6`-path in `G` (distinctness is automatic by twin-freeness of `pathGraph 6`). -/
theorem hasInducedPath_six_of_tuple {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅)
    (hn02 : ¬ G.Adj v₀ v₂) (hn04 : ¬ G.Adj v₀ v₄) (hn24 : ¬ G.Adj v₂ v₄)
    (hn13 : ¬ G.Adj v₁ v₃) (hn15 : ¬ G.Adj v₁ v₅) (hn35 : ¬ G.Adj v₃ v₅)
    (hn03 : ¬ G.Adj v₀ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn25 : ¬ G.Adj v₂ v₅)
    (hn05 : ¬ G.Adj v₀ v₅) : G.HasInducedPath 6 := by
  have hn20 := mt Adj.symm hn02; have hn40 := mt Adj.symm hn04; have hn42 := mt Adj.symm hn24
  have hn31 := mt Adj.symm hn13; have hn51 := mt Adj.symm hn15; have hn53 := mt Adj.symm hn35
  have hn30 := mt Adj.symm hn03; have hn41 := mt Adj.symm hn14; have hn52 := mt Adj.symm hn25
  have hn50 := mt Adj.symm hn05
  let f : Fin 6 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | 5 => v₅
  refine ⟨embeddingOfTwinFree f (by decide) fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [f, SimpleGraph.irrefl, h01, h01.symm, h12, h12.symm, h23, h23.symm,
      h34, h34.symm, h45, h45.symm, hn02, hn20, hn04, hn40, hn24, hn42, hn13, hn31,
      hn15, hn51, hn35, hn53, hn03, hn30, hn14, hn41, hn25, hn52, hn05, hn50,
      true_iff, false_iff] <;> decide

/-- Six vertices `v₀ ~ v₁ ~ v₂ ~ v₃ ~ v₄ ~ v₅ ~ v₀` with no same-parity edges and no internal
chords yield an induced `6`-cycle in `G` (distinctness is automatic by twin-freeness of
`cycleGraph 6`). -/
theorem hasInducedCycle_six_of_tuple {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h05 : G.Adj v₀ v₅)
    (hn02 : ¬ G.Adj v₀ v₂) (hn04 : ¬ G.Adj v₀ v₄) (hn24 : ¬ G.Adj v₂ v₄)
    (hn13 : ¬ G.Adj v₁ v₃) (hn15 : ¬ G.Adj v₁ v₅) (hn35 : ¬ G.Adj v₃ v₅)
    (hn03 : ¬ G.Adj v₀ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn25 : ¬ G.Adj v₂ v₅) :
    G.HasInducedCycle 6 := by
  have hn20 := mt Adj.symm hn02; have hn40 := mt Adj.symm hn04; have hn42 := mt Adj.symm hn24
  have hn31 := mt Adj.symm hn13; have hn51 := mt Adj.symm hn15; have hn53 := mt Adj.symm hn35
  have hn30 := mt Adj.symm hn03; have hn41 := mt Adj.symm hn14; have hn52 := mt Adj.symm hn25
  let f : Fin 6 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | 5 => v₅
  refine (hasInducedCycle_iff G 6).mpr ⟨embeddingOfTwinFree f (by decide) fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [f, SimpleGraph.irrefl, h01, h01.symm, h12, h12.symm, h23, h23.symm,
      h34, h34.symm, h45, h45.symm, h05, h05.symm, hn02, hn20, hn04, hn40, hn24, hn42,
      hn13, hn31, hn15, hn51, hn35, hn53, hn03, hn30, hn14, hn41, hn25, hn52,
      true_iff, false_iff] <;> decide

end InducedPaths

/-! ### 2. Bicliques, Connected Biclique Sets, and $K \oplus S$ Graphs -/

section BicliquesAndTypeKS

variable {V W : Type*}

private lemma isIndepSet_empty' (G : SimpleGraph V) : G.IsIndepSet ∅ := by simp [isIndepSet_iff]

private lemma isIndepSet_singleton' (G : SimpleGraph V) (v : V) : G.IsIndepSet {v} := by
  simp [isIndepSet_iff]

private lemma mem_or_of_union_eq_univ {α : Type*} {A B : Set α} (h : A ∪ B = Set.univ) (x : α) :
    x ∈ A ∨ x ∈ B := (Set.mem_union x A B).mp (h ▸ Set.mem_univ x)

/-- An ordered pair `(T, Z)` of vertex sets is a **biclique** in `G` if `T` and `Z` are nonempty,
disjoint, independent sets in `G`, and every vertex in `T` is adjacent to every vertex in `Z`. -/
def IsBiclique (G : SimpleGraph V) (T Z : Set V) : Prop :=
  T.Nonempty ∧ Z.Nonempty ∧ Disjoint T Z ∧ G.IsIndepSet T ∧ G.IsIndepSet Z ∧
    ∀ ⦃t⦄, t ∈ T → ∀ ⦃z⦄, z ∈ Z → G.Adj t z

/-- Definitional expansion of `SimpleGraph.IsBiclique`. -/
theorem isBiclique_def (G : SimpleGraph V) (T Z : Set V) :
    G.IsBiclique T Z = (T.Nonempty ∧ Z.Nonempty ∧ Disjoint T Z ∧ G.IsIndepSet T ∧ G.IsIndepSet Z ∧
      ∀ ⦃t⦄, t ∈ T → ∀ ⦃z⦄, z ∈ Z → G.Adj t z) := rfl

-- `@[simp]` omitted on `isBiclique_iff` so `@[simp] isBiclique_induce_iff` stays in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsBiclique`. -/
@[grind =] theorem isBiclique_iff {G : SimpleGraph V} {T Z : Set V} :
    G.IsBiclique T Z ↔ T.Nonempty ∧ Z.Nonempty ∧ Disjoint T Z ∧ G.IsIndepSet T ∧ G.IsIndepSet Z ∧
      ∀ ⦃t⦄, t ∈ T → ∀ ⦃z⦄, z ∈ Z → G.Adj t z := Iff.rfl

/-- Nonemptiness of the left part `T` of a biclique `(T, Z)`. -/
theorem IsBiclique.nonempty_left {G : SimpleGraph V} {T Z : Set V} (h : G.IsBiclique T Z) :
    T.Nonempty := h.1

/-- Nonemptiness of the right part `Z` of a biclique `(T, Z)`. -/
theorem IsBiclique.nonempty_right {G : SimpleGraph V} {T Z : Set V} (h : G.IsBiclique T Z) :
    Z.Nonempty := h.2.1

/-- Disjointness of the two parts `T` and `Z` of a biclique `(T, Z)`. -/
theorem IsBiclique.disjoint {G : SimpleGraph V} {T Z : Set V} (h : G.IsBiclique T Z) :
    Disjoint T Z := h.2.2.1

/-- Independence of the left part `T` of a biclique `(T, Z)`. -/
theorem IsBiclique.isIndepSet_left {G : SimpleGraph V} {T Z : Set V} (h : G.IsBiclique T Z) :
    G.IsIndepSet T := h.2.2.2.1

/-- Independence of the right part `Z` of a biclique `(T, Z)`. -/
theorem IsBiclique.isIndepSet_right {G : SimpleGraph V} {T Z : Set V} (h : G.IsBiclique T Z) :
    G.IsIndepSet Z := h.2.2.2.2.1

/-- Adjacency `G.Adj t z` for `t ∈ T` and `z ∈ Z` in a biclique `(T, Z)`. -/
theorem IsBiclique.adj {G : SimpleGraph V} {T Z : Set V} (h : G.IsBiclique T Z) {t z : V}
    (ht : t ∈ T) (hz : z ∈ Z) : G.Adj t z := h.2.2.2.2.2 ht hz

/-- Swapping `(T, Z) ↦ (Z, T)` preserves `SimpleGraph.IsBiclique`. -/
theorem IsBiclique.symm {G : SimpleGraph V} {T Z : Set V} (h : G.IsBiclique T Z) :
    G.IsBiclique Z T :=
  ⟨h.nonempty_right, h.nonempty_left, h.disjoint.symm, h.isIndepSet_right, h.isIndepSet_left,
    fun _ hz _ ht ↦ (h.adj ht hz).symm⟩

/-- Symmetry equivalence `(T, Z) ↔ (Z, T)` for `SimpleGraph.IsBiclique`. -/
theorem isBiclique_comm {G : SimpleGraph V} {T Z : Set V} :
    G.IsBiclique T Z ↔ G.IsBiclique Z T := ⟨IsBiclique.symm, IsBiclique.symm⟩

/-- Every induced graph embedding preserves and reflects `SimpleGraph.IsBiclique` on set images. -/
theorem Embedding.isBiclique_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {T Z : Set V} : H.IsBiclique (f '' T) (f '' Z) ↔ G.IsBiclique T Z := by
  have hind (S : Set V) : H.IsIndepSet (f '' S) ↔ G.IsIndepSet S := by
    rw [isIndepSet_iff, isIndepSet_iff]
    refine ⟨fun h u hu v hv hne ↦
      mt f.map_adj_iff.mpr (h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (f.injective.ne hne)), ?_⟩
    rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    exact mt f.map_adj_iff.mp (h hu hv fun huv ↦ hne (congrArg f huv))
  simp only [isBiclique_iff, Set.image_nonempty, Set.disjoint_image_iff f.injective, hind T, hind Z]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h t ht z hz ↦ f.map_adj_iff.mp (h ⟨t, ht, rfl⟩ ⟨z, hz, rfl⟩), ?_⟩
  rintro h _ ⟨t, ht, rfl⟩ _ ⟨z, hz, rfl⟩; exact f.map_adj_iff.mpr (h ht hz)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsBiclique` on set images. -/
theorem Iso.isBiclique_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T Z : Set V} : H.IsBiclique (e '' T) (e '' Z) ↔ G.IsBiclique T Z :=
  e.toEmbedding.isBiclique_image_iff

/-- Subset pairs in `G.induce s` form a biclique iff their ambient images form a biclique in `G`. -/
@[simp, grind =] theorem isBiclique_induce_iff {G : SimpleGraph V} {s : Set V} {T Z : Set s} :
    (G.induce s).IsBiclique T Z ↔ G.IsBiclique (Subtype.val '' T) (Subtype.val '' Z) :=
  (Embedding.induce s).isBiclique_image_iff.symm

/-- Preimages of `T, Z ⊆ s` form a biclique in `G.induce s` iff `(T, Z)` is a biclique in `G`. -/
theorem isBiclique_preimage_induce_iff {G : SimpleGraph V} {s T Z : Set V} (hT : T ⊆ s)
    (hZ : Z ⊆ s) :
    (G.induce s).IsBiclique (Subtype.val ⁻¹' T) (Subtype.val ⁻¹' Z) ↔ G.IsBiclique T Z := by
  rw [isBiclique_induce_iff, Subtype.image_preimage_coe s T, Subtype.image_preimage_coe s Z,
    Set.inter_eq_self_of_subset_right hT, Set.inter_eq_self_of_subset_right hZ]

/-- The union `T ∪ Z` of any biclique `(T, Z)` contains at least two distinct vertices. -/
theorem IsBiclique.nontrivial_union {G : SimpleGraph V} {T Z : Set V} (h : G.IsBiclique T Z) :
    (T ∪ Z).Nontrivial := by
  obtain ⟨t, ht⟩ := h.nonempty_left; obtain ⟨z, hz⟩ := h.nonempty_right
  exact ⟨t, Or.inl ht, z, Or.inr hz, fun heq ↦ Set.disjoint_left.mp h.disjoint ht (heq ▸ hz)⟩

/-- Every biclique `(T, Z)` induces a connected subgraph `G.induce (T ∪ Z)`. -/
theorem IsBiclique.connected_induce {G : SimpleGraph V} {T Z : Set V} (h : G.IsBiclique T Z) :
    (G.induce (T ∪ Z)).Connected := by
  obtain ⟨t₀, ht₀⟩ := h.nonempty_left; obtain ⟨z₀, hz₀⟩ := h.nonempty_right
  let r₀ : ↥(T ∪ Z) := ⟨t₀, Or.inl ht₀⟩; let s₀ : ↥(T ∪ Z) := ⟨z₀, Or.inr hz₀⟩
  have : Nonempty ↥(T ∪ Z) := ⟨r₀⟩
  have hreach (y : ↥(T ∪ Z)) : (G.induce (T ∪ Z)).Reachable r₀ y := by
    rcases y.2 with hyT | hyZ
    · exact (Adj.reachable (show (G.induce (T ∪ Z)).Adj r₀ s₀ from h.adj ht₀ hz₀)).trans
        (Adj.reachable (show (G.induce (T ∪ Z)).Adj s₀ y from (h.adj hyT hz₀).symm))
    · exact Adj.reachable (show (G.induce (T ∪ Z)).Adj r₀ y from h.adj ht₀ hyZ)
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- A vertex subset `K : Set V` is a **biclique set** (or proper biclique) in `G` if `K = T ∪ Z`
for some biclique `(T, Z)` in `G`. -/
def IsBicliqueSet (G : SimpleGraph V) (K : Set V) : Prop :=
  ∃ T Z : Set V, K = T ∪ Z ∧ G.IsBiclique T Z

/-- Definitional expansion of `SimpleGraph.IsBicliqueSet`. -/
theorem isBicliqueSet_def (G : SimpleGraph V) (K : Set V) :
    G.IsBicliqueSet K = ∃ T Z : Set V, K = T ∪ Z ∧ G.IsBiclique T Z := rfl

-- `@[simp]` omitted on `isBicliqueSet_iff` so `@[simp] isBicliqueSet_induce_iff` stays in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsBicliqueSet`. -/
@[grind =] theorem isBicliqueSet_iff {G : SimpleGraph V} {K : Set V} :
    G.IsBicliqueSet K ↔ ∃ T Z : Set V, K = T ∪ Z ∧ G.IsBiclique T Z := Iff.rfl

/-- The union `T ∪ Z` of a biclique `(T, Z)` is a biclique set. -/
theorem IsBiclique.isBicliqueSet {G : SimpleGraph V} {T Z : Set V} (h : G.IsBiclique T Z) :
    G.IsBicliqueSet (T ∪ Z) := ⟨T, Z, rfl, h⟩

/-- Every biclique set contains at least two distinct vertices. -/
theorem IsBicliqueSet.nontrivial {G : SimpleGraph V} {K : Set V} (h : G.IsBicliqueSet K) :
    K.Nontrivial := by obtain ⟨T, Z, rfl, hTZ⟩ := h; exact hTZ.nontrivial_union

/-- Every biclique set is nonempty. -/
theorem IsBicliqueSet.nonempty {G : SimpleGraph V} {K : Set V} (h : G.IsBicliqueSet K) :
    K.Nonempty := h.nontrivial.nonempty

/-- In a finite graph, every biclique set has cardinality at least `2`. -/
theorem IsBicliqueSet.two_le_ncard [Finite V] {G : SimpleGraph V} {K : Set V}
    (h : G.IsBicliqueSet K) : 2 ≤ K.ncard :=
  Set.one_lt_ncard_iff_nontrivial.mpr h.nontrivial

/-- Every biclique set `K` induces a connected subgraph `G.induce K`. -/
theorem IsBicliqueSet.connected_induce {G : SimpleGraph V} {K : Set V} (h : G.IsBicliqueSet K) :
    (G.induce K).Connected := by obtain ⟨T, Z, rfl, hTZ⟩ := h; exact hTZ.connected_induce

/-- Every induced graph embedding preserves and reflects `SimpleGraph.IsBicliqueSet` on images. -/
theorem Embedding.isBicliqueSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {K : Set V} : H.IsBicliqueSet (f '' K) ↔ G.IsBicliqueSet K := by
  refine ⟨fun ⟨T', Z', hK', hTZ'⟩ ↦ ⟨f ⁻¹' T', f ⁻¹' Z', ?_, ?_⟩, fun ⟨T, Z, hK, hTZ⟩ ↦
    ⟨f '' T, f '' Z, hK ▸ Set.image_union f T Z, f.isBiclique_image_iff.mpr hTZ⟩⟩
  · ext x; rw [← Set.preimage_union, Set.mem_preimage, ← hK', f.injective.mem_set_image]
  · have hT' : f '' (f ⁻¹' T') = T' := Set.image_preimage_eq_iff.mpr
      ((Set.subset_union_left.trans hK'.symm.subset).trans (Set.image_subset_range f K))
    have hZ' : f '' (f ⁻¹' Z') = Z' := Set.image_preimage_eq_iff.mpr
      ((Set.subset_union_right.trans hK'.symm.subset).trans (Set.image_subset_range f K))
    rw [← f.isBiclique_image_iff, hT', hZ']; exact hTZ'

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsBicliqueSet` on images. -/
theorem Iso.isBicliqueSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {K : Set V} : H.IsBicliqueSet (e '' K) ↔ G.IsBicliqueSet K :=
  e.toEmbedding.isBicliqueSet_image_iff

/-- `K : Set s` is a biclique set in `G.induce s` iff `Subtype.val '' K` is a biclique set in
`G`. -/
@[simp, grind =] theorem isBicliqueSet_induce_iff {G : SimpleGraph V} {s : Set V} {K : Set s} :
    (G.induce s).IsBicliqueSet K ↔ G.IsBicliqueSet (Subtype.val '' K) :=
  (Embedding.induce s).isBicliqueSet_image_iff.symm

/-- For `K ⊆ s`, `Subtype.val ⁻¹' K` is a biclique set in `G.induce s` iff `K` is a biclique set
in `G`. -/
theorem isBicliqueSet_preimage_induce_iff {G : SimpleGraph V} {s K : Set V} (hK : K ⊆ s) :
    (G.induce s).IsBicliqueSet (Subtype.val ⁻¹' K) ↔ G.IsBicliqueSet K := by
  rw [isBicliqueSet_induce_iff, Subtype.image_preimage_coe s K,
    Set.inter_eq_self_of_subset_right hK]

/-- A vertex subset `K : Set V` is a **connected biclique set** in `G` if either `K = {v}` is a
singleton or `K` is a proper biclique set (`SimpleGraph.IsBicliqueSet`). -/
def IsConnBicliqueSet (G : SimpleGraph V) (K : Set V) : Prop :=
  (∃ v : V, K = {v}) ∨ G.IsBicliqueSet K

/-- Definitional expansion of `SimpleGraph.IsConnBicliqueSet`. -/
theorem isConnBicliqueSet_def (G : SimpleGraph V) (K : Set V) :
    G.IsConnBicliqueSet K = ((∃ v : V, K = {v}) ∨ G.IsBicliqueSet K) := rfl

-- `@[simp]` omitted on `isConnBicliqueSet_iff` so `@[simp] isConnBicliqueSet_singleton` and
-- `@[simp] isConnBicliqueSet_induce_iff` stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsConnBicliqueSet`. -/
@[grind =] theorem isConnBicliqueSet_iff {G : SimpleGraph V} {K : Set V} :
    G.IsConnBicliqueSet K ↔ (∃ v : V, K = {v}) ∨ G.IsBicliqueSet K := Iff.rfl

/-- Every singleton `{v}` is a connected biclique set. -/
@[simp] theorem isConnBicliqueSet_singleton (G : SimpleGraph V) (v : V) :
    G.IsConnBicliqueSet {v} := Or.inl ⟨v, rfl⟩

/-- Every proper biclique set is a connected biclique set. -/
theorem IsBicliqueSet.isConnBicliqueSet {G : SimpleGraph V} {K : Set V} (h : G.IsBicliqueSet K) :
    G.IsConnBicliqueSet K := Or.inr h

/-- Every connected biclique set is nonempty. -/
theorem IsConnBicliqueSet.nonempty {G : SimpleGraph V} {K : Set V} (h : G.IsConnBicliqueSet K) :
    K.Nonempty := h.elim (fun ⟨v, hv⟩ ↦ hv ▸ Set.singleton_nonempty v) IsBicliqueSet.nonempty

/-- Every connected biclique set `K` induces a connected subgraph `G.induce K`. -/
theorem IsConnBicliqueSet.connected_induce {G : SimpleGraph V} {K : Set V}
    (h : G.IsConnBicliqueSet K) : (G.induce K).Connected := by
  rcases h with ⟨v, rfl⟩ | hbic
  · have : Nonempty ↥({v} : Set V) := ⟨⟨v, rfl⟩⟩
    exact ⟨fun x y ↦ Subsingleton.elim x y ▸ Reachable.rfl⟩
  · exact hbic.connected_induce

/-- Every induced graph embedding preserves and reflects `SimpleGraph.IsConnBicliqueSet` on
images. -/
theorem Embedding.isConnBicliqueSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {K : Set V} : H.IsConnBicliqueSet (f '' K) ↔ G.IsConnBicliqueSet K := by
  rw [isConnBicliqueSet_iff, isConnBicliqueSet_iff, f.isBicliqueSet_image_iff]
  refine or_congr ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨f v, hv ▸ Set.image_singleton⟩⟩ Iff.rfl
  obtain ⟨v, hvK⟩ := (hw ▸ Set.singleton_nonempty w : (f '' K).Nonempty).of_image
  have hfv : f v = w := Set.mem_singleton_iff.mp (hw ▸ Set.mem_image_of_mem f hvK)
  exact ⟨v, Set.eq_singleton_iff_unique_mem.mpr ⟨hvK, fun u huK ↦ f.injective <|
    (Set.mem_singleton_iff.mp (hw ▸ Set.mem_image_of_mem f huK)).trans hfv.symm⟩⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsConnBicliqueSet` on images. -/
theorem Iso.isConnBicliqueSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {K : Set V} : H.IsConnBicliqueSet (e '' K) ↔ G.IsConnBicliqueSet K :=
  e.toEmbedding.isConnBicliqueSet_image_iff

/-- `K : Set s` is a connected biclique set in `G.induce s` iff `Subtype.val '' K` is a connected
biclique set in `G`. -/
@[simp, grind =] theorem isConnBicliqueSet_induce_iff {G : SimpleGraph V} {s : Set V}
    {K : Set s} : (G.induce s).IsConnBicliqueSet K ↔ G.IsConnBicliqueSet (Subtype.val '' K) :=
  (Embedding.induce s).isConnBicliqueSet_image_iff.symm

/-- On a nontrivial subset `K` (`|K| ≥ 2`), `IsConnBicliqueSet` coincides with `IsBicliqueSet`. -/
theorem isConnBicliqueSet_iff_isBicliqueSet_of_nontrivial {G : SimpleGraph V} {K : Set V}
    (hK : K.Nontrivial) : G.IsConnBicliqueSet K ↔ G.IsBicliqueSet K :=
  ⟨fun h ↦ h.resolve_left fun ⟨_, hv⟩ ↦ Set.not_nontrivial_singleton (hv ▸ hK),
    IsBicliqueSet.isConnBicliqueSet⟩

private lemma singleton_of_connected_induce_isIndepSet {G : SimpleGraph V} {K : Set V}
    (hconn : (G.induce K).Connected) (hK : G.IsIndepSet K) : ∃ v : V, K = {v} := by
  obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
  refine ⟨v, Set.eq_singleton_iff_unique_mem.mpr ⟨hv, fun u hu ↦ ?_⟩⟩
  obtain ⟨p⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  cases p with
  | nil => rfl
  | @cons _ w _ hadj_uw _ => exact (hK hu w.2 (Subtype.coe_ne_coe.mpr hadj_uw.ne) hadj_uw).elim

/-- Characterization of connected biclique sets: `K` is a connected biclique set iff `G.induce K`
is connected and `K = T ∪ Z` for two disjoint (possibly empty) independent sets `T, Z` with all
cross-edges present. -/
theorem isConnBicliqueSet_iff_connected_and_completeBipartite {G : SimpleGraph V} {K : Set V} :
    G.IsConnBicliqueSet K ↔
      (G.induce K).Connected ∧
        ∃ T Z : Set V, Disjoint T Z ∧ K = T ∪ Z ∧ G.IsIndepSet T ∧ G.IsIndepSet Z ∧
          ∀ ⦃t⦄, t ∈ T → ∀ ⦃z⦄, z ∈ Z → G.Adj t z := by
  refine ⟨fun h ↦ ⟨h.connected_induce, ?_⟩, fun ⟨hconn, T, Z, hdisj, hK, hT, hZ, hadj⟩ ↦ ?_⟩
  · rcases h with ⟨v, rfl⟩ | ⟨T, Z, rfl, hTZ⟩
    · exact ⟨{v}, ∅, Set.disjoint_empty {v}, (Set.union_empty {v}).symm,
        isIndepSet_singleton' G v, isIndepSet_empty' G, fun _ _ _ hz ↦ hz.elim⟩
    · exact ⟨T, Z, hTZ.disjoint, rfl, hTZ.isIndepSet_left, hTZ.isIndepSet_right,
        fun _ ht _ hz ↦ hTZ.adj ht hz⟩
  · by_cases hTne : T.Nonempty
    · by_cases hZne : Z.Nonempty
      · exact Or.inr ⟨T, Z, hK, hTne, hZne, hdisj, hT, hZ, hadj⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hZne, Set.union_empty] at hK
        exact Or.inl (singleton_of_connected_induce_isIndepSet hconn (hK ▸ hT))
    · rw [Set.not_nonempty_iff_eq_empty.mp hTne, Set.empty_union] at hK
      exact Or.inl (singleton_of_connected_induce_isIndepSet hconn (hK ▸ hZ))

/-- A simple graph `G` is **of type $K \oplus S$** (Fouquet–Giakoumakis–Vanherpe 1999) if either
`G` has an isolated vertex or `V` partitions into a proper biclique set `K` and an independent set
`S`. -/
def IsTypeKS (G : SimpleGraph V) : Prop :=
  (∃ v : V, G.IsIsolated v) ∨
    ∃ K S : Set V, Disjoint K S ∧ K ∪ S = Set.univ ∧ G.IsBicliqueSet K ∧ G.IsIndepSet S

/-- Definitional expansion of `SimpleGraph.IsTypeKS`. -/
theorem isTypeKS_def (G : SimpleGraph V) :
    G.IsTypeKS = ((∃ v : V, G.IsIsolated v) ∨
      ∃ K S : Set V, Disjoint K S ∧ K ∪ S = Set.univ ∧ G.IsBicliqueSet K ∧ G.IsIndepSet S) := rfl

/-- Logical characterization of `SimpleGraph.IsTypeKS`. -/
@[grind =] theorem isTypeKS_iff {G : SimpleGraph V} :
    G.IsTypeKS ↔ (∃ v : V, G.IsIsolated v) ∨
      ∃ K S : Set V, Disjoint K S ∧ K ∪ S = Set.univ ∧ G.IsBicliqueSet K ∧ G.IsIndepSet S :=
  Iff.rfl

private lemma isTypeKS_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : G.IsTypeKS) : H.IsTypeKS := by
  rcases h with ⟨v, hv⟩ | ⟨K, S, hdisj, huniv, hK, hS⟩
  · exact Or.inl ⟨e v, fun w hadj ↦ hv (e.symm w)
      (e.map_adj_iff.mp (by simpa [e.apply_symm_apply] using hadj))⟩
  · refine Or.inr ⟨e '' K, e '' S, (Set.disjoint_image_iff e.injective).mpr hdisj, ?_,
      e.isBicliqueSet_image_iff.mpr hK, ?_⟩
    · rw [← Set.image_union, huniv, Set.image_univ_of_surjective e.surjective]
    · rw [isIndepSet_iff]; rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
      exact mt e.map_adj_iff.mp (hS hu hv fun huv ↦ hne (congrArg e huv))

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsTypeKS`. -/
theorem Iso.isTypeKS_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTypeKS ↔ H.IsTypeKS := ⟨isTypeKS_of_iso e, isTypeKS_of_iso e.symm⟩

/-- In a graph without isolated vertices, if `V = K ⊔ S` with `S` independent, then `K` dominates
`G`. -/
theorem IsIndepSet.isDominatingSet_of_compl_of_no_isolated {G : SimpleGraph V} {K S : Set V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) (hdisj : Disjoint K S) (huniv : K ∪ S = Set.univ)
    (hS : G.IsIndepSet S) : G.IsDominatingSet K := by
  let _ := hdisj; rw [isDominatingSet_iff]; intro u
  refine or_iff_not_imp_left.mpr fun huK ↦ ?_
  have huS : u ∈ S := (mem_or_of_union_eq_univ huniv u).resolve_left huK
  obtain ⟨v, hadj⟩ := exists_adj_iff_not_isIsolated.mpr (hno u)
  exact ⟨v, (mem_or_of_union_eq_univ huniv v).resolve_right fun hvS ↦ hS huS hvS hadj.ne hadj, hadj⟩

/-- In a connected graph, if `V = K ⊔ S` with `K` nonempty and `S` independent, then `K` dominates
`G`. -/
theorem Connected.isDominatingSet_of_disjoint_union_isIndepSet {G : SimpleGraph V} {K S : Set V}
    (hconn : G.Connected) (hdisj : Disjoint K S) (huniv : K ∪ S = Set.univ) (hK : K.Nonempty)
    (hS : G.IsIndepSet S) : G.IsDominatingSet K := by
  let _ := hdisj; rw [isDominatingSet_iff]; intro u
  refine or_iff_not_imp_left.mpr fun huK ↦ ?_
  have huS : u ∈ S := (mem_or_of_union_eq_univ huniv u).resolve_left huK
  obtain ⟨k₀, hk₀⟩ := hK; obtain ⟨p⟩ := hconn.preconnected u k₀
  cases p with
  | nil => exact absurd hk₀ huK
  | @cons _ v _ hadj _ =>
    exact ⟨v, (mem_or_of_union_eq_univ huniv v).resolve_right fun hvS ↦
      hS huS hvS hadj.ne hadj, hadj⟩

/-- A connected graph on a nontrivial vertex type has no isolated vertices. -/
theorem Connected.not_isIsolated [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    ¬ G.IsIsolated v := by
  obtain ⟨w, hne⟩ := exists_ne v; obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj _ => exact fun hiso ↦ hiso u hadj

/-- On a connected graph, `IsTypeKS` is equivalent to partitioning `V` into a connected biclique
set `K` and an independent set `S`. -/
theorem Connected.isTypeKS_iff_exists_isConnBicliqueSet {G : SimpleGraph V} (hconn : G.Connected) :
    G.IsTypeKS ↔
      ∃ K S : Set V, Disjoint K S ∧ K ∪ S = Set.univ ∧ G.IsConnBicliqueSet K ∧ G.IsIndepSet S := by
  refine ⟨fun h ↦ ?_, fun ⟨K, S, hdisj, huniv, hK, hS⟩ ↦ ?_⟩
  · rcases h with ⟨v, hv⟩ | ⟨K, S, hdisj, huniv, hK, hS⟩
    · have huniv_v : ({v} : Set V) = Set.univ := by
        ext w; simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
        obtain ⟨p⟩ := hconn.preconnected v w
        cases p with
        | nil => rfl
        | @cons _ u _ hadj _ => exact (hv u hadj).elim
      exact ⟨{v}, ∅, Set.disjoint_empty {v}, by rw [Set.union_empty, huniv_v],
        isConnBicliqueSet_singleton G v, isIndepSet_empty' G⟩
    · exact ⟨K, S, hdisj, huniv, hK.isConnBicliqueSet, hS⟩
  · rcases hK with ⟨v, rfl⟩ | hbic
    · by_cases hiso : G.IsIsolated v
      · exact Or.inl ⟨v, hiso⟩
      · have hZne : (G.neighborSet v).Nonempty := G.neighborSet_nonempty.mpr hiso
        have hZS : G.neighborSet v ⊆ S := fun z hz ↦
          (mem_or_of_union_eq_univ huniv z).resolve_left fun hzv ↦
            G.ne_of_adj hz (Set.mem_singleton_iff.mp hzv).symm
        have hbic' : G.IsBiclique {v} (G.neighborSet v) :=
          ⟨Set.singleton_nonempty v, hZne, Set.disjoint_singleton_left.mpr (G.loopless.irrefl v),
            isIndepSet_singleton' G v, hS.mono hZS,
            fun _ ht _ hz ↦ Set.mem_singleton_iff.mp ht ▸ hz⟩
        refine Or.inr ⟨{v} ∪ G.neighborSet v, S \ G.neighborSet v,
          Disjoint.union_left (hdisj.mono_right Set.sdiff_subset) disjoint_sdiff_self_right, ?_,
          hbic'.isBicliqueSet, hS.mono Set.sdiff_subset⟩
        rw [Set.union_assoc, Set.union_sdiff_self, Set.union_eq_self_of_subset_left hZS, huniv]
    · exact Or.inr ⟨K, S, hdisj, huniv, hbic, hS⟩

/-- On a nontrivial connected graph, `IsTypeKS` is equivalent to partitioning `V` into a proper
biclique set `K` and an independent set `S`. -/
theorem Connected.isTypeKS_iff_exists_isBicliqueSet [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.IsTypeKS ↔
      ∃ K S : Set V, Disjoint K S ∧ K ∪ S = Set.univ ∧ G.IsBicliqueSet K ∧ G.IsIndepSet S :=
  ⟨fun h ↦ h.resolve_left fun ⟨v, hv⟩ ↦ hconn.not_isIsolated v hv, Or.inr⟩

/-- Every connected graph of type $K \oplus S$ admits a partition `V = K ⊔ S` into a dominating
connected biclique set `K` and an independent set `S`. -/
theorem Connected.exists_dominating_isConnBicliqueSet_of_isTypeKS {G : SimpleGraph V}
    (hconn : G.Connected) (hKS : G.IsTypeKS) :
    ∃ K S : Set V, Disjoint K S ∧ K ∪ S = Set.univ ∧ G.IsConnBicliqueSet K ∧
      G.IsDominatingSet K ∧ G.IsIndepSet S := by
  obtain ⟨K, S, hdisj, huniv, hK, hS⟩ := hconn.isTypeKS_iff_exists_isConnBicliqueSet.mp hKS
  exact ⟨K, S, hdisj, huniv, hK,
    hconn.isDominatingSet_of_disjoint_union_isIndepSet hdisj huniv hK.nonempty hS, hS⟩

/-- Every nontrivial connected graph of type $K \oplus S$ admits a partition `V = K ⊔ S` into a
dominating proper biclique set `K` and an independent set `S`. -/
theorem Connected.exists_dominating_isBicliqueSet_of_isTypeKS [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hKS : G.IsTypeKS) :
    ∃ K S : Set V, Disjoint K S ∧ K ∪ S = Set.univ ∧ G.IsBicliqueSet K ∧
      G.IsDominatingSet K ∧ G.IsIndepSet S := by
  obtain ⟨K, S, hdisj, huniv, hK, hS⟩ := hconn.isTypeKS_iff_exists_isBicliqueSet.mp hKS
  exact ⟨K, S, hdisj, huniv, hK,
    hconn.isDominatingSet_of_disjoint_union_isIndepSet hdisj huniv hK.nonempty hS, hS⟩

end BicliquesAndTypeKS

/-! ### 3. Liu–Zhou (1994) Dominating Biclique Theorem -/

section LiuZhou

variable {V : Type*}

private lemma cycleGraph_six_common_neighbors_subsingleton :
    ∀ t₀ t₁ : Fin 6, t₁ ≠ t₀ →
      ((Finset.univ.filter fun z : Fin 6 ↦
        (cycleGraph 6).Adj t₀ z ∧ (cycleGraph 6).Adj t₁ z).card ≤ 1) := by decide

private lemma cycleGraph_six_closedNeighborSet_not_dominating :
    ∀ c : Fin 6, ∃ w : Fin 6, ∀ x : Fin 6,
      (x = c ∨ (cycleGraph 6).Adj c x) → x ≠ w ∧ ¬ (cycleGraph 6).Adj w x := by decide

/-- No spanning subgraph `G ≤ cycleGraph 6` admits a subset `K` that is both a connected biclique
set in `G` and a dominating set of `G`. -/
theorem not_exists_dominating_isConnBicliqueSet_of_le_cycleGraph_six {G : SimpleGraph (Fin 6)}
    (hle : G ≤ cycleGraph 6) :
    ¬ ∃ K : Set (Fin 6), G.IsConnBicliqueSet K ∧ G.IsDominatingSet K := by
  rintro ⟨K, hK, hdom⟩
  have hsub : ∃ c : Fin 6, K ⊆ (cycleGraph 6).closedNeighborSet c := by
    rcases hK with ⟨c, rfl⟩ | ⟨T, Z, rfl, hTZ⟩
    · exact ⟨c, Set.singleton_subset_iff.mpr (self_mem_closedNeighborSet _ c)⟩
    · obtain ⟨t₀, ht₀⟩ := hTZ.nonempty_left; obtain ⟨z₀, hz₀⟩ := hTZ.nonempty_right
      by_cases hallT : ∀ t ∈ T, t = t₀
      · refine ⟨t₀, Set.union_subset (fun t ht ↦ ?_) (fun z hz ↦ Or.inr (hle (hTZ.adj ht₀ hz)))⟩
        rw [hallT t ht]; exact self_mem_closedNeighborSet _ t₀
      · push Not at hallT; obtain ⟨t₁, ht₁, hne⟩ := hallT
        have hcard := cycleGraph_six_common_neighbors_subsingleton t₀ t₁ hne
        have hz_eq (z : Fin 6) (hz : z ∈ Z) : z = z₀ :=
          Finset.card_le_one.mp hcard z
            (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hle (hTZ.adj ht₀ hz), hle (hTZ.adj ht₁ hz)⟩)
            z₀ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ z₀, hle (hTZ.adj ht₀ hz₀), hle (hTZ.adj ht₁ hz₀)⟩)
        refine ⟨z₀, Set.union_subset (fun t ht ↦ Or.inr (hle (hTZ.adj ht hz₀)).symm)
          (fun z hz ↦ ?_)⟩
        rw [hz_eq z hz]; exact self_mem_closedNeighborSet _ z₀
  obtain ⟨c, hc⟩ := hsub
  obtain ⟨w, hw⟩ := cycleGraph_six_closedNeighborSet_not_dominating c
  obtain ⟨x, hx, hadj⟩ :=
    (isDominatingSet_iff.mp ((hdom.of_le hle).mono hc) w).resolve_left fun h ↦ (hw w h).1 rfl
  exact (hw x hx).2 hadj

/-- `pathGraph 6` has no dominating connected biclique set. -/
theorem not_exists_dominating_isConnBicliqueSet_pathGraph_six :
    ¬ ∃ K : Set (Fin 6), (pathGraph 6).IsConnBicliqueSet K ∧ (pathGraph 6).IsDominatingSet K :=
  not_exists_dominating_isConnBicliqueSet_of_le_cycleGraph_six pathGraph_le_cycleGraph

/-- `cycleGraph 6` has no dominating connected biclique set. -/
theorem not_exists_dominating_isConnBicliqueSet_cycleGraph_six :
    ¬ ∃ K : Set (Fin 6), (cycleGraph 6).IsConnBicliqueSet K ∧ (cycleGraph 6).IsDominatingSet K :=
  not_exists_dominating_isConnBicliqueSet_of_le_cycleGraph_six le_rfl

/-- One-sided core obstruction step of Liu and Zhou (1994): if `(T, Z)` maximizes `|N_G[T ∪ Z]|`
among bicliques with `T ⊆ U` and `Z ⊆ W`, and a boundary edge `y ~ x` has `y ∈ N_G[T ∪ Z]` and
`x ∈ W \ N_G[T ∪ Z]`, then `G` contains an induced `P₆` or `C₆`. -/
private lemma liu_zhou_boundary_step [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U W : Set V}
    (hbip : G.IsBipartiteWith U W) (huniv : U ∪ W = Set.univ)
    (hp6 : ¬ G.HasInducedPath 6) (hc6 : ¬ G.HasInducedCycle 6)
    {T Z : Finset V} (hTU : (T : Set V) ⊆ U) (hZW : (Z : Set V) ⊆ W)
    (hTZ : G.IsBiclique (T : Set V) (Z : Set V))
    (hmax : ∀ T' Z' : Finset V, (T' : Set V) ⊆ U → (Z' : Set V) ⊆ W →
      G.IsBiclique (T' : Set V) (Z' : Set V) →
      (G.finsetClosedNeighborFinset (T' ∪ Z')).card ≤
        (G.finsetClosedNeighborFinset (T ∪ Z)).card)
    {y x : V} (hy : y ∈ G.setClosedNeighborSet ((T : Set V) ∪ Z))
    (hx : x ∉ G.setClosedNeighborSet ((T : Set V) ∪ Z))
    (hyx : G.Adj y x) (hxW : x ∈ W) : False := by
  classical
  have hUindep : G.IsIndepSet U := fun u₁ hu₁ u₂ hu₂ _ hadj ↦
    Set.disjoint_left.mp hbip.disjoint hu₂ (hbip.mem_of_mem_adj hu₁ hadj)
  have hWindep : G.IsIndepSet W := fun w₁ hw₁ w₂ hw₂ _ hadj ↦
    Set.disjoint_right.mp hbip.disjoint hw₂ (hbip.mem_of_mem_adj' hw₁ hadj.symm)
  have hyU : y ∈ U := hbip.mem_of_mem_adj' hxW hyx
  have hy_not_T : y ∉ (T : Set V) := fun hyT ↦
    hx ((mem_setClosedNeighborSet G _ x).mpr (Or.inr ⟨y, Or.inl hyT, hyx⟩))
  have hy_not_Z : y ∉ (Z : Set V) := fun hyZ ↦ Set.disjoint_left.mp hbip.disjoint hyU (hZW hyZ)
  have hy_adj_Z : ∃ z₁ ∈ Z, G.Adj y z₁ := by
    rcases (mem_setClosedNeighborSet G _ y).mp hy with hyTZ | ⟨z₁, hz₁T | hz₁Z, hadj⟩
    · exact (hyTZ.elim hy_not_T hy_not_Z).elim
    · exact (hUindep (hTU hz₁T) hyU hadj.ne hadj).elim
    · exact ⟨z₁, hz₁Z, hadj.symm⟩
  obtain ⟨z₁, hz₁Z, hyz₁⟩ := hy_adj_Z
  let T' : Finset V := insert y T; let Z' : Finset V := Z.filter (fun z ↦ G.Adj y z)
  have hT'U : (T' : Set V) ⊆ U := by rw [Finset.coe_insert]; exact Set.insert_subset hyU hTU
  have hZ'Z : (Z' : Set V) ⊆ (Z : Set V) := fun z hz ↦ (Finset.mem_filter.mp hz).1
  have hZ'W : (Z' : Set V) ⊆ W := hZ'Z.trans hZW
  have hz₁Z' : z₁ ∈ Z' := Finset.mem_filter.mpr ⟨hz₁Z, hyz₁⟩
  have hT'Z'_bic : G.IsBiclique (T' : Set V) (Z' : Set V) :=
    ⟨⟨y, Finset.mem_coe.mpr (Finset.mem_insert_self y T)⟩, ⟨z₁, hz₁Z'⟩,
      hbip.disjoint.mono hT'U hZ'W, hUindep.mono hT'U, hWindep.mono hZ'W, fun t ht z hz ↦
        (Finset.mem_insert.mp ht).elim (fun hty ↦ hty ▸ (Finset.mem_filter.mp hz).2)
          (fun htT ↦ hTZ.adj htT (hZ'Z hz))⟩
  have hx_mem' : x ∈ G.setClosedNeighborSet ((T' : Set V) ∪ Z') :=
    (mem_setClosedNeighborSet G _ x).mpr (Or.inr ⟨y, Or.inl (Finset.mem_insert_self y T), hyx⟩)
  have hnot_sub : ¬ G.setClosedNeighborSet ((T : Set V) ∪ Z) ⊆
      G.setClosedNeighborSet ((T' : Set V) ∪ Z') := fun hsub ↦ by
    have hssub : G.finsetClosedNeighborFinset (T ∪ Z) ⊂
        G.finsetClosedNeighborFinset (T' ∪ Z') := by
      rw [← Finset.coe_ssubset, coe_finsetClosedNeighborFinset, coe_finsetClosedNeighborFinset,
        Finset.coe_union, Finset.coe_union]
      exact Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hx (heq ▸ hx_mem')⟩
    exact Nat.not_lt_of_ge (hmax T' Z' hT'U hZ'W hT'Z'_bic) (Finset.card_lt_card hssub)
  obtain ⟨u', hu'_in, hu'_out⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨t₁, ht₁T⟩ := hTZ.nonempty_left
  have hu'_not_W : u' ∉ W := fun hu'W ↦ hu'_out <| (mem_setClosedNeighborSet G _ u').mpr <| by
    rcases (mem_setClosedNeighborSet G _ u').mp hu'_in with (hu'T | hu'Z) | ⟨q, hqT | hqZ, hadj⟩
    · exact absurd hu'W (Set.disjoint_left.mp hbip.disjoint (hTU hu'T))
    · exact Or.inr ⟨t₁, Or.inl (Finset.mem_insert_of_mem ht₁T), hTZ.adj ht₁T hu'Z⟩
    · exact Or.inr ⟨q, Or.inl (Finset.mem_insert_of_mem hqT), hadj⟩
    · exact (hWindep (hZW hqZ) hu'W hadj.ne hadj).elim
  have hu'U : u' ∈ U := (mem_or_of_union_eq_univ huniv u').resolve_right hu'_not_W
  have hu'_not_T' : u' ∉ (T' : Set V) := fun hm ↦
    hu'_out ((mem_setClosedNeighborSet G _ u').mpr (Or.inl (Or.inl hm)))
  have hu'_not_T : u' ∉ (T : Set V) := fun hm ↦ hu'_not_T' (Finset.mem_insert_of_mem hm)
  have hu'_not_Z : u' ∉ (Z : Set V) := fun hm ↦ Set.disjoint_left.mp hbip.disjoint hu'U (hZW hm)
  have hu'_adj_Z : ∃ z₂ ∈ Z, G.Adj u' z₂ := by
    rcases (mem_setClosedNeighborSet G _ u').mp hu'_in with hu'TZ | ⟨z₂, hz₂T | hz₂Z, hadj⟩
    · exact (hu'TZ.elim hu'_not_T hu'_not_Z).elim
    · exact (hUindep (hTU hz₂T) hu'U hadj.ne hadj).elim
    · exact ⟨z₂, hz₂Z, hadj.symm⟩
  obtain ⟨z₂, hz₂Z, hu'z₂⟩ := hu'_adj_Z
  have hnot_u'_Z' (z : V) (hz : z ∈ Z') : ¬ G.Adj z u' := fun hadj ↦
    hu'_out ((mem_setClosedNeighborSet G _ u').mpr (Or.inr ⟨z, Or.inr hz, hadj⟩))
  have hn_z₁u' : ¬ G.Adj z₁ u' := hnot_u'_Z' z₁ hz₁Z'
  have hn_yz₂ : ¬ G.Adj y z₂ := fun hadj ↦
    hnot_u'_Z' z₂ (Finset.mem_filter.mpr ⟨hz₂Z, hadj⟩) hu'z₂.symm
  have hn_xt₁ : ¬ G.Adj x t₁ := fun hadj ↦
    hx ((mem_setClosedNeighborSet G _ x).mpr (Or.inr ⟨t₁, Or.inl ht₁T, hadj.symm⟩))
  have noW {a b : V} (ha : a ∈ W) (hb : b ∈ W) : ¬ G.Adj a b := fun h ↦ hWindep ha hb h.ne h
  have noU {a b : V} (ha : a ∈ U) (hb : b ∈ U) : ¬ G.Adj a b := fun h ↦ hUindep ha hb h.ne h
  by_cases hxu' : G.Adj x u'
  · exact hc6 (hasInducedCycle_six_of_tuple hyx.symm hyz₁ (hTZ.adj ht₁T hz₁Z).symm
      (hTZ.adj ht₁T hz₂Z) hu'z₂.symm hxu'
      (noW hxW (hZW hz₁Z)) (noW hxW (hZW hz₂Z)) (noW (hZW hz₁Z) (hZW hz₂Z))
      (noU hyU (hTU ht₁T)) (noU hyU hu'U) (noU (hTU ht₁T) hu'U) hn_xt₁ hn_yz₂ hn_z₁u')
  · exact hp6 (hasInducedPath_six_of_tuple hyx.symm hyz₁ (hTZ.adj ht₁T hz₁Z).symm
      (hTZ.adj ht₁T hz₂Z) hu'z₂.symm
      (noW hxW (hZW hz₁Z)) (noW hxW (hZW hz₂Z)) (noW (hZW hz₁Z) (hZW hz₂Z))
      (noU hyU (hTU ht₁T)) (noU hyU hu'U) (noU (hTU ht₁T) hu'U) hn_xt₁ hn_yz₂ hn_z₁u' hxu')

private lemma isBiclique_singleton_pair {G : SimpleGraph V} {a c : V} (hadj : G.Adj a c) :
    G.IsBiclique {a} {c} :=
  ⟨Set.singleton_nonempty a, Set.singleton_nonempty c, Set.disjoint_singleton.mpr hadj.ne,
    isIndepSet_singleton' G a, isIndepSet_singleton' G c,
    fun _ ht _ hz ↦ Set.mem_singleton_iff.mp ht ▸ Set.mem_singleton_iff.mp hz ▸ hadj⟩

/-- **Liu–Zhou Theorem (fixed bipartition)**: every finite, nontrivial, connected, $(P_6, C_6)$-free
simple graph with bipartition `V = U ⊔ W` admits a dominating biclique `(T, Z)` with `T ⊆ U` and
`Z ⊆ W`. -/
theorem IsBipartiteWith.exists_dominating_isBiclique_of_connected [Finite V] [Nontrivial V]
    {G : SimpleGraph V} {U W : Set V} (hbip : G.IsBipartiteWith U W) (huniv : U ∪ W = Set.univ)
    (hconn : G.Connected) (hp6 : ¬ G.HasInducedPath 6) (hc6 : ¬ G.HasInducedCycle 6) :
    ∃ T Z : Set V, T ⊆ U ∧ Z ⊆ W ∧ G.IsBiclique T Z ∧ G.IsDominatingSet (T ∪ Z) := by
  cases nonempty_fintype V; classical
  let ℱ : Finset (Finset V × Finset V) := Finset.univ.filter fun p ↦
    (p.1 : Set V) ⊆ U ∧ (p.2 : Set V) ⊆ W ∧ G.IsBiclique (p.1 : Set V) (p.2 : Set V)
  have hℱ_ne : ℱ.Nonempty := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne V; obtain ⟨p⟩ := hconn.preconnected a b
    cases p with
    | nil => exact absurd rfl hab
    | @cons _ c _ hadj _ =>
      rcases hbip.mem_of_adj hadj with ⟨haU, hcW⟩ | ⟨haW, hcU⟩
      · exact ⟨({a}, {c}), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [haU], by simp [hcW],
          by simpa using isBiclique_singleton_pair hadj⟩⟩
      · exact ⟨({c}, {a}), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hcU], by simp [haW],
          by simpa using isBiclique_singleton_pair hadj.symm⟩⟩
  obtain ⟨⟨T, Z⟩, hp_mem, hp_max⟩ :=
    Finset.exists_max_image ℱ (fun p ↦ (G.finsetClosedNeighborFinset (p.1 ∪ p.2)).card) hℱ_ne
  obtain ⟨hTU, hZW, hTZ⟩ := (Finset.mem_filter.mp hp_mem).2
  refine ⟨T, Z, hTU, hZW, hTZ, ?_⟩
  rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ]; by_contra hne_univ
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_compl.mpr hne_univ
  obtain ⟨t₁, ht₁T⟩ := hTZ.nonempty_left
  obtain ⟨q⟩ := hconn.preconnected t₁ x₀
  obtain ⟨d, -, hd_fst, hd_snd⟩ := q.exists_boundary_dart
    (G.setClosedNeighborSet ((T : Set V) ∪ Z))
    ((mem_setClosedNeighborSet G _ t₁).mpr (Or.inl (Or.inl ht₁T))) hx₀
  have hmax_pair (T' Z' : Finset V) (hT' : (T' : Set V) ⊆ U) (hZ' : (Z' : Set V) ⊆ W)
      (hB' : G.IsBiclique (T' : Set V) (Z' : Set V)) :
      (G.finsetClosedNeighborFinset (T' ∪ Z')).card ≤
        (G.finsetClosedNeighborFinset (T ∪ Z)).card :=
    hp_max (T', Z') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT', hZ', hB'⟩)
  rcases mem_or_of_union_eq_univ huniv d.snd with hxU | hxW
  · refine liu_zhou_boundary_step hbip.symm (Set.union_comm U W ▸ huniv) hp6 hc6
      hZW hTU hTZ.symm (fun Z' T' hZ' hT' hB' ↦ ?_)
      (Set.union_comm (T : Set V) Z ▸ hd_fst) (Set.union_comm (T : Set V) Z ▸ hd_snd) d.adj hxU
    rw [Finset.union_comm Z' T', Finset.union_comm Z T]; exact hmax_pair T' Z' hT' hZ' hB'.symm
  · exact liu_zhou_boundary_step hbip huniv hp6 hc6 hTU hZW hTZ hmax_pair hd_fst hd_snd d.adj hxW

private lemma exists_isBipartiteWith_univ {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ U W : Set V, G.IsBipartiteWith U W ∧ U ∪ W = Set.univ := by
  obtain ⟨c⟩ := hbip
  refine ⟨{v | c v = 0}, {v | c v = 1}, ⟨?_, fun u w hadj ↦ ?_⟩, ?_⟩
  · rw [Set.disjoint_left]; intro v hv0 hv1; exact absurd (hv0.symm.trans hv1) (by decide)
  · have hne : c u ≠ c w := c.valid hadj
    have hu := (c u).isLt; have hw := (c w).isLt
    rcases (show c u = 0 ∨ c u = 1 by omega) with hu0 | hu1 <;>
      rcases (show c w = 0 ∨ c w = 1 by omega) with hw0 | hw1
    · exact absurd (hu0.trans hw0.symm) hne
    · exact Or.inl ⟨hu0, hw1⟩
    · exact Or.inr ⟨hu1, hw0⟩
    · exact absurd (hu1.trans hw1.symm) hne
  · ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hv := (c v).isLt; omega

/-- **Liu–Zhou Theorem (nontrivial connected bipartite graphs)**: every finite, nontrivial,
connected, $(P_6, C_6)$-free bipartite simple graph admits a dominating proper biclique set. -/
theorem IsBipartite.exists_dominating_isBiclique_of_connected [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) (hconn : G.Connected)
    (hp6 : ¬ G.HasInducedPath 6) (hc6 : ¬ G.HasInducedCycle 6) :
    ∃ K : Set V, G.IsBicliqueSet K ∧ G.IsDominatingSet K := by
  obtain ⟨U, W, hUW, huniv⟩ := exists_isBipartiteWith_univ hbip
  obtain ⟨T, Z, -, -, hTZ, hdom⟩ :=
    hUW.exists_dominating_isBiclique_of_connected huniv hconn hp6 hc6
  exact ⟨T ∪ Z, hTZ.isBicliqueSet, hdom⟩

/-- **Liu–Zhou Theorem (general connected bipartite graphs)**: every finite, connected,
$(P_6, C_6)$-free bipartite simple graph admits a dominating connected biclique set. -/
theorem IsBipartite.exists_dominating_isConnBicliqueSet_of_connected [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hconn : G.Connected)
    (hp6 : ¬ G.HasInducedPath 6) (hc6 : ¬ G.HasInducedCycle 6) :
    ∃ K : Set V, G.IsConnBicliqueSet K ∧ G.IsDominatingSet K := by
  by_cases hnt : Nontrivial V
  · obtain ⟨K, hK, hdom⟩ := hbip.exists_dominating_isBiclique_of_connected hconn hp6 hc6
    exact ⟨K, hK.isConnBicliqueSet, hdom⟩
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨{v₀}, isConnBicliqueSet_singleton G v₀, ?_⟩
    rw [isDominatingSet_iff]; intro u; exact Or.inl (Subsingleton.elim u v₀)

/-- Converse direction of Liu–Zhou (without finiteness or bipartiteness assumptions): if every
connected induced subgraph of `G` admits a dominating connected biclique set, then `G` is
$(P_6, C_6)$-free. -/
theorem not_hasInducedPath_six_and_not_hasInducedCycle_six_of_forall_induce {G : SimpleGraph V}
    (h : ∀ H : Set V, (G.induce H).Connected →
      ∃ K : Set H, (G.induce H).IsConnBicliqueSet K ∧ (G.induce H).IsDominatingSet K) :
    ¬ G.HasInducedPath 6 ∧ ¬ G.HasInducedCycle 6 := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun hcyc ↦ ?_⟩
  · let e : pathGraph 6 ≃g G.induce (Set.range f) := f.isoInduceRange
    obtain ⟨K, hK, hdom⟩ := h (Set.range f) (e.connected_iff.mp (connected_pathGraph_add_one 5))
    exact not_exists_dominating_isConnBicliqueSet_pathGraph_six
      ⟨e.symm '' K, e.symm.isConnBicliqueSet_image_iff.mpr hK,
        (e.symm.isDominatingSet_image_iff K).mpr hdom⟩
  · obtain ⟨f⟩ := (hasInducedCycle_iff G 6).mp hcyc
    let e : cycleGraph 6 ≃g G.induce (Set.range f) := f.isoInduceRange
    obtain ⟨K, hK, hdom⟩ := h (Set.range f)
      (e.connected_iff.mp (⟨preconnected_cycleGraph⟩ : (cycleGraph 6).Connected))
    exact not_exists_dominating_isConnBicliqueSet_cycleGraph_six
      ⟨e.symm '' K, e.symm.isConnBicliqueSet_image_iff.mpr hK,
        (e.symm.isDominatingSet_image_iff K).mpr hdom⟩

private lemma isBipartite_induce {G : SimpleGraph V} (hbip : G.IsBipartite) (H : Set V) :
    (G.induce H).IsBipartite :=
  let ⟨c⟩ := hbip; ⟨c.comp (Embedding.induce H).toHom⟩

/-- **Liu–Zhou Theorem (hereditary iff characterization)**: a finite bipartite simple graph `G` is
$(P_6, C_6)$-free if and only if every connected induced subgraph `G.induce H` admits a dominating
connected biclique set. -/
theorem IsBipartite.not_hasInducedPath_six_and_not_hasInducedCycle_six_iff [Finite V]
    {G : SimpleGraph V} (hBip : G.IsBipartite) :
    (¬ G.HasInducedPath 6 ∧ ¬ G.HasInducedCycle 6) ↔
      ∀ H : Set V, (G.induce H).Connected →
        ∃ K : Set H, (G.induce H).IsConnBicliqueSet K ∧ (G.induce H).IsDominatingSet K :=
  ⟨fun ⟨hp6, hc6⟩ H hconn ↦
    (isBipartite_induce hBip H).exists_dominating_isConnBicliqueSet_of_connected hconn
      (fun hp ↦ hp6 hp.of_induce) (fun hc ↦ hc6 hc.of_induce),
    not_hasInducedPath_six_and_not_hasInducedCycle_six_of_forall_induce⟩

/-- **Liu–Zhou Theorem (proper-biclique hereditary iff characterization)**: a finite bipartite
simple graph `G` is $(P_6, C_6)$-free if and only if every connected induced subgraph `G.induce H`
with `2 ≤ H.ncard` admits a proper dominating biclique `(T, Z)`. -/
theorem IsBipartite.not_hasInducedPath_six_and_not_hasInducedCycle_six_iff' [Finite V]
    {G : SimpleGraph V} (hBip : G.IsBipartite) :
    (¬ G.HasInducedPath 6 ∧ ¬ G.HasInducedCycle 6) ↔
      ∀ H : Set V, (G.induce H).Connected → 2 ≤ H.ncard →
        ∃ T Z : Set H, (G.induce H).IsBiclique T Z ∧ (G.induce H).IsDominatingSet (T ∪ Z) := by
  refine ⟨fun ⟨hp6, hc6⟩ H hconn hcard ↦ ?_, fun h ↦ ?_⟩
  · have : Nontrivial H := Set.nontrivial_coe_sort.mpr (Set.one_lt_ncard_iff_nontrivial.mp hcard)
    obtain ⟨K, ⟨T, Z, rfl, hTZ⟩, hdom⟩ :=
      (isBipartite_induce hBip H).exists_dominating_isBiclique_of_connected hconn
        (fun hp ↦ hp6 hp.of_induce) (fun hc ↦ hc6 hc.of_induce)
    exact ⟨T, Z, hTZ, hdom⟩
  · refine not_hasInducedPath_six_and_not_hasInducedCycle_six_of_forall_induce fun H hconn ↦ ?_
    by_cases hcard : 2 ≤ H.ncard
    · obtain ⟨T, Z, hTZ, hdom⟩ := h H hconn hcard
      exact ⟨T ∪ Z, hTZ.isBicliqueSet.isConnBicliqueSet, hdom⟩
    · have hsub : Subsingleton H := ⟨fun x y ↦ by
        by_contra hxy
        exact hcard (Set.one_lt_ncard_iff_nontrivial.mpr
          ⟨x.1, x.2, y.1, y.2, Subtype.coe_ne_coe.mpr hxy⟩)⟩
      obtain ⟨v₀⟩ := hconn.nonempty
      refine ⟨{v₀}, isConnBicliqueSet_singleton _ v₀, ?_⟩
      rw [isDominatingSet_iff]; intro u; exact Or.inl (hsub.elim u v₀)

/-- Three-way `List.TFAE` formulation of the **Liu–Zhou Dominating Biclique Theorem** on finite
bipartite simple graphs. -/
theorem IsBipartite.tfae_not_hasInducedPath_six_and_not_hasInducedCycle_six [Finite V]
    {G : SimpleGraph V} (hBip : G.IsBipartite) :
    List.TFAE [
      ¬ G.HasInducedPath 6 ∧ ¬ G.HasInducedCycle 6,
      ∀ H : Set V, (G.induce H).Connected →
        ∃ K : Set H, (G.induce H).IsConnBicliqueSet K ∧ (G.induce H).IsDominatingSet K,
      ∀ H : Set V, (G.induce H).Connected → 2 ≤ H.ncard →
        ∃ T Z : Set H, (G.induce H).IsBiclique T Z ∧ (G.induce H).IsDominatingSet (T ∪ Z)] := by
  tfae_have 1 ↔ 2 := hBip.not_hasInducedPath_six_and_not_hasInducedCycle_six_iff
  tfae_have 1 ↔ 3 := hBip.not_hasInducedPath_six_and_not_hasInducedCycle_six_iff'
  tfae_finish

end LiuZhou

/-! ### 4. Vertex Decomposition into Connected $K \oplus S$ Subgraphs -/

section KSPartition

variable {V : Type*}

private noncomputable def induceInduceIso (G : SimpleGraph V) (R : Set V) (A : Set R) :
    (G.induce R).induce A ≃g G.induce (Subtype.val '' A) where
  toEquiv := Equiv.Set.image Subtype.val A Subtype.coe_injective
  map_rel_iff' := by simp

private lemma ks_partition_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Finite W] [Nontrivial W] {G : SimpleGraph W},
      Nat.card W = n → G.IsBipartite → G.Connected →
      ¬ G.HasInducedPath 6 → ¬ G.HasInducedCycle 6 →
      ∃ parts : Set (Set W), parts.Finite ∧ parts.PairwiseDisjoint id ∧ ⋃₀ parts = Set.univ ∧
        ∀ P ∈ parts, 2 ≤ P.ncard ∧ (G.induce P).Connected ∧ (G.induce P).IsTypeKS := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ G hcard hBip hconn hp6 hc6
    obtain ⟨K, hK_bic, hK_dom⟩ := hBip.exists_dominating_isBiclique_of_connected hconn hp6 hc6
    let S : Set W := {v ∈ Kᶜ | G.neighborSet v ⊆ K}
    let P₀ : Set W := K ∪ S; let R : Set W := P₀ᶜ
    have hS_indep : G.IsIndepSet S := fun u hu w hw _ hadj ↦ hw.1 (hu.2 hadj)
    have hP₀_card : 2 ≤ P₀.ncard :=
      hK_bic.two_le_ncard.trans (Set.ncard_le_ncard Set.subset_union_left)
    have hP₀_conn : (G.induce P₀).Connected := by
      obtain ⟨k₀, hk₀⟩ := hK_bic.nonempty
      let r₀ : P₀ := ⟨k₀, Or.inl hk₀⟩; have : Nonempty P₀ := ⟨r₀⟩
      have hreachK (k : K) : (G.induce P₀).Reachable r₀ ⟨k.1, Or.inl k.2⟩ :=
        (hK_bic.connected_induce.preconnected ⟨k₀, hk₀⟩ k).map
          (G.induceHomOfLE Set.subset_union_left).toHom
      have hreach (y : P₀) : (G.induce P₀).Reachable r₀ y := by
        rcases y.2 with hyK | hyS
        · exact hreachK ⟨y.1, hyK⟩
        · obtain ⟨k, hkK, hadj⟩ := (isDominatingSet_iff.mp hK_dom y.1).resolve_left hyS.1
          exact (hreachK ⟨k, hkK⟩).trans
            (Adj.reachable (show (G.induce P₀).Adj ⟨k, Or.inl hkK⟩ y from hadj.symm))
      exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
    have hP₀_KS : (G.induce P₀).IsTypeKS := by
      refine Or.inr ⟨Subtype.val ⁻¹' K, Subtype.val ⁻¹' S, ?_, ?_,
        (isBicliqueSet_preimage_induce_iff Set.subset_union_left).mpr hK_bic,
        fun x hx y hy hne hadj ↦ hS_indep hx hy (Subtype.coe_ne_coe.mpr hne) hadj⟩
      · rw [Set.disjoint_left]; intro x hxK hxS; exact hxS.1 hxK
      · ext x; simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]; exact x.2
    let H_R := G.induce R
    let Q (c : H_R.ConnectedComponent) : Set W := Subtype.val '' (c.supp : Set R)
    have hQ_sub (c : H_R.ConnectedComponent) : Q c ⊆ R := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have hQ_nt (c : H_R.ConnectedComponent) : (Q c).Nontrivial := by
      obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
      have hv_not_K : x₀.1 ∉ K := fun h ↦ x₀.2 (Or.inl h)
      obtain ⟨w, hadj, hw_not_K⟩ :=
        Set.not_subset.mp (fun hsub ↦ x₀.2 (Or.inr ⟨hv_not_K, hsub⟩) : ¬ G.neighborSet x₀.1 ⊆ K)
      have hwR : w ∈ R := fun hwP₀ ↦ hwP₀.elim hw_not_K fun hwS ↦ hv_not_K (hwS.2 hadj.symm)
      exact ⟨x₀.1, ⟨x₀, hx₀, rfl⟩, w,
        ⟨⟨w, hwR⟩, c.mem_supp_of_adj_mem_supp hx₀ hadj, rfl⟩, hadj.ne⟩
    have hQ_lt (c : H_R.ConnectedComponent) : Nat.card ↥(Q c) < n := by
      subst hcard; obtain ⟨k₀, hk₀⟩ := hK_bic.nonempty
      have hk₀_not : k₀ ∉ Q c := fun hkQ ↦ (hQ_sub c hkQ) (Or.inl hk₀)
      cases nonempty_fintype W; classical
      let _ : Fintype ↥(Q c) := Fintype.ofFinite ↥(Q c)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective (b := k₀) ?_
      rintro ⟨x, hx⟩; rw [← hx] at hk₀_not; exact hk₀_not x.2
    have hQ_ih (c : H_R.ConnectedComponent) :
        ∃ parts_c : Set (Set ↥(Q c)),
          parts_c.Finite ∧ parts_c.PairwiseDisjoint id ∧ ⋃₀ parts_c = Set.univ ∧
          ∀ A ∈ parts_c, 2 ≤ A.ncard ∧
            ((G.induce (Q c)).induce A).Connected ∧ ((G.induce (Q c)).induce A).IsTypeKS := by
      have : Nontrivial ↥(Q c) := Set.nontrivial_coe_sort.mpr (hQ_nt c)
      exact ih (Nat.card ↥(Q c)) (hQ_lt c) rfl (isBipartite_induce hBip (Q c))
        ((induceInduceIso G R c.supp).connected_iff.mp c.connected_toSimpleGraph)
        (fun hp ↦ hp6 hp.of_induce) (fun hc ↦ hc6 hc.of_induce)
    choose parts_c _ hpc_disj hpc_univ hpc_prop using hQ_ih
    let parts : Set (Set W) :=
      {P₀} ∪ ⋃ c : H_R.ConnectedComponent, (fun A : Set ↥(Q c) ↦ Subtype.val '' A) '' parts_c c
    refine ⟨parts, Set.toFinite parts, ?_, ?_, ?_⟩
    · intro X hX Y hY hXY
      have subR {Z : Set W}
          (hZ : Z ∈ ⋃ c : H_R.ConnectedComponent,
            (fun A : Set ↥(Q c) ↦ Subtype.val '' A) '' parts_c c) : Z ⊆ R := by
        obtain ⟨c, A, -, rfl⟩ := Set.mem_iUnion.mp hZ; rintro _ ⟨x, -, rfl⟩; exact hQ_sub c x.2
      rcases hX with rfl | hXR <;> rcases hY with rfl | hYR
      · exact absurd rfl hXY
      · exact disjoint_compl_right.mono_right (subR hYR)
      · exact disjoint_compl_left.mono_left (subR hXR)
      · obtain ⟨c₁, A₁, hA₁, rfl⟩ := Set.mem_iUnion.mp hXR
        obtain ⟨c₂, A₂, hA₂, rfl⟩ := Set.mem_iUnion.mp hYR
        by_cases hc : c₁ = c₂
        · subst hc
          exact (Set.disjoint_image_iff Subtype.coe_injective).mpr
            (hpc_disj c₁ hA₁ hA₂ fun heq ↦ hXY (heq ▸ rfl))
        · rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
          rintro _ ⟨x₁, -, rfl⟩ ⟨x₂, -, hx⟩
          obtain ⟨r₁, hr₁, hr₁_eq⟩ := x₁.2; obtain ⟨r₂, hr₂, hr₂_eq⟩ := x₂.2
          have hr_eq : r₁ = r₂ := Subtype.ext (hr₁_eq.trans (hx.symm.trans hr₂_eq.symm))
          exact hc (ConnectedComponent.eq_of_common_vertex hr₁ (hr_eq ▸ hr₂))
    · ext v; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      by_cases hv : v ∈ P₀
      · exact ⟨P₀, Or.inl rfl, hv⟩
      · let r : R := ⟨v, hv⟩; let c := H_R.connectedComponentMk r
        let x : ↥(Q c) := ⟨v, ⟨r, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩
        obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp (hpc_univ c ▸ Set.mem_univ x)
        exact ⟨Subtype.val '' A, Or.inr (Set.mem_iUnion.mpr ⟨c, A, hA, rfl⟩), ⟨x, hxA, rfl⟩⟩
    · intro P hP
      rcases hP with rfl | hPR
      · exact ⟨hP₀_card, hP₀_conn, hP₀_KS⟩
      · obtain ⟨c, A, hA, rfl⟩ := Set.mem_iUnion.mp hPR
        obtain ⟨hA_card, hA_conn, hA_KS⟩ := hpc_prop c A hA
        have hiso := induceInduceIso G (Q c) A
        refine ⟨?_, hiso.connected_iff.mp hA_conn, hiso.isTypeKS_iff.mp hA_KS⟩
        rwa [Set.ncard_image_of_injective A Subtype.coe_injective]

/-- **Connected $K \oplus S$ Partition Theorem (nontrivial case)**: every finite, nontrivial,
connected, $(P_6, C_6)$-free bipartite simple graph admits a finite vertex partition into parts of
cardinality at least `2` whose induced subgraphs are connected and of type $K \oplus S$. -/
theorem IsBipartite.exists_ks_partition_nontrivial [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hBip : G.IsBipartite) (hconn : G.Connected)
    (hp6 : ¬ G.HasInducedPath 6) (hc6 : ¬ G.HasInducedCycle 6) :
    ∃ parts : Set (Set V), parts.Finite ∧ parts.PairwiseDisjoint id ∧ ⋃₀ parts = Set.univ ∧
      ∀ P ∈ parts, 2 ≤ P.ncard ∧ (G.induce P).Connected ∧ (G.induce P).IsTypeKS :=
  ks_partition_aux (Nat.card V) rfl hBip hconn hp6 hc6

/-- **Connected $K \oplus S$ Partition Theorem**: every finite, connected, $(P_6, C_6)$-free
bipartite simple graph admits a finite vertex partition into nonempty parts whose induced subgraphs
are connected and of type $K \oplus S$. -/
theorem IsBipartite.exists_ks_partition [Finite V] {G : SimpleGraph V}
    (hBip : G.IsBipartite) (hconn : G.Connected)
    (hp6 : ¬ G.HasInducedPath 6) (hc6 : ¬ G.HasInducedCycle 6) :
    ∃ parts : Set (Set V), parts.Finite ∧ parts.PairwiseDisjoint id ∧ ⋃₀ parts = Set.univ ∧
      (∀ P ∈ parts, P.Nonempty) ∧
      ∀ P ∈ parts, (G.induce P).Connected ∧ (G.induce P).IsTypeKS := by
  by_cases hnt : Nontrivial V
  · obtain ⟨parts, hfin, hdisj, huniv, hprop⟩ :=
      hBip.exists_ks_partition_nontrivial hconn hp6 hc6
    refine ⟨parts, hfin, hdisj, huniv, fun P hP ↦ ?_,
      fun P hP ↦ ⟨(hprop P hP).2.1, (hprop P hP).2.2⟩⟩
    obtain ⟨x⟩ := (hprop P hP).2.1.nonempty; exact ⟨x.1, x.2⟩
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨{Set.univ}, Set.finite_singleton _, Set.pairwiseDisjoint_singleton _ _,
      Set.sUnion_singleton _, ?_, ?_⟩
    · intro P hP; rw [Set.mem_singleton_iff.mp hP]; exact ⟨v₀, trivial⟩
    · intro P hP; rw [Set.mem_singleton_iff.mp hP]
      have : Nonempty ↥(Set.univ : Set V) := ⟨⟨v₀, trivial⟩⟩
      exact ⟨⟨fun x y ↦ Subsingleton.elim x y ▸ Reachable.rfl⟩,
        Or.inl ⟨⟨v₀, trivial⟩, IsIsolated.of_subsingleton _ _⟩⟩

/-- Explicit proper-biclique + stable-set refinement on nontrivial graphs: every part `P ∈ parts`
splits as `P = K ⊔ S` where `K` is a proper biclique set of `G` dominating `G.induce P` and `S` is
an independent set of `G`. -/
theorem IsBipartite.exists_biclique_stable_partition_nontrivial [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hBip : G.IsBipartite) (hconn : G.Connected)
    (hp6 : ¬ G.HasInducedPath 6) (hc6 : ¬ G.HasInducedCycle 6) :
    ∃ parts : Set (Set V), parts.Finite ∧ parts.PairwiseDisjoint id ∧ ⋃₀ parts = Set.univ ∧
      ∀ P ∈ parts, 2 ≤ P.ncard ∧ (G.induce P).Connected ∧
        ∃ K S : Set V, Disjoint K S ∧ K ∪ S = P ∧ G.IsBicliqueSet K ∧ G.IsIndepSet S ∧
          (G.induce P).IsDominatingSet (Subtype.val ⁻¹' K) := by
  obtain ⟨parts, hfin, hdisj, huniv, hprop⟩ :=
    hBip.exists_ks_partition_nontrivial hconn hp6 hc6
  refine ⟨parts, hfin, hdisj, huniv, fun P hP ↦ ?_⟩
  obtain ⟨hcard, hPconn, hPKS⟩ := hprop P hP
  have : Nontrivial P := Set.nontrivial_coe_sort.mpr (Set.one_lt_ncard_iff_nontrivial.mp hcard)
  obtain ⟨K', S', hdisj', huniv', hK', hdom', hS'⟩ :=
    hPconn.exists_dominating_isBicliqueSet_of_isTypeKS hPKS
  refine ⟨hcard, hPconn, Subtype.val '' K', Subtype.val '' S',
    (Set.disjoint_image_iff Subtype.coe_injective).mpr hdisj', ?_,
    isBicliqueSet_induce_iff.mp hK', ?_, ?_⟩
  · rw [← Set.image_union, huniv', Subtype.coe_image_univ]
  · rw [isIndepSet_iff]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact hS' hx hy (Subtype.coe_ne_coe.mp hne)
  · rwa [Set.preimage_image_eq K' Subtype.coe_injective]

end KSPartition

/-! ### 5. Concrete Benchmarks on $C_4$, $P_5$, $P_6$, and $C_6$ -/

section Benchmarks

/-- Positive benchmark: `cycleGraph 4` is of type $K \oplus S$ with `K = {0, 2} ∪ {1, 3}` and
`S = ∅`. -/
theorem isTypeKS_cycleGraph_four : (cycleGraph 4).IsTypeKS := by
  have hbic : (cycleGraph 4).IsBiclique ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) := by
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ (rfl | rfl) (h | h) <;> exact absurd h (by decide)
    · rw [isIndepSet_iff]; rintro _ (rfl | rfl) _ (rfl | rfl) _ <;> decide
    · rw [isIndepSet_iff]; rintro _ (rfl | rfl) _ (rfl | rfl) _ <;> decide
    · rintro _ (rfl | rfl) _ (rfl | rfl) <;> decide
  refine Or.inr ⟨Set.univ, ∅, Set.disjoint_empty _, Set.union_empty _,
    ⟨{0, 2}, {1, 3}, ?_, hbic⟩, isIndepSet_empty' _⟩
  ext x; fin_cases x <;> simp

/-- Positive benchmark: `pathGraph 5` is of type $K \oplus S$, witnessed by the proper biclique
`K = {1, 3} ∪ {2}` and the stable set `S = {0, 4}`. -/
theorem isTypeKS_pathGraph_five : (pathGraph 5).IsTypeKS := by
  have hbic : (pathGraph 5).IsBiclique ({1, 3} : Set (Fin 5)) ({2} : Set (Fin 5)) := by
    refine ⟨⟨1, by simp⟩, ⟨2, by simp⟩, ?_, ?_, isIndepSet_singleton' _ 2, ?_⟩
    · rw [Set.disjoint_left]; rintro _ (rfl | rfl) h <;>
        exact absurd (Set.mem_singleton_iff.mp h) (by decide)
    · rw [isIndepSet_iff]; rintro _ (rfl | rfl) _ (rfl | rfl) _ <;> decide
    · rintro _ (rfl | rfl) _ hy <;> rw [Set.mem_singleton_iff.mp hy] <;> decide
  refine Or.inr ⟨{1, 2, 3}, {0, 4}, ?_, ?_, ⟨{1, 3}, {2}, ?_, hbic⟩, ?_⟩
  · rw [Set.disjoint_left]; rintro _ (rfl | rfl | rfl) (h | h) <;> exact absurd h (by decide)
  · ext x; fin_cases x <;> simp
  · ext x; fin_cases x <;> simp
  · rw [isIndepSet_iff]; rintro _ (rfl | rfl) _ (rfl | rfl) _ <;> decide

/-- `pathGraph 5` is not a cograph (separating bipartite $K \oplus S$ graphs from bipartite
cographs). -/
theorem not_isCograph_pathGraph_five : ¬ (pathGraph 5).IsCograph := by
  rw [isCograph_iff_not_hasInducedPath_four, not_not]
  exact (HasInducedPath.self 5).mono_le (by omega)

/-- Negative benchmark: `pathGraph 6` is not of type $K \oplus S$. -/
theorem not_isTypeKS_pathGraph_six : ¬ (pathGraph 6).IsTypeKS := fun hKS ↦ by
  obtain ⟨K, -, -, -, hK, hdom, -⟩ :=
    (connected_pathGraph_add_one 5).exists_dominating_isConnBicliqueSet_of_isTypeKS hKS
  exact not_exists_dominating_isConnBicliqueSet_pathGraph_six ⟨K, hK, hdom⟩

/-- Negative benchmark: `cycleGraph 6` is not of type $K \oplus S$. -/
theorem not_isTypeKS_cycleGraph_six : ¬ (cycleGraph 6).IsTypeKS := fun hKS ↦ by
  have hc6_conn : (cycleGraph 6).Connected := ⟨preconnected_cycleGraph⟩
  obtain ⟨K, -, -, -, hK, hdom, -⟩ :=
    hc6_conn.exists_dominating_isConnBicliqueSet_of_isTypeKS hKS
  exact not_exists_dominating_isConnBicliqueSet_cycleGraph_six ⟨K, hK, hdom⟩

end Benchmarks

end SimpleGraph
