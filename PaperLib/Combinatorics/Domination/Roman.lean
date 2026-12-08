module

public import PaperLib.Combinatorics.Domination.Basic

/-!
# `[k]`-Roman Domination on Simple Graphs

Reusable theory of `[k]`-Roman dominating functions (`[k]`-RDFs) and the `[k]`-Roman domination
number $\gamma_{[kR]}(G)$ on canonical Mathlib `SimpleGraph` carriers: active vertex sets and
active open neighborhoods, function weights and ordered-partition fiber sums, classical Roman
domination at `k = 1`, graph-isomorphism invariance, domination by active vertices, the Khalili–
Amjadi–Chellali–Sheikholeslami (2023) label-`1` avoidance theorem for `2 ≤ k`, the
Valenzuela-Tripodoro–Mateos-Camacho–Cera–Alvarez-Ruiz (2024) maximum-degree lower bound
$|V(G)|(k + 1) \le (\Delta(G) + 1)\gamma_{[kR]}(G)$, and exact witnesses on `⊥` and `pathGraph 2`.

## Main declarations

- **Active sets and neighborhoods**: `SimpleGraph.activeSet`, `SimpleGraph.activeFinset`,
  `SimpleGraph.activeNeighborSet`, `SimpleGraph.activeNeighborFinset`,
  `SimpleGraph.Iso.map_activeNeighborFinset`.
- **`[k]`-Roman weight and dominating functions**: `SimpleGraph.kRomanWeight`,
  `SimpleGraph.kRomanWeight_comp_equiv`, `SimpleGraph.kRomanWeight_eq_sum_range_mul_card_filter`,
  `SimpleGraph.sum_closedNeighborFinset_eq_add_sum_activeNeighborFinset`,
  `SimpleGraph.IsKRomanDomFn`, `SimpleGraph.isKRomanDomFn_iff`,
  `SimpleGraph.isKRomanDomFn_iff_activeNeighborFinset`, `SimpleGraph.decidableIsKRomanDomFn`,
  `SimpleGraph.isKRomanDomFn_const_add_one`, `SimpleGraph.Iso.isKRomanDomFn_comp_iff`,
  `SimpleGraph.isKRomanDomFn_one_iff`, `SimpleGraph.IsKRomanDomFn.isDominatingSet_activeSet`.
- **`[k]`-Roman domination number**: `SimpleGraph.kRomanDomNum`, `SimpleGraph.IsMinKRomanDomFn`,
  `SimpleGraph.exists_isMinKRomanDomFn`, `SimpleGraph.kRomanDomNum_le_of_isKRomanDomFn`,
  `SimpleGraph.kRomanDomNum_le_add_one_mul_card`, `SimpleGraph.kRomanDomNum_of_isEmpty`,
  `SimpleGraph.kRomanDomNum_zero`, `SimpleGraph.Iso.kRomanDomNum_eq`,
  `SimpleGraph.Iso.isMinKRomanDomFn_comp_iff`, `SimpleGraph.dominationNumber_le_kRomanDomNum`.
- **Structural and degree bounds**: `SimpleGraph.exists_isMinKRomanDomFn_forall_ne_one`,
  `SimpleGraph.card_mul_le_maxDegree_add_one_mul_kRomanDomNum`, `SimpleGraph.div_le_kRomanDomNum`.
- **Exact witnesses and sharpness**: `SimpleGraph.kRomanDomNum_bot`,
  `SimpleGraph.kRomanDomNum_bot_fin`, `SimpleGraph.kRomanDomNum_pathGraph_two`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Active Vertices and Active Neighborhoods -/

section Active

variable {V W : Type*}

/-- The set of **active vertices** `{v | 1 ≤ f v}` of a vertex-labeling `f : V → ℕ`. -/
def activeSet (f : V → ℕ) : Set V := {v | 1 ≤ f v}

lemma activeSet_def (f : V → ℕ) : activeSet f = {v | 1 ≤ f v} := rfl

@[simp, grind =]
lemma mem_activeSet {f : V → ℕ} {v : V} : v ∈ activeSet f ↔ 1 ≤ f v := Iff.rfl

lemma notMem_activeSet {f : V → ℕ} {v : V} : v ∉ activeSet f ↔ f v = 0 := by simp

/-- The finset of **active vertices** of `f : V → ℕ` on a finite vertex type. -/
def activeFinset [Fintype V] (f : V → ℕ) : Finset V := Finset.univ.filter (1 ≤ f ·)

lemma activeFinset_def [Fintype V] (f : V → ℕ) :
    activeFinset f = Finset.univ.filter (1 ≤ f ·) := rfl

@[simp, norm_cast]
lemma coe_activeFinset [Fintype V] (f : V → ℕ) : (activeFinset f : Set V) = activeSet f := by
  ext v; simp [activeFinset]

@[simp, grind =]
lemma mem_activeFinset [Fintype V] {f : V → ℕ} {v : V} : v ∈ activeFinset f ↔ 1 ≤ f v := by
  simp [activeFinset]

/-- The **active open neighborhood** $AN_f(v) = \{w \in N_G(v) \mid 1 \le f(w)\}$ of `v` in `G`. -/
def activeNeighborSet (G : SimpleGraph V) (f : V → ℕ) (v : V) : Set V :=
  {w ∈ G.neighborSet v | 1 ≤ f w}

lemma activeNeighborSet_def (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    G.activeNeighborSet f v = {w ∈ G.neighborSet v | 1 ≤ f w} := rfl

@[simp, grind =]
lemma mem_activeNeighborSet {G : SimpleGraph V} {f : V → ℕ} {v w : V} :
    w ∈ G.activeNeighborSet f v ↔ G.Adj v w ∧ 1 ≤ f w := Iff.rfl

lemma activeNeighborSet_subset_neighborSet (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    G.activeNeighborSet f v ⊆ G.neighborSet v := fun _ hw ↦ hw.1

lemma activeNeighborSet_subset_activeSet (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    G.activeNeighborSet f v ⊆ activeSet f := fun _ hw ↦ hw.2

lemma notMem_activeNeighborSet_self (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    v ∉ G.activeNeighborSet f v := by simp

/-- The **active open neighborhood** $AN_f(v)$ of `v` in a finite graph `G` as a `Finset V`. -/
noncomputable def activeNeighborFinset [Fintype V] (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    Finset V := by classical exact (G.neighborFinset v).filter (1 ≤ f ·)

lemma activeNeighborFinset_def [Fintype V] (G : SimpleGraph V) (f : V → ℕ) (v : V)
    [Fintype (G.neighborSet v)] :
    G.activeNeighborFinset f v = (G.neighborFinset v).filter (1 ≤ f ·) := by
  ext w; simp [activeNeighborFinset]

@[simp, norm_cast]
lemma coe_activeNeighborFinset [Fintype V] (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    (G.activeNeighborFinset f v : Set V) = G.activeNeighborSet f v := by
  ext w; simp [activeNeighborFinset]

@[simp, grind =]
lemma mem_activeNeighborFinset [Fintype V] {G : SimpleGraph V} {f : V → ℕ} {v w : V} :
    w ∈ G.activeNeighborFinset f v ↔ G.Adj v w ∧ 1 ≤ f w := by simp [activeNeighborFinset]

lemma activeNeighborFinset_subset_neighborFinset [Fintype V] (G : SimpleGraph V) (f : V → ℕ)
    (v : V) [Fintype (G.neighborSet v)] :
    G.activeNeighborFinset f v ⊆ G.neighborFinset v := fun _ hw ↦ by
  simpa using (mem_activeNeighborFinset.mp hw).1

lemma activeNeighborFinset_subset_activeFinset [Fintype V] (G : SimpleGraph V) (f : V → ℕ)
    (v : V) : G.activeNeighborFinset f v ⊆ activeFinset f := fun _ hw ↦
  mem_activeFinset.mpr (mem_activeNeighborFinset.mp hw).2

lemma notMem_activeNeighborFinset_self [Fintype V] (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    v ∉ G.activeNeighborFinset f v := by simp

/-- Graph isomorphisms transport active open neighborhood finsets covariantly. -/
theorem Iso.map_activeNeighborFinset [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (f : W → ℕ) (v : V) :
    (G.activeNeighborFinset (f ∘ e) v).map e.toEquiv.toEmbedding =
      H.activeNeighborFinset f (e v) := by
  ext w
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_activeNeighborFinset, Function.comp_apply]
  refine ⟨fun ⟨u, ⟨hadj, hfu⟩, hEq⟩ ↦ hEq ▸ ⟨e.map_adj_iff.mpr hadj, hfu⟩, fun ⟨hadj, hfw⟩ ↦ ?_⟩
  exact ⟨e.symm w, ⟨e.map_adj_iff.mp (by simpa using hadj), by simpa using hfw⟩,
    e.apply_symm_apply w⟩

end Active

/-! ### 2. `[k]`-Roman Weight and `[k]`-Roman Dominating Functions -/

section KRomanDomFn

variable {V W : Type*}

/-- The total weight $f(V) = \sum_{v \in V} f(v)$ of a vertex-labeling `f : V → ℕ`. -/
def kRomanWeight [Fintype V] (f : V → ℕ) : ℕ := ∑ v : V, f v

lemma kRomanWeight_def [Fintype V] (f : V → ℕ) : kRomanWeight f = ∑ v : V, f v := rfl

/-- Total weight is invariant under reindexing by an equivalence of vertex types. -/
@[simp]
theorem kRomanWeight_comp_equiv [Fintype V] [Fintype W] (e : V ≃ W) (f : W → ℕ) :
    kRomanWeight (f ∘ e) = kRomanWeight f := Equiv.sum_comp e f

/-- Total weight equals the sum restricted to the active finset `activeFinset f`. -/
theorem kRomanWeight_eq_sum_activeFinset [Fintype V] (f : V → ℕ) :
    kRomanWeight f = ∑ v ∈ activeFinset f, f v :=
  (Finset.sum_filter_of_ne fun _ _ hne ↦ Nat.one_le_iff_ne_zero.mpr hne).symm

/-- The number of active vertices never exceeds the total weight of `f`. -/
theorem card_activeFinset_le_kRomanWeight [Fintype V] (f : V → ℕ) :
    (activeFinset f).card ≤ kRomanWeight f := by
  rw [kRomanWeight_eq_sum_activeFinset, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun _ hv ↦ mem_activeFinset.mp hv

/-- Ordered-partition fiber formula: if `f` takes values in `{0, …, k + 1}`, then its weight
equals $\sum_{p = 0}^{k + 1} p \, |V_p|$. -/
theorem kRomanWeight_eq_sum_range_mul_card_filter [Fintype V] {f : V → ℕ} {k : ℕ}
    (hf : ∀ v : V, f v ≤ k + 1) :
    kRomanWeight f = ∑ p ∈ Finset.range (k + 2), p * (Finset.univ.filter (f · = p)).card := by
  rw [kRomanWeight_def, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 2)) (g := f)
    fun v _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hf v))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ hv ↦ (Finset.mem_filter.mp hv).2,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- On any closed neighborhood $N_G[v]$, inactive neighbors contribute `0`, so
$\sum_{u \in N_G[v]} f(u) = f(v) + \sum_{u \in AN_f(v)} f(u)$. -/
theorem sum_closedNeighborFinset_eq_add_sum_activeNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    ∑ u ∈ G.closedNeighborFinset v, f u = f v + ∑ u ∈ G.activeNeighborFinset f v, f u := by
  classical
  rw [G.closedNeighborFinset_def v, Finset.sum_insert (G.notMem_neighborFinset_self v),
    G.activeNeighborFinset_def f v]
  exact congrArg (f v + ·)
    (Finset.sum_filter_of_ne fun _ _ hne ↦ Nat.one_le_iff_ne_zero.mpr hne).symm

/-- A function `f : V → ℕ` is a **`[k]`-Roman dominating function** (`[k]`-RDF) of a finite simple
graph `G` if `f v ≤ k + 1` for every vertex `v` and every vertex with `f v < k` satisfies
$k + |AN_f(v)| \le \sum_{u \in N_G[v]} f(u)$. -/
def IsKRomanDomFn [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop := by
  classical
  exact (∀ v : V, f v ≤ k + 1) ∧
    ∀ v : V, f v < k →
      k + (G.activeNeighborFinset f v).card ≤ ∑ u ∈ G.closedNeighborFinset v, f u

lemma isKRomanDomFn_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    G.IsKRomanDomFn k f = ((∀ v : V, f v ≤ k + 1) ∧ ∀ v : V, f v < k →
      k + (G.activeNeighborFinset f v).card ≤ ∑ u ∈ G.closedNeighborFinset v, f u) := by
  unfold IsKRomanDomFn
  congr! 5 with v
  exact Finset.coe_injective (by
    rw [@coe_closedNeighborFinset V _ (Classical.decEq V) G v, @coe_closedNeighborFinset V _ _ G v])

@[grind =]
lemma isKRomanDomFn_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    G.IsKRomanDomFn k f ↔ (∀ v : V, f v ≤ k + 1) ∧ ∀ v : V, f v < k →
      k + (G.activeNeighborFinset f v).card ≤ ∑ u ∈ G.closedNeighborFinset v, f u :=
  (G.isKRomanDomFn_def k f).to_iff

/-- Decidability-free characterization of `SimpleGraph.IsKRomanDomFn` via `activeNeighborFinset`. -/
theorem isKRomanDomFn_iff_activeNeighborFinset [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} :
    G.IsKRomanDomFn k f ↔ (∀ v : V, f v ≤ k + 1) ∧ ∀ v : V, f v < k →
      k + (G.activeNeighborFinset f v).card ≤ f v + ∑ u ∈ G.activeNeighborFinset f v, f u := by
  classical
  simp only [isKRomanDomFn_iff, sum_closedNeighborFinset_eq_add_sum_activeNeighborFinset]

lemma IsKRomanDomFn.le_add_one [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsKRomanDomFn k f) (v : V) : f v ≤ k + 1 :=
  (isKRomanDomFn_iff_activeNeighborFinset.mp hf).1 v

lemma IsKRomanDomFn.bound_of_lt [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : G.IsKRomanDomFn k f) {v : V} (hv : f v < k) :
    k + (G.activeNeighborFinset f v).card ≤ ∑ u ∈ G.closedNeighborFinset v, f u :=
  (isKRomanDomFn_iff.mp hf).2 v hv

lemma IsKRomanDomFn.bound_activeNeighborFinset_of_lt [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : G.IsKRomanDomFn k f) {v : V} (hv : f v < k) :
    k + (G.activeNeighborFinset f v).card ≤ f v + ∑ u ∈ G.activeNeighborFinset f v, f u :=
  (isKRomanDomFn_iff_activeNeighborFinset.mp hf).2 v hv

/-- Decidability of `SimpleGraph.IsKRomanDomFn` on a finite decidable graph. -/
instance decidableIsKRomanDomFn [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (f : V → ℕ) : Decidable (G.IsKRomanDomFn k f) :=
  decidable_of_iff
    ((∀ v : V, f v ≤ k + 1) ∧ ∀ v : V, f v < k →
      k + ((G.neighborFinset v).filter (1 ≤ f ·)).card ≤
        f v + ∑ u ∈ (G.neighborFinset v).filter (1 ≤ f ·), f u)
    (by rw [isKRomanDomFn_iff_activeNeighborFinset]; congr! 3 with v
        rw [G.activeNeighborFinset_def f v])

/-- The constant labeling `fun _ ↦ k + 1` is a `[k]`-Roman dominating function of `G`. -/
@[simp]
theorem isKRomanDomFn_const_add_one [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.IsKRomanDomFn k (fun _ ↦ k + 1) :=
  isKRomanDomFn_iff_activeNeighborFinset.mpr ⟨fun _ ↦ le_rfl, fun _ hv ↦ by omega⟩

private lemma Iso.isKRomanDomFn_comp [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {f : W → ℕ} (hf : H.IsKRomanDomFn k f) :
    G.IsKRomanDomFn k (f ∘ e) := by
  refine isKRomanDomFn_iff_activeNeighborFinset.mpr ⟨fun v ↦ hf.le_add_one (e v), fun v hv ↦ ?_⟩
  have hmap := e.map_activeNeighborFinset f v
  have hcard : (G.activeNeighborFinset (f ∘ e) v).card =
      (H.activeNeighborFinset f (e v)).card := by rw [← hmap, Finset.card_map]
  have hsum : ∑ u ∈ G.activeNeighborFinset (f ∘ e) v, (f ∘ e) u =
      ∑ w ∈ H.activeNeighborFinset f (e v), f w := by rw [← hmap, Finset.sum_map]; rfl
  rw [hcard, hsum]
  exact hf.bound_activeNeighborFinset_of_lt hv

/-- Precomposing with a graph isomorphism preserves `[k]`-Roman dominating functions. -/
theorem Iso.isKRomanDomFn_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {f : W → ℕ} :
    G.IsKRomanDomFn k (f ∘ e) ↔ H.IsKRomanDomFn k f :=
  ⟨fun h ↦ by convert e.symm.isKRomanDomFn_comp h; ext w; simp, e.isKRomanDomFn_comp⟩

/-- At `k = 1`, `[1]`-Roman dominating functions coincide with classical Roman dominating
functions: `f : V → {0, 1, 2}` where every vertex labeled `0` has a neighbor labeled `2`. -/
theorem isKRomanDomFn_one_iff [Fintype V] {G : SimpleGraph V} {f : V → ℕ} :
    G.IsKRomanDomFn 1 f ↔
      (∀ v : V, f v ≤ 2) ∧ ∀ u : V, f u = 0 → ∃ v : V, G.Adj u v ∧ f v = 2 := by
  classical
  rw [isKRomanDomFn_iff_activeNeighborFinset]
  refine ⟨fun ⟨hle, h⟩ ↦ ⟨hle, fun u hu ↦ ?_⟩, fun ⟨hle, h⟩ ↦ ⟨hle, fun u hu ↦ ?_⟩⟩
  · have hbound : 1 + (G.activeNeighborFinset f u).card ≤ ∑ w ∈ G.activeNeighborFinset f u, f w :=
      by simpa [hu] using h u (by omega)
    by_contra! hno
    have hsum : ∑ w ∈ G.activeNeighborFinset f u, f w ≤ (G.activeNeighborFinset f u).card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have := hle w; have := hno w (mem_activeNeighborFinset.mp hw).1; omega
    omega
  · obtain ⟨v, hadj, hfv⟩ := h u (by omega)
    have hvmem : v ∈ G.activeNeighborFinset f u := mem_activeNeighborFinset.mpr ⟨hadj, by omega⟩
    have hcard := Finset.card_erase_add_one hvmem
    have hsum := (Finset.add_sum_erase (G.activeNeighborFinset f u) f hvmem).symm
    have herase : ((G.activeNeighborFinset f u).erase v).card ≤
        ∑ w ∈ (G.activeNeighborFinset f u).erase v, f w := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun w hw ↦
        (mem_activeNeighborFinset.mp (Finset.mem_of_mem_erase hw)).2
    omega

/-- For `1 ≤ k`, the active vertex set of any `[k]`-Roman dominating function dominates `G`. -/
theorem IsKRomanDomFn.isDominatingSet_activeSet [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hk : 1 ≤ k) (hf : G.IsKRomanDomFn k f) :
    G.IsDominatingSet (activeSet f) := by
  refine isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_
  have hu0 : f u = 0 := notMem_activeSet.mp hu
  have hne : (G.activeNeighborFinset f u).Nonempty := by
    by_contra hemp
    have hb : k ≤ 0 := by
      simpa [Finset.not_nonempty_iff_eq_empty.mp hemp, hu0] using
        hf.bound_activeNeighborFinset_of_lt (v := u) (by omega)
    omega
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, (mem_activeNeighborFinset.mp hv).2, (mem_activeNeighborFinset.mp hv).1⟩

end KRomanDomFn

/-! ### 3. `[k]`-Roman Domination Number and Minimum `[k]`-Roman Dominating Functions -/

section KRomanDomNum

variable {V W : Type*}

/-- The **`[k]`-Roman domination number** $\gamma_{[kR]}(G)$ of a finite simple graph `G`: the
minimum total weight among all `[k]`-Roman dominating functions on `G`. -/
noncomputable def kRomanDomNum [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {w | ∃ f : V → ℕ, G.IsKRomanDomFn k f ∧ kRomanWeight f = w}

lemma kRomanDomNum_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kRomanDomNum k = sInf {w | ∃ f : V → ℕ, G.IsKRomanDomFn k f ∧ kRomanWeight f = w} := rfl

/-- A `[k]`-Roman dominating function `f` is **minimum** (`IsMinKRomanDomFn`) if its weight
attains `G.kRomanDomNum k`. -/
def IsMinKRomanDomFn [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  G.IsKRomanDomFn k f ∧ kRomanWeight f = G.kRomanDomNum k

lemma isMinKRomanDomFn_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    G.IsMinKRomanDomFn k f = (G.IsKRomanDomFn k f ∧ kRomanWeight f = G.kRomanDomNum k) := rfl

@[grind =]
lemma isMinKRomanDomFn_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    G.IsMinKRomanDomFn k f ↔ G.IsKRomanDomFn k f ∧ kRomanWeight f = G.kRomanDomNum k := Iff.rfl

lemma IsMinKRomanDomFn.isKRomanDomFn [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsMinKRomanDomFn k f) : G.IsKRomanDomFn k f := hf.1

lemma IsMinKRomanDomFn.kRomanWeight_eq [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsMinKRomanDomFn k f) : kRomanWeight f = G.kRomanDomNum k := hf.2

/-- Every finite simple graph admits a minimum `[k]`-Roman dominating function. -/
theorem exists_isMinKRomanDomFn [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, G.IsMinKRomanDomFn k f :=
  Nat.sInf_mem (s := {w | ∃ f : V → ℕ, G.IsKRomanDomFn k f ∧ kRomanWeight f = w})
    ⟨kRomanWeight (fun _ : V ↦ k + 1), fun _ ↦ k + 1, G.isKRomanDomFn_const_add_one k, rfl⟩

/-- The `[k]`-Roman domination number is at most the weight of any `[k]`-RDF. -/
theorem kRomanDomNum_le_of_isKRomanDomFn [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsKRomanDomFn k f) : G.kRomanDomNum k ≤ kRomanWeight f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

lemma IsMinKRomanDomFn.le_kRomanWeight [Fintype V] {G : SimpleGraph V} {k : ℕ} {f g : V → ℕ}
    (hf : G.IsMinKRomanDomFn k f) (hg : G.IsKRomanDomFn k g) :
    kRomanWeight f ≤ kRomanWeight g :=
  hf.kRomanWeight_eq.trans_le (G.kRomanDomNum_le_of_isKRomanDomFn hg)

/-- Trivial upper bound $\gamma_{[kR]}(G) \le (k + 1) |V(G)|$. -/
theorem kRomanDomNum_le_add_one_mul_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kRomanDomNum k ≤ (k + 1) * Fintype.card V :=
  (G.kRomanDomNum_le_of_isKRomanDomFn (G.isKRomanDomFn_const_add_one k)).trans_eq
    (by simp [kRomanWeight, mul_comm])

@[simp]
theorem kRomanDomNum_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.kRomanDomNum k = 0 :=
  Nat.eq_zero_of_le_zero ((G.kRomanDomNum_le_add_one_mul_card k).trans_eq (by simp))

@[simp]
theorem kRomanDomNum_zero [Fintype V] (G : SimpleGraph V) : G.kRomanDomNum 0 = 0 := by
  refine Nat.eq_zero_of_le_zero ((G.kRomanDomNum_le_of_isKRomanDomFn (f := fun _ ↦ 0) ?_).trans_eq
    (by simp [kRomanWeight]))
  exact isKRomanDomFn_iff_activeNeighborFinset.mpr ⟨fun _ ↦ by omega, fun _ hv ↦ by omega⟩

/-- Graph-isomorphism invariance of $\gamma_{[kR]}(G)$. -/
theorem Iso.kRomanDomNum_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.kRomanDomNum k = H.kRomanDomNum k := by
  rw [kRomanDomNum_def, kRomanDomNum_def]; congr 1; ext w
  refine ⟨fun ⟨f, hf, hw⟩ ↦ ⟨f ∘ e.symm, e.symm.isKRomanDomFn_comp_iff.mpr hf, ?_⟩,
    fun ⟨g, hg, hw⟩ ↦ ⟨g ∘ e, e.isKRomanDomFn_comp_iff.mpr hg, ?_⟩⟩
  · exact (kRomanWeight_comp_equiv e.symm.toEquiv f).trans hw
  · exact (kRomanWeight_comp_equiv e.toEquiv g).trans hw

/-- Precomposing with a graph isomorphism preserves minimum `[k]`-Roman dominating functions. -/
theorem Iso.isMinKRomanDomFn_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {f : W → ℕ} :
    G.IsMinKRomanDomFn k (f ∘ e) ↔ H.IsMinKRomanDomFn k f := by
  rw [isMinKRomanDomFn_iff, isMinKRomanDomFn_iff, e.isKRomanDomFn_comp_iff, e.kRomanDomNum_eq k,
    show kRomanWeight (f ∘ e) = kRomanWeight f from kRomanWeight_comp_equiv e.toEquiv f]

/-- For `1 ≤ k`, the ordinary domination number never exceeds the `[k]`-Roman domination number:
$\gamma(G) \le \gamma_{[kR]}(G)$. -/
theorem dominationNumber_le_kRomanDomNum [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.dominationNumber ≤ G.kRomanDomNum k := by
  obtain ⟨f, hf, hw⟩ := G.exists_isMinKRomanDomFn k
  have hdom : G.IsDominatingSet (activeFinset f : Set V) :=
    (coe_activeFinset f).symm ▸ hf.isDominatingSet_activeSet hk
  exact (G.dominationNumber_le_of_isDominatingSet hdom).trans
    ((card_activeFinset_le_kRomanWeight f).trans_eq hw)

end KRomanDomNum

/-! ### 4. Label-`1` Avoidance Lemma (Khalili–Amjadi–Chellali–Sheikholeslami) -/

section AvoidOne

variable {V : Type*}

private lemma kRomanWeight_update [Fintype V] [DecidableEq V] (f : V → ℕ) (v : V) (a : ℕ) :
    f v + kRomanWeight (Function.update f v a) = a + kRomanWeight f := by
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)).symm
  have h2 := (Finset.add_sum_erase Finset.univ (Function.update f v a) (Finset.mem_univ v)).symm
  have hsum : ∑ x ∈ Finset.univ.erase v, Function.update f v a x =
      ∑ x ∈ Finset.univ.erase v, f x :=
    Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) a f
  simp only [kRomanWeight_def, Function.update_self] at *; omega

private lemma exists_isMinKRomanDomFn_forall_ne_one_aux [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) :
    ∀ c : ℕ, ∀ f : V → ℕ, G.IsMinKRomanDomFn k f →
      (Finset.univ.filter (f · = 1)).card = c →
      ∃ g : V → ℕ, G.IsMinKRomanDomFn k g ∧ ∀ v : V, g v ≠ 1
  | 0, f, hf, hc => ⟨f, hf, fun v hv ↦ by
      have hmem : v ∈ Finset.univ.filter (f · = 1) := by simp [hv]
      have := Finset.card_pos.mpr ⟨v, hmem⟩; omega⟩
  | c + 1, f, hf, hc => by
      classical
      obtain ⟨v, hvmem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (f · = 1)).card)
      have hv1 : f v = 1 := (Finset.mem_filter.mp hvmem).2
      let f' : V → ℕ := Function.update f v 0
      have hwf' : kRomanWeight f' + 1 = kRomanWeight f := by
        have hup := kRomanWeight_update f v 0; dsimp only [f'] at *; omega
      have hnot_rdf : ¬ G.IsKRomanDomFn k f' := fun hf' ↦ by
        have := hf.le_kRomanWeight hf'; omega
      have hf'_other : ∀ u : V, u ≠ v → f' u < k →
          k + (G.activeNeighborFinset f' u).card ≤
            f' u + ∑ x ∈ G.activeNeighborFinset f' u, f' x := by
        intro u huv hu_lt
        have hfu : f' u = f u := Function.update_of_ne huv 0 f
        have hfb := hf.1.bound_activeNeighborFinset_of_lt (v := u) (hfu ▸ hu_lt)
        by_cases hadj : G.Adj u v
        · have hv_an : v ∈ G.activeNeighborFinset f u :=
            mem_activeNeighborFinset.mpr ⟨hadj, by omega⟩
          have han_eq : G.activeNeighborFinset f' u = (G.activeNeighborFinset f u).erase v := by
            ext x; by_cases hxv : x = v <;> simp [f', hxv]
          have hcard := Finset.card_erase_add_one hv_an
          have hsum := (Finset.add_sum_erase (G.activeNeighborFinset f u) f hv_an).symm
          have hsum_eq : ∑ x ∈ (G.activeNeighborFinset f u).erase v, f' x =
              ∑ x ∈ (G.activeNeighborFinset f u).erase v, f x :=
            Finset.sum_congr rfl fun x hx ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hx) 0 f
          rw [han_eq, hfu, hsum_eq]; omega
        · have han_eq : G.activeNeighborFinset f' u = G.activeNeighborFinset f u := by
            ext x; by_cases hxv : x = v <;> simp [f', hxv, hadj]
          have hsum_eq : ∑ x ∈ G.activeNeighborFinset f u, f' x =
              ∑ x ∈ G.activeNeighborFinset f u, f x :=
            Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne
              (fun hEq : x = v ↦ hadj (hEq ▸ (mem_activeNeighborFinset.mp hx).1)) 0 f
          rwa [han_eq, hfu, hsum_eq]
      have han_v : G.activeNeighborFinset f' v = G.activeNeighborFinset f v := by
        ext x; by_cases hxv : x = v <;> simp [f', hxv]
      have hsum_v : ∑ x ∈ G.activeNeighborFinset f v, f' x =
          ∑ x ∈ G.activeNeighborFinset f v, f x :=
        Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne
          (fun hEq : x = v ↦ G.loopless.irrefl v (hEq ▸ (mem_activeNeighborFinset.mp hx).1)) 0 f
      have hf'_fail_v : ∑ x ∈ G.activeNeighborFinset f v, f x <
          k + (G.activeNeighborFinset f v).card := by
        by_contra! hge; apply hnot_rdf; rw [isKRomanDomFn_iff_activeNeighborFinset]
        refine ⟨fun u ↦ ?_, fun u hu_lt ↦ ?_⟩
        · by_cases huv : u = v
          · subst huv; simp [f']
          · simpa [f', huv] using hf.1.le_add_one u
        · by_cases huv : u = v
          · subst huv; rw [han_v, hsum_v]; simpa [f'] using hge
          · exact hf'_other u huv hu_lt
      have heq_v : 1 + ∑ x ∈ G.activeNeighborFinset f v, f x =
          k + (G.activeNeighborFinset f v).card := by
        have := hf.1.bound_activeNeighborFinset_of_lt (v := v) (by omega); omega
      obtain ⟨w₀, hw₀_mem, hw₀_ge2⟩ : ∃ w₀ ∈ G.activeNeighborFinset f v, 2 ≤ f w₀ := by
        by_contra! hall1
        have hle1 : ∑ x ∈ G.activeNeighborFinset f v, f x ≤
            (G.activeNeighborFinset f v).card := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun x hx ↦ Nat.lt_succ_iff.mp (hall1 x hx)
        omega
      have hw₀_le_k : f w₀ ≤ k := by
        have hsum_w₀ := (Finset.add_sum_erase (G.activeNeighborFinset f v) f hw₀_mem).symm
        have hcard_w₀ := Finset.card_erase_add_one hw₀_mem
        have herase : ((G.activeNeighborFinset f v).erase w₀).card ≤
            ∑ x ∈ (G.activeNeighborFinset f v).erase w₀, f x := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun x hx ↦
            (mem_activeNeighborFinset.mp (Finset.mem_of_mem_erase hx)).2
        omega
      have hw₀_ne_v : w₀ ≠ v := fun hEq ↦
        G.loopless.irrefl v (hEq ▸ (mem_activeNeighborFinset.mp hw₀_mem).1)
      have hf'w₀ : f' w₀ = f w₀ := Function.update_of_ne hw₀_ne_v 0 f
      let f'' : V → ℕ := Function.update f' w₀ (f w₀ + 1)
      have hf'_le_f'' : ∀ x : V, f' x ≤ f'' x := fun x ↦ by
        by_cases hxw : x = w₀ <;> simp [f'', hxw, hf'w₀]
      have han_f'' : ∀ u : V, G.activeNeighborFinset f'' u = G.activeNeighborFinset f' u := by
        intro u; ext x; simp only [mem_activeNeighborFinset]; refine and_congr_right fun _ ↦ ?_
        by_cases hxw : x = w₀
        · subst hxw; simp only [f'', Function.update_self, hf'w₀]; omega
        · simp [f'', hxw]
      have hf''_rdf : G.IsKRomanDomFn k f'' := by
        rw [isKRomanDomFn_iff_activeNeighborFinset]
        refine ⟨fun u ↦ ?_, fun u hu_lt ↦ ?_⟩
        · by_cases huw : u = w₀
          · subst huw; simp only [f'', Function.update_self]; omega
          · by_cases huv : u = v
            · subst huv; simp [f'', huw, f']
            · simpa [f'', huw, f', huv] using hf.1.le_add_one u
        · rcases eq_or_ne v u with rfl | hvu
          · rw [han_f'' v, han_v]
            have hf''v : f'' v = 0 := by simp [f'', hw₀_ne_v.symm, f']
            have hsum_f'' := (Finset.add_sum_erase (G.activeNeighborFinset f v) f'' hw₀_mem).symm
            have hsum_f := (Finset.add_sum_erase (G.activeNeighborFinset f v) f hw₀_mem).symm
            have herase_eq : ∑ x ∈ (G.activeNeighborFinset f v).erase w₀, f'' x =
                ∑ x ∈ (G.activeNeighborFinset f v).erase w₀, f x :=
              Finset.sum_congr rfl fun x hx ↦ by
                have hxw : x ≠ w₀ := Finset.ne_of_mem_erase hx
                have hxv : x ≠ v := fun hEq ↦ G.loopless.irrefl v
                  (hEq ▸ (mem_activeNeighborFinset.mp (Finset.mem_of_mem_erase hx)).1)
                simp [f'', hxw, f', hxv]
            have hf''w₀ : f'' w₀ = f w₀ + 1 := Function.update_self w₀ (f w₀ + 1) f'
            omega
          · have hbase := hf'_other u hvu.symm ((hf'_le_f'' u).trans_lt hu_lt)
            have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ G.activeNeighborFinset f' u) ↦
              hf'_le_f'' x
            have hfu_le := hf'_le_f'' u
            rw [han_f'' u]; omega
      have hwf'' : kRomanWeight f'' = kRomanWeight f := by
        have hup := kRomanWeight_update f' w₀ (f w₀ + 1); dsimp only [f''] at *; omega
      have hfilter_eq :
          Finset.univ.filter (f'' · = 1) = (Finset.univ.filter (f · = 1)).erase v := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hxw : x = w₀
        · subst hxw; simp only [f'', Function.update_self]; omega
        · by_cases hxv : x = v
          · subst hxv; simp [f'', hxw, f']
          · simp [f'', hxw, f', hxv]
      have hcard_f'' : (Finset.univ.filter (f'' · = 1)).card = c := by
        have := Finset.card_erase_add_one hvmem; rw [hfilter_eq]; omega
      exact exists_isMinKRomanDomFn_forall_ne_one_aux G hk c f'' ⟨hf''_rdf, hwf''.trans hf.2⟩
        hcard_f''

/-- For every finite simple graph `G` and every `2 ≤ k`, there exists a minimum `[k]`-Roman
dominating function `f` assigning label `1` to no vertex (`∀ v, f v ≠ 1`). -/
theorem exists_isMinKRomanDomFn_forall_ne_one [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) : ∃ f : V → ℕ, G.IsMinKRomanDomFn k f ∧ ∀ v : V, f v ≠ 1 := by
  obtain ⟨f, hf⟩ := G.exists_isMinKRomanDomFn k
  exact exists_isMinKRomanDomFn_forall_ne_one_aux G hk _ f hf rfl

end AvoidOne

/-! ### 5. Maximum-Degree Lower Bound (Valenzuela-Tripodoro et al.) -/

section MaxDegreeBound

variable {V : Type*}

private lemma card_filter_adj_le_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) : (S.filter (G.Adj · u)).card ≤ G.maxDegree :=
  (Finset.card_le_card fun v hv ↦
    (G.mem_neighborFinset u v).mpr ((Finset.mem_filter.mp hv).2.symm)).trans
    (G.degree_le_maxDegree u)

private lemma card_mul_two_le_maxDegree_add_one_mul_kRomanDomNum_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    Fintype.card V * 2 ≤ (G.maxDegree + 1) * G.kRomanDomNum 1 := by
  obtain ⟨f, hf, hwf⟩ := G.exists_isMinKRomanDomFn 1
  obtain ⟨hle2, h0⟩ := isKRomanDomFn_one_iff.mp hf
  let V₀ : Finset V := Finset.univ.filter (f · = 0)
  let V₁ : Finset V := Finset.univ.filter (f · = 1)
  let V₂ : Finset V := Finset.univ.filter (f · = 2)
  have hcard : Fintype.card V = V₀.card + V₁.card + V₂.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
      (t := Finset.range 3) (f := f) fun v _ ↦ Finset.mem_range.mpr (by have := hle2 v; omega)
    rw [← Finset.card_univ, hfib, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
  have hweight : kRomanWeight f = V₁.card + 2 * V₂.card := by
    rw [kRomanWeight_eq_sum_range_mul_card_filter (k := 1) hle2, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    change 0 * V₀.card + 1 * V₁.card + 2 * V₂.card = V₁.card + 2 * V₂.card; omega
  have hv0_bound : V₀.card ≤ V₂.card * G.maxDegree := by
    calc
      V₀.card = ∑ _v ∈ V₀, 1 := by simp
      _ ≤ ∑ v ∈ V₀, (V₂.filter (G.Adj v ·)).card := Finset.sum_le_sum fun v hv ↦ by
        obtain ⟨u, hadj, hu2⟩ := h0 v (Finset.mem_filter.mp hv).2
        exact Finset.card_pos.mpr
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu2⟩, hadj⟩⟩
      _ = ∑ v ∈ V₀, ∑ u ∈ V₂, if G.Adj v u then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ u ∈ V₂, ∑ v ∈ V₀, if G.Adj v u then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ V₂, (V₀.filter (G.Adj · u)).card :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      _ ≤ ∑ _u ∈ V₂, G.maxDegree :=
        Finset.sum_le_sum fun u _ ↦ card_filter_adj_le_maxDegree G V₀ u
      _ = V₂.card * G.maxDegree := by simp
  rw [← hwf, hcard, hweight]; nlinarith

private lemma card_mul_le_maxDegree_add_one_mul_kRomanDomNum_of_two_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hΔ : k ≤ G.maxDegree) :
    Fintype.card V * (k + 1) ≤ (G.maxDegree + 1) * G.kRomanDomNum k := by
  classical
  obtain ⟨f, ⟨hf, hwf⟩, hne1⟩ := G.exists_isMinKRomanDomFn_forall_ne_one hk
  let V₀ : Finset V := Finset.univ.filter (f · = 0)
  let A : Finset V := activeFinset f
  have hpart : V₀.card + A.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv0 hvA ↦ by
      have := (Finset.mem_filter.mp hv0).2; have := mem_activeFinset.mp hvA; omega)]
    have hunion : V₀ ∪ A = Finset.univ := by ext v; simp [V₀, A]; omega
    rw [hunion, Finset.card_univ]
  let g : V → ℤ := fun u ↦ ((G.maxDegree : ℤ) + 1) * (f u : ℤ) - ((k : ℤ) + 1)
  have hg_nonneg : ∀ u ∈ A, 0 ≤ g u := fun u hu ↦ by
    have hfu2 : 2 ≤ f u := by have := mem_activeFinset.mp hu; have := hne1 u; omega
    dsimp [g]; nlinarith
  let S : ℤ := ∑ v ∈ V₀, ∑ u ∈ G.activeNeighborFinset f v, g u
  have hS_lower : (V₀.card : ℤ) * ((G.maxDegree : ℤ) * ((k : ℤ) + 1)) ≤ S := by
    rw [show (V₀.card : ℤ) * ((G.maxDegree : ℤ) * ((k : ℤ) + 1)) =
      ∑ _v ∈ V₀, (G.maxDegree : ℤ) * ((k : ℤ) + 1) by simp]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hfv0 : f v = 0 := (Finset.mem_filter.mp hv).2
    set m : ℕ := (G.activeNeighborFinset f v).card
    have hbound : k + m ≤ ∑ u ∈ G.activeNeighborFinset f v, f u := by
      simpa [hfv0, m] using hf.bound_activeNeighborFinset_of_lt (v := v) (by omega)
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm0_eq : m = 0 := by omega
      have hemp : G.activeNeighborFinset f v = ∅ := Finset.card_eq_zero.mp hm0_eq
      rw [hemp, Finset.sum_empty] at hbound
      omega
    have hsum_g : ∑ u ∈ G.activeNeighborFinset f v, g u =
        ((G.maxDegree : ℤ) + 1) * (∑ u ∈ G.activeNeighborFinset f v, (f u : ℤ)) -
          ((k : ℤ) + 1) * (m : ℤ) := by
      simp only [g, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    have hbound_z : (k : ℤ) + (m : ℤ) ≤ ∑ u ∈ G.activeNeighborFinset f v, (f u : ℤ) := by
      exact_mod_cast hbound
    have hDK : (k : ℤ) ≤ G.maxDegree := by exact_mod_cast hΔ
    have hm_z : (1 : ℤ) ≤ m := by exact_mod_cast hm1
    rw [hsum_g]; nlinarith
  have hS_upper : S ≤ (G.maxDegree : ℤ) *
      (((G.maxDegree : ℤ) + 1) * (kRomanWeight f : ℤ) - ((k : ℤ) + 1) * (A.card : ℤ)) := by
    have hrewrite : S = ∑ v ∈ V₀, ∑ u ∈ A, if G.Adj v u then g u else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by
        have hflt : G.activeNeighborFinset f v = A.filter (G.Adj v ·) := by
          ext u; simp [A, and_comm]
        rw [hflt, Finset.sum_filter]
    rw [hrewrite, Finset.sum_comm]
    calc
      ∑ u ∈ A, ∑ v ∈ V₀, (if G.Adj v u then g u else 0)
        = ∑ u ∈ A, ((V₀.filter (G.Adj · u)).card : ℤ) * g u :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ A, (G.maxDegree : ℤ) * g u := Finset.sum_le_sum fun u hu ↦ by
          have hdeg : ((V₀.filter (G.Adj · u)).card : ℤ) ≤ G.maxDegree := by
            exact_mod_cast card_filter_adj_le_maxDegree G V₀ u
          exact mul_le_mul_of_nonneg_right hdeg (hg_nonneg u hu)
      _ = (G.maxDegree : ℤ) * ∑ u ∈ A, g u := (Finset.mul_sum _ _ _).symm
      _ = (G.maxDegree : ℤ) *
            (((G.maxDegree : ℤ) + 1) * (kRomanWeight f : ℤ) - ((k : ℤ) + 1) * (A.card : ℤ)) := by
          congr 1
          have hwA : (kRomanWeight f : ℤ) = ∑ u ∈ A, (f u : ℤ) := by
            exact_mod_cast kRomanWeight_eq_sum_activeFinset f
          rw [hwA]
          simp only [g, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
  have hcomb := hS_lower.trans hS_upper
  have hDpos : (0 : ℤ) < G.maxDegree := by exact_mod_cast (Nat.zero_lt_two.trans_le (hk.trans hΔ))
  have hmain_z : ((V₀.card : ℤ) + (A.card : ℤ)) * ((k : ℤ) + 1) ≤
      ((G.maxDegree : ℤ) + 1) * (kRomanWeight f : ℤ) := by nlinarith
  have hmain_nat : (V₀.card + A.card) * (k + 1) ≤ (G.maxDegree + 1) * kRomanWeight f := by
    exact_mod_cast hmain_z
  rwa [hpart, hwf] at hmain_nat

/-- Maximum-degree lower bound on $\gamma_{[kR]}(G)$ in natural-number product form: for every
finite simple graph `G` and `1 ≤ k ≤ G.maxDegree`,
$|V(G)|(k + 1) \le (\Delta(G) + 1) \, \gamma_{[kR]}(G)$. -/
theorem card_mul_le_maxDegree_add_one_mul_kRomanDomNum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hΔ : k ≤ G.maxDegree) :
    Fintype.card V * (k + 1) ≤ (G.maxDegree + 1) * G.kRomanDomNum k := by
  obtain rfl | hk2 := eq_or_lt_of_le hk
  · exact card_mul_two_le_maxDegree_add_one_mul_kRomanDomNum_one G hΔ
  · exact card_mul_le_maxDegree_add_one_mul_kRomanDomNum_of_two_le G hk2 hΔ

/-- Maximum-degree lower bound on $\gamma_{[kR]}(G)$ in real-division form: for every finite
simple graph `G` and `1 ≤ k ≤ G.maxDegree`,
$\frac{|V(G)|(k + 1)}{\Delta(G) + 1} \le \gamma_{[kR]}(G)$. -/
theorem div_le_kRomanDomNum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hΔ : k ≤ G.maxDegree) :
    (Fintype.card V : ℝ) * (k + 1) / (G.maxDegree + 1) ≤ G.kRomanDomNum k := by
  rw [div_le_iff₀ (by positivity)]
  have hreal : (Fintype.card V : ℝ) * ((k : ℝ) + 1) ≤
      ((G.maxDegree : ℝ) + 1) * (G.kRomanDomNum k : ℝ) := by
    exact_mod_cast G.card_mul_le_maxDegree_add_one_mul_kRomanDomNum hk hΔ
  linarith

end MaxDegreeBound

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {V : Type*}

/-- On an edgeless finite graph `⊥`, every vertex has empty active neighborhood, so every vertex
must receive label at least `k` and $\gamma_{[kR]}(\bot) = k |V|$. -/
@[simp]
theorem kRomanDomNum_bot [Fintype V] (k : ℕ) :
    (⊥ : SimpleGraph V).kRomanDomNum k = k * Fintype.card V := by
  apply le_antisymm
  · have hrdf : (⊥ : SimpleGraph V).IsKRomanDomFn k (fun _ ↦ k) :=
      isKRomanDomFn_iff_activeNeighborFinset.mpr ⟨fun _ ↦ by omega, fun _ hv ↦ by omega⟩
    exact ((⊥ : SimpleGraph V).kRomanDomNum_le_of_isKRomanDomFn hrdf).trans_eq
      (by simp [kRomanWeight, mul_comm])
  · obtain ⟨f, hf, hwf⟩ := (⊥ : SimpleGraph V).exists_isMinKRomanDomFn k
    have hge : ∀ v : V, k ≤ f v := fun v ↦ by
      by_contra! hlt
      have hemp : (⊥ : SimpleGraph V).activeNeighborFinset f v = ∅ := by ext w; simp
      have hb : k ≤ f v := by simpa [hemp] using hf.bound_activeNeighborFinset_of_lt hlt
      omega
    calc
      k * Fintype.card V = ∑ _v : V, k := by simp [mul_comm]
      _ ≤ ∑ v : V, f v := Finset.sum_le_sum fun v _ ↦ hge v
      _ = (⊥ : SimpleGraph V).kRomanDomNum k := hwf

/-- Specialization of `SimpleGraph.kRomanDomNum_bot` to `Fin n`, witnessing failure of the
maximum-degree bound $|V|(k + 1) \le (\Delta + 1)\gamma_{[kR]}(G)$ when $k \le \Delta(G)$ is
omitted ($\Delta(\bot) = 0 < k$ for $1 \le k$ and $1 \le n$). -/
theorem kRomanDomNum_bot_fin (n k : ℕ) :
    (⊥ : SimpleGraph (Fin n)).kRomanDomNum k = k * n := by simp

/-- On the two-vertex path $P_2 = \mathrm{pathGraph}\; 2 \cong K_2$, $\gamma_{[kR]}(P_2) = k + 1$
for every `1 ≤ k`, attaining equality in `card_mul_le_maxDegree_add_one_mul_kRomanDomNum` at
`k = 1` ($2 \cdot 2 = (1 + 1) \cdot 2$). -/
theorem kRomanDomNum_pathGraph_two {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph 2).kRomanDomNum k = k + 1 := by
  apply le_antisymm
  · let g : Fin 2 → ℕ := ![k + 1, 0]
    have hg : (pathGraph 2).IsKRomanDomFn k g := by
      rw [isKRomanDomFn_iff_activeNeighborFinset]
      refine ⟨fun i ↦ by fin_cases i <;> simp [g], fun i hi ↦ ?_⟩
      fin_cases i
      · simp [g] at hi
      · dsimp only at hi ⊢
        have han : (pathGraph 2).activeNeighborFinset g 1 = {0} := by
          ext j; fin_cases j <;> simp [g, pathGraph_adj]
        simp [han, g]
    exact ((pathGraph 2).kRomanDomNum_le_of_isKRomanDomFn hg).trans_eq
      (by simp [kRomanWeight, Fin.sum_univ_two, g])
  · obtain ⟨f, hf, hwf⟩ := (pathGraph 2).exists_isMinKRomanDomFn k
    rw [← hwf, kRomanWeight_def, Fin.sum_univ_two]
    by_cases hf0 : f 0 < k
    · by_cases hf1 : 1 ≤ f 1
      · have han0 : (pathGraph 2).activeNeighborFinset f 0 = {1} := by
          ext j; fin_cases j <;> simp [hf1, pathGraph_adj]
        have hb0 : k + 1 ≤ f 0 + f 1 := by
          simpa [han0] using hf.bound_activeNeighborFinset_of_lt hf0
        omega
      · have han0 : (pathGraph 2).activeNeighborFinset f 0 = ∅ := by
          ext j; fin_cases j <;> simp [hf1, pathGraph_adj]
        have hb0 : k ≤ f 0 := by simpa [han0] using hf.bound_activeNeighborFinset_of_lt hf0
        omega
    · by_cases hf1 : 1 ≤ f 1
      · omega
      · have han1 : (pathGraph 2).activeNeighborFinset f 1 = {0} := by
          ext j; fin_cases j
          · simp [pathGraph_adj]; omega
          · simp
        have hb1 : k + 1 ≤ f 1 + f 0 := by
          simpa [han1] using hf.bound_activeNeighborFinset_of_lt (v := 1) (by omega)
        omega

end Witnesses

end SimpleGraph
