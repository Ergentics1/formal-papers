module

public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Graph Distance Powers, `k`-Independence Numbers, and Hadamard-Weighted Walk Vanishing

This module develops structural, combinatorial, and algebraic-matrix theory for the $k$-th distance
power $G^{(k)}$ (`SimpleGraph.graphPower` from
`PaperLib.Probability.Independence.DependencyGraph`) of a simple graph $G$:

1. **Distance-power metric and functorial API** complementing `DependencyGraph.lean`: the
   one-ball equivalence $(G^{(k)}).\mathrm{edist}(u, v) \le 1 \iff G.\mathrm{edist}(u, v) \le k$,
   induced graph isomorphisms `SimpleGraph.Iso.graphPower`, and extremal evaluations on $\bot$ and
   $\top$.
2. **`k`-independent sets and the `k`-independence number $\alpha_k(G)$**:
   `SimpleGraph.IsDistIndepSet`, `SimpleGraph.IsNDistIndepSet`, and `SimpleGraph.distIndepNum`,
   together with exact distance characterizations, attainment by finite $k$-independent sets,
   antitonicity in both $k$ and $G$, isomorphism invariance, and extremal values.
3. **Adjacency powers, Hadamard-weighted powers, and polynomial walk vanishing**: support
   vanishing of $(A_G)^m$ and $(H \odot A_G)^m$ beyond distance $m$ or whenever no length-$m$ walk
   exists, degree-bounded polynomial vanishing of $p(A_G)$ and $p(H \odot A_G)$ beyond distance
   $\deg p$, nonnegative-coefficient transfer from $p(A_G)_{uv} = 0$ to $p(H \odot A_G)_{uv} = 0$,
   and diagonal closed-walk counting for $X^m(A_G)_{uu}$.
4. **Concrete non-vacuity and sharpness witnesses**: exact $k$-independence numbers on
   `SimpleGraph.pathGraph 4` ($\alpha_1(P_4) = 2$, $\alpha_2(P_4) = 2$, $\alpha_3(P_4) = 1$) and on
   $\top : \mathrm{SimpleGraph}\;(\mathrm{Fin}\;2)$, together with positive and negative
   $k$-independence witnesses.

## Main declarations

* **Distance-power API**: `SimpleGraph.edist_graphPower_le_one_iff`,
  `SimpleGraph.Iso.graphPower`, `SimpleGraph.Iso.graphPower_apply`,
  `SimpleGraph.Iso.graphPower_symm_apply`, `SimpleGraph.graphPower_bot`,
  `SimpleGraph.graphPower_top`.
* **`k`-independence and `k`-independence number**: `SimpleGraph.IsDistIndepSet`,
  `SimpleGraph.isDistIndepSet_def`, `SimpleGraph.isDistIndepSet_iff`,
  `SimpleGraph.isDistIndepSet_one_iff`, `SimpleGraph.isDistIndepSet_zero`,
  `SimpleGraph.IsNDistIndepSet`, `SimpleGraph.isNDistIndepSet_def`,
  `SimpleGraph.isNDistIndepSet_iff`, `SimpleGraph.distIndepNum`,
  `SimpleGraph.distIndepNum_def`, `SimpleGraph.distIndepNum_one`,
  `SimpleGraph.distIndepNum_zero`, `SimpleGraph.exists_isNDistIndepSet_distIndepNum`,
  `SimpleGraph.IsDistIndepSet.card_le_distIndepNum`, `SimpleGraph.distIndepNum_le_card`,
  `SimpleGraph.distIndepNum_anti`, `SimpleGraph.distIndepNum_anti_graph`,
  `SimpleGraph.distIndepNum_congr`, `SimpleGraph.distIndepNum_bot`,
  `SimpleGraph.distIndepNum_top`.
* **Adjacency powers, Hadamard-weighted powers, and polynomial walk vanishing**:
  `SimpleGraph.adjMatrix_pow_apply_eq_zero_of_lt_edist`,
  `SimpleGraph.hadamard_adjMatrix_pow_apply_eq_zero_of_lt_edist`,
  `SimpleGraph.hadamard_adjMatrix_pow_apply_eq_zero_of_finsetWalkLength_eq_empty`,
  `SimpleGraph.hadamard_adjMatrix_pow_apply_eq_zero_of_adjMatrix_pow_eq_zero`,
  `SimpleGraph.aeval_adjMatrix_apply_eq_zero_of_lt_edist`,
  `SimpleGraph.aeval_hadamard_adjMatrix_apply_eq_zero_of_lt_edist`,
  `SimpleGraph.aeval_hadamard_adjMatrix_apply_eq_zero_of_nonneg_coeff`,
  `SimpleGraph.aeval_adjMatrix_X_pow_diag`,
  `SimpleGraph.aeval_adjMatrix_X_pow_diag_eq_card_walk`.
* **Non-vacuity and sharpness witnesses**: `SimpleGraph.distIndepNum_pathGraph_four_one`,
  `SimpleGraph.distIndepNum_pathGraph_four_two`, `SimpleGraph.distIndepNum_pathGraph_four_three`,
  `SimpleGraph.distIndepNum_top_fin_two_zero`, `SimpleGraph.distIndepNum_top_fin_two_one`,
  `SimpleGraph.isDistIndepSet_two_pathGraph_four_endpoints`,
  `SimpleGraph.not_isDistIndepSet_two_pathGraph_four_zero_two`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Distance-Power Metric and Functorial API -/

section DistancePowerAPI

variable {V W : Type*}

/-- Closed unit balls in the $k$-th distance power $G^{(k)}$ coincide with closed $k$-balls in $G$:
$\mathrm{edist}_{G^{(k)}}(u, v) \le 1 \iff \mathrm{edist}_G(u, v) \le k$. -/
@[simp]
theorem edist_graphPower_le_one_iff {G : SimpleGraph V} {k : ℕ} {u v : V} :
    (G.graphPower k).edist u v ≤ 1 ↔ G.edist u v ≤ k := by
  rw [edist_le_one_iff_adj_or_eq, graphPower_adj]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

/-- A graph isomorphism $e : G \simeq_g H$ induces an isomorphism $G^{(k)} \simeq_g H^{(k)}$ on
every $k$-th distance power. -/
def Iso.graphPower {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.graphPower k ≃g H.graphPower k where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [graphPower_adj, RelIso.coe_fn_toEquiv, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      e.edist_eq]

/-- Forward evaluation of `SimpleGraph.Iso.graphPower`. -/
@[simp, grind =]
theorem Iso.graphPower_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ)
    (u : V) : e.graphPower k u = e u := rfl

/-- Inverse evaluation of `SimpleGraph.Iso.graphPower`. -/
@[simp, grind =]
theorem Iso.graphPower_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ)
    (w : W) : (e.graphPower k).symm w = e.symm w := rfl

/-- Every distance power of the edgeless graph $\bot$ is $\bot$. -/
@[simp]
theorem graphPower_bot (k : ℕ) : (⊥ : SimpleGraph V).graphPower k = ⊥ := by
  ext u v
  simp only [graphPower_adj, bot_adj, iff_false, not_and, not_le]
  intro hne
  rw [edist_bot_of_ne hne]
  exact ENat.natCast_lt_top k

/-- For $k \ge 1$, the $k$-th distance power of the complete graph $\top$ is $\top$. -/
@[simp]
theorem graphPower_top {k : ℕ} (hk : 1 ≤ k) : (⊤ : SimpleGraph V).graphPower k = ⊤ := by
  ext u v
  simp only [graphPower_adj, top_adj, and_iff_left_iff_imp]
  intro hne
  rw [edist_top_of_ne hne]
  exact_mod_cast hk

end DistancePowerAPI

/-! ### 2. `k`-Independent Sets and the `k`-Independence Number -/

section DistIndep

variable {V W : Type*}

/-- A subset $s \subseteq V$ is *$k$-independent* (or *$k$-distance independent*) in $G$ if it is an
independent set in the $k$-th distance power $G^{(k)}$; equivalently, every pair of distinct
vertices $u, v \in s$ satisfies $\mathrm{edist}_G(u, v) > k$. -/
def IsDistIndepSet (G : SimpleGraph V) (k : ℕ) (s : Set V) : Prop :=
  (G.graphPower k).IsIndepSet s

/-- Definitional unfolding of `SimpleGraph.IsDistIndepSet`. -/
theorem isDistIndepSet_def (G : SimpleGraph V) (k : ℕ) (s : Set V) :
    G.IsDistIndepSet k s = (G.graphPower k).IsIndepSet s := rfl

/-- Extended-distance characterization of `SimpleGraph.IsDistIndepSet`: distinct vertices in $s$ lie
at extended graph distance strictly greater than $k$. -/
theorem isDistIndepSet_iff {G : SimpleGraph V} {k : ℕ} {s : Set V} :
    G.IsDistIndepSet k s ↔ ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → (k : ℕ∞) < G.edist u v := by
  rw [isDistIndepSet_def, isIndepSet_iff]
  refine ⟨fun h u hu v hv hne ↦ ?_, fun h u hu v hv hne hadj ↦ ?_⟩
  · have hnot : ¬ (G.graphPower k).Adj u v := h hu hv hne
    rw [graphPower_adj, not_and, not_le] at hnot
    exact hnot hne
  · exact (h hu hv hne).not_ge (graphPower_adj.mp hadj).2

/-- $1$-independence coincides with ordinary graph independence `SimpleGraph.IsIndepSet`. -/
@[simp]
theorem isDistIndepSet_one_iff {G : SimpleGraph V} {s : Set V} :
    G.IsDistIndepSet 1 s ↔ G.IsIndepSet s := by
  rw [isDistIndepSet_def, graphPower_one]

/-- Every vertex subset is $0$-independent in every simple graph $G$. -/
@[simp]
theorem isDistIndepSet_zero (G : SimpleGraph V) (s : Set V) : G.IsDistIndepSet 0 s := by
  rw [isDistIndepSet_def, graphPower_zero, isIndepSet_iff]
  intro _ _ _ _ _ hadj
  exact hadj

/-- The empty set is $k$-independent in any simple graph $G$. -/
@[simp]
theorem isDistIndepSet_empty (G : SimpleGraph V) (k : ℕ) : G.IsDistIndepSet k ∅ := by
  rw [isDistIndepSet_iff]
  intro u hu
  exact False.elim hu

/-- Every singleton $\{v\}$ is $k$-independent in any simple graph $G$. -/
@[simp]
theorem isDistIndepSet_singleton (G : SimpleGraph V) (k : ℕ) (v : V) : G.IsDistIndepSet k {v} := by
  rw [isDistIndepSet_iff]
  intro u hu w hw hne
  exact False.elim (hne (hu.trans hw.symm))

/-- Subsets of $k$-independent sets are $k$-independent. -/
theorem IsDistIndepSet.subset {G : SimpleGraph V} {k : ℕ} {s t : Set V} (hts : t ⊆ s)
    (hs : G.IsDistIndepSet k s) : G.IsDistIndepSet k t :=
  isDistIndepSet_iff.mpr fun _ hu _ hv hne ↦ isDistIndepSet_iff.mp hs (hts hu) (hts hv) hne

/-- Antitonicity in the distance threshold: if $k_1 \le k_2$, every $k_2$-independent set is
$k_1$-independent. -/
theorem IsDistIndepSet.anti {G : SimpleGraph V} {k₁ k₂ : ℕ} {s : Set V} (hk : k₁ ≤ k₂)
    (hs : G.IsDistIndepSet k₂ s) : G.IsDistIndepSet k₁ s :=
  isDistIndepSet_iff.mpr fun _ hu _ hv hne ↦
    lt_of_le_of_lt (Nat.cast_le.mpr hk) (isDistIndepSet_iff.mp hs hu hv hne)

/-- Antitonicity in the graph: if $G \le H$, every $k$-independent set of $H$ is $k$-independent
in $G$. -/
theorem IsDistIndepSet.anti_graph {G H : SimpleGraph V} {k : ℕ} {s : Set V} (hGH : G ≤ H)
    (hs : H.IsDistIndepSet k s) : G.IsDistIndepSet k s :=
  isDistIndepSet_iff.mpr fun _ hu _ hv hne ↦
    lt_of_lt_of_le (isDistIndepSet_iff.mp hs hu hv hne) (edist_anti hGH)

/-- Every subset is $k$-independent in the edgeless graph $\bot$. -/
@[simp]
theorem isDistIndepSet_bot (k : ℕ) (s : Set V) : (⊥ : SimpleGraph V).IsDistIndepSet k s := by
  rw [isDistIndepSet_def, graphPower_bot, isIndepSet_iff]
  intro _ _ _ _ _ hadj
  exact hadj

/-- For $k \ge 1$, a subset is $k$-independent in $\top$ if and only if it is a subsingleton. -/
@[simp]
theorem isDistIndepSet_top_iff {k : ℕ} (hk : 1 ≤ k) {s : Set V} :
    (⊤ : SimpleGraph V).IsDistIndepSet k s ↔ s.Subsingleton := by
  rw [isDistIndepSet_def, graphPower_top hk, isIndepSet_iff]
  refine ⟨fun h u hu v hv ↦ by_contra fun hne ↦ h hu hv hne (by simp [hne]),
    fun h u hu v hv hne _ ↦ hne (h hu hv)⟩

/-- A finite subset $s \subseteq V$ is an *$n$-element $k$-independent set* in $G$ if it is an
$n$-element independent set in $G^{(k)}$. -/
def IsNDistIndepSet (G : SimpleGraph V) (k n : ℕ) (s : Finset V) : Prop :=
  (G.graphPower k).IsNIndepSet n s

/-- Definitional unfolding of `SimpleGraph.IsNDistIndepSet`. -/
theorem isNDistIndepSet_def (G : SimpleGraph V) (k n : ℕ) (s : Finset V) :
    G.IsNDistIndepSet k n s = (G.graphPower k).IsNIndepSet n s := rfl

/-- Characterization of `SimpleGraph.IsNDistIndepSet` as $k$-independence together with
cardinality $n$. -/
theorem isNDistIndepSet_iff {G : SimpleGraph V} {k n : ℕ} {s : Finset V} :
    G.IsNDistIndepSet k n s ↔ G.IsDistIndepSet k (s : Set V) ∧ s.card = n :=
  (G.graphPower k).isNIndepSet_iff n s

/-- Extract `IsDistIndepSet` from `IsNDistIndepSet`. -/
theorem IsNDistIndepSet.isDistIndepSet {G : SimpleGraph V} {k n : ℕ} {s : Finset V}
    (hs : G.IsNDistIndepSet k n s) : G.IsDistIndepSet k (s : Set V) :=
  (isNDistIndepSet_iff.mp hs).1

/-- Extract the cardinality equality from `IsNDistIndepSet`. -/
theorem IsNDistIndepSet.card_eq {G : SimpleGraph V} {k n : ℕ} {s : Finset V}
    (hs : G.IsNDistIndepSet k n s) : s.card = n :=
  (isNDistIndepSet_iff.mp hs).2

/-- $n$-element $1$-independent sets coincide with `SimpleGraph.IsNIndepSet`. -/
@[simp]
theorem isNDistIndepSet_one_iff {G : SimpleGraph V} {n : ℕ} {s : Finset V} :
    G.IsNDistIndepSet 1 n s ↔ G.IsNIndepSet n s := by
  rw [isNDistIndepSet_def, graphPower_one]

/-- $n$-element $0$-independent sets are precisely the $n$-element finsets. -/
@[simp]
theorem isNDistIndepSet_zero_iff {G : SimpleGraph V} {n : ℕ} {s : Finset V} :
    G.IsNDistIndepSet 0 n s ↔ s.card = n := by
  simp [isNDistIndepSet_iff]

/-- The $k$-independence number $\alpha_k(G)$ of a simple graph $G$, defined as the independence
number of the $k$-th distance power $G^{(k)}$. -/
noncomputable def distIndepNum (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (G.graphPower k).indepNum

/-- Definitional unfolding of `SimpleGraph.distIndepNum`. -/
theorem distIndepNum_def (G : SimpleGraph V) (k : ℕ) :
    G.distIndepNum k = (G.graphPower k).indepNum := rfl

/-- The $1$-independence number equals the ordinary independence number $\alpha(G)$. -/
@[simp]
theorem distIndepNum_one (G : SimpleGraph V) : G.distIndepNum 1 = G.indepNum := by
  rw [distIndepNum_def, graphPower_one]

/-- On a finite vertex type, the $0$-independence number equals $|V|$. -/
@[simp]
theorem distIndepNum_zero [Fintype V] (G : SimpleGraph V) : G.distIndepNum 0 = Fintype.card V := by
  rw [distIndepNum_def, graphPower_zero, ← cliqueNum_compl, compl_bot, cliqueNum_top,
    Nat.card_eq_fintype_card]

/-- There exists a finite $k$-independent set attaining `G.distIndepNum k`. -/
theorem exists_isNDistIndepSet_distIndepNum (G : SimpleGraph V) (k : ℕ) :
    ∃ s : Finset V, G.IsNDistIndepSet k (G.distIndepNum k) s :=
  (G.graphPower k).exists_isNIndepSet_indepNum

/-- Every finite $k$-independent set on a finite graph has cardinality at most
`G.distIndepNum k`. -/
theorem IsDistIndepSet.card_le_distIndepNum [Finite V] {G : SimpleGraph V} {k : ℕ} {s : Finset V}
    (hs : G.IsDistIndepSet k (s : Set V)) : s.card ≤ G.distIndepNum k :=
  IsIndepSet.card_le_indepNum hs

/-- Upper-bound characterization of `G.distIndepNum k` on a finite vertex type. -/
theorem distIndepNum_le_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} :
    G.distIndepNum k ≤ m ↔ ∀ s : Finset V, G.IsDistIndepSet k (s : Set V) → s.card ≤ m := by
  refine ⟨fun h s hs ↦ hs.card_le_distIndepNum.trans h, fun h ↦ ?_⟩
  obtain ⟨s, hs⟩ := G.exists_isNDistIndepSet_distIndepNum k
  exact hs.card_eq ▸ h s hs.isDistIndepSet

/-- On a finite vertex type, the $k$-independence number is bounded above by $|V|$. -/
theorem distIndepNum_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.distIndepNum k ≤ Fintype.card V := by
  rw [distIndepNum_def, ← cliqueNum_compl, ← Nat.card_eq_fintype_card]
  exact cliqueNum_le_natCard _

/-- On an empty vertex type, every $k$-independence number is $0$. -/
@[simp]
theorem distIndepNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.distIndepNum k = 0 := by
  rw [distIndepNum_def, ← cliqueNum_compl]
  exact cliqueNum_of_isEmpty _

/-- On a nonempty finite vertex type, every $k$-independence number is positive. -/
theorem distIndepNum_pos [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    0 < G.distIndepNum k := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : G.IsDistIndepSet k (({v} : Finset V) : Set V) := by simp
  have h1 : 1 ≤ G.distIndepNum k := by simpa using hv.card_le_distIndepNum
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one h1

/-- On a finite vertex type, $k \mapsto \alpha_k(G)$ is antitone: $k_1 \le k_2$ implies
$\alpha_{k_2}(G) \le \alpha_{k_1}(G)$. -/
theorem distIndepNum_anti [Finite V] (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.distIndepNum k₂ ≤ G.distIndepNum k₁ := by
  obtain ⟨s, hs⟩ := G.exists_isNDistIndepSet_distIndepNum k₂
  exact hs.card_eq ▸ (hs.isDistIndepSet.anti hk).card_le_distIndepNum

/-- On a finite vertex type, $G \mapsto \alpha_k(G)$ is antitone: $G \le H$ implies
$\alpha_k(H) \le \alpha_k(G)$. -/
theorem distIndepNum_anti_graph [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H) (k : ℕ) :
    H.distIndepNum k ≤ G.distIndepNum k := by
  obtain ⟨s, hs⟩ := H.exists_isNDistIndepSet_distIndepNum k
  exact hs.card_eq ▸ (hs.isDistIndepSet.anti_graph hGH).card_le_distIndepNum

/-- Isomorphic graphs have identical $k$-independence numbers (without finiteness hypotheses). -/
theorem distIndepNum_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.distIndepNum k = H.distIndepNum k := by
  rw [distIndepNum_def, distIndepNum_def, indepNum, indepNum]
  congr 1
  ext n
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map e.toEquiv.toEmbedding, ?_, by simp [hs.card_eq]⟩
    intro x hx y hy hne hadj
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h ↦ hne (congrArg e h)
    exact hs.isIndepSet (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv
      ((e.graphPower k).map_rel_iff.mp hadj)
  · rintro ⟨t, ht⟩
    refine ⟨t.map e.symm.toEquiv.toEmbedding, ?_, by simp [ht.card_eq]⟩
    intro x hx y hy hne hadj
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h ↦ hne (congrArg e.symm h)
    exact ht.isIndepSet (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv
      (((e.graphPower k).symm).map_rel_iff.mp hadj)

/-- On a finite vertex type, every $k$-independence number of $\bot$ equals $|V|$. -/
@[simp]
theorem distIndepNum_bot [Fintype V] (k : ℕ) :
    (⊥ : SimpleGraph V).distIndepNum k = Fintype.card V := by
  rw [distIndepNum_def, graphPower_bot, ← cliqueNum_compl, compl_bot, cliqueNum_top,
    Nat.card_eq_fintype_card]

/-- On any nonempty vertex type, for $k \ge 1$, the $k$-independence number of $\top$ is $1$. -/
@[simp]
theorem distIndepNum_top [Nonempty V] {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph V).distIndepNum k = 1 := by
  rw [distIndepNum_def, graphPower_top hk, indepNum]
  have hle1 : ∀ n, (∃ s : Finset V, (⊤ : SimpleGraph V).IsNIndepSet n s) → n ≤ 1 := by
    rintro n ⟨s, hs⟩
    rw [← hs.card_eq, Finset.card_le_one_iff]
    intro u v hu hv
    by_contra hne
    exact hs.isIndepSet (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hne (by simp [hne])
  have hbdd : BddAbove {n : ℕ | ∃ s : Finset V, (⊤ : SimpleGraph V).IsNIndepSet n s} :=
    ⟨1, hle1⟩
  refine le_antisymm (csSup_le ⟨0, ∅, by simp [isNIndepSet_iff]⟩ hle1) ?_
  obtain ⟨v⟩ := ‹Nonempty V›
  refine le_csSup hbdd ⟨{v}, ?_, Finset.card_singleton v⟩
  intro x hx y hy hne
  exact False.elim (hne ((Finset.mem_singleton.mp (Finset.mem_coe.mp hx)).trans
    (Finset.mem_singleton.mp (Finset.mem_coe.mp hy)).symm))

end DistIndep

/-! ### 3. Adjacency Powers, Hadamard-Weighted Powers, and Polynomial Walk Vanishing -/

section WalkVanishing

variable {V : Type*}

private lemma aeval_matrix_apply {R 𝕜 : Type*} [CommSemiring R] [Semiring 𝕜] [Algebra R 𝕜]
    [Fintype V] [DecidableEq V] (M : Matrix V V 𝕜) (p : R[X]) (u v : V) :
    (Polynomial.aeval M p) u v =
      ∑ i ∈ Finset.range (p.natDegree + 1), algebraMap R 𝕜 (p.coeff i) * (M ^ i) u v := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  change (Matrix.scalar V (algebraMap R 𝕜 (p.coeff i)) * M ^ i) u v = _
  rw [Matrix.scalar_apply, Matrix.diagonal_mul]

/-- If $m < \mathrm{edist}_G(u, v)$, then the $(u, v)$-entry of $(A_G)^m$ vanishes over every
semiring $R$. -/
theorem adjMatrix_pow_apply_eq_zero_of_lt_edist {R : Type*} [Semiring R]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {u v : V} (h : (m : ℕ∞) < G.edist u v) :
    (G.adjMatrix R ^ m) u v = 0 := by
  rw [G.adjMatrix_pow_apply_eq_card_walk (α := R) m u v, card_set_walk_length_eq]
  have hempty : G.finsetWalkLength m u v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hlen : w.length = m := mem_finsetWalkLength_iff.mp hw
    exact h.not_ge (hlen ▸ w.edist_le)
  simp [hempty]

/-- If $m < \mathrm{edist}_G(u, v)$, then the $(u, v)$-entry of $(H \odot A_G)^m$ vanishes for any
semiring $R$ and any weight matrix $H \in M_V(R)$. -/
theorem hadamard_adjMatrix_pow_apply_eq_zero_of_lt_edist {R : Type*} [Semiring R]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : Matrix V V R) {m : ℕ} {u v : V} (h : (m : ℕ∞) < G.edist u v) :
    ((Matrix.hadamard H (G.adjMatrix R)) ^ m) u v = 0 := by
  induction m generalizing u with
  | zero =>
    have huv : u ≠ v := by
      rintro rfl
      simp at h
    simp [Matrix.one_apply_ne huv]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hadj : G.Adj u w
    · have hlt : (m : ℕ∞) < G.edist w v := by
        by_contra! hle
        have htri : G.edist u v ≤ ((m + 1 : ℕ) : ℕ∞) := by
          calc
            G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
            _ = 1 + G.edist w v := by rw [edist_eq_one_iff_adj.mpr hadj]
            _ ≤ 1 + (m : ℕ∞) := add_le_add_right hle 1
            _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]
        exact h.not_ge htri
      rw [ih hlt, mul_zero]
    · simp [Matrix.hadamard_apply, adjMatrix_apply, hadj]

/-- If there is no walk of length $m$ from $u$ to $v$ in $G$, then $((H \odot A_G)^m)_{u v} = 0$
for any semiring $R$ and any weight matrix $H \in M_V(R)$. -/
theorem hadamard_adjMatrix_pow_apply_eq_zero_of_finsetWalkLength_eq_empty {R : Type*} [Semiring R]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : Matrix V V R) {m : ℕ} {u v : V} (h : G.finsetWalkLength m u v = ∅) :
    ((Matrix.hadamard H (G.adjMatrix R)) ^ m) u v = 0 := by
  induction m generalizing u with
  | zero =>
    have huv : u ≠ v := by
      rintro rfl
      have hnil : (Walk.nil : G.Walk u u) ∈ G.finsetWalkLength 0 u u :=
        mem_finsetWalkLength_iff.mpr rfl
      rw [h] at hnil
      exact Finset.notMem_empty _ hnil
    simp [Matrix.one_apply_ne huv]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hadj : G.Adj u w
    · have hw : G.finsetWalkLength m w v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hcons : Walk.cons hadj p ∈ G.finsetWalkLength (m + 1) u v :=
          mem_finsetWalkLength_iff.mpr (by simp [mem_finsetWalkLength_iff.mp hp])
        rw [h] at hcons
        exact Finset.notMem_empty _ hcons
      rw [ih hw, mul_zero]
    · simp [Matrix.hadamard_apply, adjMatrix_apply, hadj]

/-- Vanishing transfer from real adjacency powers to arbitrary Hadamard-weighted powers: if
$((A_G)_{\mathbb{R}}^m)_{u v} = 0$, then $((H \odot A_G)^m)_{u v} = 0$ over any semiring $R$. -/
theorem hadamard_adjMatrix_pow_apply_eq_zero_of_adjMatrix_pow_eq_zero {R : Type*} [Semiring R]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : Matrix V V R) {m : ℕ} {u v : V} (h : (G.adjMatrix ℝ ^ m) u v = 0) :
    ((Matrix.hadamard H (G.adjMatrix R)) ^ m) u v = 0 := by
  rw [G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) m u v, card_set_walk_length_eq,
    Nat.cast_eq_zero, Finset.card_eq_zero] at h
  exact hadamard_adjMatrix_pow_apply_eq_zero_of_finsetWalkLength_eq_empty H h

/-- Degree-bounded polynomial vanishing for adjacency matrices: if $\deg p \le k <
\mathrm{edist}_G(u, v)$, then $p(A_G)_{u v} = 0$. -/
theorem aeval_adjMatrix_apply_eq_zero_of_lt_edist {R : Type*} [CommSemiring R]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : R[X]} {k : ℕ} {u v : V} (hp : p.natDegree ≤ k) (h : (k : ℕ∞) < G.edist u v) :
    (Polynomial.aeval (G.adjMatrix R) p) u v = 0 := by
  rw [aeval_matrix_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hp
  have hlt : (i : ℕ∞) < G.edist u v := lt_of_le_of_lt (Nat.cast_le.mpr hik) h
  rw [adjMatrix_pow_apply_eq_zero_of_lt_edist hlt, mul_zero]

/-- Degree-bounded polynomial vanishing for Hadamard-weighted adjacency matrices: for any
$R$-algebra $\mathbb{k}$, $p \in R[X]$ with $\deg p \le k < \mathrm{edist}_G(u, v)$, and
$H \in M_V(\mathbb{k})$, we have $p(H \odot A_G)_{u v} = 0$. -/
theorem aeval_hadamard_adjMatrix_apply_eq_zero_of_lt_edist {R 𝕜 : Type*} [CommSemiring R]
    [Semiring 𝕜] [Algebra R 𝕜] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : Matrix V V 𝕜) {p : R[X]} {k : ℕ} {u v : V}
    (hp : p.natDegree ≤ k) (h : (k : ℕ∞) < G.edist u v) :
    (Polynomial.aeval (Matrix.hadamard H (G.adjMatrix 𝕜)) p) u v = 0 := by
  rw [aeval_matrix_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hp
  have hlt : (i : ℕ∞) < G.edist u v := lt_of_le_of_lt (Nat.cast_le.mpr hik) h
  rw [hadamard_adjMatrix_pow_apply_eq_zero_of_lt_edist H hlt, mul_zero]

/-- Nonnegative-coefficient polynomial vanishing transfer: if $p \in \mathbb{R}[X]$ has all
coefficients nonnegative and $p((A_G)_{\mathbb{R}})_{u v} = 0$, then $p(H \odot A_G)_{u v} = 0$
for every $\mathbb{R}$-algebra $\mathbb{k}$ and weight matrix $H \in M_V(\mathbb{k})$. -/
theorem aeval_hadamard_adjMatrix_apply_eq_zero_of_nonneg_coeff {𝕜 : Type*} [Semiring 𝕜]
    [Algebra ℝ 𝕜] [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : Matrix V V 𝕜) {p : ℝ[X]} (hp : ∀ i, 0 ≤ p.coeff i) {u v : V}
    (h : (Polynomial.aeval (G.adjMatrix ℝ) p) u v = 0) :
    (Polynomial.aeval (Matrix.hadamard H (G.adjMatrix 𝕜)) p) u v = 0 := by
  rw [aeval_matrix_apply] at h ⊢
  have hnonneg : ∀ i ∈ Finset.range (p.natDegree + 1),
      0 ≤ algebraMap ℝ ℝ (p.coeff i) * (G.adjMatrix ℝ ^ i) u v := fun i _ ↦ by
    rw [Algebra.algebraMap_self, RingHom.id_apply,
      G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) i u v]
    exact mul_nonneg (hp i) (Nat.cast_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hzi := hterm i hi
  rw [Algebra.algebraMap_self, RingHom.id_apply, mul_eq_zero] at hzi
  rcases hzi with hc | hpow
  · rw [hc, map_zero, zero_mul]
  · rw [hadamard_adjMatrix_pow_apply_eq_zero_of_adjMatrix_pow_eq_zero H hpow, mul_zero]

/-- Evaluating the monomial $X^m$ at `G.adjMatrix R` gives the cardinality of length-$m$ walks
between $u$ and $v$. -/
theorem aeval_adjMatrix_X_pow_apply {R : Type*} [CommSemiring R]
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (u v : V) :
    (Polynomial.aeval (G.adjMatrix R) (Polynomial.X ^ m : R[X])) u v =
      ((G.finsetWalkLength m u v).card : R) := by
  rw [map_pow, Polynomial.aeval_X, G.adjMatrix_pow_apply_eq_card_walk (α := R) m u v,
    card_set_walk_length_eq]

/-- Closed-walk diagonal interpretation: the $(u, u)$-entry of $X^m(A_G)$ equals the number of
closed walks of length $m$ based at $u$ (`SimpleGraph.finsetWalkLength`). -/
theorem aeval_adjMatrix_X_pow_diag {R : Type*} [CommSemiring R]
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (u : V) :
    (Polynomial.aeval (G.adjMatrix R) (Polynomial.X ^ m : R[X])) u u =
      ((G.finsetWalkLength m u u).card : R) :=
  G.aeval_adjMatrix_X_pow_apply m u u

/-- Closed-walk diagonal interpretation in terms of
`Fintype.card {w : G.Walk u u // w.length = m}`. -/
theorem aeval_adjMatrix_X_pow_diag_eq_card_walk {R : Type*} [CommSemiring R]
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (u : V) :
    (Polynomial.aeval (G.adjMatrix R) (Polynomial.X ^ m : R[X])) u u =
      (Fintype.card {w : G.Walk u u // w.length = m} : R) := by
  rw [G.aeval_adjMatrix_X_pow_diag m u, ← card_set_walk_length_eq]
  rfl

end WalkVanishing

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- In $P_4$, the endpoint pair $\{0, 3\}$ is $2$-independent
($\mathrm{edist}_{P_4}(0, 3) = 3 > 2$). -/
theorem isDistIndepSet_two_pathGraph_four_endpoints :
    (pathGraph 4).IsDistIndepSet 2 ({(0 : Fin 4), 3} : Set (Fin 4)) := by
  rw [isDistIndepSet_iff]
  intro u hu v hv hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact False.elim (hne rfl)
  · rw [edist_pathGraph]; norm_num
  · rw [edist_pathGraph]; norm_num
  · exact False.elim (hne rfl)

/-- In $P_4$, the pair $\{0, 2\}$ is not $2$-independent ($\mathrm{edist}_{P_4}(0, 2) = 2$). -/
theorem not_isDistIndepSet_two_pathGraph_four_zero_two :
    ¬ (pathGraph 4).IsDistIndepSet 2 ({(0 : Fin 4), 2} : Set (Fin 4)) := by
  intro h
  have hlt := isDistIndepSet_iff.mp h (Set.mem_insert (0 : Fin 4) _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton (2 : Fin 4))) (by decide)
  simp [edist_pathGraph] at hlt

/-- Exact $1$-independence number of $P_4$: $\alpha_1(P_4) = 2$. -/
theorem distIndepNum_pathGraph_four_one : (pathGraph 4).distIndepNum 1 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [distIndepNum_le_iff]
    intro s hs
    have h01 : ¬ ((0 : Fin 4) ∈ s ∧ (1 : Fin 4) ∈ s) := by
      rintro ⟨h0, h1⟩
      have hlt := isDistIndepSet_iff.mp hs (Finset.mem_coe.mpr h0) (Finset.mem_coe.mpr h1)
        (by decide)
      simp [edist_pathGraph] at hlt
    have h23 : ¬ ((2 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s) := by
      rintro ⟨h2, h3⟩
      have hlt := isDistIndepSet_iff.mp hs (Finset.mem_coe.mpr h2) (Finset.mem_coe.mpr h3)
        (by decide)
      simp [edist_pathGraph] at hlt
    have hdisj : Disjoint (s ∩ {0, 1}) (s ∩ {2, 3}) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
      omega
    have hcard : s.card = (s ∩ {0, 1}).card + (s ∩ {2, 3}).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      fin_cases x <;> simp
    have hc1 : (s ∩ {0, 1}).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro a b ha hb
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
      · rfl
      · exact False.elim (h01 ⟨ha.1, hb.1⟩)
      · exact False.elim (h01 ⟨hb.1, ha.1⟩)
      · rfl
    have hc2 : (s ∩ {2, 3}).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro a b ha hb
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
      · rfl
      · exact False.elim (h23 ⟨ha.1, hb.1⟩)
      · exact False.elim (h23 ⟨hb.1, ha.1⟩)
      · rfl
    omega
  · have hpair : (pathGraph 4).IsDistIndepSet 1
        (({(0 : Fin 4), 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [isDistIndepSet_iff]
      intro u hu v hv hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact False.elim (hne rfl)
      · simp [edist_pathGraph]
      · simp [edist_pathGraph]
      · exact False.elim (hne rfl)
    simpa using hpair.card_le_distIndepNum

/-- Exact $2$-independence number of $P_4$: $\alpha_2(P_4) = 2$. -/
theorem distIndepNum_pathGraph_four_two : (pathGraph 4).distIndepNum 2 = 2 := by
  refine le_antisymm
    (((pathGraph 4).distIndepNum_anti (by decide : 1 ≤ 2)).trans_eq distIndepNum_pathGraph_four_one)
    ?_
  have hpair : (pathGraph 4).IsDistIndepSet 2
      (({(0 : Fin 4), 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    simpa using isDistIndepSet_two_pathGraph_four_endpoints
  simpa using hpair.card_le_distIndepNum

/-- Exact $3$-independence number of $P_4$: $\alpha_3(P_4) = 1$. -/
theorem distIndepNum_pathGraph_four_three : (pathGraph 4).distIndepNum 3 = 1 := by
  have htop : (pathGraph 4).graphPower 3 = ⊤ := by
    ext u v
    simp only [graphPower_adj, edist_pathGraph, top_adj, and_iff_left_iff_imp]
    intro _
    exact_mod_cast (show (v : ℕ) - u + (u - v) ≤ 3 by omega)
  rw [distIndepNum_def, htop, ← distIndepNum_one, distIndepNum_top le_rfl]

/-- On $K_2 = \top : \mathrm{SimpleGraph}\;(\mathrm{Fin}\;2)$, $\alpha_0(K_2) = 2$. -/
theorem distIndepNum_top_fin_two_zero : (⊤ : SimpleGraph (Fin 2)).distIndepNum 0 = 2 := by
  simp

/-- On $K_2 = \top : \mathrm{SimpleGraph}\;(\mathrm{Fin}\;2)$, $\alpha_1(K_2) = 1$. -/
theorem distIndepNum_top_fin_two_one : (⊤ : SimpleGraph (Fin 2)).distIndepNum 1 = 1 :=
  distIndepNum_top le_rfl

end Witnesses

end SimpleGraph
