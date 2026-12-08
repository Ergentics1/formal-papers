module

public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.Domination.PerfectCode
public import PaperLib.Combinatorics.SimpleGraph.DistanceDomination
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Data.ENat.Lattice

import Mathlib.Tactic.FinCases

/-!
# Distance Packing Domination, Perfect Codes, and Strong Products

Reusable graph theory for $d$-distance dominating sets, $p$-packings, $d$-distance $p$-packing
dominating sets, and the $d$-distance $p$-packing domination number
$\gamma_d^p(G) \in \mathbb{N} \cup \{\infty\}$ on canonical Mathlib `SimpleGraph` carriers:

- **Distance domination and packings**: `SimpleGraph.IsPacking`,
  `SimpleGraph.IsDistPackingDomSet`, and `SimpleGraph.packingDomNum`, with `@[simp, grind =]`
  characterizations, monotonicity/antitonicity laws, isomorphism invariance, bridges to
  `SimpleGraph.distDomNum` (`p = 0`), independence (`p = 1`), closed-neighborhood `2`-packings
  (`p = 2`), and finite attainment when $\gamma_d^p(G) < \infty$.
- **General bounds and radius thresholds**: parameter monotonicity $\gamma_d^p(G) \le
  \gamma_{d'}^{p'}(G)$ for $d' \le d$ and $p \le p'$, radius thresholds ($\rad(G) \le d \implies
  \gamma_d^p(G) = 1$, connected $\rad(G) > d$ with $p \ge 2d + 1 \implies \gamma_d^p(G) = \infty$,
  and finite $p \le d \implies \gamma_d^p(G) < \infty$), and submultiplicativity across binary
  and indexed strong products $\gamma_d^p(G \boxtimes H) \le \gamma_d^p(G)\gamma_d^p(H)$.
- **Exact evaluations on paths and cycles**: $\gamma_d^p(P_n) = \lceil n / (2d + 1) \rceil$ for
  $p \le 2d$ and the exact piecewise characterization of $\gamma_d^p(C_n)$.
- **Perfect $r$-codes, $(d, p)$-close vertices, and the infinite strong-product conjecture**:
  `SimpleGraph.StrongProdPackingDomInfiniteConjecture`, `SimpleGraph.IsDistPerfectCode`,
  characterization $\gamma_r^{2r}(G) < \infty \iff \exists X,\, \mathrm{IsDistPerfectCode}_r(G, X)$,
  the Abay-Asmerom–Hammack–Taylor product theorem for perfect $r$-codes,
  `SimpleGraph.IsCloseVertex`, and the $(d, p)$-close vertex theorem
  $\gamma_d^p(G) = \infty \implies \gamma_d^p(G \boxtimes H) = \infty$.

## Main declarations

- `SimpleGraph.isDistDominatingSet_iff_forall_notMem`,
  `SimpleGraph.isDistDominatingSet_iff_biUnion_metricBall`.
- `SimpleGraph.IsPacking`, `SimpleGraph.isPacking_def`, `SimpleGraph.isPacking_iff`,
  `SimpleGraph.isPacking_iff_isDistIndepSet`, `SimpleGraph.isPacking_one_iff`,
  `SimpleGraph.isPacking_two_iff_isTwoPacking`, `SimpleGraph.Iso.isPacking_image_iff`.
- `SimpleGraph.IsDistPackingDomSet`, `SimpleGraph.isDistPackingDomSet_def`,
  `SimpleGraph.isDistPackingDomSet_iff`, `SimpleGraph.packingDomNum`,
  `SimpleGraph.packingDomNum_def`, `SimpleGraph.packingDomNum_le_encard`,
  `SimpleGraph.packingDomNum_le_card`, `SimpleGraph.exists_isDistPackingDomSet_finset_card_eq`,
  `SimpleGraph.packingDomNum_eq_top_iff`, `SimpleGraph.Iso.packingDomNum_eq`,
  `SimpleGraph.packingDomNum_zero_eq_distDomNum`.
- `SimpleGraph.packingDomNum_anti_mono`, `SimpleGraph.packingDomNum_eq_one_of_radius_le`,
  `SimpleGraph.packingDomNum_eq_top_of_radius_gt`, `SimpleGraph.packingDomNum_lt_top_of_le`,
  `SimpleGraph.packingDomNum_strongProd_le`, `SimpleGraph.packingDomNum_piStrongProd_le`.
- `SimpleGraph.packingDomNum_pathGraph`, `SimpleGraph.packingDomNum_cycleGraph`,
  `SimpleGraph.packingDomNum_cycleGraph_of_le`,
  `SimpleGraph.packingDomNum_cycleGraph_of_two_mul_add_one_le`.
- `SimpleGraph.StrongProdPackingDomInfiniteConjecture`,
  `SimpleGraph.strongProdPackingDomInfiniteConjecture_def`,
  `SimpleGraph.strongProdPackingDomInfiniteConjecture_iff`,
  `SimpleGraph.StrongProdPackingDomInfiniteConjecture.packingDomNum_strongProd_eq_top`,
  `SimpleGraph.IsDistPerfectCode`, `SimpleGraph.isDistPerfectCode_iff_isDistPackingDomSet`,
  `SimpleGraph.exists_isDistPerfectCode_strongProd_iff`,
  `SimpleGraph.packingDomNum_strongProd_two_mul_eq_top`, `SimpleGraph.IsCloseVertex`,
  `SimpleGraph.packingDomNum_strongProd_eq_top_of_isCloseVertex`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph (piStrongProd edist_strongProd)

/-! ### 1. Distance Dominating Sets and Distance Packings -/

section BasicPredicates

variable {V W : Type*}

/-- Exterior-vertex characterization of `SimpleGraph.IsDistDominatingSet`: it suffices that every
vertex outside `S` has a vertex in `S` at extended distance at most `d`. -/
theorem isDistDominatingSet_iff_forall_notMem (G : SimpleGraph V) (d : ℕ) (S : Set V) :
    G.IsDistDominatingSet d S ↔ ∀ u ∉ S, ∃ x ∈ S, G.edist u x ≤ d := by
  refine ⟨fun h u _ ↦ h u, fun h u ↦ ?_⟩
  by_cases hu : u ∈ S
  · exact ⟨u, hu, by simp⟩
  · exact h u hu

/-- Closed-ball union characterization of `SimpleGraph.IsDistDominatingSet`. -/
theorem isDistDominatingSet_iff_biUnion_metricBall (G : SimpleGraph V) (d : ℕ) (S : Set V) :
    G.IsDistDominatingSet d S ↔ (⋃ x ∈ S, G.metricBall x d) = Set.univ := by
  simp only [isDistDominatingSet_iff, Set.eq_univ_iff_forall, Set.mem_iUnion, mem_metricBall_iff,
    exists_prop, edist_comm]

/-- A vertex subset `S` of `G` is a **`p`-packing** if any two distinct vertices in `S` have
extended shortest-path distance at least `p + 1` in `G`. -/
def IsPacking (G : SimpleGraph V) (p : ℕ) (S : Set V) : Prop :=
  S.Pairwise fun u v ↦ ((p + 1 : ℕ) : ℕ∞) ≤ G.edist u v

/-- Definitional expansion of `SimpleGraph.IsPacking`. -/
lemma isPacking_def (G : SimpleGraph V) (p : ℕ) (S : Set V) :
    G.IsPacking p S = S.Pairwise fun u v ↦ ((p + 1 : ℕ) : ℕ∞) ≤ G.edist u v := rfl

/-- Pairwise extended-distance characterization of `SimpleGraph.IsPacking`. -/
@[simp, grind =]
lemma isPacking_iff (G : SimpleGraph V) (p : ℕ) (S : Set V) :
    G.IsPacking p S ↔ S.Pairwise fun u v ↦ ((p + 1 : ℕ) : ℕ∞) ≤ G.edist u v := Iff.rfl

/-- `p`-packings coincide with `p`-distance independent sets `SimpleGraph.IsDistIndepSet`. -/
theorem isPacking_iff_isDistIndepSet (G : SimpleGraph V) (p : ℕ) (S : Set V) :
    G.IsPacking p S ↔ G.IsDistIndepSet p S := by
  rw [isPacking_iff, isDistIndepSet_iff]
  refine forall₅_congr fun u _ v _ _ ↦ ?_
  dsimp only
  rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top p)]

/-- `1`-packings coincide with independent sets `SimpleGraph.IsIndepSet`. -/
theorem isPacking_one_iff (G : SimpleGraph V) (S : Set V) :
    G.IsPacking 1 S ↔ G.IsIndepSet S := by
  rw [isPacking_iff_isDistIndepSet, isDistIndepSet_one_iff]

/-- `2`-packings coincide with closed-neighborhood `2`-packings `SimpleGraph.IsTwoPacking`. -/
theorem isPacking_two_iff_isTwoPacking (G : SimpleGraph V) (S : Set V) :
    G.IsPacking 2 S ↔ G.IsTwoPacking S := by
  rw [isPacking_iff, isTwoPacking_iff_three_le_edist]
  rfl

/-- Every vertex subset is a `0`-packing in every simple graph `G`. -/
lemma isPacking_zero (G : SimpleGraph V) (S : Set V) : G.IsPacking 0 S := by
  rw [isPacking_iff_isDistIndepSet]
  exact isDistIndepSet_zero G S

@[simp 1100]
lemma isPacking_empty (G : SimpleGraph V) (p : ℕ) : G.IsPacking p ∅ := by simp

@[simp 1100]
lemma isPacking_singleton (G : SimpleGraph V) (p : ℕ) (v : V) : G.IsPacking p {v} := by simp

/-- Subsets of `p`-packings are `p`-packings. -/
lemma IsPacking.subset {G : SimpleGraph V} {p : ℕ} {S T : Set V} (hTS : T ⊆ S)
    (hS : G.IsPacking p S) : G.IsPacking p T := hS.mono hTS

/-- `p`-packings are antitone in `p`. -/
lemma IsPacking.anti {G : SimpleGraph V} {p₁ p₂ : ℕ} {S : Set V} (hp : p₁ ≤ p₂)
    (hS : G.IsPacking p₂ S) : G.IsPacking p₁ S := by
  rw [isPacking_iff_isDistIndepSet] at hS ⊢
  exact hS.anti hp

/-- `p`-packings are antitone under spanning subgraph inclusions. -/
lemma IsPacking.anti_graph {G H : SimpleGraph V} {p : ℕ} {S : Set V} (hGH : G ≤ H)
    (hS : H.IsPacking p S) : G.IsPacking p S := by
  rw [isPacking_iff_isDistIndepSet] at hS ⊢
  exact hS.anti_graph hGH

/-- Graph isomorphisms preserve and reflect `p`-packings. -/
theorem Iso.isPacking_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (p : ℕ) (S : Set V) : H.IsPacking p (e '' S) ↔ G.IsPacking p S := by
  simp only [isPacking_iff]
  refine ⟨fun h u hu v hv hne ↦ ?_, ?_⟩
  · have hd := h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ fun heq ↦ hne (e.injective heq)
    simpa [e.edist_eq] using hd
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have hd := h hu hv fun heq ↦ hne (congrArg e heq)
    simpa [e.edist_eq] using hd

end BasicPredicates

/-! ### 2. Distance Packing Dominating Sets and `packingDomNum` -/

section PackingDomNum

variable {V W : Type*}

/-- A vertex subset `S` of `G` is a **`d`-distance `p`-packing dominating set** if it is both a
`d`-distance dominating set and a `p`-packing in `G`. -/
def IsDistPackingDomSet (G : SimpleGraph V) (d p : ℕ) (S : Set V) : Prop :=
  G.IsDistDominatingSet d S ∧ G.IsPacking p S

/-- Definitional expansion of `SimpleGraph.IsDistPackingDomSet`. -/
lemma isDistPackingDomSet_def (G : SimpleGraph V) (d p : ℕ) (S : Set V) :
    G.IsDistPackingDomSet d p S = (G.IsDistDominatingSet d S ∧ G.IsPacking p S) := rfl

/-- Characterization of `SimpleGraph.IsDistPackingDomSet`. -/
@[simp, grind =]
lemma isDistPackingDomSet_iff (G : SimpleGraph V) (d p : ℕ) (S : Set V) :
    G.IsDistPackingDomSet d p S ↔ G.IsDistDominatingSet d S ∧ G.IsPacking p S := Iff.rfl

lemma IsDistPackingDomSet.isDistDominatingSet {G : SimpleGraph V} {d p : ℕ} {S : Set V}
    (h : G.IsDistPackingDomSet d p S) : G.IsDistDominatingSet d S := h.1

lemma IsDistPackingDomSet.isPacking {G : SimpleGraph V} {d p : ℕ} {S : Set V}
    (h : G.IsDistPackingDomSet d p S) : G.IsPacking p S := h.2

/-- Monotonicity of `IsDistPackingDomSet`: increasing `d` and decreasing `p` preserves validity. -/
lemma IsDistPackingDomSet.mono {G : SimpleGraph V} {d' d p p' : ℕ} {S : Set V}
    (hd : d' ≤ d) (hp : p ≤ p') (h : G.IsDistPackingDomSet d' p' S) :
    G.IsDistPackingDomSet d p S :=
  ⟨h.1.mono_dist hd, h.2.anti hp⟩

/-- Graph isomorphisms preserve and reflect `d`-distance `p`-packing dominating sets. -/
theorem Iso.isDistPackingDomSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (d p : ℕ) (S : Set V) :
    H.IsDistPackingDomSet d p (e '' S) ↔ G.IsDistPackingDomSet d p S := by
  rw [isDistPackingDomSet_iff, isDistPackingDomSet_iff,
    e.isDistDominatingSet_image_iff, e.isPacking_image_iff]

/-- The **`d`-distance `p`-packing domination number** $\gamma_d^p(G) \in \mathbb{N} \cup
\{\infty\}$: the minimum extended cardinality of a `d`-distance `p`-packing dominating set of `G`
(and `⊤` when no such set exists). -/
noncomputable def packingDomNum (G : SimpleGraph V) (d p : ℕ) : ℕ∞ :=
  ⨅ (S : Set V) (_ : G.IsDistPackingDomSet d p S), S.encard

/-- Definitional expansion of `SimpleGraph.packingDomNum`. -/
lemma packingDomNum_def (G : SimpleGraph V) (d p : ℕ) :
    G.packingDomNum d p = ⨅ (S : Set V) (_ : G.IsDistPackingDomSet d p S), S.encard := rfl

/-- Any `d`-distance `p`-packing dominating set bounds `G.packingDomNum d p` from above. -/
lemma packingDomNum_le_encard {G : SimpleGraph V} {d p : ℕ} {S : Set V}
    (hS : G.IsDistPackingDomSet d p S) : G.packingDomNum d p ≤ S.encard :=
  iInf₂_le S hS

/-- Any finite `d`-distance `p`-packing dominating set bounds `G.packingDomNum d p` from above. -/
lemma packingDomNum_le_card {G : SimpleGraph V} {d p : ℕ} (S : Finset V)
    (hS : G.IsDistPackingDomSet d p (S : Set V)) : G.packingDomNum d p ≤ S.card := by
  simpa using packingDomNum_le_encard hS

/-- Lower bound criterion for `G.packingDomNum d p`. -/
lemma le_packingDomNum {G : SimpleGraph V} {d p : ℕ} {c : ℕ∞}
    (hc : ∀ S : Set V, G.IsDistPackingDomSet d p S → c ≤ S.encard) :
    c ≤ G.packingDomNum d p :=
  le_iInf₂ hc

/-- Lower bound criterion for `G.packingDomNum d p` via finite sets. -/
lemma le_packingDomNum_of_finset {G : SimpleGraph V} {d p : ℕ} {c : ℕ∞}
    (hc : ∀ S : Finset V, G.IsDistPackingDomSet d p (S : Set V) → c ≤ S.card) :
    c ≤ G.packingDomNum d p := by
  refine le_packingDomNum fun S hS ↦ ?_
  by_cases hfin : S.Finite
  · have hcard := hc hfin.toFinset (by rwa [hfin.coe_toFinset])
    rwa [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top

/-- Whenever `G.packingDomNum d p < ⊤`, there exists a `d`-distance `p`-packing dominating set
attaining `G.packingDomNum d p`. -/
theorem exists_isDistPackingDomSet_encard_eq {G : SimpleGraph V} {d p : ℕ}
    (h : G.packingDomNum d p < ⊤) :
    ∃ S : Set V, G.IsDistPackingDomSet d p S ∧ S.encard = G.packingDomNum d p := by
  set n : ℕ := (G.packingDomNum d p).toNat
  have hn : (n : ℕ∞) = G.packingDomNum d p := ENat.natCast_toNat h.ne
  have hex : ∃ S : Set V, G.IsDistPackingDomSet d p S ∧ S.encard ≤ n := by
    by_contra hno
    push Not at hno
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ G.packingDomNum d p := by
      refine le_packingDomNum fun S hS ↦ ?_
      have h1 : (n : ℕ∞) + 1 ≤ S.encard :=
        (ENat.add_one_le_iff (ENat.natCast_ne_top n)).mpr (hno S hS)
      exact_mod_cast h1
    rw [← hn] at hle
    have hnat : n + 1 ≤ n := Nat.cast_le.mp hle
    omega
  obtain ⟨S, hS, hSle⟩ := hex
  exact ⟨S, hS, le_antisymm (hn ▸ hSle) (packingDomNum_le_encard hS)⟩

/-- Whenever `G.packingDomNum d p < ⊤`, there exists a finite `d`-distance `p`-packing dominating
set `S : Finset V` attaining `G.packingDomNum d p`. -/
theorem exists_isDistPackingDomSet_finset_card_eq {G : SimpleGraph V} {d p : ℕ}
    (h : G.packingDomNum d p < ⊤) :
    ∃ S : Finset V, G.IsDistPackingDomSet d p (S : Set V) ∧
      (S.card : ℕ∞) = G.packingDomNum d p := by
  obtain ⟨S, hS, heq⟩ := exists_isDistPackingDomSet_encard_eq h
  have hfin : S.Finite := Set.encard_lt_top_iff.mp (heq ▸ h)
  refine ⟨hfin.toFinset, by rwa [hfin.coe_toFinset], ?_⟩
  rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
  exact heq

/-- `G.packingDomNum d p < ⊤` if and only if `G` admits a finite `d`-distance `p`-packing
dominating set. -/
theorem packingDomNum_lt_top_iff (G : SimpleGraph V) (d p : ℕ) :
    G.packingDomNum d p < ⊤ ↔ ∃ S : Finset V, G.IsDistPackingDomSet d p (S : Set V) := by
  refine ⟨fun h ↦ let ⟨S, hS, _⟩ := exists_isDistPackingDomSet_finset_card_eq h; ⟨S, hS⟩, ?_⟩
  rintro ⟨S, hS⟩
  exact (packingDomNum_le_card S hS).trans_lt (ENat.natCast_lt_top S.card)

/-- `G.packingDomNum d p = ⊤` if and only if `G` admits no finite `d`-distance `p`-packing
dominating set. -/
theorem packingDomNum_eq_top_iff_finset (G : SimpleGraph V) (d p : ℕ) :
    G.packingDomNum d p = ⊤ ↔ ∀ S : Finset V, ¬ G.IsDistPackingDomSet d p (S : Set V) := by
  rw [← lt_top_iff_ne_top.not_left, packingDomNum_lt_top_iff, not_exists]

/-- On a finite graph `G`, `G.packingDomNum d p = ⊤` if and only if `G` admits no `d`-distance
`p`-packing dominating set. -/
theorem packingDomNum_eq_top_iff [Finite V] (G : SimpleGraph V) (d p : ℕ) :
    G.packingDomNum d p = ⊤ ↔ ∀ S : Set V, ¬ G.IsDistPackingDomSet d p S := by
  rw [packingDomNum_eq_top_iff_finset]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ h S hS⟩
  have hfin := S.toFinite
  exact h hfin.toFinset (by rwa [hfin.coe_toFinset])

@[simp]
lemma packingDomNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (d p : ℕ) :
    G.packingDomNum d p = 0 := by
  refine le_antisymm ?_ bot_le
  have h0 : G.IsDistPackingDomSet d p ((∅ : Finset V) : Set V) := by simp [*]
  simpa using packingDomNum_le_card (G := G) (d := d) (p := p) ∅ h0

/-- Every nonempty graph has `1 ≤ G.packingDomNum d p`. -/
lemma one_le_packingDomNum_of_nonempty [Nonempty V] (G : SimpleGraph V) (d p : ℕ) :
    1 ≤ G.packingDomNum d p := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine le_packingDomNum fun S hS ↦ ?_
  obtain ⟨x, hx, _⟩ := hS.1 v
  exact Set.one_le_encard_iff_nonempty.mpr ⟨x, hx⟩

/-- Graph isomorphisms preserve `packingDomNum`. -/
theorem Iso.packingDomNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d p : ℕ) :
    G.packingDomNum d p = H.packingDomNum d p := by
  refine le_antisymm ?_ ?_
  · refine le_packingDomNum fun T hT ↦ ?_
    have hpre : G.IsDistPackingDomSet d p (e.symm '' T) :=
      (e.symm.isDistPackingDomSet_image_iff d p T).mpr hT
    calc (G.packingDomNum d p)
        ≤ (e.symm '' T).encard := packingDomNum_le_encard hpre
      _ = T.encard := e.symm.injective.encard_image T
  · refine le_packingDomNum fun S hS ↦ ?_
    have himg : H.IsDistPackingDomSet d p (e '' S) :=
      (e.isDistPackingDomSet_image_iff d p S).mpr hS
    calc (H.packingDomNum d p)
        ≤ (e '' S).encard := packingDomNum_le_encard himg
      _ = S.encard := e.injective.encard_image S

/-- For any finite simple graph `G`, `G.packingDomNum d 0` coincides with the `d`-distance
domination number `(G.distDomNum d : ℕ∞)`. -/
@[simp]
theorem packingDomNum_zero_eq_distDomNum [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    G.packingDomNum d 0 = (G.distDomNum d : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := G.exists_isDistDominatingSet_card_eq_distDomNum d
    rw [← hcard]
    exact packingDomNum_le_card S ⟨hS, isPacking_zero G (S : Set V)⟩
  · refine le_packingDomNum_of_finset fun S hS ↦ Nat.cast_le.mpr ?_
    exact G.distDomNum_le_of_isDistDominatingSet hS.1

end PackingDomNum

/-! ### 3. General Bounds, Radius Thresholds, and Strong-Product Upper Bound -/

section GeneralBounds

variable {V W : Type*}

private lemma exists_mid_edist_of_walk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ), k ≤ p.length →
      ∃ w : V, G.edist u w ≤ k ∧ G.edist w v ≤ p.length - k
  | u, _, .nil, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    exact ⟨u, by simp, by simp⟩
  | a, c, .cons hadj q, 0, _ => ⟨a, by simp, (Walk.cons hadj q).edist_le⟩
  | a, c, .cons (v := b) hadj q, k' + 1, hk => by
    obtain ⟨w, hw1, hw2⟩ := exists_mid_edist_of_walk q k' (by simpa using hk)
    refine ⟨w, ?_, ?_⟩
    · calc G.edist a w ≤ G.edist a b + G.edist b w := G.edist_triangle
        _ ≤ 1 + k' := add_le_add (edist_eq_one_iff_adj.mpr hadj).le hw1
        _ = ((k' + 1 : ℕ) : ℕ∞) := by push_cast; ring
    · rw [Walk.length_cons, ← ENat.natCast_sub, Nat.add_sub_add_right]
      exact hw2

/-- Parameter monotonicity: if `d' ≤ d` and `p ≤ p'`, then
`G.packingDomNum d p ≤ G.packingDomNum d' p'`. -/
theorem packingDomNum_anti_mono (G : SimpleGraph V) {d' d p p' : ℕ}
    (hd : d' ≤ d) (hp : p ≤ p') :
    G.packingDomNum d p ≤ G.packingDomNum d' p' :=
  le_packingDomNum fun _ hS ↦ packingDomNum_le_encard (hS.mono hd hp)

/-- If `G.radius ≤ d`, then `G.packingDomNum d p = 1` for every `p : ℕ`. -/
theorem packingDomNum_eq_one_of_radius_le (G : SimpleGraph V) {d : ℕ} (p : ℕ)
    (hr : G.radius ≤ d) : G.packingDomNum d p = 1 := by
  have hne : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    rw [radius_eq_top_of_isEmpty, top_le_iff] at hr
    exact ENat.natCast_ne_top d hr
  obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
  have hdom : G.IsDistDominatingSet d {u} := fun v ↦ ⟨u, Set.mem_singleton u, by
    calc G.edist v u = G.edist u v := edist_comm
      _ ≤ G.eccent u := G.edist_le_eccent
      _ = G.radius := hu
      _ ≤ d := hr⟩
  exact le_antisymm
    (by simpa using packingDomNum_le_encard ⟨hdom, isPacking_singleton G p u⟩)
    (one_le_packingDomNum_of_nonempty G d p)

/-- If `G` is connected with `d < G.radius` and `2 * d + 1 ≤ p`, then
`G.packingDomNum d p = ⊤`. -/
theorem packingDomNum_eq_top_of_radius_gt {G : SimpleGraph V} (hG : G.Connected) {d p : ℕ}
    (hr : (d : ℕ∞) < G.radius) (hp : 2 * d + 1 ≤ p) : G.packingDomNum d p = ⊤ := by
  have := hG.nonempty
  rw [packingDomNum_eq_top_iff_finset]
  intro S ⟨hdom, hpack⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨x, hx, _⟩ := hdom v₀
  have hxrad : (d : ℕ∞) < G.eccent x := lt_of_lt_of_le hr G.radius_le_eccent
  obtain ⟨y, hy⟩ := lt_iSup_iff.mp hxrad
  obtain ⟨q, hq⟩ := (hG x y).exists_walk_length_eq_edist
  have hlen : d + 1 ≤ q.length := by
    have h1 : (d : ℕ∞) + 1 ≤ (q.length : ℕ∞) := by
      rw [hq]
      exact (ENat.add_one_le_iff (ENat.natCast_ne_top d)).mpr hy
    exact_mod_cast h1
  obtain ⟨w, hxw, _⟩ := exists_mid_edist_of_walk q (d + 1) hlen
  obtain ⟨z, hz, hwz⟩ := hdom w
  have hxz_ne : x ≠ z := by
    rintro rfl
    have hle1 : ((d + 1 : ℕ) : ℕ∞) ≤ G.edist x w := by
      calc ((d + 1 : ℕ) : ℕ∞) = (q.length : ℕ∞) - ((q.length - (d + 1) : ℕ) : ℕ∞) := by
            norm_cast; omega
        _ ≤ G.edist x y - G.edist w y := by
            rw [hq]
            exact tsub_le_tsub_left ‹G.edist w y ≤ ↑(q.length - (d + 1))› _
        _ ≤ G.edist x w := tsub_le_iff_right.mpr G.edist_triangle
    have hle2 : ((d + 1 : ℕ) : ℕ∞) ≤ d := hle1.trans (by rw [edist_comm]; exact hwz)
    have hnat : d + 1 ≤ d := Nat.cast_le.mp hle2
    omega
  have hp1 : ((p + 1 : ℕ) : ℕ∞) ≤ G.edist x z := hpack hx hz hxz_ne
  have htri : G.edist x z ≤ ((2 * d + 1 : ℕ) : ℕ∞) := by
    calc G.edist x z ≤ G.edist x w + G.edist w z := G.edist_triangle
      _ ≤ ((d + 1 : ℕ) : ℕ∞) + (d : ℕ∞) := add_le_add hxw hwz
      _ = ((2 * d + 1 : ℕ) : ℕ∞) := by push_cast; ring
  have hnat : p + 1 ≤ 2 * d + 1 := Nat.cast_le.mp (hp1.trans htri)
  omega

/-- On any finite graph `G`, if `p ≤ d`, then `G.packingDomNum d p < ⊤`. -/
theorem packingDomNum_lt_top_of_le [Finite V] (G : SimpleGraph V) {d p : ℕ} (hp : p ≤ d) :
    G.packingDomNum d p < ⊤ := by
  classical
  let _ := Fintype.ofFinite V
  let P : Finset (Finset V) := Finset.univ.powerset.filter fun S ↦ G.IsPacking d (S : Set V)
  have hPne : P.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨S, hSP, hSmax⟩ := Finset.exists_max_image P Finset.card hPne
  rw [Finset.mem_filter] at hSP
  have hSdom : G.IsDistDominatingSet d (S : Set V) := by
    intro u
    by_cases hu : u ∈ S
    · exact ⟨u, hu, by simp⟩
    · by_contra hno
      push Not at hno
      have hins : insert u S ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        rw [Finset.coe_insert, isPacking_iff, Set.pairwise_insert]
        refine ⟨hSP.2, fun v hv _ ↦ ?_⟩
        have h1 : (d : ℕ∞) + 1 ≤ G.edist u v :=
          (ENat.add_one_le_iff (ENat.natCast_ne_top d)).mpr (hno v hv)
        have h1' : ((d + 1 : ℕ) : ℕ∞) ≤ G.edist u v := by exact_mod_cast h1
        exact ⟨h1', by rw [edist_comm]; exact h1'⟩
      have hcard := hSmax (insert u S) hins
      rw [Finset.card_insert_of_notMem hu] at hcard
      omega
  exact (packingDomNum_le_card S ⟨hSdom, hSP.2.anti hp⟩).trans_lt (ENat.natCast_lt_top S.card)

/-- Cartesian products of `d`-distance dominating sets are `d`-distance dominating in `G ⊠ H`. -/
theorem isDistDominatingSet_strongProd {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    {S : Set V} {T : Set W} (hS : G.IsDistDominatingSet d S) (hT : H.IsDistDominatingSet d T) :
    (G ⊠ H).IsDistDominatingSet d (S ×ˢ T) := by
  rintro ⟨u, v⟩
  obtain ⟨x, hx, hdx⟩ := hS u
  obtain ⟨y, hy, hdy⟩ := hT v
  refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
  rw [edist_strongProd]
  exact max_le hdx hdy

/-- Cartesian products of `p`-packings are `p`-packings in `G ⊠ H`. -/
theorem isPacking_strongProd {G : SimpleGraph V} {H : SimpleGraph W} {p : ℕ}
    {S : Set V} {T : Set W} (hS : G.IsPacking p S) (hT : H.IsPacking p T) :
    (G ⊠ H).IsPacking p (S ×ˢ T) := by
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ hne
  rw [edist_strongProd]
  rcases ne_or_eq x₁ x₂ with hx | rfl
  · exact le_trans (hS hx₁ hx₂ hx) (le_max_left _ _)
  · have hy : y₁ ≠ y₂ := fun h ↦ hne (Prod.ext rfl h)
    exact le_trans (hT hy₁ hy₂ hy) (le_max_right _ _)

/-- Cartesian products of `d`-distance `p`-packing dominating sets are valid in `G ⊠ H`. -/
theorem isDistPackingDomSet_strongProd {G : SimpleGraph V} {H : SimpleGraph W} {d p : ℕ}
    {S : Set V} {T : Set W} (hS : G.IsDistPackingDomSet d p S)
    (hT : H.IsDistPackingDomSet d p T) :
    (G ⊠ H).IsDistPackingDomSet d p (S ×ˢ T) :=
  ⟨isDistDominatingSet_strongProd hS.1 hT.1, isPacking_strongProd hS.2 hT.2⟩

/-- General upper bound for binary strong products:
`(G ⊠ H).packingDomNum d p ≤ G.packingDomNum d p * H.packingDomNum d p`. -/
theorem packingDomNum_strongProd_le (G : SimpleGraph V) (H : SimpleGraph W) (d p : ℕ) :
    (G ⊠ H).packingDomNum d p ≤ G.packingDomNum d p * H.packingDomNum d p := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  rcases isEmpty_or_nonempty W with hW | hW
  · simp
  by_cases hG : G.packingDomNum d p = ⊤
  · rw [hG, ENat.top_mul]
    · exact le_top
    · have h1 := one_le_packingDomNum_of_nonempty H d p
      intro h0; rw [h0] at h1; exact absurd h1 (by decide)
  by_cases hH : H.packingDomNum d p = ⊤
  · rw [hH, ENat.mul_top]
    · exact le_top
    · have h1 := one_le_packingDomNum_of_nonempty G d p
      intro h0; rw [h0] at h1; exact absurd h1 (by decide)
  obtain ⟨S, hS, heqS⟩ := exists_isDistPackingDomSet_encard_eq (lt_top_iff_ne_top.mpr hG)
  obtain ⟨T, hT, heqT⟩ := exists_isDistPackingDomSet_encard_eq (lt_top_iff_ne_top.mpr hH)
  calc (G ⊠ H).packingDomNum d p
      ≤ (S ×ˢ T).encard := packingDomNum_le_encard (isDistPackingDomSet_strongProd hS hT)
    _ = S.encard * T.encard := Set.encard_prod
    _ = G.packingDomNum d p * H.packingDomNum d p := by rw [heqS, heqT]

/-- General upper bound for finite indexed strong products `SimpleGraph.piStrongProd`:
`(piStrongProd G).packingDomNum d p ≤ ∏ i : Fin n, (G i).packingDomNum d p`. -/
theorem packingDomNum_piStrongProd_le {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i, SimpleGraph (V i)) (d p : ℕ) :
    (piStrongProd G).packingDomNum d p ≤ ∏ i : Fin n, (G i).packingDomNum d p := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    let x₀ : ∀ i : Fin 0, V i := fun i ↦ Fin.elim0 i
    have hdom : (piStrongProd G).IsDistDominatingSet d {x₀} := fun u ↦
      ⟨x₀, Set.mem_singleton _, by rw [Subsingleton.elim u x₀]; simp⟩
    simpa using packingDomNum_le_encard ⟨hdom, isPacking_singleton (piStrongProd G) p x₀⟩
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    have hiso := PaperLib.SimpleGraph.Iso.piStrongProdFinSucc m G
    rw [hiso.packingDomNum_eq]
    calc (G 0 ⊠ piStrongProd (Fin.tail G)).packingDomNum d p
        ≤ (G 0).packingDomNum d p * (piStrongProd (Fin.tail G)).packingDomNum d p :=
          packingDomNum_strongProd_le _ _ d p
      _ ≤ (G 0).packingDomNum d p * ∏ i : Fin m, (G i.succ).packingDomNum d p :=
          mul_le_mul_right (ih (Fin.tail G)) _

end GeneralBounds

/-! ### 4. Exact Formulas on Paths and Cycles -/

section PathsAndCycles

private lemma card_closedBallFinset_cycleGraph_le (n d : ℕ) (x : Fin n) :
    ((cycleGraph n).closedBallFinset x d).card ≤ 2 * d + 1 := by
  have : NeZero n := x.neZero
  let S := (cycleGraph n).closedBallFinset x d
  let f : S → Fin (2 * d + 1) := fun ⟨y, hy⟩ ↦
    if h : (y - x).val ≤ d then ⟨(y - x).val, by omega⟩
    else ⟨d + (x - y).val, by
      rw [mem_closedBallFinset, edist_cycleGraph, cycleDist_def, Nat.cast_le] at hy
      have hmin := min_le_iff.mp hy
      omega⟩
  have hinj : Function.Injective f := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    rw [mem_closedBallFinset, edist_cycleGraph, cycleDist_def, Nat.cast_le] at hy₁ hy₂
    have _hmin₁ := min_le_iff.mp hy₁
    have _hmin₂ := min_le_iff.mp hy₂
    by_cases h₁ : (y₁ - x).val ≤ d <;> by_cases h₂ : (y₂ - x).val ≤ d
    · simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq
      have hsub : y₁ - x = y₂ - x := Fin.ext heq
      exact Subtype.ext (by simpa using congrArg (· + x) hsub)
    · have hne0 : (x - y₂).val ≠ 0 := fun h0 ↦ h₂ (by
        have : y₂ = x := (sub_eq_zero.mp (Fin.ext h0)).symm
        simp [this])
      simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq
      omega
    · have hne0 : (x - y₁).val ≠ 0 := fun h0 ↦ h₁ (by
        have : y₁ = x := (sub_eq_zero.mp (Fin.ext h0)).symm
        simp [this])
      simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq
      omega
    · simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq
      have hsub : x - y₁ = x - y₂ := Fin.ext (by omega)
      exact Subtype.ext (by
        have := congrArg (x - ·) hsub
        simpa using this)
  calc ((cycleGraph n).closedBallFinset x d).card
      = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin (2 * d + 1)) := Fintype.card_le_of_injective f hinj
    _ = 2 * d + 1 := Fintype.card_fin _

private lemma ceil_div_le_of_le_mul {m k S : ℕ} (hk : 0 < k) (h : m ≤ S * k) :
    (m + (k - 1)) / k ≤ S := by
  have hlt : m + (k - 1) < k * (S + 1) := by
    calc m + (k - 1) ≤ S * k + (k - 1) := Nat.add_le_add_right h _
      _ < S * k + k := by omega
      _ = k * (S + 1) := by ring
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

private lemma ceil_div_le_of_isDistDominatingSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hball : ∀ x : V, (G.closedBallFinset x d).card ≤ 2 * d + 1)
    {S : Finset V} (hS : G.IsDistDominatingSet d (S : Set V)) :
    (Fintype.card V + 2 * d) / (2 * d + 1) ≤ S.card := by
  classical
  have hcov : (Finset.univ : Finset V) ⊆ S.biUnion fun x ↦ G.closedBallFinset x d := by
    intro v _
    obtain ⟨x, hx, hdx⟩ := hS v
    exact Finset.mem_biUnion.mpr ⟨x, hx, mem_closedBallFinset.mpr (by rw [edist_comm]; exact hdx)⟩
  have hcard : Fintype.card V ≤ S.card * (2 * d + 1) := by
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ (S.biUnion fun x ↦ G.closedBallFinset x d).card := Finset.card_le_card hcov
      _ ≤ ∑ x ∈ S, (G.closedBallFinset x d).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, (2 * d + 1) := Finset.sum_le_sum fun x _ ↦ hball x
      _ = S.card * (2 * d + 1) := by simp
  exact ceil_div_le_of_le_mul (by omega) hcard

private def arcPartialSum (step : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, step j

private lemma arcPartialSum_succ (step : ℕ → ℕ) (m : ℕ) :
    arcPartialSum step (m + 1) = arcPartialSum step m + step m :=
  Finset.sum_range_succ step m

private lemma arcPartialSum_mono (step : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    arcPartialSum step a ≤ arcPartialSum step b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma arcPartialSum_sub_ge {step : ℕ → ℕ} {c : ℕ} (hstep : ∀ i, c ≤ step i)
    {a b : ℕ} (hab : a < b) : c ≤ arcPartialSum step b - arcPartialSum step a := by
  have h1 : arcPartialSum step a + c ≤ arcPartialSum step b := by
    calc arcPartialSum step a + c ≤ arcPartialSum step a + step a := Nat.add_le_add_left (hstep a) _
      _ = arcPartialSum step (a + 1) := (arcPartialSum_succ step a).symm
      _ ≤ arcPartialSum step b := arcPartialSum_mono step hab
  omega

private lemma natAbs_sub_le_of_le {a b d : ℕ} (h1 : a ≤ b + d) (h2 : b ≤ a + d) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ d := by
  omega

private lemma path_dom_last_aux {r₀ base r d y : ℕ}
    (hlo : r₀ + base ≤ y) (hhi : y ≤ base + r) (hr : r ≤ r₀ + d) :
    Int.natAbs ((y : ℤ) - ((r₀ + base : ℕ) : ℤ)) ≤ d := by
  omega

private lemma path_dom_le_aux {r₀ kmul d y : ℕ}
    (h1 : kmul ≤ y - r₀) (h2 : y - (r₀ + kmul) ≤ d) (hy0 : ¬ (y ≤ r₀)) :
    Int.natAbs ((y : ℤ) - ((r₀ + kmul : ℕ) : ℤ)) ≤ d := by
  omega

private lemma path_dom_mid_aux {r₀ k rem d y : ℕ}
    (hdiv : k * (2 * d + 1) + rem = y - r₀) (hrem : rem ≤ 2 * d)
    (hgt : ¬ (y - (r₀ + k * (2 * d + 1)) ≤ d)) (hy0 : ¬ (y ≤ r₀)) :
    Int.natAbs ((y : ℤ) - ((r₀ + (k + 1) * (2 * d + 1) : ℕ) : ℤ)) ≤ d := by
  have hmul : (k + 1) * (2 * d + 1) = k * (2 * d + 1) + (2 * d + 1) := by
    rw [Nat.add_mul, one_mul]
  rw [hmul]
  omega

private lemma path_pack_aux {r₀ a b d p : ℕ} (hp : p ≤ 2 * d) (hab : a ≠ b) :
    p + 1 ≤ Int.natAbs (((r₀ + a * (2 * d + 1) : ℕ) : ℤ) -
      ((r₀ + b * (2 * d + 1) : ℕ) : ℤ)) := by
  have hlt_case : ∀ x y : ℕ, x < y →
      p + 1 ≤ Int.natAbs (((r₀ + x * (2 * d + 1) : ℕ) : ℤ) -
        ((r₀ + y * (2 * d + 1) : ℕ) : ℤ)) := by
    intro x y hxy
    obtain ⟨c, rfl⟩ : ∃ c, y = x + 1 + c := ⟨y - x - 1, by omega⟩
    have heq : r₀ + (x + 1 + c) * (2 * d + 1) =
        (r₀ + x * (2 * d + 1)) + (2 * d + 1) + c * (2 * d + 1) := by ring
    rw [heq]
    omega
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hlt_case a b hlt
  · have hcomm :
        ((r₀ + a * (2 * d + 1) : ℕ) : ℤ) - ((r₀ + b * (2 * d + 1) : ℕ) : ℤ) =
          -(((r₀ + b * (2 * d + 1) : ℕ) : ℤ) - ((r₀ + a * (2 * d + 1) : ℕ) : ℤ)) := by ring
    rw [hcomm, Int.natAbs_neg]
    exact hlt_case b a hgt

/-- Exact $d$-distance $p$-packing domination number of the path graph $P_n$ for $p \le 2d$:
$\gamma_d^p(P_n) = \lceil n / (2d + 1) \rceil$. -/
theorem packingDomNum_pathGraph (n d p : ℕ) (hp : p ≤ 2 * d) :
    (pathGraph n).packingDomNum d p = (((n + 2 * d) / (2 * d + 1) : ℕ) : ℕ∞) := by
  classical
  cases n with
  | zero => simp [Nat.div_eq_of_lt (by omega : 2 * d < 2 * d + 1)]
  | succ m =>
    set N := m + 1
    set q := (N + 2 * d) / (2 * d + 1)
    have hq_pos : 0 < q := Nat.div_pos (by omega) (by omega)
    have _hN_le : N ≤ q * (2 * d + 1) := by
      have hrem : (N + 2 * d) % (2 * d + 1) ≤ 2 * d :=
        Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
      have hdiv : q * (2 * d + 1) + (N + 2 * d) % (2 * d + 1) = N + 2 * d := by
        have h := Nat.div_add_mod (N + 2 * d) (2 * d + 1)
        rw [Nat.mul_comm] at h
        exact h
      omega
    have _hq_le : (q - 1) * (2 * d + 1) < N := by
      have hdiv : q * (2 * d + 1) + (N + 2 * d) % (2 * d + 1) = N + 2 * d := by
        have h := Nat.div_add_mod (N + 2 * d) (2 * d + 1)
        rw [Nat.mul_comm] at h
        exact h
      have hsub : (q - 1) * (2 * d + 1) + 1 * (2 * d + 1) = q * (2 * d + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hq_pos]
      rw [one_mul] at hsub
      omega
    set r := (N - 1) % (2 * d + 1)
    have hq_sub : q - 1 = (N - 1) / (2 * d + 1) := by
      have h1 : N + 2 * d = (N - 1) + (2 * d + 1) := by omega
      rw [show q = (N + 2 * d) / (2 * d + 1) from rfl, h1, Nat.add_div_right _ (by omega)]
      simp
    have hNm1 : N - 1 = (q - 1) * (2 * d + 1) + r := by
      rw [hq_sub, Nat.mul_comm]
      exact (Nat.div_add_mod (N - 1) (2 * d + 1)).symm
    have hr_le : r ≤ 2 * d := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    set r₀ := min r d
    let pts : Fin q → Fin N := fun i ↦
      ⟨r₀ + i.val * (2 * d + 1), by
        have hi : i.val ≤ q - 1 := by omega
        calc r₀ + i.val * (2 * d + 1)
            ≤ r + (q - 1) * (2 * d + 1) :=
              add_le_add (min_le_left r d) (Nat.mul_le_mul_right _ hi)
          _ = N - 1 := by omega
          _ < N := by omega⟩
    have hpts_inj : Function.Injective pts := by
      intro i j hij
      have hval := congrArg Fin.val hij
      dsimp [pts] at hval
      have hmul : i.val * (2 * d + 1) = j.val * (2 * d + 1) := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hmul)
    let S : Finset (Fin N) := Finset.univ.image pts
    have hScard : S.card = q := by
      rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
    have hr_bound : r ≤ r₀ + d := by omega
    have hSdom : (pathGraph N).IsDistDominatingSet d (S : Set (Fin N)) := by
      intro y
      have hy_le : y.val ≤ N - 1 := Nat.lt_succ_iff.mp y.isLt
      have hmem : ∀ idx : Fin q, pts idx ∈ (S : Set (Fin N)) := fun idx ↦
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      by_cases hy0 : y.val ≤ r₀
      · refine ⟨pts ⟨0, hq_pos⟩, hmem _, ?_⟩
        rw [edist_pathGraph, Nat.cast_le]
        dsimp [pts]
        rw [zero_mul, add_zero]
        have := natAbs_sub_le_of_le (a := y.val) (b := r₀) (d := d) (by omega) (by omega)
        omega
      · by_cases hylast : r₀ + (q - 1) * (2 * d + 1) ≤ y.val
        · refine ⟨pts ⟨q - 1, by omega⟩, hmem _, ?_⟩
          rw [edist_pathGraph, Nat.cast_le]
          dsimp [pts]
          have := path_dom_last_aux hylast (hNm1 ▸ hy_le) hr_bound
          omega
        · set k := (y.val - r₀) / (2 * d + 1)
          have hk_lt : k + 1 < q := by
            by_contra hkge
            have h1 : (q - 1) * (2 * d + 1) ≤ k * (2 * d + 1) := Nat.mul_le_mul_right _ (by omega)
            have h2 : k * (2 * d + 1) ≤ y.val - r₀ := Nat.div_mul_le_self _ _
            omega
          by_cases hhalf : y.val - (r₀ + k * (2 * d + 1)) ≤ d
          · refine ⟨pts ⟨k, by omega⟩, hmem _, ?_⟩
            rw [edist_pathGraph, Nat.cast_le]
            dsimp [pts]
            have h2 : k * (2 * d + 1) ≤ y.val - r₀ := Nat.div_mul_le_self _ _
            have := path_dom_le_aux h2 hhalf hy0
            omega
          · refine ⟨pts ⟨k + 1, hk_lt⟩, hmem _, ?_⟩
            rw [edist_pathGraph, Nat.cast_le]
            dsimp [pts]
            have hdiv : k * (2 * d + 1) + (y.val - r₀) % (2 * d + 1) = y.val - r₀ := by
              have h := Nat.div_add_mod (y.val - r₀) (2 * d + 1)
              rw [Nat.mul_comm] at h
              exact h
            have hmod : (y.val - r₀) % (2 * d + 1) ≤ 2 * d :=
              Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
            have := path_dom_mid_aux hdiv hmod hhalf hy0
            omega
    have hSpack : (pathGraph N).IsPacking p (S : Set (Fin N)) := by
      rw [isPacking_iff]
      intro u hu v hv hne
      rw [Finset.mem_coe, Finset.mem_image] at hu hv
      obtain ⟨i, _, rfl⟩ := hu
      obtain ⟨j, _, rfl⟩ := hv
      have hij : i.val ≠ j.val := fun h ↦ hne (congrArg pts (Fin.ext h))
      rw [edist_pathGraph, Nat.cast_le]
      dsimp [pts]
      have := path_pack_aux (r₀ := r₀) hp hij
      omega
    refine le_antisymm ?_ ?_
    · calc (pathGraph N).packingDomNum d p
          ≤ S.card := packingDomNum_le_card S ⟨hSdom, hSpack⟩
        _ = q := by rw [hScard]
    · refine le_packingDomNum_of_finset fun T hT ↦ ?_
      exact Nat.cast_le.mpr (by
        simpa [Fintype.card_fin] using
          ceil_div_le_of_isDistDominatingSet
            (fun x ↦ card_closedBallFinset_pathGraph_le x d) hT.1)

/-- In `cycleGraph n`, if `p < n`, every `p`-packing `S` satisfies `S.card * (p + 1) ≤ n`. -/
theorem card_mul_le_of_isPacking_cycleGraph {n p : ℕ} [NeZero n] (hpn : p < n)
    {S : Finset (Fin n)} (hS : (cycleGraph n).IsPacking p (S : Set (Fin n))) :
    S.card * (p + 1) ≤ n := by
  rw [isPacking_iff] at hS
  let f : S × Fin (p + 1) → Fin n := fun ⟨⟨x, _⟩, k⟩ ↦ x + ⟨k.val, by omega⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨x₁, hx₁⟩, k₁⟩ ⟨⟨x₂, hx₂⟩, k₂⟩ heq
    dsimp [f] at heq
    rcases eq_or_ne x₁ x₂ with rfl | hne
    · have hk : (⟨k₁.val, by omega⟩ : Fin n) = ⟨k₂.val, by omega⟩ := add_left_cancel heq
      exact Prod.ext rfl (Fin.ext (Fin.mk.inj hk))
    · have hp1 : p + 1 ≤ cycleDist n x₁ x₂ := by
        have hd := hS hx₁ hx₂ hne
        dsimp only at hd
        rw [edist_cycleGraph, Nat.cast_le] at hd
        exact hd
      rw [cycleDist_def] at hp1
      let a₁ : Fin n := ⟨k₁.val, by omega⟩
      let a₂ : Fin n := ⟨k₂.val, by omega⟩
      rcases le_total k₁.val k₂.val with hk | hk
      · have hsub : x₁ - x₂ = a₂ - a₁ := by
          rw [sub_eq_iff_eq_add]
          calc x₁ = (x₁ + a₁) - a₁ := (add_sub_cancel_right x₁ a₁).symm
            _ = (x₂ + a₂) - a₁ := by rw [heq]
            _ = a₂ - a₁ + x₂ := by abel
        have hval : (x₁ - x₂).val ≤ p := by
          rw [hsub, Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr hk)]
          dsimp [a₁, a₂]
          omega
        omega
      · have hsub : x₂ - x₁ = a₁ - a₂ := by
          rw [sub_eq_iff_eq_add]
          calc x₂ = (x₂ + a₂) - a₂ := (add_sub_cancel_right x₂ a₂).symm
            _ = (x₁ + a₁) - a₂ := by rw [heq]
            _ = a₁ - a₂ + x₁ := by abel
        have hval : (x₂ - x₁).val ≤ p := by
          rw [hsub, Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr hk)]
          dsimp [a₁, a₂]
          omega
        omega
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f hinj

private lemma cycle_step_le {n q d p M k rem i : ℕ} (hq : 0 < q) (hp : p ≤ 2 * d)
    (hn_le : n ≤ q * (2 * d + 1)) (hcond : q * (p + 1) ≤ n)
    (hM : M = n - q * (p + 1)) (hk : k = M / q) (hrem : rem = M % q) :
    (p + 1) + k + (if i < rem then 1 else 0) ≤ 2 * d + 1 := by
  have hM_le : M ≤ q * (2 * d - p) := by
    have h1 : q * (p + 1) + q * (2 * d - p) = q * (2 * d + 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega
  have hdiv : q * k + rem = M := by
    rw [hk, hrem]
    exact Nat.div_add_mod M q
  have hqk1 : q * (k + 1) = q * k + q := Nat.mul_succ q k
  split_ifs with hi
  · have hrem_pos : 1 ≤ rem := by omega
    have hk1 : k + 1 ≤ 2 * d - p := by
      by_contra hgt
      have hle : q * (2 * d - p + 1) ≤ q * (k + 1) := Nat.mul_le_mul_left q (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    omega
  · have hqk : q * k ≤ q * (2 * d - p) := by omega
    have hk : k ≤ 2 * d - p := Nat.le_of_mul_le_mul_left hqk hq
    omega

/-- Exact $d$-distance $p$-packing domination number of the cycle graph $C_n$ when $n \ge 3$,
$p \le 2d$, and $n \ge 2d + 2$: equals $\lceil n / (2d + 1) \rceil$ when
$\lceil n / (2d + 1) \rceil (p + 1) \le n$, and `⊤` otherwise. -/
theorem packingDomNum_cycleGraph (n d p : ℕ) (hn : 3 ≤ n) (hp : p ≤ 2 * d)
    (hn2 : 2 * d + 2 ≤ n) :
    (cycleGraph n).packingDomNum d p =
      if ((n + 2 * d) / (2 * d + 1)) * (p + 1) ≤ n then
        (((n + 2 * d) / (2 * d + 1) : ℕ) : ℕ∞)
      else ⊤ := by
  classical
  have : NeZero n := ⟨by omega⟩
  set q := (n + 2 * d) / (2 * d + 1)
  have hq_pos : 0 < q := Nat.div_pos (by omega) (by omega)
  split_ifs with hcond
  · have hn_le : n ≤ q * (2 * d + 1) := by
      have hrem : (n + 2 * d) % (2 * d + 1) ≤ 2 * d :=
        Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
      have hdiv : q * (2 * d + 1) + (n + 2 * d) % (2 * d + 1) = n + 2 * d := by
        have h := Nat.div_add_mod (n + 2 * d) (2 * d + 1)
        rw [Nat.mul_comm] at h
        exact h
      omega
    set M := n - q * (p + 1)
    set k := M / q
    set rem := M % q
    let step : ℕ → ℕ := fun i ↦ (p + 1) + k + if i < rem then 1 else 0
    have hstep_ge : ∀ i, p + 1 ≤ step i := fun i ↦
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hstep_le : ∀ i, step i ≤ 2 * d + 1 := fun i ↦
      cycle_step_le hq_pos hp hn_le hcond rfl rfl rfl
    have hpsum_q : arcPartialSum step q = n := by
      have hrem_lt : rem < q := Nat.mod_lt M hq_pos
      have h1 : arcPartialSum step q =
          (∑ _j ∈ Finset.range q, (p + 1 + k)) +
            ∑ j ∈ Finset.range q, if j < rem then 1 else 0 := by
        simpa [arcPartialSum, step, Nat.add_assoc] using
          Finset.sum_add_distrib (s := Finset.range q)
            (f := fun _ ↦ p + 1 + k) (g := fun j ↦ if j < rem then 1 else 0)
      have h2 : (∑ j ∈ Finset.range q, if j < rem then 1 else 0) = rem := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : (Finset.range q).filter (· < rem) = Finset.range rem := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt, Finset.card_range]
      have hmul : q * (p + 1 + k) = q * (p + 1) + q * k := Nat.mul_add q (p + 1) k
      have hdiv : q * k + rem = M := Nat.div_add_mod M q
      have hMn : q * (p + 1) + M = n := Nat.add_sub_of_le hcond
      rw [h1, h2, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    have hpsum_mono : StrictMono (arcPartialSum step) := fun _ _ hab ↦ by
      have hsub := arcPartialSum_sub_ge hstep_ge hab
      omega
    have hpsum_lt_n : ∀ i : Fin q, arcPartialSum step i.val < n := fun i ↦ by
      rw [← hpsum_q]
      exact hpsum_mono i.isLt
    let pts : Fin q → Fin n := fun i ↦ ⟨arcPartialSum step i.val, hpsum_lt_n i⟩
    have hpts_inj : Function.Injective pts := fun _ _ hij ↦
      Fin.ext (hpsum_mono.injective (Fin.mk.inj hij))
    let S : Finset (Fin n) := Finset.univ.image pts
    have hScard : S.card = q := by
      rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
    have hSdom : (cycleGraph n).IsDistDominatingSet d (S : Set (Fin n)) := by
      intro y
      have hmem : ∀ idx : Fin q, pts idx ∈ (S : Set (Fin n)) := fun idx ↦
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      by_cases hy_last : arcPartialSum step (q - 1) ≤ y.val
      · have hs : arcPartialSum step (q - 1) + step (q - 1) = n := by
          rw [← arcPartialSum_succ, Nat.sub_add_cancel hq_pos, hpsum_q]
        have hstep_q1 := hstep_le (q - 1)
        by_cases h1 : y.val - arcPartialSum step (q - 1) ≤ d
        · refine ⟨pts ⟨q - 1, by omega⟩, hmem _, ?_⟩
          rw [edist_cycleGraph, cycleDist_def, Nat.cast_le]
          refine (min_le_right _ _).trans ?_
          dsimp [pts]
          rw [Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr hy_last)]
          exact h1
        · refine ⟨pts ⟨0, hq_pos⟩, hmem _, ?_⟩
          rw [edist_cycleGraph, cycleDist_def, Nat.cast_le]
          refine (min_le_left _ _).trans ?_
          have h0lt : (pts ⟨0, hq_pos⟩ : Fin n) < y := by
            refine Fin.mk_lt_mk.mpr ?_
            simp only [arcPartialSum, Finset.range_zero, Finset.sum_empty]
            omega
          rw [Fin.coe_sub_iff_lt.mpr h0lt]
          dsimp [pts]
          simp only [arcPartialSum, Finset.range_zero, Finset.sum_empty]
          omega
      · have hex : ∃ i : Fin q, i.val + 1 < q ∧
            arcPartialSum step i.val ≤ y.val ∧ y.val ≤ arcPartialSum step (i.val + 1) := by
          have hne_flt : (Finset.univ.filter fun i : Fin q ↦
              arcPartialSum step i.val ≤ y.val).Nonempty :=
            ⟨⟨0, hq_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [arcPartialSum]⟩⟩
          obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image
            (Finset.univ.filter fun i : Fin q ↦ arcPartialSum step i.val ≤ y.val)
            Fin.val hne_flt
          rw [Finset.mem_filter] at hi_mem
          have hi_lt : i.val + 1 < q := by
            by_contra hge
            have hieq : i.val = q - 1 := by omega
            exact hy_last (hieq ▸ hi_mem.2)
          have hnext : y.val < arcPartialSum step (i.val + 1) := by
            by_contra hle
            have hmem2 : (⟨i.val + 1, hi_lt⟩ : Fin q) ∈
                Finset.univ.filter fun j : Fin q ↦ arcPartialSum step j.val ≤ y.val := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              change arcPartialSum step (i.val + 1) ≤ y.val
              omega
            have hle2 := hi_max ⟨i.val + 1, hi_lt⟩ hmem2
            dsimp at hle2
            omega
          exact ⟨i, hi_lt, hi_mem.2, hnext.le⟩
        obtain ⟨i, hi_lt, hlo, hhi⟩ := hex
        have hs := arcPartialSum_succ step i.val
        have hstep_i := hstep_le i.val
        by_cases h1 : y.val - arcPartialSum step i.val ≤ d
        · refine ⟨pts i, hmem _, ?_⟩
          rw [edist_cycleGraph, cycleDist_def, Nat.cast_le]
          refine (min_le_right _ _).trans ?_
          dsimp [pts]
          rw [Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr hlo)]
          exact h1
        · refine ⟨pts ⟨i.val + 1, hi_lt⟩, hmem _, ?_⟩
          rw [edist_cycleGraph, cycleDist_def, Nat.cast_le]
          refine (min_le_left _ _).trans ?_
          dsimp [pts]
          rw [Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr hhi)]
          dsimp only
          omega
    have hSpack : (cycleGraph n).IsPacking p (S : Set (Fin n)) := by
      rw [isPacking_iff]
      intro u hu v hv hne
      rw [Finset.mem_coe, Finset.mem_image] at hu hv
      obtain ⟨i, _, rfl⟩ := hu
      obtain ⟨j, _, rfl⟩ := hv
      have hij : i.val ≠ j.val := fun h ↦ hne (congrArg pts (Fin.ext h))
      rw [edist_cycleGraph, cycleDist_def, Nat.cast_le]
      have hgap : ∀ a b : Fin q, a.val < b.val →
          p + 1 ≤ arcPartialSum step b.val - arcPartialSum step a.val ∧
            p + 1 ≤ n - (arcPartialSum step b.val - arcPartialSum step a.val) := by
        intro a b hab
        have h1 := arcPartialSum_sub_ge hstep_ge hab
        have h2 : p + 1 ≤ n - arcPartialSum step b.val :=
          hpsum_q ▸ arcPartialSum_sub_ge hstep_ge b.isLt
        have hpa : arcPartialSum step a.val ≤ arcPartialSum step b.val := (hpsum_mono hab).le
        have hpb : arcPartialSum step b.val ≤ n := (hpsum_lt_n b).le
        rcases Nat.eq_zero_or_pos a.val with ha0 | ha_pos
        · simp only [ha0, arcPartialSum, Finset.range_zero, Finset.sum_empty, tsub_zero]
          exact ⟨by simp only [ha0, arcPartialSum, Finset.range_zero, Finset.sum_empty,
            tsub_zero] at h1; exact h1, h2⟩
        · have h3 : p + 1 ≤ arcPartialSum step a.val := by
            simpa [arcPartialSum] using arcPartialSum_sub_ge hstep_ge ha_pos
          exact ⟨h1, by omega⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · obtain ⟨h1, h2⟩ := hgap i j hlt
        have hltp : pts i < pts j := hpsum_mono hlt
        rw [Fin.coe_sub_iff_le.mpr hltp.le, Fin.coe_sub_iff_lt.mpr hltp]
        dsimp [pts]
        have hle1 : arcPartialSum step i.val ≤ arcPartialSum step j.val := (hpsum_mono hlt).le
        have hle2 : arcPartialSum step j.val ≤ n := (hpsum_lt_n j).le
        exact le_min h1 (by omega)
      · obtain ⟨h1, h2⟩ := hgap j i hgt
        have hltp : pts j < pts i := hpsum_mono hgt
        rw [Fin.coe_sub_iff_lt.mpr hltp, Fin.coe_sub_iff_le.mpr hltp.le]
        dsimp [pts]
        have hle1 : arcPartialSum step j.val ≤ arcPartialSum step i.val := (hpsum_mono hgt).le
        have hle2 : arcPartialSum step i.val ≤ n := (hpsum_lt_n i).le
        exact le_min (by omega) h1
    refine le_antisymm ?_ ?_
    · calc (cycleGraph n).packingDomNum d p
          ≤ S.card := packingDomNum_le_card S ⟨hSdom, hSpack⟩
        _ = q := by rw [hScard]
    · refine le_packingDomNum_of_finset fun T hT ↦ ?_
      exact Nat.cast_le.mpr (by
        simpa [Fintype.card_fin] using
          ceil_div_le_of_isDistDominatingSet (card_closedBallFinset_cycleGraph_le n d) hT.1)
  · rw [packingDomNum_eq_top_iff_finset]
    intro T hT
    have hdom : q ≤ T.card := by
      simpa [Fintype.card_fin] using
        ceil_div_le_of_isDistDominatingSet (card_closedBallFinset_cycleGraph_le n d) hT.1
    have hpack : T.card * (p + 1) ≤ n :=
      card_mul_le_of_isPacking_cycleGraph (by omega) hT.2
    have hmul : q * (p + 1) ≤ T.card * (p + 1) := Nat.mul_le_mul_right (p + 1) hdom
    omega

/-- When `3 ≤ n` and `n ≤ 2 * d + 1`, `(cycleGraph n).packingDomNum d p = 1`. -/
theorem packingDomNum_cycleGraph_of_le (n d p : ℕ) (hn : 3 ≤ n) (hn2 : n ≤ 2 * d + 1) :
    (cycleGraph n).packingDomNum d p = 1 :=
  packingDomNum_eq_one_of_radius_le (cycleGraph n) p (by
    rw [radius_cycleGraph (by omega), Nat.cast_le]
    omega)

/-- When `2 * d + 2 ≤ n` and `2 * d + 1 ≤ p`, `(cycleGraph n).packingDomNum d p = ⊤`. -/
theorem packingDomNum_cycleGraph_of_two_mul_add_one_le (n d p : ℕ) (hn : 2 * d + 2 ≤ n)
    (hp : 2 * d + 1 ≤ p) :
    (cycleGraph n).packingDomNum d p = ⊤ :=
  packingDomNum_eq_top_of_radius_gt (connected_cycleGraph (by omega)) (by
    rw [radius_cycleGraph (by omega), Nat.cast_lt]
    omega) hp

end PathsAndCycles

/-! ### 5. Open Conjecture, Perfect `r`-Codes, and `(d, p)`-Close Vertices -/

section ConjectureAndClose

variable {V W : Type*}

/-- **Conjecture on infinite $d$-distance $p$-packing domination in strong products**
(Bujtás, Iršič Chenoweth, Klavžar, and Zhang, 2025): if $G$ and $H$ are finite nonempty simple
graphs and $\gamma_d^p(G) = \infty$, then $\gamma_d^p(G \boxtimes H) = \infty$. -/
def StrongProdPackingDomInfiniteConjecture : Prop :=
  ∀ (U₁ U₂ : Type) [Finite U₁] [Nonempty U₁] [Finite U₂] [Nonempty U₂]
    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) (d p : ℕ),
    G₁.packingDomNum d p = ⊤ → (G₁ ⊠ G₂).packingDomNum d p = ⊤

/-- Definitional expansion of `SimpleGraph.StrongProdPackingDomInfiniteConjecture`. -/
lemma strongProdPackingDomInfiniteConjecture_def :
    StrongProdPackingDomInfiniteConjecture =
      ∀ (U₁ U₂ : Type) [Finite U₁] [Nonempty U₁] [Finite U₂] [Nonempty U₂]
        (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) (d p : ℕ),
        G₁.packingDomNum d p = ⊤ → (G₁ ⊠ G₂).packingDomNum d p = ⊤ := rfl

/-- Characterization of `SimpleGraph.StrongProdPackingDomInfiniteConjecture`. -/
@[simp, grind =]
lemma strongProdPackingDomInfiniteConjecture_iff :
    StrongProdPackingDomInfiniteConjecture ↔
      ∀ (U₁ U₂ : Type) [Finite U₁] [Nonempty U₁] [Finite U₂] [Nonempty U₂]
        (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) (d p : ℕ),
        G₁.packingDomNum d p = ⊤ → (G₁ ⊠ G₂).packingDomNum d p = ⊤ := Iff.rfl

/-- Universe-polymorphic elimination of `SimpleGraph.StrongProdPackingDomInfiniteConjecture`. -/
theorem StrongProdPackingDomInfiniteConjecture.packingDomNum_strongProd_eq_top
    [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (hconj : StrongProdPackingDomInfiniteConjecture)
    {G : SimpleGraph V} {H : SimpleGraph W} {d p : ℕ} (hG : G.packingDomNum d p = ⊤) :
    (G ⊠ H).packingDomNum d p = ⊤ := by
  obtain ⟨m, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨n, ⟨eW⟩⟩ := Finite.exists_equiv_fin W
  have hm : Nonempty (Fin m) := ⟨eV (Classical.arbitrary V)⟩
  have hn : Nonempty (Fin n) := ⟨eW (Classical.arbitrary W)⟩
  let iV : G ≃g G.comap eV.symm := ⟨eV, by simp⟩
  let iW : H ≃g H.comap eW.symm := ⟨eW, by simp⟩
  rw [(Iso.strongProdCongr iV iW).packingDomNum_eq]
  exact hconj (Fin m) (Fin n) _ _ d p (iV.packingDomNum_eq d p ▸ hG)

/-- Unconditional reverse implication of `StrongProdPackingDomInfiniteConjecture`: if
`(G ⊠ H).packingDomNum d p = ⊤`, then `G.packingDomNum d p = ⊤` or `H.packingDomNum d p = ⊤`. -/
theorem eq_top_or_eq_top_of_packingDomNum_strongProd_eq_top
    {G : SimpleGraph V} {H : SimpleGraph W} {d p : ℕ}
    (hGH : (G ⊠ H).packingDomNum d p = ⊤) :
    G.packingDomNum d p = ⊤ ∨ H.packingDomNum d p = ⊤ := by
  by_contra hno
  push Not at hno
  rw [← lt_top_iff_ne_top, ← lt_top_iff_ne_top] at hno
  have hle := packingDomNum_strongProd_le G H d p
  rw [hGH, top_le_iff] at hle
  exact (WithTop.mul_lt_top hno.1 hno.2).ne hle

/-- Assuming `StrongProdPackingDomInfiniteConjecture`, the $n$-fold strong product
`piStrongProd G` has `packingDomNum d p = ⊤` if and only if at least one factor does. -/
theorem packingDomNum_piStrongProd_eq_top_iff_of_conjecture {n : ℕ} {V : Fin n → Type*}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    (hconj : StrongProdPackingDomInfiniteConjecture)
    (G : ∀ i, SimpleGraph (V i)) (d p : ℕ) :
    (piStrongProd G).packingDomNum d p = ⊤ ↔ ∃ i : Fin n, (G i).packingDomNum d p = ⊤ := by
  induction n with
  | zero =>
    have hfin : (piStrongProd G).packingDomNum d p < ⊤ :=
      (packingDomNum_piStrongProd_le G d p).trans_lt (by simp)
    simp only [IsEmpty.exists_iff, iff_false]
    exact hfin.ne
  | succ m ih =>
    have hiso := PaperLib.SimpleGraph.Iso.piStrongProdFinSucc m G
    rw [hiso.packingDomNum_eq, Fin.exists_fin_succ]
    constructor
    · intro htop
      rcases eq_top_or_eq_top_of_packingDomNum_strongProd_eq_top htop with h0 | hrest
      · exact Or.inl h0
      · exact Or.inr ((ih (Fin.tail G)).mp hrest)
    · rintro (h0 | ⟨i, hi⟩)
      · exact hconj.packingDomNum_strongProd_eq_top h0
      · have hcomm := Iso.strongProdComm (G := G 0) (H := piStrongProd (Fin.tail G))
        rw [hcomm.packingDomNum_eq]
        exact hconj.packingDomNum_strongProd_eq_top ((ih (Fin.tail G)).mpr ⟨i, hi⟩)

/-- A vertex subset `X` of `G` is a **perfect `r`-code** if the closed metric balls
`G.metricBall u r` for `u ∈ X` partition `V`. -/
def IsDistPerfectCode (G : SimpleGraph V) (r : ℕ) (X : Set V) : Prop :=
  ∀ v : V, ∃! u : V, u ∈ X ∧ v ∈ G.metricBall u r

/-- Definitional expansion of `SimpleGraph.IsDistPerfectCode`. -/
lemma isDistPerfectCode_def (G : SimpleGraph V) (r : ℕ) (X : Set V) :
    G.IsDistPerfectCode r X = (∀ v : V, ∃! u : V, u ∈ X ∧ v ∈ G.metricBall u r) := rfl

/-- Unique-ball characterization of `SimpleGraph.IsDistPerfectCode`. -/
@[simp, grind =]
lemma isDistPerfectCode_iff (G : SimpleGraph V) (r : ℕ) (X : Set V) :
    G.IsDistPerfectCode r X ↔ ∀ v : V, ∃! u : V, u ∈ X ∧ v ∈ G.metricBall u r := Iff.rfl

/-- Perfect `1`-codes coincide with `SimpleGraph.IsPerfectCode`. -/
theorem isDistPerfectCode_one_iff_isPerfectCode (G : SimpleGraph V) (X : Set V) :
    G.IsDistPerfectCode 1 X ↔ G.IsPerfectCode X := by
  rw [isDistPerfectCode_iff, isPerfectCode_iff_existsUnique_closedNeighborSet]
  refine forall_congr' fun v ↦ existsUnique_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [mem_metricBall_iff, mem_closedNeighborSet, edist_comm, Nat.cast_one,
    edist_le_one_iff_adj_or_eq, G.adj_comm]
  tauto

/-- A subset `X` is a perfect `r`-code of `G` if and only if `X` is an `r`-distance
`(2 * r)`-packing dominating set of `G`. -/
theorem isDistPerfectCode_iff_isDistPackingDomSet (G : SimpleGraph V) (r : ℕ) (X : Set V) :
    G.IsDistPerfectCode r X ↔ G.IsDistPackingDomSet r (2 * r) X := by
  rw [isDistPerfectCode_iff, isDistPackingDomSet_iff, isDistDominatingSet_iff, isPacking_iff]
  constructor
  · intro h
    refine ⟨fun v ↦ ?_, fun u₁ hu₁ u₂ hu₂ hne ↦ ?_⟩
    · obtain ⟨u, ⟨hu, hvu⟩, _⟩ := h v
      exact ⟨u, hu, by rw [edist_comm]; exact mem_metricBall_iff.mp hvu⟩
    · by_contra hlt
      push Not at hlt
      have hne_top : G.edist u₁ u₂ ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨q, hq⟩ := (edist_ne_top_iff_reachable.mp hne_top).exists_walk_length_eq_edist
      have hlen : q.length ≤ 2 * r := by
        have h1 : (q.length : ℕ∞) < ((2 * r + 1 : ℕ) : ℕ∞) := hq ▸ hlt
        rw [Nat.cast_lt] at h1
        omega
      obtain ⟨w, hw1, hw2⟩ := exists_mid_edist_of_walk q (min r q.length) (min_le_right _ _)
      have hwu₁ : w ∈ G.metricBall u₁ r :=
        mem_metricBall_iff.mpr (hw1.trans (Nat.cast_le.mpr (min_le_left _ _)))
      have hwu₂ : w ∈ G.metricBall u₂ r :=
        mem_metricBall_iff.mpr (by
          rw [edist_comm]
          exact hw2.trans (Nat.cast_le.mpr (by omega)))
      obtain ⟨c, -, hcuniq⟩ := h w
      exact hne ((hcuniq u₁ ⟨hu₁, hwu₁⟩).trans (hcuniq u₂ ⟨hu₂, hwu₂⟩).symm)
  · rintro ⟨hdom, hpack⟩ v
    obtain ⟨u, hu, hvu⟩ := hdom v
    refine ⟨u, ⟨hu, mem_metricBall_iff.mpr (by rw [edist_comm]; exact hvu)⟩,
      fun u' ⟨hu', hvu'⟩ ↦ ?_⟩
    by_contra hne
    have hp := hpack hu' hu hne
    have htri : G.edist u' u ≤ ((2 * r : ℕ) : ℕ∞) := by
      calc G.edist u' u ≤ G.edist u' v + G.edist v u := G.edist_triangle
        _ ≤ r + r := add_le_add (mem_metricBall_iff.mp hvu') hvu
        _ = ((2 * r : ℕ) : ℕ∞) := by push_cast; ring
    have hnat : 2 * r + 1 ≤ 2 * r := Nat.cast_le.mp (hp.trans htri)
    omega

/-- On any finite graph `G`, `G` admits a perfect `r`-code if and only if
`G.packingDomNum r (2 * r) < ⊤`. -/
theorem exists_isDistPerfectCode_iff_packingDomNum_lt_top [Finite V] (G : SimpleGraph V) (r : ℕ) :
    (∃ X : Set V, G.IsDistPerfectCode r X) ↔ G.packingDomNum r (2 * r) < ⊤ := by
  simp only [isDistPerfectCode_iff_isDistPackingDomSet]
  constructor
  · rintro ⟨X, hX⟩
    have hfin : X.Finite := Set.toFinite X
    exact (packingDomNum_le_encard hX).trans_lt hfin.encard_lt_top
  · intro hlt
    obtain ⟨X, hX, _⟩ := exists_isDistPackingDomSet_encard_eq hlt
    exact ⟨X, hX⟩

/-- Abay-Asmerom–Hammack–Taylor (2009) binary theorem: for nonempty graphs `G` and `H`,
`G ⊠ H` has a perfect `r`-code if and only if both `G` and `H` have perfect `r`-codes. -/
theorem exists_isDistPerfectCode_strongProd_iff [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : ℕ) :
    (∃ Z : Set (V × W), (G ⊠ H).IsDistPerfectCode r Z) ↔
      (∃ X : Set V, G.IsDistPerfectCode r X) ∧ (∃ Y : Set W, H.IsDistPerfectCode r Y) := by
  have hball : ∀ (a : V) (b : W) (z : V × W),
      z ∈ (G ⊠ H).metricBall (a, b) r ↔ z.1 ∈ G.metricBall a r ∧ z.2 ∈ H.metricBall b r := by
    intro a b z
    rw [mem_metricBall_iff, edist_strongProd, max_le_iff, mem_metricBall_iff, mem_metricBall_iff]
  constructor
  · rintro ⟨Z, hZ⟩
    obtain ⟨w₀⟩ := ‹Nonempty W›
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨⟨{x : V | ∃ y : W, w₀ ∈ H.metricBall y r ∧ (x, y) ∈ Z}, fun v ↦ ?_⟩,
      ⟨{y : W | ∃ x : V, v₀ ∈ G.metricBall x r ∧ (x, y) ∈ Z}, fun w ↦ ?_⟩⟩
    · obtain ⟨⟨x, y⟩, ⟨hxyZ, hball_xy⟩, huniq⟩ := hZ (v, w₀)
      rw [hball] at hball_xy
      refine ⟨x, ⟨⟨y, hball_xy.2, hxyZ⟩, hball_xy.1⟩, fun x' ⟨⟨y', hy', hx'Z⟩, hx'ball⟩ ↦ ?_⟩
      exact congrArg Prod.fst (huniq (x', y') ⟨hx'Z, (hball x' y' (v, w₀)).mpr ⟨hx'ball, hy'⟩⟩)
    · obtain ⟨⟨x, y⟩, ⟨hxyZ, hball_xy⟩, huniq⟩ := hZ (v₀, w)
      rw [hball] at hball_xy
      refine ⟨y, ⟨⟨x, hball_xy.1, hxyZ⟩, hball_xy.2⟩, fun y' ⟨⟨x', hx', hy'Z⟩, hy'ball⟩ ↦ ?_⟩
      exact congrArg Prod.snd (huniq (x', y') ⟨hy'Z, (hball x' y' (v₀, w)).mpr ⟨hx', hy'ball⟩⟩)
  · rintro ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩
    refine ⟨X ×ˢ Y, fun ⟨v, w⟩ ↦ ?_⟩
    obtain ⟨x, ⟨hxX, hxv⟩, hxuniq⟩ := hX v
    obtain ⟨y, ⟨hyY, hyw⟩, hyuniq⟩ := hY w
    refine ⟨(x, y), ⟨⟨hxX, hyY⟩, (hball x y (v, w)).mpr ⟨hxv, hyw⟩⟩, ?_⟩
    rintro ⟨x', y'⟩ ⟨⟨hx'X, hy'Y⟩, hball'⟩
    rw [hball] at hball'
    exact Prod.ext (hxuniq x' ⟨hx'X, hball'.1⟩) (hyuniq y' ⟨hy'Y, hball'.2⟩)

/-- Abay-Asmerom–Hammack–Taylor (2009) $n$-fold theorem: `piStrongProd G` has a perfect `r`-code
if and only if every factor `G i` has a perfect `r`-code. -/
theorem exists_isDistPerfectCode_piStrongProd_iff {n : ℕ} {V : Fin n → Type*}
    [∀ i, Nonempty (V i)] (G : ∀ i, SimpleGraph (V i)) (r : ℕ) :
    (∃ Z : Set (∀ i, V i), (piStrongProd G).IsDistPerfectCode r Z) ↔
      ∀ i : Fin n, ∃ X : Set (V i), (G i).IsDistPerfectCode r X := by
  induction n with
  | zero =>
    let x₀ : ∀ i : Fin 0, V i := fun i ↦ Fin.elim0 i
    refine ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨{x₀}, fun v ↦ ?_⟩⟩
    refine ⟨x₀, ⟨Set.mem_singleton _, ?_⟩, fun u _ ↦ Subsingleton.elim u x₀⟩
    rw [Subsingleton.elim v x₀]
    exact (piStrongProd G).self_mem_metricBall _ r
  | succ m ih =>
    have hiso := PaperLib.SimpleGraph.Iso.piStrongProdFinSucc m G
    have hequiv : (∃ Z : Set (∀ i, V i), (piStrongProd G).IsDistPerfectCode r Z) ↔
        ∃ Z, (G 0 ⊠ piStrongProd (Fin.tail G)).IsDistPerfectCode r Z := by
      simp only [isDistPerfectCode_iff_isDistPackingDomSet]
      exact ⟨fun ⟨Z, hZ⟩ ↦ ⟨hiso '' Z, (hiso.isDistPackingDomSet_image_iff r (2 * r) Z).mpr hZ⟩,
        fun ⟨Z, hZ⟩ ↦
          ⟨hiso.symm '' Z, (hiso.symm.isDistPackingDomSet_image_iff r (2 * r) Z).mpr hZ⟩⟩
    rw [hequiv, exists_isDistPerfectCode_strongProd_iff, ih (Fin.tail G), Fin.forall_fin_succ]
    rfl

/-- Verification of `StrongProdPackingDomInfiniteConjecture` for `p = 2 * d`: if `G` and `H` are
finite nonempty graphs and `G.packingDomNum d (2 * d) = ⊤`, then
`(G ⊠ H).packingDomNum d (2 * d) = ⊤`. -/
theorem packingDomNum_strongProd_two_mul_eq_top [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ)
    (hG : G.packingDomNum d (2 * d) = ⊤) :
    (G ⊠ H).packingDomNum d (2 * d) = ⊤ := by
  by_contra hne
  have hlt : (G ⊠ H).packingDomNum d (2 * d) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨⟨X, hX⟩, _⟩ := (exists_isDistPerfectCode_strongProd_iff G H d).mp
    ((exists_isDistPerfectCode_iff_packingDomNum_lt_top (G ⊠ H) d).mpr hlt)
  have hGlt : G.packingDomNum d (2 * d) < ⊤ :=
    (exists_isDistPerfectCode_iff_packingDomNum_lt_top G d).mp ⟨X, hX⟩
  exact hGlt.ne hG

/-- A vertex `u` of `G` is **`(d, p)`-close** if every two vertices in `G.metricBall u d` lie at
extended distance at most `p` in `G`. -/
def IsCloseVertex (G : SimpleGraph V) (d p : ℕ) (u : V) : Prop :=
  ∀ ⦃x⦄, x ∈ G.metricBall u d → ∀ ⦃y⦄, y ∈ G.metricBall u d → G.edist x y ≤ p

/-- Definitional expansion of `SimpleGraph.IsCloseVertex`. -/
lemma isCloseVertex_def (G : SimpleGraph V) (d p : ℕ) (u : V) :
    G.IsCloseVertex d p u =
      (∀ ⦃x⦄, x ∈ G.metricBall u d → ∀ ⦃y⦄, y ∈ G.metricBall u d → G.edist x y ≤ p) := rfl

/-- Characterization of `SimpleGraph.IsCloseVertex`. -/
@[simp, grind =]
lemma isCloseVertex_iff (G : SimpleGraph V) (d p : ℕ) (u : V) :
    G.IsCloseVertex d p u ↔
      ∀ ⦃x⦄, x ∈ G.metricBall u d → ∀ ⦃y⦄, y ∈ G.metricBall u d → G.edist x y ≤ p := Iff.rfl

/-- Graph isomorphisms preserve `(d, p)`-close vertices. -/
theorem Iso.isCloseVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (d p : ℕ) (u : V) : H.IsCloseVertex d p (e u) ↔ G.IsCloseVertex d p u := by
  simp only [SimpleGraph.isCloseVertex_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · have hx' : e x ∈ H.metricBall (e u) d := by
      rw [mem_metricBall_iff, e.edist_eq]
      exact mem_metricBall_iff.mp hx
    have hy' : e y ∈ H.metricBall (e u) d := by
      rw [mem_metricBall_iff, e.edist_eq]
      exact mem_metricBall_iff.mp hy
    have hxy := h hx' hy'
    rwa [e.edist_eq] at hxy
  · have h1 : G.edist u (e.symm x) ≤ d := by
      have heq := e.edist_eq u (e.symm x)
      rw [e.apply_symm_apply] at heq
      exact heq ▸ mem_metricBall_iff.mp hx
    have h2 : G.edist u (e.symm y) ≤ d := by
      have heq := e.edist_eq u (e.symm y)
      rw [e.apply_symm_apply] at heq
      exact heq ▸ mem_metricBall_iff.mp hy
    have hxy := h (mem_metricBall_iff.mpr h1) (mem_metricBall_iff.mpr h2)
    have heq := e.edist_eq (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at heq
    exact heq ▸ hxy

/-- If `2 * d ≤ p`, every vertex of every graph `G` is `(d, p)`-close. -/
theorem isCloseVertex_of_two_mul_le (G : SimpleGraph V) {d p : ℕ} (hp : 2 * d ≤ p) (u : V) :
    G.IsCloseVertex d p u := by
  intro x hx y hy
  rw [mem_metricBall_iff] at hx hy
  calc G.edist x y ≤ G.edist x u + G.edist u y := G.edist_triangle
    _ ≤ d + d := add_le_add (by rw [edist_comm]; exact hx) hy
    _ = ((2 * d : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ p := Nat.cast_le.mpr hp

/-- If `G.packingDomNum d p = ⊤` and `H` contains a `(d, p)`-close vertex, then
`(G ⊠ H).packingDomNum d p = ⊤`. -/
theorem packingDomNum_strongProd_eq_top_of_isCloseVertex {G : SimpleGraph V} {H : SimpleGraph W}
    {d p : ℕ} (hG : G.packingDomNum d p = ⊤) (hclose : ∃ u : W, H.IsCloseVertex d p u) :
    (G ⊠ H).packingDomNum d p = ⊤ := by
  classical
  obtain ⟨u, hu⟩ := hclose
  by_contra hne
  have hlt : (G ⊠ H).packingDomNum d p < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨S, hS, _⟩ := exists_isDistPackingDomSet_finset_card_eq hlt
  let SX := S.filter fun z ↦ z.2 ∈ H.metricBall u d
  let S₁ := SX.image Prod.fst
  have hS₁dom : G.IsDistDominatingSet d (S₁ : Set V) := by
    intro g
    obtain ⟨⟨x, y⟩, hmem, hdist⟩ := hS.1 (g, u)
    rw [edist_strongProd, max_le_iff] at hdist
    have hxySX : (x, y) ∈ SX := Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp hmem, mem_metricBall_iff.mpr hdist.2⟩
    exact ⟨x, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxySX), hdist.1⟩
  have hS₁notpack : ¬ G.IsPacking p (S₁ : Set V) := by
    intro hpack
    have hle := packingDomNum_le_card S₁ ⟨hS₁dom, hpack⟩
    rw [hG, top_le_iff] at hle
    exact ENat.natCast_ne_top S₁.card hle
  rw [isPacking_iff, Set.Pairwise] at hS₁notpack
  push Not at hS₁notpack
  obtain ⟨x, hx, x', hx', hxne, hxdist⟩ := hS₁notpack
  obtain ⟨⟨x₁, y₁⟩, h₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨⟨x₂, y₂⟩, h₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
  rw [Finset.mem_filter] at h₁ h₂
  have hne12 : (x₁, y₁) ≠ (x₂, y₂) := fun heq ↦ hxne (congrArg Prod.fst heq)
  have hp1 : ((p + 1 : ℕ) : ℕ∞) ≤ (G ⊠ H).edist (x₁, y₁) (x₂, y₂) :=
    hS.2 (Finset.mem_coe.mpr h₁.1) (Finset.mem_coe.mpr h₂.1) hne12
  rw [edist_strongProd] at hp1
  have hy_le : H.edist y₁ y₂ ≤ p := hu h₁.2 h₂.2
  have hmax : max (G.edist x₁ x₂) (H.edist y₁ y₂) < ((p + 1 : ℕ) : ℕ∞) := by
    refine max_lt hxdist ?_
    have hlt1 : (p : ℕ∞) < ((p + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self p
    exact lt_of_le_of_lt hy_le hlt1
  exact (not_le_of_gt hmax) hp1

end ConjectureAndClose

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete path witness: `γ₂²(P₆) = 2` (since `⌈6 / 5⌉ = 2` and `2 ≤ 4`). -/
theorem packingDomNum_pathGraph_six_two_two :
    (pathGraph 6).packingDomNum 2 2 = 2 := by
  rw [packingDomNum_pathGraph 6 2 2 (by decide)]
  norm_num

/-- Concrete cycle witness with `∞`: `γ₁²(C₄) = ∞` (since `⌈4 / 3⌉ * 3 = 6 > 4`). -/
theorem packingDomNum_cycleGraph_four_one_two :
    (cycleGraph 4).packingDomNum 1 2 = ⊤ := by
  rw [packingDomNum_cycleGraph 4 1 2 (by decide) (by decide) (by decide)]
  norm_num

/-- Concrete strong-product witness of the close-vertex theorem: `γ₁²(C₄ ⊠ P₃) = ∞`
since `γ₁²(C₄) = ∞` and `0 : Fin 3` is `(1, 2)`-close in `P₃`. -/
theorem packingDomNum_cycleGraph_four_strongProd_pathGraph_three :
    (cycleGraph 4 ⊠ pathGraph 3).packingDomNum 1 2 = ⊤ :=
  packingDomNum_strongProd_eq_top_of_isCloseVertex packingDomNum_cycleGraph_four_one_two
    ⟨0, isCloseVertex_of_two_mul_le (pathGraph 3) (by decide) 0⟩

end Witnesses

end SimpleGraph
