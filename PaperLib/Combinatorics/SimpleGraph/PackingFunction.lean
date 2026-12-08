module

public import PaperLib.Combinatorics.Domination.Packing
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Closed-Neighborhood `k`-Packing Functions and Subset Domination Bounds

Reusable graph domination theory for closed-neighborhood `k`-packing functions
$f \colon V(G) \to \mathbb{N}$ (Goddard–Henning 2020), the `k`-packing function number
$\rho^{\{k\}}(G)$, subadditivity of subset domination $\gamma_G(S \cup T) \le \gamma_G(S) +
\gamma_G(T)$, the Brešar–Steiner subset domination inequality
$2 \gamma_G(S) \le |S| + \rho_G(S)$, and the Steiner `2`-packing function subset domination
inequality $3 \gamma_G(S) \le |S| + \rho^{\{2\}}(G)$ proved via the Gallai–Edmonds structure
theorem.

## Main declarations

- **Closed-neighborhood `k`-packing functions**: `SimpleGraph.IsKPackingFunction`,
  `SimpleGraph.isKPackingFunction_def`, `SimpleGraph.isKPackingFunction_iff`,
  `SimpleGraph.isKPackingFunction_iff_sum_closedNeighborFinset`,
  `SimpleGraph.isKPackingFunction_zero_iff`, `SimpleGraph.isKPackingFunction_zero_fun`,
  `SimpleGraph.IsKPackingFunction.le_k`, `SimpleGraph.IsKPackingFunction.smul`,
  `SimpleGraph.IsKPackingFunction.anti`, `SimpleGraph.Iso.isKPackingFunction_comp_iff`,
  `SimpleGraph.isKPackingFunction_indicator_iff`,
  `SimpleGraph.IsKPackingFunction.sum_le_mul_card_of_isDominatingSet`.
- **`k`-packing function number**: `SimpleGraph.kPackingNumber`,
  `SimpleGraph.kPackingNumber_def`, `SimpleGraph.exists_isKPackingFunction_sum_eq_kPackingNumber`,
  `SimpleGraph.sum_le_kPackingNumber`, `SimpleGraph.kPackingNumber_zero`,
  `SimpleGraph.kPackingNumber_one`, `SimpleGraph.mul_packingNumber_le_kPackingNumber`,
  `SimpleGraph.kPackingNumber_le_mul_dominationNumber`,
  `SimpleGraph.kPackingNumber_of_isEmpty`, `SimpleGraph.Iso.kPackingNumber_eq`.
- **Subset domination subadditivity and packing bounds**:
  `SimpleGraph.isTwoPacking_iff_card_inter_closedNeighborFinset_le_one`,
  `SimpleGraph.subsetDominationNumber_union_le`,
  `SimpleGraph.two_mul_subsetDominationNumber_le_add_subsetPackingNumber`,
  `SimpleGraph.two_mul_subsetDominationNumber_le_add_packingNumber`,
  `SimpleGraph.three_mul_subsetDominationNumber_le_add_kPackingNumber`.
- **Benchmark witnesses**: `SimpleGraph.kPackingNumber_top`, `SimpleGraph.kPackingNumber_bot`,
  `SimpleGraph.kPackingNumber_cycleGraph_four_two`.
-/

public section

namespace SimpleGraph

/-! ### 1. Closed-Neighborhood `k`-Packing Functions -/

section KPackingFunction

variable {V W : Type*}

/-- A nonnegative integer weight function `f : V → ℕ` is a **closed-neighborhood `k`-packing
function** on `G` if the sum of `f` over every finite subset of every closed neighborhood
$N_G[v]$ is at most `k`. On finite graphs this is equivalent to
$\sum_{x \in N_G[v]} f(x) \le k$ for every vertex $v$. -/
def IsKPackingFunction {V : Type*} (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  ∀ v : V, ∀ s : Finset V, (s : Set V) ⊆ G.closedNeighborSet v → ∑ x ∈ s, f x ≤ k

/-- Definitional expansion of `SimpleGraph.IsKPackingFunction`. -/
lemma isKPackingFunction_def (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    G.IsKPackingFunction k f =
      (∀ v : V, ∀ s : Finset V, (s : Set V) ⊆ G.closedNeighborSet v → ∑ x ∈ s, f x ≤ k) := by
  rfl

/-- Characterization of `SimpleGraph.IsKPackingFunction`. -/
@[simp, grind =]
lemma isKPackingFunction_iff (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    G.IsKPackingFunction k f ↔
      ∀ v : V, ∀ s : Finset V, (s : Set V) ⊆ G.closedNeighborSet v → ∑ x ∈ s, f x ≤ k := by
  rfl

/-- On a finite graph, `f` is a `k`-packing function iff `∑ x ∈ G.closedNeighborFinset v, f x ≤ k`
for every vertex `v`. -/
theorem isKPackingFunction_iff_sum_closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    G.IsKPackingFunction k f ↔ ∀ v : V, ∑ x ∈ G.closedNeighborFinset v, f x ≤ k := by
  rw [isKPackingFunction_iff]
  refine ⟨fun h v ↦ h v (G.closedNeighborFinset v) (by rw [G.coe_closedNeighborFinset]),
    fun h v s hs ↦ ?_⟩
  have hsub : s ⊆ G.closedNeighborFinset v := by
    intro x hx
    rw [← Finset.mem_coe, G.coe_closedNeighborFinset]
    exact hs hx
  exact (Finset.sum_le_sum_of_subset hsub).trans (h v)

/-- The zero function is a `k`-packing function for every `k`. -/
lemma isKPackingFunction_zero_fun (G : SimpleGraph V) (k : ℕ) :
    G.IsKPackingFunction k (fun _ ↦ 0) := by
  simp [isKPackingFunction_iff]

/-- Every vertex weight of a `k`-packing function is at most `k`. -/
lemma IsKPackingFunction.le_k {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsKPackingFunction k f) (v : V) : f v ≤ k := by
  have h := hf v {v} (by simp [G.self_mem_closedNeighborSet v])
  simpa using h

/-- The only `0`-packing function is the zero function. -/
lemma isKPackingFunction_zero_iff (G : SimpleGraph V) (f : V → ℕ) :
    G.IsKPackingFunction 0 f ↔ f = 0 := by
  refine ⟨fun hf ↦ funext fun v ↦ Nat.eq_zero_of_le_zero (hf.le_k v), ?_⟩
  rintro rfl
  exact G.isKPackingFunction_zero_fun 0

/-- Scaling a `k`-packing function by `c` yields a `(c * k)`-packing function. -/
lemma IsKPackingFunction.smul {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsKPackingFunction k f) (c : ℕ) :
    G.IsKPackingFunction (c * k) (fun v ↦ c * f v) := by
  rw [isKPackingFunction_iff] at hf ⊢
  intro v s hs
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left c (hf v s hs)

/-- `k`-packing functions are antitone under spanning subgraph inclusions. -/
lemma IsKPackingFunction.anti {G H : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hGH : G ≤ H) (hf : H.IsKPackingFunction k f) : G.IsKPackingFunction k f := by
  rw [isKPackingFunction_iff] at hf ⊢
  exact fun v s hs ↦ hf v s (hs.trans (closedNeighborSet_mono hGH v))

/-- Graph isomorphisms preserve and reflect `k`-packing functions. -/
lemma Iso.isKPackingFunction_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (f : W → ℕ) :
    G.IsKPackingFunction k (f ∘ e) ↔ H.IsKPackingFunction k f := by
  classical
  simp only [isKPackingFunction_iff]
  refine ⟨fun h w t ht ↦ ?_, fun h v s hs ↦ ?_⟩
  · let s : Finset V := t.map e.symm.toEquiv.toEmbedding
    have hs : (s : Set V) ⊆ G.closedNeighborSet (e.symm w) := by
      intro x hx
      rw [Finset.coe_map, Set.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hye : y ∈ H.closedNeighborSet w := ht hy
      have himg := e.symm.image_closedNeighborSet w
      rw [← himg]
      exact ⟨y, hye, rfl⟩
    have hsum : ∑ x ∈ s, (f ∘ e) x = ∑ y ∈ t, f y := by
      simp [s]
    rw [← hsum]
    exact h (e.symm w) s hs
  · let t : Finset W := s.map e.toEquiv.toEmbedding
    have ht : (t : Set W) ⊆ H.closedNeighborSet (e v) := by
      intro y hy
      rw [Finset.coe_map, Set.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have himg := e.image_closedNeighborSet v
      rw [← himg]
      exact ⟨x, hs hx, rfl⟩
    have hsum : ∑ y ∈ t, f y = ∑ x ∈ s, (f ∘ e) x := by
      simp [t]
    rw [← hsum]
    exact h (e v) t ht

/-- A vertex set `P` is a `2`-packing iff every closed neighborhood meets `P` in at most one
vertex. -/
theorem isTwoPacking_iff_card_inter_closedNeighborFinset_le_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : Finset V) :
    G.IsTwoPacking (P : Set V) ↔ ∀ v : V, (G.closedNeighborFinset v ∩ P).card ≤ 1 := by
  rw [isTwoPacking_iff]
  constructor
  · intro hP v
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rw [Finset.mem_inter, G.mem_closedNeighborFinset] at hx hy
    by_contra hne
    have hdisj := hP (Finset.mem_coe.mpr hx.2) (Finset.mem_coe.mpr hy.2) hne
    have hvx : v ∈ G.closedNeighborSet x := by
      rw [G.mem_closedNeighborSet]
      rcases hx.1 with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h.symm
    have hvy : v ∈ G.closedNeighborSet y := by
      rw [G.mem_closedNeighborSet]
      rcases hy.1 with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h.symm
    exact Set.disjoint_left.mp hdisj hvx hvy
  · intro h x hx y hy hne
    refine Set.disjoint_left.mpr fun v hvx hvy ↦ hne ?_
    have hxv : x ∈ G.closedNeighborFinset v ∩ P := by
      rw [Finset.mem_inter, G.mem_closedNeighborFinset]
      refine ⟨?_, Finset.mem_coe.mp hx⟩
      rcases (G.mem_closedNeighborSet x v).mp hvx with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr hadj.symm
    have hyv : y ∈ G.closedNeighborFinset v ∩ P := by
      rw [Finset.mem_inter, G.mem_closedNeighborFinset]
      refine ⟨?_, Finset.mem_coe.mp hy⟩
      rcases (G.mem_closedNeighborSet y v).mp hvy with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr hadj.symm
    exact Finset.card_le_one.mp (h v) x hxv y hyv

/-- The `{0, 1}`-indicator function of a finset `P` is a `1`-packing function iff `P` is a
`2`-packing. -/
theorem isKPackingFunction_indicator_iff [DecidableEq V] (G : SimpleGraph V) (P : Finset V) :
    G.IsKPackingFunction 1 (fun v ↦ if v ∈ P then 1 else 0) ↔ G.IsTwoPacking (P : Set V) := by
  rw [isKPackingFunction_iff, isTwoPacking_iff]
  constructor
  · intro h x hx y hy hne
    refine Set.disjoint_left.mpr fun v hvx hvy ↦ ?_
    have hsub : (({x, y} : Finset V) : Set V) ⊆ G.closedNeighborSet v := by
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rcases (G.mem_closedNeighborSet z v).mp hvx with hvz | hadj
        · rw [hvz]; exact G.self_mem_closedNeighborSet z
        · exact (G.mem_closedNeighborSet v z).mpr (Or.inr hadj.symm)
      · rcases (G.mem_closedNeighborSet z v).mp hvy with hvz | hadj
        · rw [hvz]; exact G.self_mem_closedNeighborSet z
        · exact (G.mem_closedNeighborSet v z).mpr (Or.inr hadj.symm)
    have hle := h v {x, y} hsub
    rw [Finset.sum_pair hne] at hle
    have hx' : x ∈ P := Finset.mem_coe.mp hx
    have hy' : y ∈ P := Finset.mem_coe.mp hy
    simp [hx', hy'] at hle
  · intro hP v s hs
    have hcard : (s.filter (· ∈ P)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      rw [Finset.mem_filter] at hx hy
      by_contra hne
      have hdisj := hP (Finset.mem_coe.mpr hx.2) (Finset.mem_coe.mpr hy.2) hne
      have hvx : v ∈ G.closedNeighborSet x := by
        rcases (G.mem_closedNeighborSet v x).mp (hs hx.1) with hxv | hadj
        · rw [hxv]; exact G.self_mem_closedNeighborSet v
        · exact (G.mem_closedNeighborSet x v).mpr (Or.inr hadj.symm)
      have hvy : v ∈ G.closedNeighborSet y := by
        rcases (G.mem_closedNeighborSet v y).mp (hs hy.1) with hyv | hadj
        · rw [hyv]; exact G.self_mem_closedNeighborSet v
        · exact (G.mem_closedNeighborSet y v).mpr (Or.inr hadj.symm)
      exact Set.disjoint_left.mp hdisj hvx hvy
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact hcard

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      omega
    exact hunion.trans (Nat.add_le_add_left ih _)

/-- Weak duality for `k`-packing functions: if `f` is a `k`-packing function and `D` is a
dominating finset of `G`, then `∑ x : V, f x ≤ k * D.card`. -/
theorem IsKPackingFunction.sum_le_mul_card_of_isDominatingSet [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} {D : Finset V}
    (hf : G.IsKPackingFunction k f) (hD : G.IsDominatingSet (D : Set V)) :
    ∑ x : V, f x ≤ k * D.card := by
  classical
  have hcov : Finset.univ ⊆ D.biUnion fun d ↦ G.closedNeighborFinset d := by
    intro x _
    rw [Finset.mem_biUnion]
    by_cases hxD : x ∈ D
    · exact ⟨x, hxD, G.self_mem_closedNeighborFinset x⟩
    · obtain ⟨d, hd, hadj⟩ := (isDominatingSet_iff.mp hD x).resolve_left (by simpa using hxD)
      refine ⟨d, Finset.mem_coe.mp hd, ?_⟩
      exact (G.mem_closedNeighborFinset d x).mpr (Or.inr hadj.symm)
  calc
    ∑ x : V, f x
        ≤ ∑ x ∈ D.biUnion (fun d ↦ G.closedNeighborFinset d), f x :=
          Finset.sum_le_sum_of_subset hcov
    _ ≤ ∑ d ∈ D, ∑ x ∈ G.closedNeighborFinset d, f x := sum_biUnion_le_nat _ _ _
    _ ≤ ∑ _d ∈ D, k :=
          Finset.sum_le_sum fun d _ ↦
            (G.isKPackingFunction_iff_sum_closedNeighborFinset k f).mp hf d
    _ = D.card * k := by simp
    _ = k * D.card := Nat.mul_comm _ _

end KPackingFunction

/-! ### 2. The `k`-Packing Function Number $\rho^{\{k\}}(G)$ -/

section KPackingNumber

variable {V W : Type*}

/-- The **`k`-packing function number** $\rho^{\{k\}}(G)$ of a finite graph `G`: the maximum
total weight $\sum_{v \in V} f(v)$ of a closed-neighborhood `k`-packing function `f : V → ℕ`. -/
noncomputable def kPackingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m | m ≤ k * Fintype.card V ∧ ∃ f : V → ℕ, G.IsKPackingFunction k f ∧ ∑ x : V, f x = m}

/-- Unbounded-form characterization of `SimpleGraph.kPackingNumber`. -/
lemma kPackingNumber_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kPackingNumber k =
      sSup {m | ∃ f : V → ℕ, G.IsKPackingFunction k f ∧ ∑ x : V, f x = m} := by
  rw [kPackingNumber]
  congr 1
  ext m
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨f, hf, hm⟩ ↦ ⟨?_, f, hf, hm⟩⟩
  rw [← hm]
  calc
    ∑ x : V, f x ≤ ∑ _x : V, k := Finset.sum_le_sum fun x _ ↦ hf.le_k x
    _ = k * Fintype.card V := by simp [Nat.mul_comm]

/-- Every finite graph admits a `k`-packing function achieving `G.kPackingNumber k`. -/
theorem exists_isKPackingFunction_sum_eq_kPackingNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, G.IsKPackingFunction k f ∧ ∑ x : V, f x = G.kPackingNumber k := by
  rw [kPackingNumber_def]
  refine Nat.sSup_mem
    (s := {m | ∃ f : V → ℕ, G.IsKPackingFunction k f ∧ ∑ x : V, f x = m})
    ⟨0, fun _ ↦ 0, G.isKPackingFunction_zero_fun k, by simp⟩
    ⟨k * Fintype.card V, fun _ ⟨f, hf, hm⟩ ↦ ?_⟩
  rw [← hm]
  calc
    ∑ x : V, f x ≤ ∑ _x : V, k := Finset.sum_le_sum fun x _ ↦ hf.le_k x
    _ = k * Fintype.card V := by simp [Nat.mul_comm]

/-- The total weight of any `k`-packing function is at most `G.kPackingNumber k`. -/
lemma sum_le_kPackingNumber [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsKPackingFunction k f) : ∑ x : V, f x ≤ G.kPackingNumber k := by
  rw [kPackingNumber_def]
  refine le_csSup ⟨k * Fintype.card V, fun _ ⟨g, hg, hm⟩ ↦ ?_⟩ ⟨f, hf, rfl⟩
  rw [← hm]
  calc
    ∑ x : V, g x ≤ ∑ _x : V, k := Finset.sum_le_sum fun x _ ↦ hg.le_k x
    _ = k * Fintype.card V := by simp [Nat.mul_comm]

@[simp]
lemma kPackingNumber_zero [Fintype V] (G : SimpleGraph V) : G.kPackingNumber 0 = 0 := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isKPackingFunction_sum_eq_kPackingNumber 0
  rw [G.isKPackingFunction_zero_iff] at hf
  simpa [hf] using hsum.symm

@[simp]
lemma kPackingNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.kPackingNumber k = 0 := by
  obtain ⟨f, _, hsum⟩ := G.exists_isKPackingFunction_sum_eq_kPackingNumber k
  simpa using hsum.symm

/-- The `1`-packing function number coincides with the `2`-packing number:
$\rho^{\{1\}}(G) = \rho(G)$. -/
theorem kPackingNumber_one [Fintype V] (G : SimpleGraph V) :
    G.kPackingNumber 1 = G.packingNumber := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf, hsum⟩ := G.exists_isKPackingFunction_sum_eq_kPackingNumber 1
    let P : Finset V := Finset.univ.filter fun x ↦ f x = 1
    have hf_eq : f = fun x ↦ if x ∈ P then 1 else 0 := by
      ext x
      have hle := hf.le_k x
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    have hP : G.IsTwoPacking (P : Set V) := by
      rw [← G.isKPackingFunction_indicator_iff P, ← hf_eq]
      exact hf
    have hcard : P.card = ∑ x : V, f x := by
      rw [hf_eq]
      simp
    rw [← hsum, ← hcard]
    exact G.le_packingNumber_of_isTwoPacking hP
  · obtain ⟨P, hP, hcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
    have hf : G.IsKPackingFunction 1 (fun x ↦ if x ∈ P then 1 else 0) :=
      (G.isKPackingFunction_indicator_iff P).mpr hP
    have hsum : ∑ x : V, (if x ∈ P then 1 else 0) = P.card := by simp
    rw [← hcard, ← hsum]
    exact G.sum_le_kPackingNumber hf

/-- Scaling a maximum `2`-packing by `k` yields $k \cdot \rho(G) \le \rho^{\{k\}}(G)$. -/
theorem mul_packingNumber_le_kPackingNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    k * G.packingNumber ≤ G.kPackingNumber k := by
  classical
  obtain ⟨P, hP, hcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
  have hf1 : G.IsKPackingFunction 1 (fun x ↦ if x ∈ P then 1 else 0) :=
    (G.isKPackingFunction_indicator_iff P).mpr hP
  have hfk : G.IsKPackingFunction (k * 1) (fun x ↦ k * if x ∈ P then 1 else 0) := hf1.smul k
  rw [mul_one] at hfk
  have hsum : ∑ x : V, k * (if x ∈ P then 1 else 0) = k * P.card := by
    rw [← Finset.mul_sum]
    simp
  rw [← hcard, ← hsum]
  exact G.sum_le_kPackingNumber hfk

/-- Weak duality for the `k`-packing function number:
$\rho^{\{k\}}(G) \le k \cdot \gamma(G)$. -/
theorem kPackingNumber_le_mul_dominationNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kPackingNumber k ≤ k * G.dominationNumber := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isKPackingFunction_sum_eq_kPackingNumber k
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hsum, ← hcard]
  exact hf.sum_le_mul_card_of_isDominatingSet hD

/-- Graph isomorphisms preserve the `k`-packing function number. -/
theorem Iso.kPackingNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.kPackingNumber k = H.kPackingNumber k := by
  rw [kPackingNumber_def, kPackingNumber_def]
  congr 1
  ext m
  refine ⟨fun ⟨f, hf, hm⟩ ↦ ⟨f ∘ e.symm, ?_, ?_⟩, fun ⟨g, hg, hm⟩ ↦ ⟨g ∘ e, ?_, ?_⟩⟩
  · exact (e.symm.isKPackingFunction_comp_iff k f).mpr hf
  · rw [← hm]
    exact Fintype.sum_equiv e.symm.toEquiv (f ∘ e.symm) f fun _ ↦ rfl
  · exact (e.isKPackingFunction_comp_iff k g).mpr hg
  · rw [← hm]
    exact Fintype.sum_equiv e.toEquiv (g ∘ e) g fun _ ↦ rfl

end KPackingNumber

/-! ### 3. Subset Domination Subadditivity and Brešar–Steiner / Steiner Bounds -/

section SubsetDominationBounds

variable {V : Type*}

/-- Subadditivity of subset domination:
$\gamma_G(S \cup T) \le \gamma_G(S) + \gamma_G(T)$. -/
theorem subsetDominationNumber_union_le [Fintype V] (G : SimpleGraph V) (S T : Set V) :
    G.subsetDominationNumber (S ∪ T) ≤ G.subsetDominationNumber S + G.subsetDominationNumber T := by
  classical
  obtain ⟨D₁, hD₁, hc₁⟩ := G.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber S
  obtain ⟨D₂, hD₂, hc₂⟩ := G.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber T
  have hU : G.IsSubsetDominatingSet (S ∪ T) ((D₁ ∪ D₂ : Finset V) : Set V) := by
    rw [isSubsetDominatingSet_iff]
    rintro x (hx | hx)
    · rcases (G.isSubsetDominatingSet_iff S (D₁ : Set V)).mp hD₁ x hx with h | ⟨d, hd, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left D₂ (Finset.mem_coe.mp h)))
      · exact Or.inr ⟨d, Finset.mem_coe.mpr (Finset.mem_union_left D₂ (Finset.mem_coe.mp hd)), hadj⟩
    · rcases (G.isSubsetDominatingSet_iff T (D₂ : Set V)).mp hD₂ x hx with h | ⟨d, hd, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right D₁ (Finset.mem_coe.mp h)))
      · exact Or.inr
          ⟨d, Finset.mem_coe.mpr (Finset.mem_union_right D₁ (Finset.mem_coe.mp hd)), hadj⟩
  calc
    G.subsetDominationNumber (S ∪ T) ≤ (D₁ ∪ D₂).card :=
      G.subsetDominationNumber_le_of_isSubsetDominatingSet hU
    _ ≤ D₁.card + D₂.card := Finset.card_union_le D₁ D₂
    _ = G.subsetDominationNumber S + G.subsetDominationNumber T := by rw [hc₁, hc₂]

/-- The auxiliary closed-neighborhood overlap graph on `V`: two distinct vertices are adjacent
iff their closed neighborhoods in `G` intersect. -/
private def overlapGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.closedNeighborSet u ∩ G.closedNeighborSet v).Nonempty
  symm := ⟨fun _ _ ⟨hne, x, hxu, hxv⟩ ↦ ⟨hne.symm, x, hxv, hxu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Given any matching `m` of `overlapGraph G` on `S`, we can dominate `S` using
`S.card - matchedOn S m / 2` vertices: one common closed neighbor per matched pair, plus all
unmatched vertices. -/
private lemma two_mul_subsetDominationNumber_le_of_isMatchOn [Fintype V]
    (G : SimpleGraph V) (S : Finset V) {m : V → Option V}
    (hm : (overlapGraph G).IsMatchOn S m) :
    2 * G.subsetDominationNumber (S : Set V) + matchedOn S m ≤ 2 * S.card := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, _⟩
  · simp [matchedOn_empty]
  let M : Finset (Sym2 V) :=
    (S.filter fun u ↦ (m u).isSome).image fun u ↦ s(u, (m u).getD u)
  let pickEdge : Sym2 V → V := fun e ↦
    if h : ∃ u v, e = s(u, v) ∧ m u = some v then
      let u := h.choose
      let v := h.choose_spec.choose
      let huv := h.choose_spec.choose_spec.2
      (hm.1 u v huv).2.2.2.choose
    else v₀
  let U : Finset V := S.filter fun u ↦ m u = none
  let D : Finset V := U ∪ M.image pickEdge
  have hD_dom : G.IsSubsetDominatingSet (S : Set V) (D : Set V) := by
    rw [isSubsetDominatingSet_iff]
    intro u huS
    have huS' : u ∈ S := Finset.mem_coe.mp huS
    cases hmu : m u with
    | none =>
      refine Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ ?_))
      exact Finset.mem_filter.mpr ⟨huS', hmu⟩
    | some v =>
      let e : Sym2 V := s(u, v)
      have heM : e ∈ M := by
        refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS', by simp [hmu]⟩, ?_⟩
        simp [e, hmu]
      have hex : ∃ a b, e = s(a, b) ∧ m a = some b := ⟨u, v, rfl, hmu⟩
      have hdD : pickEdge e ∈ D := Finset.mem_union_right _ (Finset.mem_image_of_mem pickEdge heM)
      have hspec := hex.choose_spec.choose_spec
      have hd_mem : pickEdge e ∈
          G.closedNeighborSet hex.choose ∩ G.closedNeighborSet hex.choose_spec.choose := by
        simp only [pickEdge, hex, ↓reduceDIte]
        exact (hm.1 _ _ hspec.2).2.2.2.choose_spec
      have hu_eq : u = hex.choose ∨ u = hex.choose_spec.choose := by
        have hmem : u ∈ s(hex.choose, hex.choose_spec.choose) := by
          rw [← hspec.1]
          exact Sym2.mem_mk_left u v
        exact Sym2.mem_iff.mp hmem
      have hd_cn : pickEdge e ∈ G.closedNeighborSet u := by
        rcases hu_eq with hu1 | hu2
        · rw [hu1]; exact hd_mem.1
        · rw [hu2]; exact hd_mem.2
      rcases (G.mem_closedNeighborSet u (pickEdge e)).mp hd_cn with hEq | hadj
      · exact Or.inl (hEq ▸ Finset.mem_coe.mpr hdD)
      · exact Or.inr ⟨pickEdge e, Finset.mem_coe.mpr hdD, hadj.symm⟩
  have hM_card : 2 * M.card = matchedOn S m := by
    rw [matchedOn_def]
    let S_m := S.filter fun u ↦ (m u).isSome
    have hfiber : ∀ e ∈ M, (S_m.filter fun u ↦ s(u, (m u).getD u) = e).card = 2 := by
      intro e heM
      obtain ⟨u, huSm, rfl⟩ := Finset.mem_image.mp heM
      obtain ⟨huS, huSome⟩ := Finset.mem_filter.mp huSm
      obtain ⟨v, huv⟩ := Option.isSome_iff_exists.mp huSome
      have hvu : m v = some u := hm.2 u v huv
      have hvS : v ∈ S := (hm.1 u v huv).2.1
      have huv_ne : u ≠ v := (hm.1 u v huv).2.2.1
      have hset : (S_m.filter fun x ↦ s(x, (m x).getD x) = s(u, (m u).getD u)) = {u, v} := by
        ext x
        simp only [Finset.mem_filter, S_m, Finset.mem_insert, Finset.mem_singleton, huv,
          Option.getD_some]
        constructor
        · rintro ⟨⟨_, hxSome⟩, hxEq⟩
          obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp hxSome
          simp only [hxy, Option.getD_some, Sym2.eq_iff] at hxEq
          rcases hxEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨huS, by simp [huv]⟩, by simp [huv]⟩
          · exact ⟨⟨hvS, by simp [hvu]⟩, by simp [hvu, Sym2.eq_swap]⟩
      rw [hset, Finset.card_pair huv_ne]
    have hsum := Finset.card_eq_sum_card_image (fun u ↦ s(u, (m u).getD u)) S_m
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum.symm
  have hU_card : U.card = unmatchedOn S m := by
    rw [unmatchedOn_def]
  have hD_card : D.card ≤ U.card + M.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hdom_le : G.subsetDominationNumber (S : Set V) ≤ D.card :=
    G.subsetDominationNumber_le_of_isSubsetDominatingSet hD_dom
  have hadd := matchedOn_add_unmatchedOn S m
  omega

/-- **Brešar–Steiner subset domination inequality**: for every finite graph `G` and every
vertex subset `S`, $2 \gamma_G(S) \le |S| + \rho_G(S)$. -/
theorem two_mul_subsetDominationNumber_le_add_subsetPackingNumber [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    2 * G.subsetDominationNumber (S : Set V) ≤ S.card + G.subsetPackingNumber (S : Set V) := by
  classical
  let B := overlapGraph G
  obtain ⟨m, hm, hmax⟩ := B.exists_isMatchOn_maxMatchedOn S
  let U : Finset V := S.filter fun u ↦ m u = none
  have hU_pack : G.IsSubsetTwoPacking (S : Set V) (U : Set V) := by
    rw [isSubsetTwoPacking_iff, isTwoPacking_iff]
    refine ⟨Finset.coe_subset.mpr (Finset.filter_subset _ S), fun u hu v hv hne ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_inter
    have hadj : B.Adj u v := ⟨hne, Set.nonempty_iff_ne_empty.mpr hne_inter⟩
    let m' : V → Option V := fun x ↦ if x = u then some v else if x = v then some u else m x
    have hm' : B.IsMatchOn S m' := by
      rw [isMatchOn_def]
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · by_cases hxu : x = u
        · subst hxu
          simp only [m', ↓reduceIte, Option.some.injEq] at hxy
          subst hxy
          exact ⟨hu.1, hv.1, hadj⟩
        · by_cases hxv : x = v
          · subst hxv
            simp only [m', hxu, ↓reduceIte, Option.some.injEq] at hxy
            subst hxy
            exact ⟨hv.1, hu.1, hadj.symm⟩
          · simp only [m', hxu, hxv, ↓reduceIte] at hxy
            exact hm.1 x y hxy
      · by_cases hxu : x = u
        · subst hxu
          simp only [m', ↓reduceIte, Option.some.injEq] at hxy
          subst hxy
          simp [m', hne.symm]
        · by_cases hxv : x = v
          · subst hxv
            simp only [m', hxu, ↓reduceIte, Option.some.injEq] at hxy
            subst hxy
            simp [m']
          · simp only [m', hxu, hxv, ↓reduceIte] at hxy
            have hyu : y ≠ u := fun h ↦ by
              have := hm.2 x y hxy
              rw [h, hu.2] at this
              cases this
            have hyv : y ≠ v := fun h ↦ by
              have := hm.2 x y hxy
              rw [h, hv.2] at this
              cases this
            simp [m', hyu, hyv, hm.2 x y hxy]
    have hcard_m' : matchedOn S m' = matchedOn S m + 2 := by
      simp only [matchedOn_def]
      have hset : (S.filter fun x ↦ (m' x).isSome) =
          insert u (insert v (S.filter fun x ↦ (m x).isSome)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, m']
        by_cases hxu : x = u
        · subst hxu; simp [hu.1]
        · by_cases hxv : x = v
          · subst hxv; simp [hv.1, hxu]
          · simp [hxu, hxv]
      rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
      · simp [Finset.mem_filter, hv.2]
      · simp [Finset.mem_insert, Finset.mem_filter, hne, hu.2]
    have hle := matchedOn_le_maxMatchedOn hm'
    omega
  have hU_le : U.card ≤ G.subsetPackingNumber (S : Set V) :=
    G.le_subsetPackingNumber_of_isSubsetTwoPacking hU_pack
  have hU_eq : U.card = unmatchedOn S m := by rw [unmatchedOn_def]
  have hdom := two_mul_subsetDominationNumber_le_of_isMatchOn G S hm
  have hadd := matchedOn_add_unmatchedOn S m
  omega

/-- Corollary of the Brešar–Steiner subset domination inequality with global packing number:
$2 \gamma_G(S) \le |S| + \rho(G)$. -/
theorem two_mul_subsetDominationNumber_le_add_packingNumber [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    2 * G.subsetDominationNumber (S : Set V) ≤ S.card + G.packingNumber := by
  calc
    2 * G.subsetDominationNumber (S : Set V)
        ≤ S.card + G.subsetPackingNumber (S : Set V) :=
          G.two_mul_subsetDominationNumber_le_add_subsetPackingNumber S
    _ ≤ S.card + G.subsetPackingNumber Set.univ :=
          Nat.add_le_add_left (G.subsetPackingNumber_mono_set (Set.subset_univ _)) _
    _ = S.card + G.packingNumber := by rw [G.subsetPackingNumber_univ]

/-- Base case of Steiner's `2`-packing function subset domination inequality when every closed
neighborhood intersects `S` in at most `2` vertices. -/
private lemma three_mul_subsetDominationNumber_le_of_card_inter_le_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (hdeg : ∀ v : V, (G.closedNeighborFinset v ∩ S).card ≤ 2) :
    3 * G.subsetDominationNumber (S : Set V) ≤ S.card + G.kPackingNumber 2 := by
  classical
  let B := overlapGraph G
  obtain ⟨m, hm, hmax⟩ := B.exists_isMatchOn_maxMatchedOn S
  obtain ⟨hodd, hge_eq⟩ := B.gallai_edmonds_structure S
  obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := B.gallaiEdmondsComps_props S
  set D := B.gallaiEdmondsD S
  set A := B.gallaiEdmondsA S
  set Kset := B.gallaiEdmondsComps S
  let K1 := Kset.filter fun K ↦ K.card = 1
  let K3 := Kset.filter fun K ↦ K.card ≠ 1
  let singVerts : Finset V := K1.biUnion id
  let f : V → ℕ := fun u ↦
    if u ∈ singVerts then 2 else if u ∈ S \ A then 1 else 0
  have hsing_sub_D : singVerts ⊆ D := by
    intro u hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨K, hK, huK⟩ := hu
    exact (hCbasic K (Finset.mem_filter.mp hK).1).2.1 huK
  have hsing_sub_SA : singVerts ⊆ S \ A := by
    intro u hu
    have huD : u ∈ D := hsing_sub_D hu
    exact Finset.mem_sdiff.mpr ⟨B.gallaiEdmondsD_subset S huD,
      Finset.disjoint_left.mp (B.disjoint_gallaiEdmondsD_gallaiEdmondsA S) huD⟩
  have hsing_no_adj : ∀ u ∈ singVerts, ∀ w ∈ S \ A, ¬ B.Adj u w := by
    intro u hu w hw hadj
    obtain ⟨K, hK1, huK⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hK, hKcard⟩ := Finset.mem_filter.mp hK1
    obtain ⟨hwS, hwNotA⟩ := Finset.mem_sdiff.mp hw
    by_cases hwD : w ∈ D
    · have hwK : w ∈ K := hCclosed K hK u huK w hwD hadj
      have hne : u ≠ w := hadj.1
      have hpair : ({u, w} : Finset V) ⊆ K := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact huK
        · exact hwK
      have hge2 : 2 ≤ K.card := by
        calc
          2 = ({u, w} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ K.card := Finset.card_le_card hpair
      omega
    · exact hwNotA (mem_gallaiEdmondsA.mpr ⟨hwS, hwD, u, hsing_sub_D hu, hadj⟩)
  have hf_pack : G.IsKPackingFunction 2 f := by
    rw [G.isKPackingFunction_iff_sum_closedNeighborFinset]
    intro v
    have hsplit : ∑ x ∈ G.closedNeighborFinset v, f x =
        ∑ x ∈ G.closedNeighborFinset v ∩ S, f x := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun x hx hxNot ↦ ?_
      have hxNotS : x ∉ S := fun hxS ↦ hxNot (Finset.mem_inter.mpr ⟨hx, hxS⟩)
      have hxNotSA : x ∉ S \ A := fun h ↦ hxNotS (Finset.mem_sdiff.mp h).1
      have hxNotSing : x ∉ singVerts := fun h ↦ hxNotSA (hsing_sub_SA h)
      simp only [f, hxNotSing, hxNotSA, ↓reduceIte]
    rw [hsplit]
    set T := G.closedNeighborFinset v ∩ S
    have hTle : T.card ≤ 2 := hdeg v
    have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]; simp
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      rw [hu, Finset.sum_singleton]
      dsimp only [f]
      split_ifs <;> omega
    · obtain ⟨u, w, huw, hTuw⟩ := Finset.card_eq_two.mp h2
      rw [hTuw, Finset.sum_pair huw]
      have huT : u ∈ T := hTuw ▸ Finset.mem_insert_self u {w}
      have hwT : w ∈ T := hTuw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
      have hv_in : v ∈ G.closedNeighborSet u ∩ G.closedNeighborSet w := by
        have hvu := (G.mem_closedNeighborFinset v u).mp (Finset.mem_inter.mp huT).1
        have hvw := (G.mem_closedNeighborFinset v w).mp (Finset.mem_inter.mp hwT).1
        refine ⟨?_, ?_⟩
        · rcases hvu with huv | hadj
          · rw [huv]; exact G.self_mem_closedNeighborSet v
          · exact (G.mem_closedNeighborSet u v).mpr (Or.inr hadj.symm)
        · rcases hvw with hwv | hadj
          · rw [hwv]; exact G.self_mem_closedNeighborSet v
          · exact (G.mem_closedNeighborSet w v).mpr (Or.inr hadj.symm)
      have hadj : B.Adj u w := ⟨huw, v, hv_in⟩
      by_cases huSA : u ∈ S \ A
      · by_cases hwSA : w ∈ S \ A
        · have huNot : u ∉ singVerts := fun huSing ↦ hsing_no_adj u huSing w hwSA hadj
          have hwNot : w ∉ singVerts := fun hwSing ↦ hsing_no_adj w hwSing u huSA hadj.symm
          simp only [f, huNot, hwNot, huSA, hwSA, ↓reduceIte]
          omega
        · have hwNot : w ∉ singVerts := fun hwSing ↦ hwSA (hsing_sub_SA hwSing)
          dsimp only [f]
          simp only [hwNot, hwSA, ↓reduceIte, add_zero]
          split_ifs <;> omega
      · have huNot : u ∉ singVerts := fun huSing ↦ huSA (hsing_sub_SA huSing)
        dsimp only [f]
        simp only [huNot, huSA, ↓reduceIte, zero_add]
        split_ifs <;> omega
  have hsum_f : ∑ x : V, f x = (S \ A).card + singVerts.card := by
    have h1 : ∑ x : V, f x = ∑ x ∈ S \ A, f x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hxNot ↦ ?_
      have hxNotSing : x ∉ singVerts := fun h ↦ hxNot (hsing_sub_SA h)
      simp only [f, hxNotSing, hxNot, ↓reduceIte]
    rw [h1]
    have hsplit_SA : S \ A = singVerts ∪ ((S \ A) \ singVerts) :=
      (Finset.union_sdiff_of_subset hsing_sub_SA).symm
    have hdisj_SA : Disjoint singVerts ((S \ A) \ singVerts) := Finset.disjoint_sdiff
    rw [hsplit_SA, Finset.sum_union hdisj_SA]
    have hsum1 : ∑ x ∈ singVerts, f x = 2 * singVerts.card := by
      have : ∀ x ∈ singVerts, f x = 2 := fun x hx ↦ by simp only [f, hx, ↓reduceIte]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ x ∈ (S \ A) \ singVerts, f x = ((S \ A) \ singVerts).card := by
      have : ∀ x ∈ (S \ A) \ singVerts, f x = 1 := fun x hx ↦ by
        obtain ⟨hxSA, hxNot⟩ := Finset.mem_sdiff.mp hx
        simp only [f, hxNot, hxSA, ↓reduceIte]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum1, hsum2]
    have hcard_SA := Finset.card_sdiff_add_card_eq_card hsing_sub_SA
    rw [← hsplit_SA]
    omega
  have hsing_card : singVerts.card = K1.card := by
    have hdisj1 : (K1 : Set (Finset V)).PairwiseDisjoint id :=
      hCdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ Kset))
    rw [Finset.card_biUnion hdisj1]
    have h1 : ∑ K ∈ K1, K.card = ∑ _K ∈ K1, 1 :=
      Finset.sum_congr rfl fun K hK ↦ (Finset.mem_filter.mp hK).2
    simpa using h1
  have hD_card : D.card = ∑ K ∈ Kset, K.card := by
    rw [← hCun, Finset.card_biUnion hCdisj]
    rfl
  have hdisjK : Disjoint K1 K3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunK : K1 ∪ K3 = Kset := by
    ext K
    simp only [Finset.mem_union, Finset.mem_filter, K1, K3]
    constructor
    · rintro (⟨hK, _⟩ | ⟨hK, _⟩) <;> exact hK
    · intro hK
      by_cases hc : K.card = 1
      · exact Or.inl ⟨hK, hc⟩
      · exact Or.inr ⟨hK, hc⟩
  have hKset_split : Kset.card = K1.card + K3.card := by
    rw [← hunK, Finset.card_union_of_disjoint hdisjK]
  have hK3_ge3 : ∀ K ∈ K3, 3 ≤ K.card := by
    intro K hK3
    obtain ⟨hK, hne1⟩ := Finset.mem_filter.mp hK3
    obtain ⟨r, hr⟩ := hodd K hK
    omega
  have hD_ge : K1.card + 3 * K3.card ≤ D.card := by
    rw [hD_card, ← hunK, Finset.sum_union hdisjK]
    have h1 : ∑ K ∈ K1, K.card = K1.card := by
      have h1' : ∑ K ∈ K1, K.card = ∑ _K ∈ K1, 1 :=
        Finset.sum_congr rfl fun K hK ↦ (Finset.mem_filter.mp hK).2
      rw [h1']; simp
    have h3 : 3 * K3.card ≤ ∑ K ∈ K3, K.card := by
      calc
        3 * K3.card = ∑ _K ∈ K3, 3 := by simp [mul_comm]
        _ ≤ ∑ K ∈ K3, K.card := Finset.sum_le_sum hK3_ge3
    omega
  have hD_le_SA : D.card ≤ (S \ A).card := by
    refine Finset.card_le_card fun x hxD ↦ Finset.mem_sdiff.mpr ?_
    exact ⟨B.gallaiEdmondsD_subset S hxD,
      Finset.disjoint_left.mp (B.disjoint_gallaiEdmondsD_gallaiEdmondsA S) hxD⟩
  have hSA_card : (S \ A).card + A.card = S.card :=
    Finset.card_sdiff_add_card_eq_card (B.gallaiEdmondsA_subset S)
  have hf_le : ∑ x : V, f x ≤ G.kPackingNumber 2 := G.sum_le_kPackingNumber hf_pack
  have hdom := two_mul_subsetDominationNumber_le_of_isMatchOn G S hm
  rw [hmax] at hdom
  omega

/-- **Steiner's `2`-packing function subset domination inequality**: for every finite graph `G`
and every vertex subset `S`, $3 \gamma_G(S) \le |S| + \rho^{\{2\}}(G)$. -/
theorem three_mul_subsetDominationNumber_le_add_kPackingNumber [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    3 * G.subsetDominationNumber (S : Set V) ≤ S.card + G.kPackingNumber 2 := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    subst hcard
    by_cases hdeg : ∀ v : V, (G.closedNeighborFinset v ∩ S).card ≤ 2
    · exact three_mul_subsetDominationNumber_le_of_card_inter_le_two G S hdeg
    · push Not at hdeg
      obtain ⟨v, hv⟩ := hdeg
      let S' : Finset V := S \ G.closedNeighborFinset v
      have hS'_card : S'.card + (G.closedNeighborFinset v ∩ S).card = S.card := by
        have hsub : G.closedNeighborFinset v ∩ S ⊆ S := Finset.inter_subset_right
        have heq : S \ (G.closedNeighborFinset v ∩ S) = S' := by
          ext x; simp [S']
        rw [← heq]
        exact Finset.card_sdiff_add_card_eq_card hsub
      have hlt : S'.card < S.card := by omega
      have hih := ih S'.card hlt S' rfl
      have hS_sub : (S : Set V) ⊆ (S' : Set V) ∪ G.closedNeighborSet v := by
        intro x hx
        by_cases hxv : x ∈ G.closedNeighborSet v
        · exact Or.inr hxv
        · refine Or.inl (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hx, ?_⟩))
          rwa [← Finset.mem_coe, G.coe_closedNeighborFinset]
      have hdom_v : G.subsetDominationNumber (G.closedNeighborSet v) ≤ 1 := by
        have hv_dom :
            G.IsSubsetDominatingSet (G.closedNeighborSet v) (({v} : Finset V) : Set V) := by
          rw [isSubsetDominatingSet_def, Finset.coe_singleton, G.setClosedNeighborSet_singleton]
        exact (G.subsetDominationNumber_le_of_isSubsetDominatingSet hv_dom).trans_eq
          (Finset.card_singleton v)
      have hdom_step : G.subsetDominationNumber (S : Set V) ≤
          G.subsetDominationNumber (S' : Set V) + 1 := by
        calc
          G.subsetDominationNumber (S : Set V)
              ≤ G.subsetDominationNumber ((S' : Set V) ∪ G.closedNeighborSet v) :=
                G.subsetDominationNumber_mono_set hS_sub
          _ ≤ G.subsetDominationNumber (S' : Set V) +
                G.subsetDominationNumber (G.closedNeighborSet v) :=
                G.subsetDominationNumber_union_le _ _
          _ ≤ G.subsetDominationNumber (S' : Set V) + 1 :=
                Nat.add_le_add_left hdom_v _
      omega

end SubsetDominationBounds

/-! ### 4. Benchmark Witnesses -/

section Witnesses

/-- On a nonempty complete graph, $\rho^{\{k\}}(K_n) = k$. -/
theorem kPackingNumber_top {V : Type*} [Fintype V] [Nonempty V] (k : ℕ) :
    (⊤ : SimpleGraph V).kPackingNumber k = k := by
  refine le_antisymm ?_ ?_
  · have h := (⊤ : SimpleGraph V).kPackingNumber_le_mul_dominationNumber k
    simpa [SimpleGraph.dominationNumber_top] using h
  · have h := (⊤ : SimpleGraph V).mul_packingNumber_le_kPackingNumber k
    simpa [SimpleGraph.packingNumber_top] using h

/-- On an edgeless graph, $\rho^{\{k\}}(\overline{K_n}) = k \cdot n$. -/
theorem kPackingNumber_bot {V : Type*} [Fintype V] (k : ℕ) :
    (⊥ : SimpleGraph V).kPackingNumber k = k * Fintype.card V := by
  refine le_antisymm ?_ ?_
  · have h := (⊥ : SimpleGraph V).kPackingNumber_le_mul_dominationNumber k
    simpa [SimpleGraph.dominationNumber_bot] using h
  · have h := (⊥ : SimpleGraph V).mul_packingNumber_le_kPackingNumber k
    simpa [SimpleGraph.packingNumber_bot] using h

/-- On the 4-cycle $C_4$, $\rho^{\{2\}}(C_4) = 2$ (witnessed by placing weight `1` on two
opposite vertices, matching $2 \rho(C_4) = 2 < 4 = 2 \gamma(C_4)$). -/
theorem kPackingNumber_cycleGraph_four_two :
    (cycleGraph 4).kPackingNumber 2 = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf, hsum⟩ := (cycleGraph 4).exists_isKPackingFunction_sum_eq_kPackingNumber 2
    rw [← hsum]
    have hfn := (cycleGraph 4).isKPackingFunction_iff_sum_closedNeighborFinset 2 f |>.mp hf
    have h0 := hfn 0
    have h1 := hfn 1
    have h2 := hfn 2
    have h3 := hfn 3
    have hc0 : (cycleGraph 4).closedNeighborFinset 0 = {0, 1, 3} := by
      ext x
      rw [SimpleGraph.mem_closedNeighborFinset, SimpleGraph.cycleGraph_adj]
      fin_cases x <;> decide
    have hc1 : (cycleGraph 4).closedNeighborFinset 1 = {0, 1, 2} := by
      ext x
      rw [SimpleGraph.mem_closedNeighborFinset, SimpleGraph.cycleGraph_adj]
      fin_cases x <;> decide
    have hc2 : (cycleGraph 4).closedNeighborFinset 2 = {1, 2, 3} := by
      ext x
      rw [SimpleGraph.mem_closedNeighborFinset, SimpleGraph.cycleGraph_adj]
      fin_cases x <;> decide
    have hc3 : (cycleGraph 4).closedNeighborFinset 3 = {0, 2, 3} := by
      ext x
      rw [SimpleGraph.mem_closedNeighborFinset, SimpleGraph.cycleGraph_adj]
      fin_cases x <;> decide
    rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h0 h1 h2 h3
    rw [Fin.sum_univ_four]
    omega
  · have h := (cycleGraph 4).mul_packingNumber_le_kPackingNumber 2
    simpa [SimpleGraph.packingNumber_cycleGraph_four] using h

end Witnesses

end SimpleGraph
