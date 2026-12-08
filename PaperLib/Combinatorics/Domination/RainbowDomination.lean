module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rainbow Domination and Rainbow Domatic Number

Combinatorial foundations for $k$-rainbow domination (Brešar–Henning–Rall, 2008) and the
$k$-rainbow domatic number (Sheikholeslami–Volkmann, 2012) on canonical Mathlib `SimpleGraph`
carriers.

A function `f : V → Finset (Fin k)` is a `$k$-rainbow dominating function` (`IsRainbowDomFun`) on
`G` if every vertex `v` with `f v = ∅` sees all `k` colors of `Fin k` across its neighbors
`G.neighborSet v`. Its weight is `rainbowDomWeight f = ∑ v, (f v).card`, and the `$k$-rainbow
domination number` `G.rainbowDomNumber k` ($\gamma_{rk}(G)$) is the minimum weight of such a
function on finite `G`. A `$k$-rainbow dominating family` (`IsRainbowDomFamily`) is a finset `F` of
`$k$-rainbow dominating functions` satisfying `∑ f ∈ F, (f v).card ≤ k` at every vertex `v`, and
the `$k$-rainbow domatic number` `G.rainbowDomaticNumber k` ($d_{rk}(G)$) is the maximum size of
such a family.

We establish full APIs (isomorphism invariance, subgraph monotonicity, color-permutation invariance,
exact values on edgeless graphs and `$1$-rainbow` coincidence with `dominationNumber`), the
universal order lower bound `k ≤ G.rainbowDomNumber k` when `k ≤ Fintype.card V`, the
Sheikholeslami–Volkmann product bound `γ_{rk}(G) * d_{rk}(G) ≤ k * |V(G)|`, the minimum-degree
upper bound `d_{rk}(G) ≤ δ(G) + k` for nonempty `G` and `k ≥ 1`, the universal lower bound
`k ≤ d_{rk}(G)` for nonempty `G`, and concrete witnesses on `K_2` and `\overline{K_2}`.

## Main declarations

- `SimpleGraph.IsRainbowDomFun`, `isRainbowDomFun_def`, `isRainbowDomFun_iff`,
  `isRainbowDomFun_iff_biUnion_eq_univ`, `isRainbowDomFun_zero`, `isRainbowDomFun_const_singleton`,
  `isRainbowDomFun_const_univ`, `IsRainbowDomFun.of_le`, `IsRainbowDomFun.map_colors`,
  `Iso.isRainbowDomFun_comp_symm_iff`, `isRainbowDomFun_one_iff_isDominatingSet`.
- `SimpleGraph.rainbowDomWeight`, `rainbowDomWeight_def`, `rainbowDomWeight_le_mul_card`,
  `rainbowDomWeight_map_colors`, `Iso.rainbowDomWeight_comp_symm`.
- `SimpleGraph.rainbowDomNumber`, `rainbowDomNumber_def`,
  `exists_isRainbowDomFun_weight_eq_rainbowDomNumber`, `rainbowDomNumber_le_of_isRainbowDomFun`,
  `rainbowDomNumber_le_mul_card`, `rainbowDomNumber_le_card_of_pos`, `rainbowDomNumber_zero`,
  `rainbowDomNumber_of_isEmpty`, `le_rainbowDomNumber_of_le_card`, `rainbowDomNumber_anti_graph`,
  `Iso.rainbowDomNumber_eq`, `rainbowDomNumber_bot`, `rainbowDomNumber_one_eq_dominationNumber`.
- `SimpleGraph.IsRainbowDomFamily`, `isRainbowDomFamily_def`, `isRainbowDomFamily_iff`,
  `IsRainbowDomFamily.mono`, `IsRainbowDomFamily.of_le`, `Iso.isRainbowDomFamily_image_iff`,
  `isRainbowDomFamily_const_singletons`.
- `SimpleGraph.rainbowDomaticNumber`, `rainbowDomaticNumber_def`,
  `exists_isRainbowDomFamily_card_eq_rainbowDomaticNumber`,
  `card_le_rainbowDomaticNumber_of_isRainbowDomFamily`, `le_rainbowDomaticNumber_of_indexed`,
  `le_rainbowDomaticNumber_self`, `Iso.rainbowDomaticNumber_eq`, `rainbowDomaticNumber_mono_graph`,
  `rainbowDomNumber_mul_rainbowDomaticNumber_le`, `rainbowDomaticNumber_le_minDegree_add`.
- Nontrivial witnesses: `SimpleGraph.rainbowDomNumber_top_fin_two_two`,
  `SimpleGraph.rainbowDomNumber_bot_fin_two_three`,
  `SimpleGraph.rainbowDomaticNumber_top_fin_two_two`,
  `SimpleGraph.not_isRainbowDomFun_bot_fin_two_empty`.
-/

public section

namespace SimpleGraph

/-! ### 1. k-Rainbow Dominating Functions -/

section RainbowFun

variable {V W : Type*}

/-- A function `f : V → Finset (Fin k)` is a `k`-rainbow dominating function on `G` if every
vertex `v` with `f v = ∅` has every color `c : Fin k` appearing in `f u` for some neighbor
`u` of `v`. -/
@[expose] def IsRainbowDomFun (G : SimpleGraph V) (k : ℕ) (f : V → Finset (Fin k)) : Prop :=
  ∀ v : V, f v = ∅ → ∀ c : Fin k, ∃ u : V, G.Adj v u ∧ c ∈ f u

/-- Definitional expansion of `SimpleGraph.IsRainbowDomFun`. -/
lemma isRainbowDomFun_def (G : SimpleGraph V) (k : ℕ) (f : V → Finset (Fin k)) :
    G.IsRainbowDomFun k f = (∀ v : V, f v = ∅ → ∀ c : Fin k, ∃ u : V, G.Adj v u ∧ c ∈ f u) :=
  rfl

@[simp, grind =]
theorem isRainbowDomFun_iff (G : SimpleGraph V) (k : ℕ) (f : V → Finset (Fin k)) :
    G.IsRainbowDomFun k f ↔ ∀ v : V, f v = ∅ → ∀ c : Fin k, ∃ u : V, G.Adj v u ∧ c ∈ f u :=
  Iff.rfl

/-- Every function `V → Finset (Fin 0)` is vacuously a `0`-rainbow dominating function. -/
theorem isRainbowDomFun_zero (G : SimpleGraph V) (f : V → Finset (Fin 0)) :
    G.IsRainbowDomFun 0 f := fun _ _ c ↦ Fin.elim0 c

/-- A constant singleton assignment `fun _ ↦ {c}` is always a `k`-rainbow dominating function. -/
theorem isRainbowDomFun_const_singleton (G : SimpleGraph V) {k : ℕ} (c : Fin k) :
    G.IsRainbowDomFun k (fun _ ↦ {c}) := fun _ h ↦
  absurd h (Finset.singleton_ne_empty c)

/-- The constant `Finset.univ` assignment is a `k`-rainbow dominating function on every graph. -/
theorem isRainbowDomFun_const_univ (G : SimpleGraph V) (k : ℕ) :
    G.IsRainbowDomFun k (fun _ ↦ Finset.univ) := fun _ h c ↦
  absurd (h ▸ Finset.mem_univ c) (Finset.notMem_empty c)

/-- Finite neighborhood `biUnion` characterization of `IsRainbowDomFun`. -/
theorem isRainbowDomFun_iff_biUnion_eq_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (f : V → Finset (Fin k)) :
    G.IsRainbowDomFun k f ↔ ∀ v : V, f v = ∅ → (G.neighborFinset v).biUnion f = Finset.univ := by
  simp only [isRainbowDomFun_iff, Finset.eq_univ_iff_forall, Finset.mem_biUnion, mem_neighborFinset]

/-- Spanning-subgraph monotonicity: every `k`-rainbow dominating function of `G` remains one on any
supergraph `H ≥ G`. -/
theorem IsRainbowDomFun.of_le {G H : SimpleGraph V} {k : ℕ} {f : V → Finset (Fin k)}
    (hf : G.IsRainbowDomFun k f) (hGH : G ≤ H) : H.IsRainbowDomFun k f := fun v hv c ↦
  let ⟨u, hadj, hc⟩ := hf v hv c; ⟨u, hGH hadj, hc⟩

/-- Permuting colors via `σ : Fin k ≃ Fin k` preserves `k`-rainbow dominating functions. -/
theorem IsRainbowDomFun.map_colors {G : SimpleGraph V} {k : ℕ} {f : V → Finset (Fin k)}
    (hf : G.IsRainbowDomFun k f) (σ : Fin k ≃ Fin k) :
    G.IsRainbowDomFun k (fun v ↦ (f v).map σ.toEmbedding) := by
  intro v hv c
  have hfv : f v = ∅ := by simpa [Finset.map_eq_empty] using hv
  obtain ⟨u, hadj, hc⟩ := hf v hfv (σ.symm c)
  exact ⟨u, hadj, Finset.mem_map.mpr ⟨σ.symm c, hc, σ.apply_symm_apply c⟩⟩

/-- Transfer of `IsRainbowDomFun` across a graph isomorphism `e : G ≃g H`. -/
theorem Iso.isRainbowDomFun_comp_symm_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (f : V → Finset (Fin k)) :
    H.IsRainbowDomFun k (f ∘ e.symm) ↔ G.IsRainbowDomFun k f := by
  refine ⟨fun h v hv c ↦ ?_, fun h w hw c ↦ ?_⟩
  · obtain ⟨w, hadj, hc⟩ := h (e v) (by simpa using hv) c
    exact ⟨e.symm w, e.map_adj_iff.mp (by simpa using hadj), hc⟩
  · obtain ⟨v, hadj, hc⟩ := h (e.symm w) hw c
    exact ⟨e v, by simpa using e.map_adj_iff.mpr hadj, by simpa using hc⟩

/-- For `k = 1`, `G.IsRainbowDomFun 1 f` holds iff `{v | f v ≠ ∅}` is a dominating set of `G`. -/
theorem isRainbowDomFun_one_iff_isDominatingSet (G : SimpleGraph V) (f : V → Finset (Fin 1)) :
    G.IsRainbowDomFun 1 f ↔ G.IsDominatingSet {v | f v ≠ ∅} := by
  rw [isDominatingSet_iff]
  refine ⟨fun hf v ↦ or_iff_not_imp_left.mpr fun hv ↦ ?_, fun hdom v hv c ↦ ?_⟩
  · have hfv : f v = ∅ := not_not.mp hv
    obtain ⟨u, hadj, hc⟩ := hf v hfv 0
    exact ⟨u, Finset.ne_empty_of_mem hc, hadj⟩
  · have hnot : v ∉ {w : V | f w ≠ ∅} := by simp [hv]
    obtain ⟨u, hu, hadj⟩ := (hdom v).resolve_left hnot
    obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hu
    have hcd : c = d := Subsingleton.elim c d
    exact ⟨u, hadj, hcd ▸ hd⟩

end RainbowFun

/-! ### 2. Weight and k-Rainbow Domination Number -/

section RainbowNumber

variable {V W : Type*}

/-- The total weight `∑ v : V, (f v).card` of a `k`-rainbow dominating assignment `f`. -/
@[expose] def rainbowDomWeight [Fintype V] {k : ℕ} (f : V → Finset (Fin k)) : ℕ :=
  ∑ v : V, (f v).card

/-- Definitional expansion of `SimpleGraph.rainbowDomWeight`. -/
lemma rainbowDomWeight_def [Fintype V] {k : ℕ} (f : V → Finset (Fin k)) :
    rainbowDomWeight f = ∑ v : V, (f v).card := rfl

/-- Any function `f : V → Finset (Fin k)` has weight at most `k * Fintype.card V`. -/
theorem rainbowDomWeight_le_mul_card [Fintype V] {k : ℕ} (f : V → Finset (Fin k)) :
    rainbowDomWeight f ≤ k * Fintype.card V := by
  calc
    rainbowDomWeight f = ∑ v : V, (f v).card := rfl
    _ ≤ ∑ _v : V, k := Finset.sum_le_sum fun v _ ↦ by
        simpa using (f v).card_le_univ
    _ = k * Fintype.card V := by simp [mul_comm]

/-- Permuting colors preserves `rainbowDomWeight`. -/
@[simp]
theorem rainbowDomWeight_map_colors [Fintype V] {k : ℕ} (f : V → Finset (Fin k))
    (σ : Fin k ≃ Fin k) :
    rainbowDomWeight (fun v ↦ (f v).map σ.toEmbedding) = rainbowDomWeight f := by
  simp [rainbowDomWeight_def]

/-- Graph isomorphisms preserve `rainbowDomWeight`. -/
theorem Iso.rainbowDomWeight_comp_symm [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} (f : V → Finset (Fin k)) :
    rainbowDomWeight (f ∘ e.symm) = rainbowDomWeight f := by
  rw [rainbowDomWeight_def, rainbowDomWeight_def]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- The **$k$-rainbow domination number** `G.rainbowDomNumber k` ($\gamma_{rk}(G)$) of a finite
simple graph `G`: the minimum weight of a `k`-rainbow dominating function on `G`. -/
@[expose] noncomputable def rainbowDomNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {w : ℕ | ∃ f : V → Finset (Fin k), G.IsRainbowDomFun k f ∧ rainbowDomWeight f = w}

/-- Definitional expansion of `SimpleGraph.rainbowDomNumber`. -/
lemma rainbowDomNumber_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.rainbowDomNumber k =
      sInf {w : ℕ | ∃ f : V → Finset (Fin k), G.IsRainbowDomFun k f ∧ rainbowDomWeight f = w} :=
  rfl

/-- Every finite simple graph admits a `k`-rainbow dominating function achieving
`G.rainbowDomNumber k`. -/
theorem exists_isRainbowDomFun_weight_eq_rainbowDomNumber [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    ∃ f : V → Finset (Fin k), G.IsRainbowDomFun k f ∧ rainbowDomWeight f = G.rainbowDomNumber k :=
  Nat.sInf_mem (s := {w : ℕ | ∃ f : V → Finset (Fin k), G.IsRainbowDomFun k f ∧
    rainbowDomWeight f = w}) ⟨_, fun _ ↦ Finset.univ, isRainbowDomFun_const_univ G k, rfl⟩

/-- The weight of any `k`-rainbow dominating function bounds `G.rainbowDomNumber k` from above. -/
theorem rainbowDomNumber_le_of_isRainbowDomFun [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → Finset (Fin k)} (hf : G.IsRainbowDomFun k f) :
    G.rainbowDomNumber k ≤ rainbowDomWeight f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- Trivial upper bound: `G.rainbowDomNumber k ≤ k * Fintype.card V`. -/
theorem rainbowDomNumber_le_mul_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.rainbowDomNumber k ≤ k * Fintype.card V :=
  (rainbowDomNumber_le_of_isRainbowDomFun (isRainbowDomFun_const_univ G k)).trans
    (rainbowDomWeight_le_mul_card _)

/-- For `1 ≤ k`, the constant singleton function gives `G.rainbowDomNumber k ≤ Fintype.card V`. -/
theorem rainbowDomNumber_le_card_of_pos [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.rainbowDomNumber k ≤ Fintype.card V := by
  have hle := rainbowDomNumber_le_of_isRainbowDomFun
    (isRainbowDomFun_const_singleton G (⟨0, hk⟩ : Fin k))
  simpa [rainbowDomWeight_def] using hle

/-- For `k = 0`, `G.rainbowDomNumber 0 = 0`. -/
@[simp]
theorem rainbowDomNumber_zero [Fintype V] (G : SimpleGraph V) : G.rainbowDomNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using G.rainbowDomNumber_le_mul_card 0)

/-- On an empty vertex set, `G.rainbowDomNumber k = 0`. -/
@[simp]
theorem rainbowDomNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.rainbowDomNumber k = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [Fintype.card_eq_zero] using G.rainbowDomNumber_le_mul_card k)

/-- Universal order lower bound: whenever `k ≤ Fintype.card V`, `k ≤ G.rainbowDomNumber k`. -/
theorem le_rainbowDomNumber_of_le_card [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) : k ≤ G.rainbowDomNumber k := by
  classical
  obtain ⟨f, hf, hw⟩ := G.exists_isRainbowDomFun_weight_eq_rainbowDomNumber k
  rw [← hw, rainbowDomWeight_def]
  by_cases hem : ∃ v : V, f v = ∅
  · obtain ⟨v, hv⟩ := hem
    have hcov : (Finset.univ : Finset (Fin k)) ⊆ (Finset.univ.erase v).biUnion f := by
      intro c _
      obtain ⟨u, hadj, hcu⟩ := hf v hv c
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm,
        Finset.mem_univ u⟩, hcu⟩
    calc
      k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
      _ ≤ ((Finset.univ.erase v).biUnion f).card := Finset.card_le_card hcov
      _ ≤ ∑ u ∈ Finset.univ.erase v, (f u).card := Finset.card_biUnion_le
      _ ≤ ∑ u : V, (f u).card :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset v Finset.univ)
  · push Not at hem
    calc
      k ≤ Fintype.card V := hk
      _ = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v : V, (f v).card :=
          Finset.sum_le_sum fun v _ ↦ Finset.card_pos.mpr (hem v)

/-- Spanning-subgraph anti-monotonicity: if `G ≤ H`, then
`H.rainbowDomNumber k ≤ G.rainbowDomNumber k`. -/
theorem rainbowDomNumber_anti_graph [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) (k : ℕ) :
    H.rainbowDomNumber k ≤ G.rainbowDomNumber k := by
  obtain ⟨f, hf, hw⟩ := G.exists_isRainbowDomFun_weight_eq_rainbowDomNumber k
  exact hw ▸ rainbowDomNumber_le_of_isRainbowDomFun (hf.of_le h)

/-- Graph isomorphisms preserve the `k`-rainbow domination number. -/
theorem Iso.rainbowDomNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.rainbowDomNumber k = H.rainbowDomNumber k := by
  apply le_antisymm
  · obtain ⟨g, hg, hwg⟩ := H.exists_isRainbowDomFun_weight_eq_rainbowDomNumber k
    have hg' : G.IsRainbowDomFun k (g ∘ e) := by
      simpa using (e.symm.isRainbowDomFun_comp_symm_iff k g).mpr hg
    calc
      G.rainbowDomNumber k ≤ rainbowDomWeight (g ∘ e) := rainbowDomNumber_le_of_isRainbowDomFun hg'
      _ = rainbowDomWeight g := by simpa using e.symm.rainbowDomWeight_comp_symm g
      _ = H.rainbowDomNumber k := hwg
  · obtain ⟨f, hf, hwf⟩ := G.exists_isRainbowDomFun_weight_eq_rainbowDomNumber k
    have hf' : H.IsRainbowDomFun k (f ∘ e.symm) := (e.isRainbowDomFun_comp_symm_iff k f).mpr hf
    calc
      H.rainbowDomNumber k ≤ rainbowDomWeight (f ∘ e.symm) :=
        rainbowDomNumber_le_of_isRainbowDomFun hf'
      _ = rainbowDomWeight f := e.rainbowDomWeight_comp_symm f
      _ = G.rainbowDomNumber k := hwf

/-- On the edgeless graph `⊥`, `γ_{rk}(⊥)` equals `0` when `k = 0` and `|V|` when `k ≥ 1`. -/
@[simp]
theorem rainbowDomNumber_bot (V : Type*) [Fintype V] (k : ℕ) :
    (⊥ : SimpleGraph V).rainbowDomNumber k = if k = 0 then 0 else Fintype.card V := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    apply le_antisymm ((⊥ : SimpleGraph V).rainbowDomNumber_le_card_of_pos (Nat.pos_of_ne_zero hk))
    obtain ⟨f, hf, hw⟩ := (⊥ : SimpleGraph V).exists_isRainbowDomFun_weight_eq_rainbowDomNumber k
    rw [← hw, rainbowDomWeight_def]
    have hne : ∀ v : V, f v ≠ ∅ := fun v hv ↦ by
      obtain ⟨u, hadj, _⟩ := hf v hv ⟨0, Nat.pos_of_ne_zero hk⟩
      exact hadj
    calc
      Fintype.card V = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v : V, (f v).card :=
          Finset.sum_le_sum fun v _ ↦ Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hne v))

/-- The `1`-rainbow domination number equals the ordinary domination number:
`G.rainbowDomNumber 1 = G.dominationNumber`. -/
theorem rainbowDomNumber_one_eq_dominationNumber [Fintype V] (G : SimpleGraph V) :
    G.rainbowDomNumber 1 = G.dominationNumber := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    let f : V → Finset (Fin 1) := fun v ↦ if v ∈ S then Finset.univ else ∅
    have hf : G.IsRainbowDomFun 1 f := by
      rw [isRainbowDomFun_one_iff_isDominatingSet]
      have hset : {v : V | f v ≠ ∅} = (S : Set V) := by
        ext v; by_cases hv : v ∈ S <;> simp [f, hv]
      rwa [hset]
    have hw : rainbowDomWeight f = S.card := by
      rw [rainbowDomWeight_def]
      calc
        ∑ v : V, (f v).card = ∑ v : V, (if v ∈ S then 1 else 0) :=
            Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ S <;> simp [f, hv]
        _ = S.card := by simp
    calc
      G.rainbowDomNumber 1 ≤ rainbowDomWeight f := rainbowDomNumber_le_of_isRainbowDomFun hf
      _ = S.card := hw
      _ = G.dominationNumber := hcard
  · obtain ⟨f, hf, hw⟩ := G.exists_isRainbowDomFun_weight_eq_rainbowDomNumber 1
    let S : Finset V := Finset.univ.filter fun v ↦ f v ≠ ∅
    have hdom : G.IsDominatingSet (S : Set V) := by
      have hset : (S : Set V) = {v : V | f v ≠ ∅} := by ext v; simp [S]
      rw [hset]
      exact (isRainbowDomFun_one_iff_isDominatingSet G f).mp hf
    have hle : S.card ≤ rainbowDomWeight f := by
      rw [rainbowDomWeight_def, Finset.card_filter]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases hv : f v ≠ ∅
      · simpa [hv] using Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hv)
      · simp [hv]
    exact (G.dominationNumber_le_of_isDominatingSet hdom).trans (hle.trans_eq hw)

end RainbowNumber

/-! ### 3. k-Rainbow Dominating Families and Domatic Number -/

section RainbowDomatic

variable {V W : Type*}

/-- A finite set `F` of assignments `V → Finset (Fin k)` is a **`k`-rainbow dominating family**
on `G` if every `f ∈ F` is a `k`-rainbow dominating function on `G` and `∑ f ∈ F, (f v).card ≤ k`
for every vertex `v ∈ V`. -/
@[expose] def IsRainbowDomFamily (G : SimpleGraph V) (k : ℕ) (F : Finset (V → Finset (Fin k))) :
    Prop :=
  (∀ f ∈ F, G.IsRainbowDomFun k f) ∧ ∀ v : V, ∑ f ∈ F, (f v).card ≤ k

/-- Definitional expansion of `SimpleGraph.IsRainbowDomFamily`. -/
lemma isRainbowDomFamily_def (G : SimpleGraph V) (k : ℕ) (F : Finset (V → Finset (Fin k))) :
    G.IsRainbowDomFamily k F =
      ((∀ f ∈ F, G.IsRainbowDomFun k f) ∧ ∀ v : V, ∑ f ∈ F, (f v).card ≤ k) := rfl

@[simp, grind =]
theorem isRainbowDomFamily_iff (G : SimpleGraph V) (k : ℕ) (F : Finset (V → Finset (Fin k))) :
    G.IsRainbowDomFamily k F ↔
      (∀ f ∈ F, G.IsRainbowDomFun k f) ∧ ∀ v : V, ∑ f ∈ F, (f v).card ≤ k := Iff.rfl

/-- Downward subset monotonicity of `IsRainbowDomFamily`. -/
theorem IsRainbowDomFamily.mono {G : SimpleGraph V} {k : ℕ}
    {F₁ F₂ : Finset (V → Finset (Fin k))} (hF : G.IsRainbowDomFamily k F₂) (hsub : F₁ ⊆ F₂) :
    G.IsRainbowDomFamily k F₁ :=
  ⟨fun f hf ↦ hF.1 f (hsub hf), fun v ↦ (Finset.sum_le_sum_of_subset hsub).trans (hF.2 v)⟩

/-- Spanning-subgraph monotonicity: a `k`-rainbow dominating family of `G` remains one on any
supergraph `H ≥ G`. -/
theorem IsRainbowDomFamily.of_le {G H : SimpleGraph V} {k : ℕ}
    {F : Finset (V → Finset (Fin k))} (hF : G.IsRainbowDomFamily k F) (hGH : G ≤ H) :
    H.IsRainbowDomFamily k F :=
  ⟨fun f hf ↦ (hF.1 f hf).of_le hGH, hF.2⟩

/-- Pushing a family forward along a graph isomorphism `e : G ≃g H` preserves
`IsRainbowDomFamily`. -/
theorem Iso.isRainbowDomFamily_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (F : Finset (V → Finset (Fin k))) [Fintype W] :
    H.IsRainbowDomFamily k (F.image fun f ↦ f ∘ e.symm) ↔ G.IsRainbowDomFamily k F := by
  classical
  have hinj : Function.Injective (fun f : V → Finset (Fin k) ↦ f ∘ e.symm) := fun f₁ f₂ h ↦ by
    funext v
    simpa using congr_fun h (e v)
  refine ⟨fun ⟨hdom, hsum⟩ ↦ ⟨fun f hf ↦ ?_, fun v ↦ ?_⟩,
    fun ⟨hdom, hsum⟩ ↦ ⟨fun g hg ↦ ?_, fun w ↦ ?_⟩⟩
  · exact (e.isRainbowDomFun_comp_symm_iff k f).mp (hdom _ (Finset.mem_image_of_mem _ hf))
  · have hsum' := hsum (e v)
    rw [Finset.sum_image (fun f₁ _ f₂ _ h ↦ hinj h)] at hsum'
    simpa using hsum'
  · rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    exact (e.isRainbowDomFun_comp_symm_iff k f).mpr (hdom f hf)
  · rw [Finset.sum_image (fun f₁ _ f₂ _ h ↦ hinj h)]
    exact hsum (e.symm w)

/-- On any nonempty graph `G`, the `k` constant-singleton functions `{fun _ ↦ {c} | c : Fin k}`
form a `k`-rainbow dominating family of cardinality `k`. -/
theorem isRainbowDomFamily_const_singletons (G : SimpleGraph V) [Nonempty V] (k : ℕ)
    [DecidableEq (V → Finset (Fin k))] :
    let F : Finset (V → Finset (Fin k)) := Finset.univ.image (fun c _ ↦ {c})
    G.IsRainbowDomFamily k F ∧ F.card = k := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hinj : Function.Injective (fun (c : Fin k) (_ : V) ↦ ({c} : Finset (Fin k))) := by
    intro c₁ c₂ h
    have hv := congr_fun h v₀
    exact Finset.singleton_injective hv
  refine ⟨⟨fun f hf ↦ ?_, fun v ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp hf with ⟨c, -, rfl⟩
    exact isRainbowDomFun_const_singleton G c
  · rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    simp
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The **$k$-rainbow domatic number** `G.rainbowDomaticNumber k` ($d_{rk}(G)$) of a simple
graph `G`: the supremum cardinality of a finite `k`-rainbow dominating family on `G`. -/
@[expose] noncomputable def rainbowDomaticNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ F : Finset (V → Finset (Fin k)), G.IsRainbowDomFamily k F ∧ F.card = d}

/-- Definitional expansion of `SimpleGraph.rainbowDomaticNumber`. -/
lemma rainbowDomaticNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.rainbowDomaticNumber k =
      sSup {d : ℕ | ∃ F : Finset (V → Finset (Fin k)), G.IsRainbowDomFamily k F ∧ F.card = d} :=
  rfl

private lemma bddAbove_rainbowDomFamily [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {d : ℕ | ∃ F : Finset (V → Finset (Fin k)), G.IsRainbowDomFamily k F ∧ F.card = d} :=
  by
    classical
    cases nonempty_fintype V
    refine ⟨Fintype.card (V → Finset (Fin k)), ?_⟩
    rintro d ⟨F, _, rfl⟩
    exact Finset.card_le_univ F

/-- Every finite simple graph admits a `k`-rainbow dominating family attaining
`G.rainbowDomaticNumber k`. -/
theorem exists_isRainbowDomFamily_card_eq_rainbowDomaticNumber [Finite V] (G : SimpleGraph V)
    (k : ℕ) :
    ∃ F : Finset (V → Finset (Fin k)),
      G.IsRainbowDomFamily k F ∧ F.card = G.rainbowDomaticNumber k :=
  Nat.sSup_mem (s := {d : ℕ | ∃ F : Finset (V → Finset (Fin k)),
    G.IsRainbowDomFamily k F ∧ F.card = d}) ⟨0, ∅, by simp, rfl⟩ (bddAbove_rainbowDomFamily G k)

/-- Every `k`-rainbow dominating family has cardinality at most `G.rainbowDomaticNumber k`. -/
theorem card_le_rainbowDomaticNumber_of_isRainbowDomFamily [Finite V] {G : SimpleGraph V}
    {k : ℕ} {F : Finset (V → Finset (Fin k))} (hF : G.IsRainbowDomFamily k F) :
    F.card ≤ G.rainbowDomaticNumber k :=
  le_csSup (bddAbove_rainbowDomFamily G k) ⟨F, hF, rfl⟩

/-- Lower-bound helper for indexed families of `d` distinct `k`-rainbow dominating functions. -/
theorem le_rainbowDomaticNumber_of_indexed [Finite V] {G : SimpleGraph V} {k d : ℕ}
    (f : Fin d → V → Finset (Fin k)) (hdom : ∀ i, G.IsRainbowDomFun k (f i))
    (hinj : Function.Injective f) (hsum : ∀ v : V, ∑ i : Fin d, (f i v).card ≤ k) :
    d ≤ G.rainbowDomaticNumber k := by
  classical
  let F : Finset (V → Finset (Fin k)) := Finset.univ.image f
  have hF : G.IsRainbowDomFamily k F := by
    refine ⟨fun g hg ↦ ?_, fun v ↦ ?_⟩
    · rcases Finset.mem_image.mp hg with ⟨i, -, rfl⟩
      exact hdom i
    · rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      exact hsum v
  have hcard : F.card = d := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact hcard ▸ card_le_rainbowDomaticNumber_of_isRainbowDomFamily hF

/-- For every nonempty finite graph `G`, `k ≤ G.rainbowDomaticNumber k`. -/
theorem le_rainbowDomaticNumber_self [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    k ≤ G.rainbowDomaticNumber k := by
  classical
  obtain ⟨hF, hcard⟩ := isRainbowDomFamily_const_singletons G k
  have hle := card_le_rainbowDomaticNumber_of_isRainbowDomFamily hF
  simpa [hcard] using hle

/-- Spanning-subgraph monotonicity: if `G ≤ H`, then
`G.rainbowDomaticNumber k ≤ H.rainbowDomaticNumber k`. -/
theorem rainbowDomaticNumber_mono_graph [Finite V] {G H : SimpleGraph V} (h : G ≤ H) (k : ℕ) :
    G.rainbowDomaticNumber k ≤ H.rainbowDomaticNumber k := by
  obtain ⟨F, hF, hcard⟩ := G.exists_isRainbowDomFamily_card_eq_rainbowDomaticNumber k
  exact hcard ▸ card_le_rainbowDomaticNumber_of_isRainbowDomFamily (hF.of_le h)

/-- Graph isomorphisms preserve the `k`-rainbow domatic number. -/
theorem Iso.rainbowDomaticNumber_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.rainbowDomaticNumber k = H.rainbowDomaticNumber k := by
  classical
  have _ := Fintype.ofFinite V
  have _ := Fintype.ofFinite W
  apply le_antisymm
  · obtain ⟨F, hF, hcard⟩ := G.exists_isRainbowDomFamily_card_eq_rainbowDomaticNumber k
    have hF' : H.IsRainbowDomFamily k (F.image fun f ↦ f ∘ e.symm) :=
      (e.isRainbowDomFamily_image_iff k F).mpr hF
    have hinj : Function.Injective (fun f : V → Finset (Fin k) ↦ f ∘ e.symm) := fun f₁ f₂ h ↦ by
      funext v
      simpa using congr_fun h (e v)
    have hcard' : (F.image fun f ↦ f ∘ e.symm).card = F.card :=
      Finset.card_image_of_injective _ hinj
    exact (hcard ▸ hcard') ▸ card_le_rainbowDomaticNumber_of_isRainbowDomFamily hF'
  · obtain ⟨F, hF, hcard⟩ := H.exists_isRainbowDomFamily_card_eq_rainbowDomaticNumber k
    have hF' : G.IsRainbowDomFamily k (F.image fun f ↦ f ∘ e) :=
      (e.symm.isRainbowDomFamily_image_iff k F).mpr (by simpa using hF)
    have hinj : Function.Injective (fun f : W → Finset (Fin k) ↦ f ∘ e) := fun f₁ f₂ h ↦ by
      funext w
      simpa using congr_fun h (e.symm w)
    have hcard' : (F.image fun f ↦ f ∘ e).card = F.card :=
      Finset.card_image_of_injective _ hinj
    exact (hcard ▸ hcard') ▸ card_le_rainbowDomaticNumber_of_isRainbowDomFamily hF'

/-- **Sheikholeslami–Volkmann product bound:** for every finite simple graph `G` and `k : ℕ`,
`G.rainbowDomNumber k * G.rainbowDomaticNumber k ≤ k * Fintype.card V`. -/
theorem rainbowDomNumber_mul_rainbowDomaticNumber_le [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.rainbowDomNumber k * G.rainbowDomaticNumber k ≤ k * Fintype.card V := by
  obtain ⟨F, hF, hcard⟩ := G.exists_isRainbowDomFamily_card_eq_rainbowDomaticNumber k
  rw [← hcard]
  calc
    G.rainbowDomNumber k * F.card = ∑ _f ∈ F, G.rainbowDomNumber k := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ f ∈ F, rainbowDomWeight f :=
        Finset.sum_le_sum fun f hf ↦ rainbowDomNumber_le_of_isRainbowDomFun (hF.1 f hf)
    _ = ∑ f ∈ F, ∑ v : V, (f v).card := rfl
    _ = ∑ v : V, ∑ f ∈ F, (f v).card := Finset.sum_comm
    _ ≤ ∑ _v : V, k := Finset.sum_le_sum fun v _ ↦ hF.2 v
    _ = k * Fintype.card V := by simp [mul_comm]

/-- **Sheikholeslami–Volkmann minimum-degree upper bound:** for every nonempty finite simple graph
`G` and every `k ≥ 1`, `G.rainbowDomaticNumber k ≤ G.minDegree + k`. -/
theorem rainbowDomaticNumber_le_minDegree_add [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    G.rainbowDomaticNumber k ≤ G.minDegree + k := by
  classical
  obtain ⟨F, hF, hcard⟩ := G.exists_isRainbowDomFamily_card_eq_rainbowDomaticNumber k
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  let F₀ := F.filter fun f ↦ f v = ∅
  let F₁ := F.filter fun f ↦ f v ≠ ∅
  have hF_card : F.card = F₀.card + F₁.card := by
    simpa [F₀, F₁] using
      (Finset.card_filter_add_card_filter_not (s := F) (p := fun f ↦ f v = ∅)).symm
  have hF₁_le : F₁.card ≤ k := by
    calc
      F₁.card = ∑ _f ∈ F₁, 1 := by simp
      _ ≤ ∑ f ∈ F₁, (f v).card := Finset.sum_le_sum fun f hf ↦
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hf).2)
      _ ≤ ∑ f ∈ F, (f v).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ F)
      _ ≤ k := hF.2 v
  have hF₀_mul : F₀.card * k ≤ G.minDegree * k := by
    rw [hv, ← card_neighborFinset_eq_degree]
    calc
      F₀.card * k = ∑ _f ∈ F₀, k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ F₀, ∑ u ∈ G.neighborFinset v, (f u).card := Finset.sum_le_sum fun f hf ↦ by
          have hmem := Finset.mem_filter.mp hf
          have hcov := (isRainbowDomFun_iff_biUnion_eq_univ G f).mp (hF.1 f hmem.1) v hmem.2
          calc
            k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
            _ = ((G.neighborFinset v).biUnion f).card := congrArg Finset.card hcov.symm
            _ ≤ ∑ u ∈ G.neighborFinset v, (f u).card := Finset.card_biUnion_le
      _ = ∑ u ∈ G.neighborFinset v, ∑ f ∈ F₀, (f u).card := Finset.sum_comm
      _ ≤ ∑ _u ∈ G.neighborFinset v, k := Finset.sum_le_sum fun u _ ↦
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ F)).trans (hF.2 u)
      _ = (G.neighborFinset v).card * k := by rw [Finset.sum_const, smul_eq_mul]
  have hF₀_le : F₀.card ≤ G.minDegree := Nat.le_of_mul_le_mul_right hF₀_mul hk
  rw [← hcard, hF_card]
  omega

end RainbowDomatic

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- On `K_2`, `γ_{r2}(K_2) = 2`. -/
theorem rainbowDomNumber_top_fin_two_two : (⊤ : SimpleGraph (Fin 2)).rainbowDomNumber 2 = 2 := by
  apply le_antisymm ((⊤ : SimpleGraph (Fin 2)).rainbowDomNumber_le_card_of_pos (by decide))
  exact (⊤ : SimpleGraph (Fin 2)).le_rainbowDomNumber_of_le_card (by simp)

/-- On `\overline{K_2}`, `γ_{r3}(\overline{K_2}) = 2` (since every vertex must be nonempty). -/
theorem rainbowDomNumber_bot_fin_two_three :
    (⊥ : SimpleGraph (Fin 2)).rainbowDomNumber 3 = 2 := by
  simp

/-- On `K_2`, `d_{r2}(K_2) = 2` (showing tightness of `γ_{r2}(K_2) * d_{r2}(K_2) = 2 * 2`). -/
theorem rainbowDomaticNumber_top_fin_two_two :
    (⊤ : SimpleGraph (Fin 2)).rainbowDomaticNumber 2 = 2 := by
  apply le_antisymm _ ((⊤ : SimpleGraph (Fin 2)).le_rainbowDomaticNumber_self 2)
  have hmul := (⊤ : SimpleGraph (Fin 2)).rainbowDomNumber_mul_rainbowDomaticNumber_le 2
  rw [rainbowDomNumber_top_fin_two_two, Fintype.card_fin] at hmul
  omega

/-- Negative witness: the constant empty function is not a `2`-rainbow dominating function on
`\overline{K_2}`. -/
theorem not_isRainbowDomFun_bot_fin_two_empty :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsRainbowDomFun 2 (fun _ ↦ ∅) := by
  intro h
  obtain ⟨u, hadj, _⟩ := h 0 rfl 0
  exact hadj

end Witnesses

end SimpleGraph

end
