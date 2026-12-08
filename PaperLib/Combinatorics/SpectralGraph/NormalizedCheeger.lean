/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency

/-!
# Normalized Cheeger Constant, Median Coarea, and Two-Sided Cheeger Inequality

This module develops Fan Chung's vertex-volume and conductance theory for finite simple graphs on
top of `PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency`, reusing
`SimpleGraph.edgeCutCount` from `PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds`:

1. **Subset volumes, cut bounds, and conductance (`vol`, `edgeExpansion`, `cheegerCuts`,
   `cheegerConstant`)**: degree-sum volumes `vol S = ∑ u ∈ S, deg_G(u)`, upper cut bound
   `edgeCutCount S ≤ vol S`, connectedness positivity, positive-volume bipartition family
   `cheegerCuts`, normalized Cheeger constant `cheegerConstant ∈ [0, 1]`, characterization of
   `h = 0` via disconnectedness under `∀ v, 0 < G.degree v`, isomorphism invariance, and
   invariance under deleting isolated vertices (`cheegerConstant_induce_posDegree`).
2. **Coarea and weighted-median `ℓ¹` inequality**: discrete coarea bound for nonnegative
   sub-half-volume functions, unconditional cleared-denominator mean-zero `ℓ¹` inequality
   `(h(G) / 2) * ∑ |f(u)| d_u ≤ ∑_{{u,v} ∈ E} |f(u) - f(v)|`, and its quotient form when every
   vertex has positive degree.
3. **Two-sided normalized Cheeger inequality**: unconditional upper bound
   `1 - μ₁(G) ≤ 2 * h(G)` (`2 ≤ Fintype.card V`), and lower bound
   `h(G)^2 / 2 ≤ 1 - μ₁(G)` whenever `∀ v, 0 < G.degree v` (and in particular whenever
   `G.Connected` with `2 ≤ Fintype.card V`).
4. **Concrete sharpness witnesses**: `K₁` (`h = 0`), `K₂` (`h = 1`, sharp upper bound), `K₃`
   (`h = 1`), `C₄` (`h = 1 / 2`, non-complete regular witness attaining `1 - μ₁ = 2 * h`), and
   `K₂ ⊔ K₁` (`h = 1` despite `μ₁ = 1`, showing sharpness of the positive-degree requirement in
   both the quotient `ℓ¹` coarea bound and lower Cheeger).

## Main declarations

- `PaperLib.SimpleGraph.vol`, `SimpleGraph.vol_def`, `PaperLib.SimpleGraph.vol_add_vol_compl`,
  `SimpleGraph.edgeCutCount_le_vol`, `SimpleGraph.edgeCutCount_pos_of_connected`,
  `SimpleGraph.edgeExpansion`, `SimpleGraph.cheegerCuts`, `SimpleGraph.cheegerConstant`,
  `SimpleGraph.cheegerConstant_nonneg`, `SimpleGraph.cheegerConstant_le_one`,
  `SimpleGraph.cheegerConstant_pos_of_connected`, `SimpleGraph.cheegerConstant_eq_zero_iff`,
  `SimpleGraph.Iso.vol_eq`, `SimpleGraph.Iso.edgeCutCount_eq`, `SimpleGraph.Iso.cheegerConstant_eq`,
  `SimpleGraph.cheegerConstant_induce_posDegree`.
- `SimpleGraph.cheegerConstant_mul_degInner_le_sum_edgeFinset_abs_sub_of_nonneg`,
  `SimpleGraph.cheegerConstant_mul_degInner_le_two_mul_sum_edgeFinset_abs_sub`,
  `SimpleGraph.cheegerConstant_div_two_le_sum_edgeFinset_abs_sub_div`.
- `SimpleGraph.one_sub_normAdjEigenvalue_one_le_two_mul_cheegerConstant`,
  `SimpleGraph.cheegerConstant_sq_div_two_le`,
  `SimpleGraph.Connected.cheegerConstant_sq_div_two_le`.
- `SimpleGraph.cheegerConstant_bot_fin_one`, `SimpleGraph.cheegerConstant_top_fin_two`,
  `SimpleGraph.cheegerConstant_top_fin_three`, `SimpleGraph.cheegerConstant_cycleGraph_four`,
  `SimpleGraph.cheegerConstant_k2_disjoint_k1`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace PaperLib.SimpleGraph

section Volume

variable {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- The volume `vol_G(S) := ∑ u ∈ S, G.degree u` of a vertex subset `S : Finset V`. -/
def vol (S : Finset V) : ℕ := ∑ u ∈ S, G.degree u

@[simp, grind =] theorem vol_empty : vol G ∅ = 0 := by simp [vol]

/-- Volume of a singleton `{v}` equals `G.degree v`. -/
@[simp, grind =] theorem vol_singleton (v : V) : vol G {v} = G.degree v := by simp [vol]

/-- Partition identity `vol G S + vol G Sᶜ = vol G Finset.univ`. -/
theorem vol_add_vol_compl [DecidableEq V] (S : Finset V) :
    vol G S + vol G Sᶜ = vol G Finset.univ :=
  Finset.sum_add_sum_compl S _

/-- Monotonicity of `PaperLib.SimpleGraph.vol`. -/
theorem vol_mono {S T : Finset V} (hST : S ⊆ T) : vol G S ≤ vol G T :=
  Finset.sum_le_sum_of_subset hST

end Volume

end PaperLib.SimpleGraph

namespace SimpleGraph

open PaperLib.SimpleGraph renaming
  vol → pvol, vol_empty → pvol_empty, vol_singleton → pvol_singleton,
  vol_add_vol_compl → pvol_add_vol_compl, vol_mono → pvol_mono

/-! ### 1. Subset Volumes, Edge Expansion, and Normalized Cheeger Constant -/

section VolumeAndCut

variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Definitional expansion of `PaperLib.SimpleGraph.vol`. -/
theorem vol_def (S : Finset V) : pvol G S = ∑ u ∈ S, G.degree u := rfl

/-- Total graph volume `vol G Finset.univ` equals `2 * G.edgeFinset.card`. -/
theorem vol_univ : pvol G Finset.univ = 2 * G.edgeFinset.card := by
  rw [vol_def, G.sum_degrees_eq_twice_card_edges]

/-- Evenness of total volume: `vol G Finset.univ = 2 * G.edgeFinset.card`. -/
theorem vol_add_vol_compl_eq_two_mul [DecidableEq V] (S : Finset V) :
    pvol G S + pvol G Sᶜ = 2 * G.edgeFinset.card :=
  (pvol_add_vol_compl G S).trans G.vol_univ

/-- Positivity characterization of `vol G S`. -/
theorem vol_pos_iff {S : Finset V} : 0 < pvol G S ↔ ∃ u ∈ S, 0 < G.degree u := by
  rw [vol_def, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]

/-- When every vertex has positive degree, every nonempty subset has positive volume. -/
theorem vol_pos_of_nonempty (hdeg : ∀ v : V, 0 < G.degree v) {S : Finset V} (hS : S.Nonempty) :
    0 < pvol G S := by
  obtain ⟨u, hu⟩ := hS
  exact G.vol_pos_iff.mpr ⟨u, hu, hdeg u⟩

/-- Every cut counts at most the volume of either side: `G.edgeCutCount S ≤ vol G S`. -/
theorem edgeCutCount_le_vol [DecidableEq V] (S : Finset V) : G.edgeCutCount S ≤ pvol G S := by
  rw [G.edgeCutCount_def, G.vol_def]
  have hsub : G.interedges S Sᶜ ⊆
      S.biUnion fun u ↦ (G.neighborFinset u).map
        ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    intro p hp
    obtain ⟨hp1, _, hadj⟩ := G.mem_interedges_iff.mp hp
    exact Finset.mem_biUnion.mpr ⟨p.1, hp1,
      Finset.mem_map.mpr ⟨p.2, (G.mem_neighborFinset p.1 p.2).mpr hadj, Prod.ext rfl rfl⟩⟩
  calc (G.interedges S Sᶜ).card
      ≤ (S.biUnion fun u ↦ (G.neighborFinset u).map _).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ S, ((G.neighborFinset u).map _).card := Finset.card_biUnion_le
    _ = ∑ u ∈ S, G.degree u :=
        Finset.sum_congr rfl fun u _ ↦ by rw [Finset.card_map, G.card_neighborFinset_eq_degree]

/-- Every proper nonempty subset of a connected graph has a nonempty edge cut. -/
theorem edgeCutCount_pos_of_connected [DecidableEq V] (hconn : G.Connected) {S : Finset V}
    (hS : S.Nonempty) (hSn : S ≠ Finset.univ) : 0 < G.edgeCutCount S := by
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ S := by
    by_contra h; push Not at h; exact hSn (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨w⟩ := hconn u v
  have hex : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∉ S → ∃ x y, x ∈ S ∧ y ∉ S ∧ G.Adj x y := by
    intro a b w0
    induction w0 with
    | nil => intro ha hb; exact False.elim (hb ha)
    | @cons a m b hadj _ ih =>
        intro ha hb
        by_cases hm : m ∈ S
        · exact ih hm hb
        · exact ⟨a, m, ha, hm, hadj⟩
  obtain ⟨x, y, hx, hy, hadj⟩ := hex w hu hv
  rw [G.edgeCutCount_eq_card_filter]
  exact Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy, hadj⟩⟩

/-- Disconnected graphs split off a proper nonempty connected component with zero edge boundary. -/
theorem exists_edgeCutCount_eq_zero_of_not_connected [DecidableEq V] [Nonempty V]
    (hnot : ¬ G.Connected) :
    ∃ S : Finset V, S.Nonempty ∧ S ≠ Finset.univ ∧ G.edgeCutCount S = 0 := by
  classical
  obtain ⟨u, v, huv⟩ : ∃ u v : V, ¬ G.Reachable u v := by
    by_contra h
    push Not at h
    exact hnot ⟨h⟩
  let S : Finset V := Finset.univ.filter fun w ↦ G.Reachable u w
  refine ⟨S, ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl u⟩⟩, fun hSu ↦ ?_, ?_⟩
  · have hv : v ∈ S := hSu ▸ Finset.mem_univ v
    exact huv (Finset.mem_filter.mp hv).2
  · rw [G.edgeCutCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ ⟨ha, hb, hadj⟩
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.vol`. -/
theorem Iso.vol_eq {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (S : Finset V) :
    pvol H (S.map e.toEquiv.toEmbedding) = pvol G S := by
  rw [H.vol_def, Finset.sum_map, G.vol_def]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [e.degree_eq]

/-- Graph isomorphisms preserve `SimpleGraph.edgeCutCount`. -/
theorem Iso.edgeCutCount_eq {H : SimpleGraph W} [DecidableRel H.Adj]
    [DecidableEq V] [DecidableEq W] (e : G ≃g H) (S : Finset V) :
    H.edgeCutCount (S.map e.toEquiv.toEmbedding) = G.edgeCutCount S := by
  rw [H.edgeCutCount_eq_card_filter, G.edgeCutCount_eq_card_filter]
  refine (Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_).symm
  · intro ⟨u, v⟩ hp
    obtain ⟨hu, hv, hadj⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_map.mpr ⟨u, hu, rfl⟩,
      fun h ↦ by obtain ⟨w, hw, hew⟩ := Finset.mem_map.mp h; exact hv (e.injective hew ▸ hw),
      e.map_rel_iff.mpr hadj⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact Prod.ext (e.injective ha) (e.injective hb)
  · intro ⟨a, b⟩ hp
    obtain ⟨ha, hb, hadj⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    refine ⟨(u, e.symm b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu,
      fun hu' ↦ hb (Finset.mem_map.mpr ⟨e.symm b, hu', e.apply_symm_apply b⟩), ?_⟩, ?_⟩
    · exact e.map_rel_iff.mp (by simpa using hadj)
    · simp

end VolumeAndCut

section CheegerConstant

variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj]
  [DecidableEq V]

/-- The edge-expansion (conductance) `|∂S| / min(vol(S), vol(Sᶜ))` of `S : Finset V`. -/
noncomputable def edgeExpansion (S : Finset V) : ℝ :=
  (G.edgeCutCount S : ℝ) / min (pvol G S : ℝ) (pvol G Sᶜ : ℝ)

/-- Definitional expansion of `SimpleGraph.edgeExpansion`. -/
theorem edgeExpansion_def (S : Finset V) :
    G.edgeExpansion S = (G.edgeCutCount S : ℝ) / min (pvol G S : ℝ) (pvol G Sᶜ : ℝ) := rfl

/-- Complement symmetry `G.edgeExpansion Sᶜ = G.edgeExpansion S`. -/
@[simp, grind =]
theorem edgeExpansion_compl (S : Finset V) : G.edgeExpansion Sᶜ = G.edgeExpansion S := by
  simp only [edgeExpansion_def, G.edgeCutCount_compl, compl_compl, min_comm]

/-- Nonnegativity of `G.edgeExpansion S`. -/
theorem edgeExpansion_nonneg (S : Finset V) : 0 ≤ G.edgeExpansion S := by
  rw [edgeExpansion_def]
  positivity

/-- Uniform upper bound `G.edgeExpansion S ≤ 1`. -/
theorem edgeExpansion_le_one (S : Finset V) : G.edgeExpansion S ≤ 1 := by
  rw [edgeExpansion_def]
  by_cases hm : min (pvol G S : ℝ) (pvol G Sᶜ : ℝ) = 0
  · rw [hm, div_zero]; norm_num
  · have hm_pos : 0 < min (pvol G S : ℝ) (pvol G Sᶜ : ℝ) := by
      have hnn : 0 ≤ min (pvol G S : ℝ) (pvol G Sᶜ : ℝ) :=
        le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact hnn.lt_of_ne' hm
    refine (div_le_one hm_pos).mpr (le_min ?_ ?_)
    · exact_mod_cast G.edgeCutCount_le_vol S
    · exact_mod_cast (G.edgeCutCount_compl S ▸ G.edgeCutCount_le_vol Sᶜ)

/-- The finite family of positive-volume vertex bipartitions `S` with `0 < vol(S)` and
`0 < vol(Sᶜ)`. -/
def cheegerCuts : Finset (Finset V) :=
  Finset.univ.filter fun S ↦ 0 < pvol G S ∧ 0 < pvol G Sᶜ

/-- Definitional expansion of `SimpleGraph.cheegerCuts`. -/
theorem cheegerCuts_def :
    G.cheegerCuts = Finset.univ.filter fun S ↦ 0 < pvol G S ∧ 0 < pvol G Sᶜ := rfl

@[simp, grind =]
theorem mem_cheegerCuts_iff (S : Finset V) :
    S ∈ G.cheegerCuts ↔ 0 < pvol G S ∧ 0 < pvol G Sᶜ := by
  simp [cheegerCuts_def]

/-- Closure of `G.cheegerCuts` under complements. -/
theorem mem_cheegerCuts_compl {S : Finset V} : Sᶜ ∈ G.cheegerCuts ↔ S ∈ G.cheegerCuts := by
  simp [and_comm]

/-- When every vertex has positive degree, `G.cheegerCuts` consists exactly of proper nonempty
subsets of `V`. -/
theorem mem_cheegerCuts_iff_of_degree_pos (hdeg : ∀ v : V, 0 < G.degree v) (S : Finset V) :
    S ∈ G.cheegerCuts ↔ S.Nonempty ∧ S ≠ Finset.univ := by
  rw [mem_cheegerCuts_iff, G.vol_pos_iff, G.vol_pos_iff]
  refine ⟨fun ⟨⟨u, hu, _⟩, ⟨v, hv, _⟩⟩ ↦ ⟨⟨u, hu⟩, fun h ↦ by simp [h] at hv⟩,
    fun ⟨⟨u, hu⟩, hSn⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ S := by
    by_contra h; push Not at h; exact hSn (Finset.eq_univ_iff_forall.mpr h)
  exact ⟨⟨u, hu, hdeg u⟩, ⟨v, Finset.mem_compl.mpr hv, hdeg v⟩⟩

/-- When `2 ≤ Fintype.card V` and `∀ v, 0 < G.degree v`, `G.cheegerCuts` is nonempty. -/
theorem cheegerCuts_nonempty_of_degree_pos (hcard : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 0 < G.degree v) : G.cheegerCuts.Nonempty := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  refine ⟨{v}, (G.mem_cheegerCuts_iff_of_degree_pos hdeg {v}).mpr ⟨⟨v, mem_singleton_self v⟩, ?_⟩⟩
  intro h
  have hc := congrArg Finset.card h
  simp only [card_singleton, card_univ] at hc
  omega

/-- Every graph with at least one edge has a positive-volume cut. -/
theorem cheegerCuts_nonempty_of_edgeFinset_nonempty (he : G.edgeFinset.Nonempty) :
    G.cheegerCuts.Nonempty := by
  obtain ⟨e, he_mem⟩ := he
  cases e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := (G.mem_edgeFinset).mp he_mem
    have hu : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
    have hv : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm⟩
    refine ⟨{u}, (G.mem_cheegerCuts_iff {u}).mpr ⟨?_, ?_⟩⟩
    · simpa [pvol_singleton] using hu
    · exact G.vol_pos_iff.mpr ⟨v, Finset.mem_compl.mpr (by simp [hadj.ne']), hv⟩

/-- Every connected graph on `2 ≤ Fintype.card V` vertices has `G.cheegerCuts.Nonempty`. -/
theorem cheegerCuts_nonempty_of_connected (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.cheegerCuts.Nonempty := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact G.cheegerCuts_nonempty_of_degree_pos hcard fun v ↦
    hconn.preconnected.degree_pos_of_nontrivial v

/-- Fan Chung's normalized Cheeger constant (conductance)
`h(G) := min_{S ∈ cheegerCuts} |∂S| / min(vol(S), vol(Sᶜ))` (and `0` if `cheegerCuts` is empty).
-/
noncomputable def cheegerConstant : ℝ :=
  if h : G.cheegerCuts.Nonempty then (G.cheegerCuts.image G.edgeExpansion).min' (h.image _) else 0

/-- Definitional expansion of `SimpleGraph.cheegerConstant`. -/
theorem cheegerConstant_def :
    G.cheegerConstant =
      if h : G.cheegerCuts.Nonempty then
        (G.cheegerCuts.image G.edgeExpansion).min' (h.image _)
      else 0 := rfl

private lemma cheegerConstant_eq_min' (hne : G.cheegerCuts.Nonempty) :
    G.cheegerConstant = (G.cheegerCuts.image G.edgeExpansion).min' (hne.image _) := by
  simp only [cheegerConstant_def, hne, ↓reduceDIte]

private lemma cheegerConstant_eq_zero_of_not_nonempty (hne : ¬ G.cheegerCuts.Nonempty) :
    G.cheegerConstant = 0 := by
  simp only [cheegerConstant_def, hne, ↓reduceDIte]

/-- Nonnegativity of `SimpleGraph.cheegerConstant`. -/
theorem cheegerConstant_nonneg : 0 ≤ G.cheegerConstant := by
  rw [cheegerConstant_def]
  split_ifs with h
  · obtain ⟨S, hS, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image G.edgeExpansion))
    rw [← hmin]; exact G.edgeExpansion_nonneg S
  · rfl

/-- Upper bound `G.cheegerConstant ≤ 1`. -/
theorem cheegerConstant_le_one : G.cheegerConstant ≤ 1 := by
  rw [cheegerConstant_def]
  split_ifs with h
  · obtain ⟨S, hS⟩ := h
    have hle := Finset.min'_le (G.cheegerCuts.image G.edgeExpansion) (G.edgeExpansion S)
      (Finset.mem_image_of_mem _ hS)
    exact hle.trans (G.edgeExpansion_le_one S)
  · norm_num

/-- Every positive-volume cut `S ∈ G.cheegerCuts` bounds `G.cheegerConstant ≤ G.edgeExpansion S`. -/
theorem cheegerConstant_le_edgeExpansion {S : Finset V} (hS : S ∈ G.cheegerCuts) :
    G.cheegerConstant ≤ G.edgeExpansion S := by
  rw [G.cheegerConstant_eq_min' ⟨S, hS⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS)

/-- Multiplicative form: for every `S ∈ G.cheegerCuts`,
`G.cheegerConstant * min (vol S) (vol Sᶜ) ≤ edgeCutCount S`. -/
theorem cheegerConstant_mul_min_vol_le {S : Finset V} (hS : S ∈ G.cheegerCuts) :
    G.cheegerConstant * min (pvol G S : ℝ) (pvol G Sᶜ : ℝ) ≤ (G.edgeCutCount S : ℝ) := by
  obtain ⟨hv1, hv2⟩ := (G.mem_cheegerCuts_iff S).mp hS
  have hpos : 0 < min (pvol G S : ℝ) (pvol G Sᶜ : ℝ) :=
    lt_min (Nat.cast_pos.mpr hv1) (Nat.cast_pos.mpr hv2)
  exact (le_div_iff₀ hpos).mp (G.cheegerConstant_le_edgeExpansion hS)

/-- Attainment: whenever `G.cheegerCuts.Nonempty`, some cut `S ∈ G.cheegerCuts` with
`vol G S ≤ vol G Sᶜ` attains `G.edgeExpansion S = G.cheegerConstant`. -/
theorem exists_edgeExpansion_eq_cheegerConstant (hne : G.cheegerCuts.Nonempty) :
    ∃ S ∈ G.cheegerCuts, pvol G S ≤ pvol G Sᶜ ∧ G.edgeExpansion S = G.cheegerConstant := by
  obtain ⟨S, hS, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image G.edgeExpansion))
  have hcc : G.cheegerConstant = G.edgeExpansion S :=
    (G.cheegerConstant_eq_min' hne).trans hmin.symm
  rcases le_total (pvol G S) (pvol G Sᶜ) with hle | hge
  · exact ⟨S, hS, hle, hcc.symm⟩
  · refine ⟨Sᶜ, G.mem_cheegerCuts_compl.mpr hS, by simpa using hge, ?_⟩
    rw [G.edgeExpansion_compl, hcc]

/-- Every connected graph on `2 ≤ Fintype.card V` vertices has `0 < G.cheegerConstant`. -/
theorem cheegerConstant_pos_of_connected (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < G.cheegerConstant := by
  have hne := G.cheegerCuts_nonempty_of_connected hconn hcard
  obtain ⟨S, hS, _, heq⟩ := G.exists_edgeExpansion_eq_cheegerConstant hne
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hSne, hSn⟩ := (G.mem_cheegerCuts_iff_of_degree_pos
    (fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v) S).mp hS
  have hcut : 0 < (G.edgeCutCount S : ℝ) :=
    Nat.cast_pos.mpr (G.edgeCutCount_pos_of_connected hconn hSne hSn)
  obtain ⟨hv1, hv2⟩ := (G.mem_cheegerCuts_iff S).mp hS
  have hm : 0 < min (pvol G S : ℝ) (pvol G Sᶜ : ℝ) :=
    lt_min (Nat.cast_pos.mpr hv1) (Nat.cast_pos.mpr hv2)
  rw [← heq, G.edgeExpansion_def]
  exact div_pos hcut hm

/-- For any finite graph with `2 ≤ Fintype.card V` and `∀ v, 0 < G.degree v`,
`G.cheegerConstant = 0 ↔ ¬ G.Connected`. -/
theorem cheegerConstant_eq_zero_iff (hcard : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 0 < G.degree v) :
    G.cheegerConstant = 0 ↔ ¬ G.Connected := by
  refine ⟨fun h0 hc ↦ (G.cheegerConstant_pos_of_connected hc hcard).ne' h0, fun hnc ↦ ?_⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S, hSne, hSn, hcut⟩ := G.exists_edgeCutCount_eq_zero_of_not_connected hnc
  have hS : S ∈ G.cheegerCuts := (G.mem_cheegerCuts_iff_of_degree_pos hdeg S).mpr ⟨hSne, hSn⟩
  have hle := G.cheegerConstant_le_edgeExpansion hS
  rw [G.edgeExpansion_def, hcut, Nat.cast_zero, zero_div] at hle
  exact le_antisymm hle G.cheegerConstant_nonneg

/-- Graph isomorphisms preserve `SimpleGraph.cheegerConstant`. -/
theorem Iso.cheegerConstant_eq {H : SimpleGraph W} [DecidableRel H.Adj] [DecidableEq W]
    (e : G ≃g H) : H.cheegerConstant = G.cheegerConstant := by
  let emb : V ↪ W := e.toEquiv.toEmbedding
  let f : Finset V ↪ Finset W := ⟨fun S ↦ S.map emb, Finset.map_injective emb⟩
  have hf_apply : ∀ S : Finset V, f S = S.map emb := fun _ ↦ rfl
  have hcompl : ∀ S : Finset V, (S.map emb)ᶜ = Sᶜ.map emb := fun S ↦ by
    ext w
    simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
      emb]
    constructor
    · intro h
      refine ⟨e.symm w, fun hs ↦ h ⟨e.symm w, hs, e.apply_symm_apply w⟩, e.apply_symm_apply w⟩
    · rintro ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact hu (e.injective huv ▸ hv)
  have hexp : ∀ S : Finset V, H.edgeExpansion (S.map emb) = G.edgeExpansion S := fun S ↦ by
    rw [H.edgeExpansion_def, G.edgeExpansion_def, e.edgeCutCount_eq, e.vol_eq, hcompl, e.vol_eq]
  have hmem : ∀ S : Finset V, S.map emb ∈ H.cheegerCuts ↔ S ∈ G.cheegerCuts := fun S ↦ by
    rw [H.mem_cheegerCuts_iff, G.mem_cheegerCuts_iff, e.vol_eq, hcompl, e.vol_eq]
  have hcuts : H.cheegerCuts = G.cheegerCuts.map f := by
    ext T
    rw [Finset.mem_map]
    constructor
    · intro hT
      have hback : (T.map e.symm.toEquiv.toEmbedding).map emb = T := by
        ext w
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, emb]
        exact ⟨fun ⟨a, ⟨b, hb, hab⟩, haw⟩ ↦ by
            rw [← haw, ← hab, e.apply_symm_apply]; exact hb,
          fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
      exact ⟨T.map e.symm.toEquiv.toEmbedding, (hmem _).mp (by rw [hback]; exact hT),
        by rw [hf_apply, hback]⟩
    · rintro ⟨S, hS, rfl⟩
      rw [hf_apply]
      exact (hmem S).mpr hS
  by_cases hne : G.cheegerCuts.Nonempty
  · have hne' : H.cheegerCuts.Nonempty := hcuts ▸ hne.map (f := f)
    rw [H.cheegerConstant_eq_min' hne', G.cheegerConstant_eq_min' hne]
    congr 1
    ext x
    rw [hcuts]
    simp only [Finset.mem_image, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨T, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨S, hS, by rw [hf_apply, hexp]⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨f S, ⟨S, hS, rfl⟩, by rw [hf_apply, hexp]⟩
  · have hne' : ¬ H.cheegerCuts.Nonempty := fun ⟨T, hT⟩ ↦ by
      rw [hcuts, Finset.mem_map] at hT
      obtain ⟨S, hS, _⟩ := hT
      exact hne ⟨S, hS⟩
    rw [H.cheegerConstant_eq_zero_of_not_nonempty hne',
      G.cheegerConstant_eq_zero_of_not_nonempty hne]

/-- Deleting isolated vertices preserves `SimpleGraph.cheegerConstant`: the induced subgraph on
`{v : V | 0 < G.degree v}` has the exact same normalized Cheeger constant as `G`. -/
theorem cheegerConstant_induce_posDegree :
    (G.induce {v : V | 0 < G.degree v}).cheegerConstant = G.cheegerConstant := by
  let U : Set V := {v : V | 0 < G.degree v}
  let H := G.induce U
  let ρ : Finset V → Finset ↑U := fun S ↦ Finset.univ.filter fun u : ↑U ↦ u.1 ∈ S
  let ι : Finset ↑U → Finset V := fun T ↦ T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hρι : ∀ T : Finset ↑U, ρ (ι T) = T := fun T ↦ by
    ext u; simp [ρ, ι]
  have hcompl : ∀ S : Finset V, ρ Sᶜ = (ρ S)ᶜ := fun S ↦ by
    ext u; simp [ρ]
  have hdeg_u : ∀ u : ↑U, H.degree u = G.degree u.1 := G.degree_induce_posDegree
  have hd_adj : ∀ {a b : V}, G.Adj a b → 0 < G.degree a := fun {a b} hadj ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hadj⟩
  have hvol : ∀ S : Finset V, pvol H (ρ S) = pvol G S := fun S ↦ by
    rw [H.vol_def, Finset.sum_congr rfl fun u _ ↦ hdeg_u u, G.vol_def]
    refine (Finset.sum_map (ρ S) ⟨Subtype.val, Subtype.val_injective⟩
      (fun v ↦ G.degree v)).symm.trans ?_
    refine Finset.sum_subset (fun v hv ↦ ?_) (fun v hv hnot ↦ ?_)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hu).2
    · by_contra hne
      exact hnot (Finset.mem_map.mpr
        ⟨⟨v, Nat.pos_of_ne_zero hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  have hcut : ∀ S : Finset V, H.edgeCutCount (ρ S) = G.edgeCutCount S := fun S ↦ by
    rw [H.edgeCutCount_eq_card_filter, G.edgeCutCount_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1)) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
      (fun q hq ↦ ?_)
    · obtain ⟨hu, hw, hadj⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2,
        fun h ↦ hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), hadj⟩
    · obtain ⟨ha, hb, hadj⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨(⟨q.1, hd_adj hadj⟩, ⟨q.2, hd_adj hadj.symm⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
          fun h ↦ hb (Finset.mem_filter.mp h).2, hadj⟩, rfl⟩
  have hexp : ∀ S : Finset V, H.edgeExpansion (ρ S) = G.edgeExpansion S := fun S ↦ by
    rw [H.edgeExpansion_def, G.edgeExpansion_def, hcut S, hvol S, ← hcompl S, hvol Sᶜ]
  have hmem : ∀ S : Finset V, ρ S ∈ H.cheegerCuts ↔ S ∈ G.cheegerCuts := fun S ↦ by
    rw [H.mem_cheegerCuts_iff, G.mem_cheegerCuts_iff, hvol S, ← hcompl S, hvol Sᶜ]
  by_cases hne : G.cheegerCuts.Nonempty
  · obtain ⟨S₀, hS₀⟩ := hne
    rw [H.cheegerConstant_eq_min' ⟨ρ S₀, (hmem S₀).mpr hS₀⟩, G.cheegerConstant_eq_min' ⟨S₀, hS₀⟩]
    congr 1; ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨T, hT, hx⟩ ↦ ⟨ι T, (hmem _).mp (by rwa [hρι]), by rw [← hexp, hρι, hx]⟩,
      fun ⟨S, hS, hx⟩ ↦ ⟨ρ S, (hmem S).mpr hS, by rw [hexp, hx]⟩⟩
  · have hne' : ¬ H.cheegerCuts.Nonempty := fun ⟨T, hT⟩ ↦
      hne ⟨ι T, (hmem _).mp (by rwa [hρι])⟩
    rw [H.cheegerConstant_eq_zero_of_not_nonempty hne',
      G.cheegerConstant_eq_zero_of_not_nonempty hne]

end CheegerConstant

/-! ### 2. Coarea and Weighted-Median `ℓ¹` Edge-Expansion Inequality -/

section MedianCoarea

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma two_mul_sum_edgeFinset_eq_sum_prod (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V → V → ℝ) (hg : ∀ u v, g u v = g v u) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨g, hg⟩ e =
      ∑ u : V, ∑ v : V, if G.Adj u v then g u v else 0 := by
  classical
  let L : Sym2 V → ℝ := Sym2.lift ⟨g, hg⟩
  have hdart :
      ∑ u : V, ∑ v : V, (if G.Adj u v then g u v else 0) = ∑ d : G.Dart, L d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    symm
    exact Finset.sum_bij (fun (d : G.Dart) _ ↦ (d.fst, d.snd))
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
      (fun _ _ _ _ h ↦ by ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun d _ ↦ rfl)
  rw [hdart, ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
    (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hc : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), L d.edge =
      ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), L e :=
    Finset.sum_congr rfl fun d hd ↦ congrArg L (Finset.mem_filter.mp hd).2
  rw [hc, Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he),
    nsmul_eq_mul, Nat.cast_ofNat, mul_comm]

private lemma edgeFinset_abs_indicator_sub_eq_edgeCutCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    ∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v ↦ |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)|,
          fun _ _ ↦ abs_sub_comm _ _⟩ e =
      (G.edgeCutCount S : ℝ) := by
  have h2 := two_mul_sum_edgeFinset_eq_sum_prod G
    (fun u v ↦ |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)|)
    (fun _ _ ↦ abs_sub_comm _ _)
  have hterm : ∀ u v : V,
      (if G.Adj u v then |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)| else 0) =
        (if u ∈ S ∧ v ∉ S ∧ G.Adj u v then (1 : ℝ) else 0) +
          (if v ∈ S ∧ u ∉ S ∧ G.Adj u v then (1 : ℝ) else 0) := fun u v ↦ by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hadj : G.Adj u v <;>
      simp [hu, hv, hadj]
  have h1 : ∑ u : V, ∑ v : V, (if u ∈ S ∧ v ∉ S ∧ G.Adj u v then (1 : ℝ) else 0) =
      (G.edgeCutCount S : ℝ) := by
    rw [G.edgeCutCount_eq_card_filter, Finset.card_filter,
      ← Fintype.sum_prod_type
        (fun p : V × V ↦ if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then (1 : ℝ) else 0)]
    simp
  have h2' : ∑ u : V, ∑ v : V, (if v ∈ S ∧ u ∉ S ∧ G.Adj u v then (1 : ℝ) else 0) =
      (G.edgeCutCount S : ℝ) := by
    rw [Finset.sum_comm]
    have hsw : ∀ v u : V,
        (if v ∈ S ∧ u ∉ S ∧ G.Adj u v then (1 : ℝ) else 0) =
          (if v ∈ S ∧ u ∉ S ∧ G.Adj v u then (1 : ℝ) else 0) :=
      fun v u ↦ by simp [G.adj_comm]
    simp_rw [hsw]
    rw [G.edgeCutCount_eq_card_filter, Finset.card_filter,
      ← Fintype.sum_prod_type
        (fun p : V × V ↦ if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then (1 : ℝ) else 0)]
    simp
  have hsum : ∑ u : V, ∑ v : V,
      (if G.Adj u v then |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)| else 0) =
      2 * (G.edgeCutCount S : ℝ) := by
    have hs : ∀ u : V, ∑ v : V,
        (if G.Adj u v then |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)| else 0) =
        (∑ v : V, if u ∈ S ∧ v ∉ S ∧ G.Adj u v then (1 : ℝ) else 0) +
          ∑ v : V, if v ∈ S ∧ u ∉ S ∧ G.Adj u v then (1 : ℝ) else 0 := fun u ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ hterm u v
    simp_rw [hs, Finset.sum_add_distrib]
    rw [h1, h2', two_mul]
  linarith

private lemma list_telescope_prefix_sum (L : List ℝ) :
    ∀ j (hj : j < L.length),
      (∑ k : Fin (L.length - 1),
        if k.val < j then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) =
        L[j]'hj - L[0]'(Nat.zero_lt_of_lt hj) := by
  intro j
  induction j with
  | zero =>
      intro hj
      simp
  | succ m ih =>
      intro hm1
      have hm : m < L.length := by omega
      have hsplit : ∀ k : Fin (L.length - 1),
          (if k.val < m + 1 then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) =
            (if k.val < m then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) +
              if k.val = m then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0 :=
        fun k ↦ by
          rcases lt_trichotomy k.val m with h | h | h
          · have h1 : k.val < m + 1 := by omega
            have h2 : k.val ≠ m := ne_of_lt h
            simp [h, h1, h2]
          · subst h; simp
          · have h1 : ¬ k.val < m + 1 := by omega
            have h2 : ¬ k.val < m := by omega
            have h3 : k.val ≠ m := ne_of_gt h
            simp [h1, h2, h3]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih hm]
      let km : Fin (L.length - 1) := ⟨m, by omega⟩
      have hsingle : (∑ k : Fin (L.length - 1),
          if k.val = m then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) =
          L[m + 1]'hm1 - L[m]'hm := by
        rw [Finset.sum_eq_single km]
        · simp [km]
        · intro k _ hkne
          have hk : k.val ≠ m := fun h ↦ hkne (Fin.ext h)
          simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ km) hmem
      rw [hsingle]
      ring

private lemma list_mem_strict_getElem_lt {L : List ℝ} (hpair : L.Pairwise (· < ·))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    L[i]'hi ≤ L[j]'hj ↔ i ≤ j := by
  refine ⟨fun hle ↦ ?_, fun hij ↦ ?_⟩
  · by_contra hgt
    exact (not_lt_of_ge hle) (hpair.rel_get_of_lt (by omega : j < i))
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hpair.rel_get_of_lt hlt).le

omit [Fintype V] in
private lemma edge_abs_sub_eq_sum_indicator_le (ϕ : V → ℝ)
    {m : ℕ} (Δ : Fin m → ℝ) (Ak : Fin m → Finset V)
    (hvert : ∀ u : V, (∑ k : Fin m, if u ∈ Ak k then Δ k else 0) = ϕ u)
    (hmono : ∀ u v : V, ϕ u ≤ ϕ v → ∀ k : Fin m, u ∈ Ak k → v ∈ Ak k)
    {u v : V} (huv : ϕ u ≤ ϕ v) :
    (∑ k : Fin m,
      Δ k * |(if u ∈ Ak k then (1 : ℝ) else 0) - (if v ∈ Ak k then 1 else 0)|) =
      |ϕ u - ϕ v| := by
  have hsub : ∀ k : Fin m,
      |(if u ∈ Ak k then (1 : ℝ) else 0) - (if v ∈ Ak k then 1 else 0)| =
        (if v ∈ Ak k then (1 : ℝ) else 0) - (if u ∈ Ak k then 1 else 0) := fun k ↦ by
    by_cases hu : u ∈ Ak k
    · have hv : v ∈ Ak k := hmono u v huv k hu
      simp [hu, hv]
    · by_cases hv : v ∈ Ak k <;> simp [hu, hv]
  simp_rw [hsub, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, hvert v, hvert u]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]

omit [Fintype V] in
private lemma edge_abs_sub_eq_sum_indicator (ϕ : V → ℝ)
    {m : ℕ} (Δ : Fin m → ℝ) (Ak : Fin m → Finset V)
    (hvert : ∀ u : V, (∑ k : Fin m, if u ∈ Ak k then Δ k else 0) = ϕ u)
    (hmono : ∀ u v : V, ϕ u ≤ ϕ v → ∀ k : Fin m, u ∈ Ak k → v ∈ Ak k)
    (u v : V) :
    (∑ k : Fin m,
      Δ k * |(if u ∈ Ak k then (1 : ℝ) else 0) - (if v ∈ Ak k then 1 else 0)|) =
      |ϕ u - ϕ v| := by
  rcases le_total (ϕ u) (ϕ v) with huv | huv
  · exact edge_abs_sub_eq_sum_indicator_le ϕ Δ Ak hvert hmono huv
  · rw [abs_sub_comm]
    simpa only [abs_sub_comm] using edge_abs_sub_eq_sum_indicator_le ϕ Δ Ak hvert hmono huv

/-- **Discrete coarea inequality**: for every nonnegative `ϕ : V → ℝ` whose positive support
satisfies `2 * vol G {u | 0 < ϕ u} ≤ vol G Finset.univ`,
`G.cheegerConstant * G.degInner ϕ 1 ≤ ∑ e ∈ G.edgeFinset, Sym2.lift |ϕ u - ϕ v| e`. -/
theorem cheegerConstant_mul_degInner_le_sum_edgeFinset_abs_sub_of_nonneg
    (G : SimpleGraph V) [DecidableRel G.Adj] {ϕ : V → ℝ} (hnn : ∀ u : V, 0 ≤ ϕ u)
    (hhalf : 2 * pvol G (Finset.univ.filter fun u ↦ 0 < ϕ u) ≤ pvol G Finset.univ) :
    G.cheegerConstant * G.degInner ϕ 1 ≤
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ |ϕ u - ϕ v|, fun _ _ ↦ abs_sub_comm _ _⟩ e := by
  let Sval : Finset ℝ := insert 0 (Finset.univ.image ϕ)
  let L : List ℝ := Sval.sort (· ≤ ·)
  have hpair : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact lt_of_le_of_ne ((Sval.pairwise_sort (· ≤ ·)).rel_get_of_lt hij)
      ((Sval.sort_nodup (· ≤ ·)).getElem_inj_iff.ne.mpr hij.ne)
  have hmem_L : ∀ x : ℝ, x ∈ L ↔ x ∈ Sval := fun x ↦ Sval.mem_sort _
  have h0_mem : (0 : ℝ) ∈ L := (hmem_L 0).mpr (Finset.mem_insert_self _ _)
  have hL_pos : 0 < L.length := List.length_pos_iff_exists_mem.mpr ⟨0, h0_mem⟩
  have hL_ge0 : ∀ x ∈ L, 0 ≤ x := fun x hx ↦ by
    rcases Finset.mem_insert.mp ((hmem_L x).mp hx) with rfl | hx_img
    · exact le_rfl
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact hnn u
  have hL0 : L[0]'hL_pos = 0 := by
    obtain ⟨j0, hj0_lt, hj0_eq⟩ := List.mem_iff_getElem.mp h0_mem
    have hj0_le : L[0]'hL_pos ≤ L[j0]'hj0_lt :=
      (list_mem_strict_getElem_lt hpair hL_pos hj0_lt).mpr (Nat.zero_le j0)
    rw [hj0_eq] at hj0_le
    exact le_antisymm hj0_le (hL_ge0 _ (List.getElem_mem hL_pos))
  let idx : V → {j : ℕ // j < L.length} := fun u ↦
    let hx := (hmem_L (ϕ u)).mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ϕ (Finset.mem_univ u)))
    ⟨(List.mem_iff_getElem.mp hx).choose, (List.mem_iff_getElem.mp hx).choose_spec.choose⟩
  have hidx_eq : ∀ u : V, L[(idx u).1]'(idx u).2 = ϕ u := fun u ↦ by
    let hx := (hmem_L (ϕ u)).mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ϕ (Finset.mem_univ u)))
    exact (List.mem_iff_getElem.mp hx).choose_spec.choose_spec
  let Δ : Fin (L.length - 1) → ℝ := fun k ↦
    L[k.val + 1]'(by omega) - L[k.val]'(by omega)
  let Ak : Fin (L.length - 1) → Finset V := fun k ↦
    Finset.univ.filter fun u ↦ L[k.val + 1]'(by omega) ≤ ϕ u
  have hΔ_pos : ∀ k, 0 < Δ k := fun k ↦
    sub_pos.mpr (hpair.rel_get_of_lt (by omega : k.val < k.val + 1))
  have hAk_sub : ∀ k, Ak k ⊆ Finset.univ.filter fun u ↦ 0 < ϕ u := fun k u hu ↦ by
    have hlt0 : (0 : ℝ) < L[k.val + 1]'(by omega) :=
      hL0 ▸ hpair.rel_get_of_lt (by omega : 0 < k.val + 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0.trans_le (Finset.mem_filter.mp hu).2⟩
  have hAk_step : ∀ k, G.cheegerConstant * (pvol G (Ak k) : ℝ) ≤ (G.edgeCutCount (Ak k) : ℝ) := by
    intro k
    have hvol_le : 2 * pvol G (Ak k) ≤ pvol G Finset.univ :=
      (Nat.mul_le_mul_left 2 (pvol_mono G (hAk_sub k))).trans hhalf
    have hvol_compl : pvol G (Ak k) ≤ pvol G (Ak k)ᶜ := by
      have hp := pvol_add_vol_compl G (Ak k); omega
    by_cases hv : 0 < pvol G (Ak k)
    · have hc : Ak k ∈ G.cheegerCuts := (G.mem_cheegerCuts_iff (Ak k)).mpr ⟨hv, by omega⟩
      have hm := G.cheegerConstant_mul_min_vol_le hc
      rwa [min_eq_left (by exact_mod_cast hvol_compl)] at hm
    · have hv0 : pvol G (Ak k) = 0 := Nat.eq_zero_of_not_pos hv
      rw [hv0, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
  have hsum_step :
      ∑ k : Fin (L.length - 1), Δ k * (G.cheegerConstant * (pvol G (Ak k) : ℝ)) ≤
        ∑ k : Fin (L.length - 1), Δ k * (G.edgeCutCount (Ak k) : ℝ) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hAk_step k) (hΔ_pos k).le
  have hvert : ∀ u : V, (∑ k : Fin (L.length - 1), if u ∈ Ak k then Δ k else 0) = ϕ u := by
    intro u
    have hiff : ∀ k : Fin (L.length - 1), u ∈ Ak k ↔ k.val < (idx u).1 := fun k ↦ by
      simp only [Ak, Finset.mem_filter, Finset.mem_univ, true_and, ← hidx_eq u,
        list_mem_strict_getElem_lt hpair]
      omega
    have hcongr : (∑ k : Fin (L.length - 1), if u ∈ Ak k then Δ k else 0) =
        ∑ k : Fin (L.length - 1), if k.val < (idx u).1 then Δ k else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [if_congr (hiff k) rfl rfl]
    rw [hcongr, list_telescope_prefix_sum L (idx u).1 (idx u).2, hidx_eq u, hL0, sub_zero]
  have hLHS :
      (∑ k : Fin (L.length - 1), Δ k * (G.cheegerConstant * (pvol G (Ak k) : ℝ))) =
        G.cheegerConstant * G.degInner ϕ 1 := by
    have hfactor :
        (∑ k : Fin (L.length - 1), Δ k * (G.cheegerConstant * (pvol G (Ak k) : ℝ))) =
          G.cheegerConstant * ∑ k : Fin (L.length - 1), Δ k * (pvol G (Ak k) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor]
    congr 1
    simp only [G.vol_def, Nat.cast_sum, Finset.mul_sum]
    have hswap : ∀ k : Fin (L.length - 1),
        (∑ u ∈ Ak k, Δ k * (G.degree u : ℝ)) =
          ∑ u : V, (if u ∈ Ak k then Δ k else 0) * (G.degree u : ℝ) := fun k ↦ by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
    simp_rw [hswap]
    rw [Finset.sum_comm, G.degInner_def]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.sum_mul, hvert u, Pi.one_apply, mul_one]
  have hmono : ∀ u v : V, ϕ u ≤ ϕ v → ∀ k : Fin (L.length - 1), u ∈ Ak k → v ∈ Ak k :=
    fun _ _ huv _ hu ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans huv⟩
  have hRHS :
      (∑ k : Fin (L.length - 1), Δ k * (G.edgeCutCount (Ak k) : ℝ)) =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |ϕ u - ϕ v|, fun _ _ ↦ abs_sub_comm _ _⟩ e := by
    have hek : ∀ k : Fin (L.length - 1),
        Δ k * (G.edgeCutCount (Ak k) : ℝ) =
          ∑ e ∈ G.edgeFinset,
            Sym2.lift
              ⟨fun u v ↦ Δ k * |(if u ∈ Ak k then (1 : ℝ) else 0) - (if v ∈ Ak k then 1 else 0)|,
                fun _ _ ↦ by simp [abs_sub_comm]⟩ e := fun k ↦ by
      rw [← G.edgeFinset_abs_indicator_sub_eq_edgeCutCount (Ak k), Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by cases e using Sym2.ind with | _ u v => rfl
    simp_rw [hek]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases e using Sym2.ind with | _ u v =>
      simpa only [Sym2.lift_mk] using edge_abs_sub_eq_sum_indicator ϕ Δ Ak hvert hmono u v
  linarith

private lemma abs_sub_posPart_add_negPart (a b : ℝ) :
    |max a 0 - max b 0| + |max (-a) 0 - max (-b) 0| = |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (by linarith : 0 ≤ -a),
      max_eq_left (by linarith : 0 ≤ -b), sub_self, abs_zero, zero_add,
      show -a - -b = -(a - b) by ring, abs_neg]
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (by linarith : 0 ≤ -a),
      max_eq_right (by linarith : -b ≤ 0), zero_sub, abs_neg, sub_zero,
      abs_of_nonneg hb, abs_of_nonneg (by linarith : 0 ≤ -a),
      abs_of_nonpos (by linarith : a - b ≤ 0)]
    ring
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (by linarith : -a ≤ 0),
      max_eq_left (by linarith : 0 ≤ -b), sub_zero, zero_sub, abs_neg,
      abs_of_nonneg ha, abs_of_nonneg (by linarith : 0 ≤ -b),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    ring
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (by linarith : -a ≤ 0),
      max_eq_right (by linarith : -b ≤ 0), sub_self, abs_zero, add_zero]

omit [DecidableEq V] in
private lemma exists_weighted_median (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 0 < pvol G Finset.univ) (f : V → ℝ) :
    ∃ m : ℝ,
      2 * pvol G (Finset.univ.filter fun u ↦ m < f u) ≤ pvol G Finset.univ ∧
      2 * pvol G (Finset.univ.filter fun u ↦ f u < m) ≤ pvol G Finset.univ := by
  classical
  have hne : Nonempty V := by
    by_contra h
    have h0 : pvol G Finset.univ = 0 := by
      rw [vol_def]
      exact Finset.sum_eq_zero fun v _ ↦ (not_nonempty_iff.mp h).elim v
    omega
  let T : Finset ℝ := Finset.univ.image f
  let Tgood : Finset ℝ :=
    T.filter fun t ↦ pvol G Finset.univ ≤ 2 * pvol G (Finset.univ.filter fun u ↦ f u ≤ t)
  have hTgood_ne : Tgood.Nonempty := by
    have hTne : T.Nonempty := Finset.univ_nonempty.image f
    let tmax := T.max' hTne
    refine ⟨tmax, Finset.mem_filter.mpr ⟨Finset.max'_mem T hTne, ?_⟩⟩
    have hall : (Finset.univ.filter fun u ↦ f u ≤ tmax) = Finset.univ :=
      Finset.filter_eq_self.mpr fun u _ ↦
        Finset.le_max' T (f u) (Finset.mem_image_of_mem f (Finset.mem_univ u))
    rw [hall]
    omega
  let m := Tgood.min' hTgood_ne
  have hm_mem : m ∈ Tgood := Finset.min'_mem Tgood hTgood_ne
  have hm_ge : pvol G Finset.univ ≤ 2 * pvol G (Finset.univ.filter fun u ↦ f u ≤ m) :=
    (Finset.mem_filter.mp hm_mem).2
  have hgt : 2 * pvol G (Finset.univ.filter fun u ↦ m < f u) ≤ pvol G Finset.univ := by
    have hcompl : (Finset.univ.filter fun u ↦ m < f u) = (Finset.univ.filter fun u ↦ f u ≤ m)ᶜ := by
      ext u; simp [not_le]
    rw [hcompl]
    have hp := pvol_add_vol_compl G (Finset.univ.filter fun u ↦ f u ≤ m)
    omega
  have hlt : 2 * pvol G (Finset.univ.filter fun u ↦ f u < m) ≤ pvol G Finset.univ := by
    by_cases hprev : (T.filter fun t ↦ t < m).Nonempty
    · let tprev := (T.filter fun t ↦ t < m).max' hprev
      have htprev_mem : tprev ∈ T.filter fun t ↦ t < m := Finset.max'_mem _ hprev
      have htprev_lt : tprev < m := (Finset.mem_filter.mp htprev_mem).2
      have htprev_not : tprev ∉ Tgood := fun hg ↦ htprev_lt.not_ge (Finset.min'_le Tgood tprev hg)
      have htprev_strict :
          2 * pvol G (Finset.univ.filter fun u ↦ f u ≤ tprev) < pvol G Finset.univ := by
        by_contra hge
        exact htprev_not
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htprev_mem).1, not_lt.mp hge⟩)
      have hset :
          (Finset.univ.filter fun u ↦ f u < m) = Finset.univ.filter fun u ↦ f u ≤ tprev := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hu ↦ Finset.le_max' _ (f u) (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), hu⟩),
          fun hu ↦ hu.trans_lt htprev_lt⟩
      rw [hset]
      omega
    · have hempty : (Finset.univ.filter fun u ↦ f u < m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ hfu
        exact hprev
          ⟨f u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), hfu⟩⟩
      rw [hempty, pvol_empty G]
      omega
  exact ⟨m, hgt, hlt⟩

/-- **Weighted-median `ℓ¹` edge-expansion inequality (cleared-denominator form)**:
unconditionally for every finite graph `G` and every function `f : V → ℝ` with `⟨f, 1⟩_G = 0`,
`(h(G) / 2) * ∑ u, |f u| d_u ≤ ∑_{{u,v} ∈ E} |f u - f v|`. -/
theorem cheegerConstant_mul_degInner_le_two_mul_sum_edgeFinset_abs_sub
    (G : SimpleGraph V) [DecidableRel G.Adj] {f : V → ℝ} (hf : G.degInner f 1 = 0) :
    (G.cheegerConstant / 2) * G.degInner (fun u ↦ |f u|) 1 ≤
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩ e := by
  by_cases hV : 0 < pvol G Finset.univ
  · obtain ⟨m, hgt, hlt⟩ := G.exists_weighted_median hV f
    let fp : V → ℝ := fun u ↦ max (f u - m) 0
    let fm : V → ℝ := fun u ↦ max (m - f u) 0
    have hfp_half : 2 * pvol G (Finset.univ.filter fun u ↦ 0 < fp u) ≤ pvol G Finset.univ := by
      have hset : (Finset.univ.filter fun u ↦ 0 < fp u) = Finset.univ.filter fun u ↦ m < f u := by
        ext u; simp [fp, sub_pos]
      rwa [hset]
    have hfm_half : 2 * pvol G (Finset.univ.filter fun u ↦ 0 < fm u) ≤ pvol G Finset.univ := by
      have hset : (Finset.univ.filter fun u ↦ 0 < fm u) = Finset.univ.filter fun u ↦ f u < m := by
        ext u; simp [fm, sub_pos]
      rwa [hset]
    have hco_p := G.cheegerConstant_mul_degInner_le_sum_edgeFinset_abs_sub_of_nonneg
      (fun u ↦ le_max_right (f u - m) 0) hfp_half
    have hco_m := G.cheegerConstant_mul_degInner_le_sum_edgeFinset_abs_sub_of_nonneg
      (fun u ↦ le_max_right (m - f u) 0) hfm_half
    have hsum_edge :
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |fp u - fp v|, fun _ _ ↦ abs_sub_comm _ _⟩ e) +
          (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |fm u - fm v|, fun _ _ ↦ abs_sub_comm _ _⟩ e) =
          ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩ e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases e using Sym2.ind with | _ u v =>
        simp only [Sym2.lift_mk, fp, fm]
        have h := abs_sub_posPart_add_negPart (f u - m) (f v - m)
        simpa [show -(f u - m) = m - f u by ring, show -(f v - m) = m - f v by ring,
          show (f u - m) - (f v - m) = f u - f v by ring] using h
    have hsum_vert : G.degInner fp 1 + G.degInner fm 1 = G.degInner (fun u ↦ |f u - m|) 1 := by
      rw [← G.degInner_add_left]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hpm : fp u + fm u = |f u - m| := by
        rcases le_total (f u) m with hu | hu <;>
          simp [fp, fm, hu, sub_nonneg, abs_of_nonpos, abs_of_nonneg]
      simp [Pi.add_apply, hpm]
    have hm_bound : |m| * (pvol G Finset.univ : ℝ) ≤ G.degInner (fun u ↦ |f u - m|) 1 := by
      have hid : m * (pvol G Finset.univ : ℝ) = ∑ u : V, (m - f u) * (G.degree u : ℝ) := by
        have h0 : ∑ u : V, f u * (G.degree u : ℝ) = 0 := by simpa [degInner_def] using hf
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, h0, sub_zero, ← Finset.mul_sum, G.vol_def, Nat.cast_sum]
      calc |m| * (pvol G Finset.univ : ℝ)
          = |m * (pvol G Finset.univ : ℝ)| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        _ = |∑ u : V, (m - f u) * (G.degree u : ℝ)| := congrArg abs hid
        _ ≤ ∑ u : V, |(m - f u) * (G.degree u : ℝ)| := Finset.abs_sum_le_sum_abs ..
        _ = G.degInner (fun u ↦ |f u - m|) 1 := by
            rw [G.degInner_def]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_sub_comm,
              Pi.one_apply, mul_one]
    have hf_bound : G.degInner (fun u ↦ |f u|) 1 ≤ 2 * G.degInner (fun u ↦ |f u - m|) 1 := by
      have htri : G.degInner (fun u ↦ |f u|) 1 ≤
          G.degInner (fun u ↦ |f u - m|) 1 + |m| * (pvol G Finset.univ : ℝ) := by
        rw [G.degInner_def, G.degInner_def, G.vol_def, Nat.cast_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hle : |f u| ≤ |f u - m| + |m| := by
          simpa [sub_add_cancel] using abs_add_le (f u - m) m
        simp only [Pi.one_apply, mul_one]
        nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree u)]
      linarith
    have hstep : G.cheegerConstant * G.degInner (fun u ↦ |f u - m|) 1 ≤
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩ e := by
      calc G.cheegerConstant * G.degInner (fun u ↦ |f u - m|) 1
          = G.cheegerConstant * G.degInner fp 1 + G.cheegerConstant * G.degInner fm 1 := by
              rw [← mul_add, hsum_vert]
        _ ≤ _ := by linarith
    calc (G.cheegerConstant / 2) * G.degInner (fun u ↦ |f u|) 1
        ≤ (G.cheegerConstant / 2) * (2 * G.degInner (fun u ↦ |f u - m|) 1) :=
          mul_le_mul_of_nonneg_left hf_bound (div_nonneg G.cheegerConstant_nonneg (by norm_num))
      _ = G.cheegerConstant * G.degInner (fun u ↦ |f u - m|) 1 := by ring
      _ ≤ _ := hstep
  · have hvol0 : pvol G Finset.univ = 0 := Nat.eq_zero_of_not_pos hV
    have hdeg0 : ∀ u : V, G.degree u = 0 := fun u ↦ by
      rw [G.vol_def, Finset.sum_eq_zero_iff] at hvol0
      exact hvol0 u (Finset.mem_univ u)
    have hL : G.degInner (fun u ↦ |f u|) 1 = 0 := by
      rw [G.degInner_def]
      exact Finset.sum_eq_zero fun u _ ↦ by simp [hdeg0 u]
    rw [hL, mul_zero]
    exact Finset.sum_nonneg fun e _ ↦ by cases e using Sym2.ind with | _ u v => simp [abs_nonneg]

/-- **Quotient form of Fan Chung's `ℓ¹` inequality**: when every vertex has positive degree and
`f ≠ 0` satisfies `⟨f, 1⟩_G = 0`,
`(∑_{{u,v} ∈ E} |f u - f v|) / (∑ u, |f u| d_u) ≥ h(G) / 2`. -/
theorem cheegerConstant_div_two_le_sum_edgeFinset_abs_sub_div
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    {f : V → ℝ} (hf_ne : f ≠ 0) (hf : G.degInner f 1 = 0) :
    (1 / 2 : ℝ) * G.cheegerConstant ≤
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩ e) /
        G.degInner (fun u ↦ |f u|) 1 := by
  have hden : 0 < G.degInner (fun u ↦ |f u|) 1 := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hf_ne
    rw [G.degInner_def]
    exact Finset.sum_pos' (fun u _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) zero_le_one)
      (Nat.cast_nonneg _)) ⟨v₀, Finset.mem_univ v₀, by
      simpa using mul_pos (abs_pos.mpr hv₀) (Nat.cast_pos.mpr (hdeg v₀))⟩
  rw [le_div_iff₀ hden, one_div]
  simpa only [div_eq_inv_mul] using
    G.cheegerConstant_mul_degInner_le_two_mul_sum_edgeFinset_abs_sub hf

end MedianCoarea

/-! ### 3. Two-Sided Normalized Cheeger Inequality -/

section TwoSidedCheeger

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Upper normalized Cheeger inequality**: unconditionally for every finite graph on
`2 ≤ Fintype.card V` vertices, `1 - μ₁(G) ≤ 2 * h(G)`. -/
theorem one_sub_normAdjEigenvalue_one_le_two_mul_cheegerConstant
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    1 - G.normAdjEigenvalue ⟨1, hcard⟩ ≤ 2 * G.cheegerConstant := by
  by_cases hconn : G.Connected
  · have hne := G.cheegerCuts_nonempty_of_connected hconn hcard
    obtain ⟨S, hS, hvol_le, heq⟩ := G.exists_edgeExpansion_eq_cheegerConstant hne
    obtain ⟨hva, hvb⟩ := (G.mem_cheegerCuts_iff S).mp hS
    let a : ℝ := pvol G S
    let b : ℝ := pvol G Sᶜ
    have ha_pos : 0 < a := Nat.cast_pos.mpr hva
    have hb_pos : 0 < b := Nat.cast_pos.mpr hvb
    let f : V → ℝ := fun v ↦ if v ∈ S then b else -a
    have hsplit : ∀ g : V → ℝ, ∑ v : V, g v = (∑ v ∈ S, g v) + ∑ v ∈ Sᶜ, g v :=
      fun g ↦ (Finset.sum_add_sum_compl S g).symm
    have hf1 : G.degInner f 1 = 0 := by
      rw [G.degInner_def, hsplit]
      have h1 : ∑ v ∈ S, f v * (1 : V → ℝ) v * (G.degree v : ℝ) = b * a := by
        rw [show (∑ v ∈ S, f v * (1 : V → ℝ) v * (G.degree v : ℝ)) =
            ∑ v ∈ S, b * (G.degree v : ℝ) from
          Finset.sum_congr rfl fun v hv ↦ by simp [f, hv], ← Finset.mul_sum, ← Nat.cast_sum,
          ← G.vol_def]
      have h2 : ∑ v ∈ Sᶜ, f v * (1 : V → ℝ) v * (G.degree v : ℝ) = -a * b := by
        rw [show (∑ v ∈ Sᶜ, f v * (1 : V → ℝ) v * (G.degree v : ℝ)) =
            ∑ v ∈ Sᶜ, (-a) * (G.degree v : ℝ) from
          Finset.sum_congr rfl fun v hv ↦ by simp [f, Finset.mem_compl.mp hv],
          ← Finset.mul_sum, ← Nat.cast_sum, ← G.vol_def]
      rw [h1, h2]; ring
    have hff : G.degInner f f = a * b * (a + b) := by
      rw [G.degInner_def, hsplit]
      have h1 : ∑ v ∈ S, f v * f v * (G.degree v : ℝ) = b ^ 2 * a := by
        rw [show (∑ v ∈ S, f v * f v * (G.degree v : ℝ)) = ∑ v ∈ S, b ^ 2 * (G.degree v : ℝ) from
          Finset.sum_congr rfl fun v hv ↦ by simp [f, hv, sq], ← Finset.mul_sum, ← Nat.cast_sum,
          ← G.vol_def]
      have h2 : ∑ v ∈ Sᶜ, f v * f v * (G.degree v : ℝ) = a ^ 2 * b := by
        rw [show (∑ v ∈ Sᶜ, f v * f v * (G.degree v : ℝ)) =
            ∑ v ∈ Sᶜ, a ^ 2 * (G.degree v : ℝ) from
          Finset.sum_congr rfl fun v hv ↦ by simp [f, Finset.mem_compl.mp hv, sq],
          ← Finset.mul_sum, ← Nat.cast_sum, ← G.vol_def]
      rw [h1, h2]; ring
    have henergy :
        G.degInner f (f - G.normWalkMatrix *ᵥ f) = (G.edgeCutCount S : ℝ) * (a + b) ^ 2 := by
      rw [G.degInner_sub_normWalkMatrix]
      have hterm : ∀ u v : V, (f u - f v) ^ 2 =
          (a + b) ^ 2 * |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)| :=
        fun u v ↦ by
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [f, hu, hv] <;> ring
      have hs : (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun _ _ ↦ by ring⟩ e) =
          (a + b) ^ 2 * ∑ e ∈ G.edgeFinset, Sym2.lift
            ⟨fun u v ↦ |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)|,
              fun _ _ ↦ abs_sub_comm _ _⟩ e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        cases e using Sym2.ind with | _ u v => exact hterm u v
      rw [hs, G.edgeFinset_abs_indicator_sub_eq_edgeCutCount S]
      ring
    have hray := hconn.degInner_normWalkMatrix_le_normAdjEigenvalue_one hcard hf1
    have hgap : (1 - G.normAdjEigenvalue ⟨1, hcard⟩) * (a * b * (a + b)) ≤
        (G.edgeCutCount S : ℝ) * (a + b) ^ 2 := by
      have hsub : (1 - G.normAdjEigenvalue ⟨1, hcard⟩) * G.degInner f f ≤
          G.degInner f (f - G.normWalkMatrix *ᵥ f) := by
        rw [G.degInner_sub_right]; linarith
      rwa [hff, henergy] at hsub
    have hdiv : 1 - G.normAdjEigenvalue ⟨1, hcard⟩ ≤
        (G.edgeCutCount S : ℝ) * (a + b) / (a * b) := by
      rw [le_div_iff₀ (mul_pos ha_pos hb_pos)]
      have hle : (1 - G.normAdjEigenvalue ⟨1, hcard⟩) * (a * b) * (a + b) ≤
          (G.edgeCutCount S : ℝ) * (a + b) * (a + b) := by linarith
      exact le_of_mul_le_mul_right hle (add_pos ha_pos hb_pos)
    have hcc_eq : G.cheegerConstant = (G.edgeCutCount S : ℝ) / a := by
      rw [← heq, G.edgeExpansion_def, min_eq_left (Nat.cast_le.mpr hvol_le)]
    have hub : (G.edgeCutCount S : ℝ) * (a + b) / (a * b) ≤ 2 * G.cheegerConstant := by
      rw [hcc_eq]
      have hab : a ≤ b := Nat.cast_le.mpr hvol_le
      have hquot : (a + b) / (a * b) ≤ 2 / a := by
        rw [div_le_div_iff₀ (mul_pos ha_pos hb_pos) ha_pos]
        nlinarith
      calc (G.edgeCutCount S : ℝ) * (a + b) / (a * b)
          = (G.edgeCutCount S : ℝ) * ((a + b) / (a * b)) := by ring
        _ ≤ (G.edgeCutCount S : ℝ) * (2 / a) :=
            mul_le_mul_of_nonneg_left hquot (Nat.cast_nonneg _)
        _ = 2 * ((G.edgeCutCount S : ℝ) / a) := by ring
    exact hdiv.trans hub
  · rw [(G.normAdjEigenvalue_one_eq_one_iff hcard).mpr hconn, sub_self]
    exact mul_nonneg (by norm_num) G.cheegerConstant_nonneg

/-- **Lower normalized Cheeger inequality**: whenever `2 ≤ Fintype.card V` and every vertex has
positive degree (`∀ v, 0 < G.degree v`), `h(G)^2 / 2 ≤ 1 - μ₁(G)`. -/
theorem cheegerConstant_sq_div_two_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hdeg : ∀ v : V, 0 < G.degree v) :
    G.cheegerConstant ^ 2 / 2 ≤ 1 - G.normAdjEigenvalue ⟨1, hcard⟩ := by
  by_cases hconn : G.Connected
  · obtain ⟨f₀, hnorm₀, hf₀1, heig₀⟩ :=
      G.exists_normWalkMatrix_eigenvector_of_connected hconn hcard
        (by simp : 0 < (⟨1, hcard⟩ : Fin (Fintype.card V)).val)
    let μ₁ := G.normAdjEigenvalue ⟨1, hcard⟩
    let Spos : Finset V := Finset.univ.filter fun u ↦ 0 < f₀ u
    let Sneg : Finset V := Finset.univ.filter fun u ↦ 0 < -f₀ u
    have hdisj : Disjoint Spos Sneg :=
      Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ by linarith
    have hvol_sum : pvol G Spos + pvol G Sneg ≤ pvol G Finset.univ := by
      rw [G.vol_def, G.vol_def, ← Finset.sum_union hdisj]
      exact pvol_mono G (Finset.subset_univ _)
    obtain ⟨f, hnorm, hf1, heig, hhalf_f⟩ :
        ∃ f : V → ℝ, G.degNorm f = 1 ∧ G.degInner f 1 = 0 ∧
          G.normWalkMatrix *ᵥ f = μ₁ • f ∧
          2 * pvol G (Finset.univ.filter fun u ↦ 0 < f u) ≤ pvol G Finset.univ := by
      by_cases h : 2 * pvol G Spos ≤ pvol G Finset.univ
      · exact ⟨f₀, hnorm₀, hf₀1, heig₀, h⟩
      · refine ⟨-f₀, by simpa [degNorm_def] using hnorm₀, ?_, ?_, ?_⟩
        · rw [G.degInner_neg_left, hf₀1, neg_zero]
        · rw [Matrix.mulVec_neg, heig₀, smul_neg]
        · change 2 * pvol G Sneg ≤ _; omega
    let g : V → ℝ := fun u ↦ max (f u) 0
    have hg_nn : ∀ u : V, 0 ≤ g u := fun u ↦ le_max_right (f u) 0
    have hgg_pos : 0 < G.degInner g g := by
      refine (G.degInner_self_nonneg g).lt_of_ne' fun hg0 ↦ ?_
      have hg_zero : ∀ u : V, g u = 0 := fun u ↦
        (G.degInner_self_eq_zero_iff g).mp hg0 u (hdeg u).ne'
      have hf_le0 : ∀ u : V, f u ≤ 0 := fun u ↦ by
        have hgu : max (f u) 0 = 0 := hg_zero u
        exact (le_max_left (f u) 0).trans_eq hgu
      have hterm0 : ∀ u : V, f u * (G.degree u : ℝ) = 0 := fun u ↦ by
        have hle0 : ∀ v ∈ Finset.univ, f v * (G.degree v : ℝ) ≤ 0 := fun v _ ↦
          mul_nonpos_of_nonpos_of_nonneg (hf_le0 v) (Nat.cast_nonneg _)
        have hsum0 : ∑ v : V, f v * (G.degree v : ℝ) = 0 := by simpa [degInner_def] using hf1
        exact (Finset.sum_eq_zero_iff_of_nonpos hle0).mp hsum0 u (Finset.mem_univ u)
      have hf_zero : f = 0 := funext fun u ↦
        (mul_eq_zero.mp (hterm0 u)).resolve_right (Nat.cast_ne_zero.mpr (hdeg u).ne')
      rw [G.degNorm_def, hf_zero, G.degInner_zero_left, Real.sqrt_zero] at hnorm
      linarith
    have hray : G.degInner g (g - G.normWalkMatrix *ᵥ g) ≤ (1 - μ₁) * G.degInner g g := by
      rw [G.degInner_def, G.degInner_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases hu : 0 ≤ f u
      · have hgu : g u = f u := max_eq_left hu
        have hPf : (G.normWalkMatrix *ᵥ f) u = μ₁ * f u := congrFun heig u
        have hPg : (G.normWalkMatrix *ᵥ f) u ≤ (G.normWalkMatrix *ᵥ g) u := by
          rw [G.normWalkMatrix_mulVec_apply, G.normWalkMatrix_mulVec_apply]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ le_max_left _ _) ?_
          exact inv_nonneg.mpr (Nat.cast_nonneg _)
        have hpt : g u - (G.normWalkMatrix *ᵥ g) u ≤ (1 - μ₁) * g u := by
          rw [hgu, sub_mul, one_mul]
          linarith
        have := mul_le_mul_of_nonneg_left hpt (hg_nn u)
        simp only [Pi.sub_apply]
        nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree u)]
      · have hgu : g u = 0 := max_eq_right (le_of_not_ge hu)
        simp [hgu]
    have hsub_sq :
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (g u - g v) ^ 2, fun _ _ ↦ by ring⟩ e) ≤
          (1 - μ₁) * G.degInner g g :=
      (G.degInner_sub_normWalkMatrix g).symm.trans_le hray
    have hadd_sq :
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (g u + g v) ^ 2, fun _ _ ↦ by ring⟩ e) ≤
          2 * G.degInner g g := by
      have h0 : 0 ≤ ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ (g u - g v) ^ 2, fun _ _ ↦ by ring⟩ e :=
        Finset.sum_nonneg fun e _ ↦ by cases e using Sym2.ind with | _ u v => simp [sq_nonneg]
      have hid : G.degInner g (g - G.normWalkMatrix *ᵥ g) +
          G.degInner g (g + G.normWalkMatrix *ᵥ g) = 2 * G.degInner g g := by
        rw [G.degInner_sub_right, G.degInner_add_right]; ring
      rw [← G.degInner_add_normWalkMatrix g]
      linarith [G.degInner_sub_normWalkMatrix g]
    let ϕ : V → ℝ := fun u ↦ (g u) ^ 2
    have hϕ_half : 2 * pvol G (Finset.univ.filter fun u ↦ 0 < ϕ u) ≤ pvol G Finset.univ := by
      have hset : (Finset.univ.filter fun u ↦ 0 < ϕ u) = Finset.univ.filter fun u ↦ 0 < f u := by
        ext u
        simp only [ϕ, g, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ by by_contra hle; simp [not_lt.mp hle] at h,
          fun h ↦ by rw [max_eq_left h.le]; positivity⟩
      rwa [hset]
    have hco := G.cheegerConstant_mul_degInner_le_sum_edgeFinset_abs_sub_of_nonneg
      (fun u ↦ sq_nonneg (g u)) hϕ_half
    have hϕ_inner : G.degInner ϕ 1 = G.degInner g g := by
      rw [G.degInner_def, G.degInner_def]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [ϕ, sq]
    rw [hϕ_inner] at hco
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq G.edgeFinset
      (Sym2.lift ⟨fun u v ↦ |g u - g v|, fun _ _ ↦ abs_sub_comm _ _⟩)
      (Sym2.lift ⟨fun u v ↦ g u + g v, fun _ _ ↦ add_comm _ _⟩)
    have hcs1 :
        (∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ |g u - g v|, fun _ _ ↦ abs_sub_comm _ _⟩ e *
            Sym2.lift ⟨fun u v ↦ g u + g v, fun _ _ ↦ add_comm _ _⟩ e) =
          ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |ϕ u - ϕ v|, fun _ _ ↦ abs_sub_comm _ _⟩ e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases e using Sym2.ind with | _ u v =>
        simp only [Sym2.lift_mk, ϕ]
        rw [show g u ^ 2 - g v ^ 2 = (g u - g v) * (g u + g v) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (hg_nn u) (hg_nn v))]
    have hcs2 :
        (∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ |g u - g v|, fun _ _ ↦ abs_sub_comm _ _⟩ e ^ 2) =
          ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (g u - g v) ^ 2, fun _ _ ↦ by ring⟩ e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases e using Sym2.ind with | _ u v => simp [sq_abs]
    have hcs3 :
        (∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ g u + g v, fun _ _ ↦ add_comm _ _⟩ e ^ 2) =
          ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (g u + g v) ^ 2, fun _ _ ↦ by ring⟩ e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases e using Sym2.ind with | _ u v => simp
    rw [hcs1, hcs2, hcs3] at hcs
    have hsq_le : (G.cheegerConstant * G.degInner g g) ^ 2 ≤
        ((1 - μ₁) * G.degInner g g) * (2 * G.degInner g g) := by
      have h1 : (G.cheegerConstant * G.degInner g g) ^ 2 ≤
          (∑ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦ |ϕ u - ϕ v|, fun _ _ ↦ abs_sub_comm _ _⟩ e) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg G.cheegerConstant_nonneg hgg_pos.le) hco 2
      have h2 :
          (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (g u - g v) ^ 2, fun _ _ ↦ by ring⟩ e) *
            (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (g u + g v) ^ 2, fun _ _ ↦ by ring⟩ e) ≤
          ((1 - μ₁) * G.degInner g g) * (2 * G.degInner g g) :=
        mul_le_mul hsub_sq hadd_sq
          (Finset.sum_nonneg fun e _ ↦ by cases e using Sym2.ind with | _ u v => simp [sq_nonneg])
          (mul_nonneg (sub_nonneg.mpr (G.normAdjEigenvalue_le_one ⟨1, hcard⟩)) hgg_pos.le)
      exact (h1.trans hcs).trans h2
    have hfactor : G.cheegerConstant ^ 2 * G.degInner g g ^ 2 ≤
        (2 * (1 - μ₁)) * G.degInner g g ^ 2 := by linarith
    have hfinal := le_of_mul_le_mul_right hfactor (sq_pos_of_pos hgg_pos)
    change G.cheegerConstant ^ 2 / 2 ≤ 1 - μ₁
    linarith
  · rw [(G.cheegerConstant_eq_zero_iff hcard hdeg).mpr hconn, zero_pow two_ne_zero, zero_div]
    exact sub_nonneg.mpr (G.normAdjEigenvalue_le_one ⟨1, hcard⟩)

/-- **Connected lower Cheeger inequality**: on any connected graph with `2 ≤ Fintype.card V`,
`h(G)^2 / 2 ≤ 1 - μ₁(G)`. -/
theorem Connected.cheegerConstant_sq_div_two_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.cheegerConstant ^ 2 / 2 ≤ 1 - G.normAdjEigenvalue ⟨1, hcard⟩ := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact G.cheegerConstant_sq_div_two_le hcard fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v

end TwoSidedCheeger

/-! ### 4. Concrete Cheeger Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- On `K₁` (`⊥ : SimpleGraph (Fin 1)`), `cheegerConstant` is `0`. -/
theorem cheegerConstant_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).cheegerConstant = 0 := by
  have hne : ¬ (⊥ : SimpleGraph (Fin 1)).cheegerCuts.Nonempty := fun ⟨S, hS⟩ ↦ by
    obtain ⟨hv, _⟩ := (mem_cheegerCuts_iff _ S).mp hS
    have hv0 : pvol (⊥ : SimpleGraph (Fin 1)) S = 0 := by simp [vol_def]
    omega
  exact cheegerConstant_eq_zero_of_not_nonempty _ hne

/-- On `K₂`, `cheegerConstant = 1` (attaining equality `1 - μ₁ = 2 * h` in upper Cheeger). -/
theorem cheegerConstant_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).cheegerConstant = 1 ∧
      1 - (⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue ⟨1, by simp⟩ =
        2 * (⊤ : SimpleGraph (Fin 2)).cheegerConstant := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hcut : G.cheegerConstant = 1 := by
    apply le_antisymm G.cheegerConstant_le_one
    obtain ⟨S, hS, _, heq⟩ := G.exists_edgeExpansion_eq_cheegerConstant
      (G.cheegerCuts_nonempty_of_connected (connected_top (V := Fin 2)) (by simp))
    have hdeg : ∀ v : Fin 2, G.degree v = 1 := fun v ↦ by
      fin_cases v <;> decide
    obtain ⟨hSne, hSn⟩ := (G.mem_cheegerCuts_iff_of_degree_pos (fun v ↦ by simp [hdeg v]) S).mp hS
    have hScard : S.card = 1 := by
      have hc : S.card < 2 := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSn)
      have hp := hSne.card_pos
      omega
    have hvolS : pvol G S = 1 := by simp [vol_def, hdeg, hScard]
    have hvolSc : pvol G Sᶜ = 1 := by
      have hc : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hScard]
      simp [vol_def, hdeg, hc]
    have hcut1 : 0 < G.edgeCutCount S := G.edgeCutCount_pos_of_connected connected_top hSne hSn
    have hcutle : G.edgeCutCount S ≤ 1 := (G.edgeCutCount_le_vol S).trans_eq hvolS
    have hcut_eq : G.edgeCutCount S = 1 := by omega
    rw [← heq, G.edgeExpansion_def, hcut_eq, hvolS, hvolSc]
    norm_num
  refine ⟨hcut, ?_⟩
  have hmu : (⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue ⟨1, by simp⟩ = -1 := by
    change (⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue (1 : Fin 2) = -1
    rw [normAdjEigenvalue_top_fin_two]
    norm_num
  change 1 - (⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue ⟨1, by simp⟩ =
    2 * (⊤ : SimpleGraph (Fin 2)).cheegerConstant
  rw [hcut, hmu]
  norm_num

/-- On `K₃`, `cheegerConstant = 1` and `1 - μ₁ = 3 / 2`. -/
theorem cheegerConstant_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).cheegerConstant = 1 ∧
      1 - (⊤ : SimpleGraph (Fin 3)).normAdjEigenvalue ⟨1, by simp⟩ = 3 / 2 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hcut : G.cheegerConstant = 1 := by
    apply le_antisymm G.cheegerConstant_le_one
    obtain ⟨S, hS, _, heq⟩ := G.exists_edgeExpansion_eq_cheegerConstant
      (G.cheegerCuts_nonempty_of_connected (connected_top (V := Fin 3)) (by simp))
    have hdeg : ∀ v : Fin 3, G.degree v = 2 := fun v ↦ by
      fin_cases v <;> decide
    obtain ⟨hSne, _⟩ := (G.mem_cheegerCuts_iff_of_degree_pos (fun v ↦ by simp [hdeg v]) S).mp hS
    have hScard : S.card = 1 := by
      have hp := hSne.card_pos
      have hv1 : pvol G S = 2 * S.card := by simp [vol_def, hdeg]; ring
      have hv2 : pvol G Sᶜ = 2 * (3 - S.card) := by
        rw [vol_def]
        simp [hdeg, Finset.card_compl, Nat.mul_comm]
      omega
    have hvolS : pvol G S = 2 := by simp [vol_def, hdeg, hScard]
    have hvolSc : pvol G Sᶜ = 4 := by
      have hc : Sᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hScard]
      simp [vol_def, hdeg, hc]
    have hcut_eq : G.edgeCutCount S = 2 := by
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hScard
      rw [G.edgeCutCount_eq_card_filter]
      have hcard_eq : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
          p.1 ∈ ({v} : Finset (Fin 3)) ∧ p.2 ∉ ({v} : Finset (Fin 3)) ∧ G.Adj p.1 p.2).card =
          (G.neighborFinset v).card := by
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hp1, _, hadj⟩ := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_singleton.mp hp1] at hadj
          exact (G.mem_neighborFinset v p.2).mpr hadj
        · intro p₁ hp₁ p₂ hp₂ h
          obtain ⟨h1, _⟩ := (Finset.mem_filter.mp hp₁).2
          obtain ⟨h2, _⟩ := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) h
        · intro w hw
          have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
          exact ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self v,
            Finset.notMem_singleton.mpr hadj.ne', hadj⟩, rfl⟩
      rw [hcard_eq, G.card_neighborFinset_eq_degree, hdeg v]
    rw [← heq, G.edgeExpansion_def, hcut_eq, hvolS, hvolSc]
    norm_num
  refine ⟨hcut, ?_⟩
  have hmu : (⊤ : SimpleGraph (Fin 3)).normAdjEigenvalue ⟨1, by simp⟩ = -1 / 2 := by
    change (⊤ : SimpleGraph (Fin 3)).normAdjEigenvalue (1 : Fin 3) = -1 / 2
    rw [normAdjEigenvalue_top_fin_three]
    norm_num
  change 1 - (⊤ : SimpleGraph (Fin 3)).normAdjEigenvalue ⟨1, by simp⟩ = 3 / 2
  rw [hmu]
  norm_num

/-- On the 4-cycle `cycleGraph 4`, `cheegerConstant = 1 / 2` and `1 - μ₁ = 1`, attaining
equality `1 - μ₁ = 2 * h` in the upper Cheeger bound. -/
theorem cheegerConstant_cycleGraph_four :
    (cycleGraph 4).cheegerConstant = 1 / 2 ∧
      1 - (cycleGraph 4).normAdjEigenvalue ⟨1, by simp⟩ = 1 := by
  let G := cycleGraph 4
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le (n := 1)
  have hmu : G.normAdjEigenvalue ⟨1, by simp⟩ = 0 := by
    rw [G.normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg (by norm_num) ⟨1, by simp⟩,
      eigenvalues₀_normAdjMatrix_cycleGraph_four]
    rfl
  have hgap : 1 - G.normAdjEigenvalue ⟨1, by simp⟩ = 1 := by rw [hmu]; norm_num
  have hlb : 1 / 2 ≤ G.cheegerConstant := by
    have hup := G.one_sub_normAdjEigenvalue_one_le_two_mul_cheegerConstant (by simp)
    linarith
  have hub : G.cheegerConstant ≤ 1 / 2 := by
    let S : Finset (Fin 4) := {0, 1}
    have hS : S ∈ G.cheegerCuts := (G.mem_cheegerCuts_iff_of_degree_pos
      (fun v ↦ by simp [hreg.degree_eq v]) S).mpr
      ⟨⟨0, by simp [S]⟩, fun h ↦ by
        have hc := congrArg Finset.card h
        norm_num [S] at hc⟩
    have hvolS : pvol G S = 4 := by
      rw [G.vol_def, Finset.sum_pair (by decide), hreg.degree_eq 0, hreg.degree_eq 1]
    have hvolSc : pvol G Sᶜ = 4 := by
      have hp := pvol_add_vol_compl G S
      rw [G.vol_def Finset.univ, show ∑ u : Fin 4, G.degree u = 4 * 2 from by
        simp [hreg.degree_eq]] at hp
      omega
    have hcut_eq : G.edgeCutCount S = 2 := by
      rw [G.edgeCutCount_eq_card_filter]
      decide
    have hle := G.cheegerConstant_le_edgeExpansion hS
    rw [G.edgeExpansion_def, hcut_eq, hvolS, hvolSc] at hle
    norm_num at hle
    exact hle
  exact ⟨le_antisymm hub hlb, hgap⟩

/-- On `K₂ ⊔ K₁`, `cheegerConstant = 1` despite `μ₁ = 1` (disconnectedness), while the indicator `f`
of the isolated vertex violates both the unguarded Cheeger lower bound and the unguarded quotient
`ℓ¹` coarea inequality. -/
theorem cheegerConstant_k2_disjoint_k1 :
    let G : SimpleGraph (Fin 2 ⊕ Fin 1) :=
      (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))
    let f : Fin 2 ⊕ Fin 1 → ℝ := fun x ↦ match x with | .inl _ => 0 | .inr _ => 1
    ∀ [DecidableRel G.Adj],
      G.cheegerConstant = 1 ∧
        G.degInner f 1 = 0 ∧
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩ e) /
            G.degInner (fun u ↦ |f u|) 1 < G.cheegerConstant / 2 ∧
        1 - G.normAdjEigenvalue ⟨1, by simp⟩ < G.cheegerConstant ^ 2 / 2 := by
  intro G f _
  have hiso : G.IsIsolated (.inr (0 : Fin 1)) := fun x hadj ↦ by
    rcases x with a | b <;> simp [G] at hadj
  have hdeg_r : ∀ inst : Fintype ↑(G.neighborSet (.inr (0 : Fin 1))),
      @SimpleGraph.degree _ G (.inr 0) inst = 0 := fun inst ↦
    @SimpleGraph.IsIsolated.degree_eq_zero _ G (.inr 0) inst hiso
  have hdeg_l : ∀ (a : Fin 2) (inst : Fintype ↑(G.neighborSet (.inl a))),
      @SimpleGraph.degree _ G (.inl a) inst = 1 := fun a inst ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (.inl a) = {.inl (1 - a)} := by
      ext (b | b)
      · fin_cases a <;> fin_cases b <;> simp [G]
      · simp [G]
    rw [hset, Finset.card_singleton]
  have hvol_univ : pvol G Finset.univ = 2 := by
    rw [G.vol_def, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, hdeg_l 0 _,
      hdeg_l 1 _, hdeg_r _]
  have hadj01 : G.Adj (.inl 0) (.inl 1) := SimpleGraph.sum_adj_inl.mpr (by decide)
  have hcc : G.cheegerConstant = 1 := by
    apply le_antisymm G.cheegerConstant_le_one
    have hne : G.cheegerCuts.Nonempty :=
      G.cheegerCuts_nonempty_of_edgeFinset_nonempty ⟨s(.inl 0, .inl 1), G.mem_edgeFinset.mpr hadj01⟩
    obtain ⟨S, hS, hvol_le, heq⟩ := G.exists_edgeExpansion_eq_cheegerConstant hne
    obtain ⟨hv1, hv2⟩ := (G.mem_cheegerCuts_iff S).mp hS
    have hvol_S1 : pvol G S = 1 := by
      have hp := pvol_add_vol_compl G S
      omega
    have hvol_Sc1 : pvol G Sᶜ = 1 := by
      have hp := pvol_add_vol_compl G S
      omega
    have hsplit : (.inl 0 ∈ S ∧ .inl 1 ∉ S) ∨ (.inl 1 ∈ S ∧ .inl 0 ∉ S) := by
      by_contra h
      push Not at h
      by_cases h0 : .inl (0 : Fin 2) ∈ S
      · have h1 : .inl (1 : Fin 2) ∈ S := h.1 h0
        have hle : pvol G {.inl 0, .inl 1} ≤ pvol G S := pvol_mono G fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : pvol G {.inl 0, .inl 1} = 2 := by
          rw [G.vol_def, Finset.sum_pair (by decide), hdeg_l 0 _, hdeg_l 1 _]
        omega
      · have h1 : .inl (1 : Fin 2) ∉ S := fun h1' ↦ h0 (h.2 h1')
        have hsub : S ⊆ {.inr 0} := fun x hx ↦ by
          rcases x with a | a
          · fin_cases a <;> contradiction
          · simp [Fin.eq_zero a]
        have hle : pvol G S ≤ pvol G {.inr 0} := pvol_mono G hsub
        have h0' : pvol G {.inr 0} = 0 := by rw [pvol_singleton G, hdeg_r _]
        omega
    have hcut_pos : 0 < G.edgeCutCount S := by
      rw [G.edgeCutCount_eq_card_filter]
      rcases hsplit with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact Finset.card_pos.mpr
          ⟨(.inl 0, .inl 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, hadj01⟩⟩
      · exact Finset.card_pos.mpr
          ⟨(.inl 1, .inl 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h0, hadj01.symm⟩⟩
    have hcut_le : G.edgeCutCount S ≤ 1 := (G.edgeCutCount_le_vol S).trans_eq hvol_S1
    have hcut1 : G.edgeCutCount S = 1 := by omega
    rw [← heq, G.edgeExpansion_def, hcut1, hvol_S1, hvol_Sc1]
    norm_num
  have hspec := @normAdjEigenvalue_k2_disjoint_k1 ‹_›
  have h1 := hspec.1
  have hf1 : G.degInner f 1 = 0 := hspec.2.2.1
  have hden0 : G.degInner (fun u ↦ |f u|) 1 = 0 := by
    rw [G.degInner_def, Fintype.sum_sum_type, Fin.sum_univ_one, hdeg_r _]
    simp [f]
  have hedge0 :
      (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩ e) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    cases e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := (G.mem_edgeFinset).mp he
      rcases u with a | a <;> rcases v with b | b
      · simp [f]
      · simp [G] at hadj
      · simp [G] at hadj
      · exact absurd (SimpleGraph.sum_adj_inr.mp hadj) (by simp)
  rw [hcc, hf1, h1, hden0, hedge0, zero_div]
  exact ⟨rfl, rfl, by norm_num, by norm_num⟩

end Witnesses

end SimpleGraph
