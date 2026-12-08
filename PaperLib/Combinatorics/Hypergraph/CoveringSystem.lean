/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import PaperLib.Combinatorics.Hypergraph.TwoGraph

import Mathlib.Tactic.Positivity

/-!
# Turán Covering Systems and Complementation Duality

General foundations of Turán `(k, r)`-covering systems on `TauCeti.UniformHypergraph`:

1. **Turán covering predicate (`IsTuranSystem`) and complementation duality**: every `k`-subset of
   vertices contains a hyperedge, characterized equivalently via weak independent sets and via
   non-embeddability of `complete r (Fin k)` in the complement hypergraph `H.edgeCompl`.
2. **Turán covering numbers (`turanSystemNumber`) and densities (`turanSystemDensity`)**: exact
   finite complement duality `T(n, k, r) + ex(n, K_k^{(r)}) = n.choose r`, exact small-uniformity
   evaluations for `r = 0` and `r = 1`, Katona–Nemetz–Simonovits monotonicity, and limit convergence
   to `1 - π(K_k^{(r)})`.
3. **Non-vacuity and separation witnesses**: explicit witnesses on `Fin 4` separating
   `IsTuranSystem _ 3` from `IsTuranSystem _ 4` are verified by `example`s.

## Main declarations

- `PaperLib.UniformHypergraph.IsTuranSystem`, `isTuranSystem_iff_not_embeds_compl`,
  `isTuranSystem_iff_isFree_compl`, `isTuranSystem_tfae`
- `PaperLib.UniformHypergraph.turanSystemHypergraphs`, `turanSystemNumber`,
  `turanSystemNumber_zero_right`, `turanSystemNumber_one_right`,
  `turanSystemNumber_add_singleTuranNumber_complete`, `turanSystemDensity`,
  `monotoneOn_turanSystemNumber_div_choose`, `turanSystemDensity_add_singleTuranDensity_complete`,
  `tendsto_turanSystemNumber_div_choose`, `tendsto_factorial_mul_turanSystemNumber_div_pow`,
  `turanSystemDensity_le_of_eventually_le`,
  `turanSystemDensity_le_of_eventually_factorial_mul_div_pow_le`

## References

- P. Erdős, *On extremal problems of graphs and generalized graphs*, Israel J. Math. **2** (1964),
  no. 3, 183–190, DOI `10.1007/bf02759942`.
- V. Rödl, *On a packing and covering problem*, European J. Combin. **6** (1985), no. 1, 69–78,
  DOI `10.1016/s0195-6698(85)80023-8`.
- A. Sidorenko, *What we know and what we do not know about Turán numbers*, Graphs Combin. **11**
  (1995), no. 2, 179–199, DOI `10.1007/bf01929486`.
- S. Jukna, *Extremal Combinatorics* (2nd ed.), Springer, 2011,
  DOI `10.1007/978-3-642-17364-6`.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph
open Filter (Tendsto atTop Eventually eventually_ge_atTop)

namespace PaperLib.UniformHypergraph

/-! ### 1. Turán covering systems (`IsTuranSystem`) and complementation duality -/

section IsTuranSystem

variable {r : ℕ} {U V : Type*}

/-- An `r`-uniform hypergraph `H` on `V` is a **Turán `(k, r)`-system** (a covering `(k, r)`
system) if every `k`-element vertex subset `S : Finset V` contains at least one hyperedge
`e ∈ H.edges`. -/
def IsTuranSystem (H : UniformHypergraph r V) (k : ℕ) : Prop :=
  ∀ S : Finset V, #S = k → ∃ e ∈ H.edges, e ⊆ S

/-- Definitional unfolding of `IsTuranSystem H k`. -/
lemma isTuranSystem_def (H : UniformHypergraph r V) (k : ℕ) :
    IsTuranSystem H k = (∀ S : Finset V, #S = k → ∃ e ∈ H.edges, e ⊆ S) := by rfl

/-- Characterization of `IsTuranSystem H k`. -/
@[grind =] lemma isTuranSystem_iff {H : UniformHypergraph r V} {k : ℕ} :
    IsTuranSystem H k ↔ ∀ S : Finset V, #S = k → ∃ e ∈ H.edges, e ⊆ S := Iff.rfl

/-- `IsTuranSystem H k` holds iff no `k`-subset of `V` is weakly independent in `H`. -/
lemma isTuranSystem_iff_forall_not_isWeakIndep {H : UniformHypergraph r V} {k : ℕ} :
    IsTuranSystem H k ↔ ∀ I : Finset V, #I = k → ¬ H.IsWeakIndep I := by
  simp only [isTuranSystem_iff, isWeakIndep_iff, not_forall, not_not, exists_prop]

/-- `IsTuranSystem H k` holds iff there is no weakly independent `k`-subset in `H`. -/
lemma isTuranSystem_iff_not_exists_isWeakIndep {H : UniformHypergraph r V} {k : ℕ} :
    IsTuranSystem H k ↔ ¬ ∃ I : Finset V, #I = k ∧ H.IsWeakIndep I := by
  rw [isTuranSystem_iff_forall_not_isWeakIndep]; push Not; rfl

/-- `IsTuranSystem H k` holds iff every weakly independent subset of `H` has cardinality `< k`.
-/
theorem isTuranSystem_iff_forall_isWeakIndep_card_lt {H : UniformHypergraph r V} {k : ℕ} :
    IsTuranSystem H k ↔ ∀ I : Finset V, H.IsWeakIndep I → #I < k := by
  refine ⟨fun h I hI ↦ ?_, fun h S hS ↦ by
    by_contra! hmiss
    exact absurd (h S (isWeakIndep_iff.mpr hmiss)) (by omega)⟩
  by_contra! hkI
  rcases Finset.exists_subset_card_eq hkI with ⟨S, hSI, hSk⟩
  rcases h S hSk with ⟨e, he, heS⟩
  exact isWeakIndep_iff.mp hI e he (heS.trans hSI)

/-- Adding hyperedges preserves the Turán covering system property. -/
lemma IsTuranSystem.mono_edges {H₁ H₂ : UniformHypergraph r V} {k : ℕ}
    (h : IsTuranSystem H₁ k) (hsub : H₁.edges ⊆ H₂.edges) : IsTuranSystem H₂ k :=
  fun S hS ↦ let ⟨e, he, heS⟩ := h S hS; ⟨e, hsub he, heS⟩

/-- Increasing the subset size threshold `k ≤ k'` preserves `IsTuranSystem`. -/
theorem IsTuranSystem.mono_k {H : UniformHypergraph r V} {k k' : ℕ}
    (h : IsTuranSystem H k) (hkk' : k ≤ k') : IsTuranSystem H k' := fun S hS ↦ by
  rcases Finset.exists_subset_card_eq (hS ▸ hkk') with ⟨T, hTS, hT⟩
  rcases h T hT with ⟨e, he, heT⟩
  exact ⟨e, he, heT.trans hTS⟩

/-- If `V` contains a `k`-element subset and `IsTuranSystem H k`, then `r ≤ k`. -/
theorem IsTuranSystem.le_of_exists_card_eq {H : UniformHypergraph r V} {k : ℕ}
    (h : IsTuranSystem H k) (hS : ∃ S : Finset V, #S = k) : r ≤ k := by
  rcases hS with ⟨S, hS⟩
  rcases h S hS with ⟨e, he, heS⟩
  rw [← H.edge_card e he, ← hS]
  exact Finset.card_le_card heS

/-- If `k ≤ Fintype.card V` and `IsTuranSystem H k`, then `r ≤ k`. -/
theorem IsTuranSystem.le_of_le_card [Fintype V] {H : UniformHypergraph r V} {k : ℕ}
    (h : IsTuranSystem H k) (hkV : k ≤ Fintype.card V) : r ≤ k :=
  h.le_of_exists_card_eq
    ((Finset.exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hkV)).imp
      fun _ h ↦ h.2)

/-- The empty `r`-uniform hypergraph is a Turán `(k, r)`-system iff no `k`-subset of `V` exists.
-/
theorem isTuranSystem_empty_iff_forall_card_ne {k : ℕ} :
    IsTuranSystem (empty r V) k ↔ ∀ S : Finset V, #S ≠ k := by
  simp [isTuranSystem_iff]

/-- On a finite vertex type `V`, `empty r V` is a Turán `(k, r)`-system iff `Fintype.card V < k`.
-/
theorem isTuranSystem_empty_iff [Fintype V] {k : ℕ} :
    IsTuranSystem (empty r V) k ↔ Fintype.card V < k := by
  rw [isTuranSystem_empty_iff_forall_card_ne]
  refine ⟨fun h ↦ ?_, fun h S hS ↦ by have := card_le_univ S; omega⟩
  by_contra! hkV
  rcases Finset.exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hkV) with
    ⟨S, -, hS⟩
  exact h S hS

/-- If `r ≤ k`, the complete `r`-uniform hypergraph on a finite type `V` is a Turán
`(k, r)`-system. -/
theorem isTuranSystem_complete [Fintype V] {k : ℕ} (hrk : r ≤ k) :
    IsTuranSystem (complete r V) k := fun S hS ↦ by
  rcases Finset.exists_subset_card_eq (hS ▸ hrk) with ⟨e, heS, her⟩
  exact ⟨e, mem_edges_complete.mpr her, heS⟩

/-- Every `0`-uniform hypergraph containing the empty edge `{∅}` is a Turán `(k, 0)`-system. -/
theorem isTuranSystem_of_empty_mem_edges {H : UniformHypergraph 0 V} {k : ℕ}
    (hempty : ∅ ∈ H.edges) : IsTuranSystem H k :=
  fun S _ ↦ ⟨∅, hempty, empty_subset S⟩

/-- On a finite type `V`, `complete r V` is a Turán `(k, r)`-system iff `r ≤ k` or
`Fintype.card V < k`. -/
theorem isTuranSystem_complete_iff [Fintype V] {k : ℕ} :
    IsTuranSystem (complete r V) k ↔ r ≤ k ∨ Fintype.card V < k := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hkV : k ≤ Fintype.card V
    · exact Or.inl (h.le_of_le_card hkV)
    · exact Or.inr (lt_of_not_ge hkV)
  · rintro (hrk | hVk)
    · exact isTuranSystem_complete hrk
    · intro S hS; have := card_le_univ S; omega

/-- Transporting an `r`-uniform hypergraph along a bijection `φ : U ≃ V` preserves
`IsTuranSystem _ k`. -/
theorem isTuranSystem_mapEquiv_iff (φ : U ≃ V) (H : UniformHypergraph r U) (k : ℕ) :
    IsTuranSystem (H.mapEquiv φ) k ↔ IsTuranSystem H k := by
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · rcases h (S.map φ.toEmbedding) (by simpa using hS) with ⟨e', he', he'S⟩
    rw [mem_mapEquiv_edges_iff] at he'
    refine ⟨e'.map φ.symm.toEmbedding, he', fun u hu ↦ ?_⟩
    rcases mem_map.mp hu with ⟨v, hv, rfl⟩
    rcases mem_map.mp (he'S hv) with ⟨x, hx, hxv⟩
    simpa [← hxv] using hx
  · let S' : Finset U := S.map φ.symm.toEmbedding
    rcases h S' (by simpa [S'] using hS) with ⟨e, he, heS'⟩
    refine ⟨e.map φ.toEmbedding, map_mem_mapEquiv_edges_iff.mpr he, fun v hv ↦ ?_⟩
    rcases mem_map.mp hv with ⟨u, hu, rfl⟩
    rcases mem_map.mp (heS' hu) with ⟨w, hw, hwu⟩
    simpa [← hwu] using hw

/-- Isomorphic `r`-uniform hypergraphs satisfy `IsTuranSystem _ k` simultaneously. -/
theorem Iso.isTuranSystem_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) (k : ℕ) : IsTuranSystem F k ↔ IsTuranSystem H k := by
  rw [← φ.mapEquiv_eq, isTuranSystem_mapEquiv_iff]

/-- `IsTuranSystem _ k` pulls back along any induced hypergraph embedding. -/
theorem IsInducedEmbed.isTuranSystem [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} {f : U → V} {k : ℕ} (hf : F.IsInducedEmbed H f)
    (hH : IsTuranSystem H k) : IsTuranSystem F k := fun S hS ↦ by
  classical
  rcases isInducedEmbed_iff.mp hf with ⟨hfinj, hfind⟩
  rcases hH (S.image f) (by rw [card_image_of_injective _ hfinj, hS]) with ⟨e', he'H, he'sub⟩
  rcases Finset.subset_image_iff.mp he'sub with ⟨e, heS, rfl⟩
  have her : #e = r := by simpa [card_image_of_injective _ hfinj] using H.edge_card _ he'H
  exact ⟨e, (hfind her).mpr he'H, heS⟩

/-- Restricting a Turán `(k, r)`-system to a vertex subtype preserves `IsTuranSystem _ k`. -/
theorem IsTuranSystem.subtypeInduce {H : UniformHypergraph r V} {k : ℕ}
    (hH : IsTuranSystem H k) (p : V → Prop) : IsTuranSystem (H.subtypeInduce p) k := by
  intro S hS
  have hinj : Function.Injective (Subtype.val : {v : V // p v} → V) := Subtype.val_injective
  rcases hH (S.map (Function.Embedding.subtype p)) (by simpa using hS) with ⟨e', he'H, he'sub⟩
  let e : Finset {v : V // p v} := e'.preimage Subtype.val hinj.injOn
  have he_map : e.map (Function.Embedding.subtype p) = e' := by
    ext v
    simp only [e, mem_map]
    refine ⟨fun ⟨a, ha, hav⟩ ↦ hav ▸ mem_preimage.mp ha, fun hv ↦ ?_⟩
    rcases mem_map.mp (he'sub hv) with ⟨⟨w, hw⟩, _, hweq⟩
    exact ⟨⟨v, hweq ▸ hw⟩, mem_preimage.mpr hv, rfl⟩
  refine ⟨e, mem_induceSubtype_edges_iff.mpr (he_map ▸ he'H), fun u hu ↦ ?_⟩
  have hu' : (Function.Embedding.subtype p) u ∈ S.map (Function.Embedding.subtype p) :=
    he'sub (mem_preimage.mp hu)
  rcases mem_map.mp hu' with ⟨w, hw, hwu⟩
  exact (Subtype.ext hwu) ▸ hw

/-- **Fundamental complementation duality**: `IsTuranSystem H k` holds if and only if
`complete r (Fin k)` does not embed into `H.edgeCompl`. -/
theorem isTuranSystem_iff_not_embeds_compl [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (k : ℕ) :
    IsTuranSystem H k ↔ ¬ (complete r (Fin k)).Embeds H.edgeCompl := by
  constructor
  · intro hT hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    let S : Finset V := univ.image f
    have hS : #S = k := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
    rcases hT S hS with ⟨e, heH, heS⟩
    rcases Finset.subset_image_iff.mp heS with ⟨e₀, -, rfl⟩
    have he₀card : #e₀ = r := by
      simpa [card_image_of_injective _ hfinj] using H.edge_card _ heH
    have he_compl := (isHom_iff.mp hfhom) e₀ (mem_edges_complete.mpr he₀card)
    exact (mem_edgeCompl_edges_iff.mp he_compl).2 heH
  · intro hnot S hS
    by_contra! hmiss
    let eS : Fin k ≃ ↥S := (S.equivFinOfCardEq hS).symm
    let f : Fin k → V := fun i ↦ (eS i).1
    have hfinj : Function.Injective f := Subtype.val_injective.comp eS.injective
    refine hnot (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun a ha ↦ ?_⟩⟩)
    have hcard : #(a.image f) = r := by
      rw [card_image_of_injective _ hfinj]
      exact mem_edges_complete.mp ha
    have hsub : a.image f ⊆ S := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨i, _, rfl⟩
      exact (eS i).2
    exact mem_edgeCompl_edges_iff.mpr ⟨hcard, fun hmem ↦ hmiss (a.image f) hmem hsub⟩

/-- `IsTuranSystem H k` holds if and only if `H.edgeCompl` is `(complete r (Fin k))`-free. -/
theorem isTuranSystem_iff_isFree_compl [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (k : ℕ) :
    IsTuranSystem H k ↔ H.edgeCompl.IsFree (singletonFamily (complete r (Fin k))) := by
  rw [isTuranSystem_iff_not_embeds_compl, isFree_singletonFamily_iff]

/-- Dual formulation: `complete r (Fin k)` fails to embed into `H` iff
`IsTuranSystem H.edgeCompl k`. -/
theorem not_embeds_complete_iff_isTuranSystem_compl [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (k : ℕ) :
    ¬ (complete r (Fin k)).Embeds H ↔ IsTuranSystem H.edgeCompl k := by
  simpa [edgeCompl_edgeCompl] using (isTuranSystem_iff_not_embeds_compl H.edgeCompl k).symm

/-- Dual formulation: `H` is `(complete r (Fin k))`-free iff `IsTuranSystem H.edgeCompl k`. -/
theorem isFree_singletonFamily_complete_iff_isTuranSystem_compl [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (k : ℕ) :
    H.IsFree (singletonFamily (complete r (Fin k))) ↔ IsTuranSystem H.edgeCompl k := by
  rw [isFree_singletonFamily_iff, not_embeds_complete_iff_isTuranSystem_compl]

/-- Five-way equivalence characterizing Turán `(k, r)`-systems on finite vertex types. -/
theorem isTuranSystem_tfae [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) (k : ℕ) :
    List.TFAE
      [ IsTuranSystem H k,
        ¬ (complete r (Fin k)).Embeds H.edgeCompl,
        H.edgeCompl.IsFree (singletonFamily (complete r (Fin k))),
        ∀ I : Finset V, #I = k → ¬ H.IsWeakIndep I,
        ∀ I : Finset V, H.IsWeakIndep I → #I < k ] := by
  tfae_have 1 ↔ 2 := isTuranSystem_iff_not_embeds_compl H k
  tfae_have 1 ↔ 3 := isTuranSystem_iff_isFree_compl H k
  tfae_have 1 ↔ 4 := isTuranSystem_iff_forall_not_isWeakIndep
  tfae_have 1 ↔ 5 := isTuranSystem_iff_forall_isWeakIndep_card_lt
  tfae_finish

end IsTuranSystem

/-! ### 2. Turán covering numbers, densities, complement duality, and KNS monotonicity -/

section TuranSystemNumberAndDensity

variable {r : ℕ} {V : Type*}

/-- Hypergraph complementation `UniformHypergraph.edgeCompl` is injective. -/
theorem uniformHypergraph_compl_injective [Fintype V] [DecidableEq V] :
    Function.Injective (UniformHypergraph.edgeCompl (r := r) (V := V)) :=
  fun H₁ H₂ h ↦ by rw [← edgeCompl_edgeCompl H₁, h, edgeCompl_edgeCompl]

/-- The finite family of all Turán `(k, r)`-systems on `Fin n`, constructed as complements of
`(complete r (Fin k))`-free hypergraphs on `Fin n`. -/
noncomputable def turanSystemHypergraphs (k r n : ℕ) : Finset (UniformHypergraph r (Fin n)) :=
  (freeHypergraphs r (singletonFamily (complete r (Fin k))) n).map
    ⟨UniformHypergraph.edgeCompl, uniformHypergraph_compl_injective⟩

/-- Definitional unfolding of `turanSystemHypergraphs k r n`. -/
lemma turanSystemHypergraphs_def (k r n : ℕ) :
    turanSystemHypergraphs k r n =
      (freeHypergraphs r (singletonFamily (complete r (Fin k))) n).map
        ⟨UniformHypergraph.edgeCompl, uniformHypergraph_compl_injective⟩ := by rfl

/-- A hypergraph `H` on `Fin n` lies in `turanSystemHypergraphs k r n` iff `IsTuranSystem H k`.
-/
@[simp, grind =] lemma mem_turanSystemHypergraphs_iff {k r n : ℕ}
    {H : UniformHypergraph r (Fin n)} :
    H ∈ turanSystemHypergraphs k r n ↔ IsTuranSystem H k := by
  rw [turanSystemHypergraphs_def, mem_map]
  constructor
  · rintro ⟨G, hG, rfl⟩
    rw [mem_freeHypergraphs_iff, isFree_singletonFamily_complete_iff_isTuranSystem_compl] at hG
    exact hG
  · intro hH
    refine ⟨H.edgeCompl, mem_freeHypergraphs_iff.mpr ((isTuranSystem_iff_isFree_compl H k).mp hH),
      edgeCompl_edgeCompl H⟩

/-- Complementation identifies `turanSystemHypergraphs k r n` with `K_k^{(r)}`-free hypergraphs.
-/
theorem compl_mem_freeHypergraphs_iff_mem_turanSystemHypergraphs {k r n : ℕ}
    {H : UniformHypergraph r (Fin n)} :
    H.edgeCompl ∈ freeHypergraphs r (singletonFamily (complete r (Fin k))) n ↔
      H ∈ turanSystemHypergraphs k r n := by
  rw [mem_freeHypergraphs_iff, mem_turanSystemHypergraphs_iff, isTuranSystem_iff_isFree_compl]

/-- Complementation preserves exact cardinality of the extremal families. -/
theorem card_turanSystemHypergraphs_eq_card_freeHypergraphs (k r n : ℕ) :
    #(turanSystemHypergraphs k r n) =
      #(freeHypergraphs r (singletonFamily (complete r (Fin k))) n) := by
  rw [turanSystemHypergraphs_def, card_map]

/-- `turanSystemHypergraphs k r n` is nonempty iff `r ≤ k` or `n < k`. -/
theorem turanSystemHypergraphs_nonempty_iff {k r n : ℕ} :
    (turanSystemHypergraphs k r n).Nonempty ↔ r ≤ k ∨ n < k := by
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, ?_⟩
  · rw [mem_turanSystemHypergraphs_iff, isTuranSystem_iff_not_embeds_compl] at hH
    by_cases hkn : k ≤ n
    · left
      have hT : IsTuranSystem H k := (isTuranSystem_iff_not_embeds_compl H k).mpr hH
      exact hT.le_of_le_card (by simpa using hkn)
    · exact Or.inr (lt_of_not_ge hkn)
  · intro h
    refine ⟨complete r (Fin n), mem_turanSystemHypergraphs_iff.mpr ?_⟩
    exact isTuranSystem_complete_iff.mpr (by simpa using h)

/-- `turanSystemHypergraphs k r n` is empty iff `k < r` and `k ≤ n`. -/
theorem turanSystemHypergraphs_eq_empty_iff {k r n : ℕ} :
    turanSystemHypergraphs k r n = ∅ ↔ k < r ∧ k ≤ n := by
  rw [← not_nonempty_iff_eq_empty, turanSystemHypergraphs_nonempty_iff]; omega

/-- The **Turán covering number** `T(n, k, r)`: the minimum number of hyperedges in a Turán
`(k, r)`-system on `Fin n`. When no such system exists (`k < r` and `k ≤ n`), this takes the
conventional empty-infimum value `n.choose r`, preserving complementation duality
`T(n, k, r) + ex(n, K_k^{(r)}) = n.choose r` unconditionally. -/
noncomputable def turanSystemNumber (k r n : ℕ) : ℕ :=
  if h : (turanSystemHypergraphs k r n).Nonempty then
    (turanSystemHypergraphs k r n).inf' h fun H ↦ #H.edges
  else n.choose r

/-- Definitional unfolding of `turanSystemNumber k r n`. -/
lemma turanSystemNumber_def (k r n : ℕ) :
    turanSystemNumber k r n =
      if h : (turanSystemHypergraphs k r n).Nonempty then
        (turanSystemHypergraphs k r n).inf' h fun H ↦ #H.edges
      else n.choose r := by rfl

/-- When `turanSystemHypergraphs k r n` is nonempty (`r ≤ k ∨ n < k`), `turanSystemNumber k r n`
equals the finite infimum `Finset.inf'` of `#H.edges`. -/
theorem turanSystemNumber_eq_inf' {k r n : ℕ} (h : (turanSystemHypergraphs k r n).Nonempty) :
    turanSystemNumber k r n = (turanSystemHypergraphs k r n).inf' h fun H ↦ #H.edges := by
  simp only [turanSystemNumber_def, h, ↓reduceDIte]

/-- In the empty regime (`k < r` and `k ≤ n`), `turanSystemNumber k r n` defaults to `n.choose r`.
-/
theorem turanSystemNumber_of_lt_of_le {k r n : ℕ} (hkr : k < r) (hkn : k ≤ n) :
    turanSystemNumber k r n = n.choose r := by
  have hnot : ¬ (turanSystemHypergraphs k r n).Nonempty := by
    rw [turanSystemHypergraphs_nonempty_iff]; omega
  simp only [turanSystemNumber_def, hnot, ↓reduceDIte]

/-- Every Turán `(k, r)`-system on `Fin n` has at least `turanSystemNumber k r n` hyperedges. -/
theorem turanSystemNumber_le_card_edges {k r n : ℕ} {H : UniformHypergraph r (Fin n)}
    (hH : IsTuranSystem H k) : turanSystemNumber k r n ≤ #H.edges := by
  have hmem : H ∈ turanSystemHypergraphs k r n := mem_turanSystemHypergraphs_iff.mpr hH
  rw [turanSystemNumber_eq_inf' ⟨H, hmem⟩]
  exact Finset.inf'_le (fun G ↦ #G.edges) hmem

/-- Every Turán `(k, r)`-system on a finite vertex type `V` has at least
`turanSystemNumber k r (Fintype.card V)` hyperedges. -/
theorem turanSystemNumber_le_card_edges_of_fintype [Fintype V] {k : ℕ}
    {H : UniformHypergraph r V} (hH : IsTuranSystem H k) :
    turanSystemNumber k r (Fintype.card V) ≤ #H.edges := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← card_edges_mapEquiv φ H]
  exact turanSystemNumber_le_card_edges ((isTuranSystem_mapEquiv_iff φ H k).mpr hH)

/-- Whenever `r ≤ k ∨ n < k`, there exists a Turán `(k, r)`-system on `Fin n` attaining
`turanSystemNumber k r n`. -/
theorem exists_isTuranSystem_card_edges_eq_turanSystemNumber {k r n : ℕ}
    (hrk : r ≤ k ∨ n < k) :
    ∃ H : UniformHypergraph r (Fin n), IsTuranSystem H k ∧ #H.edges = turanSystemNumber k r n := by
  have hne : (turanSystemHypergraphs k r n).Nonempty := turanSystemHypergraphs_nonempty_iff.mpr hrk
  rcases Finset.exists_mem_eq_inf' hne (fun H : UniformHypergraph r (Fin n) ↦ #H.edges) with
    ⟨H, hH, hEq⟩
  exact ⟨H, mem_turanSystemHypergraphs_iff.mp hH, by rw [turanSystemNumber_eq_inf' hne, hEq]⟩

/-- The Turán covering number `turanSystemNumber k r n` never exceeds `n.choose r`. -/
theorem turanSystemNumber_le_choose (k r n : ℕ) : turanSystemNumber k r n ≤ n.choose r := by
  by_cases hne : (turanSystemHypergraphs k r n).Nonempty
  · rcases hne with ⟨H, hH⟩
    exact (turanSystemNumber_le_card_edges (mem_turanSystemHypergraphs_iff.mp hH)).trans
      (by simpa using H.card_edges_le)
  · simp only [turanSystemNumber_def, hne, ↓reduceDIte, le_rfl]

/-- When `n < k`, `turanSystemNumber k r n = 0` (the empty hypergraph is a Turán system). -/
theorem turanSystemNumber_eq_zero_of_lt {k r n : ℕ} (hnk : n < k) :
    turanSystemNumber k r n = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hempty : IsTuranSystem (empty r (Fin n)) k :=
    isTuranSystem_empty_iff.mpr (by simpa using hnk)
  simpa using turanSystemNumber_le_card_edges hempty

/-- When `r ≤ k`, `T(k, k, r) = 1`. -/
theorem turanSystemNumber_self {k r : ℕ} (hrk : r ≤ k) : turanSystemNumber k r k = 1 := by
  rcases exists_isTuranSystem_card_edges_eq_turanSystemNumber (k := k) (r := r) (n := k)
    (Or.inl hrk) with ⟨H, hH, hHcard⟩
  have h1 : 1 ≤ #H.edges := by
    rcases hH univ (by simp) with ⟨e, he, -⟩
    exact Finset.card_pos.mpr ⟨e, he⟩
  have hle_univ : r ≤ #(univ : Finset (Fin k)) := by simpa [card_univ, Fintype.card_fin] using hrk
  rcases Finset.exists_subset_card_eq hle_univ with ⟨e₀, -, he₀card⟩
  let H₀ : UniformHypergraph r (Fin k) :=
    ⟨{e₀}, fun e he ↦ by rw [mem_singleton.mp he, he₀card]⟩
  have hH₀ : IsTuranSystem H₀ k := fun S hS ↦ by
    rw [Finset.eq_univ_of_card S (by simpa using hS)]
    exact ⟨e₀, mem_singleton_self e₀, subset_univ e₀⟩
  have hle : turanSystemNumber k r k ≤ 1 := by
    simpa [H₀] using turanSystemNumber_le_card_edges hH₀
  omega

/-- For `k ≤ n`, `T(n, k, 0) = 1` (witnessed by `{∅}`). -/
theorem turanSystemNumber_zero_right {k n : ℕ} (hkn : k ≤ n) : turanSystemNumber k 0 n = 1 := by
  rcases exists_isTuranSystem_card_edges_eq_turanSystemNumber (k := k) (r := 0) (n := n)
    (Or.inl (Nat.zero_le k)) with ⟨H, hH, hHcard⟩
  have hS : ∃ S : Finset (Fin n), #S = k :=
    (Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hkn)).imp
      fun _ h ↦ h.2
  rcases hS with ⟨S, hSk⟩
  have h1 : 1 ≤ #H.edges := by
    rcases hH S hSk with ⟨e, he, -⟩
    exact Finset.card_pos.mpr ⟨e, he⟩
  have hle : turanSystemNumber k 0 n ≤ 1 := by
    simpa using (turanSystemNumber_le_card_edges
      (isTuranSystem_complete (V := Fin n) (r := 0) (Nat.zero_le k))).trans
      (by simpa using (complete 0 (Fin n)).card_edges_le)
  omega

/-- For `1 ≤ k ≤ n`, `T(n, k, 1) = n + 1 - k`. -/
theorem turanSystemNumber_one_right {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    turanSystemNumber k 1 n = n + 1 - k := by
  refine le_antisymm ?_ ?_
  · let f : Fin (n + 1 - k) ↪ Fin n :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let A : Finset (Fin n) := univ.map f
    have hA_card : #A = n + 1 - k := by rw [card_map, card_univ, Fintype.card_fin]
    let H : UniformHypergraph 1 (Fin n) :=
      ⟨A.image singleton, fun e he ↦ by rcases mem_image.mp he with ⟨v, _, rfl⟩; simp⟩
    have hH_card : #H.edges = n + 1 - k := by
      change #(A.image singleton) = n + 1 - k
      rw [card_image_of_injective _ singleton_injective, hA_card]
    have hT : IsTuranSystem H k := fun S hS ↦ by
      by_contra! hmiss
      have hsub : S ⊆ univ \ A := fun v hv ↦ mem_sdiff.mpr ⟨mem_univ v, fun hvA ↦
        hmiss {v} (mem_image_of_mem singleton hvA) (singleton_subset_iff.mpr hv)⟩
      have hcard_diff : #(univ \ A) = k - 1 := by
        rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hA_card]; omega
      have hle := card_le_card hsub
      omega
    exact hH_card ▸ turanSystemNumber_le_card_edges hT
  · rcases exists_isTuranSystem_card_edges_eq_turanSystemNumber (k := k) (r := 1) (n := n)
      (Or.inl hk) with ⟨H, hH, hHcard⟩
    let U : Finset (Fin n) := univ.filter fun v ↦ {v} ∉ H.edges
    have hU_lt : #U < k := by
      by_contra! hkU
      rcases Finset.exists_subset_card_eq hkU with ⟨S, hSU, hSk⟩
      rcases hH S hSk with ⟨e, he, heS⟩
      rcases card_eq_one.mp (H.edge_card e he) with ⟨v, rfl⟩
      exact (mem_filter.mp (hSU (heS (mem_singleton_self v)))).2 he
    have hEq_edges : H.edges = (univ \ U).image singleton := by
      ext e
      simp only [mem_image, mem_sdiff, mem_univ, true_and]
      refine ⟨fun he ↦ ?_, fun ⟨v, hv, hve⟩ ↦ hve ▸ by
        by_contra hvnot
        exact hv (mem_filter.mpr ⟨mem_univ v, hvnot⟩)⟩
      rcases card_eq_one.mp (H.edge_card e he) with ⟨v, rfl⟩
      exact ⟨v, fun hvU ↦ (mem_filter.mp hvU).2 he, rfl⟩
    have hcard_edges : #H.edges = #(univ \ U) := by
      rw [hEq_edges, card_image_of_injective _ singleton_injective]
    have hdiff : #(univ \ U) = n - #U := by
      rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
    omega

/-- Increasing `k ≤ k'` does not increase `turanSystemNumber k r n`. -/
theorem turanSystemNumber_anti_k {k k' r n : ℕ} (hkk' : k ≤ k') :
    turanSystemNumber k' r n ≤ turanSystemNumber k r n := by
  by_cases hne : (turanSystemHypergraphs k r n).Nonempty
  · rcases turanSystemHypergraphs_nonempty_iff.mp hne with hrk | hnk
    · rcases exists_isTuranSystem_card_edges_eq_turanSystemNumber (Or.inl hrk) with
        ⟨H, hH, hHcard⟩
      rw [← hHcard]
      exact turanSystemNumber_le_card_edges (hH.mono_k hkk')
    · rw [turanSystemNumber_eq_zero_of_lt (lt_of_lt_of_le hnk hkk')]; exact Nat.zero_le _
  · simp only [turanSystemNumber_def, hne, ↓reduceDIte]
    exact turanSystemNumber_le_choose k' r n

/-- **Exact complementation duality**: for all `k, r, n : ℕ`,
`turanSystemNumber k r n + singleTuranNumber (complete r (Fin k)) n = n.choose r`. -/
theorem turanSystemNumber_add_singleTuranNumber_complete (k r n : ℕ) :
    turanSystemNumber k r n + singleTuranNumber (complete r (Fin k)) n = n.choose r := by
  by_cases hrk : r ≤ k ∨ n < k
  · rcases exists_isTuranSystem_card_edges_eq_turanSystemNumber hrk with ⟨H, hH, hHcard⟩
    have hGfree : ¬ (complete r (Fin k)).Embeds H.edgeCompl :=
      (isTuranSystem_iff_not_embeds_compl H k).mp hH
    have hupper :
        n.choose r ≤ turanSystemNumber k r n + singleTuranNumber (complete r (Fin k)) n := by
      have hc := H.card_edges_compl_add_card_edges
      rw [Fintype.card_fin] at hc
      have hle := card_edges_le_singleTuranNumber hGfree
      omega
    have hempty_free : ¬ (complete r (Fin k)).Embeds (empty r (Fin n)) := by
      rw [not_embeds_complete_iff_isTuranSystem_compl, edgeCompl_empty]
      exact isTuranSystem_complete_iff.mpr (by simpa using hrk)
    rcases exists_not_embeds_card_edges_eq_singleTuranNumber hempty_free with ⟨G, hG, hGcard⟩
    have hT : IsTuranSystem G.edgeCompl k :=
      (not_embeds_complete_iff_isTuranSystem_compl G k).mp hG
    have hc := G.card_edges_compl_add_card_edges
    rw [Fintype.card_fin] at hc
    have hle := turanSystemNumber_le_card_edges hT
    omega
  · push Not at hrk
    rcases hrk with ⟨hkr, hkn⟩
    rw [turanSystemNumber_of_lt_of_le hkr hkn]
    suffices hzero : singleTuranNumber (complete r (Fin k)) n = 0 by rw [hzero, add_zero]
    rw [singleTuranNumber_def, turanNumber_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun G hG ↦ ?_)
    rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hG
    exfalso; apply hG
    let f : Fin k → Fin n := Fin.castLE hkn
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨Fin.castLE_injective hkn, ?_⟩⟩
    refine isHom_iff.mpr fun e he ↦ ?_
    have hcard : #e = r := mem_edges_complete.mp he
    have hle : #e ≤ Fintype.card (Fin k) := Finset.card_le_univ e
    rw [Fintype.card_fin] at hle
    omega

/-- `turanSystemNumber k r` is monotone (nondecreasing) in `n`. -/
theorem turanSystemNumber_mono_n (k r : ℕ) : Monotone (turanSystemNumber k r) := by
  intro n m hnm
  induction hnm with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    by_cases hne : (turanSystemHypergraphs k r (m + 1)).Nonempty
    · rcases exists_isTuranSystem_card_edges_eq_turanSystemNumber
        (turanSystemHypergraphs_nonempty_iff.mp hne) with ⟨H, hH, hHcard⟩
      have hres : IsTuranSystem (H.subtypeInduce fun i : Fin (m + 1) ↦ i.val < m) k :=
        hH.subtypeInduce _
      have hcard_sub : Fintype.card {i : Fin (m + 1) // i.val < m} = m := by
        rw [Fintype.card_subtype]
        have heq : (univ.filter fun i : Fin (m + 1) ↦ i.val < m) =
            univ.image Fin.castSucc := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_image]
          refine ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext (Fin.val_castSucc _)⟩, fun ⟨j, hj⟩ ↦ ?_⟩
          rw [← hj, Fin.val_castSucc]; exact j.isLt
        rw [heq, card_image_of_injective _ (Fin.castSucc_injective m), card_univ, Fintype.card_fin]
      have hle := turanSystemNumber_le_card_edges_of_fintype hres
      rw [hcard_sub] at hle
      have hsub_card : #(H.subtypeInduce fun i : Fin (m + 1) ↦ i.val < m).edges ≤ #H.edges := by
        let g : Finset {i : Fin (m + 1) // i.val < m} → Finset (Fin (m + 1)) :=
          Finset.map (Function.Embedding.subtype _)
        have hginj : Function.Injective g :=
          (Finset.mapEmbedding (Function.Embedding.subtype _)).injective
        rw [← card_image_of_injective _ hginj]
        refine card_le_card fun e he ↦ ?_
        rcases mem_image.mp he with ⟨e', he', rfl⟩
        exact mem_induceSubtype_edges_iff.mp he'
      exact hle.trans (hsub_card.trans hHcard.le)
    · simp only [turanSystemNumber_def, hne, ↓reduceDIte]
      exact (turanSystemNumber_le_choose k r m).trans (Nat.choose_le_choose r (Nat.le_succ m))

/-- The **Turán covering density** `t(k, r)`: the supremum over `n ≥ r` of the normalized
covering density `T(n, k, r) / n.choose r`. -/
noncomputable def turanSystemDensity (k r : ℕ) : ℝ :=
  sSup ((fun n : ℕ ↦ (turanSystemNumber k r n : ℝ) / (n.choose r : ℝ)) '' Set.Ici r)

/-- Definitional unfolding of `turanSystemDensity k r`. -/
lemma turanSystemDensity_def (k r : ℕ) :
    turanSystemDensity k r =
      sSup ((fun n : ℕ ↦ (turanSystemNumber k r n : ℝ) / (n.choose r : ℝ)) '' Set.Ici r) := by
  rfl

/-- The Turán covering density `turanSystemDensity k r` is nonnegative. -/
theorem turanSystemDensity_nonneg (k r : ℕ) : 0 ≤ turanSystemDensity k r := by
  rw [turanSystemDensity_def]
  have hbdd : BddAbove
      ((fun n : ℕ ↦ (turanSystemNumber k r n : ℝ) / (n.choose r : ℝ)) '' Set.Ici r) :=
    ⟨1, fun _ ⟨n, _, hn⟩ ↦ hn ▸ div_le_one_of_le₀
      (by exact_mod_cast turanSystemNumber_le_choose k r n) (by positivity)⟩
  exact le_csSup_of_le hbdd (Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)) (by positivity)

/-- The Turán covering density `turanSystemDensity k r` is at most `1`. -/
theorem turanSystemDensity_le_one (k r : ℕ) : turanSystemDensity k r ≤ 1 := by
  rw [turanSystemDensity_def]
  have hne :
      ((fun n : ℕ ↦ (turanSystemNumber k r n : ℝ) / (n.choose r : ℝ)) '' Set.Ici r).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩
  exact csSup_le hne fun _ ⟨n, _, hn⟩ ↦ hn ▸ div_le_one_of_le₀
    (by exact_mod_cast turanSystemNumber_le_choose k r n) (by positivity)

private lemma turanSystemNumber_div_choose_eq_one_sub (k r : ℕ) {n : ℕ} (hrn : r ≤ n) :
    (turanSystemNumber k r n : ℝ) / (n.choose r : ℝ) =
      1 - (singleTuranNumber (complete r (Fin k)) n : ℝ) / (n.choose r : ℝ) := by
  have hc0 : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrn).ne'
  have hsum : (turanSystemNumber k r n : ℝ) +
      (singleTuranNumber (complete r (Fin k)) n : ℝ) = (n.choose r : ℝ) := by
    exact_mod_cast turanSystemNumber_add_singleTuranNumber_complete k r n
  rw [eq_sub_iff_add_eq, ← add_div, hsum, div_self hc0]

/-- **Katona–Nemetz–Simonovits step monotonicity** for Turán covering systems: for `n ≥ r`,
`T(n, k, r) / n.choose r ≤ T(n + 1, k, r) / (n + 1).choose r`. -/
theorem turanSystemNumber_div_choose_le_succ (k r : ℕ) {n : ℕ} (hrn : r ≤ n) :
    (turanSystemNumber k r n : ℝ) / (n.choose r : ℝ) ≤
      (turanSystemNumber k r (n + 1) : ℝ) / ((n + 1).choose r : ℝ) := by
  rw [turanSystemNumber_div_choose_eq_one_sub k r hrn,
    turanSystemNumber_div_choose_eq_one_sub k r (hrn.trans (Nat.le_succ n))]
  have hle := turanNumber_div_choose_succ_le (singletonFamily (complete r (Fin k))) hrn
  rw [← singleTuranNumber_def, ← singleTuranNumber_def] at hle
  linarith

/-- The normalized Turán covering density `n ↦ T(n, k, r) / n.choose r` is monotone
(nondecreasing) on `Set.Ici r`. -/
theorem monotoneOn_turanSystemNumber_div_choose (k r : ℕ) :
    MonotoneOn (fun n : ℕ ↦ (turanSystemNumber k r n : ℝ) / (n.choose r : ℝ)) (Set.Ici r) := by
  intro a ha b _ hab
  induction hab with
  | refl => exact le_rfl
  | @step m ham ih =>
    exact (ih (Set.mem_Ici.mpr (ha.trans ham))).trans
      (turanSystemNumber_div_choose_le_succ k r (ha.trans ham))

/-- **Asymptotic complementation duality**: `turanSystemDensity k r + singleTuranDensity
(complete r (Fin k)) = 1`. -/
theorem turanSystemDensity_add_singleTuranDensity_complete (k r : ℕ) :
    turanSystemDensity k r + singleTuranDensity (complete r (Fin k)) = 1 := by
  rw [eq_comm, ← sub_eq_iff_eq_add, turanSystemDensity_def]
  have hne :
      ((fun n : ℕ ↦ (turanSystemNumber k r n : ℝ) / (n.choose r : ℝ)) '' Set.Ici r).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩
  refine (csSup_eq_of_forall_le_of_forall_lt_exists_gt hne ?_ ?_).symm
  · rintro _ ⟨n, hrn, rfl⟩
    dsimp only
    rw [turanSystemNumber_div_choose_eq_one_sub k r hrn]
    linarith [singleTuranDensity_le_singleTuranNumber_div_choose (complete r (Fin k)) hrn]
  · intro w hw
    have ht : Tendsto (fun n : ℕ ↦ 1 - (singleTuranNumber (complete r (Fin k)) n : ℝ) /
        (n.choose r : ℝ)) atTop (nhds (1 - singleTuranDensity (complete r (Fin k)))) :=
      tendsto_const_nhds.sub (tendsto_singleTuranNumber_div_choose (complete r (Fin k)))
    rcases ((tendsto_order.mp ht).1 w hw).exists_forall_of_atTop with ⟨N, hN⟩
    let M := max N r
    refine ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr (le_max_right N r)), ?_⟩
    rw [turanSystemNumber_div_choose_eq_one_sub k r (le_max_right N r)]
    exact hN M (le_max_left N r)

/-- Explicit complementation identity `turanSystemDensity k r = 1 - singleTuranDensity
(complete r (Fin k))`. -/
theorem turanSystemDensity_eq_one_sub_singleTuranDensity (k r : ℕ) :
    turanSystemDensity k r = 1 - singleTuranDensity (complete r (Fin k)) :=
  eq_sub_of_add_eq (turanSystemDensity_add_singleTuranDensity_complete k r)

/-- For every `n ≥ r`, `T(n, k, r) / n.choose r ≤ turanSystemDensity k r`. -/
theorem turanSystemNumber_div_choose_le_turanSystemDensity {k r n : ℕ} (hrn : r ≤ n) :
    (turanSystemNumber k r n : ℝ) / (n.choose r : ℝ) ≤ turanSystemDensity k r := by
  rw [turanSystemNumber_div_choose_eq_one_sub k r hrn,
    turanSystemDensity_eq_one_sub_singleTuranDensity]
  linarith [singleTuranDensity_le_singleTuranNumber_div_choose (complete r (Fin k)) hrn]

/-- Convergence of `T(n, k, r) / n.choose r` to `turanSystemDensity k r` as `n → ∞`. -/
theorem tendsto_turanSystemNumber_div_choose (k r : ℕ) :
    Tendsto (fun n : ℕ ↦ (turanSystemNumber k r n : ℝ) / (n.choose r : ℝ))
      atTop (nhds (turanSystemDensity k r)) := by
  rw [turanSystemDensity_eq_one_sub_singleTuranDensity]
  refine (tendsto_const_nhds.sub
    (tendsto_singleTuranNumber_div_choose (complete r (Fin k)))).congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  exact (turanSystemNumber_div_choose_eq_one_sub k r hn).symm

/-- Power-normalized convergence: `r! * T(n, k, r) / n ^ r → turanSystemDensity k r` as
`n → ∞`. -/
theorem tendsto_factorial_mul_turanSystemNumber_div_pow (k r : ℕ) :
    Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) * (turanSystemNumber k r n : ℝ) / (n : ℝ) ^ r)
      atTop (nhds (turanSystemDensity k r)) := by
  have hmul :=
    (tendsto_turanSystemNumber_div_choose k r).mul (tendsto_factorial_mul_choose_div_pow r)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  have hc0 : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  field_simp [hc0]

/-- Asymptotic upper bound helper: if `T(n, k, r) ≤ c * n.choose r` eventually as `n → ∞`, then
`turanSystemDensity k r ≤ c`. -/
theorem turanSystemDensity_le_of_eventually_le {k r : ℕ} {c : ℝ}
    (h : ∀ᶠ n in atTop, (turanSystemNumber k r n : ℝ) ≤ c * (n.choose r : ℝ)) :
    turanSystemDensity k r ≤ c := by
  refine le_of_tendsto (tendsto_turanSystemNumber_div_choose k r) ?_
  filter_upwards [eventually_ge_atTop r, h] with n hrn hn
  exact (div_le_iff₀ (by exact_mod_cast Nat.choose_pos hrn)).mpr hn

/-- Power-normalized eventual upper-bound criterion: if `r! * T(n, k, r) / n ^ r ≤ c` for all
sufficiently large `n`, then `turanSystemDensity k r ≤ c`. -/
theorem turanSystemDensity_le_of_eventually_factorial_mul_div_pow_le {k r : ℕ} {c : ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      (r.factorial : ℝ) * (turanSystemNumber k r n : ℝ) / (n : ℝ) ^ r ≤ c) :
    turanSystemDensity k r ≤ c :=
  le_of_tendsto (tendsto_factorial_mul_turanSystemNumber_div_pow k r) h

/-- Increasing `k ≤ k'` does not increase `turanSystemDensity k r`. -/
theorem turanSystemDensity_anti_k {k k' r : ℕ} (hkk' : k ≤ k') :
    turanSystemDensity k' r ≤ turanSystemDensity k r :=
  le_of_tendsto_of_tendsto (tendsto_turanSystemNumber_div_choose k' r)
    (tendsto_turanSystemNumber_div_choose k r) <|
    Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast turanSystemNumber_anti_k hkk') (by positivity)

end TuranSystemNumberAndDensity

/-! ### 3. Non-vacuity and separation witnesses -/

section Witnesses

private def disjointPairMatchingFin4 : UniformHypergraph 2 (Fin 4) :=
  ⟨{{0, 1}, {2, 3}}, fun e he ↦ by
    rcases mem_insert.mp he with rfl | he'
    · decide
    · rw [mem_singleton.mp he']; decide⟩

private lemma edges_disjointPairMatchingFin4 :
    disjointPairMatchingFin4.edges = {{0, 1}, {2, 3}} := by rfl

private def singlePairFin4 : UniformHypergraph 2 (Fin 4) :=
  ⟨{{0, 1}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩

private lemma edges_singlePairFin4 : singlePairFin4.edges = {{0, 1}} := by rfl

-- Positive witness: `disjointPairMatchingFin4` is a Turán `(3, 2)`-system.
example : IsTuranSystem disjointPairMatchingFin4 3 := by
  intro S hS
  by_contra! hmiss
  have h01 : ¬ ({0, 1} : Finset (Fin 4)) ⊆ S := fun hsub ↦
    hmiss {0, 1} (by simp [edges_disjointPairMatchingFin4]) hsub
  have h23 : ¬ ({2, 3} : Finset (Fin 4)) ⊆ S := fun hsub ↦
    hmiss {2, 3} (by simp [edges_disjointPairMatchingFin4]) hsub
  have h01c : #({0, 1} : Finset (Fin 4)) = 2 := by decide
  have h23c : #({2, 3} : Finset (Fin 4)) = 2 := by decide
  have hc01 : #(S ∩ {0, 1}) ≤ 1 := by
    by_contra! hge
    have hEq : S ∩ {0, 1} = {0, 1} :=
      eq_of_subset_of_card_le inter_subset_right (by rw [h01c]; omega)
    exact h01 (hEq ▸ inter_subset_left)
  have hc23 : #(S ∩ {2, 3}) ≤ 1 := by
    by_contra! hge
    have hEq : S ∩ {2, 3} = {2, 3} :=
      eq_of_subset_of_card_le inter_subset_right (by rw [h23c]; omega)
    exact h23 (hEq ▸ inter_subset_left)
  have hunion : S = (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) := by
    ext x; simp only [mem_union, mem_inter, mem_insert, mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    fin_cases x <;> simp_all
  have hle : #S ≤ #(S ∩ {0, 1}) + #(S ∩ {2, 3}) := by
    conv_lhs => rw [hunion]
    exact card_union_le _ _
  omega

-- Negative witness: `singlePairFin4` is not a Turán `(3, 2)`-system.
example : ¬ IsTuranSystem singlePairFin4 3 := by
  intro h
  rcases h {1, 2, 3} (by decide) with ⟨e, he, hesub⟩
  rw [edges_singlePairFin4, mem_singleton] at he
  rw [he] at hesub
  have : (0 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) := hesub (by simp)
  revert this; decide

-- Separation witness on `Fin 4`: `singlePairFin4` is a Turán `(4, 2)`-system but not a
-- Turán `(3, 2)`-system.
example : IsTuranSystem singlePairFin4 4 := by
  intro S hS
  rw [Finset.eq_univ_of_card S (by simpa using hS)]
  exact ⟨{0, 1}, by simp [edges_singlePairFin4], subset_univ _⟩

end Witnesses

end PaperLib.UniformHypergraph
