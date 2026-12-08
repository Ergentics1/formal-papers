module

public import PaperLib.Combinatorics.HypergraphRegularity.CodegreeContainer
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Three-Uniform Hypergraph Containers with Arbitrary Edge Decay

This module derives the Saxton–Thomason (2015, Corollary 3.6) container theorem for `3`-uniform
hypergraphs with arbitrary edge-drop parameter `ε ∈ (0, 1 / 2)` from the degree-free
codegree-functional container step theorem
(`TauCeti.UniformHypergraph.exists_container_family_of_unscaledCodegreeFunctional` in
`PaperLib.Combinatorics.HypergraphRegularity.CodegreeContainer`), under standard Lean axioms:

1. **Logarithmic container bound (`exists_three_uniform_container_family`)**:
   there exists an absolute constant `c > 0` such that for any `3`-uniform hypergraph `H` on a
   finite vertex type `V` and any `ε, τ ∈ (0, 1 / 2)` satisfying
   `(H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) + 1 / (2 * H.avgDegree * τ ^ 2) ≤ ε`, there
   exists a family `𝒞 : Finset (Finset V)` covering all weak independent sets of `H`, with
   `#(H.induce C).edges ≤ ε * #H.edges` for all `C ∈ 𝒞` and
   `Real.log (#𝒞 : ℝ) ≤ c * (Fintype.card V : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ)`.
2. **Exponential and base-`2` corollaries**:
   `exists_three_uniform_container_family_exp` and `exists_three_uniform_container_family_rpow_two`.

## Main declarations

- `PaperLib.UniformHypergraph.exists_three_uniform_container_family`
- `PaperLib.UniformHypergraph.exists_three_uniform_container_family_exp`
- `PaperLib.UniformHypergraph.exists_three_uniform_container_family_rpow_two`
-/

public section

open Finset
open TauCeti
open TauCeti.UniformHypergraph

namespace PaperLib.UniformHypergraph

section SubtypeRestriction

variable {r : ℕ} {V : Type*} [DecidableEq V]

private def subtypeEmb (A : Finset V) : ↥A ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private lemma map_subtypeEmb_subtype (A I : Finset V) (hIA : I ⊆ A) :
    (I.subtype (· ∈ A)).map (subtypeEmb A) = I := by
  ext x
  simp only [mem_map, subtypeEmb, Function.Embedding.coeFn_mk, mem_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hIA hx, hx⟩⟩

private lemma subtype_map_subtypeEmb (A : Finset V) (T : Finset ↥A) :
    (T.map (subtypeEmb A)).subtype (· ∈ A) = T := by
  ext ⟨x, hx⟩
  simp only [mem_subtype, mem_map, subtypeEmb, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨y, hy⟩, hyT, hxy⟩ ↦ by subst hxy; exact hyT, fun hxT ↦ ⟨⟨x, hx⟩, hxT, rfl⟩⟩

private def restrictSub (H : UniformHypergraph r V) (A : Finset V) : UniformHypergraph r ↥A where
  edges := (H.edges.filter (· ⊆ A)).attach.image (fun ⟨e, _⟩ ↦ e.subtype (· ∈ A))
  edge_card e' he' := by
    rcases mem_image.mp he' with ⟨⟨e, he⟩, _, rfl⟩
    have heA : e ⊆ A := (mem_filter.mp he).2
    rw [card_subtype]
    have hfilt : e.filter (· ∈ A) = e := filter_true_of_mem fun x hx ↦ heA hx
    rw [hfilt, H.edge_card e (mem_filter.mp he).1]

private lemma mem_restrictSub_edges_iff (H : UniformHypergraph r V) (A : Finset V)
    (e' : Finset ↥A) :
    e' ∈ (restrictSub H A).edges ↔ e'.map (subtypeEmb A) ∈ H.edges := by
  constructor
  · intro he'
    rcases mem_image.mp he' with ⟨⟨e, he⟩, _, rfl⟩
    rw [map_subtypeEmb_subtype A e (mem_filter.mp he).2]
    exact (mem_filter.mp he).1
  · intro he
    have hsub : e'.map (subtypeEmb A) ⊆ A := fun x hx ↦ by
      rcases mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
      exact hy
    exact mem_image.mpr ⟨⟨e'.map (subtypeEmb A), mem_filter.mpr ⟨he, hsub⟩⟩,
      mem_attach _ _, subtype_map_subtypeEmb A e'⟩

private lemma card_restrictSub_edges (H : UniformHypergraph r V) (A : Finset V) :
    #(restrictSub H A).edges = #(H.induce A).edges := by
  rw [edges_induce]
  refine card_bij (fun e' _ ↦ e'.map (subtypeEmb A))
    (fun e' he' ↦ mem_filter.mpr ⟨(mem_restrictSub_edges_iff H A e').mp he', fun x hx ↦ by
      rcases mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩; exact hy⟩)
    (fun _ _ _ _ hEq ↦ (map_injective (subtypeEmb A)) hEq)
    (fun e he ↦ ⟨e.subtype (· ∈ A),
      (mem_restrictSub_edges_iff H A _).mpr
        (by rw [map_subtypeEmb_subtype A e (mem_filter.mp he).2]; exact (mem_filter.mp he).1),
      map_subtypeEmb_subtype A e (mem_filter.mp he).2⟩)

private lemma card_restrictSub_induce_edges (H : UniformHypergraph r V) (A : Finset V)
    (C' : Finset ↥A) :
    #((restrictSub H A).induce C').edges = #(H.induce (C'.map (subtypeEmb A))).edges := by
  rw [edges_induce, edges_induce]
  refine card_bij (fun e' _ ↦ e'.map (subtypeEmb A))
    (fun e' he' ↦ mem_filter.mpr
      ⟨(mem_restrictSub_edges_iff H A e').mp (mem_filter.mp he').1,
       map_subset_map.mpr (mem_filter.mp he').2⟩)
    (fun _ _ _ _ hEq ↦ (map_injective (subtypeEmb A)) hEq)
    (fun e he ↦ ?_)
  have heC : e ⊆ C'.map (subtypeEmb A) := (mem_filter.mp he).2
  have heA : e ⊆ A := heC.trans fun x hx ↦ by
    rcases mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  refine ⟨e.subtype (· ∈ A), mem_filter.mpr ⟨?_, ?_⟩, map_subtypeEmb_subtype A e heA⟩
  · rw [mem_restrictSub_edges_iff, map_subtypeEmb_subtype A e heA]
    exact (mem_filter.mp he).1
  · intro ⟨x, hxA⟩ hx
    rcases mem_map.mp (heC (mem_subtype.mp hx)) with ⟨⟨y, hyA⟩, hyC', hxy⟩
    have : (⟨x, hxA⟩ : ↥A) = ⟨y, hyA⟩ := Subtype.ext hxy.symm
    rwa [this]

private lemma restrictSub_isWeakIndep (H : UniformHypergraph r V) (A I : Finset V)
    (hI : H.IsWeakIndep I) (hIA : I ⊆ A) :
    (restrictSub H A).IsWeakIndep (I.subtype (· ∈ A)) := by
  rw [isWeakIndep_iff] at hI ⊢
  intro e' he' hsub
  refine hI (e'.map (subtypeEmb A)) ((mem_restrictSub_edges_iff H A e').mp he') ?_
  calc e'.map (subtypeEmb A) ⊆ (I.subtype (· ∈ A)).map (subtypeEmb A) := map_subset_map.mpr hsub
    _ = I := map_subtypeEmb_subtype A I hIA

private lemma restrictSub_codegree_le (H : UniformHypergraph r V) (A : Finset V)
    (T : Finset ↥A) :
    (restrictSub H A).codegree T ≤ H.codegree (T.map (subtypeEmb A)) := by
  rw [codegree_def, codegree_def]
  refine card_le_card_of_injOn (fun e' ↦ e'.map (subtypeEmb A))
    (fun e' he' ↦ mem_filter.mpr
      ⟨(mem_restrictSub_edges_iff H A e').mp (mem_filter.mp he').1,
       map_subset_map.mpr (mem_filter.mp he').2⟩)
    (fun _ _ _ _ hEq ↦ (map_injective (subtypeEmb A)) hEq)

private lemma restrictSub_vertexMaxCodegree_two_le [Fintype V] (H : UniformHypergraph r V)
    (A : Finset V) (v : ↥A) :
    (restrictSub H A).vertexMaxCodegree 2 v ≤ H.maxCodegree 2 := by
  rw [vertexMaxCodegree_def]
  refine Finset.sup_le fun T hT ↦ ?_
  have hcard : #(T.map (subtypeEmb A)) = 2 := by
    rw [card_map]
    exact (mem_powersetCard.mp (mem_filter.mp hT).1).2
  exact (restrictSub_codegree_le H A T).trans (H.codegree_le_maxCodegree hcard)

private lemma restrictSub_vertexMaxCodegree_three_le (H : UniformHypergraph 3 V)
    (A : Finset V) (v : ↥A) :
    (restrictSub H A).vertexMaxCodegree 3 v ≤ 1 := by
  rw [vertexMaxCodegree_def]
  refine Finset.sup_le fun T hT ↦ ?_
  exact codegree_le_one_of_card_eq (restrictSub H A) (mem_powersetCard.mp (mem_filter.mp hT).1).2

private lemma restrictSub_unscaledCodegreeFunctional_le [Fintype V] (H : UniformHypergraph 3 V)
    (A : Finset V) {ε τ M : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hM : 2 ≤ M)
    (hne : H.edges.Nonempty) (hA : ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ)) :
    (restrictSub H A).unscaledCodegreeFunctional (M * τ) ≤
      (3 / (ε * M)) *
        ((H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) + 1 / (2 * H.avgDegree * τ ^ 2)) := by
  have hMpos : 0 < M := by linarith
  have hτ' : 0 < M * τ := mul_pos hMpos hτ
  have hEpos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hEA_eq : (#(restrictSub H A).edges : ℝ) = (#(H.induce A).edges : ℝ) := by
    exact_mod_cast card_restrictSub_edges H A
  have hEA_pos : (0 : ℝ) < (#(restrictSub H A).edges : ℝ) :=
    hEA_eq ▸ (mul_pos hε hEpos).trans hA
  have hcardA : (Fintype.card ↥A : ℝ) ≤ (Fintype.card V : ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast card_le_univ A
  have hsum2 :
      ∑ v : ↥A, ((restrictSub H A).vertexMaxCodegree 2 v : ℝ) ≤
        (Fintype.card V : ℝ) * (H.maxCodegree 2 : ℝ) := by
    calc ∑ v : ↥A, ((restrictSub H A).vertexMaxCodegree 2 v : ℝ)
        ≤ ∑ _v : ↥A, (H.maxCodegree 2 : ℝ) :=
          sum_le_sum fun v _ ↦ Nat.cast_le.mpr (restrictSub_vertexMaxCodegree_two_le H A v)
      _ = (Fintype.card ↥A : ℝ) * (H.maxCodegree 2 : ℝ) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * (H.maxCodegree 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcardA (Nat.cast_nonneg _)
  have hsum3 :
      ∑ v : ↥A, ((restrictSub H A).vertexMaxCodegree 3 v : ℝ) ≤ (Fintype.card V : ℝ) := by
    calc ∑ v : ↥A, ((restrictSub H A).vertexMaxCodegree 3 v : ℝ)
        ≤ ∑ _v : ↥A, (1 : ℝ) :=
          sum_le_sum fun v _ ↦ by
            exact_mod_cast restrictSub_vertexMaxCodegree_three_le H A v
      _ = (Fintype.card ↥A : ℝ) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      _ ≤ (Fintype.card V : ℝ) := hcardA
  have hIcc : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  have hfunc :
      (restrictSub H A).unscaledCodegreeFunctional (M * τ) ≤
        ((Fintype.card V : ℝ) / (ε * (#H.edges : ℝ))) *
          ((H.maxCodegree 2 : ℝ) / (M * τ) + 1 / (M ^ 2 * τ ^ 2)) := by
    rw [unscaledCodegreeFunctional_def, hIcc, sum_pair (by omega)]
    have hinv : 1 / (#(restrictSub H A).edges : ℝ) ≤ 1 / (ε * (#H.edges : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hε hEpos) (hEA_eq ▸ hA.le)
    have hbr :
        (1 / (M * τ) ^ (2 - 1)) * ∑ v : ↥A, ((restrictSub H A).vertexMaxCodegree 2 v : ℝ) +
          (1 / (M * τ) ^ (3 - 1)) * ∑ v : ↥A, ((restrictSub H A).vertexMaxCodegree 3 v : ℝ) ≤
        (Fintype.card V : ℝ) * ((H.maxCodegree 2 : ℝ) / (M * τ) + 1 / (M ^ 2 * τ ^ 2)) := by
      have h1 :
          (1 / (M * τ) ^ (2 - 1)) * ∑ v : ↥A, ((restrictSub H A).vertexMaxCodegree 2 v : ℝ) ≤
            (Fintype.card V : ℝ) * ((H.maxCodegree 2 : ℝ) / (M * τ)) := by
        rw [show 2 - 1 = 1 by rfl, pow_one]
        exact (mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq (by ring)
      have h2 :
          (1 / (M * τ) ^ (3 - 1)) * ∑ v : ↥A, ((restrictSub H A).vertexMaxCodegree 3 v : ℝ) ≤
            (Fintype.card V : ℝ) * (1 / (M ^ 2 * τ ^ 2)) := by
        rw [show 3 - 1 = 2 by rfl, mul_pow]
        exact (mul_le_mul_of_nonneg_left hsum3 (by positivity)).trans_eq (by ring)
      linarith [show (Fintype.card V : ℝ) * ((H.maxCodegree 2 : ℝ) / (M * τ)) +
          (Fintype.card V : ℝ) * (1 / (M ^ 2 * τ ^ 2)) =
        (Fintype.card V : ℝ) * ((H.maxCodegree 2 : ℝ) / (M * τ) + 1 / (M ^ 2 * τ ^ 2)) by ring]
    calc (1 / (#(restrictSub H A).edges : ℝ)) * _
        ≤ (1 / (ε * (#H.edges : ℝ))) *
            ((Fintype.card V : ℝ) * ((H.maxCodegree 2 : ℝ) / (M * τ) + 1 / (M ^ 2 * τ ^ 2))) :=
          mul_le_mul hinv hbr (by positivity) (by positivity)
      _ = ((Fintype.card V : ℝ) / (ε * (#H.edges : ℝ))) *
            ((H.maxCodegree 2 : ℝ) / (M * τ) + 1 / (M ^ 2 * τ ^ 2)) := by ring
  have havg_eq : (Fintype.card V : ℝ) * H.avgDegree = 3 * (#H.edges : ℝ) :=
    H.mul_avgDegree_eq (by omega) hne
  have havg_pos : 0 < H.avgDegree := by
    rw [avgDegree_def]
    rcases hne with ⟨e₀, he₀⟩
    rcases card_pos.mp (by rw [H.edge_card e₀ he₀]; omega : 0 < #e₀) with ⟨v₀, _⟩
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₀⟩)
    positivity
  have hV_div : (Fintype.card V : ℝ) / (#H.edges : ℝ) = 3 / H.avgDegree := by
    field_simp [hEpos.ne', havg_pos.ne']
    linarith [havg_eq]
  have hsec : 1 / (M * H.avgDegree * τ ^ 2) ≤ 1 / (2 * H.avgDegree * τ ^ 2) :=
    one_div_le_one_div_of_le (by positivity)
      (by nlinarith [show 0 < H.avgDegree * τ ^ 2 by positivity])
  calc (restrictSub H A).unscaledCodegreeFunctional (M * τ)
      ≤ ((Fintype.card V : ℝ) / (ε * (#H.edges : ℝ))) *
          ((H.maxCodegree 2 : ℝ) / (M * τ) + 1 / (M ^ 2 * τ ^ 2)) := hfunc
    _ = (3 / (ε * M)) *
          ((H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) + 1 / (M * H.avgDegree * τ ^ 2)) := by
          rw [show (Fintype.card V : ℝ) / (ε * (#H.edges : ℝ)) =
            (1 / ε) * ((Fintype.card V : ℝ) / (#H.edges : ℝ)) by ring, hV_div]
          field_simp [hε.ne', hMpos.ne', havg_pos.ne', hτ.ne']
    _ ≤ (3 / (ε * M)) *
          ((H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) + 1 / (2 * H.avgDegree * τ ^ 2)) := by
          gcongr

end SubtypeRestriction

private noncomputable def iterContainers {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (ε : ℝ)
    (step : ∀ A : Finset V, ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ) → Finset (Finset V)) :
    ℕ → Finset (Finset V)
  | 0 => {Finset.univ}
  | k + 1 =>
    (iterContainers H ε step k).biUnion fun A ↦
      if hA : ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ) then step A hA else {A}

private lemma iterContainers_covers {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (ε : ℝ)
    (step : ∀ A : Finset V, ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ) → Finset (Finset V))
    (hstep_cov : ∀ A hA (I : Finset V), H.IsWeakIndep I → I ⊆ A → ∃ C ∈ step A hA, I ⊆ C) :
    ∀ (k : ℕ) (I : Finset V), H.IsWeakIndep I → ∃ C ∈ iterContainers H ε step k, I ⊆ C
  | 0, I, _ => ⟨Finset.univ, mem_singleton_self _, subset_univ I⟩
  | k + 1, I, hI => by
    obtain ⟨A, hA_mem, hIA⟩ := iterContainers_covers H ε step hstep_cov k I hI
    dsimp only [iterContainers]
    by_cases hA : ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ)
    · obtain ⟨C, hC_mem, hIC⟩ := hstep_cov A hA I hI hIA
      exact ⟨C, mem_biUnion.mpr ⟨A, hA_mem, by simp [hA, hC_mem]⟩, hIC⟩
    · exact ⟨A, mem_biUnion.mpr ⟨A, hA_mem, by simp [hA]⟩, hIA⟩

private lemma iterContainers_edges_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (step : ∀ A : Finset V, ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ) → Finset (Finset V))
    (hstep_drop : ∀ A hA C, C ∈ step A hA →
      (#(H.induce C).edges : ℝ) ≤ (1 - δ) * (#(H.induce A).edges : ℝ)) :
    ∀ (k : ℕ) (C : Finset V), C ∈ iterContainers H ε step k →
      (#(H.induce C).edges : ℝ) ≤ max (ε * (#H.edges : ℝ)) ((1 - δ) ^ k * (#H.edges : ℝ))
  | 0, C, hC => by
    rw [iterContainers, mem_singleton] at hC
    subst hC
    rw [induce_univ, pow_zero, one_mul]
    exact le_max_right _ _
  | k + 1, C, hC => by
    rw [iterContainers, mem_biUnion] at hC
    rcases hC with ⟨A, hA_mem, hCA⟩
    have hIH := iterContainers_edges_le H hε hδ0 hδ1 step hstep_drop k A hA_mem
    have hE_nn : (0 : ℝ) ≤ ε * (#H.edges : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
    by_cases hA : ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ)
    · simp only [hA, ↓reduceDIte] at hCA
      have hdrop := hstep_drop A hA C hCA
      rcases le_max_iff.mp hIH with h1 | h2
      · exact le_max_of_le_left
          (hdrop.trans (by nlinarith [show 0 ≤ (#(H.induce A).edges : ℝ) from Nat.cast_nonneg _]))
      · exact le_max_of_le_right
          (hdrop.trans ((mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hδ1)).trans_eq
            (by rw [pow_succ', mul_assoc])))
    · simp only [hA, ↓reduceDIte, mem_singleton] at hCA
      subst hCA
      exact le_max_of_le_left (not_lt.mp hA)

private lemma iterContainers_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (ε : ℝ)
    (step : ∀ A : Finset V, ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ) → Finset (Finset V))
    {B : ℝ} (hB : 1 ≤ B) (hstep_card : ∀ A hA, (#(step A hA) : ℝ) ≤ B) :
    ∀ k : ℕ, (#(iterContainers H ε step k) : ℝ) ≤ B ^ k
  | 0 => by simp [iterContainers]
  | k + 1 => by
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have hstep_all : ∀ A ∈ iterContainers H ε step k,
        (#(if hA : ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ) then step A hA else {A}) : ℝ) ≤
          B := fun A _ ↦ by
      split_ifs with hA
      · exact hstep_card A hA
      · simp [hB]
    have hbi :
        (#(iterContainers H ε step (k + 1)) : ℝ) ≤
          (#(iterContainers H ε step k) : ℝ) * B := by
      dsimp only [iterContainers]
      calc (#((iterContainers H ε step k).biUnion _) : ℝ)
          ≤ ∑ A ∈ iterContainers H ε step k,
              (#(if hA : ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ) then step A hA else {A}) :
                ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _A ∈ iterContainers H ε step k, B := sum_le_sum hstep_all
        _ = (#(iterContainers H ε step k) : ℝ) * B := by
            rw [sum_const, nsmul_eq_mul]
    exact hbi.trans ((mul_le_mul_of_nonneg_right (iterContainers_card_le H ε step hB hstep_card k)
      hB0).trans_eq (pow_succ B k).symm)

section ThreeUniformContainerTheorem

/-- **Saxton–Thomason Container Theorem for `3`-Uniform Hypergraphs**:
there exists an absolute constant `c > 0` such that for any finite vertex type `V`, any
`3`-uniform hypergraph `H` on `V`, and any `ε, τ ∈ (0, 1 / 2)` satisfying
`(H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) + 1 / (2 * H.avgDegree * τ ^ 2) ≤ ε`, there
exists a family `𝒞 : Finset (Finset V)` covering all weak independent sets of `H`, with
`#(H.induce C).edges ≤ ε * #H.edges` for all `C ∈ 𝒞` and
`Real.log (#𝒞 : ℝ) ≤ c * (Fintype.card V : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ)`. -/
theorem exists_three_uniform_container_family.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph 3 V) {ε τ : ℝ},
        0 < ε → ε < 1 / 2 → 0 < τ → τ < 1 / 2 →
        (H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) +
          1 / (2 * H.avgDegree * τ ^ 2) ≤ ε →
        ∃ 𝒞 : Finset (Finset V),
          (∀ A : Finset V, H.IsWeakIndep A → ∃ C ∈ 𝒞, A ⊆ C) ∧
          (∀ C ∈ 𝒞, (#(H.induce C).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧
          Real.log (#𝒞 : ℝ) ≤
            c * (Fintype.card V : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ) := by
  classical
  obtain ⟨δ₀, hδ₀, hstep⟩ := exists_container_family_of_unscaledCodegreeFunctional.{u} (r := 3)
    (by omega)
  let δ : ℝ := min (δ₀ / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  let M : ℝ := max 2 (3 / δ)
  have hM_ge_two : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hM_inv : 3 / M ≤ δ := by
    have h1 : 3 / δ ≤ M := le_max_right _ _
    have h2 : 3 ≤ M * δ := (div_le_iff₀ hδ_pos).mp h1
    exact (div_le_iff₀ hM_pos).mpr (by linarith)
  refine ⟨max (4 * M) (2 * M / δ ^ 2), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro V _ _ H ε τ hε0 hεhalf hτ0 hτhalf hcond
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 2)]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog_eps_gt : Real.log 2 < Real.log (1 / ε) :=
    Real.log_lt_log (by positivity) ((lt_div_iff₀ hε0).mpr (by linarith))
  have hlog_tau_gt : Real.log 2 < Real.log (1 / τ) :=
    Real.log_lt_log (by positivity) ((lt_div_iff₀ hτ0).mpr (by linarith))
  have hlog_eps_pos : 0 < Real.log (1 / ε) := hlog2_pos.trans hlog_eps_gt
  have hlog_tau_pos : 0 < Real.log (1 / τ) := hlog2_pos.trans hlog_tau_gt
  by_cases hemp : H.edges = ∅
  · refine ⟨{Finset.univ}, fun A _ ↦ ⟨Finset.univ, mem_singleton_self _, subset_univ A⟩,
      fun C _ ↦ ?_, ?_⟩
    · have hind_emp : (H.induce C).edges = ∅ := by
        rw [edges_induce, hemp, filter_empty]
      simp [hemp, hind_emp]
    · simp only [card_singleton, Nat.cast_one, Real.log_one]
      have hc0 : 0 ≤ max (4 * M) (2 * M / δ ^ 2) :=
        le_trans (by positivity) (le_max_left _ _)
      positivity
  · have hne : H.edges.Nonempty := nonempty_iff_ne_empty.mpr hemp
    by_cases hMτ : 1 / 2 ≤ M * τ
    · let 𝒞 : Finset (Finset V) :=
        (univ : Finset V).powerset.filter fun C ↦ (#(H.induce C).edges : ℝ) ≤ ε * (#H.edges : ℝ)
      refine ⟨𝒞, fun A hA ↦ ⟨A, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ A), ?_⟩,
        Subset.rfl⟩, fun C hC ↦ (mem_filter.mp hC).2, ?_⟩
      · have hind_emp : (H.induce A).edges = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro e he
          rcases mem_induce_edges_iff.mp he with ⟨heH, heA⟩
          exact (isWeakIndep_iff.mp hA) e heH heA
        rw [hind_emp, card_empty, Nat.cast_zero]
        exact mul_nonneg hε0.le (Nat.cast_nonneg _)
      · have hcard_le : (#𝒞 : ℝ) ≤ (2 : ℝ) ^ Fintype.card V := by
          have hsub : #𝒞 ≤ #(univ : Finset V).powerset := card_filter_le _ _
          rw [card_powerset, card_univ] at hsub
          exact_mod_cast hsub
        have h𝒞_pos : (0 : ℝ) < (#𝒞 : ℝ) :=
          Nat.cast_pos.mpr (card_pos.mpr ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by
            have hind_emp : (H.induce (∅ : Finset V)).edges = ∅ := by
              rw [eq_empty_iff_forall_notMem]
              intro e he
              have hsub := (mem_induce_edges_iff.mp he).2
              have he3 := H.edge_card e (mem_induce_edges_iff.mp he).1
              have := card_le_card hsub
              rw [he3, card_empty] at this
              omega
            simp [hind_emp, mul_nonneg hε0.le (Nat.cast_nonneg _)]⟩⟩)
        have hlog_le : Real.log (#𝒞 : ℝ) ≤ (Fintype.card V : ℝ) * Real.log 2 := by
          calc Real.log (#𝒞 : ℝ) ≤ Real.log ((2 : ℝ) ^ Fintype.card V) :=
                Real.log_le_log h𝒞_pos hcard_le
            _ = (Fintype.card V : ℝ) * Real.log 2 := Real.log_pow 2 (Fintype.card V)
        have h1 : 1 ≤ 2 * M * τ := by linarith
        have h2 : Real.log 2 ≤ 2 * Real.log (1 / ε) * Real.log (1 / τ) := by
          calc Real.log 2 ≤ 1 * Real.log 2 := by linarith
            _ ≤ (2 * Real.log (1 / ε)) * Real.log (1 / τ) :=
                mul_le_mul (by linarith) hlog_tau_gt.le hlog2_pos.le (by positivity)
            _ = 2 * Real.log (1 / ε) * Real.log (1 / τ) := by ring
        have h3 : (Fintype.card V : ℝ) * Real.log 2 ≤
            (4 * M) * (Fintype.card V : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ) := by
          calc (Fintype.card V : ℝ) * Real.log 2
              ≤ (Fintype.card V : ℝ) * (2 * M * τ) *
                  (2 * Real.log (1 / ε) * Real.log (1 / τ)) := by
                have hV0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
                calc (Fintype.card V : ℝ) * Real.log 2
                    ≤ ((Fintype.card V : ℝ) * (2 * M * τ)) * Real.log 2 :=
                      mul_le_mul_of_nonneg_right
                        (le_mul_of_one_le_right hV0 h1) hlog2_pos.le
                  _ ≤ ((Fintype.card V : ℝ) * (2 * M * τ)) *
                        (2 * Real.log (1 / ε) * Real.log (1 / τ)) :=
                      mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (4 * M) * (Fintype.card V : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ) := by
                ring
        exact hlog_le.trans (h3.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hτ0.le)
            hlog_eps_pos.le)
          hlog_tau_pos.le))
    · push Not at hMτ
      set τ' : ℝ := M * τ
      have hτ'_pos : 0 < τ' := mul_pos hM_pos hτ0
      have hτ'_half : τ' < 1 / 2 := hMτ
      have hex_step : ∀ A : Finset V, ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ) →
          ∃ 𝒞_A : Finset (Finset V),
            (#𝒞_A : ℝ) ≤ Real.exp (τ' * Real.log (1 / τ') * (Fintype.card V : ℝ) / δ) ∧
            (∀ I : Finset V, H.IsWeakIndep I → I ⊆ A → ∃ C ∈ 𝒞_A, I ⊆ C) ∧
            (∀ C ∈ 𝒞_A, (#(H.induce C).edges : ℝ) ≤ (1 - δ) * (#(H.induce A).edges : ℝ)) := by
        intro A hA
        have hEpos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
        have hEA_pos : (0 : ℝ) < (#(restrictSub H A).edges : ℝ) := by
          rw [show (#(restrictSub H A).edges : ℝ) = (#(H.induce A).edges : ℝ) by
            exact_mod_cast card_restrictSub_edges H A]
          exact (mul_pos hε0 hEpos).trans hA
        have hne_A : (restrictSub H A).edges.Nonempty :=
          card_pos.mp (by exact_mod_cast hEA_pos)
        have hfunc_le : (restrictSub H A).unscaledCodegreeFunctional τ' ≤ δ := by
          calc (restrictSub H A).unscaledCodegreeFunctional τ'
              ≤ (3 / (ε * M)) *
                  ((H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) +
                    1 / (2 * H.avgDegree * τ ^ 2)) :=
                restrictSub_unscaledCodegreeFunctional_le H A hε0 hτ0 hM_ge_two hne hA
            _ ≤ (3 / (ε * M)) * ε :=
                mul_le_mul_of_nonneg_left hcond (by positivity)
            _ = 3 / M := by field_simp [hε0.ne', hM_pos.ne']
            _ ≤ δ := hM_inv
        obtain ⟨𝒞', hcard', hcov', hdrop'⟩ :=
          hstep hδ_pos hδ_lt (restrictSub H A) hne_A hτ'_pos hτ'_half hfunc_le
        refine ⟨𝒞'.image (fun C' ↦ C'.map (subtypeEmb A)), ?_, ?_, ?_⟩
        · have hlog_τ'_pos : 0 < Real.log (1 / τ') :=
            Real.log_pos ((one_lt_div hτ'_pos).mpr (by linarith))
          have hcardA : (Fintype.card ↥A : ℝ) ≤ (Fintype.card V : ℝ) := by
            rw [Fintype.card_coe]; exact_mod_cast card_le_univ A
          have hexp_le :
              Real.exp (τ' * Real.log (1 / τ') * (Fintype.card ↥A : ℝ) / δ) ≤
                Real.exp (τ' * Real.log (1 / τ') * (Fintype.card V : ℝ) / δ) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcardA (by positivity)) hδ_pos.le)
          exact ((Nat.cast_le.mpr card_image_le).trans hcard').trans hexp_le
        · intro I hI hIA
          obtain ⟨C', hC'𝒞, hIC'⟩ := hcov' (I.subtype (· ∈ A))
            (restrictSub_isWeakIndep H A I hI hIA)
          refine ⟨C'.map (subtypeEmb A), mem_image_of_mem _ hC'𝒞, ?_⟩
          rw [← map_subtypeEmb_subtype A I hIA]
          exact map_subset_map.mpr hIC'
        · intro C hC
          rcases mem_image.mp hC with ⟨C', hC'𝒞, rfl⟩
          have hd := hdrop' C' hC'𝒞
          have heq1 : (#(H.induce (C'.map (subtypeEmb A))).edges : ℝ) =
              (#((restrictSub H A).induce C').edges : ℝ) := by
            exact_mod_cast (card_restrictSub_induce_edges H A C').symm
          have heq2 : (#(restrictSub H A).edges : ℝ) = (#(H.induce A).edges : ℝ) := by
            exact_mod_cast card_restrictSub_edges H A
          rw [heq1]
          rw [heq2] at hd
          exact hd
      let step : ∀ A : Finset V, ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ) →
          Finset (Finset V) := fun A hA ↦ (hex_step A hA).choose
      let m : ℕ := ⌈Real.log (1 / ε) / δ⌉₊
      let 𝒞 : Finset (Finset V) := iterContainers H ε step m
      have hB_ge : 1 ≤ Real.exp (τ' * Real.log (1 / τ') * (Fintype.card V : ℝ) / δ) := by
        have hlog_τ'_pos : 0 < Real.log (1 / τ') :=
          Real.log_pos ((one_lt_div hτ'_pos).mpr (by linarith))
        exact Real.one_le_exp (by positivity)
      refine ⟨𝒞, iterContainers_covers H ε step (fun A hA ↦ (hex_step A hA).choose_spec.2.1) m,
        fun C hC ↦ ?_, ?_⟩
      · have hC_le := iterContainers_edges_le H hε0.le hδ_pos.le (by linarith) step
          (fun A hA ↦ (hex_step A hA).choose_spec.2.2) m C hC
        have hpow_le : (1 - δ) ^ m ≤ ε := by
          have h1 : 1 - δ ≤ Real.exp (-δ) := by
            linarith [Real.add_one_le_exp (-δ)]
          have h2 : (1 - δ) ^ m ≤ Real.exp (-(m : ℝ) * δ) := by
            calc (1 - δ) ^ m ≤ (Real.exp (-δ)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
              _ = Real.exp (-(m : ℝ) * δ) := by rw [← Real.exp_nat_mul]; ring_nf
          have hm_ge : Real.log (1 / ε) ≤ (m : ℝ) * δ :=
            (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)
          have h3 : -(m : ℝ) * δ ≤ Real.log ε := by
            have hlog_inv : Real.log (1 / ε) = -Real.log ε := by
              rw [one_div, Real.log_inv]
            linarith
          exact h2.trans ((Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log hε0))
        have hmul_le : (1 - δ) ^ m * (#H.edges : ℝ) ≤ ε * (#H.edges : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
        exact hC_le.trans (max_le le_rfl hmul_le)
      · have h𝒞_pos : (0 : ℝ) < (#𝒞 : ℝ) := by
          obtain ⟨C₀, hC₀, _⟩ := iterContainers_covers H ε step
            (fun A hA ↦ (hex_step A hA).choose_spec.2.1) m ∅ (by
              rw [isWeakIndep_iff]; intro e he hsub
              have := card_le_card hsub
              rw [H.edge_card e he, card_empty] at this
              omega)
          exact Nat.cast_pos.mpr (card_pos.mpr ⟨C₀, hC₀⟩)
        have hcard_m := iterContainers_card_le H ε step hB_ge
          (fun A hA ↦ (hex_step A hA).choose_spec.1) m
        have hlog_m :
            Real.log (#𝒞 : ℝ) ≤
              (m : ℝ) * (τ' * Real.log (1 / τ') * (Fintype.card V : ℝ) / δ) := by
          calc Real.log (#𝒞 : ℝ)
              ≤ Real.log ((Real.exp (τ' * Real.log (1 / τ') * (Fintype.card V : ℝ) / δ)) ^ m) :=
                Real.log_le_log h𝒞_pos hcard_m
            _ = (m : ℝ) * (τ' * Real.log (1 / τ') * (Fintype.card V : ℝ) / δ) := by
                rw [← Real.exp_nat_mul, Real.log_exp]
        have hm_le : (m : ℝ) ≤ 2 * (Real.log (1 / ε) / δ) := by
          have hdiv_ge : 1 ≤ Real.log (1 / ε) / δ :=
            (one_le_div hδ_pos).mpr (by linarith)
          have hceil_lt : (m : ℝ) < Real.log (1 / ε) / δ + 1 :=
            Nat.ceil_lt_add_one (by linarith)
          linarith
        have hlog_τ'_le : Real.log (1 / τ') ≤ Real.log (1 / τ) := by
          refine Real.log_le_log (by positivity) ?_
          dsimp only [τ']
          have hinv_eq : 1 / (M * τ) = (1 / τ) / M := by ring
          rw [hinv_eq]
          exact div_le_self (by positivity) (by linarith)
        have hlog_τ'_pos : 0 < Real.log (1 / τ') :=
          Real.log_pos ((one_lt_div hτ'_pos).mpr (by linarith))
        have hbound :
            (m : ℝ) * (τ' * Real.log (1 / τ') * (Fintype.card V : ℝ) / δ) ≤
              (2 * M / δ ^ 2) * (Fintype.card V : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ) := by
          have hV0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
          have hstep1 :
              (m : ℝ) * (τ' * Real.log (1 / τ') * (Fintype.card V : ℝ) / δ) ≤
                (2 * (Real.log (1 / ε) / δ)) *
                  ((M * τ) * Real.log (1 / τ) * (Fintype.card V : ℝ) / δ) := by
            refine mul_le_mul hm_le ?_ (by positivity) (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_τ'_le (by positivity)) hV0) hδ_pos.le
          exact hstep1.trans_eq (by ring)
        exact hlog_m.trans (hbound.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) hτ0.le)
            hlog_eps_pos.le)
          hlog_tau_pos.le))

/-- Exponential form of `exists_three_uniform_container_family`. -/
theorem exists_three_uniform_container_family_exp.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph 3 V) {ε τ : ℝ},
        0 < ε → ε < 1 / 2 → 0 < τ → τ < 1 / 2 →
        (H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) +
          1 / (2 * H.avgDegree * τ ^ 2) ≤ ε →
        ∃ 𝒞 : Finset (Finset V),
          (∀ A : Finset V, H.IsWeakIndep A → ∃ C ∈ 𝒞, A ⊆ C) ∧
          (∀ C ∈ 𝒞, (#(H.induce C).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧
          (#𝒞 : ℝ) ≤
            Real.exp (c * (Fintype.card V : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ)) := by
  obtain ⟨c, hc, hmain⟩ := exists_three_uniform_container_family.{u}
  refine ⟨c, hc, fun {V} _ _ H {ε} {τ} hε0 hεhalf hτ0 hτhalf hcond ↦ ?_⟩
  obtain ⟨𝒞, hcov, hdrop, hlog⟩ := hmain H hε0 hεhalf hτ0 hτhalf hcond
  refine ⟨𝒞, hcov, hdrop, ?_⟩
  by_cases hemp : 𝒞 = ∅
  · subst hemp
    rw [card_empty, Nat.cast_zero]
    exact Real.exp_nonneg _
  · have hpos : (0 : ℝ) < (#𝒞 : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hemp))
    exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hlog)

/-- Base-`2` exponential form of `exists_three_uniform_container_family`. -/
theorem exists_three_uniform_container_family_rpow_two.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph 3 V) {ε τ : ℝ},
        0 < ε → ε < 1 / 2 → 0 < τ → τ < 1 / 2 →
        (H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) +
          1 / (2 * H.avgDegree * τ ^ 2) ≤ ε →
        ∃ 𝒞 : Finset (Finset V),
          (∀ A : Finset V, H.IsWeakIndep A → ∃ C ∈ 𝒞, A ⊆ C) ∧
          (∀ C ∈ 𝒞, (#(H.induce C).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧
          (#𝒞 : ℝ) ≤
            (2 : ℝ) ^ (c * (Fintype.card V : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ)) := by
  obtain ⟨c₁, hc₁, hexp⟩ := exists_three_uniform_container_family_exp.{u}
  have hlog2_pos : 0 < Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 2)]
  refine ⟨c₁ / Real.log 2, div_pos hc₁ hlog2_pos,
    fun {V} _ _ H {ε} {τ} hε0 hεhalf hτ0 hτhalf hcond ↦ ?_⟩
  obtain ⟨𝒞, hcov, hdrop, hcard⟩ := hexp H hε0 hεhalf hτ0 hτhalf hcond
  refine ⟨𝒞, hcov, hdrop, hcard.trans_eq ?_⟩
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1
  field_simp [hlog2_pos.ne']

end ThreeUniformContainerTheorem

section Witnesses

-- Base-case witness on `empty 3 (Fin 4)`: `{Finset.univ}` satisfies all container conditions.
example {ε τ : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (hτ0 : 0 < τ) (hτhalf : τ < 1 / 2) :
    ∃ 𝒞 : Finset (Finset (Fin 4)),
      (∀ A : Finset (Fin 4), (empty 3 (Fin 4)).IsWeakIndep A → ∃ C ∈ 𝒞, A ⊆ C) ∧
      (∀ C ∈ 𝒞, (#((empty 3 (Fin 4)).induce C).edges : ℝ) ≤ ε * (#(empty 3 (Fin 4)).edges : ℝ)) ∧
      Real.log (#𝒞 : ℝ) ≤
        1 * (Fintype.card (Fin 4) : ℝ) * τ * Real.log (1 / ε) * Real.log (1 / τ) := by
  refine ⟨{Finset.univ}, fun A _ ↦ ⟨Finset.univ, mem_singleton_self _, subset_univ A⟩,
    fun C _ ↦ ?_, ?_⟩
  · have hind : ((empty 3 (Fin 4)).induce C).edges = ∅ := by
      rw [edges_induce]; simp
    simp [hind]
  · simp only [card_singleton, Nat.cast_one, Real.log_one]
    have hlog_eps : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
    have hlog_tau : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr (by linarith))
    positivity

private lemma complete_three_witness_aux (n : ℕ) (hn : 40 ≤ n) :
    let H := complete 3 (Fin n)
    H.edges.Nonempty ∧
      (H.maxCodegree 2 : ℝ) / (H.avgDegree * (1 / 4)) +
        1 / (2 * H.avgDegree * (1 / 4) ^ 2) ≤ 1 / 4 := by
  dsimp only
  set H := complete 3 (Fin n)
  have hn_ge : 3 ≤ n := by omega
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hedges : #H.edges = n.choose 3 := by rw [card_edges_complete, hcard]
  have hne : H.edges.Nonempty := card_pos.mp (by rw [hedges]; exact Nat.choose_pos hn_ge)
  have hmax2 : (H.maxCodegree 2 : ℝ) ≤ (n : ℝ) - 2 := by
    have hnat : H.maxCodegree 2 ≤ n - 2 := by
      rw [maxCodegree_def]
      refine Finset.sup_le fun T hT ↦ ?_
      rw [codegree_complete (by omega) (mem_powersetCard.mp hT).2, hcard,
        show 3 - 2 = 1 by rfl, Nat.choose_one_right]
    have hcast : ((H.maxCodegree 2 : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rwa [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_two] at hcast
  have havg : H.avgDegree = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
    have hmul : (n : ℝ) * H.avgDegree = 3 * (#H.edges : ℝ) := by
      simpa [hcard] using H.mul_avgDegree_eq (by omega) hne
    have hchoose_nat : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have h1 : (m + 3).choose 3 * Nat.factorial 3 * Nat.factorial m = Nat.factorial (m + 3) := by
        simpa using Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ m + 3)
      have h2 : Nat.factorial (m + 3) = (m + 3) * (m + 2) * (m + 1) * Nat.factorial m := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have h3 : Nat.factorial 3 = 6 := rfl
      rw [h3, h2] at h1
      have h4 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) h1
      simpa using h4
    have hchoose : (#H.edges : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have hc : ((n.choose 3 * 6 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) :=
        congrArg Nat.cast hchoose_nat
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hc
      rwa [hedges]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (n : ℝ) * (2 * H.avgDegree) = (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      linarith [hmul, hchoose]
    have h3 : 2 * H.avgDegree = ((n : ℝ) - 1) * ((n : ℝ) - 2) := mul_left_cancel₀ hn_ne h2
    linarith
  have hn_real : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 :
      (H.maxCodegree 2 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (1 / 4)) ≤
        ((n : ℝ) - 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (1 / 4)) :=
    div_le_div_of_nonneg_right hmax2 (by nlinarith)
  have h2 :
      ((n : ℝ) - 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (1 / 4)) =
        8 / ((n : ℝ) - 1) := by
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hn1, hn2]
    ring
  have h3 :
      1 / (2 * (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) * (1 / 4) ^ 2) =
        16 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hn1, hn2]
    ring
  have h4 : 8 / ((n : ℝ) - 1) ≤ 8 / (39 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h5 :
      16 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤ 16 / (39 * 38 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  refine ⟨hne, ?_⟩
  rw [havg]
  linarith [h1, h2, h3, h4, h5,
    show (8 : ℝ) / 39 + 16 / (39 * 38) ≤ 1 / 4 by norm_num]

-- Joint hypothesis-satisfiability witness on `complete 3 (Fin 40)` at `ε = 1 / 4` and `τ = 1 / 4`.
example :
    let H := complete 3 (Fin 40)
    H.edges.Nonempty ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      (H.maxCodegree 2 : ℝ) / (H.avgDegree * (1 / 4)) +
        1 / (2 * H.avgDegree * (1 / 4) ^ 2) ≤ 1 / 4 := by
  obtain ⟨hne, hcond⟩ := complete_three_witness_aux 40 le_rfl
  exact ⟨hne, by norm_num, by norm_num, by norm_num, by norm_num, hcond⟩

end Witnesses

end PaperLib.UniformHypergraph
