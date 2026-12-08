module

public import PaperLib.Combinatorics.Additive.SidonHypergraph

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Sidon Container Theorem

This module proves the hypergraph container theorem for additive Sidon sets (`B_2`-sets) inside
`{1, ..., n}` under standard Lean axioms, by iterating the `4`-uniform codegree-functional
container step (`TauCeti.UniformHypergraph.exists_container_family_four_uniform`) on the Sidon
quadruple hypergraph (`Nat.sidonQuadHypergraph`) and its subtype restrictions
(`Nat.sidonQuadSubHypergraph`).

## Main declarations

- `Nat.exists_sidon_container_family`: iterative hypergraph container family on `Fin n` covering all
  weakly independent subsets of `Nat.sidonQuadHypergraph n` with containers of size at most `S`.
- `Nat.exists_sidon_Icc_container_family`: shifted container family on `Finset.Icc 1 n` covering
  every additive Sidon subset `I ⊆ Finset.Icc 1 n` with containers of size at most `S`.
- `Nat.sidon_Icc_four_container_witness`: concrete container family on `Finset.Icc 1 4` of size `4`
  whose members all have cardinality at most `3` and cover every additive Sidon subset of
  `Finset.Icc 1 4`.
-/

public section

open Finset

namespace Nat

private lemma card_sidonQuadHypergraph_edges_le_pow (n : ℕ) :
    (#(sidonQuadHypergraph n).edges : ℝ) ≤ (n : ℝ) ^ 4 := by
  have hsub : (sidonQuadHypergraph n).edges ⊆
      (Finset.univ : Finset (Fin n)).powersetCard 4 := by
    rw [sidonQuadHypergraph_def]
    exact Finset.filter_subset _ _
  have hcard : #(sidonQuadHypergraph n).edges ≤ n.choose 4 := by
    refine (Finset.card_le_card hsub).trans_eq ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose : n.choose 4 ≤ n ^ 4 := by
    have hfac : n.choose 4 ≤ Nat.factorial 4 * n.choose 4 :=
      Nat.le_mul_of_pos_left (n.choose 4) (by decide)
    rw [← Nat.descFactorial_eq_factorial_mul_choose] at hfac
    exact hfac.trans (Nat.descFactorial_le_pow n 4)
  exact_mod_cast hcard.trans hchoose

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma sixteen_le_of_four_sqrt_le_card {n : ℕ} (hn : 1 ≤ n) {C : Finset (Fin n)}
    (hC : 4 * Real.sqrt n ≤ (#C : ℝ)) : 16 ≤ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hCn : (#C : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (C.card_le_univ.trans_eq (Fintype.card_fin n))
  have h4n : 4 * Real.sqrt n ≤ (n : ℝ) := hC.trans hCn
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt n) h4n 2
  rw [mul_pow, Real.sq_sqrt hn_pos.le] at hsq
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by nlinarith
  exact_mod_cast h16

private lemma one_le_card_edges_sidonQuadSubHypergraph {n : ℕ} (hn : 1 ≤ n)
    {C : Finset (Fin n)} (hC : 4 * Real.sqrt n ≤ (#C : ℝ)) :
    (1 : ℝ) ≤ (#(sidonQuadSubHypergraph n C).edges : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h16n : (16 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (sixteen_le_of_four_sqrt_le_card hn hC)
  have hsq : 16 * (n : ℝ) ≤ (#C : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt n) hC 2
    rw [mul_pow, Real.sq_sqrt hn_pos.le] at h1
    linarith
  have hfour : (16 * (n : ℝ)) ^ 2 ≤ (#C : ℝ) ^ 4 := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ)) hsq 2
    nlinarith
  have hge := card_edges_sidonQuadSubHypergraph_ge hn hC
  have h1 : (1 : ℝ) ≤ (#C : ℝ) ^ 4 / (1024 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact h1.trans hge

private lemma card_edges_induce_map_subtype {n : ℕ} {C : Finset (Fin n)} (C' : Finset ↥C) :
    #((sidonQuadHypergraph n).induce (C'.map ⟨Subtype.val, Subtype.val_injective⟩)).edges =
      #((sidonQuadSubHypergraph n C).induce C').edges := by
  symm
  refine Finset.card_bij (fun e' _ ↦ e'.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_
  · intro e' he'
    rcases TauCeti.UniformHypergraph.mem_induce_edges_iff.mp he' with ⟨he'H, he'C'⟩
    rcases mem_sidonQuadSubHypergraph_edges_iff.mp he'H with ⟨_, hmem⟩
    exact TauCeti.UniformHypergraph.mem_induce_edges_iff.mpr
      ⟨hmem, Finset.map_subset_map.mpr he'C'⟩
  · intro e₁ _ e₂ _ hEq
    exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hEq
  · intro e he
    rcases TauCeti.UniformHypergraph.mem_induce_edges_iff.mp he with ⟨heH, heD⟩
    have heC : e ⊆ C := fun x hx ↦ by
      rcases Finset.mem_map.mp (heD hx) with ⟨y, _, rfl⟩
      exact y.2
    have hmap : (e.subtype (· ∈ C)).map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
      ext x
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, heC hx⟩, hx, rfl⟩⟩
    have hcard : #(e.subtype (· ∈ C)) = 4 := by
      have h1 : #(e.subtype (· ∈ C)) =
          #((e.subtype (· ∈ C)).map ⟨Subtype.val, Subtype.val_injective⟩) :=
        (Finset.card_map _).symm
      rw [hmap] at h1
      exact h1.trans ((sidonQuadHypergraph n).edge_card e heH)
    have hsubC' : e.subtype (· ∈ C) ⊆ C' := fun y hy ↦ by
      have hy_e : (y : Fin n) ∈ e := Finset.mem_subtype.mp hy
      rcases Finset.mem_map.mp (heD hy_e) with ⟨z, hzC', hzy⟩
      exact Subtype.ext hzy.symm ▸ hzC'
    refine ⟨e.subtype (· ∈ C), TauCeti.UniformHypergraph.mem_induce_edges_iff.mpr
      ⟨mem_sidonQuadSubHypergraph_edges_iff.mpr ⟨hcard, ?_⟩, hsubC'⟩, hmap⟩
    rw [hmap]
    exact heH

private lemma unscaledCodegreeFunctional_sidonQuadSubHypergraph_le_of_tau
    {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n)} (hC : 4 * Real.sqrt n ≤ (#C : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    let K₁ := 9216 / δ
    let K₃ := 3072 / δ + 1
    let τ := max (K₁ * (n : ℝ) / (#C : ℝ) ^ 2) (K₃ * (n : ℝ) ^ ((1 : ℝ) / 3) / (#C : ℝ))
    (sidonQuadSubHypergraph n C).unscaledCodegreeFunctional τ ≤ δ := by
  intro K₁ K₃ τ
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hC_pos : (0 : ℝ) < (#C : ℝ) := lt_of_lt_of_le (by positivity) hC
  have hCn : (#C : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (C.card_le_univ.trans_eq (Fintype.card_fin n))
  have hK₁ : 0 < K₁ := by positivity
  have hK₃ : 1 ≤ K₃ := by dsimp only [K₃]; linarith [show 0 < 3072 / δ by positivity]
  have hτ1 : K₁ * (n : ℝ) / (#C : ℝ) ^ 2 ≤ τ := le_max_left _ _
  have hτ3 : K₃ * (n : ℝ) ^ ((1 : ℝ) / 3) / (#C : ℝ) ≤ τ := le_max_right _ _
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ1
  have hK₁_mul : K₁ * (n : ℝ) ≤ (#C : ℝ) ^ 2 * τ := by
    linarith [(div_le_iff₀ (by positivity : 0 < (#C : ℝ) ^ 2)).mp hτ1]
  have ht1 : 3072 * (n : ℝ) / ((#C : ℝ) ^ 2 * τ) ≤ δ / 3 := by
    have hnum : 9216 * (n : ℝ) ≤ δ * ((#C : ℝ) ^ 2 * τ) := by
      calc 9216 * (n : ℝ) = δ * (K₁ * (n : ℝ)) := by
            dsimp only [K₁]; field_simp [hδ0.ne']
        _ ≤ δ * ((#C : ℝ) ^ 2 * τ) := mul_le_mul_of_nonneg_left hK₁_mul hδ0.le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ht2 : 3072 * (n : ℝ) / ((#C : ℝ) ^ 3 * τ ^ 2) ≤ δ / 3 := by
    have hsq : K₁ ^ 2 * (n : ℝ) ^ 2 ≤ (#C : ℝ) ^ 4 * τ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ K₁ * (n : ℝ)) hK₁_mul 2
      linarith [show (K₁ * (n : ℝ)) ^ 2 = K₁ ^ 2 * (n : ℝ) ^ 2 by ring,
        show ((#C : ℝ) ^ 2 * τ) ^ 2 = (#C : ℝ) ^ 4 * τ ^ 2 by ring]
    have hcub : (#C : ℝ) ^ 4 * τ ^ 2 ≤ (n : ℝ) * ((#C : ℝ) ^ 3 * τ ^ 2) := by
      have h1 : (#C : ℝ) * ((#C : ℝ) ^ 3 * τ ^ 2) ≤ (n : ℝ) * ((#C : ℝ) ^ 3 * τ ^ 2) :=
        mul_le_mul_of_nonneg_right hCn (by positivity)
      linarith [show (#C : ℝ) ^ 4 * τ ^ 2 = (#C : ℝ) * ((#C : ℝ) ^ 3 * τ ^ 2) by ring]
    have hdiv : K₁ ^ 2 * (n : ℝ) ≤ (#C : ℝ) ^ 3 * τ ^ 2 :=
      le_of_mul_le_mul_left (by nlinarith) hn_pos
    have hconst : (9216 : ℝ) ≤ δ * K₁ ^ 2 := by
      have h1 : δ * K₁ ^ 2 = 9216 ^ 2 / δ := by
        dsimp only [K₁]; field_simp [hδ0.ne']
      rw [h1, le_div_iff₀ hδ0]
      nlinarith
    have hnum : 9216 * (n : ℝ) ≤ δ * ((#C : ℝ) ^ 3 * τ ^ 2) := by
      calc 9216 * (n : ℝ) ≤ (δ * K₁ ^ 2) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hconst hn_pos.le
        _ = δ * (K₁ ^ 2 * (n : ℝ)) := by ring
        _ ≤ δ * ((#C : ℝ) ^ 3 * τ ^ 2) := mul_le_mul_of_nonneg_left hdiv hδ0.le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ht3 : 1024 * (n : ℝ) / ((#C : ℝ) ^ 3 * τ ^ 3) ≤ δ / 3 := by
    have hK₃_mul : K₃ * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (#C : ℝ) * τ := by
      linarith [(div_le_iff₀ hC_pos).mp hτ3]
    have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ K₃ * (n : ℝ) ^ ((1 : ℝ) / 3)) hK₃_mul 3
    rw [mul_pow, mul_pow, rpow_one_third_cube hn_pos.le] at hcube
    have hK₃_cube : 3072 / δ ≤ K₃ ^ 3 := by
      have h1 : 3072 / δ ≤ K₃ := by dsimp only [K₃]; linarith
      have hsq : 1 ≤ K₃ ^ 2 := by nlinarith
      have h2 : K₃ ≤ K₃ ^ 3 := by nlinarith
      exact h1.trans h2
    have hnum : 3072 * (n : ℝ) ≤ δ * ((#C : ℝ) ^ 3 * τ ^ 3) := by
      calc 3072 * (n : ℝ) = δ * ((3072 / δ) * (n : ℝ)) := by field_simp [hδ0.ne']
        _ ≤ δ * (K₃ ^ 3 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK₃_cube hn_pos.le) hδ0.le
        _ ≤ δ * ((#C : ℝ) ^ 3 * τ ^ 3) := mul_le_mul_of_nonneg_left hcube hδ0.le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfunc := unscaledCodegreeFunctional_sidonQuadSubHypergraph_le hn1 hC hτ_pos
  linarith

private lemma sidon_container_single_step
    {δ₀ δ : ℝ} (hδ0 : 0 < δ) (hδ_lt : δ < δ₀) (hδ_half : δ ≤ 1 / 2)
    (hcont : ∀ {δ' : ℝ}, 0 < δ' → δ' < δ₀ →
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        (H : TauCeti.UniformHypergraph 4 V) {τ : ℝ},
        H.edges.Nonempty → 0 < τ → τ < 1 / 2 →
        H.unscaledCodegreeFunctional τ ≤ δ' →
        ∃ 𝒞 : Finset (Finset V),
          (#𝒞 : ℝ) ≤ Real.exp (τ * Real.log (1 / τ) * (Fintype.card V : ℝ) / δ') ∧
          (∀ I : Finset V, H.IsWeakIndep I → ∃ C ∈ 𝒞, I ⊆ C) ∧
          (∀ C ∈ 𝒞, (#(H.induce C).edges : ℝ) ≤ (1 - δ') * (#H.edges : ℝ)))
    {n : ℕ} (hn : 2 ≤ n) {S : ℝ} (hS4 : 4 * Real.sqrt n ≤ S)
    {C : Finset (Fin n)} (hSC : S < (#C : ℝ))
    (hτ_half : max ((9216 / δ) * (n : ℝ) / (#C : ℝ) ^ 2)
      ((3072 / δ + 1) * (n : ℝ) ^ ((1 : ℝ) / 3) / (#C : ℝ)) < 1 / 2) :
    ∃ 𝒞 : Finset (Finset (Fin n)),
      (#𝒞 : ℝ) ≤ Real.exp (max (9216 / δ) (3072 / δ + 1) *
        max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) * Real.log (n : ℝ) / δ) ∧
      (∀ I : Finset (Fin n), (sidonQuadHypergraph n).IsWeakIndep I → I ⊆ C →
        ∃ D ∈ 𝒞, I ⊆ D) ∧
      (∀ D ∈ 𝒞, (#((sidonQuadHypergraph n).induce D).edges : ℝ) ≤
        (1 - δ) * (#((sidonQuadHypergraph n).induce C).edges : ℝ)) := by
  set K₁ : ℝ := 9216 / δ
  set K₃ : ℝ := 3072 / δ + 1
  set τ : ℝ := max (K₁ * (n : ℝ) / (#C : ℝ) ^ 2) (K₃ * (n : ℝ) ^ ((1 : ℝ) / 3) / (#C : ℝ))
  have hn1 : 1 ≤ n := by omega
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hC : 4 * Real.sqrt n ≤ (#C : ℝ) := hS4.trans hSC.le
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS4
  have hC_pos : (0 : ℝ) < (#C : ℝ) := hS_pos.trans hSC
  have hCn : (#C : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (C.card_le_univ.trans_eq (Fintype.card_fin n))
  have hK₁ : 0 < K₁ := by positivity
  have hK₃ : 1 ≤ K₃ := by dsimp only [K₃]; linarith [show 0 < 3072 / δ by positivity]
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hne : (sidonQuadSubHypergraph n C).edges.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 := one_le_card_edges_sidonQuadSubHypergraph hn1 hC
    rw [hemp, Finset.card_empty, Nat.cast_zero] at h1
    linarith
  have hfunc := unscaledCodegreeFunctional_sidonQuadSubHypergraph_le_of_tau hn hC hδ0 hδ_half
  obtain ⟨𝒞_sub, h𝒞_card, h𝒞_cov, h𝒞_edge⟩ :=
    hcont hδ0 hδ_lt (sidonQuadSubHypergraph n C) hne hτ_pos hτ_half hfunc
  let ι : ↥C ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨𝒞_sub.image (Finset.map ι), ?_, ?_, ?_⟩
  · have hinv_le : 1 / τ ≤ (n : ℝ) := by
      have hn_rpow : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have hτ_ge : 1 / (n : ℝ) ≤ τ := by
        calc 1 / (n : ℝ) ≤ 1 / (#C : ℝ) := by gcongr
          _ ≤ K₃ * (n : ℝ) ^ ((1 : ℝ) / 3) / (#C : ℝ) := by
              gcongr
              nlinarith
          _ ≤ τ := le_max_right _ _
      rw [div_le_iff₀ hτ_pos]
      have h1 := mul_le_mul_of_nonneg_right hτ_ge hn_pos.le
      rw [one_div_mul_cancel hn_pos.ne'] at h1
      linarith
    have hlog_le : Real.log (1 / τ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hinv_le
    have hlog_nn : 0 ≤ Real.log (1 / τ) :=
      Real.log_nonneg ((one_le_div hτ_pos).mpr (by linarith))
    have hτC_le : τ * (#C : ℝ) ≤
        max K₁ K₃ * max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
      rw [max_mul_of_nonneg _ _ hC_pos.le]
      refine max_le ?_ ?_
      · have heq : K₁ * (n : ℝ) / (#C : ℝ) ^ 2 * (#C : ℝ) = K₁ * ((n : ℝ) / (#C : ℝ)) := by
          field_simp [hC_pos.ne']
        rw [heq]
        exact mul_le_mul (le_max_left _ _)
          ((div_le_div_of_nonneg_left hn_pos.le hS_pos hSC.le).trans (le_max_left _ _))
          (by positivity) (by positivity)
      · have heq : K₃ * (n : ℝ) ^ ((1 : ℝ) / 3) / (#C : ℝ) * (#C : ℝ) =
            K₃ * (n : ℝ) ^ ((1 : ℝ) / 3) := by
          field_simp [hC_pos.ne']
        rw [heq]
        exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity)
    have hexp_arg : τ * Real.log (1 / τ) * (Fintype.card ↥C : ℝ) / δ ≤
        max K₁ K₃ * max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) * Real.log (n : ℝ) / δ := by
      rw [Fintype.card_coe]
      have hmul := mul_le_mul hτC_le hlog_le hlog_nn (by positivity)
      have hdiv := div_le_div_of_nonneg_right hmul hδ0.le
      linarith [show τ * (#C : ℝ) * Real.log (1 / τ) / δ =
        τ * Real.log (1 / τ) * (#C : ℝ) / δ by ring]
    exact ((Nat.cast_le.mpr Finset.card_image_le).trans h𝒞_card).trans
      (Real.exp_le_exp.mpr hexp_arg)
  · intro I hI hIC
    obtain ⟨C', hC'mem, hIC'⟩ := h𝒞_cov (I.subtype (· ∈ C))
      (isWeakIndep_sidonQuadSubHypergraph hI)
    refine ⟨C'.map ι, Finset.mem_image_of_mem _ hC'mem, fun x hx ↦ ?_⟩
    exact Finset.mem_map.mpr ⟨⟨x, hIC hx⟩, hIC' (Finset.mem_subtype.mpr hx), rfl⟩
  · intro D hD
    rcases Finset.mem_image.mp hD with ⟨C', hC'mem, rfl⟩
    rw [card_edges_induce_map_subtype C', ← card_edges_sidonQuadSubHypergraph_eq n C]
    exact h𝒞_edge C' hC'mem

private lemma sidon_container_iterate
    {n : ℕ} {S B_step δ M : ℝ} (hB1 : 1 ≤ B_step) (hδ1 : 0 ≤ 1 - δ)
    (hM : (#(sidonQuadHypergraph n).edges : ℝ) ≤ M)
    (hstep : ∀ C : Finset (Fin n), S < (#C : ℝ) →
      ∃ 𝒞_C : Finset (Finset (Fin n)),
        (#𝒞_C : ℝ) ≤ B_step ∧
        (∀ I : Finset (Fin n), (sidonQuadHypergraph n).IsWeakIndep I → I ⊆ C →
          ∃ D ∈ 𝒞_C, I ⊆ D) ∧
        (∀ D ∈ 𝒞_C, (#((sidonQuadHypergraph n).induce D).edges : ℝ) ≤
          (1 - δ) * (#((sidonQuadHypergraph n).induce C).edges : ℝ))) :
    ∀ j : ℕ, ∃ 𝒞 : Finset (Finset (Fin n)),
      (#𝒞 : ℝ) ≤ B_step ^ j ∧
      (∀ I : Finset (Fin n), (sidonQuadHypergraph n).IsWeakIndep I → ∃ C ∈ 𝒞, I ⊆ C) ∧
      (∀ C ∈ 𝒞, (#C : ℝ) ≤ S ∨
        (#((sidonQuadHypergraph n).induce C).edges : ℝ) ≤ (1 - δ) ^ j * M) := by
  classical
  intro j
  induction j with
  | zero =>
    refine ⟨{Finset.univ}, by simp, fun I _ ↦ ⟨Finset.univ, by simp, Finset.subset_univ I⟩, ?_⟩
    intro C hC
    rw [Finset.mem_singleton] at hC
    subst hC
    right
    rw [TauCeti.UniformHypergraph.induce_univ, pow_zero, one_mul]
    exact hM
  | succ j ih =>
    obtain ⟨𝒞, h𝒞_card, h𝒞_cov, h𝒞_dec⟩ := ih
    let refine : Finset (Fin n) → Finset (Finset (Fin n)) := fun C ↦
      if h : S < (#C : ℝ) then Classical.choose (hstep C h) else {C}
    refine ⟨𝒞.biUnion refine, ?_, ?_, ?_⟩
    · have hsum_le : (#(𝒞.biUnion refine) : ℝ) ≤ ∑ C ∈ 𝒞, (#(refine C) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hterm_le : ∑ C ∈ 𝒞, (#(refine C) : ℝ) ≤ ∑ _C ∈ 𝒞, B_step := by
        refine Finset.sum_le_sum fun C _ ↦ ?_
        dsimp only [refine]
        split_ifs with h
        · exact (Classical.choose_spec (hstep C h)).1
        · simpa using hB1
      have hprod : (∑ _C ∈ 𝒞, B_step) = (#𝒞 : ℝ) * B_step := by
        rw [Finset.sum_const, nsmul_eq_mul]
      calc (#(𝒞.biUnion refine) : ℝ) ≤ ∑ C ∈ 𝒞, (#(refine C) : ℝ) := hsum_le
        _ ≤ ∑ _C ∈ 𝒞, B_step := hterm_le
        _ = (#𝒞 : ℝ) * B_step := hprod
        _ ≤ B_step ^ j * B_step := mul_le_mul_of_nonneg_right h𝒞_card (by linarith)
        _ = B_step ^ (j + 1) := by ring
    · intro I hI
      obtain ⟨C, hCmem, hIC⟩ := h𝒞_cov I hI
      dsimp only [refine]
      by_cases h : S < (#C : ℝ)
      · obtain ⟨D, hDmem, hID⟩ := (Classical.choose_spec (hstep C h)).2.1 I hI hIC
        refine ⟨D, Finset.mem_biUnion.mpr ⟨C, hCmem, ?_⟩, hID⟩
        split_ifs
        exact hDmem
      · refine ⟨C, Finset.mem_biUnion.mpr ⟨C, hCmem, ?_⟩, hIC⟩
        split_ifs
        exact Finset.mem_singleton_self C
    · intro D hD
      rcases Finset.mem_biUnion.mp hD with ⟨C, hCmem, hDmem⟩
      dsimp only [refine] at hDmem
      split_ifs at hDmem with h
      · right
        have hCedge : (#((sidonQuadHypergraph n).induce C).edges : ℝ) ≤ (1 - δ) ^ j * M := by
          rcases h𝒞_dec C hCmem with hle | hle
          · linarith
          · exact hle
        have hDedge := (Classical.choose_spec (hstep C h)).2.2 D hDmem
        calc (#((sidonQuadHypergraph n).induce D).edges : ℝ) ≤
              (1 - δ) * (#((sidonQuadHypergraph n).induce C).edges : ℝ) := hDedge
          _ ≤ (1 - δ) * ((1 - δ) ^ j * M) := mul_le_mul_of_nonneg_left hCedge hδ1
          _ = (1 - δ) ^ (j + 1) * M := by ring
      · rw [Finset.mem_singleton] at hDmem
        subst hDmem
        left
        linarith

/-- Iterative hypergraph container theorem for `Nat.sidonQuadHypergraph n`: there exists an
absolute constant `K > 0` such that for every `n ≥ 2` and `S ≥ 4 * √n` satisfying the codegree
threshold `max (K * n / S ^ 2) (K * n ^ (1 / 3) / S) < 1 / 2`, every weakly independent subset
of `Nat.sidonQuadHypergraph n` is contained in a member of a family `𝒞` of size at most
`exp (K * max (n / S) (n ^ (1 / 3)) * (log n) ^ 2)` whose containers all have size at most `S`. -/
theorem exists_sidon_container_family :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n : ℕ} {S : ℝ}, 2 ≤ n → 4 * Real.sqrt n ≤ S →
        max (K * (n : ℝ) / S ^ 2) (K * (n : ℝ) ^ ((1 : ℝ) / 3) / S) < 1 / 2 →
        ∃ 𝒞 : Finset (Finset (Fin n)),
          (#𝒞 : ℝ) ≤
            Real.exp (K * max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log n) ^ 2) ∧
          (∀ C ∈ 𝒞, (#C : ℝ) ≤ S) ∧
          (∀ I : Finset (Fin n), (sidonQuadHypergraph n).IsWeakIndep I → ∃ C ∈ 𝒞, I ⊆ C) := by
  obtain ⟨δ₀, hδ₀, hcont⟩ := TauCeti.UniformHypergraph.exists_container_family_four_uniform.{0}
  set δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ1 : 0 ≤ 1 - δ := by linarith
  set K₁ : ℝ := 9216 / δ
  set K₃ : ℝ := 3072 / δ + 1
  set K : ℝ := max K₁ (max K₃ ((5 / δ + 2 / Real.log 2) * max K₁ K₃ / δ))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {n} {S} hn hS4 hmax ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_real1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS4
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_real1
  set B_step : ℝ :=
    Real.exp (max K₁ K₃ * max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) * Real.log (n : ℝ) / δ)
  have hB1 : 1 ≤ B_step := Real.one_le_exp (by positivity)
  have hstep : ∀ C : Finset (Fin n), S < (#C : ℝ) →
      ∃ 𝒞_C : Finset (Finset (Fin n)),
        (#𝒞_C : ℝ) ≤ B_step ∧
        (∀ I : Finset (Fin n), (sidonQuadHypergraph n).IsWeakIndep I → I ⊆ C →
          ∃ D ∈ 𝒞_C, I ⊆ D) ∧
        (∀ D ∈ 𝒞_C, (#((sidonQuadHypergraph n).induce D).edges : ℝ) ≤
          (1 - δ) * (#((sidonQuadHypergraph n).induce C).edges : ℝ)) := by
    intro C hSC
    have hK₁_le : K₁ ≤ K := le_max_left _ _
    have hK₃_le : K₃ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hτ_half : max (K₁ * (n : ℝ) / (#C : ℝ) ^ 2)
        (K₃ * (n : ℝ) ^ ((1 : ℝ) / 3) / (#C : ℝ)) < 1 / 2 := by
      have h1 : K₁ * (n : ℝ) / (#C : ℝ) ^ 2 ≤ K * (n : ℝ) / S ^ 2 := by
        gcongr
      have h2 : K₃ * (n : ℝ) ^ ((1 : ℝ) / 3) / (#C : ℝ) ≤ K * (n : ℝ) ^ ((1 : ℝ) / 3) / S := by
        gcongr
      exact (max_le_max h1 h2).trans_lt hmax
    exact sidon_container_single_step hδ0 hδ_lt hδ_half hcont hn hS4 hSC hτ_half
  set t : ℕ := ⌈5 * Real.log (n : ℝ) / δ⌉₊ + 1
  obtain ⟨𝒞, h𝒞_card, h𝒞_cov, h𝒞_dec⟩ :=
    sidon_container_iterate hB1 hδ1 (card_sidonQuadHypergraph_edges_le_pow n) hstep t
  refine ⟨𝒞, ?_, ?_, h𝒞_cov⟩
  · have ht_ub : (t : ℝ) ≤ (5 / δ + 2 / Real.log 2) * Real.log (n : ℝ) := by
      have hceil : (⌈5 * Real.log (n : ℝ) / δ⌉₊ : ℝ) < 5 * Real.log (n : ℝ) / δ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
      have h2_le : 2 ≤ 2 / Real.log 2 * Real.log (n : ℝ) := by
        rw [show 2 / Real.log 2 * Real.log (n : ℝ) = 2 * (Real.log (n : ℝ) / Real.log 2) by ring]
        nlinarith [(one_le_div hlog2).mpr hlog_ge]
      have ht_cast : (t : ℝ) = (⌈5 * Real.log (n : ℝ) / δ⌉₊ : ℝ) + 1 := by
        dsimp only [t]; push_cast; ring
      linarith [show 5 * Real.log (n : ℝ) / δ = 5 / δ * Real.log (n : ℝ) by ring,
        show (5 / δ + 2 / Real.log 2) * Real.log (n : ℝ) =
          5 / δ * Real.log (n : ℝ) + 2 / Real.log 2 * Real.log (n : ℝ) by ring]
    have hK_ub : (5 / δ + 2 / Real.log 2) * max K₁ K₃ / δ ≤ K :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hexp_t : B_step ^ t ≤
        Real.exp (K * max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log n) ^ 2) := by
      dsimp only [B_step]
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have harg_nn : 0 ≤ max K₁ K₃ * max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) *
          Real.log (n : ℝ) / δ := by positivity
      calc (t : ℝ) * (max K₁ K₃ * max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) *
            Real.log (n : ℝ) / δ)
          ≤ ((5 / δ + 2 / Real.log 2) * Real.log (n : ℝ)) *
              (max K₁ K₃ * max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) * Real.log (n : ℝ) / δ) :=
            mul_le_mul_of_nonneg_right ht_ub harg_nn
        _ = ((5 / δ + 2 / Real.log 2) * max K₁ K₃ / δ) *
              (max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (n : ℝ)) ^ 2) := by ring
        _ ≤ K * (max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hK_ub (by positivity)
        _ = K * max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (n : ℝ)) ^ 2 := by ring
    exact h𝒞_card.trans hexp_t
  · intro C hCmem
    rcases h𝒞_dec C hCmem with hle | hedge
    · exact hle
    · by_contra hnot
      push Not at hnot
      have hC4 : 4 * Real.sqrt n ≤ (#C : ℝ) := hS4.trans hnot.le
      have hedge_ge : (1 : ℝ) ≤ (#((sidonQuadHypergraph n).induce C).edges : ℝ) := by
        rw [← card_edges_sidonQuadSubHypergraph_eq n C]
        exact one_le_card_edges_sidonQuadSubHypergraph hn1 hC4
      have ht_ge : 5 * Real.log (n : ℝ) / δ ≤ (t : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hdt : 5 * Real.log (n : ℝ) ≤ δ * (t : ℝ) := by
        calc 5 * Real.log (n : ℝ) = δ * (5 * Real.log (n : ℝ) / δ) := by field_simp [hδ0.ne']
          _ ≤ δ * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge hδ0.le
      have h1m : (1 - δ) ^ t ≤ Real.exp (-(δ * (t : ℝ))) := by
        calc (1 - δ) ^ t ≤ (Real.exp (-δ)) ^ t :=
              pow_le_pow_left₀ hδ1 (by linarith [Real.add_one_le_exp (-δ)]) t
          _ = Real.exp ((t : ℝ) * (-δ)) := (Real.exp_nat_mul (-δ) t).symm
          _ = Real.exp (-(δ * (t : ℝ))) := by ring_nf
      have hexp_le : Real.exp (-(δ * (t : ℝ))) ≤ Real.exp (-(5 * Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_eq : Real.exp (-(5 * Real.log (n : ℝ))) = ((n : ℝ) ^ 5)⁻¹ := by
        rw [Real.exp_neg,
          show (5 : ℝ) * Real.log (n : ℝ) = ((5 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]
      have hlt1 : (1 - δ) ^ t * (n : ℝ) ^ 4 < 1 := by
        have h1 : (1 - δ) ^ t * (n : ℝ) ^ 4 ≤ ((n : ℝ) ^ 5)⁻¹ * (n : ℝ) ^ 4 := by
          rw [← hexp_eq]
          exact mul_le_mul_of_nonneg_right (h1m.trans hexp_le) (by positivity)
        have h2 : ((n : ℝ) ^ 5)⁻¹ * (n : ℝ) ^ 4 = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
        have h3 : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn_real1
        linarith
      linarith

/-- Hypergraph container theorem for additive Sidon sets in `{1, ..., n}`: there exists an
absolute constant `K > 0` such that for every `n ≥ 2` and `S ≥ 4 * √n` satisfying
`max (K * n / S ^ 2) (K * n ^ (1 / 3) / S) < 1 / 2`, every additive Sidon subset
`I ⊆ Finset.Icc 1 n` is contained in a member of a family `𝒞` of subsets of `Finset.Icc 1 n` of
cardinality at most `exp (K * max (n / S) (n ^ (1 / 3)) * (log n) ^ 2)` whose members all have
size at most `S`. -/
theorem exists_sidon_Icc_container_family :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n : ℕ} {S : ℝ}, 2 ≤ n → 4 * Real.sqrt n ≤ S →
        max (K * (n : ℝ) / S ^ 2) (K * (n : ℝ) ^ ((1 : ℝ) / 3) / S) < 1 / 2 →
        ∃ 𝒞 : Finset (Finset ℕ),
          (#𝒞 : ℝ) ≤
            Real.exp (K * max ((n : ℝ) / S) ((n : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log n) ^ 2) ∧
          (∀ C ∈ 𝒞, C ⊆ Finset.Icc 1 n ∧ (#C : ℝ) ≤ S) ∧
          (∀ I ⊆ Finset.Icc 1 n, Set.IsAddSidon (I : Set ℕ) → ∃ C ∈ 𝒞, I ⊆ C) := by
  obtain ⟨K, hK, hfam⟩ := exists_sidon_container_family
  refine ⟨K, hK, fun {n} {S} hn hS4 hmax ↦ ?_⟩
  obtain ⟨𝒞₀, h𝒞₀_card, h𝒞₀_size, h𝒞₀_cov⟩ := hfam hn hS4 hmax
  let shift : Finset (Fin n) → Finset ℕ := fun C ↦ C.image fun i : Fin n ↦ (i : ℕ) + 1
  refine ⟨𝒞₀.image shift, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans h𝒞₀_card
  · intro D hD
    rcases Finset.mem_image.mp hD with ⟨C, hCmem, rfl⟩
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩
    · exact (Nat.cast_le.mpr Finset.card_image_le).trans (h𝒞₀_size C hCmem)
  · intro I hI_sub hI_sid
    let I₀ : Finset (Fin n) :=
      (Finset.univ : Finset (Fin n)).filter fun i ↦ (i : ℕ) + 1 ∈ I
    have hshift : shift I₀ = I := by
      ext x
      simp only [shift, I₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        have hxIcc := Finset.mem_Icc.mp (hI_sub hx)
        refine ⟨⟨x - 1, by omega⟩, ?_, by dsimp; omega⟩
        have hsub : x - 1 + 1 = x := by omega
        simpa [hsub] using hx
    have hI₀_indep : (sidonQuadHypergraph n).IsWeakIndep I₀ := by
      apply isWeakIndep_sidonQuadHypergraph_of_isAddSidon
      change Set.IsAddSidon ((shift I₀ : Finset ℕ) : Set ℕ)
      rw [hshift]
      exact hI_sid
    obtain ⟨C, hCmem, hI₀C⟩ := h𝒞₀_cov I₀ hI₀_indep
    refine ⟨shift C, Finset.mem_image_of_mem shift hCmem, ?_⟩
    rw [← hshift]
    exact Finset.image_subset_image hI₀C

/-- Concrete non-vacuity witness for Sidon containers on `Finset.Icc 1 4`: the four `3`-element
subsets `{1, 2, 3}`, `{1, 2, 4}`, `{1, 3, 4}`, `{2, 3, 4}` form a family of size `4` whose members
all have cardinality at most `3` and cover every additive Sidon subset of `Finset.Icc 1 4`. -/
theorem sidon_Icc_four_container_witness :
    let 𝒞 : Finset (Finset ℕ) := {{1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}};
    #𝒞 = 4 ∧ (∀ C ∈ 𝒞, C ⊆ Finset.Icc 1 4 ∧ #C ≤ 3) ∧
      (∀ I ⊆ Finset.Icc 1 4, Set.IsAddSidon (I : Set ℕ) → ∃ C ∈ 𝒞, I ⊆ C) := by
  intro 𝒞
  refine ⟨by decide, by decide, fun I hI_sub hI_sid ↦ ?_⟩
  have hmem_Icc : ∀ x ∈ I, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := fun x hx ↦ by
    have := Finset.mem_Icc.mp (hI_sub hx)
    omega
  by_cases h4 : 4 ∈ I
  · by_cases h3 : 3 ∈ I
    · by_cases h2 : 2 ∈ I
      · by_cases h1 : 1 ∈ I
        · exfalso
          have hbad := hI_sid (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h4)
            (Finset.mem_coe.mpr h2) (Finset.mem_coe.mpr h3) (by norm_num)
          omega
        · refine ⟨{2, 3, 4}, by decide, fun x hx ↦ ?_⟩
          rcases hmem_Icc x hx with rfl | rfl | rfl | rfl
          · exact absurd hx h1
          · decide
          · decide
          · decide
      · refine ⟨{1, 3, 4}, by decide, fun x hx ↦ ?_⟩
        rcases hmem_Icc x hx with rfl | rfl | rfl | rfl
        · decide
        · exact absurd hx h2
        · decide
        · decide
    · refine ⟨{1, 2, 4}, by decide, fun x hx ↦ ?_⟩
      rcases hmem_Icc x hx with rfl | rfl | rfl | rfl
      · decide
      · decide
      · exact absurd hx h3
      · decide
  · refine ⟨{1, 2, 3}, by decide, fun x hx ↦ ?_⟩
    rcases hmem_Icc x hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact absurd hx h4

end Nat
