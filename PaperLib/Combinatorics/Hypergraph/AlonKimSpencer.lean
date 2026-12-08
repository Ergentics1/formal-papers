module

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import PaperLib.Combinatorics.Hypergraph.GouldKelly
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Hypergraph.LinearNibbleIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Alon–Kim–Spencer Near-Perfect Matching Theorem and Slope-Cloning Regularization

This module formalizes the Alon–Kim–Spencer theorem (1997) on nearly perfect matchings in regular
linear `k`-uniform hypergraphs (`k ≥ 3`) unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) via the randomized linear-hypergraph nibble construction in
`PaperLib.Combinatorics.Hypergraph.LinearNibbleIteration`, together with unconditional base
cases, sharpness counterexamples, and near-regular corollaries derived via the `Fin D × ZMod q`
slope-cloning regularization in `PaperLib.Combinatorics.Hypergraph.GouldKelly` reducing
`(1 ± ε)a`-nearly-regular linear hypergraphs (`B * ε ≤ 1`, `B ≤ a ^ (1 / (k - 1))`) directly to
Alon–Kim–Spencer. As an immediate consequence,
`TauCeti.UniformHypergraph.gouldKellyNearPerfectMatchingHypothesis` is proved unconditionally under
standard Lean axioms.

## Main declarations

- `TauCeti.UniformHypergraph.alonKimSpencer_base_case_degree_one`,
  `TauCeti.UniformHypergraph.alonKimSpencer_base_case_affineLine`,
  `TauCeti.UniformHypergraph.alonKimSpencer_sharpness_degree_zero`,
  `TauCeti.UniformHypergraph.alonKimSpencer_sharpness_C_zero_fano`,
  `TauCeti.UniformHypergraph.alonKimSpencer_sharpness_not_regular`.
- `TauCeti.UniformHypergraph.alonKimSpencer_regular_nearPerfectMatching`.
- `TauCeti.UniformHypergraph.alonKimSpencer_regular_nearPerfectMatching_fintype`,
  `TauCeti.UniformHypergraph.alonKimSpencer_nearRegular_nearPerfectMatching`,
  `TauCeti.UniformHypergraph.gouldKellyNearPerfectMatchingHypothesis`,
  `Hypergraph.alonKimSpencer_regular_nearPerfectMatching`,
  `Hypergraph.alonKimSpencer_nearRegular_nearPerfectMatching`.

## Formalization notes

None.
-/

public section

open Finset Filter
open scoped Hypergraph Topology

namespace TauCeti.UniformHypergraph

/-! ### 1. Base Cases and Hypothesis-Sharpness Counterexamples (Standard Axioms) -/

section BaseAndSharpness

private lemma exp_one_lt_three_aks : Real.exp 1 < 3 := by
  have h1 : ((6 / 5 : ℝ)⁻¹) ≤ Real.exp (-1 / 6 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [show (1 / 6 : ℝ) = -(-1 / 6) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) h1
  have h3 : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc Real.exp 1
      = (Real.exp (1 / 6 : ℝ)) ^ 6 := h3
    _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h2 6
    _ < 3 := by norm_num

private lemma one_le_log_of_three_le_aks {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have hexp : Real.exp 1 ≤ x := exp_one_lt_three_aks.le.trans hx
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hexp

private lemma tendsto_rpow_neg_mul_log_rpow_zero {α c : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ x ^ (-α) * (Real.log x) ^ c) atTop (𝓝 0) := by
  let m : ℕ := Nat.ceil (max 0 c)
  have hm_ge : c ≤ (m : ℝ) := (le_max_right 0 c).trans (Nat.le_ceil _)
  have ho := isLittleO_log_rpow_rpow_atTop (m : ℝ) hα
  have hpow_lim : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (m : ℝ) / x ^ α) atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg hx) _)
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog1 : 1 ≤ Real.log x := one_le_log_of_three_le_aks hx
    have hlog_le : (Real.log x) ^ c ≤ (Real.log x) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 hm_ge
    calc x ^ (-α) * (Real.log x) ^ c
        = (Real.log x) ^ c / x ^ α := by rw [Real.rpow_neg hx_pos.le, div_eq_inv_mul]
      _ ≤ (Real.log x) ^ (m : ℝ) / x ^ α :=
          div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg hx_pos.le _)

/-- Base case `D = 1` (standard axioms): every `1`-regular `k`-uniform hypergraph (`k ≥ 1`)
admits `M = H.edges` as a perfect matching covering all `n` vertices. -/
theorem alonKimSpencer_base_case_degree_one {k n : ℕ} (_hk : 1 ≤ k)
    (H : UniformHypergraph k (Fin n)) (hreg : ∀ v : Fin n, H.degree v = 1)
    {C c : ℝ} (hC : 0 ≤ C) :
    ∃ M : Finset (Finset (Fin n)),
      M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        ((n : ℝ) - (k : ℝ) * (#M : ℝ)) = 0 ∧
        ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
          C * (n : ℝ) * (1 : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (1 : ℝ)) ^ c := by
  have hsum : k * #H.edges = n := by
    have h := H.sum_degree_eq_mul_card_edges
    simp only [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at h
    exact h.symm
  have hcast : (k : ℝ) * (#H.edges : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have hzero : (n : ℝ) - (k : ℝ) * (#H.edges : ℝ) = 0 := by linarith
  refine ⟨H.edges, Finset.Subset.rfl, ?_, hzero, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
    have hm₁ : e₁ ∈ H.incEdges v := mem_incEdges_iff.mpr ⟨Finset.mem_coe.mp he₁, hv₁⟩
    have hm₂ : e₂ ∈ H.incEdges v := mem_incEdges_iff.mpr ⟨Finset.mem_coe.mp he₂, hv₂⟩
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp ((degree_def H v).symm.trans (hreg v))
    rw [he₀, Finset.mem_singleton] at hm₁ hm₂
    exact hm₁.trans hm₂.symm
  · rw [hzero]
    have h0 : 0 ≤ (Real.log (1 : ℝ)) ^ c := by rw [Real.log_one]; exact Real.rpow_nonneg le_rfl c
    exact mul_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg n))
      (Real.rpow_nonneg zero_le_one _)) h0

/-- Unconditional perfect-matching base case via `affineLineHypergraph` (standard axioms): for
every `k ≥ 2`, `D ≥ 1`, `C ≥ 0`, and `c : ℝ`, there exist `n ≥ 1` and a `D`-regular linear
`k`-uniform hypergraph on `Fin n` with a perfect matching (`n - k * #M = 0`). -/
theorem alonKimSpencer_base_case_affineLine {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D)
    {C : ℝ} (hC : 0 ≤ C) (c : ℝ) :
    ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      1 ≤ n ∧ H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = D) ∧
        ∃ M : Finset (Finset (Fin n)),
          M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
            ((n : ℝ) - (k : ℝ) * (#M : ℝ)) = 0 ∧
            ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
              C * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c := by
  obtain ⟨n, H, hn, hne, hlin, hdeg, M, hM, hdisj, hperf⟩ :=
    exists_regular_linear_uniformHypergraph k D hk hD
  have hcast : (k : ℝ) * (#M : ℝ) = (n : ℝ) := by exact_mod_cast hperf
  have hzero : (n : ℝ) - (k : ℝ) * (#M : ℝ) = 0 := by linarith
  refine ⟨n, H, hn, hne, hlin, hdeg, M, hM, hdisj, hzero, ?_⟩
  rw [hzero]
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  exact mul_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg n))
    (Real.rpow_nonneg (Nat.cast_nonneg D) _)) (Real.rpow_nonneg (Real.log_nonneg hD1) c)

/-- Necessity of `D ≥ 1` for nontrivial matchings (standard axioms): for every `k ≥ 1`, `n ≥ 1`,
and target uncovered fraction `ε < 1`, `empty k (Fin n)` is linear and `0`-regular, and every
`0`-regular `k`-uniform hypergraph `H` on `Fin n` has `H.edges = ∅`, so every matching
`M ⊆ H.edges` is empty and leaves all `n` vertices uncovered (`n - k * #M = n > ε * n`). -/
theorem alonKimSpencer_sharpness_degree_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {ε : ℝ} (hε : ε < 1) :
    (empty k (Fin n)).IsLinear ∧ (∀ v : Fin n, (empty k (Fin n)).degree v = 0) ∧
      ∀ (H : UniformHypergraph k (Fin n)), (∀ v : Fin n, H.degree v = 0) →
        H.edges = ∅ ∧
          ∀ M : Finset (Finset (Fin n)), M ⊆ H.edges →
            M = ∅ ∧
              ((n : ℝ) - (k : ℝ) * (#M : ℝ)) = (n : ℝ) ∧
              #(Finset.univ \ M.biUnion id) = n ∧
              ε * (n : ℝ) < ((n : ℝ) - (k : ℝ) * (#M : ℝ)) := by
  refine ⟨isLinear_empty, fun v ↦ degree_empty v, fun H hdeg ↦ ?_⟩
  have hE : H.edges = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
    have hpos : 0 < H.degree v := by
      rw [degree_def]
      exact Finset.card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨he, hv⟩⟩
    have hzero : H.degree v = 0 := hdeg v
    omega
  refine ⟨hE, fun M hM ↦ ?_⟩
  have hMe : M = ∅ := Finset.subset_empty.mp (hE ▸ hM)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨hMe, by simp [hMe], by simp [hMe], ?_⟩
  simp only [hMe, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hε hn_pos

/-- Sharpness of `C > 0` (standard axioms): `fanoHypergraph` is `3`-uniform, linear, and
`3`-regular, and every matching has cardinality at most `1`, leaving at least `4 > 0` uncovered
vertices, so the bound fails when `C = 0`. -/
theorem alonKimSpencer_sharpness_C_zero_fano (c : ℝ) :
    fanoHypergraph.IsLinear ∧ (∀ v : Fin 7, fanoHypergraph.degree v = 3) ∧
      ∀ M : Finset (Finset (Fin 7)),
        M ⊆ fanoHypergraph.edges → (M : Set (Finset (Fin 7))).PairwiseDisjoint id →
          (0 : ℝ) * ((7 : ℕ) : ℝ) * ((3 : ℝ) ^ (-((3 : ℝ) - 1)⁻¹)) *
              (Real.log ((3 : ℕ) : ℝ)) ^ c <
            (((7 : ℕ) : ℝ) - ((3 : ℝ) : ℝ) * (#M : ℝ)) := by
  refine ⟨isLinear_fanoHypergraph, degree_fanoHypergraph, fun M hM hdisj ↦ ?_⟩
  have hM1 : #M ≤ 1 := by
    by_contra hgt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #M)
    have hdisj12 : Disjoint e₁ e₂ := hdisj he₁ he₂ hne
    let rest : Finset (Finset (Fin 7)) := (fanoHypergraph.edges.erase e₁).erase e₂
    have hrest_card : #rest = 5 := by
      have he₂f : e₂ ∈ fanoHypergraph.edges.erase e₁ := Finset.mem_erase.mpr ⟨hne.symm, hM he₂⟩
      rw [Finset.card_erase_of_mem he₂f, Finset.card_erase_of_mem (hM he₁),
        card_edges_fanoHypergraph]
    let φ : ↥rest ≃ Fin 5 := rest.equivFinOfCardEq hrest_card
    let col : Finset (Fin 7) → ℕ := fun e ↦ if he : e ∈ rest then (φ ⟨e, he⟩).1 + 1 else 0
    have hcol_prop : fanoHypergraph.IsProperEdgeColoring col := by
      intro f₁ hf₁ f₂ hf₂ hfne hfnd hEq
      dsimp only [col] at hEq
      by_cases h1 : f₁ ∈ rest <;> by_cases h2' : f₂ ∈ rest
      · simp only [h1, h2', ↓reduceDIte] at hEq
        exact hfne (congrArg Subtype.val (φ.injective (Fin.ext (Nat.succ_inj.mp hEq))))
      · simp [h1, h2'] at hEq
      · simp [h1, h2'] at hEq
      · have hmem : ∀ {f}, f ∈ fanoHypergraph.edges → f ∉ rest → f = e₁ ∨ f = e₂ := by
          intro f hf hnr
          by_contra hnot; push Not at hnot
          exact hnr (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hf⟩⟩)
        rcases hmem hf₁ h1 with rfl | rfl <;> rcases hmem hf₂ h2' with rfl | rfl
        · exact hfne rfl
        · exact hfnd hdisj12
        · exact hfnd hdisj12.symm
        · exact hfne rfl
    have hle6 : fanoHypergraph.chromaticIndex ≤ 6 := by
      refine fanoHypergraph.chromaticIndex_le_iff.mpr ⟨col, fun e _ ↦ ?_, hcol_prop⟩
      dsimp only [col]
      split_ifs with hr
      · exact Nat.succ_lt_succ (φ ⟨e, hr⟩).2
      · decide
    have h7 := chromaticIndex_fanoHypergraph
    omega
  have hcast : (#M : ℝ) ≤ 1 := by exact_mod_cast hM1
  simp only [zero_mul]
  norm_num
  linarith

private abbrev StarV (k D : ℕ) := Unit ⊕ (Fin D × Fin (k - 1))

private def starEdgeFun (k D : ℕ) (r : Fin D) : Option (Fin (k - 1)) → StarV k D
  | none => Sum.inl ()
  | some j => Sum.inr (r, j)

private lemma starEdgeFun_injective (k D : ℕ) (r : Fin D) :
    Function.Injective (starEdgeFun k D r) := by
  intro a b hEq
  rcases a with _ | j₁ <;> rcases b with _ | j₂
  · rfl
  · simp [starEdgeFun] at hEq
  · simp [starEdgeFun] at hEq
  · exact congrArg some (Prod.mk.inj (Sum.inr.inj hEq)).2

private def starEdge (k D : ℕ) (r : Fin D) : Finset (StarV k D) :=
  Finset.univ.map ⟨starEdgeFun k D r, starEdgeFun_injective k D r⟩

private lemma card_starEdge {k D : ℕ} (hk : 3 ≤ k) (r : Fin D) : #(starEdge k D r) = k := by
  rw [starEdge, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  omega

private lemma mem_starEdge_inl {k D : ℕ} {r : Fin D} : Sum.inl () ∈ starEdge k D r :=
  Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩

private lemma mem_starEdge_inr {k D : ℕ} {r r₀ : Fin D} {j₀ : Fin (k - 1)} :
    Sum.inr (r₀, j₀) ∈ starEdge k D r ↔ r₀ = r := by
  simp only [starEdge, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_ | j, hj⟩
    · simp [starEdgeFun] at hj
    · exact (Prod.mk.inj (Sum.inr.inj hj)).1.symm
  · rintro rfl
    exact ⟨some j₀, rfl⟩

private lemma starEdge_injective {k D : ℕ} (hk : 3 ≤ k) :
    Function.Injective (starEdge k D) := by
  intro r₁ r₂ hEq
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  exact mem_starEdge_inr.mp (hEq ▸ (mem_starEdge_inr (r₀ := r₁) (j₀ := j₀)).mpr rfl)

private def starHypergraph (k D : ℕ) (hk : 3 ≤ k) : UniformHypergraph k (StarV k D) where
  edges := (Finset.univ : Finset (Fin D)).image (starEdge k D)
  edge_card _ he := by
    rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    exact card_starEdge hk r

private lemma isLinear_starHypergraph {k D : ℕ} (hk : 3 ≤ k) :
    (starHypergraph k D hk).IsLinear := by
  rw [isLinear_iff]
  intro e₁ he₁ e₂ he₂ hne
  rcases Finset.mem_image.mp he₁ with ⟨r₁, _, rfl⟩
  rcases Finset.mem_image.mp he₂ with ⟨r₂, _, rfl⟩
  have hrne : r₁ ≠ r₂ := fun h ↦ hne (congrArg (starEdge k D) h)
  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  rcases Finset.mem_inter.mp hv₁ with ⟨hv₁₁, hv₁₂⟩
  rcases Finset.mem_inter.mp hv₂ with ⟨hv₂₁, hv₂₂⟩
  rcases v₁ with ⟨⟩ | ⟨r₁', j₁'⟩
  · rcases v₂ with ⟨⟩ | ⟨r₂', j₂'⟩
    · rfl
    · exact (hrne ((mem_starEdge_inr.mp hv₂₁).symm.trans (mem_starEdge_inr.mp hv₂₂))).elim
  · exact (hrne ((mem_starEdge_inr.mp hv₁₁).symm.trans (mem_starEdge_inr.mp hv₁₂))).elim

private lemma maxDegree_starHypergraph {k D : ℕ} (hk : 3 ≤ k) (hD : 1 ≤ D) :
    (starHypergraph k D hk).maxDegree = D := by
  have hdeg_inl : (starHypergraph k D hk).degree (Sum.inl ()) = D := by
    have hinc : (starHypergraph k D hk).incEdges (Sum.inl ()) =
        (Finset.univ : Finset (Fin D)).image (starEdge k D) := by
      ext e
      simp only [mem_incEdges_iff, starHypergraph, Finset.mem_image, Finset.mem_univ, true_and,
        and_iff_left_iff_imp]
      rintro ⟨r, rfl⟩
      exact mem_starEdge_inl
    rw [degree_def, hinc, Finset.card_image_of_injective _ (starEdge_injective hk),
      Finset.card_univ, Fintype.card_fin]
  have hdeg_inr : ∀ r₀ j₀, (starHypergraph k D hk).degree (Sum.inr (r₀, j₀)) = 1 := fun r₀ j₀ ↦ by
    have hinc : (starHypergraph k D hk).incEdges (Sum.inr (r₀, j₀)) = {starEdge k D r₀} := by
      ext e
      simp only [mem_incEdges_iff, starHypergraph, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨r, rfl⟩, hm⟩; rw [mem_starEdge_inr.mp hm]
      · rintro rfl; exact ⟨⟨r₀, rfl⟩, mem_starEdge_inr.mpr rfl⟩
    rw [degree_def, hinc, Finset.card_singleton]
  refine le_antisymm ((starHypergraph k D hk).maxDegree_le_of_forall_degree_le fun v ↦ ?_) ?_
  · rcases v with ⟨⟩ | ⟨r₀, j₀⟩
    · exact hdeg_inl.le
    · rw [hdeg_inr]; exact hD
  · exact hdeg_inl.symm.trans_le ((starHypergraph k D hk).degree_le_maxDegree (Sum.inl ()))

/-- Sharpness of regularity (`∀ v, H.degree v = D`, standard axioms): for every `k ≥ 3`,
`D₀ : ℕ`, and `C, c : ℝ`, there exist `D ≥ max 2 D₀`, `n = m + 1 ≥ 1`, and a **linear**
`k`-uniform hypergraph `H` on `Fin (m + 1)` with `H.maxDegree = D` (not `D`-regular) such that
every matching `M ⊆ H.edges` leaves strictly more than
`C * (m + 1) * D ^ (-1/(k-1)) * (log D)^c` vertices uncovered. -/
theorem alonKimSpencer_sharpness_not_regular {k : ℕ} (hk : 3 ≤ k) (D₀ : ℕ) (C c : ℝ) :
    ∃ (D m : ℕ) (H : UniformHypergraph k (Fin (m + 1))),
      D₀ ≤ D ∧ 2 ≤ D ∧ H.IsLinear ∧ H.maxDegree = D ∧
        ∀ M : Finset (Finset (Fin (m + 1))),
          M ⊆ H.edges → (M : Set (Finset (Fin (m + 1)))).PairwiseDisjoint id →
            C * ((m + 1 : ℕ) : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c <
              (((m + 1 : ℕ) : ℝ) - (k : ℝ) * (#M : ℝ)) := by
  have hk_gt1 : (0 : ℝ) < ((k : ℝ) - 1)⁻¹ := by
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    exact inv_pos.mpr (sub_pos.mpr hk1)
  have hlim_nat : Tendsto (fun D : ℕ ↦ (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c)
      atTop (𝓝 0) :=
    (tendsto_rpow_neg_mul_log_rpow_zero (c := c) hk_gt1).comp tendsto_natCast_atTop_atTop
  have hlimC : Tendsto (fun D : ℕ ↦
      |C| * ((D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := |C|)).mul hlim_nat
  obtain ⟨D₁, hD₁⟩ :=
    (hlimC.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists_forall_of_atTop
  let D : ℕ := max (max D₀ 3) D₁
  have hD_D₀ : D₀ ≤ D := (le_max_left D₀ 3).trans (le_max_left _ D₁)
  have hD3 : 3 ≤ D := (le_max_right D₀ 3).trans (le_max_left _ D₁)
  have hD_D₁ : D₁ ≤ D := le_max_right _ D₁
  have hC_bound : C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c < 1 / 2 := by
    have hnn : 0 ≤ (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c := mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg D) _)
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))) c)
    calc C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c
        = C * ((D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) := by ring
      _ ≤ |C| * ((D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hnn
      _ < 1 / 2 := hD₁ D hD_D₁
  let H₀ := starHypergraph k D hk
  let m : ℕ := D * (k - 1)
  have hcard_eq : Fintype.card (StarV k D) = m + 1 := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, m]
    omega
  let φ : StarV k D ≃ Fin (m + 1) := (Fintype.equivFin (StarV k D)).trans (finCongr hcard_eq)
  let H : UniformHypergraph k (Fin (m + 1)) := H₀.mapEquiv φ
  have hm_eq : m + 1 = 1 + D * (k - 1) := by dsimp only [m]; omega
  have hlin : H.IsLinear := (isLinear_starHypergraph hk).mapEquiv φ
  have hmax : H.maxDegree = D :=
    (H₀.isoMapEquiv φ).maxDegree_eq.symm.trans (maxDegree_starHypergraph hk (by omega))
  refine ⟨D, m, H, hD_D₀, by omega, hlin, hmax, fun M hM hdisj ↦ ?_⟩
  have hM1 : #M ≤ 1 := by
    by_contra hgt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #M)
    rcases Finset.mem_image.mp (mem_mapEquiv_edges_iff.mp (hM he₁)) with ⟨r₁, _, hr₁⟩
    rcases Finset.mem_image.mp (mem_mapEquiv_edges_iff.mp (hM he₂)) with ⟨r₂, _, hr₂⟩
    have hv₁ : φ (Sum.inl ()) ∈ e₁ := by
      rcases Finset.mem_map.mp (hr₁ ▸ mem_starEdge_inl : Sum.inl () ∈ e₁.map φ.symm.toEmbedding)
        with ⟨w, hw, hw_eq⟩
      simpa [← hw_eq] using hw
    have hv₂ : φ (Sum.inl ()) ∈ e₂ := by
      rcases Finset.mem_map.mp (hr₂ ▸ mem_starEdge_inl : Sum.inl () ∈ e₂.map φ.symm.toEmbedding)
        with ⟨w, hw, hw_eq⟩
      simpa [← hw_eq] using hw
    exact Finset.disjoint_left.mp (hdisj he₁ he₂ hne) hv₁ hv₂
  obtain ⟨D', hD_eq⟩ : ∃ D', D = D' + 3 := ⟨D - 3, by omega⟩
  obtain ⟨k', hk_eq⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  have hk_sub : k - 1 = k' + 2 := by omega
  have hn_dec : m + 1 = (D' + 2) * (k' + 2) + (k' + 3) := by
    rw [hm_eq, hD_eq, hk_sub]
    ring
  have hle_nk : k ≤ m + 1 := by rw [hk_eq, hn_dec]; omega
  have hgap_nat : m + 1 ≤ 2 * (m + 1 - k) := by
    have hsub : m + 1 - k = (D' + 2) * (k' + 2) := by
      rw [hn_dec, hk_eq, Nat.add_sub_cancel]
    rw [hsub, hn_dec]
    nlinarith
  have hn_real_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hgap_half : (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) - (k : ℝ) * (#M : ℝ) := by
    have hnat_real : ((m + 1 : ℕ) : ℝ) ≤ 2 * (((m + 1 : ℕ) : ℝ) - (k : ℝ)) := by
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((2 * (m + 1 - k) : ℕ) : ℝ) := by exact_mod_cast hgap_nat
      rw [Nat.cast_mul, Nat.cast_sub hle_nk] at hcast
      push_cast at hcast ⊢
      exact hcast
    have hM_real : (#M : ℝ) ≤ 1 := by exact_mod_cast hM1
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  calc C * ((m + 1 : ℕ) : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c
      = (C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) * ((m + 1 : ℕ) : ℝ) := by ring
    _ < (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hC_bound hn_real_pos
    _ ≤ ((m + 1 : ℕ) : ℝ) - (k : ℝ) * (#M : ℝ) := hgap_half

end BaseAndSharpness

/-! ### 2. Alon–Kim–Spencer Theorem (1997, Theorems 1.1 & 2.1) -/

section AlonKimSpencerTheorem

/-- **Alon–Kim–Spencer Theorem** (N. Alon, J.-H. Kim, and J. Spencer, *Nearly perfect matchings
in regular simple hypergraphs*, *Israel J. Math.* 100 (1997), 171–187, Theorems 1.1 & 2.1):
for every `k ≥ 3`, there exist `D₀ ≥ 2` and `C, c ≥ 0` (depending only on `k`) such that every
strictly `D`-regular (`D ≥ D₀`) linear `k`-uniform hypergraph on `Fin n` admits a matching
`M ⊆ H.edges` leaving at most `C * n * D ^ (-1 / (k - 1)) * (log D) ^ c` vertices uncovered.
Proved unconditionally under standard Lean axioms via
`Combinatorics.LinearNibble.alonKimSpencer_regular_nearPerfectMatching_proof`. -/
theorem alonKimSpencer_regular_nearPerfectMatching (k : ℕ) (hk : 3 ≤ k) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ c : ℝ, 0 ≤ c ∧
          ∀ {n D : ℕ} (H : UniformHypergraph k (Fin n)),
            D₀ ≤ D → H.IsLinear → (∀ v : Fin n, H.degree v = D) →
              ∃ M : Finset (Finset (Fin n)),
                M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
                  ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                    C * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c :=
  Combinatorics.LinearNibble.alonKimSpencer_regular_nearPerfectMatching_proof k hk

end AlonKimSpencerTheorem

/-! ### 3. Finite-Type Lift and Slope-Cloning Regularization -/

section SlopeCloningAndCorollaries

private lemma degree_mapEquiv {k : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : UniformHypergraph k V) (φ : V ≃ W) (u : W) :
    (H.mapEquiv φ).degree u = H.degree (φ.symm u) := by
  have hEq := (H.isoMapEquiv φ).degree_eq (φ.symm u)
  simp only [isoMapEquiv_apply, Equiv.apply_symm_apply] at hEq
  exact hEq

private lemma matching_mapEquiv_back {k : ℕ} {V W : Type*}
    (φ : V ≃ W) (H : UniformHypergraph k V)
    {M' : Finset (Finset W)} (hM' : M' ⊆ (H.mapEquiv φ).edges)
    (hdisj' : (M' : Set (Finset W)).PairwiseDisjoint id) :
    ∃ M : Finset (Finset V),
      M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧ #M = #M' := by
  classical
  let emb : Finset W ↪ Finset V := (Finset.mapEmbedding φ.symm.toEmbedding).toEmbedding
  refine ⟨M'.map emb, fun e he ↦ ?_, ?_, Finset.card_map emb⟩
  · rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩
    exact mem_mapEquiv_edges_iff.mp (hM' hf)
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨f₁, hf₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨f₂, hf₂, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    dsimp only [id, emb] at hv₁ hv₂
    rcases Finset.mem_map.mp hv₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_map.mp hv₂ with ⟨u₂, hu₂, hu₂_eq⟩
    obtain rfl := φ.symm.injective hu₂_eq
    exact Finset.disjoint_left.mp (hdisj' hf₁ hf₂ fun hEq ↦ hne (congrArg emb hEq)) hu₁ hu₂

/-- Universe-polymorphic Alon–Kim–Spencer near-perfect-matching bound on arbitrary finite vertex
types `V : Type u`. -/
theorem alonKimSpencer_regular_nearPerfectMatching_fintype.{u} (k : ℕ) (hk : 3 ≤ k) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ c : ℝ, 0 ≤ c ∧
          ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) {D : ℕ},
            D₀ ≤ D → H.IsLinear → (∀ v : V, H.degree v = D) →
              ∃ M : Finset (Finset V),
                M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
                  ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                    C * (Fintype.card V : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                      (Real.log (D : ℝ)) ^ c ∧
                  (#(Finset.univ \ M.biUnion id) : ℝ) ≤
                    C * (Fintype.card V : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                      (Real.log (D : ℝ)) ^ c := by
  obtain ⟨D₀, hD₀, C, hC, c, hc, hAKS⟩ := alonKimSpencer_regular_nearPerfectMatching k hk
  refine ⟨D₀, hD₀, C, hC, c, hc, fun {V} _ _ H {D} hD hlin hreg ↦ ?_⟩
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hreg' : ∀ u : Fin (Fintype.card V), (H.mapEquiv φ).degree u = D := fun u ↦ by
    rw [degree_mapEquiv H φ u]
    exact hreg (φ.symm u)
  obtain ⟨M', hM', hdisj', hbound⟩ := hAKS (H.mapEquiv φ) hD (hlin.mapEquiv φ) hreg'
  obtain ⟨M, hM, hdisj, hcardM⟩ := matching_mapEquiv_back φ H hM' hdisj'
  have hmain : ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
      C * (Fintype.card V : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c := by
    rw [hcardM]; exact hbound
  have hsdiff_eq : (#(Finset.univ \ M.biUnion id) : ℝ) =
      (Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ) := by
    rw [card_sdiff_biUnion_of_pairwiseDisjoint hM hdisj,
      Nat.cast_sub (mul_card_le_card_of_pairwiseDisjoint hM hdisj), Nat.cast_mul]
  exact ⟨M, hM, hdisj, hmain, hsdiff_eq ▸ hmain⟩

/-- **Near-regular Alon–Kim–Spencer bound via `Fin D × ZMod q` slope-cloning regularization**:
for every `k ≥ 3`, there exist `A ≥ 1` and `θ₀ ∈ (0, 1)` such that for every `θ ∈ (0, θ₀)`
there exists `a₀ ≥ 10` such that any linear `k`-uniform hypergraph `H` on a finite type `V` with
`(1 - ε) * a ≤ H.degree v ≤ (1 + ε) * a` (`a ≥ a₀`, `ε ≥ 0`, `1 ≤ B ≤ a ^ (1/(k-1))`,
`B * ε ≤ 1`) has a matching leaving at most `|V| * B ^ (-1 + θ) * (log a) ^ A` vertices
uncovered. -/
theorem alonKimSpencer_nearRegular_nearPerfectMatching.{u} (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < θ₀ →
          ∃ a₀ : ℝ, 10 ≤ a₀ ∧
            ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B →
              B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
              ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
                H.IsLinear →
                (∀ v : V,
                  (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) →
                ∃ M : Finset (Finset V),
                  M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
                    ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                      (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    (#(Finset.univ \ M.biUnion id) : ℝ) ≤
                      (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    (1 - B ^ (-1 + θ) * (Real.log a) ^ A) * (Fintype.card V : ℝ) / (k : ℝ) ≤
                      (#M : ℝ) :=
  gouldKelly_nearPerfectMatching_fintype.{u} k hk (gouldKelly_nearPerfectMatching k)

/-- Unconditional proof of `TauCeti.UniformHypergraph.GouldKellyNearPerfectMatchingHypothesis`
from `gouldKelly_nearPerfectMatching` via `Fin D × ZMod q` slope-cloning regularization under
standard Lean axioms. -/
theorem gouldKellyNearPerfectMatchingHypothesis (k : ℕ) :
    GouldKellyNearPerfectMatchingHypothesis k :=
  gouldKelly_nearPerfectMatching k

end SlopeCloningAndCorollaries

end TauCeti.UniformHypergraph

namespace Hypergraph

section AlonKimSpencerCorollaries

/-- Universe-polymorphic Alon–Kim–Spencer near-perfect-matching theorem for strictly `D`-regular
(`D ≥ D₀`) linear `k`-uniform (`k ≥ 3`) set-based `Hypergraph V` with `V(H).Finite`. -/
theorem alonKimSpencer_regular_nearPerfectMatching.{u} (k : ℕ) (hk : 3 ≤ k) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ c : ℝ, 0 ≤ c ∧
          ∀ {V : Type u} (H : Hypergraph V) {D : ℕ},
            V(H).Finite → H.IsUniform k → H.IsLinear → D₀ ≤ D →
              (∀ v ∈ V(H), H.degree v = D) →
              ∃ M : Set (Set V),
                M ⊆ E(H) ∧ M.Pairwise Disjoint ∧
                  ((V(H).ncard : ℝ) - (k : ℝ) * (M.ncard : ℝ)) ≤
                    C * (V(H).ncard : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                      (Real.log (D : ℝ)) ^ c ∧
                  ((V(H) \ ⋃₀ M).ncard : ℝ) ≤
                    C * (V(H).ncard : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                      (Real.log (D : ℝ)) ^ c := by
  obtain ⟨D₀, hD₀, C, hC, c, hc, haks⟩ :=
    TauCeti.UniformHypergraph.alonKimSpencer_regular_nearPerfectMatching_fintype.{u} k hk
  refine ⟨D₀, hD₀, C, hC, c, hc, fun {V} H {D} hV hu hlin hD hdeg ↦ ?_⟩
  classical
  have hfinU : Finite ↥V(H) := hV.to_subtype
  let _ : Fintype ↥V(H) := Fintype.ofFinite ↥V(H)
  let liftSet : Finset ↥V(H) → Set V := fun s ↦ Subtype.val '' (s : Set ↥V(H))
  have hlift_inj : Function.Injective liftSet := fun s₁ s₂ hEq ↦
    Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective hEq)
  let H₀ : TauCeti.UniformHypergraph k ↥V(H) :=
    { edges := Finset.univ.filter fun s : Finset ↥V(H) ↦ liftSet s ∈ E(H)
      edge_card := fun s hs ↦ by
        rw [← hu.ncard_eq (Finset.mem_filter.mp hs).2,
          Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] }
  have hH₀_lin : H₀.IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff]
    intro s₁ hs₁ s₂ hs₂ hne
    refine Finset.card_le_one.mpr fun x hx y hy ↦ Subtype.ext ?_
    rw [Finset.mem_inter] at hx hy
    exact (hlin.inter_subsingleton (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2
      fun hEq ↦ hne (hlift_inj hEq))
      ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩ ⟨⟨y, hy.1, rfl⟩, ⟨y, hy.2, rfl⟩⟩
  have hH₀_deg : ∀ v : ↥V(H), H₀.degree v = D := fun v ↦ by
    have himg : H.incEdges v.1 = liftSet '' (H₀.incEdges v : Set (Finset ↥V(H))) := by
      ext e
      simp only [mem_incEdges_iff, Set.mem_image, Finset.mem_coe,
        TauCeti.UniformHypergraph.mem_incEdges_iff, H₀, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨he, hv⟩
        let s : Finset ↥V(H) := (Set.toFinite (Subtype.val ⁻¹' e)).toFinset
        have hs_lift : liftSet s = e := by
          ext x
          simp only [liftSet, s, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset,
            Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨H.mem_vertexSet_of_mem_edgeSet he hx, hx⟩⟩
        exact ⟨s, ⟨hs_lift.symm ▸ he, by simpa [s] using hv⟩, hs_lift⟩
      · rintro ⟨s, ⟨hsE, hvs⟩, rfl⟩
        exact ⟨hsE, Set.mem_image_of_mem Subtype.val hvs⟩
    rw [← hdeg v.1 v.2, degree_def, himg, Set.ncard_image_of_injective _ hlift_inj,
      Set.ncard_coe_finset, TauCeti.UniformHypergraph.degree_def]
  obtain ⟨M₀, hM₀, hdisj₀, hmain₀, hsdiff₀⟩ := haks H₀ hD hH₀_lin hH₀_deg
  have hcardV : Fintype.card ↥V(H) = V(H).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let M : Set (Set V) := liftSet '' (M₀ : Set (Finset ↥V(H)))
  have hM : M ⊆ E(H) := by rintro e ⟨s, hs, rfl⟩; exact (Finset.mem_filter.mp (hM₀ hs)).2
  have hdisj : M.Pairwise Disjoint := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
    refine Set.disjoint_left.mpr fun x ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩ ↦ ?_
    obtain rfl := Subtype.ext (h₁.trans h₂.symm)
    exact Finset.disjoint_left.mp (hdisj₀ hs₁ hs₂ fun hEq ↦ hne (congrArg liftSet hEq)) hv₁ hv₂
  have hM_card : M.ncard = #M₀ := by
    rw [Set.ncard_image_of_injective _ hlift_inj, Set.ncard_coe_finset]
  have hsdiff_set : V(H) \ ⋃₀ M = liftSet (Finset.univ \ M₀.biUnion id) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_sUnion, liftSet, Set.mem_image, Finset.mem_coe,
      Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, id_eq, true_and, not_exists,
      not_and, M]
    constructor
    · rintro ⟨hxV, hnot⟩
      exact ⟨⟨x, hxV⟩, fun s hs hxs ↦ hnot (liftSet s) ⟨s, hs, rfl⟩ ⟨⟨x, hxV⟩, hxs, rfl⟩, rfl⟩
    · rintro ⟨⟨y, hyV⟩, hnot, rfl⟩
      refine ⟨hyV, ?_⟩
      rintro _ ⟨s, hs, rfl⟩ ⟨⟨z, hzV⟩, hzs, hzy⟩
      obtain rfl : z = y := hzy
      exact hnot s hs (by convert hzs)
  have hsdiff_card : (V(H) \ ⋃₀ M).ncard = #(Finset.univ \ M₀.biUnion id) := by
    rw [hsdiff_set, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  rw [hcardV] at hmain₀ hsdiff₀
  rw [← hM_card] at hmain₀
  rw [← hsdiff_card] at hsdiff₀
  exact ⟨M, hM, hdisj, hmain₀, hsdiff₀⟩

/-- Unconditional universe-polymorphic near-regular near-perfect-matching bound for set-based
`Hypergraph V` with `V(H).Finite`, `H.IsUniform k` (`k ≥ 3`), `H.IsLinear`, and `(1 ± ε)a`
degree bounds. -/
theorem alonKimSpencer_nearRegular_nearPerfectMatching.{u} (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < θ₀ →
          ∃ a₀ : ℝ, 10 ≤ a₀ ∧
            ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B →
              B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
              ∀ {V : Type u} (H : Hypergraph V),
                V(H).Finite → H.IsUniform k → H.IsLinear →
                (∀ v ∈ V(H),
                  (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) →
                ∃ M : Set (Set V),
                  M ⊆ E(H) ∧ M.Pairwise Disjoint ∧
                    ((V(H).ncard : ℝ) - (k : ℝ) * (M.ncard : ℝ)) ≤
                      (V(H).ncard : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    ((V(H) \ ⋃₀ M).ncard : ℝ) ≤
                      (V(H).ncard : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    (1 - B ^ (-1 + θ) * (Real.log a) ^ A) * (V(H).ncard : ℝ) / (k : ℝ) ≤
                      (M.ncard : ℝ) :=
  gouldKelly_nearPerfectMatching.{u} k hk
    (TauCeti.UniformHypergraph.gouldKellyNearPerfectMatchingHypothesis k)

end AlonKimSpencerCorollaries

end Hypergraph
