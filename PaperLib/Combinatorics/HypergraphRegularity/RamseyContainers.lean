module

public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.HypergraphRegularity.MultiContainers
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraph Copy-Containers and Sparse Random Hypergraph Ramsey 1-Statement

This module applies the (under standard Lean axioms) Balogh–Morris–Samotij hypergraph container
theorem
(`TauCeti.UniformHypergraph.bms_hypergraph_container`) together with deterministic multicolor
uniform hypergraph Ramsey supersaturation (`Finset.exists_isHypergraphRamsey`) and the
Nenadov–Steger Bernoulli union bound to prove the sparse random hypergraph Ramsey 1-statement
above `C * n ^ (-(1 / m))`.

## Main declarations

- `TauCeti.UniformHypergraph.tendsto_ramsey_bernoulli_of_density`: proved in Lean with standard
  axioms, sparse random
  hypergraph Ramsey 1-statement for any finite `k`-uniform hypergraph `F` (`2 ≤ k`, `2 ≤ q`,
  maximum degree `≥ 2`) and any upper bound `m` on the `k`-density ratios of `F`.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Elementary binomial, real-analysis, and Bernoulli helpers -/

section Helpers

private lemma pow_le_two_pow_mul_factorial_mul_choose {v n : ℕ} (hvn : 2 * v ≤ n) :
    (n : ℝ) ^ v ≤ (2 : ℝ) ^ v * (v.factorial : ℝ) * (n.choose v : ℝ) := by
  have hnat : n ^ v ≤ 2 ^ v * (v.factorial * n.choose v) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc n ^ v
        = ∏ _i ∈ range v, n := by rw [prod_const, card_range]
      _ ≤ ∏ i ∈ range v, (2 * (n - i)) :=
          prod_le_prod fun i hi ↦ by
            have hlt : i < v := mem_range.mp hi
            omega
      _ = 2 ^ v * ∏ i ∈ range v, (n - i) := by
          rw [prod_mul_distrib, prod_const, card_range]
  have hcast : (n : ℝ) ^ v ≤ (2 : ℝ) ^ v * ((v.factorial : ℝ) * (n.choose v : ℝ)) := by
    exact_mod_cast hnat
  linarith

private lemma choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := by
  calc n.choose k
      ≤ k.factorial * n.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

private lemma card_powersetCard_filter_subset {n a b : ℕ} {s : Finset (Fin n)}
    (hs : #s = a) (hab : a ≤ b) :
    #(((univ : Finset (Fin n)).powersetCard b).filter (s ⊆ ·)) = (n - a).choose (b - a) := by
  have hbij : #(((univ : Finset (Fin n)).powersetCard b).filter (s ⊆ ·)) =
      #(((univ : Finset (Fin n)) \ s).powersetCard (b - a)) := by
    refine card_bij (fun W _ ↦ W \ s) ?_ ?_ ?_
    · intro W hW
      rcases mem_filter.mp hW with ⟨hWc, hsW⟩
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ W) Subset.rfl, ?_⟩
      rw [card_sdiff_of_subset hsW, (mem_powersetCard.mp hWc).2, hs]
    · intro W₁ hW₁ W₂ hW₂ hEq
      rw [← union_sdiff_of_subset (mem_filter.mp hW₁).2,
        ← union_sdiff_of_subset (mem_filter.mp hW₂).2, hEq]
    · intro A hA
      rcases mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
      have hdisj : Disjoint s A := Disjoint.mono_right hAsub disjoint_sdiff_self_right
      refine ⟨s ∪ A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        subset_union_left⟩, union_sdiff_cancel_left hdisj⟩
      rw [card_union_of_disjoint hdisj, hs, hAcard, Nat.add_sub_cancel' hab]
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ s), card_univ,
    Fintype.card_fin, hs]

private lemma sum_bernoulliWeight_filter_subset_disjoint {α : Type*} [DecidableEq α]
    (p : ℝ) {F B U : Finset α} (hBF : B ⊆ F) (hUF : U ⊆ F) (hBU : Disjoint B U) :
    ∑ A ∈ F.powerset with B ⊆ A ∧ Disjoint U A, Finset.bernoulliWeight p F A =
      p ^ #B * (1 - p) ^ #U := by
  let R := F \ (B ∪ U)
  have hdisj_BR : Disjoint B R :=
    disjoint_left.mpr fun x hxB hxR ↦ (mem_sdiff.mp hxR).2 (mem_union_left _ hxB)
  have hdisj_UR : Disjoint U R :=
    disjoint_left.mpr fun x hxU hxR ↦ (mem_sdiff.mp hxR).2 (mem_union_right _ hxU)
  have hbij : ∑ A ∈ F.powerset with B ⊆ A ∧ Disjoint U A, Finset.bernoulliWeight p F A =
      ∑ C ∈ R.powerset, Finset.bernoulliWeight p F (B ∪ C) := by
    refine sum_bij (fun A _ ↦ A \ B) ?_ ?_ ?_ ?_
    · intro A hA
      rcases mem_filter.mp hA with ⟨hAF, _, hUA⟩
      refine mem_powerset.mpr fun x hx ↦ ?_
      rcases mem_sdiff.mp hx with ⟨hxA, hxB⟩
      refine mem_sdiff.mpr ⟨mem_powerset.mp hAF hxA, fun hxBU ↦ ?_⟩
      rcases mem_union.mp hxBU with hxB' | hxU
      · exact hxB hxB'
      · exact disjoint_left.mp hUA hxU hxA
    · intro A₁ hA₁ A₂ hA₂ hEq
      rw [← union_sdiff_of_subset (mem_filter.mp hA₁).2.1,
        ← union_sdiff_of_subset (mem_filter.mp hA₂).2.1, hEq]
    · intro C hC
      have hCR : C ⊆ R := mem_powerset.mp hC
      have hBC_F : B ∪ C ⊆ F := union_subset hBF (hCR.trans sdiff_subset)
      have hU_BC : Disjoint U (B ∪ C) :=
        disjoint_union_right.mpr ⟨hBU.symm, Disjoint.mono_right hCR hdisj_UR⟩
      refine ⟨B ∪ C, mem_filter.mpr ⟨mem_powerset.mpr hBC_F, subset_union_left, hU_BC⟩,
        union_sdiff_cancel_left (Disjoint.mono_right hCR hdisj_BR)⟩
    · intro A hA
      rw [union_sdiff_of_subset (mem_filter.mp hA).2.1]
  have hterm : ∀ C ∈ R.powerset,
      Finset.bernoulliWeight p F (B ∪ C) =
        p ^ #B * (1 - p) ^ #U * Finset.bernoulliWeight p R C := fun C hC ↦ by
    have hCR : C ⊆ R := mem_powerset.mp hC
    have hdisj_BC : Disjoint B C := Disjoint.mono_right hCR hdisj_BR
    have hsdiff : F \ (B ∪ C) = U ∪ (R \ C) := by
      ext x
      simp only [R, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxF, hxBC⟩
        by_cases hxU : x ∈ U
        · exact Or.inl hxU
        · refine Or.inr ⟨⟨hxF, fun h ↦ ?_⟩, fun hxC ↦ hxBC (Or.inr hxC)⟩
          rcases h with hxB | hxU'
          · exact hxBC (Or.inl hxB)
          · exact hxU hxU'
      · rintro (hxU | ⟨⟨hxF, hxBU⟩, hxC⟩)
        · refine ⟨hUF hxU, fun h ↦ ?_⟩
          rcases h with hxB | hxC
          · exact disjoint_left.mp hBU hxB hxU
          · exact disjoint_left.mp hdisj_UR hxU (hCR hxC)
        · refine ⟨hxF, fun h ↦ ?_⟩
          rcases h with hxB | hxC'
          · exact hxBU (Or.inl hxB)
          · exact hxC hxC'
    have hdisj_U_RC : Disjoint U (R \ C) := Disjoint.mono_right sdiff_subset hdisj_UR
    rw [Finset.bernoulliWeight_def, Finset.bernoulliWeight_def, hsdiff,
      card_union_of_disjoint hdisj_BC, card_union_of_disjoint hdisj_U_RC, pow_add, pow_add]
    ring
  rw [hbij, sum_congr rfl hterm, ← mul_sum, Finset.sum_bernoulliWeight_powerset, mul_one]

private lemma sum_powerset_pow {α : Type*} (F : Finset α) (θ : ℝ) :
    ∑ T ∈ F.powerset, θ ^ #T = (1 + θ) ^ #F := by
  calc ∑ T ∈ F.powerset, θ ^ #T
      = ∑ k ∈ range (#F + 1), (#F).choose k • θ ^ k :=
        sum_powerset_apply_card (fun k ↦ θ ^ k)
    _ = (θ + 1) ^ #F := by
        rw [add_pow]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [one_pow, mul_one, nsmul_eq_mul, mul_comm]
    _ = (1 + θ) ^ #F := by rw [add_comm]

private lemma sum_powersetLe_pow_le_exp {α : Type*} (F : Finset α) (r : ℕ) {p θ : ℝ}
    (hp : 0 < p) (hθ : 0 < θ) (hθp : θ ≤ p) (hr : (r : ℝ) ≤ θ * (#F : ℝ)) :
    ∑ T ∈ F.powerset.filter (fun T ↦ #T ≤ r), p ^ #T ≤
      Real.exp (θ * (1 + Real.log (p / θ)) * (#F : ℝ)) := by
  have hratio_ge1 : (1 : ℝ) ≤ p / θ := (one_le_div hθ).mpr hθp
  have hlog_nn : 0 ≤ Real.log (p / θ) := Real.log_nonneg hratio_ge1
  have hterm : ∀ T ∈ F.powerset.filter (fun T ↦ #T ≤ r),
      p ^ #T ≤ (p / θ) ^ r * θ ^ #T := fun T hT ↦ by
    have hcard : #T ≤ r := (mem_filter.mp hT).2
    have hpow : (p / θ) ^ #T ≤ (p / θ) ^ r := pow_le_pow_right₀ hratio_ge1 hcard
    have hmul := mul_le_mul_of_nonneg_right hpow (pow_nonneg hθ.le #T)
    have hlhs : (p / θ) ^ #T * θ ^ #T = p ^ #T := by
      rw [← mul_pow, div_mul_cancel₀ _ hθ.ne']
    rwa [hlhs] at hmul
  have hsum1 : ∑ T ∈ F.powerset.filter (fun T ↦ #T ≤ r), p ^ #T ≤
      (p / θ) ^ r * (1 + θ) ^ #F := by
    calc ∑ T ∈ F.powerset.filter (fun T ↦ #T ≤ r), p ^ #T
        ≤ ∑ T ∈ F.powerset.filter (fun T ↦ #T ≤ r), (p / θ) ^ r * θ ^ #T := sum_le_sum hterm
      _ = (p / θ) ^ r * ∑ T ∈ F.powerset.filter (fun T ↦ #T ≤ r), θ ^ #T := (mul_sum _ _ _).symm
      _ ≤ (p / θ) ^ r * ∑ T ∈ F.powerset, θ ^ #T :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ pow_nonneg hθ.le _)
            (pow_nonneg (div_nonneg hp.le hθ.le) _)
      _ = (p / θ) ^ r * (1 + θ) ^ #F := by rw [sum_powerset_pow]
  have hpow1 : (p / θ) ^ r ≤ Real.exp (θ * (#F : ℝ) * Real.log (p / θ)) := by
    calc (p / θ) ^ r
        = (Real.exp (Real.log (p / θ))) ^ r := by rw [Real.exp_log (div_pos hp hθ)]
      _ = Real.exp ((r : ℝ) * Real.log (p / θ)) := (Real.exp_nat_mul _ r).symm
      _ ≤ Real.exp (θ * (#F : ℝ) * Real.log (p / θ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr hlog_nn)
  have hpow2 : (1 + θ) ^ #F ≤ Real.exp ((#F : ℝ) * θ) := by
    calc (1 + θ) ^ #F
        ≤ (Real.exp θ) ^ #F :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp θ]) #F
      _ = Real.exp ((#F : ℝ) * θ) := (Real.exp_nat_mul θ #F).symm
  calc ∑ T ∈ F.powerset.filter (fun T ↦ #T ≤ r), p ^ #T
      ≤ (p / θ) ^ r * (1 + θ) ^ #F := hsum1
    _ ≤ Real.exp (θ * (#F : ℝ) * Real.log (p / θ)) * Real.exp ((#F : ℝ) * θ) :=
        mul_le_mul hpow1 hpow2 (pow_nonneg (by linarith) _) (Real.exp_nonneg _)
    _ = Real.exp (θ * (1 + Real.log (p / θ)) * (#F : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma mul_one_add_log_inv_le {x : ℝ} (hx0 : 0 < x) :
    x * (1 + Real.log (1 / x)) ≤ 2 * Real.sqrt x := by
  have hy : 0 < 1 / x := div_pos zero_lt_one hx0
  have hsq_pos : 0 < Real.sqrt (1 / x) := Real.sqrt_pos.mpr hy
  have hlog : Real.log (1 / x) ≤ 2 * Real.sqrt (1 / x) - 2 := by
    have hmul : Real.sqrt (1 / x) * Real.sqrt (1 / x) = 1 / x := Real.mul_self_sqrt hy.le
    have hle : Real.log (Real.sqrt (1 / x)) ≤ Real.sqrt (1 / x) - 1 :=
      Real.log_le_sub_one_of_pos hsq_pos
    calc Real.log (1 / x)
        = Real.log (Real.sqrt (1 / x) * Real.sqrt (1 / x)) := by rw [hmul]
      _ = Real.log (Real.sqrt (1 / x)) + Real.log (Real.sqrt (1 / x)) :=
          Real.log_mul hsq_pos.ne' hsq_pos.ne'
      _ ≤ 2 * Real.sqrt (1 / x) - 2 := by linarith
  have hstep : 1 + Real.log (1 / x) ≤ 2 * Real.sqrt (1 / x) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep hx0.le
  have hsimp : x * (2 * Real.sqrt (1 / x)) = 2 * Real.sqrt x := by
    have hs : Real.sqrt (1 / x) = 1 / Real.sqrt x := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    rw [hs]
    have hsx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    field_simp [hsx_ne]
    nlinarith [hsqx]
  exact hmul.trans_eq hsimp

end Helpers

/-! ### 2. Copy-hypergraph `copyHypergraph F n` and codegree bounds -/

section CopyHypergraph

private abbrev CompleteEdge (k n : ℕ) : Type :=
  {e : Finset (Fin n) // e ∈ (complete k (Fin n)).edges}

private def copyEdges {k v : ℕ} (F : UniformHypergraph k (Fin v)) (n : ℕ)
    (φ : Fin v ↪ Fin n) : Finset (CompleteEdge k n) :=
  F.edges.attach.image fun e ↦
    ⟨e.1.image φ, mem_edges_complete.mpr (by
      rw [card_image_of_injective _ φ.injective, F.edge_card e.1 e.2])⟩

private lemma card_copyEdges {k v : ℕ} (F : UniformHypergraph k (Fin v)) (n : ℕ)
    (φ : Fin v ↪ Fin n) : #(copyEdges F n φ) = #F.edges := by
  unfold copyEdges
  rw [card_image_of_injective, card_attach]
  intro e₁ e₂ hEq
  have hval : e₁.1.image φ = e₂.1.image φ := congrArg Subtype.val hEq
  exact Subtype.ext (Finset.image_injective φ.injective hval)

private noncomputable def copyHypergraph {k v : ℕ} (F : UniformHypergraph k (Fin v)) (n : ℕ) :
    UniformHypergraph (#F.edges) (CompleteEdge k n) where
  edges := (univ : Finset (Fin v ↪ Fin n)).image (copyEdges F n)
  edge_card E hE := by
    rcases mem_image.mp hE with ⟨φ, _, rfl⟩
    exact card_copyEdges F n φ

private lemma biUnion_copyEdges_eq {k v : ℕ} {F : UniformHypergraph k (Fin v)}
    (hact : F.edges.biUnion id = univ) (n : ℕ) (φ : Fin v ↪ Fin n) :
    (copyEdges F n φ).biUnion Subtype.val = univ.image φ := by
  ext x
  simp only [copyEdges, mem_biUnion, mem_image, mem_attach, true_and, mem_univ]
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, hx⟩
    rcases mem_image.mp hx with ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    have hu : u ∈ F.edges.biUnion id := by rw [hact]; exact mem_univ u
    rcases mem_biUnion.mp hu with ⟨e, he, hue⟩
    exact ⟨_, ⟨⟨e, he⟩, rfl⟩, mem_image.mpr ⟨u, hue, rfl⟩⟩

private lemma card_biUnion_edge_copyHypergraph {k v : ℕ} {F : UniformHypergraph k (Fin v)}
    (hact : F.edges.biUnion id = univ) {n : ℕ} {E : Finset (CompleteEdge k n)}
    (hE : E ∈ (copyHypergraph F n).edges) : #(E.biUnion Subtype.val) = v := by
  rcases mem_image.mp hE with ⟨φ, _, rfl⟩
  rw [biUnion_copyEdges_eq hact n φ, card_image_of_injective _ φ.injective,
    card_univ, Fintype.card_fin]

private lemma choose_le_card_edges_copyHypergraph {k v : ℕ} {F : UniformHypergraph k (Fin v)}
    (hact : F.edges.biUnion id = univ) (n : ℕ) :
    n.choose v ≤ #(copyHypergraph F n).edges := by
  have hsurj : (univ : Finset (Fin n)).powersetCard v ⊆
      (copyHypergraph F n).edges.image (fun E ↦ E.biUnion Subtype.val) := by
    intro W hW
    have hWcard : #W = v := (mem_powersetCard.mp hW).2
    let eW : Fin v ≃ ↥W := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hWcard])).symm
    let φ : Fin v ↪ Fin n := eW.toEmbedding.trans (Function.Embedding.subtype _)
    refine mem_image.mpr ⟨copyEdges F n φ, mem_image.mpr ⟨φ, mem_univ φ, rfl⟩, ?_⟩
    rw [biUnion_copyEdges_eq hact n φ]
    ext x
    simp only [mem_image, mem_univ, true_and, φ, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eW i).2, fun hx ↦ ⟨eW.symm ⟨x, hx⟩, by simp⟩⟩
  calc n.choose v
      = #((univ : Finset (Fin n)).powersetCard v) := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
    _ ≤ #((copyHypergraph F n).edges.image (fun E ↦ E.biUnion Subtype.val)) :=
        card_le_card hsurj
    _ ≤ #(copyHypergraph F n).edges := card_image_le

private lemma card_edges_copyHypergraph_le {k v : ℕ} (F : UniformHypergraph k (Fin v)) (n : ℕ) :
    #(copyHypergraph F n).edges ≤ v.factorial * n.choose v := by
  calc #(copyHypergraph F n).edges
      ≤ Fintype.card (Fin v ↪ Fin n) := card_image_le.trans_eq card_univ
    _ = n.descFactorial v := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    _ = v.factorial * n.choose v := Nat.descFactorial_eq_factorial_mul_choose n v

private lemma isWeakIndep_copyHypergraph_iff {k v n : ℕ} {F : UniformHypergraph k (Fin v)}
    {I : Finset (CompleteEdge k n)} :
    (copyHypergraph F n).IsWeakIndep I ↔
      ¬ ∃ f : Fin v → Fin n, Function.Injective f ∧
        ∀ e ∈ F.edges, e.image f ∈ I.image Subtype.val := by
  rw [isWeakIndep_iff]
  constructor
  · rintro hI ⟨f, hfinj, hf⟩
    let φ : Fin v ↪ Fin n := ⟨f, hfinj⟩
    refine hI (copyEdges F n φ) (mem_image.mpr ⟨φ, mem_univ φ, rfl⟩) fun x hx ↦ ?_
    rcases mem_image.mp hx with ⟨e, _, rfl⟩
    rcases mem_image.mp (hf e.1 e.2) with ⟨y, hyI, hyEq⟩
    have hEq : y = ⟨e.1.image φ, mem_edges_complete.mpr (by
        rw [card_image_of_injective _ φ.injective, F.edge_card e.1 e.2])⟩ := Subtype.ext hyEq
    exact hEq ▸ hyI
  · intro hno E hE hEI
    rcases mem_image.mp hE with ⟨φ, _, rfl⟩
    refine hno ⟨φ, φ.injective, fun e he ↦ ?_⟩
    have hmem : (⟨e.image φ, mem_edges_complete.mpr (by
        rw [card_image_of_injective _ φ.injective, F.edge_card e he])⟩ : CompleteEdge k n) ∈
        copyEdges F n φ :=
      mem_image.mpr ⟨⟨e, he⟩, mem_attach _ _, rfl⟩
    exact mem_image.mpr ⟨_, hEI hmem, rfl⟩

private lemma k_add_one_le_biUnion_of_two_le {k : ℕ} {U : Type*} [DecidableEq U]
    {F : UniformHypergraph k U} {E' : Finset (Finset U)}
    (hsub : E' ⊆ F.edges) (h2 : 2 ≤ #E') : k + 1 ≤ #(E'.biUnion id) := by
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp (by omega : 1 < #E')
  have hc₁ : #e₁ = k := F.edge_card e₁ (hsub he₁)
  have hc₂ : #e₂ = k := F.edge_card e₂ (hsub he₂)
  have hnot_sub : ¬ e₂ ⊆ e₁ := fun h ↦ hne (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨x, hx₂, hx₁⟩ := not_subset.mp hnot_sub
  have hins : insert x e₁ ⊆ E'.biUnion id := fun y hy ↦ by
    rcases mem_insert.mp hy with rfl | hy₁
    · exact mem_biUnion.mpr ⟨e₂, he₂, hx₂⟩
    · exact mem_biUnion.mpr ⟨e₁, he₁, hy₁⟩
  calc k + 1 = #(insert x e₁) := by rw [card_insert_of_notMem hx₁, hc₁]
    _ ≤ #(E'.biUnion id) := card_le_card hins

private lemma codegree_copyHypergraph_nat_le {k v n ℓ : ℕ} {F : UniformHypergraph k (Fin v)}
    (hv1 : 1 ≤ v) (T : Finset (CompleteEdge k n)) (hT : #T = ℓ) :
    (copyHypergraph F n).codegree T ≤
      ∑ E' ∈ F.edges.powersetCard ℓ, v ^ v * n ^ (v - #(E'.biUnion id)) := by
  classical
  rw [codegree_def]
  let Φ := (univ : Finset (Fin v ↪ Fin n)).filter fun φ ↦ T ⊆ copyEdges F n φ
  have hsub_img : (copyHypergraph F n).edges.filter (T ⊆ ·) ⊆ Φ.image (copyEdges F n) := by
    intro E hE
    rcases mem_filter.mp hE with ⟨hEmem, hTE⟩
    rcases mem_image.mp hEmem with ⟨φ, _, rfl⟩
    exact mem_image.mpr ⟨φ, mem_filter.mpr ⟨mem_univ φ, hTE⟩, rfl⟩
  let W := T.biUnion Subtype.val
  let Fiber (E' : Finset (Finset (Fin v))) : Finset (Fin v ↪ Fin n) :=
    Φ.filter fun φ ↦ (E'.biUnion id).image φ = W
  have hΦ_sub : Φ ⊆ (F.edges.powersetCard ℓ).biUnion Fiber := by
    intro φ hφ
    have hTφ : T ⊆ copyEdges F n φ := (mem_filter.mp hφ).2
    let E' := F.edges.filter fun e ↦ e.image φ ∈ T.image Subtype.val
    have hE'sub : E' ⊆ F.edges := filter_subset _ _
    have hE'img : E'.image (fun e ↦ e.image φ) = T.image Subtype.val := by
      ext s
      simp only [E', mem_image, mem_filter]
      constructor
      · rintro ⟨e, ⟨_, hs⟩, rfl⟩; exact hs
      · rintro ⟨t, htT, rfl⟩
        rcases mem_image.mp (hTφ htT) with ⟨e, _, heEq⟩
        have hval : e.1.image φ = t.1 := congrArg Subtype.val heEq
        exact ⟨e.1, ⟨e.2, ⟨t, htT, hval.symm⟩⟩, hval⟩
    have hE'card : #E' = ℓ := by
      have hinj : Set.InjOn (fun e : Finset (Fin v) ↦ e.image φ) (E' : Set (Finset (Fin v))) :=
        fun _ _ _ _ hEq ↦ Finset.image_injective φ.injective hEq
      rw [← card_image_of_injOn hinj, hE'img,
        card_image_of_injective _ Subtype.val_injective, hT]
    have hspan : (E'.biUnion id).image φ = W := by
      ext x
      simp only [W, mem_image, mem_biUnion, id_eq]
      constructor
      · rintro ⟨u, ⟨e, heE', hue⟩, rfl⟩
        have hmem : e.image φ ∈ T.image Subtype.val := (mem_filter.mp heE').2
        rcases mem_image.mp hmem with ⟨t, htT, htEq⟩
        exact ⟨t, htT, htEq ▸ mem_image.mpr ⟨u, hue, rfl⟩⟩
      · rintro ⟨t, htT, hxt⟩
        have htmem : t.1 ∈ E'.image (fun e ↦ e.image φ) := by
          rw [hE'img]; exact mem_image.mpr ⟨t, htT, rfl⟩
        rcases mem_image.mp htmem with ⟨e, heE', heEq⟩
        rcases mem_image.mp (heEq.symm ▸ hxt) with ⟨u, hue, rfl⟩
        exact ⟨u, ⟨e, heE', hue⟩, rfl⟩
    exact mem_biUnion.mpr ⟨E', mem_powersetCard.mpr ⟨hE'sub, hE'card⟩,
      mem_filter.mpr ⟨hφ, hspan⟩⟩
  have hfiber_le : ∀ E' ∈ F.edges.powersetCard ℓ,
      #(Fiber E') ≤ v ^ v * n ^ (v - #(E'.biUnion id)) := fun E' _ ↦ by
    let S := E'.biUnion id
    by_cases hne : (Fiber E').Nonempty
    · obtain ⟨φ₀, hφ₀⟩ := hne
      have hcardW : #W = #S := by
        rw [← (mem_filter.mp hφ₀).2, card_image_of_injective _ φ₀.injective]
      let enc : (φ : Fin v ↪ Fin n) → φ ∈ Fiber E' →
          (↥S → ↥W) × (↥((univ : Finset (Fin v)) \ S) → Fin n) := fun φ hφ ↦
        (fun u ↦ ⟨φ u.1, (mem_filter.mp hφ).2 ▸ mem_image.mpr ⟨u.1, u.2, rfl⟩⟩,
         fun u ↦ φ u.1)
      have hle_univ : #(Fiber E') ≤
          Fintype.card ((↥S → ↥W) × (↥((univ : Finset (Fin v)) \ S) → Fin n)) := by
        rw [← card_univ]
        refine card_le_card_of_injOn
          (fun φ ↦ if hφ : φ ∈ Fiber E' then enc φ hφ else
            (fun u ↦ ⟨φ₀ u.1, (mem_filter.mp hφ₀).2 ▸ mem_image.mpr ⟨u.1, u.2, rfl⟩⟩,
             fun u ↦ φ₀ u.1))
          (fun _ _ ↦ mem_univ _) fun φ₁ hφ₁ φ₂ hφ₂ hEq ↦ ?_
        have h1 : φ₁ ∈ Fiber E' := hφ₁
        have h2 : φ₂ ∈ Fiber E' := hφ₂
        dsimp only at hEq
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hEq
        ext u
        by_cases hu : u ∈ S
        · have hfst := congrArg (fun p ↦ (p.1 ⟨u, hu⟩).1) hEq
          exact congrArg Fin.val hfst
        · have hsnd := congrArg (fun p ↦ p.2 ⟨u, mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩) hEq
          exact congrArg Fin.val hsnd
      have hcard_prod :
          Fintype.card ((↥S → ↥W) × (↥((univ : Finset (Fin v)) \ S) → Fin n)) =
            #S ^ #S * n ^ (v - #S) := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, hcardW,
          card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
      have hS_le : #S ≤ v := by simpa [Fintype.card_fin] using card_le_univ S
      have hpow_le : #S ^ #S ≤ v ^ v :=
        (Nat.pow_le_pow_left hS_le #S).trans (Nat.pow_le_pow_right hv1 hS_le)
      exact hle_univ.trans <| hcard_prod.le.trans (Nat.mul_le_mul_right _ hpow_le)
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  calc #((copyHypergraph F n).edges.filter (T ⊆ ·))
      ≤ #(Φ.image (copyEdges F n)) := card_le_card hsub_img
    _ ≤ #Φ := card_image_le
    _ ≤ #((F.edges.powersetCard ℓ).biUnion Fiber) := card_le_card hΦ_sub
    _ ≤ ∑ E' ∈ F.edges.powersetCard ℓ, #(Fiber E') := card_biUnion_le
    _ ≤ ∑ E' ∈ F.edges.powersetCard ℓ, v ^ v * n ^ (v - #(E'.biUnion id)) :=
        sum_le_sum hfiber_le

private lemma codegree_copyHypergraph_bound {k v n : ℕ} {F : UniformHypergraph k (Fin v)}
    (hact : F.edges.biUnion id = univ) (hkv : k + 1 ≤ v) (hvn : 2 * v ≤ n)
    {m : ℝ} (hm_pos : 0 < m)
    (hm_ge : ∀ E' ⊆ F.edges, 2 ≤ #E' →
      ((#E' : ℝ) - 1) / ((#(E'.biUnion id) : ℝ) - (k : ℝ)) ≤ m) :
    let K : ℝ := (2 : ℝ) ^ (#F.edges) * (v : ℝ) ^ v * (2 : ℝ) ^ v * (v.factorial : ℝ)
    let τ : ℝ := (n : ℝ) ^ (-(1 / m))
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ #F.edges → ∀ T : Finset (CompleteEdge k n), #T = ℓ →
      ((copyHypergraph F n).codegree T : ℝ) * (Fintype.card (CompleteEdge k n) : ℝ) ≤
        K * τ ^ (ℓ - 1) * (#(copyHypergraph F n).edges : ℝ) := by
  intro K τ ℓ hℓ1 hℓ2 T hT
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hcardE : (Fintype.card (CompleteEdge k n) : ℝ) ≤ (n : ℝ) ^ k := by
    rw [Fintype.card_coe, card_edges_complete, Fintype.card_fin]
    exact_mod_cast choose_le_pow_self n k
  have hnv : (n : ℝ) ^ v ≤ (2 : ℝ) ^ v * (v.factorial : ℝ) * (#(copyHypergraph F n).edges : ℝ) := by
    have h1 := pow_le_two_pow_mul_factorial_mul_choose hvn
    have h2 : (n.choose v : ℝ) ≤ (#(copyHypergraph F n).edges : ℝ) := by
      exact_mod_cast choose_le_card_edges_copyHypergraph hact n
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hterm : ∀ E' ∈ F.edges.powersetCard ℓ,
      ((v ^ v * n ^ (v - #(E'.biUnion id)) : ℕ) : ℝ) * (Fintype.card (CompleteEdge k n) : ℝ) ≤
        (v : ℝ) ^ v * τ ^ (ℓ - 1) * (n : ℝ) ^ v := fun E' hE' ↦ by
    rcases mem_powersetCard.mp hE' with ⟨hE'sub, hE'card⟩
    let s := #(E'.biUnion id)
    have hks : k ≤ s := by
      obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #E')
      have he_sub : e ⊆ E'.biUnion id := fun x hx ↦ mem_biUnion.mpr ⟨e, he, hx⟩
      calc k = #e := (F.edge_card e (hE'sub he)).symm
        _ ≤ s := card_le_card he_sub
    have hsv : s ≤ v := by simpa [s, Fintype.card_fin] using card_le_univ (E'.biUnion id)
    have hexp_le : ((ℓ - 1 : ℕ) : ℝ) / m ≤ (s : ℝ) - (k : ℝ) := by
      by_cases hℓeq : ℓ = 1
      · subst hℓeq
        simp only [Nat.sub_self, Nat.cast_zero, zero_div]
        have : (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hks
        linarith
      · have h2 : 2 ≤ #E' := by omega
        have hks1 : k + 1 ≤ s := k_add_one_le_biUnion_of_two_le hE'sub h2
        have hden_pos : (0 : ℝ) < (s : ℝ) - (k : ℝ) := by
          have : ((k + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hks1
          push_cast at this; linarith
        have hm' := hm_ge E' hE'sub h2
        rw [hE'card] at hm'
        have hcast_sub : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
          rw [Nat.cast_sub hℓ1, Nat.cast_one]
        rw [hcast_sub, div_le_iff₀ hm_pos]
        have hmul := (div_le_iff₀ hden_pos).mp hm'
        linarith
    have hpow_n : (n : ℝ) ^ (v - s) * (n : ℝ) ^ k ≤ τ ^ (ℓ - 1) * (n : ℝ) ^ v := by
      have hlhs : (n : ℝ) ^ (v - s) * (n : ℝ) ^ k = (n : ℝ) ^ (((v - s + k : ℕ) : ℝ)) := by
        rw [← pow_add, Real.rpow_natCast]
      have hrhs : τ ^ (ℓ - 1) * (n : ℝ) ^ v =
          (n : ℝ) ^ (-(((ℓ - 1 : ℕ) : ℝ) / m) + (v : ℝ)) := by
        dsimp only [τ]
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / m))), ← Real.rpow_mul hn0.le,
          ← Real.rpow_natCast (n : ℝ) v, ← Real.rpow_add hn0]
        congr 1; ring
      rw [hlhs, hrhs]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have hnat_eq : ((v - s + k : ℕ) : ℝ) = (v : ℝ) - ((s : ℝ) - (k : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_sub hsv]; ring
      linarith
    calc ((v ^ v * n ^ (v - s) : ℕ) : ℝ) * (Fintype.card (CompleteEdge k n) : ℝ)
        ≤ ((v ^ v * n ^ (v - s) : ℕ) : ℝ) * (n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hcardE (Nat.cast_nonneg _)
      _ = (v : ℝ) ^ v * ((n : ℝ) ^ (v - s) * (n : ℝ) ^ k) := by push_cast; ring
      _ ≤ (v : ℝ) ^ v * (τ ^ (ℓ - 1) * (n : ℝ) ^ v) :=
          mul_le_mul_of_nonneg_left hpow_n (by positivity)
      _ = (v : ℝ) ^ v * τ ^ (ℓ - 1) * (n : ℝ) ^ v := by ring
  have hcodeg_R : ((copyHypergraph F n).codegree T : ℝ) ≤
      ∑ E' ∈ F.edges.powersetCard ℓ, ((v ^ v * n ^ (v - #(E'.biUnion id)) : ℕ) : ℝ) := by
    exact_mod_cast codegree_copyHypergraph_nat_le (by omega) T hT
  have hcard_pc : (#(F.edges.powersetCard ℓ) : ℝ) ≤ (2 : ℝ) ^ (#F.edges) := by
    have hnat : #(F.edges.powersetCard ℓ) ≤ 2 ^ (#F.edges) := by
      rw [card_powersetCard]
      calc (#F.edges).choose ℓ
          ≤ ∑ i ∈ range (#F.edges + 1), (#F.edges).choose i :=
            single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
        _ = 2 ^ (#F.edges) := Nat.sum_range_choose (#F.edges)
    exact_mod_cast hnat
  calc ((copyHypergraph F n).codegree T : ℝ) * (Fintype.card (CompleteEdge k n) : ℝ)
      ≤ (∑ E' ∈ F.edges.powersetCard ℓ, ((v ^ v * n ^ (v - #(E'.biUnion id)) : ℕ) : ℝ)) *
          (Fintype.card (CompleteEdge k n) : ℝ) :=
        mul_le_mul_of_nonneg_right hcodeg_R (Nat.cast_nonneg _)
    _ = ∑ E' ∈ F.edges.powersetCard ℓ,
          ((v ^ v * n ^ (v - #(E'.biUnion id)) : ℕ) : ℝ) *
            (Fintype.card (CompleteEdge k n) : ℝ) := sum_mul _ _ _
    _ ≤ ∑ _E' ∈ F.edges.powersetCard ℓ, ((v : ℝ) ^ v * τ ^ (ℓ - 1) * (n : ℝ) ^ v) :=
        sum_le_sum hterm
    _ = (#(F.edges.powersetCard ℓ) : ℝ) * ((v : ℝ) ^ v * τ ^ (ℓ - 1) * (n : ℝ) ^ v) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (#F.edges) * ((v : ℝ) ^ v * τ ^ (ℓ - 1) * (n : ℝ) ^ v) :=
        mul_le_mul_of_nonneg_right hcard_pc (by positivity)
    _ ≤ (2 : ℝ) ^ (#F.edges) * ((v : ℝ) ^ v * τ ^ (ℓ - 1) *
          ((2 : ℝ) ^ v * (v.factorial : ℝ) * (#(copyHypergraph F n).edges : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnv (by positivity)) (by positivity)
    _ = K * τ ^ (ℓ - 1) * (#(copyHypergraph F n).edges : ℝ) := by dsimp only [K]; ring

end CopyHypergraph

/-! ### 3. Hypergraph Ramsey supersaturation for container tuples -/

section Supersaturation

private lemma card_uncovered_ge_of_container_edges_le {k q v R' n : ℕ}
    (hq : 2 ≤ q) (hkv : k + 1 ≤ v) (hvR : v ≤ R') (hRn : R' ≤ n)
    {F : UniformHypergraph k (Fin v)} (hact : F.edges.biUnion id = univ)
    (hRamsey : Finset.IsHypergraphRamsey k (Fin R') (fun _ : Fin q ↦ v))
    (C : Fin q → Finset (CompleteEdge k n))
    (hsmall : ∀ i : Fin q,
      (#((copyHypergraph F n).induce (C i)).edges : ℝ) ≤
        (1 / (4 * (q : ℝ) * (R'.choose v : ℝ) * (v.factorial : ℝ))) *
          (#(copyHypergraph F n).edges : ℝ)) :
    (1 / (2 * (R'.choose k : ℝ))) * (n.choose k : ℝ) ≤
      (#((univ : Finset (CompleteEdge k n)) \ univ.biUnion C) : ℝ) := by
  classical
  let ℋ := copyHypergraph F n
  let U : Finset (CompleteEdge k n) := univ \ univ.biUnion C
  let Rsets := (univ : Finset (Fin n)).powersetCard R'
  let Dirty := Rsets.filter fun W ↦ ∃ e ∈ U, e.1 ⊆ W
  let Clean := Rsets.filter fun W ↦ ¬ ∃ e ∈ U, e.1 ⊆ W
  have hpart : #Dirty + #Clean = n.choose R' := by
    rw [card_filter_add_card_filter_not, card_powersetCard, card_univ, Fintype.card_fin]
  have hDirty_le : #Dirty ≤ #U * (n - k).choose (R' - k) := by
    have hsub : Dirty ⊆ U.biUnion fun e ↦ Rsets.filter (e.1 ⊆ ·) := by
      intro W hW
      rcases mem_filter.mp hW with ⟨hWR, e, heU, heW⟩
      exact mem_biUnion.mpr ⟨e, heU, mem_filter.mpr ⟨hWR, heW⟩⟩
    calc #Dirty
        ≤ #(U.biUnion fun e ↦ Rsets.filter (e.1 ⊆ ·)) := card_le_card hsub
      _ ≤ ∑ e ∈ U, #(Rsets.filter (e.1 ⊆ ·)) := card_biUnion_le
      _ = ∑ _e ∈ U, (n - k).choose (R' - k) :=
          sum_congr rfl fun e _ ↦
            card_powersetCard_filter_subset (mem_edges_complete.mp e.2) (by omega)
      _ = #U * (n - k).choose (R' - k) := by rw [sum_const, smul_eq_mul]
  have hClean_le : #Clean ≤
      (∑ i : Fin q, #(ℋ.induce (C i)).edges) * (n - v).choose (R' - v) := by
    have hsub : Clean ⊆ univ.biUnion fun i : Fin q ↦
        (ℋ.induce (C i)).edges.biUnion fun E ↦ Rsets.filter (E.biUnion Subtype.val ⊆ ·) := by
      intro W hW
      rcases mem_filter.mp hW with ⟨hWR, hno⟩
      have hWcard : #W = R' := (mem_powersetCard.mp hWR).2
      let ψ : Fin R' ≃ ↥W := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hWcard])).symm
      let emb : Fin R' ↪ Fin n := ψ.toEmbedding.trans (Function.Embedding.subtype _)
      have hemb_sub : ∀ s : Finset (Fin R'), s.map emb ⊆ W := fun s x hx ↦ by
        rcases mem_map.mp hx with ⟨a, _, rfl⟩
        exact (ψ a).2
      have hcov : ∀ s : {s : Finset (Fin R') // #s = k},
          ∃ i : Fin q,
            (⟨s.1.map emb, mem_edges_complete.mpr (by rw [card_map, s.2])⟩ : CompleteEdge k n) ∈
              C i := fun s ↦ by
        let e : CompleteEdge k n := ⟨s.1.map emb, mem_edges_complete.mpr (by rw [card_map, s.2])⟩
        have he_notU : e ∉ U := fun heU ↦ hno ⟨e, heU, hemb_sub s.1⟩
        have he_in : e ∈ univ.biUnion C := by
          by_contra hnot
          exact he_notU (mem_sdiff.mpr ⟨mem_univ e, hnot⟩)
        rcases mem_biUnion.mp he_in with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      let col : {s : Finset (Fin R') // #s = k} → Fin q := fun s ↦ (hcov s).choose
      obtain ⟨i, S, hScard, hSmono⟩ := Finset.isHypergraphRamsey_iff.mp hRamsey col
      let α : Fin v ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
      let φ : Fin v ↪ Fin n := α.toEmbedding.trans ((Function.Embedding.subtype _).trans emb)
      let E := copyEdges F n φ
      have hE_mem : E ∈ (ℋ.induce (C i)).edges := by
        refine mem_induce_edges_iff.mpr ⟨mem_image.mpr ⟨φ, mem_univ φ, rfl⟩, fun x hx ↦ ?_⟩
        rcases mem_image.mp hx with ⟨e, _, rfl⟩
        let s : Finset (Fin R') := e.1.image fun u ↦ (α u).1
        have hs_card : #s = k := by
          have hinj : Function.Injective (fun u : Fin v ↦ (α u).1) :=
            Subtype.val_injective.comp α.injective
          rw [card_image_of_injective _ hinj, F.edge_card e.1 e.2]
        have hs_sub : s ⊆ S := fun y hy ↦ by
          rcases mem_image.mp hy with ⟨u, _, rfl⟩
          exact (α u).2
        have hcol_eq : col ⟨s, hs_card⟩ = i := Finset.isUniformMono_iff.mp hSmono s hs_card hs_sub
        have hspec := (hcov ⟨s, hs_card⟩).choose_spec
        change (⟨s.map emb, mem_edges_complete.mpr (by rw [card_map, hs_card])⟩ :
            CompleteEdge k n) ∈ C (col ⟨s, hs_card⟩) at hspec
        rw [hcol_eq] at hspec
        have hmap_eq : s.map emb = e.1.image φ := by
          ext y; simp [s, φ]
        have hsub_eq : (⟨e.1.image φ, mem_edges_complete.mpr (by
            rw [card_image_of_injective _ φ.injective, F.edge_card e.1 e.2])⟩ :
            CompleteEdge k n) =
            ⟨s.map emb, mem_edges_complete.mpr (by rw [card_map, hs_card])⟩ :=
          Subtype.ext hmap_eq.symm
        exact hsub_eq ▸ hspec
      have hE_span : E.biUnion Subtype.val ⊆ W := by
        rw [biUnion_copyEdges_eq hact n φ]
        intro x hx
        rcases mem_image.mp hx with ⟨u, _, rfl⟩
        exact (ψ (α u).1).2
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨E, hE_mem,
        mem_filter.mpr ⟨hWR, hE_span⟩⟩⟩
    calc #Clean
        ≤ #(univ.biUnion fun i : Fin q ↦
            (ℋ.induce (C i)).edges.biUnion fun E ↦ Rsets.filter (E.biUnion Subtype.val ⊆ ·)) :=
          card_le_card hsub
      _ ≤ ∑ i : Fin q, #((ℋ.induce (C i)).edges.biUnion fun E ↦
            Rsets.filter (E.biUnion Subtype.val ⊆ ·)) := card_biUnion_le
      _ ≤ ∑ i : Fin q, ∑ E ∈ (ℋ.induce (C i)).edges,
            #(Rsets.filter (E.biUnion Subtype.val ⊆ ·)) :=
          sum_le_sum fun _ _ ↦ card_biUnion_le
      _ = ∑ i : Fin q, ∑ _E ∈ (ℋ.induce (C i)).edges, (n - v).choose (R' - v) :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun E hE ↦
            card_powersetCard_filter_subset
              (card_biUnion_edge_copyHypergraph hact (mem_induce_edges_iff.mp hE).1) hvR
      _ = (∑ i : Fin q, #(ℋ.induce (C i)).edges) * (n - v).choose (R' - v) := by
          simp_rw [sum_const, smul_eq_mul, ← sum_mul]
  by_contra hlt
  push Not at hlt
  have hRk_pos : (0 : ℝ) < (R'.choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hRv_pos : (0 : ℝ) < (R'.choose v : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hvR)
  have hnk_pos : (0 : ℝ) < ((n - k).choose (R' - k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hnv_pos : (0 : ℝ) < ((n - v).choose (R' - v) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hvfac_pos : (0 : ℝ) < (v.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos v)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_lt : 2 * (R'.choose k : ℝ) * (#U : ℝ) < (n.choose k : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 2 * (R'.choose k : ℝ))
    have hlhs : 2 * (R'.choose k : ℝ) * ((1 / (2 * (R'.choose k : ℝ))) * (n.choose k : ℝ)) =
        (n.choose k : ℝ) := by field_simp [hRk_pos.ne']
    rwa [hlhs] at hmul
  have hid_k : (n.choose R' : ℝ) * (R'.choose k : ℝ) =
      (n.choose k : ℝ) * ((n - k).choose (R' - k) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := n) (by omega : k ≤ R')
  have hDirty_lt : 2 * (#Dirty : ℝ) < (n.choose R' : ℝ) := by
    have hD_R : (#Dirty : ℝ) ≤ (#U : ℝ) * ((n - k).choose (R' - k) : ℝ) := by
      exact_mod_cast hDirty_le
    have hmul : 2 * (#Dirty : ℝ) * (R'.choose k : ℝ) < (n.choose R' : ℝ) * (R'.choose k : ℝ) := by
      calc 2 * (#Dirty : ℝ) * (R'.choose k : ℝ)
          ≤ 2 * ((#U : ℝ) * ((n - k).choose (R' - k) : ℝ)) * (R'.choose k : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hD_R zero_le_two) hRk_pos.le
        _ = (2 * (R'.choose k : ℝ) * (#U : ℝ)) * ((n - k).choose (R' - k) : ℝ) := by ring
        _ < (n.choose k : ℝ) * ((n - k).choose (R' - k) : ℝ) :=
            mul_lt_mul_of_pos_right hU_lt hnk_pos
        _ = (n.choose R' : ℝ) * (R'.choose k : ℝ) := hid_k.symm
    exact lt_of_mul_lt_mul_right hmul hRk_pos.le
  have hpart_R : (#Dirty : ℝ) + (#Clean : ℝ) = (n.choose R' : ℝ) := by exact_mod_cast hpart
  have hClean_gt : (n.choose R' : ℝ) < 2 * (#Clean : ℝ) := by linarith
  have hid_v : (n.choose R' : ℝ) * (R'.choose v : ℝ) =
      (n.choose v : ℝ) * ((n - v).choose (R' - v) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := n) hvR
  have hClean_R : (#Clean : ℝ) ≤
      (∑ i : Fin q, (#(ℋ.induce (C i)).edges : ℝ)) * ((n - v).choose (R' - v) : ℝ) := by
    exact_mod_cast hClean_le
  have hnv_lt : (n.choose v : ℝ) <
      2 * (R'.choose v : ℝ) * ∑ i : Fin q, (#(ℋ.induce (C i)).edges : ℝ) := by
    have hmul : (n.choose v : ℝ) * ((n - v).choose (R' - v) : ℝ) <
        (2 * (R'.choose v : ℝ) * ∑ i : Fin q, (#(ℋ.induce (C i)).edges : ℝ)) *
          ((n - v).choose (R' - v) : ℝ) := by
      calc (n.choose v : ℝ) * ((n - v).choose (R' - v) : ℝ)
          = (n.choose R' : ℝ) * (R'.choose v : ℝ) := hid_v.symm
        _ < (2 * (#Clean : ℝ)) * (R'.choose v : ℝ) :=
            mul_lt_mul_of_pos_right hClean_gt hRv_pos
        _ ≤ (2 * ((∑ i : Fin q, (#(ℋ.induce (C i)).edges : ℝ)) *
              ((n - v).choose (R' - v) : ℝ))) * (R'.choose v : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hClean_R zero_le_two) hRv_pos.le
        _ = (2 * (R'.choose v : ℝ) * ∑ i : Fin q, (#(ℋ.induce (C i)).edges : ℝ)) *
              ((n - v).choose (R' - v) : ℝ) := by ring
    exact lt_of_mul_lt_mul_right hmul hnv_pos.le
  have hsum_le : ∑ i : Fin q, (#(ℋ.induce (C i)).edges : ℝ) ≤
      (1 / (4 * (R'.choose v : ℝ) * (v.factorial : ℝ))) * (#ℋ.edges : ℝ) := by
    calc ∑ i : Fin q, (#(ℋ.induce (C i)).edges : ℝ)
        ≤ ∑ _i : Fin q,
            (1 / (4 * (q : ℝ) * (R'.choose v : ℝ) * (v.factorial : ℝ))) * (#ℋ.edges : ℝ) :=
          sum_le_sum fun i _ ↦ hsmall i
      _ = (q : ℝ) * ((1 / (4 * (q : ℝ) * (R'.choose v : ℝ) * (v.factorial : ℝ))) *
            (#ℋ.edges : ℝ)) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (1 / (4 * (R'.choose v : ℝ) * (v.factorial : ℝ))) * (#ℋ.edges : ℝ) := by
          field_simp [hq_pos.ne', hRv_pos.ne', hvfac_pos.ne']
  have hH_le : (#ℋ.edges : ℝ) ≤ (v.factorial : ℝ) * (n.choose v : ℝ) := by
    exact_mod_cast card_edges_copyHypergraph_le F n
  have hH_pos : (0 : ℝ) < (#ℋ.edges : ℝ) := by
    have h1 : 0 < n.choose v := Nat.choose_pos (by omega)
    have h2 : n.choose v ≤ #ℋ.edges := choose_le_card_edges_copyHypergraph hact n
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hcontra : (#ℋ.edges : ℝ) < (1 / 2 : ℝ) * (#ℋ.edges : ℝ) := by
    calc (#ℋ.edges : ℝ)
        ≤ (v.factorial : ℝ) * (n.choose v : ℝ) := hH_le
      _ < (v.factorial : ℝ) *
            (2 * (R'.choose v : ℝ) * ∑ i : Fin q, (#(ℋ.induce (C i)).edges : ℝ)) :=
          mul_lt_mul_of_pos_left hnv_lt hvfac_pos
      _ ≤ (v.factorial : ℝ) * (2 * (R'.choose v : ℝ) *
            ((1 / (4 * (R'.choose v : ℝ) * (v.factorial : ℝ))) * (#ℋ.edges : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hvfac_pos.le
      _ = (1 / 2 : ℝ) * (#ℋ.edges : ℝ) := by
          field_simp [hRv_pos.ne', hvfac_pos.ne']; ring
  linarith

end Supersaturation

/-! ### 4. Random Ramsey limit for reduced `F : UniformHypergraph k (Fin v)` -/

section ReducedLimit

private lemma tendsto_ramsey_bernoulli_reduced {k q v : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    (hkv : k + 1 ≤ v) (F : UniformHypergraph k (Fin v))
    (hact : F.edges.biUnion id = univ) (hF2 : 2 ≤ #F.edges)
    {m : ℝ} (hm_pos : 0 < m) (hm_low : 1 / ((k : ℝ) - 1) ≤ m)
    (hm_ge : ∀ E' ⊆ F.edges, 2 ≤ #E' →
      ((#E' : ℝ) - 1) / ((#(E'.biUnion id) : ℝ) - (k : ℝ)) ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
        (∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-(1 / m)) ≤ p n) →
        Filter.Tendsto (fun n ↦
          ∑ G ∈ (complete k (Fin n)).edges.powerset,
            Set.indicator {G | ∀ χ : Finset (Fin n) → Fin q, ∃ c : Fin q,
              ∃ f : Fin v → Fin n, Function.Injective f ∧
                ∀ e ∈ F.edges, e.image f ∈ G ∧ χ (e.image f) = c}
              (Finset.bernoulliWeight (p n) (complete k (Fin n)).edges) G)
          Filter.atTop (nhds 1) := by
  obtain ⟨R, hRamsey⟩ := Finset.exists_isHypergraphRamsey k (fun _ : Fin q ↦ v)
  let R' := max R v
  have hvR : v ≤ R' := le_max_right R v
  have hRamsey' : Finset.IsHypergraphRamsey k (Fin R') (fun _ : Fin q ↦ v) :=
    hRamsey.of_embedding (Fin.castLEEmb (le_max_left R v))
  let K : ℝ := (2 : ℝ) ^ (#F.edges) * (v : ℝ) ^ v * (2 : ℝ) ^ v * (v.factorial : ℝ)
  have hK : 0 < K := by
    have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac : (0 : ℝ) < (v.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos v)
    positivity
  have hRv_pos : (0 : ℝ) < (R'.choose v : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hvR)
  have hRk_pos : (0 : ℝ) < (R'.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvfac_pos : (0 : ℝ) < (v.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos v)
  let ε : ℝ := 1 / (4 * (q : ℝ) * (R'.choose v : ℝ) * (v.factorial : ℝ))
  have hε : 0 < ε := by positivity
  let δ : ℝ := 1 / (2 * (R'.choose k : ℝ))
  have hδ : 0 < δ := by positivity
  obtain ⟨C₁, hC₁, hcont⟩ := bms_hypergraph_container.{0} (by omega : 1 ≤ #F.edges) hK hε
  let C : ℝ := max (2 * C₁) (16 * (q : ℝ) ^ 2 * C₁ / δ ^ 2)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, fun p hp hp_ev ↦ ?_⟩
  let c_rate : ℝ := (δ / 2) * C / ((2 : ℝ) ^ k * (k.factorial : ℝ))
  have hc_rate : 0 < c_rate := by
    have hkfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hlim_lo : Filter.Tendsto (fun n : ℕ ↦ 1 - Real.exp (-c_rate * (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have hneg : Filter.Tendsto (fun n : ℕ ↦ -c_rate * (n : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-c_rate * (n : ℝ)))
        Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp hneg
    simpa using tendsto_const_nhds.sub hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds ?_ ?_
  · filter_upwards [hp_ev, Filter.eventually_ge_atTop (max (max (2 * v) R') (2 * k))] with n hpn hn
    classical
    have hvn : 2 * v ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hRn : R' ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hkn : 2 * k ≤ n := le_trans (le_max_right _ _) hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    let Good : Finset (Finset (Fin n)) → Prop := fun G ↦
      ∀ χ : Finset (Fin n) → Fin q, ∃ c : Fin q,
        ∃ f : Fin v → Fin n, Function.Injective f ∧
          ∀ e ∈ F.edges, e.image f ∈ G ∧ χ (e.image f) = c
    let ground := (complete k (Fin n)).edges
    have hfail_eq : 1 - ∑ G ∈ ground.powerset,
        Set.indicator {G | Good G} (Finset.bernoulliWeight (p n) ground) G =
        ∑ G ∈ ground.powerset with ¬ Good G, Finset.bernoulliWeight (p n) ground G := by
      have h1 := Finset.sum_bernoulliWeight_powerset (p n) ground
      have hsplit : ∑ G ∈ ground.powerset, Finset.bernoulliWeight (p n) ground G =
          (∑ G ∈ ground.powerset,
            Set.indicator {G | Good G} (Finset.bernoulliWeight (p n) ground) G) +
          (∑ G ∈ ground.powerset with ¬ Good G, Finset.bernoulliWeight (p n) ground G) := by
        rw [← sum_filter_add_sum_filter_not ground.powerset Good]
        congr 1
        rw [sum_filter]
        refine sum_congr rfl fun G _ ↦ ?_
        by_cases hG : Good G
        · rw [Set.indicator_of_mem hG]; simp only [hG, ↓reduceIte]
        · rw [Set.indicator_of_notMem hG]; simp only [hG, ↓reduceIte]
      linarith
    have hfail_le : ∑ G ∈ ground.powerset with ¬ Good G,
        Finset.bernoulliWeight (p n) ground G ≤ Real.exp (-c_rate * (n : ℝ)) := by
      let ℋ := copyHypergraph F n
      let τ : ℝ := (n : ℝ) ^ (-(1 / m))
      have hτ0 : 0 < τ := Real.rpow_pos_of_pos hn0 _
      have hτ1 : τ ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos hn1 ?_
        have hpos : (0 : ℝ) < 1 / m := by positivity
        linarith
      have hpn_pos : 0 < p n := lt_of_lt_of_le (by positivity) hpn
      have hbdd := codegree_copyHypergraph_bound hact hkv hvn hm_pos hm_ge
      obtain ⟨f, g, hfg⟩ := hcont ℋ hτ0 hτ1 hbdd
      let N : ℕ := n.choose k
      have hcard_E : Fintype.card (CompleteEdge k n) = N := by
        rw [Fintype.card_coe, card_edges_complete, Fintype.card_fin]
      let θ : ℝ := C₁ * τ
      have hθ0 : 0 < θ := by positivity
      let r_star : ℕ := Nat.floor (θ * (N : ℝ))
      let Cand : Finset (Finset (CompleteEdge k n)) :=
        (univ : Finset (CompleteEdge k n)).powerset.filter fun T ↦ #T ≤ r_star
      let Valid : Finset (Fin q → Finset (CompleteEdge k n)) :=
        (Fintype.piFinset fun _ : Fin q ↦ Cand).filter fun S ↦
          Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
          (∀ i : Fin q, S i ⊆ g (S i)) ∧
          (∀ i : Fin q, (#(ℋ.induce (g (S i))).edges : ℝ) ≤ ε * (#ℋ.edges : ℝ))
      let B (S : Fin q → Finset (CompleteEdge k n)) : Finset (Finset (Fin n)) :=
        (univ.biUnion S).map (Function.Embedding.subtype _)
      let U (S : Fin q → Finset (CompleteEdge k n)) : Finset (Finset (Fin n)) :=
        ((univ : Finset (CompleteEdge k n)) \ univ.biUnion fun i ↦ g (S i)).map
          (Function.Embedding.subtype _)
      have hcov : ∀ G ∈ ground.powerset.filter (fun G ↦ ¬ Good G),
          ∃ S ∈ Valid, B S ⊆ G ∧ Disjoint (U S) G := fun G hG ↦ by
        rcases mem_filter.mp hG with ⟨hGsub, hnotG⟩
        have hGgr : G ⊆ ground := mem_powerset.mp hGsub
        have hnotG' : ∃ χ : Finset (Fin n) → Fin q, ∀ c : Fin q,
            ¬ ∃ f₀ : Fin v → Fin n, Function.Injective f₀ ∧
              ∀ e ∈ F.edges, e.image f₀ ∈ G ∧ χ (e.image f₀) = c := by
          dsimp only [Good] at hnotG
          rw [not_forall] at hnotG
          rcases hnotG with ⟨χ, hχ⟩
          rw [not_exists] at hχ
          exact ⟨χ, hχ⟩
        obtain ⟨χ, hχ⟩ := hnotG'
        let I : Fin q → Finset (CompleteEdge k n) := fun i ↦
          (univ : Finset (CompleteEdge k n)).filter fun e ↦ e.1 ∈ G ∧ χ e.1 = i
        have hI_indep : ∀ i : Fin q, ℋ.IsWeakIndep (I i) := fun i ↦ by
          rw [isWeakIndep_copyHypergraph_iff]
          rintro ⟨f₀, hf₀inj, hf₀⟩
          refine hχ i ⟨f₀, hf₀inj, fun e he ↦ ?_⟩
          rcases mem_image.mp (hf₀ e he) with ⟨y, hyI, hyEq⟩
          rw [← hyEq]
          exact (mem_filter.mp hyI).2
        let S : Fin q → Finset (CompleteEdge k n) := fun i ↦ f (I i)
        have hS_spec : ∀ i : Fin q, S i ⊆ I i ∧
            (#(S i) : ℝ) ≤ θ * (N : ℝ) ∧ I i ⊆ g (S i) ∧
            (#(ℋ.induce (g (S i))).edges : ℝ) ≤ ε * (#ℋ.edges : ℝ) := fun i ↦ by
          simpa [S, θ, hcard_E] using hfg (I i) (hI_indep i)
        have hS_valid : S ∈ Valid := by
          refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_, ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
            exact Nat.le_floor (hS_spec i).2.1
          · intro i j hij
            refine disjoint_left.mpr fun x hxi hxj ↦ ?_
            have hi := (mem_filter.mp ((hS_spec i).1 hxi)).2.2
            have hj := (mem_filter.mp ((hS_spec j).1 hxj)).2.2
            exact hij (hi.symm.trans hj)
          · exact fun i ↦ (hS_spec i).1.trans (hS_spec i).2.2.1
          · exact fun i ↦ (hS_spec i).2.2.2
        refine ⟨S, hS_valid, ?_, ?_⟩
        · intro e he
          rcases mem_map.mp he with ⟨x, hx, rfl⟩
          rcases mem_biUnion.mp hx with ⟨i, _, hxi⟩
          exact (mem_filter.mp ((hS_spec i).1 hxi)).2.1
        · refine disjoint_left.mpr fun e heU heG ↦ ?_
          rcases mem_map.mp heU with ⟨x, hx, rfl⟩
          have hxI : x ∈ I (χ x.1) := mem_filter.mpr ⟨mem_univ x, heG, rfl⟩
          have hxg : x ∈ univ.biUnion fun i ↦ g (S i) :=
            mem_biUnion.mpr ⟨χ x.1, mem_univ _, (hS_spec (χ x.1)).2.2.1 hxI⟩
          exact (mem_sdiff.mp hx).2 hxg
      have hunion : ∑ G ∈ ground.powerset with ¬ Good G, Finset.bernoulliWeight (p n) ground G ≤
          ∑ S ∈ Valid, ∑ G ∈ ground.powerset with B S ⊆ G ∧ Disjoint (U S) G,
            Finset.bernoulliWeight (p n) ground G := by
        have hpt : ∀ G ∈ ground.powerset.filter (fun G ↦ ¬ Good G),
            Finset.bernoulliWeight (p n) ground G ≤
              ∑ S ∈ Valid, if B S ⊆ G ∧ Disjoint (U S) G then
                Finset.bernoulliWeight (p n) ground G else 0 := fun G hG ↦ by
          obtain ⟨S, hSV, hBS, hUS⟩ := hcov G hG
          calc Finset.bernoulliWeight (p n) ground G
              = if B S ⊆ G ∧ Disjoint (U S) G then
                  Finset.bernoulliWeight (p n) ground G else 0 := by
                simp [hBS, hUS]
            _ ≤ ∑ S' ∈ Valid, if B S' ⊆ G ∧ Disjoint (U S') G then
                  Finset.bernoulliWeight (p n) ground G else 0 :=
                single_le_sum
                  (f := fun S' ↦ if B S' ⊆ G ∧ Disjoint (U S') G then
                    Finset.bernoulliWeight (p n) ground G else 0)
                  (fun _ _ ↦ by
                    split_ifs
                    · exact Finset.bernoulliWeight_nonneg (hp n).1 (hp n).2 _ _
                    · exact le_rfl) hSV
        calc ∑ G ∈ ground.powerset with ¬ Good G, Finset.bernoulliWeight (p n) ground G
            ≤ ∑ G ∈ ground.powerset with ¬ Good G, ∑ S ∈ Valid,
                if B S ⊆ G ∧ Disjoint (U S) G then
                  Finset.bernoulliWeight (p n) ground G else 0 := sum_le_sum hpt
          _ ≤ ∑ G ∈ ground.powerset, ∑ S ∈ Valid,
                if B S ⊆ G ∧ Disjoint (U S) G then
                  Finset.bernoulliWeight (p n) ground G else 0 :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun G _ _ ↦
                sum_nonneg fun S _ ↦ by
                  split_ifs
                  · exact Finset.bernoulliWeight_nonneg (hp n).1 (hp n).2 _ _
                  · exact le_rfl
          _ = ∑ S ∈ Valid, ∑ G ∈ ground.powerset,
                if B S ⊆ G ∧ Disjoint (U S) G then
                  Finset.bernoulliWeight (p n) ground G else 0 := sum_comm
          _ = ∑ S ∈ Valid, ∑ G ∈ ground.powerset with B S ⊆ G ∧ Disjoint (U S) G,
                Finset.bernoulliWeight (p n) ground G :=
              sum_congr rfl fun S _ ↦ (sum_filter _ _).symm
      have hS_bound : ∀ S ∈ Valid,
          ∑ G ∈ ground.powerset with B S ⊆ G ∧ Disjoint (U S) G,
            Finset.bernoulliWeight (p n) ground G ≤
          (∏ i : Fin q, (p n) ^ #(S i)) * Real.exp (-δ * p n * (N : ℝ)) := fun S hSV ↦ by
        rcases mem_filter.mp hSV with ⟨_, hpair, hSg, hsmallS⟩
        have hBsub : B S ⊆ ground := fun e he ↦ by
          rcases mem_map.mp he with ⟨x, _, rfl⟩; exact x.2
        have hUsub : U S ⊆ ground := fun e he ↦ by
          rcases mem_map.mp he with ⟨x, _, rfl⟩; exact x.2
        have hBU : Disjoint (B S) (U S) := by
          refine disjoint_left.mpr fun e heB heU ↦ ?_
          rcases mem_map.mp heB with ⟨x, hxB, rfl⟩
          rcases mem_map.mp heU with ⟨y, hyU, hyEq⟩
          have hxy : x = y := Subtype.ext hyEq.symm
          subst hxy
          rcases mem_biUnion.mp hxB with ⟨i, _, hxi⟩
          exact (mem_sdiff.mp hyU).2 (mem_biUnion.mpr ⟨i, mem_univ i, hSg i hxi⟩)
        rw [sum_bernoulliWeight_filter_subset_disjoint (p n) hBsub hUsub hBU]
        have hBcard : #(B S) = ∑ i : Fin q, #(S i) := by
          rw [card_map, card_biUnion fun i _ j _ hij ↦ hpair hij]
        have hpow_B : (p n) ^ #(B S) = ∏ i : Fin q, (p n) ^ #(S i) := by
          rw [hBcard, prod_pow_eq_pow_sum]
        have hU_ge : δ * (N : ℝ) ≤ (#(U S) : ℝ) := by
          rw [card_map]
          exact card_uncovered_ge_of_container_edges_le hq hkv hvR hRn hact hRamsey'
            (fun i ↦ g (S i)) hsmallS
        have h1mp : (1 - p n) ^ #(U S) ≤ Real.exp (-δ * p n * (N : ℝ)) := by
          calc (1 - p n) ^ #(U S)
              ≤ (Real.exp (-p n)) ^ #(U S) :=
                pow_le_pow_left₀ (sub_nonneg.mpr (hp n).2)
                  (by linarith [Real.add_one_le_exp (-p n)]) _
            _ = Real.exp ((#(U S) : ℝ) * (-p n)) := (Real.exp_nat_mul (-p n) _).symm
            _ ≤ Real.exp (-δ * p n * (N : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                have hmul := mul_le_mul_of_nonneg_right hU_ge hpn_pos.le
                linarith
        rw [hpow_B]
        exact mul_le_mul_of_nonneg_left h1mp (prod_nonneg fun _ _ ↦ pow_nonneg (hp n).1 _)
      have hprod_sum : ∑ S ∈ Valid, (∏ i : Fin q, (p n) ^ #(S i)) ≤
          (∑ T ∈ Cand, (p n) ^ #T) ^ q := by
        calc ∑ S ∈ Valid, (∏ i : Fin q, (p n) ^ #(S i))
            ≤ ∑ S ∈ Fintype.piFinset (fun _ : Fin q ↦ Cand), ∏ i : Fin q, (p n) ^ #(S i) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
                prod_nonneg fun _ _ ↦ pow_nonneg (hp n).1 _
          _ = ∏ _i : Fin q, ∑ T ∈ Cand, (p n) ^ #T :=
              (Finset.prod_univ_sum (t := fun _ : Fin q ↦ Cand)
                (f := fun _ T ↦ (p n) ^ #T)).symm
          _ = (∑ T ∈ Cand, (p n) ^ #T) ^ q := by
              rw [prod_const, card_univ, Fintype.card_fin]
      have hθ_le_p : θ ≤ p n := by
        have h1 : 2 * C₁ ≤ C := le_max_left _ _
        calc θ = C₁ * τ := rfl
          _ ≤ C * τ := mul_le_mul_of_nonneg_right (by linarith) hτ0.le
          _ ≤ p n := hpn
      have hr_le : (r_star : ℝ) ≤ θ * (#(univ : Finset (CompleteEdge k n)) : ℝ) := by
        rw [card_univ, hcard_E]
        exact Nat.floor_le (by positivity)
      have hCand_le : ∑ T ∈ Cand, (p n) ^ #T ≤
          Real.exp (θ * (1 + Real.log (p n / θ)) * (N : ℝ)) := by
        have h := sum_powersetLe_pow_le_exp (univ : Finset (CompleteEdge k n)) r_star
          hpn_pos hθ0 hθ_le_p hr_le
        rw [card_univ, hcard_E] at h
        exact h
      have hpow_Cand : (∑ T ∈ Cand, (p n) ^ #T) ^ q ≤
          Real.exp ((q : ℝ) * θ * (1 + Real.log (p n / θ)) * (N : ℝ)) := by
        calc (∑ T ∈ Cand, (p n) ^ #T) ^ q
            ≤ (Real.exp (θ * (1 + Real.log (p n / θ)) * (N : ℝ))) ^ q :=
              pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ pow_nonneg (hp n).1 _) hCand_le q
          _ = Real.exp ((q : ℝ) * (θ * (1 + Real.log (p n / θ)) * (N : ℝ))) :=
              (Real.exp_nat_mul _ q).symm
          _ = Real.exp ((q : ℝ) * θ * (1 + Real.log (p n / θ)) * (N : ℝ)) := by ring_nf
      have hlog_dom : (q : ℝ) * θ * (1 + Real.log (p n / θ)) ≤ (δ / 2) * p n := by
        let x : ℝ := θ / p n
        have hx0 : 0 < x := div_pos hθ0 hpn_pos
        have hx_le : x ≤ (δ / (4 * (q : ℝ))) ^ 2 := by
          have hC_ge : 16 * (q : ℝ) ^ 2 * C₁ / δ ^ 2 ≤ C := le_max_right _ _
          have h1 : x ≤ C₁ / C := by
            rw [div_le_div_iff₀ hpn_pos hC]
            calc θ * C = C₁ * (C * τ) := by dsimp only [θ]; ring
              _ ≤ C₁ * p n := mul_le_mul_of_nonneg_left hpn hC₁.le
          have h2 : C₁ / C ≤ (δ / (4 * (q : ℝ))) ^ 2 := by
            rw [div_le_iff₀ hC]
            have hmul := mul_le_mul_of_nonneg_left hC_ge
              (by positivity : 0 ≤ (δ / (4 * (q : ℝ))) ^ 2)
            have hsimp : (δ / (4 * (q : ℝ))) ^ 2 * (16 * (q : ℝ) ^ 2 * C₁ / δ ^ 2) = C₁ := by
              field_simp [hδ.ne', hq_pos.ne']; ring
            linarith
          exact h1.trans h2
        have hsqrt_le : Real.sqrt x ≤ δ / (4 * (q : ℝ)) := by
          calc Real.sqrt x
              ≤ Real.sqrt ((δ / (4 * (q : ℝ))) ^ 2) := Real.sqrt_le_sqrt hx_le
            _ = δ / (4 * (q : ℝ)) := Real.sqrt_sq (by positivity)
        have h1div : 1 / x = p n / θ := by dsimp only [x]; field_simp [hθ0.ne', hpn_pos.ne']
        have hcore := mul_one_add_log_inv_le hx0
        rw [h1div] at hcore
        have hqx : (q : ℝ) * (x * (1 + Real.log (p n / θ))) ≤ δ / 2 := by
          calc (q : ℝ) * (x * (1 + Real.log (p n / θ)))
              ≤ (q : ℝ) * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hcore hq_pos.le
            _ ≤ (q : ℝ) * (2 * (δ / (4 * (q : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le zero_le_two)
                  hq_pos.le
            _ = δ / 2 := by field_simp [hq_pos.ne']; ring
        have hmul := mul_le_mul_of_nonneg_right hqx hpn_pos.le
        have hlhs : (q : ℝ) * (x * (1 + Real.log (p n / θ))) * p n =
            (q : ℝ) * θ * (1 + Real.log (p n / θ)) := by
          dsimp only [x]; field_simp [hpn_pos.ne']
        rwa [hlhs] at hmul
      have hpN_ge : C / ((2 : ℝ) ^ k * (k.factorial : ℝ)) * (n : ℝ) ≤ p n * (N : ℝ) := by
        have hNk : (n : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤ (N : ℝ) := by
          have hkfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
          rw [div_le_iff₀ (by positivity)]
          have hpow := pow_le_two_pow_mul_factorial_mul_choose hkn
          linarith
        have hpow_ge : (n : ℝ) ≤ τ * (n : ℝ) ^ k := by
          have h1m : 1 / m ≤ (k : ℝ) - 1 := by
            have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              linarith
            exact (div_le_iff₀ hm_pos).mpr
              (by have := (div_le_iff₀ hk1).mp hm_low; linarith)
          have hrhs : τ * (n : ℝ) ^ k = (n : ℝ) ^ ((k : ℝ) - 1 / m) := by
            dsimp only [τ]
            rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_add hn0]
            congr 1; ring
          rw [hrhs]
          calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one (n : ℝ)).symm
            _ ≤ (n : ℝ) ^ ((k : ℝ) - 1 / m) :=
                Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        calc C / ((2 : ℝ) ^ k * (k.factorial : ℝ)) * (n : ℝ)
            ≤ C / ((2 : ℝ) ^ k * (k.factorial : ℝ)) * (τ * (n : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hpow_ge (by
                have hkfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
                positivity)
          _ = (C * τ) * ((n : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ))) := by ring
          _ ≤ p n * (N : ℝ) := mul_le_mul hpn hNk (by
                have hkfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
                positivity) hpn_pos.le
      calc ∑ G ∈ ground.powerset with ¬ Good G, Finset.bernoulliWeight (p n) ground G
          ≤ ∑ S ∈ Valid, ∑ G ∈ ground.powerset with B S ⊆ G ∧ Disjoint (U S) G,
              Finset.bernoulliWeight (p n) ground G := hunion
        _ ≤ ∑ S ∈ Valid, (∏ i : Fin q, (p n) ^ #(S i)) * Real.exp (-δ * p n * (N : ℝ)) :=
            sum_le_sum hS_bound
        _ = (∑ S ∈ Valid, ∏ i : Fin q, (p n) ^ #(S i)) * Real.exp (-δ * p n * (N : ℝ)) :=
            (sum_mul _ _ _).symm
        _ ≤ (∑ T ∈ Cand, (p n) ^ #T) ^ q * Real.exp (-δ * p n * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hprod_sum (Real.exp_nonneg _)
        _ ≤ Real.exp ((q : ℝ) * θ * (1 + Real.log (p n / θ)) * (N : ℝ)) *
              Real.exp (-δ * p n * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow_Cand (Real.exp_nonneg _)
        _ = Real.exp (((q : ℝ) * θ * (1 + Real.log (p n / θ)) - δ * p n) * (N : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-c_rate * (n : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : ((q : ℝ) * θ * (1 + Real.log (p n / θ)) - δ * p n) * (N : ℝ) ≤
                (-(δ / 2)) * (p n * (N : ℝ)) := by
              have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
              nlinarith
            have h2 : (-(δ / 2)) * (p n * (N : ℝ)) ≤ -c_rate * (n : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left hpN_ge (by positivity : 0 ≤ δ / 2)
              have heq : δ / 2 * (C / ((2 : ℝ) ^ k * (k.factorial : ℝ)) * (n : ℝ)) =
                  c_rate * (n : ℝ) := by dsimp only [c_rate]; ring
              linarith
            exact h1.trans h2
    linarith
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    calc ∑ G ∈ (complete k (Fin n)).edges.powerset,
          Set.indicator {G | ∀ χ : Finset (Fin n) → Fin q, ∃ c : Fin q,
            ∃ f : Fin v → Fin n, Function.Injective f ∧
              ∀ e ∈ F.edges, e.image f ∈ G ∧ χ (e.image f) = c}
            (Finset.bernoulliWeight (p n) (complete k (Fin n)).edges) G
        ≤ ∑ G ∈ (complete k (Fin n)).edges.powerset,
            Finset.bernoulliWeight (p n) (complete k (Fin n)).edges G :=
          sum_le_sum fun G _ ↦ by
            by_cases hG : ∀ χ : Finset (Fin n) → Fin q, ∃ c : Fin q,
              ∃ f : Fin v → Fin n, Function.Injective f ∧
                ∀ e ∈ F.edges, e.image f ∈ G ∧ χ (e.image f) = c
            · rw [Set.indicator_of_mem hG]
            · rw [Set.indicator_of_notMem hG]
              exact Finset.bernoulliWeight_nonneg (hp n).1 (hp n).2 _ _
      _ = 1 := Finset.sum_bernoulliWeight_powerset (p n) _

end ReducedLimit

/-! ### 5. Reduction from general finite vertex types -/

section GeneralReduction

/-- **standard Lean axioms Sparse Random Hypergraph Ramsey 1-Statement (density form)**: for
every `2 ≤ k`,
`2 ≤ q`, finite `k`-uniform hypergraph `F` with a vertex of degree at least `2`, and upper bound
`m` on all `k`-density ratios `(#E' - 1) / (#(E'.biUnion id) - k)` (`E' ⊆ F.edges`, `2 ≤ #E'`),
there exists `C > 0` such that whenever `p : ℕ → ℝ` lies in `[0, 1]` and eventually satisfies
`C * (n : ℝ) ^ (-(1 / m)) ≤ p n`, the binomial Ramsey probability for `F` in `G^{(k)}(n, p n)`
converges to `1` as `n → ∞`. -/
theorem tendsto_ramsey_bernoulli_of_density.{u} {k : ℕ} (hk : 2 ≤ k) {q : ℕ} (hq : 2 ≤ q)
    {U : Type u} [Finite U] [DecidableEq U]
    (F : UniformHypergraph k U) (hΔ : ∃ v : U, 2 ≤ F.degree v)
    {m : ℝ}
    (hm_ge : ∀ E' ⊆ F.edges, 2 ≤ #E' →
      ((#E' : ℝ) - 1) / ((#(E'.biUnion id) : ℝ) - (k : ℝ)) ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
        (∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-(1 / m)) ≤ p n) →
        Filter.Tendsto (fun n ↦
          ∑ G ∈ (complete k (Fin n)).edges.powerset,
            Set.indicator {G | ∀ χ : Finset (Fin n) → Fin q, ∃ c : Fin q,
              ∃ f : U → Fin n, Function.Injective f ∧
                ∀ e ∈ F.edges, e.image f ∈ G ∧ χ (e.image f) = c}
              (Finset.bernoulliWeight (p n) (complete k (Fin n)).edges) G)
          Filter.atTop (nhds 1) := by
  classical
  obtain ⟨N₀, ⟨eU⟩⟩ := Finite.exists_equiv_fin U
  obtain ⟨w, hw_deg⟩ := hΔ
  rw [degree_def, incEdges_def] at hw_deg
  obtain ⟨e₁, he₁, e₂, he₂, hene⟩ := one_lt_card.mp (by omega : 1 < #(F.edges.filter (w ∈ ·)))
  rcases mem_filter.mp he₁ with ⟨he₁F, hwe₁⟩
  rcases mem_filter.mp he₂ with ⟨he₂F, hwe₂⟩
  have hpair_sub : ({e₁, e₂} : Finset (Finset U)) ⊆ F.edges :=
    insert_subset he₁F (singleton_subset_iff.mpr he₂F)
  have hpair_card : #({e₁, e₂} : Finset (Finset U)) = 2 := card_pair hene
  have hpair_biU : ({e₁, e₂} : Finset (Finset U)).biUnion id = e₁ ∪ e₂ := by
    ext x; simp
  have hcard_union_lo : k + 1 ≤ #(e₁ ∪ e₂) := by
    rw [← hpair_biU]
    exact k_add_one_le_biUnion_of_two_le hpair_sub (by omega)
  have hcard_union_hi : #(e₁ ∪ e₂) ≤ 2 * k - 1 := by
    have hinter : 1 ≤ #(e₁ ∩ e₂) := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwe₁, hwe₂⟩⟩
    have hadd := card_union_add_card_inter e₁ e₂
    rw [F.edge_card e₁ he₁F, F.edge_card e₂ he₂F] at hadd
    omega
  have hm_low : 1 / ((k : ℝ) - 1) ≤ m := by
    have hm' := hm_ge {e₁, e₂} hpair_sub (by omega)
    rw [hpair_card, hpair_biU] at hm'
    have hden_pos : (0 : ℝ) < (#(e₁ ∪ e₂) : ℝ) - (k : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) ≤ (#(e₁ ∪ e₂) : ℝ) := by exact_mod_cast hcard_union_lo
      push_cast at this; linarith
    have hden_le : (#(e₁ ∪ e₂) : ℝ) - (k : ℝ) ≤ (k : ℝ) - 1 := by
      have : (#(e₁ ∪ e₂) : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_union_hi
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul] at this
      push_cast at this; linarith
    have hstep : 1 / ((k : ℝ) - 1) ≤ ((2 : ℝ) - 1) / ((#(e₁ ∪ e₂) : ℝ) - (k : ℝ)) := by
      have hnum : (2 : ℝ) - 1 = 1 := by norm_num
      rw [hnum]
      exact one_div_le_one_div_of_le hden_pos hden_le
    exact hstep.trans hm'
  have hm_pos : 0 < m := lt_of_lt_of_le (by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity) hm_low
  let U_act : Finset U := F.edges.biUnion id
  let v : ℕ := #U_act
  have hkv : k + 1 ≤ v :=
    hcard_union_lo.trans
      (card_le_card (hpair_biU ▸ biUnion_subset_biUnion_of_subset_left id hpair_sub))
  let φ : ↥U_act ≃ Fin v := Fintype.equivFinOfCardEq (Fintype.card_coe U_act)
  let liftEdge : Finset U → Finset (Fin v) := fun e ↦
    (U_act.attach.filter fun x ↦ x.1 ∈ e).image φ
  have hcard_lift : ∀ e ∈ F.edges, #(liftEdge e) = k := fun e he ↦ by
    have he_sub : e ⊆ U_act := fun x hx ↦ mem_biUnion.mpr ⟨e, he, hx⟩
    have hmap : (U_act.attach.filter fun x ↦ x.1 ∈ e).map (Function.Embedding.subtype _) = e := by
      ext x
      simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨he_sub hx, hx⟩⟩
    rw [card_image_of_injective _ φ.injective, ← card_map (Function.Embedding.subtype _),
      hmap, F.edge_card e he]
  have hlift_inj : Set.InjOn liftEdge (F.edges : Set (Finset U)) := fun e₁' he₁' e₂' he₂' hEq ↦ by
    ext x
    constructor
    · intro hx
      have hxU : x ∈ U_act := mem_biUnion.mpr ⟨e₁', he₁', hx⟩
      have hmem : φ ⟨x, hxU⟩ ∈ liftEdge e₂' :=
        hEq ▸ mem_image.mpr ⟨⟨x, hxU⟩, mem_filter.mpr ⟨mem_attach _ _, hx⟩, rfl⟩
      rcases mem_image.mp hmem with ⟨y, hy, hyEq⟩
      have hy1 : y.1 = x := congrArg Subtype.val (φ.injective hyEq)
      exact hy1 ▸ (mem_filter.mp hy).2
    · intro hx
      have hxU : x ∈ U_act := mem_biUnion.mpr ⟨e₂', he₂', hx⟩
      have hmem : φ ⟨x, hxU⟩ ∈ liftEdge e₁' :=
        hEq.symm ▸ mem_image.mpr ⟨⟨x, hxU⟩, mem_filter.mpr ⟨mem_attach _ _, hx⟩, rfl⟩
      rcases mem_image.mp hmem with ⟨y, hy, hyEq⟩
      have hy1 : y.1 = x := congrArg Subtype.val (φ.injective hyEq)
      exact hy1 ▸ (mem_filter.mp hy).2
  let F₀ : UniformHypergraph k (Fin v) :=
    ⟨F.edges.image liftEdge, fun e₀ he₀ ↦ by
      rcases mem_image.mp he₀ with ⟨e, he, rfl⟩
      exact hcard_lift e he⟩
  have hact₀ : F₀.edges.biUnion id = univ := by
    ext j
    simp only [F₀, mem_biUnion, mem_image, id_eq, mem_univ, iff_true]
    have hmem : (φ.symm j).1 ∈ U_act := (φ.symm j).2
    rcases mem_biUnion.mp hmem with ⟨e, he, hje⟩
    refine ⟨liftEdge e, ⟨e, he, rfl⟩,
      mem_image.mpr ⟨φ.symm j, mem_filter.mpr ⟨mem_attach _ _, hje⟩, φ.apply_symm_apply j⟩⟩
  have hF2₀ : 2 ≤ #F₀.edges := by
    have hcard_eq : #F₀.edges = #F.edges := card_image_of_injOn hlift_inj
    have h2 : 2 ≤ #F.edges := hpair_card ▸ card_le_card hpair_sub
    omega
  have hm_ge₀ : ∀ E₀ ⊆ F₀.edges, 2 ≤ #E₀ →
      ((#E₀ : ℝ) - 1) / ((#(E₀.biUnion id) : ℝ) - (k : ℝ)) ≤ m := fun E₀ hE₀ hE₀2 ↦ by
    let E' := F.edges.filter fun e ↦ liftEdge e ∈ E₀
    have hE'sub : E' ⊆ F.edges := filter_subset _ _
    have hE'img : E'.image liftEdge = E₀ := by
      ext e₀
      simp only [E', mem_image, mem_filter]
      constructor
      · rintro ⟨e, ⟨_, he0⟩, rfl⟩; exact he0
      · intro he0
        rcases mem_image.mp (hE₀ he0) with ⟨e, heF, rfl⟩
        exact ⟨e, ⟨heF, he0⟩, rfl⟩
    have hcard_E : #E' = #E₀ := by
      rw [← hE'img, card_image_of_injOn (hlift_inj.mono hE'sub)]
    have hbiU_card : #(E₀.biUnion id) = #(E'.biUnion id) := by
      have hbiU_eq : E₀.biUnion id = (U_act.attach.filter fun x ↦ x.1 ∈ E'.biUnion id).image φ := by
        ext j
        simp only [← hE'img, mem_biUnion, mem_image, id_eq, mem_filter, mem_attach, true_and]
        constructor
        · rintro ⟨_, ⟨e, heE', rfl⟩, hj⟩
          rcases mem_image.mp hj with ⟨x, hx, rfl⟩
          exact ⟨x, ⟨e, heE', (mem_filter.mp hx).2⟩, rfl⟩
        · rintro ⟨x, ⟨e, heE', hxe⟩, rfl⟩
          exact ⟨liftEdge e, ⟨e, heE', rfl⟩,
            mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ _, hxe⟩, rfl⟩⟩
      have hE'biU_sub : E'.biUnion id ⊆ U_act := biUnion_subset_biUnion_of_subset_left id hE'sub
      have hmap : (U_act.attach.filter fun x ↦ x.1 ∈ E'.biUnion id).map
          (Function.Embedding.subtype _) = E'.biUnion id := by
        ext x
        simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hE'biU_sub hx, hx⟩⟩
      rw [hbiU_eq, card_image_of_injective _ φ.injective, ← card_map (Function.Embedding.subtype _),
        hmap]
    rw [← hcard_E, hbiU_card]
    exact hm_ge E' hE'sub (by omega)
  obtain ⟨C, hC, hlim₀⟩ := tendsto_ramsey_bernoulli_reduced hk hq hkv F₀ hact₀ hF2₀
    hm_pos hm_low hm_ge₀
  refine ⟨C, hC, fun p hp hp_ev ↦ ?_⟩
  refine (hlim₀ p hp hp_ev).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  refine sum_congr rfl fun G _ ↦ ?_
  have hiff : (∀ χ : Finset (Fin n) → Fin q, ∃ c : Fin q,
      ∃ f₀ : Fin v → Fin n, Function.Injective f₀ ∧
        ∀ e₀ ∈ F₀.edges, e₀.image f₀ ∈ G ∧ χ (e₀.image f₀) = c) ↔
      (∀ χ : Finset (Fin n) → Fin q, ∃ c : Fin q,
        ∃ f : U → Fin n, Function.Injective f ∧
          ∀ e ∈ F.edges, e.image f ∈ G ∧ χ (e.image f) = c) := by
    refine forall_congr' fun χ ↦ exists_congr fun c ↦ ⟨?_, ?_⟩
    · rintro ⟨f₀, hf₀inj, hf₀⟩
      let A : Finset (Fin N₀) := U_act.map eU.toEmbedding
      let RestU : Finset (Fin N₀) := univ \ A
      let RestN : Finset (Fin n) := univ \ univ.image f₀
      have hcardA : #A = v := by rw [card_map]
      have hcard_RestU : #RestU = N₀ - v := by
        rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hcardA]
      have hcard_RestN : #RestN = n - v := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          card_image_of_injective _ hf₀inj, card_univ, Fintype.card_fin]
      have hle_rest : #RestU ≤ #RestN := by omega
      let eRestU : ↥RestU ≃ Fin #RestU := Fintype.equivFinOfCardEq (Fintype.card_coe RestU)
      let eRestN : Fin #RestN ≃ ↥RestN := (Fintype.equivFinOfCardEq (Fintype.card_coe RestN)).symm
      let ψ : ↥RestU ↪ ↥RestN :=
        eRestU.toEmbedding.trans ((Fin.castLEEmb hle_rest).trans eRestN.toEmbedding)
      have hnotA : ∀ u : U, u ∉ U_act → eU u ∈ RestU := fun u hu ↦
        mem_sdiff.mpr ⟨mem_univ _, fun hm ↦ by
          rcases mem_map.mp hm with ⟨u', hu', hEq⟩
          exact hu (eU.injective hEq ▸ hu')⟩
      let f : U → Fin n := fun u ↦
        if hu : u ∈ U_act then f₀ (φ ⟨u, hu⟩) else (ψ ⟨eU u, hnotA u hu⟩).1
      have hfinj : Function.Injective f := fun u₁ u₂ hEq ↦ by
        dsimp only [f] at hEq
        by_cases h1 : u₁ ∈ U_act <;> by_cases h2 : u₂ ∈ U_act
        · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hEq
          exact congrArg Subtype.val (φ.injective (hf₀inj hEq))
        · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at hEq
          have hmem : f₀ (φ ⟨u₁, h1⟩) ∈ RestN := hEq ▸ (ψ ⟨eU u₂, hnotA u₂ h2⟩).2
          exact absurd (mem_image.mpr ⟨φ ⟨u₁, h1⟩, mem_univ _, rfl⟩) (mem_sdiff.mp hmem).2
        · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)] at hEq
          have hmem : f₀ (φ ⟨u₂, h2⟩) ∈ RestN := hEq.symm ▸ (ψ ⟨eU u₁, hnotA u₁ h1⟩).2
          exact absurd (mem_image.mpr ⟨φ ⟨u₂, h2⟩, mem_univ _, rfl⟩) (mem_sdiff.mp hmem).2
        · rw [dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_right_of_eq_false (eq_false h2)] at hEq
          exact eU.injective (congrArg Subtype.val (ψ.injective (Subtype.ext hEq)))
      refine ⟨f, hfinj, fun e he ↦ ?_⟩
      have himg : e.image f = (liftEdge e).image f₀ := by
        ext y
        simp only [liftEdge, mem_image, mem_filter, mem_attach, true_and]
        constructor
        · rintro ⟨u, hue, rfl⟩
          have hu : u ∈ U_act := mem_biUnion.mpr ⟨e, he, hue⟩
          refine ⟨φ ⟨u, hu⟩, ⟨⟨u, hu⟩, hue, rfl⟩, ?_⟩
          dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hu)]
        · rintro ⟨_, ⟨x, hxe, rfl⟩, rfl⟩
          refine ⟨x.1, hxe, ?_⟩
          dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true x.2)]
      rw [himg]
      exact hf₀ (liftEdge e) (mem_image.mpr ⟨e, he, rfl⟩)
    · rintro ⟨f, hfinj, hf⟩
      let f₀ : Fin v → Fin n := fun j ↦ f (φ.symm j).1
      have hf₀inj : Function.Injective f₀ :=
        hfinj.comp (Subtype.val_injective.comp φ.symm.injective)
      refine ⟨f₀, hf₀inj, fun e₀ he₀ ↦ ?_⟩
      rcases mem_image.mp he₀ with ⟨e, he, rfl⟩
      have himg : (liftEdge e).image f₀ = e.image f := by
        ext y
        simp only [liftEdge, f₀, mem_image, mem_filter, mem_attach, true_and]
        constructor
        · rintro ⟨_, ⟨x, hxe, rfl⟩, rfl⟩
          exact ⟨x.1, hxe, by simp⟩
        · rintro ⟨u, hue, rfl⟩
          have hu : u ∈ U_act := mem_biUnion.mpr ⟨e, he, hue⟩
          exact ⟨φ ⟨u, hu⟩, ⟨⟨u, hu⟩, hue, rfl⟩, by simp⟩
      rw [himg]
      exact hf e he
  by_cases hG : ∀ χ : Finset (Fin n) → Fin q, ∃ c : Fin q,
      ∃ f₀ : Fin v → Fin n, Function.Injective f₀ ∧
        ∀ e₀ ∈ F₀.edges, e₀.image f₀ ∈ G ∧ χ (e₀.image f₀) = c
  · rw [Set.indicator_of_mem hG, Set.indicator_of_mem (hiff.mp hG)]
  · rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem (fun h ↦ hG (hiff.mpr h))]

end GeneralReduction

end TauCeti.UniformHypergraph
