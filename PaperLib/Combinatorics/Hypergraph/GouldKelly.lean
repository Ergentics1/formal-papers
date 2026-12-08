module

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Hypergraph.LinearNibbleIteration
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Near-Perfect Matchings in Regular Linear Uniform Hypergraphs (Gould--Kelly)

This module formalizes the linear specialization of Gould and Kelly's near-perfect-matching
theorem for `(n, a, ε)`-regular `k`-uniform hypergraphs (`Gould and Kelly (2025),
arXiv:2511.11375, Theorem 1.4`) unconditionally under standard Lean axioms (from the
Alon--Kim--Spencer regular near-perfect-matching theorem in
`PaperLib.Combinatorics.Hypergraph.LinearNibbleIteration` via `Fin D × ZMod q` slope-cloning
regularization), together with unconditional base cases, a sharpness counterexample when the
`B * ε ≤ 1` hypothesis is omitted, and ergonomic interfaces for arbitrary finite vertex types
`V : Type u` and set-based `Hypergraph V`.

## Main declarations

- `TauCeti.UniformHypergraph.gouldKelly_base_case_B_one`: unconditional `B = 1` base case
  via the empty matching.
- `TauCeti.UniformHypergraph.gouldKelly_base_case_affineLine`: unconditional perfect-matching
  base case via `exists_regular_linear_uniformHypergraph`.
- `TauCeti.UniformHypergraph.gouldKelly_sharpness_without_eps_bound`: unconditional sharpness
  counterexample showing the theorem fails without `B * ε ≤ 1`.
- `TauCeti.UniformHypergraph.GouldKellyNearPerfectMatchingHypothesis`: explicit `Prop`
  packaging the linear specialization of Gould--Kelly Theorem 1.4 on
  `UniformHypergraph k (Fin n)`.
- `TauCeti.UniformHypergraph.gouldKellyNearPerfectMatchingHypothesis_zero`: vacuous `k = 0`
  case of `GouldKellyNearPerfectMatchingHypothesis`.
- `TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching`: unconditional proof of the linear
  specialization of Gould--Kelly Theorem 1.4 on `UniformHypergraph k (Fin n)`.
- `TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching_fintype`: universe-polymorphic
  interface for `UniformHypergraph k V` on arbitrary `[Fintype V]`, taking an explicit
  `hGK : GouldKellyNearPerfectMatchingHypothesis k` (discharged unconditionally by
  `gouldKelly_nearPerfectMatching k`).
- `Hypergraph.gouldKelly_nearPerfectMatching`: universe-polymorphic interface for set-based
  `Hypergraph V` with `V(H).Finite`, `H.IsUniform k`, and `H.IsLinear`, taking an explicit
  `hGK : TauCeti.UniformHypergraph.GouldKellyNearPerfectMatchingHypothesis k` (discharged
  unconditionally by `TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching k`).

- `Gould and Kelly (2025), arXiv:2511.11375, Theorem 1.4`:
  - `\label{sec:hg-gould-kelly}`: section overview.
  - `\label{prop:hg-gould-kelly-base}`: `TauCeti.UniformHypergraph.gouldKelly_base_case_B_one`,
    `TauCeti.UniformHypergraph.gouldKelly_base_case_affineLine`.
  - `\label{prop:hg-gould-kelly-sharpness}`:
    `TauCeti.UniformHypergraph.gouldKelly_sharpness_without_eps_bound`.
  - `\label{thm:hg-gould-kelly}`: `TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching`.
  - `\label{cor:hg-gould-kelly-interfaces}`:
    `TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching_fintype`,
    `Hypergraph.gouldKelly_nearPerfectMatching`.
-/

@[expose] public section

open Finset Filter
open scoped Hypergraph

namespace TauCeti.UniformHypergraph

/-! ### 1. Logarithm Helpers and Unconditional Base Cases -/

section BaseCases

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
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

private lemma one_le_log_of_three_le {a : ℝ} (ha : 3 ≤ a) : 1 ≤ Real.log a := by
  have hexp : Real.exp 1 ≤ a := exp_one_lt_three.le.trans ha
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hexp

private lemma one_le_log_rpow {a A : ℝ} (ha : 3 ≤ a) (hA : 0 ≤ A) :
    1 ≤ (Real.log a) ^ A :=
  Real.one_le_rpow (one_le_log_of_three_le ha) hA

/-- Unconditional `B = 1` base case of the Gould--Kelly matching bound: for any `k`, `n`,
`A ≥ 0`, `θ : ℝ`, `a ≥ 3`, and `H : UniformHypergraph k (Fin n)`, the empty matching `M = ∅`
satisfies `(n : ℝ) - k * #M ≤ n * 1 ^ (-1 + θ) * (Real.log a) ^ A`. -/
theorem gouldKelly_base_case_B_one {k n : ℕ} {A : ℝ} (hA : 0 ≤ A) (θ : ℝ) {a : ℝ}
    (ha : 3 ≤ a) (H : UniformHypergraph k (Fin n)) :
    ∃ M : Finset (Finset (Fin n)),
      M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
          (n : ℝ) * (1 : ℝ) ^ (-1 + θ) * (Real.log a) ^ A := by
  refine ⟨∅, Finset.empty_subset H.edges, by simp, ?_⟩
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, Real.one_rpow, mul_one]
  exact le_mul_of_one_le_right (Nat.cast_nonneg n) (one_le_log_rpow ha hA)

/-- Unconditional perfect-matching base case via `exists_regular_linear_uniformHypergraph`: for
every `k ≥ 2`, `d ≥ 1`, `A ≥ 0`, `θ : ℝ`, `a ≥ 3`, and `B ≥ 1`, there exist `n ≥ 1` and a
`d`-regular linear `k`-uniform hypergraph `H` on `Fin n` admitting a matching `M` with `0`
uncovered vertices, hence satisfying the Gould--Kelly uncovered-vertex bound. -/
theorem gouldKelly_base_case_affineLine {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {A : ℝ} (hA : 0 ≤ A) (θ : ℝ) {a B : ℝ} (ha : 3 ≤ a) (hB : 1 ≤ B) :
    ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      1 ≤ n ∧ H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = d) ∧
        ∃ M : Finset (Finset (Fin n)),
          M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
            ((n : ℝ) - (k : ℝ) * (#M : ℝ)) = 0 ∧
            ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
              (n : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by
  obtain ⟨n, H, hn, hne, hlin, hdeg, M, hM, hdisj, hperfect⟩ :=
    exists_regular_linear_uniformHypergraph k d hk hd
  refine ⟨n, H, hn, hne, hlin, hdeg, M, hM, hdisj, ?_, ?_⟩
  · have hcast : (k : ℝ) * (#M : ℝ) = (n : ℝ) := by exact_mod_cast hperfect
    linarith
  · have hcast : (k : ℝ) * (#M : ℝ) = (n : ℝ) := by exact_mod_cast hperfect
    have hzero : (n : ℝ) - (k : ℝ) * (#M : ℝ) = 0 := by linarith
    rw [hzero]
    have hB_nonneg : 0 ≤ B ^ (-1 + θ) := Real.rpow_nonneg (zero_le_one.trans hB) (-1 + θ)
    have hlog_nonneg : 0 ≤ (Real.log a) ^ A := zero_le_one.trans (one_le_log_rpow ha hA)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hB_nonneg) hlog_nonneg

end BaseCases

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

/-! ### 2. Sharpness Counterexample Without the `B * ε ≤ 1` Condition -/

section Sharpness

private abbrev SharpV (k q : ℕ) := (Fin 3 ⊕ (Fin (k - 1) × Fin 5)) × ZMod q

private def sharpCoeff (m : ℕ) (u : Fin 3) (v : Fin 5) (s : Fin m) : ℕ :=
  (u.1 * 5 + v.1) * m + s.1 + 1

private lemma sharpCoeff_lt (m : ℕ) (u : Fin 3) (v : Fin 5) (s : Fin m) :
    sharpCoeff m u v s < 15 * m + 1 := by
  have h1 : (u.1 * 5 + v.1) * m ≤ 14 * m := Nat.mul_le_mul_right m (by omega)
  have h2 : s.1 < m := s.2
  unfold sharpCoeff; omega

private lemma sharpCoeff_injective (m : ℕ) :
    Function.Injective (fun t : Fin 3 × Fin 5 × Fin m ↦ sharpCoeff m t.1 t.2.1 t.2.2) := by
  rintro ⟨u₁, v₁, s₁⟩ ⟨u₂, v₂, s₂⟩ hEq
  dsimp only [sharpCoeff] at hEq
  have hbase : (u₁.1 * 5 + v₁.1) * m + s₁.1 = (u₂.1 * 5 + v₂.1) * m + s₂.1 := by omega
  have hdiv : u₁.1 * 5 + v₁.1 = u₂.1 * 5 + v₂.1 := by nlinarith [s₁.2, s₂.2]
  rw [hdiv] at hbase
  have hu : u₁ = u₂ := Fin.ext (by omega)
  have hv : v₁ = v₂ := Fin.ext (by omega)
  have hs : s₁ = s₂ := Fin.ext (by omega)
  rw [hu, hv, hs]

private lemma sharp_natCast_zmod_injOn {q a b : ℕ} (ha : a < q) (hb : b < q)
    (heq : (a : ZMod q) = (b : ZMod q)) : a = b := by
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma eq_of_sharpCoeff_zmod_eq {m q : ℕ} (hmq : 15 * m + 1 ≤ q)
    {u₁ u₂ : Fin 3} {v₁ v₂ : Fin 5} {s₁ s₂ : Fin m}
    (h : (sharpCoeff m u₁ v₁ s₁ : ZMod q) = (sharpCoeff m u₂ v₂ s₂ : ZMod q)) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ s₁ = s₂ := by
  have hcoeff := sharp_natCast_zmod_injOn ((sharpCoeff_lt m u₁ v₁ s₁).trans_le hmq)
    ((sharpCoeff_lt m u₂ v₂ s₂).trans_le hmq) h
  change (fun t : Fin 3 × Fin 5 × Fin m ↦ sharpCoeff m t.1 t.2.1 t.2.2) (u₁, v₁, s₁) =
    (fun t : Fin 3 × Fin 5 × Fin m ↦ sharpCoeff m t.1 t.2.1 t.2.2) (u₂, v₂, s₂) at hcoeff
  have huvs := sharpCoeff_injective m hcoeff
  exact ⟨(Prod.mk.inj huvs).1, (Prod.mk.inj (Prod.mk.inj huvs).2).1,
    (Prod.mk.inj (Prod.mk.inj huvs).2).2⟩

private def sharpEdgeFun (k m q : ℕ) (u : Fin 3) (v : Fin 5) (s : Fin m) (x : ZMod q) :
    Option (Fin (k - 1)) → SharpV k q
  | none => (Sum.inl u, x)
  | some j =>
    (Sum.inr (j, v), x + ((j.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u v s : ℕ) : ZMod q))

private lemma sharpEdgeFun_injective (k m q : ℕ) (u : Fin 3) (v : Fin 5) (s : Fin m)
    (x : ZMod q) : Function.Injective (sharpEdgeFun k m q u v s x) := by
  intro a b hEq
  rcases a with _ | j₁ <;> rcases b with _ | j₂
  · rfl
  · simp [sharpEdgeFun] at hEq
  · simp [sharpEdgeFun] at hEq
  · simp only [sharpEdgeFun, Prod.mk.injEq, Sum.inr.injEq] at hEq
    exact congrArg some hEq.1.1

private def sharpEdge (k m q : ℕ) (u : Fin 3) (v : Fin 5) (s : Fin m) (x : ZMod q) :
    Finset (SharpV k q) :=
  Finset.univ.map ⟨sharpEdgeFun k m q u v s x, sharpEdgeFun_injective k m q u v s x⟩

private lemma card_sharpEdge {k : ℕ} (hk : 3 ≤ k) (m q : ℕ) (u : Fin 3) (v : Fin 5)
    (s : Fin m) (x : ZMod q) : #(sharpEdge k m q u v s x) = k := by
  rw [sharpEdge, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  omega

private lemma mem_sharpEdge_inl {k m q : ℕ} {u u' : Fin 3} {v : Fin 5} {s : Fin m}
    {x y : ZMod q} :
    (Sum.inl u', y) ∈ sharpEdge k m q u v s x ↔ u' = u ∧ y = x := by
  rw [sharpEdge, Finset.mem_map]
  constructor
  · rintro ⟨a, _, ha⟩
    rcases a with _ | j
    · simp only [sharpEdgeFun, Function.Embedding.coeFn_mk, Prod.mk.injEq, Sum.inl.injEq] at ha
      exact ⟨ha.1.symm, ha.2.symm⟩
    · simp [sharpEdgeFun] at ha
  · rintro ⟨rfl, rfl⟩
    exact ⟨none, Finset.mem_univ _, rfl⟩

private lemma mem_sharpEdge_inr {k m q : ℕ} {u : Fin 3} {v v' : Fin 5} {s : Fin m}
    {j : Fin (k - 1)} {x y : ZMod q} :
    (Sum.inr (j, v'), y) ∈ sharpEdge k m q u v s x ↔
      v' = v ∧ y = x + ((j.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u v s : ℕ) : ZMod q) := by
  rw [sharpEdge, Finset.mem_map]
  constructor
  · rintro ⟨a, _, ha⟩
    rcases a with _ | j'
    · simp [sharpEdgeFun] at ha
    · simp only [sharpEdgeFun, Function.Embedding.coeFn_mk, Prod.mk.injEq, Sum.inr.injEq,
        Prod.mk.injEq] at ha
      rcases ha with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨some j, Finset.mem_univ _, rfl⟩

private lemma sharpEdge_injective {k m q : ℕ} (hk : 3 ≤ k) (hq : max k (15 * m + 1) ≤ q) :
    Function.Injective
      (fun p : Fin 3 × Fin 5 × Fin m × ZMod q ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨u₁, v₁, s₁, x₁⟩ ⟨u₂, v₂, s₂, x₂⟩ hEq
  dsimp only at hEq
  have hinl : (Sum.inl u₁, x₁) ∈ sharpEdge k m q u₂ v₂ s₂ x₂ :=
    hEq ▸ mem_sharpEdge_inl.mpr ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inl.mp hinl
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  have hinr : (Sum.inr (j₀, v₁),
      x₁ + ((j₀.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u₁ v₁ s₁ : ℕ) : ZMod q)) ∈
      sharpEdge k m q u₁ v₂ s₂ x₁ :=
    hEq ▸ mem_sharpEdge_inr.mpr ⟨rfl, rfl⟩
  obtain ⟨rfl, hy⟩ := mem_sharpEdge_inr.mp hinr
  have hcoeff_mod : (sharpCoeff m u₁ v₁ s₁ : ZMod q) = (sharpCoeff m u₁ v₁ s₂ : ZMod q) := by
    simpa [j₀] using add_left_cancel hy
  obtain ⟨_, _, rfl⟩ := eq_of_sharpCoeff_zmod_eq ((le_max_right _ _).trans hq) hcoeff_mod
  rfl

private def sharpHypergraph (k m q : ℕ) [NeZero q] (hk : 3 ≤ k) :
    UniformHypergraph k (SharpV k q) where
  edges := (Finset.univ : Finset (Fin 3 × Fin 5 × Fin m × ZMod q)).image
    fun p ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2
  edge_card _ he := by
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact card_sharpEdge hk m q p.1 p.2.1 p.2.2.1 p.2.2.2

private lemma mem_edges_sharpHypergraph_iff {k m q : ℕ} [NeZero q] (hk : 3 ≤ k)
    {e : Finset (SharpV k q)} :
    e ∈ (sharpHypergraph k m q hk).edges ↔
      ∃ (u : Fin 3) (v : Fin 5) (s : Fin m) (x : ZMod q), sharpEdge k m q u v s x = e := by
  simp [sharpHypergraph]

private lemma sharpHypergraph_eq_of_inl_inr {k m q : ℕ} (hq_prime : Nat.Prime q)
    (hkq : k ≤ q) (hmq : 15 * m + 1 ≤ q) {u₁ u₂ : Fin 3} {v₁ v₂ : Fin 5} {s₁ s₂ : Fin m}
    {x₁ x₂ : ZMod q} {a : Fin 3} {y₁ y₂ : ZMod q} {j : Fin (k - 1)} {b : Fin 5}
    (h1a : (Sum.inl a, y₁) ∈ sharpEdge k m q u₁ v₁ s₁ x₁)
    (h1b : (Sum.inl a, y₁) ∈ sharpEdge k m q u₂ v₂ s₂ x₂)
    (h2a : (Sum.inr (j, b), y₂) ∈ sharpEdge k m q u₁ v₁ s₁ x₁)
    (h2b : (Sum.inr (j, b), y₂) ∈ sharpEdge k m q u₂ v₂ s₂ x₂) :
    sharpEdge k m q u₁ v₁ s₁ x₁ = sharpEdge k m q u₂ v₂ s₂ x₂ := by
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inl.mp h1a
  obtain ⟨hu, hx⟩ := mem_sharpEdge_inl.mp h1b
  subst hu; subst hx
  obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inr.mp h2a
  obtain ⟨hv, hy⟩ := mem_sharpEdge_inr.mp h2b
  subst hv
  have hmul : ((j.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m a b s₁ : ℕ) : ZMod q) =
      ((j.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m a b s₂ : ℕ) : ZMod q) := add_left_cancel hy
  have hj_ne : ((j.1 + 1 : ℕ) : ZMod q) ≠ 0 := fun h0 ↦ by
    have h0' : ((j.1 + 1 : ℕ) : ZMod q) = ((0 : ℕ) : ZMod q) := by simpa using h0
    have h0'' := sharp_natCast_zmod_injOn ((by omega : j.1 + 1 < k).trans_le hkq) hq_prime.pos h0'
    omega
  obtain ⟨_, _, rfl⟩ := eq_of_sharpCoeff_zmod_eq hmq (mul_left_cancel₀ hj_ne hmul)
  rfl

private lemma isLinear_sharpHypergraph {k m q : ℕ} [NeZero q] (hk : 3 ≤ k)
    (hq_prime : Nat.Prime q) (hq : max k (15 * m + 1) ≤ q) :
    (sharpHypergraph k m q hk).IsLinear := by
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  have hkq : k ≤ q := (le_max_left _ _).trans hq
  have hmq : 15 * m + 1 ≤ q := (le_max_right _ _).trans hq
  rw [isLinear_iff]
  intro e₁ he₁ e₂ he₂ hne
  obtain ⟨u₁, v₁, s₁, x₁, rfl⟩ := (mem_edges_sharpHypergraph_iff hk).mp he₁
  obtain ⟨u₂, v₂, s₂, x₂, rfl⟩ := (mem_edges_sharpHypergraph_iff hk).mp he₂
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  rw [Finset.mem_inter] at hw₁ hw₂
  rcases w₁ with ⟨p₁, y₁⟩; rcases w₂ with ⟨p₂, y₂⟩
  rcases p₁ with a₁ | ⟨j₁, b₁⟩ <;> rcases p₂ with a₂ | ⟨j₂, b₂⟩
  · obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inl.mp hw₁.1
    obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inl.mp hw₂.1
    rfl
  · exact absurd (sharpHypergraph_eq_of_inl_inr hq_prime hkq hmq
      hw₁.1 hw₁.2 hw₂.1 hw₂.2) hne
  · exact absurd (sharpHypergraph_eq_of_inl_inr hq_prime hkq hmq
      hw₂.1 hw₂.2 hw₁.1 hw₁.2) hne
  · obtain ⟨hb₁, rfl⟩ := mem_sharpEdge_inr.mp hw₁.1
    obtain ⟨_, hy1⟩ := mem_sharpEdge_inr.mp hw₁.2
    obtain ⟨hb₃, rfl⟩ := mem_sharpEdge_inr.mp hw₂.1
    obtain ⟨_, hy2⟩ := mem_sharpEdge_inr.mp hw₂.2
    by_cases hj : j₁ = j₂
    · rw [hj, hb₁, hb₃]
    · have hj_ne : ((j₁.1 + 1 : ℕ) : ZMod q) - ((j₂.1 + 1 : ℕ) : ZMod q) ≠ 0 := fun h0 ↦ by
        have heq := sharp_natCast_zmod_injOn ((by omega : j₁.1 + 1 < k).trans_le hkq)
          ((by omega : j₂.1 + 1 < k).trans_le hkq) (sub_eq_zero.mp h0)
        exact hj (Fin.ext (by omega))
      have hmul : (((j₁.1 + 1 : ℕ) : ZMod q) - ((j₂.1 + 1 : ℕ) : ZMod q)) *
          (((sharpCoeff m u₁ v₁ s₁ : ℕ) : ZMod q) -
            ((sharpCoeff m u₂ v₂ s₂ : ℕ) : ZMod q)) = 0 := by
        calc (((j₁.1 + 1 : ℕ) : ZMod q) - ((j₂.1 + 1 : ℕ) : ZMod q)) *
              (((sharpCoeff m u₁ v₁ s₁ : ℕ) : ZMod q) - ((sharpCoeff m u₂ v₂ s₂ : ℕ) : ZMod q))
            = (x₁ + ((j₁.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u₁ v₁ s₁ : ℕ) : ZMod q) -
                (x₂ + ((j₁.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u₂ v₂ s₂ : ℕ) : ZMod q))) -
              (x₁ + ((j₂.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m u₁ v₁ s₁ : ℕ) : ZMod q) -
                (x₂ + ((j₂.1 + 1 : ℕ) : ZMod q) *
                  ((sharpCoeff m u₂ v₂ s₂ : ℕ) : ZMod q))) := by ring
          _ = 0 := by rw [hy1, hy2, sub_self, sub_self, sub_zero]
      have hcoeff_mod : (sharpCoeff m u₁ v₁ s₁ : ZMod q) = (sharpCoeff m u₂ v₂ s₂ : ZMod q) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hj_ne)
      obtain ⟨rfl, rfl, rfl⟩ := eq_of_sharpCoeff_zmod_eq hmq hcoeff_mod
      have hx : x₁ = x₂ := add_right_cancel hy1
      subst hx
      exact (hne rfl).elim

private lemma degree_sharpHypergraph_inl {k m q : ℕ} [NeZero q] (hk : 3 ≤ k)
    (hq : max k (15 * m + 1) ≤ q) (u : Fin 3) (x : ZMod q) :
    (sharpHypergraph k m q hk).degree (Sum.inl u, x) = 5 * m := by
  let f : Fin 5 × Fin m → Finset (SharpV k q) := fun p ↦ sharpEdge k m q u p.1 p.2 x
  have hfinj : Function.Injective f := fun p₁ p₂ hEq ↦ by
    change (fun p : Fin 3 × Fin 5 × Fin m × ZMod q ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2)
      (u, p₁.1, p₁.2, x) =
      (fun p : Fin 3 × Fin 5 × Fin m × ZMod q ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2)
      (u, p₂.1, p₂.2, x) at hEq
    have h := sharpEdge_injective hk hq hEq
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
  have hinc : (sharpHypergraph k m q hk).incEdges (Sum.inl u, x) = Finset.univ.image f := by
    ext e
    simp only [mem_incEdges_iff, mem_edges_sharpHypergraph_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u', v', s', x', rfl⟩, hin⟩
      obtain ⟨rfl, rfl⟩ := mem_sharpEdge_inl.mp hin
      exact ⟨(v', s'), rfl⟩
    · rintro ⟨⟨v', s'⟩, rfl⟩
      exact ⟨⟨u, v', s', x, rfl⟩, mem_sharpEdge_inl.mpr ⟨rfl, rfl⟩⟩
  rw [degree_def, hinc, Finset.card_image_of_injective _ hfinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma degree_sharpHypergraph_inr {k m q : ℕ} [NeZero q] (hk : 3 ≤ k)
    (hq : max k (15 * m + 1) ≤ q) (j : Fin (k - 1)) (v : Fin 5) (y : ZMod q) :
    (sharpHypergraph k m q hk).degree (Sum.inr (j, v), y) = 3 * m := by
  let f : Fin 3 × Fin m → Finset (SharpV k q) := fun p ↦
    sharpEdge k m q p.1 v p.2
      (y - ((j.1 + 1 : ℕ) : ZMod q) * ((sharpCoeff m p.1 v p.2 : ℕ) : ZMod q))
  have hfinj : Function.Injective f := fun p₁ p₂ hEq ↦ by
    change (fun p : Fin 3 × Fin 5 × Fin m × ZMod q ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2)
      (p₁.1, v, p₁.2, _) =
      (fun p : Fin 3 × Fin 5 × Fin m × ZMod q ↦ sharpEdge k m q p.1 p.2.1 p.2.2.1 p.2.2.2)
      (p₂.1, v, p₂.2, _) at hEq
    have h := sharpEdge_injective hk hq hEq
    exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
  have hinc : (sharpHypergraph k m q hk).incEdges (Sum.inr (j, v), y) = Finset.univ.image f := by
    ext e
    simp only [mem_incEdges_iff, mem_edges_sharpHypergraph_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u', v', s', x', rfl⟩, hin⟩
      obtain ⟨rfl, hy⟩ := mem_sharpEdge_inr.mp hin
      exact ⟨(u', s'), by dsimp only [f]; rw [← eq_sub_of_add_eq hy.symm]⟩
    · rintro ⟨⟨u', s'⟩, rfl⟩
      exact ⟨⟨u', v, s', _, rfl⟩, mem_sharpEdge_inr.mpr ⟨rfl, by ring⟩⟩
  rw [degree_def, hinc, Finset.card_image_of_injective _ hfinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma matching_card_le_sharpHypergraph {k m q : ℕ} [NeZero q] (hk : 3 ≤ k)
    {M : Finset (Finset (SharpV k q))} (hM : M ⊆ (sharpHypergraph k m q hk).edges)
    (hdisj : (M : Set (Finset (SharpV k q))).PairwiseDisjoint id) : #M ≤ 3 * q := by
  let S : Finset (SharpV k q) :=
    (Finset.univ : Finset (Fin 3 × ZMod q)).image fun p ↦ (Sum.inl p.1, p.2)
  have hS_inj : Function.Injective (fun p : Fin 3 × ZMod q ↦ ((Sum.inl p.1, p.2) : SharpV k q)) :=
    fun _ _ h ↦ Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hS_card : #S = 3 * q := by
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ZMod.card q]
  have hmeet : ∀ e ∈ M, 1 ≤ #(e ∩ S) := fun e he ↦ by
    obtain ⟨u, v, s, x, rfl⟩ := (mem_edges_sharpHypergraph_iff hk).mp (hM he)
    exact Finset.card_pos.mpr ⟨(Sum.inl u, x), Finset.mem_inter.mpr
      ⟨mem_sharpEdge_inl.mpr ⟨rfl, rfl⟩,
        Finset.mem_image.mpr ⟨(u, x), Finset.mem_univ _, rfl⟩⟩⟩
  have hdisj_inter : (M : Set (Finset (SharpV k q))).PairwiseDisjoint (fun e ↦ e ∩ S) :=
    fun _ he₁ _ he₂ hne ↦ (hdisj he₁ he₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  calc #M = ∑ _e ∈ M, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ e ∈ M, #(e ∩ S) := Finset.sum_le_sum hmeet
    _ = #(M.biUnion fun e ↦ e ∩ S) := (Finset.card_biUnion hdisj_inter).symm
    _ ≤ #S := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
    _ = 3 * q := hS_card

private lemma exists_large_mul_four_for_sharpness {k : ℕ} (hk : 3 ≤ k) {A θ : ℝ} (hA : 0 ≤ A)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (a₀ : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧
      let a : ℝ := 4 * (m : ℝ)
      let B : ℝ := a ^ (((k : ℝ) - 1)⁻¹)
      a₀ ≤ a ∧ 3 ≤ a ∧ 1 ≤ B ∧ ¬ B * (1 / 4 : ℝ) ≤ 1 ∧
        B ^ (-1 + θ) * (Real.log a) ^ A < 1 / 5 := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let δ : ℝ := (1 - θ) / ((k : ℝ) - 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hθ₁) hk1
  let α : ℝ := δ / (2 * (A + 1))
  have hα : 0 < α := div_pos hδ (by positivity)
  let C : ℝ := α⁻¹ ^ A
  have hC : 0 < C := Real.rpow_pos_of_pos (inv_pos.mpr hα) A
  let R : ℝ := max a₀ (max ((4 : ℝ) ^ k) (max 3 ((5 * C + 1) ^ (2 / δ))))
  obtain ⟨m, hmR⟩ := exists_nat_gt (R / 4)
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have h3le : 3 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [hm_zero, Nat.cast_zero] at hmR
    linarith
  refine ⟨m, hm1, ?_⟩
  dsimp only
  set a : ℝ := 4 * (m : ℝ)
  set B : ℝ := a ^ (((k : ℝ) - 1)⁻¹)
  have ha_ge_R : R ≤ a := by linarith
  have ha0 : a₀ ≤ a := (le_max_left _ _).trans ha_ge_R
  have ha_4k : (4 : ℝ) ^ k ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha_ge_R)
  have ha3 : 3 ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha_ge_R))
  have ha_pos : 0 < a := by linarith
  have ha_gt_4k1 : (4 : ℝ) ^ (k - 1) < a := by
    have h4pow : (4 : ℝ) ^ (k - 1) < (4 : ℝ) ^ k := by
      have : k = (k - 1) + 1 := by omega
      nth_rw 2 [this]; rw [pow_succ]; linarith [show (0 : ℝ) < (4 : ℝ) ^ (k - 1) by positivity]
    exact h4pow.trans_le ha_4k
  have hB_gt_4 : 4 < B := by
    have h4_eq : ((4 : ℝ) ^ (k - 1)) ^ (((k : ℝ) - 1)⁻¹) = 4 := by
      have hcast : ((4 : ℝ) ^ (k - 1)) = (4 : ℝ) ^ ((k : ℝ) - 1) := by
        rw [← Real.rpow_natCast (4 : ℝ) (k - 1), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hk1.ne', Real.rpow_one]
    exact h4_eq ▸ Real.rpow_lt_rpow (by positivity) ha_gt_4k1 (inv_pos.mpr hk1)
  have ha_gt_pow : (5 * C) ^ (2 / δ) < a := by
    have hlt := Real.rpow_lt_rpow (by positivity) (by linarith : 5 * C < 5 * C + 1)
      (div_pos zero_lt_two hδ)
    exact hlt.trans_le
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha_ge_R)
  have ha_rpow_gt : 5 * C < a ^ (δ / 2) := by
    have h1 := Real.rpow_lt_rpow (by positivity) ha_gt_pow (half_pos hδ)
    have hexp_eq : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
    rwa [← Real.rpow_mul (by positivity), hexp_eq, Real.rpow_one] at h1
  have hlog_le : Real.log a ≤ α⁻¹ * a ^ α := by
    have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha_pos α)
    rw [Real.log_rpow ha_pos] at h0
    have h1 : α * Real.log a ≤ a ^ α := by linarith
    calc Real.log a = α⁻¹ * (α * Real.log a) := by
          rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      _ ≤ α⁻¹ * a ^ α := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hα).le
  have hlog_pow : (Real.log a) ^ A ≤ C * a ^ (α * A) := by
    have hlog_nonneg : 0 ≤ Real.log a := zero_le_one.trans (one_le_log_of_three_le ha3)
    calc (Real.log a) ^ A ≤ (α⁻¹ * a ^ α) ^ A := Real.rpow_le_rpow hlog_nonneg hlog_le hA
      _ = α⁻¹ ^ A * (a ^ α) ^ A := Real.mul_rpow (inv_pos.mpr hα).le (Real.rpow_nonneg ha_pos.le α)
      _ = C * a ^ (α * A) := by rw [← Real.rpow_mul ha_pos.le]
  have hB_exp : B ^ (-1 + θ) = a ^ (-δ) := by
    dsimp only [B, δ]; rw [← Real.rpow_mul ha_pos.le]; congr 1; ring
  have hexp_le : α * A - δ ≤ -(δ / 2) := by
    have hmul : α * A ≤ α * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) hα.le
    have hhalf : α * (A + 1) = δ / 2 := by
      dsimp only [α]
      have hne : A + 1 ≠ 0 := by linarith
      field_simp [hne]
    linarith
  have hbound : B ^ (-1 + θ) * (Real.log a) ^ A < 1 / 5 := by
    calc B ^ (-1 + θ) * (Real.log a) ^ A
        = a ^ (-δ) * (Real.log a) ^ A := by rw [hB_exp]
      _ ≤ a ^ (-δ) * (C * a ^ (α * A)) :=
          mul_le_mul_of_nonneg_left hlog_pow (Real.rpow_nonneg ha_pos.le _)
      _ = C * a ^ (α * A - δ) := by
          rw [mul_left_comm, ← Real.rpow_add ha_pos, sub_eq_add_neg, add_comm]
      _ ≤ C * a ^ (-(δ / 2)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le) hC.le
      _ = C / a ^ (δ / 2) := by rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv]
      _ < C / (5 * C) := div_lt_div_of_pos_left hC (by positivity) ha_rpow_gt
      _ = 1 / 5 := by have hCne : C ≠ 0 := hC.ne'; field_simp [hCne]
  exact ⟨ha0, ha3, by linarith, by linarith, hbound⟩

/-- **Sharpness counterexample without the `B * ε ≤ 1` hypothesis**: for every `k ≥ 3`, `A ≥ 0`,
`0 < θ < 1`, and `a₀ : ℝ`, taking `ε = 1 / 4` and `B = a ^ ((k - 1)⁻¹)`, there exist `a ≥ a₀`,
`n ≥ 1`, and a linear `k`-uniform hypergraph `H` on `Fin n` that is `(n, a, ε)`-regular with
`1 ≤ B ≤ a ^ ((k - 1)⁻¹)` (while `B * ε ≤ 1` fails), such that every matching `M ⊆ H.edges`
leaves strictly more than `n * B ^ (-1 + θ) * (Real.log a) ^ A` vertices uncovered. -/
theorem gouldKelly_sharpness_without_eps_bound {k : ℕ} (hk : 3 ≤ k)
    {A θ : ℝ} (hA : 0 ≤ A) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (a₀ : ℝ) :
    ∃ (a ε B : ℝ),
      0 < ε ∧ ε < 1 ∧ a₀ ≤ a ∧ 1 ≤ B ∧ B ≤ a ^ (((k : ℝ) - 1)⁻¹) ∧ ¬ B * ε ≤ 1 ∧
        ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
          1 ≤ n ∧ H.IsLinear ∧
            (∀ v : Fin n, (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) ∧
            ∀ M : Finset (Finset (Fin n)),
              M ⊆ H.edges → (M : Set (Finset (Fin n))).PairwiseDisjoint id →
                (n : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A < ((n : ℝ) - (k : ℝ) * (#M : ℝ)) := by
  obtain ⟨m, hm, ha₀, _, hB1, hBeps, hbound⟩ :=
    exists_large_mul_four_for_sharpness hk hA hθ₀ hθ₁ a₀
  obtain ⟨q, hq, hq_prime⟩ := Nat.exists_infinite_primes (max k (15 * m + 1))
  have hq_ne : NeZero q := ⟨hq_prime.ne_zero⟩
  let H₀ : UniformHypergraph k (SharpV k q) := sharpHypergraph k m q hk
  let n : ℕ := Fintype.card (SharpV k q)
  let φ : SharpV k q ≃ Fin n := Fintype.equivFin (SharpV k q)
  let H : UniformHypergraph k (Fin n) := H₀.mapEquiv φ
  have hn_eq : n = (3 + 5 * (k - 1)) * q := by
    simp only [n, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, ZMod.card q]
    ring_nf
  have hn_pos : 1 ≤ n := by
    rw [hn_eq]
    exact Nat.mul_pos (by omega) hq_prime.pos
  have hlin : H.IsLinear := (isLinear_sharpHypergraph hk hq_prime hq).mapEquiv φ
  have hdeg : ∀ v : Fin n,
      (1 - (1 / 4 : ℝ)) * (4 * (m : ℝ)) ≤ (H.degree v : ℝ) ∧
        (H.degree v : ℝ) ≤ (1 + (1 / 4 : ℝ)) * (4 * (m : ℝ)) := fun v ↦ by
    rw [degree_mapEquiv H₀ φ v]
    rcases φ.symm v with ⟨p, y⟩
    rcases p with u | ⟨j, v'⟩
    · rw [degree_sharpHypergraph_inl hk hq u y]; push_cast; constructor <;> linarith
    · rw [degree_sharpHypergraph_inr hk hq j v' y]; push_cast; constructor <;> linarith
  refine ⟨4 * (m : ℝ), 1 / 4, (4 * (m : ℝ)) ^ (((k : ℝ) - 1)⁻¹), by norm_num, by norm_num,
    ha₀, hB1, le_rfl, hBeps, n, H, hn_pos, hlin, hdeg, ?_⟩
  intro M hM hdisj
  obtain ⟨M₀, hM₀, hM₀_disj, hcardM₀⟩ := matching_mapEquiv_back φ H₀ hM hdisj
  have hM_le : #M ≤ 3 * q := hcardM₀ ▸ matching_card_le_sharpHypergraph hk hM₀ hM₀_disj
  let c : ℕ := #M
  have hk_mul_le : k * c ≤ k * (3 * q) := Nat.mul_le_mul_left k hM_le
  have hgap_nat : 5 * (n - k * c) ≥ n := by
    rw [hn_eq]
    have h2 : k * c ≤ 3 * k * q := by linarith
    have h3 := Nat.sub_le_sub_left h2 ((3 + 5 * (k - 1)) * q)
    calc 5 * ((3 + 5 * (k - 1)) * q - k * c)
        ≥ 5 * ((3 + 5 * (k - 1)) * q - 3 * k * q) := Nat.mul_le_mul_left 5 h3
      _ = (5 * ((3 + 5 * (k - 1)) - 3 * k)) * q := by rw [← Nat.sub_mul, mul_assoc]
      _ ≥ (3 + 5 * (k - 1)) * q := Nat.mul_le_mul_right q (by omega)
  have hgap_real : (n : ℝ) / 5 ≤ (n : ℝ) - (k : ℝ) * (#M : ℝ) := by
    have hle_n : k * #M ≤ n := by
      change k * c ≤ n; rw [hn_eq]
      exact hk_mul_le.trans (by nlinarith [show 3 * k ≤ 3 + 5 * (k - 1) by omega])
    have hcast : ((5 * (n - k * c) : ℕ) : ℝ) ≥ (n : ℝ) := by exact_mod_cast hgap_nat
    change ((5 * (n - k * #M) : ℕ) : ℝ) ≥ (n : ℝ) at hcast
    rw [Nat.cast_mul, Nat.cast_sub hle_n, Nat.cast_mul] at hcast
    push_cast at hcast; linarith
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  calc (n : ℝ) * ((4 * (m : ℝ)) ^ (((k : ℝ) - 1)⁻¹)) ^ (-1 + θ) * (Real.log (4 * (m : ℝ))) ^ A
      = (n : ℝ) * (((4 * (m : ℝ)) ^ (((k : ℝ) - 1)⁻¹)) ^ (-1 + θ) *
          (Real.log (4 * (m : ℝ))) ^ A) := by ring
    _ < (n : ℝ) * (1 / 5 : ℝ) := mul_lt_mul_of_pos_left hbound hn_real_pos
    _ = (n : ℝ) / 5 := by ring
    _ ≤ (n : ℝ) - (k : ℝ) * (#M : ℝ) := hgap_real

end Sharpness

/-! ### 3. Slope-Cloning Regularization, Gould--Kelly Theorem, and Interfaces -/

section GouldKellyTheorem

private abbrev CloneSlot {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D : ℕ) :=
  Σ u : Fin n, Fin (D - H.degree u)

private abbrev CloneV {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ) :=
  (Fin n × Fin D × ZMod q) ⊕ (CloneSlot H D × Fin (k - 1) × ZMod q)

private def cloneCopyFun {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (r : Fin D) (x : ZMod q) : Fin n ↪ CloneV H D q :=
  ⟨fun v ↦ Sum.inl (v, r, x), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1⟩

private def cloneCopyEdge {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (e : Finset (Fin n)) (r : Fin D) (x : ZMod q) : Finset (CloneV H D q) :=
  e.map (cloneCopyFun H D q r x)

private lemma mem_cloneCopyEdge_inl {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    {e : Finset (Fin n)} {r r' : Fin D} {x x' : ZMod q} {v : Fin n} :
    Sum.inl (v, r', x') ∈ cloneCopyEdge H D q e r x ↔ v ∈ e ∧ r' = r ∧ x' = x := by
  simp only [cloneCopyEdge, Finset.mem_map]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by dsimp [cloneCopyFun] at h; cases h; exact ⟨hu, rfl, rfl⟩,
    fun ⟨hv, hr, hx⟩ ↦ ⟨v, hv, by subst hr hx; rfl⟩⟩

private lemma not_mem_cloneCopyEdge_inr {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    {e : Finset (Fin n)} {r : Fin D} {x : ZMod q}
    {w : CloneSlot H D × Fin (k - 1) × ZMod q} :
    Sum.inr w ∉ cloneCopyEdge H D q e r x := by simp [cloneCopyEdge, cloneCopyFun]

private def cloneCrossFun {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (s : CloneSlot H D) (r : Fin D) (x : ZMod q) : Option (Fin (k - 1)) → CloneV H D q
  | none => Sum.inl (s.1, r, x)
  | some j => Sum.inr (s, j, x + ((j.1 + 1 : ℕ) : ZMod q) * (r.1 : ZMod q))

private lemma cloneCrossFun_injective {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (s : CloneSlot H D) (r : Fin D) (x : ZMod q) :
    Function.Injective (cloneCrossFun H D q s r x) := by
  rintro (_ | j₁) (_ | j₂) hEq
  · rfl
  · simp [cloneCrossFun] at hEq
  · simp [cloneCrossFun] at hEq
  · exact congrArg some (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hEq)).2).1

private def cloneCrossEdge {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (s : CloneSlot H D) (r : Fin D) (x : ZMod q) : Finset (CloneV H D q) :=
  Finset.univ.map ⟨cloneCrossFun H D q s r x, cloneCrossFun_injective H D q s r x⟩

private lemma mem_cloneCrossEdge_inl {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    {s : CloneSlot H D} {r r' : Fin D} {x x' : ZMod q} {v : Fin n} :
    Sum.inl (v, r', x') ∈ cloneCrossEdge H D q s r x ↔ v = s.1 ∧ r' = r ∧ x' = x := by
  simp only [cloneCrossEdge, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_ | j, hEq⟩
    · simp only [cloneCrossFun, Sum.inl.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq; exact ⟨rfl, rfl, rfl⟩
    · simp [cloneCrossFun] at hEq
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨none, rfl⟩

private lemma mem_cloneCrossEdge_inr {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    {s s' : CloneSlot H D} {r : Fin D} {x y : ZMod q} {j : Fin (k - 1)} :
    Sum.inr (s', j, y) ∈ cloneCrossEdge H D q s r x ↔
      s' = s ∧ y = x + ((j.1 + 1 : ℕ) : ZMod q) * (r.1 : ZMod q) := by
  simp only [cloneCrossEdge, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_ | j', hEq⟩
    · simp [cloneCrossFun] at hEq
    · simp only [cloneCrossFun, Sum.inr.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, hy⟩ := hEq; exact ⟨rfl, hy.symm⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨some j, rfl⟩

private lemma cloneCopyEdge_ne_cloneCrossEdge {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (e : Finset (Fin n)) (r₁ : Fin D) (x₁ : ZMod q)
    (s : CloneSlot H D) (r₂ : Fin D) (x₂ : ZMod q) :
    cloneCopyEdge H D q e r₁ x₁ ≠ cloneCrossEdge H D q s r₂ x₂ := fun hEq ↦
  not_mem_cloneCopyEdge_inr H D q
    (hEq ▸ (mem_cloneCrossEdge_inr H D q (j := ⟨0, by omega⟩)).mpr ⟨rfl, rfl⟩)

private lemma cloneCopyEdge_eq_of_mem {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (D q : ℕ) {e₁ e₂ : Finset (Fin n)} (he₁ : e₁ ∈ H.edges)
    {r₁ r₂ : Fin D} {x₁ x₂ : ZMod q}
    (hEq : cloneCopyEdge H D q e₁ r₁ x₁ = cloneCopyEdge H D q e₂ r₂ x₂) :
    e₁ = e₂ ∧ r₁ = r₂ ∧ x₁ = x₂ := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [H.edge_card e₁ he₁]; omega)
  obtain ⟨_, rfl, rfl⟩ := (mem_cloneCopyEdge_inl H D q).mp
    (hEq ▸ (mem_cloneCopyEdge_inl H D q).mpr ⟨hv₀, rfl, rfl⟩)
  refine ⟨Finset.ext fun v ↦ ?_, rfl, rfl⟩
  have hiff : Sum.inl (v, r₁, x₁) ∈ cloneCopyEdge H D q e₁ r₁ x₁ ↔
      Sum.inl (v, r₁, x₁) ∈ cloneCopyEdge H D q e₂ r₁ x₁ := by rw [hEq]
  simpa [mem_cloneCopyEdge_inl] using hiff

private lemma cloneCrossEdge_eq {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (D q : ℕ) {s₁ s₂ : CloneSlot H D} {r₁ r₂ : Fin D}
    {x₁ x₂ : ZMod q} (hEq : cloneCrossEdge H D q s₁ r₁ x₁ = cloneCrossEdge H D q s₂ r₂ x₂) :
    s₁ = s₂ ∧ r₁ = r₂ ∧ x₁ = x₂ := by
  obtain ⟨_, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp
    (hEq ▸ (mem_cloneCrossEdge_inl H D q).mpr ⟨rfl, rfl, rfl⟩)
  obtain ⟨rfl, _⟩ := (mem_cloneCrossEdge_inr H D q (j := ⟨0, by omega⟩)).mp
    (hEq ▸ (mem_cloneCrossEdge_inr H D q (j := ⟨0, by omega⟩)).mpr ⟨rfl, rfl⟩)
  exact ⟨rfl, rfl, rfl⟩

private def cloneHypergraph {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (D q : ℕ) [NeZero q] :
    UniformHypergraph k (CloneV H D q) where
  edges :=
    (H.edges ×ˢ (Finset.univ : Finset (Fin D × ZMod q))).image
        (fun p ↦ cloneCopyEdge H D q p.1 p.2.1 p.2.2) ∪
      (Finset.univ : Finset (CloneSlot H D × Fin D × ZMod q)).image
        (fun p ↦ cloneCrossEdge H D q p.1 p.2.1 p.2.2)
  edge_card _ he := by
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_image.mp he with ⟨⟨e, r, x⟩, hmem, rfl⟩
      rw [cloneCopyEdge, Finset.card_map]; exact H.edge_card e (Finset.mem_product.mp hmem).1
    · rcases Finset.mem_image.mp he with ⟨⟨s, r, x⟩, _, rfl⟩
      rw [cloneCrossEdge, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      omega

private lemma mem_cloneHypergraph_edges_iff {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (D q : ℕ) [NeZero q] {e : Finset (CloneV H D q)} :
    e ∈ (cloneHypergraph hk H D q).edges ↔
      (∃ f ∈ H.edges, ∃ (r : Fin D) (x : ZMod q), cloneCopyEdge H D q f r x = e) ∨
      (∃ (s : CloneSlot H D) (r : Fin D) (x : ZMod q), cloneCrossEdge H D q s r x = e) := by
  simp only [cloneHypergraph, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and, and_true, Prod.exists]
  exact ⟨fun h ↦ h.elim (fun ⟨f, r, x, hf, hEq⟩ ↦ Or.inl ⟨f, hf, r, x, hEq⟩) Or.inr,
    fun h ↦ h.elim (fun ⟨f, hf, r, x, hEq⟩ ↦ Or.inl ⟨f, r, x, hf, hEq⟩) Or.inr⟩

private lemma isLinear_cloneHypergraph {k n D q : ℕ} (hk : 3 ≤ k) [NeZero q]
    (hq_prime : Nat.Prime q) (hkq : k ≤ q) (hDq : D ≤ q)
    {H : UniformHypergraph k (Fin n)} (hlin : H.IsLinear) :
    (cloneHypergraph hk H D q).IsLinear := by
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  rw [isLinear_iff]
  intro e₁ he₁ e₂ he₂ hne
  rcases (mem_cloneHypergraph_edges_iff hk H D q).mp he₁ with
      ⟨f₁, hf₁, r₁, x₁, rfl⟩ | ⟨s₁, r₁, x₁, rfl⟩ <;>
    rcases (mem_cloneHypergraph_edges_iff hk H D q).mp he₂ with
      ⟨f₂, hf₂, r₂, x₂, rfl⟩ | ⟨s₂, r₂, x₂, rfl⟩ <;>
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_ <;>
    rcases Finset.mem_inter.mp hw₁ with ⟨hw₁₁, hw₁₂⟩ <;>
    rcases Finset.mem_inter.mp hw₂ with ⟨hw₂₁, hw₂₂⟩
  · rcases w₁ with ⟨v₁, r₁', x₁'⟩ | w₁
    · rcases w₂ with ⟨v₂, r₂', x₂'⟩ | w₂
      · obtain ⟨hv₁₁, rfl, rfl⟩ := (mem_cloneCopyEdge_inl H D q).mp hw₁₁
        obtain ⟨hv₁₂, rfl, rfl⟩ := (mem_cloneCopyEdge_inl H D q).mp hw₁₂
        obtain ⟨hv₂₁, hr₂', hx₂'⟩ := (mem_cloneCopyEdge_inl H D q).mp hw₂₁
        obtain ⟨hv₂₂, _, _⟩ := (mem_cloneCopyEdge_inl H D q).mp hw₂₂
        have hv_eq := Finset.card_le_one.mp
          (hlin.card_inter_le_one hf₁ hf₂ fun hEq ↦ hne (by rw [hEq]))
          v₁ (Finset.mem_inter.mpr ⟨hv₁₁, hv₁₂⟩) v₂ (Finset.mem_inter.mpr ⟨hv₂₁, hv₂₂⟩)
        rw [hv_eq, hr₂', hx₂']
      · exact (not_mem_cloneCopyEdge_inr H D q hw₂₁).elim
    · exact (not_mem_cloneCopyEdge_inr H D q hw₁₁).elim
  · rcases w₁ with ⟨v₁, r₁', x₁'⟩ | w₁
    · rcases w₂ with ⟨v₂, r₂', x₂'⟩ | w₂
      · obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₁₂
        obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₂₂; rfl
      · exact (not_mem_cloneCopyEdge_inr H D q hw₂₁).elim
    · exact (not_mem_cloneCopyEdge_inr H D q hw₁₁).elim
  · rcases w₁ with ⟨v₁, r₁', x₁'⟩ | w₁
    · rcases w₂ with ⟨v₂, r₂', x₂'⟩ | w₂
      · obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₁₁
        obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₂₁; rfl
      · exact (not_mem_cloneCopyEdge_inr H D q hw₂₂).elim
    · exact (not_mem_cloneCopyEdge_inr H D q hw₁₂).elim
  · by_cases hs : s₁ = s₂
    · subst hs
      rcases w₁ with ⟨v₁, r₁', x₁'⟩ | ⟨s₁', j₁, y₁⟩
      · obtain ⟨_, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₁₁
        obtain ⟨_, r₂eq, x₂eq⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₁₂
        exact (hne (by rw [r₂eq, x₂eq])).elim
      · rcases w₂ with ⟨v₂, r₂', x₂'⟩ | ⟨s₂', j₂, y₂⟩
        · obtain ⟨_, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₂₁
          obtain ⟨_, r₂eq, x₂eq⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₂₂
          exact (hne (by rw [r₂eq, x₂eq])).elim
        · obtain ⟨rfl, hy₁₁⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₁₁
          obtain ⟨_, hy₁₂⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₁₂
          obtain ⟨rfl, hy₂₁⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₂₁
          obtain ⟨_, hy₂₂⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₂₂
          have h1 := hy₁₁.symm.trans hy₁₂
          have h2 := hy₂₁.symm.trans hy₂₂
          have hmul : (((j₁.1 : ZMod q) - (j₂.1 : ZMod q)) *
              ((r₁.1 : ZMod q) - (r₂.1 : ZMod q))) = 0 := by
            calc ((j₁.1 : ZMod q) - (j₂.1 : ZMod q)) * ((r₁.1 : ZMod q) - (r₂.1 : ZMod q))
                = (x₁ + ((j₁.1 + 1 : ℕ) : ZMod q) * (r₁.1 : ZMod q) -
                    (x₂ + ((j₁.1 + 1 : ℕ) : ZMod q) * (r₂.1 : ZMod q))) -
                  (x₁ + ((j₂.1 + 1 : ℕ) : ZMod q) * (r₁.1 : ZMod q) -
                    (x₂ + ((j₂.1 + 1 : ℕ) : ZMod q) * (r₂.1 : ZMod q))) := by push_cast; ring
              _ = 0 := by rw [h1, h2, sub_self, sub_self, sub_zero]
          have hr_ne : (r₁.1 : ZMod q) ≠ (r₂.1 : ZMod q) := fun hr_eq ↦ by
            have hr' : r₁ = r₂ := Fin.ext (sharp_natCast_zmod_injOn (r₁.2.trans_le hDq)
              (r₂.2.trans_le hDq) hr_eq)
            subst hr'; exact hne (congrArg (cloneCrossEdge H D q s₂' r₁) (add_right_cancel h1))
          have hj : j₁ = j₂ := Fin.ext (sharp_natCast_zmod_injOn
            (j₁.2.trans_le (by omega : k - 1 ≤ q)) (j₂.2.trans_le (by omega : k - 1 ≤ q))
            (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr_ne))))
          rw [hy₁₁, hy₂₁, hj]
    · rcases w₁ with ⟨v₁, r₁', x₁'⟩ | ⟨s₁', j₁, y₁⟩
      · rcases w₂ with ⟨v₂, r₂', x₂'⟩ | ⟨s₂', j₂, y₂⟩
        · obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₁₁
          obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₂₁; rfl
        · obtain ⟨rfl, _⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₂₁
          exact (hs ((mem_cloneCrossEdge_inr H D q).mp hw₂₂).1).elim
      · obtain ⟨rfl, _⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₁₁
        exact (hs ((mem_cloneCrossEdge_inr H D q).mp hw₁₂).1).elim

private lemma degree_cloneHypergraph_inl {k n D q : ℕ} (hk : 3 ≤ k) [NeZero q]
    {H : UniformHypergraph k (Fin n)} (hdeg : ∀ v : Fin n, H.degree v ≤ D)
    (v : Fin n) (r : Fin D) (x : ZMod q) :
    (cloneHypergraph hk H D q).degree (Sum.inl (v, r, x)) = D := by
  let S₁ : Finset (Finset (CloneV H D q)) :=
    (H.incEdges v).image (fun e ↦ cloneCopyEdge H D q e r x)
  let S₂ : Finset (Finset (CloneV H D q)) :=
    (Finset.univ : Finset (Fin (D - H.degree v))).image
      (fun t ↦ cloneCrossEdge H D q ⟨v, t⟩ r x)
  have hinc : (cloneHypergraph hk H D q).incEdges (Sum.inl (v, r, x)) = S₁ ∪ S₂ := by
    ext e
    rw [mem_incEdges_iff, mem_cloneHypergraph_edges_iff, Finset.mem_union]
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and, mem_incEdges_iff]
    constructor
    · rintro ⟨(⟨f, hf, r', x', rfl⟩ | ⟨s, r', x', rfl⟩), hmem⟩
      · obtain ⟨hvf, rfl, rfl⟩ := (mem_cloneCopyEdge_inl H D q).mp hmem
        exact Or.inl ⟨f, ⟨hf, hvf⟩, rfl⟩
      · obtain ⟨hvs, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hmem
        rcases s with ⟨u, t⟩
        dsimp only at hvs
        subst hvs
        exact Or.inr ⟨t, rfl⟩
    · rintro (⟨f, ⟨hfE, hvf⟩, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨Or.inl ⟨f, hfE, r, x, rfl⟩, (mem_cloneCopyEdge_inl H D q).mpr ⟨hvf, rfl, rfl⟩⟩
      · exact ⟨Or.inr ⟨⟨v, t⟩, r, x, rfl⟩, (mem_cloneCrossEdge_inl H D q).mpr ⟨rfl, rfl, rfl⟩⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨f, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨t, _, hEq⟩
    exact cloneCopyEdge_ne_cloneCrossEdge hk H D q f r x ⟨v, t⟩ r x hEq.symm
  have hinj₁ : Set.InjOn (fun e ↦ cloneCopyEdge H D q e r x) (H.incEdges v) := fun e₁ he₁ e₂ _ hEq ↦
    (cloneCopyEdge_eq_of_mem hk H D q
      (mem_incEdges_iff.mp (Finset.mem_coe.mp he₁)).1 hEq).1
  have hinj₂ : Function.Injective (fun t : Fin (D - H.degree v) ↦
      cloneCrossEdge H D q ⟨v, t⟩ r x) := fun t₁ t₂ hEq ↦ by
    have hp := cloneCrossEdge_eq hk H D q hEq
    exact eq_of_heq (Sigma.ext_iff.mp hp.1).2
  have hS₁ : #S₁ = H.degree v := by
    rw [Finset.card_image_of_injOn hinj₁, degree_def]
  have hS₂ : #S₂ = D - H.degree v := by
    rw [Finset.card_image_of_injective _ hinj₂, Finset.card_univ, Fintype.card_fin]
  rw [degree_def, hinc, Finset.card_union_of_disjoint hdisj, hS₁, hS₂]
  exact Nat.add_sub_of_le (hdeg v)

private lemma degree_cloneHypergraph_inr {k n D q : ℕ} (hk : 3 ≤ k) [NeZero q]
    (H : UniformHypergraph k (Fin n)) (s₀ : CloneSlot H D) (j₀ : Fin (k - 1)) (y : ZMod q) :
    (cloneHypergraph hk H D q).degree (Sum.inr (s₀, j₀, y)) = D := by
  let g : Fin D → Finset (CloneV H D q) :=
    fun r ↦ cloneCrossEdge H D q s₀ r (y - ((j₀.1 + 1 : ℕ) : ZMod q) * (r.1 : ZMod q))
  have hinc : (cloneHypergraph hk H D q).incEdges (Sum.inr (s₀, j₀, y)) =
      (Finset.univ : Finset (Fin D)).image g := by
    ext e
    simp only [mem_incEdges_iff, mem_cloneHypergraph_edges_iff, Finset.mem_image,
      Finset.mem_univ, true_and, g]
    constructor
    · rintro ⟨(⟨f, _, r, x, rfl⟩ | ⟨s, r, x, rfl⟩), hmem⟩
      · exact (not_mem_cloneCopyEdge_inr H D q hmem).elim
      · obtain ⟨rfl, hy⟩ := (mem_cloneCrossEdge_inr H D q).mp hmem
        refine ⟨r, ?_⟩
        rw [hy, add_sub_cancel_right]
    · rintro ⟨r, rfl⟩
      exact ⟨Or.inr ⟨s₀, r, _, rfl⟩, (mem_cloneCrossEdge_inr H D q).mpr ⟨rfl, by ring⟩⟩
  have hinj : Function.Injective g := fun r₁ r₂ hEq ↦ (cloneCrossEdge_eq hk H D q hEq).2.1
  rw [degree_def, hinc, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma gouldKelly_clone_regular_reduction {k : ℕ} (hk : 3 ≤ k)
    {D₀ : ℕ} (hD₀ : 2 ≤ D₀) {C c : ℝ} (hC : 0 ≤ C) (_hc : 0 ≤ c)
    (hAKS : ∀ {n D : ℕ} (H : UniformHypergraph k (Fin n)),
      D₀ ≤ D → H.IsLinear → (∀ v : Fin n, H.degree v = D) →
        ∃ M : Finset (Finset (Fin n)),
          M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
            ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
              C * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c)
    {n D : ℕ} (hD : D₀ ≤ D) (H : UniformHypergraph k (Fin n)) (hlin : H.IsLinear)
    (hdeg : ∀ v : Fin n, H.degree v ≤ D) :
    ∃ M₀ : Finset (Finset (Fin n)),
      M₀ ⊆ H.edges ∧ (M₀ : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        ((n : ℝ) - (k : ℝ) * (#M₀ : ℝ)) ≤
          C * (k : ℝ) * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c +
            ((∑ v : Fin n, (D - H.degree v) : ℕ) : ℝ) / (D : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max k D + 1)
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  let G := cloneHypergraph hk H D q
  have hG_lin : G.IsLinear := isLinear_cloneHypergraph hk hq_prime (by omega) (by omega) hlin
  have hG_deg : ∀ w : CloneV H D q, G.degree w = D
    | Sum.inl (v, r, x) => degree_cloneHypergraph_inl hk hdeg v r x
    | Sum.inr (s, j, y) => degree_cloneHypergraph_inr hk H s j y
  let m : ℕ := Fintype.card (CloneV H D q)
  let φ : CloneV H D q ≃ Fin m := Fintype.equivFin (CloneV H D q)
  have hGfin_deg : ∀ u : Fin m, (G.mapEquiv φ).degree u = D := fun u ↦ by
    rw [degree_mapEquiv G φ u]; exact hG_deg (φ.symm u)
  obtain ⟨M_fin, hM_fin, hdisj_fin, hbound_fin⟩ :=
    hAKS (G.mapEquiv φ) hD (hG_lin.mapEquiv φ) hGfin_deg
  obtain ⟨M_hat, hM_hat, hdisj_hat, hcard_M_hat⟩ := matching_mapEquiv_back φ G hM_fin hdisj_fin
  let isCopy : Finset (CloneV H D q) → Prop :=
    fun e ↦ ∃ f ∈ H.edges, ∃ (r : Fin D) (x : ZMod q), cloneCopyEdge H D q f r x = e
  let isCross : Finset (CloneV H D q) → Prop :=
    fun e ↦ ∃ (s : CloneSlot H D) (r : Fin D) (x : ZMod q), cloneCrossEdge H D q s r x = e
  classical
  let M_copy := M_hat.filter isCopy
  let M_cross := M_hat.filter isCross
  have hdisj_cc : Disjoint M_copy M_cross := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨f, _, r₁, x₁, rfl⟩ := (Finset.mem_filter.mp he₁).2
    obtain ⟨s, r₂, x₂, hEq⟩ := (Finset.mem_filter.mp he₂).2
    exact cloneCopyEdge_ne_cloneCrossEdge hk H D q f r₁ x₁ s r₂ x₂ hEq.symm
  have hunion_cc : M_hat = M_copy ∪ M_cross := by
    ext e; simp only [M_copy, M_cross, Finset.mem_union, Finset.mem_filter, isCopy, isCross]
    exact ⟨fun he ↦ ((mem_cloneHypergraph_edges_iff hk H D q).mp (hM_hat he)).imp
      (fun h1 ↦ ⟨he, h1⟩) (fun h2 ↦ ⟨he, h2⟩), fun h ↦ h.elim And.left And.left⟩
  have hcard_hat_eq : #M_hat = #M_copy + #M_cross := by
    rw [hunion_cc, Finset.card_union_of_disjoint hdisj_cc]
  let S : ℕ := ∑ v : Fin n, (D - H.degree v)
  have hcard_slot : Fintype.card (CloneSlot H D) = S := by simp [CloneSlot, S]
  have hm_eq : m = n * D * q + S * (k - 1) * q := by
    simp only [m, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, hcard_slot]
    ring
  let W := CloneSlot H D × Fin (k - 1) × ZMod q
  let inrProj : Finset (CloneV H D q) → Finset W :=
    fun e ↦ (Finset.univ : Finset W).filter fun w ↦ Sum.inr w ∈ e
  have hinr_card : ∀ e ∈ M_cross, #(inrProj e) = k - 1 := fun e he ↦ by
    obtain ⟨s, r, x, rfl⟩ := (Finset.mem_filter.mp he).2
    let f : Fin (k - 1) → W := fun j ↦ (s, j, x + ((j.1 + 1 : ℕ) : ZMod q) * (r.1 : ZMod q))
    have hinj : Function.Injective f := fun _ _ hEq ↦ (Prod.mk.inj (Prod.mk.inj hEq).2).1
    have himg : inrProj (cloneCrossEdge H D q s r x) = Finset.univ.image f := by
      ext ⟨s', j, y⟩
      simp only [inrProj, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_cloneCrossEdge_inr H D q, Finset.mem_image]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨j, by simp [f, h1, h2]⟩, fun ⟨j', hj'⟩ ↦ ?_⟩
      rcases Prod.mk.inj hj' with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hinr_disj : (M_cross : Set (Finset (CloneV H D q))).PairwiseDisjoint inrProj :=
    fun _ he₁ _ he₂ hne ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ Finset.disjoint_left.mp
      (hdisj_hat (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).1
        (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).1 hne)
      (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  have hcross_mul_le : (k - 1) * #M_cross ≤ S * (k - 1) * q := by
    have hsum : ∑ e ∈ M_cross, #(inrProj e) = (k - 1) * #M_cross := by
      rw [Finset.sum_congr rfl fun e he ↦ hinr_card e he, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcardW : Fintype.card W = S * (k - 1) * q := by
      simp [W, Fintype.card_prod, Fintype.card_fin, ZMod.card, hcard_slot, mul_assoc]
    rw [← hsum, ← Finset.card_biUnion hinr_disj, ← hcardW]; exact Finset.card_le_univ _
  have hcross_le : #M_cross ≤ S * q :=
    Nat.le_of_mul_le_mul_left (by nlinarith [hcross_mul_le]) (by omega : 0 < k - 1)
  let slice : Fin D × ZMod q → Finset (Finset (Fin n)) :=
    fun p ↦ H.edges.filter fun f ↦ cloneCopyEdge H D q f p.1 p.2 ∈ M_copy
  let liftCopy : Fin D × ZMod q → Finset (Fin n) → Finset (CloneV H D q) :=
    fun p f ↦ cloneCopyEdge H D q f p.1 p.2
  have hM_copy_bi : M_copy = (Finset.univ : Finset (Fin D × ZMod q)).biUnion fun p ↦
      (slice p).image (liftCopy p) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, slice,
      Finset.mem_filter, liftCopy]
    exact ⟨fun he ↦ let ⟨f, hf, r, x, hEq⟩ := (Finset.mem_filter.mp he).2
      ⟨(r, x), f, ⟨hf, hEq.symm ▸ he⟩, hEq⟩, fun ⟨_, _, ⟨_, he⟩, hEq⟩ ↦ hEq ▸ he⟩
  have hbi_disj :
      ((Finset.univ : Finset (Fin D × ZMod q)) : Set (Fin D × ZMod q)).PairwiseDisjoint
        fun p ↦ (slice p).image (liftCopy p) := fun _ _ _ _ hpne ↦
    Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ by
      rcases Finset.mem_image.mp he₁ with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨f₂, _, hEq⟩
      have hp := cloneCopyEdge_eq_of_mem hk H D q (Finset.mem_filter.mp hf₁).1 hEq.symm
      exact hpne (Prod.ext hp.2.1 hp.2.2)
  have hsum_slice : ∑ p : Fin D × ZMod q, #(slice p) = #M_copy := by
    have hinj_p : ∀ p : Fin D × ZMod q, Set.InjOn (liftCopy p) (slice p) := fun _ _ hf₁ _ _ hEq ↦
      (cloneCopyEdge_eq_of_mem hk H D q (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).1 hEq).1
    calc ∑ p : Fin D × ZMod q, #(slice p)
        = ∑ p : Fin D × ZMod q, #((slice p).image (liftCopy p)) :=
          Finset.sum_congr rfl fun p _ ↦ (Finset.card_image_of_injOn (hinj_p p)).symm
      _ = #M_copy := by rw [← Finset.card_biUnion hbi_disj, ← hM_copy_bi]
  have hcard_prod : #(Finset.univ : Finset (Fin D × ZMod q)) = D * q := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card q]
  have hD_pos : 0 < D := by omega
  have hex_slice : ∃ p : Fin D × ZMod q, #M_copy ≤ (D * q) * #(slice p) := by
    by_contra hlt; push Not at hlt
    have hlt_sum : ∑ p : Fin D × ZMod q, (D * q) * #(slice p) < ∑ _p : Fin D × ZMod q, #M_copy :=
      Finset.sum_lt_sum_of_nonempty ⟨(⟨0, hD_pos⟩, 0), Finset.mem_univ _⟩ (fun p _ ↦ hlt p)
    rw [← Finset.mul_sum, hsum_slice, Finset.sum_const, hcard_prod, smul_eq_mul] at hlt_sum
    exact Nat.lt_irrefl _ hlt_sum
  obtain ⟨p, hp⟩ := hex_slice
  let M₀ := slice p
  have hM₀_disj : (M₀ : Set (Finset (Fin n))).PairwiseDisjoint id := fun f₁ hf₁ f₂ hf₂ hne ↦ by
    have hcopy_ne : liftCopy p f₁ ≠ liftCopy p f₂ := fun hEq ↦ hne <|
      (cloneCopyEdge_eq_of_mem hk H D q (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).1 hEq).1
    have hdisj_copy := hdisj_hat
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2).1 hcopy_ne
    exact Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ Finset.disjoint_left.mp hdisj_copy
      ((mem_cloneCopyEdge_inl H D q).mpr ⟨hv₁, rfl, rfl⟩)
      ((mem_cloneCopyEdge_inl H D q).mpr ⟨hv₂, rfl, rfl⟩)
  have hS_le : S ≤ n * D :=
    (Finset.sum_le_sum fun _ _ ↦ Nat.sub_le D _).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have hm_le : m ≤ k * n * D * q := by
    have hk1 : 1 + (k - 1) = k := by omega
    calc m = n * D * q + S * (k - 1) * q := hm_eq
      _ ≤ n * D * q + n * D * (k - 1) * q :=
          Nat.add_le_add_left (Nat.mul_le_mul_right q (Nat.mul_le_mul_right (k - 1) hS_le)) _
      _ = (1 + (k - 1)) * n * D * q := by ring
      _ = k * n * D * q := by rw [hk1]
  have hD_pos_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hDq_pos : (0 : ℝ) < (D : ℝ) * (q : ℝ) := mul_pos hD_pos_real (by exact_mod_cast hq_prime.pos)
  have hbound_hat : (m : ℝ) - (k : ℝ) * (#M_hat : ℝ) ≤
      C * (m : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c :=
    hcard_M_hat ▸ hbound_fin
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have hm_real : (m : ℝ) = (n : ℝ) * (D : ℝ) * (q : ℝ) + (S : ℝ) * ((k : ℝ) - 1) * (q : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hm_eq; push_cast at h; rwa [hk1_cast] at h
  have hm_le_real : (m : ℝ) ≤ (k : ℝ) * (n : ℝ) * (D : ℝ) * (q : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hm_le; push_cast at h; exact h
  have haks_nn : 0 ≤ C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hD_pos_real.le _))
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hD_pos)) c)
  have hhat_le : (m : ℝ) - (k : ℝ) * (#M_hat : ℝ) ≤
      C * (k : ℝ) * (n : ℝ) * (D : ℝ) * (q : ℝ) *
        (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c := by
    calc (m : ℝ) - (k : ℝ) * (#M_hat : ℝ)
        ≤ (m : ℝ) * (C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) := by
          linarith [hbound_hat]
      _ ≤ ((k : ℝ) * (n : ℝ) * (D : ℝ) * (q : ℝ)) *
            (C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) :=
          mul_le_mul_of_nonneg_right hm_le_real haks_nn
      _ = C * (k : ℝ) * (n : ℝ) * (D : ℝ) * (q : ℝ) *
            (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c := by ring
  have hcross_mul_real : ((k : ℝ) - 1) * (#M_cross : ℝ) ≤ (S : ℝ) * ((k : ℝ) - 1) * (q : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcross_mul_le; push_cast at h; rwa [hk1_cast] at h
  have hcross_real : (#M_cross : ℝ) ≤ (S : ℝ) * (q : ℝ) := by exact_mod_cast hcross_le
  have hp_real : (#M_copy : ℝ) ≤ (D : ℝ) * (q : ℝ) * (#M₀ : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hp; push_cast at h; exact h
  have hhat_cast : (#M_hat : ℝ) = (#M_copy : ℝ) + (#M_cross : ℝ) := by exact_mod_cast hcard_hat_eq
  have hscaled : ((D : ℝ) * (q : ℝ)) * ((n : ℝ) - (k : ℝ) * (#M₀ : ℝ)) ≤
      (C * (k : ℝ) * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c +
        (S : ℝ) / (D : ℝ)) * ((D : ℝ) * (q : ℝ)) := by
    have hlhs : ((D : ℝ) * (q : ℝ)) * ((n : ℝ) - (k : ℝ) * (#M₀ : ℝ)) ≤
        (n : ℝ) * (D : ℝ) * (q : ℝ) - (k : ℝ) * (#M_copy : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    have hmid : (n : ℝ) * (D : ℝ) * (q : ℝ) - (k : ℝ) * (#M_copy : ℝ) ≤
        ((m : ℝ) - (k : ℝ) * (#M_hat : ℝ)) + (S : ℝ) * (q : ℝ) := by
      have hk_split : (k : ℝ) * (#M_cross : ℝ) =
          ((k : ℝ) - 1) * (#M_cross : ℝ) + (#M_cross : ℝ) := by ring
      have hSq_split : (S : ℝ) * ((k : ℝ) - 1) * (q : ℝ) + (S : ℝ) * (q : ℝ) =
          (S : ℝ) * (k : ℝ) * (q : ℝ) := by ring
      have hM_split : (k : ℝ) * (#M_hat : ℝ) =
          (k : ℝ) * (#M_copy : ℝ) + (k : ℝ) * (#M_cross : ℝ) := by rw [hhat_cast]; ring
      linarith
    have hrhs_eq :
        (C * (k : ℝ) * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c +
          (S : ℝ) / (D : ℝ)) * ((D : ℝ) * (q : ℝ)) =
        C * (k : ℝ) * (n : ℝ) * (D : ℝ) * (q : ℝ) *
          (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c + (S : ℝ) * (q : ℝ) := by
      field_simp [hD_pos_real.ne']
    linarith [hlhs, hmid, hhat_le, hrhs_eq]
  exact ⟨M₀, Finset.filter_subset _ _, hM₀_disj,
    le_of_mul_le_mul_right (by rwa [mul_comm ((D : ℝ) * (q : ℝ))] at hscaled) hDq_pos⟩

/-- **Gould--Kelly near-perfect-matching hypothesis** (Gould and Kelly 2025, `arXiv:2511.11375`,
Theorem 1.4, linear specialization): explicit `Prop` for uniformity `k` asserting that when
`3 ≤ k`, there exist `A ≥ 1` and `θ₀ ∈ (0, 1)` such that for every `θ ∈ (0, θ₀)` there is a degree
threshold `a₀ ≥ 10` (independent of `n`) such that any `(n, a, ε)`-regular linear `k`-uniform
hypergraph on `Fin n` with `a ≥ a₀`, `0 ≤ ε`, `1 ≤ B ≤ a ^ (1 / (k - 1))`, and `B * ε ≤ 1` admits
a matching leaving at most `n * B ^ (-1 + θ) * (log a) ^ A` vertices uncovered.

Proved unconditionally for every `k : ℕ` by `gouldKelly_nearPerfectMatching k`. -/
def GouldKellyNearPerfectMatchingHypothesis (k : ℕ) : Prop :=
  3 ≤ k →
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < θ₀ →
          ∃ a₀ : ℝ, 10 ≤ a₀ ∧
            ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B →
              B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
              ∀ {n : ℕ} (H : UniformHypergraph k (Fin n)),
                H.IsLinear →
                (∀ v : Fin n,
                  (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) →
                ∃ M : Finset (Finset (Fin n)),
                  M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
                    ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                      (n : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A

/-- Vacuous `k = 0` case of `GouldKellyNearPerfectMatchingHypothesis` (since `3 ≤ 0` is
impossible). For arbitrary `k : ℕ`, `GouldKellyNearPerfectMatchingHypothesis k` holds
unconditionally via `gouldKelly_nearPerfectMatching k`. -/
@[simp]
theorem gouldKellyNearPerfectMatchingHypothesis_zero :
    GouldKellyNearPerfectMatchingHypothesis 0 := fun h ↦ absurd h (by omega)

/-- **Gould--Kelly near-perfect-matching theorem** (Gould and Kelly 2025, `arXiv:2511.11375`,
Theorem 1.4, linear specialization): for every `k ≥ 3`, there exist `A ≥ 1` and `θ₀ ∈ (0, 1)` such
that for every `θ ∈ (0, θ₀)` there is a degree threshold `a₀ ≥ 10` (independent of `n`) such that
any `(n, a, ε)`-regular linear `k`-uniform hypergraph on `Fin n` with `a ≥ a₀`, `0 ≤ ε`,
`1 ≤ B ≤ a ^ (1 / (k - 1))`, and `B * ε ≤ 1` admits a matching leaving at most
`n * B ^ (-1 + θ) * (log a) ^ A` vertices uncovered.

Proved unconditionally under standard Lean axioms from the Alon--Kim--Spencer regular
near-perfect-matching theorem
(`Combinatorics.LinearNibble.alonKimSpencer_regular_nearPerfectMatching_proof`) via
`Fin D × ZMod q` slope-cloning regularization. -/
theorem gouldKelly_nearPerfectMatching (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < θ₀ →
          ∃ a₀ : ℝ, 10 ≤ a₀ ∧
            ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B →
              B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
              ∀ {n : ℕ} (H : UniformHypergraph k (Fin n)),
                H.IsLinear →
                (∀ v : Fin n,
                  (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) →
                ∃ M : Finset (Finset (Fin n)),
                  M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
                    ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                      (n : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by
  obtain ⟨D₀, hD₀, C, hC, c, hc, hAKS⟩ :=
    Combinatorics.LinearNibble.alonKimSpencer_regular_nearPerfectMatching_proof k hk
  let A : ℝ := c + 1
  have hA : 1 ≤ A := by linarith
  refine ⟨A, hA, 1 / 2, by norm_num, by norm_num, fun θ hθ_pos hθ_lt ↦ ?_⟩
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  let M₀ : ℝ := C * (k : ℝ) * (2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * (2 : ℝ) ^ c
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let α : ℝ := θ / ((k : ℝ) - 1)
  have hα_pos : 0 < α := div_pos hθ_pos hk_sub_pos
  obtain ⟨X, hX⟩ :=
    ((tendsto_rpow_atTop hα_pos).eventually_ge_atTop (2 * M₀)).exists_forall_of_atTop
  let a₀ : ℝ := max (max 10 ((D₀ : ℝ) + 1)) (max (Real.exp 8) X)
  have ha₀ : 10 ≤ a₀ := (le_max_left 10 _).trans (le_max_left _ _)
  refine ⟨a₀, ha₀, fun a ε B ha hε hB hBa hBε {n} H hlin hdeg ↦ ?_⟩
  have ha10 : 10 ≤ a := ha₀.trans ha
  have haD₀ : (D₀ : ℝ) + 1 ≤ a := ((le_max_right 10 _).trans (le_max_left _ _)).trans ha
  have haExp : Real.exp 8 ≤ a := ((le_max_left _ X).trans (le_max_right _ _)).trans ha
  have haX : X ≤ a := ((le_max_right _ X).trans (le_max_right _ _)).trans ha
  have ha_pos : 0 < a := by linarith
  have hlog8 : 8 ≤ Real.log a := by
    rw [← Real.log_exp 8]
    exact Real.log_le_log (Real.exp_pos 8) haExp
  have hlog1 : 1 ≤ Real.log a := by linarith
  have hlogA_ge8 : 8 ≤ (Real.log a) ^ A :=
    hlog8.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hlog1 hA)
  have hB_pos : 0 < B := by linarith
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  by_cases hB4 : B < 4
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    have hBpow : 1 / 4 ≤ B ^ (-1 + θ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hB (by linarith : (-1 : ℝ) ≤ -1 + θ)
      have h2 : (4 : ℝ) ^ (-1 : ℝ) ≤ B ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, Real.rpow_neg_one]
        exact inv_anti₀ hB_pos hB4.le
      norm_num at h2
      exact h2.trans h1
    have hprod1 : 1 ≤ B ^ (-1 + θ) * (Real.log a) ^ A := by
      have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * 8 := by norm_num
      exact h1.trans (mul_le_mul hBpow hlogA_ge8 (by norm_num) (Real.rpow_nonneg hB_pos.le _))
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hprod1
  · have hB_ge4 : 4 ≤ B := le_of_not_gt hB4
    have hε_le : ε ≤ 1 / 4 := by nlinarith only [hBε, hB_ge4, hε]
    let D : ℕ := Nat.floor ((1 + ε) * a)
    have h1ε_nn : 0 ≤ (1 + ε) * a := by positivity
    have ha_le_mul : a ≤ (1 + ε) * a :=
      le_mul_of_one_le_left ha_pos.le (by linarith only [hε])
    have hD_lt : (D₀ : ℝ) < (D : ℝ) + 1 := by
      have hfl := Nat.lt_floor_add_one ((1 + ε) * a)
      linarith only [hfl, ha_le_mul, haD₀]
    have hD_ge : D₀ ≤ D := by
      have hD₀_lt : (D₀ : ℝ) < ((D + 1 : ℕ) : ℝ) := by push_cast; exact hD_lt
      have hnat : D₀ < D + 1 := by exact_mod_cast hD₀_lt
      omega
    have hD_ge_one : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    have hD_le_real : (D : ℝ) ≤ (1 + ε) * a := Nat.floor_le h1ε_nn
    have hD_ge_half : a / 2 ≤ (D : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((1 + ε) * a)
      linarith only [hfl, ha_le_mul, ha10]
    have hD_pos_real : (0 : ℝ) < (D : ℝ) := by linarith only [ha_pos, hD_ge_half]
    have hD_le_2a : (D : ℝ) ≤ 2 * a :=
      hD_le_real.trans (mul_le_mul_of_nonneg_right (by linarith only [hε_le]) ha_pos.le)
    have hH_deg_le : ∀ u : Fin n, H.degree u ≤ D := fun u ↦
      (Nat.le_floor_iff h1ε_nn).mpr (hdeg u).2
    obtain ⟨M, hM, hdisj, hred⟩ :=
      gouldKelly_clone_regular_reduction hk hD₀ hC hc hAKS hD_ge H hlin hH_deg_le
    have hS_le_real : ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ) ≤ (n : ℝ) * (2 * ε * a) := by
      have hsub : (1 + ε) * a - (1 - ε) * a = 2 * ε * a := by ring
      calc ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ)
          = ∑ u : Fin n, ((D : ℝ) - (H.degree u : ℝ)) := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun u _ ↦ Nat.cast_sub (hH_deg_le u)
        _ ≤ ∑ _u : Fin n, 2 * ε * a := Finset.sum_le_sum fun u _ ↦ by
            linarith only [(hdeg u).1, hD_le_real, hsub]
        _ = (n : ℝ) * (2 * ε * a) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hS_div : ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ) / (D : ℝ) ≤
        4 * ε * (n : ℝ) := by
      have ha_le_2D : a ≤ 2 * (D : ℝ) := by linarith only [hD_ge_half]
      have h2εa : (n : ℝ) * (2 * ε * a) ≤ (n : ℝ) * (2 * ε * (2 * (D : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ha_le_2D (mul_nonneg (by norm_num) hε))
          (Nat.cast_nonneg n)
      calc ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ) / (D : ℝ)
          ≤ ((n : ℝ) * (2 * ε * a)) / (D : ℝ) :=
            div_le_div_of_nonneg_right hS_le_real hD_pos_real.le
        _ ≤ ((n : ℝ) * (2 * ε * (2 * (D : ℝ)))) / (D : ℝ) :=
            div_le_div_of_nonneg_right h2εa hD_pos_real.le
        _ = 4 * ε * (n : ℝ) := by field_simp [hD_pos_real.ne']; ring
    have hε_half : 4 * ε ≤ (1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by
      have hε_B : ε ≤ B ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ hB_pos]
        linarith only [hBε]
      have hε_Bθ : ε ≤ B ^ (-1 + θ) :=
        hε_B.trans (Real.rpow_le_rpow_of_exponent_le hB (by linarith only [hθ_pos]))
      have hBθ_nn : 0 ≤ B ^ (-1 + θ) := Real.rpow_nonneg hB_pos.le _
      have h1 : 4 * ε ≤ 4 * B ^ (-1 + θ) := mul_le_mul_of_nonneg_left hε_Bθ (by norm_num)
      have h4le : (4 : ℝ) ≤ (1 / 2 : ℝ) * (Real.log a) ^ A := by linarith only [hlogA_ge8]
      calc 4 * ε ≤ 4 * B ^ (-1 + θ) := h1
        _ ≤ ((1 / 2 : ℝ) * (Real.log a) ^ A) * B ^ (-1 + θ) :=
            mul_le_mul_of_nonneg_right h4le hBθ_nn
        _ = (1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by ring
    have hD_rpow : (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) ≤
        (2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * a ^ (-((k : ℝ) - 1)⁻¹) := by
      have h1 : (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) ≤ (a / 2) ^ (-((k : ℝ) - 1)⁻¹) :=
        Real.rpow_le_rpow_of_nonpos (div_pos ha_pos (by norm_num)) hD_ge_half
          (neg_nonpos.mpr (inv_nonneg.mpr hk_sub_pos.le))
      have h2 : (a / 2) ^ (-((k : ℝ) - 1)⁻¹) =
          (2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * a ^ (-((k : ℝ) - 1)⁻¹) := by
        rw [div_eq_mul_inv, Real.mul_rpow ha_pos.le (by positivity),
          ← Real.rpow_neg_one 2, ← Real.rpow_mul (by norm_num), neg_one_mul, neg_neg, mul_comm]
      exact h1.trans_eq h2
    have hD_log : (Real.log (D : ℝ)) ^ c ≤ (2 : ℝ) ^ c * (Real.log a) ^ A := by
      have hD_le_a2 : (D : ℝ) ≤ a ^ 2 := by
        calc (D : ℝ) ≤ 2 * a := hD_le_2a
          _ ≤ a * a := mul_le_mul_of_nonneg_right (by linarith only [ha10]) ha_pos.le
          _ = a ^ 2 := (sq a).symm
      have hlogD_le : Real.log (D : ℝ) ≤ 2 * Real.log a := by
        calc Real.log (D : ℝ) ≤ Real.log (a ^ 2) := Real.log_le_log hD_pos_real hD_le_a2
          _ = 2 * Real.log a := by rw [Real.log_pow]; norm_num
      have hc1 : (Real.log (D : ℝ)) ^ c ≤ (2 * Real.log a) ^ c :=
        Real.rpow_le_rpow (Real.log_nonneg hD_ge_one) hlogD_le hc
      have hc2 : (2 * Real.log a) ^ c = (2 : ℝ) ^ c * (Real.log a) ^ c :=
        Real.mul_rpow (by norm_num) (by linarith only [hlog1])
      have hc3 : (Real.log a) ^ c ≤ (Real.log a) ^ A :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by dsimp only [A]; linarith only)
      exact (hc1.trans_eq hc2).trans
        (mul_le_mul_of_nonneg_left hc3 (Real.rpow_nonneg (by norm_num) c))
    have hAKS_half :
        C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c ≤
          (1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by
      have hstep1 :
          C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c ≤
            M₀ * a ^ (-((k : ℝ) - 1)⁻¹) * (Real.log a) ^ A := by
        have hmul := mul_le_mul hD_rpow hD_log (Real.rpow_nonneg (Real.log_nonneg hD_ge_one) c)
          (by positivity)
        calc C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c
            = (C * (k : ℝ)) * ((D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) := by ring
          _ ≤ (C * (k : ℝ)) * (((2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * a ^ (-((k : ℝ) - 1)⁻¹)) *
                ((2 : ℝ) ^ c * (Real.log a) ^ A)) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = M₀ * a ^ (-((k : ℝ) - 1)⁻¹) * (Real.log a) ^ A := by dsimp only [M₀]; ring
      have hM₀_a : M₀ * a ^ (-α) ≤ 1 / 2 := by
        have hX_a : 2 * M₀ ≤ a ^ α := hX a haX
        have ha_α_pos : 0 < a ^ α := Real.rpow_pos_of_pos ha_pos α
        rw [Real.rpow_neg ha_pos.le]
        calc M₀ * (a ^ α)⁻¹ ≤ ((1 / 2 : ℝ) * a ^ α) * (a ^ α)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith only [hX_a]) (inv_nonneg.mpr ha_α_pos.le)
          _ = 1 / 2 := by rw [mul_assoc, mul_inv_cancel₀ ha_α_pos.ne', mul_one]
      have hB_a : a ^ (-((k : ℝ) - 1)⁻¹) ≤ a ^ (-α) * B ^ (-1 + θ) := by
        have hB1θ : B ^ (1 - θ) ≤ (a ^ (((k : ℝ) - 1)⁻¹)) ^ (1 - θ) :=
          Real.rpow_le_rpow hB_pos.le hBa (by linarith only [hθ_lt])
        rw [← Real.rpow_mul ha_pos.le] at hB1θ
        have hinv := inv_anti₀ (Real.rpow_pos_of_pos hB_pos _) hB1θ
        rw [← Real.rpow_neg ha_pos.le, ← Real.rpow_neg hB_pos.le,
          show -(1 - θ) = -1 + θ by ring] at hinv
        have hsplit : -((k : ℝ) - 1)⁻¹ = -α + -(((k : ℝ) - 1)⁻¹ * (1 - θ)) := by
          dsimp only [α]; ring
        rw [hsplit, Real.rpow_add ha_pos]
        exact mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg ha_pos.le _)
      have hlogA_nn : 0 ≤ (Real.log a) ^ A := Real.rpow_nonneg (by linarith only [hlog1]) A
      calc C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c
          ≤ M₀ * a ^ (-((k : ℝ) - 1)⁻¹) * (Real.log a) ^ A := hstep1
        _ ≤ (M₀ * a ^ (-α)) * (B ^ (-1 + θ) * (Real.log a) ^ A) := by
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hB_a hM₀_nn) hlogA_nn
            simpa only [mul_assoc] using h1
        _ ≤ (1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by
            have hBθ_nn : 0 ≤ B ^ (-1 + θ) := Real.rpow_nonneg hB_pos.le (-1 + θ)
            have h2 := mul_le_mul_of_nonneg_right hM₀_a (mul_nonneg hBθ_nn hlogA_nn)
            simpa only [mul_assoc] using h2
    refine ⟨M, hM, hdisj, ?_⟩
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (n : ℝ) - (k : ℝ) * (#M : ℝ)
        ≤ C * (k : ℝ) * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c +
            ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ) / (D : ℝ) := hred
      _ ≤ (n : ℝ) * (C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) +
            (n : ℝ) * (4 * ε) := by
            have heq : C * (k : ℝ) * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                (Real.log (D : ℝ)) ^ c =
              (n : ℝ) * (C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                (Real.log (D : ℝ)) ^ c) := by ring
            have h2 : ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ) / (D : ℝ) ≤
                (n : ℝ) * (4 * ε) := by
              rw [mul_comm (n : ℝ)]; exact hS_div
            rw [heq]
            exact add_le_add le_rfl h2
      _ ≤ (n : ℝ) * ((1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A) +
            (n : ℝ) * ((1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A) :=
          add_le_add (mul_le_mul_of_nonneg_left hAKS_half hn_nn)
            (mul_le_mul_of_nonneg_left hε_half hn_nn)
      _ = (n : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by ring

/-- Universe-polymorphic Gould--Kelly near-perfect-matching interface for arbitrary finite vertex
types `V : Type u`, parameterized by `hGK : GouldKellyNearPerfectMatchingHypothesis k` (which is
discharged unconditionally by `gouldKelly_nearPerfectMatching k`). -/
theorem gouldKelly_nearPerfectMatching_fintype.{u} (k : ℕ) (hk : 3 ≤ k)
    (hGK : GouldKellyNearPerfectMatchingHypothesis k) :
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
                      (#M : ℝ) := by
  obtain ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, hgk⟩ := hGK hk
  refine ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, fun θ hθ_pos hθ_lt ↦ ?_⟩
  obtain ⟨a₀, ha₀, hgkθ⟩ := hgk θ hθ_pos hθ_lt
  refine ⟨a₀, ha₀, fun a ε B ha hε hB hBa hBε {V} _ _ H hlin hdeg ↦ ?_⟩
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hdeg' : ∀ u : Fin (Fintype.card V),
      (1 - ε) * a ≤ ((H.mapEquiv φ).degree u : ℝ) ∧
        ((H.mapEquiv φ).degree u : ℝ) ≤ (1 + ε) * a := fun u ↦ by
    rw [degree_mapEquiv H φ u]; exact hdeg (φ.symm u)
  obtain ⟨M', hM', hdisj', hbound⟩ :=
    hgkθ a ε B ha hε hB hBa hBε (H.mapEquiv φ) (hlin.mapEquiv φ) hdeg'
  obtain ⟨M, hM, hdisj, hcardM⟩ := matching_mapEquiv_back φ H hM' hdisj'
  have hmain : ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
      (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by rw [hcardM]; exact hbound
  have hsdiff_eq : (#(Finset.univ \ M.biUnion id) : ℝ) =
      (Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ) := by
    rw [card_sdiff_biUnion_of_pairwiseDisjoint hM hdisj,
      Nat.cast_sub (mul_card_le_card_of_pairwiseDisjoint hM hdisj), Nat.cast_mul]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlower :
      (1 - B ^ (-1 + θ) * (Real.log a) ^ A) * (Fintype.card V : ℝ) / (k : ℝ) ≤ (#M : ℝ) := by
    rw [div_le_iff₀ hkpos, mul_comm (#M : ℝ) (k : ℝ)]; linarith
  exact ⟨M, hM, hdisj, hmain, hsdiff_eq ▸ hmain, hlower⟩

end GouldKellyTheorem

end TauCeti.UniformHypergraph

namespace Hypergraph

section GouldKellyCorollaries

/-- Universe-polymorphic Gould--Kelly near-perfect-matching interface for set-based
`Hypergraph V` with finite vertex set `V(H).Finite`, `k`-uniformity `H.IsUniform k` (`k ≥ 3`),
linearity `H.IsLinear`, and `(1 ± ε)a`-degree-regularity on `V(H)`, parameterized by
`hGK : TauCeti.UniformHypergraph.GouldKellyNearPerfectMatchingHypothesis k` (which is discharged
unconditionally by `TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching k`). -/
theorem gouldKelly_nearPerfectMatching.{u} (k : ℕ) (hk : 3 ≤ k)
    (hGK : TauCeti.UniformHypergraph.GouldKellyNearPerfectMatchingHypothesis k) :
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
                      (M.ncard : ℝ) := by
  obtain ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, hgk⟩ :=
    TauCeti.UniformHypergraph.gouldKelly_nearPerfectMatching_fintype.{u} k hk hGK
  refine ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, fun θ hθ_pos hθ_lt ↦ ?_⟩
  obtain ⟨a₀, ha₀, hgkθ⟩ := hgk θ hθ_pos hθ_lt
  refine ⟨a₀, ha₀, fun a ε B ha hε hB hBa hBε {V} H hV hu hlin hdeg ↦ ?_⟩
  classical
  have hfinU : Finite ↥V(H) := hV.to_subtype
  let _ : Fintype ↥V(H) := Fintype.ofFinite ↥V(H)
  let liftSet : Finset ↥V(H) → Set V := fun s ↦ Subtype.val '' (s : Set ↥V(H))
  have hlift_inj : Function.Injective liftSet := fun s₁ s₂ hEq ↦
    Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective hEq)
  let H₀ : TauCeti.UniformHypergraph k ↥V(H) :=
    { edges := Finset.univ.filter fun s : Finset ↥V(H) ↦ liftSet s ∈ E(H)
      edge_card := fun s hs ↦ by
        have hsE : liftSet s ∈ E(H) := (Finset.mem_filter.mp hs).2
        rw [← hu.ncard_eq hsE, Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_coe_finset] }
  have hH₀_lin : H₀.IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff]
    intro s₁ hs₁ s₂ hs₂ hne
    have he₁ : liftSet s₁ ∈ E(H) := (Finset.mem_filter.mp hs₁).2
    have he₂ : liftSet s₂ ∈ E(H) := (Finset.mem_filter.mp hs₂).2
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rw [Finset.mem_inter] at hx hy
    have hsub := hlin.inter_subsingleton he₁ he₂ (fun hEq ↦ hne (hlift_inj hEq))
    have hxy := hsub
      ⟨Set.mem_image_of_mem Subtype.val hx.1, Set.mem_image_of_mem Subtype.val hx.2⟩
      ⟨Set.mem_image_of_mem Subtype.val hy.1, Set.mem_image_of_mem Subtype.val hy.2⟩
    exact Subtype.ext hxy
  have hH₀_deg : ∀ v : ↥V(H),
      (1 - ε) * a ≤ (H₀.degree v : ℝ) ∧ (H₀.degree v : ℝ) ≤ (1 + ε) * a := fun v ↦ by
    have himg : H.incEdges v.1 = liftSet '' (H₀.incEdges v : Set (Finset ↥V(H))) := by
      ext e
      simp only [mem_incEdges_iff, Set.mem_image, Finset.mem_coe,
        TauCeti.UniformHypergraph.mem_incEdges_iff, H₀, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨he, hv⟩
        let s : Finset ↥V(H) := (Set.toFinite (Subtype.val ⁻¹' e)).toFinset
        have hs_lift : liftSet s = e := by
          ext x; dsimp only [s]
          simp only [liftSet, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset,
            Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨H.mem_vertexSet_of_mem_edgeSet he hx, hx⟩⟩
        refine ⟨s, ⟨hs_lift.symm ▸ he, ?_⟩, hs_lift⟩
        dsimp only [s]; simp only [Set.Finite.mem_toFinset, Set.mem_preimage]; exact hv
      · rintro ⟨s, ⟨hsE, hvs⟩, rfl⟩
        exact ⟨hsE, Set.mem_image_of_mem Subtype.val hvs⟩
    have hdeg_eq : H.degree v.1 = H₀.degree v := by
      rw [degree_def, himg, Set.ncard_image_of_injective _ hlift_inj, Set.ncard_coe_finset,
        TauCeti.UniformHypergraph.degree_def]
    rw [← hdeg_eq]; exact hdeg v.1 v.2
  obtain ⟨M₀, hM₀, hdisj₀, hmain₀, hsdiff₀, hlower₀⟩ :=
    hgkθ a ε B ha hε hB hBa hBε H₀ hH₀_lin hH₀_deg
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
  rw [hcardV] at hmain₀ hsdiff₀ hlower₀
  rw [← hM_card] at hmain₀ hlower₀
  rw [← hsdiff_card] at hsdiff₀
  exact ⟨M, hM, hdisj, hmain₀, hsdiff₀, hlower₀⟩

end GouldKellyCorollaries

end Hypergraph
