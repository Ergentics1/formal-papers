module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import PaperLib.Combinatorics.HypergraphRegularity.ContainerScythe
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Hypergraph Containers: Co-Degree Boundedness, Container Theorem, Corollaries, and Sharpness

This module establishes the Balogh–Morris–Samotij / Saxton–Thomason hypergraph container method
over `TauCeti.UniformHypergraph` (`PaperLib.Combinatorics.Hypergraph.Uniform`):

1. **Co-degree boundedness (`IsCodegreeBounded`)**: proved under standard Lean axioms, definition
   and calculus
   (`isCodegreeBounded_def`, `isCodegreeBounded_iff`, `IsCodegreeBounded.mono_const`,
   `IsCodegreeBounded.mono_tau`, `isCodegreeBounded_empty`, `codegree_le_one_of_card_eq`,
   `codegree_complete`, `IsCodegreeBounded.one_le_mul_card_pow`), `SimpleGraph.toUniformHypergraph`
   bridges and `isCodegreeBounded_toUniformHypergraph`, decidability of `IsWeakIndep`, and
   nontrivial positive/negative witnesses on `Fin 4`.
2. **Hypergraph container theorem (`hypergraph_container`)**: the universe-polymorphic
   Balogh–Morris–Samotij (2015) / Saxton–Thomason (2015) fingerprint-form hypergraph container
   theorem, proved under standard Lean axioms via the deterministic weighted scythe algorithm in
   `PaperLib.Combinatorics.HypergraphRegularity.ContainerScythe`.
3. **Container corollaries**: the bounded container-family theorem
   (`exists_container_family`), supersaturation-to-independent-set counting
   (`card_isWeakIndep_le_of_supersaturation`), and the simple-graph maximum-degree container
   corollary (`SimpleGraph.exists_container_family_of_maxDegree`).
4. **Base cases (under standard Lean axioms)**: exact zero-edge container theorems for `1`-uniform
   hypergraphs
   (`exists_container_one_uniform`), complete `r`-uniform hypergraphs
   (`exists_container_complete` with explicit `C = r * max 1 K`), and complete `r`-partite
   `r`-uniform hypergraphs (`completePartite`, `exists_container_completePartite`).
5. **Sharpness (under standard Lean axioms) and hypothesis-necessity counterexamples**: the `m`-edge
   perfect matching
   `matchingHypergraph` (`3 ^ m` weak independent sets, `3 ^ (m - k) ≤ #𝒞 * 2 ^ (m - k)` for
   any `k`-edge container family, and `not_container_without_codegree_bound` refuting the container
   theorem when the `ℓ = 2` co-degree condition is dropped) and the balanced complete bipartite
   graph `completeBipartite` (`bipartite_container_size_sharpness` proving `2 ≤ #𝒞` and
   `∃ A ∈ 𝒞, m ≤ #A` on `K_{m, m}`).

## Main declarations

- `TauCeti.UniformHypergraph.IsCodegreeBounded`, `isCodegreeBounded_def`, `isCodegreeBounded_iff`,
  `IsCodegreeBounded.mono_const`, `IsCodegreeBounded.mono_tau`, `isCodegreeBounded_empty`,
  `codegree_le_one_of_card_eq`, `codegree_complete`, `IsCodegreeBounded.one_le_mul_card_pow`,
  `isCodegreeBounded_toUniformHypergraph`,
  `exists_nontrivial_isCodegreeBounded_and_not_isCodegreeBounded`
- `SimpleGraph.card_edges_toUniformHypergraph`, `SimpleGraph.degree_toUniformHypergraph`,
  `SimpleGraph.isWeakIndep_toUniformHypergraph_iff`,
  `SimpleGraph.card_edges_induce_toUniformHypergraph`
- `TauCeti.UniformHypergraph.hypergraph_container`
- `TauCeti.UniformHypergraph.exists_container_family`,
  `TauCeti.UniformHypergraph.card_isWeakIndep_le_of_supersaturation`,
  `SimpleGraph.exists_container_family_of_maxDegree`
- `TauCeti.UniformHypergraph.exists_container_one_uniform`,
  `TauCeti.UniformHypergraph.exists_container_complete`,
  `TauCeti.UniformHypergraph.completePartite`,
  `TauCeti.UniformHypergraph.exists_container_completePartite`
- `TauCeti.UniformHypergraph.matchingHypergraph`,
  `TauCeti.UniformHypergraph.card_isWeakIndep_matchingHypergraph`,
  `TauCeti.UniformHypergraph.card_container_family_matching_ge`,
  `TauCeti.UniformHypergraph.matchingHypergraph_not_container_of_degree_only`,
  `TauCeti.UniformHypergraph.not_container_without_codegree_bound`,
  `TauCeti.UniformHypergraph.completeBipartite`,
  `TauCeti.UniformHypergraph.bipartite_container_size_sharpness`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Co-degree boundedness and (under standard Lean axioms) calculus -/

section CodegreeBounded

/-- Decidability of `H.IsWeakIndep` on a vertex type with decidable equality. -/
instance instDecidablePredIsWeakIndep {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) : DecidablePred H.IsWeakIndep :=
  fun _ ↦ decidable_of_iff' _ isWeakIndep_iff

/-- An `r`-uniform hypergraph `H` on a finite vertex type `V` is **`(K, τ)`-codegree bounded**
(the Balogh–Morris–Samotij / Saxton–Thomason co-degree condition) if for every `1 ≤ ℓ ≤ r` and
every `ℓ`-element subset `T : Finset V`,
`(H.codegree T : ℝ) * |V| ≤ K * τ ^ (ℓ - 1) * #H.edges`. -/
def IsCodegreeBounded {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (K τ : ℝ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ →
    (H.codegree T : ℝ) * (Fintype.card V : ℝ) ≤ K * τ ^ (ℓ - 1) * (#H.edges : ℝ)

/-- Definitional equality unfolding `(K, τ)`-codegree boundedness of `H`. -/
lemma isCodegreeBounded_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (K τ : ℝ) :
    H.IsCodegreeBounded K τ =
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ →
        (H.codegree T : ℝ) * (Fintype.card V : ℝ) ≤ K * τ ^ (ℓ - 1) * (#H.edges : ℝ) := by
  rfl

/-- Equivalence characterization of `(K, τ)`-codegree boundedness of `H`. -/
@[grind =] lemma isCodegreeBounded_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {K τ : ℝ} :
    H.IsCodegreeBounded K τ ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ →
        (H.codegree T : ℝ) * (Fintype.card V : ℝ) ≤ K * τ ^ (ℓ - 1) * (#H.edges : ℝ) :=
  Iff.rfl

/-- Increasing the constant `K` preserves `(K, τ)`-codegree boundedness whenever `0 ≤ τ`. -/
lemma IsCodegreeBounded.mono_const {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {K₁ K₂ τ : ℝ}
    (h : H.IsCodegreeBounded K₁ τ) (hK : K₁ ≤ K₂) (hτ : 0 ≤ τ) :
    H.IsCodegreeBounded K₂ τ := fun ℓ h1 h2 T hT ↦
  (h ℓ h1 h2 T hT).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (pow_nonneg hτ _)) (Nat.cast_nonneg _)

/-- Increasing the parameter `τ` preserves `(K, τ)`-codegree boundedness whenever `0 ≤ K` and
`0 ≤ τ₁`. -/
lemma IsCodegreeBounded.mono_tau {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {K τ₁ τ₂ : ℝ}
    (h : H.IsCodegreeBounded K τ₁) (hK : 0 ≤ K) (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    H.IsCodegreeBounded K τ₂ := fun ℓ h1 h2 T hT ↦
  (h ℓ h1 h2 T hT).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ₁ hτ _) hK) (Nat.cast_nonneg _)

/-- The empty `r`-uniform hypergraph is `(K, τ)`-codegree bounded for all `K, τ : ℝ`. -/
@[simp] lemma isCodegreeBounded_empty {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (K τ : ℝ) :
    (empty r V).IsCodegreeBounded K τ := by
  intro ℓ _ _ T _
  simp [codegree_def]

/-- Any `r`-element subset `T` of an `r`-uniform hypergraph `H` has codegree at most `1`. -/
lemma codegree_le_one_of_card_eq {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) {T : Finset V} (hT : #T = r) :
    H.codegree T ≤ 1 := by
  rw [codegree_def]
  have hsub : H.edges.filter (T ⊆ ·) ⊆ {T} := fun e he ↦ by
    rcases mem_filter.mp he with ⟨heH, hTe⟩
    exact mem_singleton.mpr (eq_of_subset_of_card_le hTe (by rw [H.edge_card e heH, hT])).symm
  exact (card_le_card hsub).trans_eq (card_singleton T)

/-- For `ℓ ≤ r` and any `ℓ`-element subset `T : Finset V`, the codegree of `T` in `complete r V`
equals `(|V| - ℓ).choose (r - ℓ)`. -/
theorem codegree_complete {r ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hℓr : ℓ ≤ r) {T : Finset V} (hT : #T = ℓ) :
    (complete r V).codegree T = (Fintype.card V - ℓ).choose (r - ℓ) := by
  rw [codegree_def]
  have hbij : #{e ∈ (complete r V).edges | T ⊆ e} = #((univ \ T).powersetCard (r - ℓ)) := by
    refine card_bij (fun e _ ↦ e \ T) ?_ ?_ ?_
    · intro e he
      rcases mem_filter.mp he with ⟨heH, hTe⟩
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ e) Subset.rfl, ?_⟩
      rw [card_sdiff_of_subset hTe, mem_edges_complete.mp heH, hT]
    · intro e₁ he₁ e₂ he₂ hEq
      rw [← union_sdiff_of_subset (mem_filter.mp he₁).2,
        ← union_sdiff_of_subset (mem_filter.mp he₂).2, hEq]
    · intro W hW
      rcases mem_powersetCard.mp hW with ⟨hWsub, hWcard⟩
      have hdisj : Disjoint T W := Disjoint.mono_right hWsub disjoint_sdiff_self_right
      refine ⟨T ∪ W, mem_filter.mpr ⟨mem_edges_complete.mpr ?_, subset_union_left⟩,
        union_sdiff_cancel_left hdisj⟩
      rw [card_union_of_disjoint hdisj, hT, hWcard, Nat.add_sub_of_le hℓr]
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ T), card_univ, hT]

/-- **Parameter lower bound from co-degree boundedness**: if a nonempty `r`-uniform hypergraph `H`
(`1 ≤ r`) is `(K, τ)`-codegree bounded, then `1 ≤ K * (τ * |V|) ^ (r - 1)`. -/
theorem IsCodegreeBounded.one_le_mul_card_pow {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {K τ : ℝ} (h : H.IsCodegreeBounded K τ)
    (hr : 1 ≤ r) (hne : H.edges.Nonempty) :
    1 ≤ K * (τ * (Fintype.card V : ℝ)) ^ (r - 1) := by
  rcases hne with ⟨e, heH⟩
  have her : #e = r := H.edge_card e heH
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    rcases card_pos.mp (by omega : 0 < #e) with ⟨v, _⟩
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)
  have hcodeg_pos : 1 ≤ H.codegree e := by
    rw [codegree_def]
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨heH, Subset.rfl⟩⟩
  have hVle : (Fintype.card V : ℝ) ≤ K * τ ^ (r - 1) * (#H.edges : ℝ) := by
    calc (Fintype.card V : ℝ)
        = 1 * (Fintype.card V : ℝ) := (one_mul _).symm
      _ ≤ (H.codegree e : ℝ) * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcodeg_pos) hVpos.le
      _ ≤ K * τ ^ (r - 1) * (#H.edges : ℝ) := h r hr le_rfl e her
  have hepos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨e, heH⟩)
  have hKτ_nonneg : 0 ≤ K * τ ^ (r - 1) :=
    (pos_of_mul_pos_left (hVpos.trans_le hVle) hepos.le).le
  have hcard_le : #H.edges ≤ (Fintype.card V) ^ r := by
    calc #H.edges ≤ (Fintype.card V).choose r := H.card_edges_le
      _ ≤ r.factorial * (Fintype.card V).choose r :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
      _ = (Fintype.card V).descFactorial r := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      _ ≤ (Fintype.card V) ^ r := Nat.descFactorial_le_pow _ _
  have hpow : (Fintype.card V : ℝ) ^ r =
      (Fintype.card V : ℝ) ^ (r - 1) * (Fintype.card V : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  have hmul : 1 * (Fintype.card V : ℝ) ≤
      (K * (τ * (Fintype.card V : ℝ)) ^ (r - 1)) * (Fintype.card V : ℝ) := by
    calc 1 * (Fintype.card V : ℝ)
        = (Fintype.card V : ℝ) := one_mul _
      _ ≤ K * τ ^ (r - 1) * (#H.edges : ℝ) := hVle
      _ ≤ K * τ ^ (r - 1) * (Fintype.card V : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) hKτ_nonneg
      _ = (K * (τ * (Fintype.card V : ℝ)) ^ (r - 1)) * (Fintype.card V : ℝ) := by
          rw [hpow, mul_pow]; ring
  exact le_of_mul_le_mul_right hmul hVpos

end CodegreeBounded

end TauCeti.UniformHypergraph

/-! ### Simple-graph bridges for `SimpleGraph.toUniformHypergraph` -/

section SimpleGraphBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sym2_toFinset_eq_imp {G : SimpleGraph V} [DecidableRel G.Adj]
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeFinset) (he₂ : e₂ ∈ G.edgeFinset)
    (hEq : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
      rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
      have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := hEq ▸ mem_insert_self u₁ {v₁}
      have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self v₁)
      rcases mem_insert.mp hu₁ with rfl | hu₁v₂
      · rcases mem_insert.mp hv₁ with hvu | hv₁v₂
        · exact absurd hvu.symm he₁.ne
        · rw [mem_singleton.mp hv₁v₂]
      · rw [mem_singleton.mp hu₁v₂] at he₁ ⊢
        rcases mem_insert.mp hv₁ with rfl | hv₁v₂
        · exact Sym2.eq_swap
        · exact absurd (mem_singleton.mp hv₁v₂).symm he₁.ne

/-- The induced hyperedge count `#(G.toUniformHypergraph.induce A).edges` equals the number of
graph edges of `G` whose endpoints both lie in `A`. -/
theorem SimpleGraph.card_edges_induce_toUniformHypergraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) :
    #(G.toUniformHypergraph.induce A).edges =
      #(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) := by
  symm
  refine card_bij (fun e _ ↦ e.toFinset) ?_
    (fun _ h₁ _ h₂ hEq ↦ sym2_toFinset_eq_imp (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 hEq) ?_
  · intro e he
    rcases mem_filter.mp he with ⟨heG, heA⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at heG
      rw [TauCeti.UniformHypergraph.mem_induce_edges_iff]
      refine ⟨?_, heA⟩
      rw [Sym2.toFinset_mk_eq, SimpleGraph.insert_mem_toUniformHypergraph_edges]
      exact heG
  · intro e he
    rcases TauCeti.UniformHypergraph.mem_induce_edges_iff.mp he with ⟨heG, heA⟩
    rcases card_eq_two.mp (G.toUniformHypergraph.edge_card e heG) with ⟨u, v, _, rfl⟩
    have hadj : G.Adj u v := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp heG
    refine ⟨s(u, v), mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩, Sym2.toFinset_mk_eq⟩
    rw [Sym2.toFinset_mk_eq]; exact heA

/-- The edge count of `G.toUniformHypergraph` equals `#G.edgeFinset`. -/
theorem SimpleGraph.card_edges_toUniformHypergraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.toUniformHypergraph.edges = #G.edgeFinset := by
  have h := G.card_edges_induce_toUniformHypergraph univ
  rwa [TauCeti.UniformHypergraph.induce_univ,
    filter_true_of_mem fun _ _ ↦ subset_univ _] at h

/-- Vertex degrees in `G.toUniformHypergraph` agree with `SimpleGraph.degree`. -/
@[simp] theorem SimpleGraph.degree_toUniformHypergraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    G.toUniformHypergraph.degree v = G.degree v := by
  rw [TauCeti.UniformHypergraph.degree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine card_bij (fun u _ ↦ ({v, u} : Finset V)) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff,
      SimpleGraph.insert_mem_toUniformHypergraph_edges]
    exact ⟨hu, mem_insert_self v {u}⟩
  · intro u₁ hu₁ u₂ hu₂ hEq
    rw [SimpleGraph.mem_neighborFinset] at hu₁ hu₂
    have hmem : u₁ ∈ ({v, u₂} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self u₁)
    rcases mem_insert.mp hmem with rfl | hEq'
    · exact absurd rfl hu₁.ne
    · exact mem_singleton.mp hEq'
  · intro e he
    rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he with ⟨heG, hv⟩
    rcases card_eq_two.mp (G.toUniformHypergraph.edge_card e heG) with ⟨a, b, _, rfl⟩
    have hadj : G.Adj a b := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp heG
    rcases mem_insert.mp hv with rfl | hvb
    · exact ⟨b, (G.mem_neighborFinset v b).mpr hadj, rfl⟩
    · obtain rfl := mem_singleton.mp hvb
      exact ⟨a, (G.mem_neighborFinset v a).mpr hadj.symm, pair_comm v a⟩

/-- Weak independent sets of `G.toUniformHypergraph` are exactly the independent vertex subsets
of `G`. -/
theorem SimpleGraph.isWeakIndep_toUniformHypergraph_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : Finset V} :
    G.toUniformHypergraph.IsWeakIndep I ↔ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
  rw [TauCeti.UniformHypergraph.isWeakIndep_iff]
  refine ⟨fun h u hu v hv hadj ↦ ?_, fun h e he hsub ↦ ?_⟩
  · exact h {u, v} (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hadj)
      (insert_subset hu (singleton_subset_iff.mpr hv))
  · rcases card_eq_two.mp (G.toUniformHypergraph.edge_card e he) with ⟨u, v, _, rfl⟩
    exact h u (hsub (mem_insert_self u {v})) v (hsub (mem_insert_of_mem (mem_singleton_self v)))
      (SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he)

end SimpleGraphBridge

namespace TauCeti.UniformHypergraph

/-- A finite simple graph `G` satisfying the maximum-degree bound
`Δ(G) * |V| ≤ K * |E(G)|` and pair bound `|V| ≤ K * τ * |E(G)|` yields a `(K, τ)`-codegree
bounded `2`-uniform hypergraph `G.toUniformHypergraph`. -/
theorem isCodegreeBounded_toUniformHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K τ : ℝ}
    (hdeg : (G.maxDegree : ℝ) * (Fintype.card V : ℝ) ≤ K * (#G.edgeFinset : ℝ))
    (hpair : (Fintype.card V : ℝ) ≤ K * τ * (#G.edgeFinset : ℝ)) :
    G.toUniformHypergraph.IsCodegreeBounded K τ := by
  intro ℓ h1 h2 T hT
  rw [SimpleGraph.card_edges_toUniformHypergraph]
  have hℓ : ℓ = 1 ∨ ℓ = 2 := by omega
  rcases hℓ with rfl | rfl
  · rcases card_eq_one.mp hT with ⟨v, rfl⟩
    rw [codegree_singleton, SimpleGraph.degree_toUniformHypergraph, Nat.sub_self, pow_zero, mul_one]
    have hle : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree v
    exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans hdeg
  · rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    have hc : (G.toUniformHypergraph.codegree T : ℝ) ≤ 1 := by
      exact_mod_cast G.toUniformHypergraph.codegree_le_one_of_card_eq hT
    calc (G.toUniformHypergraph.codegree T : ℝ) * (Fintype.card V : ℝ)
        ≤ 1 * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
      _ = (Fintype.card V : ℝ) := one_mul _
      _ ≤ K * τ * (#G.edgeFinset : ℝ) := hpair

/-- Positive and negative non-vacuity witnesses for `IsCodegreeBounded` on `Fin 4`:
`K_4` is `(2, 1 / 3)`-codegree bounded, but not `(2, 1 / 4)`-codegree bounded. -/
theorem exists_nontrivial_isCodegreeBounded_and_not_isCodegreeBounded :
    (complete 2 (Fin 4)).IsCodegreeBounded 2 (1 / 3) ∧
      ¬ (complete 2 (Fin 4)).IsCodegreeBounded 2 (1 / 4) := by
  have hedges : #(complete 2 (Fin 4)).edges = 6 := by
    rw [card_edges_complete, Fintype.card_fin]; decide
  constructor
  · intro ℓ h1 h2 T hT
    rw [codegree_complete h2 hT, hedges, Fintype.card_fin]
    have hℓ : ℓ = 1 ∨ ℓ = 2 := by omega
    rcases hℓ with rfl | rfl <;> norm_num
  · intro h
    have hstep := h 2 (by omega) le_rfl ({0, 1} : Finset (Fin 4)) (by decide)
    rw [codegree_complete le_rfl (by decide : #({0, 1} : Finset (Fin 4)) = 2),
      hedges, Fintype.card_fin] at hstep
    norm_num at hstep

/-! ### Hypergraph container theorem -/

/-- **Balogh–Morris–Samotij / Saxton–Thomason Hypergraph Container Theorem** (fingerprint form):
for every uniformity `r ≥ 1` and constants `K > 0`, `ε > 0`, there exists `C > 0` (depending only
on `r`, `K`, and `ε`) such that every `(K, τ)`-codegree bounded `r`-uniform hypergraph `H` on a
finite vertex type `V` with `0 < τ ≤ 1` admits a fingerprint map `f : Finset V → Finset V` and a
container map `g : Finset V → Finset V` such that every weak independent set `I` of `H` satisfies
`f I ⊆ I`, `#(f I) ≤ C * τ * |V|`, `I ⊆ g (f I)`, and
`#(H.induce (g (f I))).edges ≤ ε * #H.edges`. -/
theorem hypergraph_container.{u} {r : ℕ} (hr : 1 ≤ r)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → τ ≤ 1 → H.IsCodegreeBounded K τ →
        ∃ (f g : Finset V → Finset V),
          ∀ I : Finset V, H.IsWeakIndep I →
            f I ⊆ I ∧
            (#(f I) : ℝ) ≤ C * τ * (Fintype.card V : ℝ) ∧
            I ⊆ g (f I) ∧
            (#(H.induce (g (f I))).edges : ℝ) ≤ ε * (#H.edges : ℝ) := by
  exact exists_hypergraph_container.{u} hr hK hε

/-! ### Container corollaries -/

/-- **Container-family cardinality bound**: every `(K, τ)`-codegree bounded `r`-uniform hypergraph
`H` (`1 ≤ r`, `0 < τ ≤ 1`) admits a family `𝒞` of containers covering all weak independent sets,
each inducing at most `ε * #H.edges` hyperedges, with
`#𝒞 ≤ ∑_{j ≤ ⌊C * τ * |V|⌋₊} |V|.choose j`. -/
theorem exists_container_family.{u} {r : ℕ} (hr : 1 ≤ r)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → τ ≤ 1 → H.IsCodegreeBounded K τ →
        ∃ 𝒞 : Finset (Finset V),
          (∀ I : Finset V, H.IsWeakIndep I → ∃ A ∈ 𝒞, I ⊆ A) ∧
          (∀ A ∈ 𝒞, (#(H.induce A).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧
          #𝒞 ≤ ∑ j ∈ Finset.range (⌊C * τ * (Fintype.card V : ℝ)⌋₊ + 1),
            (Fintype.card V).choose j := by
  rcases hypergraph_container.{u} hr hK hε with ⟨C, hC, hcont⟩
  refine ⟨C, hC, fun {V} _ _ H {τ} hτ0 hτ1 hbdd ↦ ?_⟩
  rcases hcont H hτ0 hτ1 hbdd with ⟨f, g, hfg⟩
  let 𝒮 : Finset (Finset V) := (univ.filter fun I : Finset V ↦ H.IsWeakIndep I).image f
  refine ⟨𝒮.image g, ?_, ?_, ?_⟩
  · intro I hI
    exact ⟨g (f I), mem_image_of_mem g (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ I, hI⟩)),
      (hfg I hI).2.2.1⟩
  · intro A hA
    rcases mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases mem_image.mp hS with ⟨I, hI, rfl⟩
    exact (hfg I (mem_filter.mp hI).2).2.2.2
  · let N : ℕ := ⌊C * τ * (Fintype.card V : ℝ)⌋₊
    have h𝒮sub : 𝒮 ⊆ (Finset.range (N + 1)).biUnion fun j ↦ (univ : Finset V).powersetCard j := by
      intro S hS
      rcases mem_image.mp hS with ⟨I, hI, rfl⟩
      have hcardN : #(f I) ≤ N := Nat.le_floor (hfg I (mem_filter.mp hI).2).2.1
      exact mem_biUnion.mpr ⟨#(f I), mem_range.mpr (Nat.lt_succ_of_le hcardN),
        mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
    calc #(𝒮.image g)
        ≤ #𝒮 := card_image_le
      _ ≤ #((Finset.range (N + 1)).biUnion fun j ↦ (univ : Finset V).powersetCard j) :=
          card_le_card h𝒮sub
      _ ≤ ∑ j ∈ Finset.range (N + 1), #((univ : Finset V).powersetCard j) := card_biUnion_le
      _ = ∑ j ∈ Finset.range (N + 1), (Fintype.card V).choose j :=
          sum_congr rfl fun j _ ↦ by rw [card_powersetCard, card_univ]

/-- **Supersaturation-to-independent-set counting corollary**: if every subset `A : Finset V` of
size `> m` induces strictly more than `ε * #H.edges` hyperedges of a `(K, τ)`-codegree bounded
`r`-uniform hypergraph `H` (`1 ≤ r`, `0 < τ ≤ 1`), then the total number of weak independent sets
of `H` is at most `(∑_{j ≤ ⌊C * τ * |V|⌋₊} |V|.choose j) * 2 ^ m`. -/
theorem card_isWeakIndep_le_of_supersaturation.{u} {r : ℕ} (hr : 1 ≤ r)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {τ : ℝ} {m : ℕ},
        0 < τ → τ ≤ 1 → H.IsCodegreeBounded K τ →
        (∀ A : Finset V, m < #A → ε * (#H.edges : ℝ) < (#(H.induce A).edges : ℝ)) →
        #{I : Finset V | H.IsWeakIndep I} ≤
          (∑ j ∈ Finset.range (⌊C * τ * (Fintype.card V : ℝ)⌋₊ + 1),
            (Fintype.card V).choose j) * 2 ^ m := by
  rcases exists_container_family.{u} hr hK hε with ⟨C, hC, hfam⟩
  refine ⟨C, hC, fun {V} _ _ H {τ} {m} hτ0 hτ1 hbdd hsup ↦ ?_⟩
  rcases hfam H hτ0 hτ1 hbdd with ⟨𝒞, hcov, hedge, hcard⟩
  have hAcard : ∀ A ∈ 𝒞, #A ≤ m := fun A hA ↦ by
    by_contra! hlt
    exact not_lt_of_ge (hedge A hA) (hsup A hlt)
  have hsub : (univ.filter fun I : Finset V ↦ H.IsWeakIndep I) ⊆ 𝒞.biUnion Finset.powerset := by
    intro I hI
    rcases hcov I (mem_filter.mp hI).2 with ⟨A, hA, hIA⟩
    exact mem_biUnion.mpr ⟨A, hA, mem_powerset.mpr hIA⟩
  calc #{I : Finset V | H.IsWeakIndep I}
      ≤ #(𝒞.biUnion Finset.powerset) := card_le_card hsub
    _ ≤ ∑ A ∈ 𝒞, #A.powerset := card_biUnion_le
    _ = ∑ A ∈ 𝒞, 2 ^ #A := sum_congr rfl fun A _ ↦ card_powerset A
    _ ≤ ∑ _A ∈ 𝒞, 2 ^ m :=
        sum_le_sum fun A hA ↦ Nat.pow_le_pow_right (by omega) (hAcard A hA)
    _ = #𝒞 * 2 ^ m := by rw [sum_const, smul_eq_mul]
    _ ≤ (∑ j ∈ Finset.range (⌊C * τ * (Fintype.card V : ℝ)⌋₊ + 1),
          (Fintype.card V).choose j) * 2 ^ m := Nat.mul_le_mul_right _ hcard

end TauCeti.UniformHypergraph

/-- **Graph container corollary (`r = 2`)**: for every `K > 0` and `ε > 0`, there exists `C > 0`
such that every finite simple graph `G` satisfying `Δ(G) * |V| ≤ K * |E(G)|` and
`|V| ≤ K * τ * |E(G)|` (`0 < τ ≤ 1`) admits a container family `𝒞` covering all independent sets
of `G`, each inducing at most `ε * |E(G)|` edges, with
`#𝒞 ≤ ∑_{j ≤ ⌊C * τ * |V|⌋₊} |V|.choose j`. -/
theorem SimpleGraph.exists_container_family_of_maxDegree.{u}
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {τ : ℝ},
        0 < τ → τ ≤ 1 →
        (G.maxDegree : ℝ) * (Fintype.card V : ℝ) ≤ K * (#G.edgeFinset : ℝ) →
        (Fintype.card V : ℝ) ≤ K * τ * (#G.edgeFinset : ℝ) →
        ∃ 𝒞 : Finset (Finset V),
          (∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → ∃ A ∈ 𝒞, I ⊆ A) ∧
          (∀ A ∈ 𝒞,
            (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) : ℝ) ≤ ε * (#G.edgeFinset : ℝ)) ∧
          #𝒞 ≤ ∑ j ∈ Finset.range (⌊C * τ * (Fintype.card V : ℝ)⌋₊ + 1),
            (Fintype.card V).choose j := by
  rcases TauCeti.UniformHypergraph.exists_container_family.{u} (r := 2) (by omega) hK hε with
    ⟨C, hC, hfam⟩
  refine ⟨C, hC, fun {V} _ _ G _ {τ} hτ0 hτ1 hdeg hpair ↦ ?_⟩
  have hbdd := TauCeti.UniformHypergraph.isCodegreeBounded_toUniformHypergraph G hdeg hpair
  rcases hfam G.toUniformHypergraph hτ0 hτ1 hbdd with ⟨𝒞, hcov, hedge, hcard⟩
  refine ⟨𝒞, fun I hI ↦ hcov I ((SimpleGraph.isWeakIndep_toUniformHypergraph_iff G).mpr hI),
    fun A hA ↦ ?_, hcard⟩
  have h := hedge A hA
  rwa [SimpleGraph.card_edges_induce_toUniformHypergraph,
    SimpleGraph.card_edges_toUniformHypergraph] at h

/-! ### Base cases (under standard Lean axioms) -/

namespace TauCeti.UniformHypergraph

section BaseCases

/-- **Exact container theorem for `1`-uniform hypergraphs**: every `1`-uniform hypergraph `H` on a
finite vertex type `V` admits a single zero-edge container (with empty fingerprint `f _ = ∅`)
covering every weak independent set of `H`. -/
theorem exists_container_one_uniform {V : Type*} [Finite V] [DecidableEq V]
    (H : UniformHypergraph 1 V) :
    ∃ (f g : Finset V → Finset V),
      (∀ I : Finset V, f I = ∅) ∧
      ∀ I : Finset V, H.IsWeakIndep I →
        f I ⊆ I ∧ I ⊆ g (f I) ∧ (H.induce (g (f I))).edges = ∅ := by
  have hfin : Fintype V := Fintype.ofFinite V
  refine ⟨fun _ ↦ ∅, fun _ ↦ (@univ V hfin).filter fun v : V ↦ ({v} : Finset V) ∉ H.edges,
    fun _ ↦ rfl, fun I hI ↦ ⟨empty_subset I, ?_, ?_⟩⟩
  · intro v hv
    refine mem_filter.mpr ⟨@mem_univ V hfin v, fun hmem ↦ ?_⟩
    exact isWeakIndep_iff.mp hI {v} hmem (singleton_subset_iff.mpr hv)
  · rw [eq_empty_iff_forall_notMem]
    intro e he
    rcases mem_induce_edges_iff.mp he with ⟨heH, hsub⟩
    rcases card_eq_one.mp (H.edge_card e heH) with ⟨v, rfl⟩
    exact (mem_filter.mp (hsub (mem_singleton_self v))).2 heH

private lemma choose_mul_mul_sub_one {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    n.choose r * r * (r - 1) = n * (n - 1) * (n - 2).choose (r - 2) := by
  have h1 : n.choose r * r = n * (n - 1).choose (r - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
    linarith
  have h2 : (n - 1).choose (r - 1) * (r - 1) = (n - 1) * (n - 2).choose (r - 2) := by
    have h := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
    have ha : n - 2 + 1 = n - 1 := by omega
    have hb : r - 2 + 1 = r - 1 := by omega
    rw [ha, hb] at h
    linarith
  calc n.choose r * r * (r - 1)
      = n * ((n - 1).choose (r - 1) * (r - 1)) := by rw [h1, mul_assoc]
    _ = n * (n - 1) * (n - 2).choose (r - 2) := by rw [h2, mul_assoc]

/-- **Complete `r`-uniform hypergraph base case**: for every `1 ≤ r`, finite vertex type `V`, and
`(K, τ)`-codegree bounded complete hypergraph `complete r V` (`0 ≤ τ`), the container conclusion
holds under standard Lean axioms with explicit constant `C = r * max 1 K > 0` and zero edges in
every
container. -/
theorem exists_container_complete {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    {K τ : ℝ} (hτ : 0 ≤ τ) (hbdd : (complete r V).IsCodegreeBounded K τ) :
    0 < (r : ℝ) * max 1 K ∧
    ∃ (f g : Finset V → Finset V),
      ∀ I : Finset V, (complete r V).IsWeakIndep I →
        f I ⊆ I ∧
        (#(f I) : ℝ) ≤ ((r : ℝ) * max 1 K) * τ * (Fintype.card V : ℝ) ∧
        I ⊆ g (f I) ∧
        ((complete r V).induce (g (f I))).edges = ∅ := by
  have hCpos : 0 < (r : ℝ) * max 1 K :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (lt_of_lt_of_le zero_lt_one (le_max_left 1 K))
  refine ⟨hCpos, ?_⟩
  by_cases hlt : Fintype.card V < r
  · refine ⟨fun _ ↦ ∅, fun _ ↦ univ, fun I _ ↦ ⟨empty_subset I, ?_, subset_univ I, ?_⟩⟩
    · simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg hCpos.le hτ) (Nat.cast_nonneg _)
    · rw [induce_univ, ← card_eq_zero, card_edges_complete, Nat.choose_eq_zero_of_lt hlt]
  · push Not at hlt
    refine ⟨id, id, fun I hI ↦ ⟨Subset.rfl, ?_, Subset.rfl,
      isWeakIndep_induce_edges_eq_empty_iff.mpr hI⟩⟩
    have hIlt : #I < r := by
      by_contra! hge
      rcases exists_subset_card_eq hge with ⟨e, heI, her⟩
      exact isWeakIndep_iff.mp hI e (mem_edges_complete.mpr her) heI
    by_cases hr1 : r = 1
    · subst hr1
      have hI0 : #I = 0 := by omega
      simp only [id_eq, hI0, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg hCpos.le hτ) (Nat.cast_nonneg _)
    · have hr2 : 2 ≤ r := by omega
      rcases exists_subset_card_eq (s := (univ : Finset V)) (n := 2)
          (by rw [card_univ]; omega) with ⟨T, _, hT⟩
      have hstep := hbdd 2 (by omega) hr2 T hT
      rw [codegree_complete hr2 hT, card_edges_complete, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
        at hstep
      have hbinR : ((Fintype.card V).choose r : ℝ) * (r : ℝ) * ((r - 1 : ℕ) : ℝ) =
          (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) *
            ((Fintype.card V - 2).choose (r - 2) : ℝ) := by
        exact_mod_cast choose_mul_mul_sub_one hr2 hlt
      have hrr_pos : (0 : ℝ) < (r : ℝ) * ((r - 1 : ℕ) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      have hch_pos : (0 : ℝ) < ((Fintype.card V - 2).choose (r - 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul : ((r : ℝ) * ((r - 1 : ℕ) : ℝ)) *
            (((Fintype.card V - 2).choose (r - 2) : ℝ) * (Fintype.card V : ℝ)) ≤
          (K * τ * ((Fintype.card V - 1 : ℕ) : ℝ)) *
            (((Fintype.card V - 2).choose (r - 2) : ℝ) * (Fintype.card V : ℝ)) := by
        calc ((r : ℝ) * ((r - 1 : ℕ) : ℝ)) *
              (((Fintype.card V - 2).choose (r - 2) : ℝ) * (Fintype.card V : ℝ))
            ≤ ((r : ℝ) * ((r - 1 : ℕ) : ℝ)) * (K * τ * ((Fintype.card V).choose r : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep hrr_pos.le
          _ = K * τ * (((Fintype.card V).choose r : ℝ) * (r : ℝ) * ((r - 1 : ℕ) : ℝ)) := by ring
          _ = K * τ * ((Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) *
                ((Fintype.card V - 2).choose (r - 2) : ℝ)) := by rw [hbinR]
          _ = (K * τ * ((Fintype.card V - 1 : ℕ) : ℝ)) *
                (((Fintype.card V - 2).choose (r - 2) : ℝ) * (Fintype.card V : ℝ)) := by ring
      have hrr_le : (r : ℝ) * ((r - 1 : ℕ) : ℝ) ≤ K * τ * ((Fintype.card V - 1 : ℕ) : ℝ) :=
        le_of_mul_le_mul_right hmul (mul_pos hch_pos hV_pos)
      have hV1_pos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hKτ_pos : 0 < K * τ := pos_of_mul_pos_left (hrr_pos.trans_le hrr_le) hV1_pos.le
      have hV1_le : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast Nat.sub_le (Fintype.card V) 1
      have hI_le : (#I : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hIlt
      have hr1_le : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hK_le : K ≤ (r : ℝ) * max 1 K := by
        calc K ≤ 1 * max 1 K := by rw [one_mul]; exact le_max_right (1 : ℝ) K
          _ ≤ (r : ℝ) * max 1 K :=
              mul_le_mul_of_nonneg_right hr1_le (le_trans zero_le_one (le_max_left 1 K))
      calc (#(id I) : ℝ)
          = (#I : ℝ) := rfl
        _ ≤ 1 * ((r - 1 : ℕ) : ℝ) := by rw [one_mul]; exact hI_le
        _ ≤ (r : ℝ) * ((r - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hr1_le (Nat.cast_nonneg _)
        _ ≤ K * τ * ((Fintype.card V - 1 : ℕ) : ℝ) := hrr_le
        _ ≤ K * τ * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_left hV1_le hKτ_pos.le
        _ ≤ ((r : ℝ) * max 1 K) * τ * (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK_le hτ) (Nat.cast_nonneg _)

/-- The **complete `r`-partite `r`-uniform hypergraph** determined by a color assignment
`c : V → Fin r` on a finite vertex type `V`: its hyperedges are the `r`-element transversals
meeting every color class `i : Fin r`. -/
def completePartite {r : ℕ} {V : Type*} [Fintype V]
    (c : V → Fin r) : UniformHypergraph r V where
  edges := (univ.powersetCard r).filter fun e ↦ e.image c = univ
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional equality unfolding `completePartite c`. -/
lemma completePartite_def {r : ℕ} {V : Type*} [Fintype V] (c : V → Fin r) :
    completePartite c =
      ⟨(univ.powersetCard r).filter fun e ↦ e.image c = univ,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by
  rfl

/-- An edge belongs to `completePartite c` iff it has cardinality `r` and meets every color
class. -/
@[simp, grind =] lemma mem_edges_completePartite_iff {r : ℕ} {V : Type*} [Fintype V]
    {c : V → Fin r} {e : Finset V} :
    e ∈ (completePartite c).edges ↔ #e = r ∧ e.image c = univ := by
  rw [completePartite_def]
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]

/-- **Complete `r`-partite `r`-uniform hypergraph base case**: for every color assignment
`c : V → Fin r` on a finite vertex type `V`, `completePartite c` admits a container family `𝒞` of
at most `r` zero-edge containers covering every weak independent set. -/
theorem exists_container_completePartite {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → Fin r) :
    ∃ 𝒞 : Finset (Finset V),
      (∀ I : Finset V, (completePartite c).IsWeakIndep I → ∃ A ∈ 𝒞, I ⊆ A) ∧
      (∀ A ∈ 𝒞, ((completePartite c).induce A).edges = ∅) ∧
      #𝒞 ≤ r := by
  let 𝒞 : Finset (Finset V) := univ.image fun i : Fin r ↦ univ.filter fun v : V ↦ c v ≠ i
  refine ⟨𝒞, ?_, ?_, ?_⟩
  · intro I hI
    have hnot : I.image c ≠ univ := by
      intro himg
      have hex : ∀ i : Fin r, ∃ v ∈ I, c v = i := fun i ↦ mem_image.mp (himg ▸ mem_univ i)
      choose φ hφI hφc using hex
      have hφinj : Function.Injective φ := fun i j hEq ↦ by rw [← hφc i, ← hφc j, hEq]
      let e : Finset V := univ.image φ
      have heI : e ⊆ I := fun v hv ↦ by
        rcases mem_image.mp hv with ⟨i, _, rfl⟩
        exact hφI i
      have hecard : #e = r := by
        rw [card_image_of_injective _ hφinj, card_univ, Fintype.card_fin]
      have heimg : e.image c = univ := by
        ext i; simp only [e, image_image, mem_image, mem_univ, true_and, iff_true]
        exact ⟨i, hφc i⟩
      exact isWeakIndep_iff.mp hI e (mem_edges_completePartite_iff.mpr ⟨hecard, heimg⟩) heI
    have hssub : I.image c ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hnot⟩
    rcases exists_of_ssubset hssub with ⟨i, _, hi⟩
    refine ⟨univ.filter fun v : V ↦ c v ≠ i, mem_image_of_mem _ (mem_univ i), fun v hv ↦ ?_⟩
    exact mem_filter.mpr ⟨mem_univ v, fun hcv ↦ hi (mem_image.mpr ⟨v, hv, hcv⟩)⟩
  · intro A hA
    rcases mem_image.mp hA with ⟨i, _, rfl⟩
    rw [eq_empty_iff_forall_notMem]
    intro e he
    rcases mem_induce_edges_iff.mp he with ⟨heH, heA⟩
    have himg : e.image c = univ := (mem_edges_completePartite_iff.mp heH).2
    rcases mem_image.mp (himg ▸ mem_univ i) with ⟨v, hve, hcv⟩
    exact (mem_filter.mp (heA hve)).2 hcv
  · exact card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])

end BaseCases

/-! ### Sharpness (under standard Lean axioms) and hypothesis-necessity counterexamples -/

section Sharpness

/-- The **`m`-edge perfect matching** `M_m` as a `2`-uniform hypergraph on `Fin m × Fin 2`,
with hyperedges `{(i, 0), (i, 1)}` for `i : Fin m`. -/
def matchingHypergraph (m : ℕ) : UniformHypergraph 2 (Fin m × Fin 2) where
  edges := univ.image fun i : Fin m ↦ ({(i, 0), (i, 1)} : Finset (Fin m × Fin 2))
  edge_card _ he := by
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact card_pair (by simp)

/-- Definitional equality unfolding `matchingHypergraph m`. -/
lemma matchingHypergraph_def (m : ℕ) :
    matchingHypergraph m =
      ⟨univ.image fun i : Fin m ↦ ({(i, 0), (i, 1)} : Finset (Fin m × Fin 2)),
        fun _ he ↦ by rcases mem_image.mp he with ⟨i, _, rfl⟩; exact card_pair (by simp)⟩ := by
  rfl

/-- An edge belongs to `matchingHypergraph m` iff it is a pair `{(i, 0), (i, 1)}` for some
`i : Fin m`. -/
@[simp, grind =] lemma mem_edges_matchingHypergraph_iff {m : ℕ} {e : Finset (Fin m × Fin 2)} :
    e ∈ (matchingHypergraph m).edges ↔ ∃ i : Fin m, e = {(i, 0), (i, 1)} := by
  rw [matchingHypergraph_def]
  simp only [mem_image, mem_univ, true_and, eq_comm]

private lemma matchingEdge_injective (m : ℕ) :
    Function.Injective (fun i : Fin m ↦ ({(i, 0), (i, 1)} : Finset (Fin m × Fin 2))) := by
  intro i j hEq
  dsimp only at hEq
  have hmem : (i, (0 : Fin 2)) ∈ ({(j, 0), (j, 1)} : Finset (Fin m × Fin 2)) :=
    hEq ▸ mem_insert_self _ _
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

/-- The `m`-edge perfect matching `matchingHypergraph m` has exactly `m` edges. -/
@[simp, grind =] lemma card_edges_matchingHypergraph (m : ℕ) :
    #(matchingHypergraph m).edges = m := by
  rw [matchingHypergraph_def, card_image_of_injective _ (matchingEdge_injective m),
    card_univ, Fintype.card_fin]

/-- Every vertex in `matchingHypergraph m` has degree `1`. -/
@[simp] lemma degree_matchingHypergraph (m : ℕ) (v : Fin m × Fin 2) :
    (matchingHypergraph m).degree v = 1 := by
  rw [degree_def, incEdges_def]
  have hfilt : (matchingHypergraph m).edges.filter (v ∈ ·) = {{(v.1, 0), (v.1, 1)}} := by
    ext e
    simp only [mem_filter, mem_edges_matchingHypergraph_iff, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, rfl⟩, hv⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with h0 | h1 <;> rw [congrArg Prod.fst (by assumption)]
    · rintro rfl
      refine ⟨⟨v.1, rfl⟩, ?_⟩
      rcases v with ⟨i, b⟩
      fin_cases b
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
  rw [hfilt, card_singleton]

/-- A subset `I` of `Fin m × Fin 2` is weakly independent in `matchingHypergraph m` iff it
contains no matched pair `{(i, 0), (i, 1)}`. -/
lemma isWeakIndep_matchingHypergraph_iff {m : ℕ} {I : Finset (Fin m × Fin 2)} :
    (matchingHypergraph m).IsWeakIndep I ↔ ∀ i : Fin m, ¬ ((i, 0) ∈ I ∧ (i, 1) ∈ I) := by
  rw [isWeakIndep_iff]
  refine ⟨fun h i ⟨h0, h1⟩ ↦ ?_, fun h e he hsub ↦ ?_⟩
  · exact h {(i, 0), (i, 1)} (mem_edges_matchingHypergraph_iff.mpr ⟨i, rfl⟩)
      (insert_subset h0 (singleton_subset_iff.mpr h1))
  · rcases mem_edges_matchingHypergraph_iff.mp he with ⟨i, rfl⟩
    exact h i ⟨hsub (mem_insert_self _ _), hsub (mem_insert_of_mem (mem_singleton_self _))⟩

private def matchingCode {m : ℕ} (I : Finset (Fin m × Fin 2)) : Fin m → Fin 3 :=
  fun i ↦ if (i, (0 : Fin 2)) ∈ I then (1 : Fin 3)
    else if (i, (1 : Fin 2)) ∈ I then (2 : Fin 3) else 0

private lemma matchingCode_eq_imp {m : ℕ} {I₁ I₂ : Finset (Fin m × Fin 2)}
    (hI₁ : (matchingHypergraph m).IsWeakIndep I₁)
    (hI₂ : (matchingHypergraph m).IsWeakIndep I₂)
    (hEq : matchingCode I₁ = matchingCode I₂) : I₁ = I₂ := by
  have hi₁ := isWeakIndep_matchingHypergraph_iff.mp hI₁
  have hi₂ := isWeakIndep_matchingHypergraph_iff.mp hI₂
  ext ⟨i, b⟩
  have hfi : matchingCode I₁ i = matchingCode I₂ i := congrFun hEq i
  simp only [matchingCode] at hfi
  fin_cases b
  · by_cases h1 : (i, (0 : Fin 2)) ∈ I₁ <;> by_cases h2 : (i, (0 : Fin 2)) ∈ I₂
    · exact iff_of_true h1 h2
    · simp only [h1, h2, ↓reduceIte] at hfi; split_ifs at hfi <;> exact absurd hfi (by decide)
    · simp only [h1, h2, ↓reduceIte] at hfi; split_ifs at hfi <;> exact absurd hfi (by decide)
    · exact iff_of_false h1 h2
  · by_cases h1 : (i, (1 : Fin 2)) ∈ I₁ <;> by_cases h2 : (i, (1 : Fin 2)) ∈ I₂
    · exact iff_of_true h1 h2
    · have h01 : (i, (0 : Fin 2)) ∉ I₁ := fun h0 ↦ hi₁ i ⟨h0, h1⟩
      simp only [h01, h1, h2, ↓reduceIte] at hfi; split_ifs at hfi <;> exact absurd hfi (by decide)
    · have h02 : (i, (0 : Fin 2)) ∉ I₂ := fun h0 ↦ hi₂ i ⟨h0, h2⟩
      simp only [h02, h1, h2, ↓reduceIte] at hfi; split_ifs at hfi <;> exact absurd hfi (by decide)
    · exact iff_of_false h1 h2

/-- The `m`-edge perfect matching `matchingHypergraph m` has exactly `3 ^ m` weak independent
sets. -/
theorem card_isWeakIndep_matchingHypergraph (m : ℕ) :
    #{I : Finset (Fin m × Fin 2) | (matchingHypergraph m).IsWeakIndep I} = 3 ^ m := by
  have hbij : #{I : Finset (Fin m × Fin 2) | (matchingHypergraph m).IsWeakIndep I} =
      #(univ : Finset (Fin m → Fin 3)) := by
    refine card_bij (fun I _ ↦ matchingCode I) (fun _ _ ↦ mem_univ _)
      (fun _ h₁ _ h₂ hEq ↦ matchingCode_eq_imp (mem_filter.mp h₁).2 (mem_filter.mp h₂).2 hEq) ?_
    intro s _
    let I : Finset (Fin m × Fin 2) :=
      univ.filter fun p ↦ (p.2 = 0 ∧ s p.1 = 1) ∨ (p.2 = 1 ∧ s p.1 = 2)
    refine ⟨I, mem_filter.mpr ⟨mem_univ I, isWeakIndep_matchingHypergraph_iff.mpr ?_⟩, ?_⟩
    · intro i ⟨h0, h1⟩
      have hs0 : s i = 1 := by
        rcases (mem_filter.mp h0).2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (by simp)
      have hs1 : s i = 2 := by
        rcases (mem_filter.mp h1).2 with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (by simp)
        · exact h
      exact absurd (hs0.symm.trans hs1) (by decide)
    · funext i
      have h0 : (i, (0 : Fin 2)) ∈ I ↔ s i = 1 := by simp [I]
      have h1 : (i, (1 : Fin 2)) ∈ I ↔ s i = 2 := by simp [I]
      generalize hsi : s i = c
      fin_cases c <;> simp [matchingCode, h0, h1, hsi]
  rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma card_isWeakIndep_subset_matching_le {m k : ℕ} (hkm : k ≤ m)
    {A : Finset (Fin m × Fin 2)} (hA : #((matchingHypergraph m).induce A).edges ≤ k) :
    #{I : Finset (Fin m × Fin 2) | (matchingHypergraph m).IsWeakIndep I ∧ I ⊆ A} ≤
      3 ^ k * 2 ^ (m - k) := by
  let ch : Fin m → Finset (Fin 3) := fun i ↦
    univ.filter fun c : Fin 3 ↦
      c = 0 ∨ (c = 1 ∧ (i, (0 : Fin 2)) ∈ A) ∨ (c = 2 ∧ (i, (1 : Fin 2)) ∈ A)
  have hinj :
      #{I : Finset (Fin m × Fin 2) | (matchingHypergraph m).IsWeakIndep I ∧ I ⊆ A} ≤
        #(Fintype.piFinset ch) := by
    refine card_le_card_of_injOn matchingCode ?_
      (fun _ h₁ _ h₂ hEq ↦
        matchingCode_eq_imp (mem_filter.mp h₁).2.1 (mem_filter.mp h₂).2.1 hEq)
    intro I hI
    have hIA : I ⊆ A := (mem_filter.mp hI).2.2
    refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    by_cases h0 : (i, (0 : Fin 2)) ∈ I
    · simp [ch, matchingCode, h0, hIA h0]
    · by_cases h1 : (i, (1 : Fin 2)) ∈ I
      · simp [ch, matchingCode, h0, h1, hIA h1]
      · simp [ch, matchingCode, h0, h1]
  let full : Finset (Fin m) := univ.filter fun i ↦ (i, (0 : Fin 2)) ∈ A ∧ (i, (1 : Fin 2)) ∈ A
  have hfull_card : #full = #((matchingHypergraph m).induce A).edges := by
    refine card_bij (fun i _ ↦ ({(i, 0), (i, 1)} : Finset (Fin m × Fin 2))) ?_
      (fun _ _ _ _ hEq ↦ matchingEdge_injective m hEq) ?_
    · intro i hi
      rcases (mem_filter.mp hi).2 with ⟨h0, h1⟩
      exact mem_induce_edges_iff.mpr
        ⟨mem_edges_matchingHypergraph_iff.mpr ⟨i, rfl⟩,
          insert_subset h0 (singleton_subset_iff.mpr h1)⟩
    · intro e he
      rcases mem_induce_edges_iff.mp he with ⟨heH, heA⟩
      rcases mem_edges_matchingHypergraph_iff.mp heH with ⟨i, rfl⟩
      exact ⟨i, mem_filter.mpr ⟨mem_univ i,
        ⟨heA (mem_insert_self _ _), heA (mem_insert_of_mem (mem_singleton_self _))⟩⟩, rfl⟩
  have hch_full : ∀ i ∈ full, #(ch i) ≤ 3 := fun i _ ↦
    (card_le_univ (ch i)).trans_eq (Fintype.card_fin 3)
  have hch_not : ∀ i ∈ univ \ full, #(ch i) ≤ 2 := fun i hi ↦ by
    have hnot : ¬ ((i, (0 : Fin 2)) ∈ A ∧ (i, (1 : Fin 2)) ∈ A) := fun hboth ↦
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, hboth⟩)
    by_cases h0 : (i, (0 : Fin 2)) ∈ A
    · have h1 : (i, (1 : Fin 2)) ∉ A := fun h1 ↦ hnot ⟨h0, h1⟩
      have hsub : ch i ⊆ {0, 1} := fun c hc ↦ by
        rcases (mem_filter.mp hc).2 with rfl | ⟨rfl, _⟩ | ⟨rfl, hmem⟩
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
        · exact absurd hmem h1
      exact (card_le_card hsub).trans (by decide)
    · have hsub : ch i ⊆ {0, 2} := fun c hc ↦ by
        rcases (mem_filter.mp hc).2 with rfl | ⟨rfl, hmem⟩ | ⟨rfl, _⟩
        · exact mem_insert_self _ _
        · exact absurd hmem h0
        · exact mem_insert_of_mem (mem_singleton_self _)
      exact (card_le_card hsub).trans (by decide)
  have ht_le_k : #full ≤ k := hfull_card.symm ▸ hA
  have hsplit : ∏ i : Fin m, #(ch i) =
      (∏ i ∈ full, #(ch i)) * (∏ i ∈ univ \ full, #(ch i)) := by
    rw [← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ full)]
  have h1 : ∏ i ∈ full, #(ch i) ≤ 3 ^ #full :=
    (prod_le_prod hch_full).trans_eq (prod_const 3)
  have h2 : ∏ i ∈ univ \ full, #(ch i) ≤ 2 ^ (m - #full) := by
    calc ∏ i ∈ univ \ full, #(ch i) ≤ ∏ _i ∈ univ \ full, 2 := prod_le_prod hch_not
      _ = 2 ^ #(univ \ full) := prod_const 2
      _ = 2 ^ (m - #full) := by
          rw [card_sdiff_of_subset (subset_univ full), card_univ, Fintype.card_fin]
  have h3 : 3 ^ #full * 2 ^ (m - #full) ≤ 3 ^ k * 2 ^ (m - k) := by
    have hm_eq : m - #full = (m - k) + (k - #full) := by omega
    have hk_eq : k = #full + (k - #full) := by omega
    rw [hm_eq, pow_add]
    calc 3 ^ #full * (2 ^ (m - k) * 2 ^ (k - #full))
        = (3 ^ #full * 2 ^ (k - #full)) * 2 ^ (m - k) := by ring
      _ ≤ (3 ^ #full * 3 ^ (k - #full)) * 2 ^ (m - k) :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = 3 ^ k * 2 ^ (m - k) := by rw [← pow_add, ← hk_eq]
  exact hinj.trans ((Fintype.card_piFinset ch).le.trans (hsplit ▸ (Nat.mul_le_mul h1 h2).trans h3))

/-- **Container-family lower bound on the perfect matching**: if `𝒞` covers every strong
independent set of `matchingHypergraph m` and each container `A ∈ 𝒞` induces at most `k` matching
edges, then `3 ^ (m - k) ≤ #𝒞 * 2 ^ (m - k)`. -/
theorem card_container_family_matching_ge {m k : ℕ} {𝒞 : Finset (Finset (Fin m × Fin 2))}
    (hcov : ∀ I : Finset (Fin m × Fin 2), (matchingHypergraph m).IsWeakIndep I → ∃ A ∈ 𝒞, I ⊆ A)
    (hedge : ∀ A ∈ 𝒞, #((matchingHypergraph m).induce A).edges ≤ k) :
    3 ^ (m - k) ≤ #𝒞 * 2 ^ (m - k) := by
  by_cases hmk : m ≤ k
  · rw [Nat.sub_eq_zero_of_le hmk, pow_zero, pow_zero, mul_one]
    rcases hcov ∅ (isWeakIndep_empty _ (by omega)) with ⟨A, hA, _⟩
    exact card_pos.mpr ⟨A, hA⟩
  · push Not at hmk
    have hkm : k ≤ m := hmk.le
    have hcover : (univ.filter fun I : Finset (Fin m × Fin 2) ↦
          (matchingHypergraph m).IsWeakIndep I) ⊆
        𝒞.biUnion fun A ↦ univ.filter fun I ↦
          (matchingHypergraph m).IsWeakIndep I ∧ I ⊆ A := by
      intro I hI
      have hIs := (mem_filter.mp hI).2
      rcases hcov I hIs with ⟨A, hA, hIA⟩
      exact mem_biUnion.mpr ⟨A, hA, mem_filter.mpr ⟨mem_univ I, hIs, hIA⟩⟩
    have htotal : 3 ^ m ≤ #𝒞 * (3 ^ k * 2 ^ (m - k)) := by
      calc 3 ^ m
          = #{I : Finset (Fin m × Fin 2) | (matchingHypergraph m).IsWeakIndep I} :=
            (card_isWeakIndep_matchingHypergraph m).symm
        _ ≤ #(𝒞.biUnion fun A ↦ univ.filter fun I ↦
              (matchingHypergraph m).IsWeakIndep I ∧ I ⊆ A) := card_le_card hcover
        _ ≤ ∑ A ∈ 𝒞,
              #{I : Finset (Fin m × Fin 2) | (matchingHypergraph m).IsWeakIndep I ∧ I ⊆ A} :=
            card_biUnion_le
        _ ≤ ∑ _A ∈ 𝒞, 3 ^ k * 2 ^ (m - k) :=
            sum_le_sum fun A hA ↦ card_isWeakIndep_subset_matching_le hkm (hedge A hA)
        _ = #𝒞 * (3 ^ k * 2 ^ (m - k)) := by rw [sum_const, smul_eq_mul]
    have hpow3 : 3 ^ m = 3 ^ k * 3 ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [hpow3, mul_left_comm] at htotal
    exact Nat.le_of_mul_le_mul_left htotal (by positivity)

/-- **Explicit matching witness for necessity of the `ℓ = 2` co-degree condition**: for every
`2 ≤ K`, `ε < 1`, and `0 < C`, there exist `m ≥ 1` and `τ ∈ (0, 1]` such that `matchingHypergraph m`
satisfies the `ℓ = 1` degree bound `d({v}) * |V| ≤ K * |E|` for all `v`, yet admits no container
maps `f, g` at parameters `(C, τ, ε)`. -/
theorem matchingHypergraph_not_container_of_degree_only {K ε C : ℝ}
    (hK : 2 ≤ K) (hε : ε < 1) (hC : 0 < C) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      (∀ v : Fin m × Fin 2,
        ((matchingHypergraph m).codegree {v} : ℝ) * (Fintype.card (Fin m × Fin 2) : ℝ) ≤
          K * (#(matchingHypergraph m).edges : ℝ)) ∧
      ¬ ∃ (f g : Finset (Fin m × Fin 2) → Finset (Fin m × Fin 2)),
        ∀ I : Finset (Fin m × Fin 2), (matchingHypergraph m).IsWeakIndep I →
          f I ⊆ I ∧
          (#(f I) : ℝ) ≤ C * τ * (Fintype.card (Fin m × Fin 2) : ℝ) ∧
          I ⊆ g (f I) ∧
          (#((matchingHypergraph m).induce (g (f I))).edges : ℝ) ≤
            ε * (#(matchingHypergraph m).edges : ℝ) := by
  let τ : ℝ := min 1 (1 / (4 * C))
  have hτ0 : 0 < τ := lt_min zero_lt_one (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  refine ⟨1, le_rfl, τ, hτ0, hτ1, ?_, ?_⟩
  · intro v
    rw [codegree_singleton, degree_matchingHypergraph, card_edges_matchingHypergraph,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num; linarith
  · rintro ⟨f, g, hfg⟩
    have hf_empty : ∀ I : Finset (Fin 1 × Fin 2), (matchingHypergraph 1).IsWeakIndep I →
        f I = ∅ := fun I hI ↦ by
      have hcardR : (#(f I) : ℝ) ≤ C * τ * (Fintype.card (Fin 1 × Fin 2) : ℝ) := (hfg I hI).2.1
      have hlt1 : C * τ * (Fintype.card (Fin 1 × Fin 2) : ℝ) < 1 := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        have hmul : C * τ ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
        have hCne : C ≠ 0 := hC.ne'
        have hsimp : C * (1 / (4 * C)) = 1 / 4 := by field_simp
        rw [hsimp] at hmul; norm_num; linarith
      have hnat : #(f I) < 1 := by exact_mod_cast hcardR.trans_lt hlt1
      exact card_eq_zero.mp (by omega)
    have hcov : ∀ I : Finset (Fin 1 × Fin 2), (matchingHypergraph 1).IsWeakIndep I →
        ∃ A ∈ ({g ∅} : Finset (Finset (Fin 1 × Fin 2))), I ⊆ A := fun I hI ↦
      ⟨g ∅, mem_singleton_self _, hf_empty I hI ▸ (hfg I hI).2.2.1⟩
    have hedge : ∀ A ∈ ({g ∅} : Finset (Finset (Fin 1 × Fin 2))),
        #((matchingHypergraph 1).induce A).edges ≤ 0 := fun A hA ↦ by
      rw [mem_singleton.mp hA]
      have h0I : (matchingHypergraph 1).IsWeakIndep ∅ := isWeakIndep_empty _ (by omega)
      have hle := (hfg ∅ h0I).2.2.2
      rw [hf_empty ∅ h0I, card_edges_matchingHypergraph] at hle
      have hlt : (#((matchingHypergraph 1).induce (g ∅)).edges : ℝ) < 1 := by
        calc (#((matchingHypergraph 1).induce (g ∅)).edges : ℝ)
            ≤ ε * ((1 : ℕ) : ℝ) := hle
          _ = ε := by rw [Nat.cast_one, mul_one]
          _ < 1 := hε
      have hnat : #((matchingHypergraph 1).induce (g ∅)).edges < 1 := by exact_mod_cast hlt
      omega
    have hge := card_container_family_matching_ge hcov hedge
    rw [card_singleton] at hge; omega

/-- **Necessity of the higher co-degree condition (`ℓ = 2`)**: for every `2 ≤ K` and `ε < 1`, the
`2`-uniform container theorem fails if the `ℓ = 2` co-degree bound is dropped and only the `ℓ = 1`
degree bound `H.codegree {v} * |V| ≤ K * #H.edges` is retained. -/
theorem not_container_without_codegree_bound {K ε : ℝ} (hK : 2 ≤ K) (hε : ε < 1) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph 2 V) {τ : ℝ},
        0 < τ → τ ≤ 1 →
        (∀ T : Finset V, #T = 1 →
          (H.codegree T : ℝ) * (Fintype.card V : ℝ) ≤ K * (#H.edges : ℝ)) →
        ∃ (f g : Finset V → Finset V),
          ∀ I : Finset V, H.IsWeakIndep I →
            f I ⊆ I ∧
            (#(f I) : ℝ) ≤ C * τ * (Fintype.card V : ℝ) ∧
            I ⊆ g (f I) ∧
            (#(H.induce (g (f I))).edges : ℝ) ≤ ε * (#H.edges : ℝ) := by
  rintro ⟨C, hC, hcont⟩
  obtain ⟨m, _, τ, hτ0, hτ1, hdeg, hno⟩ :=
    matchingHypergraph_not_container_of_degree_only hK hε hC
  refine hno (hcont (matchingHypergraph m) hτ0 hτ1 ?_)
  intro T hT
  rcases card_eq_one.mp hT with ⟨v, rfl⟩
  exact hdeg v

/-- The **complete balanced bipartite graph** `K_{m, m}` as a `2`-uniform hypergraph on
`Fin m ⊕ Fin m`, realized as `completePartite (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))`. -/
def completeBipartite (m : ℕ) : UniformHypergraph 2 (Fin m ⊕ Fin m) :=
  completePartite (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2)))

/-- Definitional equality unfolding `completeBipartite m`. -/
lemma completeBipartite_def (m : ℕ) :
    completeBipartite m = completePartite (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))) :=
  by rfl

/-- An edge belongs to `completeBipartite m` iff it joins a left vertex `Sum.inl i` and a right
vertex `Sum.inr j`. -/
lemma mem_edges_completeBipartite_iff {m : ℕ} {e : Finset (Fin m ⊕ Fin m)} :
    e ∈ (completeBipartite m).edges ↔ ∃ i j : Fin m, e = {Sum.inl i, Sum.inr j} := by
  rw [completeBipartite_def, mem_edges_completePartite_iff]
  constructor
  · rintro ⟨hcard, himg⟩
    have h0 : (0 : Fin 2) ∈ e.image (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))) :=
      himg ▸ mem_univ 0
    have h1 : (1 : Fin 2) ∈ e.image (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))) :=
      himg ▸ mem_univ 1
    rcases mem_image.mp h0 with ⟨u, hu, hcu⟩
    rcases mem_image.mp h1 with ⟨v, hv, hcv⟩
    cases u with
    | inl i =>
      cases v with
      | inl _ => simp at hcv
      | inr j =>
        refine ⟨i, j, (eq_of_subset_of_card_le
          (insert_subset hu (singleton_subset_iff.mpr hv)) ?_).symm⟩
        rw [hcard, card_pair (by simp)]
    | inr _ => simp at hcu
  · rintro ⟨i, j, rfl⟩
    refine ⟨card_pair (by simp), ?_⟩
    ext c; fin_cases c <;> simp

/-- The complete balanced bipartite graph `completeBipartite m` has `m * m` edges. -/
@[simp, grind =] lemma card_edges_completeBipartite (m : ℕ) :
    #(completeBipartite m).edges = m * m := by
  have hbij : #(completeBipartite m).edges = #(univ : Finset (Fin m × Fin m)) := by
    symm
    refine card_bij (fun p _ ↦ ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin m ⊕ Fin m)))
      (fun p _ ↦ mem_edges_completeBipartite_iff.mpr ⟨p.1, p.2, rfl⟩) ?_ ?_
    · intro p₁ _ p₂ _ hEq
      have h1 : (Sum.inl p₁.1 : Fin m ⊕ Fin m) ∈ ({Sum.inl p₂.1, Sum.inr p₂.2} : Finset _) :=
        hEq ▸ mem_insert_self _ _
      have h2 : (Sum.inr p₁.2 : Fin m ⊕ Fin m) ∈ ({Sum.inl p₂.1, Sum.inr p₂.2} : Finset _) :=
        hEq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, Sum.inr.injEq,
        or_false, false_or] at h1 h2
      exact Prod.ext h1 h2
    · intro e he
      rcases mem_edges_completeBipartite_iff.mp he with ⟨i, j, rfl⟩
      exact ⟨(i, j), mem_univ _, rfl⟩
  rw [hbij, card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Every vertex in `completeBipartite m` has degree `m`. -/
@[simp] lemma degree_completeBipartite (m : ℕ) (v : Fin m ⊕ Fin m) :
    (completeBipartite m).degree v = m := by
  rw [degree_def, incEdges_def]
  cases v with
  | inl i =>
    have hbij : #{e ∈ (completeBipartite m).edges | Sum.inl i ∈ e} = #(univ : Finset (Fin m)) := by
      symm
      refine card_bij (fun j _ ↦ ({Sum.inl i, Sum.inr j} : Finset (Fin m ⊕ Fin m)))
        (fun j _ ↦ mem_filter.mpr
          ⟨mem_edges_completeBipartite_iff.mpr ⟨i, j, rfl⟩, mem_insert_self _ _⟩)
        (fun j₁ _ j₂ _ hEq ↦ by
          simpa using (hEq ▸ mem_insert_of_mem (mem_singleton_self _) :
            (Sum.inr j₁ : Fin m ⊕ Fin m) ∈ ({Sum.inl i, Sum.inr j₂} : Finset _))) ?_
      intro e he
      rcases mem_filter.mp he with ⟨heH, hv⟩
      rcases mem_edges_completeBipartite_iff.mp heH with ⟨i', j, rfl⟩
      have hi : i = i' := by simpa using hv
      exact ⟨j, mem_univ j, by rw [hi]⟩
    rw [hbij, card_univ, Fintype.card_fin]
  | inr j =>
    have hbij : #{e ∈ (completeBipartite m).edges | Sum.inr j ∈ e} = #(univ : Finset (Fin m)) := by
      symm
      refine card_bij (fun i _ ↦ ({Sum.inl i, Sum.inr j} : Finset (Fin m ⊕ Fin m)))
        (fun i _ ↦ mem_filter.mpr
          ⟨mem_edges_completeBipartite_iff.mpr ⟨i, j, rfl⟩,
            mem_insert_of_mem (mem_singleton_self _)⟩)
        (fun i₁ _ i₂ _ hEq ↦ by
          simpa using (hEq ▸ mem_insert_self _ _ :
            (Sum.inl i₁ : Fin m ⊕ Fin m) ∈ ({Sum.inl i₂, Sum.inr j} : Finset _))) ?_
      intro e he
      rcases mem_filter.mp he with ⟨heH, hv⟩
      rcases mem_edges_completeBipartite_iff.mp heH with ⟨i, j', rfl⟩
      have hj : j = j' := by simpa using hv
      exact ⟨i, mem_univ i, by rw [hj]⟩
    rw [hbij, card_univ, Fintype.card_fin]

/-- **Bipartite container-size sharpness (`K_{m, m}`)**: for every `2 ≤ m`, `completeBipartite m`
is `(2, 2 / m)`-codegree bounded with valid container parameter `0 < 2 / m ≤ 1`, yet any container
family `𝒞` covering all weak independent sets with strictly fewer than `#edges` hyperedges in
each container must have `2 ≤ #𝒞` and contain a container of size at least `m`. -/
theorem bipartite_container_size_sharpness {m : ℕ} (hm : 2 ≤ m) :
    0 < (2 : ℝ) / (m : ℝ) ∧
    (2 : ℝ) / (m : ℝ) ≤ 1 ∧
    (completeBipartite m).IsCodegreeBounded 2 ((2 : ℝ) / (m : ℝ)) ∧
    ∀ 𝒞 : Finset (Finset (Fin m ⊕ Fin m)),
      (∀ I : Finset (Fin m ⊕ Fin m), (completeBipartite m).IsWeakIndep I → ∃ A ∈ 𝒞, I ⊆ A) →
      (∀ A ∈ 𝒞, #((completeBipartite m).induce A).edges < #(completeBipartite m).edges) →
      2 ≤ #𝒞 ∧ ∃ A ∈ 𝒞, m ≤ #A := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine ⟨by positivity, (div_le_one hm_pos).mpr hm2, ?_, ?_⟩
  · intro ℓ h1 h2 T hT
    rw [card_edges_completeBipartite, Fintype.card_sum, Fintype.card_fin]
    have hℓ : ℓ = 1 ∨ ℓ = 2 := by omega
    rcases hℓ with rfl | rfl
    · rcases card_eq_one.mp hT with ⟨v, rfl⟩
      rw [codegree_singleton, degree_completeBipartite, Nat.sub_self, pow_zero, mul_one]
      push_cast; linarith
    · rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      have hc : ((completeBipartite m).codegree T : ℝ) ≤ 1 := by
        exact_mod_cast (completeBipartite m).codegree_le_one_of_card_eq hT
      have hcardV : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      have hprod : ((m * m : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) := by push_cast; rfl
      rw [hcardV, hprod]
      have hrhs : (2 : ℝ) * ((2 : ℝ) / (m : ℝ)) * ((m : ℝ) * (m : ℝ)) = 4 * (m : ℝ) := by
        field_simp; ring
      rw [hrhs]; nlinarith
  · intro 𝒞 hcov hedge
    let L : Finset (Fin m ⊕ Fin m) := univ.image Sum.inl
    let R : Finset (Fin m ⊕ Fin m) := univ.image Sum.inr
    have hL_indep : (completeBipartite m).IsWeakIndep L :=
        isWeakIndep_iff.mpr fun e he hsub ↦ by
      rcases mem_edges_completeBipartite_iff.mp he with ⟨i, j, rfl⟩
      rcases mem_image.mp (hsub (mem_insert_of_mem (mem_singleton_self _))) with ⟨_, _, hEq⟩
      exact Sum.inl_ne_inr hEq
    have hR_indep : (completeBipartite m).IsWeakIndep R :=
        isWeakIndep_iff.mpr fun e he hsub ↦ by
      rcases mem_edges_completeBipartite_iff.mp he with ⟨i, j, rfl⟩
      rcases mem_image.mp (hsub (mem_insert_self _ _)) with ⟨_, _, hEq⟩
      exact Sum.inr_ne_inl hEq
    rcases hcov L hL_indep with ⟨A_L, hA_L, hLA⟩
    rcases hcov R hR_indep with ⟨A_R, hA_R, hRA⟩
    have hne : A_L ≠ A_R := by
      intro hEq
      have huniv : A_L = univ := by
        ext x
        simp only [mem_univ, iff_true]
        cases x with
        | inl i => exact hLA (mem_image_of_mem Sum.inl (mem_univ i))
        | inr j => exact hEq ▸ hRA (mem_image_of_mem Sum.inr (mem_univ j))
      have hlt := hedge A_L hA_L
      rw [huniv, induce_univ] at hlt
      exact lt_irrefl _ hlt
    have h2le : 2 ≤ #𝒞 :=
      (card_pair hne).symm.le.trans <|
        card_le_card (insert_subset hA_L (singleton_subset_iff.mpr hA_R))
    have hLcard : #L = m := by
      rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
    exact ⟨h2le, A_L, hA_L, hLcard.symm.le.trans (card_le_card hLA)⟩

end Sharpness

end TauCeti.UniformHypergraph
