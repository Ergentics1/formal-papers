module

public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Combinatorics.HypergraphRegularity.Container
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hypergraph Containers: Co-Degree Functional, Iterated Trees, Enumeration, and Sparse Transference

Saxton–Thomason co-degree functional, balanced supersaturation, iterated container trees,
asymptotic `ℱ`-free hypergraph enumeration, and log-free sparse random transference over
`TauCeti.UniformHypergraph`, deriving all container corollaries solely from the existing
`TauCeti.UniformHypergraph.hypergraph_container` pillar (`Container.lean`) at `ε = 1 / 2`.

## Main declarations

- `TauCeti.UniformHypergraph.avgDegree`, `maxCodegree`, `vertexMaxCodegree`,
  `normalizedCodegreeSum`, `codegreeFunctional`, `*_mapEquiv`, `continuousOn_codegreeFunctional`,
  `strictAntiOn_codegreeFunctional`, `codegreeFunctional_le_of_maxCodegree_le`,
  `isCodegreeBounded_of_maxCodegree_le`
- `TauCeti.UniformHypergraph.powersetLe`, `containerTreeDepth`, `IsBalancedSupersaturated`,
  `IsDisjointIncrementTuple`, `card_shrunk_container_le`, `sum_powersetLe_pow_le_exp`,
  `sum_disjointIncrement_mul_le`, `sum_bernoulliWeight_disjoint_mgf`,
  `bernoulliWeight_containerCell_le`, `ofEdgeSubset`, `IsFree`, `freeHypergraphs`, `turanNumber`,
  `turanDensity`, `largeIsWeakIndepProb`
- `TauCeti.UniformHypergraph.exists_stepContainer`, `exists_iteratedContainerTree`,
  `card_isWeakIndep_le_of_isBalancedSupersaturated`,
  `tendsto_log_card_freeHypergraphs_of_supersaturation`, `largeIsWeakIndepProb_le`
- `TauCeti.UniformHypergraph.exists_nontrivial_{codegreeFunctional_witness,
  isBalancedSupersaturated_and_not,isDisjointIncrementTuple_and_not,isFree_and_not}`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Saxton–Thomason co-degree functional and (under standard Lean axioms) calculus -/

section AvgDegree

variable {r : ℕ} {U V : Type*}

/-- Average vertex degree `d(H) = r * #H.edges / |V|` (`0` when `|V| = 0`). -/
noncomputable def avgDegree [Fintype V] (H : UniformHypergraph r V) : ℝ :=
  ((r : ℝ) * (#H.edges : ℝ)) / (Fintype.card V : ℝ)

/-- Definitional equality unfolding `H.avgDegree`. -/
lemma avgDegree_def [Fintype V] (H : UniformHypergraph r V) :
    H.avgDegree = ((r : ℝ) * (#H.edges : ℝ)) / (Fintype.card V : ℝ) := by rfl

/-- The average vertex degree of a uniform hypergraph is nonnegative. -/
lemma avgDegree_nonneg [Fintype V] (H : UniformHypergraph r V) : 0 ≤ H.avgDegree := by
  rw [avgDegree_def]; positivity

/-- For a nonempty `r`-uniform hypergraph `H` (`1 ≤ r`), `|V| * d(H) = r * #H.edges`. -/
lemma mul_avgDegree_eq [Fintype V] {H : UniformHypergraph r V} (hr : 1 ≤ r)
    (hne : H.edges.Nonempty) :
    (Fintype.card V : ℝ) * H.avgDegree = (r : ℝ) * (#H.edges : ℝ) := by
  rcases hne with ⟨e, he⟩
  rcases card_pos.mp (by rw [H.edge_card e he]; omega : 0 < #e) with ⟨v, _⟩
  rw [avgDegree_def, mul_div_cancel₀ _ (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)).ne']

/-- Pushing forward along an equivalence preserves `avgDegree`. -/
@[simp] theorem avgDegree_mapEquiv [Fintype U] [Fintype V] (φ : U ≃ V)
    (H : UniformHypergraph r U) : (H.mapEquiv φ).avgDegree = H.avgDegree := by
  simp [avgDegree_def, Fintype.card_congr φ]

/-- Pushing forward along an equivalence `φ : U ≃ V` preserves subset codegrees. -/
theorem codegree_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V) (H : UniformHypergraph r U)
    (T : Finset U) : (H.mapEquiv φ).codegree (T.map φ.toEmbedding) = H.codegree T := by
  rw [codegree_def, codegree_def]
  refine card_bij (fun e _ ↦ e.map φ.symm.toEmbedding)
    (fun e he ↦ let ⟨heH, hTe⟩ := mem_filter.mp he
      mem_filter.mpr ⟨mem_mapEquiv_edges_iff.mp heH, fun u hu ↦
        mem_map.mpr ⟨φ u, hTe (mem_map.mpr ⟨u, hu, rfl⟩), φ.symm_apply_apply u⟩⟩)
    (fun _ _ _ _ hEq ↦ Finset.ext fun v ↦ by
      simpa only [mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
        using Finset.ext_iff.mp hEq (φ.symm v))
    (fun e he ↦ let ⟨heH, hTe⟩ := mem_filter.mp he
      ⟨e.map φ.toEmbedding, mem_filter.mpr ⟨map_mem_mapEquiv_edges_iff.mpr heH,
        map_subset_map.mpr hTe⟩, by ext u; simp⟩)

end AvgDegree

section CodegreeFunctional

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum `j`-codegree `Δ_j(H) = max { d_H(T) | T ⊆ V, #T = j }` (`0` when `j > |V|`). -/
def maxCodegree (H : UniformHypergraph r V) (j : ℕ) : ℕ :=
  ((univ : Finset V).powersetCard j).sup H.codegree

/-- Definitional equality unfolding `H.maxCodegree j`. -/
lemma maxCodegree_def (H : UniformHypergraph r V) (j : ℕ) :
    H.maxCodegree j = ((univ : Finset V).powersetCard j).sup H.codegree := by rfl

/-- The codegree of any `j`-element subset `T` is at most `H.maxCodegree j`. -/
lemma codegree_le_maxCodegree (H : UniformHypergraph r V) {j : ℕ} {T : Finset V} (hT : #T = j) :
    H.codegree T ≤ H.maxCodegree j :=
  le_sup (f := H.codegree) (mem_powersetCard.mpr ⟨subset_univ T, hT⟩)

/-- Maximum `j`-codegree at a vertex `v`: `d_H^{(j)}(v) = max { d_H(T) | #T = j, v ∈ T }`. -/
def vertexMaxCodegree (H : UniformHypergraph r V) (j : ℕ) (v : V) : ℕ :=
  (((univ : Finset V).powersetCard j).filter (v ∈ ·)).sup H.codegree

/-- Definitional equality unfolding `H.vertexMaxCodegree j v`. -/
lemma vertexMaxCodegree_def (H : UniformHypergraph r V) (j : ℕ) (v : V) :
    H.vertexMaxCodegree j v =
      (((univ : Finset V).powersetCard j).filter (v ∈ ·)).sup H.codegree := by rfl

/-- The maximum `j`-codegree at any vertex `v` is at most the global maximum `j`-codegree. -/
lemma vertexMaxCodegree_le_maxCodegree (H : UniformHypergraph r V) (j : ℕ) (v : V) :
    H.vertexMaxCodegree j v ≤ H.maxCodegree j := sup_mono (filter_subset _ _)

/-- Normalized `j`-codegree sum `δ_j(H) = (∑ v : V, d_H^{(j)}(v)) / (|V| * d(H))`. -/
noncomputable def normalizedCodegreeSum (H : UniformHypergraph r V) (j : ℕ) : ℝ :=
  (∑ v : V, (H.vertexMaxCodegree j v : ℝ)) / ((Fintype.card V : ℝ) * H.avgDegree)

/-- Definitional equality unfolding `H.normalizedCodegreeSum j`. -/
lemma normalizedCodegreeSum_def (H : UniformHypergraph r V) (j : ℕ) :
    H.normalizedCodegreeSum j =
      (∑ v : V, (H.vertexMaxCodegree j v : ℝ)) / ((Fintype.card V : ℝ) * H.avgDegree) := by
  rfl

/-- The normalized `j`-codegree sum is nonnegative. -/
lemma normalizedCodegreeSum_nonneg (H : UniformHypergraph r V) (j : ℕ) :
    0 ≤ H.normalizedCodegreeSum j :=
  H.normalizedCodegreeSum_def j ▸ div_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) H.avgDegree_nonneg)

/-- Every nonempty `r`-uniform hypergraph (`2 ≤ r`) has strictly positive `δ_2(H)`. -/
lemma normalizedCodegreeSum_two_pos {H : UniformHypergraph r V} (hr : 2 ≤ r)
    (hne : H.edges.Nonempty) : 0 < H.normalizedCodegreeSum 2 := by
  rcases hne with ⟨e₀, he₀⟩
  have hcard : #e₀ = r := H.edge_card e₀ he₀
  rcases card_pos.mp (by omega : 0 < #e₀) with ⟨v₀, hv₀⟩
  rcases card_pos.mp (by rw [card_erase_of_mem hv₀]; omega : 0 < #(e₀.erase v₀)) with
    ⟨u₀, hu₀⟩
  have hvmax : 1 ≤ H.vertexMaxCodegree 2 v₀ :=
    (by rw [codegree_def]; exact card_pos.mpr ⟨e₀, mem_filter.mpr ⟨he₀, insert_subset hv₀
        (singleton_subset_iff.mpr (mem_of_mem_erase hu₀))⟩⟩ :
      1 ≤ H.codegree {v₀, u₀}).trans <| le_sup (f := H.codegree) <| mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair (ne_of_mem_erase hu₀).symm⟩,
          mem_insert_self _ _⟩
  have hsum : (0 : ℝ) < ∑ v : V, (H.vertexMaxCodegree 2 v : ℝ) :=
    (Nat.cast_pos.mpr (by omega : 0 < H.vertexMaxCodegree 2 v₀)).trans_le <|
      single_le_sum (f := fun v : V ↦ (H.vertexMaxCodegree 2 v : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ v₀)
  rw [normalizedCodegreeSum_def, mul_avgDegree_eq (by omega) ⟨e₀, he₀⟩]
  have : 0 < #H.edges := card_pos.mpr ⟨e₀, he₀⟩; positivity

/-- The **Saxton–Thomason co-degree functional**
`δ(H, τ) = 2 ^ (-(r.choose 2 - 1)) * ∑ j ∈ Icc 2 r, δ_j(H) / τ ^ (j - 1)`. -/
noncomputable def codegreeFunctional (H : UniformHypergraph r V) (τ : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ (r.choose 2 - 1)) * ∑ j ∈ Icc 2 r, H.normalizedCodegreeSum j / τ ^ (j - 1)

/-- Definitional equality unfolding `H.codegreeFunctional τ`. -/
lemma codegreeFunctional_def (H : UniformHypergraph r V) (τ : ℝ) :
    H.codegreeFunctional τ = (1 / (2 : ℝ) ^ (r.choose 2 - 1)) *
      ∑ j ∈ Icc 2 r, H.normalizedCodegreeSum j / τ ^ (j - 1) := by rfl

/-- The Saxton–Thomason co-degree functional is continuous on `(0, ∞)`. -/
theorem continuousOn_codegreeFunctional (H : UniformHypergraph r V) :
    ContinuousOn H.codegreeFunctional (Set.Ioi 0) := by
  rw [show H.codegreeFunctional = fun τ : ℝ ↦ (1 / (2 : ℝ) ^ (r.choose 2 - 1)) *
      ∑ j ∈ Icc 2 r, H.normalizedCodegreeSum j / τ ^ (j - 1) from
    funext H.codegreeFunctional_def]
  exact continuousOn_const.mul <| continuousOn_finsetSum _ fun j _ ↦
    continuousOn_const.div (continuousOn_id.pow (j - 1)) fun _ hx ↦
      pow_ne_zero _ (Set.mem_Ioi.mp hx).ne'

/-- For every nonempty `r`-uniform hypergraph `H` (`2 ≤ r`), `δ(H, ·)` is strictly decreasing on
`(0, ∞)`. -/
theorem strictAntiOn_codegreeFunctional {H : UniformHypergraph r V} (hr : 2 ≤ r)
    (hne : H.edges.Nonempty) : StrictAntiOn H.codegreeFunctional (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hx0 : 0 < x := hx
  rw [codegreeFunctional_def, codegreeFunctional_def]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hmem2 : 2 ∈ Icc 2 r := mem_Icc.mpr ⟨le_rfl, hr⟩
  rw [← add_sum_erase _ _ hmem2, ← add_sum_erase _ _ hmem2]
  have h2_lt : H.normalizedCodegreeSum 2 / y ^ (2 - 1) <
      H.normalizedCodegreeSum 2 / x ^ (2 - 1) := by
    simpa using div_lt_div_of_pos_left (normalizedCodegreeSum_two_pos hr hne) hx0 hxy
  linarith [sum_le_sum (s := (Icc 2 r).erase 2) fun j _ ↦
    div_le_div_of_nonneg_left (H.normalizedCodegreeSum_nonneg j) (pow_pos hx0 _)
      (pow_le_pow_left₀ hx0.le hxy.le (j - 1))]

/-- **Pointwise-to-averaged co-degree domination**: if a nonempty `r`-uniform hypergraph `H`
(`2 ≤ r`) satisfies `Δ_j(H) ≤ c * τ ^ (j - 1) * d(H)` for all `2 ≤ j ≤ r` (`0 < τ`), then
`δ(H, τ) ≤ ((r - 1) / 2 ^ (r.choose 2 - 1)) * c`. -/
theorem codegreeFunctional_le_of_maxCodegree_le {H : UniformHypergraph r V} (hr : 2 ≤ r)
    (hne : H.edges.Nonempty) {c τ : ℝ} (hτ : 0 < τ)
    (hc : ∀ j ∈ Icc 2 r, (H.maxCodegree j : ℝ) ≤ c * τ ^ (j - 1) * H.avgDegree) :
    H.codegreeFunctional τ ≤ ((r : ℝ) - 1) / (2 : ℝ) ^ (r.choose 2 - 1) * c := by
  rcases hne with ⟨e₀, he₀⟩
  rcases card_pos.mp (by rw [H.edge_card e₀ he₀]; omega : 0 < #e₀) with ⟨v₀, _⟩
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hEpos : 0 < #H.edges := card_pos.mpr ⟨e₀, he₀⟩
  have havg_pos : 0 < H.avgDegree := by rw [avgDegree_def]; positivity
  have hsum :
      ∑ j ∈ Icc 2 r, H.normalizedCodegreeSum j / τ ^ (j - 1) ≤ ((r : ℝ) - 1) * c := by
    refine (sum_le_sum (g := fun _ ↦ c) fun j hj ↦ ?_).trans_eq ?_
    · rw [div_le_iff₀ (pow_pos hτ _), normalizedCodegreeSum_def, div_le_iff₀ (by positivity)]
      exact ((sum_le_sum fun v _ ↦ Nat.cast_le.mpr (H.vertexMaxCodegree_le_maxCodegree j v))
        |>.trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])).trans <|
          (mul_le_mul_of_nonneg_left (hc j hj) (by positivity)).trans_eq (by ring)
    · simp only [sum_const, nsmul_eq_mul, Nat.card_Icc]
      rw [show r + 1 - 2 = r - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  rw [codegreeFunctional_def]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

/-- **Bridge from maximum co-degree bounds to `IsCodegreeBounded`**: if `H` satisfies
`Δ_j(H) ≤ K * τ ^ (j - 1) * d(H)` for all `1 ≤ j ≤ r` (`0 ≤ K`, `0 ≤ τ`), then `H` is
`(K * r, τ)`-codegree bounded. -/
theorem isCodegreeBounded_of_maxCodegree_le {H : UniformHypergraph r V} {K τ : ℝ} (hK : 0 ≤ K)
    (hτ : 0 ≤ τ)
    (hmax : ∀ j ∈ Icc 1 r, (H.maxCodegree j : ℝ) ≤ K * τ ^ (j - 1) * H.avgDegree) :
    H.IsCodegreeBounded (K * (r : ℝ)) τ := by
  rw [isCodegreeBounded_iff]; intro ℓ h1 h2 T hT
  by_cases hV0 : Fintype.card V = 0
  · rw [hV0, Nat.cast_zero, mul_zero]; positivity
  · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
    have hmul : H.avgDegree * (Fintype.card V : ℝ) = (r : ℝ) * (#H.edges : ℝ) := by
      rw [avgDegree_def, div_mul_cancel₀ _ hVpos.ne']
    exact ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (H.codegree_le_maxCodegree hT))
      hVpos.le).trans (mul_le_mul_of_nonneg_right (hmax ℓ (mem_Icc.mpr ⟨h1, h2⟩))
        hVpos.le)).trans_eq (by rw [mul_assoc, hmul]; ring)

end CodegreeFunctional

section MapEquivInvariance

variable {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- Pushing forward along an equivalence preserves `maxCodegree`. -/
@[simp] theorem maxCodegree_mapEquiv (φ : U ≃ V) (H : UniformHypergraph r U) (j : ℕ) :
    (H.mapEquiv φ).maxCodegree j = H.maxCodegree j := by
  have himg : (univ : Finset V).powersetCard j =
      ((univ : Finset U).powersetCard j).image (Finset.map φ.toEmbedding) := by
    ext S; simp only [mem_powersetCard, subset_univ, true_and, mem_image]
    exact ⟨fun hS ↦ ⟨S.map φ.symm.toEmbedding, by simp [hS], by ext v; simp⟩,
      fun ⟨_, hT, hEq⟩ ↦ hEq ▸ by simpa using hT⟩
  rw [maxCodegree_def, maxCodegree_def, himg, sup_image]
  exact sup_congr rfl fun T _ ↦ codegree_mapEquiv φ H T

/-- Pushing forward along an equivalence preserves `vertexMaxCodegree`. -/
theorem vertexMaxCodegree_mapEquiv (φ : U ≃ V) (H : UniformHypergraph r U) (j : ℕ) (v : U) :
    (H.mapEquiv φ).vertexMaxCodegree j (φ v) = H.vertexMaxCodegree j v := by
  rw [vertexMaxCodegree_def, vertexMaxCodegree_def]
  have hfilt : ((univ : Finset V).powersetCard j).filter (φ v ∈ ·) =
      (((univ : Finset U).powersetCard j).filter (v ∈ ·)).image (Finset.map φ.toEmbedding) := by
    ext S; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    exact ⟨fun ⟨hS, hvS⟩ ↦ ⟨S.map φ.symm.toEmbedding, ⟨by simp [hS],
        mem_map.mpr ⟨φ v, hvS, φ.symm_apply_apply v⟩⟩, by ext x; simp⟩,
      fun ⟨_, ⟨hT, hvT⟩, hEq⟩ ↦
        hEq ▸ ⟨by simpa using hT, mem_map.mpr ⟨v, hvT, rfl⟩⟩⟩
  rw [hfilt, sup_image]; exact sup_congr rfl fun T _ ↦ codegree_mapEquiv φ H T

/-- Pushing forward along an equivalence preserves `normalizedCodegreeSum`. -/
@[simp] theorem normalizedCodegreeSum_mapEquiv (φ : U ≃ V) (H : UniformHypergraph r U)
    (j : ℕ) : (H.mapEquiv φ).normalizedCodegreeSum j = H.normalizedCodegreeSum j := by
  rw [normalizedCodegreeSum_def, normalizedCodegreeSum_def, avgDegree_mapEquiv,
    Fintype.card_congr φ]
  exact congrArg (· / _) (Fintype.sum_equiv φ (fun u ↦ (H.vertexMaxCodegree j u : ℝ))
    (fun v ↦ ((H.mapEquiv φ).vertexMaxCodegree j v : ℝ))
    fun u ↦ by exact_mod_cast (vertexMaxCodegree_mapEquiv φ H j u).symm).symm

/-- Pushing forward along an equivalence preserves `codegreeFunctional`. -/
@[simp] theorem codegreeFunctional_mapEquiv (φ : U ≃ V) (H : UniformHypergraph r U) (τ : ℝ) :
    (H.mapEquiv φ).codegreeFunctional τ = H.codegreeFunctional τ := by
  simp [codegreeFunctional_def]

end MapEquivInvariance

/-! ### Balanced supersaturation, disjoint increments, and shrinkage -/

section SupersaturationAndShrinkage

/-- The family `{s ⊆ V | #s ≤ k}` of subsets of `V` of cardinality at most `k`. -/
def powersetLe {α : Type*} (V : Finset α) (k : ℕ) : Finset (Finset α) :=
  V.powerset.filter fun s ↦ #s ≤ k

/-- Definitional equality unfolding `powersetLe V k`. -/
lemma powersetLe_def {α : Type*} (V : Finset α) (k : ℕ) :
    powersetLe V k = V.powerset.filter fun s ↦ #s ≤ k := by rfl

/-- Membership characterization for `powersetLe V k`: `s ⊆ V` and `#s ≤ k`. -/
@[simp, grind =] lemma mem_powersetLe {α : Type*} {V s : Finset α} {k : ℕ} :
    s ∈ powersetLe V k ↔ s ⊆ V ∧ #s ≤ k := by
  rw [powersetLe_def, mem_filter, mem_powerset]

/-- Iterated container tree depth `L = ⌈2 * K * r * log(1 / α₀)⌉₊`. -/
noncomputable def containerTreeDepth (r : ℕ) (K α₀ : ℝ) : ℕ :=
  ⌈2 * K * (r : ℝ) * Real.log (1 / α₀)⌉₊

/-- Definitional equality unfolding `containerTreeDepth r K α₀`. -/
lemma containerTreeDepth_def (r : ℕ) (K α₀ : ℝ) :
    containerTreeDepth r K α₀ = ⌈2 * K * (r : ℝ) * Real.log (1 / α₀)⌉₊ := by rfl

/-- For `2 ≤ r`, `0 < α₀ < 1`, and `1 ≤ K`, the iterated container tree depth is at least `1`. -/
lemma one_le_containerTreeDepth {r : ℕ} {α₀ K : ℝ} (hr : 2 ≤ r) (hα0 : 0 < α₀)
    (hα1 : α₀ < 1) (hK : 1 ≤ K) : 1 ≤ containerTreeDepth r K α₀ :=
  Nat.ceil_pos.mpr <|
    mul_pos (mul_pos (by linarith [show (2 : ℝ) ≤ r from mod_cast hr]) (by positivity))
      (Real.log_pos ((lt_div_iff₀ hα0).mpr (by linarith)))

/-- Iterating the container shrinkage factor `1 - 1 / (2 * K * r)` for `containerTreeDepth r K α₀`
steps brings the relative vertex size strictly below `α₀`. -/
lemma shrink_factor_pow_ceil_lt {r : ℕ} {α₀ K : ℝ} (hr : 2 ≤ r) (hα0 : 0 < α₀)
    (hα1 : α₀ < 1) (hK : 1 ≤ K) :
    (1 - 1 / (2 * K * (r : ℝ))) ^ containerTreeDepth r K α₀ < α₀ := by
  let D : ℝ := 2 * K * (r : ℝ); let L : ℕ := containerTreeDepth r K α₀
  have hrR : (2 : ℝ) ≤ (r : ℝ) := mod_cast hr
  have hD : 0 < D := by positivity
  have hlog : Real.log (1 / α₀) ≤ (L : ℝ) / D :=
    (le_div_iff₀ hD).mpr <| (mul_comm _ D).le.trans (Nat.le_ceil (D * Real.log (1 / α₀)))
  rw [one_div, Real.log_inv] at hlog
  have hpow_exp : (1 - 1 / D) ^ L < Real.exp (-(L : ℝ) / D) :=
    (pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (one_div_ne_zero
      hD.ne'))]) (sub_nonneg.mpr ((div_le_one hD).mpr (by nlinarith)))
      (Nat.ne_of_gt (one_le_containerTreeDepth hr hα0 hα1 hK))).trans_eq
        ((Real.exp_nat_mul (-(1 / D)) L).symm.trans (by ring_nf))
  exact hpow_exp.trans_le
    ((Real.exp_le_exp.mpr (by linarith [neg_div D (L : ℝ)])).trans_eq (Real.exp_log hα0))

/-- A finite `r`-uniform hypergraph `H` on `V` is **`(α₀, K, τ)`-balanced supersaturated** if
every `U : Finset V` with `#U > α₀ * |V|` supports a nonempty subhypergraph
`H_U : UniformHypergraph r U` (`H_U.IsHom H Subtype.val`) obeying
`Δ_j(H_U) ≤ K * τ ^ (j - 1) * d(H_U)` for all `1 ≤ j ≤ r`. -/
def IsBalancedSupersaturated {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (α₀ K τ : ℝ) : Prop :=
  ∀ U : Finset V, α₀ * (Fintype.card V : ℝ) < (#U : ℝ) →
    ∃ H_U : UniformHypergraph r U, H_U.IsHom H Subtype.val ∧ H_U.edges.Nonempty ∧
      ∀ j ∈ Icc 1 r, (H_U.maxCodegree j : ℝ) ≤ K * τ ^ (j - 1) * H_U.avgDegree

/-- Equivalence characterization of `H.IsBalancedSupersaturated α₀ K τ`. -/
@[simp, grind =] lemma isBalancedSupersaturated_iff {r : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} {α₀ K τ : ℝ} :
    H.IsBalancedSupersaturated α₀ K τ ↔
      ∀ U : Finset V, α₀ * (Fintype.card V : ℝ) < (#U : ℝ) →
        ∃ H_U : UniformHypergraph r U, H_U.IsHom H Subtype.val ∧ H_U.edges.Nonempty ∧
          ∀ j ∈ Icc 1 r, (H_U.maxCodegree j : ℝ) ≤ K * τ ^ (j - 1) * H_U.avgDegree :=
  Iff.rfl

/-- An `L`-tuple `R : Fin L → Finset V` of pairwise disjoint finite subsets of `V`, each of
cardinality at most `rStar`. -/
def IsDisjointIncrementTuple {V : Type*} (L rStar : ℕ) (R : Fin L → Finset V) : Prop :=
  Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧ ∀ i : Fin L, #(R i) ≤ rStar

/-- Equivalence characterization of `IsDisjointIncrementTuple L rStar R`. -/
@[simp, grind =] lemma isDisjointIncrementTuple_iff {V : Type*} {L rStar : ℕ}
    {R : Fin L → Finset V} :
    IsDisjointIncrementTuple L rStar R ↔
      Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧ ∀ i : Fin L, #(R i) ≤ rStar := Iff.rfl

/-- **Container vertex-shrinkage lemma**: if a nonempty `r`-uniform hypergraph `H` (`1 ≤ r`) on
`V` satisfies `Δ_1(H) ≤ K * d(H)` (`0 < K`) and `C' : Finset V` induces at most half the
hyperedges of `H`, then `#C' ≤ (1 - 1 / (2 * K * r)) * |V|`. -/
theorem card_shrunk_container_le {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {C' : Finset V} {K : ℝ} (hr : 1 ≤ r) (hK : 0 < K)
    (hne : H.edges.Nonempty) (hdeg1 : (H.maxCodegree 1 : ℝ) ≤ K * H.avgDegree)
    (hind : (#(H.induce C').edges : ℝ) ≤ (1 / 2) * (#H.edges : ℝ)) :
    (#C' : ℝ) ≤ (1 - 1 / (2 * K * (r : ℝ))) * (Fintype.card V : ℝ) := by
  have hR : (#(H.edges \ (H.induce C').edges) : ℝ) + (#(H.induce C').edges : ℝ) =
      (#H.edges : ℝ) :=
    mod_cast card_sdiff_add_card_eq_card fun _ he ↦ (mem_induce_edges_iff.mp he).1
  have hsum_nat : #(H.edges \ (H.induce C').edges) ≤
      #((univ : Finset V) \ C') * H.maxCodegree 1 :=
    (card_le_card fun e he ↦ by
      rcases mem_sdiff.mp he with ⟨heH, henot⟩
      rcases not_subset.mp fun hsubC ↦ henot (mem_induce_edges_iff.mpr ⟨heH, hsubC⟩) with
        ⟨v, hve, hvC⟩
      exact mem_biUnion.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ v, hvC⟩,
        mem_filter.mpr ⟨heH, singleton_subset_iff.mpr hve⟩⟩).trans <| card_biUnion_le.trans <|
      (sum_le_sum fun v _ ↦
        (H.codegree_def {v}).symm ▸ H.codegree_le_maxCodegree (card_singleton v)).trans_eq
        (by simp)
  rcases hne with ⟨e₀, he₀⟩
  rcases card_pos.mp (by rw [H.edge_card e₀ he₀]; omega : 0 < #e₀) with ⟨v₀, _⟩
  have hV : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₀⟩)
  have hE : (0 : ℝ) < (#H.edges : ℝ) := mod_cast card_pos.mpr ⟨e₀, he₀⟩
  have hrp : (0 : ℝ) < (r : ℝ) := mod_cast (by omega : 0 < r)
  have hsr : (1 / 2) * (#H.edges : ℝ) ≤ (#((univ : Finset V) \ C') : ℝ) *
      (K * ((r : ℝ) * (#H.edges : ℝ) / (Fintype.card V : ℝ))) :=
    (by linarith : (1 / 2) * (#H.edges : ℝ) ≤ (#(H.edges \ (H.induce C').edges) : ℝ)).trans <|
      (mod_cast hsum_nat : _ ≤ (#((univ : Finset V) \ C') : ℝ) * (H.maxCodegree 1 : ℝ)).trans
        (H.avgDegree_def ▸ mul_le_mul_of_nonneg_left hdeg1 (Nat.cast_nonneg _))
  have hdiv : K * ((r : ℝ) * (#H.edges : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
      K * (r : ℝ) * (#H.edges : ℝ) := by field_simp [hV.ne']
  have hsdiff : (Fintype.card V : ℝ) / (2 * K * (r : ℝ)) ≤
      (#((univ : Finset V) \ C') : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr <| by
      linarith [le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_right hsr hV.le] :
        (Fintype.card V : ℝ) * (#H.edges : ℝ) ≤
          2 * K * (r : ℝ) * (#((univ : Finset V) \ C') : ℝ) * (#H.edges : ℝ)) hE]
  have hcomp : (#((univ : Finset V) \ C') : ℝ) + (#C' : ℝ) = (Fintype.card V : ℝ) := by
    simpa [card_univ] using (mod_cast card_sdiff_add_card_eq_card (subset_univ C') :
      (#((univ : Finset V) \ C') : ℝ) + (#C' : ℝ) = (#(univ : Finset V) : ℝ))
  linarith [show (1 - 1 / (2 * K * (r : ℝ))) * (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (2 * K * (r : ℝ)) by ring]

end SupersaturationAndShrinkage

/-! ### Exponential subset sums and Bernoulli MGF / Chernoff bounds -/

section ExponentialAndBernoulli

/-- Exponential upper bound on weighted small-subset sums over `powersetLe V rStar`. -/
theorem sum_powersetLe_pow_le_exp {α : Type*} (V : Finset α) {rStar : ℕ} {u θ : ℝ}
    (hθ0 : 0 < θ) (hθu : θ ≤ u) (hr : (rStar : ℝ) ≤ θ * (#V : ℝ)) :
    ∑ S ∈ powersetLe V rStar, u ^ #S ≤
      Real.exp (θ * Real.log (Real.exp 1 * u / θ) * (#V : ℝ)) := by
  have hu0 : 0 < u := hθ0.trans_le hθu
  have hdiv1 : 1 ≤ u / θ := (one_le_div hθ0).mpr hθu
  have hsum1 : ∑ S ∈ powersetLe V rStar, u ^ #S ≤ (u / θ) ^ rStar * (1 + θ) ^ #V :=
    (sum_le_sum fun S hS ↦ by
      rw [show u ^ #S = (u / θ) ^ #S * θ ^ #S by rw [← mul_pow, div_mul_cancel₀ _ hθ0.ne']]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hdiv1 (mem_powersetLe.mp hS).2)
        (pow_nonneg hθ0.le _)).trans <|
      (sum_le_sum_of_subset_of_nonneg (f := fun S ↦ (u / θ) ^ rStar * θ ^ #S)
        (fun _ hS ↦ mem_powerset.mpr (mem_powersetLe.mp hS).1)
        fun _ _ _ ↦ by positivity).trans_eq
        (by rw [← mul_sum, show ∑ S ∈ V.powerset, θ ^ #S = (1 + θ) ^ #V by
          simpa [add_comm] using Finset.sum_pow_mul_eq_add_pow θ (1 : ℝ) V])
  have h1 : (u / θ) ^ rStar ≤ Real.exp (θ * (#V : ℝ) * Real.log (u / θ)) := by
    rw [show (u / θ) ^ rStar = Real.exp ((rStar : ℝ) * Real.log (u / θ)) by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)], Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hr (Real.log_nonneg hdiv1)
  have h2 : (1 + θ) ^ #V ≤ Real.exp (θ * (#V : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp θ]) _).trans_eq
      ((Real.exp_nat_mul θ #V).symm.trans (congrArg Real.exp (mul_comm _ _)))
  refine hsum1.trans ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans (le_of_eq ?_))
  rw [← Real.exp_add, mul_div_assoc, Real.log_mul (Real.exp_ne_zero 1) (by positivity),
    Real.log_exp]; exact congrArg Real.exp (by ring)

private lemma mul_mul_log_div_le_of_sq_le {A x L B : ℝ} (hA : 0 < A) (hx : 0 < x) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hsq : 4 * L ^ 2 * (A * x) ≤ B ^ 2) : L * (x * Real.log (A / x)) ≤ B := by
  have hlog : Real.log (A / x) ≤ 2 * Real.sqrt (A / x) := by
    have h2 : Real.log (A / x) = 2 * Real.log (Real.sqrt (A / x)) := by
      conv_lhs => rw [(Real.sq_sqrt (div_pos hA hx).le).symm]
      rw [Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hA hx))]
  have hxlog : x * Real.log (A / x) ≤ 2 * Real.sqrt (A * x) :=
    (mul_le_mul_of_nonneg_left hlog hx.le).trans_eq <| by
      rw [show x * (2 * Real.sqrt (A / x)) = 2 * Real.sqrt (x ^ 2 * (A / x)) by
        rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le, mul_left_comm]]
      exact congrArg (2 * Real.sqrt ·) (by field_simp [hx.ne'])
  have hsqrt : 2 * L * Real.sqrt (A * x) ≤ B := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * L), ← Real.sqrt_mul (sq_nonneg _),
      ← Real.sqrt_sq hB]; exact Real.sqrt_le_sqrt (by linarith)
  linarith [mul_le_mul_of_nonneg_left hxlog hL]

/-- Exponential upper bound on double sums indexed by disjoint increment tuples `R ∈ D` and
secondary fingerprint tuples `μ ∈ Mf R`. -/
theorem sum_disjointIncrement_mul_le {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    {sτ u B : ℝ} {D : Finset (Fin L → Finset V)}
    (hD : ∀ R ∈ D, IsDisjointIncrementTuple L ⌊sτ * (Fintype.card V : ℝ)⌋₊ R)
    (hsτ : 0 < sτ) (hu : 0 ≤ u) (hθu : sτ ≤ (2 : ℝ) ^ L * u) (hB : 0 ≤ B)
    {Mf : (Fin L → Finset V) → Finset (Fin L → Finset V)}
    (hMR : ∀ R, IsDisjointIncrementTuple L ⌊sτ * (Fintype.card V : ℝ)⌋₊ R →
      #(Mf R) ≤ 2 ^ (L * ∑ i, #(R i)))
    {f : (Fin L → Finset V) → (Fin L → Finset V) → ℝ}
    (hf : ∀ R, IsDisjointIncrementTuple L ⌊sτ * (Fintype.card V : ℝ)⌋₊ R →
      ∀ μ ∈ Mf R, f R μ ≤ u ^ #(univ.biUnion R) * B) :
    ∑ R ∈ D, ∑ μ ∈ Mf R, f R μ ≤
      Real.exp ((L : ℝ) * sτ * Real.log (Real.exp 1 * ((2 : ℝ) ^ L * u) / sτ) *
        (Fintype.card V : ℝ)) * B := by
  let rStar := ⌊sτ * (Fintype.card V : ℝ)⌋₊
  have hpi : (∑ S ∈ powersetLe (univ : Finset V) rStar, ((2 : ℝ) ^ L * u) ^ #S) ^ L =
      ∑ R ∈ Fintype.piFinset (fun _ : Fin L ↦ powersetLe (univ : Finset V) rStar),
        ∏ i : Fin L, ((2 : ℝ) ^ L * u) ^ #(R i) := by
    simpa using Finset.prod_univ_sum (t := fun _ : Fin L ↦ powersetLe (univ : Finset V) rStar)
      (f := fun _ S ↦ ((2 : ℝ) ^ L * u) ^ #S)
  have hexp1 := sum_powersetLe_pow_le_exp (univ : Finset V) hsτ hθu
    (by rw [card_univ]; exact Nat.floor_le (by positivity))
  rw [card_univ] at hexp1
  refine ((sum_le_sum fun R hR ↦ ?_).trans ((sum_le_sum_of_subset_of_nonneg
    (fun R hR ↦ Fintype.mem_piFinset.mpr fun i ↦
      mem_powersetLe.mpr ⟨subset_univ _, (hD R hR).2 i⟩)
    fun _ _ _ ↦ by positivity).trans_eq
      ((sum_mul _ _ _).symm.trans (congrArg (· * B) hpi.symm)))).trans
    (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity)
      hexp1 L).trans_eq ((Real.exp_nat_mul _ L).symm.trans (congrArg Real.exp (by ring)))) hB)
  have hRD := hD R hR
  refine (sum_le_sum fun μ hμ ↦ hf R hRD μ hμ).trans ?_
  have hM' : (#(Mf R) : ℝ) ≤ ((2 : ℝ) ^ L) ^ ∑ i, #(R i) :=
    pow_mul (2 : ℝ) L _ ▸ mod_cast hMR R hRD
  rw [sum_const, nsmul_eq_mul, card_biUnion fun _ _ _ _ hij ↦ hRD.1 hij, ← mul_assoc,
    Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hM' (pow_nonneg hu _)).trans_eq (mul_pow _ _ _).symm) hB

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' t) t)
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv]; exact hnn t (interior_subset ht))
    (Set.mem_Ici.mpr le_rfl) hx hx
  linarith

private lemma sq_div_add_two_le_one_add_mul_log_sub {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (x + 2) ≤ (1 + x) * Real.log (1 + x) - x := by
  have hlog (t : ℝ) (ht : 0 ≤ t) : 2 * t / (t + 2) ≤ Real.log (1 + t) := by
    have h := nonneg_of_hasDerivAt_nonneg (f := fun s ↦ Real.log (1 + s) - 2 * s / (s + 2))
      (f' := fun s ↦ s ^ 2 / ((1 + s) * (s + 2) ^ 2)) (by simp) (fun s hs ↦ by
        have hs0 : 0 ≤ s := hs
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + s)) s := by
          simpa using ((hasDerivAt_id' s).const_add 1).log (by linarith)
        have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u / (u + 2)) (4 / (s + 2) ^ 2) s :=
          (((hasDerivAt_id' s).const_mul 2).div ((hasDerivAt_id' s).add_const 2)
            (by linarith)).congr_deriv (by field_simp [show s + 2 ≠ 0 by linarith]; ring)
        exact (h1.sub h2).congr_deriv
          (by field_simp [show 1 + s ≠ 0 by linarith, show s + 2 ≠ 0 by linarith]; ring))
      (fun s hs ↦ by positivity) ht
    linarith
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ (1 + t) * Real.log (1 + t) - t - t ^ 2 / (t + 2))
    (f' := fun t ↦ Real.log (1 + t) - (t ^ 2 + 4 * t) / (t + 2) ^ 2) (by simp) (fun t ht ↦ by
      have ht0 : 0 ≤ t := ht
      have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_id' t).const_add 1
      exact (((ha.mul (by simpa using ha.log (by linarith) :
          HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t)).sub
          (hasDerivAt_id' t)).congr_deriv
          (by field_simp [show 1 + t ≠ 0 by linarith]; ring)).sub
        (((hasDerivAt_pow 2 t).div ((hasDerivAt_id' t).add_const 2) (by linarith)).congr_deriv
          (by field_simp [show t + 2 ≠ 0 by linarith]; ring)))
    (fun t ht ↦ by
      have hdiff : 2 * t / (t + 2) - (t ^ 2 + 4 * t) / (t + 2) ^ 2 = t ^ 2 / (t + 2) ^ 2 := by
        field_simp [show t + 2 ≠ 0 by linarith]; ring
      linarith [hlog t ht, show 0 ≤ t ^ 2 / (t + 2) ^ 2 by positivity]) hx
  linarith

private lemma sum_bernoulliWeight_mul_split {α : Type*} [DecidableEq α] {U W : Finset α}
    (hWU : W ⊆ U) (p : ℝ) (f : Finset α → ℝ) :
    ∑ X ∈ U.powerset, Finset.bernoulliWeight p U X * f X =
      ∑ A ∈ W.powerset, Finset.bernoulliWeight p W A *
        ∑ B ∈ (U \ W).powerset, Finset.bernoulliWeight p (U \ W) B * f (A ∪ B) := by
  simp_rw [mul_sum, ← sum_product', ← mul_assoc]
  refine sum_bij (fun X _ ↦ (X ∩ W, X \ W))
    (fun X hX ↦ mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hX) Subset.rfl)⟩)
    (fun X₁ _ X₂ _ hEq ↦ by
      rw [← sdiff_union_inter X₁ W, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2,
        sdiff_union_inter])
    (fun ⟨A, B⟩ hAB ↦
      have hdisj : Disjoint B W :=
        Disjoint.mono_left (mem_powerset.mp (mem_product.mp hAB).2) sdiff_disjoint
      ⟨A ∪ B, mem_powerset.mpr (union_subset
        ((mem_powerset.mp (mem_product.mp hAB).1).trans hWU)
        ((mem_powerset.mp (mem_product.mp hAB).2).trans sdiff_subset)), Prod.ext
          (by rw [union_inter_distrib_right, inter_eq_left.mpr (mem_powerset.mp
            (mem_product.mp hAB).1), disjoint_iff_inter_eq_empty.mp hdisj, union_empty])
          (by rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp
            (mem_product.mp hAB).1), empty_union, sdiff_eq_self_of_disjoint hdisj])⟩)
    (fun X hX ↦ by
      have hXU := mem_powerset.mp hX; have h2 := sdiff_subset_sdiff hXU (Subset.rfl : W ⊆ W)
      have hu : (X ∩ W) ∪ (X \ W) = X := by rw [union_comm, sdiff_union_inter]
      have hc1 : #X = #(X ∩ W) + #(X \ W) := by
        conv_lhs => rw [← hu]
        exact card_union_of_disjoint (disjoint_sdiff_self_right.mono_left inter_subset_right)
      have := card_sdiff_add_card_eq_card hWU
      have := card_le_card (inter_subset_right : X ∩ W ⊆ W); have := card_le_card h2
      rw [Finset.bernoulliWeight_def, Finset.bernoulliWeight_def, Finset.bernoulliWeight_def,
        card_sdiff_of_subset hXU, card_sdiff_of_subset inter_subset_right,
        card_sdiff_of_subset h2,
        (by omega : #U - #X = (#W - #(X ∩ W)) + (#(U \ W) - #(X \ W))), hc1, hu, pow_add,
        pow_add]; ring)

private lemma sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β] (s : Finset ι)
    (g : ι → Finset β) {w : β → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s.biUnion g, w x ≤ ∑ i ∈ s, ∑ x ∈ g i, w x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    linarith [sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := w),
      sum_nonneg fun x (_ : x ∈ g a ∩ s.biUnion g) ↦ hw x]

/-- **Disjoint-event Bernoulli moment-generating function**: for `S ⊆ V` and `T ⊆ V \ S`,
`E[1_{S ⊆ Vp} * u ^ #(T ∩ Vp)] = p ^ #S * (1 - p + p * u) ^ #T`. -/
theorem sum_bernoulliWeight_disjoint_mgf {α : Type*} [DecidableEq α] {V S T : Finset α}
    (hSV : S ⊆ V) (hTV : T ⊆ V \ S) (p u : ℝ) :
    ∑ Vp ∈ V.powerset,
        Finset.bernoulliWeight p V Vp * (if S ⊆ Vp then u ^ #(T ∩ Vp) else 0) =
      p ^ #S * (1 - p + p * u) ^ #T := by
  rw [sum_bernoulliWeight_mul_split hSV p, sum_eq_single S]
  · rw [Finset.bernoulliWeight_self]; congr 1
    rw [sum_congr rfl (g := fun Q ↦ Finset.bernoulliWeight p (V \ S) Q * u ^ #(T ∩ Q))
        fun _ _ ↦ by simp [inter_union_distrib_left,
          disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hTV sdiff_disjoint)],
      sum_bernoulliWeight_mul_split hTV p]
    have hsum2 : ∑ B ∈ T.powerset, Finset.bernoulliWeight p T B *
        ∑ Q ∈ ((V \ S) \ T).powerset,
          Finset.bernoulliWeight p ((V \ S) \ T) Q * u ^ #(T ∩ (B ∪ Q)) =
        ∑ B ∈ T.powerset, (p * u) ^ #B * (1 - p) ^ (#T - #B) := sum_congr rfl fun B hB ↦ by
      rw [sum_congr rfl (g := fun Q ↦ Finset.bernoulliWeight p ((V \ S) \ T) Q * u ^ #B)
          fun Q hQ ↦ by rw [inter_union_distrib_left, inter_eq_right.mpr (mem_powerset.mp hB),
            disjoint_iff_inter_eq_empty.mp (Disjoint.mono_right (mem_powerset.mp hQ)
              disjoint_sdiff_self_right), union_empty],
        ← sum_mul, Finset.sum_bernoulliWeight_powerset, one_mul, Finset.bernoulliWeight_def,
        card_sdiff_of_subset (mem_powerset.mp hB)]; ring
    rw [hsum2, Finset.sum_pow_mul_eq_add_pow]; ring
  · exact fun B hB hne ↦ mul_eq_zero.mpr <| Or.inr <| sum_eq_zero fun Q hQ ↦ by
      simp [show ¬ S ⊆ B ∪ Q from fun hsub ↦ hne <| Subset.antisymm (mem_powerset.mp hB)
        fun x hx ↦ (mem_union.mp (hsub hx)).resolve_right fun hxQ ↦
          (mem_sdiff.mp (mem_powerset.mp hQ hxQ)).2 hx]
  · exact fun hS ↦ absurd (mem_powerset.mpr Subset.rfl) hS

/-- **Container-cell Chernoff upper-tail bound**: for `S, C0 ⊆ V` with `#C0 ≤ α₀ * #V`,
`P[S ⊆ Vp ∧ #((C0 \ S) ∩ Vp) ≥ (α₀ + γ / 2) * p * #V]` is at most
`p ^ #S * exp (-(γ ^ 2 / 8) * p * #V)`. -/
theorem bernoulliWeight_containerCell_le {α : Type*} [DecidableEq α] {V S C0 : Finset α}
    {α₀ γ p : ℝ} (hα0 : 0 < α₀) (hγ0 : 0 < γ) (hγα : γ < 1 - α₀) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hSV : S ⊆ V) (hCV : C0 ⊆ V) (hCcard : (#C0 : ℝ) ≤ α₀ * (#V : ℝ)) :
    ∑ Vp ∈ V.powerset.filter (fun Vp ↦
        S ⊆ Vp ∧ (α₀ + γ / 2) * p * (#V : ℝ) ≤ (#((C0 \ S) ∩ Vp) : ℝ)),
        Finset.bernoulliWeight p V Vp ≤
      p ^ #S * Real.exp (-(γ ^ 2 / 8) * p * (#V : ℝ)) := by
  let T := C0 \ S; let δ := γ / (2 * α₀); let μ := α₀ * p * (#V : ℝ)
  let t := Real.log (1 + δ)
  have hδ0 : 0 ≤ δ := by positivity
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have h1δμ : (1 + δ) * μ = (α₀ + γ / 2) * p * (#V : ℝ) := by
    dsimp only [δ, μ]; field_simp [hα0.ne']
  have hmarkov : ∑ Vp ∈ V.powerset.filter (fun Vp ↦
        S ⊆ Vp ∧ (α₀ + γ / 2) * p * (#V : ℝ) ≤ (#(T ∩ Vp) : ℝ)),
        Finset.bernoulliWeight p V Vp ≤
      Real.exp (-t * ((1 + δ) * μ)) * ∑ Vp ∈ V.powerset, Finset.bernoulliWeight p V Vp *
        (if S ⊆ Vp then (Real.exp t) ^ #(T ∩ Vp) else 0) := by
    rw [mul_sum]
    refine (sum_le_sum fun Vp hVp ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun Vp _ _ ↦ mul_nonneg (Real.exp_nonneg _) (mul_nonneg
        (Finset.bernoulliWeight_nonneg hp0.le hp1 V Vp) (by split_ifs <;> positivity)))
    rcases mem_filter.mp hVp with ⟨_, hSsub, hcard⟩
    rw [← h1δμ] at hcard; simp only [hSsub, ↓reduceIte]
    refine (le_mul_of_one_le_right (Finset.bernoulliWeight_nonneg hp0.le hp1 V Vp)
      (Real.one_le_exp_iff.mpr
        (by nlinarith : 0 ≤ -t * ((1 + δ) * μ) + #(T ∩ Vp) * t))).trans_eq
        (by rw [Real.exp_add, Real.exp_nat_mul, mul_left_comm])
  rw [sum_bernoulliWeight_disjoint_mgf hSV (sdiff_subset_sdiff hCV Subset.rfl) p
    (Real.exp t)] at hmarkov
  have hpow : (1 - p + p * Real.exp t) ^ #T ≤ Real.exp (μ * δ) := by
    rw [Real.exp_log (by linarith : 0 < 1 + δ), show 1 - p + p * (1 + δ) = p * δ + 1 by ring]
    exact ((pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans_eq
      (Real.exp_nat_mul _ _).symm).trans (Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
          (card_le_card (sdiff_subset : T ⊆ C0))).trans hCcard) hp0.le]))
  have hden : 0 < 2 * γ + 8 * α₀ := by positivity
  have hrate : (γ ^ 2 / 8) * p * (#V : ℝ) ≤ μ * (δ ^ 2 / (δ + 2)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (sq_nonneg γ) hden (by linarith)) hp0.le) (Nat.cast_nonneg _)).trans_eq (by
        dsimp only [μ, δ]; field_simp [hα0.ne', hden.ne']; ring)
  refine hmarkov.trans (((by ring : _ = p ^ #S * (Real.exp (-t * ((1 + δ) * μ)) *
    (1 - p + p * Real.exp t) ^ #T)).trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)) (pow_nonneg hp0.le _))).trans ?_)
  rw [← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    nlinarith [sq_div_add_two_le_one_add_mul_log_sub hδ0, show 0 ≤ μ by positivity]))
    (pow_nonneg hp0.le _)

private lemma container_prob_exp_mul_le {L N : ℕ} {γ C₀ C τ p : ℝ} (hγ0 : 0 < γ)
    (hC₀ : 0 < C₀) (hτ0 : 0 < τ) (hp0 : 0 < p) (hC1 : 2 * C₀ ≤ C)
    (hC3 : 2304 * (L : ℝ) ^ 2 * (Real.exp 1 * (2 : ℝ) ^ L) * C₀ / γ ^ 4 ≤ C)
    (hCp : C * τ ≤ p) :
    Real.exp ((L : ℝ) * (C₀ * τ) *
        Real.log (Real.exp 1 * ((2 : ℝ) ^ L * p) / (C₀ * τ)) * (N : ℝ)) *
        Real.exp (-(γ ^ 2 / 8) * p * (N : ℝ)) ≤
      (2 : ℝ) ^ L * Real.exp (-(γ ^ 2 / 12) * p * (N : ℝ)) := by
  let A := Real.exp 1 * (2 : ℝ) ^ L
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) hC1
  have hxC : C₀ * τ / p ≤ C₀ / C :=
    (div_le_div_iff₀ hp0 hC_pos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hCp hC₀.le])
  have hexp : (L : ℝ) * ((C₀ * τ / p) * Real.log (A / (C₀ * τ / p))) ≤ γ ^ 2 / 24 :=
    mul_mul_log_div_le_of_sq_le (by positivity) (by positivity) (Nat.cast_nonneg L)
      (by positivity)
      ((by linarith [mul_le_mul_of_nonneg_left hxC (by positivity : 0 ≤ 4 * (L : ℝ) ^ 2 * A),
          mul_div_assoc (4 * (L : ℝ) ^ 2 * A) C₀ C] :
            _ ≤ 4 * (L : ℝ) ^ 2 * A * C₀ / C).trans ((div_le_iff₀ hC_pos).mpr
        (by nlinarith [(div_le_iff₀ (by positivity : 0 < γ ^ 4)).mp hC3])))
  have hexp_eq : Real.exp ((L : ℝ) * (C₀ * τ) *
      Real.log (Real.exp 1 * ((2 : ℝ) ^ L * p) / (C₀ * τ)) * (N : ℝ)) *
      Real.exp (-(γ ^ 2 / 8) * p * (N : ℝ)) = Real.exp (((L : ℝ) * ((C₀ * τ / p) *
        Real.log (A / (C₀ * τ / p))) - γ ^ 2 / 8) * p * (N : ℝ)) := by
    rw [show Real.exp 1 * ((2 : ℝ) ^ L * p) / (C₀ * τ) = A / (C₀ * τ / p) by
      dsimp only [A]; field_simp [hp0.ne', hC₀.ne', hτ0.ne'], ← Real.exp_add]
    refine congrArg Real.exp ?_; field_simp [hp0.ne']; ring
  exact hexp_eq.le.trans
    ((Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ p * (N : ℝ) by positivity])).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀ (by norm_num))))

end ExponentialAndBernoulli

/-! ### Canonical `ℱ`-free hypergraphs, Turán numbers/density, and sparse probability -/

section ExtremalAndProb

variable {r : ℕ} {V : Type*}

/-- The `r`-uniform hypergraph on `V` formed by an edge subset `I ⊆ (complete r V).edges`. -/
def ofEdgeSubset [Fintype V] (I : Finset ↥(complete r V).edges) : UniformHypergraph r V where
  edges := I.map (Function.Embedding.subtype _)
  edge_card e he := by
    rcases mem_map.mp he with ⟨⟨f, hf⟩, _, rfl⟩; exact mem_edges_complete.mp hf

/-- The edge finset of `ofEdgeSubset I` is the image of `I` under `Subtype.val`. -/
@[simp] lemma edges_ofEdgeSubset [Fintype V] (I : Finset ↥(complete r V).edges) :
    (ofEdgeSubset I).edges = I.map (Function.Embedding.subtype _) := by rfl

/-- The empty edge subset produces the empty `r`-uniform hypergraph. -/
@[simp] lemma ofEdgeSubset_empty [Fintype V] :
    ofEdgeSubset (∅ : Finset ↥(complete r V).edges) = empty r V := by ext e; simp

/-- `ofEdgeSubset` is injective on edge subsets of `complete r V`. -/
lemma ofEdgeSubset_injective [Fintype V] :
    Function.Injective (ofEdgeSubset (r := r) (V := V)) := fun _ _ hEq ↦
  Finset.map_injective (Function.Embedding.subtype _) (congrArg UniformHypergraph.edges hEq)

private lemma ofEdgeSubset_toEdgeSubset [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) :
    ofEdgeSubset ((complete r V).edges.attach.filter fun e ↦ e.1 ∈ G.edges) = G := by
  ext e; simp only [edges_ofEdgeSubset, mem_map, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right, mem_filter, mem_attach, true_and]
  exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨mem_edges_complete.mpr (G.edge_card e he), he⟩⟩

/-- An `r`-uniform hypergraph `H` is **`ℱ`-free** if no `⟨m, F⟩ ∈ ℱ` embeds into `H`. -/
def IsFree [DecidableEq V] (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)))
    (H : UniformHypergraph r V) : Prop :=
  ∀ F ∈ ℱ, ¬ F.2.Embeds H

/-- Equivalence characterization of `H.IsFree ℱ`. -/
@[simp, grind =] lemma isFree_iff [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r V} :
    H.IsFree ℱ ↔ ∀ F ∈ ℱ, ¬ F.2.Embeds H := Iff.rfl

/-- Passing to a subhypergraph preserves `ℱ`-freeness. -/
lemma IsFree.mono_edges [DecidableEq V] {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {H₁ H₂ : UniformHypergraph r V} (h : H₂.IsFree ℱ) (hsub : H₁.edges ⊆ H₂.edges) :
    H₁.IsFree ℱ := fun F hF hemb ↦ by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  exact h F hF (embeds_iff.mpr ⟨f,
    isEmbed_iff.mpr ⟨(isEmbed_iff.mp hf).1, (isEmbed_iff.mp hf).2.mono_right hsub⟩⟩)

/-- The finite family of all `ℱ`-free `r`-uniform hypergraphs on `Fin n`. -/
noncomputable def freeHypergraphs (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)))
    (n : ℕ) : Finset (UniformHypergraph r (Fin n)) := by
  classical
  exact ((univ : Finset (Finset ↥(complete r (Fin n)).edges)).filter
    fun I ↦ (ofEdgeSubset I).IsFree ℱ).map ⟨ofEdgeSubset, ofEdgeSubset_injective⟩

/-- A hypergraph `G` on `Fin n` belongs to `freeHypergraphs r ℱ n` iff `G.IsFree ℱ`. -/
@[simp, grind =] lemma mem_freeHypergraphs_iff {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {G : UniformHypergraph r (Fin n)} :
    G ∈ freeHypergraphs r ℱ n ↔ G.IsFree ℱ := by
  classical
  rw [freeHypergraphs, mem_map]
  refine ⟨fun ⟨_, hI, hEq⟩ ↦ hEq ▸ (mem_filter.mp hI).2, fun hG ↦ ?_⟩
  let IG := (complete r (Fin n)).edges.attach.filter fun e ↦ e.1 ∈ G.edges
  have hIG : ofEdgeSubset IG = G := ofEdgeSubset_toEdgeSubset G
  exact ⟨IG, mem_filter.mpr ⟨mem_univ IG, hIG ▸ hG⟩, hIG⟩

/-- The **Turán number** `ex(n, ℱ)` of a forbidden family `ℱ` on `Fin n`. -/
noncomputable def turanNumber (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)))
    (n : ℕ) : ℕ := (freeHypergraphs r ℱ n).sup fun G ↦ #G.edges

/-- Definitional equality unfolding `turanNumber r ℱ n`. -/
lemma turanNumber_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    turanNumber r ℱ n = (freeHypergraphs r ℱ n).sup fun G ↦ #G.edges := by rfl

/-- Every `ℱ`-free hypergraph of size `ex(n, ℱ)` contributes `2 ^ ex(n, ℱ)` subhypergraphs. -/
theorem two_pow_turanNumber_le_card_freeHypergraphs {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hempty : (empty r (Fin n)).IsFree ℱ) :
    2 ^ turanNumber r ℱ n ≤ #(freeHypergraphs r ℱ n) := by
  classical
  rcases Finset.exists_mem_eq_sup (freeHypergraphs r ℱ n)
    ⟨empty r (Fin n), mem_freeHypergraphs_iff.mpr hempty⟩ (fun G ↦ #G.edges) with
    ⟨G, hG, hGc⟩
  let IG := (complete r (Fin n)).edges.attach.filter fun e ↦ e.1 ∈ G.edges
  have hIG_card : #IG = #G.edges := by
    rw [← ofEdgeSubset_toEdgeSubset G, edges_ofEdgeSubset, card_map]
  have hsub : IG.powerset.map ⟨ofEdgeSubset, ofEdgeSubset_injective⟩ ⊆
      freeHypergraphs r ℱ n := fun H hH ↦ by
    rcases mem_map.mp hH with ⟨J, hJ, rfl⟩
    refine mem_freeHypergraphs_iff.mpr ((mem_freeHypergraphs_iff.mp hG).mono_edges fun e he ↦ ?_)
    rcases mem_map.mp he with ⟨⟨f, hf⟩, hfJ, rfl⟩
    exact (mem_filter.mp (mem_powerset.mp hJ hfJ)).2
  calc 2 ^ turanNumber r ℱ n = 2 ^ #IG := by rw [turanNumber_def, hIG_card, hGc]
    _ = #(IG.powerset.map ⟨ofEdgeSubset, ofEdgeSubset_injective⟩) := by
        rw [card_map, card_powerset]
    _ ≤ #(freeHypergraphs r ℱ n) := card_le_card hsub

/-- The **Turán density** `π(ℱ) = inf_{n ≥ r} ex(n, ℱ) / n.choose r`. -/
noncomputable def turanDensity (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : ℝ :=
  sInf ((fun n : ℕ ↦ (turanNumber r ℱ n : ℝ) / (n.choose r : ℝ)) '' Set.Ici r)

/-- Definitional equality unfolding `turanDensity r ℱ`. -/
lemma turanDensity_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    turanDensity r ℱ =
      sInf ((fun n : ℕ ↦ (turanNumber r ℱ n : ℝ) / (n.choose r : ℝ)) '' Set.Ici r) := by
  rfl

/-- The Turán density `turanDensity r ℱ` is nonnegative. -/
lemma turanDensity_nonneg (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    0 ≤ turanDensity r ℱ :=
  turanDensity_def r ℱ ▸ le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩
    fun _ ⟨_, _, h⟩ ↦ h ▸ by positivity

/-- For every `n ≥ r`, `turanDensity r ℱ` is at most `ex(n, ℱ) / n.choose r`. -/
lemma turanDensity_le_turanNumber_div_choose {n : ℕ}
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (hrn : r ≤ n) :
    turanDensity r ℱ ≤ (turanNumber r ℱ n : ℝ) / (n.choose r : ℝ) :=
  turanDensity_def r ℱ ▸ csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ by positivity⟩
    (Set.mem_image_of_mem _ hrn)

/-- Probability under `p`-Bernoulli vertex sampling `Vp ⊆ univ` that `Vp` contains a strong
independent set `I` of `H` of cardinality at least `β * p * |V|`. -/
noncomputable def largeIsWeakIndepProb [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (p β : ℝ) : ℝ :=
  ∑ Vp ∈ (univ : Finset V).powerset.filter (fun Vp ↦ ∃ I : Finset V,
      H.IsWeakIndep I ∧ I ⊆ Vp ∧ β * p * (Fintype.card V : ℝ) ≤ (#I : ℝ)),
    Finset.bernoulliWeight p (univ : Finset V) Vp

/-- Definitional equality unfolding `H.largeIsWeakIndepProb p β`. -/
lemma largeIsWeakIndepProb_def [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (p β : ℝ) : H.largeIsWeakIndepProb p β =
      ∑ Vp ∈ (univ : Finset V).powerset.filter (fun Vp ↦ ∃ I : Finset V,
          H.IsWeakIndep I ∧ I ⊆ Vp ∧ β * p * (Fintype.card V : ℝ) ≤ (#I : ℝ)),
        Finset.bernoulliWeight p (univ : Finset V) Vp := by rfl

end ExtremalAndProb

/-! ### Iterated container trees, enumeration, and log-free sparse transference -/

section ContainerCorollaries

/-- **Single-step container shrinkage corollary**: derived from `hypergraph_container` at
`ε = 1 / 2`, every `(α₀, K, τ)`-balanced supersaturated `r`-uniform hypergraph (`2 ≤ r`,
`1 ≤ K`, `0 < τ ≤ 1`) shrinks every weak independent set inside `U` (`#U > α₀ * |V|`) into
a container `gU (fU I) ⊆ U` of size at most `(1 - 1 / (2 * K * r)) * #U` with fingerprint size
at most `C * τ * |V|`. -/
theorem exists_stepContainer.{u} {r : ℕ} (hr : 2 ≤ r) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {α₀ τ : ℝ},
        0 < τ → τ ≤ 1 → H.IsBalancedSupersaturated α₀ K τ →
        ∀ U : Finset V, α₀ * (Fintype.card V : ℝ) < (#U : ℝ) →
          ∃ fU gU : Finset V → Finset V,
            ∀ I : Finset V, H.IsWeakIndep I → I ⊆ U →
              fU I ⊆ I ∧ (#(fU I) : ℝ) ≤ C * τ * (Fintype.card V : ℝ) ∧
              I ⊆ gU (fU I) ∧ gU (fU I) ⊆ U ∧
              (#(gU (fU I)) : ℝ) ≤ (1 - 1 / (2 * K * (r : ℝ))) * (#U : ℝ) := by
  have hKr_pos : 0 < K * (r : ℝ) := mul_pos (by linarith) (Nat.cast_pos.mpr (by omega))
  rcases hypergraph_container.{u} (r := r) (by omega) hKr_pos (by norm_num : (0 : ℝ) < 1 / 2)
    with ⟨C, hC, hcont⟩
  refine ⟨C, hC, fun {V} _ _ H {α₀} {τ} hτ0 hτ1 hsup U hU ↦ ?_⟩
  rcases hsup U hU with ⟨H_U, hHom, hne, hmax⟩
  rcases hcont H_U hτ0 hτ1 (isCodegreeBounded_of_maxCodegree_le (by linarith) hτ0.le hmax) with
    ⟨f', g', hfg'⟩
  let toSub : Finset V → Finset U := fun S ↦ U.attach.filter fun x ↦ x.1 ∈ S
  let ofSub : Finset U → Finset V := fun T ↦ T.map (Function.Embedding.subtype _)
  have hofSub_toSub : ∀ S ⊆ U, ofSub (toSub S) = S := fun S hSU ↦ by
    ext v; simp only [ofSub, toSub, mem_map, Function.Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right, mem_filter, mem_attach, true_and]
    exact ⟨fun ⟨_, hvS⟩ ↦ hvS, fun hvS ↦ ⟨hSU hvS, hvS⟩⟩
  have htoSub_ofSub : ∀ T : Finset U, toSub (ofSub T) = T := fun T ↦ by
    ext ⟨x, hx⟩; simp only [toSub, ofSub, mem_filter, mem_attach, true_and, mem_map,
      Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right,
      Subtype.coe_eta]
    exact ⟨fun ⟨_, hxT⟩ ↦ hxT, fun hxT ↦ ⟨hx, hxT⟩⟩
  refine ⟨fun I ↦ ofSub (f' (toSub I)), fun S ↦ ofSub (g' (toSub S)), fun I hI hIU ↦ ?_⟩
  have hIU_indep : H_U.IsWeakIndep (toSub I) := isWeakIndep_iff.mpr fun e he hsub ↦
    isWeakIndep_iff.mp hI _ (hHom.image_mem he) fun v hv ↦ by
      rcases mem_image.mp hv with ⟨x, hxe, rfl⟩; exact (mem_filter.mp (hsub hxe)).2
  rcases hfg' (toSub I) hIU_indep with ⟨hf_sub, hf_card, hIg, hind_le⟩
  have hdeg1 : (H_U.maxCodegree 1 : ℝ) ≤ K * H_U.avgDegree := by
    simpa using hmax 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hshrink := card_shrunk_container_le (by omega) (by linarith) hne hdeg1 hind_le
  rw [Fintype.card_coe] at hf_card hshrink; dsimp only; rw [htoSub_ofSub]
  refine ⟨?_, (by simpa [ofSub] using hf_card : (#(ofSub (f' (toSub I))) : ℝ) ≤
      C * τ * (#U : ℝ)).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_univ U)) (by positivity)), ?_,
    fun v hv ↦ by rcases mem_map.mp hv with ⟨⟨_, hxU⟩, _, rfl⟩; exact hxU,
    by simpa [ofSub] using hshrink⟩
  · conv_rhs => rw [← hofSub_toSub I hIU]
    exact map_subset_map.mpr hf_sub
  · conv_lhs => rw [← hofSub_toSub I hIU]
    exact map_subset_map.mpr hIg

private noncomputable def containerTraj {V : Type*} [Fintype V]
    (gStep : Finset V → Finset V → Finset V) (α₀ : ℝ)
    (S : ℕ → Finset V) : ℕ → Finset V
  | 0 => univ
  | ℓ + 1 => let U := containerTraj gStep α₀ S ℓ
    if α₀ * (Fintype.card V : ℝ) < (#U : ℝ) then gStep U (S ℓ) else U

private lemma containerTraj_congr {V : Type*} [Fintype V]
    (gStep : Finset V → Finset V → Finset V) (α₀ : ℝ) {S₁ S₂ : ℕ → Finset V} :
    ∀ {m : ℕ}, (∀ j < m, S₁ j = S₂ j) →
      containerTraj gStep α₀ S₁ m = containerTraj gStep α₀ S₂ m
  | 0, _ => rfl
  | m + 1, h => by simp only [containerTraj, h m (Nat.lt_succ_self m),
      containerTraj_congr gStep α₀ (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))]

private lemma biUnion_sdiff_range_biUnion {V : Type*} [DecidableEq V] {L : ℕ}
    (S : ℕ → Finset V) (i : Fin L) :
    (univ.filter (· < i)).biUnion (fun j : Fin L ↦ S j.1 \ (range j.1).biUnion S) =
      (range i.1).biUnion S := by
  have hnat : ∀ n : ℕ, (range n).biUnion (fun j ↦ S j \ (range j).biUnion S) =
      (range n).biUnion S := fun n ↦ Nat.rec (by simp) (fun n ih ↦ by
    rw [range_add_one, biUnion_insert, ih, biUnion_insert, sdiff_union_self_eq_union,
      union_comm]) n
  refine Subset.antisymm (biUnion_subset.mpr fun j hj ↦ hnat i.1 ▸ subset_biUnion_of_mem
    (fun k ↦ S k \ (range k).biUnion S) (mem_range.mpr (mem_filter.mp hj).2)) fun x hx ↦ ?_
  rcases mem_biUnion.mp (hnat i.1 ▸ hx) with ⟨m, hm, hxm⟩
  exact mem_biUnion.mpr ⟨⟨m, lt_trans (mem_range.mp hm) i.2⟩,
    mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, hxm⟩

private noncomputable def containerState {V : Type*} [Fintype V]
    (fS gS : Finset V → Finset V → Finset V) (α₀ : ℝ) (I : Finset V) : ℕ → Finset V
  | 0 => univ
  | ℓ + 1 => let U := containerState fS gS α₀ I ℓ
    if α₀ * (Fintype.card V : ℝ) < (#U : ℝ) then gS U (fS U I) else U

private lemma containerState_inv {V : Type*} [Fintype V] {I : Finset V}
    {fS gS : Finset V → Finset V → Finset V} {α₀ q : ℝ} {rStar : ℕ} (hq0 : 0 ≤ q)
    (hfg : ∀ U : Finset V, α₀ * (Fintype.card V : ℝ) < (#U : ℝ) → I ⊆ U →
      #(fS U I) ≤ rStar ∧ fS U I ⊆ I ∧ I ⊆ gS U (fS U I) ∧ gS U (fS U I) ⊆ U ∧
        (#(gS U (fS U I)) : ℝ) ≤ q * (#U : ℝ)) :
    ∀ ℓ, I ⊆ containerState fS gS α₀ I ℓ ∧
      ((#(containerState fS gS α₀ I ℓ) : ℝ) ≤ α₀ * (Fintype.card V : ℝ) ∨
        (#(containerState fS gS α₀ I ℓ) : ℝ) ≤ q ^ ℓ * (Fintype.card V : ℝ))
  | 0 => ⟨subset_univ I, Or.inr (by simp [containerState])⟩
  | ℓ + 1 => by
    obtain ⟨ih1, ih2⟩ := containerState_inv hq0 hfg ℓ
    dsimp only [containerState]; split_ifs with hgt
    · obtain ⟨_, _, hIg, _, hgle⟩ := hfg _ hgt ih1
      exact ⟨hIg, Or.inr <| ih2.elim (fun hle ↦ absurd hgt (not_lt.mpr hle)) fun hle ↦
        hgle.trans ((mul_le_mul_of_nonneg_left hle hq0).trans_eq (by rw [pow_succ', mul_assoc]))⟩
    · exact ⟨ih1, Or.inl (not_lt.mp hgt)⟩

/-- **Iterated balanced-supersaturation container tree**: derived from `hypergraph_container`
at `ε = 1 / 2`, every `(α₀, K, τ)`-balanced supersaturated `r`-uniform hypergraph (`2 ≤ r`,
`1 ≤ K`, `0 < α₀ < 1`, `0 < τ ≤ 1`) admits a depth-`L = containerTreeDepth r K α₀`
disjoint-increment fingerprint map `Φ`, secondary choice family `M R` of size at most
`2 ^ (L * ∑ i, #(R i))`, and containers `cont R μ` of size at most `α₀ * |V|` covering every
weak independent set. -/
theorem exists_iteratedContainerTree.{u} {r : ℕ} (hr : 2 ≤ r) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) {α₀ τ : ℝ},
        0 < α₀ → α₀ < 1 → 0 < τ → τ ≤ 1 →
        H.IsBalancedSupersaturated α₀ K τ →
        let L := containerTreeDepth r K α₀
        let rStar := ⌊C * τ * (Fintype.card V : ℝ)⌋₊
        ∃ (Φ : Finset V → Fin L → Finset V)
          (M : (Fin L → Finset V) → Finset (Fin L → Finset V))
          (cont : (Fin L → Finset V) → (Fin L → Finset V) → Finset V),
          (∀ R, IsDisjointIncrementTuple L rStar R →
            #(M R) ≤ 2 ^ (L * ∑ i, #(R i)) ∧
            ∀ μ ∈ M R, (#(cont R μ) : ℝ) ≤ α₀ * (Fintype.card V : ℝ)) ∧
          (∀ I : Finset V, H.IsWeakIndep I →
            IsDisjointIncrementTuple L rStar (Φ I) ∧
            ∃ μ ∈ M (Φ I), univ.biUnion (Φ I) ⊆ I ∧ I ⊆ cont (Φ I) μ) := by
  classical
  rcases exists_stepContainer.{u} hr hK with ⟨C, hC, hstep_all⟩
  refine ⟨C, hC, fun {V} _ _ H {α₀} {τ} hα0 hα1 hτ0 hτ1 hsup ↦ ?_⟩
  let rStar := ⌊C * τ * (Fintype.card V : ℝ)⌋₊
  have hstep (U : Finset V) : ∃ fU gU : Finset V → Finset V,
      α₀ * (Fintype.card V : ℝ) < (#U : ℝ) →
        ∀ I : Finset V, H.IsWeakIndep I → I ⊆ U →
          #(fU I) ≤ rStar ∧ fU I ⊆ I ∧ I ⊆ gU (fU I) ∧ gU (fU I) ⊆ U ∧
          (#(gU (fU I)) : ℝ) ≤ (1 - 1 / (2 * K * (r : ℝ))) * (#U : ℝ) :=
    if hU : α₀ * (Fintype.card V : ℝ) < (#U : ℝ) then
      let ⟨f, g, h⟩ := hstep_all H hτ0 hτ1 hsup U hU
      ⟨f, g, fun _ I hI hIU ↦ let ⟨h1, h2, h3, h4, h5⟩ := h I hI hIU
        ⟨Nat.le_floor h2, h1, h3, h4, h5⟩⟩
    else ⟨fun _ ↦ ∅, fun _ ↦ U, fun h ↦ absurd h hU⟩
  let fS := fun U ↦ (hstep U).choose; let gS := fun U ↦ (hstep U).choose_spec.choose
  let st := containerState fS gS α₀
  let rawS (I : Finset V) (ℓ : ℕ) :=
    if α₀ * (Fintype.card V : ℝ) < (#(st I ℓ) : ℝ) then fS (st I ℓ) I else ∅
  let L := containerTreeDepth r K α₀
  let Φ (I : Finset V) (i : Fin L) := rawS I i.1 \ (range i.1).biUnion (rawS I)
  let cont (R μ : Fin L → Finset V) := containerTraj gS α₀
    (fun ℓ ↦ if h : ℓ < L then R ⟨ℓ, h⟩ ∪ μ ⟨ℓ, h⟩ else ∅) L
  let M (R : Fin L → Finset V) :=
    (Fintype.piFinset fun i ↦ ((univ.filter (· < i)).biUnion R).powerset).filter
      fun μ ↦ (#(cont R μ) : ℝ) ≤ α₀ * (Fintype.card V : ℝ)
  refine ⟨Φ, M, cont, fun (R : Fin L → Finset V) _ ↦ ⟨(card_filter_le _ _).trans <|
    (Fintype.card_piFinset _).trans_le (by
      simpa only [card_powerset, Finset.prod_pow_eq_pow_sum] using
        Nat.pow_le_pow_right (by omega)
          ((sum_le_sum fun i _ ↦ (card_le_card <| biUnion_subset_biUnion_of_subset_left R <|
            filter_subset _ _).trans card_biUnion_le).trans_eq (by simp [smul_eq_mul, L]))),
    fun _ h ↦ (mem_filter.mp h).2⟩, fun I hI ↦ ?_⟩
  have hinv := containerState_inv (fS := fS) (gS := gS) (sub_nonneg.mpr <| div_le_one_of_le₀
    (by nlinarith [show (2 : ℝ) ≤ r from mod_cast hr]) (by positivity))
    fun U hgt ↦ (hstep U).choose_spec.choose_spec hgt I hI
  have hS (ℓ) : #(rawS I ℓ) ≤ rStar ∧ rawS I ℓ ⊆ I := by
    by_cases hgt : α₀ * (Fintype.card V : ℝ) < (#(st I ℓ) : ℝ)
    · have h := (hstep _).choose_spec.choose_spec hgt I hI (hinv ℓ).1
      simpa only [rawS, hgt, ↓reduceIte] using ⟨h.1, h.2.1⟩
    · simp [rawS, hgt]
  have hst_eq (ℓ) : st I ℓ = containerTraj gS α₀ (rawS I) ℓ := Nat.rec rfl (fun j ih ↦ by
    dsimp only [st, containerState, containerTraj, rawS]; rw [← ih]; split_ifs <;> rfl) ℓ
  let μI : Fin L → Finset V := fun i ↦ rawS I i.1 ∩ (univ.filter (· < i)).biUnion (Φ I)
  have hC_eq : cont (Φ I) μI = st I L := (containerTraj_congr _ α₀ fun j hj ↦ by
    simpa only [hj, ↓reduceDIte, μI, Φ, biUnion_sdiff_range_biUnion (rawS I) ⟨j, hj⟩] using
      sdiff_union_inter _ _).trans (hst_eq L).symm
  have hlt : ∀ {i j : Fin L}, i < j → Disjoint (Φ I i) (Φ I j) := fun hij ↦
    Finset.disjoint_left.mpr fun _ hxi hxj ↦
      (mem_sdiff.mp hxj).2 (mem_biUnion.mpr ⟨_, mem_range.mpr hij, (mem_sdiff.mp hxi).1⟩)
  exact ⟨⟨fun _ _ hij ↦ (lt_or_gt_of_ne hij).elim hlt fun h ↦ (hlt h).symm,
      fun i ↦ (card_le_card sdiff_subset).trans (hS i.1).1⟩,
    μI, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ mem_powerset.mpr inter_subset_right,
      hC_eq ▸ (hinv L).2.elim id fun hle ↦ hle.trans (mul_le_mul_of_nonneg_right
        (shrink_factor_pow_ceil_lt hr hα0 hα1 hK).le (Nat.cast_nonneg _))⟩,
    biUnion_subset.mpr fun i _ ↦ sdiff_subset.trans (hS i.1).2, hC_eq ▸ (hinv L).1⟩

/-- **Finite independent-set enumeration from balanced supersaturation**: derived from
`hypergraph_container`, when `C * τ ≤ 1 / 2`, the number of weak independent sets of an
`(α₀, K, τ)`-balanced supersaturated `r`-uniform hypergraph `H` is at most
`2 ^ (α₀ * |V|) * exp (L * (C * τ) * log (e * 2 ^ L / (C * τ)) * |V|)`. -/
theorem card_isWeakIndep_le_of_isBalancedSupersaturated.{u} {r : ℕ} (hr : 2 ≤ r)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {α₀ τ : ℝ},
        0 < α₀ → α₀ < 1 → 0 < τ → τ ≤ 1 → C * τ ≤ 1 / 2 →
        H.IsBalancedSupersaturated α₀ K τ →
        (#{I : Finset V | H.IsWeakIndep I} : ℝ) ≤
          (2 : ℝ) ^ (α₀ * (Fintype.card V : ℝ)) *
            Real.exp ((containerTreeDepth r K α₀ : ℝ) * (C * τ) *
              Real.log (Real.exp 1 * (2 : ℝ) ^ containerTreeDepth r K α₀ / (C * τ)) *
              (Fintype.card V : ℝ)) := by
  classical
  rcases exists_iteratedContainerTree.{u} hr hK with ⟨C, hC, htree⟩
  refine ⟨C, hC, fun {V} _ _ H {α₀} {τ} hα0 hα1 hτ0 hτ1 hCτ hsup ↦ ?_⟩
  let L := containerTreeDepth r K α₀; let rStar := ⌊C * τ * (Fintype.card V : ℝ)⌋₊
  obtain ⟨Φ, Mf, cont, hM, hΦ⟩ := htree H hα0 hα1 hτ0 hτ1 hsup
  let D := (Fintype.piFinset fun _ : Fin L ↦ powersetLe (univ : Finset V) rStar).filter
    (IsDisjointIncrementTuple L rStar)
  have hcard_nat : #{I : Finset V | H.IsWeakIndep I} ≤
      ∑ R ∈ D, ∑ μ ∈ Mf R, 2 ^ #(cont R μ) :=
    (card_le_card (t := D.biUnion fun R ↦ (Mf R).biUnion fun μ ↦ (cont R μ).powerset)
      fun I hI ↦
        let ⟨hdisjR, μ, hμ, _, hIC⟩ := hΦ I (mem_filter.mp hI).2
        mem_biUnion.mpr ⟨Φ I, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
            mem_powersetLe.mpr ⟨subset_univ _, hdisjR.2 i⟩, hdisjR⟩,
          mem_biUnion.mpr ⟨μ, hμ, mem_powerset.mpr hIC⟩⟩).trans <| card_biUnion_le.trans <|
      (sum_le_sum fun _ _ ↦ card_biUnion_le).trans_eq (by simp only [card_powerset])
  have h2L : (2 : ℝ) ≤ (2 : ℝ) ^ L := by
    simpa using pow_le_pow_right₀ (by norm_num) (one_le_containerTreeDepth hr hα0 hα1 hK)
  have hreal : (#{I : Finset V | H.IsWeakIndep I} : ℝ) ≤
      Real.exp ((L : ℝ) * (C * τ) * Real.log (Real.exp 1 * ((2 : ℝ) ^ L * 1) / (C * τ)) *
        (Fintype.card V : ℝ)) * (2 : ℝ) ^ (α₀ * (Fintype.card V : ℝ)) := by
    refine (Nat.cast_le.mpr hcard_nat).trans ?_; push_cast
    exact sum_disjointIncrement_mul_le (fun _ hR ↦ (mem_filter.mp hR).2) (mul_pos hC hτ0)
      zero_le_one (by linarith) (by positivity) (fun R hRD ↦ (hM R hRD).1) fun R hRD μ hμ ↦ by
        rw [one_pow, one_mul, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((hM R hRD).2 μ hμ)
  rw [mul_one, mul_comm] at hreal; exact hreal

/-- **Asymptotic `ℱ`-free hypergraph enumeration**: if `k`-uniform encoding hypergraphs `E n`
on `↥(complete r (Fin n)).edges` (`2 ≤ k`) encode `ℱ`-free `r`-uniform hypergraphs as their
weak independent sets and satisfy balanced supersaturation above every `π(ℱ) + γ < 1` with
`τ n → 0`, then `logb 2 #(freeHypergraphs r ℱ n) / n.choose r → turanDensity r ℱ`. -/
theorem tendsto_log_card_freeHypergraphs_of_supersaturation {r k : ℕ} (hk : 2 ≤ k)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {E : ∀ n : ℕ, UniformHypergraph k ↥(complete r (Fin n)).edges}
    (henc : ∀ᶠ n in Filter.atTop, ∀ I : Finset ↥(complete r (Fin n)).edges,
      (E n).IsWeakIndep I ↔ (ofEdgeSubset I).IsFree ℱ)
    (hsup : ∀ γ : ℝ, 0 < γ → turanDensity r ℱ + γ < 1 →
      ∃ (K : ℝ) (τ : ℕ → ℝ),
        1 ≤ K ∧ Filter.Tendsto τ Filter.atTop (nhds 0) ∧
        ∀ᶠ n in Filter.atTop, 0 < τ n ∧
          (E n).IsBalancedSupersaturated (turanDensity r ℱ + γ) K (τ n)) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 (#(freeHypergraphs r ℱ n) : ℝ) / (n.choose r : ℝ))
      Filter.atTop (nhds (turanDensity r ℱ)) := by
  classical
  let π := turanDensity r ℱ
  let q (n : ℕ) := Real.logb 2 (#(freeHypergraphs r ℱ n) : ℝ) / (n.choose r : ℝ)
  have hempty : ∀ᶠ n in Filter.atTop, (empty r (Fin n)).IsFree ℱ :=
    henc.mono fun n hn ↦ by
      rw [← ofEdgeSubset_empty, ← hn ∅]; exact isWeakIndep_empty (E n) (by omega)
  have hc_pos : ∀ᶠ n in Filter.atTop, 0 < (#(freeHypergraphs r ℱ n) : ℝ) :=
    hempty.mono fun n hn ↦
      mod_cast card_pos.mpr ⟨empty r (Fin n), mem_freeHypergraphs_iff.mpr hn⟩
  have hlower (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in Filter.atTop, π - ε < q n := by
    filter_upwards [hempty, Filter.eventually_ge_atTop r] with n hn hnr
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (Real.rpow_natCast 2 _ ▸ mod_cast two_pow_turanNumber_le_card_freeHypergraphs hn :
        (2 : ℝ) ^ (turanNumber r ℱ n : ℝ) ≤ (#(freeHypergraphs r ℱ n) : ℝ))
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    have h2 := (turanDensity_le_turanNumber_div_choose ℱ hnr).trans
      (div_le_div_of_nonneg_right h1 (by exact_mod_cast (Nat.choose_pos hnr).le))
    dsimp only [π, q]; linarith
  have hupper (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in Filter.atTop, q n < π + ε := by
    by_cases hπ1 : π + ε / 2 < 1
    · obtain ⟨K, τ, hK, hτ_lim, hτ_sup⟩ := hsup (ε / 2) (half_pos hε) hπ1
      obtain ⟨C, hC, hcard_all⟩ := card_isWeakIndep_le_of_isBalancedSupersaturated.{0} hk hK
      let L := containerTreeDepth k K (π + ε / 2); let A := Real.exp 1 * (2 : ℝ) ^ L
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let δ_τ := min 1 (min (1 / (2 * C))
        ((Real.log 2 * (ε / 3)) ^ 2 / (4 * (L : ℝ) ^ 2 * A * C + 1)))
      filter_upwards [henc, hc_pos, hτ_sup, hτ_lim.eventually (gt_mem_nhds (by positivity :
        0 < δ_τ)), Filter.eventually_ge_atTop r] with n hencn hcpos ⟨hτ0, hsupn⟩ hτlt hnr
      have hcard_eq : #(freeHypergraphs r ℱ n) =
          #{I : Finset ↥(complete r (Fin n)).edges | (E n).IsWeakIndep I} := by
        rw [freeHypergraphs, card_map]
        exact congrArg Finset.card (filter_congr fun I _ ↦ (hencn I).symm)
      have hCτ : C * τ n ≤ 1 / 2 := le_of_lt <| (mul_comm C (τ n)).trans_lt <|
        (lt_div_iff₀ hC).mp <|
          (hτlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans_eq (by ring)
      have hbd := hcard_all (E n)
        (add_pos_of_nonneg_of_pos (turanDensity_nonneg r ℱ) (half_pos hε))
        hπ1 hτ0 (hτlt.le.trans (min_le_left _ _)) hCτ hsupn
      rw [← hcard_eq, Fintype.card_coe, card_edges_complete, Fintype.card_fin] at hbd
      have hNp : (0 : ℝ) < (n.choose r : ℝ) := mod_cast Nat.choose_pos hnr
      have hlb : Real.logb 2 (#(freeHypergraphs r ℱ n) : ℝ) ≤
          (π + ε / 2) * (n.choose r : ℝ) +
          ((L : ℝ) * (C * τ n) * Real.log (A / (C * τ n)) / Real.log 2) * (n.choose r : ℝ) :=
        (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcpos hbd).trans_eq <| by
          rw [Real.logb, Real.log_mul (by positivity) (Real.exp_ne_zero _),
            Real.log_rpow (by norm_num), Real.log_exp]
          change ((π + ε / 2) * (n.choose r : ℝ) * Real.log 2 +
              (L : ℝ) * (C * τ n) * Real.log (A / (C * τ n)) * (n.choose r : ℝ)) /
              Real.log 2 = _
          field_simp [hlog2.ne']
      have hτ_sq := (le_div_iff₀ (by positivity : 0 < 4 * (L : ℝ) ^ 2 * A * C + 1)).mp
        (hτlt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have herr : (L : ℝ) * (C * τ n) * Real.log (A / (C * τ n)) / Real.log 2 ≤ ε / 3 := by
        rw [div_le_iff₀ hlog2]
        linarith [mul_mul_log_div_le_of_sq_le (by positivity) (mul_pos hC hτ0)
          (Nat.cast_nonneg L) (by positivity) (by nlinarith [hτ0, hC] :
            4 * (L : ℝ) ^ 2 * (A * (C * τ n)) ≤ (Real.log 2 * (ε / 3)) ^ 2)]
      have hdiv : q n ≤
          π + ε / 2 + (L : ℝ) * (C * τ n) * Real.log (A / (C * τ n)) / Real.log 2 :=
        (div_le_div_of_nonneg_right hlb hNp.le).trans_eq (by field_simp [hNp.ne'])
      linarith
    · filter_upwards [hc_pos, Filter.eventually_ge_atTop r] with n hcpos hnr
      have hpow : (#(freeHypergraphs r ℱ n) : ℝ) ≤ (2 : ℝ) ^ (n.choose r : ℝ) := by
        rw [Real.rpow_natCast, freeHypergraphs, card_map]
        exact_mod_cast ((card_filter_le _ _).trans_eq (by
          rw [card_univ, Fintype.card_finset, Fintype.card_coe, card_edges_complete,
            Fintype.card_fin]) : #(univ.filter fun I : Finset ↥(complete r (Fin n)).edges ↦
          (ofEdgeSubset I).IsFree ℱ) ≤ 2 ^ n.choose r)
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcpos hpow
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
      have h2 := (div_le_one (mod_cast Nat.choose_pos hnr)).mpr h1; dsimp only [q]; linarith
  exact Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((hlower ε hε).and (hupper ε hε))
    exact ⟨N₀, fun n hn ↦ Real.dist_eq (q n) π ▸ abs_lt.mpr
      ⟨by linarith [(hN₀ n hn).1], by linarith [(hN₀ n hn).2]⟩⟩

/-- **Log-free sparse random transference**: derived from `hypergraph_container` at
`ε = 1 / 2`, for `2 ≤ r`, `α₀ > 0`, `K ≥ 1`, and `γ ∈ (0, 1 - α₀)`, there is `C > 0`
such that for every `(α₀, K, τ)`-balanced supersaturated `r`-uniform hypergraph `H`
(`0 < τ ≤ 1`) and every sampling probability `p ∈ [C * τ, 1]`, the probability that a
`p`-random vertex subset contains a weak independent set of size at least
`(α₀ + γ) * p * |V|` is at most
`2 ^ (containerTreeDepth r K α₀) * exp (-(γ ^ 2 / 12) * p * |V|)`. -/
theorem largeIsWeakIndepProb_le.{u} {r : ℕ} (hr : 2 ≤ r) {α₀ K γ : ℝ}
    (hα0 : 0 < α₀) (hK : 1 ≤ K) (hγ0 : 0 < γ) (hγα : γ < 1 - α₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {τ p : ℝ},
        0 < τ → τ ≤ 1 → H.IsBalancedSupersaturated α₀ K τ →
        0 < p → p ≤ 1 → C * τ ≤ p →
        H.largeIsWeakIndepProb p (α₀ + γ) ≤
          (2 : ℝ) ^ containerTreeDepth r K α₀ *
            Real.exp (-(γ ^ 2 / 12) * p * (Fintype.card V : ℝ)) := by
  classical
  rcases exists_iteratedContainerTree.{u} hr hK with ⟨C₀, hC₀, htree⟩
  let L := containerTreeDepth r K α₀
  let C := max (2 * C₀) (max (2 * (L : ℝ) * C₀ / γ)
    (2304 * (L : ℝ) ^ 2 * (Real.exp 1 * (2 : ℝ) ^ L) * C₀ / γ ^ 4))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {V} _ _ H {τ} {p} hτ0 hτ1 hsup hp0 hp1 hCp ↦ ?_⟩
  obtain ⟨Φ, Mf, Cf, hM, hΦ⟩ := htree H hα0 (by linarith) hτ0 hτ1 hsup
  let rStar := ⌊C₀ * τ * (Fintype.card V : ℝ)⌋₊
  have hMτ : (L : ℝ) * C₀ * τ ≤ (γ / 2) * p := by
    have hmul : γ * ((2 * (L : ℝ) * C₀ / γ) * τ) = 2 * (L : ℝ) * C₀ * τ := by
      field_simp [hγ0.ne']
    linarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      (le_max_right _ _) : 2 * (L : ℝ) * C₀ / γ ≤ C) hτ0.le).trans hCp) hγ0.le]
  have hMr : ((L * rStar : ℕ) : ℝ) ≤ (γ / 2) * p * (Fintype.card V : ℝ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (Nat.floor_le (a := C₀ * τ * (Fintype.card V : ℝ))
      (by positivity)) (Nat.cast_nonneg L),
      mul_le_mul_of_nonneg_right hMτ (Nat.cast_nonneg (Fintype.card V))]
  let D := (Fintype.piFinset fun _ : Fin L ↦ powersetLe (univ : Finset V) rStar).filter
    (IsDisjointIncrementTuple L rStar)
  let cell (R μc : Fin L → Finset V) : Finset (Finset V) :=
    (univ : Finset V).powerset.filter fun Vp ↦ univ.biUnion R ⊆ Vp ∧
      (α₀ + γ / 2) * p * (Fintype.card V : ℝ) ≤
        (#((Cf R μc \ univ.biUnion R) ∩ Vp) : ℝ)
  have hcov : (univ : Finset V).powerset.filter (fun Vp ↦ ∃ I : Finset V, H.IsWeakIndep I ∧
        I ⊆ Vp ∧ (α₀ + γ) * p * (Fintype.card V : ℝ) ≤ (#I : ℝ)) ⊆
      D.biUnion fun R ↦ (Mf R).biUnion fun μc ↦ cell R μc := fun Vp hVp ↦ by
    rcases mem_filter.mp hVp with ⟨hVpV, I, hI, hIVp, hIc⟩
    rcases hΦ I hI with ⟨hR, μc, hμc, hSI, hIC⟩
    have hSc : (#(univ.biUnion (Φ I)) : ℝ) ≤ (L * rStar : ℕ) := Nat.cast_le.mpr <|
      card_biUnion_le.trans ((sum_le_sum fun i _ ↦ hR.2 i).trans_eq (by
        simp [smul_eq_mul, L, rStar]))
    have hsub : I \ univ.biUnion (Φ I) ⊆ (Cf (Φ I) μc \ univ.biUnion (Φ I)) ∩ Vp :=
      fun _ hx ↦ mem_inter.mpr
        ⟨mem_sdiff.mpr ⟨hIC (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩,
          hIVp (mem_sdiff.mp hx).1⟩
    have hadd : (#(I \ univ.biUnion (Φ I)) : ℝ) + (#(univ.biUnion (Φ I)) : ℝ) = #I :=
      mod_cast card_sdiff_add_card_eq_card hSI
    exact mem_biUnion.mpr ⟨Φ I, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        mem_powersetLe.mpr ⟨subset_univ _, hR.2 i⟩, hR⟩,
      mem_biUnion.mpr ⟨μc, hμc, mem_filter.mpr ⟨hVpV, hSI.trans hIVp,
        by linarith [Nat.cast_le (α := ℝ).mpr (card_le_card hsub)]⟩⟩⟩
  have hcell : ∀ R, IsDisjointIncrementTuple L rStar R → ∀ μc ∈ Mf R,
      ∑ Vp ∈ cell R μc, Finset.bernoulliWeight p (univ : Finset V) Vp ≤
        p ^ #(univ.biUnion R) * Real.exp (-(γ ^ 2 / 8) * p * (Fintype.card V : ℝ)) :=
    fun R hRD μc hμc ↦ by
      have h := bernoulliWeight_containerCell_le (V := (univ : Finset V)) (S := univ.biUnion R)
        (C0 := Cf R μc) hα0 hγ0 hγα hp0 hp1 (subset_univ _) (subset_univ _)
        (by rw [card_univ]; exact (hM R hRD).2 μc hμc)
      rw [card_univ] at h
      exact (sum_congr (filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ rfl).le.trans h
  have h2L : (2 : ℝ) ≤ (2 : ℝ) ^ L := by
    simpa using pow_le_pow_right₀ (by norm_num)
      (one_le_containerTreeDepth hr hα0 (by linarith) hK)
  have hθu : C₀ * τ ≤ (2 : ℝ) ^ L * p := by
    nlinarith [(mul_le_mul_of_nonneg_right (le_max_left _ _ : 2 * C₀ ≤ C) hτ0.le).trans hCp]
  have hbw : ∀ Vp : Finset V, 0 ≤ Finset.bernoulliWeight p (univ : Finset V) Vp :=
    Finset.bernoulliWeight_nonneg hp0.le hp1 univ
  rw [largeIsWeakIndepProb_def]
  have hfilt : ∑ Vp ∈ (univ : Finset V).powerset.filter (fun Vp ↦ ∃ I : Finset V,
        H.IsWeakIndep I ∧ I ⊆ Vp ∧
        (α₀ + γ) * p * (Fintype.card V : ℝ) ≤ (#I : ℝ)),
      Finset.bernoulliWeight p univ Vp ≤ ∑ R ∈ D, ∑ μc ∈ Mf R,
        ∑ Vp ∈ cell R μc, Finset.bernoulliWeight p univ Vp :=
    (sum_congr (filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ rfl).le.trans <|
      (sum_le_sum_of_subset_of_nonneg hcov fun Vp _ _ ↦ hbw Vp).trans <|
        (sum_biUnion_le_of_nonneg D _ hbw).trans <|
          sum_le_sum fun R _ ↦ sum_biUnion_le_of_nonneg (Mf R) _ hbw
  exact (hfilt.trans (sum_disjointIncrement_mul_le (fun _ hR ↦ (mem_filter.mp hR).2)
    (mul_pos hC₀ hτ0) hp0.le hθu (Real.exp_nonneg _) (fun R hRD ↦ (hM R hRD).1) hcell)).trans
    (container_prob_exp_mul_le hγ0 hC₀ hτ0 hp0 (le_max_left _ _)
      ((le_max_right _ _).trans (le_max_right _ _)) hCp)

end ContainerCorollaries

/-! ### Under standard Lean axioms, non-vacuity and separation witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- Nontrivial witness for `codegreeFunctional` on `Fin 4`: `K_4` satisfies
`δ(K_4, 1) = 1 / 3` and `0 < δ(K_4, 1) < δ(K_4, 1 / 2)`. -/
theorem exists_nontrivial_codegreeFunctional_witness :
    (complete 2 (Fin 4)).codegreeFunctional 1 = 1 / 3 ∧
      0 < (complete 2 (Fin 4)).codegreeFunctional 1 ∧
      (complete 2 (Fin 4)).codegreeFunctional 1 <
        (complete 2 (Fin 4)).codegreeFunctional (1 / 2) := by
  have hne : (complete 2 (Fin 4)).edges.Nonempty := ⟨{0, 1}, by rw [mem_edges_complete]; decide⟩
  have hstrict := strictAntiOn_codegreeFunctional (H := complete 2 (Fin 4)) le_rfl hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 by norm_num) (by norm_num)
  have hval : (complete 2 (Fin 4)).codegreeFunctional 1 = 1 / 3 := by
    have hedges : #(complete 2 (Fin 4)).edges = 6 := by
      rw [card_edges_complete, Fintype.card_fin]; decide
    have hvmax (v : Fin 4) : (complete 2 (Fin 4)).vertexMaxCodegree 2 v = 1 := by
      refine le_antisymm (((complete 2 (Fin 4)).vertexMaxCodegree_le_maxCodegree 2 v).trans <|
        Finset.sup_le fun T hT ↦ codegree_le_one_of_card_eq _ (mem_powersetCard.mp hT).2) ?_
      have hvw : v ≠ v + 1 := by fin_cases v <;> decide
      have hcodeg : (complete 2 (Fin 4)).codegree {v, v + 1} = 1 := by
        rw [codegree_complete le_rfl (card_pair hvw)]; simp
      exact hcodeg ▸ le_sup (f := (complete 2 (Fin 4)).codegree) (mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hvw⟩, mem_insert_self _ _⟩)
    rw [codegreeFunctional_def, Icc_self, sum_singleton, normalizedCodegreeSum_def,
      mul_avgDegree_eq (by omega) hne, hedges]
    simp only [hvmax, Nat.cast_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]; norm_num
  exact ⟨hval, by linarith, hstrict⟩

/-- Positive and negative witnesses for `IsBalancedSupersaturated` on `Fin 3`:
`complete 2 (Fin 3)` is `(2 / 3, 1, 1)`-balanced supersaturated, while `empty 2 (Fin 3)` is
not. -/
theorem exists_nontrivial_isBalancedSupersaturated_and_not :
    (complete 2 (Fin 3)).IsBalancedSupersaturated (2 / 3) 1 1 ∧
      ¬ (empty 2 (Fin 3)).IsBalancedSupersaturated (2 / 3) 1 1 := by
  refine ⟨fun U hU ↦ ?_, fun h ↦ by
    rcases h univ (by rw [card_univ, Fintype.card_fin]; norm_num) with ⟨_, hHom, hne, _⟩
    exact hne.ne_empty (isHom_empty_right_iff.mp hHom)⟩
  rw [Fintype.card_fin] at hU
  have hlt : 2 < #U := mod_cast (by linarith : (2 : ℝ) < (#U : ℝ))
  have hUcard : Fintype.card U = 3 := by
    rw [Fintype.card_coe]
    have hle : #U ≤ 3 := by simpa [Fintype.card_fin] using card_le_univ U
    omega
  refine ⟨complete 2 U, isHom_complete_right_of_injective Subtype.val_injective,
    by rw [← card_pos, card_edges_complete, hUcard]; decide, fun j hj ↦ ?_⟩
  have havg : (complete 2 U).avgDegree = 2 := by
    rw [avgDegree_def, card_edges_complete, hUcard]; norm_num
  rcases (by rcases mem_Icc.mp hj with ⟨h1, h2⟩; omega : j = 1 ∨ j = 2) with rfl | rfl
  · have hle : (complete 2 U).maxCodegree 1 ≤ 2 := Finset.sup_le fun T hT ↦ by
      rw [codegree_complete (by omega) (mem_powersetCard.mp hT).2, hUcard]; decide
    rw [havg]; norm_num; exact_mod_cast hle
  · have hle : (complete 2 U).maxCodegree 2 ≤ 1 :=
      Finset.sup_le fun T hT ↦ codegree_le_one_of_card_eq _ (mem_powersetCard.mp hT).2
    rw [havg]; norm_num
    linarith [show ((complete 2 U).maxCodegree 2 : ℝ) ≤ 1 by exact_mod_cast hle]

/-- Positive and negative witnesses for `IsDisjointIncrementTuple` on `Fin 3`. -/
theorem exists_nontrivial_isDisjointIncrementTuple_and_not :
    IsDisjointIncrementTuple 2 1 ![(({0} : Finset (Fin 3))), {1}] ∧
      ¬ IsDisjointIncrementTuple 2 1 ![(({0} : Finset (Fin 3))), {0}] :=
  ⟨⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ by fin_cases i <;> simp⟩,
    fun ⟨hdisj, _⟩ ↦ Finset.not_disjoint_iff.mpr ⟨0, by simp, by simp⟩
      (hdisj (by decide : (0 : Fin 2) ≠ 1))⟩

/-- Positive and negative witnesses for `IsFree` on `Fin 3`: `empty 2 (Fin 3)` is `K_2`-free,
whereas `complete 2 (Fin 3)` is not. -/
theorem exists_nontrivial_isFree_and_not :
    let ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)) := {⟨2, complete 2 (Fin 2)⟩}
    (empty 2 (Fin 3)).IsFree ℱ ∧ ¬ (complete 2 (Fin 3)).IsFree ℱ := by
  intro ℱ
  refine ⟨fun F hF hemb ↦ ?_,
    fun hfree ↦ hfree ⟨2, complete 2 (Fin 2)⟩ (Set.mem_singleton _) ?_⟩
  · rcases Set.mem_singleton_iff.mp hF with rfl
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have he := (isEmbed_iff.mp hf).2.image_mem (by rw [mem_edges_complete]; decide :
      ({0, 1} : Finset (Fin 2)) ∈ (complete 2 (Fin 2)).edges)
    rw [edges_empty] at he; exact notMem_empty _ he
  · change (complete 2 (Fin 2)).Embeds (complete 2 (Fin 3))
    exact embeds_iff.mpr ⟨Fin.castLE (by omega),
      isEmbed_iff.mpr ⟨Fin.castLE_injective (by omega),
        isHom_complete_right_of_injective (Fin.castLE_injective (by omega))⟩⟩

end Witnesses

end TauCeti.UniformHypergraph
