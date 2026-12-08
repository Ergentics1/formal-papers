module

public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Data.Nat.Pairing

/-!
# Rosenthal's Lemma and Phillips's Lemma on $c_0$ and $\ell^\infty$

This module establishes Rosenthal's combinatorial set-function lemma on $\mathbb{N}$ and
Phillips's lemma together with the canonical separation between limitedness and almost limitedness
for the unit balls of $c_0 = C_0(\mathbb{N}, \mathbb{R})$ and $\ell^\infty = \mathbb{N} \to_b
\mathbb{R}$ (`lem:blo-pl-dual-modulus`, `lem:blo-pl-rosenthal`, `thm:blo-pl-phillips`):

1. **Dual modulus helpers & `c0ToLinfty`** (`lem:blo-pl-dual-modulus`, reusing
   `BoundedContinuousFunction.instPosSMulMono` and `BoundedContinuousFunction.instSMulPosMono` from
   `LpOrder`):
   - `OrderedDual.abs_ofOrderedDual_apply_le`,
     `OrderedDual.exists_mem_Icc_add_lt_of_inf_eq_zero`,
     `OrderedDual.exists_mem_Icc_lt_of_lt_abs_apply`,
     `OrderedDual.abs_apply_eq_sSup_Icc`.
   - `ZeroAtInftyContinuousMap.toBCFLI` and `BanachLattice.c0ToLinfty`.
2. **Rosenthal's lemma on $\mathcal{P}(\mathbb{N})$** (`lem:blo-pl-rosenthal`):
   - `BanachLattice.exists_infinite_subset_rosenthal`: for uniformly bounded nonnegative finitely
     additive set functions $\mu_n : \mathcal{P}(\mathbb{N}) \to [0, \infty)$, every $\eta > 0$ and
     infinite $\Gamma \subseteq \mathbb{N}$ admit an infinite subset $\Gamma' \subseteq \Gamma$
     with $\mu_k(\Gamma' \setminus \{k\}) < \eta$ for all $k \in \Gamma'$.
3. **Phillips's lemma and unit-ball separations** (`thm:blo-pl-phillips`):
   - `(i)` `BanachLattice.tendsto_tsum_abs_apply_single_of_weakStarNull`,
     `BanachLattice.tendsto_tsum_abs_ofOrderedDual_single_of_isWeakStarNullSeq`,
     `BanachLattice.isLimitedSet_image_toBCF_closedBall`, and
     `BanachLattice.isLimitedOperator_c0ToLinfty`.
   - `(ii)` `BanachLattice.not_isAlmostLimitedSet_closedBall_c0` and
     `BanachLattice.not_hasDualDisjointSchurProperty_c0`.
   - `(iii)` `BoundedContinuousFunction.instHasDualDisjointSchurPropertyNat` and
     `BanachLattice.isAlmostLimitedSet_closedBall_bcf_nat`.

## Main declarations

- `OrderedDual.abs_ofOrderedDual_apply_le`,
  `OrderedDual.exists_mem_Icc_add_lt_of_inf_eq_zero`,
  `OrderedDual.exists_mem_Icc_lt_of_lt_abs_apply`,
  `OrderedDual.abs_apply_eq_sSup_Icc`
- `ZeroAtInftyContinuousMap.toBCFLI`, `BanachLattice.c0ToLinfty`
- `BanachLattice.exists_infinite_subset_rosenthal`
- `BanachLattice.summable_abs_apply_single_toBCF`,
  `BanachLattice.tsum_abs_apply_single_toBCF_le_norm`,
  `BanachLattice.sSup_abs_apply_toBCF_closedBall_eq_tsum`,
  `BanachLattice.tendsto_tsum_abs_apply_single_of_weakStarNull`,
  `BanachLattice.tendsto_tsum_abs_ofOrderedDual_single_of_isWeakStarNullSeq`,
  `BanachLattice.isLimitedSet_image_toBCF_closedBall`,
  `BanachLattice.isLimitedOperator_c0ToLinfty`
- `BanachLattice.not_isAlmostLimitedSet_closedBall_c0`,
  `BanachLattice.not_hasDualDisjointSchurProperty_c0`
- `BoundedContinuousFunction.instHasDualDisjointSchurPropertyNat`,
  `BanachLattice.isAlmostLimitedSet_closedBall_bcf_nat`
-/

@[expose] public section

open Bornology Filter Metric Set Topology
open scoped BoundedContinuousFunction Pointwise ZeroAtInfty

/-! ### 1. Dual Modulus Helpers and `c0ToLinfty` -/

namespace OrderedDual

section DualModulusHelpers

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]
  [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]

/-- Pointwise domination `|φ x| ≤ |φ| |x|` for every `φ : OrderedDual Z` and `x : Z`. -/
theorem abs_ofOrderedDual_apply_le (φ : OrderedDual Z) (x : Z) :
    |ofOrderedDual φ x| ≤ ofOrderedDual |φ| |x| := by
  have hbound (z : Z) : ofOrderedDual φ z ≤ ofOrderedDual |φ| |z| := by
    have h1 : ofOrderedDual φ z⁺ ≤ ofOrderedDual |φ| z⁺ := le_abs_self φ z⁺ (posPart_nonneg z)
    have h2 : -(ofOrderedDual φ z⁻) ≤ ofOrderedDual |φ| z⁻ := by
      simpa using neg_le_abs φ z⁻ (negPart_nonneg z)
    have h3 : ofOrderedDual φ z = ofOrderedDual φ z⁺ - ofOrderedDual φ z⁻ := by
      rw [← map_sub, posPart_sub_negPart]
    have h4 : ofOrderedDual |φ| |z| = ofOrderedDual |φ| z⁺ + ofOrderedDual |φ| z⁻ := by
      rw [← map_add, posPart_add_negPart]
    linarith
  rw [abs_le]
  refine ⟨?_, hbound x⟩
  have hneg := hbound (-x)
  rw [map_neg, abs_neg] at hneg
  linarith

/-- Riesz–Kantorovich infimum witness: if `0 ≤ φ, ψ`, `φ ⊓ ψ = 0`, `0 ≤ u`, and `0 < δ`, there
exists `y ∈ Set.Icc 0 u` with `φ (u - y) + ψ y < δ`. -/
theorem exists_mem_Icc_add_lt_of_inf_eq_zero {φ ψ : OrderedDual Z}
    (hφ : 0 ≤ φ) (hψ : 0 ≤ ψ) (hdisj : φ ⊓ ψ = 0) {u : Z} (hu : 0 ≤ u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ Set.Icc 0 u, ofOrderedDual φ (u - y) + ofOrderedDual ψ y < δ := by
  let fₚ : Z →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (ofOrderedDual φ).toLinearMap
    fun _ hx ↦ nonneg_iff.mp hφ _ hx
  let gₚ : Z →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (ofOrderedDual ψ).toLinearMap
    fun _ hx ↦ nonneg_iff.mp hψ _ hx
  have hsum : φ + ψ = φ ⊔ ψ := by
    rw [← inf_add_sup φ ψ, hdisj, zero_add]
  have hsup_val : ofOrderedDual (φ ⊔ ψ) u = ofOrderedDual φ u + ofOrderedDual ψ u := by
    rw [← hsum, map_add, add_apply]
  have hrk : ofOrderedDual (φ ⊔ ψ) u =
      sSup (PositiveLinearMap.rieszKantorovichSupSet fₚ gₚ u) := by
    rw [sup_eq_rieszKantorovichSup hφ hψ, ofOrderedDual_toOrderedDual,
      StrongDual.rieszKantorovichSup_apply,
      PositiveLinearMap.rieszKantorovichSup_apply_of_nonneg fₚ gₚ hu]
  have hlt : ofOrderedDual φ u + ofOrderedDual ψ u - δ <
      sSup (PositiveLinearMap.rieszKantorovichSupSet fₚ gₚ u) := by
    rw [← hrk, hsup_val]; linarith
  obtain ⟨_, ⟨y, hy0, hyu, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
    (PositiveLinearMap.rieszKantorovichSupSet_nonempty fₚ gₚ hu) hlt
  refine ⟨y, ⟨hy0, hyu⟩, ?_⟩
  change ofOrderedDual φ u + ofOrderedDual ψ u - δ <
    ofOrderedDual φ y + ofOrderedDual ψ (u - y) at hy
  have h1 : ofOrderedDual φ (u - y) = ofOrderedDual φ u - ofOrderedDual φ y := map_sub _ u y
  have h2 : ofOrderedDual ψ (u - y) = ofOrderedDual ψ u - ofOrderedDual ψ y := map_sub _ u y
  linarith

/-- Symmetric-interval witness for the dual modulus: if `0 ≤ u` and `c < |φ| u`, there exists
`w ∈ Set.Icc (-u) u` with `c < φ w`. -/
theorem exists_mem_Icc_lt_of_lt_abs_apply (φ : OrderedDual Z) {u : Z} (hu : 0 ≤ u) {c : ℝ}
    (hc : c < ofOrderedDual |φ| u) : ∃ w ∈ Set.Icc (-u) u, c < ofOrderedDual φ w := by
  let δ : ℝ := (ofOrderedDual |φ| u - c) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hc)
  obtain ⟨y, ⟨hy0, hyu⟩, hy⟩ := exists_mem_Icc_add_lt_of_inf_eq_zero
    (posPart_nonneg φ) (negPart_nonneg φ) (posPart_inf_negPart_eq_zero φ) hu hδ
  refine ⟨y + y - u, ⟨?_, sub_le_iff_le_add.mpr (add_le_add hyu hyu)⟩, ?_⟩
  · simpa only [zero_sub] using sub_le_sub_right (add_nonneg hy0 hy0) u
  · have hφ_split : φ = φ⁺ - φ⁻ := (posPart_sub_negPart φ).symm
    have habs_split : |φ| = φ⁺ + φ⁻ := (posPart_add_negPart φ).symm
    have hw_eq : y + y - u = y - (u - y) := by abel
    have heval : ofOrderedDual φ (y + y - u) =
        ofOrderedDual |φ| u - 2 * (ofOrderedDual φ⁺ (u - y) + ofOrderedDual φ⁻ y) := by
      rw [hw_eq]
      conv_lhs => rw [hφ_split]
      conv_rhs => rw [habs_split]
      have hpu : ofOrderedDual φ⁺ u = ofOrderedDual φ⁺ y + ofOrderedDual φ⁺ (u - y) := by
        rw [← map_add, add_sub_cancel]
      have hnu : ofOrderedDual φ⁻ u = ofOrderedDual φ⁻ y + ofOrderedDual φ⁻ (u - y) := by
        rw [← map_add, add_sub_cancel]
      simp only [map_sub, map_add, sub_apply, add_apply]
      linarith
    rw [heval]
    dsimp [δ] at hy
    linarith

/-- On `0 ≤ u`, `|φ| u = sup_{w ∈ [-u, u]} |φ w|`. -/
theorem abs_apply_eq_sSup_Icc (φ : OrderedDual Z) {u : Z} (hu : 0 ≤ u) :
    ofOrderedDual |φ| u = sSup ((fun w : Z ↦ |ofOrderedDual φ w|) '' Set.Icc (-u) u) := by
  have hne : (Set.Icc (-u) u).Nonempty := ⟨0, neg_nonpos.mpr hu, hu⟩
  have hupper : ∀ w ∈ Set.Icc (-u) u, |ofOrderedDual φ w| ≤ ofOrderedDual |φ| u := fun w hw ↦
    (abs_ofOrderedDual_apply_le φ w).trans
      (nonneg_iff.mp (abs_nonneg φ) (u - |w|) (sub_nonneg.mpr (sup_le hw.2 (neg_le.mp hw.1))) |>
        fun h ↦ by rw [map_sub] at h; linarith)
  have hbdd : BddAbove ((fun w : Z ↦ |ofOrderedDual φ w|) '' Set.Icc (-u) u) :=
    ⟨ofOrderedDual |φ| u, by rintro _ ⟨w, hw, rfl⟩; exact hupper w hw⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (csSup_le (hne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hupper w hw))
  obtain ⟨w, hw, hlt⟩ := exists_mem_Icc_lt_of_lt_abs_apply φ hu (sub_lt_self _ hε)
  have hle : ofOrderedDual φ w ≤ sSup ((fun z : Z ↦ |ofOrderedDual φ z|) '' Set.Icc (-u) u) :=
    (le_abs_self _).trans (le_csSup hbdd ⟨w, hw, rfl⟩)
  linarith

end DualModulusHelpers

end OrderedDual

namespace ZeroAtInftyContinuousMap

/-- Canonical linear isometric embedding `C₀(α, β) →ₗᵢ[𝕜] (α →ᵇ β)` via `toBCF`. -/
def toBCFLI (𝕜 α β : Type*) [TopologicalSpace α] [SeminormedAddCommGroup β]
    [SeminormedRing 𝕜] [Module 𝕜 β] [IsBoundedSMul 𝕜 β] : C₀(α, β) →ₗᵢ[𝕜] (α →ᵇ β) where
  toFun := toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := norm_toBCF_eq_norm

@[simp, grind =]
theorem toBCFLI_apply {𝕜 α β : Type*} [TopologicalSpace α] [SeminormedAddCommGroup β]
    [SeminormedRing 𝕜] [Module 𝕜 β] [IsBoundedSMul 𝕜 β] (f : C₀(α, β)) :
    toBCFLI 𝕜 α β f = f.toBCF := rfl

end ZeroAtInftyContinuousMap

namespace BanachLattice

/-- Canonical continuous linear isometric inclusion `c₀ = C₀(ℕ, ℝ) →L[ℝ] (ℕ →ᵇ ℝ) = ℓ^∞`. -/
noncomputable def c0ToLinfty : C₀(ℕ, ℝ) →L[ℝ] (ℕ →ᵇ ℝ) :=
  (ZeroAtInftyContinuousMap.toBCFLI ℝ ℕ ℝ).toContinuousLinearMap

theorem c0ToLinfty_def :
    c0ToLinfty = (ZeroAtInftyContinuousMap.toBCFLI ℝ ℕ ℝ).toContinuousLinearMap := rfl

@[simp, grind =]
theorem c0ToLinfty_apply (x : C₀(ℕ, ℝ)) : c0ToLinfty x = x.toBCF := rfl

@[simp]
theorem norm_c0ToLinfty_apply (x : C₀(ℕ, ℝ)) : ‖c0ToLinfty x‖ = ‖x‖ :=
  ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

/-! ### 2. Rosenthal's Combinatorial Lemma on `Set ℕ` -/

section RosenthalLemma

/-- **Rosenthal's lemma** on `Set ℕ`: for any sequence `μ : ℕ → Set ℕ → ℝ` of uniformly bounded
nonnegative finitely additive set functions, every `η > 0` and infinite `Γ ⊆ ℕ` admit an infinite
subset `Γ' ⊆ Γ` such that `∀ k ∈ Γ', μ k (Γ' \ {k}) < η`. -/
theorem exists_infinite_subset_rosenthal {μ : ℕ → Set ℕ → ℝ}
    (h_add : ∀ n A B, Disjoint A B → μ n (A ∪ B) = μ n A + μ n B)
    (h_nonneg : ∀ n A, 0 ≤ μ n A)
    (h_bdd : ∃ M ≥ 0, ∀ n A, μ n A ≤ M)
    {η : ℝ} (hη : 0 < η) {Γ : Set ℕ} (hΓ : Γ.Infinite) :
    ∃ Γ' ⊆ Γ, Γ'.Infinite ∧ ∀ k ∈ Γ', μ k (Γ' \ {k}) < η := by
  have h_mono (n : ℕ) {A B : Set ℕ} (hAB : A ⊆ B) : μ n A ≤ μ n B := by
    have hu : A ∪ (B \ A) = B := Set.union_sdiff_cancel hAB
    have hd : Disjoint A (B \ A) := disjoint_sdiff_self_right
    have h := h_add n A (B \ A) hd
    rw [hu] at h
    linarith [h_nonneg n (B \ A)]
  let δ : ℝ := η / 2
  have hδ : 0 < δ := half_pos hη
  have hind : ∀ (m : ℕ), 1 ≤ m → ∀ {S : Set ℕ}, S.Infinite →
      (∃ N : ℕ, ∀ k ∈ S, N ≤ k → μ k (S \ {k}) < (m : ℝ) * δ) →
      ∃ Γ' ⊆ S, Γ'.Infinite ∧ ∀ k ∈ Γ', μ k (Γ' \ {k}) < η := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro S hS ⟨N, hN⟩
      let Γ' : Set ℕ := S \ Set.Iio N
      have hΓ'sub : Γ' ⊆ S := sdiff_subset
      have hΓ'inf : Γ'.Infinite := hS.sdiff (finite_Iio N)
      refine ⟨Γ', hΓ'sub, hΓ'inf, fun k hk ↦ ?_⟩
      have hkS : k ∈ S := hk.1
      have hkN : N ≤ k := not_lt.mp hk.2
      have hsub : Γ' \ {k} ⊆ S \ {k} := sdiff_subset_sdiff_left hΓ'sub
      have hlt := hN k hkS hkN
      rw [Nat.cast_one, one_mul] at hlt
      exact (h_mono k hsub).trans_lt (hlt.trans (half_lt_self hη))
    | succ m _ ih =>
      intro S hS ⟨N, hN⟩
      let S₀ : Set ℕ := S \ Set.Iio N
      have hS₀_sub : S₀ ⊆ S := sdiff_subset
      have hS₀_inf : S₀.Infinite := hS.sdiff (finite_Iio N)
      have hS₀_est : ∀ k ∈ S₀, μ k (S₀ \ {k}) < ((m + 1 : ℕ) : ℝ) * δ := fun k hk ↦
        (h_mono k (sdiff_subset_sdiff_left hS₀_sub)).trans_lt (hN k hk.1 (not_lt.mp hk.2))
      have : Infinite S₀ := hS₀_inf.to_subtype
      let emb : ℕ ↪ S₀ := Infinite.natEmbedding S₀
      let part : ℕ → Set ℕ := fun p ↦ range fun q : ℕ ↦ (emb (Nat.pair p q) : ℕ)
      have hpart_sub (p : ℕ) : part p ⊆ S₀ := by
        rintro _ ⟨q, rfl⟩; exact (emb (Nat.pair p q)).2
      have hpart_inf (p : ℕ) : (part p).Infinite := by
        refine infinite_range_of_injective fun q₁ q₂ hq ↦ ?_
        have heq := emb.injective (Subtype.ext hq)
        exact (Nat.pair_eq_pair.mp heq).2
      have hpart_disj : Pairwise fun p₁ p₂ ↦ Disjoint (part p₁) (part p₂) := fun p₁ p₂ hp ↦
        disjoint_left.mpr fun _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ hp <| by
          have heq := emb.injective (Subtype.ext (h₁.trans h₂.symm))
          exact (Nat.pair_eq_pair.mp heq).1
      by_cases hcase : ∃ p : ℕ, ∃ Np : ℕ, ∀ k ∈ part p, Np ≤ k →
          μ k (part p \ {k}) < (m : ℝ) * δ
      · obtain ⟨p, Np, hp⟩ := hcase
        obtain ⟨Γ', hΓ'sub, hΓ'inf, hΓ'est⟩ := ih (hpart_inf p) ⟨Np, hp⟩
        exact ⟨Γ', hΓ'sub.trans ((hpart_sub p).trans hS₀_sub), hΓ'inf, hΓ'est⟩
      · push Not at hcase
        choose x hx_mem _ hx_ge using fun p : ℕ ↦ hcase p 0
        let Δ : Set ℕ := range x
        have hx_inj : Function.Injective x := fun p₁ p₂ h ↦ by
          by_contra hne
          exact disjoint_left.mp (hpart_disj hne) (hx_mem p₁) (h ▸ hx_mem p₂)
        have hΔ_inf : Δ.Infinite := infinite_range_of_injective hx_inj
        have hΔ_sub : Δ ⊆ S₀ := by rintro _ ⟨p, rfl⟩; exact hpart_sub p (hx_mem p)
        refine ⟨Δ, hΔ_sub.trans hS₀_sub, hΔ_inf, ?_⟩
        rintro _ ⟨p, rfl⟩
        have hdisj_Δ : Disjoint (Δ \ {x p}) (part p \ {x p}) :=
          disjoint_left.mpr fun _ ⟨⟨q, hq⟩, hne⟩ ⟨hmem_p, _⟩ ↦ by
            subst hq
            have hqp : q ≠ p := fun h ↦ hne (congrArg x h)
            exact disjoint_left.mp (hpart_disj hqp) (hx_mem q) hmem_p
        have hunion_sub : (Δ \ {x p}) ∪ (part p \ {x p}) ⊆ S₀ \ {x p} :=
          union_subset (sdiff_subset_sdiff_left hΔ_sub) (sdiff_subset_sdiff_left (hpart_sub p))
        have hsum_le : μ (x p) (Δ \ {x p}) + μ (x p) (part p \ {x p}) <
            ((m + 1 : ℕ) : ℝ) * δ := by
          rw [← h_add (x p) _ _ hdisj_Δ]
          exact (h_mono (x p) hunion_sub).trans_lt (hS₀_est (x p) (hpart_sub p (hx_mem p)))
        have hlt_δ : μ (x p) (Δ \ {x p}) < δ := by
          push_cast at hsum_le
          linarith [hx_ge p]
        exact hlt_δ.trans (half_lt_self hη)
  obtain ⟨M, _, hM⟩ := h_bdd
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (M / δ)
  let m : ℕ := m₀ + 1
  refine hind m (Nat.succ_pos m₀) hΓ ⟨0, fun k _ _ ↦ (hM k (Γ \ {k})).trans_lt ?_⟩
  have h1 : M < (m₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hm₀
  have h2 : (m₀ : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self m₀
  nlinarith

end RosenthalLemma

/-! ### 3. Phillips's Lemma and $c_0$ / $\ell^\infty$ Unit-Ball Separations -/

section BoundedIndicatorHelpers

/-- Bounded indicator function `1_S ∈ ℕ →ᵇ ℝ` of a subset `S ⊆ ℕ`. -/
private noncomputable def indBCF (S : Set ℕ) : ℕ →ᵇ ℝ := by
  classical
  exact BoundedContinuousFunction.mkOfBound
    ⟨fun k ↦ if k ∈ S then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ 1
    fun k j ↦ by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      split_ifs <;> norm_num

private lemma indBCF_apply (S : Set ℕ) (k : ℕ) [Decidable (k ∈ S)] :
    indBCF S k = if k ∈ S then (1 : ℝ) else 0 := by
  unfold indBCF
  simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
  congr

private lemma indBCF_nonneg (S : Set ℕ) : 0 ≤ indBCF S := fun k ↦ by
  classical
  change 0 ≤ indBCF S k
  rw [indBCF_apply]; split_ifs <;> norm_num

private lemma norm_indBCF_le_one (S : Set ℕ) : ‖indBCF S‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun k ↦ ?_
  classical
  rw [indBCF_apply]; split_ifs <;> simp

private lemma indBCF_union {A B : Set ℕ} (h : Disjoint A B) :
    indBCF (A ∪ B) = indBCF A + indBCF B := by
  ext k; classical
  change indBCF (A ∪ B) k = indBCF A k + indBCF B k
  rw [indBCF_apply, indBCF_apply, indBCF_apply]
  by_cases hkA : k ∈ A
  · have hkB : k ∉ B := disjoint_left.mp h hkA
    simp [hkA, hkB]
  · by_cases hkB : k ∈ B <;> simp [hkA, hkB]

private lemma indBCF_diff {A B : Set ℕ} (hBA : B ⊆ A) :
    indBCF (A \ B) = indBCF A - indBCF B := by
  have hu : B ∪ (A \ B) = A := Set.union_sdiff_cancel hBA
  have hd : Disjoint B (A \ B) := disjoint_sdiff_self_right
  have h := indBCF_union hd
  rw [hu] at h
  exact eq_sub_of_add_eq' h.symm

private lemma indBCF_biUnion_le_sum {ι : Type*} (s : Finset ι) (U : ι → Set ℕ) :
    indBCF (⋃ i ∈ s, U i) ≤ ∑ i ∈ s, indBCF (U i) := fun k ↦ by
  classical
  change indBCF (⋃ i ∈ s, U i) k ≤ (∑ i ∈ s, indBCF (U i)) k
  have hsum_apply : (∑ i ∈ s, indBCF (U i)) k = ∑ i ∈ s, indBCF (U i) k := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih => simp [Finset.sum_insert hat, ih]
  rw [indBCF_apply, hsum_apply]
  split_ifs with hk
  · obtain ⟨i, his, hki⟩ := mem_iUnion₂.mp hk
    have h1 : (1 : ℝ) ≤ indBCF (U i) k := by simp [indBCF_apply, hki]
    exact h1.trans (Finset.single_le_sum (f := fun j ↦ indBCF (U j) k)
      (fun j _ ↦ by rw [indBCF_apply]; split_ifs <;> norm_num) his)
  · exact Finset.sum_nonneg fun j _ ↦ by rw [indBCF_apply]; split_ifs <;> norm_num

end BoundedIndicatorHelpers

section PhillipsPartI

/-- Helper constructing the sign-matching finite vector in `B_{c_0}` for `s : Finset ℕ`. -/
private noncomputable def signProbeC0 (f : StrongDual ℝ (ℕ →ᵇ ℝ)) (s : Finset ℕ) : C₀(ℕ, ℝ) :=
  ∑ k ∈ s, ZeroAtInftyContinuousMap.single k
    (if 0 ≤ f (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF then (1 : ℝ) else -1)

private lemma norm_signProbeC0_le_one (f : StrongDual ℝ (ℕ →ᵇ ℝ)) (s : Finset ℕ) :
    ‖signProbeC0 f s‖ ≤ 1 := by
  refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun j ↦ ?_
  unfold signProbeC0
  rw [ZeroAtInftyContinuousMap.sum_single_apply]
  split_ifs <;> simp

private lemma apply_signProbeC0_toBCF (f : StrongDual ℝ (ℕ →ᵇ ℝ)) (s : Finset ℕ) :
    f (signProbeC0 f s).toBCF =
      ∑ k ∈ s, |f (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF| := by
  change (f.comp c0ToLinfty) (signProbeC0 f s) = _
  unfold signProbeC0
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let σk : ℝ := if 0 ≤ f (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF then 1 else -1
  have hsmul : ZeroAtInftyContinuousMap.single k σk =
      σk • ZeroAtInftyContinuousMap.single k (1 : ℝ) :=
    (ZeroAtInftyContinuousMap.smul_single_one k σk).symm
  change (f.comp c0ToLinfty) (ZeroAtInftyContinuousMap.single k σk) = _
  rw [ContinuousLinearMap.comp_apply, hsmul, map_smul, map_smul, c0ToLinfty_apply, smul_eq_mul]
  dsimp [σk]
  split_ifs with hpos
  · rw [one_mul, abs_of_nonneg hpos]
  · rw [neg_one_mul, abs_of_neg (not_le.mp hpos)]

/-- For every `f : StrongDual ℝ (ℕ →ᵇ ℝ)`, the coordinate series `∑_k |f(e_k)|` is summable. -/
theorem summable_abs_apply_single_toBCF (f : StrongDual ℝ (ℕ →ᵇ ℝ)) :
    Summable (fun k : ℕ ↦ |f (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF|) := by
  refine summable_of_sum_le (fun _ ↦ abs_nonneg _) (c := ‖f‖) fun s ↦ ?_
  rw [← apply_signProbeC0_toBCF f s]
  exact (le_abs_self _).trans <| (f.le_opNorm _).trans <|
    mul_le_of_le_one_right (norm_nonneg f)
      (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm.trans_le (norm_signProbeC0_le_one f s))

/-- Norm bound `∑' k, |f(e_k)| ≤ ‖f‖` for every `f : StrongDual ℝ (ℕ →ᵇ ℝ)`. -/
theorem tsum_abs_apply_single_toBCF_le_norm (f : StrongDual ℝ (ℕ →ᵇ ℝ)) :
    (∑' k : ℕ, |f (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF|) ≤ ‖f‖ := by
  refine (summable_abs_apply_single_toBCF f).tsum_le_of_sum_le fun s ↦ ?_
  rw [← apply_signProbeC0_toBCF f s]
  exact (le_abs_self _).trans <| (f.le_opNorm _).trans <|
    mul_le_of_le_one_right (norm_nonneg f)
      (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm.trans_le (norm_signProbeC0_le_one f s))

/-- Exact `ℓ¹` realization of the supremum of `|f|` on `B_{c_0} ⊆ ℓ^∞`. -/
theorem sSup_abs_apply_toBCF_closedBall_eq_tsum (f : StrongDual ℝ (ℕ →ᵇ ℝ)) :
    sSup ((fun y : ℕ →ᵇ ℝ ↦ |f y|) ''
      (ZeroAtInftyContinuousMap.toBCF '' Metric.closedBall (0 : C₀(ℕ, ℝ)) 1)) =
      ∑' k : ℕ, |f (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF| := by
  let B := ZeroAtInftyContinuousMap.toBCF '' Metric.closedBall (0 : C₀(ℕ, ℝ)) 1
  have hB_ne : B.Nonempty :=
    ⟨0, 0, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact zero_le_one), rfl⟩
  have hsum := summable_abs_apply_single_toBCF f
  have hupper : ∀ y ∈ B, |f y| ≤
      ∑' k : ℕ, |f (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF| := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hhas : HasSum (fun k : ℕ ↦ x k * f (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF)
        (f x.toBCF) := by
      simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using
        (ZeroAtInftyContinuousMap.hasSum_smul_single_one x).mapL (f.comp c0ToLinfty)
    have hdom (k : ℕ) : |x k * f (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF| ≤
        |f (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF| := by
      rw [abs_mul]
      have hxk : |x k| ≤ 1 :=
        (Real.norm_eq_abs (x k)).symm.trans_le ((x.norm_coe_le_norm k).trans hx_norm)
      exact mul_le_of_le_one_left (abs_nonneg _) hxk
    rw [← hhas.tsum_eq]
    exact (Real.norm_eq_abs _).symm.trans_le (tsum_of_norm_bounded hsum.hasSum fun k ↦ by
      simpa only [Real.norm_eq_abs] using hdom k)
  have hbdd : BddAbove ((fun y : ℕ →ᵇ ℝ ↦ |f y|) '' B) :=
    ⟨∑' k : ℕ, |f (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF|,
      by rintro _ ⟨y, hy, rfl⟩; exact hupper y hy⟩
  refine le_antisymm (csSup_le (hB_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hupper y hy)) ?_
  refine hsum.tsum_le_of_sum_le fun s ↦ ?_
  have hw₀_mem : (signProbeC0 f s).toBCF ∈ B :=
    ⟨signProbeC0 f s, mem_closedBall_zero_iff.mpr (norm_signProbeC0_le_one f s), rfl⟩
  have hmem_img : |f (signProbeC0 f s).toBCF| ∈ (fun y : ℕ →ᵇ ℝ ↦ |f y|) '' B :=
    ⟨(signProbeC0 f s).toBCF, hw₀_mem, rfl⟩
  exact ((apply_signProbeC0_toBCF f s).symm.trans_le (le_abs_self _)).trans
    (le_csSup hbdd hmem_img)

/-- **Phillips's lemma** (`StrongDual` form): if `f : ℕ → StrongDual ℝ (ℕ →ᵇ ℝ)` is weak*-null on
`ℓ^∞ = ℕ →ᵇ ℝ`, then `∑' k, |f n (e_k)| → 0` as `n → ∞`. -/
theorem tendsto_tsum_abs_apply_single_of_weakStarNull {f : ℕ → StrongDual ℝ (ℕ →ᵇ ℝ)}
    (hf : ∀ x : ℕ →ᵇ ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' k : ℕ, |f n (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF|)
      atTop (𝓝 0) := by
  let e : ℕ → (ℕ →ᵇ ℝ) := fun k ↦ (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hfreq_ε : ∃ᶠ n in atTop, ε ≤ ∑' k : ℕ, |f n (e k)| :=
    hfreq.mono fun n hn ↦ not_lt.mp fun hlt ↦ hn <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (tsum_nonneg fun k ↦ abs_nonneg (f n (e k)))]
      exact hlt
  obtain ⟨ψ, hψ_mono, hψ_est⟩ := extraction_of_frequently_atTop hfreq_ε
  let g : ℕ → StrongDual ℝ (ℕ →ᵇ ℝ) := fun n ↦ f (ψ n)
  have hg_ws (x : ℕ →ᵇ ℝ) : Tendsto (fun n ↦ g n x) atTop (𝓝 0) :=
    (hf x).comp hψ_mono.tendsto_atTop
  have hg_ord_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ OrderedDual.toOrderedDual (g n)) := hg_ws
  obtain ⟨M, hM0, hM⟩ := hg_ord_ws.exists_norm_le
  have hstep (n_prev N_prev : ℕ) :
      ∃ n_next M_next : ℕ, n_prev < n_next ∧ N_prev < M_next ∧
        ε / 2 < ∑ k ∈ Finset.Ico N_prev M_next, |g n_next (e k)| := by
    have hfin_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range N_prev, |g n (e k)|) atTop (𝓝 0) := by
      induction N_prev with
      | zero => simp
      | succ m ihm =>
        simpa only [Finset.sum_range_succ, abs_zero, add_zero] using ihm.add (hg_ws (e m)).abs
    have hev : ∀ᶠ n in atTop, ∑ k ∈ Finset.range N_prev, |g n (e k)| < ε / 4 ∧ n_prev < n :=
      (((Metric.tendsto_nhds.mp hfin_lim) (ε / 4) (by positivity)).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg (g n (e k)))] at hn
        exact hn).and (eventually_gt_atTop n_prev)
    obtain ⟨n_next, hhead, hgt_n⟩ := hev.exists
    have htsum_lim : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, |g n_next (e k)|) atTop
        (𝓝 (∑' k : ℕ, |g n_next (e k)|)) :=
      (summable_abs_apply_single_toBCF (g n_next)).hasSum.tendsto_sum_nat
    have hev_m : ∀ᶠ m in atTop,
        3 * ε / 4 < ∑ k ∈ Finset.range m, |g n_next (e k)| ∧ N_prev < m := by
      have h1 : ∀ᶠ m in atTop,
          |(∑ k ∈ Finset.range m, |g n_next (e k)|) - (∑' k : ℕ, |g n_next (e k)|)| < ε / 4 :=
        ((Metric.tendsto_nhds.mp htsum_lim) (ε / 4) (by positivity)).mono fun m hm ↦ by
          simpa [Real.dist_eq] using hm
      exact (h1.and (eventually_gt_atTop N_prev)).mono fun m ⟨hm, hNm⟩ ↦
        ⟨by linarith [(abs_lt.mp hm).1, hψ_est n_next], hNm⟩
    obtain ⟨M_next, htail, hgt_M⟩ := hev_m.exists
    refine ⟨n_next, M_next, hgt_n, hgt_M, ?_⟩
    have hsplit : ∑ k ∈ Finset.range M_next, |g n_next (e k)| =
        ∑ k ∈ Finset.range N_prev, |g n_next (e k)| +
          ∑ k ∈ Finset.Ico N_prev M_next, |g n_next (e k)| :=
      (Finset.sum_range_add_sum_Ico _ hgt_M.le).symm
    linarith
  choose nxtN nxtM hlt_n hlt_M hIco_gt using hstep
  let pairSeq : ℕ → ℕ × ℕ := Nat.rec (nxtN 0 0, nxtM 0 0) fun _ p ↦ (nxtN p.1 p.2, nxtM p.1 p.2)
  let nSeq : ℕ → ℕ := fun j ↦ (pairSeq j).1
  let bSeq : ℕ → ℕ := fun j ↦ if j = 0 then 0 else (pairSeq (j - 1)).2
  let tSeq : ℕ → ℕ := fun j ↦ (pairSeq j).2
  have hn_strict : StrictMono nSeq := strictMono_nat_of_lt_succ fun j ↦ hlt_n _ _
  have hbt_lt (j : ℕ) : bSeq j < tSeq j := by
    cases j with
    | zero => exact hlt_M 0 0
    | succ j => exact hlt_M (pairSeq j).1 (pairSeq j).2
  have htb_eq (j : ℕ) : tSeq j = bSeq (j + 1) := rfl
  let F : ℕ → Finset ℕ := fun j ↦ Finset.Ico (bSeq j) (tSeq j)
  have hF_gt (j : ℕ) : ε / 2 < ∑ k ∈ F j, |g (nSeq j) (e k)| := by
    cases j with
    | zero => exact hIco_gt 0 0
    | succ j => exact hIco_gt (pairSeq j).1 (pairSeq j).2
  have hb_mono : StrictMono bSeq := strictMono_nat_of_lt_succ fun j ↦ htb_eq j ▸ hbt_lt j
  have hF_disj : Pairwise fun i j ↦ Disjoint (F i : Set ℕ) (F j : Set ℕ) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · refine disjoint_left.mpr fun k hki hkj ↦ ?_
      have hk1 : k < bSeq (i + 1) := htb_eq i ▸ (Finset.mem_Ico.mp hki).2
      have hk2 : bSeq j ≤ k := (Finset.mem_Ico.mp hkj).1
      have hle_ij : bSeq (i + 1) ≤ bSeq j := hb_mono.monotone (Nat.succ_le_of_lt hlt)
      omega
    · exact (hij rfl).elim
    · refine disjoint_left.mpr fun k hki hkj ↦ ?_
      have hk1 : k < bSeq (j + 1) := htb_eq j ▸ (Finset.mem_Ico.mp hkj).2
      have hk2 : bSeq i ≤ k := (Finset.mem_Ico.mp hki).1
      have hle_ji : bSeq (j + 1) ≤ bSeq i := hb_mono.monotone (Nat.succ_le_of_lt hgt)
      omega
  let μ : ℕ → Set ℕ → ℝ := fun j S ↦
    OrderedDual.ofOrderedDual |OrderedDual.toOrderedDual (g (nSeq j))|
      (indBCF (⋃ s ∈ S, (F s : Set ℕ)))
  have hμ_add (j : ℕ) (A B : Set ℕ) (hAB : Disjoint A B) :
      μ j (A ∪ B) = μ j A + μ j B := by
    dsimp [μ]
    rw [biUnion_union, indBCF_union, map_add]
    refine disjoint_left.mpr fun k hkA hkB ↦ ?_
    obtain ⟨a, haA, hka⟩ := mem_iUnion₂.mp hkA
    obtain ⟨b, hbB, hkb⟩ := mem_iUnion₂.mp hkB
    have hab : a ≠ b := by rintro rfl; exact disjoint_left.mp hAB haA hbB
    exact disjoint_left.mp (hF_disj hab) hka hkb
  have hμ_nonneg (j : ℕ) (S : Set ℕ) : 0 ≤ μ j S :=
    OrderedDual.nonneg_iff.mp (abs_nonneg _) _ (indBCF_nonneg _)
  have hμ_bdd : ∃ C ≥ 0, ∀ j S, μ j S ≤ C := ⟨M, hM0, fun j S ↦ by
    dsimp [μ]
    calc OrderedDual.ofOrderedDual |OrderedDual.toOrderedDual (g (nSeq j))| _
        ≤ ‖OrderedDual.toOrderedDual (g (nSeq j))‖ * ‖indBCF (⋃ s ∈ S, (F s : Set ℕ))‖ :=
          OrderedDual.abs_apply_le_norm_mul _ (indBCF_nonneg _)
      _ ≤ M * 1 := mul_le_mul (hM (nSeq j)) (norm_indBCF_le_one _) (norm_nonneg _) hM0
      _ = M := mul_one M⟩
  obtain ⟨Γ', _, hΓ'inf, hΓ'est⟩ := exists_infinite_subset_rosenthal hμ_add hμ_nonneg
    hμ_bdd (by positivity : 0 < ε / 4) infinite_univ
  let σ : ℕ → ℕ → ℝ := fun j k ↦ if 0 ≤ g (nSeq j) (e k) then 1 else -1
  let zFun : ℕ → ℝ := fun k ↦ by
    classical
    exact if h : ∃ s ∈ Γ', k ∈ F s then σ h.choose k else 0
  let z : ℕ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨zFun, continuous_of_discreteTopology⟩ 2 fun k m ↦ by
      classical
      have hz_le (q : ℕ) : |zFun q| ≤ 1 := by
        dsimp [zFun]
        split_ifs with hq
        · dsimp [σ]; split_ifs <;> norm_num
        · norm_num
      rw [ContinuousMap.coe_mk, Real.dist_eq]
      exact (abs_sub (zFun k) (zFun m)).trans (by linarith [hz_le k, hz_le m])
  have hz_big : ∀ j ∈ Γ', ε / 4 < |g (nSeq j) z| := fun j hj ↦ by
    let w : ℕ →ᵇ ℝ := (signProbeC0 (g (nSeq j)) (F j)).toBCF
    have hgw : g (nSeq j) w = ∑ k ∈ F j, |g (nSeq j) (e k)| :=
      apply_signProbeC0_toBCF (g (nSeq j)) (F j)
    have hdiff_le : |z - w| ≤ indBCF (⋃ s ∈ Γ' \ {j}, (F s : Set ℕ)) := fun k ↦ by
      classical
      have hw_apply : w k = if k ∈ F j then σ j k else 0 := by
        change signProbeC0 (g (nSeq j)) (F j) k = _
        unfold signProbeC0
        dsimp [σ, e]
        exact ZeroAtInftyContinuousMap.sum_single_apply _ (F j) k
      change |zFun k - w k| ≤ indBCF (⋃ s ∈ Γ' \ {j}, (F s : Set ℕ)) k
      rw [hw_apply, indBCF_apply]
      by_cases hkj : k ∈ F j
      · have hex : ∃ s ∈ Γ', k ∈ F s := ⟨j, hj, hkj⟩
        have hch : hex.choose = j := by
          by_contra hne
          exact disjoint_left.mp (hF_disj hne) hex.choose_spec.2 hkj
        have hz_val : zFun k = σ j k := by
          dsimp [zFun]; rw [dite_eq_left_of_eq_true (eq_true hex), hch]
        rw [hz_val]
        simp only [hkj, ↓reduceIte, sub_self, abs_zero]
        split_ifs <;> norm_num
      · by_cases hex : ∃ s ∈ Γ', k ∈ F s
        · have ⟨s, hsΓ, hks⟩ := hex
          have hsne : s ≠ j := by rintro rfl; exact hkj hks
          have hmem : k ∈ ⋃ t ∈ Γ' \ {j}, (F t : Set ℕ) :=
            mem_iUnion₂.mpr ⟨s, ⟨hsΓ, hsne⟩, hks⟩
          have hz_val : zFun k = σ hex.choose k := by
            dsimp [zFun]; rw [dite_eq_left_of_eq_true (eq_true hex)]
          rw [hz_val]
          simp only [hkj, hmem, ↓reduceIte, sub_zero]
          dsimp [σ]; split_ifs <;> norm_num
        · have hz_val : zFun k = 0 := by
            dsimp [zFun]; rw [dite_eq_right_of_eq_false (eq_false hex)]
          rw [hz_val]
          simp only [hkj, ↓reduceIte, sub_self, abs_zero]
          split_ifs <;> norm_num
    have hrem : |g (nSeq j) (z - w)| < ε / 4 := by
      have h1 := OrderedDual.abs_ofOrderedDual_apply_le
        (OrderedDual.toOrderedDual (g (nSeq j))) (z - w)
      have h2 : OrderedDual.ofOrderedDual |OrderedDual.toOrderedDual (g (nSeq j))| |z - w| ≤
          μ j (Γ' \ {j}) := by
        have := OrderedDual.nonneg_iff.mp (abs_nonneg (OrderedDual.toOrderedDual (g (nSeq j))))
          _ (sub_nonneg.mpr hdiff_le)
        rw [map_sub] at this; dsimp [μ]; linarith
      exact (h1.trans h2).trans_lt (hΓ'est j hj)
    have hsplit_z : g (nSeq j) z = g (nSeq j) w + g (nSeq j) (z - w) := by
      rw [← map_add, add_sub_cancel]
    rw [abs_lt] at hrem
    have hpos : ε / 4 < g (nSeq j) z := by linarith [hF_gt j, hgw, hrem.1]
    exact hpos.trans_le (le_abs_self _)
  have hlim_z : Tendsto (fun j ↦ g (nSeq j) z) atTop (𝓝 0) :=
    (hg_ws z).comp hn_strict.tendsto_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (((Metric.tendsto_nhds.mp hlim_z) (ε / 4)
    (by positivity)).mono fun j hj ↦ by simpa [Real.dist_eq] using hj)
  obtain ⟨j, hjΓ', hjN⟩ := hΓ'inf.exists_gt N₀
  exact not_lt_of_ge (hN₀ j hjN.le).le (hz_big j hjΓ')

/-- **Phillips's lemma** (`OrderedDual` form): if `f : ℕ → OrderedDual (ℕ →ᵇ ℝ)` is weak*-null,
then `∑' k, |f n (e_k)| → 0` as `n → ∞`. -/
theorem tendsto_tsum_abs_ofOrderedDual_single_of_isWeakStarNullSeq
    {f : ℕ → OrderedDual (ℕ →ᵇ ℝ)} (hf : OrderedDual.IsWeakStarNullSeq f) :
    Tendsto (fun n ↦ ∑' k : ℕ,
      |OrderedDual.ofOrderedDual (f n) (ZeroAtInftyContinuousMap.single k (1 : ℝ)).toBCF|)
      atTop (𝓝 0) :=
  tendsto_tsum_abs_apply_single_of_weakStarNull (f := fun n ↦ OrderedDual.ofOrderedDual (f n)) hf

/-- By Phillips's lemma, the canonical image of `B_{c_0}` in `ℓ^∞ = ℕ →ᵇ ℝ` is a limited set. -/
theorem isLimitedSet_image_toBCF_closedBall :
    IsLimitedSet (ZeroAtInftyContinuousMap.toBCF '' Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) := by
  let B := ZeroAtInftyContinuousMap.toBCF '' Metric.closedBall (0 : C₀(ℕ, ℝ)) 1
  have hB_ne : B.Nonempty :=
    ⟨0, 0, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact zero_le_one), rfl⟩
  have hB_bdd : Bornology.IsBounded B := isBounded_iff_forall_norm_le.mpr ⟨1, by
    rintro _ ⟨x, hx, rfl⟩
    exact ZeroAtInftyContinuousMap.norm_toBCF_eq_norm.trans_le (mem_closedBall_zero_iff.mp hx)⟩
  rw [isLimitedSet_iff_sSup hB_ne]
  refine ⟨hB_bdd, fun f hf ↦ ?_⟩
  dsimp only [B]
  simp_rw [sSup_abs_apply_toBCF_closedBall_eq_tsum]
  exact tendsto_tsum_abs_apply_single_of_weakStarNull hf

/-- The canonical isometric inclusion `c0ToLinfty : C₀(ℕ, ℝ) →L[ℝ] (ℕ →ᵇ ℝ)` is a limited
operator. -/
theorem isLimitedOperator_c0ToLinfty : c0ToLinfty.IsLimitedOperator :=
  isLimitedSet_image_toBCF_closedBall

end PhillipsPartI

section PhillipsPartII

/-- The closed unit ball of `c₀ = C₀(ℕ, ℝ)` is *not* almost limited in `C₀(ℕ, ℝ)` (witnessed by
the disjoint weak*-null coordinate evaluations). -/
theorem not_isAlmostLimitedSet_closedBall_c0 :
    ¬ IsAlmostLimitedSet (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) := by
  intro hal
  let φ : ℕ → OrderedDual C₀(ℕ, ℝ) :=
    fun n ↦ OrderedDual.toOrderedDual (ZeroAtInftyContinuousMap.evalCLM ℝ n)
  have hφ_nonneg (n : ℕ) : 0 ≤ φ n :=
    OrderedDual.nonneg_iff.mpr fun x hx ↦ by simpa [φ] using ZeroAtInftyContinuousMap.le_def.mp hx n
  have hφ_disj : IsDisjointSeq φ := fun m n hmn ↦ by
    change |φ m| ⊓ |φ n| = 0
    rw [abs_of_nonneg (hφ_nonneg m), abs_of_nonneg (hφ_nonneg n)]
    refine le_antisymm (fun u hu ↦ ?_) (le_inf (hφ_nonneg m) (hφ_nonneg n))
    let y : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.single m (u m)
    have hy0 : 0 ≤ y := ZeroAtInftyContinuousMap.le_def.mpr fun k ↦ by
      change 0 ≤ y k
      rw [ZeroAtInftyContinuousMap.single_apply]
      split_ifs with hkm
      · subst hkm; simpa using ZeroAtInftyContinuousMap.le_def.mp hu k
      · exact le_rfl
    have huy0 : 0 ≤ u - y := ZeroAtInftyContinuousMap.le_def.mpr fun k ↦ by
      change 0 ≤ u k - y k
      rw [ZeroAtInftyContinuousMap.single_apply]
      split_ifs with hkm
      · subst hkm; simp
      · have h0 : 0 ≤ u k := by simpa using ZeroAtInftyContinuousMap.le_def.mp hu k
        simpa using h0
    have hsplit : u = y + (u - y) := (add_sub_cancel y u).symm
    have h1 : OrderedDual.ofOrderedDual (φ m ⊓ φ n) y ≤ OrderedDual.ofOrderedDual (φ n) y :=
      (inf_le_right : φ m ⊓ φ n ≤ φ n) y hy0
    have h2 : OrderedDual.ofOrderedDual (φ m ⊓ φ n) (u - y) ≤
        OrderedDual.ofOrderedDual (φ m) (u - y) :=
      (inf_le_left : φ m ⊓ φ n ≤ φ m) (u - y) huy0
    have hyn : OrderedDual.ofOrderedDual (φ n) y = 0 := by
      simp [φ, y, ZeroAtInftyContinuousMap.single_apply, hmn.symm]
    have huym : OrderedDual.ofOrderedDual (φ m) (u - y) = 0 := by
      simp [φ, y]
    calc OrderedDual.ofOrderedDual (φ m ⊓ φ n) u
        = OrderedDual.ofOrderedDual (φ m ⊓ φ n) y +
            OrderedDual.ofOrderedDual (φ m ⊓ φ n) (u - y) := by
          conv_lhs => rw [hsplit]
          exact map_add _ y (u - y)
      _ ≤ 0 + 0 := add_le_add (h1.trans_eq hyn) (h2.trans_eq huym)
      _ = 0 := add_zero 0
  have hφ_ws : OrderedDual.IsWeakStarNullSeq φ := fun x ↦ by
    have hcof := x.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at hcof
    exact hcof.congr fun n ↦ by simp [φ]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hal.2 φ hφ_disj hφ_ws (1 / 2) (by norm_num))
  have hunit : ZeroAtInftyContinuousMap.single N (1 : ℝ) ∈
      Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := by
    rw [mem_closedBall_zero_iff, ZeroAtInftyContinuousMap.norm_single]; norm_num
  have hle := hN N le_rfl _ hunit
  have heval : |OrderedDual.ofOrderedDual (φ N) (ZeroAtInftyContinuousMap.single N (1 : ℝ))| = 1 :=
    by simp [φ]
  linarith

/-- `c₀ = C₀(ℕ, ℝ)` fails the dual disjoint Schur property (`HasDualDisjointSchurProperty`). -/
theorem not_hasDualDisjointSchurProperty_c0 : ¬ HasDualDisjointSchurProperty C₀(ℕ, ℝ) := by
  rw [hasDualDisjointSchurProperty_iff_isAlmostLimitedSet_closedBall]
  exact not_isAlmostLimitedSet_closedBall_c0

end PhillipsPartII

section PhillipsPartIII

/-- Single-step disjoint subset extraction on `ℕ` for a bounded disjoint nonnegative sequence in
`OrderedDual (ℕ →ᵇ ℝ)`. -/
private lemma exists_subset_split_bcf {ν : ℕ → OrderedDual (ℕ →ᵇ ℝ)}
    (hν0 : ∀ n, 0 ≤ ν n) (hν_disj : IsDisjointSeq ν) {M : ℝ}
    (hν_bdd : ∀ n, ‖ν n‖ ≤ M) {Ω I : Set ℕ} (hI : I.Infinite) {α β : ℝ}
    (hβα : β < α) (hΩ_gt : ∀ n ∈ I, α < OrderedDual.ofOrderedDual (ν n) (indBCF Ω)) :
    ∃ (n_star : ℕ) (E_star Ω' I' : Set ℕ),
      n_star ∈ I ∧ E_star ⊆ Ω ∧ Ω' ⊆ Ω ∧ Disjoint E_star Ω' ∧
      I' ⊆ I ∧ (∀ n ∈ I', n_star < n) ∧ I'.Infinite ∧
      β < OrderedDual.ofOrderedDual (ν n_star) (indBCF E_star) ∧
      ∀ n ∈ I', β < OrderedDual.ofOrderedDual (ν n) (indBCF Ω') := by
  have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M / (α - β))
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMN_lt : M / (N : ℝ) < (α - β) / 2 := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : 2 * M < (N₀ : ℝ) * (α - β) := (div_lt_iff₀ hdiff_pos).mp hN₀
    have h2 : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
    nlinarith
  have : Infinite I := hI.to_subtype
  let embI : ℕ ↪ I := Infinite.natEmbedding I
  let idx : Fin N → ℕ := fun r ↦ (embI r).1
  have hidx_mem (r : Fin N) : idx r ∈ I := (embI r).2
  have hidx_inj : Function.Injective idx := fun r s h ↦
    Fin.ext (embI.injective (Subtype.ext h))
  let δ : ℝ := (α - β) / (4 * (N : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hpair (r s : Fin N) : ∃ S : Set ℕ, S ⊆ Ω ∧ (r = s → S = Ω) ∧
      (r ≠ s → OrderedDual.ofOrderedDual (ν (idx r)) (indBCF (Ω \ S)) +
        OrderedDual.ofOrderedDual (ν (idx s)) (indBCF S) < 2 * δ) := by
    by_cases hrs : r = s
    · exact ⟨Ω, Subset.rfl, fun _ ↦ rfl, fun h ↦ (h hrs).elim⟩
    · have hinf0 : ν (idx r) ⊓ ν (idx s) = 0 := by
        have hd := hν_disj (hidx_inj.ne hrs)
        change |ν (idx r)| ⊓ |ν (idx s)| = 0 at hd
        rwa [abs_of_nonneg (hν0 _), abs_of_nonneg (hν0 _)] at hd
      obtain ⟨y, ⟨hy0, hyΩ⟩, hy_lt⟩ := OrderedDual.exists_mem_Icc_add_lt_of_inf_eq_zero
        (hν0 (idx r)) (hν0 (idx s)) hinf0 (indBCF_nonneg Ω) hδ_pos
      let S : Set ℕ := {k ∈ Ω | (1 / 2 : ℝ) < y k}
      have hS_sub : S ⊆ Ω := fun _ hk ↦ hk.1
      have hle_S : indBCF S ≤ (2 : ℝ) • y := fun k ↦ by
        classical
        change indBCF S k ≤ 2 * y k
        rw [indBCF_apply]
        split_ifs with hk
        · linarith [hk.2]
        · have : 0 ≤ y k := hy0 k; linarith
      have hle_diff : indBCF (Ω \ S) ≤ (2 : ℝ) • (indBCF Ω - y) := fun k ↦ by
        classical
        change indBCF (Ω \ S) k ≤ 2 * (indBCF Ω k - y k)
        rw [indBCF_apply, indBCF_apply]
        by_cases hkΩ : k ∈ Ω
        · by_cases hkS : k ∈ S
          · have hnot : k ∉ Ω \ S := fun h ↦ h.2 hkS
            simp only [hnot, hkΩ, ↓reduceIte]
            have h : y k ≤ indBCF Ω k := hyΩ k
            rw [indBCF_apply] at h
            simp only [hkΩ, ↓reduceIte] at h
            linarith
          · have hmem : k ∈ Ω \ S := ⟨hkΩ, hkS⟩
            have hy_le : y k ≤ 1 / 2 := not_lt.mp fun hgt ↦ hkS ⟨hkΩ, hgt⟩
            simp only [hmem, hkΩ, ↓reduceIte]
            linarith
        · have hnot : k ∉ Ω \ S := fun h ↦ hkΩ h.1
          simp only [hnot, hkΩ, ↓reduceIte]
          have h0 : 0 ≤ y k := hy0 k
          have hle0 : y k ≤ 0 := by
            have h : y k ≤ indBCF Ω k := hyΩ k
            rw [indBCF_apply] at h
            simpa only [hkΩ, ↓reduceIte] using h
          linarith
      refine ⟨S, hS_sub, fun h ↦ (hrs h).elim, fun _ ↦ ?_⟩
      have h1 : OrderedDual.ofOrderedDual (ν (idx r)) (indBCF (Ω \ S)) ≤
          2 * OrderedDual.ofOrderedDual (ν (idx r)) (indBCF Ω - y) := by
        have := OrderedDual.nonneg_iff.mp (hν0 (idx r)) _ (sub_nonneg.mpr hle_diff)
        rw [map_sub, map_smul, smul_eq_mul] at this; linarith
      have h2 : OrderedDual.ofOrderedDual (ν (idx s)) (indBCF S) ≤
          2 * OrderedDual.ofOrderedDual (ν (idx s)) y := by
        have := OrderedDual.nonneg_iff.mp (hν0 (idx s)) _ (sub_nonneg.mpr hle_S)
        rw [map_sub, map_smul, smul_eq_mul] at this; linarith
      linarith
  choose S _ hS_diag hS_lt using hpair
  let B : Fin N → Set ℕ := fun r ↦ Ω ∩ ⋂ s : Fin N, S r s
  let A : Fin N → Set ℕ := fun r ↦ B r \ ⋃ s ∈ Finset.univ.filter (· < r), B s
  have hA_sub (r : Fin N) : A r ⊆ Ω := sdiff_subset.trans inter_subset_left
  have hA_disj : Pairwise fun r₁ r₂ ↦ Disjoint (A r₁) (A r₂) := fun r₁ r₂ hne ↦ by
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · refine disjoint_left.mpr fun k hk₁ hk₂ ↦ hk₂.2 ?_
      exact mem_iUnion₂.mpr ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hk₁.1⟩
    · exact (hne rfl).elim
    · refine disjoint_left.mpr fun k hk₁ hk₂ ↦ hk₁.2 ?_
      exact mem_iUnion₂.mpr ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hk₂.1⟩
  have hA_est (r : Fin N) : β < OrderedDual.ofOrderedDual (ν (idx r)) (indBCF (A r)) := by
    have hcov : Ω \ A r ⊆
        (⋃ s ∈ Finset.univ.erase r, Ω \ S r s) ∪ (⋃ s ∈ Finset.univ.erase r, S s r) := by
      intro k ⟨hkΩ, hkA⟩
      by_cases hkB : k ∈ B r
      · have hkU : k ∈ ⋃ s ∈ Finset.univ.filter (· < r), B s :=
          not_not.mp fun hnot ↦ hkA ⟨hkB, hnot⟩
        obtain ⟨s, hs, hkBs⟩ := mem_iUnion₂.mp hkU
        have hsr : s ≠ r := (Finset.mem_filter.mp hs).2.ne
        exact Or.inr (mem_iUnion₂.mpr ⟨s, Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ _⟩,
          mem_iInter.mp hkBs.2 r⟩)
      · have hnot_all : ¬ ∀ s : Fin N, k ∈ S r s := fun hall ↦ hkB ⟨hkΩ, mem_iInter.mpr hall⟩
        push Not at hnot_all
        obtain ⟨s, hks⟩ := hnot_all
        have hsr : s ≠ r := by
          rintro rfl
          exact hks ((hS_diag s s rfl).symm ▸ hkΩ)
        exact Or.inl (mem_iUnion₂.mpr ⟨s, Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ _⟩,
          ⟨hkΩ, hks⟩⟩)
    have hind_le : indBCF (Ω \ A r) ≤
        (∑ s ∈ Finset.univ.erase r, indBCF (Ω \ S r s)) +
          (∑ s ∈ Finset.univ.erase r, indBCF (S s r)) := by
      intro k
      let UL : Set ℕ := ⋃ s ∈ Finset.univ.erase r, Ω \ S r s
      let UR : Set ℕ := ⋃ s ∈ Finset.univ.erase r, S s r
      have hmono : indBCF (Ω \ A r) k ≤ indBCF (UL ∪ UR) k := by
        classical
        rw [indBCF_apply, indBCF_apply]
        split_ifs with h1 h2
        · exact le_rfl
        · exact (h2 (hcov h1)).elim
        · norm_num
        · exact le_rfl
      have hunion_le : indBCF (UL ∪ UR) k ≤ indBCF UL k + indBCF UR k := by
        classical
        rw [indBCF_apply, indBCF_apply, indBCF_apply]
        by_cases hL : k ∈ UL <;> by_cases hR : k ∈ UR
        · have hU : k ∈ UL ∪ UR := Or.inl hL
          simp only [hU, hL, hR, ↓reduceIte]; norm_num
        · have hU : k ∈ UL ∪ UR := Or.inl hL
          simp only [hU, hL, hR, ↓reduceIte]; norm_num
        · have hU : k ∈ UL ∪ UR := Or.inr hR
          simp only [hU, hL, hR, ↓reduceIte]; norm_num
        · have hU : k ∉ UL ∪ UR := fun h ↦ h.elim hL hR
          simp only [hU, hL, hR, ↓reduceIte]; norm_num
      exact hmono.trans (hunion_le.trans (add_le_add
        (indBCF_biUnion_le_sum (Finset.univ.erase r) _ k)
        (indBCF_biUnion_le_sum (Finset.univ.erase r) _ k)))
    have hrem_le : OrderedDual.ofOrderedDual (ν (idx r)) (indBCF (Ω \ A r)) ≤ α - β := by
      have h1 : OrderedDual.ofOrderedDual (ν (idx r)) (indBCF (Ω \ A r)) ≤
          ∑ s ∈ Finset.univ.erase r,
            (OrderedDual.ofOrderedDual (ν (idx r)) (indBCF (Ω \ S r s)) +
              OrderedDual.ofOrderedDual (ν (idx r)) (indBCF (S s r))) := by
        have hpos := OrderedDual.nonneg_iff.mp (hν0 (idx r)) _ (sub_nonneg.mpr hind_le)
        rw [map_sub, map_add, map_sum, map_sum, ← Finset.sum_add_distrib] at hpos
        linarith
      have h2 : ∑ s ∈ Finset.univ.erase r,
          (OrderedDual.ofOrderedDual (ν (idx r)) (indBCF (Ω \ S r s)) +
            OrderedDual.ofOrderedDual (ν (idx r)) (indBCF (S s r))) ≤
          ((Finset.univ.erase r).card : ℝ) * (4 * δ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
        have ha := hS_lt r s hsr.symm
        have hb := hS_lt s r hsr
        have ha0 : 0 ≤ OrderedDual.ofOrderedDual (ν (idx s)) (indBCF (S r s)) :=
          OrderedDual.nonneg_iff.mp (hν0 _) _ (indBCF_nonneg _)
        have hb0 : 0 ≤ OrderedDual.ofOrderedDual (ν (idx s)) (indBCF (Ω \ S s r)) :=
          OrderedDual.nonneg_iff.mp (hν0 _) _ (indBCF_nonneg _)
        linarith
      have hcard : ((Finset.univ.erase r).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
      have h3 : ((Finset.univ.erase r).card : ℝ) * (4 * δ) ≤ α - β := by
        calc ((Finset.univ.erase r).card : ℝ) * (4 * δ)
            ≤ (N : ℝ) * (4 * ((α - β) / (4 * (N : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (α - β) / (N : ℝ) := by field_simp [hN_pos.ne']
          _ ≤ (α - β) / 1 := div_le_div_of_nonneg_left hdiff_pos.le zero_lt_one
              (by exact_mod_cast Nat.succ_pos N₀)
          _ = α - β := div_one _
      exact h1.trans (h2.trans h3)
    have hsplit_Ω : indBCF Ω = indBCF (A r) + indBCF (Ω \ A r) := by
      rw [indBCF_diff (hA_sub r), add_sub_cancel]
    have hΩ_val : OrderedDual.ofOrderedDual (ν (idx r)) (indBCF Ω) =
        OrderedDual.ofOrderedDual (ν (idx r)) (indBCF (A r)) +
          OrderedDual.ofOrderedDual (ν (idx r)) (indBCF (Ω \ A r)) := by
      conv_lhs => rw [hsplit_Ω]
      exact map_add _ _ _
    linarith [hΩ_gt (idx r) (hidx_mem r)]
  have hsum_A (n : ℕ) :
      (∑ r : Fin N, OrderedDual.ofOrderedDual (ν n) (indBCF (A r))) ≤ M := by
    rw [← map_sum]
    have hsum_norm : ‖∑ r : Fin N, indBCF (A r)‖ ≤ 1 := by
      refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun k ↦ ?_
      classical
      have hpt : (∑ r : Fin N, indBCF (A r)) k = ∑ r : Fin N, indBCF (A r) k := by
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty => simp
        | insert a t hat ih => simp [Finset.sum_insert hat, ih]
      rw [hpt]
      by_cases hex : ∃ r : Fin N, k ∈ A r
      · obtain ⟨r₀, hr₀⟩ := hex
        have heq1 : ∑ r : Fin N, indBCF (A r) k = indBCF (A r₀) k :=
          Finset.sum_eq_single r₀
            (fun r _ hne ↦ by
              have hnot : k ∉ A r := disjoint_left.mp (hA_disj hne.symm) hr₀
              simp [indBCF_apply, hnot])
            (fun h ↦ (h (Finset.mem_univ r₀)).elim)
        rw [heq1]; simp [indBCF_apply, hr₀]
      · push Not at hex
        have heq0 : ∑ r : Fin N, indBCF (A r) k = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by simp [indBCF_apply, hex r]
        rw [heq0]; simp
    exact (le_abs_self _).trans <| ((OrderedDual.ofOrderedDual (ν n)).le_opNorm _).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) hsum_norm).trans (hν_bdd n)
  let Bmax : ℕ := Finset.univ.sup idx
  let I₀ : Set ℕ := I \ Set.Iic Bmax
  have hI₀_inf : I₀.Infinite := hI.sdiff (finite_Iic Bmax)
  have hI₀_cov : I₀ ⊆ ⋃ r : Fin N,
      {n ∈ I₀ | OrderedDual.ofOrderedDual (ν n) (indBCF (A r)) ≤ M / (N : ℝ)} := by
    intro n hn
    by_contra hnot
    have hgt_sum : M < ∑ r : Fin N, OrderedDual.ofOrderedDual (ν n) (indBCF (A r)) := by
      have h1 : ∑ _r : Fin N, (M / (N : ℝ)) <
          ∑ r : Fin N, OrderedDual.ofOrderedDual (ν n) (indBCF (A r)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦
          lt_of_not_ge fun hle ↦ hnot (mem_iUnion.mpr ⟨r, hn, hle⟩)
      simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hN_pos.ne'] using h1
    linarith [hsum_A n]
  have hex_inf : ∃ r₀ : Fin N,
      {n ∈ I₀ | OrderedDual.ofOrderedDual (ν n) (indBCF (A r₀)) ≤ M / (N : ℝ)}.Infinite := by
    by_contra hnot_inf
    push Not at hnot_inf
    exact hI₀_inf ((finite_iUnion hnot_inf).subset hI₀_cov)
  obtain ⟨r₀, hr₀_inf⟩ := hex_inf
  let I' : Set ℕ := {n ∈ I₀ | OrderedDual.ofOrderedDual (ν n) (indBCF (A r₀)) ≤ M / (N : ℝ)}
  refine ⟨idx r₀, A r₀, Ω \ A r₀, I', hidx_mem r₀, hA_sub r₀, sdiff_subset,
    disjoint_sdiff_self_right, fun _ hn ↦ hn.1.1, fun n hn ↦ ?_, hr₀_inf, hA_est r₀, fun n hn ↦ ?_⟩
  · have hle_sup : idx r₀ ≤ Bmax := Finset.le_sup (f := idx) (Finset.mem_univ r₀)
    exact hle_sup.trans_lt (not_le.mp hn.1.2)
  · have hsplit_Ω : OrderedDual.ofOrderedDual (ν n) (indBCF Ω) =
        OrderedDual.ofOrderedDual (ν n) (indBCF (A r₀)) +
          OrderedDual.ofOrderedDual (ν n) (indBCF (Ω \ A r₀)) := by
      rw [indBCF_diff (hA_sub r₀), map_sub]; ring
    linarith [hΩ_gt n hn.1.1, hn.2, hMN_lt]

end PhillipsPartIII

end BanachLattice

namespace BoundedContinuousFunction

open BanachLattice

/-- `ℓ^∞ = (ℕ →ᵇ ℝ)` has the dual disjoint Schur property (`HasDualDisjointSchurProperty`). -/
instance instHasDualDisjointSchurPropertyNat :
    HasDualDisjointSchurProperty (ℕ →ᵇ ℝ) where
  tendsto_zero_of_isDisjointSeq_isWeakStarNullSeq f hf_disj hf_ws := by
    by_contra hnot
    rw [tendsto_zero_iff_norm_tendsto_zero] at hnot
    obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let ε₀ : ℝ := ε / 2
    have hε₀ : 0 < ε₀ := half_pos hε
    have hfreq₀ : ∃ᶠ n in atTop, ε₀ < ‖f n‖ := by
      refine hfreq.mono fun n hn ↦ ?_
      have hge : ε ≤ ‖f n‖ := not_lt.mp fun hlt ↦ hn <| hball <| by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; exact hlt
      exact (half_lt_self hε).trans_le hge
    obtain ⟨ψ, hψ_mono, hψ_gt⟩ := extraction_of_frequently_atTop hfreq₀
    let g : ℕ → OrderedDual (ℕ →ᵇ ℝ) := fun n ↦ f (ψ n)
    have hg_disj : IsDisjointSeq g := hf_disj.subseq hψ_mono.injective
    have hg_ws : OrderedDual.IsWeakStarNullSeq g := fun x ↦ (hf_ws x).comp hψ_mono.tendsto_atTop
    obtain ⟨M, hM0, hM⟩ := hg_ws.exists_norm_le
    let ν : ℕ → OrderedDual (ℕ →ᵇ ℝ) := fun n ↦ |g n|
    have hν0 (n : ℕ) : 0 ≤ ν n := abs_nonneg _
    have hν_disj : IsDisjointSeq ν := hg_disj.abs
    have hν_bdd (n : ℕ) : ‖ν n‖ ≤ M := (norm_abs_eq_norm (g n)).trans_le (hM n)
    have hν_univ (n : ℕ) : ε₀ < OrderedDual.ofOrderedDual (ν n) (indBCF univ) := by
      refine (hψ_gt n).trans_le ?_
      rw [← OrderedDual.norm_ofOrderedDual]
      refine ContinuousLinearMap.opNorm_le_bound _
        (OrderedDual.nonneg_iff.mp (hν0 n) _ (indBCF_nonneg univ)) fun x ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hx0 : ‖x‖ = 0
      · obtain rfl : x = 0 := norm_eq_zero.mp hx0; simp
      · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx0
        let u : ℕ →ᵇ ℝ := ‖x‖⁻¹ • x
        have hu_le : |u| ≤ indBCF univ := fun k ↦ by
          classical
          change |u k| ≤ indBCF univ k
          rw [indBCF_apply]
          simp only [mem_univ, ↓reduceIte]
          have hu_norm : ‖u‖ ≤ 1 := by
            dsimp [u]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx0]
          exact (Real.norm_eq_abs (u k)).symm.trans_le ((u.norm_coe_le_norm k).trans hu_norm)
        have h1 : |OrderedDual.ofOrderedDual (g n) u| ≤
            OrderedDual.ofOrderedDual (ν n) (indBCF univ) := by
          have ha := OrderedDual.abs_ofOrderedDual_apply_le (g n) u
          have hb := OrderedDual.nonneg_iff.mp (hν0 n) _ (sub_nonneg.mpr hu_le)
          rw [map_sub] at hb; dsimp [ν]; linarith
        dsimp [u] at h1
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hxpos),
          inv_mul_le_iff₀ hxpos, mul_comm] at h1
        exact h1
    let αSeq : ℕ → ℝ := fun j ↦ ε₀ * (1 / 2 + (1 / 2 : ℝ) ^ (j + 1))
    have hα_lt (j : ℕ) : αSeq (j + 1) < αSeq j := by
      dsimp [αSeq]
      have hpow : (1 / 2 : ℝ) ^ (j + 2) < (1 / 2 : ℝ) ^ (j + 1) :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      nlinarith
    have hα_gt_half (j : ℕ) : ε₀ / 2 < αSeq j := by
      dsimp [αSeq]
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
      nlinarith
    let State (j : ℕ) :=
      {p : Set ℕ × Set ℕ // p.2.Infinite ∧
        ∀ n ∈ p.2, αSeq j < OrderedDual.ofOrderedDual (ν n) (indBCF p.1)}
    let state0 : State 0 := ⟨(univ, univ), infinite_univ, fun n _ ↦ by
      have : αSeq 0 = ε₀ := by dsimp [αSeq]; ring
      rw [this]; exact hν_univ n⟩
    have hnext (j : ℕ) (st : State j) :
        ∃ (n_star : ℕ) (E_star : Set ℕ) (st' : State (j + 1)),
          n_star ∈ st.1.2 ∧ E_star ⊆ st.1.1 ∧ st'.1.1 ⊆ st.1.1 ∧ Disjoint E_star st'.1.1 ∧
          st'.1.2 ⊆ st.1.2 ∧ (∀ n ∈ st'.1.2, n_star < n) ∧
          αSeq (j + 1) < OrderedDual.ofOrderedDual (ν n_star) (indBCF E_star) := by
      obtain ⟨n_star, E_star, Ω', I', hnI, hEΩ, hΩ'Ω, hdisjE, hI'I, hlt_I', hI'inf, hEgt, hΩ'gt⟩ :=
        exists_subset_split_bcf hν0 hν_disj hν_bdd st.2.1 (hα_lt j) st.2.2
      exact ⟨n_star, E_star, ⟨(Ω', I'), hI'inf, hΩ'gt⟩,
        hnI, hEΩ, hΩ'Ω, hdisjE, hI'I, hlt_I', hEgt⟩
    choose nxtIdx nxtSet nxtState hnxt_mem hnxt_Esub hnxt_Ωsub hnxt_disj _ hnxt_lt
      hnxt_gt using hnext
    let stSeq : ∀ j : ℕ, State j := Nat.rec state0 fun j st ↦ nxtState j st
    let nSeq : ℕ → ℕ := fun j ↦ nxtIdx j (stSeq j)
    let ESeq : ℕ → Set ℕ := fun j ↦ nxtSet j (stSeq j)
    have hΩ_antitone : Antitone (fun j ↦ (stSeq j).1.1) :=
      antitone_nat_of_succ_le fun j ↦ hnxt_Ωsub j (stSeq j)
    have hn_strict : StrictMono nSeq := strictMono_nat_of_lt_succ fun j ↦
      hnxt_lt j (stSeq j) (nSeq (j + 1)) (hnxt_mem (j + 1) (stSeq (j + 1)))
    have hE_disj : Pairwise fun i j ↦ Disjoint (ESeq i) (ESeq j) := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hsub : ESeq j ⊆ (stSeq (i + 1)).1.1 :=
          (hnxt_Esub j (stSeq j)).trans (hΩ_antitone (Nat.succ_le_of_lt hlt))
        exact (hnxt_disj i (stSeq i)).mono_right hsub
      · exact (hij rfl).elim
      · have hsub : ESeq i ⊆ (stSeq (j + 1)).1.1 :=
          (hnxt_Esub i (stSeq i)).trans (hΩ_antitone (Nat.succ_le_of_lt hgt))
        exact ((hnxt_disj j (stSeq j)).mono_right hsub).symm
    have hE_gt (j : ℕ) : ε₀ / 2 < OrderedDual.ofOrderedDual (ν (nSeq j)) (indBCF (ESeq j)) :=
      (hα_gt_half (j + 1)).trans (hnxt_gt j (stSeq j))
    choose w hw_Icc hw_gt using fun j : ℕ ↦
      OrderedDual.exists_mem_Icc_lt_of_lt_abs_apply (g (nSeq j)) (indBCF_nonneg (ESeq j)) (hE_gt j)
    let μ : ℕ → Set ℕ → ℝ := fun j S ↦
      OrderedDual.ofOrderedDual (ν (nSeq j)) (indBCF (⋃ s ∈ S, ESeq s))
    have hμ_add (j : ℕ) (A B : Set ℕ) (hAB : Disjoint A B) :
        μ j (A ∪ B) = μ j A + μ j B := by
      dsimp [μ]
      rw [biUnion_union, indBCF_union, map_add]
      refine disjoint_left.mpr fun k hkA hkB ↦ ?_
      obtain ⟨a, haA, hka⟩ := mem_iUnion₂.mp hkA
      obtain ⟨b, hbB, hkb⟩ := mem_iUnion₂.mp hkB
      have hab : a ≠ b := by rintro rfl; exact disjoint_left.mp hAB haA hbB
      exact disjoint_left.mp (hE_disj hab) hka hkb
    have hμ_nonneg (j : ℕ) (S : Set ℕ) : 0 ≤ μ j S :=
      OrderedDual.nonneg_iff.mp (hν0 _) _ (indBCF_nonneg _)
    have hμ_bdd : ∃ C ≥ 0, ∀ j S, μ j S ≤ C := ⟨M, hM0, fun j S ↦
      (le_abs_self _).trans <| ((OrderedDual.ofOrderedDual (ν (nSeq j))).le_opNorm _).trans <|
        (mul_le_of_le_one_right (norm_nonneg _) (norm_indBCF_le_one _)).trans (hν_bdd _)⟩
    obtain ⟨Γ', _, hΓ'inf, hΓ'est⟩ := exists_infinite_subset_rosenthal hμ_add hμ_nonneg
      hμ_bdd (by positivity : 0 < ε₀ / 4) infinite_univ
    let zFun : ℕ → ℝ := fun k ↦ by
      classical
      exact if h : ∃ s ∈ Γ', k ∈ ESeq s then w h.choose k else 0
    have hw_abs_le (j : ℕ) (k : ℕ) : |w j k| ≤ indBCF (ESeq j) k :=
      sup_le ((hw_Icc j).2 k) (neg_le.mp ((hw_Icc j).1 k))
    let z : ℕ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨zFun, continuous_of_discreteTopology⟩ 2 fun k m ↦ by
        classical
        have hz_le (q : ℕ) : |zFun q| ≤ 1 := by
          dsimp [zFun]
          split_ifs with hq
          · exact (hw_abs_le hq.choose q).trans (by rw [indBCF_apply]; split_ifs <;> norm_num)
          · norm_num
        rw [ContinuousMap.coe_mk, Real.dist_eq]
        exact (abs_sub (zFun k) (zFun m)).trans (by linarith [hz_le k, hz_le m])
    have hz_big : ∀ j ∈ Γ', ε₀ / 4 < |OrderedDual.ofOrderedDual (g (nSeq j)) z| := fun j hj ↦ by
      have hdiff_le : |z - w j| ≤ indBCF (⋃ s ∈ Γ' \ {j}, ESeq s) := fun k ↦ by
        classical
        change |zFun k - w j k| ≤ indBCF (⋃ s ∈ Γ' \ {j}, ESeq s) k
        rw [indBCF_apply]
        by_cases hkj : k ∈ ESeq j
        · have hex : ∃ s ∈ Γ', k ∈ ESeq s := ⟨j, hj, hkj⟩
          have hch : hex.choose = j := by
            by_contra hne
            exact disjoint_left.mp (hE_disj hne) hex.choose_spec.2 hkj
          have hz_val : zFun k = w j k := by
            dsimp [zFun]; rw [dite_eq_left_of_eq_true (eq_true hex), hch]
          rw [hz_val, sub_self, abs_zero]
          split_ifs <;> norm_num
        · have hw0 : w j k = 0 := by
            have h := hw_abs_le j k
            rw [indBCF_apply] at h
            simp only [hkj, ↓reduceIte] at h
            exact abs_nonpos_iff.mp h
          rw [hw0, sub_zero]
          by_cases hex : ∃ s ∈ Γ', k ∈ ESeq s
          · have ⟨s, hsΓ, hks⟩ := hex
            have hsne : s ≠ j := by rintro rfl; exact hkj hks
            have hmem : k ∈ ⋃ t ∈ Γ' \ {j}, ESeq t :=
              mem_iUnion₂.mpr ⟨s, ⟨hsΓ, hsne⟩, hks⟩
            have hz_val : zFun k = w hex.choose k := by
              dsimp [zFun]; rw [dite_eq_left_of_eq_true (eq_true hex)]
            rw [hz_val]
            simp only [hmem, ↓reduceIte]
            exact (hw_abs_le hex.choose k).trans (by rw [indBCF_apply]; split_ifs <;> norm_num)
          · have hz_val : zFun k = 0 := by
              dsimp [zFun]; rw [dite_eq_right_of_eq_false (eq_false hex)]
            rw [hz_val, abs_zero]
            split_ifs <;> norm_num
      have hrem : |OrderedDual.ofOrderedDual (g (nSeq j)) (z - w j)| < ε₀ / 4 := by
        have h1 := OrderedDual.abs_ofOrderedDual_apply_le (g (nSeq j)) (z - w j)
        have h2 : OrderedDual.ofOrderedDual (ν (nSeq j)) |z - w j| ≤ μ j (Γ' \ {j}) := by
          have := OrderedDual.nonneg_iff.mp (hν0 (nSeq j)) _ (sub_nonneg.mpr hdiff_le)
          rw [map_sub] at this; dsimp [μ]; linarith
        exact (h1.trans h2).trans_lt (hΓ'est j hj)
      have hsplit_z : OrderedDual.ofOrderedDual (g (nSeq j)) z =
          OrderedDual.ofOrderedDual (g (nSeq j)) (w j) +
            OrderedDual.ofOrderedDual (g (nSeq j)) (z - w j) := by
        rw [← map_add, add_sub_cancel]
      rw [abs_lt] at hrem
      have hpos : ε₀ / 4 < OrderedDual.ofOrderedDual (g (nSeq j)) z := by
        linarith [hw_gt j, hrem.1]
      exact hpos.trans_le (le_abs_self _)
    have hlim_z : Tendsto (fun j ↦ OrderedDual.ofOrderedDual (g (nSeq j)) z) atTop (𝓝 0) :=
      (hg_ws z).comp hn_strict.tendsto_atTop
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (((Metric.tendsto_nhds.mp hlim_z) (ε₀ / 4)
      (by positivity)).mono fun j hj ↦ by simpa [Real.dist_eq] using hj)
    obtain ⟨j, hjΓ', hjN⟩ := hΓ'inf.exists_gt N₁
    exact not_lt_of_ge (hN₁ j hjN.le).le (hz_big j hjΓ')

end BoundedContinuousFunction

namespace BanachLattice

section PhillipsPartIII

/-- The closed unit ball of `ℓ^∞ = (ℕ →ᵇ ℝ)` is almost limited in `ℕ →ᵇ ℝ`. -/
theorem isAlmostLimitedSet_closedBall_bcf_nat :
    IsAlmostLimitedSet (Metric.closedBall (0 : ℕ →ᵇ ℝ) 1) :=
  (hasDualDisjointSchurProperty_iff_isAlmostLimitedSet_closedBall (ℕ →ᵇ ℝ)).mp inferInstance

end PhillipsPartIII

end BanachLattice

end
