module

public import PaperLib.Combinatorics.Hypergraph.TuranDensity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Balanced Supersaturation and Enumeration of Sparse `F`-Free Hypergraphs

This module proves **Ferber–McKinley–Samotij (2020), Theorem 9** (*Supersaturated sparse graphs
and hypergraphs*, IMRN 2020, 378–402) in Lean under standard Lean axioms over
`TauCeti.UniformHypergraph`:

1. **Maximum `d`-density `maxUniformDensity`**:
   `m_d(F) = max_{S ⊆ F.edges, 2 ≤ #S} (#S - 1) / (#(S.biUnion id) - d)` (equal to `0` when
   `#F.edges < 2`), together with `maxUniformDensity_def`, `maxUniformDensity_pos`,
   `div_le_maxUniformDensity`, `maxUniformDensity_le`, `le_card_biUnion_of_subset_edges`,
   `maxUniformDensity_mapEquiv`, and `Iso.maxUniformDensity_eq`.
2. **Record-breaking / smooth scales (`exists_frequently_record_singleTuranNumber`)**:
   if `c₀ * n ^ (γ + ε) ≤ ex(n, F)` eventually (`0 < γ`, `0 < ε`, `0 < c₀`), then infinitely many
   scales `n` simultaneously exceed any threshold `B * n ^ γ` and satisfy
   `ex(m, F) ≤ ex(n, F) * (m / n) ^ γ` for all `1 ≤ m ≤ n`.
3. **Balanced supersaturation (`exists_balanced_copy_hypergraph`)**:
   at any sufficiently large record-breaking scale `n` and for any `d`-uniform hypergraph `G` on
   `Fin n` with `#G.edges ≥ 2 ^ (d + 2) * ex(n, F)`, a greedy maximal copy-hypergraph `ℋ` on
   `↥G.edges` is `(2 ^ (#F.edges + d + 2), τ)`-codegree bounded, nonempty, and encodes all
   `F`-free subhypergraphs of `G` as weak independent sets.
4. **Main enumeration (`exists_frequently_card_freeHypergraphs_le_two_pow_singleTuranNumber`)**:
   applying `TauCeti.UniformHypergraph.exists_container_family` and strong induction on `#G.edges`
   with an energy potential yields a constant `C > 0` such that infinitely many `n` satisfy
   `#Free_d(F, n) ≤ 2 ^ (C * ex(n, F))`.
5. **Concrete witness**: `maxUniformDensity` on the `2`-edge path `{{0, 1}, {1, 2}}` on `Fin 3`
   equals `1`.

## Main declarations

- `TauCeti.UniformHypergraph.maxUniformDensity`, `maxUniformDensity_def`,
  `maxUniformDensity_pos`, `div_le_maxUniformDensity`, `maxUniformDensity_le`,
  `le_card_biUnion_of_subset_edges`, `maxUniformDensity_mapEquiv`, `Iso.maxUniformDensity_eq`
- `TauCeti.UniformHypergraph.exists_frequently_record_singleTuranNumber`
- `TauCeti.UniformHypergraph.exists_balanced_copy_hypergraph`
- `TauCeti.UniformHypergraph.exists_frequently_card_freeHypergraphs_le_two_pow_singleTuranNumber`
- `TauCeti.UniformHypergraph.twoEdgePathFin3`, `maxUniformDensity_twoEdgePathFin3`
-/

public section

open Finset Filter

namespace TauCeti.UniformHypergraph

/-! ### 1. Maximum `d`-density `maxUniformDensity` -/

section MaxUniformDensity

variable {d : ℕ} {U W : Type*}

private lemma d_lt_card_biUnion [DecidableEq W] {F : UniformHypergraph d W}
    {S : Finset (Finset W)} (hS : S ⊆ F.edges) (hcard : 2 ≤ #S) : d < #(S.biUnion id) := by
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp (by omega : 1 < #S)
  have hc₁ : #e₁ = d := F.edge_card e₁ (hS he₁)
  have hc₂ : #e₂ = d := F.edge_card e₂ (hS he₂)
  have hnot_sub : ¬ e₂ ⊆ e₁ := fun h ↦ hne (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨v, hv₂, hv₁⟩ := not_subset.mp hnot_sub
  have hins : insert v e₁ ⊆ S.biUnion id := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx₁
    · exact mem_biUnion.mpr ⟨e₂, he₂, hv₂⟩
    · exact mem_biUnion.mpr ⟨e₁, he₁, hx₁⟩
  calc d < d + 1 := Nat.lt_succ_self d
    _ = #(insert v e₁) := by rw [card_insert_of_notMem hv₁, hc₁]
    _ ≤ #(S.biUnion id) := card_le_card hins

/-- The maximum `d`-density
`m_d(F) = max_{S ⊆ F.edges, 2 ≤ #S} (#S - 1) / (#(S.biUnion id) - d)` of a `d`-uniform
hypergraph `F`, returning `0` when `#F.edges < 2`. -/
noncomputable def maxUniformDensity [DecidableEq W] (F : UniformHypergraph d W) : ℝ :=
  if h : (F.edges.powerset.filter (2 ≤ #·)).Nonempty then
    ((F.edges.powerset.filter (2 ≤ #·)).image fun S ↦
      ((#S - 1 : ℕ) : ℝ) / ((#(S.biUnion id) - d : ℕ) : ℝ)).max' (h.image _)
  else 0

/-- Definitional equality unfolding `F.maxUniformDensity`. -/
lemma maxUniformDensity_def [DecidableEq W] (F : UniformHypergraph d W) :
    F.maxUniformDensity =
      if h : (F.edges.powerset.filter (2 ≤ #·)).Nonempty then
        ((F.edges.powerset.filter (2 ≤ #·)).image fun S ↦
          ((#S - 1 : ℕ) : ℝ) / ((#(S.biUnion id) - d : ℕ) : ℝ)).max' (h.image _)
      else 0 := by rfl

/-- Any subcollection `S ⊆ F.edges` with `2 ≤ #S` satisfies
`(#S - 1) / (#(S.biUnion id) - d) ≤ F.maxUniformDensity`. -/
theorem div_le_maxUniformDensity [DecidableEq W] {F : UniformHypergraph d W}
    {S : Finset (Finset W)} (hS : S ⊆ F.edges) (hcard : 2 ≤ #S) :
    ((#S - 1 : ℕ) : ℝ) / ((#(S.biUnion id) - d : ℕ) : ℝ) ≤ F.maxUniformDensity := by
  have hmem : S ∈ F.edges.powerset.filter (2 ≤ #·) :=
    mem_filter.mpr ⟨mem_powerset.mpr hS, hcard⟩
  have hne : (F.edges.powerset.filter (2 ≤ #·)).Nonempty := ⟨S, hmem⟩
  rw [maxUniformDensity_def, dite_eq_left hne]
  exact le_max' (s := (F.edges.powerset.filter (2 ≤ #·)).image fun S ↦
    ((#S - 1 : ℕ) : ℝ) / ((#(S.biUnion id) - d : ℕ) : ℝ)) _ (mem_image_of_mem _ hmem)

/-- If `0 ≤ M` and every `S ⊆ F.edges` with `2 ≤ #S` satisfies
`(#S - 1) / (#(S.biUnion id) - d) ≤ M`, then `F.maxUniformDensity ≤ M`. -/
theorem maxUniformDensity_le [DecidableEq W] {F : UniformHypergraph d W} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ S ⊆ F.edges, 2 ≤ #S →
      ((#S - 1 : ℕ) : ℝ) / ((#(S.biUnion id) - d : ℕ) : ℝ) ≤ M) :
    F.maxUniformDensity ≤ M := by
  rw [maxUniformDensity_def]
  split_ifs with hne
  · refine max'_le _ (hne.image _) M fun x hx ↦ ?_
    rcases mem_image.mp hx with ⟨S, hS, rfl⟩
    rcases mem_filter.mp hS with ⟨hSpow, hScard⟩
    exact h S (mem_powerset.mp hSpow) hScard
  · exact hM

/-- A `d`-uniform hypergraph with `2 ≤ #F.edges` has strictly positive `maxUniformDensity`. -/
theorem maxUniformDensity_pos [DecidableEq W] {F : UniformHypergraph d W}
    (hF : 2 ≤ #F.edges) : 0 < F.maxUniformDensity := by
  have hlt := d_lt_card_biUnion (F := F) Subset.rfl hF
  have hnum : (0 : ℝ) < ((#F.edges - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : (0 : ℝ) < ((#(F.edges.biUnion id) - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (div_pos hnum hden).trans_le (div_le_maxUniformDensity Subset.rfl hF)

/-- Vertex-span lower bound for any nonempty subset of edges of `F` (`2 ≤ #F.edges`):
`(d : ℝ) + (#S - 1) / F.maxUniformDensity ≤ #(S.biUnion id)`. -/
theorem le_card_biUnion_of_subset_edges [DecidableEq W] {F : UniformHypergraph d W}
    (hF : 2 ≤ #F.edges) {S : Finset (Finset W)} (hS : S ⊆ F.edges) (hcard : 1 ≤ #S) :
    (d : ℝ) + ((#S - 1 : ℕ) : ℝ) / F.maxUniformDensity ≤ (#(S.biUnion id) : ℝ) := by
  rcases Nat.eq_or_lt_of_le hcard with h1 | hgt
  · rcases card_eq_one.mp h1.symm with ⟨e, rfl⟩
    simp [← F.edge_card e (hS (mem_singleton_self e))]
  · have hmpos : 0 < F.maxUniformDensity := maxUniformDensity_pos hF
    have hlt := d_lt_card_biUnion hS (by omega)
    have hden : (0 : ℝ) < ((#(S.biUnion id) - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv := div_le_maxUniformDensity hS (by omega)
    have hle : ((#S - 1 : ℕ) : ℝ) / F.maxUniformDensity ≤ ((#(S.biUnion id) - d : ℕ) : ℝ) :=
      (div_le_iff₀ hmpos).mpr <| by
        calc ((#S - 1 : ℕ) : ℝ)
            = (((#S - 1 : ℕ) : ℝ) / ((#(S.biUnion id) - d : ℕ) : ℝ)) *
                ((#(S.biUnion id) - d : ℕ) : ℝ) := (div_mul_cancel₀ _ hden.ne').symm
          _ ≤ F.maxUniformDensity * ((#(S.biUnion id) - d : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hdiv hden.le
          _ = ((#(S.biUnion id) - d : ℕ) : ℝ) * F.maxUniformDensity := mul_comm _ _
    have hcast : ((#(S.biUnion id) - d : ℕ) : ℝ) = (#(S.biUnion id) : ℝ) - (d : ℝ) :=
      Nat.cast_sub (by omega)
    linarith

private lemma maxUniformDensity_nonneg [DecidableEq W] (F : UniformHypergraph d W) :
    0 ≤ F.maxUniformDensity := by
  rw [maxUniformDensity_def]; split_ifs with hne
  · rcases hne with ⟨S, hS⟩; exact le_trans (by positivity) (le_max' _ _ (mem_image_of_mem _ hS))
  · exact le_rfl

/-- Pushing forward along an equivalence `φ : U ≃ W` preserves `maxUniformDensity`. -/
@[simp] theorem maxUniformDensity_mapEquiv [DecidableEq U] [DecidableEq W]
    (φ : U ≃ W) (F : UniformHypergraph d U) :
    (F.mapEquiv φ).maxUniformDensity = F.maxUniformDensity := by
  let push : Finset U → Finset W := fun e ↦ e.map φ.toEmbedding
  let pull : Finset W → Finset U := fun e ↦ e.map φ.symm.toEmbedding
  have hpush_pull (e : Finset W) : push (pull e) = e := by ext w; simp [push, pull]
  have hbi_eq (S : Finset (Finset U)) :
      ((S.image push).biUnion id) = (S.biUnion id).map φ.toEmbedding := by
    ext w; simp only [mem_biUnion, mem_image, id_eq, Finset.mem_map]
    exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hw⟩ ↦
        let ⟨u, hu, huw⟩ := Finset.mem_map.mp hw; ⟨u, ⟨e, he, hu⟩, huw⟩,
      fun ⟨u, ⟨e, he, hu⟩, huw⟩ ↦ ⟨push e, ⟨e, he, rfl⟩, Finset.mem_map.mpr ⟨u, hu, huw⟩⟩⟩
  refine le_antisymm ?_ ?_
  · refine maxUniformDensity_le F.maxUniformDensity_nonneg fun T hT hT2 ↦ ?_
    have hpull_mem : T.image pull ⊆ F.edges := fun _ he ↦ by
      rcases mem_image.mp he with ⟨e, heT, rfl⟩; exact mem_mapEquiv_edges_iff.mp (hT heT)
    have hcard : #(T.image pull) = #T :=
      card_image_of_injective T (Finset.mapEmbedding φ.symm.toEmbedding).injective
    have hT_eq : (T.image pull).image push = T := by
      ext e; simp only [mem_image]
      exact ⟨fun ⟨_, ⟨e', he', rfl⟩, hEq⟩ ↦ hEq ▸ (hpush_pull e').symm ▸ he',
        fun he ↦ ⟨pull e, ⟨e, he, rfl⟩, hpush_pull e⟩⟩
    have hbi : #((T.image pull).biUnion id) = #(T.biUnion id) := by
      rw [← card_map φ.toEmbedding, ← hbi_eq, hT_eq]
    rw [← hcard, ← hbi]; exact div_le_maxUniformDensity hpull_mem (by omega)
  · refine maxUniformDensity_le (F.mapEquiv φ).maxUniformDensity_nonneg fun S hS hS2 ↦ ?_
    have hpush_mem : S.image push ⊆ (F.mapEquiv φ).edges := fun _ he ↦ by
      rcases mem_image.mp he with ⟨e, heS, rfl⟩; exact map_mem_mapEquiv_edges_iff.mpr (hS heS)
    have hcard : #(S.image push) = #S :=
      card_image_of_injective S (Finset.mapEmbedding φ.toEmbedding).injective
    have hbi : #((S.image push).biUnion id) = #(S.biUnion id) := by rw [hbi_eq, card_map]
    rw [← hcard, ← hbi]; exact div_le_maxUniformDensity hpush_mem (by omega)

/-- Isomorphic `d`-uniform hypergraphs have equal `maxUniformDensity`. -/
theorem Iso.maxUniformDensity_eq [DecidableEq U] [DecidableEq W]
    {F₁ : UniformHypergraph d U} {F₂ : UniformHypergraph d W} (φ : F₁.Iso F₂) :
    F₁.maxUniformDensity = F₂.maxUniformDensity := by
  rw [← φ.mapEquiv_eq, maxUniformDensity_mapEquiv]

end MaxUniformDensity

/-! ### 2. Record-breaking scales for `singleTuranNumber` -/

section RecordScales

/-- **Record-breaking / smooth scales lemma**: if `c₀ * n ^ (γ + ε) ≤ singleTuranNumber F n` for
all sufficiently large `n` (`0 < γ`, `0 < ε`, `0 < c₀`), then for every `N₀ : ℕ` and `B : ℝ`
there exists `n ≥ N₀` satisfying both `B * n ^ γ ≤ singleTuranNumber F n` and
`singleTuranNumber F m ≤ singleTuranNumber F n * (m / n) ^ γ` for all `1 ≤ m ≤ n`. -/
theorem exists_frequently_record_singleTuranNumber {d : ℕ} {W : Type*} [Fintype W]
    (F : UniformHypergraph d W) {γ ε c₀ : ℝ} (_hγ : 0 < γ) (hε : 0 < ε) (hc₀ : 0 < c₀)
    (hbound : ∀ᶠ n : ℕ in atTop,
      c₀ * (n : ℝ) ^ (γ + ε) ≤ (singleTuranNumber F n : ℝ)) :
    ∀ (N₀ : ℕ) (B : ℝ), ∃ n ≥ N₀, 1 ≤ n ∧
      B * (n : ℝ) ^ γ ≤ (singleTuranNumber F n : ℝ) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ n →
        (singleTuranNumber F m : ℝ) ≤ (singleTuranNumber F n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ γ := by
  intro N₀ B
  let g : ℕ → ℝ := fun n ↦ (singleTuranNumber F n : ℝ) / (n : ℝ) ^ γ
  let Mprev : ℝ :=
    if h : 1 ≤ N₀ then max B ((Icc 1 N₀).sup' ⟨1, mem_Icc.mpr ⟨le_rfl, h⟩⟩ g) else max B 0
  have hMprev_B : B ≤ Mprev := by dsimp only [Mprev]; split_ifs <;> exact le_max_left _ _
  have hMprev_le : ∀ m : ℕ, 1 ≤ m → m ≤ N₀ → g m ≤ Mprev := fun m hm1 hmN ↦ by
    have hN1 : 1 ≤ N₀ := hm1.trans hmN; dsimp only [Mprev]; rw [dite_eq_left hN1]
    exact le_trans (le_sup' g (mem_Icc.mpr ⟨hm1, hmN⟩)) (le_max_right _ _)
  have htend : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε |>.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₀
  rcases eventually_atTop.mp (hbound.and (htend.eventually_gt_atTop Mprev)) with ⟨K, hK⟩
  let N₁ : ℕ := max (max N₀ 1) K
  have hN₁_pos : 1 ≤ N₁ := (le_max_right N₀ 1).trans (le_max_left _ _)
  have hN₁_real_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁_pos
  rcases hK N₁ (le_max_right _ _) with ⟨hbd₁, hgt₁⟩
  have hg_N₁ : Mprev < g N₁ := by
    have hpow := Real.rpow_add hN₁_real_pos γ ε
    have hmul : c₀ * (N₁ : ℝ) ^ ε * (N₁ : ℝ) ^ γ ≤ (singleTuranNumber F N₁ : ℝ) := by
      linarith [hbd₁, show c₀ * (N₁ : ℝ) ^ (γ + ε) = c₀ * (N₁ : ℝ) ^ ε * (N₁ : ℝ) ^ γ by
        rw [hpow]; ring]
    exact lt_of_lt_of_le hgt₁ ((le_div_iff₀ (Real.rpow_pos_of_pos hN₁_real_pos γ)).mpr hmul)
  obtain ⟨n, hn_mem, hn_max⟩ :=
    exists_max_image (Icc 1 N₁) g ⟨N₁, mem_Icc.mpr ⟨hN₁_pos, le_rfl⟩⟩
  rcases mem_Icc.mp hn_mem with ⟨hn1, hnN₁⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hgn_gt : Mprev < g n := lt_of_lt_of_le hg_N₁ (hn_max N₁ (mem_Icc.mpr ⟨hN₁_pos, le_rfl⟩))
  have hn_ge_N₀ : N₀ ≤ n := by
    by_contra! hlt; exact absurd hgn_gt (not_lt_of_ge (hMprev_le n hn1 hlt.le))
  refine ⟨n, hn_ge_N₀, hn1, ?_, fun m hm1 hmn ↦ ?_⟩
  · exact (le_div_iff₀ (Real.rpow_pos_of_pos hn_pos γ)).mp (hMprev_B.trans hgn_gt.le)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hgm : g m ≤ g n := hn_max m (mem_Icc.mpr ⟨hm1, hmn.trans hnN₁⟩)
    rw [Real.div_rpow hm_pos.le hn_pos.le γ]
    calc (singleTuranNumber F m : ℝ)
        = g m * (m : ℝ) ^ γ := (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm_pos γ).ne').symm
      _ ≤ g n * (m : ℝ) ^ γ := mul_le_mul_of_nonneg_right hgm (Real.rpow_pos_of_pos hm_pos γ).le
      _ = (singleTuranNumber F n : ℝ) * ((m : ℝ) ^ γ / (n : ℝ) ^ γ) := by dsimp only [g]; ring

end RecordScales

/-! ### 3. Balanced supersaturation copy-hypergraph -/

section BalancedCopyHypergraph

private lemma pow_le_two_pow_mul_choose_div_choose {m n d : ℕ}
    (hdm : 2 * d ≤ m) (hmn : m ≤ n) :
    ((m : ℝ) / (n : ℝ)) ^ d ≤ (2 : ℝ) ^ d * ((m.choose d : ℝ) / (n.choose d : ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0; have : m = 0 := by omega
    subst this; have : d = 0 := by omega
    subst this; simp
  have hnat : m ^ d * n.descFactorial d ≤ 2 ^ d * (m.descFactorial d * n ^ d) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    calc m ^ d * ∏ i ∈ range d, (n - i)
        ≤ m ^ d * ∏ _i ∈ range d, n :=
          Nat.mul_le_mul_left _ (Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _)
      _ = (∏ _i ∈ range d, m) * n ^ d := by simp [prod_const, card_range]
      _ ≤ (∏ i ∈ range d, (2 * (m - i))) * n ^ d :=
          Nat.mul_le_mul_right _ (Finset.prod_le_prod fun i hi ↦ by
            have hlt : i < d := mem_range.mp hi; omega)
      _ = 2 ^ d * ((∏ i ∈ range d, (m - i)) * n ^ d) := by
          rw [prod_mul_distrib, prod_const, card_range]; ring
  have hreal : (m : ℝ) ^ d * (n.descFactorial d : ℝ) ≤
      (2 : ℝ) ^ d * ((m.descFactorial d : ℝ) * (n : ℝ) ^ d) := by exact_mod_cast hnat
  have hch_n : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hreal
  push_cast at hreal
  have hcancel : (m : ℝ) ^ d * (n.choose d : ℝ) ≤ (2 : ℝ) ^ d * (m.choose d : ℝ) * (n : ℝ) ^ d :=
    le_of_mul_le_mul_left (by linarith :
      (d.factorial : ℝ) * ((m : ℝ) ^ d * (n.choose d : ℝ)) ≤
      (d.factorial : ℝ) * ((2 : ℝ) ^ d * (m.choose d : ℝ) * (n : ℝ) ^ d)) hfac_pos
  rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) d)]
  calc (m : ℝ) ^ d
      = ((m : ℝ) ^ d * (n.choose d : ℝ)) / (n.choose d : ℝ) :=
          (mul_div_cancel_right₀ _ hch_n.ne').symm
    _ ≤ ((2 : ℝ) ^ d * (m.choose d : ℝ) * (n : ℝ) ^ d) / (n.choose d : ℝ) :=
        div_le_div_of_nonneg_right hcancel hch_n.le
    _ = (2 : ℝ) ^ d * ((m.choose d : ℝ) / (n.choose d : ℝ)) * (n : ℝ) ^ d := by ring

private lemma card_powersetCard_filter_subset_fin {n a m : ℕ} {S : Finset (Fin n)}
    (hS : #S = a) (ham : a ≤ m) :
    #(((univ : Finset (Fin n)).powersetCard m).filter (S ⊆ ·)) = (n - a).choose (m - a) := by
  have hbij : #(((univ : Finset (Fin n)).powersetCard m).filter (S ⊆ ·)) =
      #(((univ : Finset (Fin n)) \ S).powersetCard (m - a)) := by
    refine card_bij (fun U _ ↦ U \ S) ?_ ?_ ?_
    · intro U hU; rcases mem_filter.mp hU with ⟨hUm, hSU⟩
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ U) Subset.rfl, ?_⟩
      rw [card_sdiff_of_subset hSU, (mem_powersetCard.mp hUm).2, hS]
    · intro U₁ hU₁ U₂ hU₂ hEq
      rw [← union_sdiff_of_subset (mem_filter.mp hU₁).2,
        ← union_sdiff_of_subset (mem_filter.mp hU₂).2, hEq]
    · intro A hA; rcases mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
      have hdisj : Disjoint S A := Disjoint.mono_right hAsub disjoint_sdiff_self_right
      refine ⟨S ∪ A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        subset_union_left⟩, union_sdiff_cancel_left hdisj⟩
      rw [card_union_of_disjoint hdisj, hS, hAcard, Nat.add_sub_cancel' ham]
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ S),
    card_univ, Fintype.card_fin, hS]

private lemma choose_sub_div_choose_le_pow {n m a : ℕ} (ham : a ≤ m) (hmn : m ≤ n) :
    ((n - a).choose (m - a) : ℝ) / (n.choose m : ℝ) ≤ ((m : ℝ) / (n : ℝ)) ^ a := by
  induction a generalizing m with
  | zero => simp only [Nat.sub_zero, pow_zero]; exact div_self_le_one _
  | succ k ih =>
    have hkm : k ≤ m := Nat.le_of_succ_le ham
    have hkn : k ≤ n := hkm.trans hmn
    have hmn_k : m - k ≤ n - k := Nat.sub_le_sub_right hmn k
    have hstep_nat : (n - k) * (n - (k + 1)).choose (m - (k + 1)) =
        (n - k).choose (m - k) * (m - k) := by
      have h := Nat.add_one_mul_choose_eq (n - (k + 1)) (m - (k + 1))
      rw [show n - (k + 1) + 1 = n - k by omega, show m - (k + 1) + 1 = m - k by omega] at h
      linarith
    have hch_nk : (0 : ℝ) < ((n - k).choose (m - k) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hmn_k)
    have hratio : ((n - (k + 1)).choose (m - (k + 1)) : ℝ) /
        ((n - k).choose (m - k) : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
      have hnk_r : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep_r : ((n - k : ℕ) : ℝ) * ((n - (k + 1)).choose (m - (k + 1)) : ℝ) =
          ((n - k).choose (m - k) : ℝ) * ((m - k : ℕ) : ℝ) := by exact_mod_cast hstep_nat
      have hfrac : ((n - (k + 1)).choose (m - (k + 1)) : ℝ) / ((n - k).choose (m - k) : ℝ) =
          ((m - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) := by
        rw [div_eq_div_iff hch_nk.ne' hnk_r.ne']; linarith
      rw [hfrac, div_le_div_iff₀ hnk_r (Nat.cast_pos.mpr (by omega : 0 < n)),
        Nat.cast_sub hkm, Nat.cast_sub hkn]
      nlinarith [show (k : ℝ) * (m : ℝ) ≤ (k : ℝ) * (n : ℝ) from
        mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (Nat.cast_nonneg k)]
    have hch_nm : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
    calc ((n - (k + 1)).choose (m - (k + 1)) : ℝ) / (n.choose m : ℝ)
        = (((n - (k + 1)).choose (m - (k + 1)) : ℝ) / ((n - k).choose (m - k) : ℝ)) *
            (((n - k).choose (m - k) : ℝ) / (n.choose m : ℝ)) := by
            field_simp [hch_nk.ne', hch_nm.ne']
      _ ≤ ((m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) ^ k :=
          mul_le_mul hratio (ih hkm hmn) (by positivity) (by positivity)
      _ = ((m : ℝ) / (n : ℝ)) ^ (k + 1) := by rw [pow_succ']

private lemma exists_copy_of_edges_subset {d : ℕ} {W : Type*}
    {F : UniformHypergraph d W} {n : ℕ} {G : UniformHypergraph d (Fin n)}
    (Hedges : Finset (Finset (Fin n))) (hHG : Hedges ⊆ G.edges)
    (hemb : F.Embeds ⟨Hedges, fun e he ↦ G.edge_card e (hHG he)⟩) :
    ∃ E₀ : Finset ↥G.edges, #E₀ = #F.edges ∧
      E₀.image Subtype.val ⊆ Hedges ∧
      ∃ φ : W → Fin n, Function.Injective φ ∧
        F.edges.image (Finset.image φ) = E₀.image Subtype.val := by
  classical
  rcases embeds_iff.mp hemb with ⟨φ, hφ⟩
  rcases isEmbed_iff.mp hφ with ⟨hφinj, hφhom⟩
  let E₀ : Finset ↥G.edges := G.edges.attach.filter fun e ↦ e.1 ∈ F.edges.image (Finset.image φ)
  have hE₀_img : E₀.image Subtype.val = F.edges.image (Finset.image φ) := by
    ext s; simp only [E₀, mem_image, mem_filter, mem_attach, true_and, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hs⟩ ↦ hs, fun ⟨e, he, hEq⟩ ↦
      ⟨hEq ▸ hHG ((isHom_iff.mp hφhom) e he), ⟨e, he, hEq⟩⟩⟩
  have hE₀_card : #E₀ = #F.edges := by
    have hinj : Set.InjOn (fun e : Finset W ↦ e.image φ) (F.edges : Set (Finset W)) :=
      fun _ _ _ _ hEq ↦ Finset.image_injective hφinj hEq
    rw [← card_image_of_injective E₀ Subtype.val_injective, hE₀_img, card_image_of_injOn hinj]
  have hE₀_sub : E₀.image Subtype.val ⊆ Hedges := by
    rw [hE₀_img]; intro s hs
    rcases mem_image.mp (hs : s ∈ F.edges.image (Finset.image φ)) with ⟨e, he, rfl⟩
    exact (isHom_iff.mp hφhom) e he
  exact ⟨E₀, hE₀_card, hE₀_sub, φ, hφinj, hE₀_img.symm⟩

private noncomputable def copySetFin {d : ℕ} {W : Type*}
    (F : UniformHypergraph d W) {n : ℕ} (G : UniformHypergraph d (Fin n)) :
    Finset (Finset ↥G.edges) := by
  classical
  exact ((univ : Finset ↥G.edges).powersetCard #F.edges).filter fun E₀ ↦
    ∃ φ : W → Fin n, Function.Injective φ ∧ F.edges.image (Finset.image φ) = E₀.image Subtype.val

private lemma mem_copySetFin_iff {d : ℕ} {W : Type*}
    {F : UniformHypergraph d W} {n : ℕ} {G : UniformHypergraph d (Fin n)}
    {E₀ : Finset ↥G.edges} :
    E₀ ∈ copySetFin F G ↔ #E₀ = #F.edges ∧ ∃ φ : W → Fin n,
      Function.Injective φ ∧ F.edges.image (Finset.image φ) = E₀.image Subtype.val := by
  classical
  rw [copySetFin, mem_filter, mem_powersetCard, and_iff_right (subset_univ E₀)]

private lemma span_ge_of_copy {d : ℕ} {W : Type*} [DecidableEq W]
    {F : UniformHypergraph d W} (hF : 2 ≤ #F.edges)
    {n : ℕ} {G : UniformHypergraph d (Fin n)} {E₀ : Finset ↥G.edges}
    (hE₀ : E₀ ∈ copySetFin F G) {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    {T : Finset ↥G.edges} (hT : #T = ℓ) (hTE₀ : T ⊆ E₀) :
    (d : ℝ) + ((ℓ : ℝ) - 1) / F.maxUniformDensity ≤ (#(T.biUnion Subtype.val) : ℝ) := by
  classical
  rcases (mem_copySetFin_iff.mp hE₀).2 with ⟨φ, hφinj, hFimg⟩
  let S : Finset (Finset W) := F.edges.filter fun e ↦ e.image φ ∈ T.image Subtype.val
  have hSimg : S.image (Finset.image φ) = T.image Subtype.val := by
    ext s; simp only [S, mem_image, mem_filter]
    refine ⟨fun ⟨e, ⟨_, hs⟩, hEq⟩ ↦ hEq ▸ hs, fun ⟨t, htT, hts⟩ ↦ ?_⟩
    have hsE₀ : s ∈ E₀.image Subtype.val := hts ▸ mem_image_of_mem _ (hTE₀ htT)
    rw [← hFimg] at hsE₀; rcases mem_image.mp hsE₀ with ⟨e, heF, heEq⟩
    exact ⟨e, ⟨heF, heEq.symm ▸ ⟨t, htT, hts⟩⟩, heEq⟩
  have hScard : #S = ℓ := by
    have hinj : Set.InjOn (Finset.image φ) (S : Set (Finset W)) :=
      fun _ _ _ _ hEq ↦ Finset.image_injective hφinj hEq
    rw [← card_image_of_injOn hinj, hSimg, card_image_of_injective T Subtype.val_injective, hT]
  have hbi_eq : (T.biUnion Subtype.val) = (S.biUnion id).image φ := by
    ext x; simp only [mem_biUnion, id_eq, mem_image]
    refine ⟨fun ⟨t, htT, hxt⟩ ↦ ?_, fun ⟨w, ⟨e, heS, hwe⟩, hwx⟩ ↦ ?_⟩
    · have hmem : t.1 ∈ S.image (Finset.image φ) := by rw [hSimg]; exact mem_image_of_mem _ htT
      rcases mem_image.mp hmem with ⟨e, heS, heEq⟩
      rcases mem_image.mp (heEq.symm ▸ hxt) with ⟨w, hwe, hwx⟩; exact ⟨w, ⟨e, heS, hwe⟩, hwx⟩
    · have hmem' : e.image φ ∈ T.image Subtype.val := by rw [← hSimg]; exact mem_image_of_mem _ heS
      rcases mem_image.mp hmem' with ⟨t, htT, heEq⟩
      exact ⟨t, htT, heEq ▸ mem_image.mpr ⟨w, hwe, hwx⟩⟩
  have hSsub : S ⊆ F.edges := filter_subset _ _
  have hbd := le_card_biUnion_of_subset_edges hF hSsub (hScard ▸ h1)
  rw [hScard, Nat.cast_sub h1, Nat.cast_one] at hbd
  exact hbd.trans_eq (by rw [hbi_eq, card_image_of_injective _ hφinj])

private lemma sat_sum_bound {d : ℕ} {W : Type*} [DecidableEq W]
    {F : UniformHypergraph d W} (hF : 2 ≤ #F.edges)
    {n m : ℕ} (hm_hi : m ≤ n) {G : UniformHypergraph d (Fin n)}
    {ℋ : UniformHypergraph (#F.edges) ↥G.edges} (hℋsub : ℋ.edges ⊆ copySetFin F G)
    {D τ : ℝ} (hD_pos : 0 < D) (hτ0 : 0 < τ)
    (hD_ge : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ #F.edges → 1 ≤ D * τ ^ (ℓ - 1))
    {Sat : ℕ → Finset (Finset ↥G.edges)}
    (hSat_def : ∀ ℓ, Sat ℓ = ((univ : Finset ↥G.edges).powersetCard ℓ).filter fun T ↦
      ⌊D * τ ^ (ℓ - 1)⌋₊ ≤ ℋ.codegree T)
    (hp0 : 0 < (m : ℝ) / (n : ℝ)) (hp1 : (m : ℝ) / (n : ℝ) ≤ 1)
    (hτ_def : τ = ((m : ℝ) / (n : ℝ)) ^ (1 / F.maxUniformDensity)) :
    ∀ ℓ ∈ Icc 1 #F.edges, ∑ T ∈ Sat ℓ, (#{U ∈ (univ : Finset (Fin n)).powersetCard m |
        T.biUnion Subtype.val ⊆ U} : ℝ) / (n.choose m : ℝ) ≤
        2 * ((#F.edges).choose ℓ : ℝ) / D * (#ℋ.edges : ℝ) * ((m : ℝ) / (n : ℝ)) ^ (d : ℝ) := by
  classical
  intro ℓ hℓ; rcases mem_Icc.mp hℓ with ⟨h1, hℓe⟩
  set p := (m : ℝ) / (n : ℝ)
  have hDtau_ge : 1 ≤ D * τ ^ (ℓ - 1) := hD_ge ℓ h1 hℓe
  have hterm_le : ∀ T ∈ Sat ℓ,
      (#{U ∈ (univ : Finset (Fin n)).powersetCard m | T.biUnion Subtype.val ⊆ U} : ℝ) /
        (n.choose m : ℝ) ≤ p ^ (d : ℝ) * τ ^ (ℓ - 1) := fun T hT ↦ by
    rw [hSat_def] at hT
    have hTcard : #T = ℓ := (mem_powersetCard.mp (mem_filter.mp hT).1).2
    have hcodeg_pos : 1 ≤ ℋ.codegree T :=
      (Nat.le_floor (by simpa using hDtau_ge)).trans (mem_filter.mp hT).2
    rw [codegree_def] at hcodeg_pos
    obtain ⟨E₀, hE₀mem⟩ := card_pos.mp hcodeg_pos
    rcases mem_filter.mp hE₀mem with ⟨hE₀ℋ, hTE₀⟩
    have hspan := span_ge_of_copy hF (hℋsub hE₀ℋ) h1 hTcard hTE₀
    set vT := #(T.biUnion Subtype.val)
    by_cases hvT_m : vT ≤ m
    · rw [card_powersetCard_filter_subset_fin (S := T.biUnion Subtype.val) rfl hvT_m]
      have hsplit : p ^ ((d : ℝ) + ((ℓ : ℝ) - 1) / F.maxUniformDensity) =
          p ^ (d : ℝ) * τ ^ (ℓ - 1) := by
        rw [Real.rpow_add hp0, ← Real.rpow_natCast τ (ℓ - 1)]
        congr 1; rw [hτ_def, ← Real.rpow_mul hp0.le, Nat.cast_sub h1, Nat.cast_one]; congr 1; ring
      exact (choose_sub_div_choose_le_pow hvT_m hm_hi).trans
        (by rw [← Real.rpow_natCast p vT]
            exact (Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hspan).trans_eq hsplit)
    · have hfilt_empty : ((univ : Finset (Fin n)).powersetCard m).filter
          (T.biUnion Subtype.val ⊆ ·) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro U hU
        have := card_le_card (mem_filter.mp hU).2
        have := (mem_powersetCard.mp (mem_filter.mp hU).1).2; omega
      rw [hfilt_empty, card_empty, Nat.cast_zero, zero_div]
      exact mul_nonneg (Real.rpow_nonneg hp0.le _) (pow_nonneg hτ0.le _)
  have hdouble_nat : ∑ T ∈ Sat ℓ, ℋ.codegree T ≤ (#F.edges).choose ℓ * #ℋ.edges := by
    have hsub : Sat ℓ ⊆ (univ : Finset ↥G.edges).powersetCard ℓ := by
      rw [hSat_def]; exact filter_subset _ _
    refine (sum_le_sum_of_subset hsub).trans_eq ?_
    simp_rw [codegree_def]
    calc ∑ T ∈ (univ : Finset ↥G.edges).powersetCard ℓ, #(ℋ.edges.filter (T ⊆ ·))
        = ∑ T ∈ (univ : Finset ↥G.edges).powersetCard ℓ,
            ∑ E₀ ∈ ℋ.edges, (if T ⊆ E₀ then 1 else 0) :=
          sum_congr rfl fun T _ ↦ by rw [card_eq_sum_ones, sum_filter]
      _ = ∑ E₀ ∈ ℋ.edges, ∑ T ∈ (univ : Finset ↥G.edges).powersetCard ℓ,
            (if T ⊆ E₀ then 1 else 0) := sum_comm
      _ = ∑ E₀ ∈ ℋ.edges, (#F.edges).choose ℓ := by
          refine sum_congr rfl fun E₀ hE₀ ↦ ?_
          rw [← sum_filter, ← card_eq_sum_ones]
          have hfeq : ((univ : Finset ↥G.edges).powersetCard ℓ).filter (· ⊆ E₀) =
              E₀.powersetCard ℓ := by
            ext T; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; exact and_comm
          rw [hfeq, card_powersetCard, ℋ.edge_card E₀ hE₀]
      _ = (#F.edges).choose ℓ * #ℋ.edges := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsat_card_bound : (#(Sat ℓ) : ℝ) * (D * τ ^ (ℓ - 1) / 2) ≤
      ((#F.edges).choose ℓ : ℝ) * (#ℋ.edges : ℝ) := by
    have hhalf : ∀ T ∈ Sat ℓ, D * τ ^ (ℓ - 1) / 2 ≤ (ℋ.codegree T : ℝ) := fun T hT ↦ by
      rw [hSat_def] at hT
      have hfl_lt : D * τ ^ (ℓ - 1) < (⌊D * τ ^ (ℓ - 1)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfl_ge1 : (1 : ℝ) ≤ (⌊D * τ ^ (ℓ - 1)⌋₊ : ℝ) :=
        mod_cast Nat.le_floor (by simpa using hDtau_ge)
      have hcd : (⌊D * τ ^ (ℓ - 1)⌋₊ : ℝ) ≤ (ℋ.codegree T : ℝ) := mod_cast (mem_filter.mp hT).2
      linarith
    calc (#(Sat ℓ) : ℝ) * (D * τ ^ (ℓ - 1) / 2)
        = ∑ _T ∈ Sat ℓ, D * τ ^ (ℓ - 1) / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ Sat ℓ, (ℋ.codegree T : ℝ) := sum_le_sum hhalf
      _ ≤ ((#F.edges).choose ℓ : ℝ) * (#ℋ.edges : ℝ) := by exact_mod_cast hdouble_nat
  have hsat_tau : (#(Sat ℓ) : ℝ) * τ ^ (ℓ - 1) ≤
      2 * ((#F.edges).choose ℓ : ℝ) / D * (#ℋ.edges : ℝ) := by
    have hmul : (#(Sat ℓ) : ℝ) * τ ^ (ℓ - 1) * (D / 2) ≤
        ((#F.edges).choose ℓ : ℝ) * (#ℋ.edges : ℝ) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hD_pos]; linarith
  calc ∑ T ∈ Sat ℓ, (#{U ∈ (univ : Finset (Fin n)).powersetCard m |
        T.biUnion Subtype.val ⊆ U} : ℝ) / (n.choose m : ℝ)
      ≤ ∑ _T ∈ Sat ℓ, p ^ (d : ℝ) * τ ^ (ℓ - 1) := sum_le_sum hterm_le
    _ = (#(Sat ℓ) : ℝ) * τ ^ (ℓ - 1) * p ^ (d : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * ((#F.edges).choose ℓ : ℝ) / D * (#ℋ.edges : ℝ)) * p ^ (d : ℝ) :=
        mul_le_mul_of_nonneg_right hsat_tau (Real.rpow_nonneg hp0.le _)

private lemma deletion_bound_of_powersetCard {d : ℕ} {W : Type*} [Fintype W]
    (F : UniformHypergraph d W) {n m : ℕ} (hdm : d ≤ m) (hm_hi : m ≤ n)
    (G : UniformHypergraph d (Fin n)) (hM_pos : 0 < #G.edges)
    (Sat : ℕ → Finset (Finset ↥G.edges))
    (hAllSat_ne : ∀ T ∈ (Icc 1 #F.edges).biUnion Sat, T.Nonempty)
    (hSat_cov : ∀ E₀ ∈ copySetFin F G, ∃ ℓ ∈ Icc 1 #F.edges, ∃ T ∈ Sat ℓ, T ⊆ E₀) :
    #G.edges * (n - d).choose (m - d) ≤ n.choose m * singleTuranNumber F m +
      ∑ ℓ ∈ Icc 1 #F.edges, ∑ T ∈ Sat ℓ, #{U ∈ (univ : Finset (Fin n)).powersetCard m |
        T.biUnion Subtype.val ⊆ U} := by
  classical
  set eF := #F.edges
  let AllSat : Finset (Finset ↥G.edges) := (Icc 1 eF).biUnion Sat
  obtain ⟨e_init, he_init⟩ := card_pos.mp hM_pos
  let pick (T : Finset ↥G.edges) : ↥G.edges :=
    if h : T ∈ AllSat then (hAllSat_ne T h).choose else ⟨e_init, he_init⟩
  have hpick_mem : ∀ T (h : T ∈ AllSat), pick T ∈ T := fun T h ↦ by
    dsimp only [pick]; rw [dite_eq_left h]; exact (hAllSat_ne T h).choose_spec
  have hdel_bound : ∀ U ∈ (univ : Finset (Fin n)).powersetCard m,
      #(G.induce U).edges ≤ singleTuranNumber F m +
        ∑ ℓ ∈ Icc 1 eF, #{T ∈ Sat ℓ | T.biUnion Subtype.val ⊆ U} := fun U hU ↦ by
    have hUcard : #U = m := (mem_powersetCard.mp hU).2
    let SatU := AllSat.filter fun T ↦ T.biUnion Subtype.val ⊆ U
    let Del : Finset (Finset (Fin n)) := SatU.image (fun T ↦ (pick T).1)
    let Rem : Finset (Finset (Fin n)) := (G.induce U).edges \ Del
    have hRem_sub : Rem ⊆ (G.induce U).edges := sdiff_subset
    have hRem_G : Rem ⊆ G.edges := hRem_sub.trans fun _ he ↦ (mem_induce_edges_iff.mp he).1
    have hRem_U : ∀ e ∈ Rem, e ⊆ U := fun e he ↦ (mem_induce_edges_iff.mp (hRem_sub he)).2
    have hRem_free : ¬ F.Embeds ⟨Rem, fun e he ↦ G.edge_card e (hRem_G he)⟩ := by
      intro hemb
      rcases exists_copy_of_edges_subset Rem hRem_G hemb with
        ⟨E₀, hE₀c, hE₀sub, φ, hφinj, hFimg⟩
      rcases hSat_cov E₀ (mem_copySetFin_iff.mpr ⟨hE₀c, φ, hφinj, hFimg⟩) with
        ⟨ℓ, hℓ, T, hTS, hTE₀⟩
      have hT_All : T ∈ AllSat := mem_biUnion.mpr ⟨ℓ, hℓ, hTS⟩
      have hTU : T.biUnion Subtype.val ⊆ U := fun x hx ↦
        let ⟨t, htT, hxt⟩ := mem_biUnion.mp hx
        hRem_U t.1 (hE₀sub (mem_image_of_mem _ (hTE₀ htT))) hxt
      exact (mem_sdiff.mp (hE₀sub (mem_image_of_mem _ (hTE₀ (hpick_mem T hT_All))))).2
        (mem_image_of_mem _ (mem_filter.mpr ⟨hT_All, hTU⟩))
    have hRem_card : #Rem ≤ singleTuranNumber F m := by
      have hsub_id : ∀ e ∈ Rem, (e.subtype (· ∈ U)).image Subtype.val = e := fun e heR ↦ by
        ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hRem_U e heR hx, hx⟩⟩
      let H_U : UniformHypergraph d ↥U :=
        ⟨Rem.image (Finset.subtype (· ∈ U)), fun _ he ↦ by
          rcases mem_image.mp he with ⟨e, heR, rfl⟩
          rw [← card_image_of_injective _ Subtype.val_injective, hsub_id e heR]
          exact G.edge_card e (hRem_G heR)⟩
      have hH_U_free : ¬ F.Embeds H_U := fun hemb ↦ by
        rcases embeds_iff.mp hemb with ⟨f, hf⟩
        refine hRem_free (embeds_iff.mpr ⟨Subtype.val ∘ f,
          isEmbed_iff.mpr ⟨Subtype.val_injective.comp (isEmbed_iff.mp hf).1,
            isHom_iff.mpr fun a ha ↦ ?_⟩⟩)
        rcases mem_image.mp ((isHom_iff.mp (isEmbed_iff.mp hf).2) a ha) with ⟨e, heR, heEq⟩
        rwa [← image_image, ← heEq, hsub_id e heR]
      have hcard_H_U : #H_U.edges = #Rem := card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ by
        rw [← hsub_id e₁ he₁, ← hsub_id e₂ he₂, hEq]
      rw [← hcard_H_U, ← hUcard, ← Fintype.card_coe U]
      exact card_edges_le_singleTuranNumber_of_fintype hH_U_free
    have hDel_card : #Del ≤ ∑ ℓ ∈ Icc 1 eF, #{T ∈ Sat ℓ | T.biUnion Subtype.val ⊆ U} := by
      have hSatU_sub : SatU ⊆
          (Icc 1 eF).biUnion fun ℓ ↦ (Sat ℓ).filter (·.biUnion Subtype.val ⊆ U) := fun T hT ↦ by
        rcases mem_filter.mp hT with ⟨hTA, hTU⟩; rcases mem_biUnion.mp hTA with ⟨ℓ, hℓ, hTS⟩
        exact mem_biUnion.mpr ⟨ℓ, hℓ, mem_filter.mpr ⟨hTS, hTU⟩⟩
      exact card_image_le.trans <| (card_le_card hSatU_sub).trans card_biUnion_le
    calc #(G.induce U).edges ≤ #Rem + #Del := by
          have hsub : (G.induce U).edges ⊆ Rem ∪ Del := fun e he ↦
            if heD : e ∈ Del then mem_union_right _ heD
            else mem_union_left _ (mem_sdiff.mpr ⟨he, heD⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ singleTuranNumber F m + ∑ ℓ ∈ Icc 1 eF, #{T ∈ Sat ℓ | T.biUnion Subtype.val ⊆ U} :=
          Nat.add_le_add hRem_card hDel_card
  have h1 := sum_le_sum hdel_bound
  have hswap : ∑ U ∈ (univ : Finset (Fin n)).powersetCard m,
      ∑ ℓ ∈ Icc 1 eF, #{T ∈ Sat ℓ | T.biUnion Subtype.val ⊆ U} =
      ∑ ℓ ∈ Icc 1 eF, ∑ T ∈ Sat ℓ, #{U ∈ (univ : Finset (Fin n)).powersetCard m |
        T.biUnion Subtype.val ⊆ U} := by
    rw [sum_comm]; refine sum_congr rfl fun ℓ _ ↦ ?_
    simp_rw [card_eq_sum_ones, sum_filter]; rw [sum_comm]
  have hm_le_univ : m ≤ #(univ : Finset (Fin n)) := by simpa [Fintype.card_fin] using hm_hi
  have hlhs := G.sum_card_edges_induce_powersetCard (univ : Finset (Fin n)) (m := m) hdm hm_le_univ
  simp only [induce_univ, card_univ, Fintype.card_fin] at hlhs
  rw [hlhs, sum_add_distrib, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul, hswap] at h1
  exact h1

/-- **Balanced supersaturation via greedy maximal copy-hypergraph**:
at a record-breaking scale `n ≥ 1` with `(singleTuranNumber F n : ℝ)` large enough so that
`m := ⌈n * (2 ^ (d + 1) * ex(n, F) / #G.edges) ^ (1 / (d - γ))⌉₊` satisfies
`max (2 * d) |W| ≤ m ≤ n`, every `d`-uniform hypergraph `G` on `Fin n` with
`2 ^ (d + 2) * ex(n, F) ≤ #G.edges` supports a nonempty `e_F`-uniform hypergraph `ℋ` on `↥G.edges`
(`e_F = #F.edges`) that is `(2 ^ (e_F + d + 2), τ)`-codegree bounded with
`τ = ((m : ℝ) / n) ^ (1 / F.maxUniformDensity) ∈ (0, 1]` and whose weak independent sets
correspond to `F`-free edge subsets of `G`. -/
theorem exists_balanced_copy_hypergraph {d : ℕ} (_hd : 2 ≤ d) {W : Type*} [Fintype W]
    [DecidableEq W] (F : UniformHypergraph d W) (hF : 2 ≤ #F.edges)
    {γ : ℝ} (hγ_lt : γ < (d : ℝ)) {n : ℕ} (hn1 : 1 ≤ n)
    (hrec : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      (singleTuranNumber F m : ℝ) ≤ (singleTuranNumber F n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ γ)
    (G : UniformHypergraph d (Fin n))
    (_hM_lo : (2 : ℝ) ^ (d + 2) * (singleTuranNumber F n : ℝ) ≤ (#G.edges : ℝ))
    (hm_lo : max (2 * d) (Fintype.card W) ≤
      ⌈(n : ℝ) * ((2 : ℝ) ^ (d + 1) * (singleTuranNumber F n : ℝ) / (#G.edges : ℝ)) ^
        (1 / ((d : ℝ) - γ))⌉₊)
    (hm_hi : ⌈(n : ℝ) * ((2 : ℝ) ^ (d + 1) * (singleTuranNumber F n : ℝ) / (#G.edges : ℝ)) ^
      (1 / ((d : ℝ) - γ))⌉₊ ≤ n)
    (hM_pos : 0 < #G.edges) :
    let m := ⌈(n : ℝ) * ((2 : ℝ) ^ (d + 1) * (singleTuranNumber F n : ℝ) / (#G.edges : ℝ)) ^
      (1 / ((d : ℝ) - γ))⌉₊
    let τ := ((m : ℝ) / (n : ℝ)) ^ (1 / F.maxUniformDensity)
    0 < τ ∧ τ ≤ 1 ∧
      ∃ ℋ : UniformHypergraph (#F.edges) ↥G.edges,
        ℋ.edges.Nonempty ∧ ℋ.IsCodegreeBounded ((2 : ℝ) ^ (#F.edges + d + 2)) τ ∧
        ∀ I : Finset ↥G.edges,
          ¬ F.Embeds ⟨I.image Subtype.val, fun _ he ↦
            let ⟨x, _, hx⟩ := mem_image.mp he; hx ▸ G.edge_card x.1 x.2⟩ →
          ℋ.IsWeakIndep I := by
  classical
  dsimp only; set eF := #F.edges
  set m := ⌈(n : ℝ) * ((2 : ℝ) ^ (d + 1) * (singleTuranNumber F n : ℝ) / (#G.edges : ℝ)) ^
    (1 / ((d : ℝ) - γ))⌉₊
  have hm_ge_2d : 2 * d ≤ m := (le_max_left _ _).trans hm_lo
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hM_real_pos : (0 : ℝ) < (#G.edges : ℝ) := Nat.cast_pos.mpr hM_pos
  have hmd_pos : 0 < F.maxUniformDensity := maxUniformDensity_pos hF
  set p := (m : ℝ) / (n : ℝ)
  set τ := p ^ (1 / F.maxUniformDensity)
  have hp0 : 0 < p := div_pos hm_pos hn_pos
  have hp1 : p ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hm_hi)
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hp0 _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one hp0.le hp1 (by positivity)
  refine ⟨hτ0, hτ1, ?_⟩
  set D : ℝ := (τ ^ (eF - 1))⁻¹
  have hD_pos : 0 < D := inv_pos.mpr (pow_pos hτ0 _)
  have hD_ge_one : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ eF → 1 ≤ D * τ ^ (ℓ - 1) := fun ℓ _ hℓe ↦ by
    have hpow : τ ^ (eF - 1) ≤ τ ^ (ℓ - 1) :=
      pow_le_pow_of_le_one hτ0.le hτ1 (Nat.sub_le_sub_right hℓe 1)
    calc (1 : ℝ) = D * τ ^ (eF - 1) := (inv_mul_cancel₀ (pow_pos hτ0 _).ne').symm
      _ ≤ D * τ ^ (ℓ - 1) := mul_le_mul_of_nonneg_left hpow hD_pos.le
  let Copies := copySetFin F G
  let Valid (𝒞 : Finset (Finset ↥G.edges)) : Prop :=
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ eF → ∀ T : Finset ↥G.edges, #T = ℓ →
      (#(𝒞.filter (T ⊆ ·)) : ℝ) ≤ D * τ ^ (ℓ - 1)
  let Good : Finset (Finset (Finset ↥G.edges)) := Copies.powerset.filter Valid
  have hGood_ne : Good.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun ℓ _ _ T _ ↦ by simp only [filter_empty, card_empty, Nat.cast_zero]; positivity⟩⟩
  obtain ⟨ℋedges, hℋmem, hℋmax⟩ := exists_max_image Good Finset.card hGood_ne
  have hℋsub : ℋedges ⊆ Copies := mem_powerset.mp (mem_filter.mp hℋmem).1
  have hℋval : Valid ℋedges := (mem_filter.mp hℋmem).2
  let ℋ : UniformHypergraph eF ↥G.edges :=
    ⟨ℋedges, fun E₀ hE₀ ↦ (mem_copySetFin_iff.mp (hℋsub hE₀)).1⟩
  let Sat (ℓ : ℕ) : Finset (Finset ↥G.edges) :=
    ((univ : Finset ↥G.edges).powersetCard ℓ).filter fun T ↦ ⌊D * τ ^ (ℓ - 1)⌋₊ ≤ ℋ.codegree T
  have hSat_cov : ∀ E₀ ∈ Copies, ∃ ℓ ∈ Icc 1 eF, ∃ T ∈ Sat ℓ, T ⊆ E₀ := fun E₀ hE₀ ↦ by
    by_cases hE₀ℋ : E₀ ∈ ℋedges
    · have hE₀_card : #E₀ = eF := (mem_copySetFin_iff.mp hE₀).1
      refine ⟨eF, mem_Icc.mpr ⟨by omega, le_rfl⟩, E₀,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hE₀_card⟩, ?_⟩, Subset.rfl⟩
      have hD_floor : ⌊D * τ ^ (eF - 1)⌋₊ = 1 := by
        rw [inv_mul_cancel₀ (pow_pos hτ0 _).ne']; exact Nat.floor_one
      have hc1 : 1 ≤ ℋ.codegree E₀ := by
        rw [codegree_def]; exact card_pos.mpr ⟨E₀, mem_filter.mpr ⟨hE₀ℋ, Subset.rfl⟩⟩
      omega
    · have hnot : insert E₀ ℋedges ∉ Good := fun hins ↦ by
        have hle := hℋmax (insert E₀ ℋedges) hins
        rw [card_insert_of_notMem hE₀ℋ] at hle; omega
      have hnot_val : ¬ Valid (insert E₀ ℋedges) := fun hval ↦
        hnot (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hE₀ hℋsub), hval⟩)
      dsimp only [Valid] at hnot_val; push Not at hnot_val
      rcases hnot_val with ⟨ℓ, h1, hℓe, T, hT, hgt⟩
      have hTE₀ : T ⊆ E₀ := by
        by_contra hnot_sub
        have hfilt : (insert E₀ ℋedges).filter (T ⊆ ·) = ℋedges.filter (T ⊆ ·) := by
          ext X; simp only [mem_filter, mem_insert]
          exact ⟨fun ⟨hX, hTX⟩ ↦ ⟨hX.resolve_left fun hEq ↦ hnot_sub (hEq ▸ hTX), hTX⟩,
            fun ⟨hX, hTX⟩ ↦ ⟨Or.inr hX, hTX⟩⟩
        rw [hfilt] at hgt; exact absurd hgt (not_lt_of_ge (hℋval ℓ h1 hℓe T hT))
      have hfilt_le : #((insert E₀ ℋedges).filter (T ⊆ ·)) ≤ ℋ.codegree T + 1 := by
        rw [codegree_def, filter_insert]; split_ifs; exact card_insert_le _ _
      have hgtR : D * τ ^ (ℓ - 1) < (ℋ.codegree T : ℝ) + 1 :=
        hgt.trans_le (by exact_mod_cast hfilt_le)
      have hfloor : ⌊D * τ ^ (ℓ - 1)⌋₊ ≤ ℋ.codegree T := by
        by_contra! hlt
        have hleR : (ℋ.codegree T : ℝ) + 1 ≤ D * τ ^ (ℓ - 1) := by
          have hcast : (ℋ.codegree T : ℝ) + 1 = ((ℋ.codegree T + 1 : ℕ) : ℝ) := by push_cast; rfl
          rw [hcast]; exact (Nat.cast_le.mpr (hlt : ℋ.codegree T + 1 ≤ _)).trans
            (Nat.floor_le (by positivity))
        linarith
      exact ⟨ℓ, mem_Icc.mpr ⟨h1, hℓe⟩, T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hT⟩,
        hfloor⟩, hTE₀⟩
  have hAllSat_ne : ∀ T ∈ (Icc 1 eF).biUnion Sat, T.Nonempty := fun T hT ↦ by
    rcases mem_biUnion.mp hT with ⟨ℓ, hℓ, hTS⟩
    have hcard : #T = ℓ := (mem_powersetCard.mp (mem_filter.mp hTS).1).2
    have h1 := (mem_Icc.mp hℓ).1; exact card_pos.mp (by omega)
  have hsum_U := deletion_bound_of_powersetCard F (by omega : d ≤ m) hm_hi G hM_pos Sat
    hAllSat_ne hSat_cov
  have hch_nm : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_hi)
  have hch_nd : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hchoose_id : ((n - d).choose (m - d) : ℝ) / (n.choose m : ℝ) =
      (m.choose d : ℝ) / (n.choose d : ℝ) := by
    have hr : (n.choose m : ℝ) * (m.choose d : ℝ) =
        (n.choose d : ℝ) * ((n - d).choose (m - d) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := n) (by omega : d ≤ m)
    rw [div_eq_div_iff hch_nm.ne' hch_nd.ne']; linarith
  have hlhs_lower : (2 : ℝ) ^ (-(d : ℝ)) * (#G.edges : ℝ) * p ^ d ≤
      (#G.edges : ℝ) * ((n - d).choose (m - d) : ℝ) / (n.choose m : ℝ) := by
    have hpow_le := pow_le_two_pow_mul_choose_div_choose hm_ge_2d hm_hi
    rw [mul_div_assoc, hchoose_id, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    calc ((2 : ℝ) ^ d)⁻¹ * (#G.edges : ℝ) * p ^ d
        = (#G.edges : ℝ) * (((2 : ℝ) ^ d)⁻¹ * p ^ d) := by ring
      _ ≤ (#G.edges : ℝ) * ((m.choose d : ℝ) / (n.choose d : ℝ)) := mul_le_mul_of_nonneg_left
          ((inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mpr hpow_le) hM_real_pos.le
  have hrec_bd : (singleTuranNumber F m : ℝ) ≤
      (2 : ℝ) ^ (-((d : ℝ) + 1)) * (#G.edges : ℝ) * p ^ d := by
    have hdg : 0 < (d : ℝ) - γ := sub_pos.mpr hγ_lt
    have hp_ge : ((2 : ℝ) ^ (d + 1) * (singleTuranNumber F n : ℝ) / (#G.edges : ℝ)) ^
        (1 / ((d : ℝ) - γ)) ≤ p := by rw [le_div_iff₀ hn_pos, mul_comm]; exact Nat.le_ceil _
    have hp_rpow : (2 : ℝ) ^ (d + 1) * (singleTuranNumber F n : ℝ) / (#G.edges : ℝ) ≤
        p ^ ((d : ℝ) - γ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hp_ge hdg.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hdg.ne', Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_right hp_rpow (Real.rpow_pos_of_pos hp0 γ).le
    rw [← Real.rpow_add hp0, sub_add_cancel, Real.rpow_natCast] at hmul
    have h2eq : (2 : ℝ) ^ (-((d : ℝ) + 1)) = ((2 : ℝ) ^ (d + 1))⁻¹ := by
      rw [Real.rpow_neg zero_le_two, show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast]
    refine (hrec m hm1 hm_hi).trans ?_
    rw [h2eq]
    calc (singleTuranNumber F n : ℝ) * p ^ γ
        = ((2 : ℝ) ^ (d + 1))⁻¹ * (#G.edges : ℝ) *
            (((2 : ℝ) ^ (d + 1) * (singleTuranNumber F n : ℝ) / (#G.edges : ℝ)) * p ^ γ) := by
            field_simp [hM_real_pos.ne']
      _ ≤ ((2 : ℝ) ^ (d + 1))⁻¹ * (#G.edges : ℝ) * p ^ d :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  have hSat_sum_le := sat_sum_bound (F := F) hF hm_hi hℋsub hD_pos hτ0 hD_ge_one
    (Sat := Sat) (fun _ ↦ rfl) hp0 hp1 rfl
  have hsum_U_real : (#G.edges : ℝ) * ((n - d).choose (m - d) : ℝ) / (n.choose m : ℝ) ≤
      (singleTuranNumber F m : ℝ) + (2 : ℝ) ^ (eF + 1) / D * (#ℋ.edges : ℝ) * p ^ (d : ℝ) := by
    have hcast : ((#G.edges * (n - d).choose (m - d) : ℕ) : ℝ) ≤
        ((n.choose m * singleTuranNumber F m +
          ∑ ℓ ∈ Icc 1 eF, ∑ T ∈ Sat ℓ, #{U ∈ (univ : Finset (Fin n)).powersetCard m |
            T.biUnion Subtype.val ⊆ U} : ℕ) : ℝ) := by exact_mod_cast hsum_U
    push_cast at hcast
    have hdiv := div_le_div_of_nonneg_right hcast hch_nm.le
    rw [add_div, mul_div_cancel_left₀ _ hch_nm.ne', Finset.sum_div] at hdiv
    simp_rw [Finset.sum_div] at hdiv
    have hsum_sat_all : ∑ ℓ ∈ Icc 1 eF, ∑ T ∈ Sat ℓ,
          (#{U ∈ (univ : Finset (Fin n)).powersetCard m | T.biUnion Subtype.val ⊆ U} : ℝ) /
            (n.choose m : ℝ) ≤ (2 : ℝ) ^ (eF + 1) / D * (#ℋ.edges : ℝ) * p ^ (d : ℝ) := by
      calc ∑ ℓ ∈ Icc 1 eF, ∑ T ∈ Sat ℓ,
            (#{U ∈ (univ : Finset (Fin n)).powersetCard m | T.biUnion Subtype.val ⊆ U} : ℝ) /
              (n.choose m : ℝ)
          ≤ ∑ ℓ ∈ Icc 1 eF, 2 * (eF.choose ℓ : ℝ) / D * (#ℋ.edges : ℝ) * p ^ (d : ℝ) :=
            sum_le_sum hSat_sum_le
        _ = (2 / D * (#ℋ.edges : ℝ) * p ^ (d : ℝ)) * ∑ ℓ ∈ Icc 1 eF, (eF.choose ℓ : ℝ) := by
            rw [mul_sum]; refine sum_congr rfl fun ℓ _ ↦ by ring
        _ ≤ (2 / D * (#ℋ.edges : ℝ) * p ^ (d : ℝ)) * (2 : ℝ) ^ eF := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle_range : ∑ ℓ ∈ Icc 1 eF, eF.choose ℓ ≤ ∑ ℓ ∈ range (eF + 1), eF.choose ℓ :=
              sum_le_sum_of_subset fun ℓ hℓ ↦
                mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hℓ).2)
            rw [Nat.sum_range_choose] at hle_range; exact_mod_cast hle_range
        _ = (2 : ℝ) ^ (eF + 1) / D * (#ℋ.edges : ℝ) * p ^ (d : ℝ) := by rw [pow_succ]; ring
    linarith [hdiv, hsum_sat_all]
  have h2d_eq : (2 : ℝ) ^ (-(d : ℝ)) - (2 : ℝ) ^ (-((d : ℝ) + 1)) = (2 : ℝ) ^ (-((d : ℝ) + 1)) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_neg zero_le_two, Real.rpow_natCast,
      show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, pow_succ]
    field_simp; ring
  have hpd_pos : 0 < p ^ (d : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hpd_eq : p ^ (d : ℝ) = p ^ d := Real.rpow_natCast p d
  have hkey : (2 : ℝ) ^ (-((d : ℝ) + 1)) * (#G.edges : ℝ) ≤
      (2 : ℝ) ^ (eF + 1) / D * (#ℋ.edges : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hpd_pos
    have h1 := (hpd_eq ▸ hlhs_lower).trans hsum_U_real
    have h2 : (singleTuranNumber F m : ℝ) ≤
        (2 : ℝ) ^ (-((d : ℝ) + 1)) * (#G.edges : ℝ) * p ^ (d : ℝ) := hpd_eq ▸ hrec_bd
    have h3 : (2 : ℝ) ^ (-((d : ℝ) + 1)) * (#G.edges : ℝ) * p ^ (d : ℝ) =
        (2 : ℝ) ^ (-(d : ℝ)) * (#G.edges : ℝ) * p ^ (d : ℝ) -
          (2 : ℝ) ^ (-((d : ℝ) + 1)) * (#G.edges : ℝ) * p ^ (d : ℝ) := by
      calc (2 : ℝ) ^ (-((d : ℝ) + 1)) * (#G.edges : ℝ) * p ^ (d : ℝ)
          = ((2 : ℝ) ^ (-(d : ℝ)) - (2 : ℝ) ^ (-((d : ℝ) + 1))) *
              (#G.edges : ℝ) * p ^ (d : ℝ) := by rw [h2d_eq]
        _ = _ := by ring
    linarith
  have hDM : D * (#G.edges : ℝ) ≤ (2 : ℝ) ^ (eF + d + 2) * (#ℋ.edges : ℝ) := by
    have h2neg : (2 : ℝ) ^ (-((d : ℝ) + 1)) = ((2 : ℝ) ^ (d + 1))⁻¹ := by
      rw [Real.rpow_neg zero_le_two,
        show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    rw [h2neg] at hkey
    have hmul : (#G.edges : ℝ) ≤ (2 : ℝ) ^ (eF + 1) * (2 : ℝ) ^ (d + 1) / D * (#ℋ.edges : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1))
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (d + 1) ≠ 0), one_mul] at h1
      exact h1.trans_eq (by ring)
    calc D * (#G.edges : ℝ)
        ≤ D * ((2 : ℝ) ^ (eF + 1) * (2 : ℝ) ^ (d + 1) / D * (#ℋ.edges : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul hD_pos.le
      _ = (2 : ℝ) ^ (eF + d + 2) * (#ℋ.edges : ℝ) := by
          rw [show eF + d + 2 = (eF + 1) + (d + 1) by omega, pow_add]
          field_simp [hD_pos.ne']; ring
  have hℋ_ne : ℋ.edges.Nonempty := by
    by_contra hnot; rw [not_nonempty_iff_eq_empty] at hnot
    have hcard0 : (#ℋ.edges : ℝ) = 0 := by simp [hnot]
    rw [hcard0, mul_zero] at hDM; linarith [mul_pos hD_pos hM_real_pos]
  have hℋ_bdd : ℋ.IsCodegreeBounded ((2 : ℝ) ^ (eF + d + 2)) τ := by
    rw [isCodegreeBounded_iff]; intro ℓ h1 hℓe T hT; rw [Fintype.card_coe]
    have hc_le : (#(ℋedges.filter (T ⊆ ·)) : ℝ) ≤ D * τ ^ (ℓ - 1) := hℋval ℓ h1 hℓe T hT
    calc (ℋ.codegree T : ℝ) * (#G.edges : ℝ)
        ≤ D * τ ^ (ℓ - 1) * (#G.edges : ℝ) := by
          rw [codegree_def]; exact mul_le_mul_of_nonneg_right hc_le hM_real_pos.le
      _ = τ ^ (ℓ - 1) * (D * (#G.edges : ℝ)) := by ring
      _ ≤ τ ^ (ℓ - 1) * ((2 : ℝ) ^ (eF + d + 2) * (#ℋ.edges : ℝ)) :=
          mul_le_mul_of_nonneg_left hDM (pow_nonneg hτ0.le _)
      _ = (2 : ℝ) ^ (eF + d + 2) * τ ^ (ℓ - 1) * (#ℋ.edges : ℝ) := by ring
  refine ⟨ℋ, hℋ_ne, hℋ_bdd, fun I hIfree ↦ isWeakIndep_iff.mpr fun E₀ hE₀ hEI ↦ ?_⟩
  rcases (mem_copySetFin_iff.mp (hℋsub hE₀)).2 with ⟨φ, hφinj, hFimg⟩
  refine hIfree (embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨hφinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  exact image_subset_image hEI (by rw [← hFimg]; exact mem_image_of_mem _ he)

end BalancedCopyHypergraph

/-! ### 4. Ferber–McKinley–Samotij sparse hypergraph enumeration theorem -/

section SparseEnumerationTheorem

private lemma one_div_maxUniformDensity_le {d : ℕ} {W : Type*} [DecidableEq W]
    {F : UniformHypergraph d W} (hd : 1 ≤ d) (hF : 2 ≤ #F.edges) :
    (1 : ℝ) / F.maxUniformDensity ≤ (d : ℝ) := by
  have hmd_pos : 0 < F.maxUniformDensity := maxUniformDensity_pos hF
  have hm_ge : (1 : ℝ) / (d : ℝ) ≤ F.maxUniformDensity := by
    rcases one_lt_card.mp (by omega : 1 < #F.edges) with ⟨e₁, he₁, e₂, he₂, hne⟩
    have hc₁ : #e₁ = d := F.edge_card e₁ he₁
    have hc₂ : #e₂ = d := F.edge_card e₂ he₂
    have hbi_le : #(({e₁, e₂} : Finset (Finset W)).biUnion id) ≤ 2 * d :=
      card_biUnion_le.trans (by rw [sum_pair hne]; simp only [id_eq]; omega)
    have hbi_gt := d_lt_card_biUnion (insert_subset he₁ (singleton_subset_iff.mpr he₂))
      (by rw [card_pair hne])
    have hdiv := div_le_maxUniformDensity (insert_subset he₁ (singleton_subset_iff.mpr he₂))
      (by rw [card_pair hne])
    rw [card_pair hne] at hdiv
    have hden_le : ((#(({e₁, e₂} : Finset (Finset W)).biUnion id) - d : ℕ) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (by omega : #(({e₁, e₂} : Finset (Finset W)).biUnion id) - d ≤ d)
    have hden_pos : (0 : ℝ) < ((#(({e₁, e₂} : Finset (Finset W)).biUnion id) - d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    calc (1 : ℝ) / (d : ℝ)
        ≤ ((2 - 1 : ℕ) : ℝ) /
            ((#(({e₁, e₂} : Finset (Finset W)).biUnion id) - d : ℕ) : ℝ) := by
          rw [show (2 - 1 : ℕ) = 1 by rfl, Nat.cast_one, one_div, one_div]
          exact inv_anti₀ hden_pos hden_le
      _ ≤ F.maxUniformDensity := hdiv
  rw [div_le_iff₀ hmd_pos]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 := (div_le_iff₀ hd_pos).mp hm_ge; linarith

private lemma exists_large_record_scale {d : ℕ} (hd : 2 ≤ d) {W : Type*} [Fintype W] [DecidableEq W]
    (F : UniformHypergraph d W) (hF : 2 ≤ #F.edges)
    {ε c₀ : ℝ} (_hε : 0 < ε) (hc₀ : 0 < c₀)
    (hbound : ∀ᶠ n : ℕ in atTop,
      c₀ * (n : ℝ) ^ ((d : ℝ) - 1 / F.maxUniformDensity + ε) ≤
        (singleTuranNumber F n : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδε : δ ≤ ε / 2) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ n ≥ N₀, 1 ≤ n ∧
      B₀ * (n : ℝ) ^ ((d : ℝ) - 1 / F.maxUniformDensity + δ) ≤ (singleTuranNumber F n : ℝ) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ n →
        (singleTuranNumber F m : ℝ) ≤ (singleTuranNumber F n : ℝ) *
          ((m : ℝ) / (n : ℝ)) ^ ((d : ℝ) - 1 / F.maxUniformDensity + δ) := by
  have h2_le_md := one_div_maxUniformDensity_le (by omega) hF
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hγ_pos : 0 < (d : ℝ) - 1 / F.maxUniformDensity + δ := by linarith
  have hε'_pos : 0 < ε - δ := by linarith
  have hbound' : ∀ᶠ n : ℕ in atTop,
      c₀ * (n : ℝ) ^ (((d : ℝ) - 1 / F.maxUniformDensity + δ) + (ε - δ)) ≤
        (singleTuranNumber F n : ℝ) :=
    hbound.mono fun n hn ↦ by
      rwa [show ((d : ℝ) - 1 / F.maxUniformDensity + δ) + (ε - δ) =
        (d : ℝ) - 1 / F.maxUniformDensity + ε by ring]
  exact exists_frequently_record_singleTuranNumber F hγ_pos hε'_pos hc₀ hbound' N₀ B₀

private lemma container_sum_le_exp_tail {d n : ℕ} (G : UniformHypergraph d (Fin n))
    {Cc τ : ℝ} (hCc : 0 < Cc) (hτ0 : 0 < τ) (hCcτ : Cc * τ ≤ 1)
    {𝒞 : Finset (Finset ↥G.edges)}
    (h𝒞card : #𝒞 ≤ ∑ j ∈ Finset.range (⌊Cc * τ * (Fintype.card ↥G.edges : ℝ)⌋₊ + 1),
      (Fintype.card ↥G.edges).choose j) :
    (#𝒞 : ℝ) ≤ Real.exp (Cc * τ * Real.log (Real.exp 1 / (Cc * τ)) * (#G.edges : ℝ)) := by
  have hle_sum : (#𝒞 : ℝ) ≤ ∑ S ∈ powersetLe (univ : Finset ↥G.edges)
      ⌊Cc * τ * (#G.edges : ℝ)⌋₊, (1 : ℝ) ^ #S := by
    have hnat : #𝒞 ≤ #(powersetLe (univ : Finset ↥G.edges) ⌊Cc * τ * (#G.edges : ℝ)⌋₊) := by
      refine h𝒞card.trans_eq ?_; rw [powersetLe_def, Fintype.card_coe]
      have hpart : (univ : Finset ↥G.edges).powerset.filter
          (fun s ↦ #s ≤ ⌊Cc * τ * (#G.edges : ℝ)⌋₊) =
          (Finset.range (⌊Cc * τ * (#G.edges : ℝ)⌋₊ + 1)).biUnion
            fun j ↦ (univ : Finset ↥G.edges).powersetCard j := by
        ext s; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
        exact ⟨fun ⟨hs, hc⟩ ↦ ⟨#s, Nat.lt_succ_of_le hc, hs, rfl⟩,
          fun ⟨j, hj, hs, hsc⟩ ↦ ⟨hs, hsc ▸ Nat.lt_succ_iff.mp hj⟩⟩
      rw [hpart, card_biUnion (fun i _ j _ hij ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro s hs₁ hs₂
        exact hij ((mem_powersetCard.mp hs₁).2.symm.trans (mem_powersetCard.mp hs₂).2))]
      exact sum_congr rfl fun j _ ↦ by rw [card_powersetCard, card_univ, Fintype.card_coe]
    simpa [one_pow] using (Nat.cast_le.mpr hnat : (#𝒞 : ℝ) ≤ _)
  have hexp := sum_powersetLe_pow_le_exp (univ : Finset ↥G.edges) (u := 1) (θ := Cc * τ)
    (mul_pos hCc hτ0) hCcτ (by rw [card_univ, Fintype.card_coe]; exact Nat.floor_le (by positivity))
  rw [card_univ, Fintype.card_coe, mul_one] at hexp; exact hle_sum.trans hexp

private lemma mul_log_inv_mono_le {θ u : ℝ} (hθ0 : 0 < θ) (hθu : θ ≤ u) (hu1 : u ≤ 1) :
    θ * Real.log (Real.exp 1 / θ) ≤ u * Real.log (Real.exp 1 / u) := by
  have hderiv : ∀ t ∈ Set.Icc θ u,
      HasDerivAt (fun x : ℝ ↦ x * Real.log (Real.exp 1 / x)) (Real.log (1 / t)) t := by
    intro t ht
    have ht0 : 0 < t := hθ0.trans_le ht.1
    have hdiv : HasDerivAt (fun x : ℝ ↦ Real.exp 1 / x) (-(Real.exp 1) / t ^ 2) t := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv ht0.ne').const_mul (Real.exp 1)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (Real.exp 1 / x)) (-t⁻¹) t :=
      (hdiv.log (div_pos (Real.exp_pos 1) ht0).ne').congr_deriv (by field_simp [ht0.ne'])
    refine ((hasDerivAt_id t).mul hlog).congr_deriv ?_
    simp only [id_eq, one_mul, Real.log_div (Real.exp_ne_zero 1) ht0.ne', Real.log_exp,
      Real.log_div one_ne_zero ht0.ne', Real.log_one]
    field_simp [ht0.ne']; ring
  have hmono : MonotoneOn (fun x : ℝ ↦ x * Real.log (Real.exp 1 / x)) (Set.Icc θ u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc θ u)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Icc θ u := interior_subset ht
    rw [(hderiv t ht_mem).deriv]
    exact Real.log_nonneg ((one_le_div (hθ0.trans_le ht_mem.1)).mpr (ht_mem.2.trans hu1))
  exact hmono (Set.left_mem_Icc.mpr hθu) (Set.right_mem_Icc.mpr hθu) hθu

private noncomputable def freeSubhypergraphs {d n : ℕ} {W : Type*}
    (F : UniformHypergraph d W) (G : UniformHypergraph d (Fin n)) :
    Finset (UniformHypergraph d (Fin n)) := by
  classical
  exact ((univ : Finset (Finset ↥G.edges)).filter fun I ↦
    ¬ F.Embeds ⟨I.image Subtype.val, fun e he ↦
      let ⟨x, _, hx⟩ := mem_image.mp he; hx ▸ G.edge_card x.1 x.2⟩).image
    fun I ↦ ⟨I.image Subtype.val, fun e he ↦
      let ⟨x, _, hx⟩ := mem_image.mp he; hx ▸ G.edge_card x.1 x.2⟩

private lemma card_freeSubhypergraphs_le_two_pow {d n : ℕ} {W : Type*}
    (F : UniformHypergraph d W) (G : UniformHypergraph d (Fin n)) :
    #(freeSubhypergraphs F G) ≤ 2 ^ #G.edges := by
  classical
  rw [freeSubhypergraphs]
  calc #(((univ : Finset (Finset ↥G.edges)).filter _).image _)
      ≤ #((univ : Finset (Finset ↥G.edges)).filter _) := card_image_le
    _ ≤ #(univ : Finset (Finset ↥G.edges)) := card_filter_le _ _
    _ = 2 ^ #G.edges := by rw [card_univ, Fintype.card_finset, Fintype.card_coe]

private lemma mem_freeSubhypergraphs_iff {d n : ℕ} {W : Type*}
    {F : UniformHypergraph d W} {G H : UniformHypergraph d (Fin n)} :
    H ∈ freeSubhypergraphs F G ↔ H.edges ⊆ G.edges ∧ ¬ F.Embeds H := by
  classical
  rw [freeSubhypergraphs, mem_image]
  refine ⟨?_, fun ⟨hHG, hHfree⟩ ↦ ?_⟩
  · rintro ⟨I, hI, rfl⟩
    refine ⟨fun e he ↦ ?_, (mem_filter.mp hI).2⟩
    rcases mem_image.mp he with ⟨x, _, rfl⟩; exact x.2
  · let IH : Finset ↥G.edges := G.edges.attach.filter fun e ↦ e.1 ∈ H.edges
    have hIH_eq : IH.image Subtype.val = H.edges := by
      ext e; simp only [IH, mem_image, mem_filter, mem_attach, true_and, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨hHG he, he⟩⟩
    have hH_eq : (⟨IH.image Subtype.val, fun e he ↦
        let ⟨x, _, hx⟩ := mem_image.mp he; hx ▸ G.edge_card x.1 x.2⟩ :
        UniformHypergraph d (Fin n)) = H := UniformHypergraph.ext hIH_eq
    refine ⟨IH, mem_filter.mpr ⟨mem_univ _, ?_⟩, hH_eq⟩; rwa [hH_eq]

private lemma container_shrinkage_card_lt {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 1 ≤ r) (hne : H.edges.Nonempty)
    {K₀ τ : ℝ} (hK₀ : 1 ≤ K₀) (hbdd : H.IsCodegreeBounded K₀ τ)
    {A : Finset V} (hA : (#(H.induce A).edges : ℝ) ≤ (1 / 2 : ℝ) * (#H.edges : ℝ))
    (hVpos : 0 < Fintype.card V) :
    (#A : ℝ) ≤ (1 - 1 / (2 * K₀)) * (Fintype.card V : ℝ) ∧ #A < Fintype.card V := by
  have hK₀_pos : 0 < K₀ := zero_lt_one.trans_le hK₀
  have hdiff_ge : (1 / 2 : ℝ) * (#H.edges : ℝ) ≤ (#(H.edges \ (H.induce A).edges) : ℝ) := by
    have hR : (#(H.edges \ (H.induce A).edges) : ℝ) + (#(H.induce A).edges : ℝ) = (#H.edges : ℝ) :=
      mod_cast card_sdiff_add_card_eq_card fun _ he ↦ (mem_induce_edges_iff.mp he).1
    linarith
  have hsub_bi : H.edges \ (H.induce A).edges ⊆
      ((univ : Finset V) \ A).biUnion fun v ↦ H.edges.filter ({v} ⊆ ·) := by
    intro e he; rcases mem_sdiff.mp he with ⟨heH, henot⟩
    rcases not_subset.mp fun hsub ↦ henot (mem_induce_edges_iff.mpr ⟨heH, hsub⟩) with ⟨v, hv_e, hvA⟩
    exact mem_biUnion.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ v, hvA⟩,
      mem_filter.mpr ⟨heH, singleton_subset_iff.mpr hv_e⟩⟩
  have hreal : (#(H.edges \ (H.induce A).edges) : ℝ) ≤
      ∑ v ∈ (univ : Finset V) \ A, (H.codegree {v} : ℝ) := by
    exact_mod_cast (card_le_card hsub_bi).trans <| card_biUnion_le.trans <|
      sum_le_sum fun v _ ↦ (H.codegree_def {v}).symm.le
  have hsum_R : (#(H.edges \ (H.induce A).edges) : ℝ) * (Fintype.card V : ℝ) ≤
      (#((univ : Finset V) \ A) : ℝ) * (K₀ * (#H.edges : ℝ)) := by
    calc (#(H.edges \ (H.induce A).edges) : ℝ) * (Fintype.card V : ℝ)
        ≤ (∑ v ∈ (univ : Finset V) \ A, (H.codegree {v} : ℝ)) * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg _)
      _ = ∑ v ∈ (univ : Finset V) \ A, (H.codegree {v} : ℝ) * (Fintype.card V : ℝ) := sum_mul _ _ _
      _ ≤ ∑ _v ∈ (univ : Finset V) \ A, K₀ * (#H.edges : ℝ) := sum_le_sum fun v _ ↦ by
          simpa using (isCodegreeBounded_iff.mp hbdd) 1 le_rfl hr {v} (card_singleton v)
      _ = (#((univ : Finset V) \ A) : ℝ) * (K₀ * (#H.edges : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hH_pos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hV_r_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hVpos
  have hsdiff_ge : (Fintype.card V : ℝ) / (2 * K₀) ≤ (#((univ : Finset V) \ A) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (mul_le_mul_of_nonneg_right hdiff_ge hV_r_pos.le).trans hsum_R
    exact le_of_mul_le_mul_right (by linarith : (Fintype.card V : ℝ) * (#H.edges : ℝ) ≤
      ((#((univ : Finset V) \ A) : ℝ) * (2 * K₀)) * (#H.edges : ℝ)) hH_pos
  have hcomp : (#((univ : Finset V) \ A) : ℝ) + (#A : ℝ) = (Fintype.card V : ℝ) := by
    simpa [card_univ] using (mod_cast card_sdiff_add_card_eq_card (subset_univ A) :
      (#((univ : Finset V) \ A) : ℝ) + (#A : ℝ) = (#(univ : Finset V) : ℝ))
  have hAle : (#A : ℝ) ≤ (1 - 1 / (2 * K₀)) * (Fintype.card V : ℝ) := by
    have hmul_sub : (1 - 1 / (2 * K₀)) * (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (2 * K₀) := by ring
    linarith
  have hα_lt1 : 1 - 1 / (2 * K₀) < 1 := sub_lt_self 1 (by positivity)
  exact ⟨hAle, by exact_mod_cast hAle.trans_lt (mul_lt_of_lt_one_left hV_r_pos hα_lt1)⟩

private lemma container_count_exp_le {Cc τ A_c x η C_step β fn : ℝ}
    (hAc : 0 < A_c) (hx_ge1 : 1 ≤ x) (hη : 0 < η)
    (hCcτ_pos : 0 < Cc * τ) (hτ_ub : Cc * τ ≤ A_c * x ^ (-(1 + η)))
    (hAx_half : A_c * x ^ (-(1 + η)) ≤ 1 / 2)
    (hc_step : A_c * (|Real.log (Real.exp 1 / A_c)| + (1 + η) * (2 / η)) ≤ C_step * β / 2)
    (hfn : 0 ≤ fn) :
    Cc * τ * Real.log (Real.exp 1 / (Cc * τ)) * (x * fn) ≤
      (C_step * β / 2) * x ^ (-η / 2) * fn := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have hmono := mul_log_inv_mono_le hCcτ_pos hτ_ub (hAx_half.trans (by norm_num))
  have hlog_eq : Real.log (Real.exp 1 / (A_c * x ^ (-(1 + η)))) =
      Real.log (Real.exp 1 / A_c) + (1 + η) * Real.log x := by
    rw [div_mul_eq_div_div, Real.log_div (div_pos (Real.exp_pos 1) hAc).ne'
      (Real.rpow_pos_of_pos hx_pos _).ne', Real.log_rpow hx_pos]; ring
  have hlog_x : Real.log x ≤ x ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div hx_pos.le (half_pos hη)
  have hx_ge_1_eta : (1 : ℝ) ≤ x ^ (η / 2) := Real.one_le_rpow hx_ge1 (half_pos hη).le
  have hterm1 : Real.log (Real.exp 1 / (A_c * x ^ (-(1 + η)))) ≤
      |Real.log (Real.exp 1 / A_c)| + (1 + η) * (2 / η) * x ^ (η / 2) := by
    rw [hlog_eq]
    have h1 : Real.log (Real.exp 1 / A_c) ≤ |Real.log (Real.exp 1 / A_c)| := le_abs_self _
    have h2 : (1 + η) * Real.log x ≤ (1 + η) * (2 / η) * x ^ (η / 2) := by
      have := mul_le_mul_of_nonneg_left hlog_x (by positivity : 0 ≤ 1 + η)
      linarith [show (1 + η) * (x ^ (η / 2) / (η / 2)) = (1 + η) * (2 / η) * x ^ (η / 2) by ring]
    linarith
  have hterm2 : Real.log (Real.exp 1 / (A_c * x ^ (-(1 + η)))) ≤
      (|Real.log (Real.exp 1 / A_c)| + (1 + η) * (2 / η)) * x ^ (η / 2) :=
    hterm1.trans <| by
      have ha : 0 ≤ |Real.log (Real.exp 1 / A_c)| := abs_nonneg _
      nlinarith
  have hprod_x : x ^ (-(1 + η)) * x ^ (η / 2) * x = x ^ (-η / 2) := by
    calc x ^ (-(1 + η)) * x ^ (η / 2) * x
        = x ^ (-(1 + η) + η / 2) * x ^ (1 : ℝ) := by rw [Real.rpow_add hx_pos, Real.rpow_one]
      _ = x ^ (-(1 + η) + η / 2 + 1) := (Real.rpow_add hx_pos _ _).symm
      _ = x ^ (-η / 2) := by congr 1; ring
  calc Cc * τ * Real.log (Real.exp 1 / (Cc * τ)) * (x * fn)
      ≤ (A_c * x ^ (-(1 + η)) * Real.log (Real.exp 1 / (A_c * x ^ (-(1 + η))))) *
          (x * fn) := mul_le_mul_of_nonneg_right hmono (by positivity)
    _ ≤ (A_c * x ^ (-(1 + η)) *
          ((|Real.log (Real.exp 1 / A_c)| + (1 + η) * (2 / η)) * x ^ (η / 2))) * (x * fn) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hterm2 (by positivity)) (by positivity)
    _ = (A_c * (|Real.log (Real.exp 1 / A_c)| + (1 + η) * (2 / η))) *
          (x ^ (-(1 + η)) * x ^ (η / 2) * x) * fn := by ring
    _ = (A_c * (|Real.log (Real.exp 1 / A_c)| + (1 + η) * (2 / η))) * x ^ (-η / 2) * fn := by
          rw [hprod_x]
    _ ≤ (C_step * β / 2) * x ^ (-η / 2) * fn :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc_step (Real.rpow_nonneg hx_pos.le _)) hfn

private noncomputable def energyPotential (C_step η x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else C_step * (1 - min 1 (x ^ (-η / 2)))

private lemma energyPotential_nonneg {C_step η : ℝ} (hCstep : 0 ≤ C_step) (x : ℝ) :
    0 ≤ energyPotential C_step η x := by
  rw [energyPotential]; split_ifs
  · exact le_rfl
  · exact mul_nonneg hCstep (sub_nonneg.mpr (min_le_left _ _))

private lemma energyPotential_le {C_step η : ℝ} (hCstep : 0 ≤ C_step) {x : ℝ} (hx : 0 ≤ x) :
    energyPotential C_step η x ≤ C_step := by
  rw [energyPotential]; split_ifs
  · exact hCstep
  · have : 0 ≤ min 1 (x ^ (-η / 2)) := le_min zero_le_one (Real.rpow_nonneg hx _); nlinarith

private lemma energyPotential_step_le {C_step η α x y : ℝ} (hCstep : 0 ≤ C_step) (hη : 0 < η)
    (hα0 : 0 < α) (hα_half : 1 / 2 ≤ α) (hx16 : 16 ≤ x) (hy_le : y ≤ α * x) :
    energyPotential C_step η y ≤
      energyPotential C_step η x - C_step * (α ^ (-η / 2) - 1) * x ^ (-η / 2) := by
  have hx_pos : 0 < x := by linarith
  have hαx_pow : (α * x) ^ (-η / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith : 1 ≤ α * x) (by linarith)
  have hx_pow : x ^ (-η / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h1 : (α * x) ^ (-η / 2) = (1 + (α ^ (-η / 2) - 1)) * x ^ (-η / 2) := by
    rw [Real.mul_rpow hα0.le hx_pos.le]; ring
  have hΦx : energyPotential C_step η x = C_step * (1 - x ^ (-η / 2)) := by
    rw [energyPotential, ite_eq_right (not_le.mpr hx_pos), min_eq_right hx_pow]
  rw [hΦx, energyPotential]; split_ifs with hy
  · nlinarith
  · push Not at hy
    have hmin_ge : (1 + (α ^ (-η / 2) - 1)) * x ^ (-η / 2) ≤ min 1 (y ^ (-η / 2)) := by
      have h2 := min_le_min (le_rfl : (1 : ℝ) ≤ 1)
        (Real.rpow_le_rpow_of_nonpos hy hy_le (by linarith : -η / 2 ≤ 0))
      rwa [min_eq_right hαx_pow, h1] at h2
    nlinarith

private lemma freeSubhypergraphs_card_induction_bound {d : ℕ} (hd : 2 ≤ d)
    {W : Type*} [Fintype W] [DecidableEq W] (F : UniformHypergraph d W) (hF : 2 ≤ #F.edges)
    {γ η Cc α β A_c C_step X₁ B₀ C_base : ℝ} (hγ_lt : γ < (d : ℝ)) (hη_pos : 0 < η)
    (h_exp_eq : 1 / F.maxUniformDensity / ((d : ℝ) - γ) = 1 + η) (hCc_pos : 0 < Cc)
    (hcont : ∀ {V : Type} [Fintype V] [DecidableEq V] (H : UniformHypergraph (#F.edges) V)
      {τ : ℝ}, 0 < τ → τ ≤ 1 → H.IsCodegreeBounded ((2 : ℝ) ^ (#F.edges + d + 2)) τ →
      ∃ 𝒞 : Finset (Finset V),
        (∀ I : Finset V, H.IsWeakIndep I → ∃ A ∈ 𝒞, I ⊆ A) ∧
        (∀ A ∈ 𝒞, (#(H.induce A).edges : ℝ) ≤ (1 / 2 : ℝ) * (#H.edges : ℝ)) ∧
        #𝒞 ≤ ∑ j ∈ Finset.range (⌊Cc * τ * (Fintype.card V : ℝ)⌋₊ + 1),
          (Fintype.card V).choose j)
    (hα_def : α = 1 - 1 / (2 * (2 : ℝ) ^ (#F.edges + d + 2))) (hα_half : 1 / 2 ≤ α)
    (hβ_def : β = α ^ (-η / 2) - 1) (hβ_pos : 0 < β)
    (hAc_def : A_c = Cc * (2 : ℝ) ^ (1 / F.maxUniformDensity) * ((2 : ℝ) ^ (d + 1)) ^ (1 + η))
    (hc_step_le : A_c * (|Real.log (Real.exp 1 / A_c)| + (1 + η) * (2 / η)) ≤ C_step * β / 2)
    (hCstep_pos : 0 < C_step) (hX₁_ge1 : 1 ≤ X₁) (hX₁_2d : (2 : ℝ) ^ (d + 2) ≤ X₁)
    (hX₁_Ac : (2 * A_c) ^ (1 / (1 + η)) ≤ X₁)
    (hB₀_bd : (((max (2 * d) (Fintype.card W) : ℕ) : ℝ) + 1) ^ ((d : ℝ) - γ) /
      (2 : ℝ) ^ (d + 1) ≤ B₀)
    (hCbase_ge : X₁ * Real.log 2 ≤ C_base) {n : ℕ} (hn1 : 1 ≤ n)
    (hF_lo : B₀ * (n : ℝ) ^ γ ≤ (singleTuranNumber F n : ℝ))
    (hF_ge1 : (1 : ℝ) ≤ (singleTuranNumber F n : ℝ))
    (hrec : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      (singleTuranNumber F m : ℝ) ≤ (singleTuranNumber F n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ γ) :
    ∀ k : ℕ, ∀ G : UniformHypergraph d (Fin n), #G.edges ≤ k →
      (#(freeSubhypergraphs F G) : ℝ) ≤ Real.exp ((C_base + energyPotential C_step η
        ((#G.edges : ℝ) / (singleTuranNumber F n : ℝ))) * (singleTuranNumber F n : ℝ)) := by
  classical
  have hmd_pos : 0 < F.maxUniformDensity := maxUniformDensity_pos hF
  have hdg_pos : 0 < (d : ℝ) - γ := sub_pos.mpr hγ_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hK₀_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (#F.edges + d + 2) := one_le_pow₀ (by norm_num)
  have hα_pos : 0 < α := by linarith
  have hAc_pos : 0 < A_c := by rw [hAc_def]; positivity
  set fn : ℝ := (singleTuranNumber F n : ℝ)
  have hfn_pos : 0 < fn := zero_lt_one.trans_le hF_ge1
  set V₀ : ℕ := max (2 * d) (Fintype.card W)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hGk
    by_cases hX₁ : (#G.edges : ℝ) / fn ≤ X₁
    · have hcount : (#(freeSubhypergraphs F G) : ℝ) ≤ (2 : ℝ) ^ #G.edges := by
        exact_mod_cast card_freeSubhypergraphs_le_two_pow F G
      have hpow_exp : (2 : ℝ) ^ #G.edges = Real.exp ((#G.edges : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast 2 #G.edges, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hG_le : (#G.edges : ℝ) ≤ X₁ * fn := (div_le_iff₀ hfn_pos).mp hX₁
      have harg : (#G.edges : ℝ) * Real.log 2 ≤
          (C_base + energyPotential C_step η ((#G.edges : ℝ) / fn)) * fn :=
        calc (#G.edges : ℝ) * Real.log 2
            ≤ (X₁ * fn) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hG_le (Real.log_nonneg (by norm_num))
          _ = (X₁ * Real.log 2) * fn := by ring
          _ ≤ C_base * fn := mul_le_mul_of_nonneg_right hCbase_ge hfn_pos.le
          _ ≤ (C_base + energyPotential C_step η ((#G.edges : ℝ) / fn)) * fn :=
              mul_le_mul_of_nonneg_right
                (le_add_of_nonneg_right (energyPotential_nonneg hCstep_pos.le _)) hfn_pos.le
      exact hcount.trans (hpow_exp.symm ▸ Real.exp_le_exp.mpr harg)
    · push Not at hX₁
      set M : ℕ := #G.edges
      have hM_pos : 0 < M := by
        by_contra! hM0; have : M = 0 := by omega
        have : (M : ℝ) / fn = 0 := by simp [this]
        linarith
      have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hM_lo : (2 : ℝ) ^ (d + 2) * fn ≤ (M : ℝ) :=
        (mul_le_mul_of_nonneg_right hX₁_2d hfn_pos.le).trans ((lt_div_iff₀ hfn_pos).mp hX₁).le
      have hM_le_nd : (M : ℝ) ≤ (n : ℝ) ^ d := by
        exact_mod_cast (by simpa [Fintype.card_fin] using G.card_edges_le : M ≤ n.choose d).trans
          (Nat.choose_le_pow n d)
      set x : ℝ := (M : ℝ) / fn
      have hx_gt : X₁ < x := hX₁
      have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) hx_gt.le
      have hx_ge1 : 1 ≤ x := hX₁_ge1.trans hx_gt.le
      set ratio : ℝ := (2 : ℝ) ^ (d + 1) * fn / (M : ℝ)
      have hratio_pos : 0 < ratio := by positivity
      have hratio_eq_x : ratio = (2 : ℝ) ^ (d + 1) / x := by
        dsimp only [ratio, x]; field_simp [hfn_pos.ne', hM_r_pos.ne']
      set m_real : ℝ := (n : ℝ) * ratio ^ (1 / ((d : ℝ) - γ))
      set m : ℕ := ⌈m_real⌉₊
      have hm_hi : m ≤ n := by
        apply Nat.ceil_le.mpr
        have hratio_le1 : ratio ≤ 1 := by
          dsimp only [ratio]; rw [div_le_one hM_r_pos]
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
            hfn_pos.le).trans hM_lo
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one hratio_pos.le hratio_le1
          (by positivity)) hn_pos.le).trans (mul_one _).le
      have hm_lo : V₀ ≤ m := by
        have hpow_ge : ((V₀ : ℝ) + 1) ≤ m_real := by
          have h1 : ((V₀ : ℝ) + 1) ^ ((d : ℝ) - γ) * (n : ℝ) ^ γ ≤ (2 : ℝ) ^ (d + 1) * fn := by
            have hmul := mul_le_mul_of_nonneg_right hB₀_bd (Real.rpow_nonneg hn_pos.le γ)
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hmul
            have hmul2 := mul_le_mul_of_nonneg_left hF_lo
              (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1))
            linarith
          have h2 : ((V₀ : ℝ) + 1) ^ ((d : ℝ) - γ) ≤ (n : ℝ) ^ ((d : ℝ) - γ) * ratio := by
            have hnd : (n : ℝ) ^ ((d : ℝ) - γ) * (n : ℝ) ^ γ = (n : ℝ) ^ (d : ℝ) := by
              rw [← Real.rpow_add hn_pos, sub_add_cancel]
            have hle : ((V₀ : ℝ) + 1) ^ ((d : ℝ) - γ) * (n : ℝ) ^ γ ≤
                (2 : ℝ) ^ (d + 1) * fn * ((n : ℝ) ^ (d : ℝ) / (M : ℝ)) := by
              refine h1.trans (le_mul_of_one_le_right (by positivity) ?_)
              rw [one_le_div hM_r_pos, Real.rpow_natCast]; exact hM_le_nd
            refine le_of_mul_le_mul_right (hle.trans_eq ?_) (Real.rpow_pos_of_pos hn_pos γ)
            dsimp only [ratio]; rw [show (2 : ℝ) ^ (d + 1) * fn * ((n : ℝ) ^ (d : ℝ) / (M : ℝ)) =
              ((2 : ℝ) ^ (d + 1) * fn / (M : ℝ)) * (n : ℝ) ^ (d : ℝ) by ring, ← hnd]; ring
          have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 1 / ((d : ℝ) - γ))
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hdg_pos.ne', Real.rpow_one,
            Real.mul_rpow (by positivity) hratio_pos.le, ← Real.rpow_mul hn_pos.le,
            mul_one_div_cancel hdg_pos.ne', Real.rpow_one] at h3
          exact h3
        exact_mod_cast (by linarith : (V₀ : ℝ) ≤ (V₀ : ℝ) + 1).trans (hpow_ge.trans (Nat.le_ceil _))
      obtain ⟨hτ0, hτ1, ℋ, hℋne, hℋbdd, hℋfree⟩ :=
        exists_balanced_copy_hypergraph hd F hF hγ_lt hn1 hrec G hM_lo hm_lo hm_hi hM_pos
      set τ := ((m : ℝ) / (n : ℝ)) ^ (1 / F.maxUniformDensity)
      have hm_le_two : (m : ℝ) ≤ 2 * m_real := by
        have hm_real_ge1 : 1 ≤ m_real := by
          by_contra! hlt
          have hm_le1 : m ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hlt.le)
          have hm4 : 4 ≤ m := (by omega : 4 ≤ 2 * d).trans ((le_max_left _ _).trans hm_lo); omega
        linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ m_real)]
      have hτ_ub : Cc * τ ≤ A_c * x ^ (-(1 + η)) := by
        have hm_div_le : (m : ℝ) / (n : ℝ) ≤ 2 * ratio ^ (1 / ((d : ℝ) - γ)) := by
          rw [div_le_iff₀ hn_pos]; exact hm_le_two.trans_eq (by dsimp only [m_real]; ring)
        have hτ_le_pow : τ ≤ (2 : ℝ) ^ (1 / F.maxUniformDensity) * ratio ^ (1 + η) := by
          have h1 := Real.rpow_le_rpow (by positivity) hm_div_le
            (by positivity : 0 ≤ 1 / F.maxUniformDensity)
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hratio_pos.le _),
            ← Real.rpow_mul hratio_pos.le] at h1
          have h_exp_mul : (1 / ((d : ℝ) - γ)) * (1 / F.maxUniformDensity) = 1 + η := by
            rw [mul_comm, ← div_eq_mul_one_div, h_exp_eq]
          rwa [h_exp_mul] at h1
        have hrat_pow : ratio ^ (1 + η) = ((2 : ℝ) ^ (d + 1)) ^ (1 + η) * x ^ (-(1 + η)) := by
          rw [hratio_eq_x, Real.div_rpow (by positivity) hx_pos.le,
            Real.rpow_neg hx_pos.le, div_eq_mul_inv]
        calc Cc * τ ≤ Cc * ((2 : ℝ) ^ (1 / F.maxUniformDensity) * ratio ^ (1 + η)) :=
              mul_le_mul_of_nonneg_left hτ_le_pow hCc_pos.le
          _ = A_c * x ^ (-(1 + η)) := by rw [hrat_pow, hAc_def]; ring
      have hAx_le_half : A_c * x ^ (-(1 + η)) ≤ 1 / 2 := by
        have hx_rpow : (2 * A_c) ≤ x ^ (1 + η) := by
          have h1 := Real.rpow_le_rpow (by positivity) (hX₁_Ac.trans hx_gt.le)
            (by positivity : 0 ≤ 1 + η)
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
            Real.rpow_one] at h1
        have hpow_le : x ^ (-(1 + η)) ≤ (2 * A_c)⁻¹ := by
          rw [Real.rpow_neg hx_pos.le]
          exact (inv_le_inv₀ (Real.rpow_pos_of_pos hx_pos _) (by positivity)).mpr hx_rpow
        calc A_c * x ^ (-(1 + η)) ≤ A_c * (2 * A_c)⁻¹ :=
              mul_le_mul_of_nonneg_left hpow_le hAc_pos.le
          _ = 1 / 2 := by field_simp [hAc_pos.ne']
      obtain ⟨𝒞, h𝒞cov, h𝒞edge, h𝒞card⟩ := hcont ℋ hτ0 hτ1 hℋbdd
      have h𝒞_exp : (#𝒞 : ℝ) ≤ Real.exp ((C_step * β / 2) * x ^ (-η / 2) * fn) := by
        refine (container_sum_le_exp_tail G hCc_pos hτ0
          (hτ_ub.trans (hAx_le_half.trans (by norm_num))) h𝒞card).trans (Real.exp_le_exp.mpr ?_)
        rw [show (#G.edges : ℝ) = x * fn by dsimp only [x]; rw [div_mul_cancel₀ _ hfn_pos.ne']]
        exact container_count_exp_le hAc_pos hx_ge1 hη_pos (mul_pos hCc_pos hτ0) hτ_ub
          hAx_le_half hc_step_le hfn_pos.le
      have hx_ge_16 : (16 : ℝ) ≤ x :=
        ((by norm_num : (16 : ℝ) = (2 : ℝ) ^ 4).trans_le
          (pow_le_pow_right₀ (by norm_num) (by omega))).trans (hX₁_2d.trans hx_gt.le)
      have hsum_F : (#(freeSubhypergraphs F G) : ℝ) ≤
          ∑ A ∈ 𝒞, (#(freeSubhypergraphs F ⟨A.image Subtype.val, fun e he ↦
            let ⟨y, _, hy⟩ := mem_image.mp he; hy ▸ G.edge_card y.1 y.2⟩) : ℝ) := by
        let toEdgeSub (H : UniformHypergraph d (Fin n)) : Finset ↥G.edges :=
          G.edges.attach.filter fun e ↦ e.1 ∈ H.edges
        have hsub_cov : freeSubhypergraphs F G ⊆
            𝒞.biUnion fun A ↦ freeSubhypergraphs F ⟨A.image Subtype.val, fun e he ↦
              let ⟨y, _, hy⟩ := mem_image.mp he; hy ▸ G.edge_card y.1 y.2⟩ := by
          intro H hH; rcases mem_freeSubhypergraphs_iff.mp hH with ⟨hHG, hHfree⟩
          have hI_eq : (toEdgeSub H).image Subtype.val = H.edges := by
            ext e; simp only [toEdgeSub, mem_image, mem_filter, mem_attach, true_and,
              Subtype.exists, exists_and_right, exists_eq_right]
            exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨hHG he, he⟩⟩
          have hI_free : ¬ F.Embeds ⟨(toEdgeSub H).image Subtype.val, fun e he ↦
              let ⟨x, _, hx⟩ := mem_image.mp he; hx ▸ G.edge_card x.1 x.2⟩ := by
            intro hemb; rcases embeds_iff.mp hemb with ⟨φ, hφ⟩
            refine hHfree (embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨(isEmbed_iff.mp hφ).1,
              isHom_iff.mpr fun e he ↦ ?_⟩⟩)
            exact hI_eq ▸ (isHom_iff.mp (isEmbed_iff.mp hφ).2) e he
          rcases h𝒞cov (toEdgeSub H) (hℋfree _ hI_free) with ⟨A, hA, hIA⟩
          refine mem_biUnion.mpr ⟨A, hA, mem_freeSubhypergraphs_iff.mpr ⟨?_, hHfree⟩⟩
          rw [← hI_eq]; exact image_subset_image hIA
        exact_mod_cast (card_le_card hsub_cov).trans card_biUnion_le
      have hsum_IH : ∑ A ∈ 𝒞, (#(freeSubhypergraphs F ⟨A.image Subtype.val, fun e he ↦
            let ⟨y, _, hy⟩ := mem_image.mp he; hy ▸ G.edge_card y.1 y.2⟩) : ℝ) ≤
          ∑ _A ∈ 𝒞, Real.exp ((C_base + energyPotential C_step η x -
            C_step * β * x ^ (-η / 2)) * fn) := by
        refine sum_le_sum fun A hA ↦ ?_
        have ⟨hAle, hAlt⟩ := container_shrinkage_card_lt (by omega) hℋne hK₀_ge1 hℋbdd
          (h𝒞edge A hA) (by rw [Fintype.card_coe]; exact hM_pos)
        let GA : UniformHypergraph d (Fin n) := ⟨A.image Subtype.val, fun e he ↦
          let ⟨y, _, hy⟩ := mem_image.mp he; hy ▸ G.edge_card y.1 y.2⟩
        have hGA_card : #GA.edges = #A := card_image_of_injective A Subtype.val_injective
        have hIH := ih #GA.edges
          (by rw [hGA_card]; exact (by simpa [Fintype.card_coe] using hAlt : #A < M).trans_le hGk)
          GA le_rfl
        rw [hGA_card] at hIH
        refine hIH.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hfn_pos.le))
        have hA_div : (#A : ℝ) / fn ≤ α * x := by
          dsimp only [x]; rw [div_le_iff₀ hfn_pos]
          have hAle' : (#A : ℝ) ≤ α * (M : ℝ) := by
            rw [hα_def]; simpa [Fintype.card_coe] using hAle
          calc (#A : ℝ) ≤ α * (M : ℝ) := hAle'
            _ = α * ((M : ℝ) / fn) * fn := by field_simp [hfn_pos.ne']
        have hpot := energyPotential_step_le hCstep_pos.le hη_pos hα_pos hα_half hx_ge_16 hA_div
        rw [hβ_def]; linarith
      calc (#(freeSubhypergraphs F G) : ℝ)
          ≤ ∑ A ∈ 𝒞, (#(freeSubhypergraphs F ⟨A.image Subtype.val, fun e he ↦
              let ⟨y, _, hy⟩ := mem_image.mp he; hy ▸ G.edge_card y.1 y.2⟩) : ℝ) := hsum_F
        _ ≤ ∑ _A ∈ 𝒞, Real.exp ((C_base + energyPotential C_step η x -
              C_step * β * x ^ (-η / 2)) * fn) := hsum_IH
        _ = (#𝒞 : ℝ) * Real.exp ((C_base + energyPotential C_step η x -
              C_step * β * x ^ (-η / 2)) * fn) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ Real.exp ((C_step * β / 2) * x ^ (-η / 2) * fn) *
              Real.exp ((C_base + energyPotential C_step η x -
                C_step * β * x ^ (-η / 2)) * fn) :=
            mul_le_mul_of_nonneg_right h𝒞_exp (Real.exp_nonneg _)
        _ = Real.exp (((C_step * β / 2) * x ^ (-η / 2) +
              (C_base + energyPotential C_step η x - C_step * β * x ^ (-η / 2))) * fn) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((C_base + energyPotential C_step η x) * fn) := by
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hfn_pos.le)
            have hnn : 0 ≤ (C_step * β / 2) * x ^ (-η / 2) := by positivity
            linarith

/-- **Ferber–McKinley–Samotij (2020), Theorem 9** (*Supersaturated sparse graphs and hypergraphs*):
for every `d ≥ 2` and every `d`-uniform hypergraph `F` with `#F.edges ≥ 2`, if there exist `ε > 0`
and `c₀ > 0` such that `ex(n, F) ≥ c₀ * n ^ (d - 1 / m_d(F) + ε)` for all sufficiently large `n`,
then there exists `C > 0` such that for infinitely many `n`, the number of `F`-free `d`-uniform
hypergraphs on `Fin n` is at most `2 ^ (C * ex(n, F))`. -/
theorem exists_frequently_card_freeHypergraphs_le_two_pow_singleTuranNumber
    {d : ℕ} (hd : 2 ≤ d) {W : Type*} [Fintype W] [DecidableEq W]
    (F : UniformHypergraph d W) (hF : 2 ≤ #F.edges)
    {ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀)
    (hbound : ∀ᶠ n : ℕ in Filter.atTop,
      c₀ * (n : ℝ) ^ ((d : ℝ) - 1 / F.maxUniformDensity + ε) ≤
        (singleTuranNumber F n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ n : ℕ in Filter.atTop,
      (#(freeHypergraphs d (singletonFamily F) n) : ℝ) ≤
        (2 : ℝ) ^ (C * (singleTuranNumber F n : ℝ)) := by
  classical
  have hmd_pos : 0 < F.maxUniformDensity := maxUniformDensity_pos hF
  set eF := #F.edges
  set δ := min (ε / 2) (1 / (2 * F.maxUniformDensity))
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  set γ := (d : ℝ) - 1 / F.maxUniformDensity + δ
  have hγ_lt : γ < (d : ℝ) := by
    have : δ < 1 / F.maxUniformDensity :=
      (min_le_right _ _).trans_lt (div_lt_div_of_pos_left zero_lt_one hmd_pos (by linarith))
    dsimp only [γ]; linarith
  have hdg_pos : 0 < (d : ℝ) - γ := sub_pos.mpr hγ_lt
  set η := δ / ((d : ℝ) - γ)
  have hη_pos : 0 < η := div_pos hδ0 hdg_pos
  have h_exp_eq : 1 / F.maxUniformDensity / ((d : ℝ) - γ) = 1 + η := by
    have hsplit : 1 / F.maxUniformDensity = ((d : ℝ) - γ) + δ := by dsimp only [γ]; ring
    rw [hsplit, add_div, div_self hdg_pos.ne']
  set K₀ : ℝ := (2 : ℝ) ^ (eF + d + 2)
  have hK₀_ge1 : (1 : ℝ) ≤ K₀ := one_le_pow₀ (by norm_num)
  obtain ⟨Cc, hCc_pos, hcont⟩ :=
    exists_container_family.{0} (r := eF) (by omega) (K := K₀) (by positivity) (ε := 1 / 2)
      (by norm_num)
  set α : ℝ := 1 - 1 / (2 * K₀)
  have hα_half : 1 / 2 ≤ α := by
    have : 1 / (2 * K₀) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hα_lt1 : α < 1 := sub_lt_self 1 (by positivity)
  set β : ℝ := α ^ (-η / 2) - 1
  have hβ_pos : 0 < β := by
    have hgt : 1 < α ^ (-η / 2) := by
      rw [show -η / 2 = -(η / 2) by ring, Real.rpow_neg hα_pos.le, one_lt_inv_iff₀]
      exact ⟨Real.rpow_pos_of_pos hα_pos _, Real.rpow_lt_one hα_pos.le hα_lt1 (half_pos hη_pos)⟩
    linarith
  set A_c : ℝ := Cc * (2 : ℝ) ^ (1 / F.maxUniformDensity) * ((2 : ℝ) ^ (d + 1)) ^ (1 + η)
  set c_log : ℝ := A_c * (|Real.log (Real.exp 1 / A_c)| + (1 + η) * (2 / η))
  set C_step : ℝ := max 1 (2 * c_log / β)
  have hCstep_pos : 0 < C_step := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_step_le : c_log ≤ C_step * β / 2 := by
    have := (div_le_iff₀ hβ_pos).mp (le_max_right 1 (2 * c_log / β) : 2 * c_log / β ≤ C_step)
    linarith
  set X₁ : ℝ := max ((2 : ℝ) ^ (d + 2)) (max ((2 * A_c) ^ (1 / (1 + η))) 1)
  set V₀ : ℕ := max (2 * d) (Fintype.card W)
  set B₀ : ℝ := max 1 (((V₀ : ℝ) + 1) ^ ((d : ℝ) - γ) / (2 : ℝ) ^ (d + 1))
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_base : ℝ := X₁ * Real.log 2 + Real.log 2
  set C : ℝ := (C_base + C_step) / Real.log 2
  have hC_pos : 0 < C := div_pos (by positivity) (Real.log_pos (by norm_num))
  refine ⟨C, hC_pos, frequently_atTop.mpr fun N₀ ↦ ?_⟩
  obtain ⟨n, hn_ge, hn1, hF_lo, hrec⟩ :=
    exists_large_record_scale hd F hF hε hc₀ hbound hδ0 hδε (max N₀ 2) B₀
  have hF_ge1 : (1 : ℝ) ≤ (singleTuranNumber F n : ℝ) := by
    have hγ_nn : 0 ≤ γ := by
      have h1 := one_div_maxUniformDensity_le (by omega) hF
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      dsimp only [γ]; linarith
    exact (calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ B₀ * (n : ℝ) ^ γ := mul_le_mul (le_max_left _ _)
          (Real.one_le_rpow (by exact_mod_cast hn1) hγ_nn) zero_le_one hB₀_pos.le).trans hF_lo
  have hCbase_ge : X₁ * Real.log 2 ≤ C_base := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); dsimp only [C_base]; linarith
  have hcomplete := freeSubhypergraphs_card_induction_bound hd F hF hγ_lt hη_pos h_exp_eq
    hCc_pos hcont rfl hα_half rfl hβ_pos rfl hc_step_le hCstep_pos
    ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _) hCbase_ge
    hn1 hF_lo hF_ge1 hrec #(complete d (Fin n)).edges (complete d (Fin n)) le_rfl
  have hfree_eq : #(freeHypergraphs d (singletonFamily F) n) =
      #(freeSubhypergraphs F (complete d (Fin n))) := by
    refine card_bij (fun H _ ↦ H) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro H hH
      refine mem_freeSubhypergraphs_iff.mpr ⟨fun e he ↦ mem_edges_complete.mpr (H.edge_card e he),
        isFree_singletonFamily_iff.mp (mem_freeHypergraphs_iff.mp hH)⟩
    · intro H hH
      exact ⟨H, mem_freeHypergraphs_iff.mpr
        (isFree_singletonFamily_iff.mpr (mem_freeSubhypergraphs_iff.mp hH).2), rfl⟩
  have hfn_pos : 0 < (singleTuranNumber F n : ℝ) := zero_lt_one.trans_le hF_ge1
  have hΦbd := energyPotential_le hCstep_pos.le (η := η)
    (show (0 : ℝ) ≤ (#(complete d (Fin n)).edges : ℝ) / (singleTuranNumber F n : ℝ) by positivity)
  have hexp_le : Real.exp ((C_base + energyPotential C_step η
      ((#(complete d (Fin n)).edges : ℝ) / (singleTuranNumber F n : ℝ))) *
      (singleTuranNumber F n : ℝ)) ≤ (2 : ℝ) ^ (C * (singleTuranNumber F n : ℝ)) := by
    have hpow2 : (2 : ℝ) ^ (C * (singleTuranNumber F n : ℝ)) =
        Real.exp ((C * Real.log 2) * (singleTuranNumber F n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hCeq : C * Real.log 2 = C_base + C_step := by
      dsimp only [C]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hpow2, hCeq, Real.exp_le_exp]; exact mul_le_mul_of_nonneg_right (by linarith) hfn_pos.le
  refine ⟨n, le_trans (le_max_left N₀ 2) hn_ge, ?_⟩
  rw [hfree_eq]; exact hcomplete.trans hexp_le
end SparseEnumerationTheorem

/-! ### 5. Concrete witness for `maxUniformDensity` -/
section Witnesses
/-- The `2`-edge path `{{0, 1}, {1, 2}}` on `Fin 3`. -/
def twoEdgePathFin3 : UniformHypergraph 2 (Fin 3) where
  edges := {{0, 1}, {1, 2}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> decide

/-- Exact evaluation witness: `(twoEdgePathFin3).maxUniformDensity = 1`. -/
theorem maxUniformDensity_twoEdgePathFin3 : twoEdgePathFin3.maxUniformDensity = 1 := by
  have hcards : #twoEdgePathFin3.edges = 2 := by
    change #({({0, 1} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))) = 2; decide
  refine le_antisymm (maxUniformDensity_le zero_le_one fun S hS hS2 ↦ ?_) ?_
  · have hSc : #S = 2 := by have := card_le_card hS; omega
    have hbi : #(S.biUnion id) = 3 := by
      have := d_lt_card_biUnion hS hS2
      have : #(S.biUnion id) ≤ 3 := by simpa [Fintype.card_fin] using card_le_univ (S.biUnion id)
      omega
    rw [hSc, hbi]; norm_num
  · have hbi : #(twoEdgePathFin3.edges.biUnion id) = 3 := by
      have := d_lt_card_biUnion (F := twoEdgePathFin3) Subset.rfl (by omega)
      have : #(twoEdgePathFin3.edges.biUnion id) ≤ 3 := by
        simpa [Fintype.card_fin] using card_le_univ (twoEdgePathFin3.edges.biUnion id)
      omega
    have hdiv := div_le_maxUniformDensity (F := twoEdgePathFin3) Subset.rfl (by omega)
    rw [hcards, hbi] at hdiv; norm_num at hdiv; exact hdiv
end Witnesses
end TauCeti.UniformHypergraph
