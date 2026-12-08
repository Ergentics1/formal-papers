/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra

/-!
# Complement Spectra, Delsarte's Clique Bound, and Clique-Cover Lower Bounds

This module develops complement adjacency spectra of regular and strongly regular graphs,
Delsarte's clique bound on strongly regular graphs, general clique-cover lower bounds, and
sharpness witnesses:

1. **Complement spectra of regular and strongly regular graphs**:
   For a `k`-regular finite simple graph `G`, `Gᶜ.adjMatrix ℝ = J - 1 - G.adjMatrix ℝ` scales
   `1` by `|V| - 1 - k` and satisfies `Gᶜ.adjEuclideanEigenspace (-1 - θ) ⊓ {1}ᗮ =
   G.adjEuclideanEigenspace θ ⊓ {1}ᗮ`, yielding the exact complement spectrum multiset
   `Gᶜ.spectrumMultiset = {(|V| - 1 - k : ℝ)} + (G.spectrumMultiset.erase k).map (-1 - ·)` and
   identifying the least eigenvalue of `Gᶜ` when `k + 1 < |V|`. For a strongly regular graph
   `G.IsSRGWith n k ℓ μ` (`0 < μ`, `k + 1 < n`), this yields `IsSRGWith.compl_spectrumMultiset_eq`,
   `IsSRGWith.eigenvalues₀_last_compl_eq` (showing the least eigenvalue of `Gᶜ` is
   `-1 - srgEigPos k ℓ μ < 0`), and the explicit complement formulas `srgEigPos_compl` and
   `srgEigNeg_compl` when `0 < n - (2 * k - ℓ)`.
2. **Delsarte's clique bound and clique-cover lower bounds**:
   Combining Hoffman's ratio bound on `Gᶜ` with the SRG parameter identity
   `k * (k - ℓ - 1) = (n - k - 1) * μ` proves the exact ratio identity
   `-n * (-1 - r) / ((n - k - 1) - (-1 - r)) = 1 - k / s` (`IsSRGWith.hoffman_ratio_compl_eq`)
   and Delsarte's bound `(G.cliqueNum : ℝ) ≤ 1 - (k : ℝ) / srgEigNeg k ℓ μ`
   (`IsSRGWith.cliqueNum_le_one_sub_div`), alongside the general clique-cover bound
   `Fintype.card V ≤ G.cliqueNum * G.cliqueCoverNumber.toNat`
   (`card_le_cliqueNum_mul_cliqueCoverNumber`) and its SRG specialization
   `(n : ℝ) / (1 - (k : ℝ) / srgEigNeg k ℓ μ) ≤ (G.cliqueCoverNumber.toNat : ℝ)`.
3. **Witnesses and sharpness**:
   Tight equality on `cycleGraph 4` (`2 = 1 - 2 / (-2)`), strict SRG bound on `cycleGraph 5`
   (`2 < √5`), and the triangular-prism counterexample `(cycleGraph 6)ᶜ` (`K_3 □ K_2`), which is
   connected, `3`-regular on `6` vertices, not strongly regular, has least eigenvalue `-2`, and
   violates Delsarte's formula (`1 - 3 / (-2) = 5 / 2 < 3 = (cycleGraph 6)ᶜ.cliqueNum`).

## Main declarations

- **Complement spectra**: `SimpleGraph.compl_adjMatrix_mulVec`,
  `SimpleGraph.IsRegularOfDegree.compl_adjMatrix_mulVec_one`,
  `SimpleGraph.mem_adjEuclideanEigenspace_compl_iff_of_sum_eq_zero`,
  `SimpleGraph.mem_adjEuclideanEigenspace_compl_iff_of_mem_orthogonal`,
  `SimpleGraph.adjEuclideanEigenspace_compl_inf_orthogonal_eq`,
  `SimpleGraph.IsRegularOfDegree.adjEuclideanEigenspace_compl_eq_of_ne`,
  `SimpleGraph.IsRegularOfDegree.compl_spectrumMultiset_eq`,
  `SimpleGraph.IsRegularOfDegree.eigenvalues₀_last_compl_eq`,
  `SimpleGraph.IsSRGWith.srgEigNeg_lt_zero`, `SimpleGraph.IsSRGWith.zero_le_srgEigPos`,
  `SimpleGraph.IsSRGWith.spectrumMultiset_eq`, `SimpleGraph.IsSRGWith.compl_spectrumMultiset_eq`,
  `SimpleGraph.IsSRGWith.eigenvalues₀_last_compl_eq`,
  `SimpleGraph.IsSRGWith.srgDiscriminant_compl`, `SimpleGraph.IsSRGWith.srgEigPos_compl`,
  `SimpleGraph.IsSRGWith.srgEigNeg_compl`, `SimpleGraph.IsSRGWith.compl_hasThreeEigenvalues`.
- **Delsarte clique & clique-cover bounds**: `SimpleGraph.IsSRGWith.hoffman_ratio_compl_eq`,
  `SimpleGraph.IsSRGWith.one_lt_one_sub_div`,
  `SimpleGraph.IsSRGWith.lovaszTheta_compl_le_one_sub_div`,
  `SimpleGraph.IsSRGWith.cliqueNum_le_one_sub_div`,
  `SimpleGraph.card_le_cliqueNum_mul_cliqueCoverNumber`,
  `SimpleGraph.card_div_cliqueNum_le_cliqueCoverNumber`,
  `SimpleGraph.IsSRGWith.div_one_sub_div_le_cliqueCoverNumber`.
- **Witnesses & sharpness**: `SimpleGraph.cliqueNum_cycleGraph_four`,
  `SimpleGraph.cliqueNum_cycleGraph_four_eq_delsarte`,
  `SimpleGraph.cliqueCoverNumber_cycleGraph_four`,
  `SimpleGraph.cliqueNum_cycleGraph_five_lt_delsarte`,
  `SimpleGraph.connected_compl_cycleGraph_six`,
  `SimpleGraph.isRegularOfDegree_compl_cycleGraph_six`,
  `SimpleGraph.not_isSRGWith_compl_cycleGraph_six`,
  `SimpleGraph.spectrumMultiset_cycleGraph_six`,
  `SimpleGraph.spectrumMultiset_compl_cycleGraph_six`,
  `SimpleGraph.eigenvalues₀_last_compl_cycleGraph_six`,
  `SimpleGraph.cliqueNum_compl_cycleGraph_six`,
  `SimpleGraph.delsarte_bound_fails_compl_cycleGraph_six`.
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix

namespace SimpleGraph

open PaperLib.SimpleGraph (cliqueCoverNumber cliqueCoverNumber_le_iff_isCliqueCoverable
  cliqueCoverNumber_ne_top_of_finite isCliqueCoverable_iff_exists_isCliquePartition
  isCliqueCoverable_toNat_cliqueCoverNumber lovaszTheta)

/-! ### 1. Complement Spectra of Regular and Strongly Regular Graphs -/

section ComplementRegular

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma compl_adjMatrix_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Gᶜ.adjMatrix ℝ = Matrix.of (fun _ _ : V ↦ (1 : ℝ)) - 1 - G.adjMatrix ℝ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [adjMatrix_apply]
  · by_cases hadj : G.Adj u v <;>
      simp [adjMatrix_apply, compl_adj, Matrix.one_apply_ne huv, huv, hadj]

/-- Action of the complement adjacency matrix `Gᶜ.adjMatrix ℝ` on `v : V → ℝ`:
`A(Gᶜ) v = (∑ i, v i) • 1 - v - A(G) v`. -/
theorem compl_adjMatrix_mulVec [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V → ℝ) :
    Gᶜ.adjMatrix ℝ *ᵥ v = ((∑ i : V, v i) • (1 : V → ℝ)) - v - G.adjMatrix ℝ *ᵥ v := by
  rw [compl_adjMatrix_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext u
  simp [Matrix.mulVec, dotProduct]

/-- For a `k`-regular graph `G`, the constant-ones vector `1` is an eigenvector of `Gᶜ.adjMatrix ℝ`
with eigenvalue `|V| - 1 - k`. -/
theorem IsRegularOfDegree.compl_adjMatrix_mulVec_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    Gᶜ.adjMatrix ℝ *ᵥ (1 : V → ℝ) = ((Fintype.card V : ℝ) - 1 - (k : ℝ)) • (1 : V → ℝ) := by
  rw [compl_adjMatrix_mulVec]
  have hG1 : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (k : ℝ) • (1 : V → ℝ) := by
    ext v
    simpa [Pi.one_def] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  rw [hG1]
  ext u
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- For a `k`-regular graph `G`, `WithLp.toLp 2 (1 : V → ℝ)` belongs to
`Gᶜ.adjEuclideanEigenspace ((Fintype.card V : ℝ) - 1 - k)`. -/
theorem IsRegularOfDegree.one_mem_adjEuclideanEigenspace_compl [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    WithLp.toLp 2 (1 : V → ℝ) ∈
      Gᶜ.adjEuclideanEigenspace ((Fintype.card V : ℝ) - 1 - (k : ℝ)) := by
  rw [Gᶜ.mem_adjEuclideanEigenspace_iff]
  exact hreg.compl_adjMatrix_mulVec_one

private lemma inner_one_eq_sum (x : EuclideanSpace ℝ V) :
    ⟪x, WithLp.toLp 2 (1 : V → ℝ)⟫_ℝ = ∑ i : V, x i := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply, conj_trivial]

private lemma mem_orthogonal_span_one_iff (x : EuclideanSpace ℝ V) :
    x ∈ (Submodule.span ℝ {WithLp.toLp 2 (1 : V → ℝ)})ᗮ ↔ ∑ i : V, x i = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_one_eq_sum]

/-- On vectors with coordinate sum zero, `Gᶜ.adjEuclideanEigenspace (-1 - θ)` coincides with
`G.adjEuclideanEigenspace θ`. -/
theorem mem_adjEuclideanEigenspace_compl_iff_of_sum_eq_zero [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {θ : ℝ} {x : EuclideanSpace ℝ V} (hsum : ∑ i : V, x i = 0) :
    x ∈ Gᶜ.adjEuclideanEigenspace (-1 - θ) ↔ x ∈ G.adjEuclideanEigenspace θ := by
  rw [Gᶜ.mem_adjEuclideanEigenspace_iff, G.mem_adjEuclideanEigenspace_iff,
    compl_adjMatrix_mulVec, hsum, zero_smul, zero_sub]
  constructor
  · intro h
    ext u
    have hu := congrFun h u
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢
    linarith
  · intro h
    rw [h]
    ext u
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- On the orthogonal complement `{1}ᗮ` of the all-ones vector, `Gᶜ.adjEuclideanEigenspace (-1 - θ)`
coincides with `G.adjEuclideanEigenspace θ`. -/
theorem mem_adjEuclideanEigenspace_compl_iff_of_mem_orthogonal [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {θ : ℝ} {x : EuclideanSpace ℝ V}
    (hx : x ∈ (Submodule.span ℝ {WithLp.toLp 2 (1 : V → ℝ)})ᗮ) :
    x ∈ Gᶜ.adjEuclideanEigenspace (-1 - θ) ↔ x ∈ G.adjEuclideanEigenspace θ :=
  mem_adjEuclideanEigenspace_compl_iff_of_sum_eq_zero G ((mem_orthogonal_span_one_iff x).mp hx)

/-- Intersecting `Gᶜ.adjEuclideanEigenspace (-1 - θ)` with `{1}ᗮ` recovers
`G.adjEuclideanEigenspace θ ⊓ {1}ᗮ`. -/
theorem adjEuclideanEigenspace_compl_inf_orthogonal_eq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (θ : ℝ) :
    Gᶜ.adjEuclideanEigenspace (-1 - θ) ⊓
        (Submodule.span ℝ {WithLp.toLp 2 (1 : V → ℝ)})ᗮ =
      G.adjEuclideanEigenspace θ ⊓ (Submodule.span ℝ {WithLp.toLp 2 (1 : V → ℝ)})ᗮ := by
  ext x
  simp only [Submodule.mem_inf]
  exact and_congr_left fun hx ↦ mem_adjEuclideanEigenspace_compl_iff_of_mem_orthogonal G hx

private lemma one_mem_adjEuclideanEigenspace_of_regular [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    WithLp.toLp 2 (1 : V → ℝ) ∈ G.adjEuclideanEigenspace (k : ℝ) := by
  rw [G.mem_adjEuclideanEigenspace_iff]
  ext v
  simpa [Pi.one_def] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)

private lemma adjEuclideanEigenspace_le_orthogonal_span_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d θ : ℝ} (h1 : WithLp.toLp 2 (1 : V → ℝ) ∈ G.adjEuclideanEigenspace d)
    (hne : θ ≠ d) :
    G.adjEuclideanEigenspace θ ≤ (Submodule.span ℝ {WithLp.toLp 2 (1 : V → ℝ)})ᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  exact G.isOrtho_adjEuclideanEigenspace hne.symm h1 x hx

/-- For a `k`-regular graph `G`, whenever `θ ≠ k` and `θ ≠ k - |V|`, the `(-1 - θ)`-eigenspace
of `Gᶜ` coincides with the `θ`-eigenspace of `G`. -/
theorem IsRegularOfDegree.adjEuclideanEigenspace_compl_eq_of_ne [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {θ : ℝ} (hθ₁ : θ ≠ (k : ℝ)) (hθ₂ : θ ≠ (k : ℝ) - (Fintype.card V : ℝ)) :
    Gᶜ.adjEuclideanEigenspace (-1 - θ) = G.adjEuclideanEigenspace θ := by
  have hle1 : G.adjEuclideanEigenspace θ ≤
      (Submodule.span ℝ {WithLp.toLp 2 (1 : V → ℝ)})ᗮ :=
    adjEuclideanEigenspace_le_orthogonal_span_one
      (one_mem_adjEuclideanEigenspace_of_regular hreg) hθ₁
  have hne2 : -1 - θ ≠ (Fintype.card V : ℝ) - 1 - (k : ℝ) := fun h ↦ hθ₂ (by linarith)
  have hle2 : Gᶜ.adjEuclideanEigenspace (-1 - θ) ≤
      (Submodule.span ℝ {WithLp.toLp 2 (1 : V → ℝ)})ᗮ :=
    adjEuclideanEigenspace_le_orthogonal_span_one hreg.one_mem_adjEuclideanEigenspace_compl hne2
  calc Gᶜ.adjEuclideanEigenspace (-1 - θ)
      = Gᶜ.adjEuclideanEigenspace (-1 - θ) ⊓
          (Submodule.span ℝ {WithLp.toLp 2 (1 : V → ℝ)})ᗮ := (inf_of_le_left hle2).symm
    _ = G.adjEuclideanEigenspace θ ⊓ (Submodule.span ℝ {WithLp.toLp 2 (1 : V → ℝ)})ᗮ :=
          adjEuclideanEigenspace_compl_inf_orthogonal_eq G θ
    _ = G.adjEuclideanEigenspace θ := inf_of_le_left hle1

private lemma finrank_adjEuclideanEigenspace_eq_one_add_inf_orthogonal [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℝ}
    (h1 : WithLp.toLp 2 (1 : V → ℝ) ∈ G.adjEuclideanEigenspace d) :
    Module.finrank ℝ (G.adjEuclideanEigenspace d) =
      1 + Module.finrank ℝ ↥(G.adjEuclideanEigenspace d ⊓
        (Submodule.span ℝ {WithLp.toLp 2 (1 : V → ℝ)})ᗮ) := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
  let S₁ : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ {ones}
  have hones_ne : ones ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0
    have := congrArg (fun z : EuclideanSpace ℝ V ↦ z v₀) h0
    simp [ones] at this
  have hS₁_le : S₁ ≤ G.adjEuclideanEigenspace d :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr h1
  have hsup : S₁ ⊔ (G.adjEuclideanEigenspace d ⊓ S₁ᗮ) = G.adjEuclideanEigenspace d := by
    refine le_antisymm (sup_le hS₁_le inf_le_left) fun x hx ↦ ?_
    let c : ℝ := (∑ i : V, x i) / (Fintype.card V : ℝ)
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hy_orth : x - c • ones ∈ S₁ᗮ := by
      rw [mem_orthogonal_span_one_iff]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ones, Pi.one_apply, mul_one,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
      field_simp [hcard_ne]
      ring
    have hy_mem : x - c • ones ∈ G.adjEuclideanEigenspace d :=
      sub_mem hx (hS₁_le (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton ones))))
    rw [show x = c • ones + (x - c • ones) by abel]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton ones))) ⟨hy_mem, hy_orth⟩
  have hdisj : S₁ ⊓ (G.adjEuclideanEigenspace d ⊓ S₁ᗮ) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, _, hx2⟩
    have h0 : ⟪x, x⟫_ℝ = 0 := (Submodule.mem_orthogonal' S₁ x).mp hx2 x hx1
    exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp h0)
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq S₁ (G.adjEuclideanEigenspace d ⊓ S₁ᗮ)
  rw [hsup, hdisj, finrank_bot, add_zero, finrank_span_singleton hones_ne] at hfin
  dsimp only [S₁, ones] at hfin
  exact hfin

private lemma count_spectrumMultiset_eq_finrank_inf_orthogonal [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℝ}
    (h1 : WithLp.toLp 2 (1 : V → ℝ) ∈ G.adjEuclideanEigenspace d) (θ : ℝ) :
    (G.spectrumMultiset.erase d).count θ =
      Module.finrank ℝ ↥(G.adjEuclideanEigenspace θ ⊓
        (Submodule.span ℝ {WithLp.toLp 2 (1 : V → ℝ)})ᗮ) := by
  by_cases hθ : θ = d
  · subst hθ
    rw [Multiset.count_erase_self, count_spectrumMultiset_eq_eigenvalueMultiplicity,
      ← G.finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity,
      finrank_adjEuclideanEigenspace_eq_one_add_inf_orthogonal h1]
    omega
  · rw [Multiset.count_erase_of_ne hθ, count_spectrumMultiset_eq_eigenvalueMultiplicity,
      ← G.finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity,
      inf_of_le_left (adjEuclideanEigenspace_le_orthogonal_span_one h1 hθ)]

/-- **Complement spectrum of a regular graph**: for any `k`-regular graph `G` on a nonempty
finite vertex set, the adjacency spectrum multiset of `Gᶜ` is
`{(|V| - 1 - k : ℝ)} + (G.spectrumMultiset.erase k).map (fun θ ↦ -1 - θ)`. -/
theorem IsRegularOfDegree.compl_spectrumMultiset_eq [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    Gᶜ.spectrumMultiset =
      Multiset.replicate 1 ((Fintype.card V : ℝ) - 1 - (k : ℝ)) +
        (G.spectrumMultiset.erase (k : ℝ)).map (fun θ ↦ -1 - θ) := by
  let k' : ℝ := (Fintype.card V : ℝ) - 1 - (k : ℝ)
  have h1G := one_mem_adjEuclideanEigenspace_of_regular hreg
  have h1Gc := hreg.one_mem_adjEuclideanEigenspace_compl
  have hinj : Function.Injective (fun θ : ℝ ↦ -1 - θ) := fun a b h ↦ by linarith
  ext μ
  have hcount_Gc : Gᶜ.spectrumMultiset.count μ =
      (if μ = k' then 1 else 0) + (Gᶜ.spectrumMultiset.erase k').count μ := by
    by_cases hμ : μ = k'
    · subst hμ
      have hk'_mem : k' ∈ Gᶜ.spectrumMultiset := by
        rw [mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
          ← Gᶜ.finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity,
          finrank_adjEuclideanEigenspace_eq_one_add_inf_orthogonal h1Gc]
        omega
      have hite : (if k' = k' then 1 else 0) = 1 := by simp
      rw [hite, Multiset.count_erase_self]
      have hpos : 0 < Gᶜ.spectrumMultiset.count k' := Multiset.count_pos.mpr hk'_mem
      omega
    · have hite : (if μ = k' then 1 else 0) = 0 := by simp [hμ]
      rw [hite, zero_add, Multiset.count_erase_of_ne hμ]
  rw [hcount_Gc, Multiset.count_add, Multiset.count_replicate,
    show (if k' = μ then 1 else 0) = (if μ = k' then 1 else 0) by simp only [eq_comm]]
  congr 1
  have hmap : ((G.spectrumMultiset.erase (k : ℝ)).map (fun θ ↦ -1 - θ)).count μ =
      (G.spectrumMultiset.erase (k : ℝ)).count (-1 - μ) := by
    simpa [show -1 - (-1 - μ) = μ by ring] using
      Multiset.count_map_eq_count' (fun θ : ℝ ↦ -1 - θ) (G.spectrumMultiset.erase (k : ℝ))
        hinj (-1 - μ)
  rw [hmap, count_spectrumMultiset_eq_finrank_inf_orthogonal h1Gc μ,
    count_spectrumMultiset_eq_finrank_inf_orthogonal h1G (-1 - μ),
    show μ = -1 - (-1 - μ) by ring, adjEuclideanEigenspace_compl_inf_orthogonal_eq G (-1 - μ),
    show -1 - (-1 - μ) = μ by ring]

private lemma adjEigenvalues_zero_eq_of_regular [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (k : ℝ) := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  have hAv : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (k : ℝ) • (1 : V → ℝ) := by
    ext v
    simpa [Pi.one_def] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, adjSpectralRadius_def,
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hAv]

/-- **Least complement eigenvalue of a regular graph**: if `G` is `k`-regular with `k + 1 < |V|`,
then the least adjacency eigenvalue of `Gᶜ` equals `-1 - G.adjEigenvalues ⟨1, ...⟩`, and is
strictly negative. -/
theorem IsRegularOfDegree.eigenvalues₀_last_compl_eq [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hkn : k + 1 < Fintype.card V) :
    let hAc := (Gᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian
    hAc.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt (by omega) one_pos⟩ =
        -1 - G.adjEigenvalues ⟨1, by omega⟩ ∧
      -1 - G.adjEigenvalues ⟨1, by omega⟩ < 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  intro hAc
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt (by omega) one_pos⟩
  let idx0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let idx1 : Fin (Fintype.card V) := ⟨1, by omega⟩
  have h0_eq : G.adjEigenvalues idx0 = (k : ℝ) := adjEigenvalues_zero_eq_of_regular hreg
  have herase : G.spectrumMultiset.erase (k : ℝ) =
      Multiset.map G.adjEigenvalues (Finset.univ.erase idx0).val := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues]
    have huniv : Finset.univ.val = idx0 ::ₘ (Finset.univ.erase idx0).val := by
      simp
    rw [huniv, Multiset.map_cons, h0_eq, Multiset.erase_cons_head]
  have hmin_mem : -1 - G.adjEigenvalues idx1 ∈ Gᶜ.spectrumMultiset := by
    rw [hreg.compl_spectrumMultiset_eq, Multiset.mem_add]
    right
    rw [herase, Multiset.mem_map]
    refine ⟨G.adjEigenvalues idx1, Multiset.mem_map.mpr ⟨idx1, ?_, rfl⟩, rfl⟩
    rw [Finset.mem_val, Finset.mem_erase]
    exact ⟨by simp [idx0, idx1, Fin.ext_iff], Finset.mem_univ idx1⟩
  have hmin_le : hAc.eigenvalues₀ last ≤ -1 - G.adjEigenvalues idx1 := by
    have hr := hmin_mem
    rw [spectrumMultiset_def, hAc.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map] at hr
    obtain ⟨j, _, hj⟩ := hr
    rw [← hj]
    exact hAc.eigenvalues₀_antitone (Nat.le_sub_one_of_lt j.is_lt)
  have hreg_c : Gᶜ.IsRegularOfDegree (Fintype.card V - k - 1) := by
    rw [Nat.sub_sub, add_comm, ← Nat.sub_sub]
    exact hreg.compl
  have hlt0 : hAc.eigenvalues₀ last < 0 :=
    Gᶜ.eigenvalues₀_last_adjMatrix_lt_zero hreg_c (by omega)
  have hlast_mem : hAc.eigenvalues₀ last ∈ Gᶜ.spectrumMultiset := by
    rw [spectrumMultiset_def, hAc.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map]
    exact ⟨last, Finset.mem_univ last, rfl⟩
  rw [hreg.compl_spectrumMultiset_eq, Multiset.mem_add] at hlast_mem
  have hne_k' : hAc.eigenvalues₀ last ≠ (Fintype.card V : ℝ) - 1 - (k : ℝ) := by
    have hk' : (0 : ℝ) < (Fintype.card V : ℝ) - 1 - (k : ℝ) := by
      have : (k : ℝ) + 1 < (Fintype.card V : ℝ) := by exact_mod_cast hkn
      linarith
    linarith
  have hle_min : -1 - G.adjEigenvalues idx1 ≤ hAc.eigenvalues₀ last := by
    rcases hlast_mem with hk' | hmap
    · exact absurd (Multiset.eq_of_mem_replicate hk') hne_k'
    · rw [herase, Multiset.mem_map] at hmap
      obtain ⟨_, hmem, heq⟩ := hmap
      rw [Multiset.mem_map] at hmem
      obtain ⟨i, hi, rfl⟩ := hmem
      have hi0 : i ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_val.mp hi)).1
      have h1le : idx1 ≤ i := by
        change 1 ≤ i.val
        have : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
        omega
      have hanti := G.adjEigenvalues_antitone h1le
      linarith
  have heq : hAc.eigenvalues₀ last = -1 - G.adjEigenvalues idx1 := le_antisymm hmin_le hle_min
  exact ⟨heq, heq ▸ hlt0⟩

end ComplementRegular

section ComplementSRG

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- For a strongly regular graph with `0 < μ` and `k + 1 < n`, the smaller non-principal
eigenvalue satisfies `srgEigNeg k ℓ μ < 0`. -/
theorem IsSRGWith.srgEigNeg_lt_zero (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    srgEigNeg k ℓ μ < 0 := by
  have hlt := hG.srgEigNeg_lt_srgEigPos hμ hkn
  rcases lt_or_eq_of_le (hG.μ_le_k hkn) with hμk | hμk
  · have hμkR : (μ : ℝ) - (k : ℝ) < 0 := by
      have : (μ : ℝ) < (k : ℝ) := by exact_mod_cast hμk
      linarith
    have hmul : srgEigPos k ℓ μ * srgEigNeg k ℓ μ < 0 := by
      rwa [srgEigPos_mul_srgEigNeg (hG.srgDiscriminant_pos hμ hkn).le]
    by_contra! hnn
    have hrpos : 0 < srgEigPos k ℓ μ := lt_of_le_of_lt hnn hlt
    nlinarith
  · have hlkR : (ℓ : ℝ) < (k : ℝ) := by exact_mod_cast (hG.add_one_lt_k hμ hkn).trans_le' (by omega)
    have hsum : srgEigPos k ℓ μ + srgEigNeg k ℓ μ < 0 := by
      rw [srgEigPos_add_srgEigNeg, hμk]
      linarith
    linarith

/-- For a strongly regular graph with `0 < μ` and `k + 1 < n`, the larger non-principal
eigenvalue satisfies `0 ≤ srgEigPos k ℓ μ`. -/
theorem IsSRGWith.zero_le_srgEigPos (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    0 ≤ srgEigPos k ℓ μ := by
  have hmul : srgEigPos k ℓ μ * srgEigNeg k ℓ μ ≤ 0 := by
    rw [srgEigPos_mul_srgEigNeg (hG.srgDiscriminant_pos hμ hkn).le]
    have hμk : (μ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hG.μ_le_k hkn
    linarith
  have hsneg := hG.srgEigNeg_lt_zero hμ hkn
  nlinarith

/-- The real adjacency spectrum multiset of a strongly regular graph with `0 < μ` and `k + 1 < n`.
-/
theorem IsSRGWith.spectrumMultiset_eq [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    G.spectrumMultiset =
      Multiset.replicate 1 (k : ℝ) +
        Multiset.replicate (G.eigenvalueMultiplicity (srgEigPos k ℓ μ)) (srgEigPos k ℓ μ) +
        Multiset.replicate (G.eigenvalueMultiplicity (srgEigNeg k ℓ μ)) (srgEigNeg k ℓ μ) := by
  have hthree := hG.hasThreeEigenvalues hμ hkn
  have hkr : (k : ℝ) ≠ srgEigPos k ℓ μ := hthree.lt_right.ne'
  have hks : (k : ℝ) ≠ srgEigNeg k ℓ μ := (hthree.lt_left.trans hthree.lt_right).ne'
  have hrs : srgEigPos k ℓ μ ≠ srgEigNeg k ℓ μ := hthree.lt_left.ne'
  ext θ
  simp only [Multiset.count_add, Multiset.count_replicate,
    count_spectrumMultiset_eq_eigenvalueMultiplicity]
  by_cases hkθ : θ = (k : ℝ)
  · subst hkθ; simp [hG.eigenvalueMultiplicity_k hμ hkn, hkr.symm, hks.symm]
  · by_cases hrθ : θ = srgEigPos k ℓ μ
    · subst hrθ; simp [hkr, hrs.symm]
    · by_cases hsθ : θ = srgEigNeg k ℓ μ
      · subst hsθ; simp [hks, hrs]
      · have hnot : θ ∉ G.spectrumMultiset := fun hm ↦ by
          rcases hthree.mem_spectrum_imp θ hm with rfl | rfl | rfl <;> contradiction
        rw [← count_spectrumMultiset_eq_eigenvalueMultiplicity, Multiset.count_eq_zero.mpr hnot]
        simp [Ne.symm hkθ, Ne.symm hrθ, Ne.symm hsθ]

/-- **Complement spectrum of a strongly regular graph**: for `hG : G.IsSRGWith n k ℓ μ` with
`0 < μ` and `k + 1 < n`,
`Gᶜ.spectrumMultiset = Multiset.replicate 1 (n - 1 - k) + Multiset.replicate g (-1 - s) +`
`Multiset.replicate f (-1 - r)`. -/
theorem IsSRGWith.compl_spectrumMultiset_eq [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    Gᶜ.spectrumMultiset =
      Multiset.replicate 1 ((n : ℝ) - 1 - k) +
        Multiset.replicate (G.eigenvalueMultiplicity (srgEigNeg k ℓ μ)) (-1 - srgEigNeg k ℓ μ) +
        Multiset.replicate (G.eigenvalueMultiplicity (srgEigPos k ℓ μ)) (-1 - srgEigPos k ℓ μ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (hG.card ▸ by omega)
  rw [hG.regular.compl_spectrumMultiset_eq, hG.card, hG.spectrumMultiset_eq hμ hkn]
  have hcons : Multiset.replicate 1 (k : ℝ) +
      Multiset.replicate (G.eigenvalueMultiplicity (srgEigPos k ℓ μ)) (srgEigPos k ℓ μ) +
      Multiset.replicate (G.eigenvalueMultiplicity (srgEigNeg k ℓ μ)) (srgEigNeg k ℓ μ) =
      (k : ℝ) ::ₘ
        (Multiset.replicate (G.eigenvalueMultiplicity (srgEigPos k ℓ μ)) (srgEigPos k ℓ μ) +
        Multiset.replicate (G.eigenvalueMultiplicity (srgEigNeg k ℓ μ)) (srgEigNeg k ℓ μ)) := by
    rw [add_assoc, Multiset.replicate_one, Multiset.singleton_add]
  rw [hcons, Multiset.erase_cons_head, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_replicate, add_comm (Multiset.replicate _ (-1 - srgEigPos k ℓ μ)), ← add_assoc]

/-- **Least complement eigenvalue of a strongly regular graph**: for `hG : G.IsSRGWith n k ℓ μ`
with `0 < μ` and `k + 1 < n`, the least adjacency eigenvalue of `Gᶜ` equals `-1 - srgEigPos k ℓ μ`,
and satisfies `-1 - srgEigPos k ℓ μ < 0`. -/
theorem IsSRGWith.eigenvalues₀_last_compl_eq [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    let hAc := (Gᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian
    hAc.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt (by rw [hG.card]; omega) one_pos⟩ =
        -1 - srgEigPos k ℓ μ ∧
      -1 - srgEigPos k ℓ μ < 0 := by
  intro hAc
  let last : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt (by rw [hG.card]; omega) one_pos⟩
  have hpos_r : 0 ≤ srgEigPos k ℓ μ := hG.zero_le_srgEigPos hμ hkn
  have hneg_lt : -1 - srgEigPos k ℓ μ < 0 := by linarith
  have hmult_pos : 0 < G.eigenvalueMultiplicity (srgEigPos k ℓ μ) :=
    (hG.hasThreeEigenvalues hμ hkn).eigenvalueMultiplicity_θ₁_pos
  have hmem_r : -1 - srgEigPos k ℓ μ ∈ Gᶜ.spectrumMultiset := by
    rw [hG.compl_spectrumMultiset_eq hμ hkn]
    simp only [Multiset.mem_add, Multiset.mem_replicate]
    right
    exact ⟨hmult_pos.ne', trivial⟩
  have hle : hAc.eigenvalues₀ last ≤ -1 - srgEigPos k ℓ μ := by
    rw [spectrumMultiset_def, hAc.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map] at hmem_r
    obtain ⟨j, _, hj⟩ := hmem_r
    rw [← hj]
    exact hAc.eigenvalues₀_antitone (Nat.le_sub_one_of_lt j.is_lt)
  have hlast_mem : hAc.eigenvalues₀ last ∈ Gᶜ.spectrumMultiset := by
    rw [spectrumMultiset_def, hAc.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map]
    exact ⟨last, Finset.mem_univ last, rfl⟩
  rw [hG.compl_spectrumMultiset_eq hμ hkn] at hlast_mem
  have hge : -1 - srgEigPos k ℓ μ ≤ hAc.eigenvalues₀ last := by
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hlast_mem
    rcases hlast_mem with (⟨_, hk'⟩ | ⟨_, hs'⟩) | ⟨_, hr'⟩
    · have hk_lt : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hkn
      linarith
    · have hsr := hG.srgEigNeg_lt_srgEigPos hμ hkn
      linarith
    · linarith
  exact ⟨le_antisymm hle hge, hneg_lt⟩

private lemma two_mul_k_sub_μ_add_two_le (hG : G.IsSRGWith n k ℓ μ) (hkn : k + 1 < n) :
    2 * k - μ + 2 ≤ n := by
  classical
  have hntop := hG.ne_top hkn
  obtain ⟨u, v, huv, hnuv⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra h; push Not at h
    exact hntop (by ext a b; exact ⟨fun hadj ↦ hadj.ne, h a b⟩)
  have hdisj : Disjoint ({u, v} : Finset V) (G.neighborFinset u ∪ G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw huw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_union, mem_neighborFinset] at huw
    rcases hw with rfl | rfl
    · exact huw.elim (G.loopless.irrefl _) (fun h ↦ hnuv h.symm)
    · exact huw.elim hnuv (G.loopless.irrefl _)
  have hcard_pair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hcard_union : (G.neighborFinset u ∪ G.neighborFinset v).card = 2 * k - μ :=
    hG.card_neighborFinset_union_of_not_adj huv hnuv
  have hle : ({u, v} ∪ (G.neighborFinset u ∪ G.neighborFinset v)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hcard_pair, hcard_union, hG.card] at hle
  omega

private lemma compl_params_cast_real (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) (hμ' : 0 < n - (2 * k - ℓ)) :
    ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 ∧
      ((n - (2 * k - μ) - 2 : ℕ) : ℝ) = (n : ℝ) - (2 * (k : ℝ) - (μ : ℝ)) - 2 ∧
      ((n - (2 * k - ℓ) : ℕ) : ℝ) = (n : ℝ) - (2 * (k : ℝ) - (ℓ : ℝ)) := by
  have hlk := hG.add_one_lt_k hμ hkn
  have hμk := hG.μ_le_k hkn
  have h2kμ := two_mul_k_sub_μ_add_two_le hG hkn
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_mul, Nat.cast_ofNat]
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]

/-- The discriminant of the complement of a strongly regular graph `G.IsSRGWith n k ℓ μ` (with
`0 < μ`, `k + 1 < n`, and `0 < n - (2 * k - ℓ)`) equals `srgDiscriminant k ℓ μ`. -/
theorem IsSRGWith.srgDiscriminant_compl (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    (hμ' : 0 < n - (2 * k - ℓ)) :
    srgDiscriminant (n - k - 1) (n - (2 * k - μ) - 2) (n - (2 * k - ℓ)) =
      srgDiscriminant k ℓ μ := by
  obtain ⟨hk', hℓ', hμ''⟩ := compl_params_cast_real hG hμ hkn hμ'
  rw [srgDiscriminant_def, srgDiscriminant_eq_sq_add, hk', hℓ', hμ'']
  ring

/-- The larger non-principal eigenvalue of the complement of a strongly regular graph
`G.IsSRGWith n k ℓ μ` (`0 < μ`, `k + 1 < n`, `0 < n - (2 * k - ℓ)`) equals
`-1 - srgEigNeg k ℓ μ`. -/
theorem IsSRGWith.srgEigPos_compl (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    (hμ' : 0 < n - (2 * k - ℓ)) :
    srgEigPos (n - k - 1) (n - (2 * k - μ) - 2) (n - (2 * k - ℓ)) = -1 - srgEigNeg k ℓ μ := by
  obtain ⟨_, hℓ', hμ''⟩ := compl_params_cast_real hG hμ hkn hμ'
  rw [srgEigPos_def, hG.srgDiscriminant_compl hμ hkn hμ', srgEigNeg_def, hℓ', hμ'']
  ring

/-- The smaller non-principal eigenvalue of the complement of a strongly regular graph
`G.IsSRGWith n k ℓ μ` (`0 < μ`, `k + 1 < n`, `0 < n - (2 * k - ℓ)`) equals
`-1 - srgEigPos k ℓ μ`. -/
theorem IsSRGWith.srgEigNeg_compl (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    (hμ' : 0 < n - (2 * k - ℓ)) :
    srgEigNeg (n - k - 1) (n - (2 * k - μ) - 2) (n - (2 * k - ℓ)) = -1 - srgEigPos k ℓ μ := by
  obtain ⟨_, hℓ', hμ''⟩ := compl_params_cast_real hG hμ hkn hμ'
  rw [srgEigNeg_def, hG.srgDiscriminant_compl hμ hkn hμ', srgEigPos_def, hℓ', hμ'']
  ring

/-- When `0 < μ`, `k + 1 < n`, and `0 < n - (2 * k - ℓ)`, the complement `Gᶜ` is a connected
three-eigenvalue graph with eigenvalues `(n - 1 - k, -1 - srgEigNeg k ℓ μ, -1 - srgEigPos k ℓ μ)`.
-/
theorem IsSRGWith.compl_hasThreeEigenvalues [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) (hμ' : 0 < n - (2 * k - ℓ)) :
    Gᶜ.HasThreeEigenvalues ((n : ℝ) - 1 - k) (-1 - srgEigNeg k ℓ μ) (-1 - srgEigPos k ℓ μ) := by
  have hk_pos := hG.k_pos hμ hkn
  have hthree := hG.compl.hasThreeEigenvalues hμ' (by omega)
  have hk' : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
  rwa [hk', hG.srgEigPos_compl hμ hkn hμ', hG.srgEigNeg_compl hμ hkn hμ'] at hthree

end ComplementSRG

/-! ### 2. Delsarte's Clique Bound and Clique-Cover Lower Bounds -/

section DelsarteAndCliqueCover

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- **Exact SRG Hoffman-ratio identity**: for a strongly regular graph `G.IsSRGWith n k ℓ μ` with
`0 < μ` and `k + 1 < n`, the Hoffman ratio of `Gᶜ` equals `1 - k / srgEigNeg k ℓ μ`. -/
theorem IsSRGWith.hoffman_ratio_compl_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    -(n : ℝ) * (-1 - srgEigPos k ℓ μ) /
        (((n - k - 1 : ℕ) : ℝ) - (-1 - srgEigPos k ℓ μ)) =
      1 - (k : ℝ) / srgEigNeg k ℓ μ := by
  have hΔ := (hG.srgDiscriminant_pos hμ hkn).le
  have hs_ne : srgEigNeg k ℓ μ ≠ 0 := (hG.srgEigNeg_lt_zero hμ hkn).ne
  have hr_nn : 0 ≤ srgEigPos k ℓ μ := hG.zero_le_srgEigPos hμ hkn
  have hnk : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hden : ((n - k - 1 : ℕ) : ℝ) - (-1 - srgEigPos k ℓ μ) ≠ 0 := by
    rw [hnk]
    have hknR : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hsum := srgEigPos_add_srgEigNeg k ℓ μ
  have hmul := srgEigPos_mul_srgEigNeg hΔ
  have hpar := hG.param_eq_real hμ hkn
  rw [hnk, show (1 : ℝ) - (k : ℝ) / srgEigNeg k ℓ μ =
    (srgEigNeg k ℓ μ - (k : ℝ)) / srgEigNeg k ℓ μ by field_simp [hs_ne]]
  rw [div_eq_div_iff (by rw [← hnk]; exact hden) hs_ne]
  linear_combination ((n : ℝ) - 1) * hmul + (k : ℝ) * hsum - hpar

/-- For a strongly regular graph with `0 < μ` and `k + 1 < n`, Delsarte's clique bound
`1 - k / srgEigNeg k ℓ μ` is strictly greater than `1`. -/
theorem IsSRGWith.one_lt_one_sub_div (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    1 < 1 - (k : ℝ) / srgEigNeg k ℓ μ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hG.k_pos hμ hkn)
  have hs_neg : srgEigNeg k ℓ μ < 0 := hG.srgEigNeg_lt_zero hμ hkn
  linarith [div_neg_of_pos_of_neg hk_pos hs_neg]

/-- **Delsarte–Hoffman $\vartheta$-bound on strongly regular graphs**: for `G.IsSRGWith n k ℓ μ`
with `0 < μ` and `k + 1 < n`, `lovaszTheta Gᶜ ≤ 1 - k / srgEigNeg k ℓ μ`. -/
theorem IsSRGWith.lovaszTheta_compl_le_one_sub_div (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    lovaszTheta Gᶜ ≤ 1 - (k : ℝ) / srgEigNeg k ℓ μ := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (hG.card ▸ by omega)
  have hhoff := Gᶜ.lovaszTheta_le_hoffman_ratio hG.compl_is_regular (by omega)
  dsimp only at hhoff
  have hcard : (Fintype.card V : ℝ) = (n : ℝ) := by exact_mod_cast hG.card
  rw [(hG.eigenvalues₀_last_compl_eq hμ hkn).1, hcard, hG.hoffman_ratio_compl_eq hμ hkn] at hhoff
  exact hhoff

/-- **Delsarte's clique bound**: every strongly regular graph `G.IsSRGWith n k ℓ μ` with `0 < μ`
and `k + 1 < n` satisfies `(G.cliqueNum : ℝ) ≤ 1 - (k : ℝ) / srgEigNeg k ℓ μ`. -/
theorem IsSRGWith.cliqueNum_le_one_sub_div (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    (G.cliqueNum : ℝ) ≤ 1 - (k : ℝ) / srgEigNeg k ℓ μ := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (hG.card ▸ by omega)
  exact G.cliqueNum_le_lovaszTheta_compl.trans (hG.lovaszTheta_compl_le_one_sub_div hμ hkn)

/-- **General clique-cover lower bound**: for every finite simple graph `G`,
`|V| ≤ G.cliqueNum * (cliqueCoverNumber G).toNat`. -/
theorem card_le_cliqueNum_mul_cliqueCoverNumber {W : Type*} [Fintype W] (H : SimpleGraph W) :
    Fintype.card W ≤ H.cliqueNum * (cliqueCoverNumber H).toNat := by
  classical
  obtain ⟨P, hclq, _, huniv⟩ :=
    (isCliqueCoverable_iff_exists_isCliquePartition H (cliqueCoverNumber H).toNat).mp
      (isCliqueCoverable_toNat_cliqueCoverNumber H)
  let S : Fin (cliqueCoverNumber H).toNat → Finset W := fun i ↦ Set.toFinset (P i)
  have hsub : (Finset.univ : Finset W) ⊆ Finset.univ.biUnion S := by
    intro v _
    have hv : v ∈ ⋃ i, P i := huniv.symm ▸ Set.mem_univ v
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Set.mem_toFinset).mpr hi⟩
  have hle_sum : Fintype.card W ≤ ∑ i : Fin (cliqueCoverNumber H).toNat, (S i).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle_omega : ∀ i : Fin (cliqueCoverNumber H).toNat, (S i).card ≤ H.cliqueNum := fun i ↦ by
    have hSi : H.IsClique ((S i : Finset W) : Set W) := by
      simpa [S] using hclq i
    exact hSi.card_le_cliqueNum
  calc Fintype.card W
      ≤ ∑ i : Fin (cliqueCoverNumber H).toNat, (S i).card := hle_sum
    _ ≤ ∑ _i : Fin (cliqueCoverNumber H).toNat, H.cliqueNum :=
        Finset.sum_le_sum fun i _ ↦ hle_omega i
    _ = H.cliqueNum * (cliqueCoverNumber H).toNat := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Real division form of the clique-cover lower bound**: for every nonempty finite simple graph
`G`, `(|V| : ℝ) / G.cliqueNum ≤ (cliqueCoverNumber G).toNat`. -/
theorem card_div_cliqueNum_le_cliqueCoverNumber {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) :
    (Fintype.card W : ℝ) / (H.cliqueNum : ℝ) ≤ ((cliqueCoverNumber H).toNat : ℝ) := by
  have hω_pos : (0 : ℝ) < (H.cliqueNum : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero H.cliqueNum_ne_zero_of_finite)
  rw [div_le_iff₀ hω_pos, mul_comm]
  exact_mod_cast H.card_le_cliqueNum_mul_cliqueCoverNumber

/-- **Spectral clique-cover lower bound for strongly regular graphs**: if `G.IsSRGWith n k ℓ μ`
with `0 < μ` and `k + 1 < n`, then
`(n : ℝ) / (1 - (k : ℝ) / srgEigNeg k ℓ μ) ≤ ((cliqueCoverNumber G).toNat : ℝ)`. -/
theorem IsSRGWith.div_one_sub_div_le_cliqueCoverNumber (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    (n : ℝ) / (1 - (k : ℝ) / srgEigNeg k ℓ μ) ≤ ((cliqueCoverNumber G).toNat : ℝ) := by
  have hden : 0 < 1 - (k : ℝ) / srgEigNeg k ℓ μ := by linarith [hG.one_lt_one_sub_div hμ hkn]
  rw [div_le_iff₀ hden]
  have hcard : (n : ℝ) ≤ (G.cliqueNum : ℝ) * ((cliqueCoverNumber G).toNat : ℝ) := by
    rw [← hG.card]
    exact_mod_cast G.card_le_cliqueNum_mul_cliqueCoverNumber
  have hclq := hG.cliqueNum_le_one_sub_div hμ hkn
  calc (n : ℝ)
      ≤ (G.cliqueNum : ℝ) * ((cliqueCoverNumber G).toNat : ℝ) := hcard
    _ ≤ (1 - (k : ℝ) / srgEigNeg k ℓ μ) * ((cliqueCoverNumber G).toNat : ℝ) :=
        mul_le_mul_of_nonneg_right hclq (Nat.cast_nonneg _)
    _ = ((cliqueCoverNumber G).toNat : ℝ) * (1 - (k : ℝ) / srgEigNeg k ℓ μ) := mul_comm _ _

end DelsarteAndCliqueCover

/-! ### 3. Witnesses and the Triangular-Prism Sharpness Counterexample -/

section Witnesses

/-- The `4`-cycle `cycleGraph 4` has clique number `2`. -/
theorem cliqueNum_cycleGraph_four : (cycleGraph 4).cliqueNum = 2 := by
  have hge : 2 ≤ (cycleGraph 4).cliqueNum := by
    have hclq : (cycleGraph 4).IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro x hx y hy hne
      fin_cases x <;> fin_cases y <;> simp at hx hy <;> first | exact absurd rfl hne | decide
    exact (by decide : ({0, 1} : Finset (Fin 4)).card = 2) ▸ hclq.card_le_cliqueNum
  have hle : (cycleGraph 4).cliqueNum ≤ 2 := by
    have h := isSRGWith_cycleGraph_four.cliqueNum_le_one_sub_div (by decide) (by decide)
    rw [srgEigNeg_two_zero_two] at h
    have hR : ((cycleGraph 4).cliqueNum : ℝ) ≤ 2 := by linarith
    exact_mod_cast hR
  exact le_antisymm hle hge

/-- **Tightness witness on `cycleGraph 4`**: `cycleGraph 4` attains equality in Delsarte's clique
bound: `ω(C_4) = 2 = 1 - 2 / (-2) = 1 - 2 / srgEigNeg 2 0 2`. -/
theorem cliqueNum_cycleGraph_four_eq_delsarte :
    ((cycleGraph 4).cliqueNum : ℝ) = 1 - (2 : ℝ) / (-2) ∧
      ((cycleGraph 4).cliqueNum : ℝ) = 1 - (2 : ℝ) / srgEigNeg 2 0 2 := by
  rw [cliqueNum_cycleGraph_four, srgEigNeg_two_zero_two]
  norm_num

/-- The `4`-cycle `cycleGraph 4` has clique cover number `2` (attaining `4 / 2 = 2`). -/
theorem cliqueCoverNumber_cycleGraph_four : cliqueCoverNumber (cycleGraph 4) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, cliqueCoverNumber_le_iff_isCliqueCoverable,
      isCliqueCoverable_iff_exists_isCliquePartition]
    refine ⟨![{0, 1}, {2, 3}], ?_, ?_, ?_⟩
    · intro i x hx y hy hne
      fin_cases i <;> fin_cases x <;> fin_cases y <;> simp at hx hy <;>
        first | exact absurd rfl hne | decide
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · ext v; fin_cases v <;> simp [Fin.exists_fin_two]
  · have h := isSRGWith_cycleGraph_four.div_one_sub_div_le_cliqueCoverNumber (by decide) (by decide)
    rw [srgEigNeg_two_zero_two] at h
    have h2 : (2 : ℕ) ≤ (cliqueCoverNumber (cycleGraph 4)).toNat := by
      have hR : (2 : ℝ) ≤ ((cliqueCoverNumber (cycleGraph 4)).toNat : ℝ) := by linarith
      exact_mod_cast hR
    simpa [ENat.natCast_toNat (cliqueCoverNumber_ne_top_of_finite (cycleGraph 4))] using
      (Nat.cast_le (α := ℕ∞)).mpr h2

private lemma srgEigNeg_two_zero_one : srgEigNeg 2 0 1 = (-1 - Real.sqrt 5) / 2 := by
  rw [srgEigNeg_def, srgDiscriminant_def]; norm_num

private lemma one_sub_two_div_srgEigNeg_two_zero_one :
    1 - (2 : ℝ) / srgEigNeg 2 0 1 = Real.sqrt 5 := by
  rw [srgEigNeg_two_zero_one]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : -1 - Real.sqrt 5 ≠ 0 := by nlinarith [Real.sqrt_nonneg 5]
  field_simp [hne]
  nlinarith [h5]

/-- **Bound witness on `cycleGraph 5`**: `ω(C_5) = 2 ≤ √5 = 1 - 2 / srgEigNeg 2 0 1`, with strict
inequality `2 < 1 - 2 / srgEigNeg 2 0 1`. -/
theorem cliqueNum_cycleGraph_five_lt_delsarte :
    (cycleGraph 5).cliqueNum = 2 ∧
      ((cycleGraph 5).cliqueNum : ℝ) ≤ 1 - (2 : ℝ) / srgEigNeg 2 0 1 ∧
      ((cycleGraph 5).cliqueNum : ℝ) < 1 - (2 : ℝ) / srgEigNeg 2 0 1 := by
  have hlt : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨cliqueNum_cycleGraph_five, ?_, ?_⟩ <;>
    rw [cliqueNum_cycleGraph_five, one_sub_two_div_srgEigNeg_two_zero_one]
  · exact hlt.le
  · exact hlt

/-- The triangular prism `(cycleGraph 6)ᶜ` is connected. -/
theorem connected_compl_cycleGraph_six : (cycleGraph 6)ᶜ.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ w : Fin 6, (cycleGraph 6)ᶜ.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact (Adj.reachable (by decide : (cycleGraph 6)ᶜ.Adj 0 3)).trans
        (Adj.reachable (by decide : (cycleGraph 6)ᶜ.Adj 3 1))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : (cycleGraph 6)ᶜ.Adj 0 3)).trans
        (Adj.reachable (by decide : (cycleGraph 6)ᶜ.Adj 3 5))
  exact (h0 u).symm.trans (h0 v)

/-- The triangular prism `(cycleGraph 6)ᶜ` is `3`-regular. -/
theorem isRegularOfDegree_compl_cycleGraph_six : (cycleGraph 6)ᶜ.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

/-- The triangular prism `(cycleGraph 6)ᶜ` is not strongly regular: adjacent pairs `(0, 2)` and
`(0, 3)` have `1` and `0` common neighbors respectively. -/
theorem not_isSRGWith_compl_cycleGraph_six :
    ∀ n k ℓ μ, ¬ (cycleGraph 6)ᶜ.IsSRGWith n k ℓ μ := by
  intro n k ℓ μ h
  have h02 := h.of_adj 0 2 (by decide)
  have h03 := h.of_adj 0 3 (by decide)
  rw [← card_neighborFinset_inter_eq_card_commonNeighbors] at h02 h03
  have h02' : ((cycleGraph 6)ᶜ.neighborFinset 0 ∩ (cycleGraph 6)ᶜ.neighborFinset 2).card = 1 := by
    decide
  have h03' : ((cycleGraph 6)ᶜ.neighborFinset 0 ∩ (cycleGraph 6)ᶜ.neighborFinset 3).card = 0 := by
    decide
  omega

private lemma two_mul_cos_pi_div_three : 2 * Real.cos (2 * Real.pi * (1 : ℕ) / (6 : ℕ)) = 1 := by
  rw [show (2 : ℝ) * Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi / 3 by norm_num; ring,
    Real.cos_pi_div_three]
  norm_num

private lemma two_mul_cos_two_pi_div_three_six :
    2 * Real.cos (2 * Real.pi * (2 : ℕ) / (6 : ℕ)) = -1 := by
  rw [show (2 : ℝ) * Real.pi * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
    norm_num; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- Exact real adjacency spectrum multiset of `cycleGraph 6`: `{2, 1, 1, -1, -1, -2}`. -/
theorem spectrumMultiset_cycleGraph_six :
    (cycleGraph 6).spectrumMultiset = {2, 1, 1, -1, -1, -2} := by
  have hm2 : (cycleGraph 6).eigenvalueMultiplicity 2 = 1 := by
    rw [← finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity]
    exact finrank_adjEuclideanEigenspace_cycleGraph_two (by omega)
  have hm1 : (cycleGraph 6).eigenvalueMultiplicity 1 = 2 := by
    rw [← finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity, ← two_mul_cos_pi_div_three]
    exact finrank_adjEuclideanEigenspace_cycleGraph_cos (by omega) le_rfl (by omega)
  have hmn1 : (cycleGraph 6).eigenvalueMultiplicity (-1) = 2 := by
    rw [← finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity,
      ← two_mul_cos_two_pi_div_three_six]
    exact finrank_adjEuclideanEigenspace_cycleGraph_cos (by omega) (by omega) (by omega)
  have hmn2 : (cycleGraph 6).eigenvalueMultiplicity (-2) = 1 := by
    rw [← finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity]
    exact finrank_adjEuclideanEigenspace_cycleGraph_neg_two_of_even (by omega) (by decide)
  ext θ
  rw [count_spectrumMultiset_eq_eigenvalueMultiplicity]
  by_cases h2 : θ = 2
  · subst h2; rw [hm2]; simp only [Multiset.insert_eq_cons, Multiset.count_cons]; norm_num
  · by_cases h1 : θ = 1
    · subst h1; rw [hm1]; simp only [Multiset.insert_eq_cons, Multiset.count_cons]; norm_num
    · by_cases hn1 : θ = -1
      · subst hn1; rw [hmn1]; simp only [Multiset.insert_eq_cons, Multiset.count_cons]; norm_num
      · by_cases hn2 : θ = -2
        · subst hn2; rw [hmn2]; simp only [Multiset.insert_eq_cons, Multiset.count_cons]; norm_num
        · have hnot : θ ∉ (cycleGraph 6).spectrumMultiset := by
            rw [spectrumMultiset_def, mem_roots_charpoly_cycleGraph_iff (by omega)]
            rintro ⟨j, hj, rfl⟩
            have hj3 : j ≤ 3 := by omega
            interval_cases j
            · exact h2 (by simp)
            · exact h1 two_mul_cos_pi_div_three
            · exact hn1 two_mul_cos_two_pi_div_three_six
            · exact hn2 (by rw [show (2 : ℝ) * Real.pi * ((3 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi
                by norm_num; ring, Real.cos_pi]; norm_num)
          rw [← count_spectrumMultiset_eq_eigenvalueMultiplicity, Multiset.count_eq_zero.mpr hnot,
            eq_comm, Multiset.count_eq_zero]
          simp [h2, h1, hn1, hn2]

/-- Exact real adjacency spectrum multiset of the triangular prism `(cycleGraph 6)ᶜ`:
`{3, 1, 0, 0, -2, -2}`. -/
theorem spectrumMultiset_compl_cycleGraph_six :
    (cycleGraph 6)ᶜ.spectrumMultiset = {3, 1, 0, 0, -2, -2} := by
  have hreg : (cycleGraph 6).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 3)
  rw [hreg.compl_spectrumMultiset_eq, spectrumMultiset_cycleGraph_six]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [show (6 : ℝ) - 1 - 2 = 3 by norm_num, Multiset.replicate_one]
  simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head, Multiset.map_cons,
    Multiset.map_singleton, Multiset.singleton_add]
  norm_num
  ext θ
  simp only [Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> omega

private lemma adjEigenvalues_cycleGraph_six_one :
    (cycleGraph 6).adjEigenvalues ⟨1, by simp⟩ = 1 := by
  have hsort : ((cycleGraph 6).spectrumMultiset.map RCLike.re).sort (· ≥ ·) =
      [2, 1, 1, -1, -1, -2] := by
    rw [spectrumMultiset_cycleGraph_six]
    have hcoe : (({2, 1, 1, -1, -1, -2} : Multiset ℝ).map RCLike.re) =
        (([2, 1, 1, -1, -1, -2] : List ℝ) : Multiset ℝ) := by
      simp [Multiset.insert_eq_cons]; rfl
    rw [hcoe, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    norm_num
  have hlist : List.ofFn (cycleGraph 6).adjEigenvalues = [2, 1, 1, -1, -1, -2] := by
    rw [adjEigenvalues_def,
      ← (cycleGraph 6).isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      ← spectrumMultiset_def]
    exact hsort
  have hget := congrArg (fun l : List ℝ ↦ l[1]?) hlist
  have hget' : (cycleGraph 6).adjEigenvalues (Fin.cast (Fintype.card_fin 6).symm 1) = 1 := by
    simpa using hget
  exact (congrArg (cycleGraph 6).adjEigenvalues (Fin.ext rfl)).trans hget'

/-- The least adjacency eigenvalue of the triangular prism `(cycleGraph 6)ᶜ` is `-2`. -/
theorem eigenvalues₀_last_compl_cycleGraph_six :
    ((cycleGraph 6)ᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨5, by decide⟩ = -2 := by
  have hreg : (cycleGraph 6).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 3)
  have h := (hreg.eigenvalues₀_last_compl_eq (by simp)).1
  change ((cycleGraph 6)ᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨5, by decide⟩ =
    -1 - (cycleGraph 6).adjEigenvalues ⟨1, by simp⟩ at h
  rw [h, adjEigenvalues_cycleGraph_six_one]
  norm_num

/-- The triangular prism `(cycleGraph 6)ᶜ` has clique number `3`. -/
theorem cliqueNum_compl_cycleGraph_six : (cycleGraph 6)ᶜ.cliqueNum = 3 := by
  have hge : 3 ≤ (cycleGraph 6)ᶜ.cliqueNum := by
    have hclq : (cycleGraph 6)ᶜ.IsClique (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
      intro x hx y hy hne
      fin_cases x <;> fin_cases y <;> simp at hx hy <;> first | exact absurd rfl hne | decide
    exact (by decide : ({0, 2, 4} : Finset (Fin 6)).card = 3) ▸ hclq.card_le_cliqueNum
  have hle : (cycleGraph 6)ᶜ.cliqueNum ≤ 3 := by
    obtain ⟨S, hS⟩ := (cycleGraph 6)ᶜ.exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    have hpair : ∀ a b : Fin 6, (cycleGraph 6).Adj a b → (S ∩ {a, b}).card ≤ 1 := fun a b hab ↦ by
      by_contra! hgt
      have ha : a ∈ S := by
        by_contra hna
        have hsub : S ∩ {a, b} ⊆ {b} := fun x hx ↦ by
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl <;> [exact absurd hx.1 hna; rfl]
        have := Finset.card_singleton b ▸ Finset.card_le_card hsub
        omega
      have hb : b ∈ S := by
        by_contra hnb
        have hsub : S ∩ {a, b} ⊆ {a} := fun x hx ↦ by
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl <;> [rfl; exact absurd hx.1 hnb]
        have := Finset.card_singleton a ▸ Finset.card_le_card hsub
        omega
      exact (hS.isClique ha hb hab.ne).2 hab
    have h01 := hpair 0 1 (by decide)
    have h23 := hpair 2 3 (by decide)
    have h45 := hpair 4 5 (by decide)
    have hcov : S = (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5}) := by
      ext v; fin_cases v <;> simp
    rw [hcov]
    calc ((S ∩ {0, 1}) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5})).card
        ≤ ((S ∩ {0, 1}) ∪ (S ∩ {2, 3})).card + (S ∩ {4, 5}).card := Finset.card_union_le _ _
      _ ≤ (S ∩ {0, 1}).card + (S ∩ {2, 3}).card + (S ∩ {4, 5}).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 := by omega
  exact le_antisymm hle hge

/-- **Sharpness counterexample for general regular graphs**: the triangular prism `(cycleGraph 6)ᶜ`
is connected, `3`-regular on `6` vertices, not strongly regular, has least adjacency eigenvalue
`-2`, and violates Delsarte's SRG clique formula: `1 - 3 / (-2) = 5 / 2 < 3 = ω((cycleGraph 6)ᶜ)`.
-/
theorem delsarte_bound_fails_compl_cycleGraph_six :
    (cycleGraph 6)ᶜ.Connected ∧
      Fintype.card (Fin 6) = 6 ∧
      (cycleGraph 6)ᶜ.IsRegularOfDegree 3 ∧
      (∀ n k ℓ μ, ¬ (cycleGraph 6)ᶜ.IsSRGWith n k ℓ μ) ∧
      ((cycleGraph 6)ᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨5, by decide⟩ = -2 ∧
      (cycleGraph 6)ᶜ.cliqueNum = 3 ∧
      1 - (3 : ℝ) / (-2) < ((cycleGraph 6)ᶜ.cliqueNum : ℝ) := by
  refine ⟨connected_compl_cycleGraph_six, Fintype.card_fin 6,
    isRegularOfDegree_compl_cycleGraph_six, not_isSRGWith_compl_cycleGraph_six,
    eigenvalues₀_last_compl_cycleGraph_six, cliqueNum_compl_cycleGraph_six, ?_⟩
  rw [cliqueNum_compl_cycleGraph_six]
  norm_num

end Witnesses

end SimpleGraph
