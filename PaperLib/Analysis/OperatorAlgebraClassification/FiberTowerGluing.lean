/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.OperatorAlgebraClassification.FiberGluedOp

import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Borel Gluing of Fiber Matrix-Unit Towers

This module glues Borel families of fiber matrix units `matEntry (σ x) n r i j` via `fiberGluedOp`
into bounded operators `gluedMatUnit sk hF hσ hσ_mem n r i j` on `H`. It proves basic algebraic
and norm properties (`gluedMatUnit_star`, `norm_gluedMatUnit_le`, `gluedMatUnit_union_disjoint`),
fiberwise matrix-unit multiplication (`fiberTowerMatOp_mul`), WOT approximation by skeleton
operators (`gluedMatUnit_wot_approx`), membership in `N` (`gluedMatUnit_mem_N`), and compatibility
with Cantor spectral projections (`cantorProj_mul_gluedMatUnit_self`,
`cantorProj_mul_gluedMatUnit_disjoint`).
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section WOTClosureHelpers

/-- WOT convergence from uniform norm bounds and convergence of matrix coefficients on a dense
sequence `d : ℕ → K`. -/
lemma tendsto_inner_of_tendsto_inner_dense_bounded {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (d : ℕ → K) (hd : DenseRange d) (C : ℝ)
    (T : ℕ → K →L[ℂ] K) (P : K →L[ℂ] K) (hTC : ∀ k, ‖T k‖ ≤ C)
    (hinner : ∀ m n,
      Tendsto (fun k ↦ ⟪T k (d m), d n⟫_ℂ) atTop (𝓝 ⟪P (d m), d n⟫_ℂ)) :
    ∀ u v : K, Tendsto (fun k ↦ ⟪v, T k u⟫_ℂ) atTop (𝓝 ⟪v, P u⟫_ℂ) := by
  intro u v
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Bv : ℝ := ‖u‖ + ‖v‖ + 2
  have hBv_pos : 0 < Bv := by positivity
  let Bo : ℝ := max (max C 0) ‖P‖ + 1
  have hBo_pos : 0 < Bo := by positivity
  have hTk_Bo : ∀ k, ‖T k‖ ≤ Bo := fun k ↦
    (hTC k).trans ((le_max_left C 0).trans ((le_max_left _ ‖P‖).trans (by linarith)))
  have hP_Bo : ‖P‖ ≤ Bo := (le_max_right (max C 0) ‖P‖).trans (by linarith)
  let η : ℝ := min 1 (ε / (12 * Bo * Bv))
  have hη_pos : 0 < η := by positivity
  have hdu : u ∈ closure (Set.range d) := hd.closure_range ▸ Set.mem_univ u
  have hdv : v ∈ closure (Set.range d) := hd.closure_range ▸ Set.mem_univ v
  obtain ⟨_, ⟨m, rfl⟩, hu'⟩ := Metric.mem_closure_iff.mp hdu η hη_pos
  obtain ⟨_, ⟨n, rfl⟩, hv'⟩ := Metric.mem_closure_iff.mp hdv η hη_pos
  have hu_d : ‖u - d m‖ < η := by rw [← dist_eq_norm]; exact hu'
  have hv_d : ‖v - d n‖ < η := by rw [← dist_eq_norm]; exact hv'
  have hdn_norm : ‖d n‖ ≤ Bv := by
    have h1 : ‖d n‖ ≤ ‖v‖ + ‖v - d n‖ := by
      have := norm_le_norm_add_norm_sub v (d n)
      linarith [norm_sub_rev v (d n)]
    have h2 : ‖v - d n‖ ≤ 1 := hv_d.le.trans (min_le_left _ _)
    dsimp only [Bv]; linarith [norm_nonneg u]
  have hu_norm : ‖u‖ ≤ Bv := by dsimp only [Bv]; linarith [norm_nonneg v]
  have ht_fg := (continuous_star.tendsto _).comp (hinner m n)
  have ht_fg' :
      Tendsto (fun k ↦ ⟪d n, T k (d m)⟫_ℂ) atTop (𝓝 ⟪d n, P (d m)⟫_ℂ) := by
    have h0 : star ⟪P (d m), d n⟫_ℂ = ⟪d n, P (d m)⟫_ℂ := inner_conj_symm _ _
    rw [show (fun k ↦ ⟪d n, T k (d m)⟫_ℂ) =
        fun k ↦ star ⟪T k (d m), d n⟫_ℂ from
          funext fun k ↦ (inner_conj_symm _ _).symm, ← h0]
    exact ht_fg
  obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp ht_fg' (ε / 3) (by positivity)
  refine ⟨K0, fun k hk ↦ ?_⟩
  have h1 : ‖⟪v, T k u⟫_ℂ - ⟪d n, T k u⟫_ℂ‖ < ε / 6 := by
    rw [← inner_sub_left]
    calc ‖⟪v - d n, T k u⟫_ℂ‖
        ≤ ‖v - d n‖ * ‖T k u‖ := norm_inner_le_norm _ _
      _ ≤ ‖v - d n‖ * (Bo * ‖u‖) :=
          mul_le_mul_of_nonneg_left
            ((T k).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right (hTk_Bo k) (norm_nonneg _)))
            (norm_nonneg _)
      _ ≤ ‖v - d n‖ * (Bo * Bv) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_norm hBo_pos.le)
            (norm_nonneg _)
      _ < η * (Bo * Bv) := mul_lt_mul_of_pos_right hv_d (by positivity)
      _ ≤ (ε / (12 * Bo * Bv)) * (Bo * Bv) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < ε / 6 := by
          have heq : (ε / (12 * Bo * Bv)) * (Bo * Bv) = ε / 12 := by
            field_simp [hBo_pos.ne', hBv_pos.ne']
          linarith
  have h2 : ‖⟪d n, T k u⟫_ℂ - ⟪d n, T k (d m)⟫_ℂ‖ < ε / 6 := by
    rw [← inner_sub_right, ← map_sub]
    calc ‖⟪d n, T k (u - d m)⟫_ℂ‖
        ≤ ‖d n‖ * ‖T k (u - d m)‖ := norm_inner_le_norm _ _
      _ ≤ Bv * (Bo * ‖u - d m‖) :=
          mul_le_mul hdn_norm ((T k).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (hTk_Bo k) (norm_nonneg _)))
            (norm_nonneg _) hBv_pos.le
      _ < Bv * (Bo * η) := by gcongr
      _ ≤ Bv * (Bo * (ε / (12 * Bo * Bv))) := by gcongr; exact min_le_right _ _
      _ < ε / 6 := by
          have heq : Bv * (Bo * (ε / (12 * Bo * Bv))) = ε / 12 := by
            field_simp [hBo_pos.ne', hBv_pos.ne']
          linarith
  have h3 : ‖⟪d n, T k (d m)⟫_ℂ - ⟪d n, P (d m)⟫_ℂ‖ < ε / 3 := by
    simpa [dist_eq_norm] using hK0 k hk
  have h4 : ‖⟪d n, P (d m)⟫_ℂ - ⟪d n, P u⟫_ℂ‖ < ε / 6 := by
    rw [← inner_sub_right, ← map_sub]
    calc ‖⟪d n, P (d m - u)⟫_ℂ‖
        ≤ ‖d n‖ * ‖P (d m - u)‖ := norm_inner_le_norm _ _
      _ ≤ Bv * (Bo * ‖d m - u‖) :=
          mul_le_mul hdn_norm (P.le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right hP_Bo (norm_nonneg _)))
            (norm_nonneg _) hBv_pos.le
      _ = Bv * (Bo * ‖u - d m‖) := by rw [norm_sub_rev]
      _ < Bv * (Bo * η) := by gcongr
      _ ≤ Bv * (Bo * (ε / (12 * Bo * Bv))) := by gcongr; exact min_le_right _ _
      _ < ε / 6 := by
          have heq : Bv * (Bo * (ε / (12 * Bo * Bv))) = ε / 12 := by
            field_simp [hBo_pos.ne', hBv_pos.ne']
          linarith
  have h5 : ‖⟪d n, P u⟫_ℂ - ⟪v, P u⟫_ℂ‖ < ε / 6 := by
    rw [← inner_sub_left]
    calc ‖⟪d n - v, P u⟫_ℂ‖
        ≤ ‖d n - v‖ * ‖P u‖ := norm_inner_le_norm _ _
      _ ≤ ‖v - d n‖ * (Bo * ‖u‖) := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left
            (P.le_opNorm u |>.trans (mul_le_mul_of_nonneg_right hP_Bo (norm_nonneg _)))
            (norm_nonneg _)
      _ ≤ ‖v - d n‖ * (Bo * Bv) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_norm hBo_pos.le)
            (norm_nonneg _)
      _ < η * (Bo * Bv) := mul_lt_mul_of_pos_right hv_d (by positivity)
      _ ≤ (ε / (12 * Bo * Bv)) * (Bo * Bv) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < ε / 6 := by
          have heq : (ε / (12 * Bo * Bv)) * (Bo * Bv) = ε / 12 := by
            field_simp [hBo_pos.ne', hBv_pos.ne']
          linarith
  rw [dist_eq_norm]
  have hdecomp : ⟪v, T k u⟫_ℂ - ⟪v, P u⟫_ℂ =
      (⟪v, T k u⟫_ℂ - ⟪d n, T k u⟫_ℂ) +
      (⟪d n, T k u⟫_ℂ - ⟪d n, T k (d m)⟫_ℂ) +
      (⟪d n, T k (d m)⟫_ℂ - ⟪d n, P (d m)⟫_ℂ) +
      (⟪d n, P (d m)⟫_ℂ - ⟪d n, P u⟫_ℂ) +
      (⟪d n, P u⟫_ℂ - ⟪v, P u⟫_ℂ) := by ring
  rw [hdecomp]
  calc ‖_‖ ≤ ‖⟪v, T k u⟫_ℂ - ⟪d n, T k u⟫_ℂ‖ +
          ‖⟪d n, T k u⟫_ℂ - ⟪d n, T k (d m)⟫_ℂ‖ +
          ‖⟪d n, T k (d m)⟫_ℂ - ⟪d n, P (d m)⟫_ℂ‖ +
          ‖⟪d n, P (d m)⟫_ℂ - ⟪d n, P u⟫_ℂ‖ +
          ‖⟪d n, P u⟫_ℂ - ⟪v, P u⟫_ℂ‖ := by
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
        refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
        exact add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 6 + ε / 6 + ε / 3 + ε / 6 + ε / 6 := by linarith
    _ = ε := by ring

/-- WOT-closure membership from uniform norm bounds and convergence of matrix coefficients on a
dense sequence `d : ℕ → K`. -/
lemma mem_of_tendsto_inner_dense_bounded {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (M : VonNeumannAlgebra K)
    (d : ℕ → K) (hd : DenseRange d) (C : ℝ) (T : ℕ → K →L[ℂ] K) (P : K →L[ℂ] K)
    (hTM : ∀ k, T k ∈ M) (hTC : ∀ k, ‖T k‖ ≤ C)
    (hinner : ∀ m n,
      Tendsto (fun k ↦ ⟪T k (d m), d n⟫_ℂ) atTop (𝓝 ⟪P (d m), d n⟫_ℂ)) :
    P ∈ M := by
  have htend_all := tendsto_inner_of_tendsto_inner_dense_bounded d hd C T P hTC hinner
  have htend_wot : Tendsto (fun k ↦ ContinuousLinearMapWOT.ofCLM (T k)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM P)) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr htend_all
  have hmem_im : ContinuousLinearMapWOT.ofCLM P ∈
      ContinuousLinearMapWOT.ofCLM '' (M : Set (K →L[ℂ] K)) :=
    M.isClosed_image_ofCLM.mem_of_tendsto htend_wot
      (Eventually.of_forall fun k ↦ ⟨T k, hTM k, rfl⟩)
  obtain ⟨Q, hQM, hQeq⟩ := hmem_im
  change P ∈ M
  rw [← ContinuousLinearMapWOT.ofCLM_injective hQeq]
  exact hQM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

lemma denseRange_sk_v0 (sk : CountableSkeleton H N) : DenseRange sk.v₀ := by
  rw [Metric.denseRange_iff]
  intro x r hr
  have hd : DenseRange (TopologicalSpace.denseSeq H) := TopologicalSpace.denseRange_denseSeq H
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd x r hr
  refine ⟨sk.denseIdx k, ?_⟩
  rw [sk.hdenseIdx k]
  exact hk

lemma denseRange_cornerProj_v0 (sk : CountableSkeleton H N) (w : H →L[ℂ] H) :
    DenseRange (fun m ↦ (cornerSubspace w).orthogonalProjectionOnto (sk.v₀ m)) := by
  rw [Metric.denseRange_iff]
  intro x r hr
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (denseRange_sk_v0 sk) x.1 r hr
  refine ⟨m, ?_⟩
  have hx : (cornerSubspace w).orthogonalProjectionOnto x.1 = x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  rw [dist_eq_norm, ← hx, ← map_sub]
  calc ‖(cornerSubspace w).orthogonalProjectionOnto (x.1 - sk.v₀ m)‖
      ≤ ‖x.1 - sk.v₀ m‖ := (cornerSubspace w).norm_orthogonalProjectionOnto_apply_le _
    _ < r := by rwa [← dist_eq_norm]

lemma cantorProj_mem_of_cylProj_mem (sk : CountableSkeleton H N) {w : H →L[ℂ] H}
    (M : VonNeumannAlgebra (cornerSubspace w))
    (hcyl : ∀ (m : ℕ) (b : Fin m → Bool), compressOp w (cylProj sk.z m b) ∈ M)
    {B : Set CantorSpace} (hB : MeasurableSet B) :
    compressOp w (cantorProj sk hB) ∈ M := by
  have happrox : ∀ k : ℕ, ∃ T : cornerSubspace w →L[ℂ] cornerSubspace w,
      T ∈ M ∧ ‖T‖ ≤ 1 ∧
      ∀ m < k, ∀ n < k,
        ‖⟪T ((cornerSubspace w).orthogonalProjectionOnto (sk.v₀ m)),
            (cornerSubspace w).orthogonalProjectionOnto (sk.v₀ n)⟫_ℂ -
          ⟪compressOp w (cantorProj sk hB)
              ((cornerSubspace w).orthogonalProjectionOnto (sk.v₀ m)),
            (cornerSubspace w).orthogonalProjectionOnto (sk.v₀ n)⟫_ℂ‖ ≤
          (k + 1 : ℝ)⁻¹ := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨0, M.zero_mem, by norm_num, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
    · let u : Fin k → H := fun m ↦
        ((cornerSubspace w).orthogonalProjectionOnto (sk.v₀ m.1) : H)
      let Cn : ℝ :=
        (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, Nat.pos_of_ne_zero hk0⟩, Finset.mem_univ _⟩
          (fun n ↦ ‖u n‖) + 1
      have hCn_pos : 0 < Cn := by
        have h0 : 0 ≤ ‖u ⟨0, Nat.pos_of_ne_zero hk0⟩‖ := norm_nonneg _
        have hle := Finset.le_sup' (f := fun n : Fin k ↦ ‖u n‖)
          (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hk0⟩)
        dsimp only [Cn]; linarith
      let ε : ℝ := (k + 1 : ℝ)⁻¹ / Cn
      have hε_pos : 0 < ε := by positivity
      obtain ⟨m0, I, hI⟩ := exists_cantorCyl_finset_cantorProj_approx sk hB u hε_pos
      let S : H →L[ℂ] H := ∑ b ∈ I, cylProj sk.z m0 b
      have hS_eq : S = cantorProj sk (MeasurableSet.biUnion I.countable_toSet
          fun b _ ↦ (isClopen_cantorCyl m0 b).2.measurableSet) :=
        (cantorProj_biUnion_cantorCyl sk m0 I).symm
      have hS_norm : ‖S‖ ≤ 1 := by
        rw [hS_eq]
        exact norm_cantorProj_le sk _
      refine ⟨compressOp w S, ?_, ?_, fun m hm n hn ↦ ?_⟩
      · have hsum : compressOp w S = ∑ b ∈ I, compressOp w (cylProj sk.z m0 b) := by
          ext v; simp [compressOp_apply, S, sum_apply, map_sum]
        rw [hsum]
        exact Subalgebra.sum_mem _ fun b _ ↦ hcyl m0 b
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [one_mul]
        calc ‖compressOp w S v‖
            = ‖(cornerSubspace w).orthogonalProjectionOnto (S v.1)‖ := rfl
          _ ≤ ‖S v.1‖ := (cornerSubspace w).norm_orthogonalProjectionOnto_apply_le _
          _ ≤ ‖S‖ * ‖v.1‖ := S.le_opNorm v.1
          _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)
          _ = ‖v‖ := one_mul _
      · let pm := (cornerSubspace w).orthogonalProjectionOnto (sk.v₀ m)
        let pn := (cornerSubspace w).orthogonalProjectionOnto (sk.v₀ n)
        have hdiff : ⟪compressOp w S pm, pn⟫_ℂ -
            ⟪compressOp w (cantorProj sk hB) pm, pn⟫_ℂ =
            ⟪(S - cantorProj sk hB) pm.1, pn.1⟫_ℂ := by
          have h1 : ∀ A : H →L[ℂ] H,
              ⟪compressOp w A pm, pn⟫_ℂ = ⟪A pm.1, pn.1⟫_ℂ := fun A ↦ by
            change ⟪(cornerSubspace w).orthogonalProjectionOnto (A pm.1), pn⟫_ℂ = _
            have hpadj : (cornerSubspace w).orthogonalProjectionOnto =
                ContinuousLinearMap.adjoint (cornerSubspace w).subtypeL :=
              (Submodule.adjoint_subtypeL (cornerSubspace w)).symm
            rw [hpadj, ContinuousLinearMap.adjoint_inner_left]
            rfl
          rw [h1 S, h1 (cantorProj sk hB), ← inner_sub_left, sub_apply]
        rw [hdiff]
        have hlt := hI ⟨m, hm⟩
        have hS_sub : ‖(S - cantorProj sk hB) (u ⟨m, hm⟩)‖ < ε := by
          simpa [S, norm_sub_rev] using hlt
        have hun : ‖u ⟨n, hn⟩‖ ≤ Cn := by
          have hle := Finset.le_sup' (f := fun j : Fin k ↦ ‖u j‖)
            (Finset.mem_univ ⟨n, hn⟩)
          dsimp only [Cn]; linarith
        calc ‖⟪(S - cantorProj sk hB) pm.1, pn.1⟫_ℂ‖
            ≤ ‖(S - cantorProj sk hB) pm.1‖ * ‖pn.1‖ := norm_inner_le_norm _ _
          _ ≤ ε * Cn := mul_le_mul hS_sub.le hun (norm_nonneg _) hε_pos.le
          _ = (k + 1 : ℝ)⁻¹ := by dsimp only [ε]; exact div_mul_cancel₀ _ hCn_pos.ne'
  choose T hTM hTnorm hTinner using happrox
  refine mem_of_tendsto_inner_dense_bounded M _ (denseRange_cornerProj_v0 sk w) 1 T
    (compressOp w (cantorProj sk hB)) hTM hTnorm fun m n ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt hε
  refine ⟨max (max m n + 1) (K0 + 1), fun k hk ↦ ?_⟩
  have hm : m < k := lt_of_le_of_lt (le_max_left m n)
    (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hk))
  have hn : n < k := lt_of_le_of_lt (le_max_right m n)
    (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hk))
  have hk0 : K0 + 1 ≤ k := (le_max_right _ _).trans hk
  rw [dist_eq_norm]
  calc ‖⟪T k _, _⟫_ℂ - ⟪compressOp w (cantorProj sk hB) _, _⟫_ℂ‖
      ≤ (k + 1 : ℝ)⁻¹ := hTinner k m hm n hn
    _ ≤ (K0 + 1 : ℝ)⁻¹ := by
        gcongr; exact_mod_cast (by omega : K0 ≤ k)
    _ < ε := by simpa [one_div] using hK0

end WOTClosureHelpers

section FiberMatTowerProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

lemma fiberTowerMatOp_star {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberAFDTowerMatrix sk x c)
    (n r i j : ℕ) :
    star (fiberMatOp hgood (hc.2.2.2.1 n r i j)) =
      fiberMatOp hgood (hc.2.2.2.1 n r j i) := by
  refine fiberOp_ext_single fun m l ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ← inner_conj_symm, inner_fiberMatOp_single, inner_fiberMatOp_single]
  exact (hc.2.2.2.2.1 n r j i m l).symm

lemma fiberTowerMatOp_mul {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberAFDTowerMatrix sk x c)
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : c 0 (codeR n) = (R : ℂ)) (hd : ∀ r : Fin R, c 0 (codeD n r) = (d r : ℂ))
    (r₁ r₂ : Fin R) (i₁ j₁ : Fin (d r₁)) (i₂ j₂ : Fin (d r₂)) :
    fiberMatOp hgood (hc.2.2.2.1 n r₁.1 i₁.1 j₁.1) *
        fiberMatOp hgood (hc.2.2.2.1 n r₂.1 i₂.1 j₂.1) =
      if r₁.1 = r₂.1 ∧ j₁.1 = i₂.1 then
        fiberMatOp hgood (hc.2.2.2.1 n r₁.1 i₁.1 j₂.1)
      else 0 := by
  refine fiberOp_ext_single fun m l ↦ ?_
  let e1 := fiberMatOp hgood (hc.2.2.2.1 n r₁.1 i₁.1 j₁.1)
  let e2 := fiberMatOp hgood (hc.2.2.2.1 n r₂.1 i₂.1 j₂.1)
  let e1s := fiberMatOp hgood (hc.2.2.2.1 n r₁.1 j₁.1 i₁.1)
  have hstar1 : star e1 = e1s := fiberTowerMatOp_star hgood hc n r₁.1 i₁.1 j₁.1
  have hlhs : ⟪(e1 * e2) (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single l 1)⟫_ℂ =
      ⟪e2 (fiberSpanVec sk x (Finsupp.single m 1)),
        e1s (fiberSpanVec sk x (Finsupp.single l 1))⟫_ℂ := by
    rw [mul_apply_eq_comp]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hstar1]
  rw [hlhs]
  have hpars := parseval_fiberOrthoSeq hgood
    (e2 (fiberSpanVec sk x (Finsupp.single m 1)))
    (e1s (fiberSpanVec sk x (Finsupp.single l 1)))
  have hterm : ∀ k : ℕ,
      ⟪e2 (fiberSpanVec sk x (Finsupp.single m 1)), fiberOrthoSeq sk x k⟫_ℂ *
        ⟪fiberOrthoSeq sk x k, e1s (fiberSpanVec sk x (Finsupp.single l 1))⟫_ℂ =
      gramForm (matEntry c n r₂.1 i₂.1 j₂.1) (Finsupp.single m 1)
          (gramBasis (fiberKernel sk x) k) *
        star (gramForm (matEntry c n r₁.1 j₁.1 i₁.1) (Finsupp.single l 1)
          (gramBasis (fiberKernel sk x) k)) := fun k ↦ by
    have hk1 : ⟪e2 (fiberSpanVec sk x (Finsupp.single m 1)), fiberOrthoSeq sk x k⟫_ℂ =
        gramForm (matEntry c n r₂.1 i₂.1 j₂.1) (Finsupp.single m 1)
          (gramBasis (fiberKernel sk x) k) := by
      exact inner_fiberMatOp_spanVec hgood (hc.2.2.2.1 n r₂.1 i₂.1 j₂.1) _ _
    have hk2 : ⟪fiberOrthoSeq sk x k, e1s (fiberSpanVec sk x (Finsupp.single l 1))⟫_ℂ =
        star (gramForm (matEntry c n r₁.1 j₁.1 i₁.1) (Finsupp.single l 1)
          (gramBasis (fiberKernel sk x) k)) := by
      rw [← inner_conj_symm]
      exact congrArg star (inner_fiberMatOp_spanVec hgood (hc.2.2.2.1 n r₁.1 j₁.1 i₁.1) _ _)
    rw [hk1, hk2]
  simp_rw [hterm] at hpars
  have hrhs : ⟪(if r₁.1 = r₂.1 ∧ j₁.1 = i₂.1 then
          fiberMatOp hgood (hc.2.2.2.1 n r₁.1 i₁.1 j₂.1)
        else 0) (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single l 1)⟫_ℂ =
      if r₁.1 = r₂.1 ∧ j₁.1 = i₂.1 then matEntry c n r₁.1 i₁.1 j₂.1 m l else 0 := by
    split_ifs with h
    · exact inner_fiberMatOp_single hgood (hc.2.2.2.1 n r₁.1 i₁.1 j₂.1) m l
    · rw [zero_apply, inner_zero_left]
  rw [hrhs]
  have hlim6 : Tendsto (fun K ↦ ∑ k ∈ Finset.range K,
      gramForm (matEntry c n r₂.1 i₂.1 j₂.1) (Finsupp.single m 1)
          (gramBasis (fiberKernel sk x) k) *
        star (gramForm (matEntry c n r₁.1 j₁.1 i₁.1) (Finsupp.single l 1)
          (gramBasis (fiberKernel sk x) k)))
      atTop (𝓝 (if r₁.1 = r₂.1 ∧ j₁.1 = i₂.1 then
        matEntry c n r₁.1 i₁.1 j₂.1 m l else 0)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨res, hres⟩ := exists_nat_one_div_lt hε
    obtain ⟨K0, hK0⟩ := hc.2.2.2.2.2.1 n R d hR hd r₁ r₂ i₁ j₁ i₂ j₂ m l res
    refine ⟨K0, fun K hK ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hK0 K hK).trans (by simpa [one_div] using hres)
  exact tendsto_nhds_unique hpars hlim6

lemma cond9_fiber_dist_sq {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberAFDTowerMatrix sk x c)
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : c 0 (codeR n) = (R : ℂ)) (hd : ∀ r : Fin R, c 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) (a m : ℕ) :
    ‖fiberOp sk x hgood a (fiberSpanVec sk x (Finsupp.single m 1)) -
        fiberMatOp hgood (hc.2.2.2.1 n r.1 i.1 j.1)
          (fiberSpanVec sk x (Finsupp.single m 1))‖ ^ 2 =
      (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re -
        2 * (matEntry c n r.1 i.1 j.1 m (sk.actIdx a m)).re +
        (matEntry c n r.1 j.1 j.1 m m).re := by
  let Q := fiberMatOp hgood (hc.2.2.2.1 n r.1 i.1 j.1)
  let Qs := fiberMatOp hgood (hc.2.2.2.1 n r.1 j.1 i.1)
  let Qjj := fiberMatOp hgood (hc.2.2.2.1 n r.1 j.1 j.1)
  let vm := fiberSpanVec sk x (Finsupp.single m 1)
  have hQ_star : star Q = Qs := fiberTowerMatOp_star hgood hc n r.1 i.1 j.1
  have hQ_mul : Qs * Q = Qjj := by
    have hm := fiberTowerMatOp_mul hgood hc hR hd r r j i i j
    simpa using hm
  have h1 : ‖fiberOp sk x hgood a vm - Q vm‖ ^ 2 =
      (⟪fiberOp sk x hgood a vm - Q vm, fiberOp sk x hgood a vm - Q vm⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h1, inner_sub_left, inner_sub_right, inner_sub_right]
  have h11 : (⟪fiberOp sk x hgood a vm, fiberOp sk x hgood a vm⟫_ℂ).re =
      (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re := by
    dsimp only [vm]
    rw [fiberOp_apply_single hgood a m, inner_fiberSpanVec_eq_kernel hgood]
  have h22 : (⟪Q vm, Q vm⟫_ℂ).re = (matEntry c n r.1 j.1 j.1 m m).re := by
    have hqq : ⟪Q vm, Q vm⟫_ℂ = matEntry c n r.1 j.1 j.1 m m := by
      calc ⟪Q vm, Q vm⟫_ℂ = ⟪vm, (star Q * Q) vm⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint]
            rfl
        _ = ⟪vm, Qjj vm⟫_ℂ := by rw [hQ_star, hQ_mul]
        _ = ⟪star Qjj vm, vm⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint]
        _ = ⟪Qjj vm, vm⟫_ℂ := by
            rw [fiberTowerMatOp_star hgood hc n r.1 j.1 j.1]
        _ = matEntry c n r.1 j.1 j.1 m m :=
            inner_fiberMatOp_single hgood (hc.2.2.2.1 n r.1 j.1 j.1) m m
    rw [hqq]
  have h12 : (⟪fiberOp sk x hgood a vm, Q vm⟫_ℂ).re =
      (matEntry c n r.1 i.1 j.1 m (sk.actIdx a m)).re := by
    rw [← inner_conj_symm, Complex.conj_re]
    dsimp only [vm, Q]
    rw [fiberOp_apply_single hgood a m,
      inner_fiberMatOp_single hgood (hc.2.2.2.1 n r.1 i.1 j.1)]
  have h21 : (⟪Q vm, fiberOp sk x hgood a vm⟫_ℂ).re =
      (matEntry c n r.1 i.1 j.1 m (sk.actIdx a m)).re := by
    dsimp only [vm, Q]
    rw [fiberOp_apply_single hgood a m,
      inner_fiberMatOp_single hgood (hc.2.2.2.1 n r.1 i.1 j.1)]
  simp only [Complex.sub_re, h11, h12, h21, h22]
  ring

end FiberMatTowerProps

section GluedMatUnitBasics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

lemma measurable_matEntry_sigma {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (n r i j : ℕ) : Measurable (fun x ↦ matEntry (σ x) n r i j) := by
  refine measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun l ↦ ?_
  simp_rw [matEntry_def]
  exact (measurable_pi_apply l).comp ((measurable_pi_apply (rowMat n r i j m)).comp hσ)

/-- Glued bounded operator on `H` obtained by integrating the Borel family `matEntry (σ x) n r i j`
over a measurable set `F ⊆ CantorSpace`. -/
noncomputable def gluedMatUnit (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (n r i j : ℕ) : H →L[ℂ] H :=
  fiberGluedOp sk hF (measurable_matEntry_sigma hσ n r i j)
    (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r i j f g)

lemma inner_gluedMatUnit_skSpanVec (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (n r i j : ℕ) (f g : ℕ →₀ ℂ) :
    ⟪gluedMatUnit sk hF hσ hσ_mem n r i j (skSpanVec sk f), skSpanVec sk g⟫_ℂ =
      ∫ x in F, gramForm (matEntry (σ x) n r i j) f g ∂skMeasure sk :=
  inner_fiberGluedOp_skSpanVec sk hF (measurable_matEntry_sigma hσ n r i j)
    (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r i j f g) f g

lemma inner_gluedMatUnit_v0 (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (n r i j m l : ℕ) :
    ⟪gluedMatUnit sk hF hσ hσ_mem n r i j (sk.v₀ m), sk.v₀ l⟫_ℂ =
      ∫ x in F, matEntry (σ x) n r i j m l ∂skMeasure sk :=
  inner_fiberGluedOp_v0 sk hF (measurable_matEntry_sigma hσ n r i j)
    (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r i j f g) m l

lemma norm_gluedMatUnit_le (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (n r i j : ℕ) :
    ‖gluedMatUnit sk hF hσ hσ_mem n r i j‖ ≤ 1 :=
  norm_fiberGluedOp_le sk hF (measurable_matEntry_sigma hσ n r i j)
    (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r i j f g)

lemma gluedMatUnit_star (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    (n r i j : ℕ) :
    star (gluedMatUnit sk hF hσ hσ_mem n r i j) =
      gluedMatUnit sk hF hσ hσ_mem n r j i :=
  fiberGluedOp_star sk hF (measurable_matEntry_sigma hσ n r i j)
    (measurable_matEntry_sigma hσ n r j i)
    (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r i j f g)
    (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r j i f g)
    (fun x hx m l ↦ (hσ_mem x hx).2.2.2.2.1 n r i j m l)

@[simp] lemma gluedMatUnit_empty (sk : CountableSkeleton H N)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ (∅ : Set CantorSpace), IsFiberAFDTowerMatrix sk x (σ x))
    (n r i j : ℕ) :
    gluedMatUnit sk MeasurableSet.empty hσ hσ_mem n r i j = 0 :=
  fiberGluedOp_empty sk (measurable_matEntry_sigma hσ n r i j)
    (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r i j f g)

lemma gluedMatUnit_union_disjoint (sk : CountableSkeleton H N)
    {F₁ F₂ : Set CantorSpace} (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂)
    (hdisj : Disjoint F₁ F₂)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F₁ ∪ F₂, IsFiberAFDTowerMatrix sk x (σ x))
    (n r i j : ℕ) :
    gluedMatUnit sk (hF₁.union hF₂) hσ hσ_mem n r i j =
      gluedMatUnit sk hF₁ hσ (fun x hx ↦ hσ_mem x (Or.inl hx)) n r i j +
        gluedMatUnit sk hF₂ hσ (fun x hx ↦ hσ_mem x (Or.inr hx)) n r i j :=
  fiberGluedOp_union_disjoint sk hF₁ hF₂ hdisj (measurable_matEntry_sigma hσ n r i j)
    (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r i j f g)

lemma gluedMatUnit_congr (sk : CountableSkeleton H N)
    {F₁ F₂ : Set CantorSpace} (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂)
    (hF : F₁ = F₂)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem₁ : ∀ x ∈ F₁, IsFiberAFDTowerMatrix sk x (σ x))
    (hσ_mem₂ : ∀ x ∈ F₂, IsFiberAFDTowerMatrix sk x (σ x))
    (n r i j : ℕ) :
    gluedMatUnit sk hF₁ hσ hσ_mem₁ n r i j =
      gluedMatUnit sk hF₂ hσ hσ_mem₂ n r i j :=
  fiberGluedOp_congr sk hF₁ hF₂ hF (measurable_matEntry_sigma hσ n r i j)
    (measurable_matEntry_sigma hσ n r i j)
    (fun x hx _ f g ↦ (hσ_mem₁ x hx).2.2.2.1 n r i j f g)
    (fun x hx _ f g ↦ (hσ_mem₂ x hx).2.2.2.1 n r i j f g)
    (fun _ _ _ _ ↦ rfl)

end GluedMatUnitBasics

section GluedMatUnitWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

private lemma skSpanVec_actIdx' (sk : CountableSkeleton H N) (a : ℕ) (f : ℕ →₀ ℂ) :
    sk.a₀ a (skSpanVec sk f) = skSpanVec sk (f.mapDomain (sk.actIdx a)) := by
  rw [skSpanVec_def]
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  symm
  rw [Finsupp.sum_mapDomain_index (fun x ↦ zero_smul ℂ (sk.v₀ x))
    (fun x c₁ c₂ ↦ add_smul c₁ c₂ (sk.v₀ x))]
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  simp_rw [map_smul, ← sk.hactIdx a]

private lemma cond5a_complex' {sk : CountableSkeleton H N} {x : CantorSpace} {a : ℕ}
    (h5a : ∀ f : ℕ →₀ ℚ × ℚ,
      (gramForm (fiberKernel sk x)
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
        4 * (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re)
    (f : ℕ →₀ ℂ) :
    (gramForm (fiberKernel sk x) (f.mapDomain (sk.actIdx a))
      (f.mapDomain (sk.actIdx a))).re ≤
      4 * (gramForm (fiberKernel sk x) f f).re := by
  have htL := Complex.continuous_re.continuousAt.tendsto.comp
    (gramForm_mapDomain_approxRatFinsupp_tendsto (fiberKernel sk x) (sk.actIdx a) f)
  have htR := (tendsto_const_nhds (x := (4 : ℝ))).mul
    (Complex.continuous_re.continuousAt.tendsto.comp
      (gramForm_approxRatFinsupp_tendsto (fiberKernel sk x) f f))
  exact le_of_tendsto_of_tendsto htL htR
    (Eventually.of_forall fun k ↦ h5a (approxRatFinsupp f k))

private lemma countable_finsupp_rat_gluing : Countable (ℕ →₀ ℚ × ℚ) := by
  refine Function.Injective.countable
    (f := fun f : ℕ →₀ ℚ × ℚ ↦ (f.support.sort (· ≤ ·)).map fun n ↦ (n, f n)) ?_
  intro f g hfg
  dsimp only at hfg
  have hmem : ∀ n : ℕ,
      (n ∈ f.support → f n = g n) ∧ (n ∈ g.support → g n = f n) := fun n ↦ by
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · have h1 : (n, f n) ∈ (f.support.sort (· ≤ ·)).map fun k ↦ (k, f k) :=
        List.mem_map.mpr ⟨n, (Finset.mem_sort (· ≤ ·)).mpr hn, rfl⟩
      rw [hfg] at h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h1
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hk
      exact hval.symm
    · have h1 : (n, g n) ∈ (g.support.sort (· ≤ ·)).map fun k ↦ (k, g k) :=
        List.mem_map.mpr ⟨n, (Finset.mem_sort (· ≤ ·)).mpr hn, rfl⟩
      rw [← hfg] at h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h1
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hk
      exact hval.symm
  ext n
  · by_cases hnf : n ∈ f.support
    · exact congrArg Prod.fst ((hmem n).1 hnf)
    · by_cases hng : n ∈ g.support
      · exact congrArg Prod.fst ((hmem n).2 hng).symm
      · simp [Finsupp.notMem_support_iff.mp hnf, Finsupp.notMem_support_iff.mp hng]
  · by_cases hnf : n ∈ f.support
    · exact congrArg Prod.snd ((hmem n).1 hnf)
    · by_cases hng : n ∈ g.support
      · exact congrArg Prod.snd ((hmem n).2 hng).symm
      · simp [Finsupp.notMem_support_iff.mp hnf, Finsupp.notMem_support_iff.mp hng]

/-- Measurable fiber set where skeleton generator `a` approximates matrix unit `(n, r, i, j)`. -/
def cond9Set (sk : CountableSkeleton H N) (E : Set CantorSpace)
    (σ : CantorSpace → ℕ → ℕ → ℂ) (n r i j M res a : ℕ) : Set CantorSpace :=
  E ∩ {x : CantorSpace |
    (∀ f : ℕ →₀ ℚ × ℚ,
      (gramForm (fiberKernel sk x)
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
        4 * (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re) ∧
    (∀ m < M,
      (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re -
        2 * (matEntry (σ x) n r i j m (sk.actIdx a m)).re +
        (matEntry (σ x) n r j j m m).re < (res + 1 : ℝ)⁻¹)}

lemma measurableSet_cond9Set (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (n r i j M res a : ℕ) : MeasurableSet (cond9Set sk E σ n r i j M res a) := by
  have hm_m : ∀ i' j' m l : ℕ,
      Measurable (fun x : CantorSpace ↦ matEntry (σ x) n r i' j' m l) := fun i' j' m l ↦
    (measurable_pi_apply l).comp ((measurable_pi_apply m).comp
      (measurable_matEntry_sigma hσ n r i' j'))
  have hm_k : ∀ m l : ℕ, Measurable (fun x : CantorSpace ↦ fiberKernel sk x m l) :=
    measurable_fiberKernel sk
  have hm_gf : ∀ f g : ℕ →₀ ℂ,
      Measurable (fun x : CantorSpace ↦ gramForm (fiberKernel sk x) f g) := fun f g ↦
    measurable_gramForm_of_measurable (fun x ↦ fiberKernel sk x) hm_k f g
  refine hE.inter ?_
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    refine @MeasurableSet.iInter _ (ℕ →₀ ℚ × ℚ) _ countable_finsupp_rat_gluing _
      fun f ↦ measurableSet_le ?_ ?_
    · exact Complex.continuous_re.measurable.comp (hm_gf _ _)
    · exact measurable_const.mul (Complex.continuous_re.measurable.comp (hm_gf _ _))
  · simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ?_ measurable_const
    refine ((Complex.continuous_re.measurable.comp (hm_k _ _)).sub
      (measurable_const.mul (Complex.continuous_re.measurable.comp (hm_m i j _ _)))).add
      (Complex.continuous_re.measurable.comp (hm_m j j m m))

/-- Disjointified measurable fiber set for `cond9Set` at skeleton index `a`. -/
def disj9Set (sk : CountableSkeleton H N) (E : Set CantorSpace)
    (σ : CantorSpace → ℕ → ℕ → ℂ) (n r i j M res a : ℕ) : Set CantorSpace :=
  cond9Set sk E σ n r i j M res a \
    ⋃ b ∈ Finset.range a, cond9Set sk E σ n r i j M res b

lemma measurableSet_disj9Set (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (n r i j M res a : ℕ) : MeasurableSet (disj9Set sk E σ n r i j M res a) :=
  (measurableSet_cond9Set sk hE hσ n r i j M res a).diff
    (MeasurableSet.biUnion (Finset.range a).countable_toSet fun b _ ↦
      measurableSet_cond9Set sk hE hσ n r i j M res b)

lemma disj9Set_pairwiseDisjoint (sk : CountableSkeleton H N) (E : Set CantorSpace)
    (σ : CantorSpace → ℕ → ℕ → ℂ) (n r i j M res : ℕ) :
    Pairwise fun a b ↦
      Disjoint (disj9Set sk E σ n r i j M res a) (disj9Set sk E σ n r i j M res b) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro x hxa hxb
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · exact hxb.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hxa.1)
  · exact hxa.2 (Set.mem_biUnion (Finset.mem_range.mpr hgt) hxb.1)

lemma disj9Set_iUnion (sk : CountableSkeleton H N) {E : Set CantorSpace}
    {σ : CantorSpace → ℕ → ℕ → ℂ}
    (hσ_mem : ∀ x ∈ E, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ E, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ E, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) (M res : ℕ) :
    ⋃ a : ℕ, disj9Set sk E σ n r.1 i.1 j.1 M res a = E := by
  classical
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨a, hxa⟩; exact hxa.1.1
  · intro hxE
    have hex : ∃ a : ℕ, x ∈ cond9Set sk E σ n r.1 i.1 j.1 M res a := by
      obtain ⟨a, ha1, ha2⟩ :=
        (hσ_mem x hxE).2.2.2.2.2.2.2.2.1 n R d (hR x hxE) (hd x hxE) r i j M res
      exact ⟨a, hxE, ha1, ha2⟩
    let a := Nat.find hex
    refine ⟨a, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
    intro b hb hxb
    exact Nat.find_min hex hb hxb

lemma norm_sum_cantorProj_a0_le_of_disjoint (sk : CountableSkeleton H N)
    {D : ℕ → Set CantorSpace} (hD : ∀ a, MeasurableSet (D a))
    (hdisj : Pairwise fun a b ↦ Disjoint (D a) (D b))
    (h5a : ∀ a, ∀ x ∈ D a, ∀ f : ℕ →₀ ℚ × ℚ,
      (gramForm (fiberKernel sk x)
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
        4 * (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re)
    (K : ℕ) :
    ‖∑ a ∈ Finset.range K, cantorProj sk (hD a) * sk.a₀ a‖ ≤ 2 := by
  let T := ∑ a ∈ Finset.range K, cantorProj sk (hD a) * sk.a₀ a
  refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) fun w ↦ ?_
  have hcont : Continuous fun v : H ↦ ‖T v‖ - 2 * ‖v‖ :=
    (T.continuous.norm).sub (continuous_const.mul continuous_norm)
  have hle0 : ∀ v : H, ‖T v‖ - 2 * ‖v‖ ≤ 0 := fun v ↦ by
    refine DenseRange.induction_on (denseRange_skSpanSubmodule sk) v
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    let f := skSpanWitness sk u
    have hu_eq : (u : H) = skSpanVec sk f := (skSpanVec_witness sk u).symm
    change ‖T (u : H)‖ - 2 * ‖(u : H)‖ ≤ 0
    rw [hu_eq]
    have hsq : ‖T (skSpanVec sk f)‖ ^ 2 ≤ (2 * ‖skSpanVec sk f‖) ^ 2 := by
      have hnorm_sum : ‖T (skSpanVec sk f)‖ ^ 2 =
          ∑ a ∈ Finset.range K,
            ‖cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f))‖ ^ 2 := by
        have hc : ((‖T (skSpanVec sk f)‖ ^ 2 : ℝ) : ℂ) =
            ⟪T (skSpanVec sk f), T (skSpanVec sk f)⟫_ℂ := by simp
        have hc2 : ⟪T (skSpanVec sk f), T (skSpanVec sk f)⟫_ℂ =
            ∑ a ∈ Finset.range K,
              ((‖cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f))‖ ^ 2 : ℝ) : ℂ) := by
          have happ : T (skSpanVec sk f) =
              ∑ a ∈ Finset.range K, cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f)) := by
            dsimp only [T]; rw [FunLike.coe_sum, Finset.sum_apply]; rfl
          rw [happ, sum_inner]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [inner_sum, Finset.sum_eq_single a]
          · simp
          · intro b _ hba
            exact cantorProj_inner_eq_zero_of_disjoint sk (hD a) (hD b) (hdisj hba.symm) _ _
          · intro ha'; exact absurd ha ha'
        exact Complex.ofReal_inj.mp (hc.trans (hc2.trans (by push_cast; rfl)))
      rw [hnorm_sum]
      have hterm : ∀ a ∈ Finset.range K,
          ‖cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f))‖ ^ 2 ≤
            ∫ x in D a, 4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk := fun a _ ↦ by
        rw [norm_sq_cantorProj sk (hD a), skSpanVec_actIdx']
        have hae := cantorRealDensity_skSpanVec sk (f.mapDomain (sk.actIdx a))
        have hint1 : IntegrableOn
            (fun x ↦ cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
              (skSpanVec sk (f.mapDomain (sk.actIdx a))) x) (D a) (skMeasure sk) := by
          rw [skMeasure_def]
          have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
            isFiniteMeasure_skMeasure sk
          exact (integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm _
            (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _)).integrableOn
        have hint2 : IntegrableOn
            (fun x ↦ 4 * (gramForm (fiberKernel sk x) f f).re) (D a) (skMeasure sk) :=
          ((integrable_gramForm_fiberKernel sk f f).re.const_mul 4).integrableOn
        have hle_ae : ∀ᵐ x ∂(skMeasure sk).restrict (D a),
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
              (skSpanVec sk (f.mapDomain (sk.actIdx a))) x ≤
              4 * (gramForm (fiberKernel sk x) f f).re := by
          rw [ae_restrict_iff' (hD a)]
          filter_upwards [hae] with x hx_eq hxD
          have hre := congrArg Complex.re hx_eq
          simp only [Complex.ofReal_re] at hre
          rw [hre]
          exact cond5a_complex' (h5a a x hxD) f
        exact integral_mono_ae hint1 hint2 hle_ae
      have hsum_le : ∑ a ∈ Finset.range K,
            ‖cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f))‖ ^ 2 ≤
          ∑ a ∈ Finset.range K,
            ∫ x in D a, 4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk :=
        Finset.sum_le_sum hterm
      have hbi : ∑ a ∈ Finset.range K,
            ∫ x in D a, 4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk =
          ∫ x in ⋃ a ∈ Finset.range K, D a,
            4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk := by
        symm
        exact integral_biUnion_finset (Finset.range K) (fun i _ ↦ hD i)
          (fun i _ j _ hij ↦ hdisj hij)
          (fun i _ ↦ ((integrable_gramForm_fiberKernel sk f f).re.const_mul 4).integrableOn)
      calc ∑ a ∈ Finset.range K,
              ‖cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f))‖ ^ 2
          ≤ ∫ x in ⋃ a ∈ Finset.range K, D a,
              4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk := hsum_le.trans_eq hbi
        _ ≤ ∫ x, 4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk := by
            refine setIntegral_le_integral
              ((integrable_gramForm_fiberKernel sk f f).re.const_mul 4) ?_
            filter_upwards [ae_goodFiber sk] with x hgood
            exact mul_nonneg (by norm_num) (hgood.psd f)
        _ = 4 * ∫ x, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk :=
            integral_const_mul _ _
        _ = 4 * ‖skSpanVec sk f‖ ^ 2 := by rw [integral_gramForm_fiberKernel_eq sk f]
        _ = (2 * ‖skSpanVec sk f‖) ^ 2 := by ring
    exact sub_nonpos.mpr (le_of_sq_le_sq hsq (by positivity))
  exact sub_nonpos.mp (hle0 w)

lemma exists_tail_lt_of_disj9 (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) (M res : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ,
      (∀ m < M, ∫ x in F \ ⋃ a ∈ Finset.range K, disj9Set sk F σ n r.1 i.1 j.1 M res a,
        (1 + (fiberKernel sk x m m).re) ∂skMeasure sk < ε) ∧
      (∀ m < M, ∀ l < M,
        ∫ x in F \ ⋃ a ∈ Finset.range K, disj9Set sk F σ n r.1 i.1 j.1 M res a,
          ‖matEntry (σ x) n r.1 i.1 j.1 m l‖ ∂skMeasure sk < ε) := by
  let D := fun a ↦ disj9Set sk F σ n r.1 i.1 j.1 M res a
  let hD := fun a ↦ measurableSet_disj9Set sk hF hσ n r.1 i.1 j.1 M res a
  have hD_iUnion : ⋃ a : ℕ, D a = F := disj9Set_iUnion sk hσ_mem hR hd r i j M res
  have hD_range_iUnion : ⋃ K : ℕ, ⋃ a ∈ Finset.range K, D a = F := by
    rw [← hD_iUnion]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨_, a, _, hx⟩; exact ⟨a, hx⟩
    · rintro ⟨a, hx⟩; exact ⟨a + 1, a, Nat.lt_succ_self a, hx⟩
  have hmono : Monotone (fun K : ℕ ↦ ⋃ a ∈ Finset.range K, D a) :=
    fun K₁ K₂ hle ↦ Set.biUnion_subset_biUnion_left (Finset.range_mono hle)
  have hmU : ∀ K : ℕ, MeasurableSet (⋃ a ∈ Finset.range K, D a) := fun K ↦
    MeasurableSet.biUnion (Finset.range K).countable_toSet fun a _ ↦ hD a
  have htail_gen : ∀ g : CantorSpace → ℝ, IntegrableOn g F (skMeasure sk) →
      (∀ᵐ x ∂skMeasure sk, 0 ≤ g x) → ∃ K : ℕ,
        ∫ x in F \ ⋃ a ∈ Finset.range K, D a, g x ∂skMeasure sk < ε := fun g hg hgnn ↦ by
    have htend : Tendsto (fun K : ℕ ↦
        ∫ x in ⋃ a ∈ Finset.range K, D a, g x ∂skMeasure sk)
        atTop (𝓝 (∫ x in F, g x ∂skMeasure sk)) := by
      have hgU : IntegrableOn g (⋃ K : ℕ, ⋃ a ∈ Finset.range K, D a) (skMeasure sk) := by
        rw [hD_range_iUnion]; exact hg
      simpa only [hD_range_iUnion] using tendsto_setIntegral_of_monotone hmU hmono hgU
    have htend_diff : Tendsto (fun K : ℕ ↦
        ∫ x in F \ ⋃ a ∈ Finset.range K, D a, g x ∂skMeasure sk) atTop (𝓝 0) := by
      have heq : ∀ K : ℕ,
          ∫ x in F \ ⋃ a ∈ Finset.range K, D a, g x ∂skMeasure sk =
            (∫ x in F, g x ∂skMeasure sk) -
              (∫ x in ⋃ a ∈ Finset.range K, D a, g x ∂skMeasure sk) := fun K ↦ by
        have hsub : ⋃ a ∈ Finset.range K, D a ⊆ F := by
          rw [← hD_iUnion]; exact Set.iUnion₂_subset fun a _ ↦ Set.subset_iUnion D a
        have hunion : (∫ x in F, g x ∂skMeasure sk) =
            (∫ x in ⋃ a ∈ Finset.range K, D a, g x ∂skMeasure sk) +
              ∫ x in F \ ⋃ a ∈ Finset.range K, D a, g x ∂skMeasure sk := by
          conv_lhs => rw [← Set.union_sdiff_cancel hsub]
          exact setIntegral_union disjoint_sdiff_self_right (hF.diff (hmU K))
            (hg.mono_set hsub) (hg.mono_set Set.sdiff_subset)
        linarith
      simp_rw [heq]
      simpa [sub_self] using (tendsto_const_nhds (x := ∫ x in F, g x ∂skMeasure sk)).sub htend
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend_diff ε hε
    have hK0 := hK K le_rfl
    have hnn : 0 ≤ ∫ x in F \ ⋃ a ∈ Finset.range K, D a, g x ∂skMeasure sk :=
      setIntegral_nonneg_ae (hF.diff (hmU K)) (hgnn.mono fun _ hx _ ↦ hx)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hK0
    exact ⟨K, hK0⟩
  have h1_int : ∀ m : ℕ,
      IntegrableOn (fun x ↦ 1 + (fiberKernel sk x m m).re) F (skMeasure sk) := fun m ↦ by
    have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
    have hk : Integrable (fun x ↦ (fiberKernel sk x m m).re) (skMeasure sk) := by
      have h := (integrable_gramForm_fiberKernel sk
        (Finsupp.single m 1) (Finsupp.single m 1)).re
      simpa [gramForm_single] using h
    exact ((integrable_const (1 : ℝ)).add hk).integrableOn
  have hm_int : ∀ m l : ℕ,
      IntegrableOn (fun x ↦ ‖matEntry (σ x) n r.1 i.1 j.1 m l‖) F (skMeasure sk) := by
    intro m l
    have h : IntegrableOn (fun x ↦ matEntry (σ x) n r.1 i.1 j.1 m l) F (skMeasure sk) := by
      have h0 := integrableOn_gramForm_mat sk hF (measurable_matEntry_sigma hσ n r.1 i.1 j.1)
        (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r.1 i.1 j.1 f g)
        (Finsupp.single m 1) (Finsupp.single l 1)
      simpa [gramForm_single] using h0
    exact h.norm
  have hK1 : ∀ m : Fin M, ∃ K : ℕ,
      ∫ x in F \ ⋃ a ∈ Finset.range K, D a,
        (1 + (fiberKernel sk x m.1 m.1).re) ∂skMeasure sk < ε := fun m ↦ by
    refine htail_gen (fun x ↦ 1 + (fiberKernel sk x m.1 m.1).re) (h1_int m.1) ?_
    filter_upwards [ae_goodFiber sk] with x hgood
    have hnn : 0 ≤ (fiberKernel sk x m.1 m.1).re := by
      have h := hgood.psd (Finsupp.single m.1 1)
      simpa [gramForm_single] using h
    linarith
  have hK2 : ∀ p : Fin M × Fin M, ∃ K : ℕ,
      ∫ x in F \ ⋃ a ∈ Finset.range K, D a,
        ‖matEntry (σ x) n r.1 i.1 j.1 p.1.1 p.2.1‖ ∂skMeasure sk < ε := fun p ↦
    htail_gen _ (hm_int p.1.1 p.2.1) (Eventually.of_forall fun _ ↦ norm_nonneg _)
  choose Kf1 hKf1 using hK1; choose Kf2 hKf2 using hK2
  let K : ℕ := max (Finset.univ.sup Kf1) (Finset.univ.sup Kf2)
  refine ⟨K, fun m hm ↦ ?_, fun m hm l hl ↦ ?_⟩
  · have hle : Kf1 ⟨m, hm⟩ ≤ K := (Finset.le_sup (Finset.mem_univ _)).trans (le_max_left _ _)
    have hsub : F \ ⋃ a ∈ Finset.range K, D a ⊆
        F \ ⋃ a ∈ Finset.range (Kf1 ⟨m, hm⟩), D a :=
      Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left (Finset.range_mono hle))
    have hnn : ∀ᵐ x ∂(skMeasure sk), 0 ≤ 1 + (fiberKernel sk x m m).re := by
      filter_upwards [ae_goodFiber sk] with x hgood
      have h := hgood.psd (Finsupp.single m 1)
      simp only [gramForm_single] at h
      linarith
    calc ∫ x in F \ ⋃ a ∈ Finset.range K, D a,
          (1 + (fiberKernel sk x m m).re) ∂skMeasure sk
        ≤ ∫ x in F \ ⋃ a ∈ Finset.range (Kf1 ⟨m, hm⟩), D a,
            (1 + (fiberKernel sk x m m).re) ∂skMeasure sk :=
          setIntegral_mono_set ((h1_int m).mono_set Set.sdiff_subset)
            (ae_restrict_of_ae hnn) hsub.eventuallySubset
      _ < ε := hKf1 ⟨m, hm⟩
  · have hle : Kf2 ⟨⟨m, hm⟩, ⟨l, hl⟩⟩ ≤ K :=
      (Finset.le_sup (Finset.mem_univ _)).trans (le_max_right _ _)
    have hsub : F \ ⋃ a ∈ Finset.range K, D a ⊆
        F \ ⋃ a ∈ Finset.range (Kf2 ⟨⟨m, hm⟩, ⟨l, hl⟩⟩), D a :=
      Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left (Finset.range_mono hle))
    calc ∫ x in F \ ⋃ a ∈ Finset.range K, D a,
          ‖matEntry (σ x) n r.1 i.1 j.1 m l‖ ∂skMeasure sk
        ≤ ∫ x in F \ ⋃ a ∈ Finset.range (Kf2 ⟨⟨m, hm⟩, ⟨l, hl⟩⟩), D a,
            ‖matEntry (σ x) n r.1 i.1 j.1 m l‖ ∂skMeasure sk :=
          setIntegral_mono_set ((hm_int m l).mono_set Set.sdiff_subset)
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset
      _ < ε := hKf2 ⟨⟨m, hm⟩, ⟨l, hl⟩⟩

lemma inner_disj9_approx_diff_le (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) (M res K m l : ℕ)
    (hm : m < M)
    (htail : ∫ x in F \ ⋃ a ∈ Finset.range K, disj9Set sk F σ n r.1 i.1 j.1 M res a,
      ‖matEntry (σ x) n r.1 i.1 j.1 m l‖ ∂skMeasure sk < (M + 1 : ℝ)⁻¹) :
    ‖⟪(∑ a ∈ Finset.range K,
          cantorProj sk (measurableSet_disj9Set sk hF hσ n r.1 i.1 j.1 M res a) *
            sk.a₀ a) (sk.v₀ m), sk.v₀ l⟫_ℂ -
        ⟪gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1 (sk.v₀ m), sk.v₀ l⟫_ℂ‖ ≤
      Real.sqrt (res + 1 : ℝ)⁻¹ * ((skMeasure sk Set.univ).toReal + ‖sk.v₀ l‖ ^ 2) +
        (M + 1 : ℝ)⁻¹ := by
  let D := fun a ↦ disj9Set sk F σ n r.1 i.1 j.1 M res a
  let hD := fun a ↦ measurableSet_disj9Set sk hF hσ n r.1 i.1 j.1 M res a
  let T : H →L[ℂ] H := ∑ a ∈ Finset.range K, cantorProj sk (hD a) * sk.a₀ a
  have hD_iUnion : ⋃ a : ℕ, D a = F := disj9Set_iUnion sk hσ_mem hR hd r i j M res
  have hD_disj : Pairwise fun a b ↦ Disjoint (D a) (D b) :=
    disj9Set_pairwiseDisjoint sk F σ n r.1 i.1 j.1 M res
  have hT_inner : ⟪T (sk.v₀ m), sk.v₀ l⟫_ℂ =
      ∑ a ∈ Finset.range K,
        ∫ x in D a, fiberKernel sk x (sk.actIdx a m) l ∂skMeasure sk := by
    dsimp only [T]
    rw [FunLike.coe_sum, Finset.sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ⟪cantorProj sk (hD a) (sk.a₀ a (sk.v₀ m)), sk.v₀ l⟫_ℂ = _
    rw [← sk.hactIdx, inner_cantorProj_eq sk (hD a)]
    have hae := fiberDensity_skSpanVec sk
      (Finsupp.single (sk.actIdx a m) 1) (Finsupp.single l 1)
    simp only [skSpanVec_single, gramForm_single] at hae
    exact setIntegral_congr_ae (hD a) (hae.mono fun _ hx _ ↦ hx)
  have hint_m : IntegrableOn (fun x ↦ matEntry (σ x) n r.1 i.1 j.1 m l) F (skMeasure sk) := by
    have h := integrableOn_gramForm_mat sk hF (measurable_matEntry_sigma hσ n r.1 i.1 j.1)
      (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r.1 i.1 j.1 f g)
      (Finsupp.single m 1) (Finsupp.single l 1)
    simpa [gramForm_single] using h
  have hU_inner : ⟪gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1 (sk.v₀ m), sk.v₀ l⟫_ℂ =
      (∑ a ∈ Finset.range K, ∫ x in D a, matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk) +
        ∫ x in F \ ⋃ a ∈ Finset.range K, D a,
          matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk := by
    rw [inner_gluedMatUnit_v0]
    have hbi : ∑ a ∈ Finset.range K,
          ∫ x in D a, matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk =
        ∫ x in ⋃ a ∈ Finset.range K, D a,
          matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk := by
      symm
      exact integral_biUnion_finset (Finset.range K) (fun a _ ↦ hD a)
        (fun a _ b _ hab ↦ hD_disj hab)
        (fun a _ ↦ hint_m.mono_set (by rw [← hD_iUnion]; exact Set.subset_iUnion D a))
    have hsub_U : ⋃ a ∈ Finset.range K, D a ⊆ F := by
      rw [← hD_iUnion]; exact Set.iUnion₂_subset fun a _ ↦ Set.subset_iUnion D a
    have hU_meas : MeasurableSet (⋃ a ∈ Finset.range K, D a) :=
      MeasurableSet.biUnion (Finset.range K).countable_toSet fun a _ ↦ hD a
    rw [hbi]
    conv_lhs => rw [← Set.union_sdiff_cancel hsub_U]
    exact setIntegral_union disjoint_sdiff_self_right (hF.diff hU_meas)
      (hint_m.mono_set hsub_U) (hint_m.mono_set Set.sdiff_subset)
  have hdiff_eq : ⟪T (sk.v₀ m), sk.v₀ l⟫_ℂ -
      ⟪gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1 (sk.v₀ m), sk.v₀ l⟫_ℂ =
      (∑ a ∈ Finset.range K,
        ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) l -
          matEntry (σ x) n r.1 i.1 j.1 m l) ∂skMeasure sk) -
        ∫ x in F \ ⋃ a ∈ Finset.range K, D a,
          matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk := by
    rw [hT_inner, hU_inner]
    have hsum_sub :
        (∑ a ∈ Finset.range K,
          ∫ x in D a, fiberKernel sk x (sk.actIdx a m) l ∂skMeasure sk) -
          (∑ a ∈ Finset.range K,
            ∫ x in D a, matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk) =
        ∑ a ∈ Finset.range K,
          ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) l -
            matEntry (σ x) n r.1 i.1 j.1 m l) ∂skMeasure sk := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsub_D : D a ⊆ F := by rw [← hD_iUnion]; exact Set.subset_iUnion D a
      have hk_int : IntegrableOn (fun x ↦ fiberKernel sk x (sk.actIdx a m) l)
          (D a) (skMeasure sk) := by
        have h := integrable_gramForm_fiberKernel sk
          (Finsupp.single (sk.actIdx a m) 1) (Finsupp.single l 1)
        simpa [gramForm_single] using h.integrableOn
      exact (integral_sub hk_int (hint_m.mono_set hsub_D)).symm
    calc (∑ a ∈ Finset.range K,
            ∫ x in D a, fiberKernel sk x (sk.actIdx a m) l ∂skMeasure sk) -
          ((∑ a ∈ Finset.range K,
              ∫ x in D a, matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk) +
            ∫ x in F \ ⋃ a ∈ Finset.range K, D a,
              matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk)
        = ((∑ a ∈ Finset.range K,
              ∫ x in D a, fiberKernel sk x (sk.actIdx a m) l ∂skMeasure sk) -
            (∑ a ∈ Finset.range K,
              ∫ x in D a, matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk)) -
            ∫ x in F \ ⋃ a ∈ Finset.range K, D a,
              matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk := by ring
      _ = _ := by rw [hsum_sub]
  have hre_int : Integrable (fun x ↦ (fiberKernel sk x l l).re) (skMeasure sk) := by
    have h := (integrable_gramForm_fiberKernel sk
      (Finsupp.single l 1) (Finsupp.single l 1)).re
    simpa [gramForm_single] using h
  have hdom_int : Integrable (fun x ↦ 1 + (fiberKernel sk x l l).re) (skMeasure sk) := by
    have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
    exact (integrable_const (1 : ℝ)).add hre_int
  have hrt_int :
      Integrable (fun x ↦ Real.sqrt ((fiberKernel sk x l l).re)) (skMeasure sk) := by
    have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
    have hm_s : Measurable (fun x ↦ Real.sqrt ((fiberKernel sk x l l).re)) :=
      (Complex.continuous_re.measurable.comp (measurable_fiberKernel sk l l)).sqrt
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hre_int.norm)
      hm_s.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    have hsq_le : Real.sqrt ((fiberKernel sk x l l).re) ≤
        1 + Real.sqrt ((fiberKernel sk x l l).re) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt ((fiberKernel sk x l l).re) - 1)]
    by_cases hnn : 0 ≤ (fiberKernel sk x l l).re
    · rw [Real.sq_sqrt hnn] at hsq_le; linarith [le_abs_self ((fiberKernel sk x l l).re)]
    · push Not at hnn; rw [Real.sqrt_eq_zero_of_nonpos hnn.le]
      linarith [abs_nonneg ((fiberKernel sk x l l).re)]
  have hterm_bd : ∀ a ∈ Finset.range K,
      ‖∫ x in D a, (fiberKernel sk x (sk.actIdx a m) l -
          matEntry (σ x) n r.1 i.1 j.1 m l) ∂skMeasure sk‖ ≤
        ∫ x in D a, Real.sqrt (res + 1 : ℝ)⁻¹ *
          Real.sqrt ((fiberKernel sk x l l).re) ∂skMeasure sk := fun a _ ↦ by
    have hsub_D : D a ⊆ F := by rw [← hD_iUnion]; exact Set.subset_iUnion D a
    have hk_int : IntegrableOn (fun x ↦ fiberKernel sk x (sk.actIdx a m) l)
        (D a) (skMeasure sk) := by
      have h := integrable_gramForm_fiberKernel sk
        (Finsupp.single (sk.actIdx a m) 1) (Finsupp.single l 1)
      simpa [gramForm_single] using h.integrableOn
    have hint_diff : IntegrableOn
        (fun x ↦ fiberKernel sk x (sk.actIdx a m) l -
          matEntry (σ x) n r.1 i.1 j.1 m l) (D a) (skMeasure sk) :=
      hk_int.sub (hint_m.mono_set hsub_D)
    have hpt : ∀ᵐ x ∂(skMeasure sk).restrict (D a),
        ‖fiberKernel sk x (sk.actIdx a m) l - matEntry (σ x) n r.1 i.1 j.1 m l‖ ≤
          Real.sqrt (res + 1 : ℝ)⁻¹ * Real.sqrt ((fiberKernel sk x l l).re) := by
      rw [ae_restrict_iff' (hD a)]
      filter_upwards [ae_goodFiber sk] with x hgood hxD
      have hxF : x ∈ F := hsub_D hxD
      let Q := fiberMatOp hgood ((hσ_mem x hxF).2.2.2.1 n r.1 i.1 j.1)
      let vm := fiberSpanVec sk x (Finsupp.single m 1)
      let vl := fiberSpanVec sk x (Finsupp.single l 1)
      have hk_eq : fiberKernel sk x (sk.actIdx a m) l = ⟪fiberOp sk x hgood a vm, vl⟫_ℂ := by
        dsimp only [vm, vl]
        rw [fiberOp_apply_single hgood a m, inner_fiberSpanVec_eq_kernel hgood]
      have hs_eq : matEntry (σ x) n r.1 i.1 j.1 m l = ⟪Q vm, vl⟫_ℂ :=
        (inner_fiberMatOp_single hgood ((hσ_mem x hxF).2.2.2.1 n r.1 i.1 j.1) m l).symm
      have h9 : ‖fiberOp sk x hgood a vm - Q vm‖ ^ 2 < (res + 1 : ℝ)⁻¹ := by
        rw [cond9_fiber_dist_sq hgood (hσ_mem x hxF) (hR x hxF) (hd x hxF) r i j a m]
        exact hxD.1.2.2 m hm
      have hrt : ‖fiberOp sk x hgood a vm - Q vm‖ ≤ Real.sqrt (res + 1 : ℝ)⁻¹ :=
        Real.le_sqrt_of_sq_le h9.le
      have hvl : ‖vl‖ = Real.sqrt ((fiberKernel sk x l l).re) := by
        have hsq : ‖vl‖ ^ 2 = (fiberKernel sk x l l).re := by
          rw [show ‖vl‖ = ‖fiberSpanMap sk x (Finsupp.single l 1)‖ from rfl]
          simpa [gramForm_single] using norm_sq_fiberSpanMap hgood (Finsupp.single l 1)
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      calc ‖fiberKernel sk x (sk.actIdx a m) l - matEntry (σ x) n r.1 i.1 j.1 m l‖
          = ‖⟪fiberOp sk x hgood a vm - Q vm, vl⟫_ℂ‖ := by
            rw [hk_eq, hs_eq, ← inner_sub_left]
        _ ≤ ‖fiberOp sk x hgood a vm - Q vm‖ * ‖vl‖ := norm_inner_le_norm _ _
        _ ≤ Real.sqrt (res + 1 : ℝ)⁻¹ * Real.sqrt ((fiberKernel sk x l l).re) := by
            rw [hvl]; exact mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg _)
    calc ‖∫ x in D a, (fiberKernel sk x (sk.actIdx a m) l -
            matEntry (σ x) n r.1 i.1 j.1 m l) ∂skMeasure sk‖
        ≤ ∫ x in D a, ‖fiberKernel sk x (sk.actIdx a m) l -
            matEntry (σ x) n r.1 i.1 j.1 m l‖ ∂skMeasure sk :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in D a, Real.sqrt (res + 1 : ℝ)⁻¹ *
            Real.sqrt ((fiberKernel sk x l l).re) ∂skMeasure sk :=
          integral_mono_ae hint_diff.norm (hrt_int.const_mul _).integrableOn hpt
  have hsum_bd :
      ‖∑ a ∈ Finset.range K,
        ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) l -
          matEntry (σ x) n r.1 i.1 j.1 m l) ∂skMeasure sk‖ ≤
      Real.sqrt (res + 1 : ℝ)⁻¹ *
        ((skMeasure sk Set.univ).toReal + ‖sk.v₀ l‖ ^ 2) := by
    calc ‖∑ a ∈ Finset.range K,
            ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) l -
              matEntry (σ x) n r.1 i.1 j.1 m l) ∂skMeasure sk‖
        ≤ ∑ a ∈ Finset.range K,
            ‖∫ x in D a, (fiberKernel sk x (sk.actIdx a m) l -
              matEntry (σ x) n r.1 i.1 j.1 m l) ∂skMeasure sk‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.range K,
            ∫ x in D a, Real.sqrt (res + 1 : ℝ)⁻¹ *
              Real.sqrt ((fiberKernel sk x l l).re) ∂skMeasure sk :=
          Finset.sum_le_sum hterm_bd
      _ = ∫ x in ⋃ a ∈ Finset.range K, D a, Real.sqrt (res + 1 : ℝ)⁻¹ *
            Real.sqrt ((fiberKernel sk x l l).re) ∂skMeasure sk := by
          symm
          exact integral_biUnion_finset (Finset.range K) (fun a _ ↦ hD a)
            (fun a _ b _ hab ↦ hD_disj hab)
            (fun _ _ ↦ (hrt_int.const_mul _).integrableOn)
      _ ≤ ∫ x, Real.sqrt (res + 1 : ℝ)⁻¹ *
            Real.sqrt ((fiberKernel sk x l l).re) ∂skMeasure sk :=
          setIntegral_le_integral (hrt_int.const_mul _)
            (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = Real.sqrt (res + 1 : ℝ)⁻¹ *
            ∫ x, Real.sqrt ((fiberKernel sk x l l).re) ∂skMeasure sk :=
          integral_const_mul _ _
      _ ≤ Real.sqrt (res + 1 : ℝ)⁻¹ *
            ∫ x, (1 + (fiberKernel sk x l l).re) ∂skMeasure sk := by
          refine mul_le_mul_of_nonneg_left (integral_mono_ae hrt_int hdom_int ?_)
            (Real.sqrt_nonneg _)
          filter_upwards [ae_goodFiber sk] with x hgood
          have hnn : 0 ≤ (fiberKernel sk x l l).re := by
            have h := hgood.psd (Finsupp.single l 1)
            simpa [gramForm_single] using h
          have hsq_le : Real.sqrt ((fiberKernel sk x l l).re) ≤
              1 + Real.sqrt ((fiberKernel sk x l l).re) ^ 2 := by
            nlinarith [sq_nonneg (Real.sqrt ((fiberKernel sk x l l).re) - 1)]
          rwa [Real.sq_sqrt hnn] at hsq_le
      _ = Real.sqrt (res + 1 : ℝ)⁻¹ *
            ((skMeasure sk Set.univ).toReal + ‖sk.v₀ l‖ ^ 2) := by
          congr 1
          have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
          rw [integral_add (integrable_const (1 : ℝ)) hre_int, integral_const, smul_eq_mul,
            mul_one, measureReal_def]
          have heq_l : ∫ x, (fiberKernel sk x l l).re ∂skMeasure sk = ‖sk.v₀ l‖ ^ 2 := by
            have h := integral_gramForm_fiberKernel_eq sk (Finsupp.single l 1)
            simpa [skSpanVec_single, gramForm_single] using h
          rw [heq_l]
  have htail_bd :
      ‖∫ x in F \ ⋃ a ∈ Finset.range K, D a,
          matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk‖ < (M + 1 : ℝ)⁻¹ :=
    (norm_integral_le_integral_norm _).trans_lt htail
  rw [hdiff_eq]
  calc ‖(∑ a ∈ Finset.range K,
          ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) l -
            matEntry (σ x) n r.1 i.1 j.1 m l) ∂skMeasure sk) -
        ∫ x in F \ ⋃ a ∈ Finset.range K, D a,
          matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk‖
      ≤ ‖∑ a ∈ Finset.range K,
            ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) l -
              matEntry (σ x) n r.1 i.1 j.1 m l) ∂skMeasure sk‖ +
          ‖∫ x in F \ ⋃ a ∈ Finset.range K, D a,
            matEntry (σ x) n r.1 i.1 j.1 m l ∂skMeasure sk‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (res + 1 : ℝ)⁻¹ * ((skMeasure sk Set.univ).toReal + ‖sk.v₀ l‖ ^ 2) +
          (M + 1 : ℝ)⁻¹ := add_le_add hsum_bd htail_bd.le

lemma gluedMatUnit_wot_approx (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) :
    ∀ k : ℕ, ∃ T : H →L[ℂ] H, T ∈ N ∧ ‖T‖ ≤ 2 ∧
      cantorProj sk hF * T = T ∧
      (∀ (B : Set CantorSpace) (hB : MeasurableSet B),
        Disjoint B F → cantorProj sk hB * T = 0) ∧
      ∀ m < k, ∀ l < k,
        ‖⟪T (sk.v₀ m), sk.v₀ l⟫_ℂ -
          ⟪gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1 (sk.v₀ m), sk.v₀ l⟫_ℂ‖ ≤
          2 * (k + 1 : ℝ)⁻¹ := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨0, N.zero_mem, by norm_num, mul_zero _, fun _ _ _ ↦ mul_zero _,
      fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
  · let μU : ℝ := (skMeasure sk Set.univ).toReal
    let Ck : ℝ :=
      (Finset.range k).sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)⟩
        (fun l ↦ ‖sk.v₀ l‖) + 1
    have hCk_pos : 0 < Ck := by
      have h0 : 0 ≤ (Finset.range k).sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)⟩
          (fun l ↦ ‖sk.v₀ l‖) :=
        le_trans (norm_nonneg _) (Finset.le_sup' (fun l ↦ ‖sk.v₀ l‖)
          (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)))
      dsimp only [Ck]; linarith
    obtain ⟨res, hres⟩ := exists_nat_gt (((μU + Ck ^ 2 + 1) * (k + 1 : ℝ)) ^ 2)
    let D := fun a ↦ disj9Set sk F σ n r.1 i.1 j.1 k res a
    let hD := fun a ↦ measurableSet_disj9Set sk hF hσ n r.1 i.1 j.1 k res a
    obtain ⟨K, _, hK⟩ := exists_tail_lt_of_disj9 sk hF hσ hσ_mem hR hd r i j k res
      (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹)
    let T : H →L[ℂ] H := ∑ a ∈ Finset.range K, cantorProj sk (hD a) * sk.a₀ a
    have hD_sub : ∀ a, D a ⊆ F := fun a x hx ↦ hx.1.1
    refine ⟨T, Subalgebra.sum_mem _ fun a _ ↦
        Subalgebra.mul_mem _ (cantorProj_mem sk (hD a)) (sk.ha₀_mem a),
      norm_sum_cantorProj_a0_le_of_disjoint sk hD
        (disj9Set_pairwiseDisjoint sk F σ n r.1 i.1 j.1 k res)
        (fun a x hx ↦ hx.1.2.1) K, ?_, ?_, fun m hm l hl ↦ ?_⟩
    · dsimp only [T]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mul_assoc, cantorProj_mul sk hF (hD a),
        cantorProj_congr sk (hF.inter (hD a)) (hD a) (Set.inter_eq_right.mpr (hD_sub a))]
    · intro B hB hdisj
      dsimp only [T]
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hdisj_a : B ∩ D a = ∅ := (hdisj.mono_right (hD_sub a)).inter_eq
      rw [← mul_assoc, cantorProj_mul sk hB (hD a),
        cantorProj_congr sk (hB.inter (hD a)) MeasurableSet.empty hdisj_a,
        cantorProj_empty sk, zero_mul]
    · have hbd := inner_disj9_approx_diff_le sk hF hσ hσ_mem hR hd r i j k res K m l
        hm (hK m hm l hl)
      have hCn : (skMeasure sk Set.univ).toReal + ‖sk.v₀ l‖ ^ 2 ≤
          (skMeasure sk Set.univ).toReal + Ck ^ 2 := by
        have hle_l : ‖sk.v₀ l‖ ≤ Ck := by
          have h1 : ‖sk.v₀ l‖ ≤
              (Finset.range k).sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)⟩
                (fun j' ↦ ‖sk.v₀ j'‖) :=
            Finset.le_sup' (fun j' ↦ ‖sk.v₀ j'‖) (Finset.mem_range.mpr hl)
          dsimp only [Ck]; linarith
        gcongr
      have hr1 : ((skMeasure sk Set.univ).toReal + Ck ^ 2 + 1) * (k + 1 : ℝ) <
          Real.sqrt (res + 1 : ℝ) := by
        have hr_lt : (((skMeasure sk Set.univ).toReal + Ck ^ 2 + 1) * (k + 1 : ℝ)) ^ 2 <
            (res + 1 : ℝ) := by
          change ((μU + Ck ^ 2 + 1) * (k + 1 : ℝ)) ^ 2 < (res : ℝ) + 1
          linarith [hres]
        exact (Real.lt_sqrt (by positivity)).mpr hr_lt
      have hpos_r : 0 < Real.sqrt (res + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hrt_eq : Real.sqrt (res + 1 : ℝ)⁻¹ = (Real.sqrt (res + 1 : ℝ))⁻¹ :=
        Real.sqrt_inv (res + 1 : ℝ)
      have hrt_bd : Real.sqrt (res + 1 : ℝ)⁻¹ *
          ((skMeasure sk Set.univ).toReal + ‖sk.v₀ l‖ ^ 2) < (k + 1 : ℝ)⁻¹ := by
        rw [hrt_eq]
        calc (Real.sqrt (res + 1 : ℝ))⁻¹ *
              ((skMeasure sk Set.univ).toReal + ‖sk.v₀ l‖ ^ 2)
            ≤ (Real.sqrt (res + 1 : ℝ))⁻¹ * ((skMeasure sk Set.univ).toReal + Ck ^ 2) := by
              gcongr
          _ < (Real.sqrt (res + 1 : ℝ))⁻¹ * ((skMeasure sk Set.univ).toReal + Ck ^ 2 + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hpos_r)
          _ < (k + 1 : ℝ)⁻¹ := by
              rw [inv_mul_lt_iff₀ hpos_r, lt_mul_inv_iff₀ (by positivity)]
              exact hr1
      linarith

private lemma tendsto_gluedMatUnit_wot_approx_inner (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n : ℕ} (r i j : ℕ) (T : ℕ → H →L[ℂ] H)
    (hTinner : ∀ k, ∀ m < k, ∀ l < k,
      ‖⟪T k (sk.v₀ m), sk.v₀ l⟫_ℂ -
        ⟪gluedMatUnit sk hF hσ hσ_mem n r i j (sk.v₀ m), sk.v₀ l⟫_ℂ‖ ≤
        2 * (k + 1 : ℝ)⁻¹)
    (m l : ℕ) :
    Tendsto (fun k ↦ ⟪T k (sk.v₀ m), sk.v₀ l⟫_ℂ) atTop
      (𝓝 ⟪gluedMatUnit sk hF hσ hσ_mem n r i j (sk.v₀ m), sk.v₀ l⟫_ℂ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨max (max m l + 1) (K0 + 1), fun k hk ↦ ?_⟩
  have hm : m < k := lt_of_le_of_lt (le_max_left m l)
    (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hk))
  have hl : l < k := lt_of_le_of_lt (le_max_right m l)
    (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hk))
  have hk0 : K0 + 1 ≤ k := (le_max_right _ _).trans hk
  rw [dist_eq_norm]
  calc ‖⟪T k (sk.v₀ m), sk.v₀ l⟫_ℂ -
          ⟪gluedMatUnit sk hF hσ hσ_mem n r i j (sk.v₀ m), sk.v₀ l⟫_ℂ‖
      ≤ 2 * (k + 1 : ℝ)⁻¹ := hTinner k m hm l hl
    _ ≤ 2 * (K0 + 1 : ℝ)⁻¹ := by gcongr; exact_mod_cast (by omega : K0 ≤ k)
    _ < 2 * (ε / 2) := by gcongr; simpa [one_div] using hK0
    _ = ε := by ring

lemma gluedMatUnit_mem_N (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) :
    gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1 ∈ N := by
  choose T hTN hTnorm _ _ hTinner using
    gluedMatUnit_wot_approx sk hF hσ hσ_mem hR hd r i j
  exact mem_of_tendsto_inner_dense_bounded N sk.v₀ (denseRange_sk_v0 sk) 2 T
    (gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1) hTN hTnorm
    (tendsto_gluedMatUnit_wot_approx_inner sk hF hσ hσ_mem r.1 i.1 j.1 T hTinner)

lemma cantorProj_mul_gluedMatUnit_self (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) :
    cantorProj sk hF * gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1 =
      gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1 := by
  let U := gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1
  choose T _ hTnorm hFT _ hTinner using gluedMatUnit_wot_approx sk hF hσ hσ_mem hR hd r i j
  have hinner := tendsto_gluedMatUnit_wot_approx_inner sk hF hσ hσ_mem r.1 i.1 j.1 T hTinner
  have hwot := tendsto_inner_of_tendsto_inner_dense_bounded sk.v₀ (denseRange_sk_v0 sk)
    2 T U hTnorm hinner
  refine ext_of_forall_inner_v0 sk fun m l ↦ ?_
  have htendL : Tendsto (fun k ↦ ⟪(cantorProj sk hF * T k) (sk.v₀ m), sk.v₀ l⟫_ℂ) atTop
      (𝓝 ⟪(cantorProj sk hF * U) (sk.v₀ m), sk.v₀ l⟫_ℂ) := by
    have hrew : ∀ A : H →L[ℂ] H,
        ⟪(cantorProj sk hF * A) (sk.v₀ m), sk.v₀ l⟫_ℂ =
          star ⟪cantorProj sk hF (sk.v₀ l), A (sk.v₀ m)⟫_ℂ := fun A ↦ by
      rw [mul_apply_eq_comp]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        cantorProj_star sk hF]
      exact (inner_conj_symm _ _).symm
    simp_rw [hrew]
    exact (continuous_star.tendsto _).comp (hwot (sk.v₀ m) (cantorProj sk hF (sk.v₀ l)))
  have htendR : Tendsto (fun k ↦ ⟪(cantorProj sk hF * T k) (sk.v₀ m), sk.v₀ l⟫_ℂ) atTop
      (𝓝 ⟪U (sk.v₀ m), sk.v₀ l⟫_ℂ) := by
    simp_rw [hFT]; exact hinner m l
  exact tendsto_nhds_unique htendL htendR

lemma cantorProj_mul_gluedMatUnit_disjoint (sk : CountableSkeleton H N)
    {F B : Set CantorSpace} (hF : MeasurableSet F) (hB : MeasurableSet B)
    (hdisj : Disjoint B F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) :
    cantorProj sk hB * gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1 = 0 := by
  let U := gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1
  choose T _ hTnorm _ hBT hTinner using gluedMatUnit_wot_approx sk hF hσ hσ_mem hR hd r i j
  have hinner := tendsto_gluedMatUnit_wot_approx_inner sk hF hσ hσ_mem r.1 i.1 j.1 T hTinner
  have hwot := tendsto_inner_of_tendsto_inner_dense_bounded sk.v₀ (denseRange_sk_v0 sk)
    2 T U hTnorm hinner
  refine ext_of_forall_inner_v0 sk fun m l ↦ ?_
  have htendL : Tendsto (fun k ↦ ⟪(cantorProj sk hB * T k) (sk.v₀ m), sk.v₀ l⟫_ℂ) atTop
      (𝓝 ⟪(cantorProj sk hB * U) (sk.v₀ m), sk.v₀ l⟫_ℂ) := by
    have hrew : ∀ A : H →L[ℂ] H,
        ⟪(cantorProj sk hB * A) (sk.v₀ m), sk.v₀ l⟫_ℂ =
          star ⟪cantorProj sk hB (sk.v₀ l), A (sk.v₀ m)⟫_ℂ := fun A ↦ by
      rw [mul_apply_eq_comp]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        cantorProj_star sk hB]
      exact (inner_conj_symm _ _).symm
    simp_rw [hrew]
    exact (continuous_star.tendsto _).comp (hwot (sk.v₀ m) (cantorProj sk hB (sk.v₀ l)))
  have htendR : Tendsto (fun k ↦ ⟪(cantorProj sk hB * T k) (sk.v₀ m), sk.v₀ l⟫_ℂ) atTop
      (𝓝 ⟪(0 : H →L[ℂ] H) (sk.v₀ m), sk.v₀ l⟫_ℂ) := by
    have hz : ∀ k, ⟪(cantorProj sk hB * T k) (sk.v₀ m), sk.v₀ l⟫_ℂ = 0 := fun k ↦ by
      rw [hBT k B hB hdisj, zero_apply, inner_zero_left]
    simp_rw [hz, zero_apply, inner_zero_left]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique htendL htendR

lemma gluedMatUnit_mul_cantorProj_self (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) :
    gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1 * cantorProj sk hF =
      gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1 := by
  have h := congrArg star (cantorProj_mul_gluedMatUnit_self sk hF hσ hσ_mem hR hd r j i)
  simpa [star_mul, cantorProj_star, gluedMatUnit_star] using h

lemma gluedMatUnit_mul_cantorProj_disjoint (sk : CountableSkeleton H N)
    {F B : Set CantorSpace} (hF : MeasurableSet F) (hB : MeasurableSet B)
    (hdisj : Disjoint B F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) :
    gluedMatUnit sk hF hσ hσ_mem n r.1 i.1 j.1 * cantorProj sk hB = 0 := by
  have h := congrArg star
    (cantorProj_mul_gluedMatUnit_disjoint sk hF hB hdisj hσ hσ_mem hR hd r j i)
  simpa [star_mul, cantorProj_star, gluedMatUnit_star] using h

end GluedMatUnitWOT

end VonNeumannAlgebra

