/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.Complex.KahlerRicci.Models

import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauBootstrap
import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauEstimate
import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauLaplacian
import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauOpenness
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerPoisson
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.ContDiff.HessianLimit
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

/-!
# Continuity Method for the Aubin–Yau Theorem (`c₁(M) < 0`)

This module establishes closedness along the complex Monge–Ampère continuity path (via uniform
`C^{2,α}` and Hermitian-metric a priori estimates, Arzelà–Ascoli, and `C^{2,α} → C^∞` bootstrap)
and combines nonemptiness (`0 ∈ S`), openness (`AubinYauOpenness`), closedness, connectedness of
`[0, 1]`, the Kähler–Ricci difference formula, and global uniqueness into the pure-proof under
standard Lean axioms of
the Aubin–Yau existence and uniqueness theorem (`c₁(M) < 0`).

## Main results

- `TauCeti.SmoothTwoForm.IsKahler.aubinYau_existsUnique_kahlerEinstein_neg_one_proof`:
  complete proof under standard Lean axioms of the Aubin–Yau existence and uniqueness theorem.
-/

public section
noncomputable section

open Filter Manifold Metric Module Set TauCeti TauCeti.PDE Topology
open scoped ComplexOrder ContDiff Matrix NNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsKahler

section Closedness

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {b : Basis (Fin (m + 1)) ℂ E}

private lemma exists_pos_le_one_mul_rpow_le {c a ε : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ c * δ ^ a ≤ ε := by
  refine ⟨min 1 ((ε / (c + 1)) ^ a⁻¹), lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _),
    min_le_left _ _, ?_⟩
  have hpow : (min 1 ((ε / (c + 1)) ^ a⁻¹)) ^ a ≤ ε / (c + 1) := by
    calc (min 1 ((ε / (c + 1)) ^ a⁻¹)) ^ a
        ≤ ((ε / (c + 1)) ^ a⁻¹) ^ a :=
          Real.rpow_le_rpow (lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)).le
            (min_le_right _ _) ha.le
      _ = ε / (c + 1) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ ha.ne', Real.rpow_one]
  calc c * (min 1 ((ε / (c + 1)) ^ a⁻¹)) ^ a
      ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left hpow hc
    _ ≤ (c + 1) * (ε / (c + 1)) := by gcongr; linarith
    _ = ε := by field_simp

private lemma tendsto_finset_sum_nat {ι : Type*} {G : Type*} [AddCommMonoid G]
    [TopologicalSpace G] [ContinuousAdd G] (s : Finset ι) (f : ι → ℕ → G) (g : ι → G)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma tendsto_finset_prod_nat {ι : Type*} {G : Type*} [CommMonoid G]
    [TopologicalSpace G] [ContinuousMul G] (s : Finset ι) (f : ι → ℕ → G) (g : ι → G)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons a s ha ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- **Closedness along the Aubin–Yau continuity path**: the set of `t ∈ [0, 1]` admitting a smooth
solution of `log (mongeAmpereRatio hσ hτ x) = φ x + t * f x` is closed in `ℝ`. -/
private theorem isClosed_mongeAmpere_continuity_set
    [T2Space M] [CompactSpace M] [Nonempty M]
    (𝒜 : FiniteHolomorphicAtlas b M)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {C : ℝ} (hC0 : 0 ≤ C)
    (hC2a : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E),
        τ = σ.perturbedForm φ →
        (∀ x : M, Real.log (mongeAmpereRatio hσ hτ x) = φ x + t * f x) →
        ‖ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (α := α) φ hα1.le‖ ≤ C) :
    IsClosed {t ∈ Icc (0 : ℝ) 1 |
      ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        ∃ hτ : (σ.perturbedForm φ).IsKahlerForm E,
          ∀ x : M, Real.log (mongeAmpereRatio hσ hτ x) = φ x + t * f x} := by
  let L := realCoordEquiv b
  let Sset : Set ℝ := {t ∈ Icc (0 : ℝ) 1 |
    ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∃ hτ : (σ.perturbedForm φ).IsKahlerForm E,
        ∀ x : M, Real.log (mongeAmpereRatio hσ hτ x) = φ x + t * f x}
  obtain ⟨M₀, _, lam₀, _, _, _, _, _, hlam₀_pos, _, _, _, hAU⟩ :=
    exists_uniform_chartHerm_bounds_of_mongeAmpere 𝒜 hσ f
  refine IsSeqClosed.isClosed fun tseq t_lim htseq hlim ↦ ?_
  have ht_mem : t_lim ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ (htseq n).1)
  have hex (n : ℕ) : ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∃ hτ : (σ.perturbedForm φ).IsKahlerForm E,
        ∀ x : M, Real.log (mongeAmpereRatio hσ hτ x) = φ x + tseq n * f x := (htseq n).2
  choose φn hτn hMAn using hex
  let B : ℝ≥0 := ⟨C, hC0⟩
  let Un (n : ℕ) : ManifoldC2Holder 𝒜 α := ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (α := α) (φn n) hα1.le
  have hUn_bdd (n : ℕ) : ‖Un n‖ ≤ B :=
    hC2a (tseq n) (htseq n).1 (φn n) (hτn n) rfl (hMAn n)
  have hφn_c0 (n : ℕ) (x : M) : |φn n x| ≤ M₀ :=
    (hAU (tseq n) (htseq n).1 (φn n) (hτn n) rfl (hMAn n)).1 x
  have hφn_quad (n : ℕ) (k : Fin 𝒜.N) (ξ : RealModel m)
      (hξ : ξ ∈ closedBall (𝒜.center k) (7 * 𝒜.rad k / 8)) (v : Fin (m + 1) → ℂ) :
      lam₀ * ∑ i, ‖v i‖ ^ 2 ≤
        (star v ⬝ᵥ chartHerm b (σ.perturbedForm (φn n)) (𝒜.pt k) (L.symm ξ) *ᵥ v).re :=
    ((hAU (tseq n) (htseq n).1 (φn n) (hτn n) rfl (hMAn n)).2.2.1 k ξ hξ v).1
  -- Step 1: Arzelà–Ascoli on `BoundedContinuousFunction M ℝ` extracts a convergent subsequence.
  let fn (n : ℕ) : BoundedContinuousFunction M ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨φn n, (φn n).contMDiff.continuous⟩
  let A : Set (BoundedContinuousFunction M ℝ) := range fn
  have hA_in : ∀ g : BoundedContinuousFunction M ℝ, ∀ x : M, g ∈ A → g x ∈ Icc (-M₀) M₀ := by
    rintro _ x ⟨n, rfl⟩
    exact abs_le.1 (hφn_c0 n x)
  have hA_equi : Equicontinuous ((↑) : A → M → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨k, hk⟩ := 𝒜.cover_quarter x
    obtain ⟨Ctr, hCtr⟩ := exists_chart_transition_bounds 𝒜 k hα1.le
    let S_k := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
    have hx_src : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source :=
      𝒜.mem_source_of_mem_chartPreimage k hk
    have hx_S : 𝒜.chartMap k x ∈ S_k :=
      ball_subset_ball (by linarith [𝒜.rad_pos k])
        (𝒜.chartMap_mem_ball_of_mem_chartPreimage k hk)
    let δ : ℝ := (ε / (2 * ((Ctr * B : ℝ≥0) + 1 : ℝ))) ^ ((α : ℝ)⁻¹)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    have hcont_cm : ContinuousAt (𝒜.chartMap k) x :=
      (𝒜.contMDiffOn_chartMap k).continuousOn.continuousAt
        ((isOpen_extChartAt_source (𝒜.pt k)).mem_nhds hx_src)
    have hnhds1 : (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source ∈ 𝓝 x :=
      (isOpen_extChartAt_source (𝒜.pt k)).mem_nhds hx_src
    have hnhds2 : 𝒜.chartMap k ⁻¹' S_k ∈ 𝓝 x :=
      hcont_cm.preimage_mem_nhds (isOpen_ball.mem_nhds hx_S)
    have hnhds3 : 𝒜.chartMap k ⁻¹' ball (𝒜.chartMap k x) δ ∈ 𝓝 x :=
      hcont_cm.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ_pos)
    filter_upwards [Filter.inter_mem hnhds1 (Filter.inter_mem hnhds2 hnhds3)] with y hy ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := hg
    have hy_src : y ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source := hy.1
    have hy_S : 𝒜.chartMap k y ∈ S_k := hy.2.1
    have hy_δ : dist (𝒜.chartMap k y) (𝒜.chartMap k x) < δ := hy.2.2
    have hhol_n := (hCtr (Un n)).2.2.2.2.1
    have hsum_le : ∑ j : Fin 𝒜.N, ‖((Un n).comp j).iteratedFDeriv 1‖₊ ≤ B := by
      rw [← NNReal.coe_le_coe]; push_cast
      calc ∑ j : Fin 𝒜.N, ‖((Un n).comp j).iteratedFDeriv 1‖
          ≤ ∑ j : Fin 𝒜.N, ‖(Un n).comp j‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [CkHolderSpace.norm_eq, Fin.sum_univ_three]
              linarith [norm_nonneg (((Un n).comp j).iteratedFDeriv 0),
                norm_nonneg (((Un n).comp j).iteratedFDeriv 2),
                NNReal.coe_nonneg
                  (nnHolderNorm α (iteratedFDeriv ℝ 2 ((Un n).comp j : RealModel m → ℝ)))]
        _ = ‖Un n‖ := (Un n).norm_eq.symm
        _ ≤ B := hUn_bdd n
    have hd := (hhol_n.mono_const (mul_le_mul_of_nonneg_left hsum_le zero_le)).dist_le hy_S hx_S
    have hcoe (z : M) (hz : z ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source) :
        Un n (𝒜.chartInv k (𝒜.chartMap k z)) = fn n z := by
      rw [𝒜.chartInv_chartMap k hz, ManifoldC2Holder.ofSmooth_apply]; rfl
    rw [hcoe y hy_src, hcoe x hx_src] at hd
    have hpow : dist (𝒜.chartMap k y) (𝒜.chartMap k x) ^ (α : ℝ) ≤ δ ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hy_δ.le (NNReal.coe_nonneg α)
    have hδ_pow : δ ^ (α : ℝ) = ε / (2 * ((Ctr * B : ℝ≥0) + 1 : ℝ)) := by
      dsimp only [δ]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.2 hα0).ne',
        Real.rpow_one]
    have hbound : ((Ctr * B : ℝ≥0) : ℝ) * δ ^ (α : ℝ) < ε := by
      rw [hδ_pow]
      have hden : 0 < (Ctr * B : ℝ≥0) + (1 : ℝ) := by positivity
      have hle : ((Ctr * B : ℝ≥0) : ℝ) * (ε / (2 * ((Ctr * B : ℝ≥0) + 1 : ℝ))) ≤
          ((Ctr * B : ℝ≥0) + (1 : ℝ)) * (ε / (2 * ((Ctr * B : ℝ≥0) + 1 : ℝ))) := by
        gcongr; linarith
      have hval : ((Ctr * B : ℝ≥0) + (1 : ℝ)) * (ε / (2 * ((Ctr * B : ℝ≥0) + 1 : ℝ))) = ε / 2 := by
        field_simp
      linarith
    change dist (fn n x) (fn n y) < ε
    rw [dist_comm]
    calc dist (fn n y) (fn n x)
        ≤ ((Ctr * B : ℝ≥0) : ℝ) * dist (𝒜.chartMap k y) (𝒜.chartMap k x) ^ (α : ℝ) := hd
      _ ≤ ((Ctr * B : ℝ≥0) : ℝ) * δ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (Ctr * B).coe_nonneg
      _ < ε := hbound
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-M₀) M₀) isCompact_Icc A hA_in hA_equi
  obtain ⟨u_bcf, -, ψ, hψ_mono, hψ_lim⟩ :=
    hcomp.isSeqCompact fun n ↦ subset_closure ⟨n, rfl⟩
  let u : M → ℝ := fun x ↦ u_bcf x
  let useq (n : ℕ) := φn (ψ n)
  let U (n : ℕ) := Un (ψ n)
  have hU_bdd (n : ℕ) : ‖U n‖ ≤ B := hUn_bdd (ψ n)
  have hu_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : M, |useq n x - u x| ≤ ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hψ_lim ε hε
    refine ⟨N₀, fun n hn x ↦ ?_⟩
    have h1 : dist (fn (ψ n) x) (u_bcf x) ≤ dist (fn (ψ n)) u_bcf :=
      BoundedContinuousFunction.dist_coe_le_dist x
    rw [Real.dist_eq] at h1
    exact h1.trans (hN₀ n hn).le
  have hu_lim (x : M) : Tendsto (fun n ↦ useq n x) atTop (𝓝 (u x)) :=
    Metric.tendsto_atTop.2 fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := hu_unif (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn ↦ by rw [Real.dist_eq]; exact (hN₀ n hn x).trans_lt (half_lt_self hε)⟩
  -- Step 2: Extract `Ulim : ManifoldC2Holder 𝒜 α` from the uniformly bounded `C^{2,α}` sequence.
  have hρ_bdd (k : Fin 𝒜.N) : ∃ Mρ : ℝ≥0, ∀ ξ, |𝒜.partWeight k ξ| ≤ Mρ := by
    have hcpt : HasCompactSupport (𝒜.partWeight k) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans (𝒜.tsupport_partWeight_subset k))
    obtain ⟨Mρ, hMρ, -⟩ :=
      exists_holderWith_and_abs_le_of_compact_smooth hα1.le (𝒜.contDiff_partWeight k) hcpt
    exact ⟨Mρ, hMρ⟩
  choose Mρ hMρ using hρ_bdd
  have hloc_reg (k : Fin 𝒜.N) :
      ContDiff ℝ 2 (𝒜.loc k u) ∧
      (∀ i ≤ 2, ∃ C : ℝ, ∀ ξ, ‖iteratedFDeriv ℝ i (𝒜.loc k u) ξ‖ ≤ C) ∧
      MemHolder α (iteratedFDeriv ℝ 2 (𝒜.loc k u)) := by
    let vn (n : ℕ) : RealModel m → ℝ := ((U n).comp k : RealModel m → ℝ)
    have hvn_norm (n : ℕ) : ‖(U n).comp k‖ ≤ B := by
      have h1 : ‖(U n).comp k‖ ≤ ∑ j : Fin 𝒜.N, ‖(U n).comp j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ k)
      rw [← (U n).norm_eq] at h1
      exact h1.trans (hU_bdd n)
    have hvn_unif : TendstoUniformly vn (𝒜.loc k u) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      let δ := ε / (2 * ((Mρ k : ℝ) + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨N₀, hN₀⟩ := hu_unif δ hδ
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn ξ
      have hvn_eq : vn n ξ = 𝒜.loc k (useq n) ξ := by
        dsimp only [vn]
        rw [(U n).comp_apply k ξ, 𝒜.loc_eq_partWeight_mul, 𝒜.loc_eq_partWeight_mul]
        simp only [U, Un, useq, ManifoldC2Holder.ofSmooth_apply]
      rw [Real.dist_eq, hvn_eq, 𝒜.loc_eq_partWeight_mul, 𝒜.loc_eq_partWeight_mul, ← mul_sub,
        abs_mul, abs_sub_comm]
      calc |𝒜.partWeight k ξ| * |useq n (𝒜.chartInv k ξ) - u (𝒜.chartInv k ξ)|
          ≤ (Mρ k : ℝ) * δ := mul_le_mul (hMρ k ξ) (hN₀ n hn _) (abs_nonneg _) (Mρ k).coe_nonneg
        _ < ((Mρ k : ℝ) + 1) * δ := by nlinarith
        _ = ε / 2 := by dsimp only [δ]; field_simp
        _ < ε := half_lt_self hε
    have hvn_diff (n : ℕ) : DifferentiableOn ℝ (vn n) univ :=
      ((U n).comp k).contDiff.differentiable (by norm_num) |>.differentiableOn
    have hvn_D1_hol (n : ℕ) : HolderOnWith (3 * B) α (fderiv ℝ (vn n)) univ := by
      have h := ((U n).comp k).holderWith_iteratedFDeriv_of_le hα1.le (by decide : 1 ≤ 2)
      refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
      have heq : ‖fderiv ℝ (vn n) x - fderiv ℝ (vn n) y‖ =
          ‖iteratedFDeriv ℝ 1 (vn n) x - iteratedFDeriv ℝ 1 (vn n) y‖ := by
        rw [← (continuousMultilinearCurryFin1 ℝ (RealModel m) ℝ).norm_map, map_sub]
        congr 1; ext v; simp
      rw [dist_eq_norm, heq, ← dist_eq_norm]
      refine (h.dist_le x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      have hle : 3 * ‖(U n).comp k‖₊ ≤ 3 * B := by
        rw [← NNReal.coe_le_coe]; push_cast; linarith [hvn_norm n]
      exact_mod_cast hle
    have hvn_D2_hol (n : ℕ) : HolderOnWith B α (fderiv ℝ (fderiv ℝ (vn n))) univ := by
      have h := ((U n).comp k).holderWith_fderiv_fderiv
      refine (h.holderOnWith univ).mono_const ?_
      rw [← NNReal.coe_le_coe]
      exact ((U n).comp k).nnHolderNorm_iteratedFDeriv_le.trans (hvn_norm n)
    have hvn_loc : TendstoLocallyUniformlyOn vn (𝒜.loc k u) atTop univ :=
      tendstoLocallyUniformlyOn_univ.2 hvn_unif.tendstoLocallyUniformly
    obtain ⟨hcd1, -⟩ := contDiffOn_one_and_holderOnWith_fderiv_of_tendstoLocallyUniformlyOn
      hα0 isOpen_univ (Filter.Eventually.of_forall hvn_diff) hvn_loc
      (Filter.Eventually.of_forall hvn_D1_hol)
    have hD1_unif : TendstoUniformly (fun n ↦ fderiv ℝ (vn n)) (fderiv ℝ (𝒜.loc k u)) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδ1, hδB⟩ :=
        exists_pos_le_one_mul_rpow_le (by positivity : 0 ≤ 4 * (B : ℝ)) (NNReal.coe_pos.2 hα0)
          (by positivity : 0 < ε / 4)
      let cδ : ℝ := 34 / δ + 32 / δ ^ 2
      have hcδ : 0 < cδ := by positivity
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
        ((Metric.tendstoUniformly_iff.1 hvn_unif) (ε / (8 * cδ)) (by positivity))
      have hD1_pt (ξ : RealModel m) :
          Tendsto (fun n ↦ fderiv ℝ (vn n) ξ) atTop (𝓝 (fderiv ℝ (𝒜.loc k u) ξ)) :=
        tendsto_fderiv_of_tendstoLocallyUniformlyOn_of_holderOnWith hα0 isOpen_univ
          (Filter.Eventually.of_forall hvn_diff) hvn_loc
          (Filter.Eventually.of_forall hvn_D1_hol) (mem_univ ξ)
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn ξ
      have hpair (j : ℕ) (hj : N₀ ≤ j) :
          ‖fderiv ℝ (vn j) ξ - fderiv ℝ (vn n) ξ‖ ≤ ε / 4 + 4 * (B : ℝ) * δ ^ (α : ℝ) := by
        let w : RealModel m → ℝ := fun η ↦ vn j η - vn n η
        have hw_cd : ContDiff ℝ 2 w := ((U j).comp k).contDiff.sub ((U n).comp k).contDiff
        have hw_M (η : RealModel m) : ‖w η‖ ≤ ε / (4 * cδ) := by
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          calc dist (vn j η) (vn n η)
              ≤ dist (vn j η) (𝒜.loc k u η) + dist (𝒜.loc k u η) (vn n η) := dist_triangle _ _ _
            _ ≤ ε / (8 * cδ) + ε / (8 * cδ) := by
                have h1 := hN₀ j hj η; rw [dist_comm] at h1
                exact add_le_add h1.le (hN₀ n hn η).le
            _ = ε / (4 * cδ) := by field_simp; ring
        have hsub_D2 (η : RealModel m) : iteratedFDeriv ℝ 2 w η =
            iteratedFDeriv ℝ 2 (vn j) η - iteratedFDeriv ℝ 2 (vn n) η :=
          congrFun (iteratedFDeriv_sub ((U j).comp k).contDiff ((U n).comp k).contDiff) η
        have hw_hol : HolderWith (2 * B) α (iteratedFDeriv ℝ 2 w) := by
          refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
          rw [hsub_D2 x, hsub_D2 y]
          have hj_h : dist (iteratedFDeriv ℝ 2 (vn j) x) (iteratedFDeriv ℝ 2 (vn j) y) ≤
              (B : ℝ) * dist x y ^ (α : ℝ) :=
            (((U j).comp k).memHolder_iteratedFDeriv.holderWith.dist_le x y).trans
              (mul_le_mul_of_nonneg_right
                (((U j).comp k).nnHolderNorm_iteratedFDeriv_le.trans (hvn_norm j))
                (Real.rpow_nonneg dist_nonneg _))
          have hn_h : dist (iteratedFDeriv ℝ 2 (vn n) x) (iteratedFDeriv ℝ 2 (vn n) y) ≤
              (B : ℝ) * dist x y ^ (α : ℝ) :=
            (((U n).comp k).memHolder_iteratedFDeriv.holderWith.dist_le x y).trans
              (mul_le_mul_of_nonneg_right
                (((U n).comp k).nnHolderNorm_iteratedFDeriv_le.trans (hvn_norm n))
                (Real.rpow_nonneg dist_nonneg _))
          calc dist (iteratedFDeriv ℝ 2 (vn j) x - iteratedFDeriv ℝ 2 (vn n) x)
                (iteratedFDeriv ℝ 2 (vn j) y - iteratedFDeriv ℝ 2 (vn n) y)
              ≤ dist (iteratedFDeriv ℝ 2 (vn j) x) (iteratedFDeriv ℝ 2 (vn j) y) +
                  dist (iteratedFDeriv ℝ 2 (vn n) x) (iteratedFDeriv ℝ 2 (vn n) y) :=
                dist_sub_sub_le _ _ _ _
            _ ≤ (B : ℝ) * dist x y ^ (α : ℝ) + (B : ℝ) * dist x y ^ (α : ℝ) := add_le_add hj_h hn_h
            _ = ((2 * B : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
        have h1 := (hw_hol.norm_fderiv_le_and_norm_iteratedFDeriv_two_le hw_cd hw_M hδ hδ1).1 ξ
        have hfd_w : fderiv ℝ w ξ = fderiv ℝ (vn j) ξ - fderiv ℝ (vn n) ξ :=
          fderiv_sub (((U j).comp k).contDiff.differentiable (by norm_num) ξ)
            (((U n).comp k).contDiff.differentiable (by norm_num) ξ)
        rw [hfd_w] at h1
        refine h1.trans (le_of_eq ?_)
        have hc : cδ * (ε / (4 * cδ)) = ε / 4 := by field_simp
        push_cast; linarith
      have hlim_le : ‖fderiv ℝ (𝒜.loc k u) ξ - fderiv ℝ (vn n) ξ‖ ≤
          ε / 4 + 4 * (B : ℝ) * δ ^ (α : ℝ) :=
        le_of_tendsto ((hD1_pt ξ).sub tendsto_const_nhds).norm
          (Filter.eventually_atTop.2 ⟨N₀, hpair⟩)
      rw [dist_eq_norm]; linarith [hlim_le, hδB]
    have hD1_diff (n : ℕ) : DifferentiableOn ℝ (fderiv ℝ (vn n)) univ :=
      ((((U n).comp k).contDiff.fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero).differentiableOn
    have hD1_loc : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (vn n))
        (fderiv ℝ (𝒜.loc k u)) atTop univ :=
      tendstoLocallyUniformlyOn_univ.2 hD1_unif.tendstoLocallyUniformly
    obtain ⟨hcd2, hhol2⟩ :=
      contDiffOn_two_and_holderOnWith_fderiv_fderiv_of_tendstoLocallyUniformlyOn
        hα0 isOpen_univ (Filter.Eventually.of_forall hD1_diff)
        (hcd1.differentiableOn one_ne_zero) hD1_loc
        (Filter.Eventually.of_forall hvn_D2_hol)
    refine ⟨contDiffOn_univ.1 hcd2, fun i hi ↦ ⟨B, fun ξ ↦ ?_⟩, ?_⟩
    · interval_cases i
      · rw [norm_iteratedFDeriv_zero]
        exact le_of_tendsto (hvn_unif.tendsto_at ξ).norm
          (Filter.Eventually.of_forall fun n ↦ (((U n).comp k).norm_apply_le ξ).trans (hvn_norm n))
      · rw [norm_iteratedFDeriv_one]
        exact le_of_tendsto (hD1_unif.tendsto_at ξ).norm
          (Filter.Eventually.of_forall fun n ↦ by
            have := ((U n).comp k).norm_iteratedFDeriv_apply_le (by decide : 1 ≤ 2) ξ
            rw [norm_iteratedFDeriv_one] at this; exact this.trans (hvn_norm n))
      · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
        exact norm_fderiv_le_of_tendstoLocallyUniformlyOn_of_holderOnWith hα0 isOpen_univ
          (Filter.Eventually.of_forall hD1_diff) hD1_loc
          (Filter.Eventually.of_forall hvn_D2_hol)
          (Filter.Eventually.of_forall fun n ↦ by
            have := ((U n).comp k).norm_iteratedFDeriv_apply_le le_rfl ξ
            rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
            exact this.trans (hvn_norm n))
          (mem_univ ξ)
    · refine ⟨B, holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)⟩
      have hd : dist (iteratedFDeriv ℝ 2 (𝒜.loc k u) x) (iteratedFDeriv ℝ 2 (𝒜.loc k u) y) =
          dist (fderiv ℝ (fderiv ℝ (𝒜.loc k u)) x) (fderiv ℝ (fderiv ℝ (𝒜.loc k u)) y) := by
        rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
          ← continuousMultilinearCurryFin2_iteratedFDeriv_two]
        exact ((continuousMultilinearCurryFin2 ℝ (RealModel m) ℝ).isometry.dist_eq _ _).symm
      rw [hd]; exact hhol2.dist_le (mem_univ x) (mem_univ y)
  let Ulim : ManifoldC2Holder 𝒜 α := ManifoldC2Holder.ofLoc u hloc_reg
  have hUlim_eq : (Ulim : M → ℝ) = u := funext fun y ↦ ManifoldC2Holder.ofLoc_apply u hloc_reg y
  -- Step 3: Pass `PosDef` and the chart Monge–Ampère equation to `Ulim` on every `3/4`-radius ball.
  have hchart_lim (k : Fin 𝒜.N) :
      ∀ ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4),
        (perturbedChartHerm 𝒜 σ Ulim k ξ).PosDef ∧
        Real.log (perturbedChartHerm 𝒜 σ Ulim k ξ).det.re -
          Real.log (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re =
          Ulim (𝒜.chartInv k ξ) + t_lim * f (𝒜.chartInv k ξ) := by
    let S_k := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
    obtain ⟨Ctr, hCtr⟩ := exists_chart_transition_bounds 𝒜 k hα1.le
    let wn (n : ℕ) : RealModel m → ℝ := fun η ↦ useq n (𝒜.chartInv k η)
    let w : RealModel m → ℝ := fun η ↦ u (𝒜.chartInv k η)
    have hwn_unif : TendstoUniformlyOn wn w atTop S_k := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hu_unif (ε / 2) (half_pos hε)
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn η _
      rw [Real.dist_eq, abs_sub_comm]
      exact (hN₀ n hn _).trans_lt (half_lt_self hε)
    have hwn_D1_hol (n : ℕ) : HolderOnWith (Ctr * B) α (fderiv ℝ (wn n)) S_k := by
      have h := (hCtr (U n)).2.2.2.2.2.1
      have hcoe : (fun η ↦ (U n) (𝒜.chartInv k η)) = wn n :=
        funext fun η ↦ ManifoldC2Holder.ofSmooth_apply _ _ _
      rw [hcoe] at h
      refine h.mono_const (mul_le_mul_of_nonneg_left ?_ zero_le)
      rw [← NNReal.coe_le_coe]; push_cast
      calc ∑ j : Fin 𝒜.N, (‖((U n).comp j).iteratedFDeriv 1‖ + ‖((U n).comp j).iteratedFDeriv 2‖)
          ≤ ∑ j : Fin 𝒜.N, ‖(U n).comp j‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [CkHolderSpace.norm_eq, Fin.sum_univ_three]
              linarith [norm_nonneg (((U n).comp j).iteratedFDeriv 0),
                NNReal.coe_nonneg
                  (nnHolderNorm α (iteratedFDeriv ℝ 2 ((U n).comp j : RealModel m → ℝ)))]
        _ = ‖U n‖ := (U n).norm_eq.symm
        _ ≤ B := hU_bdd n
    have hwn_D2_hol (n : ℕ) : HolderOnWith (Ctr * B) α (fderiv ℝ (fderiv ℝ (wn n))) S_k := by
      have h := (hCtr (U n)).2.2.2.2.2.2
      have hcoe : (fun η ↦ (U n) (𝒜.chartInv k η)) = wn n :=
        funext fun η ↦ ManifoldC2Holder.ofSmooth_apply _ _ _
      rw [hcoe] at h
      refine HolderOnWith.of_dist_le fun a ha c hc ↦ ?_
      have hd : dist (fderiv ℝ (fderiv ℝ (wn n)) a) (fderiv ℝ (fderiv ℝ (wn n)) c) =
          dist (iteratedFDeriv ℝ 2 (wn n) a) (iteratedFDeriv ℝ 2 (wn n) c) := by
        rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
          ← continuousMultilinearCurryFin2_iteratedFDeriv_two]
        exact (continuousMultilinearCurryFin2 ℝ (RealModel m) ℝ).isometry.dist_eq _ _
      rw [hd]
      exact (h.dist_le ha hc).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hU_bdd n) Ctr.coe_nonneg)
          (Real.rpow_nonneg dist_nonneg _))
    have hwn_diff (n : ℕ) : DifferentiableOn ℝ (wn n) S_k := by
      have h := (hCtr (U n)).1
      have hcoe : (fun η ↦ (U n) (𝒜.chartInv k η)) = wn n :=
        funext fun η ↦ ManifoldC2Holder.ofSmooth_apply _ _ _
      rw [hcoe] at h; exact h.differentiableOn (by norm_num)
    have hwn_D1_diff (n : ℕ) : DifferentiableOn ℝ (fderiv ℝ (wn n)) S_k := by
      have h := (hCtr (U n)).1
      have hcoe : (fun η ↦ (U n) (𝒜.chartInv k η)) = wn n :=
        funext fun η ↦ ManifoldC2Holder.ofSmooth_apply _ _ _
      rw [hcoe] at h
      exact (h.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn (by norm_num)
    have hD1_loc : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (wn n)) (fderiv ℝ w) atTop S_k := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
      intro K hKS hKcpt
      obtain ⟨δ0, hδ0, hthick0⟩ := hKcpt.exists_thickening_subset_open isOpen_ball hKS
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ1, hδ1, -, hδ1B⟩ :=
        exists_pos_le_one_mul_rpow_le (by positivity : 0 ≤ 2 * ((Ctr * B : ℝ≥0) : ℝ))
          (NNReal.coe_pos.2 hα0) (by positivity : 0 < ε / 4)
      let r0 : ℝ := min (δ0 / 2) δ1
      have hr0_pos : 0 < r0 := lt_min (half_pos hδ0) hδ1
      have hr0_S (z : RealModel m) (hz : z ∈ K) : ball z r0 ⊆ S_k :=
        (ball_subset_thickening hz r0).trans
          ((thickening_mono (by linarith [min_le_left (δ0 / 2) δ1]) K).trans hthick0)
      obtain ⟨N₀, hN₀⟩ := hu_unif (ε * r0 / 32) (by positivity)
      have hD1_pt (z : RealModel m) (hz : z ∈ S_k) :
          Tendsto (fun n ↦ fderiv ℝ (wn n) z) atTop (𝓝 (fderiv ℝ w z)) :=
        tendsto_fderiv_of_tendstoLocallyUniformlyOn_of_holderOnWith hα0 isOpen_ball
          (Filter.Eventually.of_forall hwn_diff) hwn_unif.tendstoLocallyUniformlyOn
          (Filter.Eventually.of_forall hwn_D1_hol) hz
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn z hzK
      have hpair (j : ℕ) (hj : N₀ ≤ j) : ‖fderiv ℝ (wn j) z - fderiv ℝ (wn n) z‖ ≤ ε / 2 := by
        have hball : ball z r0 ⊆ S_k := hr0_S z hzK
        have herr (y : RealModel m) (_hy : y ∈ ball z r0) : ‖wn j y - wn n y‖ ≤ ε * r0 / 16 := by
          rw [Real.norm_eq_abs]
          calc |useq j (𝒜.chartInv k y) - useq n (𝒜.chartInv k y)|
              = |(useq j (𝒜.chartInv k y) - u (𝒜.chartInv k y)) -
                  (useq n (𝒜.chartInv k y) - u (𝒜.chartInv k y))| := by ring_nf
            _ ≤ |useq j (𝒜.chartInv k y) - u (𝒜.chartInv k y)| +
                  |useq n (𝒜.chartInv k y) - u (𝒜.chartInv k y)| := abs_sub _ _
            _ ≤ ε * r0 / 32 + ε * r0 / 32 := add_le_add (hN₀ j hj _) (hN₀ n hn _)
            _ = ε * r0 / 16 := by ring
        have hop := ((hwn_D1_hol j).mono hball).norm_fderiv_sub_fderiv_le_of_norm_sub_le_ball
          ((hwn_D1_hol n).mono hball) ((hwn_diff j).mono hball) ((hwn_diff n).mono hball)
          herr hr0_pos
        have hr0_pow : 2 * ((Ctr * B : ℝ≥0) : ℝ) * r0 ^ (α : ℝ) ≤ ε / 4 :=
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hr0_pos.le (min_le_right _ _) (NNReal.coe_nonneg α))
            (by positivity)).trans hδ1B
        have h4 : 4 * (ε * r0 / 16) / r0 = ε / 4 := by field_simp; ring
        linarith
      have hlim_le : ‖fderiv ℝ w z - fderiv ℝ (wn n) z‖ ≤ ε / 2 :=
        le_of_tendsto ((hD1_pt z (hKS hzK)).sub tendsto_const_nhds).norm
          (Filter.eventually_atTop.2 ⟨N₀, hpair⟩)
      rw [dist_eq_norm]; linarith
    intro ξ hξ
    have hD2_pt : Tendsto (fun n ↦ fderiv ℝ (fderiv ℝ (wn n)) ξ) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ w) ξ)) :=
      tendsto_fderiv_of_tendstoLocallyUniformlyOn_of_holderOnWith hα0 isOpen_ball
        (Filter.Eventually.of_forall hwn_D1_diff) hD1_loc
        (Filter.Eventually.of_forall hwn_D2_hol) hξ
    have hH_lim (a c : Fin (m + 1)) :
        Tendsto (fun n ↦ perturbedChartHerm 𝒜 σ (useq n) k ξ a c) atTop
          (𝓝 (perturbedChartHerm 𝒜 σ Ulim k ξ a c)) := by
      have hev_fn (p q : Fin (2 * m + 1 + 1)) :
          Continuous (fun H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ ↦
            H (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ))) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).continuous.comp
          (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single p (1 : ℝ))).continuous
      have hcomp_c : Continuous (fun H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ ↦
          chartHerm b σ (𝒜.pt k) (L.symm ξ) a c + complexHessianOfBilin H a c) := by
        have hre : Continuous (fun H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ ↦
            (complexHessianOfBilin H a c).re) := by
          simp_rw [complexHessianOfBilin_re]
          exact continuous_const.mul ((hev_fn _ _).add (hev_fn _ _))
        have him : Continuous (fun H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ ↦
            (complexHessianOfBilin H a c).im) := by
          simp_rw [complexHessianOfBilin_im]
          exact continuous_const.mul ((hev_fn _ _).sub (hev_fn _ _))
        have hch : Continuous (fun H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ ↦
            complexHessianOfBilin H a c) := by
          have heq : (fun H ↦ complexHessianOfBilin H a c) =
              fun H ↦ ((complexHessianOfBilin H a c).re : ℂ) +
                ((complexHessianOfBilin H a c).im : ℂ) * Complex.I :=
            funext fun H ↦ (Complex.re_add_im _).symm
          rw [heq]
          exact (Complex.continuous_ofReal.comp hre).add
            ((Complex.continuous_ofReal.comp him).mul continuous_const)
        exact continuous_const.add hch
      have hw_eq : w = fun η ↦ Ulim (𝒜.chartInv k η) := by rw [hUlim_eq]
      have h1 := (hcomp_c.tendsto _).comp hD2_pt
      simpa only [Function.comp_def, perturbedChartHerm_def, Matrix.add_apply, wn, hw_eq] using h1
    have hξ_r : ξ ∈ ball (𝒜.center k) (𝒜.rad k) :=
      ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ
    have hξ_78 : ξ ∈ closedBall (𝒜.center k) (7 * 𝒜.rad k / 8) :=
      ball_subset_closedBall (ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ)
    have hpos_lim : (perturbedChartHerm 𝒜 σ Ulim k ξ).PosDef := by
      refine posDef_of_quad_lower (isHermitian_perturbedChartHerm 𝒜 hσ hα1.le Ulim k hξ)
        hlam₀_pos fun v ↦ ?_
      have hquad_lim : Tendsto
          (fun n ↦ (star v ⬝ᵥ perturbedChartHerm 𝒜 σ (useq n) k ξ *ᵥ v).re) atTop
          (𝓝 (star v ⬝ᵥ perturbedChartHerm 𝒜 σ Ulim k ξ *ᵥ v).re) := by
        have hdot (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
            (star v ⬝ᵥ H *ᵥ v).re = ∑ a, ∑ c, (star (v a) * (H a c * v c)).re := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
        simp_rw [hdot]
        exact tendsto_finset_sum_nat Finset.univ _ _ fun a _ ↦
          tendsto_finset_sum_nat Finset.univ _ _ fun c _ ↦
            (Complex.continuous_re.tendsto _).comp
              (tendsto_const_nhds.mul ((hH_lim a c).mul tendsto_const_nhds))
      refine ge_of_tendsto hquad_lim (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [perturbedChartHerm_eq_chartHerm_perturbedForm 𝒜 σ (useq n) k hξ_r]
      exact hφn_quad (ψ n) k ξ hξ_78 v
    refine ⟨hpos_lim, ?_⟩
    have hdet_lim : Tendsto (fun n ↦ (perturbedChartHerm 𝒜 σ (useq n) k ξ).det.re) atTop
        (𝓝 (perturbedChartHerm 𝒜 σ Ulim k ξ).det.re) := by
      have hdet_eq (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
          H.det.re = (∑ π : Equiv.Perm (Fin (m + 1)),
            (Equiv.Perm.sign π : ℂ) * ∏ r, H (π r) r).re := by
        congr 1; rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun π _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
      simp_rw [hdet_eq]
      exact (Complex.continuous_re.tendsto _).comp
        (tendsto_finset_sum_nat Finset.univ _ _ fun π _ ↦
          tendsto_const_nhds.mul
            (tendsto_finset_prod_nat Finset.univ _ _ fun r _ ↦ hH_lim (π r) r))
    have hlhs_lim : Tendsto
        (fun n ↦ Real.log (perturbedChartHerm 𝒜 σ (useq n) k ξ).det.re -
          Real.log (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re) atTop
        (𝓝 (Real.log (perturbedChartHerm 𝒜 σ Ulim k ξ).det.re -
          Real.log (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re)) :=
      ((Real.continuousAt_log (posDef_det_re_pos_and_im_zero hpos_lim).1.ne').tendsto.comp
        hdet_lim).sub tendsto_const_nhds
    have hMA_n_chart (n : ℕ) :
        Real.log (perturbedChartHerm 𝒜 σ (useq n) k ξ).det.re -
          Real.log (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re =
          useq n (𝒜.chartInv k ξ) + tseq (ψ n) * f (𝒜.chartInv k ξ) := by
      have hz : L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
        𝒜.symm_mem_target k (ball_subset_closedBall hξ_r)
      have h1 := mongeAmpereRatio_inChart b hσ (hτn (ψ n)) (𝒜.pt k) hz
      rw [← 𝒜.chartInv_def k ξ,
        ← perturbedChartHerm_eq_chartHerm_perturbedForm 𝒜 σ (useq n) k hξ_r] at h1
      have hHσ_pos := posDef_det_re_pos_and_im_zero (chartHerm_posDef b hσ (𝒜.pt k) hz)
      have hHτ_pd : (perturbedChartHerm 𝒜 σ (useq n) k ξ).PosDef := by
        rw [perturbedChartHerm_eq_chartHerm_perturbedForm 𝒜 σ (useq n) k hξ_r]
        exact chartHerm_posDef b (hτn (ψ n)) (𝒜.pt k) hz
      have hHτ_pos := posDef_det_re_pos_and_im_zero hHτ_pd
      have hσ_eq : (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det =
          ((chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re : ℂ) :=
        Complex.ext rfl (by simp [hHσ_pos.2])
      have hτ_eq : (perturbedChartHerm 𝒜 σ (useq n) k ξ).det =
          ((perturbedChartHerm 𝒜 σ (useq n) k ξ).det.re : ℂ) :=
        Complex.ext rfl (by simp [hHτ_pos.2])
      have hratio : mongeAmpereRatio hσ (hτn (ψ n)) (𝒜.chartInv k ξ) =
          (perturbedChartHerm 𝒜 σ (useq n) k ξ).det.re /
            (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re := by
        rw [h1]
        have hdet : ((chartHerm b σ (𝒜.pt k) (L.symm ξ))⁻¹ *
            perturbedChartHerm 𝒜 σ (useq n) k ξ).det =
            (((perturbedChartHerm 𝒜 σ (useq n) k ξ).det.re /
              (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re : ℝ) : ℂ) := by
          conv_lhs => rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
            hσ_eq, hτ_eq]
          push_cast; ring
        rw [hdet, Complex.ofReal_re]
      have hM := hMAn (ψ n) (𝒜.chartInv k ξ)
      rw [hratio, Real.log_div hHτ_pos.1.ne' hHσ_pos.1.ne'] at hM
      exact hM
    simp_rw [hMA_n_chart] at hlhs_lim
    have hrhs_lim : Tendsto
        (fun n ↦ useq n (𝒜.chartInv k ξ) + tseq (ψ n) * f (𝒜.chartInv k ξ)) atTop
        (𝓝 (Ulim (𝒜.chartInv k ξ) + t_lim * f (𝒜.chartInv k ξ))) := by
      rw [hUlim_eq]
      exact (hu_lim (𝒜.chartInv k ξ)).add
        ((hlim.comp hψ_mono.tendsto_atTop).mul tendsto_const_nhds)
    exact tendsto_nhds_unique hlhs_lim hrhs_lim
  -- Step 4: Bootstrap `Ulim : ManifoldC2Holder 𝒜 α` to a smooth solution `φ_*`.
  obtain ⟨φ_lim, -, hτ_lim, hMA_lim⟩ :=
    contMDiff_infty_of_mongeAmpere_chartC2Holder 𝒜 hσ hα0 hα1 t_lim f Ulim
      (fun k ξ hξ ↦ (hchart_lim k ξ hξ).1) (fun k ξ hξ ↦ (hchart_lim k ξ hξ).2)
  exact ⟨ht_mem, φ_lim, hτ_lim, hMA_lim⟩

end Closedness

section MainTheorem

open PaperLib.Geometry.Complex (IsKahlerEinstein isKahlerEinstein_iff)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Aubin–Yau Existence and Uniqueness Theorem for Negative First Chern Class** (pure-proof in
standard Lean axioms):
on a compact connected Hausdorff complex manifold `M` with Kähler form `σ` satisfying
`[ρ_σ] = -[σ]` in `H²_dR(M, ℝ)`, there exists a unique Kähler–Einstein form `τ` with Einstein
constant `-1`, and it lies in the `i∂∂̄`-perturbation class of `σ`. -/
theorem aubinYau_existsUnique_kahlerEinstein_neg_one_proof
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (hσ : σ.IsKahlerForm E)
    (hσ_class : hσ.ricciClass = -(deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩)) :
    (∃! τ : SmoothTwoForm 𝓘(ℝ, E) M, ∃ hτ : τ.IsKahlerForm E, IsKahlerEinstein hτ (-1)) ∧
      ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        ∃ hτ : (σ.perturbedForm φ).IsKahlerForm E, IsKahlerEinstein hτ (-1) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ E) with hn0 | hn_pos
  · -- Complex dimension 0: `E` is subsingleton, so every smooth 2-form vanishes identically.
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn0
    have hall_zero : ∀ η : SmoothTwoForm 𝓘(ℝ, E) M, η = 0 := fun η ↦
      SmoothBundleForm.ext_eval₂ fun x u v ↦ by
        have huv : u = v := hsub.elim u v
        subst huv
        rw [SmoothBundleForm.eval₂_self, SmoothBundleForm.eval₂_apply]
        rfl
    have hKE : IsKahlerEinstein hσ (-1) := by
      rw [isKahlerEinstein_iff, hall_zero hσ.ricciForm, hall_zero σ, smul_zero]
    refine ⟨⟨σ, ⟨hσ, hKE⟩, fun τ _ ↦ (hall_zero τ).trans (hall_zero σ).symm⟩, 0, ?_⟩
    rw [SmoothTwoForm.perturbedForm_zero]
    exact ⟨hσ, hKE⟩
  · -- Positive complex dimension `m + 1`.
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    let _ : Nonempty M := ConnectedSpace.toNonempty
    let b : Basis (Fin (m + 1)) ℂ E := Module.finBasisOfFinrankEq ℂ E hm
    obtain ⟨𝒜⟩ := exists_finiteHolomorphicAtlas (M := M) b
    -- Step 1: Extract smooth potential `f` with `hσ.ricciForm + σ = realIDelDelBar E f`.
    let η : SmoothTwoForm 𝓘(ℝ, E) M := hσ.ricciForm + σ
    have hη_closed_mem : η ∈ closedForms 𝓘(ℝ, E) M 2 :=
      Submodule.add_mem _
        ((mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed_ricciForm))
        ((mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed))
    have hη_exact : ∃ α : SmoothForm 𝓘(ℝ, E) M ℝ 1, mextDeriv α.1 = η.1 := by
      have hclass0 : deRhamCohomology.mk 𝓘(ℝ, E) 2 ⟨η, hη_closed_mem⟩ = 0 := by
        have hadd : (⟨η, hη_closed_mem⟩ : closedForms 𝓘(ℝ, E) M 2) =
            ⟨hσ.ricciForm, (mem_closedForms 𝓘(ℝ, E) _).mpr
              ((SmoothForm.isClosed_def _).mp hσ.isClosed_ricciForm)⟩ +
            ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr
              ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩ := rfl
        rw [hadd, map_add, ← hσ.ricciClass_def, hσ_class, neg_add_cancel]
      have hmem : η ∈ exactForms 𝓘(ℝ, E) M 2 :=
        (deRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, E) 2 ⟨η, hη_closed_mem⟩).1 hclass0
      rw [exactForms_succ, LinearMap.mem_range] at hmem
      obtain ⟨α, hα⟩ := hmem
      exact ⟨α, by simpa only [mextDerivₗ_apply] using congrArg Subtype.val hα⟩
    have hη_inv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
      refine SmoothTwoForm.invariant_iff.2 fun x u v ↦ ?_
      rw [SmoothBundleForm.eval₂_add, SmoothBundleForm.eval₂_add,
        SmoothTwoForm.invariant_iff.1 hσ.invariant_ricciForm x u v,
        SmoothTwoForm.invariant_iff.1 hσ.invariant x u v]
    obtain ⟨f, hf⟩ := exists_eq_realIDelDelBar_of_exact hσ hη_exact hη_inv
    -- Step 2: Set up the continuity set `S ⊆ [0, 1]`.
    obtain ⟨α, hα0, hα1, C, hC0, hC2a⟩ :=
      exists_uniform_C2Holder_bound_of_mongeAmpere 𝒜 hσ f
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 |
      ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        ∃ hτ : (σ.perturbedForm φ).IsKahlerForm E,
          ∀ x : M, Real.log (mongeAmpereRatio hσ hτ x) = φ x + t * f x}
    have h0_mem : (0 : ℝ) ∈ S := by
      refine ⟨⟨le_rfl, zero_le_one⟩, 0, ?_⟩
      have hτ0 : (σ.perturbedForm 0).IsKahlerForm E := by
        rw [SmoothTwoForm.perturbedForm_zero]; exact hσ
      refine ⟨hτ0, fun x ↦ ?_⟩
      have hratio : mongeAmpereRatio hσ hτ0 x = 1 := by
        have h : ∀ (τ : SmoothTwoForm 𝓘(ℝ, E) M) (hτ : τ.IsKahlerForm E),
            τ = σ → mongeAmpereRatio hσ hτ x = 1 := by
          rintro _ hτ rfl; rw [mongeAmpereRatio_self hσ]; rfl
        exact h _ hτ0 (SmoothTwoForm.perturbedForm_zero σ)
      rw [hratio, Real.log_one]
      change (0 : ℝ) = 0 + 0 * f x; ring
    have hS_closed : IsClosed S :=
      isClosed_mongeAmpere_continuity_set 𝒜 hσ f hα0 hα1 hC0 hC2a
    have hS_open_ex : ∀ t₀ ∈ S, ∃ δ > 0, Icc (0 : ℝ) 1 ∩ ball t₀ δ ⊆ S := by
      intro t₀ ht₀
      obtain ⟨-, φ₀, hτ₀, hMA₀⟩ := ht₀
      obtain ⟨δ, hδ, hsol⟩ := exists_open_nhds_mongeAmpere_solution 𝒜 hσ f hα0 hα1 hτ₀ hMA₀
      exact ⟨δ, hδ, fun t ⟨ht_icc, ht_ball⟩ ↦ ⟨ht_icc, hsol t ht_ball⟩⟩
    choose δ hδ_pos hδ_sub using fun t₀ : S ↦ hS_open_ex t₀.1 t₀.2
    let U : Set ℝ := ⋃ t₀ : S, ball t₀.1 (δ t₀)
    have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_ball
    have hS_sub_U : S ⊆ U := fun t ht ↦ mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (hδ_pos ⟨t, ht⟩)⟩
    have hIU_sub_S : Icc (0 : ℝ) 1 ∩ U ⊆ S := by
      rintro t ⟨ht_icc, ht_U⟩
      obtain ⟨t₀, ht₀⟩ := mem_iUnion.1 ht_U
      exact hδ_sub t₀ ⟨ht_icc, ht₀⟩
    -- Step 3: Connectedness of `[0, 1]` implies `1 ∈ S`.
    have h1_mem : (1 : ℝ) ∈ S := by
      by_contra h1_not
      have hsub : Icc (0 : ℝ) 1 ⊆ U ∪ Sᶜ := fun t _ ↦ (em (t ∈ S)).imp (fun h ↦ hS_sub_U h) id
      have hneU : (Icc (0 : ℝ) 1 ∩ U).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, hS_sub_U h0_mem⟩
      have hneC : (Icc (0 : ℝ) 1 ∩ Sᶜ).Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, h1_not⟩
      obtain ⟨t, ht_icc, ht_U, ht_notS⟩ :=
        (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected U Sᶜ
          hU_open hS_closed.isOpen_compl hsub hneU hneC
      exact ht_notS (hIU_sub_S ⟨ht_icc, ht_U⟩)
    -- Step 4: Verify `IsKahlerEinstein hτ (-1)` and global uniqueness.
    obtain ⟨-, φ, hτ, hMA⟩ := h1_mem
    have hlog_eq : logMongeAmpereRatio hσ hτ = φ + f := by
      ext x
      rw [logMongeAmpereRatio_apply, hMA x, one_mul]
      rfl
    have hKE : IsKahlerEinstein hτ (-1) := by
      rw [isKahlerEinstein_iff]
      have hric := ricciForm_sub_ricciForm hσ hτ
      rw [hlog_eq, map_add, ← hf] at hric
      have h1 : hτ.ricciForm = -(σ + realIDelDelBar E φ) := by
        have h2 := congrArg (· + hσ.ricciForm) hric
        dsimp only [η] at h2
        rw [sub_add_cancel] at h2
        rw [h2]; abel
      rw [h1, ← SmoothTwoForm.perturbedForm_def]
      exact (neg_one_smul ℝ _).symm
    exact ⟨⟨σ.perturbedForm φ, ⟨hτ, hKE⟩,
        fun τ ⟨hτ', hKE'⟩ ↦ kahlerEinstein_neg_one_unique hτ' hτ hKE' hKE⟩,
      φ, hτ, hKE⟩

end MainTheorem

end TauCeti.SmoothTwoForm.IsKahler
