/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.DiscreteTimeFlatness.Frobenius
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.RedundantInput
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.AlgorithmPushforward
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.AlgorithmDescent
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.DecomposedLift
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.StateFlatLift

import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Inductive Decomposition Proof of Discrete-Time Flatness

This module completes the sufficiency proof of the geometric rank criterion for discrete-time
forward-flatness (Kolar–Schöberl–Diwold 2021 *Automatica* Theorem 12; Kolar–Diwold–Schöberl 2023
*IEEE TAC* Theorem 1) by strong induction on the state dimension `n`.

At each inductive step (`n > 0`):
1. The equilibrium and full-rank termination `dimE (kbar - 1) = n + m` force `m₂ := dimD 0 > 0`,
   `dimΔ 1 = m₂`, `m₂ ≤ n`, `m₂ ≤ m`, and `2 ≤ kbar`.
2. Local Frobenius straightening (`Frobenius`) of `D₀` (fiberwise) and `Δ₁` (state) transforms
   `P` into a decomposed plant `P_dec` with `x₁⁺ = f₁(x₁, x₂, u₁)` and `x₂⁺ = f₂(x₁, x₂, u₁, u₂)`
   (`∂_{u₂} f₂` invertible, `∂_{u₁} f₁` injective, `ker(∂_{(x₂, u₁)} f₁)` of constant rank `μ`).
3. Constant-rank redundant-input elimination (`RedundantInput`) produces the reduced plant `P_hat`
   of strictly smaller state dimension `n₁ = n - m₂ < n`.
4. Quotient descent (`AlgorithmDescent`) transfers the Algorithm 1 sequence and kernel-rank
   conditions to `P_hat` with termination index `kbar - 1`.
5. The inductive hypothesis yields a `StateForwardFlat` representation of `P_hat`, which is lifted
   to `P_dec` (`DecomposedLift`) and pulled back to `P` (`StateFlatLift`).
-/

public section

open scoped ContDiff Manifold Topology

namespace PaperLib.Dynamics.DiscreteTime

open _root_.Dynamics.DiscreteTime

/-- Casts the rank parameter of `IsSmoothDistributionOn` along a numeric equality. -/
private lemma isSmoothDistributionOn_cast_dim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {D : E → Submodule ℝ E} {d₁ d₂ : ℕ}
    (h : IsSmoothDistributionOn U D d₁) (heq : d₁ = d₂) : IsSmoothDistributionOn U D d₂ :=
  heq ▸ h

/-- For `n > 0`, an Algorithm 1 sequence around an equilibrium with `dimE (kbar - 1) = n + m`
necessarily has `0 < dimD 0`, `dimD 0 ≤ n`, `dimD 0 ≤ m`, `dimΔ 1 = dimD 0`, and `2 ≤ kbar`. -/
private lemma exists_pos_dimD0_of_pos_n {n m : ℕ}
    (P : DiscretePlant n m) {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ}
    (heq : IsEquilibrium P x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (h0_U : (x₀, u₀) ∈ U) (hU_dom : U ⊆ P.domain)
    {seq : AlgorithmStep n m} (hseq : AlgorithmSequenceOn U V P.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (hflat : seq.dimE (kbar - 1) = n + m) (hn : 0 < n) :
    0 < seq.dimD 0 ∧ seq.dimD 0 ≤ n ∧ seq.dimD 0 ≤ m ∧ seq.dimΔ 1 = seq.dimD 0 ∧ 2 ≤ kbar := by
  obtain ⟨hU, hV, hUV, hdim0, hE0, hstep⟩ := (algorithmSequenceOn_iff _ _ _ _).mp hseq
  have hfx₀ : P.f x₀ u₀ = x₀ := ((isEquilibrium_iff P x₀ u₀).mp heq).2
  have hx₀_V : x₀ ∈ V := (hUV _ h0_U).2
  have hkbar2 : 2 ≤ kbar := by
    by_contra hlt
    have hk1 : kbar = 1 := by omega
    rw [hk1] at hflat; simp [hdim0] at hflat; omega
  have hstep0 := hstep 0
  obtain ⟨hD0_proj, hD0_le, _⟩ := (isLargestProjectableSubdistOn_iff _ _ _ _ _ _).mp hstep0.1
  obtain ⟨_, _, b0, _, hb0_span⟩ := (projectableDistributionOn_iff _ _ _ _ _).mp hD0_proj
  have hD0_fin : Module.finrank ℝ ↥(seq.D 0 (x₀, u₀)) = seq.dimD 0 := by
    obtain ⟨hli, hsp⟩ := hb0_span (x₀, u₀) h0_U
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hE0_ker : ∀ p ∈ U, seq.E 0 p = LinearMap.ker (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) :=
    fun p hp ↦ by
      rw [hE0 p hp]
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; rfl
      · rintro ⟨dx, du⟩ hdx
        change dx = 0 at hdx; subst hdx
        rw [Submodule.mem_span_range_iff_exists_fun]
        exact ⟨du, Prod.ext (by simp [Prod.fst_sum])
          (by ext k; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply])⟩
  have hD0_m : seq.dimD 0 ≤ m := by
    have hle := Submodule.finrank_mono (hD0_le (x₀, u₀) h0_U)
    rw [hD0_fin, hE0_ker (x₀, u₀) h0_U] at hle
    have hker_fin : Module.finrank ℝ
        ↥(LinearMap.ker (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))) = m := by
      have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
      rw [LinearMap.range_eq_top.mpr Prod.fst_surjective, finrank_top, Module.finrank_prod,
        Module.finrank_fin_fun, Module.finrank_fin_fun] at h
      omega
    omega
  have hdimΔ1 : seq.dimΔ 1 = seq.dimD 0 := by
    have hΔ1_fin : Module.finrank ℝ ↥(seq.Δ 1 x₀) = seq.dimΔ 1 := by
      obtain ⟨_, w, _, hw⟩ := (isSmoothDistributionOn_iff _ _ _).mp hstep0.2.1
      obtain ⟨hli, hsp⟩ := hw x₀ hx₀_V
      rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
    have hpush := hstep0.2.2.1 (x₀, u₀) h0_U
    rw [hfx₀] at hpush
    have hdf_inj : Function.Injective
        ((fderiv ℝ P.f.uncurry (x₀, u₀)).toLinearMap.domRestrict (seq.D 0 (x₀, u₀))) := by
      have hd := (P.contDiffOn_f.contDiffAt
        (P.isOpen_domain.mem_nhds (hU_dom h0_U))).differentiableAt (by simp)
      have hfu_d : DifferentiableAt ℝ (fun u' ↦ P.f x₀ u') u₀ := by
        change DifferentiableAt ℝ (P.f.uncurry ∘ fun u' ↦ (x₀, u')) u₀
        exact hd.comp u₀ ((differentiableAt_const x₀).prodMk differentiableAt_id)
      have hinjU := (rank_jacU_eq_m_iff_injective hfu_d).mp (P.rank_jacU x₀ u₀ (hU_dom h0_U))
      have hfd_u : HasFDerivAt (fun u' ↦ P.f x₀ u')
          ((fderiv ℝ P.f.uncurry (x₀, u₀)).comp
            ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod
              (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) u₀ := by
        change HasFDerivAt (P.f.uncurry ∘ fun u' ↦ (x₀, u')) _ u₀
        exact hd.hasFDerivAt.comp u₀
          ((hasFDerivAt_const (𝕜 := ℝ) x₀ u₀).prodMk (hasFDerivAt_id u₀))
      intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq_v
      have hv1_0 : v₁.1 = 0 := by
        have hm := hD0_le (x₀, u₀) h0_U hv₁; rw [hE0_ker (x₀, u₀) h0_U] at hm; exact hm
      have hv2_0 : v₂.1 = 0 := by
        have hm := hD0_le (x₀, u₀) h0_U hv₂; rw [hE0_ker (x₀, u₀) h0_U] at hm; exact hm
      have hv1_eq : ((0 : Fin n → ℝ), v₁.2) = v₁ := Prod.ext hv1_0.symm rfl
      have hv2_eq : ((0 : Fin n → ℝ), v₂.2) = v₂ := Prod.ext hv2_0.symm rfl
      have hsub : fderiv ℝ (fun u' ↦ P.f x₀ u') u₀ v₁.2 =
          fderiv ℝ (fun u' ↦ P.f x₀ u') u₀ v₂.2 := by
        rw [hfd_u.fderiv]
        change fderiv ℝ P.f.uncurry (x₀, u₀) (0, v₁.2) = fderiv ℝ P.f.uncurry (x₀, u₀) (0, v₂.2)
        rw [hv1_eq, hv2_eq]; exact heq_v
      exact Subtype.ext (Prod.ext (hv1_0.trans hv2_0.symm) (hinjU hsub))
    have hrg : LinearMap.range
        ((fderiv ℝ P.f.uncurry (x₀, u₀)).toLinearMap.domRestrict (seq.D 0 (x₀, u₀))) =
        seq.Δ 1 x₀ := by
      rw [hpush]; ext y; simp
    rw [← hΔ1_fin, ← hrg, ← (LinearEquiv.ofInjective _ hdf_inj).finrank_eq, hD0_fin]
  have hD0_n : seq.dimD 0 ≤ n := by
    have hle := Submodule.finrank_le (seq.Δ 1 x₀)
    obtain ⟨_, w, _, hw⟩ := (isSmoothDistributionOn_iff _ _ _).mp hstep0.2.1
    obtain ⟨hli, hsp⟩ := hw x₀ hx₀_V
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun] at hle
    simp only [zero_add] at hle; omega
  have hD0_pos : 0 < seq.dimD 0 := by
    by_contra h0
    have hD0_zero : seq.dimD 0 = 0 := by omega
    have hstall : ∀ k : ℕ, seq.dimE k = m ∧ (∀ p ∈ U, seq.E k p = seq.E 0 p) ∧
        seq.dimΔ (k + 1) = 0 ∧ (∀ x ∈ V, seq.Δ (k + 1) x = ⊥) := by
      intro k
      induction k with
      | zero =>
        have hΔ1_bot : ∀ x ∈ V, seq.Δ 1 x = ⊥ := fun x hx ↦ by
          obtain ⟨_, w, _, hw⟩ := (isSmoothDistributionOn_iff _ _ _).mp hstep0.2.1
          obtain ⟨hli, hsp⟩ := hw x hx
          exact Submodule.finrank_eq_zero.mp (by
            rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
            simp only [zero_add]; omega)
        exact ⟨hdim0, fun _ _ ↦ rfl, by simp only [zero_add]; omega, hΔ1_bot⟩
      | succ k ih =>
        obtain ⟨_, _, hdimΔk, hΔk_bot⟩ := ih
        have hsk := hstep k
        have hsk1 := hstep (k + 1)
        have hdimEk1 : seq.dimE (k + 1) = m := by rw [hsk.2.2.2.1, hdimΔk, zero_add]
        have hEk1 : ∀ p ∈ U, seq.E (k + 1) p = seq.E 0 p := fun p hp ↦ by
          rw [hsk.2.2.2.2 p hp, hΔk_bot p.1 (hUV p hp).2, hE0_ker p hp]
          rfl
        obtain ⟨hDk1_proj, hDk1_le, _⟩ := (isLargestProjectableSubdistOn_iff _ _ _ _ _ _).mp hsk1.1
        have hDk1_le_D0 : ∀ p ∈ U, seq.D (k + 1) p ≤ seq.D 0 p := by
          obtain ⟨_, _, hD0_max⟩ := (isLargestProjectableSubdistOn_iff _ _ _ _ _ _).mp hstep0.1
          exact hD0_max U V (seq.D (k + 1)) (seq.dimD (k + 1)) Set.Subset.rfl hU Set.Subset.rfl hV
            hDk1_proj (fun p hp ↦ by rw [← hEk1 p hp]; exact hDk1_le p hp)
        have hD0_bot : seq.D 0 (x₀, u₀) = ⊥ :=
          Submodule.finrank_eq_zero.mp (by rw [hD0_fin, hD0_zero])
        have hΔk2_0 : seq.Δ (k + 2) x₀ = ⊥ := by
          have hp := hsk1.2.2.1 (x₀, u₀) h0_U
          rw [hfx₀] at hp
          have hDk1_0 : seq.D (k + 1) (x₀, u₀) = ⊥ :=
            le_antisymm ((hDk1_le_D0 (x₀, u₀) h0_U).trans hD0_bot.le) bot_le
          rw [hp, hDk1_0, Submodule.map_bot]
        have hdimΔk2 : seq.dimΔ (k + 2) = 0 := by
          obtain ⟨_, w, _, hw⟩ := (isSmoothDistributionOn_iff _ _ _).mp hsk1.2.1
          obtain ⟨hli, hsp⟩ := hw x₀ hx₀_V
          have h := finrank_span_eq_card hli
          rw [← hsp, hΔk2_0, finrank_bot, Fintype.card_fin] at h
          exact h.symm
        have hΔk2_bot : ∀ x ∈ V, seq.Δ (k + 2) x = ⊥ := fun x hx ↦ by
          obtain ⟨_, w, _, hw⟩ := (isSmoothDistributionOn_iff _ _ _).mp hsk1.2.1
          obtain ⟨hli, hsp⟩ := hw x hx
          exact Submodule.finrank_eq_zero.mp (by
            rw [hsp, finrank_span_eq_card hli, Fintype.card_fin, hdimΔk2])
        exact ⟨hdimEk1, hEk1, hdimΔk2, hΔk2_bot⟩
    have hcontra := (hstall (kbar - 1)).1
    omega
  exact ⟨hD0_pos, hD0_n, hD0_m, hdimΔ1, hkbar2⟩

/-- Upgrades constant rank of `ker(df) ⊓ seq.E k` from `k < kbar` to all `k : ℕ` when
`seq.dimE (kbar - 1) = n + m`. -/
private lemma hker_all_of_hflat {n m : ℕ}
    (P : DiscretePlant n m) {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ}
    (heq : IsEquilibrium P x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (h0_U : (x₀, u₀) ∈ U) (hU_dom : U ⊆ P.domain)
    {seq : AlgorithmStep n m} (hseq : AlgorithmSequenceOn U V P.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (hflat : seq.dimE (kbar - 1) = n + m)
    (hker : ∀ k < kbar, ∃ d : ℕ, ∀ p ∈ U, Module.finrank ℝ
      ↥(LinearMap.ker (fderiv ℝ P.f.uncurry p).toLinearMap ⊓ seq.E k p) = d) :
    ∀ k : ℕ, ∃ d : ℕ, ∀ p ∈ U, Module.finrank ℝ
      ↥(LinearMap.ker (fderiv ℝ P.f.uncurry p).toLinearMap ⊓ seq.E k p) = d := by
  obtain ⟨hU, hV, hUV, _, _, hstep⟩ := (algorithmSequenceOn_iff _ _ _ _).mp hseq
  obtain ⟨U_top, V_top, hU_top, hV_top, hp0_top, _, hUV_top, hproj_top⟩ :=
    projectableDistributionOn_top_of_discretePlant P heq
  have hfx₀ : P.f x₀ u₀ = x₀ := ((isEquilibrium_iff P x₀ u₀).mp heq).2
  have hE_top : ∀ k, kbar - 1 ≤ k → ∀ p ∈ U, seq.E k p = ⊤ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro p hp
      obtain ⟨_, v, _, hv⟩ := (isSmoothDistributionOn_iff _ _ _).mp
        (hseq.isSmoothDistributionOn_E (kbar - 1))
      obtain ⟨hli, hsp⟩ := hv p hp
      exact Submodule.eq_top_of_finrank_eq (by
        rw [hsp, finrank_span_eq_card hli, Fintype.card_fin, hflat,
          Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun])
    | succ k _ ih =>
      have hsk := hstep k
      obtain ⟨_, _, hDk_max⟩ := (isLargestProjectableSubdistOn_iff _ _ _ _ _ _).mp hsk.1
      have hDk_top : seq.D k (x₀, u₀) = ⊤ := by
        have hle := hDk_max (U ∩ U_top) (V ∩ V_top) (fun _ ↦ ⊤) (n + m)
          Set.inter_subset_left (hU.inter hU_top) Set.inter_subset_left (hV.inter hV_top)
          (projectableDistributionOn_mono hproj_top (hU.inter hU_top) (hV.inter hV_top)
            Set.inter_subset_right Set.inter_subset_right
            (fun p hp ↦ ⟨(hUV p hp.1).1, (hUV_top p hp.2).1⟩))
          (fun p hp ↦ by rw [ih p hp.1]) (x₀, u₀) ⟨h0_U, hp0_top⟩
        exact top_le_iff.mp hle
      have hΔ_top0 : seq.Δ (k + 1) x₀ = ⊤ := by
        have hp := hsk.2.2.1 (x₀, u₀) h0_U
        rw [hfx₀, hDk_top, Submodule.map_top] at hp
        rw [hp]
        exact LinearMap.range_eq_top.mpr (surjective_fderiv_of_discretePlant P (hU_dom h0_U))
      have hdimΔ : seq.dimΔ (k + 1) = n := by
        obtain ⟨_, w, _, hw⟩ := (isSmoothDistributionOn_iff _ _ _).mp hsk.2.1
        obtain ⟨hli, hsp⟩ := hw x₀ (hUV _ h0_U).2
        have h := finrank_span_eq_card hli
        rw [← hsp, hΔ_top0, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h
        exact h.symm
      intro p hp
      rw [hsk.2.2.2.2 p hp]
      obtain ⟨_, w, _, hw⟩ := (isSmoothDistributionOn_iff _ _ _).mp hsk.2.1
      obtain ⟨hli, hsp⟩ := hw p.1 (hUV p hp).2
      have hΔp : seq.Δ (k + 1) p.1 = ⊤ := Submodule.eq_top_of_finrank_eq (by
        rw [hsp, finrank_span_eq_card hli, Fintype.card_fin, hdimΔ, Module.finrank_fin_fun])
      rw [hΔp, Submodule.comap_top]
  intro k
  by_cases hk : k < kbar
  · exact hker k hk
  · refine ⟨m, fun p hp ↦ ?_⟩
    rw [hE_top k (by omega) p hp, inf_top_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ P.f.uncurry p).toLinearMap
    rw [LinearMap.range_eq_top.mpr (surjective_fderiv_of_discretePlant P (hU_dom hp)),
      finrank_top, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega

/-- Shrinks `V` around `x₀` using submersivity of `P.f` so `P.f(U) ⊇ V'` and `seq.Δ 1` is
involutive on `V'`. -/
private lemma exists_open_isInvolutive_Δ1 {n m : ℕ}
    (P : DiscretePlant n m) {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ}
    (heq : IsEquilibrium P x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (h0_U : (x₀, u₀) ∈ U) (hU_dom : U ⊆ P.domain)
    {seq : AlgorithmStep n m} (hseq : AlgorithmSequenceOn U V P.f seq) :
    ∃ V' : Set (Fin n → ℝ), IsOpen V' ∧ x₀ ∈ V' ∧ V' ⊆ V ∧
      TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, Fin n → ℝ) (seq.Δ 1) V' := by
  obtain ⟨hU, hV, hUV, _, hE0, hstep⟩ := (algorithmSequenceOn_iff _ _ _ _).mp hseq
  have hfx₀ : P.f x₀ u₀ = x₀ := ((isEquilibrium_iff P x₀ u₀).mp heq).2
  have hcd0 := P.contDiffOn_f.contDiffAt (P.isOpen_domain.mem_nhds (hU_dom h0_U))
  have hstrict : HasStrictFDerivAt P.f.uncurry (fderiv ℝ P.f.uncurry (x₀, u₀)) (x₀, u₀) :=
    hcd0.hasStrictFDerivAt (hcd0.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hmap := hstrict.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (surjective_fderiv_of_discretePlant P (hU_dom h0_U)))
  have himg_nhds : P.f.uncurry '' U ∈ 𝓝 x₀ := by
    have h1 : P.f.uncurry '' U ∈ Filter.map P.f.uncurry (𝓝 (x₀, u₀)) :=
      Filter.image_mem_map (hU.mem_nhds h0_U)
    rwa [hmap, Function.uncurry_apply_pair, hfx₀] at h1
  obtain ⟨V_img, hV_img_sub, hV_img_open, hx₀_img⟩ := mem_nhds_iff.mp himg_nhds
  let V' := V ∩ V_img
  have hV'_open : IsOpen V' := hV.inter hV_img_open
  have hx₀_V' : x₀ ∈ V' := ⟨(hUV _ h0_U).2, hx₀_img⟩
  have hinjU : ∀ p ∈ U, Function.Injective (fderiv ℝ (fun u' ↦ P.f p.1 u') p.2) := fun p hp ↦ by
    have hd := (P.contDiffOn_f.contDiffAt (P.isOpen_domain.mem_nhds (hU_dom hp))).differentiableAt
      (by simp)
    have hdu : DifferentiableAt ℝ (fun u' ↦ P.f p.1 u') p.2 := by
      change DifferentiableAt ℝ (P.f.uncurry ∘ fun u' ↦ (p.1, u')) p.2
      exact hd.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
    exact (rank_jacU_eq_m_iff_injective hdu).mp (P.rank_jacU p.1 p.2 (hU_dom hp))
  have hstep0 := hstep 0
  obtain ⟨hD0_proj, hD0_le, _⟩ := (isLargestProjectableSubdistOn_iff _ _ _ _ _ _).mp hstep0.1
  obtain ⟨_, _, b, hb_proj, hb_span⟩ := (projectableDistributionOn_iff _ _ _ _ _).mp hD0_proj
  have hinvD0 := AlgorithmSequenceOn.isInvolutive_D0 (P.contDiffOn_f.mono hU_dom) hseq
  choose w hw_cd hw_eq using fun i ↦ ((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj i)).2
  have hdf_inj_E0 : ∀ p ∈ U, ∀ v ∈ seq.E 0 p, fderiv ℝ P.f.uncurry p v = 0 → v = 0 := by
    intro p hp v hv hfv
    rw [hE0 p hp, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    have hv_eq : (∑ j : Fin m, c j • ((0 : Fin n → ℝ), Pi.single j (1 : ℝ))) = (0, c) :=
      Prod.ext (by simp [Prod.fst_sum])
        (by ext k; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply])
    rw [hv_eq] at hfv ⊢
    have hfd_u : HasFDerivAt (fun u' ↦ P.f p.1 u')
        ((fderiv ℝ P.f.uncurry p).comp
          ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod
            (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) p.2 := by
      change HasFDerivAt (P.f.uncurry ∘ fun u' ↦ (p.1, u')) _ p.2
      exact ((P.contDiffOn_f.contDiffAt (P.isOpen_domain.mem_nhds (hU_dom hp))).differentiableAt
        (by simp)).hasFDerivAt.comp p.2
        ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
    have hc0 : c = 0 := hinjU p hp (by simpa [hfd_u.fderiv, Prod.mk_zero_zero] using hfv)
    simp [hc0]
  have hVf' : ∀ z ∈ V', ∃ p ∈ U, P.f p.1 p.2 = z := fun z hz ↦ by
    obtain ⟨p, hp, hpz⟩ := hV_img_sub hz.2; exact ⟨p, hp, hpz⟩
  have hw_frame : TauCeti.IsDistributionFrameOn 𝓘(ℝ, Fin n → ℝ) ∞ (seq.Δ 1) w V' := by
    refine ⟨fun i ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mpr
        ((hw_cd i).mono Set.inter_subset_left),
      fun {z} hz ↦ ?_, fun {z} hz ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hVf' z hz
      change LinearIndependent ℝ (fun i ↦ w i (P.f p.1 p.2))
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : fderiv ℝ P.f.uncurry p (∑ i, c i • b i p) = 0 := by
        rw [map_sum]; simpa [map_smul, (hw_eq _ p hp).2] using hc
      have hmemE0 : ∑ i, c i • b i p ∈ seq.E 0 p :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (hD0_le p hp (by rw [(hb_span p hp).2]; exact Submodule.subset_span ⟨i, rfl⟩))
      exact Fintype.linearIndependent_iff.mp (hb_span p hp).1 c (hdf_inj_E0 p hp _ hmemE0 hsum)
    · obtain ⟨p, hp, rfl⟩ := hVf' z hz
      change Submodule.span ℝ (Set.range fun i ↦ w i (P.f p.1 p.2)) = seq.Δ 1 (P.f p.1 p.2)
      rw [hstep0.2.2.1 p hp, (hb_span p hp).2, Submodule.map_span, ← Set.range_comp]
      congr 1; ext y; simp [Function.comp_def, (hw_eq _ p hp).2]
  refine ⟨V', hV'_open, hx₀_V', Set.inter_subset_left,
    isInvolutiveDistributionOn_of_frame_lieBracket hV'_open hw_frame fun i j z hz ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := hVf' z hz
  have hbr_D0 : VectorField.lieBracket ℝ (b i) (b j) p ∈ seq.D 0 p := by
    have hmem : VectorField.mlieBracket 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ))
        (b i : (r : _) → TangentSpace 𝓘(ℝ, _) r) (b j : (r : _) → TangentSpace 𝓘(ℝ, _) r) p ∈
        seq.D 0 p :=
      hinvD0.mlieBracket_mem hU Set.Subset.rfl
        ((contMDiffOn_vectorSpace_iff_contDiffOn.mpr
          ((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj i)).1).mdifferentiableOn (by simp))
        ((contMDiffOn_vectorSpace_iff_contDiffOn.mpr
          ((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj j)).1).mdifferentiableOn (by simp))
        (fun q hq ↦ by
          have h : b i q ∈ seq.D 0 q := by
            rw [(hb_span q hq).2]; exact Submodule.subset_span ⟨i, rfl⟩
          exact h)
        (fun q hq ↦ by
          have h : b j q ∈ seq.D 0 q := by
            rw [(hb_span q hq).2]; exact Submodule.subset_span ⟨j, rfl⟩
          exact h)
        hp
    have heq : VectorField.mlieBracket 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ))
        (b i : (r : _) → TangentSpace 𝓘(ℝ, _) r) (b j : (r : _) → TangentSpace 𝓘(ℝ, _) r) p =
        VectorField.lieBracket ℝ (b i) (b j) p :=
      congrFun VectorField.mlieBracket_eq_lieBracket p
    rwa [heq] at hmem
  have hrel : fderiv ℝ P.f.uncurry p (VectorField.lieBracket ℝ (b i) (b j) p) =
      VectorField.lieBracket ℝ (w i) (w j) (P.f p.1 p.2) :=
    fderiv_lieBracket_eq_of_fRelated
      ((P.contDiffOn_f.mono hU_dom).contDiffAt (hU.mem_nhds hp))
      ((((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj i)).1.contDiffAt
        (hU.mem_nhds hp)).differentiableAt (by simp))
      ((((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj j)).1.contDiffAt
        (hU.mem_nhds hp)).differentiableAt (by simp))
      (((hw_cd i).contDiffAt (hV.mem_nhds (hw_eq i p hp).1)).differentiableAt (by simp))
      (((hw_cd j).contDiffAt (hV.mem_nhds (hw_eq j p hp).1)).differentiableAt (by simp))
      (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ (hw_eq i q hq).2)
      (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ (hw_eq j q hq).2)
  rw [← hrel, hstep0.2.2.1 p hp]
  exact Submodule.mem_map_of_mem hbr_D0

/-- Constructs local `C^∞` straightening diffeomorphisms `Φ_x` (for `Δ₁`) and fiberwise `Φ_xu`
(for `D₀`) around `(x₀, u₀)`. -/
private lemma build_straightening_diffeos {n₁ m₂ m₁ : ℕ}
    (P : DiscretePlant (n₁ + m₂) (m₁ + m₂))
    {x₀ : Fin (n₁ + m₂) → ℝ} {u₀ : Fin (m₁ + m₂) → ℝ}
    (heq : IsEquilibrium P x₀ u₀)
    {U : Set ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))} {V : Set (Fin (n₁ + m₂) → ℝ)}
    (h0_U : (x₀, u₀) ∈ U) (hU_dom : U ⊆ P.domain)
    {seq : AlgorithmStep (n₁ + m₂) (m₁ + m₂)} (hseq : AlgorithmSequenceOn U V P.f seq)
    (hdimD0 : seq.dimD 0 = m₂) (hdimΔ1 : seq.dimΔ 1 = m₂) :
    ∃ (Φ_x : OpenPartialHomeomorph (Fin (n₁ + m₂) → ℝ) (Fin (n₁ + m₂) → ℝ))
      (Φ_xu : OpenPartialHomeomorph ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))
        ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))),
      x₀ ∈ Φ_x.source ∧ (x₀, u₀) ∈ Φ_xu.source ∧ Φ_xu.source ⊆ U ∧
      ContDiffOn ℝ ∞ Φ_x Φ_x.source ∧ ContDiffOn ℝ ∞ Φ_x.symm Φ_x.target ∧
      ContDiffOn ℝ ∞ Φ_xu Φ_xu.source ∧ ContDiffOn ℝ ∞ Φ_xu.symm Φ_xu.target ∧
      (∀ p ∈ Φ_xu.source, (Φ_xu p).1 = Φ_x p.1) ∧
      (∀ p ∈ Φ_xu.source, p.1 ∈ Φ_x.source) ∧
      (∀ p ∈ Φ_xu.source, P.f p.1 p.2 ∈ Φ_x.source) ∧
      (∀ x ∈ Φ_x.source, (seq.Δ 1 x).map (fderiv ℝ Φ_x x).toLinearMap =
        LinearMap.ker (splitLeft (a := n₁) (b := m₂)).toLinearMap) ∧
      (∀ p ∈ Φ_xu.source, (seq.D 0 p).map (fderiv ℝ Φ_xu p).toLinearMap =
        Submodule.span ℝ (Set.range fun j : Fin m₂ ↦
          ((0 : Fin (n₁ + m₂) → ℝ), Fin.append (0 : Fin m₁ → ℝ) (Pi.single j (1 : ℝ))))) := by
  obtain ⟨hU, _, _, _, hE0, hstep⟩ := (algorithmSequenceOn_iff _ _ _ _).mp hseq
  have hfx₀ : P.f x₀ u₀ = x₀ := ((isEquilibrium_iff P x₀ u₀).mp heq).2
  obtain ⟨V_inv, hV_inv_open, hx₀_Vinv, hV_inv_sub, hinv_Δ1⟩ :=
    exists_open_isInvolutive_Δ1 P heq h0_U hU_dom hseq
  have hΔ1_sm : IsSmoothDistributionOn V_inv (seq.Δ 1) m₂ :=
    isSmoothDistributionOn_cast_dim
      (isSmoothDistributionOn_mono (hstep 0).2.1 hV_inv_open hV_inv_sub) hdimΔ1
  obtain ⟨Φ_x_raw, hx₀_raw, _, hΦx_raw_cd, hΦx_raw_cds, hΦx_raw_map⟩ :=
    exists_local_diffeo_straighten_state hΔ1_sm hinv_Δ1 hx₀_Vinv (by omega)
  let e_n1 : (Fin (n₁ + m₂ - m₂) → ℝ) ≃L[ℝ] (Fin n₁ → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ
      (finCongr (Nat.add_sub_cancel n₁ m₂)).symm).toContinuousLinearEquiv
  let L_x : ((Fin (n₁ + m₂ - m₂) → ℝ) × (Fin m₂ → ℝ)) ≃L[ℝ] (Fin (n₁ + m₂) → ℝ) :=
    (e_n1.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans (splitEquiv n₁ m₂).symm
  let Φ_x : OpenPartialHomeomorph (Fin (n₁ + m₂) → ℝ) (Fin (n₁ + m₂) → ℝ) :=
    Φ_x_raw.trans L_x.toHomeomorph.toOpenPartialHomeomorph
  have hx₀_Φx : x₀ ∈ Φ_x.source := ⟨hx₀_raw, trivial⟩
  have hΦx_cd : ContDiffOn ℝ ∞ Φ_x Φ_x.source :=
    L_x.contDiff.comp_contDiffOn (hΦx_raw_cd.mono fun _ hx ↦ hx.1)
  have hΦx_cds : ContDiffOn ℝ ∞ Φ_x.symm Φ_x.target := fun q hq ↦
    ((hΦx_raw_cds.contDiffAt (Φ_x_raw.open_target.mem_nhds hq.2)).comp q
      L_x.symm.contDiff.contDiffAt).contDiffWithinAt
  have hΦx_map : ∀ x ∈ Φ_x.source,
      (seq.Δ 1 x).map (fderiv ℝ Φ_x x).toLinearMap =
        LinearMap.ker (splitLeft (a := n₁) (b := m₂)).toLinearMap := fun x hx ↦ by
    have hd := (hΦx_raw_cd.contDiffAt
      (Φ_x_raw.open_source.mem_nhds hx.1)).differentiableAt (by simp)
    have hfd : fderiv ℝ Φ_x x = (L_x : _ →L[ℝ] _).comp (fderiv ℝ Φ_x_raw x) :=
      (L_x.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    rw [hfd]
    change (seq.Δ 1 x).map (L_x.toLinearMap.comp (fderiv ℝ Φ_x_raw x).toLinearMap) = _
    rw [Submodule.map_comp, hΦx_raw_map x hx.1]
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      LinearMap.fst_apply]
    constructor
    · rintro ⟨⟨a, b⟩, ha, rfl⟩
      have ha' : a = 0 := ha
      simp [L_x, splitEquiv, splitLeft_append, ha']
    · intro hv
      refine ⟨(0, splitRight v), rfl, ?_⟩
      change Fin.append (e_n1 0) (splitRight v) = v
      rw [map_zero, ← hv]; exact append_split v
  have hD0_sm : IsSmoothDistributionOn U (seq.D 0) m₂ := by
    obtain ⟨hD0_proj, _, _⟩ := (isLargestProjectableSubdistOn_iff _ _ _ _ _ _).mp (hstep 0).1
    obtain ⟨_, _, b, hb_proj, hb_span⟩ := (projectableDistributionOn_iff _ _ _ _ _).mp hD0_proj
    have hsm : IsSmoothDistributionOn U (seq.D 0) (seq.dimD 0) := by
      rw [isSmoothDistributionOn_iff]
      exact ⟨hU, b, fun i ↦ ((projectableVectorFieldOn_iff _ _ _ _).mp (hb_proj i)).1, hb_span⟩
    exact isSmoothDistributionOn_cast_dim hsm hdimD0
  have hD0_vert : ∀ p ∈ U, seq.D 0 p ≤
      LinearMap.ker (LinearMap.fst ℝ (Fin (n₁ + m₂) → ℝ) (Fin (m₁ + m₂) → ℝ)) := fun p hp v hv ↦ by
    obtain ⟨_, hD0_le, _⟩ := (isLargestProjectableSubdistOn_iff _ _ _ _ _ _).mp (hstep 0).1
    have hm := hD0_le p hp hv
    rw [hE0 p hp, Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨c, hc⟩ := hm
    change v.1 = 0; rw [← hc]; simp [Prod.fst_sum]
  obtain ⟨Φ_u_raw, hxu₀_raw, hΦu_raw_sub, hΦu_raw_cd, hΦu_raw_cds, hΦu_fst, _, hΦu_raw_map⟩ :=
    exists_local_fiber_diffeo_straighten_input hD0_sm
      (AlgorithmSequenceOn.isInvolutive_D0 (P.contDiffOn_f.mono hU_dom) hseq)
      hD0_vert h0_U (by omega)
  let e_m1 : (Fin (m₁ + m₂ - m₂) → ℝ) ≃L[ℝ] (Fin m₁ → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ
      (finCongr (Nat.add_sub_cancel m₁ m₂)).symm).toContinuousLinearEquiv
  let L_u : ((Fin (m₁ + m₂ - m₂) → ℝ) × (Fin m₂ → ℝ)) ≃L[ℝ] (Fin (m₁ + m₂) → ℝ) :=
    (e_m1.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans (splitEquiv m₁ m₂).symm
  let Φ_xu_full : OpenPartialHomeomorph
      ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))
      ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ)) :=
    Φ_u_raw.trans (Φ_x.prod L_u.toHomeomorph.toOpenPartialHomeomorph)
  have hxu₀_full : (x₀, u₀) ∈ Φ_xu_full.source := by
    refine ⟨hxu₀_raw, ?_⟩
    change (Φ_u_raw (x₀, u₀)).1 ∈ Φ_x.source ∧ True
    rw [hΦu_fst (x₀, u₀) hxu₀_raw]; exact ⟨hx₀_Φx, trivial⟩
  let W_src : Set ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ)) :=
    Φ_xu_full.source ∩ (P.domain ∩ P.f.uncurry ⁻¹' Φ_x.source)
  have hW_open : IsOpen W_src :=
    Φ_xu_full.open_source.inter
      (P.contDiffOn_f.continuousOn.isOpen_inter_preimage P.isOpen_domain Φ_x.open_source)
  have hxu₀_W : (x₀, u₀) ∈ W_src :=
    ⟨hxu₀_full, hU_dom h0_U,
      by simp only [Set.mem_preimage, Function.uncurry_apply_pair, hfx₀]; exact hx₀_Φx⟩
  let Φ_xu := Φ_xu_full.restrOpen W_src hW_open
  refine ⟨Φ_x, Φ_xu, hx₀_Φx, ⟨hxu₀_full, hxu₀_W⟩, fun _ hp ↦ hΦu_raw_sub hp.1.1,
    hΦx_cd, hΦx_cds, ?_, ?_,
    fun p hp ↦ by change Φ_x (Φ_u_raw p).1 = Φ_x p.1; rw [hΦu_fst p hp.1.1],
    fun p hp ↦ by have h : (Φ_u_raw p).1 ∈ Φ_x.source := hp.1.2.1; rwa [hΦu_fst p hp.1.1] at h,
    fun _ hp ↦ hp.2.2.2, hΦx_map, fun p hp ↦ ?_⟩
  · intro p hp
    have h1 := hΦu_raw_cd.contDiffAt (Φ_u_raw.open_source.mem_nhds hp.1.1)
    have h2 : ContDiffAt ℝ ∞ (fun q : (Fin (n₁ + m₂) → ℝ) × _ ↦ (Φ_x q.1, L_u q.2))
        (Φ_u_raw p) :=
      ((hΦx_cd.contDiffAt (Φ_x.open_source.mem_nhds hp.1.2.1)).comp _ contDiffAt_fst).prodMk
        (L_u.contDiff.contDiffAt.comp _ contDiffAt_snd)
    exact (h2.comp p h1).contDiffWithinAt
  · intro q hq
    have hqt : q ∈ Φ_xu_full.target := hq.1
    have h1 : ContDiffAt ℝ ∞ (fun r : (Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ) ↦
        (Φ_x.symm r.1, L_u.symm r.2)) q :=
      ((hΦx_cds.contDiffAt (Φ_x.open_target.mem_nhds hqt.1.1)).comp q contDiffAt_fst).prodMk
        (L_u.symm.contDiff.contDiffAt.comp q contDiffAt_snd)
    have h2 := hΦu_raw_cds.contDiffAt (Φ_u_raw.open_target.mem_nhds hqt.2)
    exact (h2.comp q h1).contDiffWithinAt
  · have hfd_xu : fderiv ℝ Φ_xu p =
        ((fderiv ℝ Φ_x (Φ_u_raw p).1).prodMap (L_u : _ →L[ℝ] _)).comp (fderiv ℝ Φ_u_raw p) := by
      have h1 := (hΦu_raw_cd.contDiffAt (Φ_u_raw.open_source.mem_nhds hp.1.1)).differentiableAt
        (by simp)
      have h2 := (hΦx_cd.contDiffAt (Φ_x.open_source.mem_nhds hp.1.2.1)).differentiableAt (by simp)
      have h3 : HasFDerivAt (fun r : (Fin (n₁ + m₂) → ℝ) × _ ↦ (Φ_x r.1, L_u r.2))
          ((fderiv ℝ Φ_x (Φ_u_raw p).1).prodMap (L_u : _ →L[ℝ] _)) (Φ_u_raw p) :=
        h2.hasFDerivAt.prodMap (Φ_u_raw p) L_u.hasFDerivAt
      have heq_fn : (↑Φ_xu : (Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ) → _) =
          (fun r : (Fin (n₁ + m₂) → ℝ) × _ ↦ (Φ_x r.1, L_u r.2)) ∘ Φ_u_raw := funext fun _ ↦ rfl
      rw [heq_fn]
      exact (h3.comp p h1.hasFDerivAt).fderiv
    have hcomp_lm : (((fderiv ℝ Φ_x (Φ_u_raw p).1).prodMap L_u.toContinuousLinearMap).comp
        (fderiv ℝ Φ_u_raw p)).toLinearMap =
        ((fderiv ℝ Φ_x (Φ_u_raw p).1).prodMap L_u.toContinuousLinearMap).toLinearMap.comp
          (fderiv ℝ Φ_u_raw p).toLinearMap := LinearMap.ext fun _ ↦ rfl
    rw [hfd_xu, hcomp_lm, Submodule.map_comp, hΦu_raw_map p hp.1.1,
      Submodule.map_span, ← Set.range_comp]
    congr 1; ext v; simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j, Prod.ext (by simp) ?_⟩
      change _ = Fin.append (e_m1 0) (Pi.single j 1); simp
    · rintro ⟨j, rfl⟩
      refine ⟨j, Prod.ext (by simp) ?_⟩
      change Fin.append (e_m1 0) (Pi.single j 1) = _; simp

/-- Pushes `P` and `seq` forward along the straightening diffeomorphisms `(Φ_x, Φ_xu)` to obtain
`P_dec`, `U_dec`, `V_dec`, `seq_dec` with flattened `Δ₁` and `D₀`. -/
private lemma build_decomposed_plant {n₁ m₂ m₁ : ℕ}
    (P : DiscretePlant (n₁ + m₂) (m₁ + m₂))
    {x₀ : Fin (n₁ + m₂) → ℝ} {u₀ : Fin (m₁ + m₂) → ℝ}
    (heq : IsEquilibrium P x₀ u₀)
    {U : Set ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))} {V : Set (Fin (n₁ + m₂) → ℝ)}
    (h0_U : (x₀, u₀) ∈ U) (hU_dom : U ⊆ P.domain)
    {seq : AlgorithmStep (n₁ + m₂) (m₁ + m₂)} (hseq : AlgorithmSequenceOn U V P.f seq)
    (hker_all : ∀ k : ℕ, ∃ d : ℕ, ∀ p ∈ U, Module.finrank ℝ
      ↥(LinearMap.ker (fderiv ℝ P.f.uncurry p).toLinearMap ⊓ seq.E k p) = d)
    (hdimD0 : seq.dimD 0 = m₂) (hdimΔ1 : seq.dimΔ 1 = m₂) :
    ∃ (Φ_x : OpenPartialHomeomorph (Fin (n₁ + m₂) → ℝ) (Fin (n₁ + m₂) → ℝ))
      (Φ_xu : OpenPartialHomeomorph ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))
        ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ)))
      (P_dec : DiscretePlant (n₁ + m₂) (m₁ + m₂))
      (U_dec : Set ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ)))
      (V_dec : Set (Fin (n₁ + m₂) → ℝ))
      (seq_dec : AlgorithmStep (n₁ + m₂) (m₁ + m₂)),
      x₀ ∈ Φ_x.source ∧ (x₀, u₀) ∈ Φ_xu.source ∧
      ContDiffOn ℝ ∞ Φ_x Φ_x.source ∧ ContDiffOn ℝ ∞ Φ_x.symm Φ_x.target ∧
      ContDiffOn ℝ ∞ Φ_xu.symm Φ_xu.target ∧
      Φ_xu.source ⊆ P.domain ∧ Φ_xu.target = P_dec.domain ∧
      (∀ p ∈ Φ_xu.source, (Φ_xu p).1 = Φ_x p.1) ∧
      (∀ p ∈ Φ_xu.source, Φ_x (P.f p.1 p.2) = P_dec.f (Φ_xu p).1 (Φ_xu p).2) ∧
      IsEquilibrium P_dec (Φ_x x₀) (Φ_xu (x₀, u₀)).2 ∧
      IsOpen U_dec ∧ (Φ_x x₀, (Φ_xu (x₀, u₀)).2) ∈ U_dec ∧ U_dec ⊆ P_dec.domain ∧
      AlgorithmSequenceOn U_dec V_dec P_dec.f seq_dec ∧
      (∀ k, seq_dec.dimE k = seq.dimE k) ∧
      (∀ k : ℕ, ∃ d : ℕ, ∀ q ∈ U_dec, Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ P_dec.f.uncurry q).toLinearMap ⊓ seq_dec.E k q) = d) ∧
      (∀ x ∈ V_dec, seq_dec.Δ 1 x = LinearMap.ker (splitLeft (a := n₁) (b := m₂)).toLinearMap) ∧
      (∀ q ∈ U_dec, seq_dec.D 0 q = Submodule.span ℝ (Set.range fun j : Fin m₂ ↦
        ((0 : Fin (n₁ + m₂) → ℝ), Fin.append (0 : Fin m₁ → ℝ) (Pi.single j (1 : ℝ))))) := by
  obtain ⟨_, hV, hUV, _, _, _⟩ := (algorithmSequenceOn_iff _ _ _ _).mp hseq
  have hfx₀ : P.f x₀ u₀ = x₀ := ((isEquilibrium_iff P x₀ u₀).mp heq).2
  obtain ⟨Φ_x, Φ_xu, hx₀_Φx, hxu₀_Φxu, hΦxu_sub_U, hΦx_cd, hΦx_cds, hΦxu_cd, hΦxu_cds,
    hΦxu_fiber, hΦxu_x_src, hΦxu_f_src, hΦx_map, hΦxu_map⟩ :=
    build_straightening_diffeos P heq h0_U hU_dom hseq hdimD0 hdimΔ1
  have hΦxu_sub_dom : Φ_xu.source ⊆ P.domain := hΦxu_sub_U.trans hU_dom
  obtain ⟨P_dec, hPdec_dom, hΦ_conj⟩ := exists_pushedPlant P Φ_x Φ_xu hΦx_cd hΦx_cds
    hΦxu_cd hΦxu_cds hΦxu_sub_dom hΦxu_fiber hΦxu_x_src hΦxu_f_src
  let x₀' := Φ_x x₀
  let u₀' := (Φ_xu (x₀, u₀)).2
  have hΦxu_0 : Φ_xu (x₀, u₀) = (x₀', u₀') := Prod.ext (hΦxu_fiber (x₀, u₀) hxu₀_Φxu) rfl
  have heq_dec : IsEquilibrium P_dec x₀' u₀' := by
    rw [isEquilibrium_iff]
    refine ⟨hPdec_dom ▸ (hΦxu_0 ▸ Φ_xu.map_source hxu₀_Φxu), ?_⟩
    have h := hΦ_conj (x₀, u₀) hxu₀_Φxu
    rw [hfx₀, hΦxu_0] at h; exact h.symm
  let V_dec : Set (Fin (n₁ + m₂) → ℝ) := Φ_x.target ∩ Φ_x.symm ⁻¹' V
  have hV_dec_open : IsOpen V_dec :=
    Φ_x.continuousOn_invFun.isOpen_inter_preimage Φ_x.open_target hV
  let U_dec : Set ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ)) :=
    (Φ_xu.target ∩ P_dec.f.uncurry ⁻¹' V_dec) ∩ (V_dec ×ˢ Set.univ)
  have hU_dec_open : IsOpen U_dec :=
    ((P_dec.contDiffOn_f.mono (by rw [hPdec_dom])).continuousOn.isOpen_inter_preimage
      Φ_xu.open_target hV_dec_open).inter (hV_dec_open.prod isOpen_univ)
  have hx₀'_Vdec : x₀' ∈ V_dec :=
    ⟨Φ_x.map_source hx₀_Φx,
      by simp only [Set.mem_preimage, x₀', Φ_x.left_inv hx₀_Φx]; exact (hUV _ h0_U).2⟩
  have hq₀_Udec : (x₀', u₀') ∈ U_dec :=
    ⟨⟨hΦxu_0 ▸ Φ_xu.map_source hxu₀_Φxu, by
      simp only [Set.mem_preimage, Function.uncurry_apply_pair,
        ((isEquilibrium_iff P_dec x₀' u₀').mp heq_dec).2]; exact hx₀'_Vdec⟩,
      hx₀'_Vdec, trivial⟩
  obtain ⟨hseq_dec, hker_push⟩ := algorithmSequenceOn_pushforward_diffeo Φ_x Φ_xu
    hΦx_cd hΦx_cds hΦxu_cd hΦxu_cds hΦxu_fiber hΦ_conj hΦxu_f_src hΦxu_x_src hU_dom hseq
    hU_dec_open hV_dec_open (fun _ hq ↦ hq.1.1) Set.inter_subset_left
    (fun _ hq ↦ hΦxu_sub_U (Φ_xu.map_target hq.1.1)) (fun _ hx ↦ hx.2)
    (fun _ hq ↦ ⟨hq.1.2, hq.2.1⟩) (fun _ hq ↦ hPdec_dom ▸ hq.1.1)
  let seq_dec : AlgorithmStep (n₁ + m₂) (m₁ + m₂) :=
    { E := fun k q ↦ (seq.E k (Φ_xu.symm q)).map (fderiv ℝ Φ_xu (Φ_xu.symm q)).toLinearMap
      D := fun k q ↦ (seq.D k (Φ_xu.symm q)).map (fderiv ℝ Φ_xu (Φ_xu.symm q)).toLinearMap
      Δ := fun k z ↦ (seq.Δ k (Φ_x.symm z)).map (fderiv ℝ Φ_x (Φ_x.symm z)).toLinearMap
      dimE := seq.dimE
      dimD := seq.dimD
      dimΔ := seq.dimΔ }
  exact ⟨Φ_x, Φ_xu, P_dec, U_dec, V_dec, seq_dec, hx₀_Φx, hxu₀_Φxu, hΦx_cd, hΦx_cds, hΦxu_cds,
    hΦxu_sub_dom, hPdec_dom.symm, hΦxu_fiber, hΦ_conj, heq_dec, hU_dec_open, hq₀_Udec,
    fun _ hq ↦ hPdec_dom ▸ hq.1.1,
    hseq_dec, fun _ ↦ rfl, fun k ↦ by obtain ⟨d, hd⟩ := hker_all k; exact ⟨d, hker_push k d hd⟩,
    fun x hx ↦ hΦx_map (Φ_x.symm x) (Φ_x.map_target hx.1),
    fun q hq ↦ hΦxu_map (Φ_xu.symm q) (Φ_xu.map_target hq.1.1)⟩

/-- One inductive decomposition step for `P : DiscretePlant (n₁ + m₂) (m₁ + m₂)` with `0 < m₂`:
decomposes `P_dec`, eliminates redundant inputs to `P_hat`, descends the Algorithm 1 sequence,
applies `ih`, lifts via `StateForwardFlat.lift_decomposed`, and pulls back to `P`. -/
private lemma exists_decomposed_step {n₁ m₂ m₁ : ℕ}
    (P : DiscretePlant (n₁ + m₂) (m₁ + m₂))
    {x₀ : Fin (n₁ + m₂) → ℝ} {u₀ : Fin (m₁ + m₂) → ℝ}
    (heq : IsEquilibrium P x₀ u₀)
    {U : Set ((Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ))} {V : Set (Fin (n₁ + m₂) → ℝ)}
    (h0_U : (x₀, u₀) ∈ U) (hU_dom : U ⊆ P.domain)
    {seq : AlgorithmStep (n₁ + m₂) (m₁ + m₂)} (hseq : AlgorithmSequenceOn U V P.f seq)
    {kbar : ℕ} (hkbar2 : 2 ≤ kbar)
    (hflat : seq.dimE (kbar - 1) = (n₁ + m₂) + (m₁ + m₂))
    (hker_all : ∀ k : ℕ, ∃ d : ℕ, ∀ p ∈ U, Module.finrank ℝ
      ↥(LinearMap.ker (fderiv ℝ P.f.uncurry p).toLinearMap ⊓ seq.E k p) = d)
    (hdimD0 : seq.dimD 0 = m₂) (hdimΔ1 : seq.dimΔ 1 = m₂) (hm₂_pos : 0 < m₂)
    (ih : ∀ (m_hat : ℕ) (P_hat : DiscretePlant n₁ m_hat)
      (x₁₀ : Fin n₁ → ℝ) (z₀ : Fin m_hat → ℝ),
      IsEquilibrium P_hat x₁₀ z₀ →
      ∀ (U_hat : Set ((Fin n₁ → ℝ) × (Fin m_hat → ℝ))) (V_hat : Set (Fin n₁ → ℝ)),
      (x₁₀, z₀) ∈ U_hat → U_hat ⊆ P_hat.domain →
      ∀ (seq_hat : AlgorithmStep n₁ m_hat), AlgorithmSequenceOn U_hat V_hat P_hat.f seq_hat →
      ∀ (kbar_hat : ℕ), 1 ≤ kbar_hat → seq_hat.dimE (kbar_hat - 1) = n₁ + m_hat →
      (∀ k < kbar_hat, ∃ d : ℕ, ∀ p ∈ U_hat, Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ P_hat.f.uncurry p).toLinearMap ⊓ seq_hat.E k p) = d) →
      ∃ R₂_hat : Fin m_hat → ℕ, Nonempty (StateForwardFlat P_hat x₁₀ z₀ R₂_hat)) :
    ∃ R₂ : Fin (m₁ + m₂) → ℕ, Nonempty (StateForwardFlat P x₀ u₀ R₂) := by
  have hfx₀ : P.f x₀ u₀ = x₀ := ((isEquilibrium_iff P x₀ u₀).mp heq).2
  obtain ⟨Φ_x, Φ_xu, P_dec, U_dec, V_dec, seq_dec, hx₀_Φx, hxu₀_Φxu, hΦx_cd, hΦx_cds, hΦxu_cds,
    hΦxu_sub_dom, hΦxu_tgt, hΦxu_fiber, hΦ_conj, heq_dec, hU_dec_open, hq₀_Udec, hU_dec_dom,
    hseq_dec, hdimE_dec, hker_dec, hΔ1_flat, hD0_flat⟩ :=
    build_decomposed_plant P heq h0_U hU_dom hseq hker_all hdimD0 hdimΔ1
  let x₀' := Φ_x x₀
  let u₀' := (Φ_xu (x₀, u₀)).2
  have hΦxu_0 : Φ_xu (x₀, u₀) = (x₀', u₀') := Prod.ext (hΦxu_fiber (x₀, u₀) hxu₀_Φxu) rfl
  let x₁₀ := splitLeft (a := n₁) (b := m₂) x₀'
  let x₂₀ := splitRight (a := n₁) (b := m₂) x₀'
  let u₁₀ := splitLeft (a := m₁) (b := m₂) u₀'
  let u₂₀ := splitRight (a := m₁) (b := m₂) u₀'
  have hx₀'_eq : Fin.append x₁₀ x₂₀ = x₀' := append_split x₀'
  have hu₀'_eq : Fin.append u₁₀ u₂₀ = u₀' := append_split u₀'
  let emb_dec : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) →
      (Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ) :=
    fun r ↦ (Fin.append r.1 r.2.1, Fin.append r.2.2.1 r.2.2.2)
  have hemb_cont : Continuous emb_dec :=
    ((splitEquiv n₁ m₂).symm.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk
      ((splitEquiv m₁ m₂).symm.continuous.comp ((continuous_fst.comp (continuous_snd.comp
        continuous_snd)).prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hpre_mem : (x₁₀, x₂₀, u₁₀, u₂₀) ∈ emb_dec ⁻¹' U_dec := by
    simpa [emb_dec, hx₀'_eq, hu₀'_eq] using hq₀_Udec
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU_dec_open.preimage hemb_cont) _ hpre_mem
  let U₁ := Metric.ball x₁₀ r
  let U₂ := Metric.ball x₂₀ r
  let V₁_in := Metric.ball u₁₀ r
  let V₂_in := Metric.ball u₂₀ r
  have hbox_U : ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₂, ∀ u₁ ∈ V₁_in, ∀ u₂ ∈ V₂_in,
      (Fin.append x₁ x₂, Fin.append u₁ u₂) ∈ U_dec := fun x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂ ↦
    @hball (x₁, x₂, u₁, u₂) (by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hx₁) (max_lt (Metric.mem_ball.mp hx₂)
        (max_lt (Metric.mem_ball.mp hu₁) (Metric.mem_ball.mp hu₂))))
  let f₁ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin n₁ → ℝ) :=
    fun x₁ x₂ u₁ ↦ splitLeft (P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂₀))
  let f₂ : (Fin n₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₁ → ℝ) → (Fin m₂ → ℝ) → (Fin m₂ → ℝ) :=
    fun x₁ x₂ u₁ u₂ ↦ splitRight (P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂))
  have hf_dec_eq : ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₂, ∀ u₁ ∈ V₁_in, ∀ u₂ ∈ V₂_in,
      P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂) =
        Fin.append (f₁ x₁ x₂ u₁) (f₂ x₁ x₂ u₁ u₂) := fun x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂ ↦ by
    have hconst : splitLeft (P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂)) = f₁ x₁ x₂ u₁ := by
      let g : (Fin m₂ → ℝ) → (Fin n₁ → ℝ) :=
        fun u₂' ↦ splitLeft (P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂'))
      have hg_diff : ∀ u₂' ∈ V₂_in, DifferentiableAt ℝ g u₂' := fun u₂' hu₂' ↦ by
        have hq := hbox_U x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂' hu₂'
        have hd := (P_dec.contDiffOn_f.contDiffAt
          (P_dec.isOpen_domain.mem_nhds (hU_dec_dom hq))).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (fun u₂'' ↦ P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂''))
            u₂' := by
          change DifferentiableAt ℝ (P_dec.f.uncurry ∘ fun u₂'' ↦
            (Fin.append x₁ x₂, (splitEquiv m₁ m₂).symm (u₁, u₂''))) u₂'
          exact hd.comp u₂' ((differentiableAt_const _).prodMk
            ((splitEquiv m₁ m₂).symm.differentiableAt.comp u₂'
              ((differentiableAt_const u₁).prodMk differentiableAt_id)))
        exact splitLeft.differentiableAt.comp u₂' hd2
      have hg_fd0 : ∀ u₂' ∈ V₂_in, fderivWithin ℝ g V₂_in u₂' = 0 := fun u₂' hu₂' ↦ by
        rw [(hg_diff u₂' hu₂').fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hu₂')]
        ext du₂ i
        have hq := hbox_U x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂' hu₂'
        have hd := (P_dec.contDiffOn_f.contDiffAt
          (P_dec.isOpen_domain.mem_nhds (hU_dec_dom hq))).differentiableAt (by simp)
        have hchain_in : HasFDerivAt (fun u₂'' ↦ P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂''))
            ((fderiv ℝ P_dec.f.uncurry (Fin.append x₁ x₂, Fin.append u₁ u₂')).comp
              ((0 : (Fin m₂ → ℝ) →L[ℝ] (Fin (n₁ + m₂) → ℝ)).prod
                ((splitEquiv m₁ m₂).symm.toContinuousLinearMap.comp
                  ((0 : (Fin m₂ → ℝ) →L[ℝ] (Fin m₁ → ℝ)).prod (ContinuousLinearMap.id ℝ _)))))
            u₂' := by
          change HasFDerivAt (P_dec.f.uncurry ∘ fun u₂'' ↦
            (Fin.append x₁ x₂, (splitEquiv m₁ m₂).symm (u₁, u₂''))) _ u₂'
          exact hd.hasFDerivAt.comp u₂' ((hasFDerivAt_const (𝕜 := ℝ) _ u₂').prodMk
            ((splitEquiv m₁ m₂).symm.hasFDerivAt.comp u₂'
              ((hasFDerivAt_const (𝕜 := ℝ) u₁ u₂').prodMk (hasFDerivAt_id u₂'))))
        have hchain : HasFDerivAt g
            (splitLeft.comp ((fderiv ℝ P_dec.f.uncurry (Fin.append x₁ x₂, Fin.append u₁ u₂')).comp
              ((0 : (Fin m₂ → ℝ) →L[ℝ] (Fin (n₁ + m₂) → ℝ)).prod
                ((splitEquiv m₁ m₂).symm.toContinuousLinearMap.comp
                  ((0 : (Fin m₂ → ℝ) →L[ℝ] (Fin m₁ → ℝ)).prod (ContinuousLinearMap.id ℝ _))))))
            u₂' :=
          splitLeft.hasFDerivAt.comp u₂' hchain_in
        rw [hchain.fderiv]
        have hv_D0 : ((0 : Fin (n₁ + m₂) → ℝ), Fin.append (0 : Fin m₁ → ℝ) du₂) ∈
            seq_dec.D 0 (Fin.append x₁ x₂, Fin.append u₁ u₂') := by
          rw [hD0_flat _ hq, Submodule.mem_span_range_iff_exists_fun]
          refine ⟨du₂, Prod.ext (by simp [Prod.fst_sum]) ?_⟩
          rw [Prod.snd_sum]
          ext k
          have h1 : (∑ j : Fin m₂, du₂ j • Fin.append (0 : Fin m₁ → ℝ) (Pi.single j (1 : ℝ))) =
              Fin.append (0 : Fin m₁ → ℝ) du₂ := by
            apply (splitEquiv m₁ m₂).injective
            rw [map_sum]
            refine Prod.ext ?_ ?_
            · simp [Prod.fst_sum, map_smul, splitEquiv, splitLeft_append]
            · ext j; simp [Prod.snd_sum, map_smul, splitEquiv, splitRight_append,
                Finset.sum_apply, Pi.single_apply]
          exact congrFun h1 k
        have hUV_dec := ((algorithmSequenceOn_iff _ _ _ _).mp hseq_dec).2.2.1
        have hpush := (((algorithmSequenceOn_iff _ _ _ _).mp hseq_dec).2.2.2.2.2 0).2.2.1 _ hq
        have hmem_Δ1 : fderiv ℝ P_dec.f.uncurry (Fin.append x₁ x₂, Fin.append u₁ u₂')
            (0, Fin.append 0 du₂) ∈
            seq_dec.Δ 1 (P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂')) := by
          rw [hpush]; exact Submodule.mem_map_of_mem hv_D0
        rw [hΔ1_flat _ (hUV_dec _ hq).1] at hmem_Δ1
        exact congrFun hmem_Δ1 i
      exact (convex_ball u₂₀ r).is_const_of_fderivWithin_eq_zero
        (fun u₂' hu₂' ↦ (hg_diff u₂' hu₂').differentiableWithinAt) hg_fd0 hu₂
        (Metric.mem_ball_self hr)
    rw [← hconst]; exact (append_split _).symm
  have hf₁_cd : ContDiffOn ℝ ∞
      (fun s : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ s.1 s.2.1 s.2.2)
      (U₁ ×ˢ U₂ ×ˢ V₁_in) :=
    splitLeft.contDiff.comp_contDiffOn (P_dec.contDiffOn_f.comp
      (((splitEquiv n₁ m₂).symm.contDiff.comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
        ((splitEquiv m₁ m₂).symm.contDiff.comp
          ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const))).contDiffOn
      (fun s hs ↦ hU_dec_dom
        (hbox_U s.1 hs.1 s.2.1 hs.2.1 s.2.2 hs.2.2 u₂₀ (Metric.mem_ball_self hr))))
  have hf₂_cd : ContDiffOn ℝ ∞
      (fun s : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) ↦
        f₂ s.1 s.2.1 s.2.2.1 s.2.2.2) (U₁ ×ˢ U₂ ×ˢ V₁_in ×ˢ V₂_in) :=
    splitRight.contDiff.comp_contDiffOn (P_dec.contDiffOn_f.comp
      (((splitEquiv n₁ m₂).symm.contDiff.comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
        ((splitEquiv m₁ m₂).symm.contDiff.comp
          ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
            (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))).contDiffOn
      (fun s hs ↦ hU_dec_dom (hbox_U s.1 hs.1 s.2.1 hs.2.1 s.2.2.1 hs.2.2.1 s.2.2.2 hs.2.2.2)))
  have hf₂_inj_all : ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₂, ∀ u₁ ∈ V₁_in, ∀ u₂ ∈ V₂_in,
      Function.Injective (fderiv ℝ (fun u₂' ↦ f₂ x₁ x₂ u₁ u₂') u₂) := by
    intro x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂
    have hq := hbox_U x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂
    have hd := (P_dec.contDiffOn_f.contDiffAt
      (P_dec.isOpen_domain.mem_nhds (hU_dec_dom hq))).differentiableAt (by simp)
    have hdu : DifferentiableAt ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') (Fin.append u₁ u₂) := by
      change DifferentiableAt ℝ (P_dec.f.uncurry ∘ fun u' ↦ (Fin.append x₁ x₂, u')) _
      exact hd.comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
    have hinj := (rank_jacU_eq_m_iff_injective hdu).mp
      (P_dec.rank_jacU (Fin.append x₁ x₂) (Fin.append u₁ u₂) (hU_dec_dom hq))
    have hfd_f2 : fderiv ℝ (fun u₂' ↦ f₂ x₁ x₂ u₁ u₂') u₂ =
        splitRight.comp ((fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') (Fin.append u₁ u₂)).comp
          ((splitEquiv m₁ m₂).symm.toContinuousLinearMap.comp
            ((0 : (Fin m₂ → ℝ) →L[ℝ] (Fin m₁ → ℝ)).prod (ContinuousLinearMap.id ℝ _)))) :=
      (splitRight.hasFDerivAt.comp u₂ (hdu.hasFDerivAt.comp u₂
        ((splitEquiv m₁ m₂).symm.hasFDerivAt.comp u₂
          ((hasFDerivAt_const (𝕜 := ℝ) u₁ u₂).prodMk (hasFDerivAt_id u₂))))).fderiv
    have hfd_f1_0 : ∀ du₂ : Fin m₂ → ℝ,
        splitLeft (fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') (Fin.append u₁ u₂)
          (Fin.append 0 du₂)) = 0 := fun du₂ ↦ by
      have h1 : HasFDerivAt (fun u₂' ↦ splitLeft (P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂')))
          (splitLeft.comp ((fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u')
            (Fin.append u₁ u₂)).comp ((splitEquiv m₁ m₂).symm.toContinuousLinearMap.comp
              ((0 : (Fin m₂ → ℝ) →L[ℝ] (Fin m₁ → ℝ)).prod (ContinuousLinearMap.id ℝ _))))) u₂ :=
        splitLeft.hasFDerivAt.comp u₂ (hdu.hasFDerivAt.comp u₂
          ((splitEquiv m₁ m₂).symm.hasFDerivAt.comp u₂
            ((hasFDerivAt_const (𝕜 := ℝ) u₁ u₂).prodMk (hasFDerivAt_id u₂))))
      have hev : (fun u₂' ↦ splitLeft (P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂'))) =ᶠ[𝓝 u₂]
          (fun _ ↦ f₁ x₁ x₂ u₁) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V₂_in, Metric.isOpen_ball.mem_nhds hu₂,
          fun u₂' hu₂' ↦ by
            dsimp only; rw [hf_dec_eq x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂' hu₂', splitLeft_append]⟩
      exact DFunLike.congr_fun
        ((h1.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (f₁ x₁ x₂ u₁) u₂)) du₂
    intro a b hab
    have hR : splitRight (fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') (Fin.append u₁ u₂)
        (Fin.append 0 (a - b))) = 0 := by
      have h := congrArg (· - fderiv ℝ (fun u₂' ↦ f₂ x₁ x₂ u₁ u₂') u₂ b) hab
      rw [sub_self, ← map_sub, hfd_f2] at h; exact h
    have h0 : fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') (Fin.append u₁ u₂)
        (Fin.append 0 (a - b)) = 0 := by
      rw [← append_split (fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') _ _),
        hfd_f1_0 (a - b), hR]
      ext i; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
    have hap : Fin.append (0 : Fin m₁ → ℝ) (a - b) = 0 := hinj (by rw [h0, map_zero])
    exact sub_eq_zero.mp (by simpa [splitRight_append] using congrArg splitRight hap)
  have hinj_u₁ : ∀ p ∈ U₁ ×ˢ U₂ ×ˢ V₁_in,
      Function.Injective (fderiv ℝ (fun u₁' ↦ f₁ p.1 p.2.1 u₁') p.2.2) := by
    rintro ⟨x₁, x₂, u₁⟩ ⟨hx₁, hx₂, hu₁⟩
    have hu₂₀ : u₂₀ ∈ V₂_in := Metric.mem_ball_self hr
    have hq := hbox_U x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂₀ hu₂₀
    have hd := (P_dec.contDiffOn_f.contDiffAt
      (P_dec.isOpen_domain.mem_nhds (hU_dec_dom hq))).differentiableAt (by simp)
    have hdu : DifferentiableAt ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') (Fin.append u₁ u₂₀) := by
      change DifferentiableAt ℝ (P_dec.f.uncurry ∘ fun u' ↦ (Fin.append x₁ x₂, u')) _
      exact hd.comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
    have hinj := (rank_jacU_eq_m_iff_injective hdu).mp
      (P_dec.rank_jacU (Fin.append x₁ x₂) (Fin.append u₁ u₂₀) (hU_dec_dom hq))
    have hsurj_f2 : Function.Surjective (fderiv ℝ (fun u₂' ↦ f₂ x₁ x₂ u₁ u₂') u₂₀) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
        (hf₂_inj_all x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂₀ hu₂₀)
    have hfd_f1 : fderiv ℝ (fun u₁' ↦ f₁ x₁ x₂ u₁') u₁ =
        splitLeft.comp ((fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') (Fin.append u₁ u₂₀)).comp
          ((splitEquiv m₁ m₂).symm.toContinuousLinearMap.comp
            ((ContinuousLinearMap.id ℝ _).prod (0 : (Fin m₁ → ℝ) →L[ℝ] (Fin m₂ → ℝ))))) :=
      (splitLeft.hasFDerivAt.comp u₁ (hdu.hasFDerivAt.comp u₁
        ((splitEquiv m₁ m₂).symm.hasFDerivAt.comp u₁
          ((hasFDerivAt_id u₁).prodMk (hasFDerivAt_const (𝕜 := ℝ) u₂₀ u₁))))).fderiv
    have hfd_f2 : fderiv ℝ (fun u₂' ↦ f₂ x₁ x₂ u₁ u₂') u₂₀ =
        splitRight.comp ((fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u')
          (Fin.append u₁ u₂₀)).comp ((splitEquiv m₁ m₂).symm.toContinuousLinearMap.comp
            ((0 : (Fin m₂ → ℝ) →L[ℝ] (Fin m₁ → ℝ)).prod (ContinuousLinearMap.id ℝ _)))) :=
      (splitRight.hasFDerivAt.comp u₂₀ (hdu.hasFDerivAt.comp u₂₀
        ((splitEquiv m₁ m₂).symm.hasFDerivAt.comp u₂₀
          ((hasFDerivAt_const (𝕜 := ℝ) u₁ u₂₀).prodMk (hasFDerivAt_id u₂₀))))).fderiv
    intro a b hab
    let du₁ := a - b
    have hL1 : splitLeft (fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') (Fin.append u₁ u₂₀)
        (Fin.append du₁ 0)) = 0 := by
      have h := congrArg (· - fderiv ℝ (fun u₁' ↦ f₁ x₁ x₂ u₁') u₁ b) hab
      rw [sub_self, ← map_sub, hfd_f1] at h; exact h
    obtain ⟨du₂, hdu₂⟩ := hsurj_f2
      (- splitRight (fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') (Fin.append u₁ u₂₀)
        (Fin.append du₁ 0)))
    have hL2 : splitLeft (fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') (Fin.append u₁ u₂₀)
        (Fin.append 0 du₂)) = 0 := by
      have h1 : HasFDerivAt (fun u₂' ↦ splitLeft (P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂')))
          (splitLeft.comp ((fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u')
            (Fin.append u₁ u₂₀)).comp ((splitEquiv m₁ m₂).symm.toContinuousLinearMap.comp
              ((0 : (Fin m₂ → ℝ) →L[ℝ] (Fin m₁ → ℝ)).prod (ContinuousLinearMap.id ℝ _))))) u₂₀ :=
        splitLeft.hasFDerivAt.comp u₂₀ (hdu.hasFDerivAt.comp u₂₀
          ((splitEquiv m₁ m₂).symm.hasFDerivAt.comp u₂₀
            ((hasFDerivAt_const (𝕜 := ℝ) u₁ u₂₀).prodMk (hasFDerivAt_id u₂₀))))
      have hev : (fun u₂' ↦ splitLeft (P_dec.f (Fin.append x₁ x₂) (Fin.append u₁ u₂'))) =ᶠ[𝓝 u₂₀]
          (fun _ ↦ f₁ x₁ x₂ u₁) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V₂_in, Metric.isOpen_ball.mem_nhds hu₂₀,
          fun u₂' hu₂' ↦ by
            dsimp only; rw [hf_dec_eq x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂' hu₂', splitLeft_append]⟩
      exact DFunLike.congr_fun
        ((h1.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (f₁ x₁ x₂ u₁) u₂₀)) du₂
    have hadd : Fin.append du₁ du₂ = Fin.append du₁ 0 + Fin.append 0 du₂ := by
      apply (splitEquiv m₁ m₂).injective
      ext <;> simp [splitEquiv, splitLeft_append, splitRight_append]
    have h0 : fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u') (Fin.append u₁ u₂₀)
        (Fin.append du₁ du₂) = 0 := by
      apply (splitEquiv n₁ m₂).injective
      rw [map_zero, hadd, map_add]
      refine Prod.ext ?_ ?_
      · change splitLeft _ = 0; rw [map_add, hL1, hL2, add_zero]
      · change splitRight _ = 0; rw [map_add]
        have hR2 : splitRight (fderiv ℝ (fun u' ↦ P_dec.f (Fin.append x₁ x₂) u')
            (Fin.append u₁ u₂₀) (Fin.append 0 du₂)) =
            fderiv ℝ (fun u₂' ↦ f₂ x₁ x₂ u₁ u₂') u₂₀ du₂ := by rw [hfd_f2]; rfl
        rw [hR2, hdu₂, add_neg_cancel]
    have hap : Fin.append du₁ du₂ = 0 := hinj (by rw [h0, map_zero])
    exact sub_eq_zero.mp (by simpa [du₁, splitLeft_append] using congrArg splitLeft hap)
  obtain ⟨μ, hμ_ker⟩ := hker_dec 1
  have hrank := ker_rank_f1_eq P_dec hseq_dec hU_dec_dom hΔ1_flat hμ_ker hr hbox_U
    hf_dec_eq hf₁_cd hf₂_cd hf₂_inj_all
  obtain ⟨hμ_le, Q, Ψ, W₁, Wz, Wy, f_hat, hΨ_src, hΨ_sub, hΨ_cd, hΨ_cds, hΨ_form,
      hW₁, hWz, hWy, hW₁₀, hWz₀, hWy₀, hbox_Ψ, hf_hat_cd, hconst_y, hf_hat_inj⟩ :=
    exists_local_redundant_input_elim
      (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)) hf₁_cd
      ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩ hinj_u₁ hrank
  let P_hat : DiscretePlant n₁ (m₂ + m₁ - μ) :=
    { domain := W₁ ×ˢ Wz
      isOpen_domain := hW₁.prod hWz
      f := f_hat
      contDiffOn_f := hf_hat_cd
      rank_jacU := fun x₁ z hp ↦ by
        have hd := (hf_hat_cd.contDiffAt ((hW₁.prod hWz).mem_nhds hp)).differentiableAt (by simp)
        have hdz : DifferentiableAt ℝ (fun z' ↦ f_hat x₁ z') z := by
          change DifferentiableAt ℝ (f_hat.uncurry ∘ fun z' ↦ (x₁, z')) z
          exact hd.comp z ((differentiableAt_const x₁).prodMk differentiableAt_id)
        rw [rank_jacU_eq_m_iff_injective hdz]
        exact hf_hat_inj x₁ hp.1 z hp.2
      rank_jacXU := fun x₁ z hp ↦ by
        have hd := (hf_hat_cd.contDiffAt ((hW₁.prod hWz).mem_nhds hp)).differentiableAt (by simp)
        rw [rank_jacXU_eq_n_iff_surjective hd]
        let y₀ := (Ψ (x₁₀, x₂₀, u₁₀)).2.2
        have hq_tgt : (x₁, z, y₀) ∈ Ψ.target := hbox_Ψ ⟨hp.1, hp.2, hWy₀⟩
        let r₀ := Ψ.symm (x₁, z, y₀)
        have hr_mem : r₀ ∈ U₁ ×ˢ U₂ ×ˢ V₁_in := hΨ_sub (Ψ.map_target hq_tgt)
        have hq_dec := hbox_U r₀.1 hr_mem.1 r₀.2.1 hr_mem.2.1 r₀.2.2 hr_mem.2.2 u₂₀
          (Metric.mem_ball_self hr)
        have hsurj_dec := surjective_fderiv_of_discretePlant P_dec (hU_dec_dom hq_dec)
        have hPdec_d := (P_dec.contDiffOn_f.contDiffAt
          (P_dec.isOpen_domain.mem_nhds (hU_dec_dom hq_dec))).differentiableAt (by simp)
        have hΨs_d := (hΨ_cds.contDiffAt (Ψ.open_target.mem_nhds hq_tgt)).differentiableAt (by simp)
        have hΨ_d := (hΨ_cd.contDiffAt
          (Ψ.open_source.mem_nhds (Ψ.map_target hq_tgt))).differentiableAt (by simp)
        have hΨ_L := Ψ.fderiv_symm_comp_fderiv hq_tgt hΨ_d hΨs_d
        intro w
        obtain ⟨⟨dx, du⟩, hv⟩ := hsurj_dec (Fin.append w 0)
        have hsplit_v : splitLeft (fderiv ℝ P_dec.f.uncurry
            (Fin.append r₀.1 r₀.2.1, Fin.append r₀.2.2 u₂₀) (dx, du)) = w := by
          rw [ContinuousLinearMap.coe_coe] at hv; rw [hv, splitLeft_append]
        let j_f1 : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) →
            (Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ) :=
          fun s ↦ (Fin.append s.1 s.2.1, Fin.append s.2.2 u₂₀)
        let dj_f1 : ((Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ)) →L[ℝ]
            (Fin (n₁ + m₂) → ℝ) × (Fin (m₁ + m₂) → ℝ) :=
          ((splitEquiv n₁ m₂).symm.toContinuousLinearMap.comp
            ((ContinuousLinearMap.fst ℝ _ _).prod
              ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
            ((splitEquiv m₁ m₂).symm.toContinuousLinearMap.comp
              (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
                (0 : _ →L[ℝ] (Fin m₂ → ℝ))))
        have hj_f1_eq : j_f1 = fun s ↦ (0, Fin.append 0 u₂₀) + dj_f1 s := by
          ext s i
          · simp only [j_f1, dj_f1, Prod.fst_add, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', zero_add]
            rfl
          · simp only [j_f1, dj_f1, Prod.snd_add, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.comp_apply, zero_apply,
              ContinuousLinearMap.coe_snd', Pi.add_apply]
            change Fin.append s.2.2 u₂₀ i = Fin.append 0 u₂₀ i + Fin.append s.2.2 0 i
            refine Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) i
        have hj_f1 : HasFDerivAt j_f1 dj_f1 r₀ := by
          rw [hj_f1_eq]; exact dj_f1.hasFDerivAt.const_add _
        have h1_in : HasFDerivAt (P_dec.f.uncurry ∘ j_f1)
            ((fderiv ℝ P_dec.f.uncurry (Fin.append r₀.1 r₀.2.1, Fin.append r₀.2.2 u₂₀)).comp
              dj_f1) r₀ :=
          hPdec_d.hasFDerivAt.comp r₀ hj_f1
        have h1 : HasFDerivAt (fun s : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦
            f₁ s.1 s.2.1 s.2.2)
            (splitLeft.comp ((fderiv ℝ P_dec.f.uncurry
              (Fin.append r₀.1 r₀.2.1, Fin.append r₀.2.2 u₂₀)).comp dj_f1)) r₀ :=
          splitLeft.hasFDerivAt.comp r₀ h1_in
        have hdu2_0 : splitLeft (fderiv ℝ P_dec.f.uncurry
            (Fin.append r₀.1 r₀.2.1, Fin.append r₀.2.2 u₂₀) (0, Fin.append 0 (splitRight du))) =
            0 := by
          have ha_in : HasFDerivAt (fun u₂' ↦ P_dec.f (Fin.append r₀.1 r₀.2.1)
              (Fin.append r₀.2.2 u₂'))
              ((fderiv ℝ P_dec.f.uncurry
                (Fin.append r₀.1 r₀.2.1, Fin.append r₀.2.2 u₂₀)).comp
                ((0 : (Fin m₂ → ℝ) →L[ℝ] _).prod ((splitEquiv m₁ m₂).symm.toContinuousLinearMap.comp
                  ((0 : (Fin m₂ → ℝ) →L[ℝ] _).prod (ContinuousLinearMap.id ℝ _))))) u₂₀ := by
            change HasFDerivAt (P_dec.f.uncurry ∘ fun u₂' ↦
              (Fin.append r₀.1 r₀.2.1, (splitEquiv m₁ m₂).symm (r₀.2.2, u₂'))) _ u₂₀
            exact hPdec_d.hasFDerivAt.comp u₂₀
              ((hasFDerivAt_const _ u₂₀).prodMk ((splitEquiv m₁ m₂).symm.hasFDerivAt.comp u₂₀
                ((hasFDerivAt_const _ u₂₀).prodMk (hasFDerivAt_id u₂₀))))
          have ha : HasFDerivAt (fun u₂' ↦ splitLeft (P_dec.f (Fin.append r₀.1 r₀.2.1)
              (Fin.append r₀.2.2 u₂'))) _ u₂₀ :=
            splitLeft.hasFDerivAt.comp u₂₀ ha_in
          have hev : (fun u₂' ↦ splitLeft (P_dec.f (Fin.append r₀.1 r₀.2.1)
              (Fin.append r₀.2.2 u₂'))) =ᶠ[𝓝 u₂₀] (fun _ ↦ f₁ r₀.1 r₀.2.1 r₀.2.2) :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨V₂_in, Metric.isOpen_ball.mem_nhds
              (Metric.mem_ball_self hr), fun u₂' hu₂' ↦ by
                dsimp only
                rw [hf_dec_eq r₀.1 hr_mem.1 r₀.2.1 hr_mem.2.1 r₀.2.2 hr_mem.2.2 u₂' hu₂',
                  splitLeft_append]⟩
          exact DFunLike.congr_fun
            ((ha.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const _ u₂₀)) (splitRight du)
        have h2 : HasFDerivAt (fun s : (Fin n₁ → ℝ) × (Fin (m₂ + m₁ - μ) → ℝ) × (Fin μ → ℝ) ↦
            f_hat s.1 s.2.1)
            ((fderiv ℝ f_hat.uncurry (x₁, z)).comp
              ((ContinuousLinearMap.fst ℝ _ _).prod
                ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
            (x₁, z, y₀) := by
          change HasFDerivAt (f_hat.uncurry ∘ fun s ↦ (s.1, s.2.1)) _ (x₁, z, y₀)
          exact hd.hasFDerivAt.comp (x₁, z, y₀)
            (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ hasFDerivAt_snd))
        have hev2 : ((fun s : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) ↦ f₁ s.1 s.2.1 s.2.2) ∘
            Ψ.symm) =ᶠ[𝓝 (x₁, z, y₀)] (fun s ↦ f_hat s.1 s.2.1) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨W₁ ×ˢ (Wz ×ˢ Wy), (hW₁.prod (hWz.prod hWy)).mem_nhds ⟨hp.1, hp.2, hWy₀⟩,
              fun s hs ↦ hconst_y s.1 hs.1 s.2.1 hs.2.1 s.2.2 hs.2.2⟩
        have hcomp_eq :=
          ((h1.comp (x₁, z, y₀) hΨs_d.hasFDerivAt).congr_of_eventuallyEq hev2.symm).unique h2
        let v_r : (Fin n₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₁ → ℝ) :=
          (splitLeft dx, splitRight dx, splitLeft du)
        let v_Ψ := fderiv ℝ Ψ r₀ v_r
        refine ⟨(v_Ψ.1, v_Ψ.2.1), ?_⟩
        have h3 := DFunLike.congr_fun hcomp_eq v_Ψ
        have h4 : fderiv ℝ Ψ.symm (x₁, z, y₀) v_Ψ = v_r := DFunLike.congr_fun hΨ_L v_r
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', h4] at h3
        rw [← h3]
        have hpair : (dx, du) = (Fin.append (splitLeft dx) (splitRight dx),
            Fin.append (splitLeft du) 0) + (0, Fin.append 0 (splitRight du)) := by
          refine Prod.ext (by simp [append_split]) ?_
          apply (splitEquiv m₁ m₂).injective
          ext <;> simp [splitEquiv, splitLeft_append, splitRight_append]
        have hstep := congrArg (fun t ↦ splitLeft (fderiv ℝ P_dec.f.uncurry
          (Fin.append r₀.1 r₀.2.1, Fin.append r₀.2.2 u₂₀) t)) hpair
        rw [map_add, map_add, hdu2_0, add_zero] at hstep
        have hdj_vr : dj_f1 v_r =
            (Fin.append (splitLeft dx) (splitRight dx), Fin.append (splitLeft du) 0) := rfl
        rw [hdj_vr, ← hstep, hsplit_v] }
  obtain ⟨U_hat, V_hat, seq_hat, hp0_hat, hU_hat_dom, heq_hat, hseq_hat, hker_hat, hdimE_hat⟩ :=
    algorithmSequenceOn_descend_decomposed P_dec (by simpa [hx₀'_eq, hu₀'_eq] using heq_dec)
      hseq_dec (by simpa [hx₀'_eq, hu₀'_eq] using hq₀_Udec) hU_dec_dom hΔ1_flat hker_dec
      hkbar2 (by rw [hdimE_dec, hflat]) Metric.isOpen_ball Metric.isOpen_ball Metric.isOpen_ball
      Metric.isOpen_ball (Metric.mem_ball_self hr) (Metric.mem_ball_self hr)
      (Metric.mem_ball_self hr) (Metric.mem_ball_self hr) hf_dec_eq hf₂_cd
      (hf₂_inj_all x₁₀ (Metric.mem_ball_self hr) x₂₀ (Metric.mem_ball_self hr)
        u₁₀ (Metric.mem_ball_self hr) u₂₀ (Metric.mem_ball_self hr))
      Q Ψ hΨ_src hΨ_cd hΨ_cds hΨ_form hW₁ hWz hWy hbox_Ψ ⟨hW₁₀, hWz₀, hWy₀⟩
      P_hat Set.Subset.rfl hconst_y
  have hkbar_hat : 1 ≤ kbar - 1 := by omega
  have hdimE_hat' : seq_hat.dimE ((kbar - 1) - 1) = n₁ + (m₂ + m₁ - μ) := by
    simpa [Nat.sub_sub] using hdimE_hat
  obtain ⟨R₂_hat, ⟨F_hat⟩⟩ := ih (m₂ + m₁ - μ) P_hat x₁₀ (Ψ (x₁₀, x₂₀, u₁₀)).2.1 heq_hat
    U_hat V_hat hp0_hat hU_hat_dom seq_hat hseq_hat (kbar - 1) hkbar_hat hdimE_hat'
    (fun k _ ↦ hker_hat k)
  obtain ⟨R₂, ⟨F_dec⟩⟩ := StateForwardFlat.lift_decomposed hm₂_pos hμ_le P_dec
    (by simpa [hx₀'_eq, hu₀'_eq] using heq_dec)
    Metric.isOpen_ball Metric.isOpen_ball Metric.isOpen_ball Metric.isOpen_ball
    (Metric.mem_ball_self hr) (Metric.mem_ball_self hr) (Metric.mem_ball_self hr)
    (Metric.mem_ball_self hr) (fun x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂ ↦
      hU_dec_dom (hbox_U x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂))
    hf_dec_eq hf₂_cd
    (hf₂_inj_all x₁₀ (Metric.mem_ball_self hr) x₂₀ (Metric.mem_ball_self hr)
      u₁₀ (Metric.mem_ball_self hr) u₂₀ (Metric.mem_ball_self hr))
    Q Ψ hΨ_src hΨ_sub hΨ_cds hΨ_form hW₁ hWz hWy hW₁₀ hWz₀ hWy₀ hbox_Ψ
    P_hat Set.Subset.rfl hconst_y F_hat
  have F_dec' : StateForwardFlat P_dec x₀' u₀' R₂ := by simpa [hx₀'_eq, hu₀'_eq] using F_dec
  exact ⟨R₂, F_dec'.pullback_diffeo Φ_x Φ_xu hx₀_Φx rfl hΦx_cd hΦx_cds hxu₀_Φxu hΦxu_0
    hΦxu_sub_dom (by rw [hΦxu_tgt]) hΦxu_cds hΦxu_fiber hΦ_conj (by rw [hfx₀]; exact hx₀_Φx)⟩

/-- Strong-induction sufficiency theorem for `StateForwardFlat` on any `DiscretePlant n m`. -/
private theorem exists_stateForwardFlat_of_algorithmSequence_aux :
    ∀ (n m : ℕ) (P : DiscretePlant n m) (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ),
      IsEquilibrium P x₀ u₀ →
      ∀ (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ)),
      (x₀, u₀) ∈ U → U ⊆ P.domain →
      ∀ (seq : AlgorithmStep n m), AlgorithmSequenceOn U V P.f seq →
      ∀ (kbar : ℕ), 1 ≤ kbar → seq.dimE (kbar - 1) = n + m →
      (∀ k < kbar, ∃ d : ℕ, ∀ p ∈ U, Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ P.f.uncurry p).toLinearMap ⊓ seq.E k p) = d) →
      ∃ R₂ : Fin m → ℕ, Nonempty (StateForwardFlat P x₀ u₀ R₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m P x₀ u₀ heq U V h0_U hU_dom seq hseq kbar hkbar hflat hker
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact exists_stateForwardFlat_zero P x₀ u₀ heq
    · obtain ⟨hm₂_pos, hm₂_n, hm₂_m, hdimΔ1, hkbar2⟩ :=
        exists_pos_dimD0_of_pos_n P heq h0_U hU_dom hseq hkbar hflat hn
      have hker_all := hker_all_of_hflat P heq h0_U hU_dom hseq hkbar hflat hker
      generalize hm₂_eq : seq.dimD 0 = m₂ at hm₂_pos hm₂_n hm₂_m hdimΔ1
      generalize hn₁_eq : n - m₂ = n₁
      generalize hm₁_eq : m - m₂ = m₁
      have hn_eq : n = n₁ + m₂ := by omega
      have hm_eq : m = m₁ + m₂ := by omega
      have hn₁_lt : n₁ < n := by omega
      have ih_n₁ := ih n₁ hn₁_lt
      clear hn₁_lt hn₁_eq hm₁_eq hm₂_n hm₂_m hn
      subst hn_eq hm_eq
      exact exists_decomposed_step P heq h0_U hU_dom hseq hkbar2 hflat hker_all hm₂_eq hdimΔ1
        hm₂_pos ih_n₁

/-- Sufficiency of the geometric rank criterion together with existence of a state-only
forward-flat output `y = \varphi(x)` (Kolar–Schöberl–Diwold 2021 *Automatica* Theorem 12;
Kolar–Diwold–Schöberl 2023 *IEEE TAC* Theorem 1). -/
theorem exists_state_forwardFlatRepresentation_of_algorithmSequence_proved
    {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
    (heq : IsEquilibrium E.toDiscretePlant x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (hU_sub : U ⊆ E.domain) (h0_U : (x₀, u₀) ∈ U)
    (_hVf : ∀ z ∈ V, ∃ p ∈ U, E.f p.1 p.2 = z)
    (seq : AlgorithmStep n m) (hseq : AlgorithmSequenceOn U V E.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (_hstop : seq.dimE kbar = seq.dimE (kbar - 1))
    (hker : ∀ k < kbar, ∃ d : ℕ, ∀ p ∈ U,
      Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ E.f.uncurry p :
          ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) ⊓ seq.E k p) = d)
    (hflat : seq.dimE (kbar - 1) = n + m) :
    ∃ (R₂ : Fin m → ℕ) (F : FlatRepresentation E x₀ u₀ 0 0 0 R₂)
      (φ_state : (Fin n → ℝ) → (Fin m → ℝ)),
      ∀ ζ_jet x u u_jet, F.φ ζ_jet x u u_jet = φ_state x := by
  obtain ⟨R₂, ⟨F⟩⟩ := exists_stateForwardFlat_of_algorithmSequence_aux n m E.toDiscretePlant
    x₀ u₀ heq U V h0_U hU_sub seq hseq kbar hkbar hflat hker
  exact ⟨R₂, F.toFlatRepresentation, F.φ,
    fun ζ_jet x u u_jet ↦ F.toFlatRepresentation_φ ζ_jet x u u_jet⟩

end PaperLib.Dynamics.DiscreteTime
