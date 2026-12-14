/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.DiscreteTimeFlatness.Basic
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.Distributions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Diffeomorphism Pushforward of Algorithm 1 Distribution Sequences

Proves that `AlgorithmSequenceOn` and the constant-rank kernel intersection condition
`finrank (ker(df_p) ⊓ E_k(p)) = d` are invariant under local `C^∞` state diffeomorphisms `Φ_x`
and fiberwise state-input diffeomorphisms `Φ_xu(x, u) = (Φ_x(x), Φ_u(x, u))`.
-/

public section

namespace PaperLib.Dynamics.DiscreteTime

open _root_.Dynamics.DiscreteTime
open Filter Function Module Set Topology
open scoped ContDiff

/-- Derivative of a `C^∞` map applied to a `C^∞` vector field is `C^∞`. -/
private lemma contDiffOn_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : IsOpen S)
    {g : E → F} (hg : ContDiffOn ℝ ∞ g S) {v : E → E} (hv : ContDiffOn ℝ ∞ v S) :
    ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ g x (v x)) S := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ g) S := by
    have h := hg.fderivWithin hS.uniqueDiffOn (m := ∞) (by simp)
    refine h.congr fun x hx ↦ ?_
    exact (((hg.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).fderivWithin
      (hS.uniqueDiffWithinAt hx)).symm
  exact hfd.clm_apply hv

/-- Pushes forward a `P.f`-projectable vector field along `(Φ_x, Φ_xu)`. -/
private lemma projectableVectorFieldOn_pushforward {n m : ℕ}
    {P P' : DiscretePlant n m}
    {Φ_x : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {Φ_xu : OpenPartialHomeomorph ((Fin n → ℝ) × (Fin m → ℝ)) ((Fin n → ℝ) × (Fin m → ℝ))}
    (hΦ_x_cd : ContDiffOn ℝ ∞ Φ_x Φ_x.source)
    (hΦ_x_cds : ContDiffOn ℝ ∞ Φ_x.symm Φ_x.target)
    (hΦ_xu_cd : ContDiffOn ℝ ∞ Φ_xu Φ_xu.source)
    (hΦ_xu_cds : ContDiffOn ℝ ∞ Φ_xu.symm Φ_xu.target)
    (hΦ_conj : ∀ p ∈ Φ_xu.source, Φ_x (P.f p.1 p.2) = P'.f (Φ_xu p).1 (Φ_xu p).2)
    (hΦ_f_src : ∀ p ∈ Φ_xu.source, P.f p.1 p.2 ∈ Φ_x.source)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    {U' : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V' : Set (Fin n → ℝ)}
    (_hU'_open : IsOpen U') (_hV'_open : IsOpen V')
    (hU'_tgt : U' ⊆ Φ_xu.target) (hV'_tgt : V' ⊆ Φ_x.target)
    (hU'_symm : Set.MapsTo Φ_xu.symm U' U) (hV'_symm : Set.MapsTo Φ_x.symm V' V)
    (hU'_V' : ∀ q ∈ U', P'.f q.1 q.2 ∈ V')
    (hU'_P' : U' ⊆ P'.domain) (hU_P : U ⊆ P.domain)
    {v : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    (hv : ProjectableVectorFieldOn U V P.f v) :
    ProjectableVectorFieldOn U' V' P'.f
      (fun q ↦ fderiv ℝ Φ_xu (Φ_xu.symm q) (v (Φ_xu.symm q))) := by
  obtain ⟨hv_cd, w, hw_cd, hvw⟩ := (projectableVectorFieldOn_iff U V P.f v).mp hv
  rw [projectableVectorFieldOn_iff]
  have hv'_cd : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ Φ_xu (Φ_xu.symm q) (v (Φ_xu.symm q))) U' := by
    have hfd : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ Φ_xu (Φ_xu.symm q)) U' := by
      have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Φ_xu) Φ_xu.source := by
        have h := hΦ_xu_cd.fderivWithin Φ_xu.open_source.uniqueDiffOn (m := ∞) (by simp)
        exact h.congr fun p hp ↦
          (((hΦ_xu_cd.contDiffAt (Φ_xu.open_source.mem_nhds hp)).differentiableAt
            (by simp)).fderivWithin (Φ_xu.open_source.uniqueDiffWithinAt hp)).symm
      exact h1.comp (hΦ_xu_cds.mono hU'_tgt) (fun q hq ↦ Φ_xu.map_target (hU'_tgt hq))
    exact hfd.clm_apply (hv_cd.comp (hΦ_xu_cds.mono hU'_tgt) hU'_symm)
  refine ⟨hv'_cd, fun z ↦ fderiv ℝ Φ_x (Φ_x.symm z) (w (Φ_x.symm z)), ?_, ?_⟩
  · have hfd : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ Φ_x (Φ_x.symm z)) V' := by
      have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Φ_x) Φ_x.source := by
        have h := hΦ_x_cd.fderivWithin Φ_x.open_source.uniqueDiffOn (m := ∞) (by simp)
        exact h.congr fun x hx ↦
          (((hΦ_x_cd.contDiffAt (Φ_x.open_source.mem_nhds hx)).differentiableAt
            (by simp)).fderivWithin (Φ_x.open_source.uniqueDiffWithinAt hx)).symm
      exact h1.comp (hΦ_x_cds.mono hV'_tgt) (fun z hz ↦ Φ_x.map_target (hV'_tgt hz))
    exact hfd.clm_apply (hw_cd.comp (hΦ_x_cds.mono hV'_tgt) hV'_symm)
  · intro q hq
    refine ⟨hU'_V' q hq, ?_⟩
    let p := Φ_xu.symm q
    have hp_src : p ∈ Φ_xu.source := Φ_xu.map_target (hU'_tgt hq)
    have hp_U : p ∈ U := hU'_symm hq
    have hq_eq : Φ_xu p = q := Φ_xu.right_inv (hU'_tgt hq)
    have hPf_src : P.f p.1 p.2 ∈ Φ_x.source := hΦ_f_src p hp_src
    have hconj_eq : Φ_x (P.f p.1 p.2) = P'.f q.1 q.2 := by
      have h := hΦ_conj p hp_src; rwa [hq_eq] at h
    have hchain : (fderiv ℝ P'.f.uncurry q).comp (fderiv ℝ Φ_xu p) =
        (fderiv ℝ Φ_x (P.f p.1 p.2)).comp (fderiv ℝ P.f.uncurry p) := by
      have hPf_d : DifferentiableAt ℝ P.f.uncurry p :=
        (P.contDiffOn_f.contDiffAt (P.isOpen_domain.mem_nhds (hU_P hp_U))).differentiableAt
          (by simp)
      have hP'f_d : DifferentiableAt ℝ P'.f.uncurry q :=
        (P'.contDiffOn_f.contDiffAt (P'.isOpen_domain.mem_nhds (hU'_P' hq))).differentiableAt
          (by simp)
      have hΦx_d : DifferentiableAt ℝ Φ_x (P.f p.1 p.2) :=
        (hΦ_x_cd.contDiffAt (Φ_x.open_source.mem_nhds hPf_src)).differentiableAt (by simp)
      have hΦxu_d : DifferentiableAt ℝ Φ_xu p :=
        (hΦ_xu_cd.contDiffAt (Φ_xu.open_source.mem_nhds hp_src)).differentiableAt (by simp)
      have h1 : HasFDerivAt (P'.f.uncurry ∘ Φ_xu)
          ((fderiv ℝ P'.f.uncurry q).comp (fderiv ℝ Φ_xu p)) p :=
        (show HasFDerivAt P'.f.uncurry (fderiv ℝ P'.f.uncurry q) (Φ_xu p) by
          rw [hq_eq]; exact hP'f_d.hasFDerivAt).comp p hΦxu_d.hasFDerivAt
      have h2 : HasFDerivAt (Φ_x ∘ P.f.uncurry)
          ((fderiv ℝ Φ_x (P.f p.1 p.2)).comp (fderiv ℝ P.f.uncurry p)) p :=
        hΦx_d.hasFDerivAt.comp p hPf_d.hasFDerivAt
      have hev : (P'.f.uncurry ∘ Φ_xu) =ᶠ[𝓝 p] (Φ_x ∘ P.f.uncurry) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Φ_xu.source, Φ_xu.open_source.mem_nhds hp_src, fun r hr ↦ (hΦ_conj r hr).symm⟩
      exact (h1.congr_of_eventuallyEq hev.symm).unique h2
    have h1 := DFunLike.congr_fun hchain (v p)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1, (hvw p hp_U).2, ← hconj_eq]
    dsimp only
    rw [Φ_x.left_inv hPf_src]

/-- Pushes forward an `AlgorithmSequenceOn` and its constant-rank kernel intersection property
along a local `C^∞` state diffeomorphism `Φ_x` and fiberwise state-input diffeomorphism `Φ_xu`. -/
theorem algorithmSequenceOn_pushforward_diffeo {n m : ℕ}
    {P P' : DiscretePlant n m}
    (Φ_x : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    (Φ_xu : OpenPartialHomeomorph ((Fin n → ℝ) × (Fin m → ℝ)) ((Fin n → ℝ) × (Fin m → ℝ)))
    (hΦ_x_cd : ContDiffOn ℝ ∞ Φ_x Φ_x.source)
    (hΦ_x_cds : ContDiffOn ℝ ∞ Φ_x.symm Φ_x.target)
    (hΦ_xu_cd : ContDiffOn ℝ ∞ Φ_xu Φ_xu.source)
    (hΦ_xu_cds : ContDiffOn ℝ ∞ Φ_xu.symm Φ_xu.target)
    (hΦ_fiber : ∀ p ∈ Φ_xu.source, (Φ_xu p).1 = Φ_x p.1)
    (hΦ_conj : ∀ p ∈ Φ_xu.source, Φ_x (P.f p.1 p.2) = P'.f (Φ_xu p).1 (Φ_xu p).2)
    (hΦ_f_src : ∀ p ∈ Φ_xu.source, P.f p.1 p.2 ∈ Φ_x.source)
    (hΦ_x_src : ∀ p ∈ Φ_xu.source, p.1 ∈ Φ_x.source)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (hU_P : U ⊆ P.domain)
    {seq : AlgorithmStep n m} (hseq : AlgorithmSequenceOn U V P.f seq)
    {U' : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V' : Set (Fin n → ℝ)}
    (hU'_open : IsOpen U') (hV'_open : IsOpen V')
    (hU'_tgt : U' ⊆ Φ_xu.target) (hV'_tgt : V' ⊆ Φ_x.target)
    (hU'_symm : Set.MapsTo Φ_xu.symm U' U) (hV'_symm : Set.MapsTo Φ_x.symm V' V)
    (hU'_V' : ∀ q ∈ U', P'.f q.1 q.2 ∈ V' ∧ q.1 ∈ V')
    (hU'_P' : U' ⊆ P'.domain) :
    let seq' : AlgorithmStep n m :=
      { E := fun k q ↦ (seq.E k (Φ_xu.symm q)).map (fderiv ℝ Φ_xu (Φ_xu.symm q)).toLinearMap
        D := fun k q ↦ (seq.D k (Φ_xu.symm q)).map (fderiv ℝ Φ_xu (Φ_xu.symm q)).toLinearMap
        Δ := fun k z ↦ (seq.Δ k (Φ_x.symm z)).map (fderiv ℝ Φ_x (Φ_x.symm z)).toLinearMap
        dimE := seq.dimE
        dimD := seq.dimD
        dimΔ := seq.dimΔ }
    AlgorithmSequenceOn U' V' P'.f seq' ∧
      ∀ k d,
        (∀ p ∈ U, Module.finrank ℝ
          ↥(LinearMap.ker (fderiv ℝ P.f.uncurry p).toLinearMap ⊓ seq.E k p) = d) →
        ∀ q ∈ U', Module.finrank ℝ
          ↥(LinearMap.ker (fderiv ℝ P'.f.uncurry q).toLinearMap ⊓ seq'.E k q) = d := by
  intro seq'
  obtain ⟨hU_open, hV_open, hUV, hdim0, hE0, hstep⟩ := (algorithmSequenceOn_iff U V P.f seq).mp hseq
  -- Helper: `fderiv ℝ Φ_xu (Φ_xu.symm q)` is injective (and bijective) for `q ∈ U'`.
  have hΦxu_inj : ∀ q ∈ U', Function.Injective (fderiv ℝ Φ_xu (Φ_xu.symm q)) := fun q hq ↦ by
    have hqt := hU'_tgt hq
    have hp := Φ_xu.map_target hqt
    have hd := (hΦ_xu_cd.contDiffAt (Φ_xu.open_source.mem_nhds hp)).differentiableAt (by simp)
    have hds := (hΦ_xu_cds.contDiffAt (Φ_xu.open_target.mem_nhds hqt)).differentiableAt (by simp)
    have hL := Φ_xu.fderiv_symm_comp_fderiv hqt hd hds
    intro a b hab
    have h1 := DFunLike.congr_fun hL a
    have h2 := DFunLike.congr_fun hL b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hab, h2]
  have hΦx_inj : ∀ z ∈ V', Function.Injective (fderiv ℝ Φ_x (Φ_x.symm z)) := fun z hz ↦ by
    have hzt := hV'_tgt hz
    have hx := Φ_x.map_target hzt
    have hd := (hΦ_x_cd.contDiffAt (Φ_x.open_source.mem_nhds hx)).differentiableAt (by simp)
    have hds := (hΦ_x_cds.contDiffAt (Φ_x.open_target.mem_nhds hzt)).differentiableAt (by simp)
    have hL := Φ_x.fderiv_symm_comp_fderiv hzt hd hds
    intro a b hab
    have h1 := DFunLike.congr_fun hL a
    have h2 := DFunLike.congr_fun hL b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hab, h2]
  -- Helper: fiberwise derivative identity `fst ∘ dΦ_xu = dΦ_x ∘ fst`.
  have hfiber_fd : ∀ p ∈ Φ_xu.source,
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp (fderiv ℝ Φ_xu p) =
        (fderiv ℝ Φ_x p.1).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) := by
    intro p hp
    have hd := (hΦ_xu_cd.contDiffAt (Φ_xu.open_source.mem_nhds hp)).differentiableAt (by simp)
    have hdx := (hΦ_x_cd.contDiffAt (Φ_x.open_source.mem_nhds (hΦ_x_src p hp))).differentiableAt
      (by simp)
    have h1 : HasFDerivAt (Prod.fst ∘ Φ_xu)
        ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp (fderiv ℝ Φ_xu p)) p :=
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt.comp p hd.hasFDerivAt
    have h2 : HasFDerivAt (Φ_x ∘ Prod.fst)
        ((fderiv ℝ Φ_x p.1).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))) p :=
      hdx.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt
    have hev : (Prod.fst ∘ Φ_xu) =ᶠ[𝓝 p] (Φ_x ∘ Prod.fst) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Φ_xu.source, Φ_xu.open_source.mem_nhds hp, fun r hr ↦ hΦ_fiber r hr⟩
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  -- Helper: chain rule for `P'.f ∘ Φ_xu = Φ_x ∘ P.f`.
  have hconj_fd : ∀ q ∈ U',
      (fderiv ℝ P'.f.uncurry q).comp (fderiv ℝ Φ_xu (Φ_xu.symm q)) =
        (fderiv ℝ Φ_x (P.f (Φ_xu.symm q).1 (Φ_xu.symm q).2)).comp
          (fderiv ℝ P.f.uncurry (Φ_xu.symm q)) := fun q hq ↦ by
    let p := Φ_xu.symm q
    have hp_src : p ∈ Φ_xu.source := Φ_xu.map_target (hU'_tgt hq)
    have hp_U : p ∈ U := hU'_symm hq
    have hq_eq : Φ_xu p = q := Φ_xu.right_inv (hU'_tgt hq)
    have hPf_d :=
      (P.contDiffOn_f.contDiffAt (P.isOpen_domain.mem_nhds (hU_P hp_U))).differentiableAt (by simp)
    have hP'f_d :=
      (P'.contDiffOn_f.contDiffAt (P'.isOpen_domain.mem_nhds (hU'_P' hq))).differentiableAt
        (by simp)
    have hΦx_d :=
      (hΦ_x_cd.contDiffAt (Φ_x.open_source.mem_nhds (hΦ_f_src p hp_src))).differentiableAt
        (by simp)
    have hΦxu_d :=
      (hΦ_xu_cd.contDiffAt (Φ_xu.open_source.mem_nhds hp_src)).differentiableAt (by simp)
    have h1 : HasFDerivAt (P'.f.uncurry ∘ Φ_xu)
        ((fderiv ℝ P'.f.uncurry q).comp (fderiv ℝ Φ_xu p)) p :=
      (show HasFDerivAt P'.f.uncurry (fderiv ℝ P'.f.uncurry q) (Φ_xu p) by
        rw [hq_eq]; exact hP'f_d.hasFDerivAt).comp p hΦxu_d.hasFDerivAt
    have h2 : HasFDerivAt (Φ_x ∘ P.f.uncurry)
        ((fderiv ℝ Φ_x (P.f p.1 p.2)).comp (fderiv ℝ P.f.uncurry p)) p :=
      hΦx_d.hasFDerivAt.comp p hPf_d.hasFDerivAt
    have hev : (P'.f.uncurry ∘ Φ_xu) =ᶠ[𝓝 p] (Φ_x ∘ P.f.uncurry) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Φ_xu.source, Φ_xu.open_source.mem_nhds hp_src, fun r hr ↦ (hΦ_conj r hr).symm⟩
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  constructor
  · rw [algorithmSequenceOn_iff]
    refine ⟨hU'_open, hV'_open, hU'_V', hdim0, ?_, ?_⟩
    · -- `seq'.E 0 q = {0} × ℝ^m`
      intro q hq
      let p := Φ_xu.symm q
      have hp_src : p ∈ Φ_xu.source := Φ_xu.map_target (hU'_tgt hq)
      have hp_U : p ∈ U := hU'_symm hq
      have hE0p := hE0 p hp_U
      have hle : seq'.E 0 q ≤
          Submodule.span ℝ (Set.range fun j : Fin m ↦ ((0 : Fin n → ℝ), Pi.single j (1 : ℝ))) := by
        rintro _ ⟨v, hv, rfl⟩
        rw [hE0p, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hv
        obtain ⟨c, rfl⟩ := hv
        have hv1 : (∑ j : Fin m, c j • ((0 : Fin n → ℝ), Pi.single j (1 : ℝ))).1 = 0 := by
          simp [Prod.fst_sum]
        have hfst :
            (fderiv ℝ Φ_xu p (∑ j : Fin m, c j • ((0 : Fin n → ℝ), Pi.single j (1 : ℝ)))).1 =
              0 := by
          have h := DFunLike.congr_fun (hfiber_fd p hp_src)
            (∑ j : Fin m, c j • ((0 : Fin n → ℝ), Pi.single j (1 : ℝ)))
          simpa [hv1, Prod.fst_sum] using h
        obtain ⟨w, hw⟩ : ∃ w, w = fderiv ℝ Φ_xu p
            (∑ j : Fin m, c j • ((0 : Fin n → ℝ), Pi.single j (1 : ℝ))) := ⟨_, rfl⟩
        rw [← hw] at hfst
        change fderiv ℝ Φ_xu p (∑ j : Fin m, c j • ((0 : Fin n → ℝ), Pi.single j (1 : ℝ))) ∈ _
        rw [← hw, Submodule.mem_span_range_iff_exists_fun]
        refine ⟨w.2, Prod.ext ?_ ?_⟩
        · simpa [Prod.fst_sum] using hfst.symm
        · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      have hdim_l : Module.finrank ℝ ↥(seq'.E 0 q) = m := by
        have hinj : Function.Injective ((fderiv ℝ Φ_xu p).toLinearMap.domRestrict (seq.E 0 p)) :=
          fun a b hab ↦ Subtype.ext (hΦxu_inj q hq hab)
        have hrg : LinearMap.range ((fderiv ℝ Φ_xu p).toLinearMap.domRestrict (seq.E 0 p)) =
            seq'.E 0 q := by ext y; simp [seq', p]
        rw [← hrg, ← (LinearEquiv.ofInjective _ hinj).finrank_eq]
        have hsm := hseq.isSmoothDistributionOn_E 0
        rw [hsm.finrank_eq hp_U, hdim0]
      have hdim_r : Module.finrank ℝ ↥(Submodule.span ℝ
          (Set.range fun j : Fin m ↦ ((0 : Fin n → ℝ), Pi.single j (1 : ℝ)))) = m := by
        have hli := (Pi.linearIndependent_single_one (Fin m) ℝ).map'
          (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)) (by ext x; simp)
        change Module.finrank ℝ ↥(Submodule.span ℝ
          (Set.range (⇑(LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)) ∘
            fun j : Fin m ↦ Pi.single j (1 : ℝ)))) = m
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_l, hdim_r])
    · intro k
      obtain ⟨hD_lar, hΔ_sm, hΔ_push, hdimE_succ, hE_succ⟩ := hstep k
      refine ⟨?_, ?_, ?_, hdimE_succ, ?_⟩
      · -- `IsLargestProjectableSubdistOn U' V' P'.f (seq'.E k) (seq'.D k) (seq.dimD k)`
        obtain ⟨hD_proj, hD_le, hD_max⟩ :=
          (isLargestProjectableSubdistOn_iff U V P.f (seq.E k) (seq.D k) (seq.dimD k)).mp hD_lar
        rw [isLargestProjectableSubdistOn_iff]
        refine ⟨?_, fun q hq ↦ Submodule.map_mono (hD_le _ (hU'_symm hq)), ?_⟩
        · obtain ⟨_, _, v, hv_proj, hv_span⟩ :=
            (projectableDistributionOn_iff U V P.f (seq.D k) (seq.dimD k)).mp hD_proj
          rw [projectableDistributionOn_iff]
          refine ⟨hU'_open, hV'_open,
            fun i q ↦ fderiv ℝ Φ_xu (Φ_xu.symm q) (v i (Φ_xu.symm q)),
            fun i ↦ projectableVectorFieldOn_pushforward hΦ_x_cd hΦ_x_cds hΦ_xu_cd hΦ_xu_cds
              hΦ_conj hΦ_f_src hU'_open hV'_open hU'_tgt hV'_tgt hU'_symm hV'_symm
              (fun q hq ↦ (hU'_V' q hq).1) hU'_P' hU_P (hv_proj i),
            fun q hq ↦ ?_⟩
          obtain ⟨hli, hsp⟩ := hv_span (Φ_xu.symm q) (hU'_symm hq)
          have hli' :
              LinearIndependent ℝ (fun i ↦ fderiv ℝ Φ_xu (Φ_xu.symm q) (v i (Φ_xu.symm q))) :=
            hli.map' (fderiv ℝ Φ_xu (Φ_xu.symm q)).toLinearMap
              (LinearMap.ker_eq_bot.mpr (hΦxu_inj q hq))
          refine ⟨hli', ?_⟩
          change (seq.D k (Φ_xu.symm q)).map (fderiv ℝ Φ_xu (Φ_xu.symm q)).toLinearMap = _
          rw [hsp, Submodule.map_span, ← Set.range_comp]
          rfl
        · -- Maximality by pulling back `D''` along `(Φ_x.symm, Φ_xu.symm)`!
          intro U'' V'' D'' d'' hU''_sub hU''_open hV''_sub hV''_open hD''_proj hD''_le q hq
          let U_pb := Φ_xu.source ∩ Φ_xu ⁻¹' U''
          let V_pb := Φ_x.source ∩ Φ_x ⁻¹' V''
          have hU_pb_open : IsOpen U_pb :=
            Φ_xu.continuousOn_toFun.isOpen_inter_preimage Φ_xu.open_source hU''_open
          have hV_pb_open : IsOpen V_pb :=
            Φ_x.continuousOn_toFun.isOpen_inter_preimage Φ_x.open_source hV''_open
          have hU_pb_sub : U_pb ⊆ U := fun p hp ↦ by
            have := hU'_symm (hU''_sub hp.2); rwa [Φ_xu.left_inv hp.1] at this
          have hV_pb_sub : V_pb ⊆ V := fun x hx ↦ by
            have := hV'_symm (hV''_sub hx.2); rwa [Φ_x.left_inv hx.1] at this
          let D_pb : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
            fun p ↦ (D'' (Φ_xu p)).map (fderiv ℝ Φ_xu.symm (Φ_xu p)).toLinearMap
          have hD_pb_proj : ProjectableDistributionOn U_pb V_pb P.f D_pb d'' := by
            obtain ⟨_, _, v'', hv''_proj, hv''_span⟩ :=
              (projectableDistributionOn_iff U'' V'' P'.f D'' d'').mp hD''_proj
            rw [projectableDistributionOn_iff]
            refine ⟨hU_pb_open, hV_pb_open,
              fun i p ↦ fderiv ℝ Φ_xu.symm (Φ_xu p) (v'' i (Φ_xu p)),
              fun i ↦ projectableVectorFieldOn_pushforward (Φ_x := Φ_x.symm) (Φ_xu := Φ_xu.symm)
                hΦ_x_cds hΦ_x_cd hΦ_xu_cds hΦ_xu_cd
                (fun r hr ↦ by
                  have hr_s := Φ_xu.map_target hr
                  have h := hΦ_conj _ hr_s
                  rw [Φ_xu.right_inv hr] at h
                  rw [← h, Φ_x.left_inv (hΦ_f_src _ hr_s)])
                (fun r hr ↦ by
                  have hr_s := Φ_xu.map_target hr
                  have h := hΦ_conj _ hr_s
                  rw [Φ_xu.right_inv hr] at h
                  rw [← h]; exact Φ_x.map_source (hΦ_f_src _ hr_s))
                hU_pb_open hV_pb_open
                (fun p hp ↦ hp.1) (fun x hx ↦ hx.1)
                (fun p hp ↦ hp.2) (fun x hx ↦ hx.2)
                (fun p hp ↦ ⟨hΦ_f_src p hp.1, by
                  rw [Set.mem_preimage, hΦ_conj p hp.1]
                  exact ((projectableVectorFieldOn_iff U'' V'' P'.f (v'' i)).mp
                    (hv''_proj i)).2.choose_spec.2 (Φ_xu p) hp.2 |>.1⟩)
                (fun p hp ↦ hU_P (hU_pb_sub hp)) (fun r hr ↦ hU'_P' (hU''_sub hr))
                (hv''_proj i),
              fun p hp ↦ ?_⟩
            obtain ⟨hli, hsp⟩ := hv''_span (Φ_xu p) hp.2
            have hΦxus_inj : Function.Injective (fderiv ℝ Φ_xu.symm (Φ_xu p)) := by
              have hqt := Φ_xu.map_source hp.1
              have hd := (hΦ_xu_cd.contDiffAt (Φ_xu.open_source.mem_nhds hp.1)).differentiableAt
                (by simp)
              have hds := (hΦ_xu_cds.contDiffAt (Φ_xu.open_target.mem_nhds hqt)).differentiableAt
                (by simp)
              have hR := Φ_xu.fderiv_comp_fderiv_symm hqt (by rwa [Φ_xu.left_inv hp.1]) hds
              intro a b hab
              have h1 := DFunLike.congr_fun hR a
              have h2 := DFunLike.congr_fun hR b
              simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
              rw [← h1, hab, h2]
            refine ⟨hli.map' (fderiv ℝ Φ_xu.symm (Φ_xu p)).toLinearMap
              (LinearMap.ker_eq_bot.mpr hΦxus_inj), ?_⟩
            change (D'' (Φ_xu p)).map (fderiv ℝ Φ_xu.symm (Φ_xu p)).toLinearMap = _
            rw [hsp, Submodule.map_span, ← Set.range_comp]; rfl
          have hD_pb_le : ∀ p ∈ U_pb, D_pb p ≤ seq.E k p := fun p hp ↦ by
            rintro _ ⟨w, hw, rfl⟩
            have hwE := hD''_le (Φ_xu p) hp.2 hw
            obtain ⟨u, hu, hu_eq⟩ := hwE
            have hqt := Φ_xu.map_source hp.1
            have hd := (hΦ_xu_cd.contDiffAt (Φ_xu.open_source.mem_nhds hp.1)).differentiableAt
              (by simp)
            have hds := (hΦ_xu_cds.contDiffAt (Φ_xu.open_target.mem_nhds hqt)).differentiableAt
              (by simp)
            have hL := Φ_xu.fderiv_symm_comp_fderiv hqt (by rwa [Φ_xu.left_inv hp.1]) hds
            rw [Φ_xu.left_inv hp.1] at hu hu_eq
            have h1 := DFunLike.congr_fun hL u
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
              Φ_xu.left_inv hp.1] at h1
            simp only [ContinuousLinearMap.coe_coe] at hu_eq ⊢
            rw [← hu_eq, h1]; exact hu
          have hp_mem : Φ_xu.symm q ∈ U_pb :=
            ⟨Φ_xu.map_target (hU'_tgt (hU''_sub hq)), by
              rw [Set.mem_preimage, Φ_xu.right_inv (hU'_tgt (hU''_sub hq))]
              exact hq⟩
          have hpb_sub := hD_max U_pb V_pb D_pb d'' hU_pb_sub hU_pb_open hV_pb_sub hV_pb_open
            hD_pb_proj hD_pb_le (Φ_xu.symm q) hp_mem
          intro w hw
          have hqt := hU'_tgt (hU''_sub hq)
          have hp := Φ_xu.map_target hqt
          have hd := (hΦ_xu_cd.contDiffAt (Φ_xu.open_source.mem_nhds hp)).differentiableAt (by simp)
          have hds := (hΦ_xu_cds.contDiffAt (Φ_xu.open_target.mem_nhds hqt)).differentiableAt
            (by simp)
          have hR := Φ_xu.fderiv_comp_fderiv_symm hqt hd hds
          have hv_mem : fderiv ℝ Φ_xu.symm q w ∈ seq.D k (Φ_xu.symm q) := by
            apply hpb_sub
            exact ⟨w, by rwa [Φ_xu.right_inv hqt], by rw [Φ_xu.right_inv hqt]; rfl⟩
          refine ⟨fderiv ℝ Φ_xu.symm q w, hv_mem, ?_⟩
          simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hR w
      · -- `IsSmoothDistributionOn V' (seq'.Δ (k + 1)) (seq.dimΔ (k + 1))`
        obtain ⟨_, w, hw_cd, hw_span⟩ :=
          (isSmoothDistributionOn_iff V (seq.Δ (k + 1)) (seq.dimΔ (k + 1))).mp hΔ_sm
        rw [isSmoothDistributionOn_iff]
        refine ⟨hV'_open, fun i z ↦ fderiv ℝ Φ_x (Φ_x.symm z) (w i (Φ_x.symm z)), fun i ↦ ?_,
          fun z hz ↦ ?_⟩
        · have hfd : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ Φ_x (Φ_x.symm z)) V' := by
            have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Φ_x) Φ_x.source := by
              have h := hΦ_x_cd.fderivWithin Φ_x.open_source.uniqueDiffOn (m := ∞) (by simp)
              exact h.congr fun x hx ↦
                (((hΦ_x_cd.contDiffAt (Φ_x.open_source.mem_nhds hx)).differentiableAt
                  (by simp)).fderivWithin (Φ_x.open_source.uniqueDiffWithinAt hx)).symm
            exact h1.comp (hΦ_x_cds.mono hV'_tgt) (fun z hz ↦ Φ_x.map_target (hV'_tgt hz))
          exact hfd.clm_apply ((hw_cd i).comp (hΦ_x_cds.mono hV'_tgt) hV'_symm)
        · obtain ⟨hli, hsp⟩ := hw_span (Φ_x.symm z) (hV'_symm hz)
          refine ⟨hli.map' (fderiv ℝ Φ_x (Φ_x.symm z)).toLinearMap
            (LinearMap.ker_eq_bot.mpr (hΦx_inj z hz)), ?_⟩
          change (seq.Δ (k + 1) (Φ_x.symm z)).map (fderiv ℝ Φ_x (Φ_x.symm z)).toLinearMap = _
          rw [hsp, Submodule.map_span, ← Set.range_comp]; rfl
      · -- `seq'.Δ (k + 1) (P'.f q.1 q.2) = (seq'.D k q).map (d P'.f q)`
        intro q hq
        let p := Φ_xu.symm q
        have hp_src : p ∈ Φ_xu.source := Φ_xu.map_target (hU'_tgt hq)
        have hp_U : p ∈ U := hU'_symm hq
        have hPf_src : P.f p.1 p.2 ∈ Φ_x.source := hΦ_f_src p hp_src
        have hconj_eq : Φ_x (P.f p.1 p.2) = P'.f q.1 q.2 := by
          have h := hΦ_conj p hp_src; rwa [Φ_xu.right_inv (hU'_tgt hq)] at h
        change (seq.Δ (k + 1) (Φ_x.symm (P'.f q.1 q.2))).map
            (fderiv ℝ Φ_x (Φ_x.symm (P'.f q.1 q.2))).toLinearMap =
          ((seq.D k p).map (fderiv ℝ Φ_xu p).toLinearMap).map
            (fderiv ℝ P'.f.uncurry q).toLinearMap
        rw [← hconj_eq, Φ_x.left_inv hPf_src, hΔ_push p hp_U, ← Submodule.map_comp,
          ← Submodule.map_comp]
        have hch := hconj_fd q hq
        congr 1
        exact LinearMap.ext fun v ↦ (DFunLike.congr_fun hch v).symm
      · -- `seq'.E (k + 1) q = comap fst (seq'.Δ (k + 1) q.1)`
        intro q hq
        let p := Φ_xu.symm q
        have hp_src : p ∈ Φ_xu.source := Φ_xu.map_target (hU'_tgt hq)
        have hp_U : p ∈ U := hU'_symm hq
        have hx_src : p.1 ∈ Φ_x.source := hΦ_x_src p hp_src
        have hq1_eq : Φ_x p.1 = q.1 := by
          have h := hΦ_fiber p hp_src
          rw [Φ_xu.right_inv (hU'_tgt hq)] at h
          exact h.symm
        have hqt := hU'_tgt hq
        have hd :=
          (hΦ_xu_cd.contDiffAt (Φ_xu.open_source.mem_nhds hp_src)).differentiableAt (by simp)
        have hds :=
          (hΦ_xu_cds.contDiffAt (Φ_xu.open_target.mem_nhds hqt)).differentiableAt (by simp)
        have hR := Φ_xu.fderiv_comp_fderiv_symm hqt hd hds
        ext w
        simp only [seq', Submodule.mem_map, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.coe_fst', ← hq1_eq, Φ_x.left_inv hx_src]
        constructor
        · rintro ⟨v, hv, rfl⟩
          rw [hE_succ p hp_U] at hv
          refine ⟨v.1, hv, ?_⟩
          exact (DFunLike.congr_fun (hfiber_fd p hp_src) v).symm
        · rintro ⟨dx, hdx, hdx_eq⟩
          let v := fderiv ℝ Φ_xu.symm q w
          have hv_eq : fderiv ℝ Φ_xu p v = w := by
            simpa [v, p, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hR w
          refine ⟨v, ?_, hv_eq⟩
          rw [hE_succ p hp_U]
          have h1 : fderiv ℝ Φ_x p.1 v.1 = w.1 := by
            have h := DFunLike.congr_fun (hfiber_fd p hp_src) v
            simpa [hv_eq] using h.symm
          have hv1_eq : v.1 = dx := hΦx_inj q.1 (hU'_V' q hq).2
            (by rw [← hq1_eq, Φ_x.left_inv hx_src]; exact h1.trans hdx_eq.symm)
          rwa [Submodule.mem_comap, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_fst',
            hv1_eq]
  · -- Kernel intersection rank preservation
    intro k d hker q hq
    let p := Φ_xu.symm q
    have hp_src : p ∈ Φ_xu.source := Φ_xu.map_target (hU'_tgt hq)
    have hp_U : p ∈ U := hU'_symm hq
    have hPf_src : P.f p.1 p.2 ∈ Φ_x.source := hΦ_f_src p hp_src
    have hconj_eq : Φ_x (P.f p.1 p.2) = P'.f q.1 q.2 := by
      have h := hΦ_conj p hp_src; rwa [Φ_xu.right_inv (hU'_tgt hq)] at h
    have hmap_ker : (LinearMap.ker (fderiv ℝ P.f.uncurry p).toLinearMap ⊓ seq.E k p).map
        (fderiv ℝ Φ_xu p).toLinearMap =
        LinearMap.ker (fderiv ℝ P'.f.uncurry q).toLinearMap ⊓ seq'.E k q := by
      ext w
      simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, seq']
      constructor
      · rintro ⟨v, ⟨hvf, hvE⟩, rfl⟩
        refine ⟨?_, v, hvE, rfl⟩
        have h := DFunLike.congr_fun (hconj_fd q hq) v
        simp only [ContinuousLinearMap.comp_apply] at h
        rw [h, hvf, map_zero]
      · rintro ⟨hwf, v, hvE, rfl⟩
        refine ⟨v, ⟨?_, hvE⟩, rfl⟩
        have h := DFunLike.congr_fun (hconj_fd q hq) v
        simp only [ContinuousLinearMap.comp_apply] at h
        rw [hwf] at h
        have hinj_x := hΦx_inj (P'.f q.1 q.2) (hU'_V' q hq).1
        rw [← hconj_eq, Φ_x.left_inv hPf_src] at hinj_x
        exact hinj_x (by rw [← h, map_zero])
    have hinj_res : Function.Injective ((fderiv ℝ Φ_xu p).toLinearMap.domRestrict
        (LinearMap.ker (fderiv ℝ P.f.uncurry p).toLinearMap ⊓ seq.E k p)) :=
      fun a b hab ↦ Subtype.ext (hΦxu_inj q hq hab)
    have hrg : LinearMap.range ((fderiv ℝ Φ_xu p).toLinearMap.domRestrict
        (LinearMap.ker (fderiv ℝ P.f.uncurry p).toLinearMap ⊓ seq.E k p)) =
        LinearMap.ker (fderiv ℝ P'.f.uncurry q).toLinearMap ⊓ seq'.E k q := by
      rw [← hmap_ker]; ext y; simp
    rw [← hrg, ← (LinearEquiv.ofInjective _ hinj_res).finrank_eq]
    exact hker p hp_U

/-- Pushes a `DiscretePlant n m` forward along a local `C^∞` state diffeomorphism `Φ_x` and
fiberwise state-input diffeomorphism `Φ_xu(x, u) = (Φ_x(x), Φ_u(x, u))`. -/
theorem exists_pushedPlant {n m : ℕ}
    (P : DiscretePlant n m)
    (Φ_x : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    (Φ_xu : OpenPartialHomeomorph ((Fin n → ℝ) × (Fin m → ℝ)) ((Fin n → ℝ) × (Fin m → ℝ)))
    (hΦx_cd : ContDiffOn ℝ ∞ Φ_x Φ_x.source)
    (hΦx_cds : ContDiffOn ℝ ∞ Φ_x.symm Φ_x.target)
    (hΦxu_cd : ContDiffOn ℝ ∞ Φ_xu Φ_xu.source)
    (hΦxu_cds : ContDiffOn ℝ ∞ Φ_xu.symm Φ_xu.target)
    (hΦxu_sub_dom : Φ_xu.source ⊆ P.domain)
    (hΦxu_fiber : ∀ p ∈ Φ_xu.source, (Φ_xu p).1 = Φ_x p.1)
    (hΦxu_x_src : ∀ p ∈ Φ_xu.source, p.1 ∈ Φ_x.source)
    (hΦxu_f_src : ∀ p ∈ Φ_xu.source, P.f p.1 p.2 ∈ Φ_x.source) :
    ∃ P' : DiscretePlant n m,
      P'.domain = Φ_xu.target ∧
      ∀ p ∈ Φ_xu.source, Φ_x (P.f p.1 p.2) = P'.f (Φ_xu p).1 (Φ_xu p).2 := by
  let f' : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) :=
    fun x' u' ↦ Φ_x (P.f (Φ_xu.symm (x', u')).1 (Φ_xu.symm (x', u')).2)
  have hf'_cd : ContDiffOn ℝ ∞ f'.uncurry Φ_xu.target := fun q hq ↦ by
    have hp := Φ_xu.map_target hq
    exact ((hΦx_cd.contDiffAt (Φ_x.open_source.mem_nhds (hΦxu_f_src _ hp))).comp q
      ((P.contDiffOn_f.contDiffAt (P.isOpen_domain.mem_nhds (hΦxu_sub_dom hp))).comp q
        (hΦxu_cds.contDiffAt (Φ_xu.open_target.mem_nhds hq)))).contDiffWithinAt
  have hΦxu_symm_fst : ∀ q ∈ Φ_xu.target, (Φ_xu.symm q).1 = Φ_x.symm q.1 := fun q hq ↦ by
    have hp := Φ_xu.map_target hq
    have h1 := hΦxu_fiber _ hp
    rw [Φ_xu.right_inv hq] at h1
    rw [h1, Φ_x.left_inv (hΦxu_x_src _ hp)]
  have hfd_f' : ∀ q ∈ Φ_xu.target,
      fderiv ℝ f'.uncurry q =
        (fderiv ℝ Φ_x (P.f (Φ_xu.symm q).1 (Φ_xu.symm q).2)).comp
          ((fderiv ℝ P.f.uncurry (Φ_xu.symm q)).comp (fderiv ℝ Φ_xu.symm q)) := fun q hq ↦ by
    let p := Φ_xu.symm q
    have hp : p ∈ Φ_xu.source := Φ_xu.map_target hq
    have hΦxs_d := (hΦxu_cds.contDiffAt (Φ_xu.open_target.mem_nhds hq)).differentiableAt (by simp)
    have hΦx_d := (hΦx_cd.contDiffAt (Φ_x.open_source.mem_nhds (hΦxu_f_src p hp))).differentiableAt
      (by simp)
    have hPf_d := (P.contDiffOn_f.contDiffAt
      (P.isOpen_domain.mem_nhds (hΦxu_sub_dom hp))).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun r ↦ Φ_x (P.f.uncurry (Φ_xu.symm r)))
        ((fderiv ℝ Φ_x (P.f p.1 p.2)).comp
          ((fderiv ℝ P.f.uncurry p).comp (fderiv ℝ Φ_xu.symm q))) q :=
      hΦx_d.hasFDerivAt.comp q (hPf_d.hasFDerivAt.comp q hΦxs_d.hasFDerivAt)
    exact hcomp.fderiv
  refine ⟨{
    domain := Φ_xu.target
    isOpen_domain := Φ_xu.open_target
    f := f'
    contDiffOn_f := hf'_cd
    rank_jacU := fun x' u' hq ↦ by
      let q := (x', u')
      let p := Φ_xu.symm q
      have hp : p ∈ Φ_xu.source := Φ_xu.map_target hq
      have hcd_q := hf'_cd.contDiffAt (Φ_xu.open_target.mem_nhds hq)
      have hdu : DifferentiableAt ℝ (fun u'' ↦ f' x' u'') u' := by
        change DifferentiableAt ℝ (f'.uncurry ∘ fun u'' ↦ (x', u'')) u'
        exact (hcd_q.differentiableAt (by simp)).comp u'
          ((differentiableAt_const x').prodMk differentiableAt_id)
      rw [rank_jacU_eq_m_iff_injective hdu]
      have hΦxs_d := (hΦxu_cds.contDiffAt (Φ_xu.open_target.mem_nhds hq)).differentiableAt (by simp)
      have hΦx_d := (hΦx_cd.contDiffAt
        (Φ_x.open_source.mem_nhds (hΦxu_f_src p hp))).differentiableAt (by simp)
      have hPf_d := (P.contDiffOn_f.contDiffAt
        (P.isOpen_domain.mem_nhds (hΦxu_sub_dom hp))).differentiableAt (by simp)
      have hfd_u : fderiv ℝ (fun u'' ↦ f' x' u'') u' =
          (fderiv ℝ f'.uncurry q).comp
            ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ _)) := by
        have h : HasFDerivAt (f'.uncurry ∘ fun u'' ↦ (x', u'')) _ u' :=
          (hcd_q.differentiableAt (by simp)).hasFDerivAt.comp u'
            ((hasFDerivAt_const (𝕜 := ℝ) x' u').prodMk (hasFDerivAt_id u'))
        exact h.fderiv
      have hΦx_inj : Function.Injective (fderiv ℝ Φ_x (P.f p.1 p.2)) := by
        have hL := Φ_x.fderiv_symm_comp_fderiv (Φ_x.map_source (hΦxu_f_src p hp))
          (by rwa [Φ_x.left_inv (hΦxu_f_src p hp)])
          ((hΦx_cds.contDiffAt (Φ_x.open_target.mem_nhds
            (Φ_x.map_source (hΦxu_f_src p hp)))).differentiableAt (by simp))
        rw [Φ_x.left_inv (hΦxu_f_src p hp)] at hL
        intro a b hab
        have h1 := DFunLike.congr_fun hL a; have h2 := DFunLike.congr_fun hL b
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [← h1, hab, h2]
      have hΦxus_inj : Function.Injective (fderiv ℝ Φ_xu.symm q) := by
        have hR := Φ_xu.fderiv_comp_fderiv_symm hq
          ((hΦxu_cd.contDiffAt (Φ_xu.open_source.mem_nhds hp)).differentiableAt (by simp)) hΦxs_d
        intro a b hab
        have h1 := DFunLike.congr_fun hR a; have h2 := DFunLike.congr_fun hR b
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [← h1, hab, h2]
      have hq1_tgt : q.1 ∈ Φ_x.target := by
        have h1 := hΦxu_fiber p hp; rw [Φ_xu.right_inv hq] at h1
        rw [h1]; exact Φ_x.map_source (hΦxu_x_src p hp)
      have hfst0 : ∀ du : Fin m → ℝ, (fderiv ℝ Φ_xu.symm q (0, du)).1 = 0 := fun du ↦ by
        have h1 : HasFDerivAt (Prod.fst ∘ Φ_xu.symm)
            ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ Φ_xu.symm q)) q :=
          hasFDerivAt_fst.comp q hΦxs_d.hasFDerivAt
        have h2 : HasFDerivAt (Φ_x.symm ∘ Prod.fst)
            ((fderiv ℝ Φ_x.symm q.1).comp (ContinuousLinearMap.fst ℝ _ _)) q :=
          ((hΦx_cds.contDiffAt (Φ_x.open_target.mem_nhds hq1_tgt)).differentiableAt
            (by simp)).hasFDerivAt.comp q hasFDerivAt_fst
        have hev : (Prod.fst ∘ Φ_xu.symm) =ᶠ[𝓝 q] (Φ_x.symm ∘ Prod.fst) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Φ_xu.target, Φ_xu.open_target.mem_nhds hq, hΦxu_symm_fst⟩
        have h := DFunLike.congr_fun ((h1.congr_of_eventuallyEq hev.symm).unique h2) (0, du)
        simpa using h
      have hP_du : DifferentiableAt ℝ (fun u ↦ P.f p.1 u) p.2 := by
        change DifferentiableAt ℝ (P.f.uncurry ∘ fun u ↦ (p.1, u)) p.2
        exact hPf_d.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
      have hP_inj := (rank_jacU_eq_m_iff_injective hP_du).mp (P.rank_jacU p.1 p.2 (hΦxu_sub_dom hp))
      have hP_fdu : HasFDerivAt (fun u ↦ P.f p.1 u)
          ((fderiv ℝ P.f.uncurry p).comp
            ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ _))) p.2 := by
        change HasFDerivAt (P.f.uncurry ∘ fun u ↦ (p.1, u)) _ p.2
        exact hPf_d.hasFDerivAt.comp p.2
          ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
      intro a b hab
      rw [hfd_u, hfd_f' q hq] at hab
      have h1 : fderiv ℝ P.f.uncurry p (fderiv ℝ Φ_xu.symm q (0, a)) =
          fderiv ℝ P.f.uncurry p (fderiv ℝ Φ_xu.symm q (0, b)) := hΦx_inj hab
      have ha_eq : ((0 : Fin n → ℝ), (fderiv ℝ Φ_xu.symm q (0, a)).2) =
          fderiv ℝ Φ_xu.symm q (0, a) := Prod.ext (hfst0 a).symm rfl
      have hb_eq : ((0 : Fin n → ℝ), (fderiv ℝ Φ_xu.symm q (0, b)).2) =
          fderiv ℝ Φ_xu.symm q (0, b) := Prod.ext (hfst0 b).symm rfl
      have h2 : fderiv ℝ (fun u ↦ P.f p.1 u) p.2 (fderiv ℝ Φ_xu.symm q (0, a)).2 =
          fderiv ℝ (fun u ↦ P.f p.1 u) p.2 (fderiv ℝ Φ_xu.symm q (0, b)).2 := by
        rw [hP_fdu.fderiv]
        change fderiv ℝ P.f.uncurry p (0, (fderiv ℝ Φ_xu.symm q (0, a)).2) =
          fderiv ℝ P.f.uncurry p (0, (fderiv ℝ Φ_xu.symm q (0, b)).2)
        rw [ha_eq, hb_eq]; exact h1
      have h4 : fderiv ℝ Φ_xu.symm q (0, a) = fderiv ℝ Φ_xu.symm q (0, b) :=
        Prod.ext ((hfst0 a).trans (hfst0 b).symm) (hP_inj h2)
      exact congrArg Prod.snd (hΦxus_inj h4)
    rank_jacXU := fun x' u' hq ↦ by
      let q := (x', u')
      let p := Φ_xu.symm q
      have hp : p ∈ Φ_xu.source := Φ_xu.map_target hq
      have hcd_q := hf'_cd.contDiffAt (Φ_xu.open_target.mem_nhds hq)
      rw [rank_jacXU_eq_n_iff_surjective (hcd_q.differentiableAt (by simp)), hfd_f' q hq]
      have hΦxs_d := (hΦxu_cds.contDiffAt (Φ_xu.open_target.mem_nhds hq)).differentiableAt (by simp)
      have hΦx_d := (hΦx_cd.contDiffAt
        (Φ_x.open_source.mem_nhds (hΦxu_f_src p hp))).differentiableAt (by simp)
      have hPf_d := (P.contDiffOn_f.contDiffAt
        (P.isOpen_domain.mem_nhds (hΦxu_sub_dom hp))).differentiableAt (by simp)
      have hΦx_surj : Function.Surjective (fderiv ℝ Φ_x (P.f p.1 p.2)) := by
        have hR := Φ_x.fderiv_comp_fderiv_symm (Φ_x.map_source (hΦxu_f_src p hp))
          (by rwa [Φ_x.left_inv (hΦxu_f_src p hp)])
          ((hΦx_cds.contDiffAt (Φ_x.open_target.mem_nhds
            (Φ_x.map_source (hΦxu_f_src p hp)))).differentiableAt (by simp))
        rw [Φ_x.left_inv (hΦxu_f_src p hp)] at hR
        exact fun w ↦ ⟨_, DFunLike.congr_fun hR w⟩
      have hΦxus_surj : Function.Surjective (fderiv ℝ Φ_xu.symm q) := by
        have hL := Φ_xu.fderiv_symm_comp_fderiv hq
          ((hΦxu_cd.contDiffAt (Φ_xu.open_source.mem_nhds hp)).differentiableAt (by simp)) hΦxs_d
        exact fun w ↦ ⟨_, DFunLike.congr_fun hL w⟩
      have hP_surj := (rank_jacXU_eq_n_iff_surjective hPf_d).mp
        (P.rank_jacXU p.1 p.2 (hΦxu_sub_dom hp))
      exact hΦx_surj.comp (hP_surj.comp hΦxus_surj)
  }, rfl, fun p hp ↦ by simp only [f', Prod.mk.eta, Φ_xu.left_inv hp]⟩

end PaperLib.Dynamics.DiscreteTime
