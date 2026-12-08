/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.YauContinuity
public import PaperLib.Geometry.ComplexGeometricAnalysis.YauThirdOrder

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Harmonic

/-!
# Closedness of the Continuity Path and Proof of Yau's Calabi Conjecture

This module completes the pure-proof under standard Lean axioms of Yau's solution of the Calabi
conjecture
(`yau_calabi_prescribed_ricciForm_proof`):

1. **Integral constant bound** (`abs_const_le_of_mongeAmpere_eq`): from
   `(σ + i∂∂̄ φ)^n = e^{G + c} σ^n` and `|G| ≤ M_G` on a compact Kähler manifold, proves
   `|c| ≤ M_G` by integrating against the complex manifold orientation.
2. **General holomorphic local transitions** (`exists_local_holo_transition`): builds a local
   holomorphic transition map with invertible complex Jacobian between any two holomorphic local
   diffeomorphisms meeting at a point.
3. **Closedness of the continuity path** (`isClosed_mongeAmpereContinuitySet_Icc`,
   `exists_mongeAmpere_solution`): combines Yau's global `C^{2,α}` a priori bound
   (`yau_c2_holder_bound`), Arzelà–Ascoli compactness (`ManifoldCkHolder.exists_subseq_tendsto_Ck`),
   and smooth nonlinear elliptic bootstrap (`contMDiff_of_mongeAmpere_holder`) with openness
   (`isOpen_mongeAmpereContinuitySet`) to reach `t = 1`.
4. **Existence and uniqueness for prescribed Ricci form** (`yau_calabi_prescribed_ricciForm_proof`):
   handles both `n = 0` and `n ≥ 1`, using the global `i∂∂̄`-lemma, the Ricci–volume identity,
   the Kähler trace–Laplacian identity, and Calabi uniqueness.
-/

public section
noncomputable section

open Bundle FiberBundle Filter Finset Matrix Metric Set TopologicalSpace Topology
open scoped ComplexOrder ContDiff Manifold NNReal TauCeti.ComplexManifold

namespace TauCeti

section ClosednessAndYauProof

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-! ### Part 1: Integral constant bound -/

/-- If `(σ + i∂∂̄ φ)^n = e^{G + c} σ^n` on a compact Kähler manifold of complex dimension `n ≥ 1`
and `|G x| ≤ M_G` everywhere, then `|c| ≤ M_G`. -/
theorem abs_const_le_of_mongeAmpere_eq [T2Space M] [CompactSpace M] [Nonempty M]
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (φ G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {M_G c : ℝ}
    (hMG : ∀ x : M, |G x| ≤ M_G)
    (hvol : ∀ x : M, ((σ.perturbedForm φ).wedgePow n).1 x =
      Real.exp (G x + c) • (σ.wedgePow n).1 x) :
    |c| ≤ M_G := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : NeZero (2 * n) := ⟨by omega⟩
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  have hσ_pos : ∀ (x : M) (b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x)),
      b.orientation = o.orientationAt x → 0 < (σ.wedgePow n).1 x b := by
    intro x b hb
    dsimp only [o] at hb
    rw [← hσ.tames.volumeOrientation_eq_complexManifoldOrientation hn,
      hσ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b,
      SmoothTwoForm.volumeForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hb
    have hfac : (0 : ℝ) < (n.factorial : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
    rw [← SmoothForm.wedgePow_apply] at hb
    exact pos_of_mul_pos_right hb hfac.le
  have hI_eq : integralTopForm o ((σ.perturbedForm φ).wedgePow n).1 =
      integralTopForm o (σ.wedgePow n).1 :=
    integralTopForm_perturbedForm_wedgePow_eq hn hn1 hσ φ
  have hI_pos : 0 < integralTopForm o (σ.wedgePow n).1 := hσ.mongeAmpereVolume_pos hn hn1
  have hlow : c ≤ M_G := by
    let α₁ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) := (-Real.exp (c - M_G)) • (σ.wedgePow n)
    have hnn : 0 ≤ integralTopForm o (((σ.perturbedForm φ).wedgePow n).1 + α₁.1) := by
      refine integralTopForm_nonneg o fun x b hb ↦ ?_
      change ((σ.perturbedForm φ).wedgePow n).1 x b +
        (-Real.exp (c - M_G)) * (σ.wedgePow n).1 x b ≥ 0
      rw [hvol x, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hGx : -M_G ≤ G x := (abs_le.mp (hMG x)).1
      have hexp : Real.exp (c - M_G) ≤ Real.exp (G x + c) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [hσ_pos x b hb]
    have hadd := integralTopForm_add_of_compactSpace o
      (((σ.perturbedForm φ).wedgePow n).isSmoothForm.of_le bot_le)
      (α₁.isSmoothForm.of_le bot_le)
    have hsm : integralTopForm o α₁.1 =
        (-Real.exp (c - M_G)) * integralTopForm o (σ.wedgePow n).1 :=
      integralTopForm_smul o (-Real.exp (c - M_G)) (σ.wedgePow n).1
    rw [hadd, hI_eq, hsm] at hnn
    have hle1 : Real.exp (c - M_G) ≤ 1 := by nlinarith
    have hexp0 : Real.exp (c - M_G) ≤ Real.exp 0 := by simpa only [Real.exp_zero] using hle1
    linarith [Real.exp_le_exp.mp hexp0]
  have hhigh : -M_G ≤ c := by
    let α₂ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) := Real.exp (c + M_G) • (σ.wedgePow n)
    let β₂ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) := (-1 : ℝ) • ((σ.perturbedForm φ).wedgePow n)
    have hnn : 0 ≤ integralTopForm o (α₂.1 + β₂.1) := by
      refine integralTopForm_nonneg o fun x b hb ↦ ?_
      change Real.exp (c + M_G) * (σ.wedgePow n).1 x b +
        (-1 : ℝ) * ((σ.perturbedForm φ).wedgePow n).1 x b ≥ 0
      rw [hvol x, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hGx : G x ≤ M_G := (abs_le.mp (hMG x)).2
      have hexp : Real.exp (G x + c) ≤ Real.exp (c + M_G) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [hσ_pos x b hb]
    have hadd := integralTopForm_add_of_compactSpace o
      (α₂.isSmoothForm.of_le bot_le) (β₂.isSmoothForm.of_le bot_le)
    have hsm1 : integralTopForm o α₂.1 =
        Real.exp (c + M_G) * integralTopForm o (σ.wedgePow n).1 :=
      integralTopForm_smul o (Real.exp (c + M_G)) (σ.wedgePow n).1
    have hsm2 : integralTopForm o β₂.1 =
        (-1 : ℝ) * integralTopForm o ((σ.perturbedForm φ).wedgePow n).1 :=
      integralTopForm_smul o (-1 : ℝ) ((σ.perturbedForm φ).wedgePow n).1
    rw [hadd, hsm1, hsm2, hI_eq] at hnn
    have hge1 : 1 ≤ Real.exp (c + M_G) := by nlinarith
    have hexp0 : Real.exp 0 ≤ Real.exp (c + M_G) := by simpa only [Real.exp_zero] using hge1
    linarith [Real.exp_le_exp.mp hexp0]
  exact abs_le.mpr ⟨hhigh, hlow⟩

/-! ### Part 2: General holomorphic local transition maps -/

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma exists_local_holo_transition_step {n : ℕ}
    {U₁ U₂ : Opens (Fin n → ℂ)} {ψ₁ : U₁ → M} {ψ₂ : U₂ → M}
    (hψ₁ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ ψ₁)
    (hψ₂ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ ψ₂)
    {z₁ : U₁} {z₂ : U₂} (hpt : ψ₁ z₁ = ψ₂ z₂) :
    ∃ (V : Opens (Fin n → ℂ)) (hV_sub : (V : Set (Fin n → ℂ)) ⊆ U₁)
      (hz₁ : z₁.1 ∈ V) (Φ : V → U₂),
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ ∧
      (∀ y : V, ψ₂ (Φ y) = ψ₁ ⟨y.1, hV_sub y.2⟩) ∧
      (∀ y : V, Φ y = (hψ₂ z₂).localInverse (ψ₁ ⟨y.1, hV_sub y.2⟩)) ∧
      Φ ⟨z₁.1, hz₁⟩ = z₂ ∧
      ContDiffAt ℂ ∞ (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))) z₁.1 := by
  let inv := (hψ₂ z₂).localInverse
  let V_sub : Set U₁ := ψ₁ ⁻¹' inv.source
  have hV_sub_open : IsOpen V_sub :=
    (hψ₂ z₂).localInverse_open_source.preimage hψ₁.contMDiff.continuous
  let V : Opens (Fin n → ℂ) := ⟨Subtype.val '' V_sub, U₁.isOpen.isOpenMap_subtype_val _ hV_sub_open⟩
  have hV_sub : (V : Set (Fin n → ℂ)) ⊆ U₁ := by rintro y ⟨u, _, rfl⟩; exact u.2
  have hz₁ : z₁.1 ∈ V := by
    refine ⟨z₁, ?_, rfl⟩
    change ψ₁ z₁ ∈ inv.source
    rw [hpt]
    exact (hψ₂ z₂).localInverse_mem_source
  let inc : V → U₁ := fun y ↦ ⟨y.1, hV_sub y.2⟩
  have hinc_cd : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ inc := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    exact contMDiff_subtype_val
  let Φ : V → U₂ := fun y ↦ inv (ψ₁ (inc y))
  have hΦ_maps : ∀ y : V, ψ₁ (inc y) ∈ inv.source := fun y ↦ by
    rcases y.2 with ⟨u, hu, huy⟩
    have hu_eq : inc y = u := Subtype.ext huy.symm
    rw [hu_eq]; exact hu
  have hΦ_cd : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ := fun y ↦
    ((hψ₂ z₂).contMDiffOn_localInverse.contMDiffAt
      ((hψ₂ z₂).localInverse_open_source.mem_nhds (hΦ_maps y))).comp y
      ((hψ₁.contMDiff.comp hinc_cd) y)
  have hΦ_chart : ∀ y : V, ψ₂ (Φ y) = ψ₁ (inc y) := fun y ↦
    (hψ₂ z₂).localInverse_right_inv (hΦ_maps y)
  have hΦ_z : Φ ⟨z₁.1, hz₁⟩ = z₂ := by
    dsimp only [Φ, inc]
    have hz_eq : (⟨z₁.1, hV_sub hz₁⟩ : U₁) = z₁ := Subtype.ext rfl
    rw [hz_eq, hpt]
    exact (hψ₂ z₂).localInverse_left_inv (hψ₂ z₂).localInverse_mem_target
  have hcd_ext :
      ContDiffAt ℂ ∞ (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))) z₁.1 := by
    have hsub : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
        (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ)) ∘ Subtype.val)
        ⟨z₁.1, hz₁⟩ := by
      have hval := ((contMDiff_subtype_val (U := U₂)).comp hΦ_cd).contMDiffAt (x := ⟨z₁.1, hz₁⟩)
      simpa only [Function.comp_def, extZero_coe] using hval
    have hopen := ((contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ, Fin n → ℂ))
      (I' := 𝓘(ℂ, Fin n → ℂ)) (n := ∞)).liftPropAt_iff_comp_subtype_val (U := V)
      (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))) ⟨z₁.1, hz₁⟩).2 hsub
    exact contMDiffAt_iff_contDiffAt.mp hopen
  exact ⟨V, hV_sub, hz₁, Φ, hΦ_cd, hΦ_chart, fun _ ↦ rfl, hΦ_z, hcd_ext⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Given any two holomorphic local diffeomorphisms `ψ₁ : U₁ → M` and `ψ₂ : U₂ → M` with
`ψ₁ z₁ = ψ₂ z₂`, there is a local holomorphic transition map `Φ : V → U₂` around `z₁` satisfying
`ψ₂ ∘ Φ = ψ₁`, `Φ z₁ = z₂`, and `IsUnit (holoJac Φ z₁).det`. -/
private lemma exists_local_holo_transition {n : ℕ}
    {U₁ U₂ : Opens (Fin n → ℂ)} {ψ₁ : U₁ → M} {ψ₂ : U₂ → M}
    (hψ₁ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ ψ₁)
    (hψ₂ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ ψ₂)
    {z₁ : U₁} {z₂ : U₂} (hpt : ψ₁ z₁ = ψ₂ z₂) :
    ∃ (V : Opens (Fin n → ℂ)) (hV_sub : (V : Set (Fin n → ℂ)) ⊆ U₁)
      (hz₁ : z₁.1 ∈ V) (Φ : V → U₂),
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ ∧
      (∀ y : V, ψ₂ (Φ y) = ψ₁ ⟨y.1, hV_sub y.2⟩) ∧
      Φ ⟨z₁.1, hz₁⟩ = z₂ ∧
      ContDiffAt ℂ ∞ (extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))) z₁.1 ∧
      IsUnit (holoJac Φ ⟨z₁.1, hz₁⟩).det := by
  obtain ⟨V, hV_sub, hz₁, Φ, hΦ_cd, hΦ_chart, _, hΦ_z, hcd_Φ⟩ :=
    exists_local_holo_transition_step hψ₁ hψ₂ hpt
  obtain ⟨W, hW_sub, hz₂, Ψ, _, _, hΨ_inv, _, hcd_Ψ⟩ :=
    exists_local_holo_transition_step hψ₂ hψ₁ hpt.symm
  let Φext : (Fin n → ℂ) → (Fin n → ℂ) := extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))
  let Ψext : (Fin n → ℂ) → (Fin n → ℂ) := extZero (F := Fin n → ℂ) (fun y : W ↦ (Ψ y : Fin n → ℂ))
  have hΦext_z : Φext z₁.1 = z₂.1 := by
    dsimp only [Φext]
    rw [extZero_of_mem _ hz₁, hΦ_z]
  have hcomp_ev : (Ψext ∘ Φext) =ᶠ[𝓝 z₁.1] id := by
    have hV_nhds : (V : Set (Fin n → ℂ)) ∈ 𝓝 z₁.1 := V.isOpen.mem_nhds hz₁
    have hW_nhds : Φext ⁻¹' (W : Set (Fin n → ℂ)) ∈ 𝓝 z₁.1 :=
      (hcd_Φ.continuousAt.preimage_mem_nhds (by
        change (W : Set (Fin n → ℂ)) ∈ 𝓝 (Φext z₁.1)
        rw [hΦext_z]; exact W.isOpen.mem_nhds hz₂))
    have htgt_open : IsOpen (Subtype.val '' (hψ₁ z₁).localInverse.target) :=
      U₁.isOpen.isOpenMap_subtype_val _ (hψ₁ z₁).localInverse.open_target
    have htgt_nhds : Subtype.val '' (hψ₁ z₁).localInverse.target ∈ 𝓝 z₁.1 :=
      htgt_open.mem_nhds ⟨z₁, (hψ₁ z₁).localInverse_mem_target, rfl⟩
    filter_upwards [hV_nhds, hW_nhds, htgt_nhds] with y hyV hyW hytgt
    change Ψext (Φext y) = y
    have hΦy : Φext y = (Φ ⟨y, hyV⟩).1 := extZero_of_mem _ hyV
    have hΦy_W : (Φ ⟨y, hyV⟩).1 ∈ W := hΦy ▸ hyW
    dsimp only [Ψext]
    rw [hΦy, extZero_of_mem _ hΦy_W]
    have hsub_eq : (⟨(Φ ⟨y, hyV⟩).1, hW_sub hΦy_W⟩ : U₂) = Φ ⟨y, hyV⟩ := Subtype.ext rfl
    rw [hΨ_inv ⟨(Φ ⟨y, hyV⟩).1, hΦy_W⟩, hsub_eq, hΦ_chart ⟨y, hyV⟩]
    rcases hytgt with ⟨u, hu_tgt, huy⟩
    have hu_eq : (⟨y, hV_sub hyV⟩ : U₁) = u := Subtype.ext huy.symm
    rw [hu_eq, (hψ₁ z₁).localInverse_left_inv hu_tgt]
    exact huy
  have hdiff1 : DifferentiableAt ℂ Φext z₁.1 := hcd_Φ.differentiableAt (by simp)
  have hdiff2 : DifferentiableAt ℂ Ψext (Φext z₁.1) := by
    rw [hΦext_z]; exact hcd_Ψ.differentiableAt (by simp)
  have hcomp_deriv :
      (fderiv ℝ Ψext z₂.1).comp (fderiv ℝ Φext z₁.1) = ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
    rw [← hΦext_z, ← fderiv_comp z₁.1 (hdiff2.restrictScalars ℝ) (hdiff1.restrictScalars ℝ),
      hcomp_ev.fderiv_eq, fderiv_id]
  have h2C : ∀ v : Fin n → ℂ,
      fderiv ℝ Ψext z₂.1 v = ∑ r : Fin n, (v r) • fderiv ℝ Ψext z₂.1 (stdReVec r) := fun v ↦ by
    have hlin : fderiv ℝ Ψext z₂.1 = (fderiv ℂ Ψext z₂.1).restrictScalars ℝ :=
      ((hcd_Ψ.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hlin]
    have hv : v = ∑ r : Fin n, (v r) • stdReVec r := by ext i; simp [Finset.sum_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul]
  let J₁ : Matrix (Fin n) (Fin n) ℂ := holoJac Φ ⟨z₁.1, hz₁⟩
  let J₂ : Matrix (Fin n) (Fin n) ℂ := holoJac Ψ ⟨z₂.1, hz₂⟩
  have hmul : J₂ * J₁ = 1 := by
    ext i a
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hstep := congrArg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) ↦ L (stdReVec a) i) hcomp_deriv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hstep
    rw [h2C (fderiv ℝ Φext z₁.1 (stdReVec a))] at hstep
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hstep
    have hsum_eq : ∑ r : Fin n, J₂ i r * J₁ r a =
        ∑ r : Fin n, fderiv ℝ Φext z₁.1 (stdReVec a) r *
          fderiv ℝ Ψext z₂.1 (stdReVec r) i := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [J₁, J₂, Φext, Ψext]
      rw [holoJac_apply, holoJac_apply, mul_comm]
    rw [hsum_eq, hstep]
    by_cases hia : i = a <;> simp [hia]
  have hunit : IsUnit J₁.det := by
    have hdet : J₂.det * J₁.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hdet; exact zero_ne_one hdet
  exact ⟨V, hV_sub, hz₁, Φ, hΦ_cd, hΦ_chart, hΦ_z, hcd_Φ, hunit⟩

private lemma hermMat_mpullback_transition {n : ℕ}
    {U₁ U₂ : Opens (Fin n → ℂ)} {ψ₁ : U₁ → M} {ψ₂ : U₂ → M}
    (hψ₁ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ ψ₁)
    (hψ₂ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ ψ₂)
    {z₁ : U₁} {z₂ : U₂}
    {V : Opens (Fin n → ℂ)} (hV_sub : (V : Set (Fin n → ℂ)) ⊆ U₁) (hz₁ : z₁.1 ∈ V)
    {Φ : V → U₂} (hΦ_cd : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ)
    (hΦ_chart : ∀ y : V, ψ₂ (Φ y) = ψ₁ ⟨y.1, hV_sub y.2⟩) (hΦ_z : Φ ⟨z₁.1, hz₁⟩ = z₂)
    {η : SmoothTwoForm 𝓘(ℝ, E) M} (hη : η.IsKahlerForm E) :
    hermMat (SmoothForm.mpullback ψ₁ (hψ₁.restrictScalars ℝ).contMDiff η) z₁ =
      (holoJac Φ ⟨z₁.1, hz₁⟩)ᴴ *
        hermMat (SmoothForm.mpullback ψ₂ (hψ₂.restrictScalars ℝ).contMDiff η) z₂ *
        holoJac Φ ⟨z₁.1, hz₁⟩ := by
  have hη₁ := hη.mpullback_of_isLocalDiffeomorph hψ₁
  have hη₂ := hη.mpullback_of_isLocalDiffeomorph hψ₂
  have h1 := hermMat_mpullback_holo hΦ_cd hη₂.invariant ⟨z₁.1, hz₁⟩
  rw [hΦ_z] at h1
  let inc : V → U₁ := fun y ↦ ⟨y.1, hV_sub y.2⟩
  have hinc_cd : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ inc := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]; exact contMDiff_subtype_val
  have hcomp_form : SmoothForm.mpullback Φ (by simpa using hΦ_cd.restrictScalars ℝ)
        (SmoothForm.mpullback ψ₂ (hψ₂.restrictScalars ℝ).contMDiff η) =
      SmoothForm.mpullback inc (by simpa using hinc_cd.restrictScalars ℝ)
        (SmoothForm.mpullback ψ₁ (hψ₁.restrictScalars ℝ).contMDiff η) := by
    rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp,
      ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
    have hfn : ψ₂ ∘ Φ = ψ₁ ∘ inc := funext hΦ_chart
    simp only [hfn]
  have h2 := hermMat_mpullback_holo hinc_cd hη₁.invariant ⟨z₁.1, hz₁⟩
  have hJ_inc : holoJac inc ⟨z₁.1, hz₁⟩ = 1 := by
    ext r a
    rw [holoJac_apply, Matrix.one_apply]
    have hev_id : extZero (F := Fin n → ℂ) (fun y : V ↦ (inc y : Fin n → ℂ)) =ᶠ[𝓝 z₁.1] id := by
      filter_upwards [V.isOpen.mem_nhds hz₁] with y hy; exact extZero_of_mem _ hy
    rw [hev_id.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, stdReVec_apply]
  have hinc_z : inc ⟨z₁.1, hz₁⟩ = z₁ := Subtype.ext rfl
  rw [hcomp_form, h2, hJ_inc, hinc_z, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] at h1
  exact h1

/-! ### Part 3: Convergence of chart Wirtinger Hessians under `C²` chart convergence -/

private lemma wirtHess_finset_sum_eq {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℂ) → ℝ) {z : Fin n → ℂ} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) :
    wirtHess (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, wirtHess (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wirtHess_zero]
  | insert a s ha ih =>
    have hfun : (fun w ↦ ∑ i ∈ insert a s, f i w) = (fun w ↦ f a w + ∑ i ∈ s, f i w) :=
      funext fun w ↦ Finset.sum_insert ha
    have hfa : ContDiffAt ℝ 2 (f a) z := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ 2 (fun w ↦ ∑ i ∈ s, f i w) z :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, Finset.sum_insert ha, wirtHess_add hfa hfs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma wirtHess_manifoldCkHolder_eq_sum [T2Space M]
    {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) (hn : Module.finrank ℂ E = n)
    {α : ℝ≥0} (u : TauCeti.Manifold.ManifoldCkHolder 2 A α)
    (j : Fin A.count) (z : atlasHoloDom A hn j) :
    wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
      u (atlasHoloChart A hn j y))) z.1 =
      ∑ k : Fin A.count, wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
        A.pushforward k (u.chart k : _ → ℝ) (atlasHoloChart A hn j y))) z.1 := by
  let g_piece (k : Fin A.count) : (Fin n → ℂ) → ℝ :=
    extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
      A.pushforward k (u.chart k : _ → ℝ) (atlasHoloChart A hn j y))
  have hg_cd (k : Fin A.count) : ContDiffAt ℝ 2 (g_piece k) z.1 := by
    have hpush : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (A.pushforward k (u.chart k : _ → ℝ)) :=
      A.pushforward_contMDiff (by simp) k (A.isCompact_chartSupport k)
        ((A.chartSupport_subset_chartBall k).trans
          ((A.chartBall_subset_chartBall2 k).trans (A.chartBall2_subset_chartBall3 k)))
        (u.chart k).contDiff (fun w hw ↦ u.chart_eq_zero_of_notMem k hw)
    exact contDiffAt_extZero_of_contMDiffAt ((hpush.comp
      (((atlasHoloChart_isLocalDiffeomorph A hn j).restrictScalars ℝ).contMDiff.of_le
        (by simp))).contMDiffAt)
  have hsum_ev :
      extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦ u (atlasHoloChart A hn j y)) =ᶠ[𝓝 z.1]
        fun y ↦ ∑ k : Fin A.count, g_piece k y := by
    filter_upwards [(atlasHoloDom A hn j).isOpen.mem_nhds z.2] with y hy
    rw [extZero_of_mem _ hy]
    have hreas := congrFun (A.reassemble_loc (u : M → ℝ)).symm (atlasHoloChart A hn j ⟨y, hy⟩)
    rw [hreas, A.reassemble_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g_piece]
    rw [extZero_of_mem _ hy]
    have hloc : (u.chart k : _ → ℝ) = A.loc (u : M → ℝ) k := funext (u.chart_apply_eq_loc k)
    rw [hloc]
  rw [wirtHess_congr_of_eventuallyEq hsum_ev,
    wirtHess_finset_sum_eq Finset.univ g_piece (fun k _ ↦ hg_cd k)]

private lemma tendsto_wirtHess_of_tendsto_charts [T2Space M]
    {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) (hn : Module.finrank ℂ E = n)
    {α : ℝ≥0}
    {u : ℕ → TauCeti.Manifold.ManifoldCkHolder 2 A α}
    {w : TauCeti.Manifold.ManifoldCkHolder 2 A α}
    (htend : ∀ k : Fin A.count,
      Tendsto (fun m ↦ ((u m).chart k).iteratedFDeriv ⟨2, by omega⟩) atTop
        (𝓝 ((w.chart k).iteratedFDeriv ⟨2, by omega⟩)))
    (j : Fin A.count) (z : atlasHoloDom A hn j) :
    Tendsto
      (fun m ↦ wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
        u m (atlasHoloChart A hn j y))) z.1)
      atTop
      (𝓝 (wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
        w (atlasHoloChart A hn j y))) z.1)) := by
  have heq_u (m : ℕ) := wirtHess_manifoldCkHolder_eq_sum A hn (u m) j z
  have heq_w := wirtHess_manifoldCkHolder_eq_sum A hn w j z
  simp_rw [heq_u]
  rw [heq_w]
  suffices hpiece : ∀ k : Fin A.count,
      Tendsto (fun m ↦ wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
        A.pushforward k ((u m).chart k : _ → ℝ) (atlasHoloChart A hn j y))) z.1) atTop
        (𝓝 (wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
          A.pushforward k (w.chart k : _ → ℝ) (atlasHoloChart A hn j y))) z.1)) by
    have hsum : ∀ s : Finset (Fin A.count),
        Tendsto (fun m ↦ ∑ k ∈ s, wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
          A.pushforward k ((u m).chart k : _ → ℝ) (atlasHoloChart A hn j y))) z.1) atTop
          (𝓝 (∑ k ∈ s, wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
            A.pushforward k (w.chart k : _ → ℝ) (atlasHoloChart A hn j y))) z.1)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simpa only [Finset.sum_insert ha] using (hpiece a).add ih
    exact hsum Finset.univ
  intro k
  let x₀ : M := atlasHoloChart A hn j z
  by_cases hx₀_k : x₀ ∈ A.chartOpen2 k
  · let y₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := A.chartCoord k x₀
    let w₀ : atlasHoloDom A hn k :=
      ⟨(atlasHoloEquiv E hn).symm y₀, by
        rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
        exact A.chartCoord_mem_chartBall2 k hx₀_k⟩
    have hzw : atlasHoloChart A hn j z = atlasHoloChart A hn k w₀ := by
      have hw₀_val : atlasHoloEquiv E hn w₀.1 = y₀ :=
        ContinuousLinearEquiv.apply_symm_apply (atlasHoloEquiv E hn) y₀
      conv_rhs => rw [atlasHoloChart_apply, hw₀_val]
      exact (A.chartInv_chartCoord k (A.chartOpen2_subset_chartOpen3 k hx₀_k)).symm
    obtain ⟨V, hV_sub, hzV, Φ, _, hΦ_chart, hΦ_z, hcd_Φ, _⟩ :=
      exists_local_holo_transition (atlasHoloChart_isLocalDiffeomorph A hn j)
        (atlasHoloChart_isLocalDiffeomorph A hn k) hzw
    let Φext : (Fin n → ℂ) → (Fin n → ℂ) :=
      extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))
    let J : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun r a ↦ fderiv ℝ Φext z.1 (stdReVec a) r
    have hΦext_z : Φext z.1 = w₀.1 := by
      dsimp only [Φext]
      rw [extZero_of_mem _ hzV, hΦ_z]
    have hpiece_eq (v : TauCeti.Manifold.ManifoldCkHolder 2 A α) :
        wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
          A.pushforward k (v.chart k : _ → ℝ) (atlasHoloChart A hn j y))) z.1 =
          Jᴴ * wirtHess ((v.chart k : _ → ℝ) ∘ atlasHoloEquiv E hn) w₀.1 * J := by
      have hev : extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
          A.pushforward k (v.chart k : _ → ℝ) (atlasHoloChart A hn j y)) =ᶠ[𝓝 z.1]
            (((v.chart k : _ → ℝ) ∘ atlasHoloEquiv E hn) ∘ Φext) := by
        filter_upwards [V.isOpen.mem_nhds hzV] with y hy
        dsimp only [Function.comp_apply, Φext]
        rw [extZero_of_mem _ (hV_sub hy), extZero_of_mem _ hy, ← hΦ_chart ⟨y, hy⟩]
        have hmem2 : atlasHoloEquiv E hn (Φ ⟨y, hy⟩).1 ∈ A.chartBall2 k :=
          (mem_atlasHoloDom A hn k (Φ ⟨y, hy⟩).1).mp (Φ ⟨y, hy⟩).2
        have hmem3 : atlasHoloEquiv E hn (Φ ⟨y, hy⟩).1 ∈ A.chartClosedBall3 k :=
          A.chartBall3_subset_chartClosedBall3 k (A.chartBall2_subset_chartBall3 k hmem2)
        have hx3 : atlasHoloChart A hn k (Φ ⟨y, hy⟩) ∈ A.chartOpen3 k := by
          rw [atlasHoloChart_apply, A.chartOpen3_eq_inter k]
          refine ⟨A.chartInv_mem_source_of_mem k hmem3, ?_⟩
          change A.chartCoord k _ ∈ A.chartBall3 k
          rw [A.chartCoord_chartInv k hmem3]
          exact A.chartBall2_subset_chartBall3 k hmem2
        rw [A.pushforward_of_mem k _ hx3, atlasHoloChart_apply, A.chartCoord_chartInv k hmem3]
      have hcd_v : ContDiffAt ℝ 2 ((v.chart k : _ → ℝ) ∘ atlasHoloEquiv E hn) (Φext z.1) :=
        ((v.chart k).contDiff.comp (atlasHoloEquiv E hn).contDiff).contDiffAt
      rw [wirtHess_congr_of_eventuallyEq hev,
        wirtHess_comp_holo hcd_v (hcd_Φ.of_le (by simp)), hΦext_z]
    simp_rw [hpiece_eq]
    have hpt_tend : Tendsto (fun m ↦ iteratedFDeriv ℝ 2 ((u m).chart k : _ → ℝ) y₀) atTop
        (𝓝 (iteratedFDeriv ℝ 2 (w.chart k : _ → ℝ) y₀)) := by
      have hev_cont :=
        ((BoundedContinuousFunction.evalCLM ℝ y₀).continuous.tendsto _).comp (htend k)
      rw [BoundedContinuousFunction.evalCLM_apply,
        ← (w.chart k).iteratedFDeriv_eq ⟨2, by omega⟩ y₀] at hev_cont
      refine hev_cont.congr fun m ↦ ?_
      simp only [Function.comp_apply, BoundedContinuousFunction.evalCLM_apply,
        ← ((u m).chart k).iteratedFDeriv_eq ⟨2, by omega⟩ y₀]
    have hw_tend := tendsto_wirtHess_comp_atlasHoloEquiv hn
      (f := fun m ↦ ((u m).chart k : _ → ℝ)) (g := (w.chart k : _ → ℝ)) (y := y₀)
      (fun m ↦ ((u m).chart k).contDiff.contDiffAt) (w.chart k).contDiff.contDiffAt hpt_tend
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ ↦ Jᴴ * X * J) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact (hcont.tendsto _).comp hw_tend
  · let T_k : Set M :=
      TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center k) '' A.chartSupport k
    have hT_closed : IsClosed T_k :=
      ((A.isCompact_chartSupport k).image_of_continuousOn
        (TauCeti.Manifold.continuousOn_chartInv ((A.mapsTo_chartBall k).mono_left
          (A.chartSupport_subset_chartBall k)))).isClosed
    have hTk_sub : T_k ⊆ A.chartOpen2 k := by
      dsimp only [T_k]
      rw [A.chartInv_image_eq_inter k ((A.chartSupport_subset_chartBall k).trans
        ((A.chartBall_subset_chartBall2 k).trans
          ((A.chartBall2_subset_chartBall3 k).trans (A.chartBall3_subset_chartClosedBall3 k)))),
        A.chartOpen2_eq_inter k]
      exact inter_subset_inter_right _ (preimage_mono
        ((A.chartSupport_subset_chartBall k).trans (A.chartBall_subset_chartBall2 k)))
    have hx₀_notT : x₀ ∉ T_k := fun hxT ↦ hx₀_k (hTk_sub hxT)
    have hopen : IsOpen ((atlasHoloChart A hn j) ⁻¹' T_kᶜ) :=
      hT_closed.isOpen_compl.preimage
        (atlasHoloChart_isLocalDiffeomorph A hn j).contMDiff.continuous
    have hpiece_zero (v : TauCeti.Manifold.ManifoldCkHolder 2 A α) :
        wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
          A.pushforward k (v.chart k : _ → ℝ) (atlasHoloChart A hn j y))) z.1 = 0 := by
      have hV_open : IsOpen (Subtype.val '' ((atlasHoloChart A hn j) ⁻¹' T_kᶜ)) :=
        (atlasHoloDom A hn j).isOpen.isOpenMap_subtype_val _ hopen
      have hz_mem : z.1 ∈ Subtype.val '' ((atlasHoloChart A hn j) ⁻¹' T_kᶜ) :=
        ⟨z, hx₀_notT, rfl⟩
      have hev0 : extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
          A.pushforward k (v.chart k : _ → ℝ) (atlasHoloChart A hn j y)) =ᶠ[𝓝 z.1]
            fun _ ↦ (0 : ℝ) := by
        filter_upwards [hV_open.mem_nhds hz_mem] with y hy
        rcases hy with ⟨yDom, hyT, rfl⟩
        rw [extZero_of_mem _ yDom.2]
        by_cases h3 : atlasHoloChart A hn j yDom ∈ A.chartOpen3 k
        · rw [A.pushforward_of_mem k _ h3]
          apply v.chart_eq_zero_of_notMem k
          intro hcs
          exact hyT ⟨A.chartCoord k (atlasHoloChart A hn j yDom), hcs,
            A.chartInv_chartCoord k h3⟩
        · exact A.pushforward_of_notMem k _ h3
      rw [wirtHess_congr_of_eventuallyEq hev0, wirtHess_zero]
    simp_rw [hpiece_zero]
    exact tendsto_const_nhds

/-! ### Part 4: Top-form volume ratio helper -/

private lemma wedgePow_eq_exp_smul_of_det_eq
    {n : ℕ} (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) (hn : Module.finrank ℂ E = n)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    {g : M → ℝ}
    (hdet : ∀ (j : Fin A.count) (z : atlasHoloDom A hn j),
      (hermMat (atlasPullbackForm A hn τ j) z).det.re =
        Real.exp (g (atlasHoloChart A hn j z)) *
          (hermMat (atlasPullbackForm A hn σ j) z).det.re) (x : M) :
    (τ.wedgePow n).1 x = Real.exp (g x) • (σ.wedgePow n).1 x := by
  obtain ⟨j, hx_open⟩ := exists_mem_chartOpen A x
  have hx_open2 : x ∈ A.chartOpen2 j := A.chartOpen_subset_chartOpen2 j hx_open
  have hx_b2 : A.chartCoord j x ∈ A.chartBall2 j := A.chartCoord_mem_chartBall2 j hx_open2
  obtain ⟨w₀, hψ_w₀⟩ : ∃ w₀ : atlasHoloDom A hn j, atlasHoloChart A hn j w₀ = x :=
    ⟨⟨(atlasHoloEquiv E hn).symm (A.chartCoord j x), by
        rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]; exact hx_b2⟩, by
      rw [atlasHoloChart_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact A.chartInv_chartCoord j (A.chartOpen2_subset_chartOpen3 j hx_open2)⟩
  subst hψ_w₀
  have hψ := atlasHoloChart_isLocalDiffeomorph A hn j
  have hψR : IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) ∞ (atlasHoloChart A hn j) :=
    hψ.restrictScalars ℝ
  have hσj : (atlasPullbackForm A hn σ j).IsKahlerForm (Fin n → ℂ) :=
    hσ.mpullback_of_isLocalDiffeomorph hψ
  have hτj : (atlasPullbackForm A hn τ j).IsKahlerForm (Fin n → ℂ) :=
    hτ.mpullback_of_isLocalDiffeomorph hψ
  have hpull_eq : ((atlasPullbackForm A hn τ j).wedgePow n).1 w₀ (interleaveStd n) =
      Real.exp (g (atlasHoloChart A hn j w₀)) *
        ((atlasPullbackForm A hn σ j).wedgePow n).1 w₀ (interleaveStd n) := by
    rw [wedgePow_interleaveStd_eq_factorial_mul_det_re hτj.invariant w₀,
      wedgePow_interleaveStd_eq_factorial_mul_det_re hσj.invariant w₀, hdet j w₀]
    ring
  obtain ⟨Dψ, hDψ⟩ := hψR.isInvertible_mfderiv (by simp) w₀
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  let B₀ : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, Fin n → ℂ) w₀) :=
    (stdRealBasis n).reindex eIdx
  have hB₀ : (B₀ : Fin (2 * n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) w₀) = interleaveStd n := by
    funext r
    change ((stdRealBasis n).reindex eIdx) r = interleave (stdRealBasis n) r
    rw [Module.Basis.reindex_apply]
    simp only [eIdx, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, interleave_apply]
  let Bx : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) (atlasHoloChart A hn j w₀)) :=
    B₀.map Dψ.toLinearEquiv
  have hBx_apply (k : Fin (2 * n)) :
      Bx k = mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (atlasHoloChart A hn j) w₀ (interleaveStd n k) := by
    simp only [Bx, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
    rw [congrFun hB₀ k, ← hDψ]
    rfl
  have hwp_val (α : SmoothTwoForm 𝓘(ℝ, E) M) :
      ((atlasPullbackForm A hn α j).wedgePow n).1 w₀ (interleaveStd n) =
        (α.wedgePow n).1 (atlasHoloChart A hn j w₀) Bx := by
    let ivTS : Fin (2 * n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) w₀ := interleaveStd n
    have h1 := congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin n → ℂ) (atlasHoloDom A hn j) ℝ (2 * n)) ↦
        η.1 w₀ ivTS)
      (mpullback_wedgePow (atlasHoloChart A hn j) hψR.contMDiff α n)
    change ((SmoothForm.mpullback (atlasHoloChart A hn j) hψR.contMDiff α).wedgePow n).1 w₀ ivTS = _
    rw [← h1, SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
    congr 1; funext k; exact (hBx_apply k).symm
  rw [hwp_val τ, hwp_val σ] at hpull_eq
  ext v
  have h1 := congrArg
    (fun (f : AlternatingMap ℝ (TangentSpace 𝓘(ℝ, E) (atlasHoloChart A hn j w₀)) ℝ (Fin (2 * n))) ↦
      f v)
    (AlternatingMap.eq_smul_basis_det Bx
      ((τ.wedgePow n).1 (atlasHoloChart A hn j w₀)).toAlternatingMap)
  have h2 := congrArg
    (fun (f : AlternatingMap ℝ (TangentSpace 𝓘(ℝ, E) (atlasHoloChart A hn j w₀)) ℝ (Fin (2 * n))) ↦
      f v)
    (AlternatingMap.eq_smul_basis_det Bx
      ((σ.wedgePow n).1 (atlasHoloChart A hn j w₀)).toAlternatingMap)
  simp only [smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.coe_toAlternatingMap, ContinuousAlternatingMap.smul_apply] at h1 h2 ⊢
  rw [h1, h2, hpull_eq, mul_assoc]

/-! ### Part 5: Closedness and connectedness of the continuity path -/

omit [FiniteDimensional ℂ E] in
private lemma exists_cover_C3_bound {n : ℕ} (cov : HolomorphicCover E M n)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ B_F : ℝ, 0 ≤ B_F ∧ ∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
      ∀ m ≤ 3, ‖iteratedFDeriv ℝ m
        (extZero (F := ℝ) (fun y : cov.dom i ↦ F (cov.chart i y))) z.1‖ ≤ B_F := by
  classical
  have hK_comp : IsCompact (closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2)) :=
    isCompact_closedBall _ _
  have hchart (i : Fin cov.count) (m : Fin 4) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z : cov.dom i, ‖z.1‖ ≤ (3 : ℝ) / 2 →
        ‖iteratedFDeriv ℝ m.1
          (extZero (F := ℝ) (fun y : cov.dom i ↦ F (cov.chart i y))) z.1‖ ≤ B := by
    let f_i : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (fun y : cov.dom i ↦ F (cov.chart i y))
    have hcd : ContDiffOn ℝ ∞ f_i (cov.dom i : Set (Fin n → ℂ)) := by
      intro w hw
      have hmd : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞
          (fun y : cov.dom i ↦ F (cov.chart i y)) ⟨w, hw⟩ :=
        (F.contMDiff.comp
          ((cov.chart_isLocalDiffeomorph i).restrictScalars ℝ).contMDiff).contMDiffAt
      exact (contDiffAt_extZero_of_contMDiffAt hmd).contDiffWithinAt
    have hcont : ContinuousOn (fun w ↦ ‖iteratedFDeriv ℝ m.1 f_i w‖)
        (closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2)) := by
      have hsub : closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2) ⊆ (cov.dom i : Set (Fin n → ℂ)) :=
        fun w hw ↦ cov.mem_dom_of_norm_le_two i (by
          have h32 : ‖w‖ ≤ (3 : ℝ) / 2 := by simpa [mem_closedBall, dist_zero_right] using hw
          linarith)
      have hcont_within := hcd.continuousOn_iteratedFDerivWithin (m := m.1) (by simp)
        (cov.dom i).isOpen.uniqueDiffOn
      have hcont_eq : ContinuousOn (iteratedFDeriv ℝ m.1 f_i) (cov.dom i : Set (Fin n → ℂ)) :=
        hcont_within.congr fun w hw ↦
          (iteratedFDerivWithin_of_isOpen m.1 (cov.dom i).isOpen hw).symm
      exact hcont_eq.norm.mono hsub
    obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hcont
    refine ⟨max 0 B, le_max_left _ _, fun z hz ↦ ?_⟩
    have hz_mem : z.1 ∈ closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2) := by
      simpa [mem_closedBall, dist_zero_right] using hz
    have hle := hB z.1 hz_mem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_right 0 B)
  choose B hB_nn hB_le using hchart
  refine ⟨∑ i : Fin cov.count, ∑ m : Fin 4, B i m,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦ hB_nn i m,
    fun i z hz m hm ↦ ?_⟩
  let mf : Fin 4 := ⟨m, by omega⟩
  have h1 : B i mf ≤ ∑ m' : Fin 4, B i m' :=
    Finset.single_le_sum (fun m' _ ↦ hB_nn i m') (Finset.mem_univ mf)
  have h2 : ∑ m' : Fin 4, B i m' ≤ ∑ i' : Fin cov.count, ∑ m' : Fin 4, B i' m' :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun m' _ ↦ hB_nn i' m') (Finset.mem_univ i)
  exact (hB_le i mf z hz).trans (h1.trans h2)

/-- **Closedness of the continuity path**: on a compact connected Hausdorff Kähler manifold
`(M, σ)` of complex dimension `n ≥ 1`, `mongeAmpereContinuitySet σ n F ∩ [0, 1]` is closed. -/
theorem isClosed_mongeAmpereContinuitySet_Icc [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {n : ℕ} (hn_pos : 1 ≤ n) (hn : Module.finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsClosed (mongeAmpereContinuitySet σ n F ∩ Set.Icc 0 1) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRiemannianBundle hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  rw [← isSeqClosed_iff_isClosed]
  intro t t₀ ht_mem ht_lim
  have ht₀_icc : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto ht_lim (Eventually.of_forall fun k ↦ (ht_mem k).2)
  refine ⟨?_, ht₀_icc⟩
  choose φ_raw c hφ_raw_k hφ_raw_vol using fun k ↦ mem_mongeAmpereContinuitySet.mp (ht_mem k).1
  obtain ⟨A⟩ := TauCeti.Manifold.exists_manifoldAtlas (I := 𝓘(ℝ, E)) (M := M)
  obtain ⟨cov⟩ := exists_holomorphicCover (M := M) hn
  obtain ⟨c₀, C₀, C_H, hc₀, hC₀, hCH, hcov_bounds⟩ := cov.exists_metric_bounds hσ
  let α : ℝ≥0 := ⟨2⁻¹, by positivity⟩
  have hα : (0 : ℝ≥0) < α := by change (0 : ℝ) < 2⁻¹; positivity
  have hα1 : α < 1 := by change (2⁻¹ : ℝ) < 1; norm_num
  -- Normalize each potential to zero Riemannian average.
  let avg_k (k : ℕ) : ℝ :=
    TauCeti.Manifold.avgCLM 2 A α (TauCeti.Manifold.ManifoldCkHolder.ofSmooth A hα1.le (φ_raw k))
  let φ (k : ℕ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ_raw k + ContMDiffMap.const (-avg_k k)
  have hpert_eq (k : ℕ) : σ.perturbedForm (φ k) = σ.perturbedForm (φ_raw k) :=
    σ.perturbedForm_add_const (φ_raw k) (-avg_k k)
  have hφ_k (k : ℕ) : (σ.perturbedForm (φ k)).IsKahlerForm E := by rw [hpert_eq k]; exact hφ_raw_k k
  have hφ_vol (k : ℕ) (x : M) : ((σ.perturbedForm (φ k)).wedgePow n).1 x =
      Real.exp (t k * F x + c k) • (σ.wedgePow n).1 x := by
    rw [hpert_eq k]; exact hφ_raw_vol k x
  have hφ_avg (k : ℕ) :
      TauCeti.Manifold.avgCLM 2 A α (TauCeti.Manifold.ManifoldCkHolder.ofSmooth A hα1.le (φ k)) =
        0 := by
    have hadd : TauCeti.Manifold.ManifoldCkHolder.ofSmooth (k := 2) A hα1.le (φ k) =
        TauCeti.Manifold.ManifoldCkHolder.ofSmooth A hα1.le (φ_raw k) +
          TauCeti.Manifold.ManifoldCkHolder.constCLM 2 A α hα1.le (-avg_k k) := by
      ext x
      rw [TauCeti.Manifold.ManifoldCkHolder.ofSmooth_apply,
        TauCeti.Manifold.ManifoldCkHolder.add_apply,
        TauCeti.Manifold.ManifoldCkHolder.ofSmooth_apply,
        TauCeti.Manifold.ManifoldCkHolder.constCLM_apply]
      rfl
    rw [hadd, map_add, TauCeti.Manifold.avgCLM_constCLM]
    exact add_neg_cancel _
  -- Uniform C⁰ and C³ bounds on `G k := t k • F + const (c k)`.
  obtain ⟨M_raw, hM_raw⟩ := isCompact_univ.exists_bound_of_continuousOn
    F.contMDiff.continuous.continuousOn
  let M_F : ℝ := max 0 M_raw
  have hMF_nn : 0 ≤ M_F := le_max_left 0 M_raw
  have hF_bd (x : M) : |F x| ≤ M_F := by
    have h := hM_raw x (mem_univ x)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_right 0 M_raw)
  have hc_bd (k : ℕ) : |c k| ≤ M_F := by
    refine abs_const_le_of_mongeAmpere_eq hn_pos hn hσ (φ k) (t k • F) (fun x ↦ ?_) (fun x ↦ ?_)
    · change |t k * F x| ≤ M_F
      rw [abs_mul, abs_of_nonneg (ht_mem k).2.1]
      calc t k * |F x| ≤ 1 * M_F := mul_le_mul (ht_mem k).2.2 (hF_bd x) (abs_nonneg _) zero_le_one
        _ = M_F := one_mul M_F
    · exact hφ_vol k x
  obtain ⟨B_F, hBF_nn, hBF_le⟩ := exists_cover_C3_bound cov F
  let C_F : ℝ := max (2 * M_F) B_F
  let G (k : ℕ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := t k • F + ContMDiffMap.const (c k)
  have hG_C0 (k : ℕ) (x : M) : |G k x| ≤ 2 * M_F := by
    change |t k * F x + c k| ≤ 2 * M_F
    have h1 : |t k * F x| ≤ M_F := by
      rw [abs_mul, abs_of_nonneg (ht_mem k).2.1]
      calc t k * |F x| ≤ 1 * M_F := mul_le_mul (ht_mem k).2.2 (hF_bd x) (abs_nonneg _) zero_le_one
        _ = M_F := one_mul M_F
    calc |t k * F x + c k| ≤ |t k * F x| + |c k| := abs_add_le _ _
      _ ≤ M_F + M_F := add_le_add h1 (hc_bd k)
      _ = 2 * M_F := by ring
  have hG_C3 (k : ℕ) (i : Fin cov.count) (z : cov.dom i) (hz : ‖z.1‖ ≤ (3 : ℝ) / 2)
      (m : ℕ) (hm : m ≤ 3) :
      ‖iteratedFDeriv ℝ m
        (extZero (F := ℝ) (fun y : cov.dom i ↦ G k (cov.chart i y))) z.1‖ ≤ C_F := by
    let f_i : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (fun y : cov.dom i ↦ F (cov.chart i y))
    have hev : extZero (F := ℝ) (fun y : cov.dom i ↦ G k (cov.chart i y)) =ᶠ[𝓝 z.1]
        (fun w ↦ t k • f_i w + c k) := by
      filter_upwards [(cov.dom i).isOpen.mem_nhds z.2] with w hw
      rw [extZero_of_mem _ hw]
      dsimp only [G, f_i]
      rw [extZero_of_mem _ hw]
      rfl
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev m).eq_of_nhds]
    rcases m with _ | m'
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hval : t k • f_i z.1 + c k = G k (cov.chart i z) := by
        dsimp only [f_i, G]; rw [extZero_of_mem _ z.2]; rfl
      rw [hval]
      exact (hG_C0 k (cov.chart i z)).trans (le_max_left _ _)
    · have hcd_f : ContDiffAt ℝ ∞ f_i z.1 := by
        have hmd : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞
            (fun y : cov.dom i ↦ F (cov.chart i y)) z :=
          (F.contMDiff.comp
            ((cov.chart_isLocalDiffeomorph i).restrictScalars ℝ).contMDiff).contMDiffAt
        exact contDiffAt_extZero_of_contMDiffAt hmd
      have hadd_eq : iteratedFDeriv ℝ (m' + 1) (fun w ↦ t k • f_i w + c k) z.1 =
          iteratedFDeriv ℝ (m' + 1) (fun w ↦ t k • f_i w) z.1 +
            iteratedFDeriv ℝ (m' + 1) (fun _ : Fin n → ℂ ↦ c k) z.1 :=
        iteratedFDeriv_add_apply (hcd_f.const_smul (t k) |>.of_le (by simp)) contDiffAt_const
      rw [hadd_eq, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m'), Pi.zero_apply, add_zero]
      change ‖iteratedFDeriv ℝ (m' + 1) (t k • f_i) z.1‖ ≤ C_F
      rw [iteratedFDeriv_const_smul_apply (hcd_f.of_le (by simp)), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (ht_mem k).2.1]
      calc t k * ‖iteratedFDeriv ℝ (m' + 1) f_i z.1‖
          ≤ 1 * B_F := mul_le_mul (ht_mem k).2.2 (hBF_le i z hz (m' + 1) hm)
            (norm_nonneg _) zero_le_one
        _ = B_F := one_mul B_F
        _ ≤ C_F := le_max_right _ _
  -- Apply Yau's global `C^{2,α}` a priori estimate.
  obtain ⟨C_2α, C_ell, hC2α_pos, hCell_ge, hyau⟩ :=
    yau_c2_holder_bound hn_pos hn cov A hα hα1 hσ hc₀ hC₀ hCH hcov_bounds
      (by positivity : 0 ≤ 2 * M_F) (by positivity : 0 ≤ C_F)
  let u (k : ℕ) : TauCeti.Manifold.ManifoldCkHolder 2 A α :=
    TauCeti.Manifold.ManifoldCkHolder.ofSmooth A hα1.le (φ k)
  have hu_res (k : ℕ) := hyau (φ k) (hφ_k k) (hφ_avg k) (G k) (hG_C0 k) (hG_C3 k) (hφ_vol k)
  -- Arzelà–Ascoli subsequence for `u` and compactness subsequence for `c`.
  obtain ⟨w, ψ₁, hψ₁_mono, _, hψ₁_tend, _⟩ :=
    TauCeti.Manifold.ManifoldCkHolder.exists_subseq_tendsto_Ck hα hα1.le (fun k ↦ (hu_res k).1)
  obtain ⟨c₀_lim, _, ψ₂, hψ₂_mono, hc_lim⟩ :=
    (isCompact_Icc (a := -M_F) (b := M_F)).tendsto_subseq
      (x := fun k ↦ c (ψ₁ k)) (fun k ↦ abs_le.mp (hc_bd (ψ₁ k)))
  let sub : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hsub_mono : StrictMono sub := hψ₁_mono.comp hψ₂_mono
  have ht_sub : Tendsto (fun k ↦ t (sub k)) atTop (𝓝 t₀) := ht_lim.comp hsub_mono.tendsto_atTop
  have hw_chart_tend (k : Fin A.count) :
      Tendsto (fun m ↦ ((u (sub m)).chart k).iteratedFDeriv ⟨2, by omega⟩) atTop
        (𝓝 ((w.chart k).iteratedFDeriv ⟨2, by omega⟩)) :=
    (hψ₁_tend k ⟨2, by omega⟩).comp hψ₂_mono.tendsto_atTop
  -- Verify strict positivity and the local complex Monge–Ampère PDE for the limit `w`.
  let g_lim : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := t₀ • F + ContMDiffMap.const c₀_lim
  have hHk_eq (j : Fin A.count) (z : atlasHoloDom A hn j) (m : ℕ) :
      hermMat (atlasPullbackForm A hn σ j) z +
        wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
          u (sub m) (atlasHoloChart A hn j y))) z.1 =
      hermMat (atlasPullbackForm A hn (σ.perturbedForm (φ (sub m))) j) z := by
    have hψj := atlasHoloChart_isLocalDiffeomorph A hn j
    let φj : C^∞⟮𝓘(ℝ, Fin n → ℂ), atlasHoloDom A hn j; 𝓘(ℝ, ℝ), ℝ⟯ :=
      (φ (sub m)).comp ⟨atlasHoloChart A hn j, (hψj.restrictScalars ℝ).contMDiff⟩
    have hfun : extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
        u (sub m) (atlasHoloChart A hn j y)) = extZero (F := ℝ) (φj : atlasHoloDom A hn j → ℝ) := by
      congr 1; funext y
      exact TauCeti.Manifold.ManifoldCkHolder.ofSmooth_apply A hα1.le (φ (sub m)) _
    have hpull : atlasPullbackForm A hn (σ.perturbedForm (φ (sub m))) j =
        atlasPullbackForm A hn σ j + realIDelDelBar (Fin n → ℂ) φj := by
      change SmoothForm.mpullback (atlasHoloChart A hn j) (hψj.restrictScalars ℝ).contMDiff
          (σ.perturbedForm (φ (sub m))) =
        SmoothForm.mpullback (atlasHoloChart A hn j) (hψj.restrictScalars ℝ).contMDiff σ +
          realIDelDelBar (Fin n → ℂ) φj
      rw [SmoothTwoForm.perturbedForm_def, map_add, mpullback_realIDelDelBar hψj.contMDiff]
    rw [hfun, hpull, hermMat_add, ← wirtHess_eq_hermMat_realIDelDelBar φj z]
  have hpos : ∀ (j : Fin A.count) (z : atlasHoloDom A hn j),
      (hermMat (atlasPullbackForm A hn σ j) z +
        wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
          w (atlasHoloChart A hn j y))) z.1).PosDef := by
    intro j z
    let H_lim := hermMat (atlasPullbackForm A hn σ j) z +
      wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
        w (atlasHoloChart A hn j y))) z.1
    have hH_tend : Tendsto
        (fun m ↦ hermMat (atlasPullbackForm A hn (σ.perturbedForm (φ (sub m))) j) z) atTop
        (𝓝 H_lim) := by
      simp_rw [← hHk_eq j z]
      exact tendsto_const_nhds.add (tendsto_wirtHess_of_tendsto_charts A hn hw_chart_tend j z)
    have hH_herm : H_lim.IsHermitian := by
      have hψj := atlasHoloChart_isLocalDiffeomorph A hn j
      have hσj := hσ.mpullback_of_isLocalDiffeomorph hψj
      have hw_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (w : M → ℝ) := w.contMDiff
      have hcd : ContDiffAt ℝ 2 (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
          w (atlasHoloChart A hn j y))) z.1 :=
        contDiffAt_extZero_of_contMDiffAt
          ((hw_cd.comp ((hψj.restrictScalars ℝ).contMDiff.of_le (by simp))).contMDiffAt)
      exact (hermMat_isHermitian hσj.invariant z).add (wirtHess_isHermitian hcd)
    obtain ⟨i, z_cov, hz_lt, hz_eq⟩ := cov.cover (atlasHoloChart A hn j z)
    obtain ⟨V, hV_sub, hzV, Φ, hΦ_cd, hΦ_chart, hΦ_z, _, hJ_unit⟩ :=
      exists_local_holo_transition (atlasHoloChart_isLocalDiffeomorph A hn j)
        (cov.chart_isLocalDiffeomorph i) hz_eq.symm
    let J : Matrix (Fin n) (Fin n) ℂ := holoJac Φ ⟨z.1, hzV⟩
    have hH_pull (m : ℕ) :
        hermMat (atlasPullbackForm A hn (σ.perturbedForm (φ (sub m))) j) z =
          Jᴴ * hermMat (cov.pullbackForm (σ.perturbedForm (φ (sub m))) i) z_cov * J :=
      hermMat_mpullback_transition (atlasHoloChart_isLocalDiffeomorph A hn j)
        (cov.chart_isLocalDiffeomorph i) hV_sub hzV hΦ_cd hΦ_chart hΦ_z (hφ_k (sub m))
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_herm fun v hv ↦ ?_
    have hlow_m (m : ℕ) : (c₀ * C_ell⁻¹) * (star (J *ᵥ v) ⬝ᵥ (J *ᵥ v)).re ≤
        (star v ⬝ᵥ
          (hermMat (atlasPullbackForm A hn (σ.perturbedForm (φ (sub m))) j) z *ᵥ v)).re := by
      rw [hH_pull m]
      have hquad : star v ⬝ᵥ ((Jᴴ * hermMat (cov.pullbackForm (σ.perturbedForm (φ (sub m))) i)
          z_cov * J) *ᵥ v) =
          star (J *ᵥ v) ⬝ᵥ
            (hermMat (cov.pullbackForm (σ.perturbedForm (φ (sub m))) i) z_cov *ᵥ (J *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
      rw [hquad]
      exact ((hu_res (sub m)).2 i z_cov (by linarith) (J *ᵥ v)).1
    have hcont_q : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (star v ⬝ᵥ (X *ᵥ v)).re) :=
      Complex.continuous_re.comp
        ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))
    have hlow_lim : (c₀ * C_ell⁻¹) * (star (J *ᵥ v) ⬝ᵥ (J *ᵥ v)).re ≤
        (star v ⬝ᵥ (H_lim *ᵥ v)).re :=
      ge_of_tendsto ((hcont_q.tendsto _).comp hH_tend) (Eventually.of_forall hlow_m)
    have hJv_ne : J *ᵥ v ≠ 0 := by
      intro h0
      have h1 : J⁻¹ *ᵥ (J *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ_unit, Matrix.one_mulVec] at h1
      exact hv h1
    have hnorm_pos : 0 < (star (J *ᵥ v) ⬝ᵥ (J *ᵥ v)).re := by
      have hne_i : ∃ r : Fin n, (J *ᵥ v) r ≠ 0 := by
        by_contra hall; push Not at hall; exact hJv_ne (funext hall)
      obtain ⟨r, hr⟩ := hne_i
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨r, Finset.mem_univ r, ?_⟩
      · simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re]
        positivity
      · simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re]
        exact pow_pos (norm_pos_iff.mpr hr) 2
    have hc_pos : 0 < c₀ * C_ell⁻¹ := mul_pos hc₀ (inv_pos.mpr (by linarith))
    have hre_pos : 0 < (star v ⬝ᵥ (H_lim *ᵥ v)).re :=
      lt_of_lt_of_le (mul_pos hc_pos hnorm_pos) hlow_lim
    have him0 : (star v ⬝ᵥ (H_lim *ᵥ v)).im = 0 := by
      have hconj : star (star v ⬝ᵥ (H_lim *ᵥ v)) = star v ⬝ᵥ (H_lim *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hab : star (H_lim b a) = H_lim a b := by
          have h := congrFun (congrFun hH_herm.eq a) b
          simpa only [Matrix.conjTranspose_apply] using h
        rw [hab]; ring
      have him := congrArg Complex.im hconj
      simp only [RCLike.star_def, Complex.conj_im] at him
      linarith
    exact RCLike.pos_iff.mpr ⟨hre_pos, him0⟩
  have hpde : ∀ (j : Fin A.count) (z : atlasHoloDom A hn j),
      Real.log ((hermMat (atlasPullbackForm A hn σ j) z +
          wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
            w (atlasHoloChart A hn j y))) z.1).det.re) -
        Real.log ((hermMat (atlasPullbackForm A hn σ j) z).det.re) =
      g_lim (atlasHoloChart A hn j z) := by
    intro j z
    let H_lim := hermMat (atlasPullbackForm A hn σ j) z +
      wirtHess (extZero (F := ℝ) (fun y : atlasHoloDom A hn j ↦
        w (atlasHoloChart A hn j y))) z.1
    have hψj := atlasHoloChart_isLocalDiffeomorph A hn j
    have hψjR := hψj.restrictScalars ℝ
    have hσj : (atlasPullbackForm A hn σ j).IsKahlerForm (Fin n → ℂ) :=
      hσ.mpullback_of_isLocalDiffeomorph hψj
    have hdet_m (m : ℕ) :
        (hermMat (atlasPullbackForm A hn (σ.perturbedForm (φ (sub m))) j) z).det.re =
          Real.exp (t (sub m) * F (atlasHoloChart A hn j z) + c (sub m)) *
            (hermMat (atlasPullbackForm A hn σ j) z).det.re := by
      let τm := σ.perturbedForm (φ (sub m))
      have hτmj : (atlasPullbackForm A hn τm j).IsKahlerForm (Fin n → ℂ) :=
        (hφ_k (sub m)).mpullback_of_isLocalDiffeomorph hψj
      have hwp_pull : ((atlasPullbackForm A hn τm j).wedgePow n).1 z (interleaveStd n) =
          Real.exp (t (sub m) * F (atlasHoloChart A hn j z) + c (sub m)) *
            ((atlasPullbackForm A hn σ j).wedgePow n).1 z (interleaveStd n) := by
        let iv : Fin (2 * n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) z := interleaveStd n
        have h1 := congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin n → ℂ) (atlasHoloDom A hn j) ℝ (2 * n)) ↦
            η.1 z iv) (mpullback_wedgePow (atlasHoloChart A hn j) hψjR.contMDiff τm n)
        have h2 := congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin n → ℂ) (atlasHoloDom A hn j) ℝ (2 * n)) ↦
            η.1 z iv) (mpullback_wedgePow (atlasHoloChart A hn j) hψjR.contMDiff σ n)
        change ((SmoothForm.mpullback (atlasHoloChart A hn j) hψjR.contMDiff τm).wedgePow n).1 z
            iv = Real.exp (t (sub m) * F (atlasHoloChart A hn j z) + c (sub m)) *
            ((SmoothForm.mpullback (atlasHoloChart A hn j) hψjR.contMDiff σ).wedgePow n).1 z iv
        rw [← h1, ← h2, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
          TauCeti.mpullback_apply, TauCeti.mpullback_apply, hφ_vol (sub m)]
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hLHS := wedgePow_interleaveStd_eq_factorial_mul_det_re hτmj.invariant z
      have hRHS := wedgePow_interleaveStd_eq_factorial_mul_det_re hσj.invariant z
      rw [hLHS, hRHS] at hwp_pull
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      change (hermMat (atlasPullbackForm A hn τm j) z).det.re = _
      exact mul_left_cancel₀ hfac (by linarith)
    have hH_tend : Tendsto
        (fun m ↦ hermMat (atlasPullbackForm A hn (σ.perturbedForm (φ (sub m))) j) z) atTop
        (𝓝 H_lim) := by
      simp_rw [← hHk_eq j z]
      exact tendsto_const_nhds.add (tendsto_wirtHess_of_tendsto_charts A hn hw_chart_tend j z)
    have hdet_lhs : Tendsto
        (fun m ↦ (hermMat (atlasPullbackForm A hn (σ.perturbedForm (φ (sub m))) j) z).det.re)
        atTop (𝓝 H_lim.det.re) :=
      ((Complex.continuous_re.comp continuous_id.matrix_det).tendsto _).comp hH_tend
    have hdet_rhs : Tendsto
        (fun m ↦ Real.exp (t (sub m) * F (atlasHoloChart A hn j z) + c (sub m)) *
          (hermMat (atlasPullbackForm A hn σ j) z).det.re)
        atTop (𝓝 (Real.exp (t₀ * F (atlasHoloChart A hn j z) + c₀_lim) *
          (hermMat (atlasPullbackForm A hn σ j) z).det.re)) :=
      ((Real.continuous_exp.tendsto _).comp ((ht_sub.mul_const _).add hc_lim)).mul_const _
    have hdet_lim : H_lim.det.re =
        Real.exp (t₀ * F (atlasHoloChart A hn j z) + c₀_lim) *
          (hermMat (atlasPullbackForm A hn σ j) z).det.re :=
      tendsto_nhds_unique (hdet_lhs.congr hdet_m) hdet_rhs
    have hdet_σ_pos : 0 < (hermMat (atlasPullbackForm A hn σ j) z).det.re :=
      (RCLike.pos_iff.mp (hermMat_posDef hσj z).det_pos).1
    rw [hdet_lim, Real.log_mul (Real.exp_pos _).ne' hdet_σ_pos.ne', Real.log_exp]
    change (t₀ * F (atlasHoloChart A hn j z) + c₀_lim) +
      Real.log (hermMat (atlasPullbackForm A hn σ j) z).det.re -
      Real.log (hermMat (atlasPullbackForm A hn σ j) z).det.re =
      t₀ * F (atlasHoloChart A hn j z) + c₀_lim
    ring
  obtain ⟨hw_smooth, hτ_kahler, hτ_vol⟩ :=
    contMDiff_of_mongeAmpere_holder hn_pos hn A hα hα1 hσ g_lim w hpos hpde
  exact mem_mongeAmpereContinuitySet.mpr ⟨⟨w, hw_smooth⟩, c₀_lim, hτ_kahler, hτ_vol⟩

/-- **Existence of a smooth complex Monge–Ampère solution**: on a compact connected Hausdorff
Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`, for every `F ∈ C^∞(M, ℝ)` there exist
`φ ∈ C^∞(M, ℝ)` and `c : ℝ` such that `σ + i∂∂̄ φ` is Kähler and
`(σ + i∂∂̄ φ)^n = e^{F + c} σ^n`. -/
theorem exists_mongeAmpere_solution [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {n : ℕ} (hn_pos : 1 ≤ n) (hn : Module.finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ),
      (σ.perturbedForm φ).IsKahlerForm E ∧
      ∀ x : M, ((σ.perturbedForm φ).wedgePow n).1 x = Real.exp (F x + c) • (σ.wedgePow n).1 x := by
  let S : Set ℝ := mongeAmpereContinuitySet σ n F
  have h0 : (0 : ℝ) ∈ S := by
    refine mem_mongeAmpereContinuitySet.mpr
      ⟨0, 0, by rw [SmoothTwoForm.perturbedForm_zero]; exact hσ, fun x ↦ ?_⟩
    rw [SmoothTwoForm.perturbedForm_zero]
    simp
  have hS_open : IsOpen S := isOpen_mongeAmpereContinuitySet hn_pos hn σ F
  have hS_closed : IsClosed (S ∩ Set.Icc 0 1) :=
    isClosed_mongeAmpereContinuitySet_Icc hn_pos hn hσ F
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ S := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨t₁, ht₁_icc, ht₁_not⟩ := hnot
    obtain ⟨t, ht_icc, ht_S, ht_not⟩ := isPreconnected_Icc S (S ∩ Set.Icc 0 1)ᶜ hS_open
      hS_closed.isOpen_compl
      (fun x _ ↦ by
        by_cases hxS : x ∈ S
        · exact Or.inl hxS
        · exact Or.inr fun h ↦ hxS h.1)
      ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
      ⟨t₁, ht₁_icc, fun h ↦ ht₁_not h.1⟩
    exact ht_not ⟨ht_S, ht_icc⟩
  obtain ⟨φ, c, hτ, hvol⟩ := mem_mongeAmpereContinuitySet.mp (hsub ⟨zero_le_one, le_rfl⟩)
  refine ⟨φ, c, hτ, fun x ↦ ?_⟩
  simpa only [one_mul] using hvol x

/-! ### Part 6: Proof of Yau's solution of the Calabi conjecture -/

private lemma exists_smooth_log_volRatio [T2Space M] [CompactSpace M]
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    {τ₁ τ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ₁ : τ₁.IsKahlerForm E) (hτ₂ : τ₂.IsKahlerForm E) :
    ∃ g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∀ x : M, (τ₂.wedgePow n).1 x = Real.exp (g x) • (τ₁.wedgePow n).1 x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨A⟩ := TauCeti.Manifold.exists_manifoldAtlas (I := 𝓘(ℝ, E)) (M := M)
  have hcov_pt (x : M) : ∃ j : Fin A.count, ∃ z : atlasHoloDom A hn j,
      atlasHoloChart A hn j z = x := by
    obtain ⟨j, hx_open⟩ := exists_mem_chartOpen A x
    have hx_open2 := A.chartOpen_subset_chartOpen2 j hx_open
    refine ⟨j, ⟨(atlasHoloEquiv E hn).symm (A.chartCoord j x), by
      rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
      exact A.chartCoord_mem_chartBall2 j hx_open2⟩, ?_⟩
    rw [atlasHoloChart_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact A.chartInv_chartCoord j (A.chartOpen2_subset_chartOpen3 j hx_open2)
  have hinv_ratio {j k : Fin A.count} {z : atlasHoloDom A hn j} {w : atlasHoloDom A hn k}
      (hzw : atlasHoloChart A hn j z = atlasHoloChart A hn k w) :
      Real.log (hermMat (atlasPullbackForm A hn τ₂ j) z).det.re -
          Real.log (hermMat (atlasPullbackForm A hn τ₁ j) z).det.re =
        Real.log (hermMat (atlasPullbackForm A hn τ₂ k) w).det.re -
          Real.log (hermMat (atlasPullbackForm A hn τ₁ k) w).det.re := by
    obtain ⟨V, hV_sub, hzV, Φ, hΦ_cd, hΦ_chart, hΦ_z, _, hJ_unit⟩ :=
      exists_local_holo_transition (atlasHoloChart_isLocalDiffeomorph A hn j)
        (atlasHoloChart_isLocalDiffeomorph A hn k) hzw
    let J : Matrix (Fin n) (Fin n) ℂ := holoJac Φ ⟨z.1, hzV⟩
    have hdet_J_pos : 0 < Complex.normSq J.det := Complex.normSq_pos.mpr hJ_unit.ne_zero
    have hpull_det (η : SmoothTwoForm 𝓘(ℝ, E) M) (hη : η.IsKahlerForm E) :
        (hermMat (atlasPullbackForm A hn η j) z).det.re =
          Complex.normSq J.det * (hermMat (atlasPullbackForm A hn η k) w).det.re := by
      have h1 := hermMat_mpullback_transition (atlasHoloChart_isLocalDiffeomorph A hn j)
        (atlasHoloChart_isLocalDiffeomorph A hn k) hV_sub hzV hΦ_cd hΦ_chart hΦ_z hη
      have hdet := congrArg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def] at hdet
      have hmul : (starRingEnd ℂ) J.det * (hermMat (atlasPullbackForm A hn η k) w).det * J.det =
          ((Complex.normSq J.det : ℝ) : ℂ) * (hermMat (atlasPullbackForm A hn η k) w).det := by
        rw [Complex.normSq_eq_conj_mul_self]; ring
      change (hermMat (atlasPullbackForm A hn η j) z).det =
        (starRingEnd ℂ) J.det * (hermMat (atlasPullbackForm A hn η k) w).det * J.det at hdet
      rw [hmul] at hdet
      have hre := congrArg Complex.re hdet
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        using hre
    have hτ₂k := hτ₂.mpullback_of_isLocalDiffeomorph (atlasHoloChart_isLocalDiffeomorph A hn k)
    have hτ₁k := hτ₁.mpullback_of_isLocalDiffeomorph (atlasHoloChart_isLocalDiffeomorph A hn k)
    have hdet2_pos : 0 < (hermMat (atlasPullbackForm A hn τ₂ k) w).det.re :=
      (RCLike.pos_iff.mp (hermMat_posDef hτ₂k w).det_pos).1
    have hdet1_pos : 0 < (hermMat (atlasPullbackForm A hn τ₁ k) w).det.re :=
      (RCLike.pos_iff.mp (hermMat_posDef hτ₁k w).det_pos).1
    rw [hpull_det τ₂ hτ₂, hpull_det τ₁ hτ₁,
      Real.log_mul hdet_J_pos.ne' hdet2_pos.ne', Real.log_mul hdet_J_pos.ne' hdet1_pos.ne']
    ring
  choose j_of z_of hchart_of using hcov_pt
  let g_fun : M → ℝ := fun x ↦
    Real.log (hermMat (atlasPullbackForm A hn τ₂ (j_of x)) (z_of x)).det.re -
      Real.log (hermMat (atlasPullbackForm A hn τ₁ (j_of x)) (z_of x)).det.re
  have hg_chart (j : Fin A.count) (z : atlasHoloDom A hn j) :
      g_fun (atlasHoloChart A hn j z) =
        Real.log (hermMat (atlasPullbackForm A hn τ₂ j) z).det.re -
          Real.log (hermMat (atlasPullbackForm A hn τ₁ j) z).det.re :=
    hinv_ratio (hchart_of (atlasHoloChart A hn j z))
  have hg_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g_fun := by
    intro x
    let j := j_of x
    let z := z_of x
    have hψj := atlasHoloChart_isLocalDiffeomorph A hn j
    have hψjR := hψj.restrictScalars ℝ
    let inv := (hψjR z).localInverse
    have hx_src : x ∈ inv.source := by
      rw [← hchart_of x]; exact (hψjR z).localInverse_mem_source
    have hτ₂j := hτ₂.mpullback_of_isLocalDiffeomorph hψj
    have hτ₁j := hτ₁.mpullback_of_isLocalDiffeomorph hψj
    have hloc_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun y ↦ logDetHermMat hτ₂j (inv y) - logDetHermMat hτ₁j (inv y)) x :=
      ((logDetHermMat hτ₂j - logDetHermMat hτ₁j).contMDiff.contMDiffAt).comp x
        ((hψjR z).contMDiffOn_localInverse.contMDiffAt
          ((hψjR z).localInverse_open_source.mem_nhds hx_src))
    refine hloc_cd.congr_of_eventuallyEq ?_
    filter_upwards [(hψjR z).localInverse_open_source.mem_nhds hx_src] with y hy
    have hright : atlasHoloChart A hn j (inv y) = y := (hψjR z).localInverse_right_inv hy
    conv_lhs => rw [← hright]
    rw [hg_chart j (inv y), logDetHermMat_apply, logDetHermMat_apply]
    rfl
  refine ⟨⟨g_fun, hg_smooth⟩, fun x ↦ wedgePow_eq_exp_smul_of_det_eq A hn hτ₁ hτ₂ (fun j z ↦ ?_) x⟩
  have hψj := atlasHoloChart_isLocalDiffeomorph A hn j
  have hτ₂j := hτ₂.mpullback_of_isLocalDiffeomorph hψj
  have hτ₁j := hτ₁.mpullback_of_isLocalDiffeomorph hψj
  have hdet2_pos : 0 < (hermMat (atlasPullbackForm A hn τ₂ j) z).det.re :=
    (RCLike.pos_iff.mp (hermMat_posDef hτ₂j z).det_pos).1
  have hdet1_pos : 0 < (hermMat (atlasPullbackForm A hn τ₁ j) z).det.re :=
    (RCLike.pos_iff.mp (hermMat_posDef hτ₁j z).det_pos).1
  change (hermMat (atlasPullbackForm A hn τ₂ j) z).det.re =
    Real.exp (g_fun (atlasHoloChart A hn j z)) * (hermMat (atlasPullbackForm A hn τ₁ j) z).det.re
  rw [hg_chart j z, Real.exp_sub, Real.exp_log hdet2_pos, Real.exp_log hdet1_pos,
    div_mul_cancel₀ _ hdet1_pos.ne']

/-- **Pure-proof under standard Lean axioms of Yau's Solution of the Calabi Conjecture**: on a
compact connected Hausdorff
complex manifold `M` with a Kähler form `σ`, every smooth `d`-closed `J_M`-invariant real two-form
`ρ` representing `[ρ_σ] ∈ H²_dR(M, ℝ)` is the Ricci form of a unique Kähler form `τ` in the
`i∂∂̄`-perturbation class of `σ`. -/
theorem yau_calabi_prescribed_ricciForm_proof [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {ρ : SmoothTwoForm 𝓘(ℝ, E) M} (hρ_closed : ρ.IsClosed)
    (hρ_inv : ρ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hρ_class : deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨ρ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hρ_closed)⟩ =
      hσ.ricciClass) :
    ∃! τ : SmoothTwoForm 𝓘(ℝ, E) M,
      (∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, τ = σ.perturbedForm φ) ∧
        ∃ hτ : τ.IsKahlerForm E, hτ.ricciForm = ρ := by
  by_cases hn0 : Module.finrank ℂ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn0
    have hall_eq : ∀ α β : SmoothTwoForm 𝓘(ℝ, E) M, α = β := fun α β ↦ by
      refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
      have huv : u = v := @Subsingleton.elim E hsub u v
      subst huv
      rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply,
        (α.1 x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide),
        (β.1 x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)]
    exact ⟨σ, ⟨⟨0, σ.perturbedForm_zero.symm⟩, ⟨hσ, hall_eq _ _⟩⟩, fun τ _ ↦ hall_eq τ σ⟩
  · have hn_pos : 1 ≤ Module.finrank ℂ E := Nat.one_le_iff_ne_zero.mpr hn0
    set n := Module.finrank ℂ E with hn_def
    have hn : Module.finrank ℂ E = n := hn_def.symm
    -- Existence via `i∂∂̄`-lemma + continuity method + Ricci–volume identity.
    have hclass_eq : deRhamCohomology.mk 𝓘(ℝ, E) 2
        ⟨hσ.ricciForm, (mem_closedForms 𝓘(ℝ, E) _).mpr
          ((SmoothForm.isClosed_def _).mp hσ.isClosed_ricciForm)⟩ =
      deRhamCohomology.mk 𝓘(ℝ, E) 2
        ⟨ρ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hρ_closed)⟩ := by
      rw [← hσ.ricciClass_def, hρ_class]
    obtain ⟨F, hF⟩ := exists_sub_eq_realIDelDelBar_of_deRhamCohomology_eq hσ
      hσ.isClosed_ricciForm hρ_closed hσ.invariant_ricciForm hρ_inv hclass_eq
    obtain ⟨φ, c, hτ, hvol⟩ := exists_mongeAmpere_solution hn_pos hn hσ F
    have hric : hτ.ricciForm = ρ := by
      have hdiff := hσ.ricciForm_sub_eq_neg_realIDelDelBar hτ hn (F + ContMDiffMap.const c) hvol
      rw [map_add, realIDelDelBar_const, add_zero, ← hF] at hdiff
      have h1 : hτ.ricciForm - hσ.ricciForm = ρ - hσ.ricciForm := by
        rw [hdiff, neg_sub]
      exact sub_left_inj.mp h1
    refine ⟨σ.perturbedForm φ, ⟨⟨φ, rfl⟩, ⟨hτ, hric⟩⟩, ?_⟩
    -- Uniqueness via Ricci–volume, harmonicity, volume normalization, and Calabi uniqueness.
    rintro τ' ⟨⟨φ', rfl⟩, ⟨hτ', hric'⟩⟩
    let τ₁ := σ.perturbedForm φ
    let τ₂ := σ.perturbedForm φ'
    have hpert : τ₂ = τ₁.perturbedForm (φ' - φ) := by
      dsimp only [τ₁, τ₂]
      rw [← SmoothTwoForm.perturbedForm_add, add_sub_cancel]
    obtain ⟨g, hvol_g⟩ := exists_smooth_log_volRatio hn hτ hτ'
    have hddbar_g : realIDelDelBar E g = 0 := by
      have hdiff := hτ.ricciForm_sub_eq_neg_realIDelDelBar hτ' hn g hvol_g
      rw [hric', hric, sub_self] at hdiff
      exact neg_eq_zero.mp hdiff.symm
    have h_const : ∃ c₀ : ℝ, ∀ x : M, g x = c₀ := by
      let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      let _ : MeasurableSpace M := borel M
      let _ : BorelSpace M := ⟨rfl⟩
      let _ := kahlerRiemannianBundle hτ
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
      have hΔg : ∀ x : M, TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) g x = 0 := fun x ↦ by
        have htr := kahlerTrace_realIDelDelBar hτ g x
        rw [hddbar_g, kahlerTrace_zero] at htr
        linarith
      obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
      exact ⟨g x₀, fun x ↦ TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero
        (g.contMDiff.of_le (by simp)) hΔg x x₀⟩
    obtain ⟨c₀, hc₀⟩ := h_const
    have hc₀_zero : c₀ = 0 := by
      have habs : |c₀| ≤ 0 := abs_const_le_of_mongeAmpere_eq hn_pos hn hτ (φ' - φ) 0
        (fun _ ↦ by simp) (fun x ↦ by
          rw [← hpert, hvol_g x, hc₀ x]
          simp)
      exact abs_nonpos_iff.mp habs
    have hwp_eq : (τ₁.perturbedForm (φ' - φ)).wedgePow n = τ₁.wedgePow n := by
      ext x v
      rw [← hpert, hvol_g x, hc₀ x, hc₀_zero, Real.exp_zero, one_smul]
    change τ₂ = τ₁
    rw [hpert]
    exact perturbedForm_eq_of_wedgePow_eq hτ hn (hpert ▸ hτ') hwp_eq

end ClosednessAndYauProof

end TauCeti

end
