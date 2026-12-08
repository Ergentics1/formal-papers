/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IndexTheory.ChernScaling
public import PaperLib.Geometry.IndexTheory.ChernDerivative
public import PaperLib.Geometry.IndexTheory.GoodCover
public import PaperLib.Geometry.IndexTheory.ModelReduction
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Even-Dimensional Chern–Gauss–Bonnet Theorem on Modelled Manifolds

Proves `TauCeti.chernGaussBonnet_euclidean`: on a closed oriented smooth Riemannian manifold `M`
modelled on `ℝ^{2r}` (`1 ≤ r`), the integral of `chernGaussBonnetDensity` against
`riemannianVolume` equals `deRhamEulerChar (𝓡 (2 * r)) M`.

The proof picks a Morse function `f` on `M`, excises small normal balls of radius `ε` around the
finite critical set `Crit(f)` via the cutoff
`ρ_ε = 1 - ∑_{p ∈ Crit} (1 - localChernCutoff r p R_p ε)`,
applies Stokes's theorem to `ρ_ε • chernTransgressionForm o hr (normalize (mgradient f))`, and takes
`ε → 0⁺` via dominated convergence on the LHS and `tendsto_integralTopForm_localAnnulusForm` on the
RHS, identifying the limit with `deRhamEulerChar` by `deRhamEulerChar_eq_sum_morseIndex`.
-/

open Bundle CovariantDerivative FiberBundle Filter MeasureTheory Metric Set TauCeti.Manifold
open scoped ContDiff RealInnerProductSpace Manifold Topology

namespace TauCeti

public section

/-! ### Section 1: Null singletons, density continuity, and disjoint normal balls -/

section Helpers

variable {r : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M]
  [T2Space M] [IsManifold (𝓡 (2 * r)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
    (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]

omit [T2Space M] [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
  (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)] in
/-- In positive even dimension `2 * r` (`1 ≤ r`), every singleton has Riemannian volume zero. -/
theorem riemannianVolume_singleton_eq_zero (hr : 1 ≤ r)
    [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (2 * r)))
      (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    (p : M) :
    riemannianVolume (𝓡 (2 * r)) M {p} = 0 := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  have hsub : ({p} : Set M) ⊆ (extChartAt (𝓡 (2 * r)) p).source :=
    singleton_subset_iff.mpr (mem_extChartAt_source p)
  rw [riemannianVolume_eq_zero_iff_image_of_subset hsub (Module.finBasis ℝ E).addHaar,
    image_singleton]
  let _ : Nontrivial E := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
    have h0 := congrArg (fun v : E ↦ v ⟨0, by omega⟩) h
    simp at h0⟩⟩
  exact measure_singleton _

/-- The Chern–Gauss–Bonnet Euler density is continuous on a smooth Riemannian `2r`-manifold. -/
theorem continuous_chernGaussBonnetDensity
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * r))) = 2 * r) :
    Continuous (chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim) := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let _ : IsManifold (𝓡 (2 * r)) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 (2 * r)) ∞ M)
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨R, hR, hN⟩ := exists_isNormalDomain_ball (I := 𝓡 (2 * r)) (M := M) x₀
  let b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x₀) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 (2 * r)) x₀)).reindex
      (finCongr ((TauCeti.finrank_tangentSpace (I := 𝓡 (2 * r)) x₀).trans hdim))
  let e := normalOrthonormalFrame (𝓡 (2 * r)) M x₀ (Metric.ball 0 R) b
  let U : Set M := riemannianExp (𝓡 (2 * r)) M x₀ '' Metric.ball 0 R
  have hx₀U : x₀ ∈ U := ⟨0, mem_ball_self hR, riemannianExp_zero x₀⟩
  let g : M → ℝ := fun x ↦
    (1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
      ∑ σ : Equiv.Perm (Fin (2 * r)), ∑ τ : Equiv.Perm (Fin (2 * r)),
        (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
          ∏ a : Fin r, ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor x
            (e (τ ⟨2 * a.1, by omega⟩) x) (e (τ ⟨2 * a.1 + 1, by omega⟩) x)
            (e (σ ⟨2 * a.1 + 1, by omega⟩) x), e (σ ⟨2 * a.1, by omega⟩) x⟫
  have hev : chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim =ᶠ[𝓝 x₀] g := by
    filter_upwards [hN.isOpen_image.mem_nhds hx₀U] with x hx
    let bx : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x) :=
      ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt hx).toOrthonormalBasis
        (by
          convert hN.orthonormal_normalOrthonormalFrame b hx using 1
          ext i
          exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hx i)
    rw [chernGaussBonnetDensity_eq_of_orthonormalBasis (𝓡 (2 * r)) M r hdim x bx]
    have hbx (i : Fin (2 * r)) : bx i = e i x := by
      rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
      exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hx i
    simp only [g, hbx]
  have he_sm (i : Fin (2 * r)) :
      ContMDiffAt (𝓡 (2 * r)) (𝓡 (2 * r)).tangent ∞
        (fun x : M ↦ (⟨x, e i x⟩ : TangentBundle (𝓡 (2 * r)) M)) x₀ :=
    (hN.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt (hN.isOpen_image.mem_nhds hx₀U)
  have hcurv_cont (i₁ i₂ i₃ i₄ : Fin (2 * r)) :
      ContinuousAt (fun x : M ↦
        ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor x
          (e i₁ x) (e i₂ x) (e i₃ x), e i₄ x⟫) x₀ := by
    have hΩ := contMDiffAt_chernOmega i₄ i₃ (he_sm i₄) (he_sm i₃)
    have heval := hΩ.continuousAlternatingMap_bundle_apply
      (v := fun k x ↦ ![e i₁ x, e i₂ x] k)
      (fun k ↦ by fin_cases k <;> first | exact he_sm i₁ | exact he_sm i₂)
    have hscalar : ContinuousAt (fun x : M ↦ chernOmega e i₄ i₃ x ![e i₁ x, e i₂ x]) x₀ := by
      have h := (contMDiffAt_totalSpace_iff.mp heval).2.continuousAt
      exact h.congr (Filter.Eventually.of_forall fun x ↦ congrArg (chernOmega e i₄ i₃ x)
        (funext fun k ↦ by fin_cases k <;> rfl))
    exact hscalar.congr (Filter.Eventually.of_forall fun x ↦
      chernOmega_apply e i₄ i₃ x ![e i₁ x, e i₂ x])
  have hg_cont : ContinuousAt g x₀ := by
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun σ _ ↦
      tendsto_finsetSum _ fun τ _ ↦
        tendsto_const_nhds.mul (tendsto_finsetProd _ fun a _ ↦
          hcurv_cont _ _ _ _))
  exact hg_cont.congr hev.symm

/-- Any finite set `S` in a Hausdorff smooth Riemannian `2r`-manifold admits pairwise-disjoint
normal balls around its points. -/
theorem exists_disjoint_normalBalls (S : Finset M) :
    ∃ R : M → ℝ,
      (∀ p ∈ S, 0 < R p ∧ IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 (R p))) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        Disjoint (riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p))
          (riemannianExp (𝓡 (2 * r)) M q '' Metric.ball 0 (R q))) := by
  classical
  have hsep : ∀ p q : M, ∃ U V : Set M,
      IsOpen U ∧ IsOpen V ∧ (p ≠ q → p ∈ U ∧ q ∈ V ∧ Disjoint U V) := by
    intro p q
    by_cases h : p = q
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, fun hne ↦ absurd h hne⟩
    · obtain ⟨U, V, hU, hV, hpU, hqV, hdisj⟩ := t2_separation h
      exact ⟨U, V, hU, hV, fun _ ↦ ⟨hpU, hqV, hdisj⟩⟩
  choose A B hA_open hB_open hAB using hsep
  let W : M → Set M := fun p ↦ ⋂ q ∈ S.erase p, (A p q ∩ B q p)
  have hW_open (p : M) : IsOpen (W p) :=
    isOpen_biInter_finset fun q _ ↦ (hA_open p q).inter (hB_open q p)
  have hW_mem (p : M) : p ∈ W p := by
    simp only [W, mem_iInter, mem_inter_iff]
    intro q hq
    have hne : p ≠ q := (Finset.mem_erase.mp hq).1.symm
    exact ⟨(hAB p q hne).1, (hAB q p hne.symm).2.1⟩
  have hW_disj {p q : M} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
      Disjoint (W p) (W q) := by
    have h1 : W p ⊆ A p q :=
      (biInter_subset_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hq⟩)).trans inter_subset_left
    have h2 : W q ⊆ B p q :=
      (biInter_subset_of_mem (Finset.mem_erase.mpr ⟨hne, hp⟩)).trans inter_subset_right
    exact (hAB p q hne).2.2.mono h1 h2
  have hrad : ∀ p : M, ∃ r₀ > 0,
      IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 r₀) ∧
      riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 r₀ ⊆ W p := by
    intro p
    obtain ⟨R₀, hR₀, hN₀⟩ := exists_isNormalDomain_ball (I := 𝓡 (2 * r)) (M := M) p
    have hcont0 : ContinuousAt (riemannianExp (𝓡 (2 * r)) M p) 0 :=
      (hN₀.isLocalDiffeomorphOn ⟨0, mem_ball_self hR₀⟩).contMDiffAt.continuousAt
    have hpre : (riemannianExp (𝓡 (2 * r)) M p) ⁻¹' (W p) ∈
        𝓝 (0 : TangentSpace (𝓡 (2 * r)) p) :=
      hcont0.preimage_mem_nhds
        ((hW_open p).mem_nhds (by simpa [riemannianExp_zero] using hW_mem p))
    obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨min R₀ r₁, lt_min hR₀ hr₁,
      hN₀.ball (ball_subset_ball (min_le_left _ _)) (lt_min hR₀ hr₁), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hball (ball_subset_ball (min_le_right _ _) hv)
  choose R hR_pos hR_norm hR_sub using hrad
  refine ⟨R, fun p _ ↦ ⟨hR_pos p, hR_norm p⟩, fun p hp q hq hne ↦ ?_⟩
  exact (hW_disj hp hq hne).mono (hR_sub p) (hR_sub q)

end Helpers

/-! ### Section 2: Chern–Gauss–Bonnet on closed oriented manifolds modelled on `ℝ^{2r}` -/

/-- Stokes's theorem applied to `ρ_ε • chernTransgressionForm o hr s` equates the cutoff Euler
density integral with the sum of local annulus integrals around the excised critical points. -/
private theorem integral_cutoff_mul_chernGaussBonnetDensity_eq_sum {r : ℕ} (hr : 1 ≤ r)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold (𝓡 (2 * r)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
      (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (2 * r)))
      (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r)))
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * r))) = 2 * r)
    {Crit : Finset M} {R : M → ℝ}
    (hR_norm : ∀ p ∈ Crit, 0 < R p ∧ IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 (R p)))
    (hR_disj : ∀ p ∈ Crit, ∀ q ∈ Crit, p ≠ q →
      Disjoint (riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p))
        (riemannianExp (𝓡 (2 * r)) M q '' Metric.ball 0 (R q)))
    {U_grad : Set M} (hU_grad : IsOpen U_grad) (hU_grad_eq : U_grad = {x : M | x ∉ Crit})
    {s : Π x : M, TangentSpace (𝓡 (2 * r)) x}
    (hs_sm : ContMDiffOn (𝓡 (2 * r)) ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) x (s x)) U_grad)
    (hs_unit : ∀ x ∈ U_grad, ‖s x‖ = 1)
    (hK_cont : Continuous (chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim))
    {ε : ℝ} (hε : 0 < ε) (h2ε : ∀ p ∈ Crit, 2 * ε < R p)
    {ρ_ε : M → ℝ} (hρ_sm : ContMDiff (𝓡 (2 * r)) 𝓘(ℝ) ∞ ρ_ε)
    (hρ_eq_ball : ∀ {p : M}, p ∈ Crit → ∀ {x : M},
      x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p) →
        ρ_ε x = localChernCutoff r p (R p) ε x)
    (hρ_eq_one : ∀ {x : M},
      (∀ p ∈ Crit, x ∉ riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε)) →
        ρ_ε x = 1) :
    ∫ x, ρ_ε x * chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x
        ∂riemannianVolume (𝓡 (2 * r)) M =
      ∑ p ∈ Crit, integralTopForm o (localAnnulusForm o hr p (R p) ε s) := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let _ : NeZero (2 * r) := ⟨by omega⟩
  let _ : IsManifold (𝓡 (2 * r)) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 (2 * r)) ∞ M)
  let φ : RoughForm (𝓡 (2 * r)) M ℝ (2 * r - 1) :=
    fun x ↦ ρ_ε x • chernTransgressionForm o hr s x
  have hφ_sm : IsSmoothForm (𝓡 (2 * r)) 1 φ := by
    rw [isSmoothForm_def]
    intro x
    by_cases hmem : ∃ p ∈ Crit,
        x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 ε
    · rcases hmem with ⟨p, hp, hx⟩
      have hopen := isOpen_image_ball_exp (hR_norm p hp).2 (by linarith [h2ε p hp] : ε ≤ R p)
      have hzero : ∀ᶠ z in 𝓝 x, φ z = 0 := by
        filter_upwards [hopen.mem_nhds hx] with z hz
        have hzR : z ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p) :=
          image_mono (ball_subset_ball (by linarith [h2ε p hp])) hz
        simp only [φ, hρ_eq_ball hp hzR,
          localChernCutoff_eq_zero_of_mem_ball (hR_norm p hp).2 hε (h2ε p hp) hz, zero_smul]
      have hmk : (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) z (φ z)) =ᶠ[𝓝 x]
          fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) z 0 :=
        hzero.mono fun z hz ↦ by simp [hz]
      exact (contMDiff_zeroSection (n := 1) ℝ
        (fun z : M ↦ TangentSpace (𝓡 (2 * r)) z [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)
        x).congr_of_eventuallyEq hmk
    · push Not at hmem
      have hxU : x ∈ U_grad := by
        rw [hU_grad_eq]
        intro hxC
        exact hmem x hxC ⟨0, mem_ball_self hε, riemannianExp_zero x⟩
      have hη_at : ContMDiffAt (𝓡 (2 * r))
          ((𝓡 (2 * r)).prod 𝓘(ℝ, E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) ∞
          (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) z
            (chernTransgressionForm o hr s z)) x :=
        contMDiffAt_chernTransgressionForm o hr hU_grad hxU hs_sm
      exact ((hρ_sm x).smul_section hη_at).of_le (by simp)
  have hstokes := integralTopForm_castForm_mextDeriv_eq_zero
    (by omega : 2 * r - 1 + 1 = 2 * r) o hφ_sm (isClosed_tsupport _).isCompact
  have hpt : castForm (by omega : 2 * r - 1 + 1 = 2 * r) (mextDeriv φ) =
      (∑ p ∈ Crit, localAnnulusForm o hr p (R p) ε s) +
        fun x ↦ (-(ρ_ε x * chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x)) •
          riemannianVolumeForm o x := by
    funext x
    ext v
    by_cases hmem : ∃ p ∈ Crit,
        x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 ε
    · rcases hmem with ⟨p, hp, hx⟩
      have hopen := isOpen_image_ball_exp (hR_norm p hp).2 (by linarith [h2ε p hp] : ε ≤ R p)
      have hφ_ev : ∀ᶠ z in 𝓝 x, φ z = (0 : RoughForm (𝓡 (2 * r)) M ℝ (2 * r - 1)) z := by
        filter_upwards [hopen.mem_nhds hx] with z hz
        have hzR : z ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p) :=
          image_mono (ball_subset_ball (by linarith [h2ε p hp])) hz
        simp only [φ, hρ_eq_ball hp hzR,
          localChernCutoff_eq_zero_of_mem_ball (hR_norm p hp).2 hε (h2ε p hp) hz, zero_smul]
        rfl
      have hdφ0 : mextDeriv φ x = 0 := by
        rw [mextDeriv_congr_of_eventuallyEq hφ_ev, mextDeriv_zero]
        rfl
      have hρ0 : ρ_ε x = 0 := by
        have hxR : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p) :=
          image_mono (ball_subset_ball (by linarith [h2ε p hp])) hx
        rw [hρ_eq_ball hp hxR,
          localChernCutoff_eq_zero_of_mem_ball (hR_norm p hp).2 hε (h2ε p hp) hx]
      have hsum0 : (∑ q ∈ Crit, localAnnulusForm o hr q (R q) ε s) x v = 0 := by
        simp only [Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        rw [localAnnulusForm_def, castForm_apply, RoughForm.wedge_apply]
        by_cases hqp : q = p
        · subst hqp
          rw [mextDeriv_localChernCutoff_eq_zero_of_mem_ball (hR_norm q hq).2 hε
            (h2ε q hq) hx]
          simp
        · have hxR : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p) :=
            image_mono (ball_subset_ball (by linarith [h2ε p hp])) hx
          have hnot_q : x ∉ riemannianExp (𝓡 (2 * r)) M q '' Metric.closedBall 0 (2 * ε) :=
            fun hmemq ↦ Disjoint.notMem_of_mem_left (hR_disj p hp q hq (Ne.symm hqp)) hxR
              (image_mono (closedBall_subset_ball (h2ε q hq)) hmemq)
          rw [mextDeriv_localChernCutoff_eq_zero_of_not_mem_closedBall (hR_norm q hq).2 hε
            (h2ε q hq) hnot_q]
          simp
      rw [castForm_apply, hdφ0]
      change (0 : ℝ) = (∑ q ∈ Crit, localAnnulusForm o hr q (R q) ε s) x v +
        (-(ρ_ε x * chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x)) *
          riemannianVolumeForm o x v
      rw [hsum0, hρ0]
      ring
    · push Not at hmem
      have hxU : x ∈ U_grad := by
        rw [hU_grad_eq]
        intro hxC
        exact hmem x hxC ⟨0, mem_ball_self hε, riemannianExp_zero x⟩
      have hρ_d : MDifferentiableAt (𝓡 (2 * r)) 𝓘(ℝ) ρ_ε x :=
        (hρ_sm x).mdifferentiableAt (by simp)
      have hη_d : MDifferentiableAt (𝓡 (2 * r))
          ((𝓡 (2 * r)).prod 𝓘(ℝ, E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ))
          (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) z
            (chernTransgressionForm o hr s z)) x :=
        (contMDiffAt_chernTransgressionForm o hr hU_grad hxU hs_sm).mdifferentiableAt (by simp)
      rw [castForm_apply]
      have hleib := mextDeriv_fun_smul hρ_d hη_d
        (v ∘ Fin.cast (by omega : 2 * r - 1 + 1 = 2 * r))
      rw [hleib]
      have hterm2 : ρ_ε x *
          mextDeriv (chernTransgressionForm o hr s) x
            (v ∘ Fin.cast (by omega : 2 * r - 1 + 1 = 2 * r)) =
          (-(ρ_ε x * chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x)) *
            riemannianVolumeForm o x v := by
        have hdη := congrArg (fun α ↦ α v)
          (mextDeriv_chernTransgressionForm o hr hU_grad hxU hs_sm hs_unit)
        rw [castForm_apply] at hdη
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_mul] at hdη ⊢
        rw [hdη]
        ring
      have hterm1 : (mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) ρ_ε)).wedge
          (chernTransgressionForm o hr s) x
            ((v ∘ Fin.cast (by omega : 2 * r - 1 + 1 = 2 * r)) ∘
              Fin.cast (by omega : 0 + 1 + (2 * r - 1) = 2 * r - 1 + 1)) =
          (∑ p ∈ Crit, localAnnulusForm o hr p (R p) ε s) x v := by
        have hcomp :
            ((v ∘ Fin.cast (by omega : 2 * r - 1 + 1 = 2 * r)) ∘
              Fin.cast (by omega : 0 + 1 + (2 * r - 1) = 2 * r - 1 + 1)) =
            v ∘ Fin.cast (by omega : 0 + 1 + (2 * r - 1) = 2 * r) := by
          ext i; rfl
        rw [hcomp]
        simp only [Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
        by_cases hball : ∃ p ∈ Crit,
            x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p)
        · rcases hball with ⟨p, hp, hx⟩
          have hρ_ev : ρ_ε =ᶠ[𝓝 x] localChernCutoff r p (R p) ε := by
            filter_upwards [(hR_norm p hp).2.isOpen_image.mem_nhds hx] with z hz
            exact hρ_eq_ball hp hz
          have hdρ : mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) ρ_ε) x =
              mextDeriv (RoughForm.ofFunction (𝓡 (2 * r))
                (localChernCutoff r p (R p) ε)) x := by
            rw [mextDeriv_ofFunction, hρ_ev.mvfderiv_eq, ← mextDeriv_ofFunction]
          rw [RoughForm.wedge_apply, hdρ, ← RoughForm.wedge_apply]
          symm
          refine Finset.sum_eq_single_of_mem p hp (fun q hq hqp ↦ ?_) |>.trans ?_
          · have hnot_q : x ∉ riemannianExp (𝓡 (2 * r)) M q '' Metric.closedBall 0 (2 * ε) :=
              fun hmemq ↦ Disjoint.notMem_of_mem_left (hR_disj p hp q hq (Ne.symm hqp)) hx
                (image_mono (closedBall_subset_ball (h2ε q hq)) hmemq)
            rw [localAnnulusForm_def, castForm_apply, RoughForm.wedge_apply,
              mextDeriv_localChernCutoff_eq_zero_of_not_mem_closedBall (hR_norm q hq).2 hε
                (h2ε q hq) hnot_q]
            simp
          · rw [localAnnulusForm_def, castForm_apply]
        · push Not at hball
          have hcl : IsClosed
              (⋃ p ∈ Crit, riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε)) :=
            Crit.finite_toSet.isClosed_biUnion fun p hp ↦
              (isCompact_image_closedBall_exp (hR_norm p hp).2 (h2ε p hp)).isClosed
          have hx_not : x ∉
              ⋃ p ∈ Crit, riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε) := by
            simp only [mem_iUnion, exists_prop, not_exists, not_and]
            intro p hp hmemp
            exact hball p hp (image_mono (closedBall_subset_ball (h2ε p hp)) hmemp)
          have hρ_ev : ρ_ε =ᶠ[𝓝 x] Function.const M (1 : ℝ) := by
            filter_upwards [hcl.isOpen_compl.mem_nhds hx_not] with z hz
            refine hρ_eq_one fun p hp hmemp ↦ hz ?_
            exact mem_biUnion hp hmemp
          have hdρ0 : mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) ρ_ε) x = 0 := by
            rw [mextDeriv_ofFunction_apply_eq_zero_iff]
            have hmf : mfderiv (𝓡 (2 * r)) 𝓘(ℝ) ρ_ε x =
                mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (Function.const M (1 : ℝ)) x := hρ_ev.mfderiv_eq
            rw [hmf]
            exact mfderiv_const
          rw [RoughForm.wedge_apply, hdρ0]
          simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_mul, smul_zero,
            Finset.sum_const_zero]
          symm
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hnot_p : x ∉ riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε) :=
            fun hmemp ↦ hball p hp (image_mono (closedBall_subset_ball (h2ε p hp)) hmemp)
          rw [localAnnulusForm_def, castForm_apply, RoughForm.wedge_apply,
            mextDeriv_localChernCutoff_eq_zero_of_not_mem_closedBall (hR_norm p hp).2 hε
              (h2ε p hp) hnot_p]
          simp
      change _ = (∑ p ∈ Crit, localAnnulusForm o hr p (R p) ε s) x v +
        (-(ρ_ε x * chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x)) *
          riemannianVolumeForm o x v
      rw [hterm1, hterm2]
  rw [hpt] at hstokes
  let bE := (EuclideanSpace.basisFun (Fin (2 * r)) ℝ).toBasis
  have hann_int (p : M) (hp : p ∈ Crit) :
      IntegrableTopForm (localAnnulusForm o hr p (R p) ε s) := by
    have hsm : IsSmoothForm (𝓡 (2 * r)) ∞ (localAnnulusForm o hr p (R p) ε s) := by
      refine isSmoothForm_localAnnulusForm o hr (hR_norm p hp).2 hε (h2ε p hp) hU_grad ?_ hs_sm
      rintro x ⟨v, ⟨hv1, hv2⟩, rfl⟩
      rw [hU_grad_eq]
      intro hxC
      by_cases hxp : riemannianExp (𝓡 (2 * r)) M p v = p
      · have hv0 : v = 0 :=
          (hR_norm p hp).2.injOn (closedBall_subset_ball (h2ε p hp) hv1)
            (mem_ball_self (hR_norm p hp).1) (hxp.trans (riemannianExp_zero p).symm)
        apply hv2
        simpa [hv0] using hε
      · have hmem_p : riemannianExp (𝓡 (2 * r)) M p v ∈
            riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p) :=
          mem_image_of_mem _ (closedBall_subset_ball (h2ε p hp) hv1)
        have hmem_x : riemannianExp (𝓡 (2 * r)) M p v ∈
            riemannianExp (𝓡 (2 * r)) M (riemannianExp (𝓡 (2 * r)) M p v) ''
              Metric.ball 0 (R (riemannianExp (𝓡 (2 * r)) M p v)) :=
          ⟨0, mem_ball_self (hR_norm _ hxC).1, riemannianExp_zero _⟩
        exact Disjoint.notMem_of_mem_left
          (hR_disj p hp _ hxC (Ne.symm hxp)) hmem_p hmem_x
    have hsm0 : IsSmoothForm (𝓡 (2 * r)) 0 (localAnnulusForm o hr p (R p) ε s) :=
      hsm.of_le (by simp)
    exact hsm0.integrableTopForm (isClosed_tsupport _).isCompact bE
  have hsum_int : IntegrableTopForm (∑ p ∈ Crit, localAnnulusForm o hr p (R p) ε s) :=
    IntegrableTopForm.sum bE (fun p ↦ localAnnulusForm o hr p (R p) ε s) Crit hann_int
  have hvol_cont : Continuous
      (fun x : M ↦ -(ρ_ε x * chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x)) :=
    (hρ_sm.continuous.mul hK_cont).neg
  have hvol_sm : IsSmoothForm (𝓡 (2 * r)) 0
      (fun x ↦ (-(ρ_ε x * chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x)) •
        riemannianVolumeForm o x) :=
    ((isSmoothForm_riemannianVolumeForm (n := ∞) o).of_le (by simp)).fun_smul
      (contMDiff_zero_iff.mpr hvol_cont)
  have hvol_int : IntegrableTopForm
      (fun x ↦ (-(ρ_ε x * chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x)) •
        riemannianVolumeForm o x) :=
    hvol_sm.integrableTopForm (isClosed_tsupport _).isCompact bE
  rw [integralTopForm_add_of_integrable o hsum_int hvol_int,
    integralTopForm_sum o _ Crit hann_int,
    integralTopForm_smul_riemannianVolumeForm o hvol_cont (HasCompactSupport.of_compactSpace _),
    MeasureTheory.integral_neg] at hstokes
  linarith

/-- **Chern–Gauss–Bonnet Theorem on `ℝ^{2r}`-modelled closed manifolds**: for `1 ≤ r`, the
integral of `chernGaussBonnetDensity` against `riemannianVolume` equals `deRhamEulerChar`. -/
theorem chernGaussBonnet_euclidean {r : ℕ} (hr : 1 ≤ r)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold (𝓡 (2 * r)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
      (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (2 * r)))
      (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r)))
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * r))) = 2 * r) :
    ∫ x, chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x ∂riemannianVolume (𝓡 (2 * r)) M =
      (deRhamEulerChar (𝓡 (2 * r)) M : ℝ) := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let _ : NeZero (2 * r) := ⟨by omega⟩
  let _ : IsManifold (𝓡 (2 * r)) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 (2 * r)) ∞ M)
  obtain ⟨f, hf⟩ := exists_isMorse (I := 𝓡 (2 * r)) (M := M)
  let Crit : Finset M := hf.finite_criticalPoints.toFinset
  let s : Π x : M, TangentSpace (𝓡 (2 * r)) x :=
    fun x ↦ NormedSpace.normalize (Manifold.mgradient (𝓡 (2 * r)) f x)
  let U_grad : Set M := {x : M | Manifold.mgradient (𝓡 (2 * r)) f x ≠ 0}
  have hgrad_zero_iff (x : M) :
      Manifold.mgradient (𝓡 (2 * r)) f x = 0 ↔ x ∈ Crit := by
    simp only [Crit, Set.Finite.mem_toFinset, mem_criticalPoints, Manifold.mgradient_eq_zero_iff]
  have hU_grad_eq : U_grad = {x : M | x ∉ Crit} := by
    ext x; simp [U_grad, hgrad_zero_iff]
  have hgrad_sm : ContMDiff (𝓡 (2 * r)) (𝓡 (2 * r)).tangent ∞
      (fun x : M ↦ (⟨x, Manifold.mgradient (𝓡 (2 * r)) f x⟩ :
        TangentBundle (𝓡 (2 * r)) M)) :=
    fun x ↦ Manifold.contMDiffAt_mgradient (n := ∞) (by simpa using hf.contMDiff x)
  have hU_grad : IsOpen U_grad := by
    have hcont : Continuous (fun x : M ↦ ⟪Manifold.mgradient (𝓡 (2 * r)) f x,
        Manifold.mgradient (𝓡 (2 * r)) f x⟫) :=
      (ContMDiff.inner_bundle (IB := 𝓡 (2 * r)) (F := E)
        (E := fun x : M ↦ TangentSpace (𝓡 (2 * r)) x) (b := id) hgrad_sm hgrad_sm).continuous
    have heq : U_grad = (fun x : M ↦ ⟪Manifold.mgradient (𝓡 (2 * r)) f x,
        Manifold.mgradient (𝓡 (2 * r)) f x⟫) ⁻¹' {0}ᶜ := by
      ext x; simp [U_grad]
    rw [heq]; exact isOpen_compl_singleton.preimage hcont
  have hs_sm : ContMDiffOn (𝓡 (2 * r)) ((𝓡 (2 * r)).prod 𝓘(ℝ, E)) ∞
      (fun x ↦ TotalSpace.mk' E x (s x)) U_grad := fun x hx ↦
    (Manifold.contMDiffAt_normalize_mgradient (n := ∞)
      (by simpa using hf.contMDiff x) hx).contMDiffWithinAt
  have hs_unit : ∀ x ∈ U_grad, ‖s x‖ = 1 := fun x hx ↦
    NormedSpace.norm_normalize hx
  have hEu_morse : (deRhamEulerChar (𝓡 (2 * r)) M : ℝ) =
      ∑ p ∈ Crit, (-1 : ℝ) ^ manifoldMorseIndex (𝓡 (2 * r)) f p := by
    rw [deRhamEulerChar_eq_sum_morseIndex hf]
    push_cast
    rfl
  rw [hEu_morse]
  have hK_cont : Continuous (chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim) :=
    continuous_chernGaussBonnetDensity hdim
  -- Case 1: no critical points.
  by_cases hCrit : Crit = ∅
  · rw [hCrit, Finset.sum_empty]
    have hU_univ : U_grad = univ := by
      rw [hU_grad_eq, hCrit]; ext x; simp
    have hη_sm : IsSmoothForm (𝓡 (2 * r)) 1 (chernTransgressionForm o hr s) := by
      rw [isSmoothForm_def]
      intro x
      exact (contMDiffAt_chernTransgressionForm o hr hU_grad
        (by rw [hU_univ]; exact mem_univ x) hs_sm).of_le (by simp)
    have hstokes := integralTopForm_castForm_mextDeriv_eq_zero
      (by omega : 2 * r - 1 + 1 = 2 * r) o hη_sm (isClosed_tsupport _).isCompact
    have hpt : castForm (by omega : 2 * r - 1 + 1 = 2 * r)
        (mextDeriv (chernTransgressionForm o hr s)) =
        fun x ↦ -(chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x) •
          riemannianVolumeForm o x := by
      funext x
      exact mextDeriv_chernTransgressionForm o hr hU_grad
        (by rw [hU_univ]; exact mem_univ x) hs_sm hs_unit
    rw [hpt] at hstokes
    have hK_neg_cont : Continuous
        (fun x : M ↦ -(chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x)) := hK_cont.neg
    rw [integralTopForm_smul_riemannianVolumeForm o hK_neg_cont
      (HasCompactSupport.of_compactSpace _),
      MeasureTheory.integral_neg] at hstokes
    linarith
  -- Case 2: nonempty finite critical set `Crit`.
  · have hne : Crit.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCrit
    obtain ⟨R, hR_norm, hR_disj⟩ := exists_disjoint_normalBalls (r := r) Crit
    let Rmin : ℝ := Crit.inf' hne R
    have hRmin_pos : 0 < Rmin :=
      (Finset.lt_inf'_iff hne).mpr fun p hp ↦ (hR_norm p hp).1
    have hRmin_le (p : M) (hp : p ∈ Crit) : Rmin ≤ R p := Finset.inf'_le R hp
    let ρ : ℝ → M → ℝ := fun ε x ↦
      1 - ∑ p ∈ Crit, (1 - localChernCutoff r p (R p) ε x)
    -- On each normal ball `exp_p '' ball 0 (R p)`, `ρ ε` agrees with `localChernCutoff`.
    have hρ_eq_ball (ε : ℝ) {p : M} (hp : p ∈ Crit) {x : M}
        (hx : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p)) :
        ρ ε x = localChernCutoff r p (R p) ε x := by
      have hsum : ∑ q ∈ Crit, (1 - localChernCutoff r q (R q) ε x) =
          1 - localChernCutoff r p (R p) ε x := by
        refine Finset.sum_eq_single_of_mem p hp fun q hq hqp ↦ ?_
        have hnot : x ∉ riemannianExp (𝓡 (2 * r)) M q '' Metric.ball 0 (R q) :=
          Disjoint.notMem_of_mem_left (hR_disj p hp q hq hqp.symm) hx
        rw [localChernCutoff_apply_of_not_mem hnot, sub_self]
      dsimp only [ρ]
      rw [hsum]
      ring
    -- Outside all `exp_p '' closedBall 0 (2 * ε)`, `ρ ε` equals `1`.
    have hρ_eq_one (ε : ℝ) (hε : 0 < ε) {x : M}
        (hx : ∀ p ∈ Crit, x ∉ riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε)) :
        ρ ε x = 1 := by
      have hsum : ∑ p ∈ Crit, (1 - localChernCutoff r p (R p) ε x) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [localChernCutoff_eq_one_of_not_mem_closedBall hε (hx p hp), sub_self]
      dsimp only [ρ]
      rw [hsum, sub_zero]
    -- Everywhere, `0 ≤ ρ ε x ≤ 1`.
    have hρ_bounds (ε : ℝ) (x : M) : 0 ≤ ρ ε x ∧ ρ ε x ≤ 1 := by
      by_cases hmem : ∃ p ∈ Crit,
          x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p)
      · rcases hmem with ⟨p, hp, hx⟩
        rw [hρ_eq_ball ε hp hx]
        exact ⟨localChernCutoff_nonneg p (R p) ε x, localChernCutoff_le_one p (R p) ε x⟩
      · push Not at hmem
        have hsum : ∑ p ∈ Crit, (1 - localChernCutoff r p (R p) ε x) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [localChernCutoff_apply_of_not_mem (hmem p hp), sub_self]
        dsimp only [ρ]
        rw [hsum, sub_zero]
        exact ⟨zero_le_one, le_rfl⟩
    -- For `0 < ε` with `3 * ε < Rmin`, Stokes gives the exact identity at scale `ε`.
    have hstokes_ε (ε : ℝ) (hε : 0 < ε) (h3ε : 3 * ε < Rmin) :
        ∫ x, ρ ε x * chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x
            ∂riemannianVolume (𝓡 (2 * r)) M =
          ∑ p ∈ Crit, integralTopForm o (localAnnulusForm o hr p (R p) ε s) := by
      have h2ε (p : M) (hp : p ∈ Crit) : 2 * ε < R p := by
        have := hRmin_le p hp; linarith
      have hρ_sm : ContMDiff (𝓡 (2 * r)) 𝓘(ℝ) ∞ (ρ ε) := by
        refine contMDiff_const.sub (ContMDiff.sum fun p hp ↦
          contMDiff_const.sub (contMDiff_localChernCutoff (hR_norm p hp).2 hε (h2ε p hp)))
      exact integral_cutoff_mul_chernGaussBonnetDensity_eq_sum hr o hdim hR_norm hR_disj
        hU_grad hU_grad_eq hs_sm hs_unit hK_cont hε h2ε hρ_sm (hρ_eq_ball ε) (hρ_eq_one ε hε)
    -- Pass to the limit `ε → 0⁺`.
    have hRHS : Tendsto
        (fun ε ↦ ∑ p ∈ Crit, integralTopForm o (localAnnulusForm o hr p (R p) ε s))
        (𝓝[>] 0) (𝓝 (∑ p ∈ Crit, (-1 : ℝ) ^ manifoldMorseIndex (𝓡 (2 * r)) f p)) := by
      refine tendsto_finsetSum Crit fun p hp ↦ ?_
      have hp_crit : p ∈ criticalPoints (𝓡 (2 * r)) f :=
        (Set.Finite.mem_toFinset hf.finite_criticalPoints).mp hp
      have hp_nd : IsManifoldNondegenerateCriticalPoint (𝓡 (2 * r)) f p :=
        hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
          (mem_criticalPoints_iff_mfderiv_eq_zero.mp hp_crit)
      exact tendsto_integralTopForm_localAnnulusForm o hr hf.contMDiff hp_nd
        (hR_norm p hp).1 (hR_norm p hp).2
    have hLHS : Tendsto
        (fun ε ↦ ∫ x, ρ ε x * chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x
          ∂riemannianVolume (𝓡 (2 * r)) M)
        (𝓝[>] 0)
        (𝓝 (∫ x, chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x
          ∂riemannianVolume (𝓡 (2 * r)) M)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ |chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x|) ?_ ?_ ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Rmin / 3 by positivity)] with ε ⟨hε, h3ε⟩
        have hρ_cont : Continuous (ρ ε) :=
          (contMDiff_const.sub (ContMDiff.sum fun p hp ↦
            contMDiff_const.sub (contMDiff_localChernCutoff (hR_norm p hp).2 hε
              (by have := hRmin_le p hp; linarith)))).continuous
        exact (hρ_cont.mul hK_cont).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Rmin / 3 by positivity)] with ε _
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul]
        have hb := hρ_bounds ε x
        have habs : |ρ ε x| ≤ 1 := abs_le.mpr ⟨by linarith, hb.2⟩
        calc |ρ ε x| * |chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x|
            ≤ 1 * |chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x| :=
              mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          _ = |chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x| := one_mul _
      · exact hK_cont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · have hCrit_null : riemannianVolume (𝓡 (2 * r)) M (Crit : Set M) = 0 := by
          rw [← Set.biUnion_of_singleton (Crit : Set M)]
          exact (measure_biUnion_null_iff (Finset.countable_toSet Crit)).mpr fun p _ ↦
            riemannianVolume_singleton_eq_zero hr p
        have hae : ∀ᵐ x ∂riemannianVolume (𝓡 (2 * r)) M, x ∉ (Crit : Set M) := by
          rw [ae_iff]
          simpa using hCrit_null
        filter_upwards [hae] with x hx
        have hρ_tendsto : Tendsto (fun ε ↦ ρ ε x) (𝓝[>] 0) (𝓝 1) := by
          have hpos_r : ∀ p ∈ Crit, ∃ δ > 0,
              x ∉ riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * δ) := by
            intro p hp
            have hxp : x ≠ p := fun h ↦ hx (by simpa [h] using hp)
            by_cases hmem : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 (R p)
            · set v := riemannianLog (𝓡 (2 * r)) M p (Metric.ball 0 (R p)) x with hv_def
              have hv_ne : v ≠ 0 := by
                intro hv0
                apply hxp
                have h1 : riemannianExp (𝓡 (2 * r)) M p v = x := riemannianExp_riemannianLog hmem
                rw [hv0, riemannianExp_zero] at h1
                exact h1.symm
              refine ⟨min (R p / 3) (‖v‖ / 3), lt_min (by linarith [(hR_norm p hp).1])
                (by have := norm_pos_iff.mpr hv_ne; positivity), ?_⟩
              rintro ⟨w, hw, hwx⟩
              have hwR : w ∈ Metric.ball (0 : TangentSpace (𝓡 (2 * r)) p) (R p) := by
                rw [mem_closedBall_zero_iff] at hw
                rw [mem_ball_zero_iff]
                have := min_le_left (R p / 3) (‖v‖ / 3)
                linarith [(hR_norm p hp).1]
              have hwv : w = v := by
                have hlog := (hR_norm p hp).2.riemannianLog_riemannianExp hwR
                rw [hwx, ← hv_def] at hlog
                exact hlog.symm
              rw [hwv, mem_closedBall_zero_iff] at hw
              have := min_le_right (R p / 3) (‖v‖ / 3)
              have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
              linarith
            · refine ⟨R p / 3, by linarith [(hR_norm p hp).1], ?_⟩
              intro hcl
              exact hmem (image_mono (closedBall_subset_ball (by linarith [(hR_norm p hp).1])) hcl)
          choose δ hδ_pos hδ_not using hpos_r
          let δ₀ : ℝ := Crit.inf' hne fun p ↦ @dite _ (p ∈ Crit) (Classical.propDecidable _)
            (fun hp ↦ δ p hp) (fun _ ↦ 1)
          have hδ₀_pos : 0 < δ₀ := by
            refine (Finset.lt_inf'_iff hne).mpr fun p hp ↦ ?_
            simp only [hp, dite_true]
            exact hδ_pos p hp
          have hev1 : (fun ε ↦ ρ ε x) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
            filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε ⟨hε, hεδ⟩
            refine hρ_eq_one ε hε fun p hp hmemp ↦ hδ_not p hp ?_
            have hle : δ₀ ≤ δ p hp := by
              have h1 := Finset.inf'_le
                (f := fun q ↦ @dite _ (q ∈ Crit) (Classical.propDecidable _)
                  (fun hq ↦ δ q hq) (fun _ ↦ 1)) hp
              simpa [hp] using h1
            exact image_mono (closedBall_subset_closedBall (by linarith)) hmemp
          exact tendsto_const_nhds.congr' hev1.symm
        simpa using hρ_tendsto.mul_const (chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x)
    have heq_ev : (fun ε ↦ ∫ x, ρ ε x * chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x
        ∂riemannianVolume (𝓡 (2 * r)) M) =ᶠ[𝓝[>] 0]
        fun ε ↦ ∑ p ∈ Crit, integralTopForm o (localAnnulusForm o hr p (R p) ε s) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Rmin / 3 by positivity)] with ε ⟨hε, h3ε⟩
      exact hstokes_ε ε hε (by linarith)
    exact tendsto_nhds_unique (hLHS.congr' heq_ev) hRHS

end

end TauCeti
