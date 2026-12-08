module

public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckContraction

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.VectorBundle.Hom
import TauCeti.Geometry.Manifold.Riemannian.Section

/-!
# Geometric Covariance and Vanishing of the Ricci–DeTurck Residual

This module establishes the coordinate covariance of the extended metric `Gext` and the chartwise
Ricci–DeTurck PDE residual `Rgeom` across overlapping charts of a `DeTurckAtlas`, and proves that
any fixed point `A.L0 hT w = A.Nop hT hTd w hw` satisfies
`A.Rgeom hT hTd w hw s j k (slabMk z t) = 0` on every chart interior `interior (A.χ s ⁻¹' {1})`:

1. `pd2L_comm`: Schwarz symmetry `pd2L hT p q u = pd2L hT q p u`.
2. `zero_twoJet_mul_comp`: preservation of a vanishing 2-jet under smooth multiplication and
   pullback.
3. `exists_metric_matching_twoJet`: local realization of any symmetric positive-definite 2-jet in a
   chart by a global smooth Riemannian metric on `M`.
4. `recX_transform`, `Gext_transform`, `timeDerivL_Gext_transform`: overlap transformation laws.
5. `Rgeom_transform`: overlap covariance of `Rgeom` via the zero-2-jet trick and
   `deTurck_coord_formula`.
6. `Rgeom_eq_zero_of_L0_eq_Nop`: vanishing of the chartwise Ricci–DeTurck residual for every
   solution of the glued Banach-space equation `L0 w = Nop w`.
-/

public noncomputable section

open Bundle CovariantDerivative Set Filter Topology Module TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff Manifold Matrix

namespace TauCeti.Manifold

section CovarianceHelpers

/-! ### 1. Schwarz Symmetry and Vanishing 2-Jet Stability -/

/-- Schwarz symmetry of second coordinate partial derivatives on `ParabolicC2HolderSpace`. -/
theorem pd2L_comm {n : ℕ} {T : ℝ} (hT : 0 < T) (p q : Fin n)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin n)) ℝ hT)
    (pt : slab (E := EuclideanSpace ℝ (Fin n)) 0 T) :
    pd2L hT p q u pt = pd2L hT q p u pt := by
  obtain ⟨z, t, rfl⟩ : ∃ z t, slabMk z t = pt := ⟨_, _, slabMk_space_slabTime pt⟩
  simp only [pd2L_apply]
  exact second_derivative_symmetric (fun y ↦ u.hasSpatialFDerivAt t y)
    (u.hasSpatialSecondFDerivAt t z) (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)

/-- If `f` has vanishing 0-, 1-, and 2-jets at `Φ z₀` and `h`, `Φ` are `C²` at `z₀`, then
`z ↦ h z * f (Φ z)` has vanishing 0-, 1-, and 2-jets at `z₀`. -/
private theorem zero_twoJet_mul_comp
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {Φ : E₂ → E₁} {h : E₂ → ℝ} {f : E₁ → ℝ} {f' : E₁ → E₁ →L[ℝ] ℝ} {z₀ : E₂}
    (hΦ : ContDiffAt ℝ 2 Φ z₀) (hh : ContDiffAt ℝ 2 h z₀)
    (hf' : ∀ᶠ y in 𝓝 (Φ z₀), HasFDerivAt f (f' y) y)
    (hf'' : HasFDerivAt f' (0 : E₁ →L[ℝ] E₁ →L[ℝ] ℝ) (Φ z₀))
    (hf0 : f (Φ z₀) = 0) (hf'0 : f' (Φ z₀) = 0) :
    let g : E₂ → ℝ := fun z ↦ h z * f (Φ z)
    g z₀ = 0 ∧
    HasFDerivAt g (0 : E₂ →L[ℝ] ℝ) z₀ ∧
    HasFDerivAt (fderiv ℝ g) (0 : E₂ →L[ℝ] E₂ →L[ℝ] ℝ) z₀ := by
  intro g
  have hΦ_ev : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 Φ z := hΦ.eventually (by simp)
  have hh_ev : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 h z := hh.eventually (by simp)
  have hΦ_pre : ∀ᶠ z in 𝓝 z₀, HasFDerivAt f (f' (Φ z)) (Φ z) :=
    hΦ.continuousAt.preimage_mem_nhds hf'
  let g' : E₂ → E₂ →L[ℝ] ℝ := fun z ↦
    h z • ((f' (Φ z)).comp (fderiv ℝ Φ z)) + f (Φ z) • fderiv ℝ h z
  have hg_ev : ∀ᶠ z in 𝓝 z₀, HasFDerivAt g (g' z) z := by
    filter_upwards [hΦ_ev, hh_ev, hΦ_pre] with z hΦz hhz hfz
    have h1 : HasFDerivAt h (fderiv ℝ h z) z :=
      (hhz.differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt (fun w ↦ f (Φ w)) ((f' (Φ z)).comp (fderiv ℝ Φ z)) z :=
      hfz.comp z (hΦz.differentiableAt (by norm_num)).hasFDerivAt
    exact h1.mul h2
  have hg'_eq : fderiv ℝ g =ᶠ[𝓝 z₀] g' := by
    filter_upwards [hg_ev] with z hz
    exact hz.fderiv
  have hg'_z0 : g' z₀ = 0 := by
    simp [g', hf0, hf'0]
  have hg_d0 : HasFDerivAt g (0 : E₂ →L[ℝ] ℝ) z₀ := by
    rw [← hg'_z0]
    exact hg_ev.self_of_nhds
  have hΦ_d1 : HasFDerivAt Φ (fderiv ℝ Φ z₀) z₀ :=
    (hΦ.differentiableAt (by norm_num)).hasFDerivAt
  have hΦ_d2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) z₀) z₀ :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hh_d1 : HasFDerivAt h (fderiv ℝ h z₀) z₀ :=
    (hh.differentiableAt (by norm_num)).hasFDerivAt
  have hh_d2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) z₀) z₀ :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hf'_comp : HasFDerivAt (fun z ↦ f' (Φ z)) (0 : E₂ →L[ℝ] E₁ →L[ℝ] ℝ) z₀ := by
    have h := hf''.comp z₀ hΦ_d1
    rw [ContinuousLinearMap.zero_comp] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hu_d : HasFDerivAt (fun z ↦ (f' (Φ z)).comp (fderiv ℝ Φ z))
      (0 : E₂ →L[ℝ] E₂ →L[ℝ] ℝ) z₀ := by
    have h := hf'_comp.clm_comp hΦ_d2
    simpa only [hf'0, map_zero, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, add_zero] using h
  have hterm1 : HasFDerivAt (fun z ↦ h z • ((f' (Φ z)).comp (fderiv ℝ Φ z)))
      (0 : E₂ →L[ℝ] E₂ →L[ℝ] ℝ) z₀ := by
    have h := hh_d1.smul hu_d
    simp only [hf'0, ContinuousLinearMap.zero_comp, smul_zero,
      ContinuousLinearMap.smulRight_zero, add_zero] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hf_comp : HasFDerivAt (fun z ↦ f (Φ z)) (0 : E₂ →L[ℝ] ℝ) z₀ := by
    have h := hf'.self_of_nhds.comp z₀ hΦ_d1
    rw [hf'0, ContinuousLinearMap.zero_comp] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hterm2 : HasFDerivAt (fun z ↦ f (Φ z) • fderiv ℝ h z)
      (0 : E₂ →L[ℝ] E₂ →L[ℝ] ℝ) z₀ := by
    have h := hf_comp.smul hh_d2
    simp only [hf0, zero_smul, ContinuousLinearMap.zero_smulRight, add_zero] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg'_d : HasFDerivAt g' (0 : E₂ →L[ℝ] E₂ →L[ℝ] ℝ) z₀ := by
    have h := hterm1.add hterm2
    rw [add_zero] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨by simp [g, hf0], hg_d0, hg'_d.congr_of_eventuallyEq hg'_eq⟩

private theorem quadTaylor_twoJet {n : ℕ} (z₀ : EuclideanSpace ℝ (Fin n))
    (G : ℝ) (dG : Fin n → ℝ) (ddG : Fin n → Fin n → ℝ) (hddG : ∀ p q, ddG p q = ddG q p) :
    let P : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
      G + (∑ m : Fin n, dG m * (z m - z₀ m)) +
        (2⁻¹ : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ddG p q * (z p - z₀ p) * (z q - z₀ q)
    ContDiff ℝ ∞ P ∧ P z₀ = G ∧
      (∀ m, fderiv ℝ P z₀ (EuclideanSpace.single m 1) = dG m) ∧
      (∀ p q, fderiv ℝ (fderiv ℝ P) z₀ (EuclideanSpace.single p 1)
        (EuclideanSpace.single q 1) = ddG p q) := by
  intro P
  let pr (m : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj m
  have hpr_apply (m : Fin n) (z : EuclideanSpace ℝ (Fin n)) : pr m z = z m := rfl
  have hP_cd : ContDiff ℝ ∞ P := by
    have hcoord (m : Fin n) : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ z m - z₀ m) :=
      (pr m).contDiff.sub contDiff_const
    exact (contDiff_const.add (ContDiff.sum fun m _ ↦ contDiff_const.mul (hcoord m))).add
      (contDiff_const.mul (ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦
        (contDiff_const.mul (hcoord p)).mul (hcoord q)))
  have hP_val : P z₀ = G := by simp [P]
  have hP_fd (z : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt P
        ((∑ m : Fin n, dG m • pr m) +
          (2⁻¹ : ℝ) • ∑ p : Fin n, ∑ q : Fin n,
            ddG p q • ((z q - z₀ q) • pr p + (z p - z₀ p) • pr q)) z := by
    have hlin (m : Fin n) :
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w m - z₀ m) (pr m) z := by
      simpa only [sub_zero, hpr_apply] using (pr m).hasFDerivAt.fun_sub (hasFDerivAt_const (z₀ m) z)
    have h1 : HasFDerivAt (fun w ↦ ∑ m : Fin n, dG m * (w m - z₀ m))
        (∑ m : Fin n, dG m • pr m) z :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ (hlin m).const_mul (dG m)
    have h2 : HasFDerivAt
        (fun w ↦ ∑ p : Fin n, ∑ q : Fin n, ddG p q * (w p - z₀ p) * (w q - z₀ q))
        (∑ p : Fin n, ∑ q : Fin n,
          ddG p q • ((z q - z₀ q) • pr p + (z p - z₀ p) • pr q)) z := by
      refine HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ ?_
      have hpq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (w p - z₀ p) * (w q - z₀ q))
          ((z q - z₀ q) • pr p + (z p - z₀ p) • pr q) z := by
        rw [add_comm]
        exact (hlin p).mul (hlin q)
      simpa only [mul_assoc] using hpq.const_mul (ddG p q)
    have h0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ G)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) z :=
      hasFDerivAt_const G z
    have hall := (h0.add h1).add (h2.const_mul (2⁻¹ : ℝ))
    rw [zero_add] at hall
    exact hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hproj (i j : Fin n) :
      pr i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
    change (EuclideanSpace.single j (1 : ℝ)) i = _
    simp [EuclideanSpace.single, PiLp.single_apply]
  have hP_d1 (m : Fin n) : fderiv ℝ P z₀ (EuclideanSpace.single m 1) = dG m := by
    rw [(hP_fd z₀).fderiv]
    simp only [sub_self, zero_smul, add_zero, smul_zero, Finset.sum_const_zero,
      sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single m]
    · simp only [hproj, ↓reduceIte, mul_one]
    · intro i _ him; simp only [hproj, him, ↓reduceIte, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  have hP_d2 (p q : Fin n) :
      fderiv ℝ (fderiv ℝ P) z₀ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        ddG p q := by
    have hfeq : fderiv ℝ P = fun z ↦
        (∑ m : Fin n, dG m • pr m) +
          (2⁻¹ : ℝ) • ∑ i : Fin n, ∑ l : Fin n,
            ddG i l • ((z l - z₀ l) • pr i + (z i - z₀ i) • pr l) :=
      funext fun z ↦ (hP_fd z).fderiv
    have hlin (m : Fin n) : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w m - z₀ m)
        (pr m) z₀ := by
      simpa only [sub_zero, hpr_apply] using
        (pr m).hasFDerivAt.fun_sub (hasFDerivAt_const (z₀ m) z₀)
    have hsm (i l : Fin n) :
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z l - z₀ l) • pr i)
          ((pr l).smulRight (pr i)) z₀ := by
      simpa using (hlin l).smul_const (pr i)
    have hd2 : HasFDerivAt (fderiv ℝ P)
        ((2⁻¹ : ℝ) • ∑ i : Fin n, ∑ l : Fin n,
          ddG i l • ((pr l).smulRight (pr i) + (pr i).smulRight (pr l))) z₀ := by
      rw [hfeq]
      have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ ∑ m : Fin n, dG m • pr m)
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) z₀ :=
        hasFDerivAt_const _ z₀
      have hsum : HasFDerivAt
          (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, ∑ l : Fin n,
            ddG i l • ((z l - z₀ l) • pr i + (z i - z₀ i) • pr l))
          (∑ i : Fin n, ∑ l : Fin n,
            ddG i l • ((pr l).smulRight (pr i) + (pr i).smulRight (pr l))) z₀ :=
        HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
          HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
            (((hsm i l).add (hsm l i)).const_smul (ddG i l)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hall := hconst.add (hsum.const_smul (2⁻¹ : ℝ))
      rw [zero_add] at hall
      exact hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hd2.fderiv]
    simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have hsplit : ∑ i : Fin n, ∑ l : Fin n,
          ddG i l *
            (pr l (EuclideanSpace.single p 1) * pr i (EuclideanSpace.single q 1) +
              pr i (EuclideanSpace.single p 1) * pr l (EuclideanSpace.single q 1)) =
        (∑ i : Fin n, ∑ l : Fin n,
          ddG i l * (pr l (EuclideanSpace.single p 1) * pr i (EuclideanSpace.single q 1))) +
        (∑ i : Fin n, ∑ l : Fin n,
          ddG i l * (pr i (EuclideanSpace.single p 1) * pr l (EuclideanSpace.single q 1))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ i : Fin n, ∑ l : Fin n,
          ddG i l * (pr l (EuclideanSpace.single p 1) * pr i (EuclideanSpace.single q 1)) =
        ddG q p := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · simp only [hproj, ↓reduceIte, mul_one]
        · intro l _ hlp; simp only [hproj, hlp, ↓reduceIte, zero_mul, mul_zero]
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      · intro i _ hiq
        exact Finset.sum_eq_zero fun l _ ↦ by simp only [hproj, hiq, ↓reduceIte, mul_zero]
      · intro hq; exact (hq (Finset.mem_univ q)).elim
    have hs2 : ∑ i : Fin n, ∑ l : Fin n,
          ddG i l * (pr i (EuclideanSpace.single p 1) * pr l (EuclideanSpace.single q 1)) =
        ddG p q := by
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp only [hproj, ↓reduceIte, mul_one]
        · intro l _ hlq; simp only [hproj, hlq, ↓reduceIte, mul_zero]
        · intro hq; exact (hq (Finset.mem_univ q)).elim
      · intro i _ hip
        exact Finset.sum_eq_zero fun l _ ↦ by
          simp only [hproj, hip, ↓reduceIte, zero_mul, mul_zero]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
    rw [hsplit, hs1, hs2, hddG q p]
    ring
  exact ⟨hP_cd, hP_val, hP_d1, hP_d2⟩

private theorem exists_open_posDef_nhds {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV_open : IsOpen V) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ V)
    (G : Fin n → Fin n → ℝ)
    (hG_pd : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → 0 < (Matrix.of G).toQuadraticForm' ξ)
    (P : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hP_cont : ∀ a c, Continuous (P a c)) (hP_val : ∀ a c, P a c z₀ = G a c) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ z₀ ∈ W ∧ W ⊆ V ∧
      ∀ z ∈ W, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
        0 < (Matrix.of fun a c ↦ P a c z).toQuadraticForm' ξ := by
  by_cases hn0 : n = 0
  · refine ⟨V, hV_open, hz₀, Subset.rfl, fun _ _ ξ hξ ↦ False.elim (hξ ?_)⟩
    ext i; exact Fin.elim0 (hn0 ▸ i)
  · have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
      let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      refine ⟨EuclideanSpace.single i0 1, ?_⟩
      simp
    let pr (m : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj m
    have hq_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (Matrix.of G).toQuadraticForm' ξ) := by
      have : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (Matrix.of G).toQuadraticForm' ξ) =
          fun ξ ↦ ∑ a : Fin n, ∑ c : Fin n, G a c * (pr a ξ * pr c ξ) := by
        funext ξ
        simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
          change ξ a * (G a c * ξ c) = G a c * (ξ a * ξ c); ring
      rw [this]
      exact (ContDiff.sum (n := (1 : ℕ∞)) fun a _ ↦ ContDiff.sum fun c _ ↦
        contDiff_const.mul ((pr a).contDiff.mul (pr c).contDiff)).continuous
    obtain ⟨ξm, hξm_S, hξm_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hS_ne
        hq_cont.continuousOn
    have hξm_ne : ξm ≠ 0 := by
      intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hξm_S
      exact zero_ne_one hξm_S
    let c0 : ℝ := (Matrix.of G).toQuadraticForm' ξm
    have hc0_pos : 0 < c0 := hG_pd ξm hξm_ne
    have hG_lb (ξ : EuclideanSpace ℝ (Fin n)) :
        c0 * ‖ξ‖ ^ 2 ≤ (Matrix.of G).toQuadraticForm' ξ := by
      by_cases hξ : ξ = 0
      · simp [hξ]
      · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        let u : EuclideanSpace ℝ (Fin n) := ‖ξ‖⁻¹ • ξ
        have hu_S : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
        have hu_le : c0 ≤ (Matrix.of G).toQuadraticForm' u := hξm_min hu_S
        have hscale : (Matrix.of G).toQuadraticForm' u =
            (‖ξ‖⁻¹) ^ 2 * (Matrix.of G).toQuadraticForm' ξ := by
          simp only [Matrix.toQuadraticForm'_apply, u, dotProduct, Matrix.mulVec,
            PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
        rw [hscale] at hu_le
        have hmul := mul_le_mul_of_nonneg_right hu_le (sq_nonneg ‖ξ‖)
        have hcancel : (‖ξ‖⁻¹) ^ 2 * (Matrix.of G).toQuadraticForm' ξ * ‖ξ‖ ^ 2 =
            (Matrix.of G).toQuadraticForm' ξ := by
          field_simp [hnorm_pos.ne']
        linarith
    let δ : ℝ := c0 / (2 * ((n : ℝ) ^ 2 + 1))
    have hδ_pos : 0 < δ := by positivity
    have hP_ev : ∀ᶠ z in 𝓝 z₀, ∀ a c, |P a c z - G a c| < δ := by
      rw [Filter.eventually_all]
      intro a
      rw [Filter.eventually_all]
      intro c
      have hcont : ContinuousAt (fun z ↦ |P a c z - G a c|) z₀ :=
        ((hP_cont a c).continuousAt.sub continuousAt_const).abs
      have hval0 : |P a c z₀ - G a c| < δ := by rw [hP_val a c, sub_self, abs_zero]; exact hδ_pos
      exact hcont.eventually (Iio_mem_nhds hval0)
    obtain ⟨W₀, hW₀_sub, hW₀_open, hz₀_W₀⟩ :=
      eventually_nhds_iff.mp (hP_ev.and (hV_open.mem_nhds hz₀))
    refine ⟨W₀, hW₀_open, hz₀_W₀, fun z hz ↦ (hW₀_sub z hz).2, fun z hz ξ hξ ↦ ?_⟩
    have hdiff := abs_quadraticForm'_sub_le (Matrix.of fun a c ↦ P a c z) (Matrix.of G)
      hδ_pos.le (fun a c ↦ (hW₀_sub z hz).1 a c |>.le) ξ
    have hnorm_sq_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    have hD_le : (n : ℝ) ^ 2 * δ ≤ c0 / 2 := by
      have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 + 1 := le_add_of_nonneg_right zero_le_one
      have hpos : (0 : ℝ) < (n : ℝ) ^ 2 + 1 := by positivity
      calc (n : ℝ) ^ 2 * δ
          ≤ ((n : ℝ) ^ 2 + 1) * (c0 / (2 * ((n : ℝ) ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_right h1 hδ_pos.le
        _ = c0 / 2 := by field_simp [hpos.ne']
    have hlb := hG_lb ξ
    have habs : (Matrix.of G).toQuadraticForm' ξ -
        (Matrix.of fun a c ↦ P a c z).toQuadraticForm' ξ ≤ (n : ℝ) ^ 2 * δ * ‖ξ‖ ^ 2 := by
      rw [abs_sub_comm] at hdiff
      exact (le_abs_self _).trans hdiff
    have hmul : (n : ℝ) ^ 2 * δ * ‖ξ‖ ^ 2 ≤ (c0 / 2) * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hD_le (sq_nonneg _)
    have hc_pos : 0 < (c0 / 2) * ‖ξ‖ ^ 2 := mul_pos (half_pos hc0_pos) hnorm_sq_pos
    linarith

end CovarianceHelpers

section AtlasCovariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]

namespace DeTurckAtlas

variable {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  (A : DeTurckAtlas I M g₀)

/-! ### 2. Chart Bilinear Helper and Local Realization of a 2-Jet by a Smooth Metric -/

/-- Pulls back a coordinate matrix `P` on chart `s` to a continuous bilinear form on
`TangentSpace I y` when `y ∈ A.U s`. -/
def chartBilinAt (s : Fin A.N) (y : M) (hy : y ∈ A.U s)
    (P : Fin A.n → Fin A.n → ℝ) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  let e := trivializationAt E (TangentSpace I) (A.pts s)
  let hbase : y ∈ e.baseSet := by simpa [e, A.mem_U_iff] using hy
  let Φy : TangentSpace I y →L[ℝ] EuclideanSpace ℝ (Fin A.n) :=
    A.eE.toContinuousLinearMap.comp (e.continuousLinearEquivAt ℝ y hbase).toContinuousLinearMap
  ∑ a : Fin A.n, ∑ c : Fin A.n,
    P a c • ((EuclideanSpace.proj a).comp Φy).smulRight ((EuclideanSpace.proj c).comp Φy)

omit [FiniteDimensional ℝ E] in
theorem chartBilinAt_apply (s : Fin A.N) {y : M} (hy : y ∈ A.U s)
    (P : Fin A.n → Fin A.n → ℝ) (v w : TangentSpace I y) :
    let e := trivializationAt E (TangentSpace I) (A.pts s)
    let hbase : y ∈ e.baseSet := by simpa [e, A.mem_U_iff] using hy
    let ξ : EuclideanSpace ℝ (Fin A.n) := A.eE (e.continuousLinearEquivAt ℝ y hbase v)
    let η : EuclideanSpace ℝ (Fin A.n) := A.eE (e.continuousLinearEquivAt ℝ y hbase w)
    A.chartBilinAt s y hy P v w = ∑ a : Fin A.n, ∑ c : Fin A.n, P a c * (ξ a * η c) := by
  intro e hbase ξ η
  simp only [chartBilinAt, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : EuclideanSpace.proj a ξ = ξ a := rfl
  have h2 : EuclideanSpace.proj c η = η c := rfl
  change P a c * (EuclideanSpace.proj a ξ * EuclideanSpace.proj c η) = _
  rw [h1, h2]

omit [FiniteDimensional ℝ E] in
theorem chartBilinAt_frame (s : Fin A.N) {y : M} (hy : y ∈ A.U s)
    (P : Fin A.n → Fin A.n → ℝ) (j k : Fin A.n) :
    A.chartBilinAt s y hy P (A.frame s j y) (A.frame s k y) = P j k := by
  rw [A.chartBilinAt_apply s hy P]
  dsimp only
  have hfr (i : Fin A.n) :
      A.eE ((trivializationAt E (TangentSpace I) (A.pts s)).continuousLinearEquivAt
        ℝ y (by simpa [A.mem_U_iff] using hy) (A.frame s i y)) = EuclideanSpace.single i 1 := by
    have hbase : y ∈ (trivializationAt E (TangentSpace I) (A.pts s)).baseSet := by
      simpa [A.mem_U_iff] using hy
    rw [A.frame_def, (trivializationAt E (TangentSpace I) (A.pts s)).coe_continuousLinearEquivAt_eq
      hbase, continuousLinearMapAt_localFrame A.b hbase i, A.eE_basis i]
  rw [hfr j, hfr k]
  have hsingle (i a : Fin A.n) : (EuclideanSpace.single i (1 : ℝ)) a = if a = i then 1 else 0 := by
    simp [EuclideanSpace.single, PiLp.single_apply]
  simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [FiniteDimensional ℝ E] in
theorem chartBilinAt_symm (s : Fin A.N) {y : M} (hy : y ∈ A.U s)
    {P : Fin A.n → Fin A.n → ℝ} (hP : ∀ a c, P a c = P c a)
    (v w : TangentSpace I y) :
    A.chartBilinAt s y hy P v w = A.chartBilinAt s y hy P w v := by
  rw [A.chartBilinAt_apply s hy P v w, A.chartBilinAt_apply s hy P w v]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hP a c]; ring

omit [FiniteDimensional ℝ E] in
theorem chartBilinAt_self_eq_quadraticForm (s : Fin A.N) {y : M} (hy : y ∈ A.U s)
    (P : Fin A.n → Fin A.n → ℝ) (v : TangentSpace I y) :
    let e := trivializationAt E (TangentSpace I) (A.pts s)
    let hbase : y ∈ e.baseSet := by simpa [e, A.mem_U_iff] using hy
    let ξ : EuclideanSpace ℝ (Fin A.n) := A.eE (e.continuousLinearEquivAt ℝ y hbase v)
    A.chartBilinAt s y hy P v v = (Matrix.of P).toQuadraticForm' ξ := by
  intro e hbase ξ
  rw [A.chartBilinAt_apply s hy P v v]
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

omit [FiniteDimensional ℝ E] in
theorem chartBilinAt_pos (s : Fin A.N) {y : M} (hy : y ∈ A.U s)
    {P : Fin A.n → Fin A.n → ℝ}
    (hP : ∀ ξ : EuclideanSpace ℝ (Fin A.n), ξ ≠ 0 → 0 < (Matrix.of P).toQuadraticForm' ξ)
    {v : TangentSpace I y} (hv : v ≠ 0) :
    0 < A.chartBilinAt s y hy P v v := by
  rw [A.chartBilinAt_self_eq_quadraticForm s hy P v]
  let e := trivializationAt E (TangentSpace I) (A.pts s)
  have hbase : y ∈ e.baseSet := by simpa [e, A.mem_U_iff] using hy
  apply hP
  intro h0
  apply hv
  have h1 : e.continuousLinearEquivAt ℝ y hbase v = 0 := A.eE.injective (by simpa using h0)
  exact (e.continuousLinearEquivAt ℝ y hbase).injective (by rw [map_zero]; exact h1)

/-- Realize any symmetric positive-definite 2-jet `(G, dG, ddG)` at a point `z₀ ∈ A.V s` by a
global smooth Riemannian metric `g1` on `M`. -/
theorem exists_metric_matching_twoJet (s : Fin A.N) {z₀ : EuclideanSpace ℝ (Fin A.n)}
    (hz₀ : z₀ ∈ A.V s)
    (G : Fin A.n → Fin A.n → ℝ) (hG_symm : ∀ a c, G a c = G c a)
    (hG_pd : ∀ ξ : EuclideanSpace ℝ (Fin A.n), ξ ≠ 0 → 0 < (Matrix.of G).toQuadraticForm' ξ)
    (dG : Fin A.n → Fin A.n → Fin A.n → ℝ) (hdG_symm : ∀ m a c, dG m a c = dG m c a)
    (ddG : Fin A.n → Fin A.n → Fin A.n → Fin A.n → ℝ)
    (hddG_d : ∀ p q a c, ddG p q a c = ddG q p a c)
    (hddG_m : ∀ p q a c, ddG p q a c = ddG p q c a) :
    ∃ g1 : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      (∀ a c, g1.toNondegenerateMetric.chartMetric (A.pts s) (A.eE.symm z₀) (A.b a) (A.b c) =
        G a c) ∧
      (∀ m a c, fderiv ℝ
        (fun z ↦ g1.toNondegenerateMetric.chartMetric (A.pts s) (A.eE.symm z) (A.b a) (A.b c))
        z₀ (EuclideanSpace.single m 1) = dG m a c) ∧
      (∀ p q a c, fderiv ℝ (fderiv ℝ
        (fun z ↦ g1.toNondegenerateMetric.chartMetric (A.pts s) (A.eE.symm z) (A.b a) (A.b c)))
        z₀ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = ddG p q a c) := by
  classical
  let P (a c : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
    G a c + (∑ m : Fin A.n, dG m a c * (z m - z₀ m)) +
      (2⁻¹ : ℝ) * ∑ p : Fin A.n, ∑ q : Fin A.n, ddG p q a c * (z p - z₀ p) * (z q - z₀ q)
  have hP_jet (a c : Fin A.n) :=
    quadTaylor_twoJet z₀ (G a c) (fun m ↦ dG m a c) (fun p q ↦ ddG p q a c)
      (fun p q ↦ hddG_d p q a c)
  have hP_cd (a c : Fin A.n) : ContDiff ℝ ∞ (P a c) := (hP_jet a c).1
  have hP_val (a c : Fin A.n) : P a c z₀ = G a c := (hP_jet a c).2.1
  have hP_d1 (m a c : Fin A.n) :
      fderiv ℝ (P a c) z₀ (EuclideanSpace.single m 1) = dG m a c := (hP_jet a c).2.2.1 m
  have hP_d2 (p q a c : Fin A.n) :
      fderiv ℝ (fderiv ℝ (P a c)) z₀ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        ddG p q a c := (hP_jet a c).2.2.2 p q
  have hP_symm (a c : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : P a c z = P c a z := by
    simp only [P, hG_symm a c, hdG_symm _ a c, hddG_m _ _ a c]
  obtain ⟨W, hW_open, hz₀_W, hW_sub, hW_pd⟩ :=
    exists_open_posDef_nhds (A.isOpen_V s) hz₀ G hG_pd P
      (fun a c ↦ (hP_cd a c).continuous) hP_val
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_cpt, hη_supp⟩ :=
    (isCompact_singleton (x := z₀)).exists_contDiff_cutoff_eventuallyEq_one hW_open
      (singleton_subset_iff.mpr hz₀_W)
  let innerFun (y : M) : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    if hy : y ∈ A.U s then
      η (A.φ s y) • A.chartBilinAt s y hy (fun a c ↦ P a c (A.φ s y)) +
        (1 - η (A.φ s y)) • g₀.inner y
    else
      g₀.inner y
  have hsymm (y : M) (v w : TangentSpace I y) : innerFun y v w = innerFun y w v := by
    by_cases hy : y ∈ A.U s
    · simp only [innerFun, hy, ↓reduceDIte, add_apply, smul_apply, smul_eq_mul,
        A.chartBilinAt_symm s hy (fun a c ↦ hP_symm a c (A.φ s y)), g₀.symm y]
    · simp only [innerFun, hy, ↓reduceDIte, g₀.symm y]
  have hpos (y : M) (v : TangentSpace I y) (hv : v ≠ 0) : 0 < innerFun y v v := by
    by_cases hy : y ∈ A.U s
    · simp only [innerFun, hy, ↓reduceDIte, add_apply, smul_apply, smul_eq_mul]
      by_cases hWmem : A.φ s y ∈ W
      · have hη_mem : η (A.φ s y) ∈ Icc 0 1 := hη_rng (mem_range_self _)
        have hp1 : 0 < A.chartBilinAt s y hy (fun a c ↦ P a c (A.φ s y)) v v :=
          A.chartBilinAt_pos s hy (hW_pd (A.φ s y) hWmem) hv
        have hp2 : 0 < g₀.inner y v v := g₀.pos y v hv
        by_cases h0 : η (A.φ s y) = 0
        · rw [h0]; linarith
        · have h1 : 0 < η (A.φ s y) * A.chartBilinAt s y hy (fun a c ↦ P a c (A.φ s y)) v v :=
            mul_pos (lt_of_le_of_ne hη_mem.1 (Ne.symm h0)) hp1
          have h2 : 0 ≤ (1 - η (A.φ s y)) * g₀.inner y v v :=
            mul_nonneg (sub_nonneg.mpr hη_mem.2) hp2.le
          linarith
      · have hη0 : η (A.φ s y) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h ↦ hWmem (hη_supp h))
        rw [hη0]; simp [g₀.pos y v hv]
    · simp only [innerFun, hy, ↓reduceDIte]
      exact g₀.pos y v hv
  have hsm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) y (innerFun y)) := by
    intro y₀
    by_cases hy₀ : y₀ ∈ A.U s
    · let e := trivializationAt E (TangentSpace I) (A.pts s)
      have hbase_eq : e.baseSet = A.U s := by ext y; simp [e, A.mem_U_iff]
      have hφ_cm : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin A.n)) ∞ (A.φ s) (A.U s) := by
        have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I (A.pts s)) (A.U s) := by
          rw [← hbase_eq]
          simpa [e, extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := A.pts s)
        have hφeq : A.φ s = A.eE ∘ extChartAt I (A.pts s) := funext fun y ↦ A.φ_def s y
        rw [hφeq]
        exact A.eE.contDiff.contMDiff.comp_contMDiffOn h1
      have hcomp_sm (j k : Fin A.n) :
          ContMDiffOn I 𝓘(ℝ) ∞
            (fun y : M ↦ innerFun y (e.localFrame A.b j y) (e.localFrame A.b k y)) e.baseSet := by
        have hηφ : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ η (A.φ s y)) (A.U s) :=
          hη_cd.contMDiff.comp_contMDiffOn hφ_cm
        have hPφ : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ P j k (A.φ s y)) (A.U s) :=
          (hP_cd j k).contMDiff.comp_contMDiffOn hφ_cm
        have hg0φ : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ A.G₀ s (A.φ s y) j k) (A.U s) :=
          (A.contDiffOn_G₀ s j k).contMDiffOn.comp hφ_cm (fun y hy ↦ A.φ_mem_V hy)
        have hcomb : ContMDiffOn I 𝓘(ℝ) ∞
            (fun y ↦ η (A.φ s y) * P j k (A.φ s y) + (1 - η (A.φ s y)) * A.G₀ s (A.φ s y) j k)
            (A.U s) :=
          (hηφ.mul hPφ).add ((contMDiffOn_const.sub hηφ).mul hg0φ)
        rw [hbase_eq]
        refine hcomb.congr fun y hy ↦ ?_
        simp only [innerFun, hy, ↓reduceDIte, add_apply, smul_apply, smul_eq_mul]
        rw [← A.frame_def s j y, ← A.frame_def s k y, A.chartBilinAt_frame s hy, A.G₀_eq_inner hy]
      have hinner_sm (j : Fin A.n) :
          ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
            (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
              (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
              y (innerFun y (e.localFrame A.b j y))) e.baseSet := by
        let eTriv := trivializationAt ℝ (Bundle.Trivial M ℝ) (A.pts s)
        refine contMDiffOn_hom_of_localFrame (J := I) (I := I) (n := ∞) (e := e) (e' := eTriv)
          (b := A.b) (f := id) (u := e.baseSet) contMDiffOn_id
          (fun y hy ↦ ⟨hy, by simp [eTriv]⟩) fun k ↦ ?_
        intro y hy
        rw [contMDiffWithinAt_totalSpace_iff (F := ℝ) (E := Bundle.Trivial M ℝ)]
        refine ⟨contMDiffWithinAt_id, ?_⟩
        exact (hcomp_sm j k y hy).congr (fun x _ ↦ by simp) (by simp)
      have hsm_on : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
            (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
            y (innerFun y)) e.baseSet := by
        let eDual := e.continuousLinearMap (RingHom.id ℝ)
          (trivializationAt ℝ (Bundle.Trivial M ℝ) (A.pts s))
        refine contMDiffOn_hom_of_localFrame (J := I) (I := I) (n := ∞) (e := e) (e' := eDual)
          (b := A.b) (f := id) (u := e.baseSet) contMDiffOn_id
          (fun y hy ↦ ⟨hy, by simp [eDual, hy]⟩) hinner_sm
      exact hsm_on.contMDiffAt (e.open_baseSet.mem_nhds (hbase_eq.symm ▸ hy₀))
    · let K : Set M := A.φInv s '' tsupport η
      have hK_cpt : IsCompact K :=
        hη_cpt.isCompact.image_of_continuousOn
          ((A.continuousOn_φInv s).mono (hη_supp.trans hW_sub))
      have hK_open : IsOpen Kᶜ := hK_cpt.isClosed.isOpen_compl
      have hy₀_compl : y₀ ∈ Kᶜ := by
        rintro ⟨z, hz, rfl⟩
        exact hy₀ (A.φInv_mem_U (hW_sub (hη_supp hz)))
      refine (g₀.contMDiff y₀).congr_of_eventuallyEq ?_
      filter_upwards [hK_open.mem_nhds hy₀_compl] with y hy
      have heq : innerFun y = g₀.inner y := by
        by_cases hyU : y ∈ A.U s
        · have hnot : A.φ s y ∉ tsupport η := by
            intro hmem
            exact hy ⟨A.φ s y, hmem, A.φInv_φ hyU⟩
          have hη0 : η (A.φ s y) = 0 := image_eq_zero_of_notMem_tsupport hnot
          simp [innerFun, hyU, hη0]
        · simp [innerFun, hyU]
      exact congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y) heq
  let bSec : BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ := ⟨innerFun, hsm⟩
  let g1 : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    ContMDiffRiemannianMetric.ofPositiveDefiniteSection bSec
      ((mem_positiveDefiniteBilinearSections _).2
        ⟨(mem_symmetricBilinearSections _).2 hsymm, hpos⟩)
  -- Step 5: Near `z₀`, chart-`s` matrix of `g1` equals `P`.
  have hchart_ev (a c : Fin A.n) :
      (fun z ↦ g1.toNondegenerateMetric.chartMetric (A.pts s) (A.eE.symm z) (A.b a) (A.b c))
        =ᶠ[𝓝 z₀] P a c := by
    filter_upwards [hη_one z₀ rfl, (A.isOpen_V s).mem_nhds hz₀] with z hηz hzV
    have hηz1 : η z = 1 := hηz
    have hyU : A.φInv s z ∈ A.U s := A.φInv_mem_U hzV
    have hφy : A.φ s (A.φInv s z) = z := A.φ_φInv hzV
    have hcm : g1.toNondegenerateMetric.chartMetric (A.pts s) (A.eE.symm z) (A.b a) (A.b c) =
        g1.inner (A.φInv s z) (A.frame s a (A.φInv s z)) (A.frame s c (A.φInv s z)) := by
      have h1 := g1.toNondegenerateMetric.chartMetric_extChartAt_apply_basis A.b
        (A.mem_U_iff.1 hyU) a c
      have h2 : extChartAt I (A.pts s) (A.φInv s z) = A.eE.symm z := by
        rw [A.φInv_def]; exact (extChartAt I (A.pts s)).right_inv (A.mem_V_iff.1 hzV)
      rw [h2] at h1
      simpa only [A.frame_def, ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using h1
    rw [hcm, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
    change innerFun (A.φInv s z) (A.frame s a (A.φInv s z)) (A.frame s c (A.φInv s z)) = P a c z
    simp only [innerFun, hyU, ↓reduceDIte, hφy, hηz1, one_smul, sub_self, zero_smul, add_zero]
    exact A.chartBilinAt_frame s hyU (fun p q ↦ P p q z) a c
  refine ⟨g1, fun a c ↦ ?_, fun m a c ↦ ?_, fun p q a c ↦ ?_⟩
  · exact ((hchart_ev a c).self_of_nhds).trans (hP_val a c)
  · rw [(hchart_ev a c).fderiv_eq, hP_d1 m a c]
  · rw [((hchart_ev a c).fderiv).fderiv_eq, hP_d2 p q a c]

/-! ### 3. Overlap Transformation Laws for `recX`, `Gext`, and `timeDerivL Gext` -/

omit [FiniteDimensional ℝ E] in
theorem recX_transform {T : ℝ} (hT : 0 < T) (u : A.AmbX hT)
    {s r : Fin A.N} {y : M} (hs : y ∈ A.U s) (hr : y ∈ A.U r)
    (hζs : A.ζ s (A.φ s y) = 1) (hζr : A.ζ r (A.φ r y) = 1)
    (t : Icc (0 : ℝ) T) (j k : Fin A.n) :
    A.recX hT u s j k (slabMk (A.φ s y) t) =
      ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
          A.recX hT u r a c (slabMk (A.φ r y) t) := by
  simp only [A.recX_apply, space_slabMk, slabSpaceMap_slabMk]
  exact A.sum_weight_overlap hs hr hζs hζr
    (fun m p q z ↦ u m p q (slabMk z t)) j k

theorem Gext_transform {T : ℝ} (hT : 0 < T) (w : A.TensorX hT)
    {s r : Fin A.N} {y : M} (hs : y ∈ A.U s) (hr : y ∈ A.U r)
    (hζs : A.ζ s (A.φ s y) = 1) (hζr : A.ζ r (A.φ r y) = 1)
    (t : Icc (0 : ℝ) T) (j k : Fin A.n) :
    A.Gext hT w s j k (slabMk (A.φ s y) t) =
      ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
          A.Gext hT w r a c (slabMk (A.φ r y) t) := by
  have heval (m : Fin A.N) (hζm : A.ζ m (A.φ m y) = 1) (p q : Fin A.n) :
      A.Gext hT w m p q (slabMk (A.φ m y) t) =
        A.G₀ m (A.φ m y) p q + (t : ℝ) * A.H1 m (A.φ m y) p q +
          A.recX hT w.1 m p q (slabMk (A.φ m y) t) := by
    rw [A.Gext_def, A.Gbase_def, ParabolicC2HolderSpace.add_apply,
      ParabolicC2HolderSpace.add_apply, A.G0CutC2_apply, A.linH1C2_apply]
    simp only [space_slabMk, time_slabMk, A.G0Cut_eq_G₀_of_ζ_eq_one hζm,
      A.H1Cut_eq_H1_of_ζ_eq_one hζm]
  rw [heval s hζs j k, A.G₀_transform hs hr j k, A.H1_transform hs hr j k,
    A.recX_transform hT w.1 hs hr hζs hζr t j k]
  simp_rw [heval r hζr]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

theorem timeDerivL_Gext_transform {T : ℝ} (hT : 0 < T) (w : A.TensorX hT)
    {s r : Fin A.N} {y : M} (hs : y ∈ A.U s) (hr : y ∈ A.U r)
    (hζs : A.ζ s (A.φ s y) = 1) (hζr : A.ζ r (A.φ r y) = 1)
    (t : Icc (0 : ℝ) T) (j k : Fin A.n) :
    ParabolicC2HolderSpace.timeDerivL (A.Gext hT w s j k) (slabMk (A.φ s y) t) =
      ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
          ParabolicC2HolderSpace.timeDerivL (A.Gext hT w r a c) (slabMk (A.φ r y) t) := by
  have hd_lhs : HasDerivWithinAt
      (fun τ ↦ A.Gext hT w s j k (slabMk (A.φ s y) (projIcc 0 T hT.le τ)))
      (ParabolicC2HolderSpace.timeDerivL (A.Gext hT w s j k) (slabMk (A.φ s y) t))
      (Icc 0 T) t := by
    have h := (A.Gext hT w s j k).hasTimeDerivWithinAt (A.φ s y) t
    simpa only [ParabolicC2HolderSpace.timeExtension_def] using h
  have hd_rhs : HasDerivWithinAt
      (fun τ ↦ ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
          A.Gext hT w r a c (slabMk (A.φ r y) (projIcc 0 T hT.le τ)))
      (∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
          ParabolicC2HolderSpace.timeDerivL (A.Gext hT w r a c) (slabMk (A.φ r y) t))
      (Icc 0 T) t := by
    refine HasDerivWithinAt.fun_sum (u := Finset.univ) fun a _ ↦
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun c _ ↦ ?_
    have h := (A.Gext hT w r a c).hasTimeDerivWithinAt (A.φ r y) t
    simp only [ParabolicC2HolderSpace.timeExtension_def] at h
    exact h.const_mul (A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k)
  have hfun : (fun τ ↦ A.Gext hT w s j k (slabMk (A.φ s y) (projIcc 0 T hT.le τ))) =
      fun τ ↦ ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
          A.Gext hT w r a c (slabMk (A.φ r y) (projIcc 0 T hT.le τ)) := by
    funext τ
    exact A.Gext_transform hT w hs hr hζs hζr (projIcc 0 T hT.le τ) j k
  rw [hfun] at hd_lhs
  have h1 := hd_lhs.derivWithin (uniqueDiffOn_Icc hT _ t.2)
  have h2 := hd_rhs.derivWithin (uniqueDiffOn_Icc hT _ t.2)
  exact h1.symm.trans h2

/-! ### 4. Coordinate Covariance of `Rgeom` and Residual Vanishing -/

/-- Any smooth Riemannian metric `g1` whose chart-`m` 2-jet at `A.φ m y` matches `A.Gext hT w m`
at `(A.φ m y, t)` realizes the chartwise residual `A.Rgeom` as
`∂_t Gext - (-2 Ric(g1) + ℒ_{W(g1, g₀)} g1)` evaluated on the chart-`m` local frame. -/
theorem Rgeom_eq_geometric_of_matching_twoJet
    {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) (w : A.TensorX hT) (hw : ‖w‖ ≤ 1)
    (g1 : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {m : Fin A.N} {y : M} (hm : y ∈ A.U m) (hζm : A.ζ m (A.φ m y) = 1)
    (t : Icc (0 : ℝ) T)
    (h0 : ∀ a c, g1.toNondegenerateMetric.chartMetric (A.pts m) (A.eE.symm (A.φ m y))
        (A.b a) (A.b c) = A.Gext hT w m a c (slabMk (A.φ m y) t))
    (h1 : ∀ p a c, fderiv ℝ (fun z ↦ g1.toNondegenerateMetric.chartMetric (A.pts m)
        (A.eE.symm z) (A.b a) (A.b c)) (A.φ m y) (EuclideanSpace.single p 1) =
        pd1L hT p (A.Gext hT w m a c) (slabMk (A.φ m y) t))
    (h2 : ∀ p q a c, fderiv ℝ (fderiv ℝ (fun z ↦ g1.toNondegenerateMetric.chartMetric (A.pts m)
        (A.eE.symm z) (A.b a) (A.b c))) (A.φ m y)
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        pd2L hT p q (A.Gext hT w m a c) (slabMk (A.φ m y) t))
    (j k : Fin A.n) :
    A.Rgeom hT hTd w hw m j k (slabMk (A.φ m y) t) =
      ParabolicC2HolderSpace.timeDerivL (A.Gext hT w m j k) (slabMk (A.φ m y) t) -
        ((-2 : ℝ) * metricRicciCLM g1 y (A.frame m j y) (A.frame m k y) +
          metricLieDeriv g1 (deTurckField g1 g₀) y (A.frame m j y) (A.frame m k y)) := by
  let z := A.φ m y
  have hzV : z ∈ A.V m := A.φ_mem_V hm
  have hz_tgt : A.eE.symm z ∈ (extChartAt I (A.pts m)).target := A.mem_V_iff.1 hzV
  have hform := deTurck_coord_formula g1 g₀ A.b (A.pts m) hz_tgt j k
  dsimp only at hform
  have hy_eq : (extChartAt I (A.pts m)).symm (A.eE.symm z) = y := by
    rw [← A.φInv_def]; exact A.φInv_φ hm
  rw [hy_eq] at hform
  have hcm_cd (a c : Fin A.n) : ContDiffAt ℝ 2
      (fun u : E ↦ g1.toNondegenerateMetric.chartMetric (A.pts m) u (A.b a) (A.b c))
      (A.eE.symm z) :=
    ((((g1.toNondegenerateMetric.contDiffOn_chartMetric (A.pts m)).contDiffAt
      ((isOpen_extChartAt_target (A.pts m)).mem_nhds hz_tgt)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const).of_le (by simp)
  have hG_eq : (fun a c ↦ g1.toNondegenerateMetric.chartMetric (A.pts m) (A.eE.symm z)
      (A.b a) (A.b c)) = fun a c ↦ A.Gext hT w m a c (slabMk z t) :=
    funext fun a ↦ funext fun c ↦ h0 a c
  have hdG_eq : (fun p a c ↦ fderiv ℝ (fun z' ↦
        g1.toNondegenerateMetric.chartMetric (A.pts m) z' (A.b a) (A.b c)) (A.eE.symm z) (A.b p)) =
      fun p a c ↦ pd1L hT p (A.Gext hT w m a c) (slabMk z t) := by
    funext p a c
    rw [← A.fderiv_comp_eE_symm ((hcm_cd a c).differentiableAt (by norm_num)) p, h1 p a c]
  have hddG_eq (p q : Fin A.n) :
      fderiv ℝ (fun z' ↦ fderiv ℝ (fun z'' ↦
          g1.toNondegenerateMetric.chartMetric (A.pts m) z'' (A.b j) (A.b k)) z' (A.b q))
        (A.eE.symm z) (A.b p) =
      pd2L hT p q (A.Gext hT w m j k) (slabMk z t) := by
    rw [← A.fderiv_fderiv_comp_eE_symm (hcm_cd j k) p q, h2 p q j k]
  rw [hG_eq, hdG_eq] at hform
  simp_rw [hddG_eq] at hform
  have hGinv_symm : ∀ a c, (Matrix.of fun p q ↦ A.Gext hT w m p q (slabMk z t))⁻¹ a c =
      (Matrix.of fun p q ↦ A.Gext hT w m p q (slabMk z t))⁻¹ c a := by
    have hs : (Matrix.of fun p q ↦ A.Gext hT w m p q (slabMk z t)).IsSymm := by
      ext a c; simp [A.Gext_symm hT w m]
    intro a c
    have hst : ((Matrix.of fun p q ↦ A.Gext hT w m p q (slabMk z t))⁻¹)ᵀ =
        (Matrix.of fun p q ↦ A.Gext hT w m p q (slabMk z t))⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hs.eq]
    exact congrArg (fun M : Matrix (Fin A.n) (Fin A.n) ℝ ↦ M c a) hst
  have hdG_symm : ∀ p a c,
      pd1L hT p (A.Gext hT w m a c) (slabMk z t) =
        pd1L hT p (A.Gext hT w m c a) (slabMk z t) := fun p a c ↦ by
    rw [A.Gext_symm hT w m a c]
  have hlow_eq : A.deTurckLowH hT hTd hw m j k (slabMk z t) =
      deTurckLowerOrder g₀ A.b (A.pts m) (A.eE.symm z)
        (fun a c ↦ A.Gext hT w m a c (slabMk z t))
        (fun p a c ↦ pd1L hT p (A.Gext hT w m a c) (slabMk z t)) j k := by
    rw [A.deTurckLowH_apply, space_slabMk]
    rw [deTurckLowAlg_eq_raw_of_symm _ _ _ _ _ hGinv_symm hdG_symm j k]
    exact A.deTurckLowAlgRaw_eq_deTurckLowerOrder hζm _ _ j k
  rw [A.Rgeom_def, HolderSpace.sub_apply, HolderSpace.sub_apply, HolderSpace.sum_apply, hlow_eq]
  have hprinc : (∑ p : Fin A.n, (∑ q : Fin A.n,
        A.GextInv hT hTd hw m p q * pd2L hT p q (A.Gext hT w m j k)) (slabMk z t)) =
      ∑ p : Fin A.n, ∑ q : Fin A.n,
        (Matrix.of fun a c ↦ A.Gext hT w m a c (slabMk z t))⁻¹ p q *
          pd2L hT p q (A.Gext hT w m j k) (slabMk z t) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [HolderSpace.sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [HolderSpace.mul_apply, A.GextInv_apply]
  rw [hprinc, A.frame_def m j y, A.frame_def m k y, hform]
  ring

/-- Overlap covariance of `A.Rgeom`: whenever `y ∈ A.U s ∩ A.U r` lies in the interiors of both
`{ζ_s = 1}` and `{ζ_r = 1}`, `Rgeom` transforms as a covariant symmetric 2-tensor. -/
theorem Rgeom_transform {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet)
    (w : A.TensorX hT) (hw : ‖w‖ ≤ 1)
    {s r : Fin A.N} {y : M} (hs : y ∈ A.U s) (hr : y ∈ A.U r)
    (hζs_int : A.φ s y ∈ interior (A.ζ s ⁻¹' {1}))
    (hζr_int : A.φ r y ∈ interior (A.ζ r ⁻¹' {1}))
    (t : Icc (0 : ℝ) T) (j k : Fin A.n) :
    A.Rgeom hT hTd w hw s j k (slabMk (A.φ s y) t) =
      ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
          A.Rgeom hT hTd w hw r a c (slabMk (A.φ r y) t) := by
  let zs := A.φ s y
  let zr := A.φ r y
  have hzs_V : zs ∈ A.V s := A.φ_mem_V hs
  have hzr_V : zr ∈ A.V r := A.φ_mem_V hr
  have hζs : A.ζ s zs = 1 := interior_subset hζs_int
  have hζr : A.ζ r zr = 1 := interior_subset hζr_int
  -- Step 1: Realize the chart-`s` 2-jet of `Gext hT w` at `(zs, t)` by a smooth metric `g1`.
  obtain ⟨g1, hg_0s, hg_1s, hg_2s⟩ := A.exists_metric_matching_twoJet s hzs_V
    (fun a c ↦ A.Gext hT w s a c (slabMk zs t))
    (fun a c ↦ by rw [A.Gext_symm hT w s a c])
    (fun ξ hξ ↦ lt_of_lt_of_le (mul_pos A.cPd_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ)))
      (A.cPd_le_Gext_quadraticForm hT hTd hw s (slabMk zs t) ξ))
    (fun m a c ↦ pd1L hT m (A.Gext hT w s a c) (slabMk zs t))
    (fun m a c ↦ by rw [A.Gext_symm hT w s a c])
    (fun p q a c ↦ pd2L hT p q (A.Gext hT w s a c) (slabMk zs t))
    (fun p q a c ↦ pd2L_comm hT p q (A.Gext hT w s a c) (slabMk zs t))
    (fun p q a c ↦ by rw [A.Gext_symm hT w s a c])
  -- Step 2: Transfer the matching 2-jet from chart `s` to chart `r` via the zero-2-jet trick.
  let gs (a c : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
    g1.toNondegenerateMetric.chartMetric (A.pts s) (A.eE.symm z) (A.b a) (A.b c)
  let gr (a c : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
    g1.toNondegenerateMetric.chartMetric (A.pts r) (A.eE.symm z) (A.b a) (A.b c)
  let Δs (a c : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
    gs a c z - A.Gext hT w s a c (slabMk z t)
  let Δr (a c : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
    gr a c z - A.Gext hT w r a c (slabMk z t)
  have hgs_cd (a c : Fin A.n) : ContDiffOn ℝ ∞ (gs a c) (A.V s) := by
    have hcm : ContDiffOn ℝ ∞
        (fun u : E ↦ g1.toNondegenerateMetric.chartMetric (A.pts s) u (A.b a) (A.b c))
        (extChartAt I (A.pts s)).target :=
      ((g1.toNondegenerateMetric.contDiffOn_chartMetric (A.pts s)).clm_apply
        contDiffOn_const).clm_apply contDiffOn_const
    exact hcm.comp A.eE.symm.contDiff.contDiffOn fun z hz ↦ A.mem_V_iff.1 hz
  have hgr_cd (a c : Fin A.n) : ContDiffOn ℝ ∞ (gr a c) (A.V r) := by
    have hcm : ContDiffOn ℝ ∞
        (fun u : E ↦ g1.toNondegenerateMetric.chartMetric (A.pts r) u (A.b a) (A.b c))
        (extChartAt I (A.pts r)).target :=
      ((g1.toNondegenerateMetric.contDiffOn_chartMetric (A.pts r)).clm_apply
        contDiffOn_const).clm_apply contDiffOn_const
    exact hcm.comp A.eE.symm.contDiff.contDiffOn fun z hz ↦ A.mem_V_iff.1 hz
  have hΔs_jet (a c : Fin A.n) :
      let Δs' : EuclideanSpace ℝ (Fin A.n) → EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ :=
        fun z ↦ fderiv ℝ (gs a c) z -
          ParabolicC2HolderSpace.spatialFDerivL (A.Gext hT w s a c) (slabMk z t)
      (∀ᶠ z in 𝓝 zs, HasFDerivAt (Δs a c) (Δs' z) z) ∧
      HasFDerivAt Δs' (0 : EuclideanSpace ℝ (Fin A.n) →L[ℝ]
        EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ) zs ∧
      Δs a c zs = 0 ∧
      Δs' zs = 0 := by
    intro Δs'
    have hgs2 : ContDiffAt ℝ 2 (gs a c) zs :=
      ((hgs_cd a c).contDiffAt ((A.isOpen_V s).mem_nhds hzs_V)).of_le (by simp)
    have h1 : ∀ᶠ z in 𝓝 zs, HasFDerivAt (Δs a c) (Δs' z) z := by
      filter_upwards [hgs2.eventually (by simp)] with z hz
      exact (hz.differentiableAt (by norm_num)).hasFDerivAt.sub
        ((A.Gext hT w s a c).hasSpatialFDerivAt t z)
    have h0 : Δs a c zs = 0 := sub_eq_zero.mpr (hg_0s a c)
    have h1_0 : Δs' zs = 0 := by
      ext v
      have hv : v = ∑ m : Fin A.n, v.ofLp m • EuclideanSpace.single m 1 := by
        ext i
        have hsum : (∑ m : Fin A.n, v.ofLp m • EuclideanSpace.single m (1 : ℝ)).ofLp i =
            ∑ m : Fin A.n, (v.ofLp m • EuclideanSpace.single m (1 : ℝ)).ofLp i := by
          induction (Finset.univ : Finset (Fin A.n)) using Finset.cons_induction with
          | empty => simp
          | cons m u hm ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
        rw [hsum]
        simp [PiLp.single_apply]
      rw [hv, map_sum]
      simp only [map_smul, zero_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hm : Δs' zs (EuclideanSpace.single m 1) = 0 := by
        simp only [Δs', sub_apply, sub_eq_zero]
        rw [hg_1s m a c, pd1L_apply]
      rw [hm, smul_zero]
    have h2_0 : fderiv ℝ (fderiv ℝ (gs a c)) zs -
        ParabolicC2HolderSpace.spatialSecondFDerivL (A.Gext hT w s a c) (slabMk zs t) = 0 := by
      ext u v
      have hexp (x : EuclideanSpace ℝ (Fin A.n)) :
          x = ∑ m : Fin A.n, x.ofLp m • EuclideanSpace.single m 1 := by
        ext i
        have hsum : (∑ m : Fin A.n, x.ofLp m • EuclideanSpace.single m (1 : ℝ)).ofLp i =
            ∑ m : Fin A.n, (x.ofLp m • EuclideanSpace.single m (1 : ℝ)).ofLp i := by
          induction (Finset.univ : Finset (Fin A.n)) using Finset.cons_induction with
          | empty => simp
          | cons m t' hm ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
        rw [hsum]
        simp [PiLp.single_apply]
      rw [hexp u, map_sum]
      simp only [sum_apply, map_smul, smul_apply, zero_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [hexp v, map_sum]
      simp only [map_smul]
      rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hpq : (fderiv ℝ (fderiv ℝ (gs a c)) zs -
          ParabolicC2HolderSpace.spatialSecondFDerivL (A.Gext hT w s a c) (slabMk zs t))
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = 0 := by
        simp only [sub_apply, sub_eq_zero]
        rw [hg_2s p q a c, pd2L_apply]
      rw [hpq, smul_zero, smul_zero]
    have hd2 : HasFDerivAt Δs'
        (0 : EuclideanSpace ℝ (Fin A.n) →L[ℝ] EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ) zs := by
      rw [← h2_0]
      exact (((hgs2.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt).sub ((A.Gext hT w s a c).hasSpatialSecondFDerivAt t zs)
    exact ⟨h1, hd2, h0, h1_0⟩
  have hzr_W : zr ∈ A.W r s := A.φ_mem_W hr hs
  have hΦ_zr : A.Φ s r zr = zs := A.Φ_apply_φ hr
  have hΔr_ev (a c : Fin A.n) :
      Δr a c =ᶠ[𝓝 zr] fun z' ↦ ∑ p : Fin A.n, ∑ q : Fin A.n,
        (A.J s r z' p a * A.J s r z' q c) * Δs p q (A.Φ s r z') := by
    have hΦ_cont : ContinuousAt (A.Φ s r) zr :=
      ((A.contDiffOn_Φ s r).continuousOn.continuousAt ((A.isOpen_W r s).mem_nhds hzr_W))
    have hmem_s : ∀ᶠ z' in 𝓝 zr, A.Φ s r z' ∈ interior (A.ζ s ⁻¹' {1}) :=
      hΦ_cont.preimage_mem_nhds (isOpen_interior.mem_nhds (hΦ_zr.symm ▸ hζs_int))
    filter_upwards [(A.isOpen_W r s).mem_nhds hzr_W, isOpen_interior.mem_nhds hζr_int, hmem_s]
      with z' hz'W hz'ζr hz'ζs
    have hz'V : z' ∈ A.V r := (A.mem_W_iff.1 hz'W).1
    have hy'Ur : A.φInv r z' ∈ A.U r := A.φInv_mem_U hz'V
    have hy'Us : A.φInv r z' ∈ A.U s := (A.mem_W_iff.1 hz'W).2
    have hφr' : A.φ r (A.φInv r z') = z' := A.φ_φInv hz'V
    have hφs' : A.φ s (A.φInv r z') = A.Φ s r z' := (A.Φ_def s r z').symm
    have hgr_tr : gr a c z' = ∑ p : Fin A.n, ∑ q : Fin A.n,
        A.J s r z' p a * A.J s r z' q c * gs p q (A.Φ s r z') := by
      have hcm_eq (m : Fin A.N) (hm' : A.φInv r z' ∈ A.U m) (i l : Fin A.n) :
          g1.toNondegenerateMetric.chartMetric (A.pts m) (A.eE.symm (A.φ m (A.φInv r z')))
              (A.b i) (A.b l) =
            g1.inner (A.φInv r z') (A.frame m i (A.φInv r z')) (A.frame m l (A.φInv r z')) := by
        have h1 := g1.toNondegenerateMetric.chartMetric_extChartAt_apply_basis A.b
          (A.mem_U_iff.1 hm') i l
        simpa only [A.φ_def, ContinuousLinearEquiv.symm_apply_apply, A.frame_def,
          ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using h1
      have hlhs : gr a c z' =
          g1.inner (A.φInv r z') (A.frame r a (A.φInv r z')) (A.frame r c (A.φInv r z')) := by
        simpa only [gr, hφr'] using hcm_eq r hy'Ur a c
      have hrhs (p q : Fin A.n) : gs p q (A.Φ s r z') =
          g1.inner (A.φInv r z') (A.frame s p (A.φInv r z')) (A.frame s q (A.φInv r z')) := by
        simpa only [gs, hφs'] using hcm_eq s hy'Us p q
      rw [hlhs, A.frame_change hy'Ur hy'Us a, map_sum]
      simp only [sum_apply, hφr']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, smul_apply, A.frame_change hy'Ur hy'Us c, map_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, smul_eq_mul, hφr', hrhs p q]
      ring
    have hGext_tr : A.Gext hT w r a c (slabMk z' t) = ∑ p : Fin A.n, ∑ q : Fin A.n,
        A.J s r z' p a * A.J s r z' q c * A.Gext hT w s p q (slabMk (A.Φ s r z') t) := by
      have hζr' : A.ζ r (A.φ r (A.φInv r z')) = 1 := by rw [hφr']; exact interior_subset hz'ζr
      have hζs' : A.ζ s (A.φ s (A.φInv r z')) = 1 := by rw [hφs']; exact interior_subset hz'ζs
      have h := A.Gext_transform hT w hy'Ur hy'Us hζr' hζs' t a c
      simpa only [hφr', hφs'] using h
    simp only [Δr, Δs, hgr_tr, hGext_tr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hΔr_zero (a c : Fin A.n) :
      Δr a c zr = 0 ∧ fderiv ℝ (Δr a c) zr = 0 ∧ fderiv ℝ (fderiv ℝ (Δr a c)) zr = 0 := by
    have hΦ2 : ContDiffAt ℝ 2 (A.Φ s r) zr :=
      ((A.contDiffOn_Φ s r).contDiffAt ((A.isOpen_W r s).mem_nhds hzr_W)).of_le (by simp)
    have hterm (p q : Fin A.n) :
        let g : EuclideanSpace ℝ (Fin A.n) → ℝ :=
          fun z' ↦ (A.J s r z' p a * A.J s r z' q c) * Δs p q (A.Φ s r z')
        g zr = 0 ∧ HasFDerivAt g (0 : EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ) zr ∧
          HasFDerivAt (fderiv ℝ g) (0 : EuclideanSpace ℝ (Fin A.n) →L[ℝ]
            EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ) zr := by
      have hh2 : ContDiffAt ℝ 2 (fun z' ↦ A.J s r z' p a * A.J s r z' q c) zr :=
        ((((A.contDiffOn_J s r p a).contDiffAt ((A.isOpen_W r s).mem_nhds hzr_W)).mul
          ((A.contDiffOn_J s r q c).contDiffAt ((A.isOpen_W r s).mem_nhds hzr_W)))).of_le (by simp)
      obtain ⟨h1, h2, h0, h10⟩ := hΔs_jet p q
      rw [← hΦ_zr] at h1 h2 h0 h10
      exact zero_twoJet_mul_comp hΦ2 hh2 h1 h2 h0 h10
    have hsum_val : (∑ p : Fin A.n, ∑ q : Fin A.n,
        (A.J s r zr p a * A.J s r zr q c) * Δs p q (A.Φ s r zr)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ (hterm p q).1
    have hsum_d1 : HasFDerivAt (fun z' ↦ ∑ p : Fin A.n, ∑ q : Fin A.n,
        (A.J s r z' p a * A.J s r z' q c) * Δs p q (A.Φ s r z'))
        (0 : EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ) zr := by
      simpa only [Finset.sum_const_zero] using
        HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
          HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (hterm p q).2.1
    have hsum_fd_ev : fderiv ℝ (fun z' ↦ ∑ p : Fin A.n, ∑ q : Fin A.n,
          (A.J s r z' p a * A.J s r z' q c) * Δs p q (A.Φ s r z')) =ᶠ[𝓝 zr]
        fun z' ↦ ∑ p : Fin A.n, ∑ q : Fin A.n,
          fderiv ℝ (fun w' ↦ (A.J s r w' p a * A.J s r w' q c) * Δs p q (A.Φ s r w')) z' := by
      have hterm_diff (p q : Fin A.n) : ∀ᶠ z' in 𝓝 zr,
          DifferentiableAt ℝ (fun w' ↦ (A.J s r w' p a * A.J s r w' q c) *
            Δs p q (A.Φ s r w')) z' := by
        have hh2 : ContDiffAt ℝ 2 (fun z' ↦ A.J s r z' p a * A.J s r z' q c) zr :=
          ((((A.contDiffOn_J s r p a).contDiffAt ((A.isOpen_W r s).mem_nhds hzr_W)).mul
            ((A.contDiffOn_J s r q c).contDiffAt ((A.isOpen_W r s).mem_nhds hzr_W)))).of_le
            (by simp)
        obtain ⟨h1, -, -, -⟩ := hΔs_jet p q
        rw [← hΦ_zr] at h1
        filter_upwards [hh2.eventually (by simp), hΦ2.eventually (by simp),
          hΦ2.continuousAt.preimage_mem_nhds h1] with z' hhz' hΦz' hfz'
        exact (hhz'.differentiableAt (by norm_num)).mul
          (hfz'.differentiableAt.comp z' (hΦz'.differentiableAt (by norm_num)))
      have hall : ∀ᶠ z' in 𝓝 zr, ∀ p q : Fin A.n,
          DifferentiableAt ℝ (fun w' ↦ (A.J s r w' p a * A.J s r w' q c) *
            Δs p q (A.Φ s r w')) z' := by
        rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
        exact hterm_diff p q
      filter_upwards [hall] with z' hz'
      exact (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (hz' p q).hasFDerivAt).fderiv
    have hsum_d2 : HasFDerivAt (fderiv ℝ (fun z' ↦ ∑ p : Fin A.n, ∑ q : Fin A.n,
        (A.J s r z' p a * A.J s r z' q c) * Δs p q (A.Φ s r z')))
        (0 : EuclideanSpace ℝ (Fin A.n) →L[ℝ] EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ) zr := by
      have h := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (hterm p q).2.2
      simp only [Finset.sum_const_zero] at h
      exact h.congr_of_eventuallyEq hsum_fd_ev
    refine ⟨by rw [(hΔr_ev a c).self_of_nhds]; exact hsum_val,
      (hΔr_ev a c).fderiv_eq.trans hsum_d1.fderiv,
      ((hΔr_ev a c).fderiv).fderiv_eq.trans hsum_d2.fderiv⟩
  have hg_0r (a c : Fin A.n) : gr a c zr = A.Gext hT w r a c (slabMk zr t) :=
    sub_eq_zero.mp (hΔr_zero a c).1
  have hg_1r (p a c : Fin A.n) :
      fderiv ℝ (gr a c) zr (EuclideanSpace.single p 1) =
        pd1L hT p (A.Gext hT w r a c) (slabMk zr t) := by
    have hgr_d : DifferentiableAt ℝ (gr a c) zr :=
      (((hgr_cd a c).contDiffAt ((A.isOpen_V r).mem_nhds hzr_V)).of_le (m := 1)
        (by simp)).differentiableAt one_ne_zero
    have hfd_sub : fderiv ℝ (Δr a c) zr =
        fderiv ℝ (gr a c) zr -
          ParabolicC2HolderSpace.spatialFDerivL (A.Gext hT w r a c) (slabMk zr t) :=
      (hgr_d.hasFDerivAt.sub ((A.Gext hT w r a c).hasSpatialFDerivAt t zr)).fderiv
    have h0 := (hΔr_zero a c).2.1
    rw [hfd_sub, sub_eq_zero] at h0
    rw [h0, pd1L_apply]
  have hg_2r (p q a c : Fin A.n) :
      fderiv ℝ (fderiv ℝ (gr a c)) zr (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        pd2L hT p q (A.Gext hT w r a c) (slabMk zr t) := by
    have hgr2 : ContDiffAt ℝ 2 (gr a c) zr :=
      ((hgr_cd a c).contDiffAt ((A.isOpen_V r).mem_nhds hzr_V)).of_le (by simp)
    have hfd_ev : fderiv ℝ (Δr a c) =ᶠ[𝓝 zr] fun z' ↦
        fderiv ℝ (gr a c) z' -
          ParabolicC2HolderSpace.spatialFDerivL (A.Gext hT w r a c) (slabMk z' t) := by
      filter_upwards [hgr2.eventually (by simp)] with z' hz'
      exact ((hz'.differentiableAt (by norm_num)).hasFDerivAt.sub
        ((A.Gext hT w r a c).hasSpatialFDerivAt t z')).fderiv
    have hfd2_sub : fderiv ℝ (fderiv ℝ (Δr a c)) zr =
        fderiv ℝ (fderiv ℝ (gr a c)) zr -
          ParabolicC2HolderSpace.spatialSecondFDerivL (A.Gext hT w r a c) (slabMk zr t) := by
      rw [hfd_ev.fderiv_eq]
      exact ((((hgr2.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt).sub ((A.Gext hT w r a c).hasSpatialSecondFDerivAt t zr)).fderiv
    have h0 := (hΔr_zero a c).2.2
    rw [hfd2_sub, sub_eq_zero] at h0
    rw [h0, pd2L_apply]
  -- Step 3: Express `Rgeom` in both charts via `g1` and apply bilinearity under `frame_change`.
  rw [A.Rgeom_eq_geometric_of_matching_twoJet hT hTd w hw g1 hs hζs t hg_0s hg_1s hg_2s j k]
  simp_rw [A.Rgeom_eq_geometric_of_matching_twoJet hT hTd w hw g1 hr hζr t hg_0r hg_1r hg_2r]
  rw [A.timeDerivL_Gext_transform hT w hs hr hζs hζr t j k]
  have hric_tr : metricRicciCLM g1 y (A.frame s j y) (A.frame s k y) =
      ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
          metricRicciCLM g1 y (A.frame r a y) (A.frame r c y) := by
    rw [A.frame_change hs hr j, map_sum]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_apply, A.frame_change hs hr k, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, smul_eq_mul]; ring
  have hlie_tr : metricLieDeriv g1 (deTurckField g1 g₀) y (A.frame s j y) (A.frame s k y) =
      ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
          metricLieDeriv g1 (deTurckField g1 g₀) y (A.frame r a y) (A.frame r c y) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g1.toRiemannianMetric⟩
    have hW_md : MDiffAt (T% (deTurckField g1 g₀)) y :=
      (contMDiff_deTurckField g1 g₀ y).mdifferentiableAt (by simp)
    rw [lieDerivMetric_eq_leviCivita g1 (fun _ _ _ ↦ rfl) hW_md]
    simp_rw [lieDerivMetric_eq_leviCivita g1 (fun _ _ _ ↦ rfl) hW_md]
    rw [A.frame_change hs hr j, A.frame_change hs hr k]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hric_tr, hlie_tr]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Residual Vanishing Theorem**: if `w : A.TensorX hT` (`‖w‖ ≤ 1`, `0 < T ≤ A.tDet`) solves
the glued Banach-space equation `A.L0 hT w = A.Nop hT hTd w hw`, then the chartwise geometric
Ricci–DeTurck PDE residual `A.Rgeom` vanishes identically on `interior (A.χ s ⁻¹' {1}) × [0, T]`
for every chart `s`. -/
theorem Rgeom_eq_zero_of_L0_eq_Nop {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet)
    (w : A.TensorX hT) (hw : ‖w‖ ≤ 1)
    (heq : A.L0 hT w = A.Nop hT hTd w hw)
    (s : Fin A.N) {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ interior (A.χ s ⁻¹' {1}))
    (t : Icc (0 : ℝ) T) (j k : Fin A.n) :
    A.Rgeom hT hTd w hw s j k (slabMk z t) = 0 := by
  have hglue0 : A.glueYRaw hT (A.Rgeom hT hTd w hw) = 0 := by
    rw [← A.L0_sub_Nop_val hT hTd w hw, heq, sub_self]
    rfl
  have hχ1 : A.χ s z = 1 := interior_subset hz
  have hχ_tsupp : z ∈ tsupport (A.χ s) :=
    subset_tsupport (A.χ s) (by simp [Function.mem_support, hχ1])
  have hζs_int : z ∈ interior (A.ζ s ⁻¹' {1}) := A.hζ_one s hχ_tsupp
  have hζs : A.ζ s z = 1 := interior_subset hζs_int
  have hzV : z ∈ A.V s := A.mem_V_of_mem_tsupport_χ hχ_tsupp
  let y := A.φInv s z
  have hyUs : y ∈ A.U s := A.φInv_mem_U hzV
  have hφy : A.φ s y = z := A.φ_φInv hzV
  have h0 : A.glueYRaw hT (A.Rgeom hT hTd w hw) s j k (slabMk z t) = 0 := by
    rw [hglue0]; rfl
  rw [A.glueYRaw_apply, A.recY_apply, space_slabMk, hχ1, one_mul] at h0
  simp_rw [slabSpaceMap_slabMk] at h0
  rw [A.sum_weight_apply hzV
    (g := fun r a c z' ↦ A.Rgeom hT hTd w hw r a c (slabMk z' t)) j k, hζs, one_mul] at h0
  have hterm (r : Fin A.N) :
      A.ρ r y * (A.U r).indicator
          (fun _ ↦ ∑ a : Fin A.n, ∑ c : Fin A.n,
            A.J r s z a j * A.J r s z c k *
              A.Rgeom hT hTd w hw r a c (slabMk (A.φ r y) t)) y =
        A.ρ r y * A.Rgeom hT hTd w hw s j k (slabMk z t) := by
    by_cases hρ0 : A.ρ r y = 0
    · simp [hρ0]
    · have hy_supp : y ∈ tsupport (A.ρ r) :=
        subset_tsupport (A.ρ r) (by simp [Function.mem_support, hρ0])
      have hyUr : y ∈ A.U r := A.mem_U_of_mem_tsupport_ρ hy_supp
      have hK0 : A.φ r y ∈ A.K₀ r := A.φ_mem_K₀_of_mem_tsupport_ρ hy_supp
      have hψ1 : A.ψ r (A.φ r y) = 1 := A.ψ_eq_one_of_mem_K₀ hK0
      have hψ_ts : A.φ r y ∈ tsupport (A.ψ r) :=
        subset_tsupport (A.ψ r) (by simp [Function.mem_support, hψ1])
      have hχr1 : A.χ r (A.φ r y) = 1 := A.χ_eq_one_of_mem_tsupport_ψ hψ_ts
      have hχr_ts : A.φ r y ∈ tsupport (A.χ r) :=
        subset_tsupport (A.χ r) (by simp [Function.mem_support, hχr1])
      have hζr_int : A.φ r y ∈ interior (A.ζ r ⁻¹' {1}) := A.hζ_one r hχr_ts
      rw [Set.indicator_of_mem hyUr]
      have htr := A.Rgeom_transform hT hTd w hw hyUs hyUr (hφy.symm ▸ hζs_int) hζr_int t j k
      rw [hφy] at htr
      rw [← htr]
  have hsum_eq :
      ∑ r : Fin A.N, A.ρ r y * (A.U r).indicator
          (fun _ ↦ ∑ a : Fin A.n, ∑ c : Fin A.n,
            A.J r s z a j * A.J r s z c k *
              A.Rgeom hT hTd w hw r a c (slabMk (A.φ r y) t)) y =
        (∑ r : Fin A.N, A.ρ r y) * A.Rgeom hT hTd w hw s j k (slabMk z t) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ hterm r
  have hsum1 : ∑ r : Fin A.N, A.ρ r y = 1 := by
    simpa [finsum_eq_sum_of_fintype] using A.ρ.sum_eq_one (mem_univ y)
  rw [hsum_eq, hsum1, one_mul] at h0
  exact h0

end DeTurckAtlas

end AtlasCovariance

end TauCeti.Manifold
