/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FreeBoundary.BoundaryHolder
public import PaperLib.Analysis.EllipticPDE.BoundarySchauder

import PaperLib.Analysis.EllipticPDE.DomainGeometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Normalized Elastic Torsion Problem and Boundary Hopf Nondegeneracy

Solves the normalized unit-mass elastic torsion Poisson problem `-Δ u = λ` in `Ω`, `u = 0` on
`frontier Ω`, `∫ x in Ω, u x = 1` on any bounded `C^{2,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`,
`0 < α < 1`), establishes interior strict positivity, constructs the unique continuous gradient
extension `∇ u : closure Ω → ℝⁿ`, proves the uniform interior sphere condition for bounded
`C^{2,α}` domains, and deduces strict boundary Hopf normal-derivative nondegeneracy.

## Main declarations

* `TauCeti.PDE.IsNormalizedTorsionPair`, `TauCeti.PDE.isNormalizedTorsionPair_def`,
  `TauCeti.PDE.isNormalizedTorsionPair_iff`,
  `TauCeti.PDE.existsUnique_isNormalizedTorsionPair`: normalized torsion pair predicate and
  global `C^{2,α}` existence and uniqueness.
* `TauCeti.PDE.normalizedTorsionSol`, `TauCeti.PDE.normalizedTorsionLambda`,
  `TauCeti.PDE.normalizedTorsionPair_spec`, `TauCeti.PDE.normalizedTorsionLambda_pos`,
  `TauCeti.PDE.normalizedTorsionSol_pos_of_mem`,
  `TauCeti.PDE.normalizedTorsionSol_nonneg_of_mem_closure`,
  `TauCeti.PDE.normalizedTorsionSol_eq_of_isNormalizedTorsionPair`,
  `TauCeti.PDE.normalizedTorsionLambda_eq_of_isNormalizedTorsionPair`: canonical normalized
  torsion solution, multiplier positivity, interior strict positivity, and uniqueness.
* `TauCeti.PDE.normalizedTorsionGrad`, `TauCeti.PDE.normalizedTorsionGrad_def`,
  `TauCeti.PDE.normalizedTorsionGrad_of_notMem_closure`,
  `TauCeti.PDE.continuousOn_normalizedTorsionGrad`,
  `TauCeti.PDE.normalizedTorsionGrad_eq_gradient_of_mem`,
  `TauCeti.PDE.normalizedTorsionGrad_eq_of_isNormalizedTorsionPair`: unique continuous extension
  of `gradient u` to `closure Ω`.
* `TauCeti.PDE.exists_uniform_interior_sphere_of_isC2AlphaDomain`,
  `TauCeti.PDE.inner_normalizedTorsionGrad_c1OutwardNormal_neg`,
  `TauCeti.PDE.norm_normalizedTorsionGrad_pos`: uniform interior sphere property and strict
  Hopf boundary gradient nondegeneracy.
* `TauCeti.PDE.isNormalizedTorsionPair_unitBall`: explicit quadratic positive witness on the
  open unit Euclidean ball `ball 0 1`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib.PDE (extendToClosure extendToClosure_apply_of_mem uniformContinuous_extendToClosure)
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace

/-! ### Private analytic and geometric helpers -/

section Helpers

private lemma holderOnWith_const {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {C α : ℝ≥0} (c : F) (s : Set E) : HolderOnWith C α (fun _ : E ↦ c) s :=
  fun _ _ _ _ ↦ by simp

private lemma frontier_closure_eq_of_isC2AlphaDomain {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    frontier (closure Ω) = frontier Ω := by
  rw [frontier, closure_closure, hΩ.interior_closure_eq, frontier, hΩ.isOpen.interior_eq]

private lemma contDiff_scaled_ball_quadratic {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (ε r : ℝ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ε * (r ^ 2 - ‖x - y‖ ^ 2)) :=
  contDiff_const.mul
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))

private lemma laplacian_scaled_ball_quadratic {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (ε r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun z : EuclideanSpace ℝ (Fin n) ↦ ε * (r ^ 2 - ‖z - y‖ ^ 2)) x =
      -(2 * (n : ℝ) * ε) := by
  have hsplit : (fun z : EuclideanSpace ℝ (Fin n) ↦ ε * (r ^ 2 - ‖z - y‖ ^ 2)) =
      (fun _ ↦ ε * r ^ 2) + (-ε) • fun z ↦ ‖z + (-y)‖ ^ 2 := by
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← sub_eq_add_neg]
    ring
  have hnsq_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z + (-y)‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const)
  have hlap_nsq : Δ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z + (-y)‖ ^ 2) x = 2 * (n : ℝ) := by
    have h := congrFun (TauCeti.laplacian_comp_add_right
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) (-y)) x
    simpa [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin] using h
  rw [hsplit]
  have hadd := (contDiffAt_const (x := x) (c := ε * r ^ 2)).laplacian_add
    (f₂ := (-ε) • fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z + (-y)‖ ^ 2)
    ((hnsq_cd.contDiffAt (x := x)).const_smul (-ε))
  rw [hadd, laplacian_const, Pi.zero_apply, zero_add,
    laplacian_smul (-ε) (hnsq_cd.contDiffAt (x := x)), hlap_nsq, smul_eq_mul]
  ring

private lemma eq_or_eq_neg_of_unit_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (horth : ∀ τ : E, ⟪τ, v⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0) :
    u = v ∨ u = -v := by
  have hτu : ⟪u - ⟪u, v⟫_ℝ • v, v⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    ring
  have h0 : ⟪u, u - ⟪u, v⟫_ℝ • v⟫_ℝ = 0 := horth _ hτu
  have hnorm_sq : ‖u - ⟪u, v⟫_ℝ • v‖ ^ 2 = 0 := by
    have hv1 : ⟪v, u - ⟪u, v⟫_ℝ • v⟫_ℝ = 0 := by rw [real_inner_comm, hτu]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, real_inner_smul_left, h0, hv1, mul_zero,
      sub_zero]
  have hu_eq : u = ⟪u, v⟫_ℝ • v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  have hc_abs : |⟪u, v⟫_ℝ| = 1 := by
    have hnu := congrArg norm hu_eq
    rw [hu, norm_smul, Real.norm_eq_abs, hv, mul_one] at hnu
    exact hnu.symm
  rcases abs_eq zero_le_one |>.mp hc_abs with hc1 | hcm1
  · left; rwa [hc1, one_smul] at hu_eq
  · right; rwa [hcm1, neg_one_smul] at hu_eq

private lemma torsion_dirichlet_comparison {n : ℕ} (hn : 0 < n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hf_cd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hg_cd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x)
    (hL : ∀ ⦃x⦄, x ∈ interior K → Δ g x ≤ Δ f x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ g x) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ g x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier
    (a := fun _ ↦ 1) (b := 0) (c := 0) (β := 0) hK zero_lt_one
    (fun _ _ ξ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hf_cont hg_cont hf_cd hg_cd
    (fun x hx ↦ ?_) hbdry
  have h1 : nonDivergenceOp (fun _ ↦ 1) 0 0 g x ≤ nonDivergenceOp (fun _ ↦ 1) 0 0 f x := by
    rw [nonDivergenceOp_one_zero_zero_eq_laplacian, nonDivergenceOp_one_zero_zero_eq_laplacian]
    exact hL hx
  simpa only [nonDivergenceOp_apply, Pi.zero_apply, ContinuousLinearMap.map_zero, add_zero,
    zero_mul, sub_zero] using h1

private lemma torsion_dirichlet_eqOn {n : ℕ} (hn : 0 < n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hf_cd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hg_cd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x)
    (hL : ∀ ⦃x⦄, x ∈ interior K → Δ f x = Δ g x)
    (hbdry : Set.EqOn f g (frontier K)) :
    Set.EqOn f g K := fun _ hx ↦ le_antisymm
  (torsion_dirichlet_comparison hn hK hf_cont hg_cont hf_cd hg_cd (fun _ hy ↦ (hL hy).ge)
    (fun _ hy ↦ (hbdry hy).le) hx)
  (torsion_dirichlet_comparison hn hK hg_cont hf_cont hg_cd hf_cd (fun _ hy ↦ (hL hy).le)
    (fun _ hy ↦ (hbdry hy).ge) hx)

end Helpers

/-! ### Normalized torsion pair (`\label{def:fb-normalized-torsion}`) -/

section NormalizedTorsionPair

/-- A pair `(u, lam)` with `u ∈ C⁰(closure Ω) ∩ C²(Ω)` (having bounded derivatives through order 2
and `α`-Hölder second Fréchet derivative on `Ω`) and `lam ∈ ℝ` is a *normalized torsion pair* on
`Ω ⊆ ℝⁿ` if `-Δ u = lam` in `Ω`, `u = 0` on `frontier Ω`, and `∫ x in Ω, u x = 1`. -/
def IsNormalizedTorsionPair {n : ℕ} (α : ℝ≥0)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
    (∃ M_u : ℝ, ∀ x ∈ Ω,
      |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
    (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
    (∀ x ∈ Ω, -Δ u x = lam) ∧ (∀ z ∈ frontier Ω, u z = 0) ∧ (∫ x in Ω, u x = 1)

/-- Unfolding equality for `TauCeti.PDE.IsNormalizedTorsionPair`. -/
theorem isNormalizedTorsionPair_def {n : ℕ} (α : ℝ≥0)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    IsNormalizedTorsionPair α Ω u lam =
      (ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
        (∃ M_u : ℝ, ∀ x ∈ Ω,
          |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
        (∀ x ∈ Ω, -Δ u x = lam) ∧ (∀ z ∈ frontier Ω, u z = 0) ∧ (∫ x in Ω, u x = 1)) := by
  rw [IsNormalizedTorsionPair]

/-- Logical equivalence characterization of `TauCeti.PDE.IsNormalizedTorsionPair`. -/
@[simp, grind =]
theorem isNormalizedTorsionPair_iff {n : ℕ} (α : ℝ≥0)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    IsNormalizedTorsionPair α Ω u lam ↔
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
        (∃ M_u : ℝ, ∀ x ∈ Ω,
          |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
        (∀ x ∈ Ω, -Δ u x = lam) ∧ (∀ z ∈ frontier Ω, u z = 0) ∧ (∫ x in Ω, u x = 1) := by
  rw [IsNormalizedTorsionPair]

private lemma schauder_unit_torsion_pos {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ) (M_w : ℝ) (K_w : ℝ≥0),
      ContinuousOn w (closure Ω) ∧ ContDiffOn ℝ 2 w Ω ∧
      (∀ x ∈ Ω, |w x| ≤ M_w ∧ ‖fderiv ℝ w x‖ ≤ M_w ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ M_w) ∧
      HolderOnWith K_w α (iteratedFDeriv ℝ 2 w) Ω ∧
      (∀ x ∈ Ω, Δ w x = -1) ∧ (∀ z ∈ frontier Ω, w z = 0) ∧
      (∀ x ∈ closure Ω, 0 ≤ w x) ∧ (∀ x ∈ Ω, 0 < w x) ∧ 0 < ∫ x in Ω, w x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hEll := uniformlyEllipticOn_const_one_one (n := Fin n) Ω
  have ha : ∀ i j : Fin n, (∀ _ ∈ Ω, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ (1 : ℝ)) ∧
      HolderOnWith (1 : ℝ).toNNReal α
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j) Ω := fun i j ↦
    ⟨fun _ _ ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij], holderOnWith_const _ Ω⟩
  have hφ0_iter : iteratedFDeriv ℝ 2 (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
    ext x m
    rw [iteratedFDeriv_two_apply, fderiv_zero, fderiv_zero]
    simp
  obtain ⟨w, ⟨hw_cont, hw_cd, ⟨M_w, hw_bdd⟩, ⟨K_w, hw_hol⟩, hw_pde, hw_bdry⟩, _⟩ :=
    schauder_boundary_dirichlet_exists_and_unique (b := 0) (c := 0) (f := fun _ ↦ (-1 : ℝ))
      (φ := 0) hn hα hα1 hΩ hEll zero_le_one one_pos.le le_rfl ha
      ⟨fun _ _ ↦ by simp, holderOnWith_const _ Ω⟩
      ⟨fun _ _ ↦ by simp, holderOnWith_const _ Ω⟩
      (fun _ _ ↦ le_rfl)
      ⟨fun _ _ ↦ by norm_num, holderOnWith_const (-1 : ℝ) Ω⟩
      continuousOn_const contDiffOn_const
      (fun _ _ ↦ by simp [fderiv_zero, hφ0_iter])
      (by rw [hφ0_iter]; exact holderOnWith_const 0 Ω)
  have hw_lap : ∀ x ∈ Ω, Δ w x = -1 := fun x hx ↦ by
    rw [← nonDivergenceOp_one_zero_zero_eq_laplacian]
    exact hw_pde x hx
  have hfront_cl := frontier_closure_eq_of_isC2AlphaDomain hΩ
  have hw_nonneg : ∀ x ∈ closure Ω, 0 ≤ w x := fun x hx ↦
    torsion_dirichlet_comparison hn hΩ.isCompact_closure continuousOn_const hw_cont
      (fun _ _ ↦ contDiffAt_const)
      (fun y hy ↦ hw_cd.contDiffAt (hΩ.isOpen.mem_nhds (by rwa [hΩ.interior_closure_eq] at hy)))
      (fun y hy ↦ by
        have hyΩ : y ∈ Ω := by rwa [hΩ.interior_closure_eq] at hy
        rw [hw_lap y hyΩ, laplacian_const, Pi.zero_apply]
        norm_num)
      (fun z hz ↦ by
        have hz_fr : z ∈ frontier Ω := by rwa [← hfront_cl]
        simp [hw_bdry z hz_fr])
      hx
  have hw_pos : ∀ x ∈ Ω, 0 < w x := fun x hx ↦ by
    obtain ⟨R, hR_pos, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
    let r : ℝ := R / 2
    have hr_pos : 0 < r := half_pos hR_pos
    have hcb_sub : closedBall x r ⊆ Ω := (closedBall_subset_ball (half_lt_self hR_pos)).trans hball
    let ε : ℝ := 1 / (2 * (n : ℝ))
    have hε_pos : 0 < ε := by positivity
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ε * (r ^ 2 - ‖y - x‖ ^ 2)
    have hq_cd : ContDiff ℝ 2 q := contDiff_scaled_ball_quadratic x ε r
    have hq_le : ∀ y ∈ closedBall x r, q y ≤ w y :=
      torsion_dirichlet_comparison hn (isCompact_closedBall x r) hq_cd.continuous.continuousOn
        (hw_cont.mono (hcb_sub.trans subset_closure))
        (fun _ _ ↦ hq_cd.contDiffAt)
        (fun y hy ↦ by
          rw [interior_closedBall x hr_pos.ne'] at hy
          exact hw_cd.contDiffAt (hΩ.isOpen.mem_nhds (hcb_sub (ball_subset_closedBall hy))))
        (fun y hy ↦ by
          rw [interior_closedBall x hr_pos.ne'] at hy
          have hql := laplacian_scaled_ball_quadratic x ε r y
          have hq1 : Δ q y = -1 := by
            rw [hql]
            dsimp only [ε]
            field_simp [show (n : ℝ) ≠ 0 by positivity]
          rw [hw_lap y (hcb_sub (ball_subset_closedBall hy)), hq1])
        (fun z hz ↦ by
          rw [frontier_closedBall x hr_pos.ne'] at hz
          have hz_norm : ‖z - x‖ = r := by rwa [mem_sphere, dist_eq_norm] at hz
          have hqz : q z = 0 := by simp [q, hz_norm]
          rw [hqz]
          exact hw_nonneg z (subset_closure (hcb_sub (sphere_subset_closedBall hz))))
    have hqx : 0 < q x := by
      have : q x = ε * r ^ 2 := by simp [q]
      rw [this]
      positivity
    exact hqx.trans_le (hq_le x (mem_closedBall_self hr_pos.le))
  have hw_int : IntegrableOn w Ω :=
    (hw_cont.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hI_pos : 0 < ∫ x in Ω, w x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hw_int).2 ?_
    · rw [EventuallyLE, ae_restrict_iff' hΩ.isOpen.measurableSet]
      exact Eventually.of_forall fun x hx ↦ (hw_pos x hx).le
    · have hsupp : Function.support w ∩ Ω = Ω :=
        inter_eq_self_of_subset_right fun x hx ↦ (hw_pos x hx).ne'
      rw [hsupp]
      exact hΩ.isOpen.measure_pos volume hΩ.nonempty
  exact ⟨w, M_w, K_w, hw_cont, hw_cd, hw_bdd, hw_hol, hw_lap, hw_bdry, hw_nonneg, hw_pos, hI_pos⟩

/-- Existence, uniqueness, positivity, and strict interior positivity for the normalized elastic
torsion problem on every bounded `C^{2,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`, `0 < α < 1`). -/
theorem existsUnique_isNormalizedTorsionPair {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ),
      IsNormalizedTorsionPair α Ω u lam ∧ 0 < lam ∧
        (∀ x ∈ Ω, 0 < u x) ∧ (∀ x ∈ closure Ω, 0 ≤ u x) ∧
        ∀ (u' : EuclideanSpace ℝ (Fin n) → ℝ) (lam' : ℝ),
          IsNormalizedTorsionPair α Ω u' lam' →
            Set.EqOn u' u (closure Ω) ∧ lam' = lam := by
  obtain ⟨w, M_w, K_w, hw_cont, hw_cd, hw_bdd, hw_hol, hw_lap, hw_bdry, hw_nonneg, hw_pos,
      hI_pos⟩ :=
    schauder_unit_torsion_pos hn hα hα1 hΩ
  have hfront_cl := frontier_closure_eq_of_isC2AlphaDomain hΩ
  let lam : ℝ := (∫ x in Ω, w x)⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr hI_pos
  let u : EuclideanSpace ℝ (Fin n) → ℝ := lam • w
  have hu_cont : ContinuousOn u (closure Ω) := hw_cont.const_smul lam
  have hu_cd : ContDiffOn ℝ 2 u Ω := contDiffOn_const.smul hw_cd
  have hu_bdd : ∃ M_u : ℝ, ∀ x ∈ Ω,
      |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u := by
    refine ⟨lam * M_w, fun x hx ↦ ?_⟩
    have hf1 : fderiv ℝ u x = lam • fderiv ℝ w x := by
      change fderiv ℝ (lam • w) x = lam • fderiv ℝ w x
      exact congrFun (fderiv_const_smul_field lam) x
    have hf2 : iteratedFDeriv ℝ 2 u x = lam • iteratedFDeriv ℝ 2 w x := by
      change iteratedFDeriv ℝ 2 (lam • w) x = lam • iteratedFDeriv ℝ 2 w x
      rw [iteratedFDeriv_const_smul_apply ((hw_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)).of_le le_rfl)]
    refine ⟨?_, ?_, ?_⟩
    · change |lam * w x| ≤ lam * M_w
      rw [abs_mul, abs_of_pos hlam_pos]
      exact mul_le_mul_of_nonneg_left (hw_bdd x hx).1 hlam_pos.le
    · rw [hf1, norm_smul, Real.norm_of_nonneg hlam_pos.le]
      exact mul_le_mul_of_nonneg_left (hw_bdd x hx).2.1 hlam_pos.le
    · rw [hf2, norm_smul, Real.norm_of_nonneg hlam_pos.le]
      exact mul_le_mul_of_nonneg_left (hw_bdd x hx).2.2 hlam_pos.le
  have hu_hol : ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω := by
    refine ⟨lam.toNNReal * K_w, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    have hx_at : ContDiffAt ℝ 2 w x := hw_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)
    have hy_at : ContDiffAt ℝ 2 w y := hw_cd.contDiffAt (hΩ.isOpen.mem_nhds hy)
    have hfx : iteratedFDeriv ℝ 2 u x = lam • iteratedFDeriv ℝ 2 w x := by
      change iteratedFDeriv ℝ 2 (lam • w) x = lam • iteratedFDeriv ℝ 2 w x
      exact iteratedFDeriv_const_smul_apply hx_at
    have hfy : iteratedFDeriv ℝ 2 u y = lam • iteratedFDeriv ℝ 2 w y := by
      change iteratedFDeriv ℝ 2 (lam • w) y = lam • iteratedFDeriv ℝ 2 w y
      exact iteratedFDeriv_const_smul_apply hy_at
    rw [hfx, hfy, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have hw_d := hw_hol.dist_le hx hy
    rw [dist_eq_norm] at hw_d
    calc lam * ‖iteratedFDeriv ℝ 2 w x - iteratedFDeriv ℝ 2 w y‖
        ≤ lam * ((K_w : ℝ) * dist x y ^ (α : ℝ)) := mul_le_mul_of_nonneg_left hw_d hlam_pos.le
      _ = ((lam.toNNReal * K_w : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          push_cast
          rw [Real.coe_toNNReal lam hlam_pos.le]
          ring
  have hu_lap : ∀ x ∈ Ω, -Δ u x = lam := fun x hx ↦ by
    have h1 : Δ u x = lam • Δ w x := by
      change Δ (lam • w) x = lam • Δ w x
      exact laplacian_smul lam (hw_cd.contDiffAt (hΩ.isOpen.mem_nhds hx))
    rw [h1, smul_eq_mul, hw_lap x hx]
    ring
  have hu_bdry : ∀ z ∈ frontier Ω, u z = 0 := fun z hz ↦ by
    simp [u, hw_bdry z hz]
  have hu_int : ∫ x in Ω, u x = 1 := by
    change ∫ x in Ω, lam * w x = 1
    rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  have hu_pair : IsNormalizedTorsionPair α Ω u lam :=
    ⟨hu_cont, hu_cd, hu_bdd, hu_hol, hu_lap, hu_bdry, hu_int⟩
  refine ⟨u, lam, hu_pair, hlam_pos,
    fun x hx ↦ mul_pos hlam_pos (hw_pos x hx),
    fun x hx ↦ mul_nonneg hlam_pos.le (hw_nonneg x hx),
    fun u' lam' hu' ↦ ?_⟩
  rcases hu' with ⟨hu'_cont, hu'_cd, _, _, hu'_lap, hu'_bdry, hu'_int⟩
  have hEq_lw : Set.EqOn u' (lam' • w) (closure Ω) :=
    torsion_dirichlet_eqOn hn hΩ.isCompact_closure hu'_cont (hw_cont.const_smul lam')
      (fun y hy ↦ hu'_cd.contDiffAt (hΩ.isOpen.mem_nhds (by rwa [hΩ.interior_closure_eq] at hy)))
      (fun y hy ↦ (hw_cd.contDiffAt (hΩ.isOpen.mem_nhds
        (by rwa [hΩ.interior_closure_eq] at hy))).const_smul lam')
      (fun y hy ↦ by
        have hyΩ : y ∈ Ω := by rwa [hΩ.interior_closure_eq] at hy
        have h1 : Δ (lam' • w) y = lam' • Δ w y :=
          laplacian_smul lam' (hw_cd.contDiffAt (hΩ.isOpen.mem_nhds hyΩ))
        rw [h1, smul_eq_mul, hw_lap y hyΩ]
        linarith [hu'_lap y hyΩ])
      (fun z hz ↦ by
        have hz_fr : z ∈ frontier Ω := by rwa [← hfront_cl]
        simp [hu'_bdry z hz_fr, hw_bdry z hz_fr])
  have hEq_int : ∫ x in Ω, u' x = ∫ x in Ω, lam' * w x :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ hEq_lw (subset_closure hx)
  rw [hu'_int, integral_const_mul] at hEq_int
  have hlam'_eq : lam' = lam := eq_inv_of_mul_eq_one_left hEq_int.symm
  refine ⟨fun x hx ↦ ?_, hlam'_eq⟩
  rw [hEq_lw hx, hlam'_eq]

end NormalizedTorsionPair

/-! ### Canonical solution, multiplier, and continuous gradient -/

section CanonicalTorsion

/-- Canonical normalized torsion solution `u_Ω` on a bounded `C^{2,α}` domain `Ω ⊆ ℝⁿ`
(`n ≥ 1`, `0 < α < 1`). -/
def normalizedTorsionSol {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  (existsUnique_isNormalizedTorsionPair hn hα hα1 hΩ).choose

/-- Canonical normalized torsion Lagrange multiplier `λ_Ω > 0` on a bounded `C^{2,α}` domain
`Ω ⊆ ℝⁿ` (`n ≥ 1`, `0 < α < 1`). -/
def normalizedTorsionLambda {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) : ℝ :=
  (existsUnique_isNormalizedTorsionPair hn hα hα1 hΩ).choose_spec.choose

/-- Specification theorem: `(normalizedTorsionSol, normalizedTorsionLambda)` is a normalized
torsion pair on `Ω`. -/
theorem normalizedTorsionPair_spec {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    IsNormalizedTorsionPair α Ω
      (normalizedTorsionSol hn hα hα1 hΩ) (normalizedTorsionLambda hn hα hα1 hΩ) :=
  (existsUnique_isNormalizedTorsionPair hn hα hα1 hΩ).choose_spec.choose_spec.1

/-- Strict positivity of the canonical normalized torsion multiplier `λ_Ω > 0`. -/
theorem normalizedTorsionLambda_pos {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    0 < normalizedTorsionLambda hn hα hα1 hΩ :=
  (existsUnique_isNormalizedTorsionPair hn hα hα1 hΩ).choose_spec.choose_spec.2.1

/-- Strict interior positivity of the canonical normalized torsion solution `u_Ω > 0` on `Ω`. -/
theorem normalizedTorsionSol_pos_of_mem {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    0 < normalizedTorsionSol hn hα hα1 hΩ x :=
  (existsUnique_isNormalizedTorsionPair hn hα hα1 hΩ).choose_spec.choose_spec.2.2.1 x hx

/-- Nonnegativity of the canonical normalized torsion solution `u_Ω ≥ 0` on `closure Ω`. -/
theorem normalizedTorsionSol_nonneg_of_mem_closure {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    0 ≤ normalizedTorsionSol hn hα hα1 hΩ x :=
  (existsUnique_isNormalizedTorsionPair hn hα hα1 hΩ).choose_spec.choose_spec.2.2.2.1 x hx

/-- Uniqueness of the normalized torsion solution on `closure Ω`. -/
theorem normalizedTorsionSol_eq_of_isNormalizedTorsionPair {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) {u' : EuclideanSpace ℝ (Fin n) → ℝ} {lam' : ℝ}
    (hu' : IsNormalizedTorsionPair α Ω u' lam') :
    Set.EqOn u' (normalizedTorsionSol hn hα hα1 hΩ) (closure Ω) :=
  ((existsUnique_isNormalizedTorsionPair hn hα hα1 hΩ).choose_spec.choose_spec.2.2.2.2
    u' lam' hu').1

/-- Uniqueness of the normalized torsion multiplier `λ_Ω`. -/
theorem normalizedTorsionLambda_eq_of_isNormalizedTorsionPair {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) {u' : EuclideanSpace ℝ (Fin n) → ℝ} {lam' : ℝ}
    (hu' : IsNormalizedTorsionPair α Ω u' lam') :
    lam' = normalizedTorsionLambda hn hα hα1 hΩ :=
  ((existsUnique_isNormalizedTorsionPair hn hα hα1 hΩ).choose_spec.choose_spec.2.2.2.2
    u' lam' hu').2

private lemma uniformContinuousOn_gradient_normalizedTorsionSol {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) :
    UniformContinuousOn (gradient (normalizedTorsionSol hn hα hα1 hΩ)) Ω := by
  let u := normalizedTorsionSol hn hα hα1 hΩ
  have hu_spec := (isNormalizedTorsionPair_iff α Ω u
    (normalizedTorsionLambda hn hα hα1 hΩ)).mp (normalizedTorsionPair_spec hn hα hα1 hΩ)
  rcases hu_spec with ⟨_, hu_cd, ⟨M_u, hu_bdd⟩, _, _, _, _⟩
  have hM_nn : 0 ≤ M_u := by
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    exact (abs_nonneg _).trans (hu_bdd x₀ hx₀).1
  let L : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have hL_norm : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound L zero_le_one fun φ ↦ by
      rw [one_mul]
      change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ‖ ≤ ‖φ‖
      rw [LinearIsometryEquiv.norm_map]
  have hgrad_eq : gradient u = fun x ↦ L (fderiv ℝ u x) := funext fun _ ↦ rfl
  have hgrad_cd : ContDiffOn ℝ 1 (gradient u) Ω := by
    rw [hgrad_eq]
    exact L.contDiff.comp_contDiffOn (hu_cd.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl)
  have hgrad_b : ∀ x ∈ Ω, ‖gradient u x‖ ≤ M_u := fun x hx ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact (hu_bdd x hx).2.1
  have hgrad_d1 : ∀ x ∈ Ω, ‖fderiv ℝ (gradient u) x‖ ≤ M_u := fun x hx ↦ by
    have hf_at : ContDiffAt ℝ 1 (fderiv ℝ u) x :=
      (hu_cd.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl).contDiffAt (hΩ.isOpen.mem_nhds hx)
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ u) x := hf_at.differentiableAt one_ne_zero
    have hcomp : fderiv ℝ (gradient u) x = L.comp (fderiv ℝ (fderiv ℝ u) x) := by
      rw [hgrad_eq]
      exact (L.hasFDerivAt.comp x hfd_at.hasFDerivAt).fderiv
    rw [hcomp]
    calc ‖L.comp (fderiv ℝ (fderiv ℝ u) x)‖
        ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ 2 u x‖ := by
          rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two u x,
            LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 2 u x‖ := one_mul _
      _ ≤ M_u := (hu_bdd x hx).2.2
  obtain ⟨C, _, hC⟩ := exists_lipschitzOnWith_of_contDiffOn_one hΩ
  exact (hC hM_nn hgrad_cd hgrad_b hgrad_d1).uniformContinuousOn

/-- Unique continuous extension `∇ u_Ω : ℝⁿ → ℝⁿ` of `gradient (normalizedTorsionSol ...)` to
`closure Ω` (extended by `0` outside `closure Ω`). -/
def normalizedTorsionGrad {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hx : x ∈ closure Ω then
    extendToClosure Ω (gradient (normalizedTorsionSol hn hα hα1 hΩ)) ⟨x, hx⟩
  else 0

/-- Unfolding equality for `TauCeti.PDE.normalizedTorsionGrad`. -/
theorem normalizedTorsionGrad_def {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (x : EuclideanSpace ℝ (Fin n)) :
    normalizedTorsionGrad hn hα hα1 hΩ x = by
      classical
      exact if hx : x ∈ closure Ω then
        extendToClosure Ω (gradient (normalizedTorsionSol hn hα hα1 hΩ)) ⟨x, hx⟩
      else 0 := by
  rw [normalizedTorsionGrad]

/-- Outside `closure Ω`, `normalizedTorsionGrad` vanishes by convention. -/
@[simp, grind =]
theorem normalizedTorsionGrad_of_notMem_closure {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ closure Ω) :
    normalizedTorsionGrad hn hα hα1 hΩ x = 0 := by
  classical
  simp [normalizedTorsionGrad, hx]

/-- Continuity of the extended torsion gradient `normalizedTorsionGrad` on `closure Ω`. -/
theorem continuousOn_normalizedTorsionGrad {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    ContinuousOn (normalizedTorsionGrad hn hα hα1 hΩ) (closure Ω) := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  have huc := uniformContinuousOn_gradient_normalizedTorsionSol hn hα hα1 hΩ
  exact (uniformContinuous_extendToClosure huc).continuous.congr fun ⟨x, hx⟩ ↦ by
    simp [normalizedTorsionGrad, hx]

/-- On the interior domain `Ω`, `normalizedTorsionGrad` agrees with
`gradient (normalizedTorsionSol ...)`. -/
theorem normalizedTorsionGrad_eq_gradient_of_mem {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    normalizedTorsionGrad hn hα hα1 hΩ x = gradient (normalizedTorsionSol hn hα hα1 hΩ) x := by
  classical
  have huc := uniformContinuousOn_gradient_normalizedTorsionSol hn hα hα1 hΩ
  simp only [normalizedTorsionGrad, subset_closure hx, ↓reduceDIte]
  exact extendToClosure_apply_of_mem huc hx

/-- Any continuous extension to `closure Ω` of `gradient u'` for a normalized torsion pair
`(u', lam')` agrees with `normalizedTorsionGrad` on all of `closure Ω`. -/
theorem normalizedTorsionGrad_eq_of_isNormalizedTorsionPair {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) {u' : EuclideanSpace ℝ (Fin n) → ℝ} {lam' : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu' : IsNormalizedTorsionPair α Ω u' lam')
    (hg_cont : ContinuousOn g (closure Ω)) (hg_eq : Set.EqOn g (gradient u') Ω) :
    Set.EqOn g (normalizedTorsionGrad hn hα hα1 hΩ) (closure Ω) := by
  have hu'_eq := normalizedTorsionSol_eq_of_isNormalizedTorsionPair hn hα hα1 hΩ hu'
  have hEq_Ω : Set.EqOn g (normalizedTorsionGrad hn hα hα1 hΩ) Ω := fun x hx ↦ by
    have hev : u' =ᶠ[𝓝 x] normalizedTorsionSol hn hα hα1 hΩ :=
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ hu'_eq (subset_closure hy)
    have hgrad : gradient u' x = gradient (normalizedTorsionSol hn hα hα1 hΩ) x := by
      simp only [gradient, hev.fderiv_eq]
    rw [hg_eq hx, hgrad, normalizedTorsionGrad_eq_gradient_of_mem hn hα hα1 hΩ hx]
  exact hEq_Ω.of_subset_closure hg_cont (continuousOn_normalizedTorsionGrad hn hα hα1 hΩ)
    subset_closure le_rfl

end CanonicalTorsion

/-! ### Uniform interior sphere condition and Hopf nondegeneracy -/

section InteriorSphereAndHopf

/-- Every bounded `C^{2,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) satisfies a uniform interior sphere
condition at every boundary point `z ∈ frontier Ω` with respect to `c1OutwardNormal hn Ω z`. -/
theorem exists_uniform_interior_sphere_of_isC2AlphaDomain {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ r₁ > 0, ∀ z ∈ frontier Ω, ball (z - r₁ • c1OutwardNormal hn Ω z) r₁ ⊆ Ω := by
  have hC1 : IsC1Domain hn Ω := hΩ.isC11Domain.isC1Domain
  obtain ⟨r₀, K, hr₀, hK1, hext⟩ := exists_uniform_exterior_sphere_and_quadratic_trap hΩ
  let r₁ : ℝ := min (r₀ / 3) (1 / (4 * K))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  refine ⟨r₁, hr₁_pos, fun z hz ↦ ?_⟩
  obtain ⟨ν, hν_norm, _, htrap_cl, htrap_in, _⟩ := hext z hz
  let ν₀ : EuclideanSpace ℝ (Fin n) := c1OutwardNormal hn Ω z
  have hν₀_norm : ‖ν₀‖ = 1 := norm_c1OutwardNormal hC1 hz
  have horth : ∀ τ : EuclideanSpace ℝ (Fin n), ⟪τ, ν₀⟫_ℝ = 0 → ⟪ν, τ⟫_ℝ = 0 := fun τ hτ ↦ by
    obtain ⟨γ, hγ0, hγd, hγfr⟩ := exists_c1_boundary_curve hC1 hz hτ
    let g : ℝ → ℝ := fun t ↦ ⟪γ t - z, ν⟫_ℝ
    have hg0 : g 0 = 0 := by simp [g, hγ0]
    have hg_deriv : HasDerivAt g ⟪τ, ν⟫_ℝ 0 := by
      have hsub : HasDerivAt (fun t ↦ γ t - z) τ 0 := hγd.sub_const z
      have hc : HasDerivAt (fun _ : ℝ ↦ ν) (0 : EuclideanSpace ℝ (Fin n)) 0 := hasDerivAt_const 0 ν
      simpa [g, hγ0] using hsub.inner ℝ hc
    let q : ℝ → ℝ := fun t ↦ K * ‖γ t - z‖ ^ 2
    have hq0 : q 0 = 0 := by simp [q, hγ0]
    have hq_deriv : HasDerivAt q 0 0 := by
      have hsub : HasDerivAt (fun t ↦ γ t - z) τ 0 := hγd.sub_const z
      have hsq : HasDerivAt (fun t ↦ ‖γ t - z‖ ^ 2) 0 0 := by
        have h := hsub.inner ℝ hsub
        rw [show (fun t ↦ ⟪γ t - z, γ t - z⟫_ℝ) = fun t ↦ ‖γ t - z‖ ^ 2 from
          funext fun t ↦ real_inner_self_eq_norm_sq _] at h
        simpa [hγ0] using h
      simpa [q] using hsq.const_mul K
    have hγ_ball : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ ball z r₀ :=
      hγd.continuousAt.preimage_mem_nhds
        (by rw [hγ0]; exact isOpen_ball.mem_nhds (mem_ball_self hr₀))
    have hbound : ∀ᶠ t in 𝓝 (0 : ℝ), |g t| ≤ q t := by
      filter_upwards [hγfr, hγ_ball] with t ht_fr ht_ball
      have ht_cl : γ t ∈ closure Ω := frontier_subset_closure ht_fr
      have ht_notΩ : γ t ∉ Ω := by
        have h2 := ht_fr.2
        rwa [hΩ.isOpen.interior_eq] at h2
      have hlow : -q t ≤ g t := htrap_cl (γ t) ht_ball ht_cl
      have hhigh : g t ≤ q t := by
        by_contra hlt
        push Not at hlt
        exact ht_notΩ (htrap_in (γ t) ht_ball hlt)
      exact abs_le.mpr ⟨hlow, hhigh⟩
    have hslope_g := hasDerivAt_iff_tendsto_slope.mp hg_deriv
    have hslope_q := hasDerivAt_iff_tendsto_slope.mp hq_deriv
    have hslope_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), |slope g 0 t| ≤ slope q 0 t := by
      filter_upwards [nhdsWithin_le_nhds hbound, self_mem_nhdsWithin] with t ht ht_pos
      have ht0 : 0 < t := mem_Ioi.mp ht_pos
      simp only [slope_def_field, sub_zero, hg0, hq0, abs_div, abs_of_pos ht0]
      exact div_le_div_of_nonneg_right ht ht0.le
    have htend_abs : Tendsto (fun t ↦ |slope g 0 t|) (𝓝[>] 0) (𝓝 |⟪τ, ν⟫_ℝ|) :=
      (hslope_g.mono_left (nhdsWithin_mono 0 (fun _ ht ↦ (mem_Ioi.mp ht).ne'))).abs
    have htend_q : Tendsto (slope q 0) (𝓝[>] 0) (𝓝 0) :=
      hslope_q.mono_left (nhdsWithin_mono 0 (fun _ ht ↦ (mem_Ioi.mp ht).ne'))
    have hle0 : |⟪τ, ν⟫_ℝ| ≤ 0 := le_of_tendsto_of_tendsto htend_abs htend_q hslope_bound
    rw [real_inner_comm]
    exact abs_nonpos_iff.mp hle0
  have hν_eq : ν = -ν₀ := by
    rcases eq_or_eq_neg_of_unit_orth hν_norm hν₀_norm horth with hpos | hneg
    · exfalso
      obtain ⟨ε, hε, hspec⟩ :=
        (isBoundaryOutwardNormal_iff.mp (isBoundaryOutwardNormal_c1OutwardNormal hC1)).2.1 z hz
      let t : ℝ := min (min (r₀ / 2) (1 / (2 * K))) (ε / 2)
      have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have ht_r₀ : t < r₀ :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀)
      have ht_K : t ≤ 1 / (2 * K) := (min_le_left _ _).trans (min_le_right _ _)
      have ht_ε : t < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
      have hx_ball : z + t • ν₀ ∈ ball z r₀ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
          hν₀_norm, mul_one]
        exact ht_r₀
      have hx_notcl : z + t • ν₀ ∉ closure Ω := (hspec t ⟨ht_pos, ht_ε⟩).2
      have hx_in : z + t • ν₀ ∈ Ω := by
        refine htrap_in (z + t • ν₀) hx_ball ?_
        rw [add_sub_cancel_left, hpos, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm,
          one_pow, mul_one, norm_smul, Real.norm_of_nonneg ht_pos.le, hν₀_norm, mul_one]
        have hKt : K * t ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left ht_K (by linarith : 0 ≤ K)
          rwa [show K * (1 / (2 * K)) = 1 / 2 by field_simp [show K ≠ 0 by linarith]] at this
        nlinarith
      exact hx_notcl (subset_closure hx_in)
    · exact hneg
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  have hx_z_ball : x ∈ ball z r₀ := by
    rw [mem_ball, dist_eq_norm]
    have hx' : ‖x - (z - r₁ • ν₀)‖ < r₁ := hx
    have hzy : ‖(z - r₁ • ν₀) - z‖ = r₁ := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr₁_pos.le, hν₀_norm,
        mul_one]
    calc ‖x - z‖
        ≤ ‖x - (z - r₁ • ν₀)‖ + ‖(z - r₁ • ν₀) - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < r₁ + r₁ := by rw [hzy]; linarith
      _ ≤ 2 * (r₀ / 3) := by linarith [min_le_left (r₀ / 3) (1 / (4 * K))]
      _ < r₀ := by linarith
  refine htrap_in x hx_z_ball ?_
  have hsq : ‖x - (z - r₁ • ν₀)‖ ^ 2 < r₁ ^ 2 := by nlinarith [norm_nonneg (x - (z - r₁ • ν₀))]
  have hdiff : x - (z - r₁ • ν₀) = (x - z) + r₁ • ν₀ := by abel
  have hexp : ‖x - (z - r₁ • ν₀)‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * r₁ * ⟪x - z, ν₀⟫_ℝ + r₁ ^ 2 := by
    rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr₁_pos.le, hν₀_norm, mul_one,
      inner_smul_right]
    ring
  have hlt_inner : ‖x - z‖ ^ 2 < 2 * r₁ * ⟪x - z, -ν₀⟫_ℝ := by
    rw [inner_neg_right]
    linarith
  have hr₁_K : 2 * r₁ * K ≤ 1 / 2 := by
    have h1 : r₁ ≤ 1 / (4 * K) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * K)
    rw [show 2 * K * (1 / (4 * K)) = 1 / 2 by field_simp [show K ≠ 0 by linarith]; norm_num] at h2
    linarith
  have hmul : (2 * r₁) * (K * ‖x - z‖ ^ 2) < (2 * r₁) * ⟪x - z, -ν₀⟫_ℝ := by
    calc (2 * r₁) * (K * ‖x - z‖ ^ 2) = (2 * r₁ * K) * ‖x - z‖ ^ 2 := by ring
      _ ≤ 1 * ‖x - z‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = ‖x - z‖ ^ 2 := one_mul _
      _ < 2 * r₁ * ⟪x - z, -ν₀⟫_ℝ := hlt_inner
  rw [hν_eq]
  exact lt_of_mul_lt_mul_left hmul (by positivity)

/-- **Hopf normal-derivative nondegeneracy**: at every boundary point `z ∈ frontier Ω`, the
outward normal derivative `⟪normalizedTorsionGrad ... z, c1OutwardNormal hn Ω z⟫_ℝ` is strictly
negative. -/
theorem inner_normalizedTorsionGrad_c1OutwardNormal_neg {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {hα : 0 < α} {hα1 : α < 1} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) :
    ∀ z ∈ frontier Ω,
      ⟪normalizedTorsionGrad hn hα hα1 hΩ z, c1OutwardNormal hn Ω z⟫_ℝ < 0 := by
  have hC1 : IsC1Domain hn Ω := hΩ.isC11Domain.isC1Domain
  obtain ⟨r₁, hr₁_pos, hsph⟩ := exists_uniform_interior_sphere_of_isC2AlphaDomain hΩ
  let u := normalizedTorsionSol hn hα hα1 hΩ
  let lam := normalizedTorsionLambda hn hα hα1 hΩ
  let g := normalizedTorsionGrad hn hα hα1 hΩ
  have hlam_pos : 0 < lam := normalizedTorsionLambda_pos hn hα hα1 hΩ
  obtain ⟨hu_cont, hu_cd, _, _, hu_lap, hu_bdry, _⟩ :=
    (isNormalizedTorsionPair_iff α Ω u lam).mp (normalizedTorsionPair_spec hn hα hα1 hΩ)
  have hg_cont : ContinuousOn g (closure Ω) := continuousOn_normalizedTorsionGrad hn hα hα1 hΩ
  intro z hz
  let ν : EuclideanSpace ℝ (Fin n) := c1OutwardNormal hn Ω z
  have hν_norm : ‖ν‖ = 1 := norm_c1OutwardNormal hC1 hz
  let y : EuclideanSpace ℝ (Fin n) := z - r₁ • ν
  have hball_sub : ball y r₁ ⊆ Ω := hsph z hz
  have hcb_sub_cl : closedBall y r₁ ⊆ closure Ω := by
    rw [← closure_ball y hr₁_pos.ne']
    exact closure_mono hball_sub
  let ε : ℝ := lam / (2 * (n : ℝ))
  have hε_pos : 0 < ε := by positivity
  let b : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ε * (r₁ ^ 2 - ‖x - y‖ ^ 2)
  have hb_cd : ContDiff ℝ 2 b := contDiff_scaled_ball_quadratic y ε r₁
  have hb_le : ∀ x ∈ closedBall y r₁, b x ≤ u x :=
    torsion_dirichlet_comparison hn (isCompact_closedBall y r₁) hb_cd.continuous.continuousOn
      (hu_cont.mono hcb_sub_cl) (fun _ _ ↦ hb_cd.contDiffAt)
      (fun x hx ↦ by
        rw [interior_closedBall y hr₁_pos.ne'] at hx
        exact hu_cd.contDiffAt (hΩ.isOpen.mem_nhds (hball_sub hx)))
      (fun x hx ↦ by
        rw [interior_closedBall y hr₁_pos.ne'] at hx
        have hbl := laplacian_scaled_ball_quadratic y ε r₁ x
        have hbl' : Δ b x = -lam := by
          rw [hbl]
          dsimp only [ε]
          field_simp [show (n : ℝ) ≠ 0 by positivity]
        have hul : Δ u x = -lam := by linarith [hu_lap x (hball_sub hx)]
        rw [hbl', hul])
      (fun w hw ↦ by
        rw [frontier_closedBall y hr₁_pos.ne'] at hw
        have hw_norm : ‖w - y‖ = r₁ := by rwa [mem_sphere, dist_eq_norm] at hw
        have hbw : b w = 0 := by simp [b, hw_norm]
        rw [hbw]
        exact normalizedTorsionSol_nonneg_of_mem_closure hn hα hα1 hΩ
          (hcb_sub_cl (sphere_subset_closedBall hw)))
  have hray_in : ∀ t ∈ Ioo 0 r₁, z - t • ν ∈ ball y r₁ := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm]
    have hdiff : (z - t • ν) - y = (r₁ - t) • ν := by dsimp only [y]; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le), hν_norm, mul_one]
    linarith [ht.1]
  have hmvt_ineq : ∀ s ∈ Ioo 0 r₁, ∃ c ∈ Ioo 0 s,
      ε * (2 * r₁ - s) ≤ -⟪g (z - c • ν), ν⟫_ℝ := fun s hs ↦ by
    let φ : ℝ → ℝ := fun t ↦ u (z - t • ν)
    have hφ_maps : MapsTo (fun t : ℝ ↦ z - t • ν) (Icc 0 s) (closure Ω) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using frontier_subset_closure hz
      · exact subset_closure (hball_sub (hray_in t ⟨ht_pos, ht.2.trans_lt hs.2⟩))
    have hφ_cont : ContinuousOn φ (Icc 0 s) :=
      hu_cont.comp (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn hφ_maps
    have hφ_deriv : ∀ t ∈ Ioo 0 s, HasDerivAt φ (-⟪g (z - t • ν), ν⟫_ℝ) t := fun t ht ↦ by
      have ht_mem : z - t • ν ∈ Ω := hball_sub (hray_in t ⟨ht.1, ht.2.trans hs.2⟩)
      have hu_at : HasGradientAt u (gradient u (z - t • ν)) (z - t • ν) :=
        ((hu_cd.contDiffAt (hΩ.isOpen.mem_nhds ht_mem)).differentiableAt two_ne_zero).hasGradientAt
      have hline : HasDerivAt (fun r : ℝ ↦ z - r • ν) (-ν) t := by
        have h := ((hasDerivAt_id t).smul_const ν).const_sub z
        simpa using h
      have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hu_at).comp_hasDerivAt t hline
      have hg_at : g (z - t • ν) = gradient u (z - t • ν) :=
        normalizedTorsionGrad_eq_gradient_of_mem hn hα hα1 hΩ ht_mem
      refine hcomp.congr_deriv ?_
      simp only [InnerProductSpace.toDual_apply_apply, inner_neg_right, hg_at]
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ -⟪g (z - t • ν), ν⟫_ℝ)
      hs.1 hφ_cont hφ_deriv
    refine ⟨c, hc, ?_⟩
    have hφ0 : φ 0 = 0 := by simp [φ, hu_bdry z hz]
    have hbu : b (z - s • ν) ≤ φ s := hb_le (z - s • ν) (ball_subset_closedBall (hray_in s hs))
    have hb_val : b (z - s • ν) = ε * s * (2 * r₁ - s) := by
      have hdiff : (z - s • ν) - y = (r₁ - s) • ν := by dsimp only [y]; module
      have hnorm : ‖(z - s • ν) - y‖ = r₁ - s := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le), hν_norm, mul_one]
      simp only [b, hnorm]
      ring
    have hslope_le : ε * (2 * r₁ - s) ≤ (φ s - φ 0) / (s - 0) := by
      rw [hφ0, sub_zero, sub_zero, le_div_iff₀ hs.1]
      linarith
    linarith [hc_eq]
  have hquant : 2 * r₁ * ε ≤ -⟪g z, ν⟫_ℝ := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hinner_cont : ContinuousWithinAt (fun x ↦ -⟪g x, ν⟫_ℝ) (closure Ω) z :=
      ((hg_cont z (frontier_subset_closure hz)).inner continuousWithinAt_const).neg
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hinner_cont (η / 2) (half_pos hη)
    let s : ℝ := min (r₁ / 2) (min (δ / 2) (η / (4 * ε)))
    have hs_pos : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hs_r₁ : s < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
    obtain ⟨c, hc, hc_ineq⟩ := hmvt_ineq s ⟨hs_pos, hs_r₁⟩
    have hxc_mem : z - c • ν ∈ closure Ω :=
      subset_closure (hball_sub (hray_in c ⟨hc.1, hc.2.trans hs_r₁⟩))
    have hxc_dist : dist (z - c • ν) z < δ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hc.1.le,
        hν_norm, mul_one]
      have hs_δ : s < δ :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
      exact hc.2.trans hs_δ
    have hclose := hδ hxc_mem hxc_dist
    rw [Real.dist_eq, abs_lt] at hclose
    have hεs : ε * s ≤ η / 4 := by
      have hs_η : s ≤ η / (4 * ε) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 := mul_le_mul_of_nonneg_left hs_η hε_pos.le
      rwa [show ε * (η / (4 * ε)) = η / 4 by field_simp [hε_pos.ne']] at h1
    linarith
  have hpos_bound : 0 < 2 * r₁ * ε := by positivity
  linarith

/-- **Hopf boundary gradient norm positivity**: at every boundary point `z ∈ frontier Ω`, the
Euclidean norm `‖normalizedTorsionGrad ... z‖` is strictly positive. -/
theorem norm_normalizedTorsionGrad_pos {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {hα : 0 < α} {hα1 : α < 1} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) :
    ∀ z ∈ frontier Ω, 0 < ‖normalizedTorsionGrad hn hα hα1 hΩ z‖ := by
  have hC1 : IsC1Domain hn Ω := hΩ.isC11Domain.isC1Domain
  intro z hz
  have hneg := inner_normalizedTorsionGrad_c1OutwardNormal_neg (hα := hα) (hα1 := hα1) hΩ z hz
  have hcs := real_inner_le_norm (-normalizedTorsionGrad hn hα hα1 hΩ z) (c1OutwardNormal hn Ω z)
  rw [inner_neg_left, norm_neg, norm_c1OutwardNormal hC1 hz, mul_one] at hcs
  linarith

end InteriorSphereAndHopf

/-! ### Positive witness on the unit Euclidean ball -/

section Witness

/-- Positive witness under standard Lean axioms: on the open unit Euclidean ball
`Ω = ball 0 1 ⊆ ℝⁿ` (`n ≥ 1`, `α ≤ 1`), the normalized quadratic function
`u(x) = c_n (1 - ‖x‖²)` with `c_n = (∫ x in ball 0 1, (1 - ‖x‖²))⁻¹` and `λ = 2 n c_n`
forms a valid normalized torsion pair with `λ > 0`. -/
theorem isNormalizedTorsionPair_unitBall {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
    let c_n : ℝ := (∫ x in Ω, (1 - ‖x‖ ^ 2))⁻¹
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c_n * (1 - ‖x‖ ^ 2)
    let lam : ℝ := 2 * (n : ℝ) * c_n
    IsC2AlphaDomain hn Ω α ∧ IsNormalizedTorsionPair α Ω u lam ∧ 0 < lam := by
  intro Ω c_n u lam
  have hΩ : IsC2AlphaDomain hn Ω α := isC2AlphaDomain_ball hn 0 zero_lt_one hα1
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  have hq_cd : ContDiff ℝ 2 q := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hq_int_cl : IntegrableOn q (closedBall 0 1) :=
    hq_cd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hq_int : IntegrableOn q Ω := hq_int_cl.mono_set ball_subset_closedBall
  have hq_pos : ∀ x ∈ Ω, 0 < q x := fun x hx ↦ by
    rw [mem_ball, dist_zero_right] at hx
    have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    linarith [show q x = 1 - ‖x‖ ^ 2 from rfl]
  have hI_pos : 0 < ∫ x in Ω, q x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hq_int).2 ?_
    · rw [EventuallyLE, ae_restrict_iff' isOpen_ball.measurableSet]
      exact Eventually.of_forall fun x hx ↦ (hq_pos x hx).le
    · have hsupp : Function.support q ∩ Ω = Ω :=
        inter_eq_self_of_subset_right fun x hx ↦ (hq_pos x hx).ne'
      rw [hsupp]
      exact isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
  have hc_pos : 0 < c_n := inv_pos.mpr hI_pos
  have hlam_pos : 0 < lam := by positivity
  have hu_cd : ContDiff ℝ 2 u := contDiff_const.mul hq_cd
  have hu_bdd : ∃ M_u : ℝ, ∀ x ∈ Ω,
      |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u := by
    have hcb : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := isCompact_closedBall 0 1
    obtain ⟨M₀, hM₀⟩ := hcb.exists_bound_of_continuousOn hu_cd.continuous.continuousOn
    obtain ⟨M₁, hM₁⟩ := hcb.exists_bound_of_continuousOn
      ((hu_cd.continuous_fderiv two_ne_zero).continuousOn)
    obtain ⟨M₂, hM₂⟩ := hcb.exists_bound_of_continuousOn
      ((hu_cd.continuous_iteratedFDeriv le_rfl).continuousOn)
    refine ⟨max M₀ (max M₁ M₂), fun x hx ↦ ?_⟩
    have hx_cb : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := ball_subset_closedBall hx
    refine ⟨?_, ?_, ?_⟩
    · have h := hM₀ x hx_cb
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    · exact (hM₁ x hx_cb).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hM₂ x hx_cb).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hu_hol : ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω := by
    have hf2_const : ∀ x y : EuclideanSpace ℝ (Fin n),
        iteratedFDeriv ℝ 2 u x = iteratedFDeriv ℝ 2 u y := by
      have hpt : ∀ x : EuclideanSpace ℝ (Fin n), ∀ m : Fin 2 → EuclideanSpace ℝ (Fin n),
          iteratedFDeriv ℝ 2 u x m = -(2 * c_n * ⟪m 0, m 1⟫_ℝ) := fun x m ↦ by
        have hsplit : u = (fun _ ↦ c_n) - c_n • fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 := by
          ext z; simp [u]; ring
        have hnsq_d : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x :=
          (contDiff_norm_sq ℝ).contDiffAt.differentiableAt two_ne_zero
        have hf1 : fderiv ℝ u = -c_n • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by
          ext z v
          rw [hsplit, fderiv_sub (differentiableAt_const _)
            ((contDiff_norm_sq ℝ).contDiffAt.differentiableAt two_ne_zero |>.const_smul c_n),
            fderiv_const_smul_field]
          simp
        rw [iteratedFDeriv_two_apply, hf1, fderiv_const_smul_field]
        simp [fderiv_fderiv_norm_sq_apply]
        ring
      intro x y; ext m; rw [hpt x m, hpt y m]
    exact ⟨0, fun x _ y _ ↦ by rw [hf2_const x y, edist_self]; simp⟩
  have hu_lap : ∀ x ∈ Ω, -Δ u x = lam := fun x _ ↦ by
    have heq : u = fun z ↦ c_n * (1 ^ 2 - ‖z - 0‖ ^ 2) := by ext z; simp [u]
    rw [heq, laplacian_scaled_ball_quadratic 0 c_n 1 x]
    dsimp only [lam]
    ring
  have hu_bdry : ∀ z ∈ frontier Ω, u z = 0 := fun z hz ↦ by
    have hfront : frontier Ω = sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [frontier, closure_ball 0 one_ne_zero, isOpen_ball.interior_eq, closedBall_sdiff_ball]
    rw [hfront, mem_sphere, dist_zero_right] at hz
    simp [u, hz]
  have hu_int : ∫ x in Ω, u x = 1 := by
    change ∫ x in Ω, c_n * q x = 1
    rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  exact ⟨hΩ, ⟨hu_cd.continuous.continuousOn, hu_cd.contDiffOn, hu_bdd, hu_hol, hu_lap, hu_bdry,
    hu_int⟩, hlam_pos⟩

end Witness

end TauCeti.PDE
