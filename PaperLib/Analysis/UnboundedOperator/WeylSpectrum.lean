/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

import Mathlib.Analysis.Real.Cardinality

/-!
# Point, Continuous, and Weyl Spectra of Unbounded Operators

This module develops the point spectrum, continuous spectrum, and Weyl spectrum (together with
their real slices) of a partial linear map `T : H →ₗ.[ℂ] H` on a complex inner product or Hilbert
space `H`, establishing core spectral inclusions, orthogonality and countability of real point
spectra on separable spaces, the self-adjoint characterization of the continuous spectrum, lower
bounds on real spectra of semibounded self-adjoint operators, uncountability and infimum bounds
along open intervals in the real Weyl spectrum, and concrete witnesses on `ℓ²(ℕ, ℂ)`.

## Main declarations

* `LinearPMap.pointSpectrum`, `LinearPMap.continuousSpectrum`, `LinearPMap.weylSpectrum`,
  `LinearPMap.realPointSpectrum`, `LinearPMap.realContinuousSpectrum`,
  `LinearPMap.realWeylSpectrum`: spectral subsets with `_def` and `@[simp, grind =]` `mem_*_iff`
  characterizations.
* `LinearPMap.pointSpectrum_subset_spectrum`, `LinearPMap.continuousSpectrum_subset_spectrum`,
  `LinearPMap.weylSpectrum_subset_spectrum`, `LinearPMap.sInf_realWeylSpectrum_le_of_Ioo_subset`:
  general spectral inclusions and Weyl-interval infimum bound.
* `LinearPMap.IsFormalAdjoint.inner_eq_zero_of_eigenvalues_ne`,
  `LinearPMap.IsFormalAdjoint.countable_realPointSpectrum`: eigenvectors of a symmetric operator
  for distinct eigenvalues are orthogonal, and the real point spectrum on a separable space is
  countable.
* `IsSelfAdjoint.dense_range_smulSub_of_notMem_pointSpectrum`,
  `IsSelfAdjoint.mem_continuousSpectrum_iff`, `IsSelfAdjoint.realContinuousSpectrum_eq`:
  self-adjoint characterizations of dense range and continuous spectrum.
* `IsSelfAdjoint.hasLowerBound_imp_bddBelow_realSpectrum`,
  `IsSelfAdjoint.bddBelow_realContinuousSpectrum_of_hasLowerBound`,
  `IsSelfAdjoint.bddBelow_realWeylSpectrum_of_hasLowerBound`: lower bounds on real spectral sets of
  semibounded self-adjoint operators.
* `IsSelfAdjoint.uncountable_Ioo_inter_realContinuousSpectrum`,
  `IsSelfAdjoint.nonempty_Ioo_inter_realContinuousSpectrum`,
  `IsSelfAdjoint.sInf_realContinuousSpectrum_le_of_Ioo_subset_realWeylSpectrum`,
  `IsSelfAdjoint.sInf_realContinuousSpectrum_le_of_Ioo_subset_of_hasLowerBound`,
  `IsSelfAdjoint.sInf_realWeylSpectrum_le_of_Ioo_subset_realWeylSpectrum`,
  `IsSelfAdjoint.sInf_realContinuousSpectrum_lt_zero`: interval criteria for continuous spectrum
  and infimum bounds on separable Hilbert spaces.
* `LinearPMap.invSuccDiagCLM`, `LinearPMap.invSuccDiagPMap`,
  `LinearPMap.zero_mem_continuousSpectrum_invSuccDiagPMap`,
  `LinearPMap.zero_mem_weylSpectrum_invSuccDiagPMap`,
  `LinearPMap.zero_notMem_pointSpectrum_invSuccDiagPMap`,
  `LinearPMap.one_mem_pointSpectrum_invSuccDiagPMap`,
  `LinearPMap.one_notMem_continuousSpectrum_invSuccDiagPMap`,
  `LinearPMap.one_notMem_weylSpectrum_invSuccDiagPMap`,
  `LinearPMap.two_notMem_spectrum_invSuccDiagPMap`: concrete diagonal operator on
  `lp (fun _ : ℕ ↦ ℂ) 2` witnessing positive and negative memberships across all spectral subsets.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapter VII–VIII.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 5, 8.
* P. D. Hislop and I. M. Sigal, *Introduction to Spectral Theory*, Springer (1996), Chapter 7.
-/

@[expose] public section

noncomputable section

open Filter Set Submodule TopologicalSpace
open scoped Topology ENNReal InnerProductSpace LinearPMap

namespace LinearPMap

/-! ### Spectral subsets and membership API -/

section PointSpectrum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The **point spectrum** `σ_p(T)` of a partial linear map `T : X →ₗ.[ℂ] X`: the set of scalars
`z : ℂ` admitting a nonzero eigenvector `x ∈ D(T)` with `T x = z • x`. -/
def pointSpectrum (T : X →ₗ.[ℂ] X) : Set ℂ :=
  {z | ∃ x : T.domain, (x : X) ≠ 0 ∧ T x = z • (x : X)}

theorem pointSpectrum_def (T : X →ₗ.[ℂ] X) :
    T.pointSpectrum = {z | ∃ x : T.domain, (x : X) ≠ 0 ∧ T x = z • (x : X)} := rfl

@[simp, grind =] theorem mem_pointSpectrum_iff {T : X →ₗ.[ℂ] X} {z : ℂ} :
    z ∈ T.pointSpectrum ↔ ∃ x : T.domain, (x : X) ≠ 0 ∧ T x = z • (x : X) := Iff.rfl

end PointSpectrum

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **continuous spectrum** `σ_c(T)` of a partial linear map `T : H →ₗ.[ℂ] H`: the set of
spectral values `z ∈ σ(T) \ σ_p(T)` for which `z • I - T` has dense range in `H`. -/
def continuousSpectrum (T : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | z ∈ T.spectrum ∧ z ∉ T.pointSpectrum ∧ Dense ((T.smulSub z).range : Set H)}

theorem continuousSpectrum_def (T : H →ₗ.[ℂ] H) :
    T.continuousSpectrum =
      {z | z ∈ T.spectrum ∧ z ∉ T.pointSpectrum ∧ Dense ((T.smulSub z).range : Set H)} := rfl

@[simp, grind =] theorem mem_continuousSpectrum_iff {T : H →ₗ.[ℂ] H} {z : ℂ} :
    z ∈ T.continuousSpectrum ↔
      z ∈ T.spectrum ∧ z ∉ T.pointSpectrum ∧ Dense ((T.smulSub z).range : Set H) := Iff.rfl

/-- The **Weyl spectrum** `σ_W(T)` of a partial linear map `T : H →ₗ.[ℂ] H`, defined via singular
Weyl sequences: scalars `z : ℂ` admitting an orthonormal sequence `u : ℕ → D(T)` in `H` such that
`‖T (u n) - z • u n‖ → 0` as `n → ∞`. -/
def weylSpectrum (T : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | ∃ u : ℕ → T.domain, Orthonormal ℂ (fun n ↦ (u n : H)) ∧
    Tendsto (fun n ↦ ‖T (u n) - z • (u n : H)‖) atTop (nhds 0)}

theorem weylSpectrum_def (T : H →ₗ.[ℂ] H) :
    T.weylSpectrum = {z | ∃ u : ℕ → T.domain, Orthonormal ℂ (fun n ↦ (u n : H)) ∧
      Tendsto (fun n ↦ ‖T (u n) - z • (u n : H)‖) atTop (nhds 0)} := rfl

@[simp, grind =] theorem mem_weylSpectrum_iff {T : H →ₗ.[ℂ] H} {z : ℂ} :
    z ∈ T.weylSpectrum ↔ ∃ u : ℕ → T.domain, Orthonormal ℂ (fun n ↦ (u n : H)) ∧
      Tendsto (fun n ↦ ‖T (u n) - z • (u n : H)‖) atTop (nhds 0) := Iff.rfl

/-- The **real point spectrum** of `T : H →ₗ.[ℂ] H`: `{r : ℝ | (r : ℂ) ∈ T.pointSpectrum}`. -/
def realPointSpectrum (T : H →ₗ.[ℂ] H) : Set ℝ := {r : ℝ | (r : ℂ) ∈ T.pointSpectrum}

theorem realPointSpectrum_def (T : H →ₗ.[ℂ] H) :
    T.realPointSpectrum = {r : ℝ | (r : ℂ) ∈ T.pointSpectrum} := rfl

@[simp, grind =] theorem mem_realPointSpectrum_iff {T : H →ₗ.[ℂ] H} {r : ℝ} :
    r ∈ T.realPointSpectrum ↔ (r : ℂ) ∈ T.pointSpectrum := Iff.rfl

/-- The **real continuous spectrum** of `T : H →ₗ.[ℂ] H`:
`{r : ℝ | (r : ℂ) ∈ T.continuousSpectrum}`. -/
def realContinuousSpectrum (T : H →ₗ.[ℂ] H) : Set ℝ := {r : ℝ | (r : ℂ) ∈ T.continuousSpectrum}

theorem realContinuousSpectrum_def (T : H →ₗ.[ℂ] H) :
    T.realContinuousSpectrum = {r : ℝ | (r : ℂ) ∈ T.continuousSpectrum} := rfl

@[simp, grind =] theorem mem_realContinuousSpectrum_iff {T : H →ₗ.[ℂ] H} {r : ℝ} :
    r ∈ T.realContinuousSpectrum ↔ (r : ℂ) ∈ T.continuousSpectrum := Iff.rfl

/-- The **real Weyl spectrum** of `T : H →ₗ.[ℂ] H`: `{r : ℝ | (r : ℂ) ∈ T.weylSpectrum}`. -/
def realWeylSpectrum (T : H →ₗ.[ℂ] H) : Set ℝ := {r : ℝ | (r : ℂ) ∈ T.weylSpectrum}

theorem realWeylSpectrum_def (T : H →ₗ.[ℂ] H) :
    T.realWeylSpectrum = {r : ℝ | (r : ℂ) ∈ T.weylSpectrum} := rfl

@[simp, grind =] theorem mem_realWeylSpectrum_iff {T : H →ₗ.[ℂ] H} {r : ℝ} :
    r ∈ T.realWeylSpectrum ↔ (r : ℂ) ∈ T.weylSpectrum := Iff.rfl

/-! ### Core spectral inclusions and orthogonality -/

/-- Every eigenvalue of `T` belongs to `T.spectrum`. -/
theorem pointSpectrum_subset_spectrum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →ₗ.[ℂ] X) : T.pointSpectrum ⊆ T.spectrum := by
  rintro z ⟨x, hx0, hTx⟩; rw [mem_spectrum_iff]; intro hz
  exact hx0 (congrArg Subtype.val (eq_zero_of_apply_eq_smul hz x hTx))

/-- The continuous spectrum of `T` is contained in `T.spectrum`. -/
theorem continuousSpectrum_subset_spectrum (T : H →ₗ.[ℂ] H) :
    T.continuousSpectrum ⊆ T.spectrum := fun _ hz ↦ hz.1

/-- Every point of the Weyl spectrum of `T` belongs to `T.spectrum`. -/
theorem weylSpectrum_subset_spectrum (T : H →ₗ.[ℂ] H) : T.weylSpectrum ⊆ T.spectrum := by
  rintro z ⟨u, hu_ortho, hu_lim⟩; rw [mem_spectrum_iff]; intro hz
  let R := T.resolvent z
  have hbound : ∀ n, (1 : ℝ) ≤ ‖R‖ * ‖T (u n) - z • (u n : H)‖ := fun n ↦ calc
    (1 : ℝ) = ‖(u n : H)‖ := (hu_ortho.norm_eq_one n).symm
    _ = ‖R (z • (u n : H) - T (u n))‖ := by rw [resolvent_smul_sub_apply hz (u n)]
    _ ≤ ‖R‖ * ‖z • (u n : H) - T (u n)‖ := R.le_opNorm _
    _ = ‖R‖ * ‖T (u n) - z • (u n : H)‖ := by rw [norm_sub_rev]
  have hlimR : Tendsto (fun n ↦ ‖R‖ * ‖T (u n) - z • (u n : H)‖) atTop (nhds 0) := by
    simpa only [mul_zero] using hu_lim.const_mul ‖R‖
  obtain ⟨n, hn⟩ := (hlimR.eventually (gt_mem_nhds zero_lt_one)).exists
  linarith [hbound n]

/-- If `a < b`, `(a, b) ⊆ T.realWeylSpectrum`, and `T.realWeylSpectrum` is bounded below, then
`sInf T.realWeylSpectrum ≤ a`. -/
theorem sInf_realWeylSpectrum_le_of_Ioo_subset {T : H →ₗ.[ℂ] H} {a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ T.realWeylSpectrum) (hbdd : BddBelow T.realWeylSpectrum) :
    sInf T.realWeylSpectrum ≤ a := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let x := min ((a + b) / 2) (a + ε / 2)
  have hmem : x ∈ Ioo a b := ⟨lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith)⟩
  exact (csInf_le hbdd (hsub hmem)).trans_lt ((min_le_right _ _).trans_lt (by linarith))

/-- Eigenvectors of a symmetric operator corresponding to distinct real eigenvalues are
orthogonal. -/
theorem IsFormalAdjoint.inner_eq_zero_of_eigenvalues_ne {T : H →ₗ.[ℂ] H}
    (hsym : T.IsFormalAdjoint T) {r₁ r₂ : ℝ} (hne : r₁ ≠ r₂) {x y : T.domain}
    (hx : T x = (r₁ : ℂ) • (x : H)) (hy : T y = (r₂ : ℂ) • (y : H)) :
    ⟪(x : H), (y : H)⟫_ℂ = 0 := by
  have h := hsym x y
  rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  have hsub : ((r₁ : ℂ) - (r₂ : ℂ)) * ⟪(x : H), (y : H)⟫_ℂ = 0 := by linear_combination h
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

/-- On a separable complex inner product space, the real point spectrum of a symmetric partial
linear map is countable. -/
theorem IsFormalAdjoint.countable_realPointSpectrum [SeparableSpace H] {T : H →ₗ.[ℂ] H}
    (hsym : T.IsFormalAdjoint T) : T.realPointSpectrum.Countable := by
  classical
  have hex : ∀ r : T.realPointSpectrum,
      ∃ v : T.domain, ‖(v : H)‖ = 1 ∧ T v = ((r : ℝ) : ℂ) • (v : H) := fun r ↦ by
    obtain ⟨x, hx0, hTx⟩ := mem_pointSpectrum_iff.mp (mem_realPointSpectrum_iff.mp r.2)
    refine ⟨((‖(x : H)‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
    · rw [Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    · rw [LinearPMap.map_smul, hTx, Submodule.coe_smul, smul_comm]
  choose v hv_norm hv_eig using hex
  have hv_ortho : Orthonormal ℂ (fun r : T.realPointSpectrum ↦ (v r : H)) :=
    ⟨hv_norm, fun r₁ r₂ hne ↦ hsym.inner_eq_zero_of_eigenvalues_ne
      (Subtype.coe_ne_coe.mpr hne) (hv_eig r₁) (hv_eig r₂)⟩
  have hdist : Pairwise (fun r₁ r₂ : T.realPointSpectrum ↦
      Disjoint (Metric.ball (v r₁ : H) (1 / 2)) (Metric.ball (v r₂ : H) (1 / 2))) := by
    intro r₁ r₂ hne; refine Metric.ball_disjoint_ball ?_
    have hsq : ‖(v r₁ : H) - (v r₂ : H)‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, hv_norm r₁, hv_norm r₂, hv_ortho.inner_eq_zero hne, RCLike.zero_re]; ring
    have hge1 : (1 : ℝ) ≤ ‖(v r₁ : H) - (v r₂ : H)‖ := by
      nlinarith [norm_nonneg ((v r₁ : H) - (v r₂ : H))]
    rw [dist_eq_norm]; linarith
  have : Countable T.realPointSpectrum :=
    hdist.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
      (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  exact Set.to_countable T.realPointSpectrum

end Definitions

/-! ### Self-adjoint continuous spectrum, lower bounds, and Weyl intervals -/

section SelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a self-adjoint operator `T` and `r : ℝ`, if `(r : ℂ)` is not an eigenvalue of `T`, then
`T.smulSub (r : ℂ)` has dense range in `H`. -/
theorem _root_.IsSelfAdjoint.dense_range_smulSub_of_notMem_pointSpectrum {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) {r : ℝ} (hr : (r : ℂ) ∉ T.pointSpectrum) :
    Dense ((T.smulSub (r : ℂ)).range : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  have hortho : ∀ x : T.domain, ⟪y, (r : ℂ) • (x : H) - T x⟫_ℂ = 0 := fun x ↦
    (Submodule.mem_orthogonal' _ y).mp hy _ (LinearMap.mem_range.mpr ⟨x, T.smulSub_apply (r : ℂ) x⟩)
  obtain ⟨hy_dom, hTy⟩ := exists_adjoint_apply_eq_of_inner_smul_sub_eq_zero hT.dense_domain hortho
  obtain ⟨z, hz_coe, hTz⟩ := exists_of_le (isSelfAdjoint_def.mp hT).le ⟨y, hy_dom⟩
  have hy_eq : y = (z : H) := hz_coe
  have heig : T z = (r : ℂ) • (z : H) := by
    rw [← hTz, hTy, Complex.conj_ofReal, hy_eq]
  by_contra hy0
  exact hr ⟨z, hy_eq ▸ hy0, heig⟩

/-- For a self-adjoint operator `T`, a scalar `z` lies in `T.continuousSpectrum` if and only if
`z ∈ T.spectrum` and `z ∉ T.pointSpectrum`. -/
theorem _root_.IsSelfAdjoint.mem_continuousSpectrum_iff {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) {z : ℂ} :
    z ∈ T.continuousSpectrum ↔ z ∈ T.spectrum ∧ z ∉ T.pointSpectrum := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hz_spec, hz_npt⟩ ↦ ⟨hz_spec, hz_npt, ?_⟩⟩
  have him : z.im = 0 := hT.spectrum_subset_im_eq_zero hz_spec
  have hz_eq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl him.symm
  rw [← hz_eq] at hz_npt ⊢
  exact hT.dense_range_smulSub_of_notMem_pointSpectrum hz_npt

/-- For a self-adjoint operator `T`, the real continuous spectrum is the complement of the real
point spectrum inside the real spectrum. -/
theorem _root_.IsSelfAdjoint.realContinuousSpectrum_eq {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) :
    T.realContinuousSpectrum = {r : ℝ | (r : ℂ) ∈ T.spectrum} \ T.realPointSpectrum := by
  ext r
  simp only [mem_realContinuousSpectrum_iff, hT.mem_continuousSpectrum_iff, Set.mem_sdiff,
    mem_ofPred_eq, mem_realPointSpectrum_iff]

/-- If a self-adjoint operator `T` has lower bound `c`, then every real spectral point `r`
satisfies `c ≤ r`. -/
theorem _root_.IsSelfAdjoint.hasLowerBound_imp_bddBelow_realSpectrum {T : H →ₗ.[ℂ] H} {c : ℝ}
    (hT : IsSelfAdjoint T) (hbound : T.HasLowerBound c) :
    ∀ r : ℝ, (r : ℂ) ∈ T.spectrum → c ≤ r := by
  intro r hr
  by_contra! hlt
  have hcoerc : ∀ x : T.domain, (c - r) * ‖(x : H)‖ ≤ ‖(r : ℂ) • (x : H) - T x‖ := fun x ↦ by
    have h1 : (c - r) * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), T x - (r : ℂ) • (x : H)⟫_ℂ := by
      have hre : RCLike.re ((r : ℂ) * ⟪(x : H), (x : H)⟫_ℂ) =
          r * RCLike.re ⟪(x : H), (x : H)⟫_ℂ := by
        simpa only [RCLike.re_to_complex] using Complex.re_ofReal_mul r ⟪(x : H), (x : H)⟫_ℂ
      rw [inner_sub_right, inner_smul_right, _root_.map_sub, hre,
        ← InnerProductSpace.norm_sq_eq_re_inner]
      linarith [hbound x]
    have h2 : RCLike.re ⟪(x : H), T x - (r : ℂ) • (x : H)⟫_ℂ ≤
        ‖(x : H)‖ * ‖T x - (r : ℂ) • (x : H)‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [norm_sub_rev]
    by_cases hx : ‖(x : H)‖ = 0
    · rw [hx, mul_zero]; exact norm_nonneg _
    · have hxpos : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      exact le_of_mul_le_mul_right (by nlinarith [h1.trans h2]) hxpos
  exact (T.mem_spectrum_iff (r : ℂ)).mp hr (hT.mem_resolventSet_of_norm_le (sub_pos.mpr hlt) hcoerc)

/-- The real continuous spectrum of a lower-semibounded self-adjoint operator is bounded below. -/
theorem _root_.IsSelfAdjoint.bddBelow_realContinuousSpectrum_of_hasLowerBound {T : H →ₗ.[ℂ] H}
    {c : ℝ} (hT : IsSelfAdjoint T) (hbound : T.HasLowerBound c) :
    BddBelow T.realContinuousSpectrum :=
  ⟨c, fun r hr ↦ hT.hasLowerBound_imp_bddBelow_realSpectrum hbound r hr.1⟩

/-- The real Weyl spectrum of a lower-semibounded self-adjoint operator is bounded below. -/
theorem _root_.IsSelfAdjoint.bddBelow_realWeylSpectrum_of_hasLowerBound {T : H →ₗ.[ℂ] H}
    {c : ℝ} (hT : IsSelfAdjoint T) (hbound : T.HasLowerBound c) :
    BddBelow T.realWeylSpectrum :=
  ⟨c, fun r hr ↦ hT.hasLowerBound_imp_bddBelow_realSpectrum hbound r
    (T.weylSpectrum_subset_spectrum hr)⟩

/-- On a separable Hilbert space, if a nonempty open interval `(a, b)` is contained in the real
Weyl spectrum of a self-adjoint operator `T`, then `(a, b) ∩ T.realContinuousSpectrum` is
uncountable. -/
theorem _root_.IsSelfAdjoint.uncountable_Ioo_inter_realContinuousSpectrum [SeparableSpace H]
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ T.realWeylSpectrum) :
    ¬ (Ioo a b ∩ T.realContinuousSpectrum).Countable := by
  intro hcount
  have hcover : Ioo a b ⊆ (Ioo a b ∩ T.realContinuousSpectrum) ∪ T.realPointSpectrum := by
    intro r hr
    by_cases hp : r ∈ T.realPointSpectrum
    · exact Or.inr hp
    · refine Or.inl ⟨hr, ?_⟩
      rw [hT.realContinuousSpectrum_eq]
      exact ⟨T.weylSpectrum_subset_spectrum (hsub hr), hp⟩
  have hIoo_count : (Ioo a b).Countable :=
    (hcount.union hT.isFormalAdjoint.countable_realPointSpectrum).mono hcover
  exact not_le_of_gt hab (Cardinal.Real.Ioo_countable_iff.mp hIoo_count)

/-- On a separable Hilbert space, if `a < b` and `(a, b) ⊆ T.realWeylSpectrum` for a self-adjoint
operator `T`, then `(a, b) ∩ T.realContinuousSpectrum` is nonempty. -/
theorem _root_.IsSelfAdjoint.nonempty_Ioo_inter_realContinuousSpectrum [SeparableSpace H]
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ T.realWeylSpectrum) :
    (Ioo a b ∩ T.realContinuousSpectrum).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  exact hT.uncountable_Ioo_inter_realContinuousSpectrum hab hsub
    (hemp ▸ countable_empty)

/-- On a separable Hilbert space, if `a < b`, `(a, b) ⊆ T.realWeylSpectrum`, and
`T.realContinuousSpectrum` is bounded below, then `sInf T.realContinuousSpectrum ≤ a`. -/
theorem _root_.IsSelfAdjoint.sInf_realContinuousSpectrum_le_of_Ioo_subset_realWeylSpectrum
    [SeparableSpace H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ T.realWeylSpectrum) (hbdd : BddBelow T.realContinuousSpectrum) :
    sInf T.realContinuousSpectrum ≤ a := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let b' := min b (a + ε)
  have hab' : a < b' := lt_min hab (lt_add_of_pos_right a hε)
  have hsub' : Ioo a b' ⊆ T.realWeylSpectrum :=
    (Ioo_subset_Ioo_right (min_le_left b (a + ε))).trans hsub
  obtain ⟨x, hxIoo, hxc⟩ := hT.nonempty_Ioo_inter_realContinuousSpectrum hab' hsub'
  exact (csInf_le hbdd hxc).trans_lt (hxIoo.2.trans_le (min_le_right b (a + ε)))

/-- On a separable Hilbert space, if `a < b`, `(a, b) ⊆ T.realWeylSpectrum`, and `T` has lower
bound `c`, then `sInf T.realContinuousSpectrum ≤ a`. -/
theorem _root_.IsSelfAdjoint.sInf_realContinuousSpectrum_le_of_Ioo_subset_of_hasLowerBound
    [SeparableSpace H] {T : H →ₗ.[ℂ] H} {a b c : ℝ} (hT : IsSelfAdjoint T) (hab : a < b)
    (hsub : Ioo a b ⊆ T.realWeylSpectrum) (hbound : T.HasLowerBound c) :
    sInf T.realContinuousSpectrum ≤ a :=
  hT.sInf_realContinuousSpectrum_le_of_Ioo_subset_realWeylSpectrum hab hsub
    (hT.bddBelow_realContinuousSpectrum_of_hasLowerBound hbound)

/-- If a self-adjoint operator `T` has lower bound `c` and satisfies `a < b` with
`(a, b) ⊆ T.realWeylSpectrum`, then `sInf T.realWeylSpectrum ≤ a`. -/
theorem _root_.IsSelfAdjoint.sInf_realWeylSpectrum_le_of_Ioo_subset_realWeylSpectrum
    {T : H →ₗ.[ℂ] H} {a b c : ℝ} (hT : IsSelfAdjoint T) (hab : a < b)
    (hsub : Ioo a b ⊆ T.realWeylSpectrum) (hbound : T.HasLowerBound c) :
    sInf T.realWeylSpectrum ≤ a :=
  T.sInf_realWeylSpectrum_le_of_Ioo_subset hab hsub
    (hT.bddBelow_realWeylSpectrum_of_hasLowerBound hbound)

/-- On a separable Hilbert space, if a lower-semibounded self-adjoint operator `T` contains an open
interval `(a, b)` with `a < 0` and `a < b` inside its real Weyl spectrum, then
`sInf T.realContinuousSpectrum < 0`. -/
theorem _root_.IsSelfAdjoint.sInf_realContinuousSpectrum_lt_zero [SeparableSpace H]
    {T : H →ₗ.[ℂ] H} {a b c : ℝ} (hT : IsSelfAdjoint T) (ha : a < 0) (hab : a < b)
    (hsub : Ioo a b ⊆ T.realWeylSpectrum) (hbound : T.HasLowerBound c) :
    sInf T.realContinuousSpectrum < 0 :=
  (hT.sInf_realContinuousSpectrum_le_of_Ioo_subset_of_hasLowerBound hab hsub hbound).trans_lt ha

end SelfAdjoint

/-! ### Concrete diagonal operator witness on `ℓ²(ℕ, ℂ)` -/

section DiagonalWitness

private theorem norm_inv_nat_add_one_le_one (n : ℕ) :
    ‖(1 / ((n : ℂ) + 1) : ℂ)‖ ≤ 1 := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [one_div, hcast, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact inv_le_one_of_one_le₀ hn

/-- Pointwise multiplication by `(n + 1)⁻¹` preserves `ℓ²(ℕ, ℂ)` summability. -/
theorem memℓp_invSuccMul (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ (1 / ((n : ℂ) + 1) : ℂ) * x n) 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hpos]
  refine ((lp.memℓp x).summable hpos).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
    Real.rpow_le_rpow (norm_nonneg _) ?_ hpos.le
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_inv_nat_add_one_le_one n)

/-- Bounded diagonal operator `x ↦ (n ↦ (n + 1)⁻¹ * x n)` on `ℓ²(ℕ, ℂ)`. -/
def invSuccDiagCLM : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ (1 / ((n : ℂ) + 1) : ℂ) * x n, memℓp_invSuccMul x⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ mul_add _ (x n) (y n))
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ mul_left_comm _ c (x n)) }
    1 fun x ↦ by
      rw [one_mul]; refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun n ↦ ?_
      change ‖(1 / ((n : ℂ) + 1) : ℂ) * x n‖ ≤ ‖x n‖
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_inv_nat_add_one_le_one n)

@[simp, grind =] theorem invSuccDiagCLM_apply_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    invSuccDiagCLM x n = (1 / ((n : ℂ) + 1) : ℂ) * x n := rfl

/-- Everywhere-defined partial linear map on `ℓ²(ℕ, ℂ)` acting diagonally by
`n ↦ (1 / (n + 1) : ℂ) * x n`. -/
def invSuccDiagPMap : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (invSuccDiagCLM : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).toPMap ⊤

theorem invSuccDiagPMap_def :
    invSuccDiagPMap =
      (invSuccDiagCLM : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).toPMap ⊤ := rfl

@[simp, grind =] theorem invSuccDiagPMap_domain : invSuccDiagPMap.domain = ⊤ := rfl

@[simp, grind =] theorem invSuccDiagPMap_apply (x : invSuccDiagPMap.domain) :
    invSuccDiagPMap x = invSuccDiagCLM (x : lp (fun _ : ℕ ↦ ℂ) 2) := rfl

/-- `invSuccDiagCLM` is a bounded self-adjoint operator on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_invSuccDiagCLM : IsSelfAdjoint invSuccDiagCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']; ext1 x
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [invSuccDiagCLM_apply_apply, invSuccDiagCLM_apply_apply, one_div, hcast, ← Complex.ofReal_inv]
  have hl : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * y n = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • y n := rfl
  have hr : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x n = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • x n := rfl
  rw [hl, hr, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- `invSuccDiagPMap` is a self-adjoint partial linear map on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_invSuccDiagPMap : IsSelfAdjoint invSuccDiagPMap :=
  isSelfAdjoint_toPMap_top isSelfAdjoint_invSuccDiagCLM

private theorem orthonormal_single_l2Nat :
    Orthonormal ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) := by
  rw [orthonormal_iff_ite]; intro i j; rw [lp.inner_single_left, lp.single_apply]
  split_ifs with h
  · subst h; simp [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]; simp

/-- `0` lies in the Weyl spectrum of `invSuccDiagPMap`. -/
theorem zero_mem_weylSpectrum_invSuccDiagPMap : (0 : ℂ) ∈ invSuccDiagPMap.weylSpectrum := by
  let u : ℕ → invSuccDiagPMap.domain := fun n ↦ ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, trivial⟩
  refine ⟨u, orthonormal_single_l2Nat, ?_⟩
  have hnorm : ∀ n : ℕ,
      ‖invSuccDiagPMap (u n) - (0 : ℂ) • (u n : lp (fun _ : ℕ ↦ ℂ) 2)‖ = ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ by
      have heq : invSuccDiagCLM (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) =
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 / ((n : ℂ) + 1)) :=
        lp.ext (funext fun k ↦ by
          rw [invSuccDiagCLM_apply_apply, lp.single_apply, lp.single_apply]
          rcases eq_or_ne k n with rfl | hk
          · simp [Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, mul_zero])
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [zero_smul, sub_zero, invSuccDiagPMap_apply, heq,
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), one_div, hcast, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_pos]
  simp_rw [hnorm]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- `0` is not in the point spectrum of `invSuccDiagPMap`. -/
theorem zero_notMem_pointSpectrum_invSuccDiagPMap :
    (0 : ℂ) ∉ invSuccDiagPMap.pointSpectrum := by
  rintro ⟨x, hx0, hTx⟩; rw [zero_smul, invSuccDiagPMap_apply] at hTx
  refine hx0 (lp.ext (funext fun n ↦ ?_))
  have hn := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v n) hTx
  rw [invSuccDiagCLM_apply_apply, lp.coeFn_zero, Pi.zero_apply, one_div, mul_eq_zero] at hn
  exact hn.resolve_left (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))

/-- `0` lies in the continuous spectrum of `invSuccDiagPMap`. -/
theorem zero_mem_continuousSpectrum_invSuccDiagPMap :
    (0 : ℂ) ∈ invSuccDiagPMap.continuousSpectrum :=
  isSelfAdjoint_invSuccDiagPMap.mem_continuousSpectrum_iff.mpr
    ⟨invSuccDiagPMap.weylSpectrum_subset_spectrum zero_mem_weylSpectrum_invSuccDiagPMap,
      zero_notMem_pointSpectrum_invSuccDiagPMap⟩

/-- `1` lies in the point spectrum of `invSuccDiagPMap` (eigenvalue at index `n = 0`). -/
theorem one_mem_pointSpectrum_invSuccDiagPMap : (1 : ℂ) ∈ invSuccDiagPMap.pointSpectrum := by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h; simp [e₀] at h0
  refine ⟨⟨e₀, trivial⟩, he₀, ?_⟩
  rw [one_smul, invSuccDiagPMap_apply]; refine lp.ext (funext fun n ↦ ?_)
  rw [invSuccDiagCLM_apply_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [e₀]
  · simp only [e₀, lp.single_apply, Pi.single_eq_of_ne hn, mul_zero]

/-- `1` does not belong to the continuous spectrum of `invSuccDiagPMap`. -/
theorem one_notMem_continuousSpectrum_invSuccDiagPMap :
    (1 : ℂ) ∉ invSuccDiagPMap.continuousSpectrum := fun h ↦
  h.2.1 one_mem_pointSpectrum_invSuccDiagPMap

/-- `1` does not belong to the Weyl spectrum of `invSuccDiagPMap` (isolated simple eigenvalue). -/
theorem one_notMem_weylSpectrum_invSuccDiagPMap : (1 : ℂ) ∉ invSuccDiagPMap.weylSpectrum := by
  rintro ⟨u, hu_ortho, hu_lim⟩
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1
  have hsum : Summable (fun n : ℕ ↦ ‖(u n : lp (fun _ : ℕ ↦ ℂ) 2) 0‖ ^ 2) :=
    (hu_ortho.inner_products_summable e₀).congr fun n ↦ by
      rw [lp.inner_single_right]; simp
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hlow : ∀ n : ℕ, (1 - ‖(u n : lp (fun _ : ℕ ↦ ℂ) 2) 0‖ ^ 2) / 4 ≤
      ‖invSuccDiagPMap (u n) - (1 : ℂ) • (u n : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 := fun n ↦ by
    set v : lp (fun _ : ℕ ↦ ℂ) 2 := (u n : lp (fun _ : ℕ ↦ ℂ) 2)
    set w : lp (fun _ : ℕ ↦ ℂ) 2 := invSuccDiagPMap (u n) - (1 : ℂ) • v
    have hv_hasSum : HasSum (fun i : ℕ ↦ ‖v i‖ ^ 2) 1 := by
      have h := lp.hasSum_norm hpos v
      rw [ENNReal.toReal_ofNat, hu_ortho.norm_eq_one n] at h
      simpa only [Real.rpow_two, one_pow] using h
    have hw_hasSum : HasSum (fun i : ℕ ↦ ‖w i‖ ^ 2) (‖w‖ ^ 2) := by
      have h := lp.hasSum_norm hpos w; rw [ENNReal.toReal_ofNat] at h
      simpa only [Real.rpow_two] using h
    have htail_v : HasSum (fun k : ℕ ↦ ‖v (k + 1)‖ ^ 2) (1 - ‖v 0‖ ^ 2) := by
      simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hv_hasSum
    have htail_w : HasSum (fun k : ℕ ↦ ‖w (k + 1)‖ ^ 2) (‖w‖ ^ 2 - ‖w 0‖ ^ 2) := by
      simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hw_hasSum
    have hterm : ∀ k : ℕ, ‖v (k + 1)‖ ^ 2 / 4 ≤ ‖w (k + 1)‖ ^ 2 := fun k ↦ by
      have hwk : w (k + 1) = ((1 / (((k + 1 : ℕ) : ℂ) + 1) : ℂ) - 1) * v (k + 1) := by
        change invSuccDiagCLM v (k + 1) - 1 * v (k + 1) = _
        rw [invSuccDiagCLM_apply_apply, sub_mul, one_mul]
      have hcast : ((1 / (((k + 1 : ℕ) : ℂ) + 1) : ℂ) - 1) =
          ((((k : ℝ) + 2)⁻¹ - 1 : ℝ) : ℂ) := by push_cast; rw [one_div]; ring_nf
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := one_div (2 : ℝ) ▸ inv_anti₀ (by norm_num) hk2
      have hge : (1 / 2 : ℝ) ≤ ‖((1 / (((k + 1 : ℕ) : ℂ) + 1) : ℂ) - 1)‖ := by
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
      rw [hwk, norm_mul, mul_pow]
      have hsq : (1 / 4 : ℝ) ≤ ‖((1 / (((k + 1 : ℕ) : ℂ) + 1) : ℂ) - 1)‖ ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖v (k + 1)‖]
    have hle_tail : (1 - ‖v 0‖ ^ 2) / 4 ≤ ‖w‖ ^ 2 - ‖w 0‖ ^ 2 := by
      simpa only [div_eq_mul_inv] using hasSum_le hterm (htail_v.mul_right (4 : ℝ)⁻¹) htail_w
    linarith [sq_nonneg ‖w 0‖]
  have hlhs_lim : Tendsto (fun n : ℕ ↦ (1 - ‖(u n : lp (fun _ : ℕ ↦ ℂ) 2) 0‖ ^ 2) / 4)
      atTop (nhds (1 / 4)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hsum.tendsto_atTop_zero).div_const 4
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      ‖invSuccDiagPMap (u n) - (1 : ℂ) • (u n : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2) atTop (nhds 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hu_lim.pow 2
  have h1 := hlhs_lim.eventually (lt_mem_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4))
  have h2 := hrhs_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨n, hn_gt, hn_lt⟩ := (h1.and h2).exists
  linarith [hlow n]

/-- `2` does not belong to the spectrum of `invSuccDiagPMap`. -/
theorem two_notMem_spectrum_invSuccDiagPMap : (2 : ℂ) ∉ invSuccDiagPMap.spectrum := by
  rw [mem_spectrum_iff, not_not]
  refine isSelfAdjoint_invSuccDiagPMap.mem_resolventSet_of_norm_le zero_lt_one fun x ↦ ?_
  rw [one_mul, invSuccDiagPMap_apply]
  set v : lp (fun _ : ℕ ↦ ℂ) 2 := (x : lp (fun _ : ℕ ↦ ℂ) 2)
  refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun i ↦ ?_
  have hval : ((2 : ℂ) • v - invSuccDiagCLM v) i =
      ((2 : ℂ) - (1 / ((i : ℂ) + 1) : ℂ)) * v i := by
    change 2 * v i - (1 / ((i : ℂ) + 1) : ℂ) * v i = _; rw [sub_mul]
  have hge1 : (1 : ℝ) ≤ ‖(2 : ℂ) - (1 / ((i : ℂ) + 1) : ℂ)‖ := by
    have htri := norm_sub_norm_le (2 : ℂ) (1 / ((i : ℂ) + 1) : ℂ)
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith [norm_inv_nat_add_one_le_one i]
  rw [hval, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) hge1

end DiagonalWitness

end LinearPMap

end
