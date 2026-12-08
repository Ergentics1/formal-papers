module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanMeanCurvature

import PaperLib.Geometry.Euclidean.HypersurfaceRigidity.NonlocalDivergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Nonlocal $s$-Perimeter and Fractional Mean Curvature

Euclidean theory of the nonlocal $s$-perimeter functional, principal-value fractional mean
curvature ($\omega_{n-2}$-normalized for `2 ≤ n` and unnormalized for `1 ≤ n`), boundary divergence
representation on $C^2$ bounded open sets for $s \in (0, 1/2)$, existence and positivity of
constant nonlocal mean curvature on balls for $s \in (0, 1/2)$, $C^{1,\gamma}$ bounded open sets,
one-dimensional nonlocal Alexandrov rigidity without connectedness, and strict non-constancy on two
disjoint balls.

## Main declarations

* `nonlocalPerimeter`, `signedIndicator`, `unitSphereArea`, `nonlocalMeanCurvatureUnnormTrunc`,
  `nonlocalMeanCurvatureTrunc`, `HasNonlocalMeanCurvatureUnnorm`, `HasNonlocalMeanCurvature`,
  `nonlocalMeanCurvature`, `exists_hasNonlocalMeanCurvatureUnnorm_ball`,
  `exists_hasNonlocalMeanCurvature_ball`.
* `nonlocalMeanCurvatureBoundary`, `nonlocalDivField`, `div_nonlocalDivField`,
  `integrableOn_nonlocalMeanCurvatureBoundary`,
  `hasNonlocalMeanCurvature_nonlocalMeanCurvatureBoundary`,
  `nonlocalMeanCurvature_eq_nonlocalMeanCurvatureBoundary`,
  `hasNonlocalMeanCurvature_halfSpace_zero`, `not_exists_hasNonlocalMeanCurvature_empty`.
* `nonlocalMeanCurvatureUnnorm_two_disjoint_balls_lt`,
  `nonlocalMeanCurvature_two_disjoint_balls_lt`,
  `not_constant_nonlocalMeanCurvatureUnnorm_two_disjoint_balls`,
  `not_constant_nonlocalMeanCurvature_two_disjoint_balls`, `IsC1HolderBoundedOpen`,
  `nonlocal_alexandrov_unnorm_dim_one`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise

namespace HypersurfaceRigidity

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Measure-preserving Euclidean isometries and dilations -/

private theorem measurePreserving_isometryEquiv {n : ℕ} (e : Euc n ≃ᵢ Euc n) :
    MeasurePreserving e volume volume := by
  have hcomp : ((· + e 0) ∘ e.toRealLinearIsometryEquiv) = e := funext fun x ↦ by
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [← hcomp]; exact (measurePreserving_add_right volume (e 0)).comp
    e.toRealLinearIsometryEquiv.measurePreserving

private theorem measurePreserving_smul_volume {n : ℕ} {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (r • · : Euc n → Euc n) (ENNReal.ofReal (r ^ n) • volume) volume := by
  refine ⟨measurable_const_smul r, ?_⟩
  rw [Measure.map_smul _ (measurable_const_smul r).aemeasurable,
    Measure.map_addHaar_smul volume hr.ne', smul_smul, finrank_euclideanSpace_fin, abs_inv,
    abs_of_pos (pow_pos hr n), ← ENNReal.ofReal_mul (pow_nonneg hr.le n),
    mul_inv_cancel₀ (pow_pos hr n).ne', ENNReal.ofReal_one, one_smul]

/-! ### Nonlocal $s$-perimeter -/

/-- The nonlocal $s$-perimeter functional on `EuclideanSpace ℝ (Fin n)`, defined as the double
Lebesgue integral of $|x - y|^{-(n + 2s)}$ over $\Omega \times \Omega^c$. -/
noncomputable def nonlocalPerimeter (n : ℕ) (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ∫⁻ y in Ωᶜ, ((ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + 2 * s))⁻¹

/-- Unfolding identity for `nonlocalPerimeter`. -/
theorem nonlocalPerimeter_def (n : ℕ) (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    nonlocalPerimeter n s Ω =
      ∫⁻ x in Ω, ∫⁻ y in Ωᶜ, ((ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + 2 * s))⁻¹ := by rfl

/-- The nonlocal $s$-perimeter of `∅` vanishes. -/
@[simp] theorem nonlocalPerimeter_empty (n : ℕ) (s : ℝ) : nonlocalPerimeter n s ∅ = 0 := by
  simp [nonlocalPerimeter]

/-- The nonlocal $s$-perimeter of `Set.univ` vanishes. -/
@[simp] theorem nonlocalPerimeter_univ (n : ℕ) (s : ℝ) : nonlocalPerimeter n s Set.univ = 0 := by
  simp [nonlocalPerimeter]

/-- Complement symmetry of the nonlocal $s$-perimeter. -/
theorem nonlocalPerimeter_compl (n : ℕ) (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    nonlocalPerimeter n s Ωᶜ = nonlocalPerimeter n s Ω := by
  unfold nonlocalPerimeter; rw [compl_compl, lintegral_lintegral_swap (((ENNReal.measurable_ofReal
    |>.comp ((continuous_fst.sub continuous_snd).norm.measurable)).pow_const _).inv.aemeasurable)]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by rw [norm_sub_rev]

/-- Euclidean isometry invariance of the nonlocal $s$-perimeter. -/
theorem nonlocalPerimeter_isometry {n : ℕ} (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    nonlocalPerimeter n s (e '' Ω) = nonlocalPerimeter n s Ω := by
  unfold nonlocalPerimeter; have he := measurePreserving_isometryEquiv e
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← Set.image_compl_eq e.bijective, ← he.setLIntegral_comp_emb hemb]
  refine lintegral_congr fun x ↦ ?_; rw [← he.setLIntegral_comp_emb hemb]
  exact lintegral_congr fun y ↦ by
    rw [show ‖e x - e y‖ = ‖x - y‖ by simpa [dist_eq_norm] using e.dist_eq x y]

/-- Dilation scaling law $P_s(r \Omega) = r^{n - 2s} P_s(\Omega)$ for $r > 0$. -/
theorem nonlocalPerimeter_smul {n : ℕ} (s : ℝ) {r : ℝ} (hr : 0 < r)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : nonlocalPerimeter n s (r • Ω) =
      (ENNReal.ofReal r) ^ ((n : ℝ) - 2 * s) * nonlocalPerimeter n s Ω := by
  unfold nonlocalPerimeter; have hmp := measurePreserving_smul_volume (n := n) hr
  have hemb : MeasurableEmbedding (r • · : Euc n → Euc n) :=
    (Homeomorph.smul (isUnit_iff_ne_zero.2 hr.ne').unit).measurableEmbedding
  have hcompl : (r • Ω)ᶜ = r • Ωᶜ := by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  rw [hcompl, show r • Ω = (r • ·) '' Ω from rfl, show r • Ωᶜ = (r • ·) '' Ωᶜ from rfl,
    ← hmp.setLIntegral_comp_emb hemb]
  simp only [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hr_pos : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.2 hr
  have hpow0 : (ENNReal.ofReal r) ^ ((n : ℝ) + 2 * s) ≠ 0 :=
    (ENNReal.rpow_pos hr_pos ENNReal.ofReal_ne_top).ne'
  have hpowT : (ENNReal.ofReal r) ^ ((n : ℝ) + 2 * s) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg' hr_pos ENNReal.ofReal_ne_top
  have hinner : ∀ x : Euc n,
      ∫⁻ y in (r • ·) '' Ωᶜ, ((ENNReal.ofReal ‖r • x - y‖) ^ ((n : ℝ) + 2 * s))⁻¹ =
        ENNReal.ofReal (r ^ n) * ((ENNReal.ofReal r) ^ ((n : ℝ) + 2 * s))⁻¹ *
          ∫⁻ y in Ωᶜ, ((ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + 2 * s))⁻¹ := fun x ↦ by
    rw [← hmp.setLIntegral_comp_emb hemb]
    simp only [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, mul_assoc]; congr 1
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hpow0)]; exact lintegral_congr fun y ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ENNReal.ofReal_mul hr.le,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.mul_inv (Or.inl hpow0) (Or.inl hpowT)]
  simp_rw [hinner]; rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 hpow0)), ← mul_assoc]; congr 1
  rw [ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg,
    ← ENNReal.rpow_add _ _ hr_pos.ne' ENNReal.ofReal_ne_top,
    ← ENNReal.rpow_add _ _ hr_pos.ne' ENNReal.ofReal_ne_top]; congr 1; ring

/-- Every Euclidean ball of positive radius in dimension `1 ≤ n` has positive $s$-perimeter. -/
theorem nonlocalPerimeter_ball_pos {n : ℕ} (hn : 1 ≤ n) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < nonlocalPerimeter n s (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
  unfold nonlocalPerimeter; have hcompl_pos : 0 < volume (Metric.ball (0 : Euc n) r)ᶜ := by
    let p : Euc n := EuclideanSpace.single ⟨0, by omega⟩ (2 * r)
    refine (isOpen_ball.measure_pos volume ⟨p, Metric.mem_ball_self (by positivity)⟩).trans_le
      (measure_mono fun y hy ↦ ?_)
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    have hp_norm : ‖p‖ = 2 * r := by simp [p, PiLp.norm_single, abs_of_pos hr]
    have hdist : ‖y - p‖ < r := by simpa [dist_eq_norm] using hy
    linarith [norm_le_insert' p y, norm_sub_rev p y]
  refine pos_iff_ne_zero.2 fun h0 ↦
    (isOpen_ball.measure_pos volume ⟨(0 : Euc n), Metric.mem_ball_self hr⟩).ne' ?_
  have hae := (lintegral_eq_zero_iff' (Measurable.lintegral_prod_right'
    (ν := volume.restrict (Metric.ball 0 r)ᶜ) (((ENNReal.measurable_ofReal.comp
      ((continuous_fst.sub continuous_snd).norm.measurable)).pow_const _).inv)).aemeasurable).1 h0
  have hfalse : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc n) r), False := by
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with x hx hxb
    have hae_y := (lintegral_eq_zero_iff' (((ENNReal.measurable_ofReal.comp
      ((continuous_const.sub continuous_id).norm.measurable)).pow_const _).inv.aemeasurable)).1 hx
    refine hcompl_pos.ne' ?_
    have : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc n) r)ᶜ, False := by
      filter_upwards [hae_y, ae_restrict_mem measurableSet_ball.compl] with y hy hyc
      have hpos : 0 < ENNReal.ofReal ‖x - y‖ :=
        ENNReal.ofReal_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hyc (h ▸ hxb)))
      exact (ENNReal.rpow_ne_top_of_nonneg' hpos ENNReal.ofReal_ne_top) (ENNReal.inv_eq_zero.1 hy)
    simpa using this
  simpa using hfalse

/-! ### Signed characteristic function and unit sphere area -/

/-- The signed characteristic function $\widetilde{\chi}_\Omega = \chi_{\Omega^c} - \chi_\Omega$. -/
noncomputable def signedIndicator {E : Type*} (Ω : Set E) (x : E) : ℝ :=
  Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) x - Ω.indicator (fun _ ↦ (1 : ℝ)) x

/-- Unfolding identity for `signedIndicator`. -/
theorem signedIndicator_def {E : Type*} (Ω : Set E) (x : E) :
    signedIndicator Ω x = Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) x - Ω.indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

section SignedIndicator
variable {E : Type*}

/-- Value of `signedIndicator Ω` inside `Ω`. -/
@[simp] theorem signedIndicator_of_mem {Ω : Set E} {x : E} (hx : x ∈ Ω) :
    signedIndicator Ω x = -1 := by simp [signedIndicator, hx, show x ∉ Ωᶜ from not_not.2 hx]

/-- Value of `signedIndicator Ω` outside `Ω`. -/
@[simp] theorem signedIndicator_of_notMem {Ω : Set E} {x : E} (hx : x ∉ Ω) :
    signedIndicator Ω x = 1 := by simp [signedIndicator, hx, show x ∈ Ωᶜ from hx]

/-- The signed indicator of `∅` is identically `1`. -/
theorem signedIndicator_empty (x : E) : signedIndicator (∅ : Set E) x = 1 := by
  simp [signedIndicator]

/-- The signed indicator of `Set.univ` is identically `-1`. -/
theorem signedIndicator_univ (x : E) : signedIndicator (Set.univ : Set E) x = -1 := by
  simp [signedIndicator]

/-- Complement negation identity for `signedIndicator`. -/
@[simp] theorem signedIndicator_compl (Ω : Set E) (x : E) :
    signedIndicator Ωᶜ x = -signedIndicator Ω x := by by_cases hx : x ∈ Ω <;> simp [hx]

/-- Unit modulus of `signedIndicator`. -/
@[simp] theorem abs_signedIndicator (Ω : Set E) (x : E) : |signedIndicator Ω x| = 1 := by
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- Additivity of `signedIndicator` on a disjoint union. -/
theorem signedIndicator_union_of_disjoint {Ω₁ Ω₂ : Set E} (h : Disjoint Ω₁ Ω₂) (x : E) :
    signedIndicator (Ω₁ ∪ Ω₂) x = signedIndicator Ω₁ x + signedIndicator Ω₂ x - 1 := by
  by_cases h1 : x ∈ Ω₁
  · simp [h1, Set.disjoint_left.1 h h1]
  · by_cases h2 : x ∈ Ω₂ <;> simp [h1, h2]

/-- Difference form of `signedIndicator` on a disjoint union. -/
theorem signedIndicator_union_eq_sub_two_indicator {Ω₁ Ω₂ : Set E} (h : Disjoint Ω₁ Ω₂) (x : E) :
    signedIndicator (Ω₁ ∪ Ω₂) x = signedIndicator Ω₁ x - 2 * Ω₂.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases h1 : x ∈ Ω₁
  · simp [h1, Set.disjoint_left.1 h h1]
  · by_cases h2 : x ∈ Ω₂
    · simp [h1, h2]; ring
    · simp [h1, h2]

/-- Measurability of `signedIndicator Ω` for any measurable set `Ω`. -/
theorem measurable_signedIndicator [MeasurableSpace E] {Ω : Set E} (hΩ : MeasurableSet Ω) :
    Measurable (signedIndicator Ω) :=
  (measurable_const.indicator hΩ.compl).sub (measurable_const.indicator hΩ)

end SignedIndicator

/-- The area $\omega_k$ of the unit sphere $S^k \subset \mathbb{R}^{k+1}$ via `Measure.toSphere`. -/
noncomputable def unitSphereArea (k : ℕ) : ℝ :=
  (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))).real Set.univ

/-- Unfolding identity for `unitSphereArea`. -/
theorem unitSphereArea_def (k : ℕ) : unitSphereArea k =
    (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))).real Set.univ := by rfl

/-- The unit sphere area $\omega_k$ is strictly positive for every `k : ℕ`. -/
theorem unitSphereArea_pos (k : ℕ) : 0 < unitSphereArea k := by
  rw [unitSphereArea, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, Measure.real]
  exact mul_pos (Nat.cast_pos.2 (Nat.succ_pos k)) (ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
    measure_ball_lt_top.ne)

/-! ### Principal-value nonlocal mean curvature and boundary representation -/

/-- Unnormalized truncated principal-value nonlocal mean curvature integral outside `ball p ε`. -/
noncomputable def nonlocalMeanCurvatureUnnormTrunc (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℝ :=
  ∫ x in (Metric.ball p ε)ᶜ, signedIndicator Ω x / ‖x - p‖ ^ ((n : ℝ) + 2 * s)

/-- Unfolding identity for `nonlocalMeanCurvatureUnnormTrunc`. -/
theorem nonlocalMeanCurvatureUnnormTrunc_def (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    nonlocalMeanCurvatureUnnormTrunc n s Ω p ε =
      ∫ x in (Metric.ball p ε)ᶜ, signedIndicator Ω x / ‖x - p‖ ^ ((n : ℝ) + 2 * s) := by rfl

/-- Normalized truncated principal-value nonlocal mean curvature, scaled by $\omega_{n-2}^{-1}$. -/
noncomputable def nonlocalMeanCurvatureTrunc (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℝ :=
  (unitSphereArea (n - 2))⁻¹ * nonlocalMeanCurvatureUnnormTrunc n s Ω p ε

/-- Unfolding identity for `nonlocalMeanCurvatureTrunc`. -/
theorem nonlocalMeanCurvatureTrunc_def (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    nonlocalMeanCurvatureTrunc n s Ω p ε =
      (unitSphereArea (n - 2))⁻¹ * nonlocalMeanCurvatureUnnormTrunc n s Ω p ε := by rfl

/-- Predicate that the unnormalized principal-value nonlocal mean curvature of `Ω` at `p` is `H`. -/
def HasNonlocalMeanCurvatureUnnorm (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (H : ℝ) : Prop :=
  Tendsto (nonlocalMeanCurvatureUnnormTrunc n s Ω p) (𝓝[>] 0) (𝓝 H)

/-- Unfolding equivalence for `HasNonlocalMeanCurvatureUnnorm`. -/
@[simp] theorem hasNonlocalMeanCurvatureUnnorm_iff (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (H : ℝ) :
    HasNonlocalMeanCurvatureUnnorm n s Ω p H ↔
      Tendsto (nonlocalMeanCurvatureUnnormTrunc n s Ω p) (𝓝[>] 0) (𝓝 H) := by rfl

/-- Predicate that the normalized principal-value nonlocal mean curvature $H_s^\Omega(p)$ is `H`. -/
def HasNonlocalMeanCurvature (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (H : ℝ) : Prop :=
  Tendsto (nonlocalMeanCurvatureTrunc n s Ω p) (𝓝[>] 0) (𝓝 H)

/-- Unfolding equivalence for `HasNonlocalMeanCurvature`. -/
@[simp] theorem hasNonlocalMeanCurvature_iff (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (H : ℝ) :
    HasNonlocalMeanCurvature n s Ω p H ↔
      Tendsto (nonlocalMeanCurvatureTrunc n s Ω p) (𝓝[>] 0) (𝓝 H) := by rfl

/-- The principal-value nonlocal mean curvature $H_s^\Omega(p)$ as the right-hand limit at `0`. -/
noncomputable def nonlocalMeanCurvature (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  limUnder (𝓝[>] 0) (nonlocalMeanCurvatureTrunc n s Ω p)

/-- Unfolding identity for `nonlocalMeanCurvature`. -/
theorem nonlocalMeanCurvature_def (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) :
    nonlocalMeanCurvature n s Ω p = limUnder (𝓝[>] 0) (nonlocalMeanCurvatureTrunc n s Ω p) := by rfl

/-- When the principal-value limit exists with value `H`, `nonlocalMeanCurvature` equals `H`. -/
theorem HasNonlocalMeanCurvature.eq_nonlocalMeanCurvature {n : ℕ} {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} {H : ℝ}
    (h : HasNonlocalMeanCurvature n s Ω p H) : nonlocalMeanCurvature n s Ω p = H := h.limUnder_eq

/-- Isometry invariance of `nonlocalMeanCurvatureUnnormTrunc`. -/
theorem nonlocalMeanCurvatureUnnormTrunc_isometry {n : ℕ} (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    nonlocalMeanCurvatureUnnormTrunc n s (e '' Ω) (e p) ε =
      nonlocalMeanCurvatureUnnormTrunc n s Ω p ε := by
  unfold nonlocalMeanCurvatureUnnormTrunc; rw [show (Metric.ball (e p) ε)ᶜ = e '' (Metric.ball p ε)ᶜ
    by rw [← e.image_ball, ← Set.image_compl_eq e.bijective],
    (measurePreserving_isometryEquiv e).setIntegral_image_emb e.toHomeomorph.measurableEmbedding]
  refine setIntegral_congr_fun measurableSet_ball.compl fun x _ ↦ ?_
  have hchi : signedIndicator (e '' Ω) (e x) = signedIndicator Ω x := by
    by_cases hx : x ∈ Ω <;> simp [hx, e.injective.mem_set_image]
  rw [hchi, show ‖e x - e p‖ = ‖x - p‖ by simpa [dist_eq_norm] using e.dist_eq x p]

/-- Isometry invariance of `nonlocalMeanCurvatureTrunc`. -/
theorem nonlocalMeanCurvatureTrunc_isometry {n : ℕ} (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    nonlocalMeanCurvatureTrunc n s (e '' Ω) (e p) ε = nonlocalMeanCurvatureTrunc n s Ω p ε := by
  simp only [nonlocalMeanCurvatureTrunc, nonlocalMeanCurvatureUnnormTrunc_isometry]

/-- Isometry invariance of `HasNonlocalMeanCurvatureUnnorm`. -/
theorem hasNonlocalMeanCurvatureUnnorm_isometry {n : ℕ} (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (H : ℝ)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    HasNonlocalMeanCurvatureUnnorm n s (e '' Ω) (e p) H ↔
      HasNonlocalMeanCurvatureUnnorm n s Ω p H := by
  simp only [HasNonlocalMeanCurvatureUnnorm, show nonlocalMeanCurvatureUnnormTrunc n s (e '' Ω)
    (e p) = nonlocalMeanCurvatureUnnormTrunc n s Ω p from funext fun ε ↦
      nonlocalMeanCurvatureUnnormTrunc_isometry s Ω p ε e]

/-- Isometry invariance of `HasNonlocalMeanCurvature`. -/
theorem hasNonlocalMeanCurvature_isometry {n : ℕ} (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (H : ℝ)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    HasNonlocalMeanCurvature n s (e '' Ω) (e p) H ↔ HasNonlocalMeanCurvature n s Ω p H := by
  simp only [HasNonlocalMeanCurvature, show nonlocalMeanCurvatureTrunc n s (e '' Ω) (e p) =
    nonlocalMeanCurvatureTrunc n s Ω p from funext fun ε ↦
      nonlocalMeanCurvatureTrunc_isometry s Ω p ε e]

/-- Scaling law for `nonlocalMeanCurvatureUnnormTrunc` under positive dilations `r > 0`. -/
theorem nonlocalMeanCurvatureUnnormTrunc_smul {n : ℕ} (s : ℝ) {r : ℝ} (hr : 0 < r)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    nonlocalMeanCurvatureUnnormTrunc n s (r • Ω) (r • p) (r * ε) =
      r ^ (-(2 * s)) * nonlocalMeanCurvatureUnnormTrunc n s Ω p ε := by
  unfold nonlocalMeanCurvatureUnnormTrunc; have hmp := measurePreserving_smul_volume (n := n) hr
  have hemb : MeasurableEmbedding (r • · : Euc n → Euc n) :=
    (Homeomorph.smul (isUnit_iff_ne_zero.2 hr.ne').unit).measurableEmbedding
  have hball : (Metric.ball (r • p) (r * ε))ᶜ = (r • ·) '' (Metric.ball p ε)ᶜ := by
    ext y; simp only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, Set.mem_image]
    refine ⟨fun hy ↦ ⟨r⁻¹ • y, fun hx ↦ hy ?_, smul_inv_smul₀ hr.ne' y⟩, ?_⟩
    · rw [show y - r • p = r • (r⁻¹ • y - p) by rw [smul_sub, smul_inv_smul₀ hr.ne'],
        norm_smul, Real.norm_of_nonneg hr.le]; exact mul_lt_mul_of_pos_left hx hr
    · rintro ⟨x, hx, rfl⟩ hrx; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at hrx
      exact hx (lt_of_mul_lt_mul_left hrx hr.le)
  rw [hball, hmp.setIntegral_image_emb hemb, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hr.le n), smul_eq_mul]; have hint : ∀ x : Euc n,
      signedIndicator (r • Ω) (r • x) / ‖r • x - r • p‖ ^ ((n : ℝ) + 2 * s) =
        (r ^ ((n : ℝ) + 2 * s))⁻¹ * (signedIndicator Ω x / ‖x - p‖ ^ ((n : ℝ) + 2 * s)) :=
    fun x ↦ by
      have hchi : signedIndicator (r • Ω) (r • x) = signedIndicator Ω x := by
        by_cases hx : x ∈ Ω <;>
          simp [hx, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', inv_smul_smul₀ hr.ne']
      rw [hchi, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
        Real.mul_rpow hr.le (norm_nonneg _)]; ring
  simp_rw [hint]; rw [integral_const_mul, ← mul_assoc]; congr 1
  rw [← Real.rpow_natCast r n, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]; congr 1; ring

/-- Rotational symmetry of `nonlocalMeanCurvatureUnnormTrunc` on any sphere. -/
theorem nonlocalMeanCurvatureUnnormTrunc_ball_eq_of_mem_sphere {n : ℕ} (s : ℝ)
    {c p q : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hp : p ∈ Metric.sphere c r) (hq : q ∈ Metric.sphere c r) (ε : ℝ) :
    nonlocalMeanCurvatureUnnormTrunc n s (Metric.ball c r) p ε =
      nonlocalMeanCurvatureUnnormTrunc n s (Metric.ball c r) q ε := by
  let e : Euc n ≃ᵢ Euc n := (IsometryEquiv.addRight (-c)).trans
    ((Submodule.reflection (ℝ ∙ ((p - c) - (q - c)))ᗮ).toIsometryEquiv.trans
      (IsometryEquiv.addRight c))
  have hnorm : ‖p - c‖ = ‖q - c‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, Metric.mem_sphere.1 hp, Metric.mem_sphere.1 hq]
  have happ : e p = q := by
    simp only [e, IsometryEquiv.trans_apply, IsometryEquiv.addRight_apply,
      LinearIsometryEquiv.coe_toIsometryEquiv, ← sub_eq_add_neg, Submodule.reflection_sub hnorm,
      sub_add_cancel]
  have hball : e '' Metric.ball c r = Metric.ball c r := by
    rw [IsometryEquiv.image_ball]; congr 1; simp [e]
  have h1 := nonlocalMeanCurvatureUnnormTrunc_isometry s (Metric.ball c r) p ε e
  rw [hball, happ] at h1; exact h1.symm

/-- Rotational symmetry of `nonlocalMeanCurvatureTrunc` on any sphere. -/
theorem nonlocalMeanCurvatureTrunc_ball_eq_of_mem_sphere {n : ℕ} (s : ℝ)
    {c p q : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hp : p ∈ Metric.sphere c r) (hq : q ∈ Metric.sphere c r) (ε : ℝ) :
    nonlocalMeanCurvatureTrunc n s (Metric.ball c r) p ε =
      nonlocalMeanCurvatureTrunc n s (Metric.ball c r) q ε := by
  simp only [nonlocalMeanCurvatureTrunc,
    nonlocalMeanCurvatureUnnormTrunc_ball_eq_of_mem_sphere s hp hq ε]

/-- The principal-value nonlocal mean curvature of a ball is constant on its bounding sphere. -/
theorem nonlocalMeanCurvature_ball_const_on_sphere {n : ℕ} (s : ℝ)
    {c p q : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hp : p ∈ Metric.sphere c r) (hq : q ∈ Metric.sphere c r) :
    nonlocalMeanCurvature n s (Metric.ball c r) p =
      nonlocalMeanCurvature n s (Metric.ball c r) q := by
  unfold nonlocalMeanCurvature; congr 1
  exact funext fun ε ↦ nonlocalMeanCurvatureTrunc_ball_eq_of_mem_sphere s hp hq ε

/-- Boundary integral representation of the nonlocal mean curvature with respect to the
`(n - 1)`-dimensional Euclidean Hausdorff measure on `frontier Ω` and exterior unit normal `ν`. -/
noncomputable def nonlocalMeanCurvatureBoundary (n : ℕ) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (s * unitSphereArea (n - 2))⁻¹ *
    ∫ x in frontier Ω, inner ℝ (x - p) (ν x) / ‖x - p‖ ^ ((n : ℝ) + 2 * s)
      ∂Measure.euclideanHausdorffMeasure (n - 1)

/-- Unfolding identity for `nonlocalMeanCurvatureBoundary`. -/
theorem nonlocalMeanCurvatureBoundary_def (n : ℕ) (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) :
    nonlocalMeanCurvatureBoundary n s Ω ν p = (s * unitSphereArea (n - 2))⁻¹ *
      ∫ x in frontier Ω, inner ℝ (x - p) (ν x) / ‖x - p‖ ^ ((n : ℝ) + 2 * s)
        ∂Measure.euclideanHausdorffMeasure (n - 1) := by rfl

/-- The boundary representation vanishes on the empty set. -/
@[simp] theorem nonlocalMeanCurvatureBoundary_empty (n : ℕ) (s : ℝ)
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) :
    nonlocalMeanCurvatureBoundary n s ∅ ν p = 0 := by simp [nonlocalMeanCurvatureBoundary]

/-! ### Pointwise divergence identity for the nonlocal kernel -/

/-- The radial vector field $F_{n,s,p}(x) = |x - p|^{-n - 2s} (x - p)$. -/
noncomputable def nonlocalDivField (n : ℕ) (s : ℝ)
    (p x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (‖x - p‖ ^ (-(n : ℝ) - 2 * s)) • (x - p)

/-- Unfolding identity for `nonlocalDivField`. -/
theorem nonlocalDivField_def (n : ℕ) (s : ℝ) (p x : EuclideanSpace ℝ (Fin n)) :
    nonlocalDivField n s p x = (‖x - p‖ ^ (-(n : ℝ) - 2 * s)) • (x - p) := by rfl

/-- Pointwise divergence identity
$\mathrm{div}\, (|x - p|^{-n - 2s}(x - p)) = -2s\, |x - p|^{-n - 2s}$ for every $x \neq p$. -/
theorem div_nonlocalDivField {n : ℕ} (s : ℝ) {p x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ p) :
    ∑ i : Fin n, fderiv ℝ (nonlocalDivField n s p) x (EuclideanSpace.single i 1) i =
      -(2 * s) * ‖x - p‖ ^ (-(n : ℝ) - 2 * s) :=
  PaperLib.HypersurfaceRigidity.div_rieszKernelField s hx

/-! ### Exterior integrability and non-constancy on two disjoint balls -/

private theorem integrableOn_inv_norm_rpow_compl_ball {n : ℕ} (hn : 1 ≤ n) {s ε : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (p : Euc n) :
    IntegrableOn (fun x : Euc n ↦ 1 / ‖x - p‖ ^ ((n : ℝ) + 2 * s)) (Metric.ball p ε)ᶜ volume :=
  PaperLib.HypersurfaceRigidity.integrableOn_inv_norm_rpow_compl_ball_riesz hn hs hε p

/-- For every `1 ≤ n`, `0 < s`, `0 < ε`, and measurable set `Ω`, the truncated nonlocal mean
curvature integrand is integrable on `(Metric.ball p ε)ᶜ`. -/
theorem integrableOn_signedIndicator_div_norm_rpow {n : ℕ} (hn : 1 ≤ n) {s ε : ℝ}
    (hs : 0 < s) (hε : 0 < ε) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (p : EuclideanSpace ℝ (Fin n)) : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      signedIndicator Ω x / ‖x - p‖ ^ ((n : ℝ) + 2 * s)) (Metric.ball p ε)ᶜ volume := by
  refine (integrableOn_inv_norm_rpow_compl_ball hn hs hε p).mono'
    ((measurable_signedIndicator hΩ).div
      ((continuous_id.sub continuous_const).norm.measurable.pow_const _)).aestronglyMeasurable ?_
  filter_upwards with x; rw [Real.norm_eq_abs, abs_div, abs_signedIndicator,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

private lemma frontier_two_disjoint_balls {n : ℕ} {r : ℝ} (hr : 0 < r) {c₁ c₂ : Euc n}
    (hsep : 2 * r < dist c₁ c₂) :
    frontier (Metric.ball c₁ r ∪ Metric.ball c₂ r) = Metric.sphere c₁ r ∪ Metric.sphere c₂ r := by
  have hdisj : Disjoint (Metric.closedBall c₁ r) (Metric.closedBall c₂ r) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      have htri := dist_triangle c₁ x c₂; rw [dist_comm c₁ x] at htri
      linarith [Metric.mem_closedBall.mp h1, Metric.mem_closedBall.mp h2]
  rw [frontier, (isOpen_ball.union isOpen_ball).interior_eq, closure_union,
    closure_ball c₁ hr.ne', closure_ball c₂ hr.ne']
  ext x; simp only [Set.mem_sdiff, Set.mem_union, Metric.mem_closedBall, Metric.mem_ball,
    Metric.mem_sphere, not_or, not_lt]
  refine ⟨fun ⟨h, h1, h2⟩ ↦ h.elim (fun h ↦ Or.inl (le_antisymm h h1))
    (fun h ↦ Or.inr (le_antisymm h h2)), ?_⟩; rintro (h1 | h2)
  · have hnot := Set.disjoint_left.mp hdisj (Metric.mem_closedBall.mpr h1.le)
    rw [Metric.mem_closedBall, not_le] at hnot; exact ⟨Or.inl h1.le, h1.ge, hnot.le⟩
  · have hnot := Set.disjoint_right.mp hdisj (Metric.mem_closedBall.mpr h2.le)
    rw [Metric.mem_closedBall, not_le] at hnot; exact ⟨Or.inr h2.le, hnot.le, h2.ge⟩

private theorem two_balls_geometry {n : ℕ} {r : ℝ} (hr : 0 < r) {c₁ c₂ : Euc n}
    (hsep : 2 * r < dist c₁ c₂) :
    let u := (dist c₁ c₂)⁻¹ • (c₂ - c₁); let p_in := c₁ + r • u; let p_out := c₁ - r • u
    p_in ∈ Metric.sphere c₁ r ∧ p_out ∈ Metric.sphere c₁ r ∧
      p_in ∈ frontier (Metric.ball c₁ r ∪ Metric.ball c₂ r) ∧
      p_out ∈ frontier (Metric.ball c₁ r ∪ Metric.ball c₂ r) ∧
      Disjoint (Metric.ball c₁ r) (Metric.ball c₂ r) ∧
      (∀ x ∈ Metric.ball c₂ r, dist c₁ c₂ - 2 * r < ‖x - p_in‖) ∧
      (∀ x ∈ Metric.ball c₂ r, dist c₁ c₂ < ‖x - p_out‖) ∧
      (∀ x ∈ Metric.ball c₂ r, ‖x - p_in‖ < ‖x - p_out‖) := by
  intro u p_in p_out; have hd_pos : 0 < dist c₁ c₂ := by linarith
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, show ‖c₂ - c₁‖ = dist c₁ c₂ by rw [← dist_eq_norm, dist_comm], hd_pos.ne']
  have hp_in_sph : p_in ∈ Metric.sphere c₁ r := by simp [p_in, norm_smul, hu_norm, abs_of_pos hr]
  have hp_out_sph : p_out ∈ Metric.sphere c₁ r := by simp [p_out, norm_smul, hu_norm, abs_of_pos hr]
  have hfront_eq := frontier_two_disjoint_balls hr hsep
  have hdisj : Disjoint (Metric.ball c₁ r) (Metric.ball c₂ r) :=
    Set.disjoint_left.2 fun x h1 h2 ↦ by
      have htri := dist_triangle c₁ x c₂; rw [dist_comm c₁ x] at htri
      linarith [Metric.mem_ball.1 h1, Metric.mem_ball.1 h2]
  have hcu : dist c₁ c₂ • u = c₂ - c₁ := by simp [u, smul_smul, mul_inv_cancel₀ hd_pos.ne']
  have hc2_in : ‖c₂ - p_in‖ = dist c₁ c₂ - r := by
    rw [show c₂ - p_in = (dist c₁ c₂ - r) • u by rw [sub_smul, hcu]; dsimp [p_in]; abel,
      norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by linarith)]
  have hc2_out : ‖c₂ - p_out‖ = dist c₁ c₂ + r := by
    rw [show c₂ - p_out = (dist c₁ c₂ + r) • u by rw [add_smul, hcu]; dsimp [p_out]; abel,
      norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by linarith)]
  have htri_ball : ∀ q : Euc n, ∀ x ∈ Metric.ball c₂ r, ‖c₂ - q‖ - r < ‖x - q‖ := fun q x hx ↦ by
    have htri := norm_sub_le_norm_sub_add_norm_sub c₂ x q; rw [norm_sub_rev c₂ x] at htri
    linarith [show ‖x - c₂‖ < r by simpa [Metric.mem_ball, dist_eq_norm] using hx]
  have hlt : ∀ x ∈ Metric.ball c₂ r, ‖x - p_in‖ < ‖x - p_out‖ := fun x hx ↦ by
    have hxc : ‖x - c₂‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hinner_gt : 0 < inner ℝ (x - c₁) u := by
      rw [show x - c₁ = (x - c₂) + dist c₁ c₂ • u by rw [hcu]; abel,
        inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
      have hcs := abs_real_inner_le_norm (x - c₂) u; rw [hu_norm, mul_one] at hcs
      simp only [conj_trivial, one_pow, mul_one]; linarith [(abs_le.1 hcs).1]
    have hsq_lt : ‖x - p_in‖ ^ 2 < ‖x - p_out‖ ^ 2 := by
      rw [show x - p_in = (x - c₁) - r • u by dsimp [p_in]; abel,
        show x - p_out = (x - c₁) + r • u by dsimp [p_out]; abel,
        norm_sub_sq_real, norm_add_sq_real, inner_smul_right]; linarith [mul_pos hr hinner_gt]
    nlinarith [norm_nonneg (x - p_in), norm_nonneg (x - p_out)]
  exact ⟨hp_in_sph, hp_out_sph, hfront_eq.symm ▸ Or.inl hp_in_sph,
    hfront_eq.symm ▸ Or.inl hp_out_sph, hdisj,
    fun x hx ↦ by linarith [htri_ball p_in x hx, hc2_in],
    fun x hx ↦ by linarith [htri_ball p_out x hx, hc2_out], hlt⟩

private theorem nonlocalMeanCurvatureUnnormTrunc_union_eq {n : ℕ} (hn : 1 ≤ n) {s ε : ℝ}
    (hs : 0 < s) (hε : 0 < ε) {A K : Set (Euc n)} (hA : MeasurableSet A) (hK : MeasurableSet K)
    (hdisj : Disjoint A K) {p : Euc n} (hsub : K ⊆ (Metric.ball p ε)ᶜ) :
    nonlocalMeanCurvatureUnnormTrunc n s (A ∪ K) p ε =
      nonlocalMeanCurvatureUnnormTrunc n s A p ε -
        2 * ∫ x in K, 1 / ‖x - p‖ ^ ((n : ℝ) + 2 * s) := by
  have hint1 := integrableOn_signedIndicator_div_norm_rpow hn hs hε hA p
  have hint2 : IntegrableOn (fun x ↦ K.indicator (fun y ↦ 1 / ‖y - p‖ ^ ((n : ℝ) + 2 * s)) x)
      (Metric.ball p ε)ᶜ volume :=
    ((integrable_indicator_iff hK).2
      ((integrableOn_inv_norm_rpow_compl_ball hn hs hε p).mono_set hsub)).integrableOn
  unfold nonlocalMeanCurvatureUnnormTrunc
  simp_rw [show ∀ x : Euc n, signedIndicator (A ∪ K) x / ‖x - p‖ ^ ((n : ℝ) + 2 * s) =
        signedIndicator A x / ‖x - p‖ ^ ((n : ℝ) + 2 * s) -
          2 * K.indicator (fun y ↦ 1 / ‖y - p‖ ^ ((n : ℝ) + 2 * s)) x from fun x ↦ by
      rw [signedIndicator_union_eq_sub_two_indicator hdisj x]
      by_cases hx : x ∈ K <;> simp [hx]; ring]
  rw [integral_sub hint1 (hint2.const_mul 2), integral_const_mul, setIntegral_indicator hK,
    Set.inter_eq_right.2 hsub]

/-- Exact difference identity for the unnormalized truncated nonlocal mean curvature of two
disjoint balls at the inner and outer poles of the first ball, for `1 ≤ n`. -/
theorem nonlocalMeanCurvatureUnnormTrunc_two_disjoint_balls_sub_eq {n : ℕ} (hn : 1 ≤ n)
    {s r ε : ℝ} (hs : 0 < s) (hr : 0 < r) {c₁ c₂ : EuclideanSpace ℝ (Fin n)}
    (hsep : 2 * r < dist c₁ c₂) (hε : 0 < ε) (hε_lt : ε < dist c₁ c₂ - 2 * r) :
    let Ω := Metric.ball c₁ r ∪ Metric.ball c₂ r
    let u := (dist c₁ c₂)⁻¹ • (c₂ - c₁)
    let p_in := c₁ + r • u; let p_out := c₁ - r • u
    nonlocalMeanCurvatureUnnormTrunc n s Ω p_out ε -
        nonlocalMeanCurvatureUnnormTrunc n s Ω p_in ε =
      2 * ∫ x in Metric.ball c₂ r,
        (1 / ‖x - p_in‖ ^ ((n : ℝ) + 2 * s) - 1 / ‖x - p_out‖ ^ ((n : ℝ) + 2 * s)) := by
  intro Ω u p_in p_out
  obtain ⟨hp_in, hp_out, _, _, hdisj, hin_d, hout_d, _⟩ := two_balls_geometry hr hsep
  have hsi : Metric.ball c₂ r ⊆ (Metric.ball p_in ε)ᶜ := fun x hx ↦ by
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
    linarith [show dist c₁ c₂ - 2 * r < ‖x - p_in‖ from hin_d x hx]
  have hso : Metric.ball c₂ r ⊆ (Metric.ball p_out ε)ᶜ := fun x hx ↦ by
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
    linarith [show dist c₁ c₂ < ‖x - p_out‖ from hout_d x hx]
  rw [nonlocalMeanCurvatureUnnormTrunc_union_eq hn hs hε measurableSet_ball measurableSet_ball
      hdisj hso,
    nonlocalMeanCurvatureUnnormTrunc_union_eq hn hs hε measurableSet_ball measurableSet_ball
      hdisj hsi,
    nonlocalMeanCurvatureUnnormTrunc_ball_eq_of_mem_sphere s hp_out hp_in ε, integral_sub
      ((integrableOn_inv_norm_rpow_compl_ball hn hs hε p_in).mono_set hsi)
      ((integrableOn_inv_norm_rpow_compl_ball hn hs hε p_out).mono_set hso)]; ring

/-- Exact difference identity for the normalized truncated nonlocal mean curvature of two disjoint
balls at the inner and outer poles of the first ball, for `2 ≤ n`. -/
theorem nonlocalMeanCurvatureTrunc_two_disjoint_balls_sub_eq {n : ℕ} (hn : 2 ≤ n)
    {s r ε : ℝ} (hs : 0 < s) (hr : 0 < r) {c₁ c₂ : EuclideanSpace ℝ (Fin n)}
    (hsep : 2 * r < dist c₁ c₂) (hε : 0 < ε) (hε_lt : ε < dist c₁ c₂ - 2 * r) :
    let Ω := Metric.ball c₁ r ∪ Metric.ball c₂ r
    let u := (dist c₁ c₂)⁻¹ • (c₂ - c₁)
    let p_in := c₁ + r • u; let p_out := c₁ - r • u
    nonlocalMeanCurvatureTrunc n s Ω p_out ε - nonlocalMeanCurvatureTrunc n s Ω p_in ε =
      (2 / unitSphereArea (n - 2)) * ∫ x in Metric.ball c₂ r,
        (1 / ‖x - p_in‖ ^ ((n : ℝ) + 2 * s) - 1 / ‖x - p_out‖ ^ ((n : ℝ) + 2 * s)) := by
  intro Ω u p_in p_out
  have hunnorm := nonlocalMeanCurvatureUnnormTrunc_two_disjoint_balls_sub_eq
    (show 1 ≤ n by omega) hs hr hsep hε hε_lt
  dsimp only at hunnorm; simp only [nonlocalMeanCurvatureTrunc, ← mul_sub]; rw [hunnorm]; ring

/-- On two disjoint balls of equal radius, the unnormalized nonlocal mean curvature at the inner
pole is strictly smaller than at the outer pole (valid for all `1 ≤ n`). -/
theorem nonlocalMeanCurvatureUnnorm_two_disjoint_balls_lt {n : ℕ} (hn : 1 ≤ n)
    {s r H_in H_out : ℝ} (hs : 0 < s) (hr : 0 < r) {c₁ c₂ : EuclideanSpace ℝ (Fin n)}
    (hsep : 2 * r < dist c₁ c₂)
    (hin : HasNonlocalMeanCurvatureUnnorm n s (Metric.ball c₁ r ∪ Metric.ball c₂ r)
      (c₁ + r • ((dist c₁ c₂)⁻¹ • (c₂ - c₁))) H_in)
    (hout : HasNonlocalMeanCurvatureUnnorm n s (Metric.ball c₁ r ∪ Metric.ball c₂ r)
      (c₁ - r • ((dist c₁ c₂)⁻¹ • (c₂ - c₁))) H_out) : H_in < H_out := by
  let Ω := Metric.ball c₁ r ∪ Metric.ball c₂ r
  let p_in := c₁ + r • ((dist c₁ c₂)⁻¹ • (c₂ - c₁))
  let p_out := c₁ - r • ((dist c₁ c₂)⁻¹ • (c₂ - c₁))
  obtain ⟨_, _, _, _, _, hin_d, hout_d, hlt⟩ := two_balls_geometry hr hsep
  set ε₀ : ℝ := (dist c₁ c₂ - 2 * r) / 2 with hε₀_def; have hε₀ : 0 < ε₀ := by positivity
  have hsub_in₀ : Metric.ball c₂ r ⊆ (Metric.ball p_in ε₀)ᶜ := fun x hx ↦ by
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
    linarith [hε₀_def, show dist c₁ c₂ - 2 * r < ‖x - p_in‖ from hin_d x hx]
  have hsub_out₀ : Metric.ball c₂ r ⊆ (Metric.ball p_out ε₀)ᶜ := fun x hx ↦ by
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
    linarith [hε₀_def, show dist c₁ c₂ < ‖x - p_out‖ from hout_d x hx]
  have hint_in := (integrableOn_inv_norm_rpow_compl_ball hn hs hε₀ p_in).mono_set hsub_in₀
  have hint_out := (integrableOn_inv_norm_rpow_compl_ball hn hs hε₀ p_out).mono_set hsub_out₀
  have hpos_pt : ∀ x ∈ Metric.ball c₂ r,
      0 < 1 / ‖x - p_in‖ ^ ((n : ℝ) + 2 * s) - 1 / ‖x - p_out‖ ^ ((n : ℝ) + 2 * s) := fun x hx ↦ by
    have h1 : 0 < ‖x - p_in‖ := by linarith [show dist c₁ c₂ - 2 * r < ‖x - p_in‖ from hin_d x hx]
    have hexp : 0 < (n : ℝ) + 2 * s := by have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn; linarith
    linarith [one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos h1 _)
      (Real.rpow_lt_rpow h1.le (hlt x hx) hexp)]
  set gap : ℝ := 2 * ∫ x in Metric.ball c₂ r,
    (1 / ‖x - p_in‖ ^ ((n : ℝ) + 2 * s) - 1 / ‖x - p_out‖ ^ ((n : ℝ) + 2 * s))
  have hgap_pos : 0 < gap := by
    refine mul_pos two_pos
      ((setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint_in.sub hint_out)).2 ?_)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx; exact (hpos_pt x hx).le
    · exact (isOpen_ball.measure_pos volume ⟨c₂, Metric.mem_ball_self hr⟩).trans_le
        (measure_mono fun x hx ↦ ⟨(hpos_pt x hx).ne', hx⟩)
  have hev : (fun ε ↦ nonlocalMeanCurvatureUnnormTrunc n s Ω p_out ε -
      nonlocalMeanCurvatureUnnormTrunc n s Ω p_in ε) =ᶠ[𝓝[>] 0] fun _ ↦ gap := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < dist c₁ c₂ - 2 * r)] with ε hε
    exact nonlocalMeanCurvatureUnnormTrunc_two_disjoint_balls_sub_eq hn hs hr hsep hε.1 hε.2
  linarith [tendsto_nhds_unique (hout.sub hin) (tendsto_const_nhds.congr' hev.symm)]

/-- On two disjoint balls of equal radius in dimension `2 ≤ n`, the normalized nonlocal mean
curvature at the inner pole is strictly smaller than at the outer pole. -/
theorem nonlocalMeanCurvature_two_disjoint_balls_lt {n : ℕ} (hn : 2 ≤ n)
    {s r H_in H_out : ℝ} (hs : 0 < s) (hr : 0 < r) {c₁ c₂ : EuclideanSpace ℝ (Fin n)}
    (hsep : 2 * r < dist c₁ c₂)
    (hin : HasNonlocalMeanCurvature n s (Metric.ball c₁ r ∪ Metric.ball c₂ r)
      (c₁ + r • ((dist c₁ c₂)⁻¹ • (c₂ - c₁))) H_in)
    (hout : HasNonlocalMeanCurvature n s (Metric.ball c₁ r ∪ Metric.ball c₂ r)
      (c₁ - r • ((dist c₁ c₂)⁻¹ • (c₂ - c₁))) H_out) : H_in < H_out := by
  have harea : 0 < unitSphereArea (n - 2) := unitSphereArea_pos (n - 2)
  have hconv : ∀ p H, HasNonlocalMeanCurvature n s (Metric.ball c₁ r ∪ Metric.ball c₂ r) p H →
      HasNonlocalMeanCurvatureUnnorm n s (Metric.ball c₁ r ∪ Metric.ball c₂ r) p
        (unitSphereArea (n - 2) * H) := fun p H h ↦
    (h.const_mul (unitSphereArea (n - 2))).congr fun ε ↦ by
      simp [nonlocalMeanCurvatureTrunc, mul_inv_cancel_left₀ harea.ne']
  exact lt_of_mul_lt_mul_left (nonlocalMeanCurvatureUnnorm_two_disjoint_balls_lt
    (show 1 ≤ n by omega) hs hr hsep (hconv _ _ hin) (hconv _ _ hout)) harea.le

/-- Unconditional non-constancy of the unnormalized nonlocal mean curvature on two disjoint balls
of equal radius for every `1 ≤ n`. -/
theorem not_constant_nonlocalMeanCurvatureUnnorm_two_disjoint_balls {n : ℕ} (hn : 1 ≤ n)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {c₁ c₂ : EuclideanSpace ℝ (Fin n)}
    (hsep : 2 * r < dist c₁ c₂) :
    ¬ ∃ H : ℝ, ∀ p ∈ frontier (Metric.ball c₁ r ∪ Metric.ball c₂ r),
      HasNonlocalMeanCurvatureUnnorm n s (Metric.ball c₁ r ∪ Metric.ball c₂ r) p H := by
  rintro ⟨H, hH⟩; have hgeom := two_balls_geometry hr hsep
  exact lt_irrefl H (nonlocalMeanCurvatureUnnorm_two_disjoint_balls_lt hn hs hr hsep
    (hH _ hgeom.2.2.1) (hH _ hgeom.2.2.2.1))

/-- Unconditional non-constancy of the normalized nonlocal mean curvature $H_s^\Omega$ on two
disjoint balls of equal radius for every `2 ≤ n`. -/
theorem not_constant_nonlocalMeanCurvature_two_disjoint_balls {n : ℕ} (hn : 2 ≤ n)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {c₁ c₂ : EuclideanSpace ℝ (Fin n)}
    (hsep : 2 * r < dist c₁ c₂) :
    ¬ ∃ H : ℝ, ∀ p ∈ frontier (Metric.ball c₁ r ∪ Metric.ball c₂ r),
      HasNonlocalMeanCurvature n s (Metric.ball c₁ r ∪ Metric.ball c₂ r) p H := by
  rintro ⟨H, hH⟩; have hgeom := two_balls_geometry hr hsep
  exact lt_irrefl H (nonlocalMeanCurvature_two_disjoint_balls_lt hn hs hr hsep
    (hH _ hgeom.2.2.1) (hH _ hgeom.2.2.2.1))

/-! ### Half-space, empty set, and Euclidean ball nonlocal mean curvature -/

private lemma image_neg_posHalfSpace (d : ℕ) :
    ((LinearIsometryEquiv.neg ℝ : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1)).toIsometryEquiv) ''
      {x : Euc (d + 1) | 0 < x 0} = {y : Euc (d + 1) | y 0 < 0} := by
  ext y; refine ⟨?_, fun hy ↦ ⟨-y, by change 0 < (-y) 0; simpa using hy, by simp⟩⟩
  rintro ⟨z, hz, rfl⟩; change 0 < z 0 at hz; simp [hz]

private theorem nonlocalMeanCurvatureUnnormTrunc_posHalfSpace_zero (d : ℕ) (s ε : ℝ) :
    nonlocalMeanCurvatureUnnormTrunc (d + 1) s {x : Euc (d + 1) | 0 < x 0} 0 ε = 0 := by
  let H : Set (Euc (d + 1)) := {x | 0 < x 0}
  have hneg : nonlocalMeanCurvatureUnnormTrunc (d + 1) s H 0 ε =
      -nonlocalMeanCurvatureUnnormTrunc (d + 1) s H 0 ε := by
    let e : Euc (d + 1) ≃ᵢ Euc (d + 1) := (LinearIsometryEquiv.neg ℝ).toIsometryEquiv
    have h1 := nonlocalMeanCurvatureUnnormTrunc_isometry s H 0 ε e
    rw [show e 0 = 0 by simp [e]] at h1; conv_lhs => rw [← h1]
    unfold nonlocalMeanCurvatureUnnormTrunc; rw [← integral_neg]
    have hnull : volume {x : Euc (d + 1) | x 0 = 0} = 0 := by
      let K : Submodule ℝ (Euc (d + 1)) :=
        LinearMap.ker (EuclideanSpace.proj (0 : Fin (d + 1))).toLinearMap
      rw [show {x : Euc (d + 1) | x 0 = 0} = (K : Set _) by ext x; simp [K]]
      refine Measure.addHaar_submodule volume K fun htop ↦ ?_
      have hmem : EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) ∈ K := by rw [htop]; trivial
      simp [K] at hmem
    refine setIntegral_congr_ae measurableSet_ball.compl ?_
    filter_upwards [show ∀ᵐ (x : Euc (d + 1)) ∂volume, x 0 ≠ 0 by
      rw [ae_iff]; simpa using hnull] with x hx _
    rw [image_neg_posHalfSpace d]; rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp [signedIndicator_of_mem (show x ∈ {y : Euc (d + 1) | y 0 < 0} from hlt),
        signedIndicator_of_notMem (show x ∉ H by change ¬ 0 < x 0; linarith), neg_div]
    · simp [signedIndicator_of_notMem (show x ∉ {y : Euc (d + 1) | y 0 < 0} by
        change ¬ x 0 < 0; linarith), signedIndicator_of_mem (show x ∈ H from hgt), neg_div]
  linarith

private theorem nonlocalMeanCurvatureUnnormTrunc_negHalfSpace_zero (d : ℕ) (s ε : ℝ) :
    nonlocalMeanCurvatureUnnormTrunc (d + 1) s {x : Euc (d + 1) | x 0 < 0} 0 ε = 0 := by
  let e : Euc (d + 1) ≃ᵢ Euc (d + 1) := (LinearIsometryEquiv.neg ℝ).toIsometryEquiv
  rw [← image_neg_posHalfSpace d, show (0 : Euc (d + 1)) = e 0 by simp [e],
    nonlocalMeanCurvatureUnnormTrunc_isometry, nonlocalMeanCurvatureUnnormTrunc_posHalfSpace_zero]

/-- On `EuclideanSpace ℝ (Fin 2)`, the open half-space `{x | 0 < x 0}` has principal-value nonlocal
mean curvature `0` at the origin for every `s : ℝ`. -/
theorem hasNonlocalMeanCurvature_halfSpace_zero (s : ℝ) :
    HasNonlocalMeanCurvature 2 s {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} 0 0 := by
  rw [hasNonlocalMeanCurvature_iff, show nonlocalMeanCurvatureTrunc 2 s
      {x : Euc 2 | 0 < x 0} 0 = fun _ ↦ 0 from funext fun ε ↦ by
    simp [nonlocalMeanCurvatureTrunc, nonlocalMeanCurvatureUnnormTrunc_posHalfSpace_zero 1 s ε]]
  exact tendsto_const_nhds

/-- On `EuclideanSpace ℝ (Fin 2)`, for every `0 < s`, the empty set has no finite principal-value
nonlocal mean curvature at `0`. -/
theorem not_exists_hasNonlocalMeanCurvature_empty {s : ℝ} (hs : 0 < s) :
    ¬ ∃ H : ℝ, HasNonlocalMeanCurvature 2 s ∅ (0 : EuclideanSpace ℝ (Fin 2)) H := by
  rintro ⟨H, hH⟩
  have heval : ∀ ε : ℝ, 0 < ε → nonlocalMeanCurvatureUnnormTrunc 2 s ∅ (0 : Euc 2) ε =
      (2 * volume.real (Metric.ball (0 : Euc 2) 1) / (2 * s)) * ε ^ (-(2 * s)) := fun ε hε ↦ by
    unfold nonlocalMeanCurvatureUnnormTrunc; simp_rw [signedIndicator_empty, sub_zero]
    have hind : (Metric.ball (0 : Euc 2) ε)ᶜ.indicator (fun x : Euc 2 ↦
        1 / ‖x‖ ^ (((2 : ℕ) : ℝ) + 2 * s)) = fun x ↦ (Set.Ici ε).indicator
        (fun r : ℝ ↦ r ^ (-(((2 : ℕ) : ℝ) + 2 * s))) ‖x‖ := funext fun x ↦ by
      by_cases h : ε ≤ ‖x‖
      · rw [Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using h),
          Set.indicator_of_mem h, one_div, Real.rpow_neg (norm_nonneg x)]
      · rw [Set.indicator_of_notMem (by simpa [Metric.mem_ball, dist_zero_right] using h),
          Set.indicator_of_notMem h]
    rw [← integral_indicator measurableSet_ball.compl, hind,
      integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
    have hIoi : ∫ y in Set.Ioi (0 : ℝ),
          y ^ (2 - 1) • (Set.Ici ε).indicator (fun r : ℝ ↦ r ^ (-(((2 : ℕ) : ℝ) + 2 * s))) y =
        ∫ y in Set.Ioi (0 : ℝ), (Set.Ici ε).indicator (fun t : ℝ ↦ t ^ (-1 - 2 * s)) y :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        have hy_pos : 0 < y := hy
        by_cases hyε : y ∈ Set.Ici ε
        · rw [Set.indicator_of_mem hyε, Set.indicator_of_mem hyε, smul_eq_mul, pow_one, mul_comm,
            ← Real.rpow_add_one hy_pos.ne']; congr 1; norm_num; ring
        · rw [Set.indicator_of_notMem hyε, Set.indicator_of_notMem hyε, smul_zero]
    rw [hIoi, setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_right.2 (Set.Ici_subset_Ioi.2 hε),
      setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_Ioi_rpow_of_lt (by linarith) hε]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    rw [show -1 - 2 * s + 1 = -(2 * s) by ring]; ring
  set C : ℝ := (unitSphereArea 0)⁻¹ * (2 * volume.real (Metric.ball (0 : Euc 2) 1) / (2 * s))
  have hC_pos : 0 < C := mul_pos (inv_pos.2 (unitSphereArea_pos 0)) (div_pos (mul_pos two_pos
    (ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      measure_ball_lt_top.ne)) (mul_pos two_pos hs))
  have htend_top : Tendsto (nonlocalMeanCurvatureTrunc 2 s ∅ (0 : Euc 2)) (𝓝[>] 0) atTop := by
    refine (Tendsto.const_mul_atTop hC_pos
      ((tendsto_rpow_atTop (by linarith : 0 < 2 * s)).comp tendsto_inv_nhdsGT_zero)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [nonlocalMeanCurvatureTrunc, Nat.sub_self, heval ε hε, C, Function.comp_apply]
    rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, mul_assoc]
  exact not_tendsto_nhds_of_tendsto_atTop htend_top H hH

private noncomputable def splitMeasEquiv (m : ℕ) : ℝ × Euc m ≃ᵐ Euc (m + 1) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)))

private lemma splitMeasEquiv_apply (m : ℕ) (t : ℝ) (w : Euc m) :
    splitMeasEquiv m (t, w) = WithLp.toLp 2 (Fin.cons t w.ofLp) := by
  ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

private lemma splitMeasEquiv_norm_sq (m : ℕ) (t : ℝ) (w : Euc m) :
    ‖splitMeasEquiv m (t, w)‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
  rw [splitMeasEquiv_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
    EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma measurePreserving_splitMeasEquiv (m : ℕ) :
    MeasurePreserving (splitMeasEquiv m) (volume : Measure (ℝ × Euc m))
      (volume : Measure (Euc (m + 1))) := by
  have h1 : MeasurePreserving (fun p : ℝ × Euc m ↦ (p.1, p.2.ofLp))
      volume (volume : Measure (ℝ × (Fin m → ℝ))) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin m))
  exact ((PiLp.volume_preserving_toLp (Fin (m + 1))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm)).comp h1

private noncomputable def unitBallTangent (d : ℕ) : Set (Euc (d + 1)) :=
  Metric.ball (-EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) 1

private noncomputable def unitBallCapSet (d : ℕ) : Set (Euc (d + 1)) :=
  {y : Euc (d + 1) | y 0 < 0} \ unitBallTangent d

private noncomputable def unitBallCapIntegrand (d : ℕ) (s : ℝ) (y : Euc (d + 1)) : ℝ :=
  (unitBallCapSet d).indicator (fun z ↦ 2 / ‖z‖ ^ (((d + 1 : ℕ) : ℝ) + 2 * s)) y

private lemma mem_unitBallTangent_iff (d : ℕ) (y : Euc (d + 1)) :
    y ∈ unitBallTangent d ↔ ‖y‖ ^ 2 + 2 * y 0 < 0 := by
  let e₀ : Euc (d + 1) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  rw [unitBallTangent, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add,
    ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_add_sq_real,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, he₀, one_pow]
  constructor <;> intro h <;> linarith

private lemma measurable_unitBallCapIntegrand (d : ℕ) (s : ℝ) :
    Measurable (unitBallCapIntegrand d s) :=
  (measurable_const.div (continuous_norm.measurable.pow_const _)).indicator ((isOpen_lt
    (EuclideanSpace.proj (0 : Fin (d + 1))).continuous continuous_const).measurableSet.diff
      measurableSet_ball)

private lemma unitBallCapIntegrand_nonneg (d : ℕ) (s : ℝ) (y : Euc (d + 1)) :
    0 ≤ unitBallCapIntegrand d s y :=
  Set.indicator_nonneg (fun z _ ↦ div_nonneg zero_le_two (Real.rpow_nonneg (norm_nonneg z) _)) y

private lemma integrableOn_unitBallCapIntegrand_ball (d : ℕ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    IntegrableOn (unitBallCapIntegrand d s) (Metric.ball 0 1) volume := by
  rcases d with _ | k
  · refine (integrableOn_zero : IntegrableOn (fun _ ↦ (0 : ℝ)) _ volume).congr_fun
      (fun y hy ↦ ?_) measurableSet_ball
    dsimp only [unitBallCapIntegrand]; rw [Set.indicator_of_notMem fun hcap ↦ ?_]
    have hy0 : y 0 < 0 := hcap.1
    have hnotB : 0 ≤ ‖y‖ ^ 2 + 2 * y 0 := not_lt.1 ((mem_unitBallTangent_iff 0 y).not.1 hcap.2)
    have hsq : ‖y‖ ^ 2 = (y 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have hball : ‖y‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg y, show ‖y‖ < 1 by simpa [Metric.mem_ball, dist_zero_right] using hy]
    rw [hsq] at hnotB hball; nlinarith
  · set m : ℕ := k + 1; have hm : 1 ≤ m := Nat.succ_pos k
    rw [← integrable_indicator_iff measurableSet_ball]
    set f := (Metric.ball (0 : Euc (m + 1)) 1).indicator (unitBallCapIntegrand m s)
    have hf_meas : Measurable f :=
      (measurable_unitBallCapIntegrand m s).indicator measurableSet_ball
    have hf_nonneg : ∀ y, 0 ≤ f y := fun y ↦
      Set.indicator_nonneg (fun z _ ↦ unitBallCapIntegrand_nonneg m s z) y
    refine ⟨hf_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nonneg)).2 ?_⟩
    rw [← (measurePreserving_splitMeasEquiv m).lintegral_comp_emb
      (splitMeasEquiv m).measurableEmbedding]
    change ∫⁻ p : ℝ × Euc m, ENNReal.ofReal (f (splitMeasEquiv m p)) ∂volume < ⊤
    rw [Measure.volume_eq_prod, ← lintegral_prod_swap]; refine (lintegral_prod_le _).trans_lt ?_
    have hgeom : ∀ (t : ℝ) (w : Euc m),
        splitMeasEquiv m (t, w) ∈ Metric.ball 0 1 → splitMeasEquiv m (t, w) ∈ unitBallCapSet m →
        w ∈ Metric.ball 0 1 ∧ 0 < ‖w‖ ∧ t ∈ Set.Ioo (-(‖w‖ ^ 2)) 0 ∧
          f (splitMeasEquiv m (t, w)) ≤ 2 * ‖w‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)) := by
      intro t w hball hcap
      have hy0 : (splitMeasEquiv m (t, w)) 0 = t := by simp [splitMeasEquiv_apply]
      have ht_neg : t < 0 := by simpa [hy0] using hcap.1
      have hnorm_lt : ‖splitMeasEquiv m (t, w)‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hball
      have hsq_lt : t ^ 2 + ‖w‖ ^ 2 < 1 := by
        rw [← splitMeasEquiv_norm_sq]; nlinarith [norm_nonneg (splitMeasEquiv m (t, w))]
      have hge : 0 ≤ t ^ 2 + ‖w‖ ^ 2 + 2 * t := by
        have hnotB := (mem_unitBallTangent_iff m (splitMeasEquiv m (t, w))).not.1 hcap.2
        rw [splitMeasEquiv_norm_sq, hy0, not_lt] at hnotB; linarith
      have ht_gt_wsq : -(‖w‖ ^ 2) < t := by nlinarith [sq_nonneg ‖w‖]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 fun hw0 ↦ by simp [hw0] at ht_gt_wsq; linarith
      have hw_le_y : ‖w‖ ≤ ‖splitMeasEquiv m (t, w)‖ := by
        have hsq := splitMeasEquiv_norm_sq m t w
        nlinarith [sq_nonneg t, norm_nonneg w, norm_nonneg (splitMeasEquiv m (t, w))]
      refine ⟨by simpa [Metric.mem_ball, dist_zero_right] using
        (by nlinarith [sq_nonneg t, norm_nonneg w] : ‖w‖ < 1), hw_pos, ⟨ht_gt_wsq, ht_neg⟩, ?_⟩
      simp only [f, Set.indicator_of_mem hball, unitBallCapIntegrand, Set.indicator_of_mem hcap]
      rw [Real.rpow_neg hw_pos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left zero_le_two
        (Real.rpow_pos_of_pos hw_pos (((m + 1 : ℕ) : ℝ) + 2 * s))
        (Real.rpow_le_rpow hw_pos.le hw_le_y (by positivity))
    have hf0 : ∀ (t : ℝ) (w : Euc m), ¬(splitMeasEquiv m (t, w) ∈ Metric.ball 0 1 ∧
        splitMeasEquiv m (t, w) ∈ unitBallCapSet m) → f (splitMeasEquiv m (t, w)) = 0 :=
      fun t w hbc ↦ by
        rcases not_and_or.1 hbc with hb | hc
        · exact Set.indicator_of_notMem hb _
        · by_cases h1 : splitMeasEquiv m (t, w) ∈ Metric.ball 0 1
          · simp only [f, Set.indicator_of_mem h1, unitBallCapIntegrand, Set.indicator_of_notMem hc]
          · exact Set.indicator_of_notMem h1 _
    have hslice : ∀ w : Euc m, ∫⁻ t : ℝ, ENNReal.ofReal (f (splitMeasEquiv m (w, t).swap)) ≤
        (Metric.ball 0 1).indicator
          (fun u ↦ ENNReal.ofReal (2 * ‖u‖ ^ (-((m : ℝ) - 1 + 2 * s)))) w := fun w ↦ by
      by_cases hw : w ∈ Metric.ball 0 1 ∧ w ≠ 0
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw.2
        rw [Set.indicator_of_mem hw.1]
        refine (lintegral_mono fun t ↦ (?_ : _ ≤ (Set.Ioo (-(‖w‖ ^ 2)) 0).indicator
          (fun _ ↦ ENNReal.ofReal (2 * ‖w‖ ^ (-(((m + 1 : ℕ) : ℝ) + 2 * s)))) t)).trans ?_
        · dsimp only [Prod.swap_prod_mk]
          by_cases hbc : splitMeasEquiv m (t, w) ∈ Metric.ball 0 1 ∧
              splitMeasEquiv m (t, w) ∈ unitBallCapSet m
          · obtain ⟨_, _, htIoo, hle⟩ := hgeom t w hbc.1 hbc.2
            rw [Set.indicator_of_mem htIoo]; exact ENNReal.ofReal_le_ofReal hle
          · rw [hf0 t w hbc, ENNReal.ofReal_zero]; exact zero_le
        · rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
            sub_neg_eq_add, zero_add,
            ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.rpow_nonneg hw_pos.le _)),
            mul_assoc, ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_add hw_pos]
          refine le_of_eq (congrArg ENNReal.ofReal (congrArg (2 * ·) (congrArg (‖w‖ ^ ·) ?_)))
          push_cast; ring
      · have hzero : ∀ t : ℝ, ENNReal.ofReal (f (splitMeasEquiv m (t, w))) = 0 := fun t ↦ by
          by_cases hbc : splitMeasEquiv m (t, w) ∈ Metric.ball 0 1 ∧
              splitMeasEquiv m (t, w) ∈ unitBallCapSet m
          · obtain ⟨hwb, hwp, _, _⟩ := hgeom t w hbc.1 hbc.2
            exact absurd ⟨hwb, norm_pos_iff.1 hwp⟩ hw
          · rw [hf0 t w hbc, ENNReal.ofReal_zero]
        dsimp only [Prod.swap_prod_mk]; simp_rw [hzero]; rw [lintegral_zero]; exact zero_le
    refine (lintegral_mono hslice).trans_lt ?_; rw [lintegral_indicator measurableSet_ball]
    set α : ℝ := (m : ℝ) - 1 + 2 * s
    have hφ : IntegrableOn (fun u : Euc m ↦ 2 * ‖u‖ ^ (-α)) (Metric.ball 0 1) volume := by
      refine integrableOn_ball_of_norm_le_rpow (C := 2) (α := α)
        (by rw [finrank_euclideanSpace_fin]; exact hm)
        (by rw [finrank_euclideanSpace_fin]; dsimp [α]; linarith) ?_
        (measurable_const.mul (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
      filter_upwards with u
      rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (norm_nonneg u) _))]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u ↦
      mul_nonneg zero_le_two (Real.rpow_nonneg (norm_nonneg u) _))).1 hφ.hasFiniteIntegral

private lemma exists_hasNonlocalMeanCurvatureUnnorm_unitBallTangent (d : ℕ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ∃ κ > 0, HasNonlocalMeanCurvatureUnnorm (d + 1) s (unitBallTangent d) 0 κ := by
  have hg_compl : IntegrableOn (unitBallCapIntegrand d s) (Metric.ball 0 1)ᶜ volume := by
    refine ((integrableOn_inv_norm_rpow_compl_ball (n := d + 1) (by omega) hs0 zero_lt_one
      0).const_mul 2).mono' (measurable_unitBallCapIntegrand d s).aestronglyMeasurable ?_
    filter_upwards with y; rw [Real.norm_of_nonneg (unitBallCapIntegrand_nonneg d s y), sub_zero]
    by_cases hy : y ∈ unitBallCapSet d
    · rw [unitBallCapIntegrand, Set.indicator_of_mem hy, ← mul_one_div]
    · simp only [unitBallCapIntegrand, Set.indicator_of_notMem hy]
      exact mul_nonneg zero_le_two (one_div_nonneg.2 (Real.rpow_nonneg (norm_nonneg y) _))
  have hg_int : Integrable (unitBallCapIntegrand d s) volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : Euc (d + 1)) 1)]
    exact (integrableOn_unitBallCapIntegrand_ball d hs0 hs1).union hg_compl
  have hg_pos : 0 < ∫ y, unitBallCapIntegrand d s y := by
    rw [integral_pos_iff_support_of_nonneg (unitBallCapIntegrand_nonneg d s) hg_int]
    let e₀ : Euc (d + 1) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)
    let q : Euc (d + 1) := (-3 : ℝ) • e₀
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    refine (isOpen_ball.measure_pos volume ⟨q, Metric.mem_ball_self hhalf⟩).trans_le
      (measure_mono fun y hy ↦ ?_)
    have hdist : ‖y - q‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hcoord_sq : ((y - q) 0) ^ 2 ≤ ‖y - q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
        (fun i _ ↦ sq_nonneg ‖(y - q) i‖) (Finset.mem_univ (0 : Fin (d + 1)))
    have hdist_sq : ((y - q) 0) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      hcoord_sq.trans_lt (by nlinarith [norm_nonneg (y - q)])
    have hyq : (y - q) 0 = y 0 + 3 := by simp [q, e₀]
    have hy0 : y 0 < -2 := by rw [hyq] at hdist_sq; nlinarith
    have hq_norm : ‖q + e₀‖ = 2 := by
      rw [show q + e₀ = (-2 : ℝ) • e₀ by ext i; simp [q]; ring, norm_smul, PiLp.norm_single]
      norm_num
    have hnotB : y ∉ unitBallTangent d := by
      rw [unitBallTangent, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt]
      have htri := norm_sub_le_norm_sub_add_norm_sub q y (-e₀)
      rw [sub_neg_eq_add, sub_neg_eq_add, norm_sub_rev q y, hq_norm] at htri; linarith
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 fun hyz ↦ by simp [hyz] at hy0; linarith
    have hcap : y ∈ unitBallCapSet d := ⟨by change y 0 < 0; linarith, hnotB⟩
    rw [Function.mem_support, unitBallCapIntegrand, Set.indicator_of_mem hcap]
    exact (div_pos two_pos (Real.rpow_pos_of_pos hy_pos _)).ne'
  refine ⟨∫ y, unitBallCapIntegrand d s y, hg_pos, ?_⟩; rw [hasNonlocalMeanCurvatureUnnorm_iff]
  have heq : ∀ ε : ℝ, 0 < ε → nonlocalMeanCurvatureUnnormTrunc (d + 1) s (unitBallTangent d) 0 ε =
      ∫ y, (Metric.ball 0 ε)ᶜ.indicator (unitBallCapIntegrand d s) y := fun ε hε ↦ by
    let Hneg : Set (Euc (d + 1)) := {y | y 0 < 0}
    have hH_meas : MeasurableSet Hneg :=
      (isOpen_lt (EuclideanSpace.proj (0 : Fin (d + 1))).continuous continuous_const).measurableSet
    have hB_meas : MeasurableSet (unitBallTangent d) := measurableSet_ball
    have hsub : unitBallTangent d ⊆ Hneg := fun y hy ↦ by
      have hlt := (mem_unitBallTangent_iff d y).1 hy; change y 0 < 0; nlinarith [sq_nonneg ‖y‖]
    have hpt : ∀ y : Euc (d + 1),
        signedIndicator (unitBallTangent d) y / ‖y - 0‖ ^ (((d + 1 : ℕ) : ℝ) + 2 * s) -
          signedIndicator Hneg y / ‖y - 0‖ ^ (((d + 1 : ℕ) : ℝ) + 2 * s) =
          unitBallCapIntegrand d s y := fun y ↦ by
      rw [← sub_div, sub_zero]; by_cases hyH : y ∈ Hneg
      · by_cases hyB : y ∈ unitBallTangent d
        · simp [signedIndicator_of_mem hyB, signedIndicator_of_mem hyH, unitBallCapIntegrand,
            Set.indicator_of_notMem (fun h ↦ h.2 hyB : y ∉ unitBallCapSet d)]
        · rw [signedIndicator_of_notMem hyB, signedIndicator_of_mem hyH, unitBallCapIntegrand,
            Set.indicator_of_mem (⟨hyH, hyB⟩ : y ∈ unitBallCapSet d)]; ring
      · simp [signedIndicator_of_notMem (fun h ↦ hyH (hsub h)), signedIndicator_of_notMem hyH,
          unitBallCapIntegrand, Set.indicator_of_notMem (fun h ↦ hyH h.1 : y ∉ unitBallCapSet d)]
    calc nonlocalMeanCurvatureUnnormTrunc (d + 1) s (unitBallTangent d) 0 ε
        = nonlocalMeanCurvatureUnnormTrunc (d + 1) s (unitBallTangent d) 0 ε -
            nonlocalMeanCurvatureUnnormTrunc (d + 1) s Hneg 0 ε := by
          rw [nonlocalMeanCurvatureUnnormTrunc_negHalfSpace_zero, sub_zero]
      _ = ∫ y in (Metric.ball 0 ε)ᶜ, unitBallCapIntegrand d s y := by
          unfold nonlocalMeanCurvatureUnnormTrunc; rw [← integral_sub
            (integrableOn_signedIndicator_div_norm_rpow (n := d + 1) (by omega) hs0 hε hB_meas 0)
            (integrableOn_signedIndicator_div_norm_rpow (n := d + 1) (by omega) hs0 hε hH_meas 0)]
          simp_rw [hpt]
      _ = ∫ y, (Metric.ball 0 ε)ᶜ.indicator (unitBallCapIntegrand d s) y :=
          (integral_indicator measurableSet_ball.compl).symm
  have hmeas_ind : ∀ ε : ℝ,
      AEStronglyMeasurable ((Metric.ball 0 ε)ᶜ.indicator (unitBallCapIntegrand d s)) volume :=
    fun ε ↦ ((measurable_unitBallCapIntegrand d s).indicator
      measurableSet_ball.compl).aestronglyMeasurable
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun (ε : ℝ) y ↦ (Metric.ball 0 ε)ᶜ.indicator (unitBallCapIntegrand d s) y)
    (unitBallCapIntegrand d s) (Eventually.of_forall hmeas_ind)
    (Eventually.of_forall fun ε ↦ Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ (Metric.ball (0 : Euc (d + 1)) ε)ᶜ
      · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (unitBallCapIntegrand_nonneg d s y)]
      · rw [Set.indicator_of_notMem hy, norm_zero]; exact unitBallCapIntegrand_nonneg d s y)
    hg_int (Eventually.of_forall fun y ↦ ?_)).congr' ?_
  · by_cases hy0 : y = 0
    · subst hy0; have h0 : unitBallCapIntegrand d s 0 = 0 :=
        Set.indicator_of_notMem (s := unitBallCapSet d) (fun h ↦ lt_irrefl (0 : ℝ) h.1) _
      rw [h0]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (Set.indicator_of_notMem (not_not.2 (Metric.mem_ball_self hε)) _).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 hy0)] with ε hε
      have hymem : y ∈ (Metric.ball (0 : Euc (d + 1)) ε)ᶜ := by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]; exact hε.2.le
      exact (Set.indicator_of_mem hymem (unitBallCapIntegrand d s)).symm
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact (heq ε hε).symm

/-- Existence and strict positivity of constant unnormalized nonlocal mean curvature on every
Euclidean ball of positive radius for `1 ≤ n` and $s \in (0, 1/2)$. -/
theorem exists_hasNonlocalMeanCurvatureUnnorm_ball {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ c₀ > 0, ∀ p ∈ frontier (Metric.ball c r),
      HasNonlocalMeanCurvatureUnnorm n s (Metric.ball c r) p c₀ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_hasNonlocalMeanCurvatureUnnorm_unitBallTangent d hs0 hs1
  let e₀ : Euc (d + 1) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hscaled : HasNonlocalMeanCurvatureUnnorm (d + 1) s (Metric.ball (-(r • e₀)) r) 0
      (r ^ (-(2 * s)) * κ) := by
    rw [hasNonlocalMeanCurvatureUnnorm_iff]
    have hsmul_ball : r • unitBallTangent d = Metric.ball (-(r • e₀)) r := by
      ext x; simp only [unitBallTangent, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne',
        Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [show x + r • e₀ = r • (r⁻¹ • x + e₀) by rw [smul_add, smul_inv_smul₀ hr.ne'],
          norm_smul, Real.norm_of_nonneg hr.le]; simpa using mul_lt_mul_of_pos_left h hr
      · rw [show r⁻¹ • x + e₀ = r⁻¹ • (x + r • e₀) by rw [smul_add, inv_smul_smul₀ hr.ne'],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        simpa [inv_mul_cancel₀ hr.ne'] using mul_lt_mul_of_pos_left h (inv_pos.2 hr)
    have ht0 : Tendsto (fun δ : ℝ ↦ r⁻¹ * δ) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun δ : ℝ ↦ r⁻¹ * δ) (𝓝 0) (𝓝 (r⁻¹ * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at hc; exact hc.mono_left nhdsWithin_le_nhds
    have htend_inv : Tendsto (fun δ : ℝ ↦ r⁻¹ * δ) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨ht0,
        eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ mul_pos (inv_pos.2 hr) hδ⟩
    refine ((hκ.comp htend_inv).const_mul (r ^ (-(2 * s)))).congr fun δ ↦ ?_
    dsimp only [Function.comp_apply]
    have hmul := nonlocalMeanCurvatureUnnormTrunc_smul s hr (unitBallTangent d) 0 (r⁻¹ * δ)
    rw [hsmul_ball, smul_zero, mul_inv_cancel_left₀ hr.ne'] at hmul; exact hmul.symm
  have htrans : HasNonlocalMeanCurvatureUnnorm (d + 1) s (Metric.ball c r) (c + r • e₀)
      (r ^ (-(2 * s)) * κ) := by
    let T : Euc (d + 1) ≃ᵢ Euc (d + 1) := IsometryEquiv.addRight (c + r • e₀)
    have himg : T '' Metric.ball (-(r • e₀)) r = Metric.ball c r := by
      rw [IsometryEquiv.image_ball]; congr 1; simp [T]
    have hp : T 0 = c + r • e₀ := by simp [T]
    rwa [← himg, ← hp, hasNonlocalMeanCurvatureUnnorm_isometry]
  refine ⟨r ^ (-(2 * s)) * κ, mul_pos (Real.rpow_pos_of_pos hr _) hκ_pos, fun p hp ↦ ?_⟩
  rw [frontier_ball c hr.ne'] at hp
  have hq : c + r • e₀ ∈ Metric.sphere c r := by simp [norm_smul, he₀_norm, abs_of_pos hr]
  exact htrans.congr fun ε ↦ nonlocalMeanCurvatureUnnormTrunc_ball_eq_of_mem_sphere s hq hp ε

/-- Existence and strict positivity of constant normalized nonlocal mean curvature on every
Euclidean ball of positive radius for `2 ≤ n` and $s \in (0, 1/2)$. -/
theorem exists_hasNonlocalMeanCurvature_ball {n : ℕ} (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ H₀ > 0, ∀ p ∈ frontier (Metric.ball c r),
      HasNonlocalMeanCurvature n s (Metric.ball c r) p H₀ := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_hasNonlocalMeanCurvatureUnnorm_ball (by omega) hs0 hs1 c hr
  exact ⟨(unitSphereArea (n - 2))⁻¹ * c₀,
    mul_pos (inv_pos.2 (unitSphereArea_pos (n - 2))) hc₀_pos,
    fun p hp ↦ (hc₀ p hp).const_mul (unitSphereArea (n - 2))⁻¹⟩

/-! ### Bounded open sets of class $C^{1,\gamma}$ and one-dimensional rigidity -/

/-- A bounded nonempty open set `Ω ⊆ ℝ^n` whose boundary `frontier Ω` is locally the regular
zero level set of a $C^{1,\gamma}$ defining function negative inside `Ω`. -/
def IsC1HolderBoundedOpen (n : ℕ) (γ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 1 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0 ∧
        ∃ M ≥ 0, ∀ y ∈ U, ∀ z ∈ U, ‖gradient φ y - gradient φ z‖ ≤ M * ‖y - z‖ ^ γ

/-- Unfolding equivalence for `IsC1HolderBoundedOpen`. -/
lemma isC1HolderBoundedOpen_iff (n : ℕ) (γ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1HolderBoundedOpen n γ Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧
          ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
            ContDiffOn ℝ 1 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
            (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0 ∧
            ∃ M ≥ 0, ∀ y ∈ U, ∀ z ∈ U, ‖gradient φ y - gradient φ z‖ ≤ M * ‖y - z‖ ^ γ := by rfl

/-- The empty set is not a bounded nonempty $C^{1,\gamma}$ open set. -/
theorem not_isC1HolderBoundedOpen_empty (n : ℕ) (γ : ℝ) : ¬ IsC1HolderBoundedOpen n γ ∅ :=
  fun h ↦ Set.not_nonempty_empty h.2.2.1

private lemma ball_c1Holder_defining_fn {n : ℕ} (c : Euc n) {r γ : ℝ} (hr : 0 < r)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {x : Euc n} (hx : x ∈ frontier (Metric.ball c r))
    {U : Set (Euc n)} (hUsub : U ⊆ Metric.ball x 1) :
    ContDiffOn ℝ 1 (fun y ↦ ‖y - c‖ ^ 2 - r ^ 2) U ∧
      (∀ y ∈ U, y ∈ Metric.ball c r ↔ ‖y - c‖ ^ 2 - r ^ 2 < 0) ∧
      (∀ y ∈ U, y ∈ frontier (Metric.ball c r) ↔ ‖y - c‖ ^ 2 - r ^ 2 = 0) ∧
      gradient (fun y ↦ ‖y - c‖ ^ 2 - r ^ 2) x ≠ 0 ∧
      ∃ M ≥ 0, ∀ y ∈ U, ∀ z ∈ U,
        ‖gradient (fun w ↦ ‖w - c‖ ^ 2 - r ^ 2) y - gradient (fun w ↦ ‖w - c‖ ^ 2 - r ^ 2) z‖ ≤
          M * ‖y - z‖ ^ γ := by
  have hfr_eq : frontier (Metric.ball c r) = Metric.sphere c r := frontier_ball c hr.ne'
  have hnorm : ‖x - c‖ = r := by rwa [hfr_eq, Metric.mem_sphere, dist_eq_norm] at hx
  have hgrad : ∀ w : Euc n, gradient (fun y ↦ ‖y - c‖ ^ 2 - r ^ 2) w = (2 : ℝ) • (w - c) :=
    fun w ↦ (hasGradientAt_norm_sub_sq_sub c r w).gradient
  refine ⟨(((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).contDiffOn,
    fun y _ ↦ ?_, fun y _ ↦ ?_, ?_, 2 * (2 : ℝ) ^ (1 - γ), by positivity, fun y hy z hz ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, sub_lt_zero]
    exact ⟨fun _ ↦ by nlinarith [norm_nonneg (y - c)], fun _ ↦ by nlinarith [norm_nonneg (y - c)]⟩
  · rw [hfr_eq, Metric.mem_sphere, dist_eq_norm, sub_eq_zero]
    exact ⟨fun h ↦ by rw [h], fun _ ↦ by nlinarith [norm_nonneg (y - c)]⟩
  · rw [hgrad x]; intro h0
    linarith [show ‖x - c‖ = 0 by simp [(smul_eq_zero.mp h0).resolve_left two_ne_zero]]
  · rw [hgrad y, hgrad z, ← smul_sub, show (y - c) - (z - c) = y - z by abel, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    by_cases hyz : y = z
    · simp [hyz, Real.zero_rpow hγ.1.ne']
    · have hpos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
      have hle2 : ‖y - z‖ ≤ 2 := by
        rw [← dist_eq_norm]; have htri := dist_triangle y x z; rw [dist_comm x z] at htri
        linarith [Metric.mem_ball.mp (hUsub hy), Metric.mem_ball.mp (hUsub hz)]
      have hpow : ‖y - z‖ ^ (1 - γ) ≤ (2 : ℝ) ^ (1 - γ) :=
        Real.rpow_le_rpow hpos.le hle2 (sub_nonneg.mpr hγ.2.le)
      calc 2 * ‖y - z‖ = 2 * ‖y - z‖ ^ (1 - γ) * ‖y - z‖ ^ γ := by
            rw [mul_assoc, ← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        _ ≤ 2 * (2 : ℝ) ^ (1 - γ) * ‖y - z‖ ^ γ := by gcongr

/-- Every open Euclidean ball of positive radius is a $C^{1,\gamma}$ bounded open set for every
$\gamma \in (0, 1)$. -/
theorem isC1HolderBoundedOpen_ball (n : ℕ) (c : EuclideanSpace ℝ (Fin n))
    {r γ : ℝ} (hr : 0 < r) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    IsC1HolderBoundedOpen n γ (Metric.ball c r) :=
  ⟨Metric.isOpen_ball, Metric.isBounded_ball, Metric.nonempty_ball.mpr hr,
    fun x hx ↦ ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
      fun y ↦ ‖y - c‖ ^ 2 - r ^ 2, ball_c1Holder_defining_fn c hr hγ hx Subset.rfl⟩⟩

/-- The disjoint union of two open Euclidean balls of equal positive radius is a $C^{1,\gamma}$
bounded open set for every $\gamma \in (0, 1)$. -/
theorem isC1HolderBoundedOpen_two_disjoint_balls {n : ℕ} {r γ : ℝ} (hr : 0 < r)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hsep : 2 * r < dist c₁ c₂) :
    IsC1HolderBoundedOpen n γ (Metric.ball c₁ r ∪ Metric.ball c₂ r) := by
  have hfront := frontier_two_disjoint_balls hr hsep; set δ : ℝ := min 1 ((dist c₁ c₂ - 2 * r) / 2)
  have hδpos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδle1 : δ ≤ 1 := min_le_left _ _
  have hδle2 : δ ≤ (dist c₁ c₂ - 2 * r) / 2 := min_le_right _ _
  have hbranch : ∀ (a b : Euc n), δ ≤ (dist a b - 2 * r) / 2 →
      ∀ x ∈ Metric.sphere a r, ∃ U, IsOpen U ∧ x ∈ U ∧
        ∃ φ : Euc n → ℝ, ContDiffOn ℝ 1 φ U ∧
          (∀ y ∈ U, y ∈ Metric.ball a r ∪ Metric.ball b r ↔ φ y < 0) ∧
          (∀ y ∈ U, y ∈ Metric.sphere a r ∪ Metric.sphere b r ↔ φ y = 0) ∧ gradient φ x ≠ 0 ∧
          ∃ M ≥ 0, ∀ y ∈ U, ∀ z ∈ U, ‖gradient φ y - gradient φ z‖ ≤ M * ‖y - z‖ ^ γ := by
    intro a b hδab x hx
    have hnob : ∀ y ∈ Metric.ball x δ, y ∉ Metric.closedBall b r := fun y hy hby ↦ by
      have htri1 := dist_triangle a x y; have htri2 := dist_triangle a y b
      rw [dist_comm a x, dist_comm x y] at htri1
      linarith [Metric.mem_sphere.mp hx, Metric.mem_ball.mp hy, Metric.mem_closedBall.mp hby]
    have hdef := ball_c1Holder_defining_fn a hr hγ (frontier_ball a hr.ne' ▸ hx)
      (Metric.ball_subset_ball hδle1)
    refine ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδpos,
      fun y ↦ ‖y - a‖ ^ 2 - r ^ 2, hdef.1, fun y hy ↦ ?_, fun y hy ↦ ?_, hdef.2.2.2⟩
    · rw [← hdef.2.1 y hy]
      exact ⟨fun h ↦ h.elim id fun h2 ↦ absurd (Metric.ball_subset_closedBall h2) (hnob y hy),
        Or.inl⟩
    · rw [← hdef.2.2.1 y hy, frontier_ball a hr.ne']
      exact ⟨fun h ↦ h.elim id fun h2 ↦ absurd (Metric.sphere_subset_closedBall h2) (hnob y hy),
        Or.inl⟩
  refine ⟨isOpen_ball.union isOpen_ball, isBounded_ball.union isBounded_ball,
    ⟨c₁, Or.inl (Metric.mem_ball_self hr)⟩, fun x hx ↦ ?_⟩
  rw [hfront] at hx; rcases hx with hx₁ | hx₂
  · simpa only [hfront] using hbranch c₁ c₂ hδle2 x hx₁
  · have hδ21 : δ ≤ (dist c₂ c₁ - 2 * r) / 2 := by rwa [dist_comm]
    simpa only [hfront, union_comm] using hbranch c₂ c₁ hδ21 x hx₂

/-- For `2 ≤ n` and $s \in (0, 1/2)$, the disjoint union of two open balls of equal radius is a
bounded open $C^{1,2s}$ set, yet never admits constant normalized nonlocal mean curvature on its
boundary. -/
theorem two_disjoint_balls_isC1HolderBoundedOpen_and_not_const_nonlocal {n : ℕ} (hn : 2 ≤ n)
    {s r : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (hr : 0 < r)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hsep : 2 * r < dist c₁ c₂) :
    IsC1HolderBoundedOpen n (2 * s) (Metric.ball c₁ r ∪ Metric.ball c₂ r) ∧
      ¬ ∃ H₀ : ℝ, ∀ p ∈ frontier (Metric.ball c₁ r ∪ Metric.ball c₂ r),
        HasNonlocalMeanCurvature n s (Metric.ball c₁ r ∪ Metric.ball c₂ r) p H₀ :=
  ⟨isC1HolderBoundedOpen_two_disjoint_balls hr ⟨by linarith, by linarith⟩ hsep,
    not_constant_nonlocalMeanCurvature_two_disjoint_balls hn hs0 hr hsep⟩

/-- In every dimension `1 ≤ n` and for $s \in (0, 1/2)$, the disjoint union of two open balls of
equal radius is $C^{1,2s}$-regular yet never admits constant unnormalized nonlocal mean curvature
on its boundary. -/
theorem two_disjoint_balls_isC1HolderBoundedOpen_and_not_const_nonlocalUnnorm {n : ℕ}
    (hn : 1 ≤ n) {s r : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (hr : 0 < r)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hsep : 2 * r < dist c₁ c₂) :
    IsC1HolderBoundedOpen n (2 * s) (Metric.ball c₁ r ∪ Metric.ball c₂ r) ∧
      ¬ ∃ H₀ : ℝ, ∀ p ∈ frontier (Metric.ball c₁ r ∪ Metric.ball c₂ r),
        HasNonlocalMeanCurvatureUnnorm n s (Metric.ball c₁ r ∪ Metric.ball c₂ r) p H₀ :=
  ⟨isC1HolderBoundedOpen_two_disjoint_balls hr ⟨by linarith, by linarith⟩ hsep,
    not_constant_nonlocalMeanCurvatureUnnorm_two_disjoint_balls hn hs0 hr hsep⟩

private noncomputable def euc1IsometryEquiv : Euc 1 ≃ᵢ ℝ :=
  { toFun := fun x ↦ x 0, invFun := fun t ↦ EuclideanSpace.single 0 t
    left_inv := fun x ↦ by ext i; rw [Fin.eq_zero i]; simp, right_inv := fun t ↦ by simp
    isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm,
        show x - y = EuclideanSpace.single 0 (x 0 - y 0) by ext i; rw [Fin.eq_zero i]; simp,
        PiLp.norm_single] }

private lemma euc1_norm_eq_abs (v : Euc 1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma mem_frontier_of_mem_frontier_euc1_image {Ω : Set (Euc 1)} {p : ℝ}
    (hp : p ∈ frontier (euc1IsometryEquiv '' Ω)) : euc1IsometryEquiv.symm p ∈ frontier Ω := by
  rcases (by simpa using (euc1IsometryEquiv.toHomeomorph.image_frontier Ω).symm :
    frontier (euc1IsometryEquiv '' Ω) = euc1IsometryEquiv '' frontier Ω) ▸ hp with ⟨x, hx, rfl⟩
  simpa using hx

private lemma c1Holder_dim_one_frontier_dichotomy {γ : ℝ} (hγ : 0 < γ)
    {Ω : Set (Euc 1)} (hΩ : IsC1HolderBoundedOpen 1 γ Ω)
    {p : ℝ} (hp : p ∈ frontier (euc1IsometryEquiv '' Ω)) :
    ∃ δ > 0, (Disjoint (Set.Ioo (p - δ) p) (euc1IsometryEquiv '' Ω) ∧
        Set.Ioo p (p + δ) ⊆ euc1IsometryEquiv '' Ω) ∨
      (Set.Ioo (p - δ) p ⊆ euc1IsometryEquiv '' Ω ∧
        Disjoint (Set.Ioo p (p + δ)) (euc1IsometryEquiv '' Ω)) := by
  let e := euc1IsometryEquiv; have hp_fr := mem_frontier_of_mem_frontier_euc1_image hp
  rcases (isC1HolderBoundedOpen_iff 1 γ Ω).mp hΩ with ⟨_, _, _, hreg⟩
  rcases hreg (e.symm p) hp_fr with ⟨U, hU, hpU, φ, hφcd, hφΩ, hφfr, hg_ne, M, hM, hhold⟩
  let g₀ : ℝ := gradient φ (e.symm p) 0
  have hg₀_abs : 0 < |g₀| := by rw [← euc1_norm_eq_abs]; exact norm_pos_iff.mpr hg_ne
  rcases Metric.isOpen_iff.mp hU (e.symm p) hpU with ⟨δU, hδU, hballU⟩
  let δ₁ : ℝ := (|g₀| / (2 * (M + 1))) ^ (1 / γ); let δ : ℝ := min δU δ₁
  have hδ : 0 < δ := lt_min hδU (Real.rpow_pos_of_pos (by positivity) _)
  let ψ : ℝ → ℝ := fun t ↦ φ (e.symm t)
  have hψp : ψ p = 0 := (hφfr (e.symm p) hpU).mp hp_fr
  have hmemU : ∀ t ∈ Set.Ioo (p - δ) (p + δ), e.symm t ∈ U := fun t ht ↦ hballU <| by
    rw [Metric.mem_ball, e.symm.dist_eq, Real.dist_eq]
    exact (abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_le (min_le_left _ _)
  have hmemI : ∀ t ∈ Set.Ioo (p - δ) (p + δ), t ∈ e '' Ω ↔ ψ t < 0 := fun t ht ↦ by
    rw [← e.symm.injective.mem_set_image,
      show e.symm '' (e '' Ω) = Ω from by rw [Set.image_image]; simp]
    exact hφΩ (e.symm t) (hmemU t ht)
  have hdψ : ∀ t ∈ Set.Ioo (p - δ) (p + δ), HasDerivAt ψ (gradient φ (e.symm t) 0) t :=
    fun t ht ↦ by
      have hfdφ := hasGradientAt_iff_hasFDerivAt.mp
        ((hφcd.contDiffAt (hU.mem_nhds (hmemU t ht))).differentiableAt one_ne_zero).hasGradientAt
      have hde : HasDerivAt e.symm (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t :=
        (((hasDerivAt_id t).smul_const _).congr_deriv (one_smul ℝ _)).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by
            change EuclideanSpace.single 0 u = u • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
            ext i; rw [Fin.eq_zero i]; simp)
      refine (hfdφ.comp_hasDerivAt t hde).congr_deriv ?_
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right,
        one_mul, starRingEnd_apply, star_trivial]
  have hclose : ∀ t ∈ Set.Ioo (p - δ) (p + δ), |gradient φ (e.symm t) 0 - g₀| < |g₀| :=
    fun t ht ↦ by
      by_cases htp : t = p
      · simp [htp, g₀, hg₀_abs]
      · have habs_pos : 0 < |t - p| := abs_pos.mpr (sub_ne_zero.mpr htp)
        have hpow_lt : |t - p| ^ γ < |g₀| / (2 * (M + 1)) := by
          have habs_lt : |t - p| < δ₁ := (abs_sub_lt_iff.mpr
            ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_le (min_le_right _ _)
          calc |t - p| ^ γ < δ₁ ^ γ := Real.rpow_lt_rpow habs_pos.le habs_lt hγ
            _ = |g₀| / (2 * (M + 1)) := by
              dsimp [δ₁]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne',
                Real.rpow_one]
        have hb := hhold (e.symm t) (hmemU t ht) (e.symm p) hpU
        rw [show ‖e.symm t - e.symm p‖ = |t - p| from by
              rw [← dist_eq_norm, e.symm.dist_eq, Real.dist_eq],
          show ‖gradient φ (e.symm t) - gradient φ (e.symm p)‖ =
            |gradient φ (e.symm t) 0 - g₀| from euc1_norm_eq_abs _] at hb
        calc |gradient φ (e.symm t) 0 - g₀| ≤ (M + 1) * |t - p| ^ γ := by
              nlinarith [Real.rpow_pos_of_pos habs_pos γ]
          _ < (M + 1) * (|g₀| / (2 * (M + 1))) := mul_lt_mul_of_pos_left hpow_lt (by positivity)
          _ = |g₀| / 2 := by field_simp
          _ < |g₀| := half_lt_self hg₀_abs
  have hψ_cont : ContinuousOn ψ (Set.Ioo (p - δ) (p + δ)) :=
    fun t ht ↦ (hdψ t ht).continuousAt.continuousWithinAt
  have hgp : p ∈ Set.Ioo (p - δ) (p + δ) := ⟨by linarith, by linarith⟩
  refine ⟨δ, hδ, ?_⟩
  rcases lt_or_gt_of_ne (abs_pos.mp hg₀_abs) with hg_neg | hg_pos
  · left
    have hanti : StrictAntiOn ψ (Set.Ioo (p - δ) (p + δ)) :=
      strictAntiOn_of_deriv_neg (convex_Ioo _ _) hψ_cont fun t ht ↦ by
        rw [isOpen_Ioo.interior_eq] at ht; rw [(hdψ t ht).deriv]
        have hc := (abs_lt.mp (hclose t ht)).2; rw [abs_of_neg hg_neg] at hc; linarith
    refine ⟨Set.disjoint_left.mpr fun t ht htI ↦ ?_, fun t ht ↦
      (hmemI t ⟨by linarith [ht.1], ht.2⟩).mpr (hψp ▸ hanti hgp ⟨by linarith [ht.1], ht.2⟩ ht.1)⟩
    exact not_lt_of_gt (hψp ▸ hanti ⟨ht.1, by linarith [ht.2]⟩ hgp ht.2)
      ((hmemI t ⟨ht.1, by linarith [ht.2]⟩).mp htI)
  · right
    have hmono : StrictMonoOn ψ (Set.Ioo (p - δ) (p + δ)) :=
      strictMonoOn_of_deriv_pos (convex_Ioo _ _) hψ_cont fun t ht ↦ by
        rw [isOpen_Ioo.interior_eq] at ht; rw [(hdψ t ht).deriv]
        have hc := (abs_lt.mp (hclose t ht)).1; rw [abs_of_pos hg_pos] at hc; linarith
    refine ⟨fun t ht ↦ (hmemI t ⟨ht.1, by linarith [ht.2]⟩).mpr
      (hψp ▸ hmono ⟨ht.1, by linarith [ht.2]⟩ hgp ht.2), Set.disjoint_left.mpr fun t ht htI ↦ ?_⟩
    exact not_lt_of_gt (hψp ▸ hmono hgp ⟨by linarith [ht.1], ht.2⟩ ht.1)
      ((hmemI t ⟨by linarith [ht.1], ht.2⟩).mp htI)

/-- One-dimensional unnormalized nonlocal Alexandrov rigidity without connectedness: for every
$s > 0$ and $\gamma > 0$, every $C^{1,\gamma}$ bounded nonempty open subset $\Omega \subseteq
\mathbb{R}^1$ whose unnormalized nonlocal mean curvature is constant on $\partial\Omega$ is a
single open Euclidean ball (interval) of positive radius. -/
theorem nonlocal_alexandrov_unnorm_dim_one {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsC1HolderBoundedOpen 1 γ Ω)
    (hconst : ∃ c₀ : ℝ, ∀ p ∈ frontier Ω, HasNonlocalMeanCurvatureUnnorm 1 s Ω p c₀) :
    ∃ (c : EuclideanSpace ℝ (Fin 1)) (r : ℝ), 0 < r ∧ Ω = Metric.ball c r := by
  let e := euc1IsometryEquiv
  rcases (isC1HolderBoundedOpen_iff 1 γ Ω).mp hΩ with ⟨hopen, hbdd, hne, _⟩
  let I : Set ℝ := e '' Ω; have hneI : I.Nonempty := hne.image e
  have hopenI : IsOpen I := e.toHomeomorph.isOpenMap Ω hopen
  have hbddI : Bornology.IsBounded I := e.isometry.lipschitzWith.isBounded_image hbdd
  set a : ℝ := sInf I; set b : ℝ := sSup I
  have hnot_a : a ∉ I := fun ha ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopenI a ha
    linarith [csInf_le hbddI.bddBelow (hball (by
      rw [Metric.mem_ball, Real.dist_eq, show a - δ / 2 - a = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ)]; linarith) : a - δ / 2 ∈ I)]
  have ha_fr : a ∈ frontier I := ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨u, huI, hua⟩ := exists_lt_of_csInf_lt hneI (by linarith : a < a + ε)
    exact ⟨u, huI, by rw [Real.dist_eq, abs_of_nonpos (by linarith [csInf_le hbddI.bddBelow huI])]
                      linarith⟩, by rwa [hopenI.interior_eq]⟩
  rcases c1Holder_dim_one_frontier_dichotomy hγ hΩ ha_fr with ⟨δ₀, hδ₀, ha_left | ha_right⟩
  swap
  · linarith [csInf_le hbddI.bddBelow (ha_right.1 ⟨by linarith, by linarith⟩ : a - δ₀ / 2 ∈ I)]
  let S : Set ℝ := {t : ℝ | a ≤ t ∧ Set.Ioo a t ⊆ I}
  have hmem₀ : a + δ₀ ∈ S := ⟨by linarith, ha_left.2⟩; have hS_ne : S.Nonempty := ⟨_, hmem₀⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht ↦ by
    by_contra hgt; push Not at hgt; obtain ⟨x₀, hx₀⟩ := hneI
    have hab : a ≤ b := (csInf_le hbddI.bddBelow hx₀).trans (le_csSup hbddI.bddAbove hx₀)
    linarith [le_csSup hbddI.bddAbove (ht.2 ⟨by linarith, by linarith⟩ : (b + t) / 2 ∈ I)]⟩
  set b₁ : ℝ := sSup S
  have hab₁ : a < b₁ := (by linarith : a < a + δ₀).trans_le (le_csSup hS_bdd hmem₀)
  have hIoo_sub : Set.Ioo a b₁ ⊆ I := fun t ht ↦ by
    obtain ⟨u, huS, htu⟩ := (lt_csSup_iff hS_bdd hS_ne).mp ht.2; exact huS.2 ⟨ht.1, htu⟩
  have hnot_b₁ : b₁ ∉ I := fun hb₁ ↦ by
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hopenI b₁ hb₁
    have hmemS : b₁ + η / 2 ∈ S := ⟨by linarith, fun y hy ↦ (lt_or_ge y b₁).elim
      (fun h ↦ hIoo_sub ⟨hy.1, h⟩) (fun h ↦ hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hy.2]))⟩
    linarith [le_csSup hS_bdd hmemS]
  have hb₁_fr : b₁ ∈ frontier I := ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ by
    let r : ℝ := min ε (b₁ - a) / 2; have hr : 0 < r := half_pos (lt_min hε (by linarith))
    refine ⟨b₁ - r, hIoo_sub ⟨by dsimp [r]; linarith [min_le_right ε (b₁ - a)], by linarith⟩, ?_⟩
    rw [Real.dist_eq, show b₁ - (b₁ - r) = r by ring, abs_of_pos hr]
    dsimp [r]; linarith [min_le_left ε (b₁ - a)], by rwa [hopenI.interior_eq]⟩
  let c₁ : Euc 1 := e.symm ((a + b₁) / 2); let r₁ : ℝ := (b₁ - a) / 2
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
  have hJ_ball : e.symm '' Set.Ioo a b₁ = Metric.ball c₁ r₁ := by
    ext x; rw [show (x ∈ e.symm '' Set.Ioo a b₁) ↔ e x ∈ Set.Ioo a b₁ from
      ⟨fun ⟨t, ht, h⟩ ↦ h ▸ by simpa using ht, fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩,
      Set.mem_Ioo, Metric.mem_ball, ← e.dist_eq, e.apply_symm_apply, Real.dist_eq,
      abs_sub_lt_iff]; dsimp [r₁]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  let R : Set ℝ := I \ Set.Ioo a b₁
  by_cases hR_emp : R = ∅
  · refine ⟨c₁, r₁, hr₁, ?_⟩
    rw [← hJ_ball, ← Subset.antisymm (Set.sdiff_eq_empty.mp hR_emp) hIoo_sub, Set.image_image]; simp
  · exfalso; have hR_ne : R.Nonempty := Set.nonempty_iff_ne_empty.mpr hR_emp
    have hR_eq_Icc : R = I \ Set.Icc a b₁ := by
      ext t; simp only [R, Set.mem_sdiff, Set.mem_Ioo, Set.mem_Icc]
      exact ⟨fun ⟨htI, hn⟩ ↦ ⟨htI, fun ⟨h1, h2⟩ ↦ hn ⟨lt_of_le_of_ne h1 fun h ↦ hnot_a (h ▸ htI),
          lt_of_le_of_ne h2 fun h ↦ hnot_b₁ (h.symm ▸ htI)⟩⟩,
        fun ⟨htI, hn⟩ ↦ ⟨htI, fun ⟨h1, h2⟩ ↦ hn ⟨h1.le, h2.le⟩⟩⟩
    have hR_open : IsOpen R := hR_eq_Icc ▸ hopenI.sdiff isClosed_Icc
    rcases c1Holder_dim_one_frontier_dichotomy hγ hΩ hb₁_fr with ⟨δ₁, hδ₁, hb_left | hb_right⟩
    · have hm_pos : 0 < min δ₁ (b₁ - a) / 2 := half_pos (lt_min hδ₁ (by linarith))
      have hpt : b₁ - min δ₁ (b₁ - a) / 2 ∈ Set.Ioo (b₁ - δ₁) b₁ :=
        ⟨by linarith [min_le_left δ₁ (b₁ - a)], by linarith⟩
      exact Set.disjoint_left.mp hb_left.1 hpt
        (hIoo_sub ⟨by linarith [min_le_right δ₁ (b₁ - a)], by linarith⟩)
    · have hR_lower : ∀ t ∈ R, b₁ + δ₁ ≤ t := fun t ht ↦ by
        rw [hR_eq_Icc] at ht
        have hb₁t : b₁ < t := lt_of_not_ge fun hle ↦ ht.2 ⟨csInf_le hbddI.bddBelow ht.1, hle⟩
        by_contra hlt; push Not at hlt; exact Set.disjoint_left.mp hb_right.2 ⟨hb₁t, hlt⟩ ht.1
      let p_a : Euc 1 := e.symm a; let p_b : Euc 1 := e.symm b₁; let K : Set (Euc 1) := e.symm '' R
      have hK_open : IsOpen K := e.symm.toHomeomorph.isOpenMap R hR_open
      have hp_a_sph : p_a ∈ Metric.sphere c₁ r₁ := by
        rw [Metric.mem_sphere, e.symm.dist_eq, Real.dist_eq,
          show a - (a + b₁) / 2 = -r₁ by dsimp [r₁]; ring, abs_neg, abs_of_pos hr₁]
      have hp_b_sph : p_b ∈ Metric.sphere c₁ r₁ := by
        rw [Metric.mem_sphere, e.symm.dist_eq, Real.dist_eq,
          show b₁ - (a + b₁) / 2 = r₁ by dsimp [r₁]; ring, abs_of_pos hr₁]
      have hΩ_union : Ω = Metric.ball c₁ r₁ ∪ K := by
        rw [← hJ_ball, ← Set.image_union, Set.union_sdiff_cancel hIoo_sub, Set.image_image]; simp
      have hdisj_JK : Disjoint (Metric.ball c₁ r₁) K := hJ_ball ▸
        disjoint_sdiff_self_right.image e.symm.injective.injOn (subset_univ _) (subset_univ _)
      have hK_dist : ∀ x ∈ K, δ₁ ≤ ‖x - p_b‖ ∧ ‖x - p_b‖ < ‖x - p_a‖ := by
        rintro _ ⟨t, htR, rfl⟩; have hbt := hR_lower t htR
        simp only [← dist_eq_norm, p_b, p_a, e.symm.dist_eq, Real.dist_eq,
          abs_of_pos (by linarith : 0 < t - b₁), abs_of_pos (by linarith : 0 < t - a)]
        exact ⟨by linarith, by linarith⟩
      have hsub_K : ∀ {ε : ℝ}, ε < δ₁ → K ⊆ (Metric.ball p_b ε)ᶜ ∧ K ⊆ (Metric.ball p_a ε)ᶜ :=
        fun hεδ ↦ ⟨fun x hx ↦ by rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
                                 exact hεδ.le.trans (hK_dist x hx).1,
          fun x hx ↦ by rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
                        linarith [(hK_dist x hx).1, (hK_dist x hx).2]⟩
      have hpos_pt : ∀ x ∈ K, 0 < 1 / ‖x - p_b‖ ^ (((1 : ℕ) : ℝ) + 2 * s) -
          1 / ‖x - p_a‖ ^ (((1 : ℕ) : ℝ) + 2 * s) := fun x hx ↦ by
        have hpos_b : 0 < ‖x - p_b‖ := hδ₁.trans_le (hK_dist x hx).1
        exact sub_pos.mpr (one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hpos_b _)
          (Real.rpow_lt_rpow hpos_b.le (hK_dist x hx).2 (by positivity)))
      set gap : ℝ := 2 * ∫ x in K, (1 / ‖x - p_b‖ ^ (((1 : ℕ) : ℝ) + 2 * s) -
        1 / ‖x - p_a‖ ^ (((1 : ℕ) : ℝ) + 2 * s))
      have hgap_pos : 0 < gap := by
        have ⟨hKb, hKa⟩ := hsub_K (half_lt_self hδ₁)
        have hint := ((integrableOn_inv_norm_rpow_compl_ball (by decide : 1 ≤ 1) hs (half_pos hδ₁)
          p_b).mono_set hKb).sub ((integrableOn_inv_norm_rpow_compl_ball (by decide : 1 ≤ 1) hs
          (half_pos hδ₁) p_a).mono_set hKa)
        refine mul_pos two_pos ((setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr
          ((hK_open.measure_pos volume (hR_ne.image e.symm)).trans_le
            (measure_mono fun x hx ↦ ⟨(hpos_pt x hx).ne', hx⟩)))
        filter_upwards [ae_restrict_mem hK_open.measurableSet] with x hx; exact (hpos_pt x hx).le
      rcases hconst with ⟨c₀, hc₀⟩
      have hta := (hasNonlocalMeanCurvatureUnnorm_iff 1 s Ω p_a c₀).mp
        (hc₀ p_a (mem_frontier_of_mem_frontier_euc1_image ha_fr))
      have htb := (hasNonlocalMeanCurvatureUnnorm_iff 1 s Ω p_b c₀).mp
        (hc₀ p_b (mem_frontier_of_mem_frontier_euc1_image hb₁_fr))
      have hev : (fun ε ↦ nonlocalMeanCurvatureUnnormTrunc 1 s Ω p_a ε -
          nonlocalMeanCurvatureUnnormTrunc 1 s Ω p_b ε) =ᶠ[𝓝[>] 0] fun _ ↦ gap := by
        filter_upwards [Ioo_mem_nhdsGT hδ₁] with ε ⟨hε, hεδ⟩
        have ⟨hKb, hKa⟩ := hsub_K hεδ; dsimp only [gap]
        rw [hΩ_union, nonlocalMeanCurvatureUnnormTrunc_union_eq (by decide) hs hε measurableSet_ball
            hK_open.measurableSet hdisj_JK hKa,
          nonlocalMeanCurvatureUnnormTrunc_union_eq (by decide) hs hε measurableSet_ball
            hK_open.measurableSet hdisj_JK hKb,
          nonlocalMeanCurvatureUnnormTrunc_ball_eq_of_mem_sphere s hp_a_sph hp_b_sph ε, integral_sub
            ((integrableOn_inv_norm_rpow_compl_ball (by decide : 1 ≤ 1) hs hε p_b).mono_set hKb)
            ((integrableOn_inv_norm_rpow_compl_ball (by decide : 1 ≤ 1) hs hε p_a).mono_set hKa)]
        ring
      linarith [tendsto_nhds_unique (hta.sub htb) (tendsto_const_nhds.congr' hev.symm)]

/-! ### Boundary divergence representation of nonlocal mean curvature -/

/-- For `1 ≤ m` (ambient dimension `m + 1 ≥ 2`), `s ∈ (0, 1/2)`, any $C^2$ bounded open set
$\Omega \subseteq \mathbb{R}^{m+1}$ with outward unit normal $\nu$, and any $p \in \partial\Omega$,
the boundary nonlocal mean curvature integrand
$x \mapsto \langle x - p, \nu(x) \rangle / \|x - p\|^{m + 1 + 2s}$ is integrable on
$\partial\Omega$ with respect to `Measure.euclideanHausdorffMeasure m`. -/
theorem integrableOn_nonlocalMeanCurvatureBoundary {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1 / 2) {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2BoundedOpen m Ω)
    {ν : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hν : IsOutwardUnitNormal Ω ν) {p : EuclideanSpace ℝ (Fin (m + 1))} (hp : p ∈ frontier Ω) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        inner ℝ (x - p) (ν x) / ‖x - p‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s))
      (frontier Ω) (Measure.euclideanHausdorffMeasure m) :=
  PaperLib.HypersurfaceRigidity.integrableOn_rieszBoundaryKernel_c2BoundedOpen hm hs0 hs1 hΩ hν hp

/-- Boundary divergence representation of the principal-value nonlocal mean curvature: for
`1 ≤ m` (ambient dimension `m + 1 ≥ 2`), `s ∈ (0, 1/2)`, any $C^2$ bounded open set
$\Omega \subseteq \mathbb{R}^{m+1}$ with outward unit normal $\nu$, and any $p \in \partial\Omega$,
the principal-value nonlocal mean curvature of $\Omega$ at $p$ exists and equals
`nonlocalMeanCurvatureBoundary (m + 1) s Ω ν p`. -/
theorem hasNonlocalMeanCurvature_nonlocalMeanCurvatureBoundary {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsC2BoundedOpen m Ω) {ν : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hν : IsOutwardUnitNormal Ω ν) {p : EuclideanSpace ℝ (Fin (m + 1))} (hp : p ∈ frontier Ω) :
    HasNonlocalMeanCurvature (m + 1) s Ω p (nonlocalMeanCurvatureBoundary (m + 1) s Ω ν p) := by
  rw [hasNonlocalMeanCurvature_iff]
  have hpv := PaperLib.HypersurfaceRigidity.tendsto_rieszPrincipalValue_boundary_c2BoundedOpen
    hm hs0 hs1 hΩ hν hp
  have ht := (hpv.congr (f₂ := nonlocalMeanCurvatureUnnormTrunc (m + 1) s Ω p) fun ε ↦ by
      rw [nonlocalMeanCurvatureUnnormTrunc_def]
      refine setIntegral_congr_fun measurableSet_ball.compl fun x _ ↦ ?_
      by_cases hx : x ∈ Ω <;> simp [signedIndicator, hx]
      norm_num).const_mul (unitSphereArea ((m + 1) - 2))⁻¹
  rw [nonlocalMeanCurvatureBoundary_def, mul_inv, mul_comm s⁻¹, mul_assoc, Nat.add_sub_cancel]
  exact ht.congr fun ε ↦ (nonlocalMeanCurvatureTrunc_def (m + 1) s Ω p ε).symm

/-- Equality between the principal-value nonlocal mean curvature `nonlocalMeanCurvature` and its
boundary integral representation `nonlocalMeanCurvatureBoundary` on every $C^2$ bounded open set in
dimension `m + 1 ≥ 2` for $s \in (0, 1/2)$. -/
theorem nonlocalMeanCurvature_eq_nonlocalMeanCurvatureBoundary {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsC2BoundedOpen m Ω) {ν : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hν : IsOutwardUnitNormal Ω ν) {p : EuclideanSpace ℝ (Fin (m + 1))} (hp : p ∈ frontier Ω) :
    nonlocalMeanCurvature (m + 1) s Ω p = nonlocalMeanCurvatureBoundary (m + 1) s Ω ν p :=
  HasNonlocalMeanCurvature.eq_nonlocalMeanCurvature
    (hasNonlocalMeanCurvature_nonlocalMeanCurvatureBoundary hm hs0 hs1 hΩ hν hp)

end HypersurfaceRigidity
