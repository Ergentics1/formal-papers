module

public import PaperLib.Topology.Circle.MapDegree
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

/-!
# Brezis–Nirenberg VMO Winding Degree on the Additive Circle

For a circle-valued map `f : AddCircle T → ℂ` (`‖f x‖ = 1` almost everywhere with respect to
the normalized Haar probability measure `haarAddCircle`) in Sarason's space
`TauCeti.MemVMO f haarAddCircle`, classical covering-space lifting is unavailable when `f` is
discontinuous. Following Brezis and Nirenberg (*Degree Theory and BMO; Part I: Compact Manifolds
without Boundaries*, Selecta Math. (N.S.) **1** (1995), 197–263), moving-ball Haar averages
`circleBallAvg T f r x = ⨍ y in Metric.ball x r, f y ∂haarAddCircle` form a jointly continuous
family on `AddCircle T × (0, ∞)` satisfying `|1 - ‖circleBallAvg T f r x‖| ≤ η_f(r)`. Once the
VMO modulus `η_f(r)` drops below `1 / 2`, `circleBallAvg T f r` avoids `0` everywhere and its
radial projection has a scale-independent topological winding degree `vmoDegree f : ℤ`.

## Main declarations

* `AddCircle.IsCircleValuedAE`, `AddCircle.haarAddCircle_ball_eq_ofReal`,
  `AddCircle.haarAddCircle_ball_eq_one_of_half_period_lt`,
  `AddCircle.haarAddCircle_sphere_eq_zero`: a.e. unit-modulus maps and Haar ball/sphere geometry.
* `AddCircle.circleBallAvg`, `AddCircle.continuousOn_circleBallAvg`,
  `AddCircle.continuous_circleBallAvg`,
  `AddCircle.enorm_one_sub_norm_circleBallAvg_le_vmoModulus`,
  `AddCircle.norm_circleBallAvg_pos_of_vmoModulus_lt`: moving-ball Haar averages, joint
  continuity, and VMO modulus lower bounds.
* `AddCircle.circleUnitProj`, `AddCircle.circleBallAvgCircleMap`, `AddCircle.circleMapDegree`,
  `AddCircle.sub_eq_circleMapDegree_mul_of_lift_Icc`, `AddCircle.circleMapDegree_eq_of_lift_Icc`:
  radial projection and continuous mapping degree on `AddCircle T`.
* `AddCircle.vmoDegree`, `AddCircle.vmoDegree_eq_circleMapDegree_of_vmoModulus_lt`,
  `AddCircle.vmoDegree_congr_ae`, `AddCircle.vmoDegree_eq_circleMapDegree_of_continuous`,
  `AddCircle.memVMO_mul_of_isCircleValuedAE`, `AddCircle.vmoDegree_mul`,
  `AddCircle.vmoDegree_star`, `AddCircle.vmoDegree_fourier_mul`: Brezis–Nirenberg VMO degree.
* `AddCircle.vmoDegree_eq_of_circleBallAvg_dist_lt`,
  `AddCircle.exists_vmoModulus_eLpNorm_vmoDegree_eq`: local constancy under `VMO + L^p`
  perturbations (`1 ≤ p < ∞`).
* `AddCircle.memVMO_fourier`, `AddCircle.vmoDegree_fourier`, `AddCircle.halfCircleStep`,
  `AddCircle.isCircleValuedAE_halfCircleStep`, `AddCircle.memBMO_halfCircleStep`,
  `AddCircle.not_memVMO_halfCircleStep`: Fourier character and BMO-not-VMO sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology ComplexConjugate unitInterval

namespace AddCircle

/-! ### Radial projection and Fourier characters into `Circle` -/

section CircleUnitProj

/-- Radial projection `z ↦ z / ‖z‖` from nonzero complex numbers onto the unit circle `Circle`. -/
def circleUnitProj (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)])⟩

/-- Definitional unfolding of `AddCircle.circleUnitProj`. -/
theorem circleUnitProj_def (z : ℂ) (hz : z ≠ 0) :
    circleUnitProj z hz = ⟨z / ‖z‖, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)])⟩ := by rfl

@[simp, grind =]
theorem coe_circleUnitProj (z : ℂ) (hz : z ≠ 0) : (circleUnitProj z hz : ℂ) = z / ‖z‖ := by rfl

@[simp]
theorem circleUnitProj_coe (u : Circle) : circleUnitProj (u : ℂ) u.coe_ne_zero = u := by
  ext; simp

/-- Radial projection onto `Circle` is multiplicative on nonzero complex numbers. -/
theorem circleUnitProj_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    circleUnitProj (z * w) (mul_ne_zero hz hw) = circleUnitProj z hz * circleUnitProj w hw := by
  ext
  simp only [coe_circleUnitProj, Circle.coe_mul, norm_mul, Complex.ofReal_mul]
  exact mul_div_mul_comm z w (‖z‖ : ℂ) (‖w‖ : ℂ)

/-- Radial projection sends complex conjugation to inversion in `Circle`. -/
theorem circleUnitProj_conj {z : ℂ} (hz : z ≠ 0) :
    circleUnitProj (conj z) ((map_ne_zero (starRingEnd ℂ)).mpr hz) = (circleUnitProj z hz)⁻¹ := by
  ext
  rw [coe_circleUnitProj, Circle.coe_inv_eq_conj, coe_circleUnitProj, RCLike.norm_conj, map_div₀,
    Complex.conj_ofReal]

/-- Radial projection of a continuous nowhere-vanishing complex map is continuous. -/
theorem continuous_circleUnitProj_comp {X : Type*} [TopologicalSpace X] {g : X → ℂ}
    (hg : Continuous g) (hne : ∀ x, g x ≠ 0) :
    Continuous (fun x ↦ circleUnitProj (g x) (hne x)) :=
  Continuous.subtype_mk
    (hg.div (Complex.continuous_ofReal.comp hg.norm) fun x ↦
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne x))) _

end CircleUnitProj

section FourierCircle

variable {T : ℝ}

/-- The `n`-th Fourier character `x ↦ toCircle (n • x)` as a bundled continuous map into `Circle`.
-/
def fourierCircle (n : ℤ) : C(AddCircle T, Circle) :=
  ⟨fun x ↦ toCircle (n • x), continuous_toCircle.comp (continuous_zsmul n)⟩

/-- Definitional unfolding of `AddCircle.fourierCircle`. -/
theorem fourierCircle_def (n : ℤ) :
    fourierCircle (T := T) n =
      ⟨fun x ↦ toCircle (n • x), continuous_toCircle.comp (continuous_zsmul n)⟩ := by rfl

@[simp, grind =]
theorem fourierCircle_apply (n : ℤ) (x : AddCircle T) : fourierCircle n x = toCircle (n • x) := by
  rfl

/-- Evaluating `AddCircle.fourierCircle n` in `ℂ` agrees with `AddCircle.fourier n`. -/
theorem coe_fourierCircle_apply (n : ℤ) (x : AddCircle T) :
    (fourierCircle n x : ℂ) = fourier n x := by rfl

end FourierCircle

/-! ### Circle-valued a.e. maps and exact Haar ball geometry on `AddCircle T` -/

section VmoDegreeTheory

variable {T : ℝ} [hT : Fact (0 < T)]

private theorem ofReal_one_div_two : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private theorem ofReal_one_div_four : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

variable (T) in
/-- A complex-valued map `f : AddCircle T → ℂ` is **circle-valued almost everywhere** if
`‖f x‖ = 1` for `haarAddCircle`-almost every `x : AddCircle T`. -/
def IsCircleValuedAE (f : AddCircle T → ℂ) : Prop :=
  ∀ᵐ x ∂haarAddCircle, ‖f x‖ = 1

variable (T) in
/-- Definitional unfolding of `AddCircle.IsCircleValuedAE`. -/
theorem isCircleValuedAE_def (f : AddCircle T → ℂ) :
    IsCircleValuedAE T f = (∀ᵐ x ∂haarAddCircle, ‖f x‖ = 1) := by rfl

@[simp, grind =]
theorem isCircleValuedAE_iff {f : AddCircle T → ℂ} :
    IsCircleValuedAE T f ↔ ∀ᵐ x ∂haarAddCircle, ‖f x‖ = 1 := Iff.rfl

/-- `IsCircleValuedAE` transfers along `haarAddCircle`-almost everywhere equality. -/
theorem IsCircleValuedAE.congr_ae {f g : AddCircle T → ℂ} (hf : IsCircleValuedAE T f)
    (hfg : f =ᵐ[haarAddCircle] g) : IsCircleValuedAE T g :=
  (hf.and hfg).mono fun _ ⟨hx, hxy⟩ ↦ hxy ▸ hx

/-- Almost everywhere equal maps on `AddCircle T` are simultaneously circle-valued a.e. -/
theorem isCircleValuedAE_congr_ae {f g : AddCircle T → ℂ} (hfg : f =ᵐ[haarAddCircle] g) :
    IsCircleValuedAE T f ↔ IsCircleValuedAE T g :=
  ⟨fun hf ↦ hf.congr_ae hfg, fun hg ↦ hg.congr_ae hfg.symm⟩

/-- The constant `1` map on `AddCircle T` is circle-valued almost everywhere. -/
theorem isCircleValuedAE_one : IsCircleValuedAE T (1 : AddCircle T → ℂ) :=
  ae_of_all _ fun _ ↦ norm_one

/-- Every constant map taking values in `Circle` is circle-valued almost everywhere. -/
theorem isCircleValuedAE_const (u : Circle) :
    IsCircleValuedAE T (fun _ : AddCircle T ↦ (u : ℂ)) :=
  ae_of_all _ fun _ ↦ Circle.norm_coe u

/-- A constant map `AddCircle T → ℂ` is circle-valued a.e. iff its value has norm `1`. -/
theorem isCircleValuedAE_const_iff {c : ℂ} :
    IsCircleValuedAE T (fun _ : AddCircle T ↦ c) ↔ ‖c‖ = 1 := by
  rw [isCircleValuedAE_iff, eventually_const]

/-- Pointwise multiplication preserves `IsCircleValuedAE`. -/
theorem IsCircleValuedAE.mul {f g : AddCircle T → ℂ} (hf : IsCircleValuedAE T f)
    (hg : IsCircleValuedAE T g) : IsCircleValuedAE T (f * g) :=
  (hf.and hg).mono fun _ ⟨hfx, hgx⟩ ↦ by simp [Pi.mul_apply, hfx, hgx]

/-- Pointwise complex conjugation (`star`) preserves `IsCircleValuedAE`. -/
theorem IsCircleValuedAE.star {f : AddCircle T → ℂ} (hf : IsCircleValuedAE T f) :
    IsCircleValuedAE T (star f) :=
  hf.mono fun _ hx ↦ by simpa [Pi.star_apply] using hx

/-- Pointwise complex conjugation (`star`) preserves and reflects `IsCircleValuedAE`. -/
theorem isCircleValuedAE_star_iff {f : AddCircle T → ℂ} :
    IsCircleValuedAE T (star f) ↔ IsCircleValuedAE T f :=
  ⟨fun h ↦ by simpa using h.star, IsCircleValuedAE.star⟩

/-- Pointwise inversion preserves `IsCircleValuedAE`. -/
theorem IsCircleValuedAE.inv {f : AddCircle T → ℂ} (hf : IsCircleValuedAE T f) :
    IsCircleValuedAE T f⁻¹ :=
  hf.mono fun _ hx ↦ by simp [Pi.inv_apply, hx]

/-- Pointwise division preserves `IsCircleValuedAE`. -/
theorem IsCircleValuedAE.div {f g : AddCircle T → ℂ} (hf : IsCircleValuedAE T f)
    (hg : IsCircleValuedAE T g) : IsCircleValuedAE T (f / g) :=
  (hf.and hg).mono fun _ ⟨hfx, hgx⟩ ↦ by simp [Pi.div_apply, hfx, hgx]

/-- Every Fourier character `fourier n` is circle-valued almost everywhere. -/
theorem isCircleValuedAE_fourier (n : ℤ) :
    IsCircleValuedAE T (fun x : AddCircle T ↦ fourier n x) :=
  ae_of_all _ fun _ ↦ Circle.norm_coe _

/-- Any function into `Circle` coerced to `ℂ` is circle-valued almost everywhere. -/
theorem isCircleValuedAE_coe_circle (g : AddCircle T → Circle) :
    IsCircleValuedAE T (fun x ↦ (g x : ℂ)) :=
  ae_of_all _ fun x ↦ Circle.norm_coe (g x)

/-- Any continuous map `C(AddCircle T, Circle)` coerced to `ℂ` is circle-valued a.e. -/
theorem isCircleValuedAE_continuousMap (f : C(AddCircle T, Circle)) :
    IsCircleValuedAE T (fun x ↦ (f x : ℂ)) :=
  isCircleValuedAE_coe_circle f

/-- Every a.e. strongly measurable circle-valued map on `AddCircle T` belongs to `L^∞`. -/
theorem IsCircleValuedAE.memLp_top {f : AddCircle T → ℂ} (hf : IsCircleValuedAE T f)
    (hmeas : AEStronglyMeasurable f haarAddCircle) : MemLp f ∞ haarAddCircle :=
  memLp_top_of_bound hmeas 1 (hf.mono fun _ hx ↦ hx.le)

/-- Every a.e. strongly measurable circle-valued map on `AddCircle T` is `haarAddCircle`-integrable.
-/
theorem IsCircleValuedAE.integrable {f : AddCircle T → ℂ} (hf : IsCircleValuedAE T f)
    (hmeas : AEStronglyMeasurable f haarAddCircle) : Integrable f haarAddCircle :=
  (hf.memLp_top hmeas).integrable le_top

/-- Every a.e. strongly measurable circle-valued map on `AddCircle T` belongs to `MemBMO`. -/
theorem IsCircleValuedAE.memBMO {f : AddCircle T → ℂ} (hf : IsCircleValuedAE T f)
    (hmeas : AEStronglyMeasurable f haarAddCircle) : TauCeti.MemBMO f haarAddCircle :=
  (hf.memLp_top hmeas).memBMO

/-- Because `AddCircle T` is compact, every `MemBMO` map is `haarAddCircle`-integrable. -/
theorem integrable_of_memBMO {f : AddCircle T → ℂ} (hf : TauCeti.MemBMO f haarAddCircle) :
    Integrable f haarAddCircle :=
  integrableOn_univ.mp (hf.locallyIntegrable.integrableOn_isCompact isCompact_univ)

/-- For any `f` in `VMO` on `AddCircle T` and `0 < ε`, there exists `r > 0` with
`TauCeti.vmoModulus f haarAddCircle r < ε`. -/
theorem exists_pos_vmoModulus_lt {f : AddCircle T → ℂ} (hf : TauCeti.MemVMO f haarAddCircle)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ TauCeti.vmoModulus f haarAddCircle r < ε := by
  rcases eq_or_ne ε ∞ with rfl | htop
  · obtain ⟨r, hr, hle⟩ := (TauCeti.memVMO_iff.mp hf).2 1 one_pos
    exact ⟨r, hr, hle.trans_lt ENNReal.one_lt_top⟩
  · obtain ⟨r, hr, hle⟩ := (TauCeti.memVMO_iff.mp hf).2 (ε / 2) (ENNReal.half_pos hε.ne')
    exact ⟨r, hr, hle.trans_lt (ENNReal.half_lt_self hε.ne' htop)⟩

private theorem haarAddCircle_eq_smul_volume :
    (haarAddCircle : Measure (AddCircle T)) = (ENNReal.ofReal T)⁻¹ • volume := by
  rw [volume_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT.out).ne' ENNReal.ofReal_ne_top, one_smul]

/-- Every open ball of radius strictly greater than `T / 2` on `AddCircle T` covers the circle. -/
theorem ball_eq_univ_of_half_period_lt (x : AddCircle T) {r : ℝ} (hr : T / 2 < r) :
    Metric.ball x r = Set.univ :=
  eq_univ_iff_forall.mpr fun y ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_half_period T hT.out.ne').trans_lt (by rwa [abs_of_pos hT.out])

/-- Singletons have `haarAddCircle` measure zero on `AddCircle T`. -/
theorem haarAddCircle_singleton (x : AddCircle T) :
    haarAddCircle ({x} : Set (AddCircle T)) = 0 := by
  have hvol : (volume : Measure (AddCircle T)) {x} = 0 := by
    rw [← Metric.closedBall_zero, volume_closedBall]
    simp [min_eq_right hT.out.le]
  rw [haarAddCircle_eq_smul_volume, smul_apply, hvol, smul_zero]

/-- Normalized Haar measure `haarAddCircle` on `AddCircle T` has null singletons. -/
local instance instNullSingletonClassHaarAddCircle :
    NullSingletonClass (haarAddCircle (T := T)) :=
  ⟨haarAddCircle_singleton⟩

/-- Every distance sphere `{y : AddCircle T | dist x y = r}` on `AddCircle T` consists of at most
two points and therefore has `haarAddCircle` measure zero. -/
theorem haarAddCircle_sphere_eq_zero (x : AddCircle T) (r : ℝ) :
    haarAddCircle {y : AddCircle T | dist x y = r} = 0 := by
  have hsub : {y : AddCircle T | dist x y = r} ⊆
      {x + (r : AddCircle T), x - (r : AddCircle T)} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    let t : ℝ := equivIoc T (-(T / 2)) (y - x)
    have ht_mem : t ∈ Set.Ioc (-(T / 2)) (-(T / 2) + T) := (equivIoc T (-(T / 2)) (y - x)).2
    have ht_coe : (t : AddCircle T) = y - x :=
      (equivIoc T (-(T / 2))).symm_apply_apply (y - x)
    have htabs : |t| ≤ |T| / 2 := by
      rw [abs_of_pos hT.out, abs_le]
      exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    have htnorm : |t| = r := by
      rw [← (norm_coe_eq_abs_iff T hT.out.ne').mpr htabs, ht_coe, ← dist_eq_norm, dist_comm, hy]
    rcases eq_or_eq_neg_of_abs_eq htnorm with htr | htr
    · exact Or.inl (eq_add_of_sub_eq' (by rw [← ht_coe, htr]))
    · rw [sub_eq_add_neg]
      exact Or.inr (eq_add_of_sub_eq' (by rw [← ht_coe, htr, QuotientAddGroup.mk_neg]))
  exact measure_mono_null hsub (((Set.finite_singleton _).insert _).measure_zero haarAddCircle)

theorem haarAddCircle_metricSphere_eq_zero (x : AddCircle T) (r : ℝ) :
    haarAddCircle (Metric.sphere x r) = 0 := by
  have heq : Metric.sphere x r = {y : AddCircle T | dist x y = r} := by
    ext y; rw [Metric.mem_sphere, Set.mem_ofPred_eq, dist_comm]
  rw [heq, haarAddCircle_sphere_eq_zero]

private theorem haarAddCircle_ball_eq_closedBall (x : AddCircle T) (r : ℝ) :
    haarAddCircle (Metric.ball x r) = haarAddCircle (Metric.closedBall x r) := by
  refine le_antisymm (measure_mono Metric.ball_subset_closedBall) ?_
  rw [← Metric.ball_union_sphere]
  exact (measure_union_le _ _).trans_eq (by simp [haarAddCircle_metricSphere_eq_zero])

private theorem haarAddCircle_ball_eq_ofReal_min (x : AddCircle T) (r : ℝ) :
    haarAddCircle (Metric.ball x r) = ENNReal.ofReal (min 1 (2 * r / T)) := by
  have hpos : 0 < T := hT.out
  rw [haarAddCircle_ball_eq_closedBall, haarAddCircle_eq_smul_volume, smul_apply,
    volume_closedBall, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hpos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    mul_min_of_nonneg _ _ (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', inv_mul_eq_div]

/-- For `0 ≤ r ≤ T / 2`, every open ball of radius `r` on `AddCircle T` has `haarAddCircle`
measure `2 * r / T`. -/
theorem haarAddCircle_ball_eq_ofReal (x : AddCircle T) {r : ℝ} (hr0 : 0 ≤ r) (hrT : r ≤ T / 2) :
    haarAddCircle (Metric.ball x r) = ENNReal.ofReal (2 * r / T) := by
  have hpos : 0 < T := hT.out
  rw [haarAddCircle_ball_eq_closedBall, haarAddCircle_eq_smul_volume, smul_apply,
    volume_closedBall, min_eq_right (by linarith), smul_eq_mul, mul_comm,
    ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hr0),
    div_eq_mul_inv]

/-- For `T / 2 < r`, every open ball of radius `r` on `AddCircle T` has `haarAddCircle` measure `1`.
-/
theorem haarAddCircle_ball_eq_one_of_half_period_lt (x : AddCircle T) {r : ℝ} (hr : T / 2 < r) :
    haarAddCircle (Metric.ball x r) = 1 := by
  rw [ball_eq_univ_of_half_period_lt x hr, measure_univ]

/-- Open balls of positive radius on `AddCircle T` have strictly positive `haarAddCircle` measure.
-/
theorem haarAddCircle_ball_pos (x : AddCircle T) {r : ℝ} (hr : 0 < r) :
    0 < haarAddCircle (Metric.ball x r) :=
  Metric.measure_ball_pos haarAddCircle x hr

/-- Open balls of positive radius on `AddCircle T` have nonzero `haarAddCircle` measure. -/
theorem haarAddCircle_ball_ne_zero (x : AddCircle T) {r : ℝ} (hr : 0 < r) :
    haarAddCircle (Metric.ball x r) ≠ 0 :=
  (haarAddCircle_ball_pos x hr).ne'

/-- Every open ball on `AddCircle T` has finite `haarAddCircle` measure. -/
theorem haarAddCircle_ball_lt_top (x : AddCircle T) (r : ℝ) :
    haarAddCircle (Metric.ball x r) < ∞ :=
  measure_lt_top haarAddCircle (Metric.ball x r)

/-! ### Moving-ball Haar averages, joint continuity, and VMO modulus bounds -/

variable (T) in
/-- The **moving-ball Haar average** of `f : AddCircle T → ℂ` at scale `r` and center `x`,
defined as the Bochner set average `⨍ y in Metric.ball x r, f y ∂haarAddCircle`. -/
def circleBallAvg (f : AddCircle T → ℂ) (r : ℝ) (x : AddCircle T) : ℂ :=
  ⨍ y in Metric.ball x r, f y ∂haarAddCircle

variable (T) in
/-- Definitional unfolding of `AddCircle.circleBallAvg`. -/
theorem circleBallAvg_def (f : AddCircle T → ℂ) (r : ℝ) (x : AddCircle T) :
    circleBallAvg T f r x = ⨍ y in Metric.ball x r, f y ∂haarAddCircle := by rfl

/-- For nonpositive radius `r ≤ 0`, `circleBallAvg` vanishes identically. -/
theorem circleBallAvg_of_nonpos (f : AddCircle T → ℂ) {r : ℝ} (hr : r ≤ 0) (x : AddCircle T) :
    circleBallAvg T f r x = 0 := by simp [circleBallAvg_def, Metric.ball_eq_empty.mpr hr]

@[simp]
theorem circleBallAvg_zero (r : ℝ) (x : AddCircle T) :
    circleBallAvg T (0 : AddCircle T → ℂ) r x = 0 := by simp [circleBallAvg_def]

/-- For `0 < r`, the moving-ball Haar average of a constant function equals that constant. -/
theorem circleBallAvg_const {r : ℝ} (hr : 0 < r) (c : ℂ) (x : AddCircle T) :
    circleBallAvg T (fun _ : AddCircle T ↦ c) r x = c :=
  setAverage_const (haarAddCircle_ball_ne_zero x hr) (haarAddCircle_ball_lt_top x r).ne c

/-- Moving-ball Haar averaging commutes with pointwise complex conjugation (`star`). -/
@[simp]
theorem circleBallAvg_star (f : AddCircle T → ℂ) (r : ℝ) (x : AddCircle T) :
    circleBallAvg T (star f) r x = star (circleBallAvg T f r x) := by
  simp only [circleBallAvg_def, setAverage_eq, Pi.star_apply, Complex.star_def]
  rw [integral_conj, ← Complex.conjCLE_apply, ← Complex.conjCLE.map_smul, Complex.conjCLE_apply]

/-- Moving-ball Haar averages depend only on the `haarAddCircle`-a.e. equivalence class of `f`. -/
theorem circleBallAvg_congr_ae {f g : AddCircle T → ℂ} (hfg : f =ᵐ[haarAddCircle] g) (r : ℝ)
    (x : AddCircle T) :
    circleBallAvg T f r x = circleBallAvg T g r x :=
  average_congr (ae_restrict_of_ae hfg)

/-- If `f` is circle-valued a.e., every moving-ball Haar average has norm at most `1`. -/
theorem norm_circleBallAvg_le_one {f : AddCircle T → ℂ} (hcirc : IsCircleValuedAE T f) (r : ℝ)
    (x : AddCircle T) :
    ‖circleBallAvg T f r x‖ ≤ 1 := by
  have henorm : ‖circleBallAvg T f r x‖ₑ ≤ 1 := by
    refine (TauCeti.enorm_setAverage_le_setLAverage haarAddCircle f (Metric.ball x r)).trans ?_
    refine (setLAverage_mono_ae (g := fun _ ↦ (1 : ℝ≥0∞)) _ (hcirc.mono fun y hy ↦ ?_)).trans ?_
    · change ‖f y‖ₑ ≤ 1
      rw [← ofReal_norm, hy, ENNReal.ofReal_one]
    · rw [setLAverage_eq, setLIntegral_const, one_mul]
      exact ENNReal.div_self_le_one
  simpa [toReal_eNorm] using ENNReal.toReal_mono ENNReal.one_ne_top henorm

private theorem continuous_setIntegral_ball {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) :
    Continuous (fun p : AddCircle T × ℝ ↦ ∫ y in Metric.ball p.1 p.2, f y ∂haarAddCircle) := by
  simp_rw [← integral_indicator measurableSet_ball]
  rw [continuous_iff_continuousAt]
  intro p₀
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
    (Eventually.of_forall fun p ↦ hf.aestronglyMeasurable.indicator measurableSet_ball)
    (Eventually.of_forall fun p ↦ ae_of_all _ fun y ↦ norm_indicator_le_norm_self f y)
    hf.norm ?_
  have hnull : ∀ᵐ y ∂haarAddCircle, dist p₀.1 y ≠ p₀.2 := by
    rw [ae_iff]; simpa [not_not] using haarAddCircle_sphere_eq_zero p₀.1 p₀.2
  refine hnull.mono fun y hy ↦ ?_
  rcases lt_or_gt_of_ne (by rwa [dist_comm] : dist y p₀.1 ≠ p₀.2) with hlt | hgt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isOpen_lt (continuous_const.dist continuous_fst) continuous_snd).mem_nhds hlt]
      with p hp
    rw [Set.indicator_of_mem hlt, Set.indicator_of_mem hp]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isOpen_lt continuous_snd (continuous_const.dist continuous_fst)).mem_nhds hgt]
      with p hp
    rw [Set.indicator_of_notMem hgt.not_gt, Set.indicator_of_notMem hp.not_gt]

/-- **Joint continuity of moving-ball Haar averages.** For any `haarAddCircle`-integrable map
`f : AddCircle T → ℂ`, `(x, r) ↦ circleBallAvg T f r x` is jointly continuous on
`AddCircle T × (0, ∞)`. -/
theorem continuousOn_circleBallAvg {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle) :
    ContinuousOn (fun p : AddCircle T × ℝ ↦ circleBallAvg T f p.2 p.1)
      (Set.univ ×ˢ Set.Ioi 0) := by
  have hreal : ∀ p : AddCircle T × ℝ, p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) →
      haarAddCircle.real (Metric.ball p.1 p.2) = min 1 (2 * p.2 / T) := by
    rintro ⟨x, r⟩ ⟨-, hr : 0 < r⟩
    have hpos : 0 < min 1 (2 * r / T) := lt_min one_pos (div_pos (by linarith) hT.out)
    rw [measureReal_def, haarAddCircle_ball_eq_ofReal_min, ENNReal.toReal_ofReal hpos.le]
  have hcont_inv : ContinuousOn
      (fun p : AddCircle T × ℝ ↦ (min 1 (2 * p.2 / T))⁻¹) (Set.univ ×ˢ Set.Ioi 0) :=
    ContinuousOn.inv₀ (continuous_const.min
      ((continuous_const.mul continuous_snd).div_const T)).continuousOn
      fun ⟨_, r⟩ ⟨_, hr⟩ ↦ by
        have hr0 : 0 < r := hr
        exact (lt_min one_pos (div_pos (by linarith) hT.out)).ne'
  refine (hcont_inv.smul (continuous_setIntegral_ball hf).continuousOn).congr ?_
  rintro ⟨x, r⟩ hp
  dsimp only
  rw [circleBallAvg_def, setAverage_eq, hreal ⟨x, r⟩ hp]
  rfl

/-- For each fixed positive radius `r > 0`, `circleBallAvg T f r` is continuous on `AddCircle T`.
-/
theorem continuous_circleBallAvg {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    {r : ℝ} (hr : 0 < r) :
    Continuous (circleBallAvg T f r) := by
  change Continuous ((fun p : AddCircle T × ℝ ↦ circleBallAvg T f p.2 p.1) ∘ fun x ↦ (x, r))
  exact (continuousOn_circleBallAvg hf).comp_continuous
    (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hr⟩

/-- **VMO modulus control of moving-ball modulus deficit.** For any a.e. circle-valued map `f`
and `r > 0`, `ENNReal.ofReal |1 - ‖circleBallAvg T f r x‖|` is bounded by
`TauCeti.vmoModulus f haarAddCircle r`. -/
theorem enorm_one_sub_norm_circleBallAvg_le_vmoModulus {f : AddCircle T → ℂ}
    (hcirc : IsCircleValuedAE T f) {r : ℝ} (hr : 0 < r) (x : AddCircle T) :
    ENNReal.ofReal |1 - ‖circleBallAvg T f r x‖| ≤ TauCeti.vmoModulus f haarAddCircle r := by
  set B := Metric.ball x r
  set m := circleBallAvg T f r x
  have hconst : (⨍⁻ _ in B, ENNReal.ofReal |1 - ‖m‖| ∂haarAddCircle) =
      ENNReal.ofReal |1 - ‖m‖| := by
    rw [setLAverage_eq, setLIntegral_const,
      ENNReal.mul_div_cancel_right (haarAddCircle_ball_ne_zero x hr)
        (haarAddCircle_ball_lt_top x r).ne]
  rw [← hconst]
  refine (setLAverage_mono_ae B (hcirc.mono fun y hy ↦ ?_)).trans
    (TauCeti.setLAverage_enorm_sub_setAverage_le_vmoModulus f haarAddCircle x le_rfl)
  rw [← hy, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (abs_norm_sub_norm_le (f y) m)

/-- Real-valued form of `enorm_one_sub_norm_circleBallAvg_le_vmoModulus` under `MemBMO`. -/
theorem abs_one_sub_norm_circleBallAvg_le_toReal_vmoModulus {f : AddCircle T → ℂ}
    (hbmo : TauCeti.MemBMO f haarAddCircle) (hcirc : IsCircleValuedAE T f) {r : ℝ} (hr : 0 < r)
    (x : AddCircle T) :
    |1 - ‖circleBallAvg T f r x‖| ≤ (TauCeti.vmoModulus f haarAddCircle r).toReal := by
  have hfin : TauCeti.vmoModulus f haarAddCircle r ≠ ∞ :=
    ((TauCeti.vmoModulus_le_bmoSeminorm f haarAddCircle r).trans_lt hbmo.bmoSeminorm_lt_top).ne
  simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.toReal_mono hfin (enorm_one_sub_norm_circleBallAvg_le_vmoModulus hcirc hr x)

private theorem sub_lt_norm_circleBallAvg_of_vmoModulus_lt {f : AddCircle T → ℂ}
    (hcirc : IsCircleValuedAE T f) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hvmo : TauCeti.vmoModulus f haarAddCircle r < ENNReal.ofReal ε) (x : AddCircle T) :
    1 - ε < ‖circleBallAvg T f r x‖ := by
  have hlt := (enorm_one_sub_norm_circleBallAvg_le_vmoModulus hcirc hr x).trans_lt hvmo
  linarith [(abs_lt.mp ((ENNReal.ofReal_lt_ofReal_iff hε).mp hlt)).2]

/-- Whenever `0 < r`, `f` is circle-valued a.e., and `TauCeti.vmoModulus f haarAddCircle r < 1 / 2`,
every moving-ball Haar average has norm strictly exceeding `1 / 2`. -/
theorem norm_circleBallAvg_pos_of_vmoModulus_lt {f : AddCircle T → ℂ} {r : ℝ} (hr : 0 < r)
    (hcirc : IsCircleValuedAE T f) (hvmo : TauCeti.vmoModulus f haarAddCircle r < 1 / 2)
    (x : AddCircle T) :
    1 / 2 < ‖circleBallAvg T f r x‖ := by
  have hlt := sub_lt_norm_circleBallAvg_of_vmoModulus_lt hcirc hr (by norm_num : (0 : ℝ) < 1 / 2)
    (ofReal_one_div_two ▸ hvmo) x
  linarith

/-- Under the hypotheses of `norm_circleBallAvg_pos_of_vmoModulus_lt`, `circleBallAvg T f r x`
never vanishes. -/
theorem circleBallAvg_ne_zero_of_vmoModulus_lt {f : AddCircle T → ℂ} {r : ℝ} (hr : 0 < r)
    (hcirc : IsCircleValuedAE T f) (hvmo : TauCeti.vmoModulus f haarAddCircle r < 1 / 2)
    (x : AddCircle T) :
    circleBallAvg T f r x ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [norm_circleBallAvg_pos_of_vmoModulus_lt hr hcirc hvmo x])

/-! ### Continuous circle-map degree on `AddCircle T` -/

/-- Bundled continuous map `AddCircle T → Circle` obtained by radially projecting a nowhere-zero
moving-ball Haar average `circleBallAvg T f r`. -/
def circleBallAvgCircleMap {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    {r : ℝ} (hr : 0 < r) (hne : ∀ x : AddCircle T, circleBallAvg T f r x ≠ 0) :
    C(AddCircle T, Circle) where
  toFun x := circleUnitProj (circleBallAvg T f r x) (hne x)
  continuous_toFun := continuous_circleUnitProj_comp (continuous_circleBallAvg hf hr) hne

/-- Definitional unfolding of `AddCircle.circleBallAvgCircleMap`. -/
theorem circleBallAvgCircleMap_def {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    {r : ℝ} (hr : 0 < r) (hne : ∀ x : AddCircle T, circleBallAvg T f r x ≠ 0) :
    circleBallAvgCircleMap hf hr hne =
      ⟨fun x ↦ circleUnitProj (circleBallAvg T f r x) (hne x),
        continuous_circleUnitProj_comp (continuous_circleBallAvg hf hr) hne⟩ := by rfl

@[simp, grind =]
theorem circleBallAvgCircleMap_apply {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    {r : ℝ} (hr : 0 < r) (hne : ∀ x : AddCircle T, circleBallAvg T f r x ≠ 0) (x : AddCircle T) :
    circleBallAvgCircleMap hf hr hne x = circleUnitProj (circleBallAvg T f r x) (hne x) := by rfl

/-- Complex evaluation of `AddCircle.circleBallAvgCircleMap`. -/
theorem coe_circleBallAvgCircleMap_apply {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    {r : ℝ} (hr : 0 < r) (hne : ∀ x : AddCircle T, circleBallAvg T f r x ≠ 0) (x : AddCircle T) :
    (circleBallAvgCircleMap hf hr hne x : ℂ) =
      circleBallAvg T f r x / ‖circleBallAvg T f r x‖ := by rfl

/-- Topological winding degree of a continuous map `f : C(AddCircle T, Circle)`, transported from
`ContinuousMap.circleDegree` along `(AddCircle.homeomorphCircle _).symm`. -/
def circleMapDegree (f : C(AddCircle T, Circle)) : ℤ :=
  (f.comp ((homeomorphCircle hT.out.ne').symm : C(Circle, AddCircle T))).circleDegree

/-- Definitional unfolding of `AddCircle.circleMapDegree`. -/
theorem circleMapDegree_def (f : C(AddCircle T, Circle)) :
    circleMapDegree f =
      (f.comp ((homeomorphCircle hT.out.ne').symm : C(Circle, AddCircle T))).circleDegree := by rfl

@[simp]
theorem circleMapDegree_one : circleMapDegree (1 : C(AddCircle T, Circle)) = 0 := by
  have h : (1 : C(AddCircle T, Circle)).comp
      ((homeomorphCircle hT.out.ne').symm : C(Circle, AddCircle T)) = 1 := by ext; rfl
  rw [circleMapDegree_def, h, ContinuousMap.circleDegree_one]

@[simp]
theorem circleMapDegree_const (c : Circle) :
    circleMapDegree (ContinuousMap.const (AddCircle T) c) = 0 := by
  rw [circleMapDegree_def, ContinuousMap.const_comp, ContinuousMap.circleDegree_const]

@[simp]
theorem circleMapDegree_mul (f g : C(AddCircle T, Circle)) :
    circleMapDegree (f * g) = circleMapDegree f + circleMapDegree g := by
  let e : C(Circle, AddCircle T) := (homeomorphCircle hT.out.ne').symm
  have h : (f * g).comp e = f.comp e * g.comp e := by ext; rfl
  rw [circleMapDegree_def, circleMapDegree_def, circleMapDegree_def, h,
    ContinuousMap.circleDegree_mul]

@[simp]
theorem circleMapDegree_inv (f : C(AddCircle T, Circle)) :
    circleMapDegree f⁻¹ = -circleMapDegree f := by
  let e : C(Circle, AddCircle T) := (homeomorphCircle hT.out.ne').symm
  have h : f⁻¹.comp e = (f.comp e)⁻¹ := by ext; rfl
  rw [circleMapDegree_def, circleMapDegree_def, h, ContinuousMap.circleDegree_inv]

@[simp]
theorem circleMapDegree_div (f g : C(AddCircle T, Circle)) :
    circleMapDegree (f / g) = circleMapDegree f - circleMapDegree g := by
  rw [div_eq_mul_inv, circleMapDegree_mul, circleMapDegree_inv, sub_eq_add_neg]

@[simp]
theorem circleMapDegree_pow (f : C(AddCircle T, Circle)) (n : ℕ) :
    circleMapDegree (f ^ n) = n * circleMapDegree f := by
  let e : C(Circle, AddCircle T) := (homeomorphCircle hT.out.ne').symm
  have h : (f ^ n).comp e = (f.comp e) ^ n := by ext; simp
  rw [circleMapDegree_def, circleMapDegree_def, h, ContinuousMap.circleDegree_pow]

@[simp]
theorem circleMapDegree_zpow (f : C(AddCircle T, Circle)) (n : ℤ) :
    circleMapDegree (f ^ n) = n * circleMapDegree f := by
  let e : C(Circle, AddCircle T) := (homeomorphCircle hT.out.ne').symm
  have h : (f ^ n).comp e = (f.comp e) ^ n := by ext; simp
  rw [circleMapDegree_def, circleMapDegree_def, h, PaperLib.Topology.Circle.circleDegree_zpow]

@[simp]
theorem circleMapDegree_neg (f : C(AddCircle T, Circle)) :
    circleMapDegree (-f) = circleMapDegree f := by
  let e : C(Circle, AddCircle T) := (homeomorphCircle hT.out.ne').symm
  have h : (-f).comp e = -(f.comp e) := by ext; rfl
  rw [circleMapDegree_def, circleMapDegree_def, h, ContinuousMap.circleDegree_neg]

/-- The `n`-th `Circle`-valued Fourier character `fourierCircle n` has winding degree `n`. -/
@[simp]
theorem circleMapDegree_fourierCircle (n : ℤ) :
    circleMapDegree (fourierCircle (T := T) n) = n := by
  rw [circleMapDegree_def]
  have heq : (fourierCircle (T := T) n).comp
      ((homeomorphCircle hT.out.ne').symm : C(Circle, AddCircle T)) =
        Circle.zpowContinuousMap n := by
    ext z
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, fourierCircle_apply,
      toCircle_zsmul, Circle.zpowContinuousMap_apply]
    rw [← homeomorphCircle_apply hT.out.ne', Homeomorph.apply_symm_apply]
  rw [heq, ContinuousMap.circleDegree_zpowContinuousMap]

/-- The canonical identification `toCircle : C(AddCircle T, Circle)` has winding degree `1`. -/
@[simp]
theorem circleMapDegree_toCircle :
    circleMapDegree (⟨toCircle, continuous_toCircle⟩ : C(AddCircle T, Circle)) = 1 := by
  have heq : (⟨toCircle, continuous_toCircle⟩ : C(AddCircle T, Circle)) = fourierCircle 1 := by
    ext; simp
  rw [heq, circleMapDegree_fourierCircle]

/-- Homotopic continuous maps `AddCircle T → Circle` have the same winding degree. -/
theorem circleMapDegree_eq_of_homotopic {f g : C(AddCircle T, Circle)} (h : f.Homotopic g) :
    circleMapDegree f = circleMapDegree g := by
  obtain ⟨H⟩ := h
  rw [circleMapDegree_def, circleMapDegree_def]
  exact ContinuousMap.circleDegree_eq_of_homotopic ⟨⟨H.toContinuousMap.comp
    ⟨fun p ↦ (p.1, (homeomorphCircle hT.out.ne').symm p.2),
      continuous_fst.prodMk ((homeomorphCircle hT.out.ne').symm.continuous.comp continuous_snd)⟩,
    fun z ↦ H.apply_zero ((homeomorphCircle hT.out.ne').symm z),
    fun z ↦ H.apply_one ((homeomorphCircle hT.out.ne').symm z)⟩⟩

/-- Two continuous maps `AddCircle T → Circle` that are never antipodal have the same degree. -/
theorem circleMapDegree_eq_of_forall_ne_neg {f g : C(AddCircle T, Circle)}
    (h : ∀ x : AddCircle T, f x ≠ -g x) : circleMapDegree f = circleMapDegree g := by
  rw [circleMapDegree_def, circleMapDegree_def, ContinuousMap.circleDegree_def,
    ContinuousMap.circleDegree_def]
  exact Circle.degree_eq_of_forall_ne_neg _ _ fun _ ↦ h _

/-- **Dog-on-a-leash on `AddCircle T`.** If `f, g : C(AddCircle T, Circle)` are radial projections
of `z, w : AddCircle T → ℂ` satisfying `‖z x - w x‖ < ‖w x‖` everywhere, then
`circleMapDegree f = circleMapDegree g`. -/
theorem circleMapDegree_eq_of_norm_sub_lt {f g : C(AddCircle T, Circle)}
    {z w : AddCircle T → ℂ} (hf : ∀ x, (f x : ℂ) = z x / ‖z x‖)
    (hg : ∀ x, (g x : ℂ) = w x / ‖w x‖) (h : ∀ x, ‖z x - w x‖ < ‖w x‖) :
    circleMapDegree f = circleMapDegree g := by
  rw [circleMapDegree_def, circleMapDegree_def, ContinuousMap.circleDegree_def,
    ContinuousMap.circleDegree_def]
  exact Circle.degree_eq_of_norm_sub_lt _ _
    (fun t ↦ hf ((homeomorphCircle hT.out.ne').symm (Circle.expLoop t)))
    (fun t ↦ hg ((homeomorphCircle hT.out.ne').symm (Circle.expLoop t)))
    (fun t ↦ h ((homeomorphCircle hT.out.ne').symm (Circle.expLoop t)))

/-- Every continuous map `f : C(AddCircle T, Circle)` admits a global continuous angle lift
`φ : ℝ → ℝ` satisfying `Circle.exp (φ t) = f (t : AddCircle T)` for all `t : ℝ`. -/
theorem exists_continuous_circleLift (f : C(AddCircle T, Circle)) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ t : ℝ, Circle.exp (φ t) = f (t : AddCircle T) := by
  obtain ⟨F, hF⟩ :=
    (f.comp ((homeomorphCircle hT.out.ne').symm : C(Circle, AddCircle T))).exists_isCircleLift
  refine ⟨fun t ↦ F (2 * π / T * t), hF.continuous.comp (continuous_const.mul continuous_id),
    fun t ↦ ?_⟩
  rw [hF.exp_eq, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
    homeomorphCircle_symm_exp hT.out.ne']

/-- **Angle-lift increment formula on `[a, a + T]`.** Any continuous angle lift `φ` of
`f : C(AddCircle T, Circle)` on `[a, a + T]` changes by `circleMapDegree f * (2 * π)` across the
period interval. -/
theorem sub_eq_circleMapDegree_mul_of_lift_Icc {f : C(AddCircle T, Circle)} {φ : ℝ → ℝ}
    {a : ℝ} (hφc : ContinuousOn φ (Set.Icc a (a + T)))
    (hφ : ∀ t ∈ Set.Icc a (a + T), Circle.exp (φ t) = f (t : AddCircle T)) :
    φ (a + T) - φ a = circleMapDegree f * (2 * π) := by
  obtain ⟨F, hF⟩ :=
    (f.comp ((homeomorphCircle hT.out.ne').symm : C(Circle, AddCircle T))).exists_isCircleLift
  let G : ℝ → ℝ := fun t ↦ F (2 * π / T * t)
  have hGc : Continuous G := hF.continuous.comp (continuous_const.mul continuous_id)
  have hGexp (t : ℝ) : Circle.exp (G t) = f (t : AddCircle T) := by
    rw [hF.exp_eq, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
      homeomorphCircle_symm_exp hT.out.ne']
  have hGsub : G (a + T) - G a = circleMapDegree f * (2 * π) := by
    have hstep : 2 * π / T * (a + T) = 2 * π / T * a + 2 * π := by field_simp [hT.out.ne']
    dsimp only [G]
    rw [hstep, hF.add_two_pi, ← circleMapDegree_def]
    ring
  have : PreconnectedSpace (Set.Icc a (a + T)) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨c, hc⟩ := Circle.exists_forall_eq_add_of_exp_eq
    (G := Set.Icc a (a + T) |>.domRestrict φ) (G' := fun t : Set.Icc a (a + T) ↦ G t)
    (continuousOn_iff_continuous_domRestrict.mp hφc) (hGc.comp continuous_subtype_val)
    (fun t ↦ (hφ t t.2).trans (hGexp t).symm)
  have h1 := hc ⟨a, ⟨le_rfl, by linarith [hT.out]⟩⟩
  have h2 := hc ⟨a + T, ⟨by linarith [hT.out], le_rfl⟩⟩
  simp only [Set.domRestrict_apply] at h1 h2
  linarith

/-- Characterizing `circleMapDegree f` from the increment `φ T - φ 0` of a continuous lift on
`[0, T]`. -/
theorem circleMapDegree_eq_of_lift_Icc {f : C(AddCircle T, Circle)} {φ : ℝ → ℝ}
    (hφc : ContinuousOn φ (Set.Icc 0 T))
    (hφ : ∀ t ∈ Set.Icc 0 T, Circle.exp (φ t) = f (t : AddCircle T))
    {d : ℤ} (hd : φ T - φ 0 = d * (2 * π)) : circleMapDegree f = d := by
  have hsub := sub_eq_circleMapDegree_mul_of_lift_Icc (f := f) (φ := φ) (a := 0)
    (by simpa using hφc) (by simpa using hφ)
  rw [zero_add] at hsub
  have hmul : (circleMapDegree f : ℝ) * (2 * π) = d * (2 * π) := by linarith
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hmul

/-- Characterizing `circleMapDegree f` from a global continuous lift `φ : ℝ → ℝ`. -/
theorem circleMapDegree_eq_of_isCircleLift {f : C(AddCircle T, Circle)} {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ t : ℝ, Circle.exp (φ t) = f (t : AddCircle T))
    {d : ℤ} (hd : φ T - φ 0 = d * (2 * π)) : circleMapDegree f = d :=
  circleMapDegree_eq_of_lift_Icc hφc.continuousOn (fun t _ ↦ hφ t) hd

/-! ### Brezis–Nirenberg VMO degree `vmoDegree` and algebraic properties -/

/-- **Scale independence of the moving-ball degree.** For any integrable a.e. circle-valued map
`f : AddCircle T → ℂ` and any two positive radii `r₁, r₂ > 0` with `η_f(rᵢ) < 1 / 2`, the radially
projected ball averages at scales `r₁` and `r₂` are homotopic and have equal `circleMapDegree`. -/
theorem circleMapDegree_circleBallAvgCircleMap_eq {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hcirc : IsCircleValuedAE T f)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hv₁ : TauCeti.vmoModulus f haarAddCircle r₁ < 1 / 2)
    (hv₂ : TauCeti.vmoModulus f haarAddCircle r₂ < 1 / 2) :
    circleMapDegree (circleBallAvgCircleMap hf hr₁
      (circleBallAvg_ne_zero_of_vmoModulus_lt hr₁ hcirc hv₁)) =
    circleMapDegree (circleBallAvgCircleMap hf hr₂
      (circleBallAvg_ne_zero_of_vmoModulus_lt hr₂ hcirc hv₂)) := by
  let rad : unitInterval → ℝ := fun s ↦ (1 - (s : ℝ)) * r₁ + (s : ℝ) * r₂
  have hrad_pos (s : unitInterval) : 0 < rad s := (lt_min hr₁ hr₂).trans_le <| by
    calc min r₁ r₂ = (1 - (s : ℝ)) * min r₁ r₂ + (s : ℝ) * min r₁ r₂ := by ring
      _ ≤ rad s := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left r₁ r₂) (sub_nonneg.mpr s.2.2))
        (mul_le_mul_of_nonneg_left (min_le_right r₁ r₂) s.2.1)
  have hrad_vmo (s : unitInterval) : TauCeti.vmoModulus f haarAddCircle (rad s) < 1 / 2 := by
    have hmax : rad s ≤ max r₁ r₂ := by
      calc rad s ≤ (1 - (s : ℝ)) * max r₁ r₂ + (s : ℝ) * max r₁ r₂ := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left r₁ r₂) (sub_nonneg.mpr s.2.2))
            (mul_le_mul_of_nonneg_left (le_max_right r₁ r₂) s.2.1)
        _ = max r₁ r₂ := by ring
    refine (TauCeti.monotone_vmoModulus f haarAddCircle hmax).trans_lt ?_
    rcases max_choice r₁ r₂ with h | h <;> rwa [h]
  have hrad_cont : Continuous rad :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  let Z : unitInterval × AddCircle T → ℂ :=
    (fun q : AddCircle T × ℝ ↦ circleBallAvg T f q.2 q.1) ∘ fun p ↦ (p.2, rad p.1)
  have hZcont : Continuous Z := (continuousOn_circleBallAvg hf).comp_continuous
    (continuous_snd.prodMk (hrad_cont.comp continuous_fst)) fun p ↦ ⟨trivial, hrad_pos p.1⟩
  have hZne (p : unitInterval × AddCircle T) : Z p ≠ 0 :=
    circleBallAvg_ne_zero_of_vmoModulus_lt (hrad_pos p.1) hcirc (hrad_vmo p.1) p.2
  let H : C(unitInterval × AddCircle T, Circle) :=
    ⟨fun p ↦ circleUnitProj (Z p) (hZne p), continuous_circleUnitProj_comp hZcont hZne⟩
  refine circleMapDegree_eq_of_homotopic ⟨⟨H, fun x ↦ ?_, fun x ↦ ?_⟩⟩ <;> (ext; simp [H, Z, rad])

/-- **Brezis–Nirenberg VMO winding degree** on `AddCircle T`. For `f : AddCircle T → ℂ` belonging
to `TauCeti.MemVMO f haarAddCircle` and satisfying `IsCircleValuedAE T f`, `vmoDegree f` is the
winding degree `circleMapDegree` of the radially projected moving-ball Haar average at any scale
`r > 0` with `TauCeti.vmoModulus f haarAddCircle r < 1 / 2` (and `0` outside that class). -/
def vmoDegree (f : AddCircle T → ℂ) : ℤ :=
  @dite ℤ (TauCeti.MemVMO f haarAddCircle ∧ IsCircleValuedAE T f) (Classical.propDecidable _)
    (fun h ↦
      circleMapDegree (circleBallAvgCircleMap
        (integrable_of_memBMO h.1.memBMO)
        (exists_pos_vmoModulus_lt h.1 (by norm_num : (0 : ℝ≥0∞) < 1 / 2)).choose_spec.1
        (circleBallAvg_ne_zero_of_vmoModulus_lt
          (exists_pos_vmoModulus_lt h.1 (by norm_num : (0 : ℝ≥0∞) < 1 / 2)).choose_spec.1 h.2
          (exists_pos_vmoModulus_lt h.1 (by norm_num : (0 : ℝ≥0∞) < 1 / 2)).choose_spec.2)))
    (fun _ ↦ 0)

/-- Definitional unfolding of `AddCircle.vmoDegree`. -/
theorem vmoDegree_def (f : AddCircle T → ℂ) :
    vmoDegree f =
      @dite ℤ (TauCeti.MemVMO f haarAddCircle ∧ IsCircleValuedAE T f) (Classical.propDecidable _)
        (fun h ↦
          circleMapDegree (circleBallAvgCircleMap
            (integrable_of_memBMO h.1.memBMO)
            (exists_pos_vmoModulus_lt h.1 (by norm_num : (0 : ℝ≥0∞) < 1 / 2)).choose_spec.1
            (circleBallAvg_ne_zero_of_vmoModulus_lt
              (exists_pos_vmoModulus_lt h.1 (by norm_num : (0 : ℝ≥0∞) < 1 / 2)).choose_spec.1 h.2
              (exists_pos_vmoModulus_lt h.1 (by norm_num : (0 : ℝ≥0∞) < 1 / 2)).choose_spec.2)))
        (fun _ ↦ 0) := by rfl

private theorem vmoDegree_of_not_and {f : AddCircle T → ℂ}
    (hf : ¬ (TauCeti.MemVMO f haarAddCircle ∧ IsCircleValuedAE T f)) : vmoDegree f = 0 := by
  rw [vmoDegree_def]
  split_ifs
  rfl

/-- Outside `TauCeti.MemVMO`, `vmoDegree` takes the junk value `0`. -/
theorem vmoDegree_of_not_memVMO {f : AddCircle T → ℂ} (hf : ¬ TauCeti.MemVMO f haarAddCircle) :
    vmoDegree f = 0 :=
  vmoDegree_of_not_and fun h ↦ hf h.1

/-- Outside `IsCircleValuedAE`, `vmoDegree` takes the junk value `0`. -/
theorem vmoDegree_of_not_isCircleValuedAE {f : AddCircle T → ℂ}
    (hcirc : ¬ IsCircleValuedAE T f) : vmoDegree f = 0 :=
  vmoDegree_of_not_and fun h ↦ hcirc h.2

/-- **Characterization of `vmoDegree` at any small VMO scale.** Whenever `f` belongs to `VMO`, is
circle-valued a.e., and `TauCeti.vmoModulus f haarAddCircle r < 1 / 2` at `r > 0`, `vmoDegree f`
coincides with the `circleMapDegree` of its radially projected `r`-ball average. -/
theorem vmoDegree_eq_circleMapDegree_of_vmoModulus_lt {f : AddCircle T → ℂ}
    (hf : TauCeti.MemVMO f haarAddCircle) (hcirc : IsCircleValuedAE T f)
    {r : ℝ} (hr : 0 < r) (hvmo : TauCeti.vmoModulus f haarAddCircle r < 1 / 2) :
    vmoDegree f =
      circleMapDegree (circleBallAvgCircleMap
        (integrable_of_memBMO hf.memBMO) hr
        (circleBallAvg_ne_zero_of_vmoModulus_lt hr hcirc hvmo)) := by
  rw [vmoDegree_def]
  split_ifs with h
  · exact circleMapDegree_circleBallAvgCircleMap_eq (integrable_of_memBMO hf.memBMO) hcirc
      (exists_pos_vmoModulus_lt h.1 (by norm_num : (0 : ℝ≥0∞) < 1 / 2)).choose_spec.1 hr
      (exists_pos_vmoModulus_lt h.1 (by norm_num : (0 : ℝ≥0∞) < 1 / 2)).choose_spec.2 hvmo
  · exact False.elim (h ⟨hf, hcirc⟩)

/-- `vmoDegree` depends only on the `haarAddCircle`-a.e. equivalence class of `f`. -/
theorem vmoDegree_congr_ae {f g : AddCircle T → ℂ} (hfg : f =ᵐ[haarAddCircle] g) :
    vmoDegree f = vmoDegree g := by
  by_cases hf : TauCeti.MemVMO f haarAddCircle ∧ IsCircleValuedAE T f
  · have hg : TauCeti.MemVMO g haarAddCircle ∧ IsCircleValuedAE T g :=
      ⟨hf.1.congr_ae hfg, hf.2.congr_ae hfg⟩
    obtain ⟨r, hr, hvmo_f⟩ := exists_pos_vmoModulus_lt hf.1 (by norm_num : (0 : ℝ≥0∞) < 1 / 2)
    have hvmo_g : TauCeti.vmoModulus g haarAddCircle r < 1 / 2 := by
      rwa [← TauCeti.vmoModulus_congr_ae hfg r]
    rw [vmoDegree_eq_circleMapDegree_of_vmoModulus_lt hf.1 hf.2 hr hvmo_f,
      vmoDegree_eq_circleMapDegree_of_vmoModulus_lt hg.1 hg.2 hr hvmo_g]
    congr 1; ext x; simp [circleBallAvg_congr_ae hfg r x]
  · have hg : ¬ (TauCeti.MemVMO g haarAddCircle ∧ IsCircleValuedAE T g) :=
      fun h ↦ hf ⟨h.1.congr_ae hfg.symm, h.2.congr_ae hfg.symm⟩
    rw [vmoDegree_of_not_and hf, vmoDegree_of_not_and hg]

/-- Every continuous map from `AddCircle T` into a real Banach space belongs to `MemVMO`. -/
theorem memVMO_of_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : AddCircle T → F} (hg : Continuous g) :
    TauCeti.MemVMO g haarAddCircle :=
  hg.memVMO_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- **Consistency with continuous mapping degree.** For every continuous circle-valued map
`f : C(AddCircle T, Circle)`, the Brezis–Nirenberg VMO degree agrees with `circleMapDegree f`. -/
theorem vmoDegree_eq_circleMapDegree_of_continuous (f : C(AddCircle T, Circle)) :
    vmoDegree (fun x ↦ (f x : ℂ)) = circleMapDegree f := by
  set g : AddCircle T → ℂ := fun x ↦ (f x : ℂ)
  have hg_cont : Continuous g := continuous_subtype_val.comp f.continuous
  have hg_vmo : TauCeti.MemVMO g haarAddCircle := memVMO_of_continuous hg_cont
  have hg_circ : IsCircleValuedAE T g := isCircleValuedAE_continuousMap f
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg_cont) (1 / 8) (by norm_num)
  have hr : 0 < δ / 4 := by positivity
  have hvmo : TauCeti.vmoModulus g haarAddCircle (δ / 4) < 1 / 2 := by
    have h2 : 2 * ENNReal.ofReal (1 / 8 : ℝ) < 1 / 2 := by
      rw [ofReal_one_div_two, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    refine (TauCeti.vmoModulus_le_of_forall_dist_lt hg_cont.aestronglyMeasurable
      fun x y hxy ↦ ?_).trans_lt h2
    rw [← dist_eq_norm]
    exact (hfδ (by linarith)).le
  rw [vmoDegree_eq_circleMapDegree_of_vmoModulus_lt hg_vmo hg_circ hr hvmo]
  refine circleMapDegree_eq_of_norm_sub_lt (z := circleBallAvg T g (δ / 4)) (w := g)
    (fun _ ↦ rfl) (fun x ↦ by simp [g, Circle.norm_coe]) fun x ↦ ?_
  set B := Metric.ball x (δ / 4)
  have henorm : ‖circleBallAvg T g (δ / 4) x - g x‖ₑ ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
    refine (TauCeti.enorm_setAverage_sub_le_setLAverage hg_cont.aestronglyMeasurable.restrict
      (haarAddCircle_ball_ne_zero x hr) (haarAddCircle_ball_lt_top x (δ / 4)).ne (g x)).trans ?_
    refine (laverage_le_essSup _).trans (essSup_le_of_ae_le _ ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    change ‖g y - g x‖ₑ ≤ ENNReal.ofReal (1 / 8 : ℝ)
    have hyr : dist y x < δ / 4 := hy
    rw [← ofReal_norm, ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (hfδ (by linarith)).le
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm
  rw [toReal_eNorm, ENNReal.toReal_ofReal (by norm_num)] at hle
  linarith [Circle.norm_coe (f x)]

private theorem setLAverage_enorm_mul_sub_mul_le {f g : AddCircle T → ℂ}
    (hf_meas : AEStronglyMeasurable f haarAddCircle) (hcf : IsCircleValuedAE T f)
    (hcg : IsCircleValuedAE T g) (c : AddCircle T) (s : ℝ) :
    (⨍⁻ x in Metric.ball c s,
      ‖(f * g) x - circleBallAvg T f s c * circleBallAvg T g s c‖ₑ ∂haarAddCircle) ≤
      (⨍⁻ x in Metric.ball c s, ‖f x - circleBallAvg T f s c‖ₑ ∂haarAddCircle) +
        ⨍⁻ x in Metric.ball c s, ‖g x - circleBallAvg T g s c‖ₑ ∂haarAddCircle := by
  set B := Metric.ball c s
  set a := circleBallAvg T f s c
  set b := circleBallAvg T g s c
  have hb : ‖b‖ ≤ 1 := norm_circleBallAvg_le_one hcg s c
  have hpoint : (fun x ↦ ‖(f * g) x - a * b‖ₑ) ≤ᵐ[haarAddCircle]
      fun x ↦ ‖f x - a‖ₑ + ‖g x - b‖ₑ := hcf.mono fun x hfx ↦ by
    change ‖f x * g x - a * b‖ₑ ≤ ‖f x - a‖ₑ + ‖g x - b‖ₑ
    have hsplit : f x * g x - a * b = f x * (g x - b) + (f x - a) * b := by ring
    have hnorm : ‖f x * g x - a * b‖ ≤ ‖f x - a‖ + ‖g x - b‖ := by
      calc ‖f x * g x - a * b‖ = ‖f x * (g x - b) + (f x - a) * b‖ := by rw [hsplit]
        _ ≤ ‖f x‖ * ‖g x - b‖ + ‖f x - a‖ * ‖b‖ := by grw [norm_add_le, norm_mul, norm_mul]
        _ ≤ 1 * ‖g x - b‖ + ‖f x - a‖ * 1 := by rw [hfx]; gcongr
        _ = ‖f x - a‖ + ‖g x - b‖ := by ring
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hmeas_a : AEMeasurable (fun x ↦ ‖f x - a‖ₑ) (haarAddCircle.restrict B) :=
    ((hf_meas.sub aestronglyMeasurable_const).eNorm).restrict
  refine (setLAverage_mono_ae B hpoint).trans_eq ?_
  rw [setLAverage_eq, lintegral_add_left' hmeas_a, ENNReal.add_div, ← setLAverage_eq,
    ← setLAverage_eq]

/-- Quantitative VMO modulus bound for the pointwise product of two a.e. circle-valued measurable
maps on `AddCircle T`. -/
theorem vmoModulus_mul_le_of_isCircleValuedAE {f g : AddCircle T → ℂ}
    (hf_meas : AEStronglyMeasurable f haarAddCircle) (hcf : IsCircleValuedAE T f)
    (hg_meas : AEStronglyMeasurable g haarAddCircle) (hcg : IsCircleValuedAE T g) (r : ℝ) :
    TauCeti.vmoModulus (f * g) haarAddCircle r ≤
      2 * TauCeti.vmoModulus f haarAddCircle r + 2 * TauCeti.vmoModulus g haarAddCircle r := by
  have hfg_int : Integrable (f * g) haarAddCircle :=
    (hcf.mul hcg).integrable (hf_meas.mul hg_meas)
  refine TauCeti.vmoModulus_le fun c s hs ↦ ?_
  calc ⨍⁻ x in Metric.ball c s,
        ‖(f * g) x - ⨍ y in Metric.ball c s, (f * g) y ∂haarAddCircle‖ₑ ∂haarAddCircle
      ≤ 2 * ⨍⁻ x in Metric.ball c s,
          ‖(f * g) x - circleBallAvg T f s c * circleBallAvg T g s c‖ₑ ∂haarAddCircle :=
        TauCeti.setLAverage_enorm_sub_setAverage_le hfg_int.integrableOn _
    _ ≤ 2 * (TauCeti.vmoModulus f haarAddCircle r + TauCeti.vmoModulus g haarAddCircle r) := by
        gcongr
        exact (setLAverage_enorm_mul_sub_mul_le hf_meas hcf hcg c s).trans (add_le_add
          (TauCeti.setLAverage_enorm_sub_setAverage_le_vmoModulus f haarAddCircle c hs)
          (TauCeti.setLAverage_enorm_sub_setAverage_le_vmoModulus g haarAddCircle c hs))
    _ = 2 * TauCeti.vmoModulus f haarAddCircle r + 2 * TauCeti.vmoModulus g haarAddCircle r :=
        mul_add 2 _ _

/-- **Closure of `VMO ∩ IsCircleValuedAE` under pointwise multiplication.** -/
theorem memVMO_mul_of_isCircleValuedAE {f g : AddCircle T → ℂ}
    (hf : TauCeti.MemVMO f haarAddCircle) (hcf : IsCircleValuedAE T f)
    (hg : TauCeti.MemVMO g haarAddCircle) (hcg : IsCircleValuedAE T g) :
    TauCeti.MemVMO (f * g) haarAddCircle := by
  have hf_meas := hf.memBMO.locallyIntegrable.aestronglyMeasurable
  have hg_meas := hg.memBMO.locallyIntegrable.aestronglyMeasurable
  refine TauCeti.memVMO_iff_tendsto.mpr ⟨(hcf.mul hcg).memBMO (hf_meas.mul hg_meas), ?_⟩
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hlim : Tendsto
      (fun r ↦ 2 * TauCeti.vmoModulus f haarAddCircle r +
        2 * TauCeti.vmoModulus g haarAddCircle r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul hf.tendsto_vmoModulus (Or.inr h2ne)).add
      (ENNReal.Tendsto.const_mul hg.tendsto_vmoModulus (Or.inr h2ne))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) (vmoModulus_mul_le_of_isCircleValuedAE hf_meas hcf hg_meas hcg)

private theorem setLAverage_enorm_star_sub_setAverage (f : AddCircle T → ℂ)
    (s : Set (AddCircle T)) :
    (⨍⁻ y in s, ‖star f y - ⨍ z in s, star f z ∂haarAddCircle‖ₑ ∂haarAddCircle) =
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂haarAddCircle‖ₑ ∂haarAddCircle := by
  have havg : (⨍ z in s, star f z ∂haarAddCircle) = conj (⨍ z in s, f z ∂haarAddCircle) := by
    simp only [setAverage_eq, Pi.star_apply, Complex.star_def]
    rw [integral_conj, ← Complex.conjCLE_apply, ← Complex.conjCLE.map_smul, Complex.conjCLE_apply]
  refine laverage_congr (ae_of_all _ fun y ↦ ?_)
  change ‖conj (f y) - ⨍ z in s, star f z ∂haarAddCircle‖ₑ =
    ‖f y - ⨍ z in s, f z ∂haarAddCircle‖ₑ
  rw [havg, ← map_sub, ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]

private theorem bmoSeminorm_star (f : AddCircle T → ℂ) :
    TauCeti.bmoSeminorm (star f) haarAddCircle = TauCeti.bmoSeminorm f haarAddCircle :=
  le_antisymm
    (TauCeti.bmoSeminorm_le fun c r ↦ by
      rw [setLAverage_enorm_star_sub_setAverage]
      exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f haarAddCircle c r)
    (TauCeti.bmoSeminorm_le fun c r ↦ by
      rw [← setLAverage_enorm_star_sub_setAverage]
      exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm (star f) haarAddCircle c r)

private theorem vmoModulus_star (f : AddCircle T → ℂ) (r : ℝ) :
    TauCeti.vmoModulus (star f) haarAddCircle r = TauCeti.vmoModulus f haarAddCircle r :=
  le_antisymm
    (TauCeti.vmoModulus_le fun c s hs ↦ by
      rw [setLAverage_enorm_star_sub_setAverage]
      exact TauCeti.setLAverage_enorm_sub_setAverage_le_vmoModulus f haarAddCircle c hs)
    (TauCeti.vmoModulus_le fun c s hs ↦ by
      rw [← setLAverage_enorm_star_sub_setAverage]
      exact TauCeti.setLAverage_enorm_sub_setAverage_le_vmoModulus (star f) haarAddCircle c hs)

/-- Pointwise complex conjugation (`star`) preserves `TauCeti.MemVMO` on `AddCircle T`. -/
theorem memVMO_star {f : AddCircle T → ℂ} (hf : TauCeti.MemVMO f haarAddCircle) :
    TauCeti.MemVMO (star f) haarAddCircle := by
  have hint : LocallyIntegrable (star f) haarAddCircle :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_of_memBMO hf.memBMO)).locallyIntegrable
  refine TauCeti.memVMO_iff_tendsto.mpr
    ⟨TauCeti.memBMO_iff.mpr ⟨hint, bmoSeminorm_star f ▸ hf.memBMO.bmoSeminorm_lt_top⟩, ?_⟩
  simpa [funext (vmoModulus_star f)] using hf.tendsto_vmoModulus

theorem memVMO_star_iff {f : AddCircle T → ℂ} :
    TauCeti.MemVMO (star f) haarAddCircle ↔ TauCeti.MemVMO f haarAddCircle :=
  ⟨fun h ↦ by simpa using memVMO_star h, memVMO_star⟩

private theorem inv_ae_eq_star_of_isCircleValuedAE {f : AddCircle T → ℂ}
    (hcf : IsCircleValuedAE T f) : f⁻¹ =ᵐ[haarAddCircle] star f :=
  hcf.mono fun x hx ↦ by
    rw [Pi.inv_apply, Pi.star_apply, Complex.star_def, Complex.inv_def,
      Complex.normSq_eq_norm_sq, hx]
    simp

/-- Pointwise inversion of a circle-valued `VMO` map on `AddCircle T` remains in `VMO`. -/
theorem memVMO_inv_of_isCircleValuedAE {f : AddCircle T → ℂ}
    (hf : TauCeti.MemVMO f haarAddCircle) (hcf : IsCircleValuedAE T f) :
    TauCeti.MemVMO f⁻¹ haarAddCircle :=
  (memVMO_star hf).congr_ae (inv_ae_eq_star_of_isCircleValuedAE hcf).symm

/-- **Additivity of `vmoDegree` under pointwise multiplication.** -/
theorem vmoDegree_mul {f g : AddCircle T → ℂ}
    (hf : TauCeti.MemVMO f haarAddCircle) (hcf : IsCircleValuedAE T f)
    (hg : TauCeti.MemVMO g haarAddCircle) (hcg : IsCircleValuedAE T g) :
    vmoDegree (f * g) = vmoDegree f + vmoDegree g := by
  have hfg_vmo : TauCeti.MemVMO (f * g) haarAddCircle :=
    memVMO_mul_of_isCircleValuedAE hf hcf hg hcg
  have hfg_circ : IsCircleValuedAE T (f * g) := hcf.mul hcg
  have h16_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 16 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨r₁, hr₁, hv₁⟩ := exists_pos_vmoModulus_lt hf h16_pos
  obtain ⟨r₂, hr₂, hv₂⟩ := exists_pos_vmoModulus_lt hg h16_pos
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hvf : TauCeti.vmoModulus f haarAddCircle r ≤ ENNReal.ofReal (1 / 16 : ℝ) :=
    (TauCeti.monotone_vmoModulus f haarAddCircle (min_le_left r₁ r₂)).trans hv₁.le
  have hvg : TauCeti.vmoModulus g haarAddCircle r ≤ ENNReal.ofReal (1 / 16 : ℝ) :=
    (TauCeti.monotone_vmoModulus g haarAddCircle (min_le_right r₁ r₂)).trans hv₂.le
  have hvfg : TauCeti.vmoModulus (f * g) haarAddCircle r < 1 / 2 := by
    refine (vmoModulus_mul_le_of_isCircleValuedAE
      hf.memBMO.locallyIntegrable.aestronglyMeasurable hcf
      hg.memBMO.locallyIntegrable.aestronglyMeasurable hcg r).trans_lt ?_
    have hsum : 2 * TauCeti.vmoModulus f haarAddCircle r +
        2 * TauCeti.vmoModulus g haarAddCircle r ≤
        2 * ENNReal.ofReal (1 / 16 : ℝ) + 2 * ENNReal.ofReal (1 / 16 : ℝ) := by gcongr
    refine hsum.trans_lt ?_
    rw [ofReal_one_div_two, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have h16_lt_half : ENNReal.ofReal (1 / 16 : ℝ) < 1 / 2 := by
    rw [ofReal_one_div_two]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hvf_half : TauCeti.vmoModulus f haarAddCircle r < 1 / 2 := hvf.trans_lt h16_lt_half
  have hvg_half : TauCeti.vmoModulus g haarAddCircle r < 1 / 2 := hvg.trans_lt h16_lt_half
  rw [vmoDegree_eq_circleMapDegree_of_vmoModulus_lt hfg_vmo hfg_circ hr hvfg,
    vmoDegree_eq_circleMapDegree_of_vmoModulus_lt hf hcf hr hvf_half,
    vmoDegree_eq_circleMapDegree_of_vmoModulus_lt hg hcg hr hvg_half, ← circleMapDegree_mul]
  refine circleMapDegree_eq_of_norm_sub_lt (z := circleBallAvg T (f * g) r)
    (w := fun x ↦ circleBallAvg T f r x * circleBallAvg T g r x) (fun _ ↦ rfl)
    (fun x ↦ by
      simp only [ContinuousMap.mul_apply, Circle.coe_mul, coe_circleBallAvgCircleMap_apply,
        norm_mul, Complex.ofReal_mul]
      exact (mul_div_mul_comm _ _ _ _).symm) fun x ↦ ?_
  set a := circleBallAvg T f r x
  set b := circleBallAvg T g r x
  have ha_gt : 1 / 2 < ‖a‖ := norm_circleBallAvg_pos_of_vmoModulus_lt hr hcf hvf_half x
  have hb_gt : 1 / 2 < ‖b‖ := norm_circleBallAvg_pos_of_vmoModulus_lt hr hcg hvg_half x
  have hab_gt : 1 / 4 < ‖a * b‖ := by rw [norm_mul]; nlinarith
  have henorm : ‖circleBallAvg T (f * g) r x - a * b‖ₑ ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
    refine (TauCeti.enorm_setAverage_sub_le_setLAverage
      hfg_vmo.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
      (haarAddCircle_ball_ne_zero x hr) (haarAddCircle_ball_lt_top x r).ne (a * b)).trans ?_
    refine ((setLAverage_enorm_mul_sub_mul_le
      hf.memBMO.locallyIntegrable.aestronglyMeasurable hcf hcg x r).trans (add_le_add
        (TauCeti.setLAverage_enorm_sub_setAverage_le_vmoModulus f haarAddCircle x le_rfl)
        (TauCeti.setLAverage_enorm_sub_setAverage_le_vmoModulus g haarAddCircle x le_rfl))).trans ?_
    refine (add_le_add hvf hvg).trans_eq ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm
  rw [toReal_eNorm, ENNReal.toReal_ofReal (by norm_num)] at hle
  linarith

/-- Pointwise complex conjugation (`star`) negates `vmoDegree`. -/
@[simp]
theorem vmoDegree_star (f : AddCircle T → ℂ) : vmoDegree (star f) = -vmoDegree f := by
  by_cases hf : TauCeti.MemVMO f haarAddCircle ∧ IsCircleValuedAE T f
  · have hsf : TauCeti.MemVMO (star f) haarAddCircle ∧ IsCircleValuedAE T (star f) :=
      ⟨memVMO_star hf.1, hf.2.star⟩
    obtain ⟨r, hr, hvmo⟩ := exists_pos_vmoModulus_lt hf.1 (by norm_num : (0 : ℝ≥0∞) < 1 / 2)
    have hvmo_s : TauCeti.vmoModulus (star f) haarAddCircle r < 1 / 2 := by rwa [vmoModulus_star]
    rw [vmoDegree_eq_circleMapDegree_of_vmoModulus_lt hsf.1 hsf.2 hr hvmo_s,
      vmoDegree_eq_circleMapDegree_of_vmoModulus_lt hf.1 hf.2 hr hvmo, ← circleMapDegree_inv]
    congr 1; ext x
    simp only [circleBallAvgCircleMap_apply, ContinuousMap.inv_apply]
    have heq : circleBallAvg T (star f) r x = conj (circleBallAvg T f r x) :=
      circleBallAvg_star f r x
    rw [← circleUnitProj_conj (circleBallAvg_ne_zero_of_vmoModulus_lt hr hf.2 hvmo x)]
    simp [heq]
  · have hsf : ¬ (TauCeti.MemVMO (star f) haarAddCircle ∧ IsCircleValuedAE T (star f)) := by
      rwa [memVMO_star_iff, isCircleValuedAE_star_iff]
    rw [vmoDegree_of_not_and hsf, vmoDegree_of_not_and hf, neg_zero]

/-- Pointwise inversion negates `vmoDegree` for every a.e. circle-valued map. -/
theorem vmoDegree_inv {f : AddCircle T → ℂ} (hcf : IsCircleValuedAE T f) :
    vmoDegree f⁻¹ = -vmoDegree f := by
  rw [vmoDegree_congr_ae (inv_ae_eq_star_of_isCircleValuedAE hcf), vmoDegree_star]

/-- Pointwise division subtracts `vmoDegree` on `VMO ∩ IsCircleValuedAE`. -/
theorem vmoDegree_div {f g : AddCircle T → ℂ}
    (hf : TauCeti.MemVMO f haarAddCircle) (hcf : IsCircleValuedAE T f)
    (hg : TauCeti.MemVMO g haarAddCircle) (hcg : IsCircleValuedAE T g) :
    vmoDegree (f / g) = vmoDegree f - vmoDegree g := by
  rw [div_eq_mul_inv, vmoDegree_mul hf hcf (memVMO_inv_of_isCircleValuedAE hg hcg) hcg.inv,
    vmoDegree_inv hcg, sub_eq_add_neg]

/-- Every constant map on `AddCircle T` has `vmoDegree` zero. -/
@[simp]
theorem vmoDegree_const (c : ℂ) : vmoDegree (fun _ : AddCircle T ↦ c) = 0 := by
  by_cases hc : ‖c‖ = 1
  · let u : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
    have hu : (fun _ : AddCircle T ↦ c) = fun x ↦ (ContinuousMap.const (AddCircle T) u x : ℂ) :=
      rfl
    rw [hu, vmoDegree_eq_circleMapDegree_of_continuous, circleMapDegree_const]
  · refine vmoDegree_of_not_isCircleValuedAE ?_
    rwa [isCircleValuedAE_const_iff]

@[simp]
theorem vmoDegree_one : vmoDegree (1 : AddCircle T → ℂ) = 0 := vmoDegree_const 1

/-! ### Local constancy of `vmoDegree` in `VMO + L^p` -/

/-- **Uniform ball-average stability of `vmoDegree`.** If `f` and `g` belong to `VMO` and are
circle-valued a.e., with VMO moduli `< 1 / 4` at scale `r > 0` and uniform `r`-ball average
distance `< 1 / 2`, then `vmoDegree g = vmoDegree f`. -/
theorem vmoDegree_eq_of_circleBallAvg_dist_lt {f g : AddCircle T → ℂ}
    (hf : TauCeti.MemVMO f haarAddCircle) (hcf : IsCircleValuedAE T f)
    (hg : TauCeti.MemVMO g haarAddCircle) (hcg : IsCircleValuedAE T g)
    {r : ℝ} (hr : 0 < r)
    (hvf : TauCeti.vmoModulus f haarAddCircle r < 1 / 4)
    (hvg : TauCeti.vmoModulus g haarAddCircle r < 1 / 4)
    (hdist : ∀ x : AddCircle T, ‖circleBallAvg T f r x - circleBallAvg T g r x‖ < 1 / 2) :
    vmoDegree g = vmoDegree f := by
  have h14_lt : (1 / 4 : ℝ≥0∞) < 1 / 2 := by
    rw [ofReal_one_div_four, ofReal_one_div_two]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  rw [vmoDegree_eq_circleMapDegree_of_vmoModulus_lt hg hcg hr (hvg.trans h14_lt),
    vmoDegree_eq_circleMapDegree_of_vmoModulus_lt hf hcf hr (hvf.trans h14_lt)]
  refine circleMapDegree_eq_of_norm_sub_lt (z := circleBallAvg T g r) (w := circleBallAvg T f r)
    (fun _ ↦ rfl) (fun _ ↦ rfl) fun x ↦ ?_
  have hfnorm := sub_lt_norm_circleBallAvg_of_vmoModulus_lt hcf hr (by norm_num : (0 : ℝ) < 1 / 4)
    (ofReal_one_div_four ▸ hvf) x
  rw [norm_sub_rev]
  linarith [hdist x]

/-- **Quantitative local constancy of `vmoDegree` in `VMO + L^p` (`1 ≤ p < ∞`).** Given
`f ∈ VMO` circle-valued a.e. and `1 ≤ p < ∞`, there exist `r > 0` and `δ > 0` with
`η_f(r) < 1 / 4` such that every circle-valued `g ∈ VMO` satisfying `η_g(r) < 1 / 4` and
`‖g - f‖_{L^p} < δ` has `vmoDegree g = vmoDegree f`. -/
theorem exists_vmoModulus_eLpNorm_vmoDegree_eq {f : AddCircle T → ℂ}
    (hf : TauCeti.MemVMO f haarAddCircle) (hcf : IsCircleValuedAE T f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ r > 0, ∃ δ > 0, TauCeti.vmoModulus f haarAddCircle r < 1 / 4 ∧
      ∀ g : AddCircle T → ℂ, TauCeti.MemVMO g haarAddCircle → IsCircleValuedAE T g →
        TauCeti.vmoModulus g haarAddCircle r < 1 / 4 →
        eLpNorm (g - f) p haarAddCircle < ENNReal.ofReal δ →
        vmoDegree g = vmoDegree f := by
  have h14_pos : (0 : ℝ≥0∞) < 1 / 4 := by
    rw [ofReal_one_div_four]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨r, hr, hvf⟩ := exists_pos_vmoModulus_lt hf h14_pos
  set mr : ℝ≥0∞ := haarAddCircle (Metric.ball (0 : AddCircle T) r)
  have hmr0 : mr ≠ 0 := haarAddCircle_ball_ne_zero 0 hr
  have hmr_top : mr ≠ ∞ := (haarAddCircle_ball_lt_top 0 r).ne
  set K : ℝ≥0∞ := mr ^ (-(p.toReal)⁻¹)
  have hK0 : K ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hmr0) hmr_top).ne'
  have hKtop : K ≠ ∞ := by
    dsimp only [K]; rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hmr0) hmr_top).ne'
  have hKreal : 0 < K.toReal := ENNReal.toReal_pos hK0 hKtop
  let δ : ℝ := (1 / 2) / K.toReal
  refine ⟨r, hr, δ, div_pos (by norm_num) hKreal, hvf, fun g hg hcg hvg hLp ↦ ?_⟩
  refine vmoDegree_eq_of_circleBallAvg_dist_lt hf hcf hg hcg hr hvf hvg fun x ↦ ?_
  have hsub_avg : circleBallAvg T f r x - circleBallAvg T g r x =
      -(⨍ y in Metric.ball x r, (g - f) y ∂haarAddCircle) := by
    rw [circleBallAvg_def, circleBallAvg_def, ← neg_sub,
      ← average_sub (integrable_of_memBMO hg.memBMO).integrableOn
        (integrable_of_memBMO hf.memBMO).integrableOn]
  have henorm : ‖circleBallAvg T f r x - circleBallAvg T g r x‖ₑ < ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [hsub_avg, eNorm_neg]
    calc ‖⨍ y in Metric.ball x r, (g - f) y ∂haarAddCircle‖ₑ
        ≤ haarAddCircle (Metric.ball x r) ^ (-(p.toReal)⁻¹) *
            eLpNorm (g - f) p (haarAddCircle.restrict (Metric.ball x r)) :=
          TauCeti.enorm_setAverage_le hp hp'
      _ ≤ K * eLpNorm (g - f) p haarAddCircle := by
          rw [Measure.addHaar_ball_center haarAddCircle x r]; gcongr
          exact Measure.le_iff'.mp Measure.restrict_le_self
      _ < K * ENNReal.ofReal δ := ENNReal.mul_lt_mul_right hK0 hKtop hLp
      _ = ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [← ENNReal.ofReal_toReal hKtop, ← ENNReal.ofReal_mul hKreal.le,
            mul_div_cancel₀ _ hKreal.ne']
  rw [← ofReal_norm] at henorm
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp henorm

/-! ### Concrete positive and sharpness witnesses -/

/-- Every Fourier character `fourier n` on `AddCircle T` has vanishing mean oscillation. -/
theorem memVMO_fourier (n : ℤ) :
    TauCeti.MemVMO (fun x : AddCircle T ↦ fourier n x) haarAddCircle :=
  memVMO_of_continuous (fourier n).continuous

/-- The `n`-th Fourier character `fourier n` on `AddCircle T` has VMO winding degree `n`. -/
theorem vmoDegree_fourier (n : ℤ) : vmoDegree (fun x : AddCircle T ↦ fourier n x) = n := by
  have heq : (fun x : AddCircle T ↦ fourier n x) = fun x ↦ (fourierCircle n x : ℂ) := rfl
  rw [heq, vmoDegree_eq_circleMapDegree_of_continuous, circleMapDegree_fourierCircle]

/-- Multiplying a circle-valued `VMO` map `f` by `fourier n` shifts its `vmoDegree` by `n`. -/
theorem vmoDegree_fourier_mul (n : ℤ) {f : AddCircle T → ℂ}
    (hf : TauCeti.MemVMO f haarAddCircle) (hcf : IsCircleValuedAE T f) :
    vmoDegree (fun x : AddCircle T ↦ fourier n x * f x) = n + vmoDegree f := by
  change vmoDegree ((fun x : AddCircle T ↦ fourier n x) * f) = n + vmoDegree f
  rw [vmoDegree_mul (memVMO_fourier n) (isCircleValuedAE_fourier n) hf hcf, vmoDegree_fourier]

variable (T) in
/-- **Antipodal half-circle step map** on `AddCircle T`, equal to `1` on `[0, T / 2)` (via
`equivIco T 0`) and `-1` on `[T / 2, T)`. -/
def halfCircleStep (x : AddCircle T) : ℂ :=
  if (equivIco T 0 x : ℝ) < T / 2 then 1 else -1

variable (T) in
/-- Definitional unfolding of `AddCircle.halfCircleStep`. -/
theorem halfCircleStep_def (x : AddCircle T) :
    halfCircleStep T x = if (equivIco T 0 x : ℝ) < T / 2 then 1 else -1 := by rfl

@[simp]
theorem norm_halfCircleStep (x : AddCircle T) : ‖halfCircleStep T x‖ = 1 := by
  rw [halfCircleStep_def]; split_ifs <;> simp

/-- `halfCircleStep T` is circle-valued almost everywhere. -/
theorem isCircleValuedAE_halfCircleStep : IsCircleValuedAE T (halfCircleStep T) :=
  ae_of_all _ norm_halfCircleStep

private theorem measurable_halfCircleStep : Measurable (halfCircleStep T) :=
  Measurable.ite
    (measurableSet_lt (measurable_subtype_coe.comp (measurableEquivIco T 0).measurable)
      measurable_const)
    measurable_const measurable_const

/-- `halfCircleStep T` belongs to `TauCeti.MemBMO` with respect to `haarAddCircle`. -/
theorem memBMO_halfCircleStep : TauCeti.MemBMO (halfCircleStep T) haarAddCircle :=
  isCircleValuedAE_halfCircleStep.memBMO measurable_halfCircleStep.aestronglyMeasurable

/-- **Sharpness lower bound on VMO modulus.** Because `halfCircleStep T` jumps between `1` and `-1`
across `0 : AddCircle T`, its VMO modulus satisfies `1 ≤ η(r)` at every positive scale `r > 0`. -/
theorem one_le_vmoModulus_halfCircleStep {r : ℝ} (hr : 0 < r) :
    1 ≤ TauCeti.vmoModulus (halfCircleStep T) haarAddCircle r := by
  set s : ℝ := min r (T / 2)
  have hs0 : 0 < s := lt_min hr (half_pos hT.out)
  have hsT : s ≤ T / 2 := min_le_right r (T / 2)
  set B := Metric.ball (0 : AddCircle T) s
  set m := ⨍ z in B, halfCircleStep T z ∂haarAddCircle
  suffices hosc : 1 ≤ ⨍⁻ y in B, ‖halfCircleStep T y - m‖ₑ ∂haarAddCircle from
    hosc.trans (TauCeti.setLAverage_enorm_sub_setAverage_le_vmoModulus
      (halfCircleStep T) haarAddCircle 0 (min_le_left r (T / 2)))
  have hmemB {t : ℝ} (ht : |t| < s) : (t : AddCircle T) ∈ B := by
    have htabs : |t| ≤ |T| / 2 := by rw [abs_of_pos hT.out]; exact ht.le.trans hsT
    rwa [Metric.mem_ball, dist_zero_right, (norm_coe_eq_abs_iff T hT.out.ne').mpr htabs]
  have hneg_eq : ∀ t ∈ Set.Ioo (-s) 0,
      B.indicator (fun y ↦ ‖halfCircleStep T y - m‖ₑ) (t : AddCircle T) = ‖(-1 : ℂ) - m‖ₑ := by
    intro t ht
    have hcoe : (t : AddCircle T) = ((t + T : ℝ) : AddCircle T) := by
      rw [coe_add, coe_period, add_zero]
    have hmem : t + T ∈ Set.Ico 0 (0 + T) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Set.indicator_of_mem (hmemB (abs_lt.mpr ⟨ht.1, ht.2.trans hs0⟩)), hcoe, halfCircleStep_def,
      equivIco_coe_of_mem hmem]
    split_ifs with hlt
    · exfalso; linarith [ht.1]
    · rfl
  have hpos_eq : ∀ t ∈ Set.Ioo 0 s,
      B.indicator (fun y ↦ ‖halfCircleStep T y - m‖ₑ) (t : AddCircle T) = ‖(1 : ℂ) - m‖ₑ := by
    intro t ht
    have hmem : t ∈ Set.Ico 0 (0 + T) := ⟨ht.1.le, by linarith [ht.2]⟩
    rw [Set.indicator_of_mem (hmemB (abs_lt.mpr ⟨(neg_neg_of_pos hs0).trans ht.1, ht.2⟩)),
      halfCircleStep_def, equivIco_coe_of_mem hmem]
    split_ifs with hlt
    · rfl
    · exfalso; linarith [ht.2]
  have hvol_int : ENNReal.ofReal (2 * s) ≤ ∫⁻ y in B, ‖halfCircleStep T y - m‖ₑ ∂volume := by
    rw [← lintegral_indicator measurableSet_ball, ← AddCircle.lintegral_preimage T (-(T / 2))]
    have hsub : Set.Ioo (-s) 0 ∪ Set.Ioo 0 s ⊆ Set.Ioc (-(T / 2)) (-(T / 2) + T) := by
      rintro t (ht | ht) <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdisj : Disjoint (Set.Ioo (-s) 0) (Set.Ioo 0 s) :=
      Set.disjoint_left.mpr fun _ ht1 ht2 ↦ (ht1.2.trans ht2.1).false
    have htri : (2 : ℝ≥0∞) ≤ ‖(-1 : ℂ) - m‖ₑ + ‖(1 : ℂ) - m‖ₑ := by
      have h2 : ‖(1 : ℂ) - (-1 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm]; norm_num
      calc (2 : ℝ≥0∞) = ‖((1 : ℂ) - m) - ((-1 : ℂ) - m)‖ₑ := by rw [sub_sub_sub_cancel_right, h2]
        _ ≤ ‖(1 : ℂ) - m‖ₑ + ‖(-1 : ℂ) - m‖ₑ := eNorm_sub_le
        _ = ‖(-1 : ℂ) - m‖ₑ + ‖(1 : ℂ) - m‖ₑ := add_comm _ _
    calc ENNReal.ofReal (2 * s)
        = ENNReal.ofReal s * 2 := by
            rw [mul_comm (2 : ℝ) s, ENNReal.ofReal_mul hs0.le, ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal s * (‖(-1 : ℂ) - m‖ₑ + ‖(1 : ℂ) - m‖ₑ) := by gcongr
      _ = (∫⁻ _ in Set.Ioo (-s) 0, ‖(-1 : ℂ) - m‖ₑ) +
            ∫⁻ _ in Set.Ioo 0 s, ‖(1 : ℂ) - m‖ₑ := by
            rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioo, Real.volume_Ioo,
              sub_neg_eq_add, zero_add, sub_zero, mul_comm _ (ENNReal.ofReal s),
              mul_comm _ (ENNReal.ofReal s), mul_add]
      _ = (∫⁻ t in Set.Ioo (-s) 0,
            B.indicator (fun y ↦ ‖halfCircleStep T y - m‖ₑ) (t : AddCircle T)) +
          ∫⁻ t in Set.Ioo 0 s,
            B.indicator (fun y ↦ ‖halfCircleStep T y - m‖ₑ) (t : AddCircle T) := by
            rw [setLIntegral_congr_fun measurableSet_Ioo hneg_eq,
              setLIntegral_congr_fun measurableSet_Ioo hpos_eq]
      _ = ∫⁻ t in Set.Ioo (-s) 0 ∪ Set.Ioo 0 s,
            B.indicator (fun y ↦ ‖halfCircleStep T y - m‖ₑ) (t : AddCircle T) :=
            (lintegral_union measurableSet_Ioo hdisj).symm
      _ ≤ ∫⁻ t in Set.Ioc (-(T / 2)) (-(T / 2) + T),
            B.indicator (fun y ↦ ‖halfCircleStep T y - m‖ₑ) (t : AddCircle T) :=
            lintegral_mono_set hsub
  rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (Or.inl (haarAddCircle_ball_ne_zero 0 hs0))
      (Or.inl (haarAddCircle_ball_lt_top 0 s).ne), one_mul,
    haarAddCircle_ball_eq_ofReal 0 hs0.le hsT, haarAddCircle_eq_smul_volume,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  calc ENNReal.ofReal (2 * s / T)
      = (ENNReal.ofReal T)⁻¹ * ENNReal.ofReal (2 * s) := by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hT.out.le),
            ENNReal.ofReal_inv_of_pos hT.out]
    _ ≤ (ENNReal.ofReal T)⁻¹ * ∫⁻ y in B, ‖halfCircleStep T y - m‖ₑ ∂volume := by gcongr

/-- **BMO-not-VMO sharpness witness.** Although `halfCircleStep T` is circle-valued everywhere and
belongs to `BMO`, it does **not** belong to `VMO` on `AddCircle T`. -/
theorem not_memVMO_halfCircleStep : ¬ TauCeti.MemVMO (halfCircleStep T) haarAddCircle := by
  intro h
  obtain ⟨r, hr, hlt⟩ := exists_pos_vmoModulus_lt h (by norm_num : (0 : ℝ≥0∞) < 1 / 2)
  have h1 : (1 : ℝ≥0∞) < 1 / 2 := (one_le_vmoModulus_halfCircleStep hr).trans_lt hlt
  norm_num at h1

end VmoDegreeTheory

end AddCircle
