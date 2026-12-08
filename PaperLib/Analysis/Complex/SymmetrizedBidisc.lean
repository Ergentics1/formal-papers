module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Sqrt

/-!
# Elliptical Domains, the Zhukovskii Map, and the Symmetrized Bidisc

Complex-analytic geometry of concentric ellipses $G_\delta, K_\delta, \Gamma_\delta$, the
Zhukovskii map $f_\delta(z) = z^{-1} + \delta z$ and annulus projection $\pi_\delta(z) = z +
\delta / z$, maximal inscribed discs in $K_\delta$, symmetric holomorphic functions on $R_\delta$,
and the symmetrized bidisc $G \subseteq \mathbb{C}^2$ with the Waring--Lagrange theorem.

## Main declarations

* `Complex.closedEllipse`, `Complex.openEllipse`, `Complex.ellipseBoundary`,
  `Complex.openUnitAnnulus`, `Complex.closedUnitAnnulus`: elliptical domains and concentric annuli
  with `@[simp, grind =]` APIs.
* `Complex.zhukovskii`, `Complex.annulusToEllipse`: bijections onto $\mathbb{C} \setminus K_\delta$,
  2-to-1 and focus fibers on $R_\delta$ and $A_\delta$, boundary image $\Gamma_\delta$, and
  inward-normal supporting half-plane characterization of $K_\delta$.
* `Complex.maxEllipseDiscRadius`, `Complex.maxEllipseDiscRadius_eq`,
  `Complex.add_mem_closedEllipse_of_norm_le`: maximal inscribed disc radius in $K_\delta$.
* `Complex.exists_holomorphic_comp_annulusToEllipse_iff`: holomorphic factorization on $R_\delta$.
* `Complex.symmetrizationMap`, `Complex.symmetrizedBidisc`, `Complex.mem_symmetrizedBidisc_iff`,
  `Complex.mem_symmetrizedBidisc_real_iff`, `Complex.waring_lagrange_symmetrizedBidisc`.
-/

@[expose] public section

namespace Complex

open Filter Metric Real Set Topology
open scoped Pointwise

section EllipticalDomains

/-- The closed elliptical domain $K_\delta$. -/
def closedEllipse (δ : ℝ) : Set ℂ :=
  {z | z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2 ≤ 1}

/-- Definitional formula for `Complex.closedEllipse`. -/
theorem closedEllipse_def (δ : ℝ) :
    closedEllipse δ = {z | z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2 ≤ 1} := rfl

@[simp, grind =] theorem mem_closedEllipse (δ : ℝ) (z : ℂ) :
    z ∈ closedEllipse δ ↔ z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2 ≤ 1 := Iff.rfl

/-- The open elliptical domain $G_\delta$. -/
def openEllipse (δ : ℝ) : Set ℂ :=
  {z | z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2 < 1}

/-- Definitional formula for `Complex.openEllipse`. -/
theorem openEllipse_def (δ : ℝ) :
    openEllipse δ = {z | z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2 < 1} := rfl

@[simp, grind =] theorem mem_openEllipse (δ : ℝ) (z : ℂ) :
    z ∈ openEllipse δ ↔ z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2 < 1 := Iff.rfl

/-- The elliptical boundary $\Gamma_\delta$. -/
def ellipseBoundary (δ : ℝ) : Set ℂ :=
  {z | z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2 = 1}

/-- Definitional formula for `Complex.ellipseBoundary`. -/
theorem ellipseBoundary_def (δ : ℝ) :
    ellipseBoundary δ = {z | z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2 = 1} := rfl

@[simp, grind =] theorem mem_ellipseBoundary (δ : ℝ) (z : ℂ) :
    z ∈ ellipseBoundary δ ↔ z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2 = 1 := Iff.rfl

/-- The open concentric annulus $R_\delta = \{z \in \mathbb{C} : \delta < \|z\| < 1\}$. -/
def openUnitAnnulus (δ : ℝ) : Set ℂ := {z | δ < ‖z‖ ∧ ‖z‖ < 1}

/-- Definitional formula for `Complex.openUnitAnnulus`. -/
theorem openUnitAnnulus_def (δ : ℝ) : openUnitAnnulus δ = {z | δ < ‖z‖ ∧ ‖z‖ < 1} := rfl

@[simp, grind =] theorem mem_openUnitAnnulus (δ : ℝ) (z : ℂ) :
    z ∈ openUnitAnnulus δ ↔ δ < ‖z‖ ∧ ‖z‖ < 1 := Iff.rfl

/-- The closed concentric annulus $\overline{R_\delta} = \{z : \delta \le \|z\| \le 1\}$. -/
def closedUnitAnnulus (δ : ℝ) : Set ℂ := {z | δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

/-- Definitional formula for `Complex.closedUnitAnnulus`. -/
theorem closedAnnulus_def (δ : ℝ) : closedUnitAnnulus δ = {z | δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := rfl

@[simp, grind =] theorem mem_closedUnitAnnulus (δ : ℝ) (z : ℂ) :
    z ∈ closedUnitAnnulus δ ↔ δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := Iff.rfl

private lemma re_sq_add_im_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  simp only [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]

private lemma norm_of_re_sq_add_im_sq_eq_one {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg z), ← re_sq_add_im_sq, h, Real.sqrt_one]

/-- At $\delta = 0$, `closedEllipse 0` equals `Metric.closedBall 0 1`. -/
theorem closedEllipse_zero : closedEllipse 0 = Metric.closedBall 0 1 := by
  ext z; simp [re_sq_add_im_sq, sq_le_one_iff₀ (norm_nonneg z)]

/-- At $\delta = 0$, `openEllipse 0` equals `Metric.ball 0 1`. -/
theorem openEllipse_zero : openEllipse 0 = Metric.ball 0 1 := by
  ext z; simp [re_sq_add_im_sq, sq_lt_one_iff₀ (norm_nonneg z)]

/-- The open ellipse $G_\delta$ is contained in $K_\delta$. -/
theorem openEllipse_subset_closedEllipse (δ : ℝ) : openEllipse δ ⊆ closedEllipse δ :=
  fun _ hz ↦ le_of_lt ((mem_openEllipse δ _).mp hz)

/-- The elliptical boundary $\Gamma_\delta$ is contained in $K_\delta$. -/
theorem ellipseBoundary_subset_closedEllipse (δ : ℝ) : ellipseBoundary δ ⊆ closedEllipse δ :=
  fun _ hz ↦ le_of_eq ((mem_ellipseBoundary δ _).mp hz)

/-- The set difference $K_\delta \setminus G_\delta$ equals $\Gamma_\delta$. -/
theorem closedEllipse_diff_openEllipse (δ : ℝ) :
    closedEllipse δ \ openEllipse δ = ellipseBoundary δ := by ext z; simp [le_antisymm_iff]

/-- The origin belongs to the open ellipse $G_\delta$. -/
theorem zero_mem_openEllipse (δ : ℝ) : (0 : ℂ) ∈ openEllipse δ := by simp

/-- The closed ellipse $K_\delta$ is closed in $\mathbb{C}$. -/
theorem isClosed_closedEllipse (δ : ℝ) : IsClosed (closedEllipse δ) :=
  isClosed_le (by fun_prop) continuous_const

/-- The open ellipse $G_\delta$ is open in $\mathbb{C}$. -/
theorem isOpen_openEllipse (δ : ℝ) : IsOpen (openEllipse δ) :=
  isOpen_lt (by fun_prop) continuous_const

/-- For $\delta \in [0, 1)$, $K_\delta \subseteq \overline{B}(0, 1 + \delta)$. -/
theorem closedEllipse_subset_closedBall {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    closedEllipse δ ⊆ Metric.closedBall (0 : ℂ) (1 + δ) := fun z hz ↦ by
  rw [mem_closedEllipse] at hz; rw [mem_closedBall, dist_zero_right]
  have him := div_le_div_of_nonneg_left (sq_nonneg z.im) (by positivity : 0 < (1 - δ) ^ 2)
    (by nlinarith : (1 - δ) ^ 2 ≤ (1 + δ) ^ 2)
  exact (abs_le_of_sq_le_sq' ((div_le_one (by positivity)).mp
    (by rw [← re_sq_add_im_sq, add_div]; linarith)) (by linarith)).2

/-- For $\delta \in [0, 1)$, the closed ellipse $K_\delta$ is compact. -/
theorem isCompact_closedEllipse {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsCompact (closedEllipse δ) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (1 + δ)) (isClosed_closedEllipse δ)
    (closedEllipse_subset_closedBall hδ0 hδ1)

private lemma ellipse_quad_comb (δ a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : ℂ) :
    (a • x + b • y).re ^ 2 / (1 + δ) ^ 2 + (a • x + b • y).im ^ 2 / (1 - δ) ^ 2 ≤
      a * (x.re ^ 2 / (1 + δ) ^ 2 + x.im ^ 2 / (1 - δ) ^ 2) +
        b * (y.re ^ 2 / (1 + δ) ^ 2 + y.im ^ 2 / (1 - δ) ^ 2) := by
  have hsq (u v : ℝ) : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    have : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      linear_combination (a * u ^ 2 + b * v ^ 2) * hab.symm
    nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have h1 := div_le_div_of_nonneg_right (hsq x.re y.re) (sq_nonneg (1 + δ))
  have h2 := div_le_div_of_nonneg_right (hsq x.im y.im) (sq_nonneg (1 - δ))
  linarith [show (a * x.re ^ 2 + b * y.re ^ 2) / (1 + δ) ^ 2 +
      (a * x.im ^ 2 + b * y.im ^ 2) / (1 - δ) ^ 2 =
      a * (x.re ^ 2 / (1 + δ) ^ 2 + x.im ^ 2 / (1 - δ) ^ 2) +
        b * (y.re ^ 2 / (1 + δ) ^ 2 + y.im ^ 2 / (1 - δ) ^ 2) by ring]

/-- The closed ellipse $K_\delta$ is convex. -/
theorem convex_closedEllipse (δ : ℝ) : Convex ℝ (closedEllipse δ) :=
  fun x hx y hy a b ha hb hab ↦ (mem_closedEllipse δ _).mpr
    ((ellipse_quad_comb δ a b ha hb hab x y).trans
      (by nlinarith [(mem_closedEllipse δ x).mp hx, (mem_closedEllipse δ y).mp hy]))

/-- The open ellipse $G_\delta$ is convex. -/
theorem convex_openEllipse (δ : ℝ) : Convex ℝ (openEllipse δ) :=
  fun x hx y hy a b ha hb hab ↦ by
    refine (mem_openEllipse δ _).mpr ((ellipse_quad_comb δ a b ha hb hab x y).trans_lt ?_)
    rcases eq_or_lt_of_le ha with rfl | _
    · simp only [zero_add] at hab; subst hab; simpa using (mem_openEllipse δ y).mp hy
    · nlinarith [(mem_openEllipse δ x).mp hx, (mem_openEllipse δ y).mp hy]

/-- Radial scaling by $s \in [0, 1)$ maps $K_\delta$ into $G_\delta$. -/
theorem smul_mem_openEllipse_of_mem_closedEllipse {δ s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {z : ℂ} (hz : z ∈ closedEllipse δ) : s • z ∈ openEllipse δ := by
  rw [mem_closedEllipse] at hz; rw [mem_openEllipse, Complex.real_smul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, show (s * z.re) ^ 2 / (1 + δ) ^ 2 + (s * z.im) ^ 2 / (1 - δ) ^ 2 =
      s ^ 2 * (z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2) by ring]
  exact (mul_le_of_le_one_right (sq_nonneg s) hz).trans_lt (by nlinarith)

/-- Setwise radial scaling $s K_\delta \subseteq G_\delta$ for $s \in [0, 1)$. -/
theorem smul_closedEllipse_subset_openEllipse (δ : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    s • closedEllipse δ ⊆ openEllipse δ :=
  fun _ ⟨_, hz, e⟩ ↦ e ▸ smul_mem_openEllipse_of_mem_closedEllipse hs0 hs1 hz

/-- The closure of $G_\delta$ equals $K_\delta$. -/
theorem closure_openEllipse (δ : ℝ) : closure (openEllipse δ) = closedEllipse δ := by
  refine Subset.antisymm (closure_minimal (openEllipse_subset_closedEllipse δ)
    (isClosed_closedEllipse δ)) fun z hz ↦ mem_closure_iff_nhds.mpr fun U hU ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ t • z) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) • z)) :=
    (continuous_id.smul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [one_smul] at hlim
  obtain ⟨t, htU, ht0, ht1⟩ := ((hlim.eventually hU).and (Ico_mem_nhdsLT zero_lt_one)).exists
  exact ⟨t • z, htU, smul_mem_openEllipse_of_mem_closedEllipse ht0 ht1 hz⟩

/-- The interior of $K_\delta$ equals $G_\delta$. -/
theorem interior_closedEllipse (δ : ℝ) : interior (closedEllipse δ) = openEllipse δ := by
  refine Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal (openEllipse_subset_closedEllipse δ) (isOpen_openEllipse δ))
  rcases eq_or_ne z 0 with rfl | hz0
  · exact zero_mem_openEllipse δ
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set c : ℝ := 1 + r / (2 * ‖z‖); have hc_pos : 0 < c := by positivity
    have hw_mem : c • z ∈ closedEllipse δ := interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, Complex.real_smul,
        show (c : ℂ) * z - z = ((r / (2 * ‖z‖) : ℝ) : ℂ) * z by
          simp only [c, Complex.ofReal_add, Complex.ofReal_one]; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [show r / (2 * ‖z‖) * ‖z‖ = r / 2 by field_simp]))
    rw [show z = c⁻¹ • (c • z) by rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]]
    have h1c : 1 < c := by simp only [c]; linarith [div_pos hr (by positivity : 0 < 2 * ‖z‖)]
    exact smul_mem_openEllipse_of_mem_closedEllipse (inv_nonneg.mpr hc_pos.le)
      (inv_lt_one_of_one_lt₀ h1c) hw_mem

/-- For $\delta \in [0, 1)$, $\overline{B}(0, 1 - \delta) \subseteq K_\delta$. -/
theorem closedBall_subset_closedEllipse {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Metric.closedBall (0 : ℂ) (1 - δ) ⊆ closedEllipse δ := fun z hz ↦ by
  rw [mem_closedBall, dist_zero_right] at hz; rw [mem_closedEllipse]
  have h1 : 0 < 1 - δ := sub_pos.mpr hδ1
  have hzn : (z.re ^ 2 + z.im ^ 2) / (1 - δ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos h1)).mpr
    (by rw [re_sq_add_im_sq]; exact pow_le_pow_left₀ (norm_nonneg z) hz 2)
  have hre := div_le_div_of_nonneg_left (sq_nonneg z.re) (sq_pos_of_pos h1)
    (by nlinarith : (1 - δ) ^ 2 ≤ (1 + δ) ^ 2)
  rw [add_div] at hzn; linarith

/-- The open annulus $R_\delta$ is open in $\mathbb{C}$. -/
theorem isOpen_openUnitAnnulus (δ : ℝ) : IsOpen (openUnitAnnulus δ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The closed annulus $\overline{R_\delta}$ is closed in $\mathbb{C}$. -/
theorem isClosed_closedAnnulus (δ : ℝ) : IsClosed (closedUnitAnnulus δ) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

/-- The closed annulus $\overline{R_\delta}$ is compact in $\mathbb{C}$. -/
theorem isCompact_closedUnitAnnulus (δ : ℝ) : IsCompact (closedUnitAnnulus δ) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1) (isClosed_closedAnnulus δ)
    fun _ hz ↦ mem_closedBall_zero_iff.mpr hz.2

/-- The open annulus $R_\delta$ is contained in $\overline{R_\delta}$. -/
theorem openAnnulus_subset_closedAnnulus (δ : ℝ) : openUnitAnnulus δ ⊆ closedUnitAnnulus δ :=
  fun _ hz ↦ ⟨le_of_lt hz.1, le_of_lt hz.2⟩

end EllipticalDomains

section Zhukovskii

/-- The Zhukovskii map $f_\delta(z) = z^{-1} + \delta z$. -/
noncomputable def zhukovskii (δ : ℝ) (z : ℂ) : ℂ := z⁻¹ + (δ : ℂ) * z

/-- Definitional formula for `Complex.zhukovskii`. -/
theorem zhukovskii_def (δ : ℝ) (z : ℂ) : zhukovskii δ z = z⁻¹ + (δ : ℂ) * z := rfl

@[simp, grind =] theorem zhukovskii_apply (δ : ℝ) (z : ℂ) :
    zhukovskii δ z = z⁻¹ + (δ : ℂ) * z := rfl

/-- The annulus-to-ellipse projection $\pi_\delta(z) = z + \delta / z = f_\delta(z^{-1})$. -/
noncomputable def annulusToEllipse (δ : ℝ) (z : ℂ) : ℂ := z + (δ : ℂ) / z

/-- Definitional formula for `Complex.annulusToEllipse`. -/
theorem annulusToEllipse_def (δ : ℝ) (z : ℂ) : annulusToEllipse δ z = z + (δ : ℂ) / z := rfl

@[simp, grind =] theorem annulusToEllipse_apply (δ : ℝ) (z : ℂ) :
    annulusToEllipse δ z = z + (δ : ℂ) / z := rfl

/-- Relation $f_\delta(z^{-1}) = \pi_\delta(z)$. -/
theorem zhukovskii_inv (δ : ℝ) (z : ℂ) : zhukovskii δ z⁻¹ = annulusToEllipse δ z := by
  simp [div_eq_mul_inv]

/-- Invariance of $\pi_\delta$ under $z \mapsto \delta / z$ for $\delta \ne 0$. -/
theorem annulusToEllipse_inv {δ : ℝ} (hδ : δ ≠ 0) (z : ℂ) :
    annulusToEllipse δ ((δ : ℂ) / z) = annulusToEllipse δ z := by
  by_cases hz : z = 0 <;> simp [hz, div_div_cancel₀ (Complex.ofReal_ne_zero.mpr hδ), add_comm]

private lemma zhukovskii_re_im (δ : ℝ) (z : ℂ) :
    (zhukovskii δ z).re = z.re / ‖z‖ ^ 2 + δ * z.re ∧
    (zhukovskii δ z).im = -z.im / ‖z‖ ^ 2 + δ * z.im := by
  simp [Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq]

private lemma one_sub_ellipse_quadratic_zhukovskii {δ : ℝ} (hδp : 1 + δ ≠ 0)
    (hδn : 1 - δ ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    1 - ((zhukovskii δ z).re ^ 2 / (1 + δ) ^ 2 + (zhukovskii δ z).im ^ 2 / (1 - δ) ^ 2) =
      (‖z‖ ^ 2 - 1) * (1 - δ ^ 2 * ‖z‖ ^ 2) / ‖z‖ ^ 4 *
        (z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2) := by
  have hz2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := (re_sq_add_im_sq z).symm
  have hz4 : ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [← hz2]; ring
  have hreim : z.re ^ 2 + z.im ^ 2 ≠ 0 := hz2 ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  rw [(zhukovskii_re_im δ z).1, (zhukovskii_re_im δ z).2, hz2, hz4]
  field_simp [hδp, hδn, hreim]; ring

private lemma zhukovskii_mem_ellipse_iff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : ℂ} (hz : z ≠ 0) :
    (zhukovskii δ z ∈ openEllipse δ ↔ 1 < ‖z‖ ∧ ‖z‖ < 1 / δ) ∧
    (zhukovskii δ z ∈ closedEllipse δ ↔ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / δ) := by
  have h1 := one_sub_ellipse_quadratic_zhukovskii (δ := δ) (by linarith) (by linarith) hz
  have hw : 0 < z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2 := by
    by_cases hx : z.re = 0
    · exact add_pos_of_nonneg_of_pos (by positivity)
        (div_pos (sq_pos_of_ne_zero fun hy ↦ hz (Complex.ext hx hy)) (by positivity))
    · exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero hx) (by positivity))
        (by positivity)
  have hz4 : 0 < ‖z‖ ^ 4 := pow_pos (norm_pos_iff.mpr hz) 4
  have hno : ¬(‖z‖ ^ 2 - 1 ≤ 0 ∧ 1 - δ ^ 2 * ‖z‖ ^ 2 ≤ 0) := fun ⟨_, _⟩ ↦ by
    have : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
    have hnn := mul_nonneg hδ0.le (norm_nonneg z)
    have : 1 / δ ≤ ‖z‖ := (div_le_iff₀' hδ0).mpr (by nlinarith)
    linarith [show (1 : ℝ) < 1 / δ by rw [one_div]; exact (one_lt_inv₀ hδ0).mpr hδ1]
  have hb_lt : 0 < 1 - δ ^ 2 * ‖z‖ ^ 2 ↔ ‖z‖ < 1 / δ := by
    rw [sub_pos, lt_div_iff₀' hδ0, show δ ^ 2 * ‖z‖ ^ 2 = (δ * ‖z‖) ^ 2 by ring]
    exact sq_lt_one_iff₀ (mul_nonneg hδ0.le (norm_nonneg z))
  have hb_le : 0 ≤ 1 - δ ^ 2 * ‖z‖ ^ 2 ↔ ‖z‖ ≤ 1 / δ := by
    rw [sub_nonneg, le_div_iff₀' hδ0, show δ ^ 2 * ‖z‖ ^ 2 = (δ * ‖z‖) ^ 2 by ring]
    exact sq_le_one_iff₀ (mul_nonneg hδ0.le (norm_nonneg z))
  refine ⟨?_, ?_⟩
  · rw [mem_openEllipse, ← sub_pos, h1, mul_pos_iff_of_pos_right hw,
      div_pos_iff_of_pos_right hz4, mul_pos_iff, sub_pos.trans (one_lt_sq_iff₀ (norm_nonneg z)),
      hb_lt]
    exact ⟨fun h ↦ h.elim id fun ⟨ha, hb⟩ ↦ absurd ⟨ha.le, hb.le⟩ hno, Or.inl⟩
  · rw [mem_closedEllipse, ← sub_nonneg, h1]
    have hnn : 0 ≤ (‖z‖ ^ 2 - 1) * (1 - δ ^ 2 * ‖z‖ ^ 2) / ‖z‖ ^ 4 *
        (z.re ^ 2 / (1 + δ) ^ 2 + z.im ^ 2 / (1 - δ) ^ 2) ↔
        0 ≤ (‖z‖ ^ 2 - 1) * (1 - δ ^ 2 * ‖z‖ ^ 2) :=
      ⟨fun H ↦ by by_contra! h; exact (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h hz4)
        hw).not_ge H, fun H ↦ mul_nonneg (div_nonneg H hz4.le) hw.le⟩
    rw [hnn, mul_nonneg_iff, show (0 ≤ ‖z‖ ^ 2 - 1 ↔ 1 ≤ ‖z‖) from
      ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith⟩, hb_le]
    exact ⟨fun h ↦ h.elim id fun h' ↦ absurd h' hno, Or.inl⟩

private lemma zhukovskii_eq_iff_quadratic {δ : ℝ} {z μ : ℂ} (hz : z ≠ 0) :
    zhukovskii δ z = μ ↔ (δ : ℂ) * z ^ 2 - μ * z + 1 = 0 :=
  ⟨fun h ↦ by rw [← h, zhukovskii_apply]; field_simp [hz]; ring, fun h ↦ sub_eq_zero.mp
    ((show z⁻¹ * ((δ : ℂ) * z ^ 2 - μ * z + 1) = zhukovskii δ z - μ by
      rw [zhukovskii_apply]; field_simp [hz]; ring) ▸ by rw [h, mul_zero])⟩

private lemma annulusToEllipse_eq_iff_quadratic {δ : ℝ} {z μ : ℂ} (hz : z ≠ 0) :
    annulusToEllipse δ z = μ ↔ z ^ 2 - μ * z + (δ : ℂ) = 0 :=
  ⟨fun h ↦ by rw [← h, annulusToEllipse_apply]; field_simp [hz]; ring, fun h ↦ sub_eq_zero.mp
    ((show (z ^ 2 - μ * z + (δ : ℂ)) / z = annulusToEllipse δ z - μ by
      rw [annulusToEllipse_apply]; field_simp [hz]; ring) ▸ by rw [h, zero_div])⟩

private lemma quadratic_roots_pair {δ : ℝ} (hδ : δ ≠ 0) (μ : ℂ) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₁ * z₂ = (δ : ℂ)⁻¹ ∧
      (z₁ - z₂) ^ 2 = (μ ^ 2 - 4 * (δ : ℂ)) / (δ : ℂ) ^ 2 ∧
      (∀ z : ℂ, (δ : ℂ) * z ^ 2 - μ * z + 1 = 0 ↔ z = z₁ ∨ z = z₂) := by
  set w : ℂ := Complex.sqrt (μ ^ 2 - 4 * (δ : ℂ))
  have hw : w ^ 2 = μ ^ 2 - 4 * (δ : ℂ) := Complex.sq_sqrt _
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  have hprod_id : (μ + w) * (μ - w) = 4 * (δ : ℂ) := by linear_combination -hw
  have hne (a b : ℂ) (hab : a * b = 4 * (δ : ℂ)) : a / (2 * δ) ≠ 0 := fun h0 ↦ by
    rw [(div_eq_zero_iff.mp h0).resolve_right (by simp [hδc]), zero_mul] at hab
    exact hδc (by linear_combination -hab / 4)
  refine ⟨(μ + w) / (2 * δ), (μ - w) / (2 * δ), hne _ _ hprod_id,
    hne (μ - w) (μ + w) (by linear_combination hprod_id),
    by field_simp [hδc]; linear_combination hprod_id,
    by field_simp [hδc]; linear_combination 4 * hw, fun z ↦ ?_⟩
  rw [show (δ : ℂ) * z ^ 2 - μ * z + 1 =
      (δ : ℂ) * (z - (μ + w) / (2 * δ)) * (z - (μ - w) / (2 * δ)) by
        field_simp [hδc]; linear_combination -hprod_id,
    mul_assoc, mul_eq_zero, or_iff_right hδc, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma inv_mem_openAnnulus_iff {δ : ℝ} (hδ0 : 0 < δ) (z : ℂ) :
    z⁻¹ ∈ openUnitAnnulus δ ↔ 1 < ‖z‖ ∧ ‖z‖ < 1 / δ := by
  rw [mem_openUnitAnnulus, norm_inv, one_div]; constructor
  · rintro ⟨h1, h2⟩; have hzp := inv_pos.mp (hδ0.trans h1)
    exact ⟨(inv_lt_one₀ hzp).mp h2, (lt_inv_comm₀ hδ0 hzp).mp h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(lt_inv_comm₀ (zero_lt_one.trans h1) hδ0).mp h2, inv_lt_one_of_one_lt₀ h1⟩

private lemma zhukovskii_compl_closedEllipse_roots {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {μ : ℂ} (hμ : μ ∈ (closedEllipse δ)ᶜ) :
    ∃! z : ℂ, z ∈ Metric.ball (0 : ℂ) 1 \ {0} ∧ zhukovskii δ z = μ := by
  obtain ⟨z₁, z₂, hz₁0, hz₂0, hprod, _, hroots⟩ := quadratic_roots_pair hδ0.ne' μ
  have hz₁μ := (zhukovskii_eq_iff_quadratic hz₁0).mpr ((hroots z₁).mpr (Or.inl rfl))
  have hz₂μ := (zhukovskii_eq_iff_quadratic hz₂0).mpr ((hroots z₂).mpr (Or.inr rfl))
  have htrich (z : ℂ) (hz0 : z ≠ 0) (hzμ : zhukovskii δ z = μ) : ‖z‖ < 1 ∨ 1 / δ < ‖z‖ := by
    by_contra! hle; exact hμ (hzμ ▸ (zhukovskii_mem_ellipse_iff hδ0 hδ1 hz0).2.mpr hle)
  have hroot_of (z : ℂ) (hz : zhukovskii δ z = μ) : z = z₁ ∨ z = z₂ := by
    by_cases hz0 : z = 0
    · subst hz0; simp only [zhukovskii_apply, inv_zero, mul_zero, add_zero] at hz
      exact absurd (hz ▸ openEllipse_subset_closedEllipse δ (zero_mem_openEllipse δ)) hμ
    · exact (hroots z).mp ((zhukovskii_eq_iff_quadratic hz0).mp hz)
  have hnorm_prod : ‖z₁‖ * ‖z₂‖ = δ⁻¹ := by
    rw [← norm_mul, hprod, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
  have huniq (a b : ℂ) (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (haμ : zhukovskii δ a = μ) (hb1 : 1 < ‖b‖)
      (hab : ∀ z, zhukovskii δ z = μ → z = a ∨ z = b) :
      ∃! z : ℂ, z ∈ Metric.ball (0 : ℂ) 1 \ {0} ∧ zhukovskii δ z = μ :=
    ⟨a, ⟨⟨mem_ball_zero_iff.mpr ha1, ha0⟩, haμ⟩, fun z ⟨⟨hzb, _⟩, hzμ⟩ ↦
      (hab z hzμ).elim id fun e ↦ absurd (mem_ball_zero_iff.mp hzb) (e ▸ hb1).not_gt⟩
  rcases htrich z₁ hz₁0 hz₁μ with hz₁_lt | hz₁_gt
  · refine huniq z₁ z₂ hz₁0 hz₁_lt hz₁μ (by
      by_contra! hle
      linarith [hnorm_prod, (one_lt_inv₀ hδ0).mpr hδ1,
        (by nlinarith [norm_nonneg z₁, norm_nonneg z₂] : ‖z₁‖ * ‖z₂‖ ≤ 1)]) hroot_of
  · rw [one_div] at hz₁_gt
    refine huniq z₂ z₁ hz₂0 (by
      by_contra! hle
      exact (by nlinarith [norm_nonneg z₂, inv_pos.mpr hδ0] : δ⁻¹ < ‖z₁‖ * ‖z₂‖).ne
        hnorm_prod.symm)
      hz₂μ (hz₁_gt.trans' ((one_lt_inv₀ hδ0).mpr hδ1)) fun z hz ↦ (hroot_of z hz).symm

/-- **(Lemma `ell.lem.10` (i))**: For $\delta \in [0, 1)$, $f_\delta$ maps $\mathbb{D} \setminus
\{0\}$ bijectively onto $\mathbb{C} \setminus K_\delta$. -/
theorem bijOn_zhukovskii_ball {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Set.BijOn (zhukovskii δ) (Metric.ball 0 1 \ {0}) (closedEllipse δ)ᶜ := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ h ↦ ?_, fun μ hμ ↦ ?_⟩
    · simp only [closedEllipse_zero, mem_compl_iff, mem_closedBall, dist_zero_right,
        zhukovskii_apply, Complex.ofReal_zero, zero_mul, add_zero, norm_inv, not_le]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hz.2)).mpr (mem_ball_zero_iff.mp hz.1)
    · simpa [zhukovskii_apply] using h
    · rw [closedEllipse_zero, mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hμ
      exact ⟨μ⁻¹, ⟨mem_ball_zero_iff.mpr (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hμ),
        inv_ne_zero (norm_pos_iff.mp (by linarith))⟩, by simp⟩
  · have hmaps : Set.MapsTo (zhukovskii δ) (Metric.ball 0 1 \ {0}) (closedEllipse δ)ᶜ :=
      fun z hz hm ↦ by linarith [(zhukovskii_mem_ellipse_iff hδ_pos hδ1 hz.2).2.mp hm,
        mem_ball_zero_iff.mp hz.1]
    refine ⟨hmaps, fun z₁ hz₁ z₂ hz₂ h ↦ ?_, fun μ hμ ↦ ?_⟩
    · obtain ⟨_, _, huniq⟩ := zhukovskii_compl_closedEllipse_roots hδ_pos hδ1 (hmaps hz₁)
      exact (huniq z₁ ⟨hz₁, rfl⟩).trans (huniq z₂ ⟨hz₂, h.symm⟩).symm
    · obtain ⟨z₀, hz₀, _⟩ := zhukovskii_compl_closedEllipse_roots hδ_pos hδ1 hμ; exact ⟨z₀, hz₀⟩

/-- **(Lemma `ell.lem.10` (iii))**: For $\delta \in (0, 1)$, $f_\delta$ maps
$\{z \in \mathbb{C} : 1/\delta < \|z\|\}$ bijectively onto $\mathbb{C} \setminus K_\delta$. -/
theorem bijOn_zhukovskii_exterior {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Set.BijOn (zhukovskii δ) {z | 1 / δ < ‖z‖} (closedEllipse δ)ᶜ := by
  have hbij := bijOn_zhukovskii_ball hδ0.le hδ1
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  have hinv_map : Set.BijOn (fun z : ℂ ↦ ((δ : ℂ) * z)⁻¹) {z | 1 / δ < ‖z‖}
      (Metric.ball (0 : ℂ) 1 \ {0}) := by
    refine ⟨fun z hz ↦ ⟨mem_ball_zero_iff.mpr ?_, inv_ne_zero (mul_ne_zero hδc
      (norm_pos_iff.mp ((div_pos one_pos hδ0).trans hz)))⟩,
      fun _ _ _ _ h ↦ mul_left_cancel₀ hδc (inv_injective h),
      fun w hw ↦ ⟨((δ : ℂ) * w)⁻¹, ?_, ?_⟩⟩
    · rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
      exact inv_lt_one_of_one_lt₀ ((div_lt_iff₀' hδ0).mp hz)
    · rw [mem_ofPred_eq, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0,
        one_div]
      exact (inv_lt_inv₀ hδ0 (mul_pos hδ0 (norm_pos_iff.mpr hw.2))).mpr
        (mul_lt_of_lt_one_right hδ0 (mem_ball_zero_iff.mp hw.1))
    · dsimp only; rw [mul_inv_rev, inv_inv, mul_comm (δ : ℂ) w, mul_inv_cancel_right₀ hδc]
  have hcomp (z : ℂ) : zhukovskii δ ((δ : ℂ) * z)⁻¹ = zhukovskii δ z := by
    by_cases hz : z = 0 <;> simp [hz, add_comm]; field_simp [hδc, hz]
  refine ⟨fun z hz ↦ hcomp z ▸ hbij.mapsTo (hinv_map.mapsTo hz),
    fun z₁ hz₁ z₂ hz₂ h ↦ hinv_map.injOn hz₁ hz₂ (hbij.injOn (hinv_map.mapsTo hz₁)
      (hinv_map.mapsTo hz₂) (by rw [hcomp, hcomp, h])), fun μ hμ ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := hbij.surjOn hμ; obtain ⟨z, hz, rfl⟩ := hinv_map.surjOn hw
  exact ⟨z, hz, (hcomp z).symm⟩

/-- For $\delta \in (0, 1)$, if $\pi_\delta(z) = \mu \in G_\delta$ with $z \ne 0$, then
$z \in R_\delta$. -/
theorem mem_openAnnulus_of_annulusToEllipse_eq_of_mem_openEllipse {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {z μ : ℂ} (hz : z ≠ 0) (hπ : annulusToEllipse δ z = μ)
    (hμ : μ ∈ openEllipse δ) : z ∈ openUnitAnnulus δ := by
  have hinv := inv_mem_openAnnulus_iff hδ0 z⁻¹; rw [inv_inv] at hinv; rw [← zhukovskii_inv] at hπ
  exact hinv.mpr ((zhukovskii_mem_ellipse_iff hδ0 hδ1 (inv_ne_zero hz)).1.mp (hπ ▸ hμ))

/-- For $\delta \in (0, 1)$, if $\pi_\delta(z) = \mu \in K_\delta$ with $z \ne 0$, then
$z \in \overline{R_\delta}$. -/
theorem mem_closedAnnulus_of_annulusToEllipse_eq_of_mem_closedEllipse {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {z μ : ℂ} (hz : z ≠ 0) (hπ : annulusToEllipse δ z = μ)
    (hμ : μ ∈ closedEllipse δ) : z ∈ closedUnitAnnulus δ := by
  rw [← zhukovskii_inv] at hπ
  obtain ⟨h1, h2⟩ := (zhukovskii_mem_ellipse_iff hδ0 hδ1 (inv_ne_zero hz)).2.mp (hπ ▸ hμ)
  rw [norm_inv] at h1 h2; rw [one_div] at h2
  exact ⟨by simpa using (inv_le_inv₀ (norm_pos_iff.mpr hz) hδ0).mp h2,
    by simpa using inv_le_one_of_one_le₀ h1⟩

/-- **(Lemma `ell.lem.10` (ii), annulus projection)**: For $\delta \in (0, 1)$, $\pi_\delta$
maps $R_\delta$ onto $G_\delta$. -/
theorem annulusToEllipse_image_openAnnulus {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    annulusToEllipse δ '' openUnitAnnulus δ = openEllipse δ := by
  refine Subset.antisymm ?_ fun μ hμ ↦ ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hinv := inv_mem_openAnnulus_iff hδ0 z⁻¹; rw [inv_inv] at hinv; rw [← zhukovskii_inv]
    exact (zhukovskii_mem_ellipse_iff hδ0 hδ1
      (inv_ne_zero (norm_pos_iff.mp (hδ0.trans hz.1)))).1.mpr (hinv.mp hz)
  · obtain ⟨w₁, _, hw₁0, _, _, _, hroots⟩ := quadratic_roots_pair hδ0.ne' μ
    have hπ : annulusToEllipse δ w₁⁻¹ = μ := (annulusToEllipse_eq_iff_quadratic
      (inv_ne_zero hw₁0)).mpr (by
        have h1 : (δ : ℂ) * w₁ ^ 2 - μ * w₁ + 1 = 0 := (hroots w₁).mpr (Or.inl rfl)
        have hid : w₁⁻¹ ^ 2 - μ * w₁⁻¹ + (δ : ℂ) =
            w₁⁻¹ ^ 2 * ((δ : ℂ) * w₁ ^ 2 - μ * w₁ + 1) := by
          field_simp [hw₁0, pow_ne_zero 2 hw₁0]; ring
        rw [hid, h1, mul_zero])
    exact ⟨w₁⁻¹, mem_openAnnulus_of_annulusToEllipse_eq_of_mem_openEllipse hδ0 hδ1
      (inv_ne_zero hw₁0) hπ hμ, hπ⟩

/-- **(Lemma `ell.lem.10` (ii), Zhukovskii image)**: For $\delta \in (0, 1)$, $f_\delta$ maps
$A_\delta = \{z \in \mathbb{C} : 1 < \|z\| < 1/\delta\}$ onto $G_\delta$. -/
theorem zhukovskii_image_exteriorAnnulus {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    zhukovskii δ '' {z | 1 < ‖z‖ ∧ ‖z‖ < 1 / δ} = openEllipse δ := by
  rw [← annulusToEllipse_image_openAnnulus hδ0 hδ1]
  have hiz (z : ℂ) : zhukovskii δ z = annulusToEllipse δ z⁻¹ := by rw [← zhukovskii_inv, inv_inv]
  ext μ; simp only [mem_image, mem_ofPred_eq, ← inv_mem_openAnnulus_iff hδ0]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z⁻¹, hz, (hiz z).symm.trans h⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨w⁻¹, by simpa using hw, by rw [hiz, inv_inv]; exact h⟩⟩

private lemma annulusToEllipse_openAnnulus_fiber_focus {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (c : ℂ) (hc2 : c ^ 2 = (δ : ℂ)) (hcn : ‖c‖ = √δ) :
    {z ∈ openUnitAnnulus δ | annulusToEllipse δ z = 2 * c} = {c} := by
  ext z; simp only [mem_sep_iff, mem_singleton_iff]; constructor
  · rintro ⟨hz, hπ⟩
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hδ0.trans hz.1); rw [annulusToEllipse_apply] at hπ
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [show (z - c) ^ 2 = z * (z + (δ : ℂ) / z - 2 * c) + (c ^ 2 - δ) by
        field_simp [hz0]; ring, hπ, hc2]; ring))
  · rintro rfl; have hz0 : z ≠ 0 := norm_pos_iff.mp (hcn ▸ Real.sqrt_pos.mpr hδ0)
    refine ⟨?_, by rw [annulusToEllipse_apply]; field_simp [hz0]; linear_combination -hc2⟩
    rw [mem_openUnitAnnulus, hcn]
    exact ⟨Real.lt_sqrt_of_sq_lt (by nlinarith), (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)⟩

/-- Fiber of $\pi_\delta$ in $R_\delta$ over $+2\sqrt{\delta}$: $\{\sqrt{\delta}\}$. -/
theorem annulusToEllipse_openAnnulus_fiber_pos_focus {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    {z ∈ openUnitAnnulus δ | annulusToEllipse δ z = 2 * √δ} = {(√δ : ℂ)} :=
  annulusToEllipse_openAnnulus_fiber_focus hδ0 hδ1 (√δ : ℂ)
    (by norm_cast; exact Real.sq_sqrt hδ0.le)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hδ0)])

/-- Fiber of $\pi_\delta$ in $R_\delta$ over $-2\sqrt{\delta}$: $\{-\sqrt{\delta}\}$. -/
theorem annulusToEllipse_openAnnulus_fiber_neg_focus {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    {z ∈ openUnitAnnulus δ | annulusToEllipse δ z = -(2 * √δ)} = {-(√δ : ℂ)} := by
  rw [show -(2 * ((√δ : ℝ) : ℂ)) = 2 * (-(√δ : ℂ)) by ring]
  exact annulusToEllipse_openAnnulus_fiber_focus hδ0 hδ1 (-(√δ : ℂ))
    (by rw [neg_sq]; norm_cast; exact Real.sq_sqrt hδ0.le)
    (by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hδ0)])

/-- For $\mu \in G_\delta \setminus \{\pm 2\sqrt{\delta}\}$,
$\{z \in R_\delta : \pi_\delta(z) = \mu\}$ consists of two distinct points. -/
theorem annulusToEllipse_openAnnulus_fiber_two {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {μ : ℂ} (hμ : μ ∈ openEllipse δ) (hμ2 : μ ^ 2 ≠ 4 * (δ : ℂ)) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ {z ∈ openUnitAnnulus δ | annulusToEllipse δ z = μ} = {z₁, z₂} := by
  obtain ⟨w₁, w₂, hw₁0, hw₂0, _, hdiff_sq, hroots⟩ := quadratic_roots_pair hδ0.ne' μ
  have hpi (w : ℂ) (hw0 : w ≠ 0) : annulusToEllipse δ w = μ ↔ w = w₁⁻¹ ∨ w = w₂⁻¹ := by
    rw [← zhukovskii_inv, zhukovskii_eq_iff_quadratic (inv_ne_zero hw0), hroots w⁻¹]
    simp only [inv_eq_iff_eq_inv]
  have hw₁_pi := (hpi w₁⁻¹ (inv_ne_zero hw₁0)).mpr (Or.inl rfl)
  have hw₂_pi := (hpi w₂⁻¹ (inv_ne_zero hw₂0)).mpr (Or.inr rfl)
  have hw₁_mem := mem_openAnnulus_of_annulusToEllipse_eq_of_mem_openEllipse hδ0 hδ1
    (inv_ne_zero hw₁0) hw₁_pi hμ
  have hw₂_mem := mem_openAnnulus_of_annulusToEllipse_eq_of_mem_openEllipse hδ0 hδ1
    (inv_ne_zero hw₂0) hw₂_pi hμ
  have hne : w₁⁻¹ ≠ w₂⁻¹ := fun h ↦ by
    have h0 : (w₁ - w₂) ^ 2 = 0 := by rw [inv_injective h, sub_self, sq, mul_zero]
    rw [hdiff_sq, div_eq_zero_iff] at h0
    exact h0.elim (fun h ↦ hμ2 (sub_eq_zero.mp h))
      (fun h ↦ Complex.ofReal_ne_zero.mpr hδ0.ne' (sq_eq_zero_iff.mp h))
  refine ⟨w₁⁻¹, w₂⁻¹, hne, ?_⟩; ext z
  simp only [mem_sep_iff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨hz, hzπ⟩ ↦ (hpi z (norm_pos_iff.mp (hδ0.trans hz.1))).mp hzπ,
    fun h ↦ h.elim (· ▸ ⟨hw₁_mem, hw₁_pi⟩) (· ▸ ⟨hw₂_mem, hw₂_pi⟩)⟩

private lemma zhukovskii_exteriorAnnulus_mem_iff {δ : ℝ} (hδ0 : 0 < δ) (z μ : ℂ) :
    ((1 < ‖z‖ ∧ ‖z‖ < 1 / δ) ∧ zhukovskii δ z = μ) ↔
      z⁻¹ ∈ {w ∈ openUnitAnnulus δ | annulusToEllipse δ w = μ} := by
  simp only [mem_sep_iff, inv_mem_openAnnulus_iff hδ0]
  rw [show zhukovskii δ z = annulusToEllipse δ z⁻¹ by rw [← zhukovskii_inv, inv_inv]]

/-- Fiber of $f_\delta$ in $A_\delta$ over $+2\sqrt{\delta}$: $\{1/\sqrt{\delta}\}$. -/
theorem zhukovskii_exteriorAnnulus_fiber_pos_focus {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    {z : ℂ | (1 < ‖z‖ ∧ ‖z‖ < 1 / δ) ∧ zhukovskii δ z = 2 * √δ} = {(√δ : ℂ)⁻¹} := by
  ext z; rw [mem_ofPred_eq, zhukovskii_exteriorAnnulus_mem_iff hδ0 z (2 * √δ),
    annulusToEllipse_openAnnulus_fiber_pos_focus hδ0 hδ1]; simp [inv_eq_iff_eq_inv]

/-- Fiber of $f_\delta$ in $A_\delta$ over $-2\sqrt{\delta}$: $\{-1/\sqrt{\delta}\}$. -/
theorem zhukovskii_exteriorAnnulus_fiber_neg_focus {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    {z : ℂ | (1 < ‖z‖ ∧ ‖z‖ < 1 / δ) ∧ zhukovskii δ z = -(2 * √δ)} = {-((√δ : ℂ)⁻¹)} := by
  ext z; rw [mem_ofPred_eq, zhukovskii_exteriorAnnulus_mem_iff hδ0 z (-(2 * √δ)),
    annulusToEllipse_openAnnulus_fiber_neg_focus hδ0 hδ1]; simp [inv_eq_iff_eq_inv]

/-- For $\mu \in G_\delta \setminus \{\pm 2\sqrt{\delta}\}$, $\{z \in A_\delta : f_\delta(z) =
\mu\}$ consists of two distinct points. -/
theorem zhukovskii_exteriorAnnulus_fiber_two {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {μ : ℂ} (hμ : μ ∈ openEllipse δ) (hμ2 : μ ^ 2 ≠ 4 * (δ : ℂ)) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧
      {z : ℂ | (1 < ‖z‖ ∧ ‖z‖ < 1 / δ) ∧ zhukovskii δ z = μ} = {z₁, z₂} := by
  obtain ⟨w₁, w₂, hne, hset⟩ := annulusToEllipse_openAnnulus_fiber_two hδ0 hδ1 hμ hμ2
  refine ⟨w₁⁻¹, w₂⁻¹, inv_injective.ne hne, ?_⟩
  ext z; rw [mem_ofPred_eq, zhukovskii_exteriorAnnulus_mem_iff hδ0 z μ, hset]
  simp only [mem_insert_iff, mem_singleton_iff, inv_eq_iff_eq_inv]

/-- **(Lemma `ell.lem.10` (iv), boundary image)**: For $\delta \in [0, 1)$,
$f_\delta(\partial\mathbb{D}) = \Gamma_\delta$. -/
theorem zhukovskii_image_sphere {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    zhukovskii δ '' Metric.sphere 0 1 = ellipseBoundary δ := by
  ext μ; simp only [mem_image, mem_sphere_zero_iff_norm, mem_ellipseBoundary]; constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 := one_sub_ellipse_quadratic_zhukovskii (δ := δ) (by linarith) (by linarith)
      (norm_pos_iff.mp (by rw [hz]; exact one_pos))
    simp only [hz, one_pow, sub_self, zero_mul, zero_div] at h1; exact (sub_eq_zero.mp h1).symm
  · intro hμ; set z : ℂ := ⟨μ.re / (1 + δ), -(μ.im / (1 - δ))⟩
    have hzn : ‖z‖ = 1 := norm_of_re_sq_add_im_sq_eq_one
      (by simp only [z]; rw [div_pow, neg_sq, div_pow, hμ])
    refine ⟨z, hzn, Complex.ext ?_ ?_⟩
    · rw [(zhukovskii_re_im δ z).1, hzn]; simp only [z]; field_simp [(by linarith : 1 + δ ≠ 0)]
    · rw [(zhukovskii_re_im δ z).2, hzn]; simp only [z]
      field_simp [(by linarith : 1 - δ ≠ 0)]; ring

/-- Complex derivative of $f_\delta(z) = z^{-1} + \delta z$ away from $0$. -/
theorem hasDerivAt_zhukovskii (δ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (zhukovskii δ) ((δ : ℂ) - z⁻¹ ^ 2) z := by
  have h0 := (hasDerivAt_inv hz).add ((hasDerivAt_id z).const_mul (δ : ℂ))
  rwa [show -(z ^ 2)⁻¹ + (δ : ℂ) * 1 = (δ : ℂ) - z⁻¹ ^ 2 by rw [inv_pow]; ring] at h0

/-- For $\delta \in [0, 1)$, $f_\delta'(z) \ne 0$ for all $z \in \partial\mathbb{D}$. -/
theorem deriv_zhukovskii_ne_zero {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {z : ℂ} (hz : z ∈ Metric.sphere 0 1) : deriv (zhukovskii δ) z ≠ 0 := by
  rw [mem_sphere_zero_iff_norm] at hz
  rw [(hasDerivAt_zhukovskii δ (norm_pos_iff.mp (by rw [hz]; exact one_pos))).deriv]
  intro h0; have hn := congrArg norm (sub_eq_zero.mp h0)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ0, norm_pow, norm_inv, hz] at hn
  norm_num at hn; linarith

private lemma supporting_halfPlane_re (δ θ : ℝ) (μ : ℂ) :
    ((starRingEnd ℂ (exp (I * θ) * deriv (zhukovskii δ) (exp (I * θ)))) *
      (μ - zhukovskii δ (exp (I * θ)))).re =
      (1 - δ ^ 2) - (1 - δ) * μ.re * Real.cos θ + (1 + δ) * μ.im * Real.sin θ := by
  set u : ℂ := exp (I * θ)
  have huc : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖u‖ = 1 by simp [u, mul_comm I],
      one_pow, Complex.ofReal_one]
  have hcu : starRingEnd ℂ u * u = 1 := by rw [mul_comm, huc]
  rw [(hasDerivAt_zhukovskii δ (Complex.exp_ne_zero _)).deriv, zhukovskii_apply,
    inv_eq_of_mul_eq_one_right huc]
  have hid : (starRingEnd ℂ (u * ((δ : ℂ) - starRingEnd ℂ u ^ 2))) *
      (μ - (starRingEnd ℂ u + (δ : ℂ) * u)) =
      ((δ : ℂ) * starRingEnd ℂ u - u) * μ + (1 - (δ : ℂ) ^ 2) +
        (δ : ℂ) * (u ^ 2 - starRingEnd ℂ u ^ 2) := by
    simp only [map_mul, map_sub, map_pow, Complex.conj_ofReal, starRingEnd_self_apply]
    linear_combination -μ * (by rw [show starRingEnd ℂ u * u ^ 2 = (starRingEnd ℂ u * u) * u by
      ring, hcu, one_mul] : starRingEnd ℂ u * u ^ 2 = u) +
      (δ : ℂ) * (by rw [show starRingEnd ℂ u * u ^ 3 = (starRingEnd ℂ u * u) * u ^ 2 by ring,
        hcu, one_mul] : starRingEnd ℂ u * u ^ 3 = u ^ 2) -
      (δ : ℂ) ^ 2 * hcu + (by rw [← mul_pow, hcu, one_pow] : starRingEnd ℂ u ^ 2 * u ^ 2 = 1)
  rw [hid]; simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, sq, show u.re = Real.cos θ by simp [u, mul_comm I],
    show u.im = Real.sin θ by simp [u, mul_comm I]]; ring

/-- **(Lemma `ell.lem.10` (iv), inward-normal supporting half-plane characterization)**:
For $\delta \in [0, 1)$, $\mu \in K_\delta$ iff $\mu$ lies in every inward-normal supporting
half-plane along $f_\delta(e^{i\theta})$. -/
theorem mem_closedEllipse_iff_supporting_halfPlane {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (μ : ℂ) :
    μ ∈ closedEllipse δ ↔
      ∀ θ : ℝ, 0 ≤ ((starRingEnd ℂ (exp (I * θ) * deriv (zhukovskii δ) (exp (I * θ)))) *
        (μ - zhukovskii δ (exp (I * θ)))).re := by
  simp_rw [supporting_halfPlane_re]
  obtain ⟨h1, h2⟩ : 0 < 1 + δ ∧ 0 < 1 - δ := ⟨by linarith, by linarith⟩
  have h12 : 0 < 1 - δ ^ 2 := by nlinarith
  set a : ℝ := μ.re / (1 + δ); set b : ℝ := μ.im / (1 - δ)
  have hre : μ.re = (1 + δ) * a := by simp only [a]; field_simp [h1.ne']
  have him : μ.im = (1 - δ) * b := by simp only [b]; field_simp [h2.ne']
  rw [mem_closedEllipse, show μ.re ^ 2 / (1 + δ) ^ 2 = a ^ 2 by rw [hre]; field_simp [h1.ne'],
    show μ.im ^ 2 / (1 - δ) ^ 2 = b ^ 2 by rw [him]; field_simp [h2.ne']]
  constructor
  · intro hab θ
    have hcs : (a * Real.cos θ - b * Real.sin θ) ^ 2 ≤ 1 ^ 2 := by
      have hid : (a * Real.cos θ - b * Real.sin θ) ^ 2 + (a * Real.sin θ + b * Real.cos θ) ^ 2 =
          (a ^ 2 + b ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      rw [Real.cos_sq_add_sin_sq, mul_one] at hid
      nlinarith [sq_nonneg (a * Real.sin θ + b * Real.cos θ)]
    have hmul := mul_le_of_le_one_right h12.le (abs_le_of_sq_le_sq' hcs zero_le_one).2
    rw [hre, him]; linarith
  · intro hforall; set R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hR_sq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (a ^ 2 + b ^ 2)) with hR0 | hR_pos
    · change 0 = R at hR0; rw [← hR_sq, ← hR0]; norm_num
    · set u : ℂ := ⟨a / R, -(b / R)⟩
      have hun : ‖u‖ = 1 := norm_of_re_sq_add_im_sq_eq_one (by
        rw [show (a / R) ^ 2 + (-(b / R)) ^ 2 = (a ^ 2 + b ^ 2) / R ^ 2 by ring,
          ← hR_sq, div_self (sq_pos_of_pos hR_pos).ne'])
      have hspec := hforall (Complex.arg u)
      rw [Complex.cos_arg (norm_pos_iff.mp (by rw [hun]; exact one_pos)), Complex.sin_arg, hun,
        div_one, div_one, hre, him] at hspec
      have hprod : 0 ≤ (1 - δ ^ 2) * (1 - R) := by
        rw [show (1 - δ ^ 2) - (1 - δ) * ((1 + δ) * a) * (a / R) +
            (1 + δ) * ((1 - δ) * b) * -(b / R) = (1 - δ ^ 2) * (1 - (a ^ 2 + b ^ 2) / R) by
              ring,
          ← hR_sq, show R ^ 2 / R = R by field_simp [hR_pos.ne']] at hspec; exact hspec
      have hR1 : R ≤ 1 := by
        by_contra! hgt; exact (mul_neg_of_pos_of_neg h12 (by linarith)).not_ge hprod
      rw [← hR_sq]; nlinarith

end Zhukovskii

section MaximalDiscs

/-- The maximal radius of a closed disc centered at $t \in \mathbb{R}$ contained in $K_\delta$. -/
noncomputable def maxEllipseDiscRadius (δ t : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ Metric.closedBall (t : ℂ) r ⊆ closedEllipse δ}

/-- Definitional formula for `Complex.maxEllipseDiscRadius`. -/
theorem maxEllipseDiscRadius_def (δ t : ℝ) :
    maxEllipseDiscRadius δ t =
      sSup {r : ℝ | 0 ≤ r ∧ Metric.closedBall (t : ℂ) r ⊆ closedEllipse δ} := rfl

private lemma ellipse_ball_identity {δ : ℝ} (hδ : δ ≠ 0) (t u v r : ℝ) :
    (1 + δ) ^ 2 * (1 - δ) ^ 2 - (1 - δ) ^ 2 * (t + u) ^ 2 - (1 + δ) ^ 2 * v ^ 2 =
      (1 + δ) ^ 2 * (r ^ 2 - u ^ 2 - v ^ 2) + 4 * δ * (u - t * (1 - δ) ^ 2 / (4 * δ)) ^ 2 +
        (1 + δ) ^ 2 * ((1 - δ) ^ 2 * (1 - t ^ 2 / (4 * δ)) - r ^ 2) := by
  field_simp [hδ]; ring

private lemma mem_closedEllipse_of_poly_nonneg {δ : ℝ} (h1 : 0 < 1 + δ) (h2 : 0 < 1 - δ)
    {t u v : ℝ}
    (hnn : 0 ≤ (1 + δ) ^ 2 * (1 - δ) ^ 2 - (1 - δ) ^ 2 * (t + u) ^ 2 - (1 + δ) ^ 2 * v ^ 2) :
    (t : ℂ) + ⟨u, v⟩ ∈ closedEllipse δ := by
  rw [mem_closedEllipse]; simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_add]
  rw [div_add_div _ _ (sq_pos_of_pos h1).ne' (sq_pos_of_pos h2).ne',
    div_le_one (mul_pos (sq_pos_of_pos h1) (sq_pos_of_pos h2))]; linarith

/-- **(Lemma `form.lem.40`)**: For $\delta \in (0, 1)$, $t \in [-2\sqrt{\delta}, 2\sqrt{\delta}]$,
and $\|z\| \le (1 - \delta)\sqrt{1 - t^2 / (4\delta)}$, we have $t + z \in K_\delta$. -/
theorem add_mem_closedEllipse_of_norm_le {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht : t ∈ Set.Icc (-2 * Real.sqrt δ) (2 * Real.sqrt δ)) {z : ℂ}
    (hz : ‖z‖ ≤ (1 - δ) * Real.sqrt (1 - t ^ 2 / (4 * δ))) :
    (t : ℂ) + z ∈ closedEllipse δ := by
  set r : ℝ := (1 - δ) * Real.sqrt (1 - t ^ 2 / (4 * δ))
  have ht2 : t ^ 2 ≤ 4 * δ := by
    have : |t| ≤ 2 * Real.sqrt δ := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    rw [← sq_abs t]; nlinarith [abs_nonneg t, Real.sqrt_nonneg δ, Real.sq_sqrt hδ0.le]
  have hr2 : r ^ 2 = (1 - δ) ^ 2 * (1 - t ^ 2 / (4 * δ)) := by
    simp only [r, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht2))]
  have hzn2 : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2 :=
    (re_sq_add_im_sq z).symm ▸ pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hid := ellipse_ball_identity hδ0.ne' t z.re z.im r
  rw [← hr2, sub_self, mul_zero, add_zero] at hid
  exact mem_closedEllipse_of_poly_nonneg (by linarith) (by linarith)
    (hid ▸ add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity))

private lemma maxEllipseDiscRadius_bddAbove_and_le {δ t : ℝ} (hδ0 : 0 < δ) :
    ∀ r ∈ {r : ℝ | 0 ≤ r ∧ Metric.closedBall (t : ℂ) r ⊆ closedEllipse δ}, r ≤ 1 + δ - |t| := by
  rintro r ⟨hr0, hr_sub⟩; have h1 : 0 < 1 + δ := by linarith
  have habs (d : ℝ) (hd : |d| ≤ r) : |t + d| ≤ 1 + δ := by
    have hw := hr_sub (by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        add_sub_cancel_left]; exact hd : ((t + d : ℝ) : ℂ) ∈ _)
    rw [mem_closedEllipse, Complex.ofReal_re, Complex.ofReal_im] at hw
    exact abs_le.mpr (abs_le_of_sq_le_sq'
      ((div_le_one (sq_pos_of_pos h1)).mp (by simpa using hw)) h1.le)
  rcases le_total 0 t with ht0 | ht0
  · linarith [(abs_le.mp (habs r (by rw [abs_of_nonneg hr0]))).2, abs_of_nonneg ht0]
  · linarith [(abs_le.mp (habs (-r) (by rw [abs_neg, abs_of_nonneg hr0]))).1, abs_of_nonpos ht0]

/-- **(Lemma `form.lem.30`, interior regime)**: For $\delta \in (0, 1)$ and $|t| \le
\frac{4\delta}{1+\delta}$, `maxEllipseDiscRadius δ t = (1 - δ) * √(1 - t ^ 2 / (4 * δ))`. -/
theorem maxEllipseDiscRadius_of_abs_le {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht : |t| ≤ 4 * δ / (1 + δ)) :
    maxEllipseDiscRadius δ t = (1 - δ) * Real.sqrt (1 - t ^ 2 / (4 * δ)) := by
  obtain ⟨h1, h2⟩ : 0 < 1 + δ ∧ 0 < 1 - δ := ⟨by linarith, by linarith⟩
  have hthresh : 4 * δ / (1 + δ) ≤ 2 * Real.sqrt δ := by
    rw [div_le_iff₀ h1]
    nlinarith [sq_nonneg (1 - Real.sqrt δ), Real.sqrt_nonneg δ, Real.sq_sqrt hδ0.le]
  set r₀ : ℝ := (1 - δ) * Real.sqrt (1 - t ^ 2 / (4 * δ))
  have hr₀_mem : r₀ ∈ {r : ℝ | 0 ≤ r ∧ Metric.closedBall (t : ℂ) r ⊆ closedEllipse δ} :=
    ⟨by positivity, fun w hw ↦ by
      rw [mem_closedBall, dist_eq_norm] at hw
      simpa only [add_sub_cancel] using add_mem_closedEllipse_of_norm_le hδ0 hδ1
        ⟨by linarith [neg_abs_le t, ht.trans hthresh],
          by linarith [le_abs_self t, ht.trans hthresh]⟩ hw⟩
  refine le_antisymm (csSup_le ⟨r₀, hr₀_mem⟩ ?_)
    (le_csSup ⟨1 + δ - |t|, maxEllipseDiscRadius_bddAbove_and_le hδ0⟩ hr₀_mem)
  rintro r ⟨hr0, hr_sub⟩; by_contra! hgt
  set u₀ : ℝ := t * (1 - δ) ^ 2 / (4 * δ)
  have ht2 : t ^ 2 ≤ 4 * δ := by
    rw [← sq_abs t]
    nlinarith [ht.trans hthresh, abs_nonneg t, Real.sqrt_nonneg δ, Real.sq_sqrt hδ0.le]
  have hr₀2 : r₀ ^ 2 = (1 - δ) ^ 2 * (1 - t ^ 2 / (4 * δ)) := by
    simp only [r₀, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht2))]
  have hu₀_le : u₀ ^ 2 ≤ r₀ ^ 2 := by
    have hdiff : r₀ ^ 2 - u₀ ^ 2 =
        (1 - δ) ^ 2 / (16 * δ ^ 2) * ((4 * δ) ^ 2 - t ^ 2 * (1 + δ) ^ 2) := by
      rw [hr₀2]; simp only [u₀]; field_simp [hδ0.ne']; ring
    have hsq_t : t ^ 2 * (1 + δ) ^ 2 ≤ (4 * δ) ^ 2 := by
      simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) h1.le)
        ((le_div_iff₀ h1).mp ht) 2
    linarith [show 0 ≤ r₀ ^ 2 - u₀ ^ 2 by rw [hdiff]; positivity]
  have hv_nn : 0 ≤ r ^ 2 - u₀ ^ 2 := by
    linarith [pow_lt_pow_left₀ hgt (by positivity) two_ne_zero]
  set v₀ : ℝ := Real.sqrt (r ^ 2 - u₀ ^ 2)
  have hw_mem : (t : ℂ) + ⟨u₀, v₀⟩ ∈ closedEllipse δ := hr_sub (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (abs_le_of_sq_le_sq' (by rw [← re_sq_add_im_sq]; simp [v₀, Real.sq_sqrt hv_nn]) hr0).2)
  rw [mem_closedEllipse] at hw_mem
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
    at hw_mem
  have huv : u₀ ^ 2 + v₀ ^ 2 = r ^ 2 := by simp [v₀, Real.sq_sqrt hv_nn]
  have hid : (1 + δ) ^ 2 * (1 - δ) ^ 2 - (1 - δ) ^ 2 * (t + u₀) ^ 2 - (1 + δ) ^ 2 * v₀ ^ 2 =
      (1 + δ) ^ 2 * (r₀ ^ 2 - r ^ 2) := by
    rw [ellipse_ball_identity hδ0.ne' t u₀ v₀ r, show r ^ 2 - u₀ ^ 2 - v₀ ^ 2 = 0 by linarith,
      show u₀ - t * (1 - δ) ^ 2 / (4 * δ) = 0 by simp [u₀], ← hr₀2]; ring
  rw [div_add_div _ _ (sq_pos_of_pos h1).ne' (sq_pos_of_pos h2).ne',
    div_le_one (mul_pos (sq_pos_of_pos h1) (sq_pos_of_pos h2))] at hw_mem
  nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_pos h1)
    (by linarith [pow_lt_pow_left₀ hgt (by positivity) two_ne_zero] : r₀ ^ 2 - r ^ 2 < 0)]

/-- **(Lemma `form.lem.30`, endpoint regime)**: For $\delta \in (0, 1)$, $t \in [-(1+\delta),
1+\delta]$, and $\frac{4\delta}{1+\delta} \le |t|$, `maxEllipseDiscRadius δ t = 1 + δ - |t|`. -/
theorem maxEllipseDiscRadius_of_le_abs {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht1 : t ∈ Set.Icc (-(1 + δ)) (1 + δ)) (ht2 : 4 * δ / (1 + δ) ≤ |t|) :
    maxEllipseDiscRadius δ t = 1 + δ - |t| := by
  obtain ⟨h1, h2⟩ : 0 < 1 + δ ∧ 0 < 1 - δ := ⟨by linarith, by linarith⟩
  set r₁ : ℝ := 1 + δ - |t|
  have hr₁0 : 0 ≤ r₁ := by simp only [r₁]; linarith [abs_le.mpr ⟨ht1.1, ht1.2⟩]
  have hr₁_mem : r₁ ∈ {r : ℝ | 0 ≤ r ∧ Metric.closedBall (t : ℂ) r ⊆ closedEllipse δ} := by
    refine ⟨hr₁0, fun w hw ↦ ?_⟩; rw [mem_closedBall, dist_eq_norm] at hw
    set u : ℝ := (w - t).re; set v : ℝ := (w - t).im
    have huv : u ^ 2 + v ^ 2 ≤ r₁ ^ 2 :=
      (re_sq_add_im_sq (w - t)).symm ▸ pow_le_pow_left₀ (norm_nonneg _) hw 2
    have hpoly (s : ℝ) (hs1 : s = 1 ∨ s = -1) (hst : s * t = |t|) :
        0 ≤ (1 + δ) ^ 2 * (1 - δ) ^ 2 - (1 - δ) ^ 2 * (t + u) ^ 2 - (1 + δ) ^ 2 * v ^ 2 := by
      have hid : (1 + δ) ^ 2 * (1 - δ) ^ 2 - (1 - δ) ^ 2 * (t + u) ^ 2 - (1 + δ) ^ 2 * v ^ 2 =
          (1 + δ) ^ 2 * (r₁ ^ 2 - u ^ 2 - v ^ 2) + 4 * δ * (r₁ - s * u) ^ 2 +
            2 * (1 + δ) * (r₁ - s * u) * (|t| * (1 + δ) - 4 * δ) := by
        rw [show r₁ = 1 + δ - s * t by rw [hst], ← hst]; rcases hs1 with rfl | rfl <;> ring
      have hru : 0 ≤ r₁ - s * u := by
        have hu2 : u ^ 2 ≤ r₁ ^ 2 := by linarith [sq_nonneg v]
        rcases hs1 with rfl | rfl <;>
          linarith [(abs_le_of_sq_le_sq' hu2 hr₁0).1, (abs_le_of_sq_le_sq' hu2 hr₁0).2]
      nlinarith [mul_nonneg (sq_nonneg (1 + δ)) (by linarith : 0 ≤ r₁ ^ 2 - u ^ 2 - v ^ 2),
        mul_nonneg (by positivity : 0 ≤ 4 * δ) (sq_nonneg (r₁ - s * u)),
        mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * (1 + δ)) hru)
          (by linarith [(div_le_iff₀ h1).mp ht2] : 0 ≤ |t| * (1 + δ) - 4 * δ)]
    have hnn := (le_total 0 t).elim
      (fun ht0 ↦ hpoly 1 (Or.inl rfl) (by rw [one_mul, abs_of_nonneg ht0]))
      (fun ht0 ↦ hpoly (-1) (Or.inr rfl) (by rw [neg_one_mul, abs_of_nonpos ht0]))
    simpa [show (t : ℂ) + ⟨u, v⟩ = w by apply Complex.ext <;> simp [u, v]] using
      mem_closedEllipse_of_poly_nonneg h1 h2 hnn
  exact le_antisymm (csSup_le ⟨r₁, hr₁_mem⟩ (maxEllipseDiscRadius_bddAbove_and_le hδ0))
    (le_csSup ⟨r₁, maxEllipseDiscRadius_bddAbove_and_le hδ0⟩ hr₁_mem)

/-- **(Lemma `form.lem.30`)**: Exact piecewise formula for `maxEllipseDiscRadius δ t`. -/
theorem maxEllipseDiscRadius_eq {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht : t ∈ Set.Icc (-(1 + δ)) (1 + δ)) :
    maxEllipseDiscRadius δ t =
      if |t| ≤ 4 * δ / (1 + δ) then (1 - δ) * Real.sqrt (1 - t ^ 2 / (4 * δ))
      else 1 + δ - |t| := by
  split_ifs with h
  · exact maxEllipseDiscRadius_of_abs_le hδ0 hδ1 h
  · exact maxEllipseDiscRadius_of_le_abs hδ0 hδ1 ht (le_of_not_ge h)

end MaximalDiscs

section AnnulusSymmetricHolomorphic

/-- Uniqueness on $G_\delta$ of a factorization through $\pi_\delta : R_\delta \to G_\delta$. -/
theorem eqOn_openEllipse_of_comp_annulusToEllipse {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {φ₁ φ₂ : ℂ → ℂ}
    (h : ∀ z ∈ openUnitAnnulus δ, φ₁ (annulusToEllipse δ z) = φ₂ (annulusToEllipse δ z)) :
    Set.EqOn φ₁ φ₂ (openEllipse δ) := fun μ hμ ↦ by
  rw [← annulusToEllipse_image_openAnnulus hδ0 hδ1] at hμ
  obtain ⟨z, hz, rfl⟩ := hμ; exact h z hz

private lemma continuousAt_sqrt_zero : ContinuousAt Complex.sqrt 0 := by
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, fun w hw ↦ ?_⟩
  rw [dist_zero_right] at hw; rw [Complex.sqrt_zero, dist_zero_right]
  exact (abs_lt_of_sq_lt_sq' (by rw [← norm_pow, Complex.sq_sqrt w]; exact hw) hε.le).2

private lemma differentiableAt_of_continuousAt_of_sq_ne {f : ℂ → ℂ} {z₀ c : ℂ}
    (hf : ContinuousAt f z₀)
    (hdiff : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → z ^ 2 ≠ c → DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ f z₀ := by
  set w : ℂ := Complex.sqrt c
  have hne (u : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, z ≠ u := by
    by_cases h : z₀ = u
    · subst h; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isClosed_singleton.isOpen_compl.mem_nhds h)
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hf).differentiableAt
  filter_upwards [hdiff.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin, hne w, hne (-w)]
    with z hz hz0 hzw hznw
  exact hz hz0 fun h2 ↦ (mul_eq_zero.mp (by
    linear_combination h2 - Complex.sq_sqrt c : (z - w) * (z + w) = 0)).elim
    (fun h ↦ hzw (sub_eq_zero.mp h)) (fun h ↦ hznw (eq_neg_of_add_eq_zero_left h))

private lemma localInverse_spec {f : ℂ → ℂ} {f' a : ℂ} (hf : HasStrictDerivAt f f' a)
    (hf' : f' ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g (f a) ∧ g (f a) = a ∧ ∀ᶠ y in 𝓝 (f a), f (g y) = y :=
  let he := hf.hasStrictFDerivAt_equiv hf'
  ⟨he.localInverse _ _ _, he.to_localInverse.differentiableAt, he.localInverse_apply_image,
    he.eventually_right_inverse⟩

private lemma localInverse_add_div {p z₀ s₀ : ℂ} (hz₀ : z₀ ≠ 0) (hsum : z₀ + p / z₀ = s₀)
    (hne : s₀ ^ 2 ≠ 4 * p) :
    ∃ ζ : ℂ → ℂ, DifferentiableAt ℂ ζ s₀ ∧ ζ s₀ = z₀ ∧
      ∀ᶠ s in 𝓝 s₀, ζ s + p / ζ s = s := by
  have h0 : HasStrictDerivAt (fun z : ℂ ↦ z + p * z⁻¹) (1 + p * -(z₀ ^ 2)⁻¹) z₀ :=
    (hasStrictDerivAt_id z₀).add ((hasStrictDerivAt_inv hz₀).const_mul p)
  have hf : (fun z : ℂ ↦ z + p * z⁻¹) = fun z : ℂ ↦ z + p / z := by ext z; rw [div_eq_mul_inv]
  rw [hf, show (1 : ℂ) + p * -(z₀ ^ 2)⁻¹ = 1 - p * z₀⁻¹ ^ 2 by rw [inv_pow]; ring] at h0
  have hd_ne : (1 : ℂ) - p * z₀⁻¹ ^ 2 ≠ 0 := fun h0 ↦ hne (by
    have hp : p = z₀ ^ 2 := by
      have h1 : (1 : ℂ) = p * z₀⁻¹ ^ 2 := sub_eq_zero.mp h0
      field_simp [hz₀] at h1; exact h1.symm
    rw [← hsum, hp]; field_simp [hz₀]; ring)
  simpa only [hsum] using localInverse_spec h0 hd_ne

/-- **(Lemma `dp.lem.10`)**: For $\delta \in (0, 1)$, $\psi \in \mathcal{O}(R_\delta)$ factors as
$\psi = \varphi \circ \pi_\delta$ for $\varphi \in \mathcal{O}(G_\delta)$ iff $\psi(\delta / z)
= \psi(z)$ on $R_\delta$. -/
theorem exists_holomorphic_comp_annulusToEllipse_iff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (openUnitAnnulus δ)) :
    (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (openEllipse δ) ∧
      ∀ z ∈ openUnitAnnulus δ, ψ z = φ (annulusToEllipse δ z)) ↔
      ∀ z ∈ openUnitAnnulus δ, ψ ((δ : ℂ) / z) = ψ z := by
  constructor
  · rintro ⟨φ, _, hcomp⟩ z hz; have hzn : 0 < ‖z‖ := hδ0.trans hz.1
    have hinv_mem : (δ : ℂ) / z ∈ openUnitAnnulus δ := by
      rw [mem_openUnitAnnulus, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
      exact ⟨(lt_div_iff₀ hzn).mpr (mul_lt_of_lt_one_right hδ0 hz.2), (div_lt_one hzn).mpr hz.1⟩
    rw [hcomp _ hinv_mem, annulusToEllipse_inv hδ0.ne' z, ← hcomp z hz]
  · intro hsym
    let σ : ℂ → ℂ := fun μ ↦ (μ + Complex.sqrt (μ ^ 2 - 4 * (δ : ℂ))) / 2
    let φ : ℂ → ℂ := fun μ ↦ ψ (σ μ)
    have hσ_quad (μ : ℂ) : (σ μ) ^ 2 - μ * σ μ + (δ : ℂ) = 0 := by
      have hw := Complex.sq_sqrt (μ ^ 2 - 4 * (δ : ℂ)); simp only [σ]; linear_combination hw / 4
    have hσ_ne (μ : ℂ) : σ μ ≠ 0 := fun h0 ↦ by
      have hq := hσ_quad μ; rw [h0] at hq; norm_num at hq; exact hδ0.ne' hq
    have hσ_pi (μ : ℂ) : annulusToEllipse δ (σ μ) = μ := by
      rw [annulusToEllipse_apply]; field_simp [hσ_ne μ]; linear_combination hσ_quad μ
    have hcomp (z : ℂ) (hz : z ∈ openUnitAnnulus δ) : ψ z = φ (annulusToEllipse δ z) := by
      set μ : ℂ := annulusToEllipse δ z; have hz0 : z ≠ 0 := norm_pos_iff.mp (hδ0.trans hz.1)
      have hfac : (σ μ - z) * (σ μ - (δ : ℂ) / z) = 0 := by
        rw [show (σ μ - z) * (σ μ - (δ : ℂ) / z) = ((σ μ) ^ 2 - μ * σ μ + (δ : ℂ)) -
            (z ^ 2 - μ * z + (δ : ℂ)) + (σ μ - z) * (μ - (z + (δ : ℂ) / z)) by
              field_simp [hz0]; ring,
          hσ_quad μ, (annulusToEllipse_eq_iff_quadratic hz0).mp rfl]; simp [μ]
      rcases mul_eq_zero.mp hfac with h | h
      · simp only [φ, sub_eq_zero.mp h]
      · simp only [φ, sub_eq_zero.mp h, hsym z hz]
    have hdiff_off (μ₀ : ℂ) (hμ₀ : μ₀ ∈ openEllipse δ) (hμ₀2 : μ₀ ^ 2 ≠ 4 * (δ : ℂ)) :
        DifferentiableAt ℂ φ μ₀ := by
      have hz₀_mem := mem_openAnnulus_of_annulusToEllipse_eq_of_mem_openEllipse hδ0 hδ1
        (hσ_ne μ₀) (hσ_pi μ₀) hμ₀
      obtain ⟨g, hg_diff, hg_self, hg_inv⟩ := localInverse_add_div (hσ_ne μ₀) (hσ_pi μ₀) hμ₀2
      have hg_nhds := (isOpen_openUnitAnnulus δ).mem_nhds (hg_self ▸ hz₀_mem)
      have hev : φ =ᶠ[𝓝 μ₀] fun μ ↦ ψ (g μ) := by
        filter_upwards [hg_inv, hg_diff.continuousAt.eventually_mem hg_nhds] with μ h1 h2
        have h1' : annulusToEllipse δ (g μ) = μ := h1; rw [hcomp (g μ) h2, h1']
      exact ((hψ.differentiableAt hg_nhds).comp μ₀ hg_diff).congr_of_eventuallyEq hev
    refine ⟨φ, fun μ₀ hμ₀ ↦ (differentiableAt_of_continuousAt_of_sq_ne
        (c := 4 * (δ : ℂ)) ?_ ?_).differentiableWithinAt, hcomp⟩
    · by_cases hμ₀2 : μ₀ ^ 2 = 4 * (δ : ℂ)
      · have hsqrt : ContinuousAt (fun μ : ℂ ↦ Complex.sqrt (μ ^ 2 - 4 * (δ : ℂ))) μ₀ :=
          continuousAt_sqrt_zero.comp_of_eq (by fun_prop) (by rw [hμ₀2, sub_self])
        have hσ_mem := mem_openAnnulus_of_annulusToEllipse_eq_of_mem_openEllipse hδ0 hδ1
          (hσ_ne μ₀) (hσ_pi μ₀) hμ₀
        exact (hψ.continuousOn.continuousAt ((isOpen_openUnitAnnulus δ).mem_nhds hσ_mem)).comp
          ((continuousAt_id.add hsqrt).div_const 2)
      · exact (hdiff_off μ₀ hμ₀ hμ₀2).continuousAt
    · filter_upwards [(isOpen_openEllipse δ).mem_nhds hμ₀] with μ hμ _ hne2
      exact hdiff_off μ hμ hne2

end AnnulusSymmetricHolomorphic

section SymmetrizedBidisc

/-- The symmetrization map $\rho(z_1, z_2) = (z_1 + z_2, z_1 z_2)$ on $\mathbb{C}^2$. -/
def symmetrizationMap (z : ℂ × ℂ) : ℂ × ℂ := (z.1 + z.2, z.1 * z.2)

/-- Definitional formula for `Complex.symmetrizationMap`. -/
theorem symmetrizationMap_def (z : ℂ × ℂ) : symmetrizationMap z = (z.1 + z.2, z.1 * z.2) := rfl

@[simp, grind =] theorem symmetrizationMap_apply (z₁ z₂ : ℂ) :
    symmetrizationMap (z₁, z₂) = (z₁ + z₂, z₁ * z₂) := rfl

/-- The symmetrized bidisc $G = \rho(\mathbb{D}^2) \subseteq \mathbb{C}^2$. -/
noncomputable def symmetrizedBidisc : Set (ℂ × ℂ) :=
  symmetrizationMap '' (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1)

/-- Definitional formula for `Complex.symmetrizedBidisc`. -/
theorem symmetrizedBidisc_def :
    symmetrizedBidisc =
      symmetrizationMap '' (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) := rfl

private lemma norm_symmetrizedBidisc_identity (z₁ z₂ : ℂ) :
    (1 - ‖z₁ * z₂‖ ^ 2) ^ 2 -
        ‖(z₁ + z₂) - starRingEnd ℂ (z₁ + z₂) * (z₁ * z₂)‖ ^ 2 =
      (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) * ‖1 - z₁ * starRingEnd ℂ z₂‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im]; ring

/-- **Agler--Young characterization of $G$**: $(s, p) \in G \iff \|s - \overline{s} p\| < 1 -
\|p\|^2$. -/
theorem mem_symmetrizedBidisc_iff (s p : ℂ) :
    (s, p) ∈ symmetrizedBidisc ↔ ‖s - starRingEnd ℂ s * p‖ < 1 - ‖p‖ ^ 2 := by
  constructor
  · rintro ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, hsp⟩
    rw [symmetrizationMap_apply, Prod.mk.injEq] at hsp; rcases hsp with ⟨rfl, rfl⟩
    rw [mem_ball_zero_iff] at hz₁ hz₂
    have hlt : ‖z₁ * starRingEnd ℂ z₂‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg z₁, norm_nonneg z₂]
    have h3 : 0 < ‖1 - z₁ * starRingEnd ℂ z₂‖ := (sub_pos.mpr hlt).trans_le
      (by simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (z₁ * starRingEnd ℂ z₂))
    have hpos : 0 < (1 - ‖z₁ * z₂‖ ^ 2) ^ 2 -
        ‖(z₁ + z₂) - starRingEnd ℂ (z₁ + z₂) * (z₁ * z₂)‖ ^ 2 := by
      rw [norm_symmetrizedBidisc_identity]
      exact mul_pos (mul_pos (by nlinarith [norm_nonneg z₁]) (by nlinarith [norm_nonneg z₂]))
        (sq_pos_of_pos h3)
    have hp1 : 0 < 1 - ‖z₁ * z₂‖ ^ 2 := by
      have : ‖z₁ * z₂‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      nlinarith [norm_nonneg (z₁ * z₂)]
    exact (abs_lt_of_sq_lt_sq' (by linarith) hp1.le).2
  · intro hlt
    have hp1 : 0 < 1 - ‖p‖ ^ 2 :=
      sub_pos.mpr (by linarith [norm_nonneg (s - starRingEnd ℂ s * p)])
    set w : ℂ := Complex.sqrt (s ^ 2 - 4 * p)
    have hw : w ^ 2 = s ^ 2 - 4 * p := Complex.sq_sqrt _
    set z₁ : ℂ := (s + w) / 2; set z₂ : ℂ := (s - w) / 2
    have hsum : z₁ + z₂ = s := by simp only [z₁, z₂]; ring
    have hprod : z₁ * z₂ = p := by simp only [z₁, z₂]; linear_combination -hw / 4
    have hid := norm_symmetrizedBidisc_identity z₁ z₂; rw [hsum, hprod] at hid
    have hmul_pos : 0 < (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) := pos_of_mul_pos_left
      (by rw [← hid]; linarith [pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero]) (sq_nonneg _)
    refine ⟨(z₁, z₂), ?_, by rw [symmetrizationMap_apply, hsum, hprod]⟩
    rw [mem_prod, mem_ball_zero_iff, mem_ball_zero_iff]
    rcases mul_pos_iff.mp hmul_pos with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨(abs_lt_of_sq_lt_sq' (by linarith) zero_le_one).2,
        (abs_lt_of_sq_lt_sq' (by linarith) zero_le_one).2⟩
    · have hz1 := (one_lt_sq_iff₀ (norm_nonneg z₁)).mp (sub_neg.mp ha)
      have hz2 := (one_lt_sq_iff₀ (norm_nonneg z₂)).mp (sub_neg.mp hb)
      have hp2 := (one_lt_sq_iff₀ (norm_nonneg p)).mpr (by rw [← hprod, norm_mul]; nlinarith)
      linarith

/-- The symmetrized bidisc $G$ is open in $\mathbb{C} \times \mathbb{C}$. -/
theorem isOpen_symmetrizedBidisc : IsOpen symmetrizedBidisc := by
  have heq : symmetrizedBidisc =
      {q : ℂ × ℂ | ‖q.1 - starRingEnd ℂ q.1 * q.2‖ < 1 - ‖q.2‖ ^ 2} := by
    ext ⟨s, p⟩; exact mem_symmetrizedBidisc_iff s p
  rw [heq]; exact isOpen_lt (by fun_prop) (by fun_prop)

/-- **(Lemma `sym.lem.10`)**: For $\delta \in [0, 1)$, $(s, \delta) \in G \iff s \in G_\delta$. -/
theorem mem_symmetrizedBidisc_real_iff {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (s : ℂ) :
    (s, (δ : ℂ)) ∈ symmetrizedBidisc ↔ s ∈ openEllipse δ := by
  rw [mem_symmetrizedBidisc_iff, mem_openEllipse, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hδ0]
  obtain ⟨h1, h2⟩ : 0 < 1 + δ ∧ 0 < 1 - δ := ⟨by linarith, by linarith⟩
  have h12 : 0 < 1 - δ ^ 2 := by nlinarith
  rw [show ‖s - starRingEnd ℂ s * (δ : ℂ)‖ < 1 - δ ^ 2 ↔
      ‖s - starRingEnd ℂ s * (δ : ℂ)‖ ^ 2 < (1 - δ ^ 2) ^ 2 from
    ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero,
      fun h ↦ (abs_lt_of_sq_lt_sq' h h12.le).2⟩, ← re_sq_add_im_sq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
  rw [show (s.re - s.re * δ) ^ 2 + (s.im - -s.im * δ) ^ 2 =
      (1 + δ) ^ 2 * (1 - δ) ^ 2 * (s.re ^ 2 / (1 + δ) ^ 2 + s.im ^ 2 / (1 - δ) ^ 2) by
        field_simp [h1.ne', h2.ne']; ring,
    show (1 - δ ^ 2) ^ 2 = (1 + δ) ^ 2 * (1 - δ) ^ 2 * 1 by ring]
  exact mul_lt_mul_iff_right₀ (mul_pos (sq_pos_of_pos h1) (sq_pos_of_pos h2))

/-- Uniqueness on $G$ of a factorization through $\rho : \mathbb{D}^2 \to G$. -/
theorem eqOn_symmetrizedBidisc_of_comp {Φ₁ Φ₂ : ℂ × ℂ → ℂ}
    (h : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ z₂ ∈ Metric.ball (0 : ℂ) 1,
      Φ₁ (z₁ + z₂, z₁ * z₂) = Φ₂ (z₁ + z₂, z₁ * z₂)) :
    Set.EqOn Φ₁ Φ₂ symmetrizedBidisc := by
  rintro _ ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩; exact h z₁ hz₁ z₂ hz₂

private def finTwoProdCLE : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ where
  toFun x := (x 0, x 1); invFun p := ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by rw [continuous_pi_iff]; intro i; fin_cases i <;> fun_prop

private lemma finTwoProdCLE_apply (x : Fin 2 → ℂ) : finTwoProdCLE x = (x 0, x 1) := rfl

private lemma waring_lagrange_continuousOn {Ψ : ℂ × ℂ → ℂ}
    (hΨ : ContinuousOn Ψ (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1))
    (hsym : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ z₂ ∈ Metric.ball (0 : ℂ) 1,
      Ψ (z₁, z₂) = Ψ (z₂, z₁))
    (r₁ r₂ : ℂ × ℂ → ℂ) (hr_sum : ∀ q, r₁ q + r₂ q = q.1)
    (hr_prod : ∀ q, r₁ q * r₂ q = q.2)
    (hr_mem : ∀ q ∈ symmetrizedBidisc,
      r₁ q ∈ Metric.ball (0 : ℂ) 1 ∧ r₂ q ∈ Metric.ball (0 : ℂ) 1) :
    ContinuousOn (fun q ↦ Ψ (r₁ q, r₂ q)) symmetrizedBidisc := by
  intro q₀ hq₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨hw₁, hw₂⟩ := hr_mem q₀ hq₀
  have hD : IsOpen (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_ball.prod isOpen_ball
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp (hΨ.continuousAt
    (x := (r₁ q₀, r₂ q₀)) (hD.mem_nhds (mem_prod.mpr ⟨hw₁, hw₂⟩))) ε hε
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp (hΨ.continuousAt
    (x := (r₂ q₀, r₁ q₀)) (hD.mem_nhds (mem_prod.mpr ⟨hw₂, hw₁⟩))) ε hε
  set η : ℝ := min δ₁ δ₂; have hη : 0 < η := lt_min hδ₁ hδ₂
  set θ : ℝ := min (η / 2) ((η / 2) ^ 2 / 2)
  refine ⟨θ, lt_min (half_pos hη) (by positivity), fun q hq hdist ↦ ?_⟩
  have hd1 : dist q.1 q₀.1 < θ := (le_max_left _ _).trans_lt (Prod.dist_eq.symm.trans_lt hdist)
  have hd2 : dist q.2 q₀.2 < θ := (le_max_right _ _).trans_lt (Prod.dist_eq.symm.trans_lt hdist)
  have hd1_half : dist q.1 q₀.1 < η / 2 := hd1.trans_le (min_le_left _ _)
  have hmul_le : dist (r₁ q) (r₁ q₀) * dist (r₁ q) (r₂ q₀) ≤ 2 * θ := by
    rw [dist_eq_norm, dist_eq_norm, ← norm_mul,
      show (r₁ q - r₁ q₀) * (r₁ q - r₂ q₀) = (q.1 - q₀.1) * r₁ q - (q.2 - q₀.2) by
        rw [← hr_sum q, ← hr_prod q, ← hr_sum q₀, ← hr_prod q₀]; ring]
    have h1 : dist q.1 q₀.1 * ‖r₁ q‖ ≤ θ * 1 := mul_le_mul hd1.le
      (mem_ball_zero_iff.mp (hr_mem q hq).1).le (norm_nonneg _)
      (lt_min (half_pos hη) (by positivity)).le
    exact (norm_sub_le _ _).trans (by rw [norm_mul, ← dist_eq_norm, ← dist_eq_norm]; linarith)
  have hstep (w₁ w₂ : ℂ) (hsumw : w₁ + w₂ = q₀.1) (hle : dist (r₁ q) w₁ ≤ dist (r₁ q) w₂)
      (hm : dist (r₁ q) w₁ * dist (r₁ q) w₂ ≤ 2 * θ) :
      dist (r₁ q) w₁ < η ∧ dist (r₂ q) w₂ < η := by
    have h_sqrt : Real.sqrt (2 * θ) ≤ η / 2 :=
      (Real.sqrt_le_sqrt (by linarith [min_le_right (η / 2) ((η / 2) ^ 2 / 2)])).trans_eq
        (Real.sqrt_sq (half_pos hη).le)
    have h1 : dist (r₁ q) w₁ ≤ η / 2 :=
      (Real.le_sqrt_of_sq_le (by nlinarith [dist_nonneg (x := r₁ q) (y := w₁)])).trans h_sqrt
    have h2 : dist (r₂ q) w₂ < η := by
      rw [dist_eq_norm, show r₂ q - w₂ = (q.1 - q₀.1) - (r₁ q - w₁) by
        linear_combination hr_sum q - hsumw]
      exact (norm_sub_le _ _).trans_lt (by rw [← dist_eq_norm, ← dist_eq_norm]; linarith)
    exact ⟨h1.trans_lt (half_lt_self hη), h2⟩
  rcases le_total (dist (r₁ q) (r₁ q₀)) (dist (r₁ q) (r₂ q₀)) with hle | hle
  · obtain ⟨a1, a2⟩ := hstep (r₁ q₀) (r₂ q₀) (hr_sum q₀) hle hmul_le
    refine hb₁ (mem_ball.mpr ?_); rw [Prod.dist_eq]
    exact max_lt (a1.trans_le (min_le_left δ₁ δ₂)) (a2.trans_le (min_le_left δ₁ δ₂))
  · obtain ⟨a1, a2⟩ :=
      hstep (r₂ q₀) (r₁ q₀) (by rw [add_comm, hr_sum q₀]) hle (by rwa [mul_comm])
    rw [hsym (r₁ q₀) hw₁ (r₂ q₀) hw₂]; refine hb₂ (mem_ball.mpr ?_); rw [Prod.dist_eq]
    exact max_lt (a1.trans_le (min_le_right δ₁ δ₂)) (a2.trans_le (min_le_right δ₁ δ₂))

private lemma localInverse_mul_sub {s₀ z₁ p₀ : ℂ} (hz_ne : 2 * z₁ ≠ s₀)
    (hprod : z₁ * (s₀ - z₁) = p₀) :
    ∃ η : ℂ → ℂ, DifferentiableAt ℂ η p₀ ∧ η p₀ = z₁ ∧
      ∀ᶠ p in 𝓝 p₀, η p * (s₀ - η p) = p := by
  have h0 :
      HasStrictDerivAt (fun z : ℂ ↦ z * (s₀ - z)) (1 * (s₀ - z₁) + z₁ * (0 - 1)) z₁ :=
    (hasStrictDerivAt_id z₁).mul ((hasStrictDerivAt_const z₁ s₀).sub (hasStrictDerivAt_id z₁))
  rw [show (1 : ℂ) * (s₀ - z₁) + z₁ * (0 - 1) = s₀ - 2 * z₁ by ring] at h0
  simpa only [hprod] using localInverse_spec h0 (sub_ne_zero.mpr hz_ne.symm)

/-- **Waring--Lagrange Theorem for Holomorphic Functions on $\mathbb{D}^2$**: Every symmetric
holomorphic function $\Psi$ on $\mathbb{D}^2$ factors uniquely as $\Psi(z_1, z_2) = \Phi(z_1 + z_2,
z_1 z_2)$ with $\Phi \in \mathcal{O}(G)$ and $\sup_G \|\Phi\| = \sup_{\mathbb{D}^2} \|\Psi\|$. -/
theorem waring_lagrange_symmetrizedBidisc {Ψ : ℂ × ℂ → ℂ}
    (hΨ : DifferentiableOn ℂ Ψ (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1))
    (hsym : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ z₂ ∈ Metric.ball (0 : ℂ) 1,
      Ψ (z₁, z₂) = Ψ (z₂, z₁)) :
    ∃ Φ : ℂ × ℂ → ℂ, DifferentiableOn ℂ Φ symmetrizedBidisc ∧
      (∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ z₂ ∈ Metric.ball (0 : ℂ) 1,
        Φ (z₁ + z₂, z₁ * z₂) = Ψ (z₁, z₂)) ∧
      (⨆ p : symmetrizedBidisc, ‖Φ p.1‖ₑ) =
        ⨆ z : (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1), ‖Ψ z.1‖ₑ := by
  let r₁ : ℂ × ℂ → ℂ := fun q ↦ (q.1 + Complex.sqrt (q.1 ^ 2 - 4 * q.2)) / 2
  let r₂ : ℂ × ℂ → ℂ := fun q ↦ (q.1 - Complex.sqrt (q.1 ^ 2 - 4 * q.2)) / 2
  let Φ : ℂ × ℂ → ℂ := fun q ↦ Ψ (r₁ q, r₂ q)
  have hr_sum (q : ℂ × ℂ) : r₁ q + r₂ q = q.1 := by simp only [r₁, r₂]; ring
  have hr_prod (q : ℂ × ℂ) : r₁ q * r₂ q = q.2 := by
    have hw := Complex.sq_sqrt (q.1 ^ 2 - 4 * q.2); simp only [r₁, r₂]; linear_combination -hw / 4
  have hr_diff_sq (q : ℂ × ℂ) : (r₁ q - r₂ q) ^ 2 = q.1 ^ 2 - 4 * q.2 := by
    have hw := Complex.sq_sqrt (q.1 ^ 2 - 4 * q.2); simp only [r₁, r₂]; linear_combination hw
  have hr_pair_eq (z₁ z₂ : ℂ) :
      (r₁ (z₁ + z₂, z₁ * z₂) = z₁ ∧ r₂ (z₁ + z₂, z₁ * z₂) = z₂) ∨
      (r₁ (z₁ + z₂, z₁ * z₂) = z₂ ∧ r₂ (z₁ + z₂, z₁ * z₂) = z₁) := by
    set w := Complex.sqrt ((z₁ + z₂) ^ 2 - 4 * (z₁ * z₂))
    have hw : w ^ 2 = (z₁ - z₂) ^ 2 := (Complex.sq_sqrt _).trans (by ring)
    rcases mul_eq_zero.mp (by linear_combination hw : (w - (z₁ - z₂)) * (w + (z₁ - z₂)) = 0)
      with h | h
    · left; refine ⟨?_, ?_⟩
      · change (z₁ + z₂ + w) / 2 = z₁; rw [sub_eq_zero.mp h]; ring
      · change (z₁ + z₂ - w) / 2 = z₂; rw [sub_eq_zero.mp h]; ring
    · right; refine ⟨?_, ?_⟩
      · change (z₁ + z₂ + w) / 2 = z₂; rw [show w = z₂ - z₁ by linear_combination h]; ring
      · change (z₁ + z₂ - w) / 2 = z₁; rw [show w = z₂ - z₁ by linear_combination h]; ring
  have hcomp (z₁ : ℂ) (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1)
      (z₂ : ℂ) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1) : Φ (z₁ + z₂, z₁ * z₂) = Ψ (z₁, z₂) := by
    rcases hr_pair_eq z₁ z₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Φ, h1, h2]
    · simp only [Φ, h1, h2, hsym z₁ hz₁ z₂ hz₂]
  have hr_mem : ∀ q ∈ symmetrizedBidisc,
      r₁ q ∈ Metric.ball (0 : ℂ) 1 ∧ r₂ q ∈ Metric.ball (0 : ℂ) 1 := by
    rintro q ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩; rw [symmetrizationMap_apply]
    rcases hr_pair_eq z₁ z₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact ⟨hz₁, hz₂⟩;
      exact ⟨hz₂, hz₁⟩]
  have hcont := waring_lagrange_continuousOn hΨ.continuousOn hsym r₁ r₂ hr_sum hr_prod hr_mem
  have hcontAt (q : ℂ × ℂ) (hq : q ∈ symmetrizedBidisc) : ContinuousAt Φ q :=
    (hcont q hq).continuousAt (IsOpen.mem_nhds isOpen_symmetrizedBidisc hq)
  have hD : IsOpen (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_ball.prod isOpen_ball
  have hdiff_s_off (s₀ p₀ : ℂ) (hq₀ : (s₀, p₀) ∈ symmetrizedBidisc)
      (hne : s₀ ^ 2 ≠ 4 * p₀) : DifferentiableAt ℂ (fun s ↦ Φ (s, p₀)) s₀ := by
    obtain ⟨hz₁, hz₂⟩ := hr_mem (s₀, p₀) hq₀
    have hz_ne : r₁ (s₀, p₀) ≠ r₂ (s₀, p₀) := fun h ↦
      hne (sub_eq_zero.mp (by rw [← hr_diff_sq (s₀, p₀), h, sub_self, sq, mul_zero]))
    obtain ⟨z₀, w₀, hz₀_ne, hz₀_mem, hw₀_mem, hsum_z₀, hmul_z₀⟩ :
        ∃ z₀ w₀ : ℂ, z₀ ≠ 0 ∧ z₀ ∈ Metric.ball (0 : ℂ) 1 ∧
          w₀ ∈ Metric.ball (0 : ℂ) 1 ∧ z₀ + w₀ = s₀ ∧ z₀ * w₀ = p₀ := by
      by_cases h1 : r₁ (s₀, p₀) ≠ 0
      · exact ⟨r₁ (s₀, p₀), r₂ (s₀, p₀), h1, hz₁, hz₂, hr_sum _, hr_prod _⟩
      · exact ⟨r₂ (s₀, p₀), r₁ (s₀, p₀), fun h ↦ hz_ne ((not_ne_iff.mp h1).trans h.symm),
          hz₂, hz₁, (add_comm _ _).trans (hr_sum _), (mul_comm _ _).trans (hr_prod _)⟩
    have hw₀_div : p₀ / z₀ = w₀ := (eq_div_of_mul_eq hz₀_ne (mul_comm w₀ z₀ ▸ hmul_z₀)).symm
    obtain ⟨ζ, hζ_diff, hζ_self, hζ_inv⟩ :=
      localInverse_add_div hz₀_ne (by rw [hw₀_div, hsum_z₀]) hne
    have hpz₀_mem : p₀ / ζ s₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [hζ_self, hw₀_div]; exact hw₀_mem
    have hev : (fun s ↦ Φ (s, p₀)) =ᶠ[𝓝 s₀] fun s ↦ Ψ (ζ s, p₀ / ζ s) := by
      filter_upwards [hζ_inv, hζ_diff.continuousAt.eventually_ne (hζ_self ▸ hz₀_ne),
        hζ_diff.continuousAt.eventually_mem (isOpen_ball.mem_nhds (hζ_self ▸ hz₀_mem)),
        (continuousAt_const.div hζ_diff.continuousAt (hζ_self ▸ hz₀_ne)).eventually_mem
          (isOpen_ball.mem_nhds hpz₀_mem)] with s hs1 hs2 hs3 hs4
      have hfg := hcomp (ζ s) hs3 (p₀ / ζ s) hs4; rwa [hs1, mul_div_cancel₀ p₀ hs2] at hfg
    exact ((hΨ.differentiableAt (hD.mem_nhds (mem_prod.mpr
      ⟨hζ_self ▸ hz₀_mem, hpz₀_mem⟩))).comp s₀ (hζ_diff.prodMk
      ((differentiableAt_const p₀).div hζ_diff (hζ_self ▸ hz₀_ne)))).congr_of_eventuallyEq hev
  have hdiff_p_off (s₀ p₀ : ℂ) (hq₀ : (s₀, p₀) ∈ symmetrizedBidisc)
      (hne : s₀ ^ 2 ≠ 4 * p₀) : DifferentiableAt ℂ (fun p ↦ Φ (s₀, p)) p₀ := by
    obtain ⟨hz₁, hz₂⟩ := hr_mem (s₀, p₀) hq₀
    set z₁ := r₁ (s₀, p₀); set z₂ := r₂ (s₀, p₀)
    have hz_ne : z₁ ≠ z₂ := fun h ↦ hne (sub_eq_zero.mp ((hr_diff_sq (s₀, p₀)).symm.trans (by
      change (z₁ - z₂) ^ 2 = 0; rw [h, sub_self, sq, mul_zero])))
    have hz_sum : z₁ + z₂ = s₀ := hr_sum (s₀, p₀)
    have h2z : 2 * z₁ ≠ s₀ := fun h ↦ hz_ne (by linear_combination h - hz_sum)
    have hsub : s₀ - z₁ = z₂ := by linear_combination hz_sum
    have hprod : z₁ * (s₀ - z₁) = p₀ := by rw [hsub]; exact hr_prod (s₀, p₀)
    obtain ⟨η, hη_diff, hη_self, hη_inv⟩ := localInverse_mul_sub h2z hprod
    have hsub_z₂ : s₀ - η p₀ ∈ Metric.ball (0 : ℂ) 1 := by rwa [hη_self, hsub]
    have hev : (fun p ↦ Φ (s₀, p)) =ᶠ[𝓝 p₀] fun p ↦ Ψ (η p, s₀ - η p) := by
      filter_upwards [hη_inv, hη_diff.continuousAt.eventually_mem
        (isOpen_ball.mem_nhds (by rwa [hη_self])),
        (continuousAt_const.sub hη_diff.continuousAt).eventually_mem
          (isOpen_ball.mem_nhds hsub_z₂)] with p hp1' hp2 hp3
      have hfg := hcomp (η p) hp2 (s₀ - η p) hp3
      rwa [show η p + (s₀ - η p) = s₀ by ring, hp1'] at hfg
    exact ((hΨ.differentiableAt (hD.mem_nhds (mem_prod.mpr
      ⟨by rwa [hη_self], hsub_z₂⟩))).comp p₀ (hη_diff.prodMk
      ((differentiableAt_const s₀).sub hη_diff))).congr_of_eventuallyEq hev
  have hdiff_s (s₀ p₀ : ℂ) (hq₀ : (s₀, p₀) ∈ symmetrizedBidisc) :
      DifferentiableAt ℂ (fun s ↦ Φ (s, p₀)) s₀ := by
    refine differentiableAt_of_continuousAt_of_sq_ne (c := 4 * p₀)
      (ContinuousAt.comp (g := Φ) (hcontAt (s₀, p₀) hq₀)
        (continuousAt_id.prodMk continuousAt_const)) ?_
    filter_upwards [(isOpen_symmetrizedBidisc.preimage
      (continuous_id.prodMk continuous_const)).mem_nhds hq₀] with s hs _ hne2
    exact hdiff_s_off s p₀ hs hne2
  have hdiff_p (s₀ p₀ : ℂ) (hq₀ : (s₀, p₀) ∈ symmetrizedBidisc) :
      DifferentiableAt ℂ (fun p ↦ Φ (s₀, p)) p₀ := by
    by_cases hne : s₀ ^ 2 = 4 * p₀
    · obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1
        (isOpen_symmetrizedBidisc.preimage (continuous_const.prodMk continuous_id)) p₀ hq₀
      refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨r, hr, fun p hpb hpn ↦
          hdiff_p_off s₀ p (hr_sub hpb) fun h2 ↦ hpn (mul_left_cancel₀
            (by norm_num : (4 : ℂ) ≠ 0) (hne.symm.trans h2)).symm⟩))
        (ContinuousAt.comp (g := Φ) (hcontAt (s₀, p₀) hq₀)
          (continuousAt_const.prodMk continuousAt_id))).differentiableAt
    · exact hdiff_p_off s₀ p₀ hq₀ hne
  have han : AnalyticOnNhd ℂ (Φ ∘ finTwoProdCLE) (finTwoProdCLE ⁻¹' symmetrizedBidisc) := by
    refine (hcont.comp finTwoProdCLE.continuous.continuousOn
      (mapsTo_preimage _ _)).analyticOnNhd_of_differentiableAt_update
      (isOpen_symmetrizedBidisc.preimage finTwoProdCLE.continuous) fun y hy i ↦ ?_
    fin_cases i
    · refine (hdiff_s (y 0) (y 1) hy).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
      rfl
    · refine (hdiff_p (y 0) (y 1) hy).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
      rfl
  have hdiff_Φ : DifferentiableOn ℂ Φ symmetrizedBidisc := by
    rw [show Φ = (Φ ∘ finTwoProdCLE) ∘ finTwoProdCLE.symm by ext q; simp]
    exact han.differentiableOn.comp finTwoProdCLE.symm.differentiableOn
      fun q hq ↦ by simpa using hq
  refine ⟨Φ, hdiff_Φ, hcomp, le_antisymm (iSup_le ?_) (iSup_le ?_)⟩
  · rintro ⟨q, ⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
    change ‖Φ (z₁ + z₂, z₁ * z₂)‖ₑ ≤ _; rw [hcomp z₁ hz₁ z₂ hz₂]
    exact le_iSup_of_le ⟨(z₁, z₂), ⟨hz₁, hz₂⟩⟩ le_rfl
  · rintro ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩⟩; rw [← hcomp z₁ hz₁ z₂ hz₂]
    exact le_iSup_of_le ⟨(z₁ + z₂, z₁ * z₂), ⟨(z₁, z₂), ⟨hz₁, hz₂⟩, rfl⟩⟩ le_rfl

end SymmetrizedBidisc

section Witnesses

/-- Positive membership witness for the symmetrized bidisc: $(0, 1/2) \in G$. -/
theorem zero_half_mem_symmetrizedBidisc : ((0 : ℂ), (1 / 2 : ℂ)) ∈ symmetrizedBidisc := by
  rw [mem_symmetrizedBidisc_iff]; norm_num

/-- Negative membership witness for the symmetrized bidisc: $(2, 0) \notin G$. -/
theorem two_zero_notMem_symmetrizedBidisc : ((2 : ℂ), (0 : ℂ)) ∉ symmetrizedBidisc := by
  rw [mem_symmetrizedBidisc_iff]; norm_num

/-- Positive membership witness for $G_{1/2}$: $1/2 \in G_{1/2}$. -/
theorem half_mem_openEllipse_half : (1 / 2 : ℂ) ∈ openEllipse (1 / 2) := by
  rw [mem_openEllipse]; norm_num

/-- Negative membership witness for $K_{1/2}$: $2 \notin K_{1/2}$. -/
theorem two_notMem_closedEllipse_half : (2 : ℂ) ∉ closedEllipse (1 / 2) := by
  rw [mem_closedEllipse]; norm_num

end Witnesses

end Complex
