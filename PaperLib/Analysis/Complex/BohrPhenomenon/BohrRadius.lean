module

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic

import PaperLib.Analysis.Complex.DiskSpace.Bergman
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# The Classical Bohr Radius, the Rogosinski Radius, and the Disk Dirichlet Area

Global majorant, partial-sum, and area functionals for the Bohr and Rogosinski phenomena on the
open unit disk `Metric.ball (0 : ℂ) 1`:
1. `Complex.bohrMajorantSum`, `Complex.taylorPartialSum`, `Complex.bohrRogosinskiSum`, and
   `Complex.diskDirichletArea`, with `[0, 1)` series summability and subdisk integrability.
2. Classical Bohr inequality (`Complex.IsDiskSchur.bohrMajorantSum_le_one`,
   `Complex.IsBoundedHolomorphicOn.bohrMajorantSum_le_supNorm`) and sharpness of `1 / 3`
   (`Complex.exists_isDiskSchur_one_lt_bohrMajorantSum`).
3. Szegő–Rogosinski cosine kernel positivity (`Complex.rogosinskiCosineKernel_pos`,
   `Complex.rogosinskiCosineKernel_nonneg`), classical Rogosinski radius `1 / 2`
   (`Complex.norm_taylorPartialSum_lt_one`, `Complex.IsDiskSchur.norm_taylorPartialSum_le_one`,
   `Complex.exists_norm_lt_one_and_one_lt_norm_taylorPartialSum`), and Bohr–Rogosinski dominance
   (`Complex.norm_taylorPartialSum_le_bohrRogosinskiSum`).
4. Planar Dirichlet area Parseval series (`Complex.diskDirichletArea_div_pi_eq_tsum`,
   `Complex.diskDirichletArea_div_pi_eq_tsum_succ`) and univalent image area
   (`Complex.diskDirichletArea_eq_volume_image`).

## Main declarations

- `Complex.bohrMajorantSum`, `Complex.taylorPartialSum`, `Complex.bohrRogosinskiSum`,
  `Complex.diskDirichletArea`.
- `Complex.IsDiskSchur.bohrMajorantSum_le_one`,
  `Complex.IsBoundedHolomorphicOn.bohrMajorantSum_le_supNorm`,
  `Complex.exists_isDiskSchur_one_lt_bohrMajorantSum`.
- `Complex.rogosinskiCosineKernel_nonneg`, `Complex.norm_taylorPartialSum_lt_one`,
  `Complex.IsDiskSchur.norm_taylorPartialSum_le_one`,
  `Complex.exists_norm_lt_one_and_one_lt_norm_taylorPartialSum`,
  `Complex.norm_taylorPartialSum_le_bohrRogosinskiSum`.
- `Complex.summable_mul_norm_taylorCoeffZero_sq_pow`, `Complex.diskDirichletArea_div_pi_eq_tsum`,
  `Complex.diskDirichletArea_div_pi_eq_tsum_succ`, `Complex.diskDirichletArea_eq_volume_image`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### Bohr majorant series, Taylor partial sums, Bohr–Rogosinski sum, and Dirichlet area -/

section DefinitionsAndBasicAPI

/-- The Bohr majorant series $M_f(r) = \sum_{n=0}^\infty \|a_n(f)\| r^n$ of `f : ℂ → ℂ` at `r`. -/
noncomputable def bohrMajorantSum (f : ℂ → ℂ) (r : ℝ) : ℝ := ∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n

/-- Explicit formula for `Complex.bohrMajorantSum`. -/
theorem bohrMajorantSum_def (f : ℂ → ℂ) (r : ℝ) :
    bohrMajorantSum f r = ∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n := by rfl

/-- At radius `r = 0`, `Complex.bohrMajorantSum f 0` equals `‖f 0‖`. -/
@[simp] theorem bohrMajorantSum_zero (f : ℂ → ℂ) : bohrMajorantSum f 0 = ‖f 0‖ := by
  rw [bohrMajorantSum_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Nonnegativity of `Complex.bohrMajorantSum f r` for `0 ≤ r`. -/
theorem bohrMajorantSum_nonneg (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ bohrMajorantSum f r := by
  rw [bohrMajorantSum_def]; exact tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr n)

/-- Absolute convergence of `∑ ‖taylorCoeffZero f n‖ * r ^ n` on `r ∈ [0, 1)` for `f` holomorphic
on `Metric.ball (0 : ℂ) 1`. -/
theorem summable_norm_taylorCoeffZero_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n) := by
  let ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hr.1]
  have hrρ : r < ρ := by dsimp [ρ]; linarith [hr.2]
  have hρ_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hρ_pos.le]; dsimp [ρ]; linarith [hr.2]
  have hlim : Tendsto (fun n : ℕ ↦ ‖taylorCoeffZero f n * (ρ : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using
      (hasSum_taylorCoeffZero_mul_pow hf hρ_mem).summable.tendsto_cofinite_zero.norm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
  have hgeom : Summable (fun n : ℕ ↦ C * (r / ρ) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr.1 hρ_pos.le)
      ((div_lt_one hρ_pos).mpr hrρ)).mul_left C
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 n))
    (fun n ↦ ?_) hgeom
  have hn : ‖taylorCoeffZero f n‖ * ρ ^ n ≤ C := by
    simpa [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ_pos.le] using
      mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  have hcancel : ∀ {s : ℝ}, s ≠ 0 → ‖taylorCoeffZero f n‖ * r ^ n =
      (‖taylorCoeffZero f n‖ * s ^ n) * (r / s) ^ n := fun hs ↦ by
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hs)]
  rw [hcancel hρ_pos.ne']
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg (div_nonneg hr.1 hρ_pos.le) n)

/-- The `N`-th Taylor partial sum $S_N(f)(z) = \sum_{n=0}^{N-1} a_n(f) z^n$ of `f : ℂ → ℂ`. -/
noncomputable def taylorPartialSum (f : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, taylorCoeffZero f n * z ^ n

/-- Explicit function-level formula for `Complex.taylorPartialSum`. -/
theorem taylorPartialSum_def (f : ℂ → ℂ) (N : ℕ) :
    taylorPartialSum f N = fun z : ℂ ↦ ∑ n ∈ Finset.range N, taylorCoeffZero f n * z ^ n := by rfl

/-- Pointwise evaluation of `Complex.taylorPartialSum`. -/
@[simp, grind =] theorem taylorPartialSum_apply (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    taylorPartialSum f N z = ∑ n ∈ Finset.range N, taylorCoeffZero f n * z ^ n := by rfl

/-- The `0`-th Taylor partial sum is the zero function. -/
@[simp] theorem taylorPartialSum_zero_left (f : ℂ → ℂ) : taylorPartialSum f 0 = 0 := by ext; simp

/-- The `1`-st Taylor partial sum is the constant function `f 0`. -/
theorem taylorPartialSum_one_left (f : ℂ → ℂ) (z : ℂ) : taylorPartialSum f 1 z = f 0 := by simp

/-- The Kayumov–Ponnusamy Bohr–Rogosinski sum
$R_N^f(z) = \|f(z)\| + \sum_{n=N}^\infty \|a_n(f)\|\,\|z\|^n$ of order `N` at `z : ℂ`. -/
noncomputable def bohrRogosinskiSum (f : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℝ :=
  ‖f z‖ + ∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * ‖z‖ ^ (n + N)

/-- Explicit function-level formula for `Complex.bohrRogosinskiSum`. -/
theorem bohrRogosinskiSum_def (f : ℂ → ℂ) (N : ℕ) :
    bohrRogosinskiSum f N =
      fun z : ℂ ↦ ‖f z‖ + ∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * ‖z‖ ^ (n + N) := by rfl

/-- Pointwise evaluation of `Complex.bohrRogosinskiSum`. -/
@[simp, grind =] theorem bohrRogosinskiSum_apply (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    bohrRogosinskiSum f N z =
      ‖f z‖ + ∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * ‖z‖ ^ (n + N) := by rfl

/-- Nonnegativity of `Complex.bohrRogosinskiSum f N z`. -/
theorem bohrRogosinskiSum_nonneg (f : ℂ → ℂ) (N : ℕ) (z : ℂ) : 0 ≤ bohrRogosinskiSum f N z :=
  add_nonneg (norm_nonneg _)
    (tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) (n + N)))

/-- Convergence of the majorant tail in `Complex.bohrRogosinskiSum` on `Metric.ball (0 : ℂ) 1`. -/
theorem summable_norm_taylorCoeffZero_add_mul_norm_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (N : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + N)‖ * ‖z‖ ^ (n + N)) :=
  (summable_nat_add_iff N).mpr
    (summable_norm_taylorCoeffZero_mul_pow hf ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩)

/-- The planar disk Dirichlet area functional
$S_r(f) = \int_{B(0, r)} \|f'(z)\|^2\,\mathrm{d}A(z)$ with respect to Lebesgue measure on `ℂ`. -/
noncomputable def diskDirichletArea (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : ℂ) r, ‖deriv f z‖ ^ 2

/-- Explicit formula for `Complex.diskDirichletArea`. -/
theorem diskDirichletArea_def (f : ℂ → ℂ) (r : ℝ) :
    diskDirichletArea f r = ∫ z in Metric.ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 := by rfl

/-- Nonnegativity of `Complex.diskDirichletArea f r`. -/
theorem diskDirichletArea_nonneg (f : ℂ → ℂ) (r : ℝ) : 0 ≤ diskDirichletArea f r := by
  rw [diskDirichletArea_def]
  exact setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _

/-- For `r ≤ 0`, `Metric.ball (0 : ℂ) r = ∅`, so `Complex.diskDirichletArea f r = 0`. -/
theorem diskDirichletArea_eq_zero_of_nonpos (f : ℂ → ℂ) {r : ℝ} (hr : r ≤ 0) :
    diskDirichletArea f r = 0 := by
  rw [diskDirichletArea_def, Metric.ball_eq_empty.mpr hr, setIntegral_empty]

/-- At `r = 0`, `Complex.diskDirichletArea f 0 = 0`. -/
@[simp] theorem diskDirichletArea_zero (f : ℂ → ℂ) : diskDirichletArea f 0 = 0 :=
  diskDirichletArea_eq_zero_of_nonpos f le_rfl

end DefinitionsAndBasicAPI

/-! ### Classical Bohr inequality and sharpness of the Bohr radius `1 / 3` -/

section ClassicalBohrRadius

/-- **Classical Bohr inequality for the disk Schur class**: for every `f ∈ IsDiskSchur` and every
`r ∈ [0, 1 / 3]`, `bohrMajorantSum f r ≤ 1`. -/
theorem IsDiskSchur.bohrMajorantSum_le_one {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) : bohrMajorantSum f r ≤ 1 := by
  have hr1 : r < 1 := by linarith [hr.2]
  have hsum := summable_norm_taylorCoeffZero_mul_pow hf.differentiableOn ⟨hr.1, hr1⟩
  have h0_le : ‖f 0‖ ≤ 1 := hf.norm_le_one (mem_ball_self one_pos)
  have ha0 : 0 ≤ 1 - ‖f 0‖ ^ 2 := by nlinarith [norm_nonneg (f 0)]
  rw [bohrMajorantSum_def, hsum.tsum_eq_zero_add]
  simp only [taylorCoeffZero_zero, pow_zero, mul_one]
  have hgeom : Summable (fun n : ℕ ↦ ((1 - ‖f 0‖ ^ 2) * r) * r ^ n) :=
    (summable_geometric_of_lt_one hr.1 hr1).mul_left ((1 - ‖f 0‖ ^ 2) * r)
  have htail_le : ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1) ≤
      ((1 - ‖f 0‖ ^ 2) * r) * (1 - r)⁻¹ := by
    refine (((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum (fun n ↦ ?_) hgeom).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr.1 hr1])
    have hw := hf.norm_taylorCoeffZero_le (Nat.le_add_left 1 n)
    rw [taylorCoeffZero_zero] at hw
    exact (mul_le_mul_of_nonneg_right hw (pow_nonneg hr.1 (n + 1))).trans_eq
      (by rw [pow_succ']; ring)
  have hr_half : r * (1 - r)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith [hr.2])]; linarith [hr.2]
  have hmul_half : ((1 - ‖f 0‖ ^ 2) * r) * (1 - r)⁻¹ ≤ (1 - ‖f 0‖ ^ 2) * (1 / 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr_half ha0
  nlinarith [htail_le, hmul_half, sq_nonneg (1 - ‖f 0‖)]

/-- **Classical Bohr inequality on $H^\infty(\mathbb{D})$**: for every bounded holomorphic function
`f` on `Metric.ball (0 : ℂ) 1` and every `r ∈ [0, 1 / 3]`,
`bohrMajorantSum f r ≤ BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) f`. -/
theorem IsBoundedHolomorphicOn.bohrMajorantSum_le_supNorm {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (Metric.ball 0 1) f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrMajorantSum f r ≤ BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) f := by
  let M : ℝ := BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) f
  have hM_nn : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg (Metric.ball 0 1) f
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hf0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 := fun z hz ↦
      norm_le_zero_iff.mp ((BoundedHolomorphicAlg.norm_apply_le_supNorm hf hz).trans hM0.symm.le)
    have htc0 : ∀ n : ℕ, taylorCoeffZero f n = 0 := fun n ↦
      taylorCoeffZero_eq_of_hasSum_on_ball (a := fun _ ↦ 0) (fun z hz ↦ by simp [hf0 z hz]) n
    have hb0 : bohrMajorantSum f r = 0 := by rw [bohrMajorantSum_def]; simp [htc0]
    exact hb0.le.trans hM_nn
  · let g : ℂ → ℂ := fun z ↦ (M : ℂ)⁻¹ * f z
    have hg : IsDiskSchur g := isDiskSchur_iff.mpr ⟨hf.differentiableOn.const_mul (M : ℂ)⁻¹,
      fun z hz ↦ by
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hM_pos.le, inv_mul_le_iff₀ hM_pos,
          mul_one]
        exact BoundedHolomorphicAlg.norm_apply_le_supNorm hf hz⟩
    have htc : ∀ n : ℕ, taylorCoeffZero g n = (M : ℂ)⁻¹ * taylorCoeffZero f n := fun n ↦
      taylorCoeffZero_eq_of_hasSum_on_ball (a := fun k ↦ (M : ℂ)⁻¹ * taylorCoeffZero f k)
        (fun z hz ↦ ((hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz).mul_left
          (M : ℂ)⁻¹).congr_fun fun _ ↦ by ring) n
    have hnorm_tc : ∀ n : ℕ, ‖taylorCoeffZero f n‖ = M * ‖taylorCoeffZero g n‖ := fun n ↦ by
      rw [htc n, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hM_pos.le,
        mul_inv_cancel_left₀ hM_pos.ne']
    calc bohrMajorantSum f r
        = ∑' n : ℕ, M * (‖taylorCoeffZero g n‖ * r ^ n) := by
          rw [bohrMajorantSum_def]; congr 1 with n; rw [hnorm_tc n, mul_assoc]
      _ = M * bohrMajorantSum g r := by rw [tsum_mul_left, bohrMajorantSum_def]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (hg.bohrMajorantSum_le_one hr) hM_pos.le
      _ = M := mul_one M

/-- Explicit Bohr majorant series of `Complex.diskMoebiusAdd a` for `a ∈ [0, 1)` and `r ∈ [0, 1)`:
`bohrMajorantSum (diskMoebiusAdd a) r = a + (1 - a ^ 2) * r / (1 - a * r)`. -/
theorem bohrMajorantSum_diskMoebiusAdd {a r : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrMajorantSum (diskMoebiusAdd a) r = a + (1 - a ^ 2) * r / (1 - a * r) := by
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hschur := isDiskSchur_diskMoebiusAdd (a := a) ⟨by linarith [ha.1], ha.2.le⟩
  have hsum := summable_norm_taylorCoeffZero_mul_pow hschur.differentiableOn hr
  rw [bohrMajorantSum_def, hsum.tsum_eq_zero_add, taylorCoeffZero_diskMoebiusAdd_zero, norm_real,
    Real.norm_of_nonneg ha.1, pow_zero, mul_one]
  congr 1
  have hterm : (fun n : ℕ ↦ ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ * r ^ (n + 1)) =
      fun n : ℕ ↦ ((1 - a ^ 2) * r) * (a * r) ^ n := by
    ext n
    rw [norm_taylorCoeffZero_diskMoebiusAdd_succ ha_oo (Nat.le_add_left 1 n), Nat.add_sub_cancel,
      abs_of_nonneg ha.1, pow_succ', mul_pow]
    ring
  rw [hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (mul_nonneg ha.1 hr.1) (by nlinarith [ha.1, ha.2, hr.1, hr.2]),
    div_eq_mul_inv]

/-- Explicit Möbius sharpness of the Bohr radius `1 / 3`: for every `r ∈ (1 / 3, 1)`, there exists
`a ∈ (0, 1)` such that `diskMoebiusAdd a` maps `Metric.ball 0 1` into itself and satisfies
`1 < bohrMajorantSum (diskMoebiusAdd a) r`. -/
theorem exists_diskMoebiusAdd_one_lt_bohrMajorantSum {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, IsDiskSchur (diskMoebiusAdd a) ∧
      Set.MapsTo (diskMoebiusAdd a) (Metric.ball 0 1) (Metric.ball 0 1) ∧
      1 < bohrMajorantSum (diskMoebiusAdd a) r := by
  have hr_pos : 0 < r := by linarith [hr.1]
  let b : ℝ := max 0 ((1 - r) / (2 * r))
  have hb_lt : b < 1 := max_lt zero_lt_one ((div_lt_one (by positivity)).mpr (by linarith [hr.1]))
  let a : ℝ := (b + 1) / 2
  have ha0 : 0 < a := by dsimp [a, b]; linarith [le_max_left (0 : ℝ) ((1 - r) / (2 * r))]
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hab : (1 - r) / (2 * r) < a :=
    (le_max_right (0 : ℝ) ((1 - r) / (2 * r))).trans_lt (by dsimp [a]; linarith)
  have h2ar : 1 < (1 + 2 * a) * r := by
    linarith [(div_lt_iff₀ (show 0 < 2 * r by positivity)).mp hab]
  have har_pos : 0 < 1 - a * r := by nlinarith [hr.2]
  refine ⟨a, ⟨ha0, ha1⟩, isDiskSchur_diskMoebiusAdd ⟨by linarith, ha1.le⟩,
    mapsTo_ball_diskMoebiusAdd ⟨by linarith, ha1⟩, ?_⟩
  rw [bohrMajorantSum_diskMoebiusAdd ⟨ha0.le, ha1⟩ ⟨hr_pos.le, hr.2⟩]
  have hid : a + (1 - a ^ 2) * r / (1 - a * r) - 1 =
      (1 - a) * ((1 + 2 * a) * r - 1) / (1 - a * r) := by field_simp [har_pos.ne']; ring
  linarith [div_pos (mul_pos (show 0 < 1 - a by linarith)
    (show 0 < (1 + 2 * a) * r - 1 by linarith)) har_pos]

/-- **Sharpness of the classical Bohr radius `1 / 3`**: for every `r ∈ (1 / 3, 1)`, there exists a
strict disk self-map `f ∈ IsDiskSchur` (`‖f z‖ < 1` on `Metric.ball 0 1`) with
`1 < bohrMajorantSum f r`. -/
theorem exists_isDiskSchur_one_lt_bohrMajorantSum {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ f : ℂ → ℂ, IsDiskSchur f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1) ∧
      1 < bohrMajorantSum f r := by
  obtain ⟨a, -, hschur, hmaps, hgt⟩ := exists_diskMoebiusAdd_one_lt_bohrMajorantSum hr
  exact ⟨diskMoebiusAdd a, hschur, fun z hz ↦ mem_ball_zero_iff.mp (hmaps hz), hgt⟩

end ClassicalBohrRadius

/-! ### Szegő–Rogosinski cosine kernel, classical Rogosinski radius `1 / 2`, and dominance -/

section ClassicalRogosinskiRadius

private lemma one_sub_mul_one_add_two_sum_pow (ζ : ℂ) (m : ℕ) :
    (1 - ζ) * (1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), ζ ^ k) = 1 + ζ - 2 * ζ ^ (m + 2) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    calc (1 - ζ) * (1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1 + 1), ζ ^ k)
        = (1 - ζ) * (1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), ζ ^ k) +
            2 * (1 - ζ) * ζ ^ (m + 2) := by rw [Finset.sum_Icc_succ_top (by omega)]; ring
      _ = 1 + ζ - 2 * ζ ^ (m + 3) := by rw [ih]; ring

/-- **Strict positivity of the Szegő–Rogosinski cosine kernel** on `r ∈ [0, 1 / 2)`:
`0 < 1 + 2 * ∑ k ∈ Finset.Icc 1 n, r ^ k * Real.cos (k * θ)`. -/
theorem rogosinskiCosineKernel_pos (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) (1 / 2)) (θ : ℝ) :
    0 < 1 + 2 * ∑ k ∈ Finset.Icc 1 n, r ^ k * Real.cos ((k : ℝ) * θ) := by
  rcases n with _ | m
  · simp
  · let ζ : ℂ := (r : ℂ) * exp ((θ : ℂ) * I)
    have hζ_norm : ‖ζ‖ = r := by
      simp [ζ, norm_real, Real.norm_of_nonneg hr.1, norm_exp_ofReal_mul_I]
    have hre_pow : ∀ k : ℕ, (ζ ^ k).re = r ^ k * Real.cos ((k : ℝ) * θ) := fun k ↦ by
      have hexp : exp ((θ : ℂ) * I) ^ k = exp ((((k : ℝ) * θ : ℝ) : ℂ) * I) := by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      dsimp [ζ]
      rw [mul_pow, ← ofReal_pow, hexp, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
        zero_mul, sub_zero]
    have hre_sum : (1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), ζ ^ k).re =
        1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), r ^ k * Real.cos ((k : ℝ) * θ) := by
      simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, re_sum, hre_pow]
    have hnorm_sq : (1 - starRingEnd ℂ ζ) * (1 - ζ) = ((‖1 - ζ‖ ^ 2 : ℝ) : ℂ) := by
      rw [show 1 - starRingEnd ℂ ζ = starRingEnd ℂ (1 - ζ) by simp, conj_mul', ← ofReal_pow]
    have hprod : ((‖1 - ζ‖ ^ 2 : ℝ) : ℂ) * (1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), ζ ^ k) =
        (1 - starRingEnd ℂ ζ) * (1 + ζ) - 2 * ((1 - starRingEnd ℂ ζ) * ζ ^ (m + 2)) := by
      rw [← hnorm_sq, mul_assoc, one_sub_mul_one_add_two_sum_pow]; ring
    have hre_lhs : (((‖1 - ζ‖ ^ 2 : ℝ) : ℂ) * (1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), ζ ^ k)).re =
        ‖1 - ζ‖ ^ 2 * (1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), r ^ k * Real.cos ((k : ℝ) * θ)) := by
      rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre_sum]
    have hre_first : ((1 - starRingEnd ℂ ζ) * (1 + ζ)).re = 1 - r ^ 2 := by
      have hconj_mul : starRingEnd ℂ ζ * ζ = ((r ^ 2 : ℝ) : ℂ) := by
        rw [conj_mul', hζ_norm, ← ofReal_pow]
      rw [show (1 - starRingEnd ℂ ζ) * (1 + ζ) =
          1 - starRingEnd ℂ ζ * ζ + (ζ - starRingEnd ℂ ζ) by ring, hconj_mul,
        add_re, sub_re, one_re, ofReal_re, sub_re, conj_re, sub_self, add_zero]
    have hre_second : ((1 - starRingEnd ℂ ζ) * ζ ^ (m + 2)).re ≤ (1 + r) * r ^ 2 := by
      have h1 := (re_le_norm ((1 - starRingEnd ℂ ζ) * ζ ^ (m + 2))).trans_eq
        (by rw [norm_mul, norm_pow, hζ_norm])
      have h2 : ‖1 - starRingEnd ℂ ζ‖ ≤ 1 + r :=
        (norm_sub_le 1 (starRingEnd ℂ ζ)).trans_eq (by simp [hζ_norm])
      exact h1.trans (mul_le_mul h2
        (pow_le_pow_of_le_one hr.1 (by linarith [hr.2]) (by omega))
        (pow_nonneg hr.1 _) (by linarith [hr.1]))
    have hre_rhs := congrArg re hprod
    rw [hre_lhs, sub_re, hre_first,
      show (2 * ((1 - starRingEnd ℂ ζ) * ζ ^ (m + 2))).re =
        2 * ((1 - starRingEnd ℂ ζ) * ζ ^ (m + 2)).re by simp] at hre_rhs
    have hnum_pos : 0 < (1 - r ^ 2) - 2 * ((1 + r) * r ^ 2) := by
      rw [show (1 - r ^ 2) - 2 * ((1 + r) * r ^ 2) = (1 + r) ^ 2 * (1 - 2 * r) by ring]
      exact mul_pos (sq_pos_of_pos (by linarith [hr.1])) (by linarith [hr.2])
    have hprod_pos : 0 < ‖1 - ζ‖ ^ 2 *
        (1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), r ^ k * Real.cos ((k : ℝ) * θ)) := by linarith
    exact pos_of_mul_pos_right hprod_pos (sq_nonneg _)

/-- **Nonnegativity of the Szegő–Rogosinski cosine kernel** on `r ∈ [0, 1 / 2]`:
`0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, r ^ k * Real.cos (k * θ)`. -/
theorem rogosinskiCosineKernel_nonneg (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2))
    (θ : ℝ) : 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, r ^ k * Real.cos ((k : ℝ) * θ) := by
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · have hcont : Continuous
        (fun s : ℝ ↦ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, s ^ k * Real.cos ((k : ℝ) * θ)) := by fun_prop
    have hlim : Tendsto
        (fun s : ℝ ↦ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, s ^ k * Real.cos ((k : ℝ) * θ))
        (𝓝[<] (1 / 2 : ℝ))
        (𝓝 (1 + 2 * ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k * Real.cos ((k : ℝ) * θ))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    exact (rogosinskiCosineKernel_pos n ⟨hs.1.le, hs.2⟩ θ).le
  · exact (rogosinskiCosineKernel_pos n ⟨hr.1, hlt⟩ θ).le

private lemma taylorCoeffZero_eq_cauchyPowerSeries_coeff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    taylorCoeffZero f k = (cauchyPowerSeries f 0 ρ).coeff k := by
  let ρ_nn : ℝ≥0 := ⟨ρ, hρ.1.le⟩
  have hρ_nn : 0 < ρ_nn := by exact_mod_cast hρ.1
  have hd : DiffContOnCl ℂ f (Metric.ball 0 ρ_nn) :=
    ⟨hf.mono (ball_subset_ball hρ.2.le),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ.2))⟩
  have heq :=
    (hasFPowerSeriesOnBall_taylorCoeffZero hf).hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hd.hasFPowerSeriesOnBall hρ_nn).hasFPowerSeriesAt
  have heval := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p k (fun _ ↦ 1)) heq
  change (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero f)) k (fun _ ↦ 1) =
    (cauchyPowerSeries f 0 ρ) k (fun _ ↦ 1) at heval
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    (cauchyPowerSeries f 0 ρ).apply_eq_pow_smul_coeff, one_pow, one_smul] at heval
  exact heval

private lemma intervalIntegral_sum_range_spec (N : ℕ) {g : ℕ → ℝ → ℂ} {a b : ℝ}
    (hg : ∀ k ∈ Finset.range N, IntervalIntegrable (g k) volume a b) :
    IntervalIntegrable (fun θ ↦ ∑ k ∈ Finset.range N, g k θ) volume a b ∧
      ∫ θ in a..b, ∑ k ∈ Finset.range N, g k θ = ∑ k ∈ Finset.range N, ∫ θ in a..b, g k θ := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨hiN, heqN⟩ := ih fun k hk ↦
      hg k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have hg_top := hg N (Finset.mem_range.mpr (Nat.lt_succ_self N))
    simp_rw [Finset.sum_range_succ]
    exact ⟨hiN.add hg_top, by rw [intervalIntegral.integral_add hiN hg_top, heqN]⟩

private lemma rogosinski_integral_representation {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {N : ℕ} (hN : 1 ≤ N) {ρ s α : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    taylorPartialSum f N ((ρ : ℂ) * (s : ℂ) * exp ((α : ℂ) * I)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1 + 2 * ∑ k ∈ Finset.Icc 1 (N - 1), s ^ k * Real.cos ((k : ℝ) * (α - θ)) : ℝ) : ℂ) *
          f (circleMap 0 ρ θ) := by
  let z : ℂ := (ρ : ℂ) * (s : ℂ) * exp ((α : ℂ) * I)
  have hρ_ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
  have hd : DiffContOnCl ℂ f (Metric.ball 0 ρ) :=
    ⟨hf.mono (ball_subset_ball hρ.2.le),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ.2))⟩
  have hf_cont : Continuous (fun θ : ℝ ↦ f (circleMap 0 ρ θ)) :=
    (hf.continuousOn.mono (sphere_subset_ball hρ.2)).comp_continuous (continuous_circleMap 0 ρ)
      fun θ ↦ circleMap_mem_sphere 0 hρ.1.le θ
  have hterm : ∀ k : ℕ, taylorCoeffZero f k * z ^ k =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (if k = 0 then (1 : ℂ)
          else ((2 * s ^ k * Real.cos ((k : ℝ) * (α - θ)) : ℝ) : ℂ)) * f (circleMap 0 ρ θ) := by
    intro k
    have hcauchy := TauCeti.coeff_cauchyPowerSeries f 0 hρ.1.ne' k
    rw [← taylorCoeffZero_eq_cauchyPowerSeries_coeff hf hρ k] at hcauchy
    simp_rw [smul_eq_mul] at hcauchy
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · simp [hcauchy]
    · have hzero := hd.intervalIntegral_circleMap_zpow_smul_eq_zero hρ.1
        (show (0 : ℤ) < (k : ℤ) by exact_mod_cast hk_pos)
      simp_rw [smul_eq_mul] at hzero
      let u : ℂ := (s : ℂ) * (ρ : ℂ)⁻¹ * exp (-((α : ℂ) * I))
      have hzero_mul : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (u ^ k * circleMap 0 ρ θ ^ (k : ℤ)) * f (circleMap 0 ρ θ) = 0 := by
        rw [show (fun θ : ℝ ↦ (u ^ k * circleMap 0 ρ θ ^ (k : ℤ)) * f (circleMap 0 ρ θ)) =
            fun θ : ℝ ↦ u ^ k * (circleMap 0 ρ θ ^ (k : ℤ) * f (circleMap 0 ρ θ)) by ext; ring,
          intervalIntegral.integral_const_mul, hzero, mul_zero, mul_zero]
      have hpos_mul : taylorCoeffZero f k * z ^ k =
          (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (z ^ k * circleMap 0 ρ θ ^ (-(k : ℤ))) * f (circleMap 0 ρ θ) := by
        rw [hcauchy, mul_right_comm, mul_assoc, ← intervalIntegral.integral_const_mul (z ^ k)
          (fun θ : ℝ ↦ circleMap 0 ρ θ ^ (-(k : ℤ)) * f (circleMap 0 ρ θ))]
        congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      have hi1 : IntervalIntegrable
          (fun θ : ℝ ↦ (z ^ k * circleMap 0 ρ θ ^ (-(k : ℤ))) * f (circleMap 0 ρ θ))
          volume 0 (2 * Real.pi) :=
        ((continuous_const.mul ((continuous_circleMap 0 ρ).zpow₀ (-(k : ℤ))
          fun _ ↦ Or.inl (circleMap_ne_center hρ.1.ne'))).mul hf_cont).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun θ : ℝ ↦ (u ^ k * circleMap 0 ρ θ ^ (k : ℤ)) * f (circleMap 0 ρ θ))
          volume 0 (2 * Real.pi) :=
        ((continuous_const.mul ((continuous_circleMap 0 ρ).zpow₀ (k : ℤ)
          fun _ ↦ Or.inl (circleMap_ne_center hρ.1.ne'))).mul hf_cont).intervalIntegrable _ _
      have hsum0 := (add_zero (taylorCoeffZero f k * z ^ k)).symm.trans
        (congrArg₂ (· + ·) hpos_mul hzero_mul.symm)
      rw [← mul_add, ← intervalIntegral.integral_add hi1 hi2] at hsum0
      refine hsum0.trans (congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ ?_))
      rw [ite_eq_right (fun h ↦ absurd h hk_pos.ne'), ← add_mul]; congr 1
      have h1 : z * (circleMap 0 ρ θ)⁻¹ = (s : ℂ) * exp (((α - θ : ℝ) : ℂ) * I) := by
        dsimp [z]; rw [circleMap, zero_add, mul_inv]
        have hexp : exp ((α : ℂ) * I) * (exp ((θ : ℂ) * I))⁻¹ = exp (((α - θ : ℝ) : ℂ) * I) := by
          rw [← exp_neg, ← exp_add]; congr 1; push_cast; ring
        rw [show (ρ : ℂ) * (s : ℂ) * exp ((α : ℂ) * I) * ((ρ : ℂ)⁻¹ * (exp ((θ : ℂ) * I))⁻¹) =
          ((ρ : ℂ) * (ρ : ℂ)⁻¹) * (s : ℂ) * (exp ((α : ℂ) * I) * (exp ((θ : ℂ) * I))⁻¹) by ring,
          mul_inv_cancel₀ hρ_ne, one_mul, hexp]
      have h2 : u * circleMap 0 ρ θ = (s : ℂ) * exp (-(((α - θ : ℝ) : ℂ) * I)) := by
        dsimp [u]; rw [circleMap, zero_add]
        have hexp : exp (-((α : ℂ) * I)) * exp ((θ : ℂ) * I) = exp (-(((α - θ : ℝ) : ℂ) * I)) := by
          rw [← exp_add]; congr 1; push_cast; ring
        rw [show (s : ℂ) * (ρ : ℂ)⁻¹ * exp (-((α : ℂ) * I)) * ((ρ : ℂ) * exp ((θ : ℂ) * I)) =
          ((ρ : ℂ)⁻¹ * (ρ : ℂ)) * (s : ℂ) * (exp (-((α : ℂ) * I)) * exp ((θ : ℂ) * I)) by ring,
          inv_mul_cancel₀ hρ_ne, one_mul, hexp]
      have h1k : z ^ k * circleMap 0 ρ θ ^ (-(k : ℤ)) =
          (s : ℂ) ^ k * exp ((((k : ℝ) * (α - θ) : ℝ) : ℂ) * I) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, h1, mul_pow, ← exp_nat_mul]
        congr 2; push_cast; ring
      have h2k : u ^ k * circleMap 0 ρ θ ^ (k : ℤ) =
          (s : ℂ) ^ k * exp (-(((k : ℝ) * (α - θ) : ℝ) : ℂ) * I) := by
        rw [zpow_natCast, ← mul_pow, h2, mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
      rw [h1k, h2k, ← mul_add, ← Complex.two_cos (((k : ℝ) * (α - θ) : ℝ) : ℂ),
        ← Complex.ofReal_cos]; push_cast; ring
  rw [taylorPartialSum_apply]
  have hsum_int : ∀ k ∈ Finset.range N, IntervalIntegrable
      (fun θ : ℝ ↦ (if k = 0 then (1 : ℂ)
        else ((2 * s ^ k * Real.cos ((k : ℝ) * (α - θ)) : ℝ) : ℂ)) * f (circleMap 0 ρ θ))
      volume 0 (2 * Real.pi) := by
    intro k _; refine (Continuous.mul ?_ hf_cont).intervalIntegrable _ _; split_ifs <;> fun_prop
  calc ∑ k ∈ Finset.range N, taylorCoeffZero f k * z ^ k
      = (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ Finset.range N,
          (if k = 0 then (1 : ℂ)
            else ((2 * s ^ k * Real.cos ((k : ℝ) * (α - θ)) : ℝ) : ℂ)) * f (circleMap 0 ρ θ) := by
        rw [(intervalIntegral_sum_range_spec N hsum_int).2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = _ := by
        congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [← Finset.sum_mul]; congr 1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN; rw [Nat.add_sub_cancel_left]
        have hsplit : Finset.range (1 + m) = insert 0 (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]; simp only [↓reduceIte]; push_cast
        rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_right (fun h ↦ absurd h (by have := Finset.mem_Icc.mp hk; omega))]; ring

private lemma rogosinski_kernel_average_eq_one (n : ℕ) (s α : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 + 2 * ∑ k ∈ Finset.Icc 1 n, s ^ k * Real.cos ((k : ℝ) * (α - θ))) = 1 := by
  have hrep := rogosinski_integral_representation (differentiableOn_const (1 : ℂ))
    (Nat.le_add_left 1 n) (ρ := 1 / 2) (s := s) (α := α) (by constructor <;> norm_num)
  have hconst_tc : ∀ k : ℕ, k ≠ 0 → taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) k = 0 := fun k hk ↦ by
    have hsum1 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else 0) * z ^ m) 1 := fun z _ ↦ by
      have hs := hasSum_single (f := fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else 0) * z ^ m) 0
        fun m hm ↦ by simp [hm]
      simp only [↓reduceIte, pow_zero, mul_one] at hs; exact hs
    exact (taylorCoeffZero_eq_of_hasSum_on_ball hsum1 k).trans (ite_eq_right fun h ↦ absurd h hk)
  have hlhs : taylorPartialSum (fun _ : ℂ ↦ (1 : ℂ)) (n + 1)
      (((1 / 2 : ℝ) : ℂ) * (s : ℂ) * exp ((α : ℂ) * I)) = 1 := by
    rw [taylorPartialSum_apply, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; rw [hconst_tc k hk0, zero_mul]
    · simp
  rw [hlhs, Nat.add_sub_cancel] at hrep; simp only [mul_one] at hrep
  rw [intervalIntegral.integral_ofReal] at hrep
  have hcast : (2 * Real.pi : ℂ)⁻¹ * (((∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 + 2 * ∑ k ∈ Finset.Icc 1 n, s ^ k * Real.cos ((k : ℝ) * (α - θ)))) : ℝ) : ℂ) =
      (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 + 2 * ∑ k ∈ Finset.Icc 1 n, s ^ k * Real.cos ((k : ℝ) * (α - θ))) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast] at hrep; exact_mod_cast hrep.symm

/-- **Classical Rogosinski strict inequality**: if `f` is holomorphic on `Metric.ball (0 : ℂ) 1`
with `‖f w‖ < 1` for all `w ∈ Metric.ball (0 : ℂ) 1`, then for every `1 ≤ N` and every
`z ∈ Metric.ball (0 : ℂ) (1 / 2)`, `‖taylorPartialSum f N z‖ < 1`. -/
theorem norm_taylorPartialSum_lt_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) : ‖taylorPartialSum f N z‖ < 1 := by
  have hz_lt : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
  let ρ : ℝ := 1 / 2 + ‖z‖
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [ρ]; linarith [norm_nonneg z], by dsimp [ρ]; linarith⟩
  let s : ℝ := ‖z‖ / ρ
  have hs_nn : 0 ≤ s := div_nonneg (norm_nonneg z) hρ.1.le
  have hs_le : s ≤ 1 / 2 := by rw [div_le_iff₀ hρ.1]; dsimp [ρ]; linarith
  let α : ℝ := arg z
  have hz_eq : z = (ρ : ℂ) * (s : ℂ) * exp ((α : ℂ) * I) := by
    have hρs : (ρ : ℂ) * (s : ℂ) = (‖z‖ : ℂ) := by
      dsimp [s]; push_cast; exact mul_div_cancel₀ _ (by exact_mod_cast hρ.1.ne')
    rw [hρs]; exact (norm_mul_exp_arg_mul_I z).symm
  let K : ℝ → ℝ := fun θ ↦
    1 + 2 * ∑ k ∈ Finset.Icc 1 (N - 1), s ^ k * Real.cos ((k : ℝ) * (α - θ))
  have hK_nn : ∀ θ : ℝ, 0 ≤ K θ := fun _ ↦ rogosinskiCosineKernel_nonneg (N - 1) ⟨hs_nn, hs_le⟩ _
  have hrep := rogosinski_integral_representation hf hN (s := s) (α := α) hρ
  rw [← hz_eq] at hrep
  have hf_cont : Continuous (fun θ : ℝ ↦ ‖f (circleMap 0 ρ θ)‖) :=
    ((hf.continuousOn.mono (sphere_subset_ball hρ.2)).comp_continuous (continuous_circleMap 0 ρ)
      fun θ ↦ circleMap_mem_sphere 0 hρ.1.le θ).norm
  obtain ⟨θ₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hf_cont.continuousOn
  let M : ℝ := ‖f (circleMap 0 ρ θ₀)‖
  have hM_lt : M < 1 := hlt _ (sphere_subset_ball hρ.2 (circleMap_mem_sphere 0 hρ.1.le θ₀))
  have hK_cont : Continuous K := by dsimp [K]; fun_prop
  calc ‖taylorPartialSum f N z‖
      = (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((K θ : ℝ) : ℂ) * f (circleMap 0 ρ θ)‖ := by
        rw [hrep, norm_mul, norm_inv,
          show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖((K θ : ℝ) : ℂ) * f (circleMap 0 ρ θ)‖ :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
          (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), K θ * ‖f (circleMap 0 ρ θ)‖ := by
        congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [norm_mul, norm_real, Real.norm_of_nonneg (hK_nn θ)]
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), K θ * M :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on Real.two_pi_pos.le
            ((hK_cont.mul hf_cont).intervalIntegrable _ _)
            ((hK_cont.mul continuous_const).intervalIntegrable _ _)
            fun θ hθ ↦ mul_le_mul_of_nonneg_left (hmax hθ) (hK_nn θ))
          (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = M * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), K θ) := by
        rw [intervalIntegral.integral_mul_const]; ring
    _ = M := by rw [rogosinski_kernel_average_eq_one (N - 1) s α, mul_one]
    _ < 1 := hM_lt

/-- **Closed-disk Rogosinski inequality for the disk Schur class**: for every `f ∈ IsDiskSchur`,
every `N : ℕ`, and every `z ∈ Metric.closedBall (0 : ℂ) (1 / 2)`,
`‖taylorPartialSum f N z‖ ≤ 1`. -/
theorem IsDiskSchur.norm_taylorPartialSum_le_one {f : ℂ → ℂ} (hf : IsDiskSchur f) (N : ℕ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 2)) : ‖taylorPartialSum f N z‖ ≤ 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
  · simp
  · have hz_le : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hz
    have hcont : Continuous (fun c : ℝ ↦ ‖(c : ℂ) * taylorPartialSum f N ((c : ℂ) * z)‖) := by
      rw [taylorPartialSum_def]; fun_prop
    have hlim : Tendsto (fun c : ℝ ↦ ‖(c : ℂ) * taylorPartialSum f N ((c : ℂ) * z)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖taylorPartialSum f N z‖) := by
      simpa using hcont.continuousAt (x := 1).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
    let g : ℂ → ℂ := fun w ↦ (c : ℂ) * f w
    have hg_lt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g w‖ < 1 := fun w hw ↦ by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hc.1.le]
      exact (mul_le_of_le_one_right hc.1.le (hf.norm_le_one hw)).trans_lt hc.2
    have hcz : (c : ℂ) * z ∈ Metric.ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hc.1.le]
      nlinarith [hc.1, hc.2, norm_nonneg z, hz_le]
    have htc : ∀ n : ℕ, taylorCoeffZero g n = (c : ℂ) * taylorCoeffZero f n := fun n ↦
      taylorCoeffZero_eq_of_hasSum_on_ball (a := fun k ↦ (c : ℂ) * taylorCoeffZero f k)
        (fun w hw ↦ ((hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hw).mul_left
          (c : ℂ)).congr_fun fun _ ↦ by ring) n
    have hps : taylorPartialSum g N ((c : ℂ) * z) =
        (c : ℂ) * taylorPartialSum f N ((c : ℂ) * z) := by
      simp only [taylorPartialSum_apply, Finset.mul_sum, htc, mul_assoc]
    rw [← hps]
    exact (norm_taylorPartialSum_lt_one (hf.differentiableOn.const_mul (c : ℂ)) hg_lt hN_pos hcz).le

/-- Explicit Möbius sharpness of the Rogosinski radius `1 / 2`: for every `r ∈ (1 / 2, 1)`, there
exists `a ∈ (0, 1)` such that `diskMoebiusAdd a` maps `Metric.ball 0 1` into itself while
`1 < ‖taylorPartialSum (diskMoebiusAdd a) 2 (r : ℂ)‖`. -/
theorem exists_diskMoebiusAdd_one_lt_norm_taylorPartialSum {r : ℝ}
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, Set.MapsTo (diskMoebiusAdd a) (Metric.ball 0 1) (Metric.ball 0 1) ∧
      1 < ‖taylorPartialSum (diskMoebiusAdd a) 2 (r : ℂ)‖ := by
  have hr_pos : 0 < r := by linarith [hr.1]
  have h2 : 1 / r < 2 := (div_lt_iff₀ hr_pos).mpr (by linarith [hr.1])
  have h1 : 1 < 1 / r := (one_lt_div hr_pos).mpr hr.2
  let a : ℝ := (1 / r - 1 + 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hga : 1 / r < 1 + a := by dsimp [a]; linarith
  have hprod : 1 < (1 + a) * r := (div_lt_iff₀ hr_pos).mp hga
  refine ⟨a, ⟨ha0, ha1⟩, mapsTo_ball_diskMoebiusAdd ⟨by linarith, ha1⟩, ?_⟩
  have hps : taylorPartialSum (diskMoebiusAdd a) 2 (r : ℂ) =
      ((a + (1 - a ^ 2) * r : ℝ) : ℂ) := by
    rw [taylorPartialSum_apply, Finset.sum_range_succ, Finset.sum_range_one,
      taylorCoeffZero_diskMoebiusAdd_zero,
      taylorCoeffZero_diskMoebiusAdd_succ ⟨by linarith, ha1⟩ le_rfl]
    simp
  have hval_gt : 1 < a + (1 - a ^ 2) * r := by
    nlinarith [mul_pos (show 0 < 1 - a by linarith) (show 0 < (1 + a) * r - 1 by linarith)]
  rw [hps, norm_real, Real.norm_of_nonneg (by linarith)]; exact hval_gt

/-- **Sharpness of the classical Rogosinski radius `1 / 2`**: for every `r ∈ (1 / 2, 1)`, there
exist a holomorphic function `f` mapping `Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) 1` and a
point `z : ℂ` with `‖z‖ = r` such that `1 < ‖taylorPartialSum f 2 z‖`. -/
theorem exists_norm_lt_one_and_one_lt_norm_taylorPartialSum {r : ℝ}
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧ ‖z‖ = r ∧ 1 < ‖taylorPartialSum f 2 z‖ := by
  obtain ⟨a, ha, hmaps, hgt⟩ := exists_diskMoebiusAdd_one_lt_norm_taylorPartialSum hr
  have hschur := isDiskSchur_diskMoebiusAdd (a := a) ⟨by linarith [ha.1], ha.2.le⟩
  refine ⟨diskMoebiusAdd a, (r : ℂ), hschur.differentiableOn,
    fun w hw ↦ mem_ball_zero_iff.mp (hmaps hw), ?_, hgt⟩
  rw [norm_real, Real.norm_of_nonneg (by linarith [hr.1])]

/-- **Domination of Taylor partial sums by the Bohr–Rogosinski sum**: for every `f` holomorphic on
`Metric.ball (0 : ℂ) 1`, every `N : ℕ`, and every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖taylorPartialSum f N z‖ ≤ bohrRogosinskiSum f N z`. -/
theorem norm_taylorPartialSum_le_bohrRogosinskiSum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (N : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖taylorPartialSum f N z‖ ≤ bohrRogosinskiSum f N z := by
  have htail : HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + N) * z ^ (n + N))
      (f z - taylorPartialSum f N z) := by
    rw [taylorPartialSum_apply]
    exact (hasSum_nat_add_iff' N).mpr (hasSum_taylorCoeffZero_mul_pow hf hz)
  have hsum_norm : Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + N) * z ^ (n + N)‖) := by
    simpa [norm_mul, norm_pow] using summable_norm_taylorCoeffZero_add_mul_norm_pow hf N hz
  have hps_eq : taylorPartialSum f N z =
      f z - ∑' n : ℕ, taylorCoeffZero f (n + N) * z ^ (n + N) := by rw [htail.tsum_eq]; ring
  have htsum_le : ‖∑' n : ℕ, taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤
      ∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * ‖z‖ ^ (n + N) :=
    (norm_tsum_le_tsum_norm hsum_norm).trans_eq (by simp [norm_pow])
  rw [hps_eq, bohrRogosinskiSum_apply]
  linarith [norm_sub_le (f z) (∑' n : ℕ, taylorCoeffZero f (n + N) * z ^ (n + N)), htsum_le]

end ClassicalRogosinskiRadius

/-! ### Planar Dirichlet area Parseval series and univalent area identity -/

section DiskDirichletAreaParseval

private lemma pow_div_rescale_linear {s r : ℝ} (hs : s ≠ 0) (n : ℕ) (x : ℝ) :
    ((n + 1 : ℕ) : ℝ) * x * r ^ n =
      s⁻¹ * (x * s ^ (n + 1)) * (((n : ℝ) ^ 1 + 1) * (r / s) ^ n) := by
  rw [div_pow, pow_one, Nat.cast_add, Nat.cast_one, pow_succ]; field_simp [hs, pow_ne_zero n hs]

private lemma summable_succ_mul_norm_taylorCoeffZero_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ * r ^ n) := by
  let σ : ℝ := (r + 1) / 2
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith [hr.1]
  have hrσ : r < σ := by dsimp [σ]; linarith [hr.2]
  have hsum_σ := (summable_nat_add_iff 1).mpr
    (summable_norm_taylorCoeffZero_mul_pow hf ⟨hσ_pos.le, by dsimp [σ]; linarith [hr.2]⟩)
  let C : ℝ := ∑' m : ℕ, ‖taylorCoeffZero f (m + 1)‖ * σ ^ (m + 1)
  let q : ℝ := r / σ
  have hq_nn : 0 ≤ q := div_nonneg hr.1 hσ_pos.le
  have hq_lt : q < 1 := (div_lt_one hσ_pos).mpr hrσ
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq_nn]
  have hmaj : Summable (fun n : ℕ ↦ (σ⁻¹ * C) * (((n : ℝ) ^ 1 + 1) * q ^ n)) := by
    refine Summable.mul_left (σ⁻¹ * C) ?_
    simpa [add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm).add
      (summable_geometric_of_lt_one hq_nn hq_lt)
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (pow_nonneg hr.1 n))
    (fun n ↦ ?_) hmaj
  have hn : ‖taylorCoeffZero f (n + 1)‖ * σ ^ (n + 1) ≤ C :=
    hsum_σ.le_tsum n fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hσ_pos.le _)
  rw [pow_div_rescale_linear hσ_pos.ne' n]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hσ_pos.le))
    (mul_nonneg (by positivity) (pow_nonneg hq_nn n))

/-- Summability of `∑ (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))` on `r ∈ [0, 1)`
for `f` holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem summable_succ_mul_norm_taylorCoeffZero_sq_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) := by
  have hlin := summable_succ_mul_norm_taylorCoeffZero_mul_pow hf hr
  have hmaj := summable_norm_taylorCoeffZero_mul_pow hf hr
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (pow_nonneg hr.1 _))
    (fun n ↦ ?_) (hlin.mul_left (r * bohrMajorantSum f r))
  have hle : ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1) ≤ bohrMajorantSum f r := by
    rw [bohrMajorantSum_def]
    exact hmaj.le_tsum (n + 1) fun m _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 m)
  have hsplit : ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) =
      (r * (‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1))) *
        (((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ * r ^ n) := by
    rw [show 2 * (n + 1) = n + (n + 1) + 1 by omega, pow_add, pow_add]; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hr.1)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (pow_nonneg hr.1 n))

/-- Summability of `∑ n * ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)` on `r ∈ [0, 1)` for `f`
holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem summable_mul_norm_taylorCoeffZero_sq_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) * ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)) :=
  (summable_nat_add_iff 1).mp (summable_succ_mul_norm_taylorCoeffZero_sq_pow hf hr)

private lemma hasSum_deriv_taylorCoeffZero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1)) * z ^ n) (deriv f z) := by
  have hnorm_lt : ‖z‖ₑ < 1 := by
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (mem_ball_zero_iff.mp hz)
  have htsum :=
    (hasFPowerSeriesOnBall_taylorCoeffZero hf).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      hnorm_lt 1
  rw [iteratedDeriv_one] at htsum; simp only [Nat.descFactorial_one] at htsum
  have hsum_full : Summable (fun k : ℕ ↦ (k : ℂ) * taylorCoeffZero f k * z ^ (k - 1)) := by
    refine (summable_nat_add_iff 1).mp (Summable.of_norm ?_)
    refine (summable_succ_mul_norm_taylorCoeffZero_mul_pow hf
      ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩).congr fun n ↦ ?_
    rw [Nat.add_sub_cancel, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum_full.hasSum
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.add_sub_cancel] at hshift
  rwa [← htsum] at hshift

private lemma bochner_integral_sum_range_spec (μ : Measure ℂ) (N : ℕ) {g : ℕ → ℂ → ℂ}
    (hg : ∀ k ∈ Finset.range N, Integrable (g k) μ) :
    Integrable (fun z ↦ ∑ k ∈ Finset.range N, g k z) μ ∧
      ∫ z, ∑ k ∈ Finset.range N, g k z ∂μ = ∑ k ∈ Finset.range N, ∫ z, g k z ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨hiN, heqN⟩ := ih fun k hk ↦
      hg k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have hg_top := hg N (Finset.mem_range.mpr (Nat.lt_succ_self N))
    simp_rw [Finset.sum_range_succ]
    exact ⟨hiN.add hg_top, by rw [integral_add hiN hg_top, heqN]⟩

/-- **Parseval series representation of the disk Dirichlet area** (shifted `n + 1` form):
for every `f` holomorphic on `Metric.ball (0 : ℂ) 1` and every `r ∈ [0, 1)`,
`diskDirichletArea f r / Real.pi` equals
`∑' n : ℕ, (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))`. -/
theorem diskDirichletArea_div_pi_eq_tsum_succ {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    diskDirichletArea f r / Real.pi =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) := by
  let c : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1)
  let P : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, c n * z ^ n
  let μ : Measure ℂ := diskAreaMeasure.restrict (Metric.ball (0 : ℂ) r)
  have hsum_r : Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n) :=
    (summable_succ_mul_norm_taylorCoeffZero_mul_pow hf hr).congr fun n ↦ by
      dsimp [c]; rw [norm_mul, Complex.norm_natCast]
  let B : ℝ := ∑' n : ℕ, ‖c n‖ * r ^ n
  have hPN_le : ∀ (N : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) r → ‖P N z‖ ≤ B := fun N z hz ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le n) (norm_nonneg _)).trans
      (hsum_r.sum_le_tsum (Finset.range N) fun n _ ↦
        mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 n)))
  have hmeas : ∀ N : ℕ, AEStronglyMeasurable (fun z : ℂ ↦ star (P N z) * P N z) μ := fun N ↦ by
    have hcont : Continuous (fun z : ℂ ↦ star (P N z) * P N z) := by dsimp [P]; fun_prop
    exact hcont.aestronglyMeasurable
  have hbound : ∀ N : ℕ, ∀ᵐ z ∂μ, ‖star (P N z) * P N z‖ ≤ B ^ 2 := fun N ↦ by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    rw [norm_mul, norm_star, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hPN_le N hz) 2
  have hlim_ae : ∀ᵐ z ∂μ, Tendsto (fun N : ℕ ↦ star (P N z) * P N z) atTop
      (𝓝 (star (deriv f z) * deriv f z)) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have hpt := (hasSum_deriv_taylorCoeffZero hf (ball_subset_ball hr.2.le hz)).tendsto_sum_nat
    exact (continuous_star.tendsto _ |>.comp hpt).mul hpt
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ 2) hmeas
    (integrable_const (B ^ 2)) hbound hlim_ae
  have hterm_int : ∀ m n : ℕ, Integrable
      (fun z : ℂ ↦ (star (c m) * c n) * (star (z ^ m) * z ^ n)) μ := fun m n ↦ by
    have hcont : Continuous (fun z : ℂ ↦ (star (c m) * c n) * (star (z ^ m) * z ^ n)) := by
      fun_prop
    exact (integrable_diskAreaMeasure_iff.mpr
      ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall)).integrableOn
  have hPN_int : ∀ N : ℕ, ∫ z, star (P N z) * P N z ∂μ =
      ((∑ m ∈ Finset.range N,
        ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (m + 1)‖ ^ 2 * r ^ (2 * m + 2) : ℝ) : ℂ) := by
    intro N
    have hexp : (fun z : ℂ ↦ star (P N z) * P N z) = fun z : ℂ ↦ ∑ m ∈ Finset.range N,
        ∑ n ∈ Finset.range N, (star (c m) * c n) * (star (z ^ m) * z ^ n) := by
      ext z; change star (∑ m ∈ Finset.range N, c m * z ^ m) *
          (∑ n ∈ Finset.range N, c n * z ^ n) = _
      rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [star_mul']; ring
    rw [hexp, (bochner_integral_sum_range_spec μ N fun m _ ↦
      (bochner_integral_sum_range_spec μ N fun n _ ↦ hterm_int m n).1).2, ofReal_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [(bochner_integral_sum_range_spec μ N fun n _ ↦ hterm_int m n).2]
    have hinner : ∀ n ∈ Finset.range N,
        ∫ z, (star (c m) * c n) * (star (z ^ m) * z ^ n) ∂μ =
          if m = n then (star (c m) * c n) * ((r ^ (2 * n + 2) / (n + 1 : ℝ) : ℝ) : ℂ) else 0 := by
      intro n _; change ∫ z in Metric.ball (0 : ℂ) r, (star (c m) * c n) * (star (z ^ m) * z ^ n)
        ∂diskAreaMeasure = _
      rw [integral_const_mul, setIntegral_star_pow_mul_pow_diskAreaMeasure hr.1 hr.2.le m n]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hcm_sq : star (c m) * c m =
        ((((m + 1 : ℕ) : ℝ) ^ 2 * ‖taylorCoeffZero f (m + 1)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, conj_mul', ← ofReal_pow]; congr 1
      dsimp [c]; rw [norm_mul, Complex.norm_natCast, mul_pow]
    have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [hcm_sq, ← ofReal_mul]; congr 1; push_cast; field_simp [hm1_ne]
  have hrhs_lim : Tendsto (fun N : ℕ ↦ ∫ z, star (P N z) * P N z ∂μ) atTop
      (𝓝 ((∑' m : ℕ,
        ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (m + 1)‖ ^ 2 * r ^ (2 * (m + 1)) : ℝ) : ℂ)) := by
    have hreal_lim := (summable_succ_mul_norm_taylorCoeffZero_sq_pow hf hr).hasSum.tendsto_sum_nat
    refine (continuous_ofReal.tendsto _ |>.comp hreal_lim).congr fun N ↦ ?_
    simpa [mul_add, mul_one] using (hPN_int N).symm
  have hlhs_eq : ∫ z, star (deriv f z) * deriv f z ∂μ =
      ((diskDirichletArea f r / Real.pi : ℝ) : ℂ) := by
    have hpt : (fun z : ℂ ↦ star (deriv f z) * deriv f z) =
        fun z : ℂ ↦ ofRealCLM (‖deriv f z‖ ^ 2) := by ext z; simp [conj_mul', ← ofReal_pow]
    change ∫ z in Metric.ball (0 : ℂ) r, (fun z ↦ star (deriv f z) * deriv f z) z
      ∂diskAreaMeasure = _
    rw [hpt, setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet,
      inter_eq_left.mpr (ball_subset_ball hr.2.le),
      ofRealCLM.integral_comp_comm (integrableOn_norm_deriv_sq_ball hf hr.2)]
    simp [real_smul, diskDirichletArea_def, div_eq_inv_mul]
  have heq_c := tendsto_nhds_unique hint_lim hrhs_lim
  rw [hlhs_eq] at heq_c; exact_mod_cast heq_c

/-- **Parseval series representation of the disk Dirichlet area**: for every `f` holomorphic on
`Metric.ball (0 : ℂ) 1` and every `r ∈ [0, 1)`,
`diskDirichletArea f r / Real.pi = ∑' n : ℕ, n * ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)`. -/
theorem diskDirichletArea_div_pi_eq_tsum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    diskDirichletArea f r / Real.pi =
      ∑' n : ℕ, (n : ℝ) * ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) := by
  rw [(summable_mul_norm_taylorCoeffZero_sq_pow hf hr).tsum_eq_zero_add,
    Nat.cast_zero, zero_mul, zero_mul, zero_add]
  exact diskDirichletArea_div_pi_eq_tsum_succ hf hr

/-- For any `f` holomorphic on `Metric.ball (0 : ℂ) 1` and any `r < 1`, the image
`f '' Metric.ball (0 : ℂ) r` has finite planar Lebesgue measure. -/
theorem volume_image_ball_lt_top {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r < 1) :
    volume (f '' Metric.ball (0 : ℂ) r) < ⊤ := by
  have hcomp : IsCompact (f '' Metric.closedBall (0 : ℂ) r) :=
    (isCompact_closedBall 0 r).image_of_continuousOn
      (hf.continuousOn.mono (closedBall_subset_ball hr))
  exact (measure_mono (image_mono ball_subset_closedBall)).trans_lt hcomp.isBounded.measure_lt_top

/-- **Univalent area identity for the disk Dirichlet integral** across `r ∈ [0, 1]`: if `f` is
holomorphic on `Metric.ball (0 : ℂ) 1` and injective on `Metric.ball (0 : ℂ) r`, then
`diskDirichletArea f r = (volume (f '' Metric.ball (0 : ℂ) r)).toReal`. -/
theorem diskDirichletArea_eq_volume_image_of_mem_Icc {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hinj : Set.InjOn f (Metric.ball 0 r)) :
    diskDirichletArea f r = (volume (f '' Metric.ball (0 : ℂ) r)).toReal := by
  rw [diskDirichletArea_def]
  exact TauCeti.integral_norm_deriv_sq_eq_toReal_volume_image
    (fun z hz ↦ hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr.2 hz)))
    isOpen_ball.measurableSet.nullMeasurableSet hinj

/-- **Univalent area identity for the disk Dirichlet integral** on `r ∈ (0, 1)`: if `f` is
holomorphic on `Metric.ball (0 : ℂ) 1` and injective on `Metric.ball (0 : ℂ) r`, then
`diskDirichletArea f r = (volume (f '' Metric.ball (0 : ℂ) r)).toReal`. -/
theorem diskDirichletArea_eq_volume_image {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Set.InjOn f (Metric.ball 0 r)) :
    diskDirichletArea f r = (volume (f '' Metric.ball (0 : ℂ) r)).toReal :=
  diskDirichletArea_eq_volume_image_of_mem_Icc hf (Ioo_subset_Icc_self hr) hinj

/-- Extended-nonnegative univalent area identity on concentric subdisks `r ∈ [0, 1)`:
`ENNReal.ofReal (diskDirichletArea f r) = volume (f '' Metric.ball (0 : ℂ) r)`. -/
theorem ofReal_diskDirichletArea_eq_volume_image {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hinj : Set.InjOn f (Metric.ball 0 r)) :
    ENNReal.ofReal (diskDirichletArea f r) = volume (f '' Metric.ball (0 : ℂ) r) := by
  rw [diskDirichletArea_eq_volume_image_of_mem_Icc hf (Ico_subset_Icc_self hr) hinj,
    ENNReal.ofReal_toReal (volume_image_ball_lt_top hf hr.2).ne]

end DiskDirichletAreaParseval

end Complex
