module

public import PaperLib.Probability.RandomMatrixUniversality.WeakLocalLaw

/-!
# Single Bootstrap Step Helpers on the Spectral Lattice

Provides the building blocks for the Benaych-Georges--Knowles / Erdős--Yau--Yin iterative bootstrap
on the finite spectral lattice `gridPt`:

- The iterative bootstrap error scale `bootScale` (with `bootScale N δ₁ 0 = weakScale N δ₁`),
  along with positivity, monotonicity in `Im z`, and uniform polynomial decay on `gridPt`.
- Pointwise probabilistic tail bounds at a lattice point for the row/column linear form
  (`strong_step_lin_prob`), individual Schur fluctuations (`strong_step_fluct_prob`), and
  fluctuation averaging (`strong_step_avg_prob`, via `measureReal_gt_avg_rowColFluct_invDiag_le`).
- Deterministic entrywise upgrades to `diagOffGoodEvent` (`diag_and_offdiag_of_in_lin`) and
  vertical-line bootstrap propagation (`strong_step_on_line`, via
  `vertical_grid_continuity_dichotomy`) along fixed `Re z = gridE N E₀ a`.
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

section BootstrapStep

/-- Iterative bootstrap error scale at stage `k`:
`bootScale N δ₁ k z = N^(5 δ₁) * (localScale N z + (N * z.im)^(-(1 - (3/4) * (1/2)^k)))`. -/
def bootScale (N : ℕ) (δ₁ : ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  (N : ℝ) ^ (5 * δ₁) *
    (localScale N z + ((N : ℝ) * z.im)⁻¹ ^ ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k))

/-- Definitional expansion of `ProbabilityTheory.bootScale`. -/
@[simp] theorem bootScale_def (N : ℕ) (δ₁ : ℝ) (k : ℕ) (z : ℂ) :
    bootScale N δ₁ k z =
      (N : ℝ) ^ (5 * δ₁) *
        (localScale N z + ((N : ℝ) * z.im)⁻¹ ^ ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k)) := rfl

/-- Stage `0` of `bootScale` coincides with `weakScale`. -/
theorem bootScale_zero (N : ℕ) (δ₁ : ℝ) (z : ℂ) :
    bootScale N δ₁ 0 z = weakScale N δ₁ z := by
  rw [bootScale_def, weakScale_def]; norm_num

/-- Positivity of `bootScale` in the upper half-plane. -/
theorem bootScale_pos {N : ℕ} (hN : 0 < N) (δ₁ : ℝ) (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 < bootScale N δ₁ k z := by
  rw [bootScale_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hloc := localScale_pos hN hz
  have hrp : 0 ≤ ((N : ℝ) * z.im)⁻¹ ^ ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    Real.rpow_nonneg (inv_nonneg.mpr (mul_pos hNpos hz).le) _
  exact mul_pos (Real.rpow_pos_of_pos hNpos _) (by linarith)

/-- `localScale` is bounded above by `bootScale` whenever `1 ≤ N` and `0 ≤ δ₁`. -/
theorem localScale_le_bootScale {N : ℕ} (hN : 1 ≤ N) {δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁) (k : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    localScale N z ≤ bootScale N δ₁ k z := by
  rw [bootScale_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (5 * δ₁) := Real.one_le_rpow (Nat.one_le_cast.mpr hN) (by linarith)
  have hloc := localScale_pos (by omega : 0 < N) hz
  have hrp : 0 ≤ ((N : ℝ) * z.im)⁻¹ ^ ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    Real.rpow_nonneg (inv_nonneg.mpr (mul_pos hNpos hz).le) _
  calc localScale N z ≤ localScale N z + _ := le_add_of_nonneg_right hrp
    _ ≤ (N : ℝ) ^ (5 * δ₁) * (localScale N z + _) := le_mul_of_one_le_left (by linarith) h1

/-- `bootScale` is antitone in `Im z > 0`. -/
theorem bootScale_antitone_im {N : ℕ} (hN : 1 ≤ N) (δ₁ : ℝ) (k : ℕ) (E : ℝ)
    {η η' : ℝ} (hη : 0 < η) (hle : η ≤ η') :
    bootScale N δ₁ k ((E : ℂ) + (η' : ℂ) * Complex.I) ≤
      bootScale N δ₁ k ((E : ℂ) + (η : ℂ) * Complex.I) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hη' : 0 < η' := lt_of_lt_of_le hη hle
  have hexp : (0 : ℝ) ≤ 1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    have hpow : ((1 / 2 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  rw [bootScale_def, bootScale_def]
  refine mul_le_mul_of_nonneg_left (add_le_add (localScale_antitone_im N E hη hle) ?_)
    (Real.rpow_nonneg hNpos.le _)
  have him1 : ((E : ℂ) + (η' : ℂ) * Complex.I).im = η' := by simp
  have him2 : ((E : ℂ) + (η : ℂ) * Complex.I).im = η := by simp
  rw [him1, him2]
  exact Real.rpow_le_rpow (inv_nonneg.mpr (mul_pos hNpos hη').le)
    (inv_anti₀ (mul_pos hNpos hη) (mul_le_mul_of_nonneg_left hle hNpos.le)) hexp

private lemma localScale_le_two_rpow_quarter {N : ℕ} (hN : 1 ≤ N) {E₀ η₀ ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)) :
    localScale N (gridPt N ε E₀ η₀ a b) ≤
      2 * ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ ((1 : ℝ) / 4) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hηp : 0 < gridEta N ε η₀ b := gridEta_pos hN hε b
  have hzb : 0 < (gridPt N ε E₀ η₀ a b).im := by rw [gridPt_im]; exact hηp
  have hsf := gridEta_scale_facts hN hε (η₀ := η₀) (δ₁ := 0) b
  rw [localScale_def, gridPt_im]
  have him : (resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im ≤ 1 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
      (norm_semicircle_lt_one hzb).le
  have hsq : Real.sqrt
      ((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im /
        ((N : ℝ) * gridEta N ε η₀ b)) ≤
      ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ ((1 : ℝ) / 4) := by
    have h1 : (resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im /
        ((N : ℝ) * gridEta N ε η₀ b) ≤ ((N : ℝ) * gridEta N ε η₀ b)⁻¹ := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right him (mul_pos hNpos hηp).le
    exact (Real.sqrt_le_sqrt h1).trans hsf.2.2.2.1
  have hinv : ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ≤
      ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ ((1 : ℝ) / 4) := hsf.2.2.1.trans hsf.2.2.2.1
  linarith

/-- Uniform polynomial decay of `bootScale` on the spectral lattice `gridPt`. -/
theorem bootScale_le_decay {N : ℕ} (hN : 1 ≤ N) {E₀ η₀ ε δ₁ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ₁_le : 64 * δ₁ ≤ ε) (k : ℕ)
    (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)) :
    bootScale N δ₁ k (gridPt N ε E₀ η₀ a b) ≤ 3 * (N : ℝ) ^ (-(ε / 8)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hηp : 0 < gridEta N ε η₀ b := gridEta_pos hN hε b
  have hsf := gridEta_scale_facts hN hε (η₀ := η₀) (δ₁ := 0) b
  have hinv_le1 : ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (mul_pos hNpos hηp)]; exact hsf.2.1
  have hexp_ge : (1 : ℝ) / 4 ≤ 1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    have hpow : ((1 / 2 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hrp_le : ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) ≤
      ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr (mul_pos hNpos hηp)) hinv_le1 hexp_ge
  have hloc := localScale_le_two_rpow_quarter hN hε a b
  have hq_le : ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (-(ε / 4)) := by
    have h := hsf.2.2.2.2
    simpa [Real.rpow_zero, sub_zero] using h
  rw [bootScale_def, gridPt_im]
  calc (N : ℝ) ^ (5 * δ₁) * (localScale N (gridPt N ε E₀ η₀ a b) +
          ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k))
      ≤ (N : ℝ) ^ (5 * δ₁) * (3 * (N : ℝ) ^ (-(ε / 4))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNpos.le _)
        linarith
    _ = 3 * ((N : ℝ) ^ (5 * δ₁) * (N : ℝ) ^ (-(ε / 4))) := by ring
    _ = 3 * (N : ℝ) ^ (5 * δ₁ + -(ε / 4)) := by rw [← Real.rpow_add hNpos]
    _ ≤ 3 * (N : ℝ) ^ (-(ε / 8)) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by norm_num)
        linarith [hε.1]

/-- `√(localScale N z / (N * Im z)) ≤ localScale N z`. -/
theorem sqrt_localScale_div_le {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt (localScale N z / ((N : ℝ) * z.im)) ≤ localScale N z := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hloc := localScale_pos hN hz
  have hinv_le : ((N : ℝ) * z.im)⁻¹ ≤ localScale N z := by
    rw [localScale_def]; linarith [Real.sqrt_nonneg
      ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))]
  calc Real.sqrt (localScale N z / ((N : ℝ) * z.im))
      = Real.sqrt (localScale N z * ((N : ℝ) * z.im)⁻¹) := by rw [div_eq_mul_inv]
    _ ≤ Real.sqrt (localScale N z * localScale N z) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hinv_le hloc.le)
    _ = localScale N z := by rw [← sq, Real.sqrt_sq hloc.le]

/-- Square-root identity for inverse powers divided by their base. -/
theorem sqrt_rpow_inv_div_eq {x α : ℝ} (hx : 0 < x) :
    Real.sqrt (x⁻¹ ^ α / x) = x⁻¹ ^ ((α + 1) / 2) := by
  calc Real.sqrt (x⁻¹ ^ α / x)
      = (x⁻¹ ^ α * x⁻¹ ^ (1 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [div_eq_mul_inv, Real.rpow_one, Real.sqrt_eq_rpow]
    _ = (x⁻¹ ^ (α + 1)) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add (inv_pos.mpr hx)]
    _ = x⁻¹ ^ ((α + 1) / 2) := by
        rw [← Real.rpow_mul (inv_nonneg.mpr hx.le)]; congr 1; ring

private lemma scale_sq_bound {N : ℕ} (hN : 1 ≤ N) {E₀ η₀ ε δ₁ : ℝ}
    (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ₁ : 0 < δ₁)
    (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1))
    {Φ_in Ψ_bd : ℝ} (hΦ_nn : 0 ≤ Φ_in)
    (hΨ_lo : (N : ℝ) ^ δ₁ * (localScale N (gridPt N ε E₀ η₀ a b) +
      Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b))) ≤ Ψ_bd) :
    let c_m := (1 + E₀ + max η₀ 4)⁻¹
    let z := gridPt N ε E₀ η₀ a b
    let m := resolventTransform (semicircleReal 0 1) z
    localScale N z ≤ Ψ_bd ∧
    (N : ℝ)⁻¹ ≤ c_m⁻¹ ^ 2 * Ψ_bd ^ 2 ∧
    (N : ℝ)⁻¹ + (m.im + Φ_in) / ((N : ℝ) * z.im) + ((N : ℝ) * z.im)⁻¹ ^ 2 ≤
      (c_m⁻¹ ^ 2 + 3) * Ψ_bd ^ 2 := by
  intro c_m z m
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hηp : 0 < gridEta N ε η₀ b := gridEta_pos hN hε b
  have hzb : 0 < z.im := by rw [gridPt_im]; exact hηp
  have hcm_pos : 0 < c_m := inv_pos.mpr (by linarith [le_max_right η₀ 4])
  have hNδ1 : (1 : ℝ) ≤ (N : ℝ) ^ δ₁ := Real.one_le_rpow (Nat.one_le_cast.mpr hN) hδ₁.le
  have hloc_pos : 0 < localScale N z := localScale_pos (by omega) hzb
  have hloc_le : localScale N z ≤ Ψ_bd := by
    have h1 : localScale N z ≤ localScale N z +
        Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b)) :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    exact h1.trans ((le_mul_of_one_le_left (by positivity) hNδ1).trans hΨ_lo)
  have hΨ_pos : 0 < Ψ_bd := lt_of_lt_of_le hloc_pos hloc_le
  have hsq_Φ : Φ_in / ((N : ℝ) * z.im) ≤ Ψ_bd ^ 2 := by
    have h1 : Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b)) ≤ Ψ_bd := by
      have h2 : Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b)) ≤
          localScale N z + Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b)) := by linarith
      exact h2.trans ((le_mul_of_one_le_left (by positivity) hNδ1).trans hΨ_lo)
    rw [gridPt_im]
    calc Φ_in / ((N : ℝ) * gridEta N ε η₀ b)
        = Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b)) ^ 2 :=
          (Real.sq_sqrt (div_nonneg hΦ_nn (mul_pos hNpos hηp).le)).symm
      _ ≤ Ψ_bd ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hinv_N : (N : ℝ)⁻¹ ≤ c_m⁻¹ ^ 2 * Ψ_bd ^ 2 := by
    have h1 := inv_sqrt_le_localScale (by omega : 0 < N) (z := z) (E₀ := E₀) (η₁ := max η₀ 4) hzb
      (by rw [gridPt_re]; exact abs_gridE_le hE₀ a)
      (by rw [gridPt_im]; exact (gridEta_bounds hN hε b).2)
    have h2 : c_m * (Real.sqrt N)⁻¹ ≤ Ψ_bd := h1.trans hloc_le
    have h3 : (c_m * (Real.sqrt N)⁻¹) ^ 2 ≤ Ψ_bd ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, inv_pow (Real.sqrt N), Real.sq_sqrt hNpos.le] at h3
    calc (N : ℝ)⁻¹ = c_m⁻¹ ^ 2 * (c_m ^ 2 * (N : ℝ)⁻¹) := by field_simp [hcm_pos.ne']
      _ ≤ c_m⁻¹ ^ 2 * Ψ_bd ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have him_nn : 0 ≤ m.im := (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hzb).le
  have hm_sq : m.im / ((N : ℝ) * z.im) ≤ Ψ_bd ^ 2 := by
    have h1 : Real.sqrt (m.im / ((N : ℝ) * z.im)) ≤ localScale N z := by
      rw [localScale_def]; linarith [inv_nonneg.mpr (mul_pos hNpos hzb).le]
    calc m.im / ((N : ℝ) * z.im) = Real.sqrt (m.im / ((N : ℝ) * z.im)) ^ 2 :=
          (Real.sq_sqrt (div_nonneg him_nn (mul_pos hNpos hzb).le)).symm
      _ ≤ Ψ_bd ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans hloc_le) 2
  have hNη_sq : ((N : ℝ) * z.im)⁻¹ ^ 2 ≤ Ψ_bd ^ 2 := by
    have h1 : ((N : ℝ) * z.im)⁻¹ ≤ localScale N z := by
      rw [localScale_def]; linarith [Real.sqrt_nonneg (m.im / ((N : ℝ) * z.im))]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos hNpos hzb).le) (h1.trans hloc_le) 2
  refine ⟨hloc_le, hinv_N, ?_⟩
  rw [add_div]
  nlinarith

/-- Deterministic entrywise upgrade to `diagOffGoodEvent` from input and linear bounds. -/
theorem diag_and_offdiag_of_in_lin {N : ℕ} [NeZero N] {E₀ η₀ ε δ₁ : ℝ}
    (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {x : UpperIdx N → ℂ} (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1))
    {Φ_in Ψ_bd : ℝ} (hΦ_le : Φ_in ≤ (1 + E₀ + max η₀ 4)⁻¹ / 4)
    (hΨ_lo : (N : ℝ) ^ δ₁ * (localScale N (gridPt N ε E₀ η₀ a b) +
      Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b))) ≤ Ψ_bd)
    (hN_sqrt : 2 * Real.sqrt 2 ≤ (N : ℝ) ^ (δ₁ / 2))
    (hdiag : ∀ i : Fin N, ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
      resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ≤ Φ_in)
    (hoff : ∀ i j : Fin N, i ≠ j →
      ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j‖ ≤ Φ_in)
    (hlin : ∀ i j : Fin N, i ≠ j →
      (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b)
        (insert i (∅ : Finset (Fin N))) j j).im ≤
        (resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im + 2 * Φ_in →
      ‖∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        hermOfUpper x i k *
          minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert i ∅) k j‖ ≤
        (N : ℝ) ^ (δ₁ / 2) * Real.sqrt
          (((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im + 2 * Φ_in) /
            ((N : ℝ) * gridEta N ε η₀ b))) :
    x ∈ diagOffGoodEvent N (gridPt N ε E₀ η₀ a b) ((1 + E₀ + max η₀ 4)⁻¹ / 2) 2
      ((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im + Φ_in) Ψ_bd := by
  set c_m : ℝ := (1 + E₀ + max η₀ 4)⁻¹
  set z : ℂ := gridPt N ε E₀ η₀ a b
  set m : ℂ := resolventTransform (semicircleReal 0 1) z
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hηp : 0 < gridEta N ε η₀ b := gridEta_pos hN1 hε b
  have hzb : 0 < z.im := by rw [gridPt_im]; exact hηp
  have hcm_pos : 0 < c_m := inv_pos.mpr (by linarith [le_max_right η₀ 4])
  have hm_ge : c_m ≤ ‖m‖ := norm_semicircle_ge hzb
    (by rw [gridPt_re]; exact abs_gridE_le hE₀ a)
    (by rw [gridPt_im]; exact (gridEta_bounds hN1 hε b).2)
  have hdb := diag_bounds_of_le_delta0 hzb hcm_pos hm_ge hΦ_le hdiag
  have hΦ_nn : 0 ≤ Φ_in := (norm_nonneg _).trans (hdiag ⟨0, NeZero.pos N⟩)
  rw [diagOffGoodEvent_def]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [minorResEntry_empty]
    have him_i : ((hermOfUpper x - z • 1)⁻¹ i i).im ≤ m.im + Φ_in := by
      have h1 : ((hermOfUpper x - z • 1)⁻¹ i i - m).im ≤ Φ_in :=
        ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hdiag i)
      rw [Complex.sub_im] at h1; linarith
    exact ⟨hdb.1 i, hdb.2.1 i, him_i⟩
  · rw [minorResEntry_empty]
    have hj_not : j ∉ insert i (∅ : Finset (Fin N)) := by simp [hij.symm]
    have hins := minorResEntry_insert (isHermitian_hermOfUpper x) hzb.ne'
      (T := ∅) (Finset.notMem_empty i) hj_not hj_not
    rw [minorResEntry_empty, minorResEntry_empty, minorResEntry_empty, minorResEntry_empty] at hins
    have hdiff_eq : minorResEntry (hermOfUpper x) z (insert i ∅) j j -
        (hermOfUpper x - z • 1)⁻¹ j j =
        -((hermOfUpper x - z • 1)⁻¹ j i * (hermOfUpper x - z • 1)⁻¹ i j /
          (hermOfUpper x - z • 1)⁻¹ i i) := by
      linear_combination -hins
    have hdiff_le : ‖minorResEntry (hermOfUpper x) z (insert i ∅) j j -
        (hermOfUpper x - z • 1)⁻¹ j j‖ ≤ Φ_in := by
      rw [hdiff_eq, norm_neg, norm_div, norm_mul]
      calc ‖(hermOfUpper x - z • 1)⁻¹ j i‖ * ‖(hermOfUpper x - z • 1)⁻¹ i j‖ /
            ‖(hermOfUpper x - z • 1)⁻¹ i i‖
          ≤ Φ_in * Φ_in / (c_m / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul (hoff j i hij.symm) (hoff i j hij)
              (norm_nonneg _) hΦ_nn) (by positivity) (hdb.1 i)
        _ ≤ Φ_in := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have him_j : (minorResEntry (hermOfUpper x) z (insert i ∅) j j).im ≤ m.im + 2 * Φ_in := by
      have h1 : (minorResEntry (hermOfUpper x) z (insert i ∅) j j -
          (hermOfUpper x - z • 1)⁻¹ j j).im ≤ Φ_in :=
        ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hdiff_le
      have h2 : ((hermOfUpper x - z • 1)⁻¹ j j - m).im ≤ Φ_in :=
        ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hdiag j)
      rw [Complex.sub_im] at h1 h2; linarith
    have hL := hlin i j hij him_j
    have hrow := minorResEntry_offDiag_row (isHermitian_hermOfUpper x) hzb.ne'
      (T := ∅) (Finset.notMem_empty i) (Finset.notMem_empty j) hij
    rw [minorResEntry_empty, minorResEntry_empty] at hrow
    have him_nn : 0 ≤ m.im := (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hzb).le
    have hsqrt_split : Real.sqrt ((m.im + 2 * Φ_in) / ((N : ℝ) * gridEta N ε η₀ b)) ≤
        Real.sqrt 2 * (localScale N z + Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b))) := by
      set u := m.im / ((N : ℝ) * gridEta N ε η₀ b)
      set v := Φ_in / ((N : ℝ) * gridEta N ε η₀ b)
      have hu : 0 ≤ u := div_nonneg him_nn (mul_pos hNpos hηp).le
      have hv : 0 ≤ v := div_nonneg hΦ_nn (mul_pos hNpos hηp).le
      have hrad : (m.im + 2 * Φ_in) / ((N : ℝ) * gridEta N ε η₀ b) ≤ 2 * (u + v) := by
        dsimp only [u, v]; rw [add_div, mul_div_assoc]; linarith
      have hsq_add : Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]; nlinarith [Real.sqrt_nonneg u,
            Real.sqrt_nonneg v]⟩
      have hu_le : Real.sqrt u ≤ localScale N z := by
        rw [localScale_def, gridPt_im]
        linarith [inv_nonneg.mpr (mul_pos hNpos hηp).le]
      calc Real.sqrt ((m.im + 2 * Φ_in) / ((N : ℝ) * gridEta N ε η₀ b))
          ≤ Real.sqrt (2 * (u + v)) := Real.sqrt_le_sqrt hrad
        _ = Real.sqrt 2 * Real.sqrt (u + v) := Real.sqrt_mul zero_le_two _
        _ ≤ Real.sqrt 2 * (localScale N z + Real.sqrt v) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have hloc_nn : 0 ≤ localScale N z := (localScale_pos (NeZero.pos N) hzb).le
    rw [hrow, norm_mul, norm_neg]
    calc ‖(hermOfUpper x - z • 1)⁻¹ i i‖ * _
        ≤ 2 * ((N : ℝ) ^ (δ₁ / 2) *
            Real.sqrt ((m.im + 2 * Φ_in) / ((N : ℝ) * gridEta N ε η₀ b))) :=
          mul_le_mul (hdb.2.1 i) hL (norm_nonneg _) zero_le_two
      _ ≤ (2 * Real.sqrt 2 * (N : ℝ) ^ (δ₁ / 2)) *
            (localScale N z + Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b))) := by
          have := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_split (Real.rpow_nonneg hNpos.le (δ₁ / 2)))
            zero_le_two
          linarith
      _ ≤ ((N : ℝ) ^ (δ₁ / 2) * (N : ℝ) ^ (δ₁ / 2)) *
            (localScale N z + Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hN_sqrt (Real.rpow_nonneg hNpos.le (δ₁ / 2)))
            (by positivity)
      _ = (N : ℝ) ^ δ₁ * (localScale N z + Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b))) := by
          rw [← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ Ψ_bd := hΨ_lo

/-- Pointwise tail bound for the row-column linear form at a lattice point. -/
theorem strong_step_lin_prob {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℕ} (hp : 1 ≤ p) (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1))
    {i j : Fin N} (hij : i ≠ j) {Φ_in : ℝ} (hΦ_nn : 0 ≤ Φ_in) :
    let z := gridPt N ε E₀ η₀ a b
    let A := (resolventTransform (semicircleReal 0 1) z).im + 2 * Φ_in
    (Measure.pi μ).real {x |
        (minorResEntry (hermOfUpper x) z (insert i (∅ : Finset (Fin N))) j j).im ≤ A ∧
        (N : ℝ) ^ (δ₁ / 2) * Real.sqrt (A / ((N : ℝ) * gridEta N ε η₀ b)) <
          ‖∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
            hermOfUpper x i k * minorResEntry (hermOfUpper x) z (insert i ∅) k j‖} ≤
      ((2 * p : ℝ) ^ (2 * p) * (1 + momentBound ϑ B p) ^ (2 * p)) *
        (N : ℝ) ^ (-((p : ℝ) * δ₁)) := by
  intro z A
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hηp : 0 < gridEta N ε η₀ b := gridEta_pos hN1 hε b
  have hzb : 0 < z.im := by rw [gridPt_im]; exact hηp
  have him_pos : 0 < (resolventTransform (semicircleReal 0 1) z).im :=
    im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hzb
  have hApos : 0 < A := by dsimp only [A]; linarith
  set R := A / ((N : ℝ) * gridEta N ε η₀ b)
  have hRpos : 0 < R := div_pos hApos (mul_pos hNpos hηp)
  set t := (N : ℝ) ^ (δ₁ / 2) * Real.sqrt R
  have htpos : 0 < t := mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.sqrt_pos.mpr hRpos)
  have hj : j ∉ insert i (∅ : Finset (Fin N)) := by simp [hij.symm]
  have hbd := measureReal_gt_rowCol_linear_le (μ := μ) hp
    (momentBound_nonneg hW.hϑ hW.hB p) hN1 hW.hmean
    (fun q ↦ hW.hlp q (2 * p)) (fun q ↦ hW.hmom q p)
    hzb (T := ∅) hj (A_bd := A) (t := t) hApos.le htpos
  rw [gridPt_im] at hbd
  refine hbd.trans_eq ?_
  have htpow : t ^ (2 * p) = (N : ℝ) ^ ((p : ℝ) * δ₁) * R ^ p := by
    rw [show t = (N : ℝ) ^ (δ₁ / 2) * Real.sqrt R from rfl, mul_pow,
      ← Real.rpow_natCast ((N : ℝ) ^ (δ₁ / 2)), ← Real.rpow_mul hNpos.le,
      pow_mul, Real.sq_sqrt hRpos.le]
    congr 2; push_cast; ring
  rw [htpow, mul_div_mul_right _ _ (pow_pos hRpos p).ne', div_eq_mul_inv,
    ← Real.rpow_neg hNpos.le]

/-- Pointwise tail bound for the individual Schur fluctuation at a lattice point. -/
theorem strong_step_fluct_prob {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℕ} (hp : 1 ≤ p) (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1))
    (i : Fin N) {Φ_in : ℝ} (hΦ_nn : 0 ≤ Φ_in) :
    let z := gridPt N ε E₀ η₀ a b
    let A := (resolventTransform (semicircleReal 0 1) z).im + Φ_in +
      ((N : ℝ) * gridEta N ε η₀ b)⁻¹
    (Measure.pi μ).real {x |
        (∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
          (minorResEntry (hermOfUpper x) z (insert i ∅) k k).im) ≤ (N : ℝ) * A ∧
        (N : ℝ) ^ (δ₁ / 2) * Real.sqrt ((N : ℝ)⁻¹ + A / ((N : ℝ) * gridEta N ε η₀ b)) <
          ‖rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x‖} ≤
      fluctMomentConst p (momentBound ϑ B (2 * p)) * (N : ℝ) ^ (-((p : ℝ) * δ₁)) := by
  intro z A
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hηp : 0 < gridEta N ε η₀ b := gridEta_pos hN1 hε b
  have hzb : 0 < z.im := by rw [gridPt_im]; exact hηp
  have him_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hzb).le
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  set R := (N : ℝ)⁻¹ + A / ((N : ℝ) * gridEta N ε η₀ b)
  have hRpos : 0 < R := by positivity
  set t := (N : ℝ) ^ (δ₁ / 2) * Real.sqrt R
  have htpos : 0 < t := mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.sqrt_pos.mpr hRpos)
  have hbd := measureReal_gt_rowCol_fluct_invDiag_le (μ := μ) hp
    (momentBound_nonneg hW.hϑ hW.hB (2 * p)) hN1 hW.hmean
    (fun q ↦ hW.hlp q (4 * p))
    (fun q ↦ by
      have h := hW.hmom q (2 * p)
      rwa [show 2 * (2 * p) = 4 * p by omega] at h)
    hzb (T := ∅) (Finset.notMem_empty i) (A_bd := A) (t := t) hA_nn htpos
  rw [gridPt_im] at hbd
  refine hbd.trans_eq ?_
  have htpow : t ^ (2 * p) = (N : ℝ) ^ ((p : ℝ) * δ₁) * R ^ p := by
    rw [show t = (N : ℝ) ^ (δ₁ / 2) * Real.sqrt R from rfl, mul_pow,
      ← Real.rpow_natCast ((N : ℝ) ^ (δ₁ / 2)), ← Real.rpow_mul hNpos.le,
      pow_mul, Real.sq_sqrt hRpos.le]
    congr 2; push_cast; ring
  rw [htpow, mul_div_mul_right _ _ (pow_pos hRpos p).ne', div_eq_mul_inv,
    ← Real.rpow_neg hNpos.le]

/-- Pointwise fluctuation-averaging tail bound at a lattice point. -/
theorem strong_step_avg_prob {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ D_out : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ) (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ₁ : 0 < δ₁) {p : ℕ} (hp : 1 ≤ p) (hp_exp : D_out + 12 ≤ 2 * (p : ℝ) * δ₁)
    (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1))
    {Φ_in Ψ_bd C_bad : ℝ} (hΦ_nn : 0 ≤ Φ_in) (hCbad_nn : 0 ≤ C_bad)
    (hΨ_lo : (N : ℝ) ^ δ₁ * (localScale N (gridPt N ε E₀ η₀ a b) +
      Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b))) ≤ Ψ_bd)
    (hsmall : (2 : ℝ) ^ (2 * p + 1) * Ψ_bd ≤ (1 + E₀ + max η₀ 4)⁻¹ / 8)
    (hΞ_prob : (Measure.pi μ).real
      (diagOffGoodEvent N (gridPt N ε E₀ η₀ a b) ((1 + E₀ + max η₀ 4)⁻¹ / 2) 2
        ((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im + Φ_in) Ψ_bd)ᶜ ≤
      C_bad * (N : ℝ) ^ (-(4 * (p : ℝ) * (D_out + 12 + 2 * (p : ℝ) * (3 + 8 * (p : ℝ)))))) :
    let η₁ := max η₀ 4
    let c_m := (1 + E₀ + η₁)⁻¹
    let M := momentBound ϑ B (4 * p * (4 * p + 1))
    let C_im := c_m⁻¹ ^ 2 + 3
    let C_g := fluctGoodConst p M (c_m / 2) 2 C_im
    let K_b := 2 * (9 * (4 + 2 * M + E₀ + η₁)) ^ (1 + 8 * p)
    (Measure.pi μ).real {x |
        (N : ℝ) ^ δ₁ * Ψ_bd ^ 2 <
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N, rowColFluct μ i
            (fun y ↦ (minorResEntry (hermOfUpper y) (gridPt N ε E₀ η₀ a b) ∅ i i)⁻¹) x‖} ≤
      ((2 * p * (1 + 8 * p) : ℝ) ^ (2 * p) *
        ((2 * p : ℝ) ^ (2 * p) * C_im ^ (2 * p) * C_g ^ (2 * p) +
          (2 * p : ℝ) * (C_g + K_b) ^ (2 * p - 1) * K_b * η₁ ^ (4 * p) *
            C_bad ^ (1 / (4 * (p : ℝ))))) *
        (N : ℝ) ^ (-(D_out + 12)) := by
  intro η₁ c_m M C_im C_g K_b
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hη₁_pos : 0 < η₁ := by linarith [le_max_right η₀ 4]
  have hcm_pos : 0 < c_m := inv_pos.mpr (by linarith)
  have hM_nn : 0 ≤ M := momentBound_nonneg hW.hϑ hW.hB _
  set z : ℂ := gridPt N ε E₀ η₀ a b
  set m : ℂ := resolventTransform (semicircleReal 0 1) z
  have hηp : 0 < gridEta N ε η₀ b := gridEta_pos hN1 hε b
  have hzb : 0 < z.im := by rw [gridPt_im]; exact hηp
  have him_nn : 0 ≤ m.im := (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hzb).le
  have hsc := scale_sq_bound hN1 hE₀ hε hδ₁ a b hΦ_nn hΨ_lo
  have hΨ_pos : 0 < Ψ_bd := lt_of_lt_of_le (localScale_pos (NeZero.pos N) hzb) hsc.1
  have hΨ_le1 : Ψ_bd ≤ 1 := by
    have hcm_lt1 : c_m < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hCim_ge1 : 1 ≤ C_im := by dsimp only [C_im]; nlinarith [sq_nonneg c_m⁻¹]
  have ht_pos : 0 < (N : ℝ) ^ δ₁ * Ψ_bd ^ 2 := by positivity
  have hmk := measureReal_gt_avg_rowColFluct_invDiag_le (μ := μ) hp hM_nn hN1 hW.hmean
    (fun q ↦ hW.hlp q (8 * p * (4 * p + 1)))
    (fun q ↦ by
      have h := hW.hmom q (4 * p * (4 * p + 1))
      rwa [show 2 * (4 * p * (4 * p + 1)) = 8 * p * (4 * p + 1) by ring] at h)
    hzb (c₀ := c_m / 2) (B_diag := 2) (A_bd := m.im + Φ_in) (Φ := Ψ_bd) (C_im := C_im)
    (t := (N : ℝ) ^ δ₁ * Ψ_bd ^ 2) (by positivity) (by norm_num) (by linarith) hΨ_pos hΨ_le1
    hCim_ge1 (by linarith) hsc.2.2 ht_pos
  have hCg_nn : 0 ≤ C_g := by
    rw [show C_g = fluctGoodConst p M (c_m / 2) 2 C_im from rfl, fluctGoodConst_def]
    refine le_trans ?_ (le_max_left _ _)
    rw [fluctAtomBound_def]
    have : 0 ≤ max (max ((2 : ℝ) + c_m / 2 / 8) (2 / (c_m / 2))) ((2 : ℝ) ^ (2 * p)) :=
      le_trans (by positivity) (le_max_right _ _)
    positivity
  have hKb_nn : 0 ≤ K_b := by dsimp only [K_b]; positivity
  have hinv_η : z.im⁻¹ ≤ (N : ℝ) := by
    have hsf := gridEta_scale_facts hN1 hε (η₀ := η₀) (δ₁ := 0) b
    rw [gridPt_im, inv_le_comm₀ hηp hNpos, inv_eq_one_div, div_le_iff₀ hNpos]
    linarith [hsf.2.1]
  have hznorm : ‖z‖ ≤ E₀ + η₁ := by
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have hre : |z.re| ≤ E₀ := by rw [gridPt_re]; exact abs_gridE_le hE₀ a
    have him : |z.im| ≤ η₁ := by
      rw [gridPt_im, abs_of_pos hηp]; exact (gridEta_bounds hN1 hε b).2
    linarith
  have hatom : atomGlobalScale z M ≤ 9 * (4 + 2 * M + E₀ + η₁) * (N : ℝ) := by
    have hdef : atomGlobalScale z M = 9 * (2 + M + ‖z‖ + z.im⁻¹ * (2 + M)) := rfl
    rw [hdef]
    have h1 : z.im⁻¹ * (2 + M) ≤ (N : ℝ) * (2 + M) :=
      mul_le_mul_of_nonneg_right hinv_η (by linarith)
    nlinarith
  have hbad_le : fluctBadConst p z M ≤ K_b * (N : ℝ) ^ (1 + 8 * p) := by
    rw [fluctBadConst_def]
    have hpow := pow_le_pow_left₀ (by linarith [one_le_atomGlobalScale hzb hM_nn]) hatom (1 + 8 * p)
    rw [mul_pow] at hpow
    calc 2 * atomGlobalScale z M ^ (1 + 8 * p)
        ≤ 2 * ((9 * (4 + 2 * M + E₀ + η₁)) ^ (1 + 8 * p) * (N : ℝ) ^ (1 + 8 * p)) :=
          mul_le_mul_of_nonneg_left hpow zero_le_two
      _ = K_b * (N : ℝ) ^ (1 + 8 * p) := by dsimp only [K_b]; ring
  have hbad_nn : 0 ≤ fluctBadConst p z M := by
    rw [fluctBadConst_def]
    have := one_le_atomGlobalScale hzb hM_nn; positivity
  have hgood_term : ((2 * p : ℝ) ^ (2 * p) * C_im ^ (2 * p) * C_g ^ (2 * p) * Ψ_bd ^ (4 * p)) /
      ((N : ℝ) ^ δ₁ * Ψ_bd ^ 2) ^ (2 * p) ≤
      (2 * p : ℝ) ^ (2 * p) * C_im ^ (2 * p) * C_g ^ (2 * p) * (N : ℝ) ^ (-(D_out + 12)) := by
    have hden : ((N : ℝ) ^ δ₁ * Ψ_bd ^ 2) ^ (2 * p) =
        (N : ℝ) ^ (2 * (p : ℝ) * δ₁) * Ψ_bd ^ (4 * p) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ δ₁), ← Real.rpow_mul hNpos.le, ← pow_mul,
        show 2 * (2 * p) = 4 * p by ring]
      congr 2; push_cast; ring
    rw [hden, mul_div_mul_right _ _ (pow_pos hΨ_pos _).ne', div_eq_mul_inv,
      ← Real.rpow_neg hNpos.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith)) (by positivity)
  have ht_lo : ((N : ℝ) * η₁)⁻¹ ^ 2 ≤ (N : ℝ) ^ δ₁ * Ψ_bd ^ 2 := by
    have h1 : ((N : ℝ) * η₁)⁻¹ ≤ ((N : ℝ) * z.im)⁻¹ :=
      inv_anti₀ (mul_pos hNpos hzb)
        (mul_le_mul_of_nonneg_left (by rw [gridPt_im]; exact (gridEta_bounds hN1 hε b).2) hNpos.le)
    have h2 : ((N : ℝ) * z.im)⁻¹ ≤ Ψ_bd := by
      have : ((N : ℝ) * z.im)⁻¹ ≤ localScale N z := by
        rw [localScale_def]; linarith [Real.sqrt_nonneg (m.im / ((N : ℝ) * z.im))]
      exact this.trans hsc.1
    have h3 : ((N : ℝ) * η₁)⁻¹ ^ 2 ≤ Ψ_bd ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos hNpos hη₁_pos).le) (h1.trans h2) 2
    exact h3.trans (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hN_cast1 hδ₁.le))
  have hinv_t : (((N : ℝ) ^ δ₁ * Ψ_bd ^ 2) ^ (2 * p))⁻¹ ≤ η₁ ^ (4 * p) * (N : ℝ) ^ (4 * p) := by
    have h1 : (((N : ℝ) * η₁)⁻¹ ^ 2) ^ (2 * p) ≤ ((N : ℝ) ^ δ₁ * Ψ_bd ^ 2) ^ (2 * p) :=
      pow_le_pow_left₀ (sq_nonneg _) ht_lo (2 * p)
    have h2 := inv_anti₀ (by positivity) h1
    refine h2.trans_eq ?_
    rw [← pow_mul, inv_pow, inv_inv, mul_pow, mul_comm ((N : ℝ) ^ _)]
    congr 2 <;> ring
  have hΞ_rpow : ((Measure.pi μ).real
      (diagOffGoodEvent N z (c_m / 2) 2 (m.im + Φ_in) Ψ_bd)ᶜ) ^ (1 / (4 * (p : ℝ))) ≤
      C_bad ^ (1 / (4 * (p : ℝ))) *
        (N : ℝ) ^ (-(D_out + 12 + 2 * (p : ℝ) * (3 + 8 * (p : ℝ)))) := by
    have hexp_pos : 0 < 1 / (4 * (p : ℝ)) := by positivity
    calc _ ≤ (C_bad * (N : ℝ) ^
            (-(4 * (p : ℝ) * (D_out + 12 + 2 * (p : ℝ) * (3 + 8 * (p : ℝ)))))) ^
              (1 / (4 * (p : ℝ))) :=
          Real.rpow_le_rpow measureReal_nonneg hΞ_prob hexp_pos.le
      _ = C_bad ^ (1 / (4 * (p : ℝ))) *
            ((N : ℝ) ^ (-(4 * (p : ℝ) * (D_out + 12 + 2 * (p : ℝ) * (3 + 8 * (p : ℝ)))))) ^
              (1 / (4 * (p : ℝ))) :=
          Real.mul_rpow hCbad_nn (Real.rpow_nonneg hNpos.le _)
      _ = C_bad ^ (1 / (4 * (p : ℝ))) *
            (N : ℝ) ^ (-(D_out + 12 + 2 * (p : ℝ) * (3 + 8 * (p : ℝ)))) := by
          rw [← Real.rpow_mul hNpos.le]
          congr 2; field_simp [(by positivity : (4 * (p : ℝ)) ≠ 0)]
  have hbad_term : ((2 * p : ℝ) * (C_g + fluctBadConst p z M) ^ (2 * p - 1) *
        fluctBadConst p z M *
        ((Measure.pi μ).real (diagOffGoodEvent N z (c_m / 2) 2 (m.im + Φ_in) Ψ_bd)ᶜ) ^
          (1 / (4 * (p : ℝ)))) / ((N : ℝ) ^ δ₁ * Ψ_bd ^ 2) ^ (2 * p) ≤
      (2 * p : ℝ) * (C_g + K_b) ^ (2 * p - 1) * K_b * η₁ ^ (4 * p) *
        C_bad ^ (1 / (4 * (p : ℝ))) * (N : ℝ) ^ (-(D_out + 12)) := by
    have hsum_le : C_g + fluctBadConst p z M ≤ (C_g + K_b) * (N : ℝ) ^ (1 + 8 * p) := by
      have h1 : C_g ≤ C_g * (N : ℝ) ^ (1 + 8 * p) :=
        le_mul_of_one_le_right hCg_nn (one_le_pow₀ hN_cast1)
      linarith
    have hprod_bad : (C_g + fluctBadConst p z M) ^ (2 * p - 1) * fluctBadConst p z M ≤
        ((C_g + K_b) ^ (2 * p - 1) * K_b) * (N : ℝ) ^ (2 * p * (1 + 8 * p)) := by
      have h1 := mul_le_mul (pow_le_pow_left₀ (by linarith) hsum_le (2 * p - 1)) hbad_le
        hbad_nn (by positivity)
      refine h1.trans_eq ?_
      rw [mul_pow, ← pow_mul]
      have hexp : (1 + 8 * p) * (2 * p - 1) + (1 + 8 * p) = 2 * p * (1 + 8 * p) := by
        cases h2p : 2 * p with
        | zero => omega
        | succ k => simp; ring
      calc (C_g + K_b) ^ (2 * p - 1) * (N : ℝ) ^ ((1 + 8 * p) * (2 * p - 1)) *
            (K_b * (N : ℝ) ^ (1 + 8 * p))
          = (C_g + K_b) ^ (2 * p - 1) * K_b *
              ((N : ℝ) ^ ((1 + 8 * p) * (2 * p - 1)) * (N : ℝ) ^ (1 + 8 * p)) := by ring
        _ = _ := by rw [← pow_add, hexp]
    rw [div_eq_mul_inv]
    calc _ ≤ (2 * p : ℝ) * (((C_g + K_b) ^ (2 * p - 1) * K_b) * (N : ℝ) ^ (2 * p * (1 + 8 * p))) *
            (C_bad ^ (1 / (4 * (p : ℝ))) *
              (N : ℝ) ^ (-(D_out + 12 + 2 * (p : ℝ) * (3 + 8 * (p : ℝ))))) *
            (η₁ ^ (4 * p) * (N : ℝ) ^ (4 * p)) := by
          have hA : (2 * p : ℝ) * (C_g + fluctBadConst p z M) ^ (2 * p - 1) *
              fluctBadConst p z M ≤
              (2 * p : ℝ) * (((C_g + K_b) ^ (2 * p - 1) * K_b) *
                (N : ℝ) ^ (2 * p * (1 + 8 * p))) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_bad (by positivity)
          have hB := mul_le_mul hA hΞ_rpow (Real.rpow_nonneg measureReal_nonneg _) (by positivity)
          exact mul_le_mul hB hinv_t (inv_nonneg.mpr (by positivity)) (by positivity)
      _ = (2 * p : ℝ) * (C_g + K_b) ^ (2 * p - 1) * K_b * η₁ ^ (4 * p) *
            C_bad ^ (1 / (4 * (p : ℝ))) *
            ((N : ℝ) ^ (2 * p * (1 + 8 * p)) * (N : ℝ) ^ (4 * p) *
              (N : ℝ) ^ (-(D_out + 12 + 2 * (p : ℝ) * (3 + 8 * (p : ℝ))))) := by ring
      _ = _ := by
          congr 1
          rw [← Real.rpow_natCast (N : ℝ), ← Real.rpow_natCast (N : ℝ),
            ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          congr 1; push_cast; ring
  refine hmk.trans ?_
  rw [mul_div_assoc, add_div]
  have hsum := add_le_add hgood_term hbad_term
  have h1 := mul_le_mul_of_nonneg_left hsum
    (pow_nonneg (by positivity : (0 : ℝ) ≤ (2 * p * (1 + 8 * p) : ℝ)) (2 * p))
  refine h1.trans_eq ?_
  ring

private lemma strong_step_schur_point {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ) (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ₁ : 0 < δ₁) {x : UpperIdx N → ℂ} (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1))
    {Φ_in Ψ_bd : ℝ} (hΦ_le : Φ_in ≤ min ((1 + E₀ + max η₀ 4)⁻¹ / 4)
      (min c₁ (1 / 2) * (1 + E₀ + max η₀ 4)⁻¹ ^ 2 / 96))
    (hΨ_lo : (N : ℝ) ^ δ₁ * (localScale N (gridPt N ε E₀ η₀ a b) +
      Real.sqrt (Φ_in / ((N : ℝ) * gridEta N ε η₀ b))) ≤ Ψ_bd)
    (hΨ_le1 : Ψ_bd ≤ 1)
    (hN_schur : (2 * min c₁ (1 / 2) + 2 * c₃) / (N : ℝ) ≤ min c₁ (1 / 2) / 4)
    (hN_sqrt : 2 * Real.sqrt 2 ≤ (N : ℝ) ^ (δ₁ / 2))
    (hdiag : ∀ i : Fin N, ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
      resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ≤ Φ_in)
    (hoff_in : ∀ i j : Fin N, i ≠ j →
      ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j‖ ≤ Φ_in)
    (hlin : ∀ i j : Fin N, i ≠ j →
      (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b)
        (insert i (∅ : Finset (Fin N))) j j).im ≤
        (resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im + 2 * Φ_in →
      ‖∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        hermOfUpper x i k *
          minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert i ∅) k j‖ ≤
        (N : ℝ) ^ (δ₁ / 2) * Real.sqrt
          (((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im + 2 * Φ_in) /
            ((N : ℝ) * gridEta N ε η₀ b)))
    (hfl : ∀ i : Fin N,
      (∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert i ∅) k k).im) ≤
        (N : ℝ) * ((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im +
          Φ_in + ((N : ℝ) * gridEta N ε η₀ b)⁻¹) →
      ‖rowColFluct μ i (fun y ↦
        (minorResEntry (hermOfUpper y) (gridPt N ε E₀ η₀ a b) ∅ i i)⁻¹) x‖ ≤
        (N : ℝ) ^ (δ₁ / 2) * Real.sqrt ((N : ℝ)⁻¹ +
          ((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im +
            Φ_in + ((N : ℝ) * gridEta N ε η₀ b)⁻¹) / ((N : ℝ) * gridEta N ε η₀ b)))
    (havg : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, rowColFluct μ i (fun y ↦
      (minorResEntry (hermOfUpper y) (gridPt N ε E₀ η₀ a b) ∅ i i)⁻¹) x‖ ≤
      (N : ℝ) ^ δ₁ * Ψ_bd ^ 2) :
    let η₁ := max η₀ 4
    let c_m := (1 + E₀ + η₁)⁻¹
    let α := min c₁ (1 / 2)
    let C_im := c_m⁻¹ ^ 2 + 3
    let C_rem := 2 * c₂ * c_m⁻¹ ^ 2 + 2 * c₂ / c_m
    let C_u := (4 / α) * (Real.sqrt C_im + C_rem) + (8 * c₃ / α) * c_m⁻¹ ^ 2
    let C_res := 2 * (1 + C_rem) + (4 / c_m ^ 2) * C_u ^ 2 + 4 * c₃ * c_m⁻¹ ^ 2
    let z := gridPt N ε E₀ η₀ a b
    let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - z • 1)⁻¹ i i
    (∀ i j : Fin N, i ≠ j → ‖(hermOfUpper x - z • 1)⁻¹ i j‖ ≤ Ψ_bd) ∧
    (∀ i : Fin N, ‖(hermOfUpper x - z • 1)⁻¹ i i - mN‖ ≤ C_u * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd) ∧
    ‖semicircleResidual 0 1 z mN‖ ≤ C_res * (N : ℝ) ^ δ₁ * Ψ_bd ^ 2 := by
  intro η₁ c_m α C_im C_rem C_u C_res z mN
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hηp : 0 < gridEta N ε η₀ b := gridEta_pos hN1 hε b
  have hzb : 0 < z.im := by rw [gridPt_im]; exact hηp
  have hcm_pos : 0 < c_m := inv_pos.mpr (by linarith [le_max_right η₀ 4])
  have hα_pos : 0 < α := lt_min hW.hc₁ (by norm_num)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hW.hc₁ hW.hc₁₂
  have hΦ_nn : 0 ≤ Φ_in := (norm_nonneg _).trans (hdiag ⟨0, NeZero.pos N⟩)
  have hsc := scale_sq_bound hN1 hE₀ hε hδ₁ a b hΦ_nn hΨ_lo
  have hΨ_pos : 0 < Ψ_bd := lt_of_lt_of_le (localScale_pos (NeZero.pos N) hzb) hsc.1
  have hgood := diag_and_offdiag_of_in_lin hE₀ hε a b (hΦ_le.trans (min_le_left _ _))
    hΨ_lo hN_sqrt hdiag hoff_in hlin
  rw [diagOffGoodEvent_def] at hgood
  have hoff : ∀ i j : Fin N, i ≠ j → ‖(hermOfUpper x - z • 1)⁻¹ i j‖ ≤ Ψ_bd := fun i j hij ↦ by
    simpa only [minorResEntry_empty] using hgood.2 i j hij
  have hm_ge : c_m ≤ ‖resolventTransform (semicircleReal 0 1) z‖ :=
    norm_semicircle_ge hzb (by rw [gridPt_re]; exact abs_gridE_le hE₀ a)
      (by rw [gridPt_im]; exact (gridEta_bounds hN1 hε b).2)
  have hdb := diag_bounds_of_le_delta0 hzb hcm_pos hm_ge (min_le_left _ _)
    (fun i ↦ (hdiag i).trans hΦ_le)
  set S : Fin N → Fin N → ℝ := fun i j ↦ ∫ w : ℂ, ‖w‖ ^ 2 ∂μ (upperPair i j)
  have hSsym : ∀ i j, S i j = S j i := fun i j ↦ by simp only [S, upperPair_symm]
  have hSnn : ∀ i j, 0 ≤ S i j := fun i j ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hNδhalf : (1 : ℝ) ≤ (N : ℝ) ^ (δ₁ / 2) := Real.one_le_rpow hN_cast1 (by linarith)
  have hNδ1 : (1 : ℝ) ≤ (N : ℝ) ^ δ₁ := Real.one_le_rpow hN_cast1 hδ₁.le
  have hrem (i : Fin N) :
      let G := (hermOfUpper x - z • 1)⁻¹
      ‖(S i i : ℂ) * G i i +
        ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (G k i * G i k / G i i)‖ ≤ C_rem * Ψ_bd ^ 2 := by
    intro G
    have h1 : ‖(S i i : ℂ) * G i i‖ ≤ 2 * c₂ * c_m⁻¹ ^ 2 * Ψ_bd ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSnn i i)]
      calc S i i * ‖G i i‖ ≤ (c₂ / (N : ℝ)) * 2 :=
            mul_le_mul (hW.hShi i i) (hdb.2.1 i) (norm_nonneg _) (by positivity)
        _ = 2 * c₂ * (N : ℝ)⁻¹ := by ring
        _ ≤ 2 * c₂ * (c_m⁻¹ ^ 2 * Ψ_bd ^ 2) := mul_le_mul_of_nonneg_left hsc.2.1 (by positivity)
        _ = _ := by ring
    have h2 : ‖∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (G k i * G i k / G i i)‖ ≤
        (2 * c₂ / c_m) * Ψ_bd ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.univ.erase i, ‖(S i k : ℂ) * (G k i * G i k / G i i)‖
          ≤ ∑ _k ∈ Finset.univ.erase i, (c₂ / (N : ℝ)) * (Ψ_bd ^ 2 / (c_m / 2)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSnn i k), norm_div, norm_mul]
            refine mul_le_mul (hW.hShi i k) ?_ (by positivity) (by positivity)
            rw [sq]
            exact div_le_div₀ (by positivity)
              (mul_le_mul (hoff k i hki) (hoff i k hki.symm) (norm_nonneg _) hΨ_pos.le)
              (by positivity) (hdb.1 i)
        _ = ((Finset.univ.erase i).card : ℝ) * ((c₂ / (N : ℝ)) * (Ψ_bd ^ 2 / (c_m / 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((c₂ / (N : ℝ)) * (Ψ_bd ^ 2 / (c_m / 2))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
        _ = (2 * c₂ / c_m) * Ψ_bd ^ 2 := by field_simp [hNpos.ne', hcm_pos.ne']
    exact (norm_add_le _ _).trans (by dsimp only [C_rem]; linarith)
  have hQ (i : Fin N) :
      ‖rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x‖ ≤
        Real.sqrt C_im * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd := by
    have hsum_im : ∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        (minorResEntry (hermOfUpper x) z (insert i ∅) k k).im ≤
        (N : ℝ) * ((resolventTransform (semicircleReal 0 1) z).im +
          Φ_in + ((N : ℝ) * gridEta N ε η₀ b)⁻¹) := by
      refine (sum_im_minor_single_le (isHermitian_hermOfUpper x) hzb i).trans ?_
      have hs : ∑ k : Fin N, ((hermOfUpper x - z • 1)⁻¹ k k).im ≤
          (N : ℝ) * ((resolventTransform (semicircleReal 0 1) z).im + Φ_in) := by
        calc _ ≤ ∑ _k : Fin N, ((resolventTransform (semicircleReal 0 1) z).im + Φ_in) :=
              Finset.sum_le_sum fun k _ ↦ by
                simpa only [minorResEntry_empty] using (hgood.1 k).2.2
          _ = _ := by simp; ring
      have hinv : z.im⁻¹ = (N : ℝ) * ((N : ℝ) * gridEta N ε η₀ b)⁻¹ := by
        rw [gridPt_im]; field_simp [hNpos.ne', hηp.ne']
      linarith
    have h1 := hfl i hsum_im
    have hrad : (N : ℝ)⁻¹ + ((resolventTransform (semicircleReal 0 1) z).im + Φ_in +
        ((N : ℝ) * gridEta N ε η₀ b)⁻¹) / ((N : ℝ) * gridEta N ε η₀ b) ≤ C_im * Ψ_bd ^ 2 := by
      have h := hsc.2.2
      rw [gridPt_im] at h
      have heq : ((resolventTransform (semicircleReal 0 1) z).im + Φ_in +
          ((N : ℝ) * gridEta N ε η₀ b)⁻¹) / ((N : ℝ) * gridEta N ε η₀ b) =
          ((resolventTransform (semicircleReal 0 1) z).im + Φ_in) / ((N : ℝ) * gridEta N ε η₀ b) +
            ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ 2 := by
        rw [add_div, show ((N : ℝ) * gridEta N ε η₀ b)⁻¹ / ((N : ℝ) * gridEta N ε η₀ b) =
          ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ 2 by rw [div_eq_mul_inv, sq]]
      rw [heq, ← add_assoc]; exact h
    calc _ ≤ (N : ℝ) ^ (δ₁ / 2) * Real.sqrt (C_im * Ψ_bd ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad)
            (Real.rpow_nonneg hNpos.le _))
      _ = Real.sqrt C_im * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd := by
          rw [Real.sqrt_mul (by dsimp only [C_im]; positivity), Real.sqrt_sq hΨ_pos.le]; ring
  have hΨ_sq_le : Ψ_bd ^ 2 ≤ (N : ℝ) ^ (δ₁ / 2) * Ψ_bd := by
    nlinarith [sq_nonneg Ψ_bd]
  have hΥ (i : Fin N) :
      let G := (hermOfUpper x - z • 1)⁻¹
      ‖rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x +
          (S i i : ℂ) * G i i +
          ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (G k i * G i k / G i i)‖ ≤
        (Real.sqrt C_im + C_rem) * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd := by
    intro G
    rw [add_assoc]
    have hr := hrem i
    have hCrem_nn : 0 ≤ C_rem := by dsimp only [C_rem]; positivity
    calc _ ≤ ‖rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x‖ +
          ‖(S i i : ℂ) * G i i +
            ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (G k i * G i k / G i i)‖ := norm_add_le _ _
      _ ≤ Real.sqrt C_im * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd + C_rem * Ψ_bd ^ 2 := add_le_add (hQ i) hr
      _ ≤ Real.sqrt C_im * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd +
            C_rem * ((N : ℝ) ^ (δ₁ / 2) * Ψ_bd) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hΨ_sq_le hCrem_nn)
      _ = _ := by ring
  have hschur (i : Fin N) := inv_diag_eq_schur_fluct hW.hmean (fun q ↦ hW.hlp q 2) hzb i x
  have hU_raw := norm_sub_avg_le_of_schur hzb hW.hc₁ hW.hc₃ hcm_pos hm_ge hSsym hSnn hW.hSlo
    hW.hSrow hΥ hschur hN_schur (fun i ↦ (hdiag i).trans hΦ_le)
  have hU (i : Fin N) : ‖(hermOfUpper x - z • 1)⁻¹ i i - mN‖ ≤ C_u * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd := by
    refine (hU_raw i).trans ?_
    have hinvN : (8 * c₃ / α) / (N : ℝ) ≤
        (8 * c₃ / α) * c_m⁻¹ ^ 2 * ((N : ℝ) ^ (δ₁ / 2) * Ψ_bd) := by
      rw [div_eq_mul_inv _ (N : ℝ)]
      have h1 : (N : ℝ)⁻¹ ≤ c_m⁻¹ ^ 2 * ((N : ℝ) ^ (δ₁ / 2) * Ψ_bd) :=
        hsc.2.1.trans (mul_le_mul_of_nonneg_left hΨ_sq_le (sq_nonneg _))
      exact (mul_le_mul_of_nonneg_left h1 (by have := hW.hc₃; positivity)).trans_eq (by ring)
    have hEq : C_u * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd =
        (4 / α) * ((Real.sqrt C_im + C_rem) * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd) +
          (8 * c₃ / α) * c_m⁻¹ ^ 2 * ((N : ℝ) ^ (δ₁ / 2) * Ψ_bd) := by
      dsimp only [C_u]; ring
    linarith
  have hAvgΥ : ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
      (rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x +
        (S i i : ℂ) * (hermOfUpper x - z • 1)⁻¹ i i +
        ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) *
          ((hermOfUpper x - z • 1)⁻¹ k i * (hermOfUpper x - z • 1)⁻¹ i k /
            (hermOfUpper x - z • 1)⁻¹ i i))‖ ≤
      (1 + C_rem) * (N : ℝ) ^ δ₁ * Ψ_bd ^ 2 := by
    have hsplit : (N : ℂ)⁻¹ * ∑ i : Fin N,
        (rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x +
          (S i i : ℂ) * (hermOfUpper x - z • 1)⁻¹ i i +
          ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) *
            ((hermOfUpper x - z • 1)⁻¹ k i * (hermOfUpper x - z • 1)⁻¹ i k /
              (hermOfUpper x - z • 1)⁻¹ i i)) =
        ((N : ℂ)⁻¹ * ∑ i : Fin N,
          rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x) +
        ((N : ℂ)⁻¹ * ∑ i : Fin N,
          ((S i i : ℂ) * (hermOfUpper x - z • 1)⁻¹ i i +
            ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) *
              ((hermOfUpper x - z • 1)⁻¹ k i * (hermOfUpper x - z • 1)⁻¹ i k /
                (hermOfUpper x - z • 1)⁻¹ i i))) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hsplit]
    have havg_rem : ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
        ((S i i : ℂ) * (hermOfUpper x - z • 1)⁻¹ i i +
          ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) *
            ((hermOfUpper x - z • 1)⁻¹ k i * (hermOfUpper x - z • 1)⁻¹ i k /
              (hermOfUpper x - z • 1)⁻¹ i i))‖ ≤ C_rem * Ψ_bd ^ 2 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, _‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖_‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (C_rem * Ψ_bd ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrem i) (inv_nonneg.mpr hNpos.le)
        _ = C_rem * Ψ_bd ^ 2 := by simp [hNpos.ne']
    have hCrem_nn : 0 ≤ C_rem := by dsimp only [C_rem]; positivity
    have hrem_N : C_rem * Ψ_bd ^ 2 ≤ C_rem * (N : ℝ) ^ δ₁ * Ψ_bd ^ 2 := by
      have := le_mul_of_one_le_left (mul_nonneg hCrem_nn (sq_nonneg Ψ_bd)) hNδ1
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hres := norm_semicircleResidual_le_of_schur hW.hc₃ hcm_pos hSsym hW.hSrow hdb.1 hdb.2.1
    hdb.2.2.2.1 hdb.2.2.2.2.1 hU hAvgΥ hschur
  have hU_sq : (C_u * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd) ^ 2 = C_u ^ 2 * (N : ℝ) ^ δ₁ * Ψ_bd ^ 2 := by
    have h1 : ((N : ℝ) ^ (δ₁ / 2)) ^ 2 = (N : ℝ) ^ δ₁ := by
      rw [sq, ← Real.rpow_add hNpos]; congr 1; ring
    calc (C_u * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd) ^ 2 = C_u ^ 2 * ((N : ℝ) ^ (δ₁ / 2)) ^ 2 * Ψ_bd ^ 2 := by
          ring
      _ = C_u ^ 2 * (N : ℝ) ^ δ₁ * Ψ_bd ^ 2 := by rw [h1]
  have hc3_le : 4 * c₃ / (N : ℝ) ≤ 4 * c₃ * c_m⁻¹ ^ 2 * (N : ℝ) ^ δ₁ * Ψ_bd ^ 2 := by
    rw [div_eq_mul_inv]
    calc 4 * c₃ * (N : ℝ)⁻¹ ≤ 4 * c₃ * (c_m⁻¹ ^ 2 * Ψ_bd ^ 2) :=
          mul_le_mul_of_nonneg_left hsc.2.1 (by have := hW.hc₃; positivity)
      _ ≤ 4 * c₃ * (c_m⁻¹ ^ 2 * ((N : ℝ) ^ δ₁ * Ψ_bd ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (sq_nonneg _) hNδ1) (sq_nonneg _))
            (by have := hW.hc₃; positivity)
      _ = _ := by ring
  refine ⟨hoff, hU, hres.trans ?_⟩
  rw [hU_sq]
  have hEq : C_res * (N : ℝ) ^ δ₁ * Ψ_bd ^ 2 =
      2 * ((1 + C_rem) * (N : ℝ) ^ δ₁ * Ψ_bd ^ 2) +
        (4 / c_m ^ 2) * (C_u ^ 2 * (N : ℝ) ^ δ₁ * Ψ_bd ^ 2) +
        4 * c₃ * c_m⁻¹ ^ 2 * (N : ℝ) ^ δ₁ * Ψ_bd ^ 2 := by
    dsimp only [C_res]; ring
  linarith

/-- Deterministic vertical-line bootstrap propagation along fixed `Re z = gridE N E₀ a`. -/
theorem strong_step_on_line {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ) (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ₁ : 0 < δ₁) {x : UpperIdx N → ℂ} (a : Fin (gridKE N E₀ + 1))
    {Φ_in Ψ_bd : Fin (gridKEta N η₀ + 1) → ℝ}
    (hΦ_le : ∀ b, Φ_in b ≤ min ((1 + E₀ + max η₀ 4)⁻¹ / 4)
      (min c₁ (1 / 2) * (1 + E₀ + max η₀ 4)⁻¹ ^ 2 / 96))
    (hΨ_lo : ∀ b, (N : ℝ) ^ δ₁ * (localScale N (gridPt N ε E₀ η₀ a b) +
      Real.sqrt (Φ_in b / ((N : ℝ) * gridEta N ε η₀ b))) ≤ Ψ_bd b)
    (hΨ_mono : ∀ b : Fin (gridKEta N η₀), Ψ_bd b.castSucc ≤ Ψ_bd b.succ)
    (hΨ_le1 : ∀ b, Ψ_bd b ≤ 1)
    (hΨ_small :
      let η₁ := max η₀ 4
      let c_m := (1 + E₀ + η₁)⁻¹
      let α := min c₁ (1 / 2)
      let δ₀ := min (c_m / 4) (α * c_m ^ 2 / 96)
      let C_rem := 2 * c₂ * c_m⁻¹ ^ 2 + 2 * c₂ / c_m
      let C_u := (4 / α) * (Real.sqrt (c_m⁻¹ ^ 2 + 3) + C_rem) + (8 * c₃ / α) * c_m⁻¹ ^ 2
      ∀ b, (6 + C_u) * (N : ℝ) ^ δ₁ * Ψ_bd b ≤ δ₀)
    (hN_schur : (2 * min c₁ (1 / 2) + 2 * c₃) / (N : ℝ) ≤ min c₁ (1 / 2) / 4)
    (hN_sq : 2 * max η₀ 4 ≤ (N : ℝ) ^ 2)
    (hN_half :
      let η₁ := max η₀ 4
      let c_m := (1 + E₀ + η₁)⁻¹
      let α := min c₁ (1 / 2)
      let C_rem := 2 * c₂ * c_m⁻¹ ^ 2 + 2 * c₂ / c_m
      let C_u := (4 / α) * (Real.sqrt (c_m⁻¹ ^ 2 + 3) + C_rem) + (8 * c₃ / α) * c_m⁻¹ ^ 2
      max (2 * Real.sqrt 2) C_u ≤ (N : ℝ) ^ (δ₁ / 2))
    (hN_res :
      let η₁ := max η₀ 4
      let c_m := (1 + E₀ + η₁)⁻¹
      let α := min c₁ (1 / 2)
      let C_rem := 2 * c₂ * c_m⁻¹ ^ 2 + 2 * c₂ / c_m
      let C_u := (4 / α) * (Real.sqrt (c_m⁻¹ ^ 2 + 3) + C_rem) + (8 * c₃ / α) * c_m⁻¹ ^ 2
      2 * (1 + C_rem) + (4 / c_m ^ 2) * C_u ^ 2 + 4 * c₃ * c_m⁻¹ ^ 2 ≤ (N : ℝ) ^ δ₁)
    (hdiag : ∀ b (i : Fin N), ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
      resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ≤ Φ_in b)
    (hoff_in : ∀ b (i j : Fin N), i ≠ j →
      ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j‖ ≤ Φ_in b)
    (hlin : ∀ b (i j : Fin N), i ≠ j →
      (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b)
        (insert i (∅ : Finset (Fin N))) j j).im ≤
        (resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im + 2 * Φ_in b →
      ‖∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        hermOfUpper x i k *
          minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert i ∅) k j‖ ≤
        (N : ℝ) ^ (δ₁ / 2) * Real.sqrt
          (((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im + 2 * Φ_in b) /
            ((N : ℝ) * gridEta N ε η₀ b)))
    (hfl : ∀ b (i : Fin N),
      (∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert i ∅) k k).im) ≤
        (N : ℝ) * ((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im +
          Φ_in b + ((N : ℝ) * gridEta N ε η₀ b)⁻¹) →
      ‖rowColFluct μ i (fun y ↦
        (minorResEntry (hermOfUpper y) (gridPt N ε E₀ η₀ a b) ∅ i i)⁻¹) x‖ ≤
        (N : ℝ) ^ (δ₁ / 2) * Real.sqrt ((N : ℝ)⁻¹ +
          ((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im +
            Φ_in b + ((N : ℝ) * gridEta N ε η₀ b)⁻¹) / ((N : ℝ) * gridEta N ε η₀ b)))
    (havg : ∀ b, ‖(N : ℂ)⁻¹ * ∑ i : Fin N, rowColFluct μ i (fun y ↦
      (minorResEntry (hermOfUpper y) (gridPt N ε E₀ η₀ a b) ∅ i i)⁻¹) x‖ ≤
      (N : ℝ) ^ δ₁ * (Ψ_bd b) ^ 2) :
    ∀ b : Fin (gridKEta N η₀ + 1),
      let z := gridPt N ε E₀ η₀ a b
      let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - z • 1)⁻¹ i i
      let r : ℝ := (N : ℝ) ^ (2 * δ₁) * (Ψ_bd b) ^ 2
      (∀ i j : Fin N, i ≠ j → ‖(hermOfUpper x - z • 1)⁻¹ i j‖ ≤ Ψ_bd b) ∧
      (∀ i : Fin N, ‖(hermOfUpper x - z • 1)⁻¹ i i - mN‖ ≤ (N : ℝ) ^ δ₁ * Ψ_bd b) ∧
      (4 * Real.sqrt r ≤ ‖semicircleStabilityDenom 0 1 z‖ →
        ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
          2 * r / ‖semicircleStabilityDenom 0 1 z‖) ∧
      (‖semicircleStabilityDenom 0 1 z‖ < 4 * Real.sqrt r →
        ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt r) ∧
      ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt r := by
  set η₁ : ℝ := max η₀ 4
  set c_m : ℝ := (1 + E₀ + η₁)⁻¹
  set α : ℝ := min c₁ (1 / 2)
  set δ₀ : ℝ := min (c_m / 4) (α * c_m ^ 2 / 96)
  set C_rem : ℝ := 2 * c₂ * c_m⁻¹ ^ 2 + 2 * c₂ / c_m
  set C_u : ℝ := (4 / α) * (Real.sqrt (c_m⁻¹ ^ 2 + 3) + C_rem) + (8 * c₃ / α) * c_m⁻¹ ^ 2
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hη₁_ge4 : 4 ≤ η₁ := le_max_right η₀ 4
  have hcm_pos : 0 < c_m := inv_pos.mpr (by linarith)
  have hα_pos : 0 < α := lt_min hW.hc₁ (by norm_num)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hW.hc₁ hW.hc₁₂
  have hCu_nn : 0 ≤ C_u := by dsimp only [C_u, C_rem]; have := hW.hc₃; positivity
  let E := gridE N E₀ a
  let η : Fin (gridKEta N η₀ + 1) → ℝ := gridEta N ε η₀
  let zf (b : Fin (gridKEta N η₀ + 1)) : ℂ := gridPt N ε E₀ η₀ a b
  have hzf_eq (b : Fin (gridKEta N η₀ + 1)) : (E : ℂ) + (η b : ℂ) * Complex.I = zf b := rfl
  let mN (b : Fin (gridKEta N η₀ + 1)) : ℂ :=
    (N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - zf b • 1)⁻¹ i i
  let Λ_d (b : Fin (gridKEta N η₀ + 1)) : ℝ :=
    (Finset.univ.image fun i : Fin N ↦
      ‖(hermOfUpper x - zf b • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) (zf b)‖).max'
        (Finset.univ_nonempty.image _)
  let U_inf (b : Fin (gridKEta N η₀ + 1)) : ℝ :=
    (Finset.univ.image fun i : Fin N ↦ ‖(hermOfUpper x - zf b • 1)⁻¹ i i - mN b‖).max'
      (Finset.univ_nonempty.image _)
  let ρ (b : Fin (gridKEta N η₀ + 1)) : ℝ := C_u * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd b
  let r (b : Fin (gridKEta N η₀ + 1)) : ℝ := (N : ℝ) ^ (2 * δ₁) * (Ψ_bd b) ^ 2
  let Δ : ℝ := 2 * ((N : ℝ) ^ 3)⁻¹
  have hΛ_pt (b : Fin (gridKEta N η₀ + 1)) (i : Fin N) :
      ‖(hermOfUpper x - zf b • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) (zf b)‖ ≤
        Λ_d b := by
    dsimp only [Λ_d]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem
      (fun k : Fin N ↦
        ‖(hermOfUpper x - zf b • 1)⁻¹ k k - resolventTransform (semicircleReal 0 1) (zf b)‖)
      (Finset.mem_univ i))
  have hU_pt (b : Fin (gridKEta N η₀ + 1)) (i : Fin N) :
      ‖(hermOfUpper x - zf b • 1)⁻¹ i i - mN b‖ ≤ U_inf b := by
    dsimp only [U_inf]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem
      (fun k : Fin N ↦ ‖(hermOfUpper x - zf b • 1)⁻¹ k k - mN b‖) (Finset.mem_univ i))
  have hΨ_pos (b : Fin (gridKEta N η₀ + 1)) : 0 < Ψ_bd b := by
    have hΦ_nn : 0 ≤ Φ_in b := (norm_nonneg _).trans (hdiag b ⟨0, NeZero.pos N⟩)
    have hsc := scale_sq_bound hN1 hE₀ hε hδ₁ a b hΦ_nn (hΨ_lo b)
    exact lt_of_lt_of_le
      (localScale_pos (NeZero.pos N) (by rw [gridPt_im]; exact gridEta_pos hN1 hε b)) hsc.1
  have hsqrt_r (b : Fin (gridKEta N η₀ + 1)) : Real.sqrt (r b) = (N : ℝ) ^ δ₁ * Ψ_bd b := by
    dsimp only [r]
    rw [Real.sqrt_mul (Real.rpow_nonneg hNpos.le _), Real.sqrt_sq (hΨ_pos b).le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
    congr 2; ring
  have hstep (b : Fin (gridKEta N η₀ + 1)) :=
    strong_step_schur_point hW hE₀ hε hδ₁ a b (hΦ_le b) (hΨ_lo b) (hΨ_le1 b) hN_schur
      (le_trans (le_max_left _ _) hN_half) (hdiag b) (hoff_in b) (hlin b) (hfl b) (havg b)
  have hres_le (b : Fin (gridKEta N η₀ + 1)) : ‖semicircleResidual 0 1 (zf b) (mN b)‖ ≤ r b := by
    refine (hstep b).2.2.trans ?_
    calc _ ≤ (N : ℝ) ^ δ₁ * (N : ℝ) ^ δ₁ * (Ψ_bd b) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hN_res (Real.rpow_nonneg hNpos.le _)) (sq_nonneg _)
      _ = r b := by dsimp only [r]; rw [← Real.rpow_add hNpos]; congr 2; ring
  have hbase_Λ : Λ_d 0 ≤ δ₀ := Finset.max'_le _ _ _ fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact (hdiag 0 i).trans (hΦ_le 0)
  have hbase_m : ‖mN 0 - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η 0 : ℂ) * I)‖ ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η 0 : ℂ) * I)‖ / 2 := by
    rw [hzf_eq]
    have hz0 : 0 < (zf 0).im := by rw [gridPt_im]; exact gridEta_pos hN1 hε 0
    have hm0_le : ‖mN 0 - resolventTransform (semicircleReal 0 1) (zf 0)‖ ≤ δ₀ := by
      have havg_eq : mN 0 - resolventTransform (semicircleReal 0 1) (zf 0) =
          (N : ℂ)⁻¹ * ∑ i : Fin N, ((hermOfUpper x - zf 0 • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) (zf 0)) := by
        dsimp only [mN]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
          one_mul]
      rw [havg_eq, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, _‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖_‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, δ₀ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hdiag 0 i).trans (hΦ_le 0))
              (inv_nonneg.mpr hNpos.le)
        _ = δ₀ := by simp [hNpos.ne']
    have hD_ge : (4 : ℝ) ≤ ‖semicircleStabilityDenom 0 1 (zf 0)‖ := by
      have him_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) (zf 0)).im :=
        (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz0).le
      have h1 := im_le_im_semicircleStabilityDenom_add (a := 0) (v := 1) hz0 him_nn
      simp only [sub_self, mul_zero, add_zero] at h1
      have h2 : (4 : ℝ) ≤ (zf 0).im := by rw [gridPt_im, gridEta_zero]; exact hη₁_ge4
      exact h2.trans (h1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _)))
    have hcm_lt1 : c_m < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    have hδ₀_le : δ₀ ≤ c_m / 4 := min_le_left _ _
    linarith
  have hdich := vertical_grid_continuity_dichotomy (K := gridKEta N η₀) (E := E) (δ₀ := δ₀)
    (Δ := Δ) (η := η) (r := r) (ρ := ρ) (Λ_d := Λ_d) (U_inf := U_inf) (mN := mN)
    (fun b ↦ gridEta_pos hN1 hε b)
    (fun b ↦ gridEta_antitone hN1 hε b)
    (fun b ↦ by
      dsimp only [r]
      exact mul_pos (Real.rpow_pos_of_pos hNpos _) (sq_pos_of_pos (hΨ_pos b)))
    (fun b ↦ by
      dsimp only [r]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hΨ_pos b.castSucc).le (hΨ_mono b) 2) (Real.rpow_nonneg hNpos.le _))
    (fun b ↦ by
      rw [hsqrt_r b]
      have hΦ_nn : 0 ≤ Φ_in b := (norm_nonneg _).trans (hdiag b ⟨0, NeZero.pos N⟩)
      have hsc := scale_sq_bound hN1 hE₀ hε hδ₁ a b hΦ_nn (hΨ_lo b)
      have hηp := gridEta_pos hN1 hε b
      have hinv1 : ((N : ℝ) * η₁)⁻¹ ≤ Ψ_bd b := by
        have h1 : ((N : ℝ) * η₁)⁻¹ ≤ ((N : ℝ) * η b)⁻¹ :=
          inv_anti₀ (mul_pos hNpos hηp)
            (mul_le_mul_of_nonneg_left (gridEta_bounds hN1 hε b).2 hNpos.le)
        have h2 : ((N : ℝ) * η b)⁻¹ ≤ localScale N (zf b) := by
          rw [localScale_def, gridPt_im]
          linarith [Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) (zf b)).im /
            ((N : ℝ) * η b))]
        exact (h1.trans h2).trans hsc.1
      have hΔ_le : Δ ≤ ((N : ℝ) * η₁)⁻¹ := by
        dsimp only [Δ]
        rw [mul_inv_le_iff₀ (pow_pos hNpos 3), inv_mul_eq_div,
          le_div_iff₀ (mul_pos hNpos (by linarith))]
        have : (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) ^ 2 := by ring
        nlinarith
      exact hΔ_le.trans (hinv1.trans
        (le_mul_of_one_le_left (hΨ_pos b).le (Real.one_le_rpow hN_cast1 hδ₁.le))))
    (fun b ↦ by
      rw [hsqrt_r b]
      have hρ_le : ρ b ≤ C_u * (N : ℝ) ^ δ₁ * Ψ_bd b := by
        dsimp only [ρ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith)) hCu_nn) (hΨ_pos b).le
      linarith [hΨ_small b])
    (fun b ↦ by
      rw [hzf_eq]
      exact Finset.max'_le _ _ _ fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        have htri := norm_add_le ((hermOfUpper x - zf b • 1)⁻¹ i i - mN b)
          (mN b - resolventTransform (semicircleReal 0 1) (zf b))
        simp only [sub_add_sub_cancel] at htri
        exact htri.trans (add_le_add (hU_pt b i) le_rfl))
    (fun b ↦ Finset.max'_le _ _ _ fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      have hG := norm_inv_sub_smul_one_apply_sub_le (isHermitian_hermOfUpper x)
        (z := zf b.succ) (w := zf b.castSucc)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.succ)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.castSucc) i i
      have hm := norm_semicircle_sub_le (z := zf b.castSucc) (z' := zf b.succ)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.castSucc)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.succ)
      rw [mul_comm (zf b.castSucc).im] at hm
      have hstep_g := gridPt_step_div_im_le hN1 hε a b
      have htri1 := norm_add_le
        ((hermOfUpper x - zf b.succ • 1)⁻¹ i i - (hermOfUpper x - zf b.castSucc • 1)⁻¹ i i)
        ((hermOfUpper x - zf b.castSucc • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) (zf b.castSucc))
      have htri2 := norm_sub_le
        ((hermOfUpper x - zf b.succ • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) (zf b.castSucc))
        (resolventTransform (semicircleReal 0 1) (zf b.succ) -
          resolventTransform (semicircleReal 0 1) (zf b.castSucc))
      simp only [sub_add_sub_cancel, sub_sub_sub_cancel_right] at htri1 htri2
      have hΛ := hΛ_pt b.castSucc i
      dsimp only [Δ]; linarith)
    (fun b ↦ by
      rw [hzf_eq, hzf_eq]
      have hG := norm_avg_inv_sub_smul_one_sub_le (isHermitian_hermOfUpper x)
        (z := zf b.succ) (w := zf b.castSucc)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.succ)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.castSucc)
      have hm := norm_semicircle_sub_le (z := zf b.castSucc) (z' := zf b.succ)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.castSucc)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.succ)
      rw [mul_comm (zf b.castSucc).im] at hm
      have hstep_g := gridPt_step_div_im_le hN1 hε a b
      have htri1 := norm_add_le (mN b.succ - mN b.castSucc)
        (mN b.castSucc - resolventTransform (semicircleReal 0 1) (zf b.castSucc))
      have htri2 := norm_sub_le
        (mN b.succ - resolventTransform (semicircleReal 0 1) (zf b.castSucc))
        (resolventTransform (semicircleReal 0 1) (zf b.succ) -
          resolventTransform (semicircleReal 0 1) (zf b.castSucc))
      simp only [sub_add_sub_cancel, sub_sub_sub_cancel_right] at htri1 htri2
      dsimp only [Δ]; linarith)
    (fun b _ ↦ by
      rw [hzf_eq]
      exact ⟨Finset.max'_le _ _ _ fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (hstep b).2.1 i, hres_le b⟩)
    hbase_Λ hbase_m
  intro b
  obtain ⟨_, hUb, hbig, hsm, hfive⟩ := hdich b
  rw [hzf_eq] at hbig hsm hfive
  refine ⟨(hstep b).1, fun i ↦ ?_, hbig, hsm, hfive⟩
  have h1 : ‖(hermOfUpper x - zf b • 1)⁻¹ i i - mN b‖ ≤ ρ b := (hU_pt b i).trans hUb
  refine h1.trans ?_
  dsimp only [ρ]
  calc C_u * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd b
      ≤ (N : ℝ) ^ (δ₁ / 2) * (N : ℝ) ^ (δ₁ / 2) * Ψ_bd b :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) hN_half)
            (Real.rpow_nonneg hNpos.le _)) (hΨ_pos b).le
    _ = (N : ℝ) ^ δ₁ * Ψ_bd b := by rw [← Real.rpow_add hNpos]; congr 2; ring


end BootstrapStep

end ProbabilityTheory
end
