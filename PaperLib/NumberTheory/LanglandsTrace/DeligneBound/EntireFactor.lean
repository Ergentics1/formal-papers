module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.NuclearSpectral
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Factorization and Vanishing Order of p-adic Entire Power Series

This module develops linear factorization and vanishing orders for `p`-adic entire power series
over `ℂ_[p]` at nonzero points `z ≠ 0`.

## Main Results

- `Dwork.exists_entire_div_oneSubInvX`: division of an entire `p`-adic power series by
  `1 - z⁻¹ X` at any zero `z ≠ 0`.
- `Dwork.exists_vanishingOrder`: existence of a maximal vanishing order `m` and nonvanishing
  entire quotient for an entire `p`-adic power series with `g 0 = 1` at `z ≠ 0`.
- `Dwork.vanishingOrder_unique`: uniqueness of the vanishing order at `z ≠ 0`.
- `Dwork.vanishingOrder_lt_of_poly_mul_eq`: strict order-of-vanishing increase at `q * z₀` over
  `z₀` when `P(T) * F(q T) = Q(T) * F(T)` with `P(z₀) ≠ 0` and `Q(z₀) = 0`.
-/

@[expose] public section

open Filter Topology

namespace Dwork

variable {p : ℕ} [Fact p.Prime]

section EntireVanishingOrder

/-- The linear factor `1 - z⁻¹ * X` in `PowerSeries ℂ_[p]`. -/
noncomputable def oneSubInvX (z : ℂ_[p]) : PowerSeries ℂ_[p] :=
  1 - PowerSeries.C z⁻¹ * PowerSeries.X

@[simp]
lemma coeff_oneSubInvX_zero (z : ℂ_[p]) : PowerSeries.coeff 0 (oneSubInvX z) = 1 := by
  simp [oneSubInvX, PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
lemma coeff_oneSubInvX_one (z : ℂ_[p]) : PowerSeries.coeff 1 (oneSubInvX z) = -z⁻¹ := by
  simp [oneSubInvX]

lemma coeff_oneSubInvX_of_two_le (z : ℂ_[p]) {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (oneSubInvX z) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      simp [oneSubInvX]

lemma coeff_oneSubInvX_mul_zero (z : ℂ_[p]) (f : PowerSeries ℂ_[p]) :
    PowerSeries.coeff 0 (oneSubInvX z * f) = PowerSeries.coeff 0 f := by
  simp [oneSubInvX, PowerSeries.coeff_zero_eq_constantCoeff]

lemma coeff_oneSubInvX_mul_succ (z : ℂ_[p]) (f : PowerSeries ℂ_[p]) (n : ℕ) :
    PowerSeries.coeff (n + 1) (oneSubInvX z * f) =
      PowerSeries.coeff (n + 1) f - z⁻¹ * PowerSeries.coeff n f := by
  rw [oneSubInvX, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul]

lemma oneSubInvX_ne_zero (z : ℂ_[p]) : oneSubInvX z ≠ 0 := by
  intro h
  have h0 := congrArg (PowerSeries.coeff 0) h
  rw [coeff_oneSubInvX_zero, map_zero] at h0
  exact one_ne_zero h0

@[simp]
lemma derivative_oneSubInvX (z : ℂ_[p]) :
    PowerSeries.derivative (oneSubInvX z) = -PowerSeries.C z⁻¹ := by
  rw [oneSubInvX, map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul,
    mul_zero, add_zero, mul_one]

lemma isPadicEntire_coeff_oneSubInvX (z : ℂ_[p]) :
    IsPadicEntire p (fun n => PowerSeries.coeff n (oneSubInvX z)) := by
  intro R hR
  refine ⟨max 1 (‖z⁻¹‖ * R), le_max_of_le_left zero_le_one, fun n => ?_⟩
  dsimp only
  rcases n with _ | _ | k
  · simp [coeff_oneSubInvX_zero]
  · simp only [Nat.zero_add, coeff_oneSubInvX_one, norm_neg, pow_one]
    exact le_max_right _ _
  · rw [coeff_oneSubInvX_of_two_le z (by omega), norm_zero, zero_mul]
    exact le_max_of_le_left zero_le_one

lemma evalEntire_coeff_oneSubInvX {z : ℂ_[p]} (hz : z ≠ 0) :
    evalEntire (fun n => PowerSeries.coeff n (oneSubInvX z)) z = 0 := by
  rw [evalEntire_def]
  have hsupp : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) →
      PowerSeries.coeff n (oneSubInvX z) * z ^ n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [coeff_oneSubInvX_of_two_le z (by omega), zero_mul]
  rw [tsum_eq_sum hsupp]
  simp [coeff_oneSubInvX_zero, coeff_oneSubInvX_one, inv_mul_cancel₀ hz]

lemma isPadicEntire_coeff_oneSubInvX_pow (z : ℂ_[p]) (m : ℕ) :
    IsPadicEntire p (fun n => PowerSeries.coeff n (oneSubInvX z ^ m)) := by
  induction m with
  | zero =>
    intro R _
    refine ⟨1, zero_le_one, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ k => simp [PowerSeries.coeff_one]
  | succ m ih =>
    rw [pow_succ']
    have hmul := (isPadicEntire_coeff_oneSubInvX z).mul ih
    have hmk1 : PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z)) = oneSubInvX z := by
      ext n; rw [PowerSeries.coeff_mk]
    have hmk2 : PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z ^ m)) =
        oneSubInvX z ^ m := by
      ext n; rw [PowerSeries.coeff_mk]
    simpa only [hmk1, hmk2] using hmul

lemma evalEntire_coeff_oneSubInvX_pow_succ {z : ℂ_[p]} (hz : z ≠ 0) (m : ℕ) :
    evalEntire (fun n => PowerSeries.coeff n (oneSubInvX z ^ (m + 1))) z = 0 := by
  rw [pow_succ']
  have hmk1 : PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z)) = oneSubInvX z := by
    ext n; rw [PowerSeries.coeff_mk]
  have hmk2 : PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z ^ m)) =
      oneSubInvX z ^ m := by
    ext n; rw [PowerSeries.coeff_mk]
  have heq : (fun n => PowerSeries.coeff n (oneSubInvX z * oneSubInvX z ^ m)) =
      (fun n => PowerSeries.coeff n
        (PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z)) *
          PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z ^ m)))) := by
    ext n; rw [hmk1, hmk2]
  rw [heq, evalEntire_mul (isPadicEntire_coeff_oneSubInvX z)
    (isPadicEntire_coeff_oneSubInvX_pow z m) z, evalEntire_coeff_oneSubInvX hz, zero_mul]

lemma isPadicEntire_rescale {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g) (q : ℂ_[p]) :
    IsPadicEntire p (fun n => q ^ n * g n) := by
  intro R hR
  by_cases hq : q = 0
  · refine ⟨‖g 0‖, norm_nonneg _, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ k => simp [hq]
  · have hqR : 0 < ‖q‖ * R := mul_pos (norm_pos_iff.mpr hq) hR
    obtain ⟨C, hCnn, hC⟩ := hg (‖q‖ * R) hqR
    refine ⟨C, hCnn, fun n => ?_⟩
    dsimp only
    rw [norm_mul, norm_pow, mul_right_comm, ← mul_pow, mul_comm]
    exact hC n

lemma evalEntire_rescale {g : ℕ → ℂ_[p]} (q z : ℂ_[p]) :
    evalEntire (fun n => q ^ n * g n) z = evalEntire g (q * z) := by
  rw [evalEntire_def, evalEntire_def]
  refine tsum_congr fun n => ?_
  rw [mul_pow]; ring

lemma isPadicEntire_poly (P : Polynomial ℂ_[p]) :
    IsPadicEntire p (fun n => PowerSeries.coeff n P.toPowerSeries) := by
  intro R hR
  let s : Finset ℕ := Finset.range (P.natDegree + 1)
  let B : ℝ := ∑ k ∈ s, ‖P.coeff k‖ * R ^ k
  refine ⟨B, Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _),
    fun n => ?_⟩
  dsimp only
  rw [Polynomial.coeff_coe]
  by_cases hn : n ∈ s
  · exact Finset.single_le_sum (f := fun k => ‖P.coeff k‖ * R ^ k)
      (fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)) hn
  · have hgt : P.natDegree < n := by
      simp only [s, Finset.mem_range, not_lt] at hn; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, norm_zero, zero_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)

lemma evalEntire_poly (P : Polynomial ℂ_[p]) (z : ℂ_[p]) :
    evalEntire (fun n => PowerSeries.coeff n P.toPowerSeries) z = P.eval z := by
  rw [evalEntire_def]
  have hsupp : ∀ n : ℕ, n ∉ Finset.range (P.natDegree + 1) →
      PowerSeries.coeff n P.toPowerSeries * z ^ n = 0 := by
    intro n hn
    have hgt : P.natDegree < n := by simp only [Finset.mem_range, not_lt] at hn; omega
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  rw [tsum_eq_sum hsupp, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_coe]

/-- Division of an entire `p`-adic power series by `1 - z⁻¹ X` at any zero `z ≠ 0`. -/
lemma exists_entire_div_oneSubInvX {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g)
    {z : ℂ_[p]} (hz : z ≠ 0) (hzero : evalEntire g z = 0) :
    ∃ d : ℕ → ℂ_[p], IsPadicEntire p d ∧
      PowerSeries.mk g = oneSubInvX z * PowerSeries.mk d := by
  have hsumm : ∀ n : ℕ, Summable (fun k : ℕ => g (n + 1 + k) * z ^ (k + 1)) := by
    intro n
    let R : ℝ := 2 * ‖z‖ + 1
    have hRpos : 0 < R := by positivity
    obtain ⟨C, hCnn, hC⟩ := hg R hRpos
    have hratio : ‖z‖ / R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hRpos (by norm_num : (0 : ℝ) < 2)]
      linarith [norm_nonneg z]
    have hgeom : Summable (fun k : ℕ => (C / R ^ n) * ((1 : ℝ) / 2) ^ (k + 1)) := by
      have h0 : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      have h1 : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1)) :=
        (h0.mul_right ((1 : ℝ) / 2)).congr fun k => (pow_succ _ _).symm
      exact h1.mul_left (C / R ^ n)
    refine Summable.of_norm_bounded hgeom fun k => ?_
    have hbound := hC (n + 1 + k)
    have hRpow : 0 < R ^ (n + 1 + k) := pow_pos hRpos _
    have hgn : ‖g (n + 1 + k)‖ ≤ C / R ^ (n + 1 + k) := (le_div_iff₀ hRpow).mpr hbound
    rw [norm_mul, norm_pow]
    calc
      ‖g (n + 1 + k)‖ * ‖z‖ ^ (k + 1)
          ≤ (C / R ^ (n + 1 + k)) * ‖z‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hgn (pow_nonneg (norm_nonneg z) _)
      _ = (C / R ^ n) * (‖z‖ / R) ^ (k + 1) := by
            have hpow : R ^ (n + 1 + k) = R ^ n * R ^ (k + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow, div_pow]; field_simp [hRpos.ne']
      _ ≤ (C / R ^ n) * (1 / 2 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg (norm_nonneg z) hRpos.le) hratio _)
              (div_nonneg hCnn (pow_nonneg hRpos.le n))
  let d : ℕ → ℂ_[p] := fun n => -∑' k : ℕ, g (n + 1 + k) * z ^ (k + 1)
  have hd_ent : IsPadicEntire p d := by
    intro R hR
    let R₁ : ℝ := max R (‖z‖ + 1)
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR (le_max_left _ _)
    have hR_le : R ≤ R₁ := le_max_left _ _
    have hz_le : ‖z‖ ≤ R₁ := le_trans (by linarith) (le_max_right R _)
    obtain ⟨C, hCnn, hC⟩ := hg R₁ hR₁_pos
    refine ⟨C, hCnn, fun n => ?_⟩
    have hts : ‖d n‖ ≤ C / R₁ ^ n := by
      simp only [d, norm_neg]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
        (div_nonneg hCnn (pow_nonneg hR₁_pos.le n)) fun k => ?_
      rw [le_div_iff₀ (pow_pos hR₁_pos n), norm_mul, norm_pow]
      calc
        ‖g (n + 1 + k)‖ * ‖z‖ ^ (k + 1) * R₁ ^ n
            ≤ ‖g (n + 1 + k)‖ * R₁ ^ (k + 1) * R₁ ^ n := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg z) hz_le _) (norm_nonneg _))
                (pow_nonneg hR₁_pos.le n)
        _ = ‖g (n + 1 + k)‖ * R₁ ^ (n + 1 + k) := by
              rw [mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ C := hC (n + 1 + k)
    calc
      ‖d n‖ * R ^ n ≤ (C / R₁ ^ n) * R₁ ^ n :=
        mul_le_mul hts (pow_le_pow_left₀ hR.le hR_le n) (pow_nonneg hR.le n)
          (div_nonneg hCnn (pow_nonneg hR₁_pos.le n))
      _ = C := div_mul_cancel₀ C (pow_ne_zero n hR₁_pos.ne')
  refine ⟨d, hd_ent, ?_⟩
  ext n
  cases n with
  | zero =>
    rw [coeff_oneSubInvX_mul_zero, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hsplit := (hg.summable_eval z).tsum_eq_zero_add
    rw [← evalEntire_def, hzero, pow_zero, mul_one] at hsplit
    have hshift : (∑' k : ℕ, g (0 + 1 + k) * z ^ (k + 1)) =
        ∑' k : ℕ, g (k + 1) * z ^ (k + 1) :=
      tsum_congr fun k => by simp only [zero_add, add_comm 1 k]
    simp only [d, hshift]
    exact eq_neg_of_add_eq_zero_left hsplit.symm
  | succ n =>
    rw [coeff_oneSubInvX_mul_succ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hpeel := (hsumm n).tsum_eq_zero_add
    have hshift : (∑' k : ℕ, g (n + 1 + (k + 1)) * z ^ (k + 1 + 1)) =
        z * ∑' k : ℕ, g (n + 1 + 1 + k) * z ^ (k + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hi : n + 1 + (k + 1) = n + 1 + 1 + k := by omega
      rw [hi, pow_succ']; ring
    simp only [d]
    rw [hpeel, hshift, add_zero, pow_one]
    have hc1 : z⁻¹ * (g (n + 1) * z) = g (n + 1) := by
      rw [mul_left_comm, inv_mul_cancel₀ hz, mul_one]
    have hc2 : z⁻¹ * (z * ∑' k : ℕ, g (n + 1 + 1 + k) * z ^ (k + 1)) =
        ∑' k : ℕ, g (n + 1 + 1 + k) * z ^ (k + 1) := by
      rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    rw [mul_neg, mul_add, hc1, hc2]
    ring

/-- View an entire `p`-adic coefficient sequence as a `TateDisk p r` element on any radius `r`. -/
def IsPadicEntire.toTateDisk {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g) (r : PosReal) :
    TateDisk p r :=
  TateDisk.ofFun g <| by
    obtain ⟨C, hCnn, hC⟩ := hg (2 * r.1) (mul_pos (by norm_num) r.2)
    refine squeeze_zero (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg r.2.le k))
      (fun k => ?_)
      (show Tendsto (fun k : ℕ => C * (1 / 2 : ℝ) ^ k) atTop (nhds 0) by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul C)
    have h1 := hC k
    rw [mul_pow] at h1
    calc
      ‖g k‖ * r.1 ^ k = (‖g k‖ * (2 ^ k * r.1 ^ k)) * (1 / 2 : ℝ) ^ k := by
        rw [one_div, inv_pow]; field_simp
      _ ≤ C * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)

@[simp]
lemma IsPadicEntire.toTateDisk_coeff {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g) (r : PosReal)
    (k : ℕ) : (hg.toTateDisk r).coeff k = g k :=
  rfl

lemma IsPadicEntire.toPowerSeries_toTateDisk {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g)
    (r : PosReal) : TateDisk.toPowerSeries (hg.toTateDisk r) = PowerSeries.mk g := by
  ext k; rfl

lemma norm_oneSubInvX_tateDisk {z : ℂ_[p]} (hz : z ≠ 0) :
    let r : PosReal := ⟨2 * ‖z‖, mul_pos (by norm_num) (norm_pos_iff.mpr hz)⟩
    ‖(1 - z⁻¹ • TateDisk.T : TateDisk p r)‖ = 2 := by
  intro r
  let f : TateDisk p r := 1 - z⁻¹ • TateDisk.T
  have hf0 : f.coeff 0 = 1 := by
    change (1 : TateDisk p r).coeff 0 - z⁻¹ * (TateDisk.T : TateDisk p r).coeff 0 = 1
    simp [TateDisk.coeff_one, TateDisk.coeff_T]
  have hf1 : f.coeff 1 = -z⁻¹ := by
    change (1 : TateDisk p r).coeff 1 - z⁻¹ * (TateDisk.T : TateDisk p r).coeff 1 = -z⁻¹
    simp [TateDisk.coeff_one, TateDisk.coeff_T]
  have hf_ge : ∀ k : ℕ, 2 ≤ k → f.coeff k = 0 := by
    intro k hk
    change (1 : TateDisk p r).coeff k - z⁻¹ * (TateDisk.T : TateDisk p r).coeff k = 0
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simp [TateDisk.coeff_one, TateDisk.coeff_T, h0, h1]
  refine le_antisymm ?_ ?_
  · refine (TateDisk.norm_le_iff (by norm_num)).mpr fun k => ?_
    rcases k with _ | _ | k
    · rw [hf0, norm_one, pow_zero, mul_one]; norm_num
    · rw [hf1, norm_neg, norm_inv, pow_one]
      have : ‖z‖⁻¹ * (2 * ‖z‖) = 2 := by field_simp [(norm_pos_iff.mpr hz).ne']
      exact le_of_eq this
    · rw [hf_ge (k + 2) (by omega), norm_zero, zero_mul]; norm_num
  · have h1 := TateDisk.term_le_norm f 1
    rw [hf1, norm_neg, norm_inv, pow_one] at h1
    have h2 : ‖z‖⁻¹ * (2 * ‖z‖) = 2 := by field_simp [(norm_pos_iff.mpr hz).ne']
    exact h2.symm.le.trans h1

lemma pow_two_le_norm_of_oneSubInvX_pow_mul {g h : ℕ → ℂ_[p]}
    (hg : IsPadicEntire p g) (hh : IsPadicEntire p h) (hh0 : h 0 = 1)
    {z : ℂ_[p]} (hz : z ≠ 0) {m : ℕ}
    (heq : PowerSeries.mk g = oneSubInvX z ^ m * PowerSeries.mk h) :
    (2 : ℝ) ^ m ≤
      ‖hg.toTateDisk ⟨2 * ‖z‖, mul_pos (by norm_num) (norm_pos_iff.mpr hz)⟩‖ := by
  let r : PosReal := ⟨2 * ‖z‖, mul_pos (by norm_num) (norm_pos_iff.mpr hz)⟩
  let lin : TateDisk p r := 1 - z⁻¹ • TateDisk.T
  have hps_lin : TateDisk.toPowerSeries lin = oneSubInvX z := by
    ext k
    have hck : PowerSeries.coeff k (TateDisk.toPowerSeries lin) = lin.coeff k :=
      PowerSeries.coeff_mk k lin.coeff
    rw [hck]
    rcases k with _ | _ | k
    · rw [coeff_oneSubInvX_zero]
      change (1 : TateDisk p r).coeff 0 - z⁻¹ * (TateDisk.T : TateDisk p r).coeff 0 = 1
      simp [TateDisk.coeff_one, TateDisk.coeff_T]
    · rw [coeff_oneSubInvX_one]
      change (1 : TateDisk p r).coeff 1 - z⁻¹ * (TateDisk.T : TateDisk p r).coeff 1 = -z⁻¹
      simp [TateDisk.coeff_one, TateDisk.coeff_T]
    · rw [coeff_oneSubInvX_of_two_le z (by omega)]
      change (1 : TateDisk p r).coeff (k + 2) -
        z⁻¹ * (TateDisk.T : TateDisk p r).coeff (k + 2) = 0
      simp [TateDisk.coeff_one, TateDisk.coeff_T]
  have htd_eq : hg.toTateDisk r = lin ^ m * hh.toTateDisk r := by
    apply TateDisk.toPowerSeries_injective
    rw [map_mul, map_pow, hps_lin, hg.toPowerSeries_toTateDisk, hh.toPowerSeries_toTateDisk, heq]
  have hnorm_pow : ∀ k : ℕ, ‖lin ^ k‖ = ‖lin‖ ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      have h1 : ‖(1 : TateDisk p r)‖ ≤ 1 := (TateDisk.norm_le_iff zero_le_one).mpr fun n => by
        cases n with
        | zero => simp [TateDisk.coeff_one]
        | succ m => simp [TateDisk.coeff_one]
      have h2 : (1 : ℝ) ≤ ‖(1 : TateDisk p r)‖ := by
        have ht := TateDisk.term_le_norm (1 : TateDisk p r) 0
        rw [TateDisk.coeff_one, ite_eq_left rfl, norm_one, pow_zero, mul_one] at ht
        exact ht
      exact le_antisymm h1 h2
    | succ k ih => rw [pow_succ, pow_succ, TateDisk.norm_mul_eq, ih]
  have hh_ge : (1 : ℝ) ≤ ‖hh.toTateDisk r‖ := by
    have ht := TateDisk.term_le_norm (hh.toTateDisk r) 0
    rw [hh.toTateDisk_coeff, hh0, norm_one, pow_zero, mul_one] at ht
    exact ht
  rw [htd_eq, TateDisk.norm_mul_eq, hnorm_pow, norm_oneSubInvX_tateDisk hz]
  exact le_mul_of_one_le_right (by positivity) hh_ge

/-- Existence of a maximal vanishing order `m` for an entire `p`-adic series with `g 0 = 1`. -/
theorem exists_vanishingOrder {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g) (hg0 : g 0 = 1)
    {z : ℂ_[p]} (hz : z ≠ 0) :
    ∃ (m : ℕ) (h : ℕ → ℂ_[p]), IsPadicEntire p h ∧ h 0 = 1 ∧ evalEntire h z ≠ 0 ∧
      PowerSeries.mk g = oneSubInvX z ^ m * PowerSeries.mk h := by
  let r : PosReal := ⟨2 * ‖z‖, mul_pos (by norm_num) (norm_pos_iff.mpr hz)⟩
  let M : ℕ := Nat.ceil ‖hg.toTateDisk r‖
  have hstep : ∀ B : ℕ, ∀ (m : ℕ) (h : ℕ → ℂ_[p]),
      IsPadicEntire p h → h 0 = 1 →
      PowerSeries.mk g = oneSubInvX z ^ m * PowerSeries.mk h →
      m + B = M + 1 →
      ∃ (m' : ℕ) (h' : ℕ → ℂ_[p]), IsPadicEntire p h' ∧ h' 0 = 1 ∧
        evalEntire h' z ≠ 0 ∧
        PowerSeries.mk g = oneSubInvX z ^ m' * PowerSeries.mk h' := by
    intro B
    induction B with
    | zero =>
      intro m h hh hh0 heq hmB
      exfalso
      have hpow : (2 : ℝ) ^ m ≤ ‖hg.toTateDisk r‖ :=
        pow_two_le_norm_of_oneSubInvX_pow_mul hg hh hh0 hz heq
      have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
        exact_mod_cast Nat.lt_two_pow_self (n := m)
      have hceil : ‖hg.toTateDisk r‖ ≤ (M : ℝ) := Nat.le_ceil _
      have hm_eq : m = M + 1 := by omega
      rw [hm_eq] at h2m hpow
      push_cast at h2m
      linarith
    | succ B ih =>
      intro m h hh hh0 heq hmB
      by_cases hzero : evalEntire h z = 0
      · obtain ⟨d, hd_ent, hd_eq⟩ := exists_entire_div_oneSubInvX hh hz hzero
        have hd0 : d 0 = 1 := by
          have h0 := congrArg (PowerSeries.coeff 0) hd_eq
          rw [coeff_oneSubInvX_mul_zero, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hh0] at h0
          exact h0.symm
        have heq' : PowerSeries.mk g = oneSubInvX z ^ (m + 1) * PowerSeries.mk d := by
          rw [heq, hd_eq, ← mul_assoc, ← pow_succ]
        exact ih (m + 1) d hd_ent hd0 heq' (by omega)
      · exact ⟨m, h, hh, hh0, hzero, heq⟩
  exact hstep (M + 1) 0 g hg hg0 (by simp) (by omega)

/-- Uniqueness of the vanishing order of an entire `p`-adic power series at `z ≠ 0`. -/
lemma vanishingOrder_unique {g h₁ h₂ : ℕ → ℂ_[p]}
    (hh₁ : IsPadicEntire p h₁) (hh₂ : IsPadicEntire p h₂)
    {z : ℂ_[p]} (hz : z ≠ 0) {m₁ m₂ : ℕ}
    (hne₁ : evalEntire h₁ z ≠ 0) (hne₂ : evalEntire h₂ z ≠ 0)
    (heq₁ : PowerSeries.mk g = oneSubInvX z ^ m₁ * PowerSeries.mk h₁)
    (heq₂ : PowerSeries.mk g = oneSubInvX z ^ m₂ * PowerSeries.mk h₂) :
    m₁ = m₂ := by
  by_contra hne
  have hlt_contra : ∀ {a b : ℕ} {f₁ f₂ : ℕ → ℂ_[p]},
      IsPadicEntire p f₂ → evalEntire f₁ z ≠ 0 → a < b →
      oneSubInvX z ^ a * PowerSeries.mk f₁ = oneSubInvX z ^ b * PowerSeries.mk f₂ →
      False := by
    intro a b f₁ f₂ hf₂ hne1 hab heq
    have hpow : oneSubInvX z ^ b = oneSubInvX z ^ a * oneSubInvX z ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hab.le]
    rw [hpow, mul_assoc] at heq
    have hcancel : PowerSeries.mk f₁ = oneSubInvX z ^ (b - a) * PowerSeries.mk f₂ :=
      mul_left_cancel₀ (pow_ne_zero a (oneSubInvX_ne_zero z)) heq
    have hpos : ∃ k : ℕ, b - a = k + 1 := ⟨b - a - 1, by omega⟩
    obtain ⟨k, hk⟩ := hpos
    rw [hk] at hcancel
    have hmk : PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) =
        oneSubInvX z ^ (k + 1) := by ext j; rw [PowerSeries.coeff_mk]
    have hf1_eq : f₁ = fun n => PowerSeries.coeff n
        (PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) *
          PowerSeries.mk f₂) := by
      ext n
      rw [hmk, ← hcancel, PowerSeries.coeff_mk]
    apply hne1
    rw [hf1_eq, evalEntire_mul (isPadicEntire_coeff_oneSubInvX_pow z (k + 1)) hf₂ z,
      evalEntire_coeff_oneSubInvX_pow_succ hz k, zero_mul]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_contra hh₂ hne₁ hlt (heq₁.symm.trans heq₂)
  · exact hlt_contra hh₁ hne₂ hgt (heq₂.symm.trans heq₁)

/-- Strict vanishing-order increase: if `P * rescale q F = Q * F` with `Q.eval z₀ = 0` and
`P.eval z₀ ≠ 0`, then the vanishing order of `F` at `q * z₀` strictly exceeds its vanishing
order at `z₀`. -/
theorem vanishingOrder_lt_of_poly_mul_eq {g h₁ h₂ : ℕ → ℂ_[p]}
    (hh₁ : IsPadicEntire p h₁) (hh₂ : IsPadicEntire p h₂)
    {q z₀ : ℂ_[p]} (hq : q ≠ 0) (hz₀ : z₀ ≠ 0)
    {m₁ m₂ : ℕ}
    (_hne₁ : evalEntire h₁ z₀ ≠ 0) (hne₂ : evalEntire h₂ (q * z₀) ≠ 0)
    (heq₁ : PowerSeries.mk g = oneSubInvX z₀ ^ m₁ * PowerSeries.mk h₁)
    (heq₂ : PowerSeries.mk g = oneSubInvX (q * z₀) ^ m₂ * PowerSeries.mk h₂)
    {P Q : Polynomial ℂ_[p]} (hP : P.eval z₀ ≠ 0) (hQ : Q.eval z₀ = 0)
    (hrel : P.toPowerSeries * PowerSeries.rescale q (PowerSeries.mk g) =
      Q.toPowerSeries * PowerSeries.mk g) :
    m₁ < m₂ := by
  have hresc_lin : PowerSeries.rescale q (oneSubInvX (q * z₀)) = oneSubInvX z₀ := by
    ext n
    rw [PowerSeries.coeff_rescale]
    rcases n with _ | _ | k
    · simp [coeff_oneSubInvX_zero]
    · simp only [Nat.zero_add, pow_one, coeff_oneSubInvX_one, mul_inv, mul_neg]
      rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    · rw [coeff_oneSubInvX_of_two_le (q * z₀) (by omega),
        coeff_oneSubInvX_of_two_le z₀ (by omega), mul_zero]
  have hresc_g : PowerSeries.rescale q (PowerSeries.mk g) =
      oneSubInvX z₀ ^ m₂ * PowerSeries.mk (fun n => q ^ n * h₂ n) := by
    rw [heq₂, map_mul, map_pow, hresc_lin]
    congr 1
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hQ_dvd : Polynomial.X - Polynomial.C z₀ ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQ
  obtain ⟨Q₀, hQ₀⟩ := hQ_dvd
  let Q₁ : Polynomial ℂ_[p] := Polynomial.C (-z₀) * Q₀
  have hQ_fac : Q.toPowerSeries = oneSubInvX z₀ * Q₁.toPowerSeries := by
    have hpoly : Q = (1 - Polynomial.C z₀⁻¹ * Polynomial.X) * Q₁ := by
      rw [hQ₀]
      simp only [Q₁]
      have hlin : Polynomial.X - Polynomial.C z₀ =
          (1 - Polynomial.C z₀⁻¹ * Polynomial.X) * Polynomial.C (-z₀) := by
        rw [sub_mul, one_mul, mul_assoc, mul_comm Polynomial.X, ← mul_assoc, ← map_mul,
          mul_neg, inv_mul_cancel₀ hz₀]
        simp only [map_neg, map_one]
        ring
      rw [hlin, mul_assoc]
    rw [hpoly, Polynomial.coe_mul]
    congr 1
    simp [oneSubInvX]
  rw [hresc_g, heq₁, hQ_fac] at hrel
  by_contra hle
  push Not at hle
  have hpow : oneSubInvX z₀ ^ (m₁ + 1) =
      oneSubInvX z₀ ^ m₂ * oneSubInvX z₀ ^ (m₁ + 1 - m₂) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hrel' : oneSubInvX z₀ ^ m₂ *
        (P.toPowerSeries * PowerSeries.mk (fun n => q ^ n * h₂ n)) =
      oneSubInvX z₀ ^ m₂ *
        (oneSubInvX z₀ ^ (m₁ + 1 - m₂) * (Q₁.toPowerSeries * PowerSeries.mk h₁)) := by
    calc
      oneSubInvX z₀ ^ m₂ * (P.toPowerSeries * PowerSeries.mk (fun n => q ^ n * h₂ n))
          = P.toPowerSeries *
              (oneSubInvX z₀ ^ m₂ * PowerSeries.mk (fun n => q ^ n * h₂ n)) := by
            ring
      _ = oneSubInvX z₀ * Q₁.toPowerSeries *
            (oneSubInvX z₀ ^ m₁ * PowerSeries.mk h₁) := hrel
      _ = oneSubInvX z₀ ^ (m₁ + 1) * (Q₁.toPowerSeries * PowerSeries.mk h₁) := by
            rw [pow_succ']; ring
      _ = oneSubInvX z₀ ^ m₂ *
            (oneSubInvX z₀ ^ (m₁ + 1 - m₂) * (Q₁.toPowerSeries * PowerSeries.mk h₁)) := by
            rw [hpow]; ring
  have hcancel := mul_left_cancel₀ (pow_ne_zero m₂ (oneSubInvX_ne_zero z₀)) hrel'
  have hpos : ∃ k : ℕ, m₁ + 1 - m₂ = k + 1 := ⟨m₁ - m₂, by omega⟩
  obtain ⟨k, hk⟩ := hpos
  rw [hk] at hcancel
  have hlhs_eval : evalEntire (fun n => PowerSeries.coeff n
        (P.toPowerSeries * PowerSeries.mk (fun n => q ^ n * h₂ n))) z₀ =
      P.eval z₀ * evalEntire h₂ (q * z₀) := by
    have hmkP : PowerSeries.mk (fun j => PowerSeries.coeff j P.toPowerSeries) =
        P.toPowerSeries := by ext j; rw [PowerSeries.coeff_mk]
    have heq : (fun n => PowerSeries.coeff n
          (P.toPowerSeries * PowerSeries.mk (fun n => q ^ n * h₂ n))) =
        (fun n => PowerSeries.coeff n
          (PowerSeries.mk (fun j => PowerSeries.coeff j P.toPowerSeries) *
            PowerSeries.mk (fun n => q ^ n * h₂ n))) := by
      ext n; rw [hmkP]
    rw [heq, evalEntire_mul (isPadicEntire_poly P) (isPadicEntire_rescale hh₂ q) z₀,
      evalEntire_poly P z₀, evalEntire_rescale]
  have hrhs_eval : evalEntire (fun n => PowerSeries.coeff n
        (oneSubInvX z₀ ^ (k + 1) * (Q₁.toPowerSeries * PowerSeries.mk h₁))) z₀ = 0 := by
    have hmkQ : PowerSeries.mk (fun j => PowerSeries.coeff j Q₁.toPowerSeries) =
        Q₁.toPowerSeries := by ext j; rw [PowerSeries.coeff_mk]
    have hent_prod : IsPadicEntire p
        (fun n => PowerSeries.coeff n (Q₁.toPowerSeries * PowerSeries.mk h₁)) := by
      have heq : (fun n => PowerSeries.coeff n (Q₁.toPowerSeries * PowerSeries.mk h₁)) =
          (fun n => PowerSeries.coeff n
            (PowerSeries.mk (fun j => PowerSeries.coeff j Q₁.toPowerSeries) *
              PowerSeries.mk h₁)) := by
        ext n; rw [hmkQ]
      rw [heq]
      exact (isPadicEntire_poly Q₁).mul hh₁
    have hmk1 : PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z₀ ^ (k + 1))) =
        oneSubInvX z₀ ^ (k + 1) := by ext j; rw [PowerSeries.coeff_mk]
    have hmk2 : PowerSeries.mk
        (fun j => PowerSeries.coeff j (Q₁.toPowerSeries * PowerSeries.mk h₁)) =
        Q₁.toPowerSeries * PowerSeries.mk h₁ := by ext j; rw [PowerSeries.coeff_mk]
    have heq : (fun n => PowerSeries.coeff n
          (oneSubInvX z₀ ^ (k + 1) * (Q₁.toPowerSeries * PowerSeries.mk h₁))) =
        (fun n => PowerSeries.coeff n
          (PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z₀ ^ (k + 1))) *
            PowerSeries.mk
              (fun j => PowerSeries.coeff j (Q₁.toPowerSeries * PowerSeries.mk h₁)))) := by
      ext n; rw [hmk1, hmk2]
    rw [heq, evalEntire_mul (isPadicEntire_coeff_oneSubInvX_pow z₀ (k + 1)) hent_prod z₀,
      evalEntire_coeff_oneSubInvX_pow_succ hz₀ k, zero_mul]
  have hzero : P.eval z₀ * evalEntire h₂ (q * z₀) = 0 := by
    rw [← hlhs_eval, hcancel, hrhs_eval]
  exact mul_ne_zero hP hne₂ hzero

end EntireVanishingOrder

end Dwork

end
