module

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error-Free Transformations, Sterbenz's Lemma, and Exact FMA Residuals

This module develops exact radix-2 precision-$p$ floating-point error-free transformations and
fused multiply-add (FMA) residual theorems in the IEEE-754 round-to-nearest ties-to-even (RN)
model (`FloatingPoint.rnBinade` and `FloatingPoint.IsBinaryFloat` from
`PaperLib.NumericalAnalysis.FloatingPoint.Binade`):

1. **Fused multiply-add rounding** (`flFma`, `isFloatRound_flFma`, `isFloatRound_rnBinade_fma`):
   single-rounding relative error bound for `fl(a * b + c)`.
2. **Dyadic significand representations** (`isBinaryFloat_int_mul_zpow_two`,
   `IsBinaryFloat.mul_zpow_two`, `IsBinaryFloat.div_two`): membership in the radix-2
   precision-$p$ floating-point grid for unnormalized bounded-significand dyadic rationals and
   powers-of-two scalings.
3. **Sterbenz's exact subtraction lemma** (`sterbenz_sub_isBinaryFloat`,
   `sterbenz_sub_isBinaryFloat_of_bounds`): exactness of `a - b` for binary floats satisfying
   `b / 2 ≤ a ≤ 2 * b`.
4. **Dekker's Fast2Sum error-free transformation** (`fastTwoSumErr`,
   `rnBinade_add_add_fastTwoSumErr`, `isBinaryFloat_rnBinade_add_sub`,
   `rnBinade_rnBinade_add_sub`, `isBinaryFloat_fastTwoSumErr`, `rnBinade_fastTwoSumErr`,
   `rnBinade_fastTwoSum_eval`, `isBinaryFloat_add_sub_rnBinade_add`): exactness of the
   intermediate subtraction `rnBinade p (a + b) - a` (`1 ≤ p`, `|b| ≤ |a|`), symmetric
   representability of `(a + b) - rnBinade p (a + b)` (`2 ≤ p`), and exact 3-FLOP recovery of
   the rounding error of `rnBinade p (a + b)` when `|b| ≤ |a|` and `2 ≤ p`.
5. **FMA TwoProd error-free transformation** (`twoProdErr`, `rnBinade_mul_add_twoProdErr`,
   `isBinaryFloat_twoProdErr`, `rnBinade_fma_twoProdErr`): exactness of `a * b - rnBinade p (a * b)`
   and its exact evaluation by a single FMA operation for `2 ≤ p`.
6. **Markstein's exact FMA division and square-root residual lemmas**
   (`isBinaryFloat_one_sub_mul_rnBinade_inv`, `rnBinade_fma_neg_mul_inv_one`,
   `isBinaryFloat_half_sub_half_mul_rnBinade_inv`, `rnBinade_fma_neg_half_mul_inv_half`,
   `isBinaryFloat_rnBinade_sqrt_sq_sub`, `rnBinade_fma_sqrt_sq_sub`): exactness of the
   Newton–Raphson / Markstein residuals `1 - x * rnBinade p x⁻¹`,
   `1 / 2 - (1 / 2) * x * rnBinade p x⁻¹`, and `(rnBinade p (Real.sqrt r)) ^ 2 - r`.

## Main declarations

- `FloatingPoint.flFma`, `FloatingPoint.flFma_def`, `FloatingPoint.flFma_zero_pert`,
  `FloatingPoint.isFloatRound_flFma`, `FloatingPoint.isFloatRound_rnBinade_fma`.
- `FloatingPoint.isBinaryFloat_int_mul_zpow_two`, `FloatingPoint.IsBinaryFloat.mul_zpow_two`,
  `FloatingPoint.IsBinaryFloat.div_two`.
- `FloatingPoint.sterbenz_sub_isBinaryFloat`, `FloatingPoint.sterbenz_sub_isBinaryFloat_of_bounds`.
- `FloatingPoint.fastTwoSumErr`, `FloatingPoint.fastTwoSumErr_def`,
  `FloatingPoint.rnBinade_add_add_fastTwoSumErr`, `FloatingPoint.isBinaryFloat_rnBinade_add_sub`,
  `FloatingPoint.rnBinade_rnBinade_add_sub`, `FloatingPoint.isBinaryFloat_fastTwoSumErr`,
  `FloatingPoint.rnBinade_fastTwoSumErr`, `FloatingPoint.rnBinade_fastTwoSum_eval`,
  `FloatingPoint.isBinaryFloat_add_sub_rnBinade_add`.
- `FloatingPoint.twoProdErr`, `FloatingPoint.twoProdErr_def`,
  `FloatingPoint.rnBinade_mul_add_twoProdErr`, `FloatingPoint.isBinaryFloat_twoProdErr`,
  `FloatingPoint.rnBinade_fma_twoProdErr`.
- `FloatingPoint.isBinaryFloat_one_sub_mul_rnBinade_inv`,
  `FloatingPoint.rnBinade_fma_neg_mul_inv_one`,
  `FloatingPoint.isBinaryFloat_half_sub_half_mul_rnBinade_inv`,
  `FloatingPoint.rnBinade_fma_neg_half_mul_inv_half`,
  `FloatingPoint.isBinaryFloat_rnBinade_sqrt_sq_sub`,
  `FloatingPoint.rnBinade_fma_sqrt_sq_sub`.

## References

- P. H. Sterbenz, *Floating-Point Computation*, Prentice-Hall, 1974 (Sterbenz's subtraction lemma).
- T. J. Dekker, "A floating-point technique for extending the available precision",
  *Numerische Mathematik* 18 (1971), 224–242 (Fast2Sum).
- P. W. Markstein, "Computation of elementary functions on the IBM RISC System/6000 processor",
  *IBM Journal of Research and Development* 34 (1990), 111–119; and *IA-64 and Elementary
  Functions*, Prentice-Hall, 2000.
- J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Chapter 4, Theorems 4.9–4.10 and Corollaries 4.11–4.12.
-/

public section

namespace FloatingPoint

/-! ### Fused multiply-add rounding -/

section FusedMultiplyAdd

/-- Floating-point fused multiply-add `fl(a * b + c) = (a * b + c) * (1 + δ)`. -/
def flFma (a b c δ : ℝ) : ℝ := (a * b + c) * (1 + δ)

/-- Definitional expansion of `FloatingPoint.flFma`. -/
theorem flFma_def (a b c δ : ℝ) : flFma a b c δ = (a * b + c) * (1 + δ) := by rfl

/-- With zero rounding error, `flFma a b c 0` equals the exact expression `a * b + c`. -/
@[simp, grind =] theorem flFma_zero_pert (a b c : ℝ) : flFma a b c 0 = a * b + c := by
  simp [flFma_def]

/-- `flFma a b c δ` satisfies `IsFloatRound u (a * b + c)` whenever `|δ| ≤ u`. -/
theorem isFloatRound_flFma {u a b c δ : ℝ} (hδ : |δ| ≤ u) :
    IsFloatRound u (a * b + c) (flFma a b c δ) :=
  (isFloatRound_iff _ _ _).mpr ⟨δ, hδ, by rfl⟩

/-- IEEE-754 round-to-nearest-even FMA `rnBinade p (a * b + c)` rounds `a * b + c` with
unit roundoff `unitRoundoff p = 2 ^ (-p)`. -/
theorem isFloatRound_rnBinade_fma (p : ℕ) (a b c : ℝ) :
    IsFloatRound (unitRoundoff p) (a * b + c) (rnBinade p (a * b + c)) :=
  isFloatRound_rnBinade p (a * b + c)

end FusedMultiplyAdd

/-! ### Bounded-significand dyadic representations -/

section DyadicRepresentation

private lemma exists_shift_nat_aux :
    ∀ (d p n : ℕ), 1 ≤ p → 0 < n → n < 2 ^ p → 2 ^ p - n ≤ d →
      ∃ s : ℕ, 2 ^ (p - 1) ≤ n * 2 ^ s ∧ n * 2 ^ s < 2 ^ p
  | 0, p, n, hp, hn0, hnp, hd => by omega
  | d + 1, p, n, hp, hn0, hnp, hd => by
    by_cases hge : 2 ^ (p - 1) ≤ n
    · exact ⟨0, by simpa using hge, by simpa using hnp⟩
    · have hp_eq : 2 ^ p = 2 * 2 ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      have h2n_lt : 2 * n < 2 ^ p := by omega
      obtain ⟨s, hlo, hhi⟩ := exists_shift_nat_aux d p (2 * n) hp (by omega) h2n_lt (by omega)
      refine ⟨s + 1, ?_, ?_⟩
      · convert hlo using 1; rw [pow_succ']; ring
      · convert hhi using 1; rw [pow_succ']; ring

/-- Any dyadic rational `M * 2 ^ k` with `|M| < 2 ^ p` lies in the radix-2 precision-`p`
floating-point grid (`1 ≤ p`). -/
theorem isBinaryFloat_int_mul_zpow_two {p : ℕ} (hp : 1 ≤ p) {M : ℤ} (hM : M.natAbs < 2 ^ p)
    (k : ℤ) : IsBinaryFloat p ((M : ℝ) * (2 : ℝ) ^ k) := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  · have hpos : 0 < M.natAbs := Int.natAbs_pos.mpr hM0
    obtain ⟨s, hlo, hhi⟩ := exists_shift_nat_aux (2 ^ p - M.natAbs) p M.natAbs hp hpos hM le_rfl
    set m : ℤ := M * (2 : ℤ) ^ s
    have hm_abs : m.natAbs = M.natAbs * 2 ^ s := by
      simp [m, Int.natAbs_mul, Int.natAbs_pow]
    rw [isBinaryFloat_iff]
    refine Or.inr ⟨k - (s : ℤ) + (p : ℤ) - 1, m, hm_abs ▸ hlo, hm_abs ▸ hhi, ?_⟩
    push_cast [m]
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring

/-- Scaling a radix-2 precision-`p` binary float by `2 ^ k` yields a precision-`p` binary float
(`1 ≤ p`). -/
theorem IsBinaryFloat.mul_zpow_two {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (k : ℤ) : IsBinaryFloat p (x * (2 : ℝ) ^ k) := by
  rcases (isBinaryFloat_iff p x).mp hx with rfl | ⟨e, m, _, hhi, rfl⟩
  · simp
  · rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact isBinaryFloat_int_mul_zpow_two hp hhi (e + 1 - (p : ℤ) + k)

/-- Halving a radix-2 precision-`p` binary float yields a precision-`p` binary float (`1 ≤ p`). -/
theorem IsBinaryFloat.div_two {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x) :
    IsBinaryFloat p (x / 2) := by
  rw [div_eq_mul_inv, ← zpow_neg_one]
  exact hx.mul_zpow_two hp (-1)

private lemma isBinaryFloat_exists_int_mul_zpow_le {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) {k : ℤ} (hk : x ≠ 0 → k ≤ binadeExponent x) :
    ∃ M : ℤ, x = (M : ℝ) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
  rcases (isBinaryFloat_iff p x).mp hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact ⟨0, by simp⟩
  · have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_pos.mp (lt_of_lt_of_le (by positivity) hlo)
    have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have hx_ne : (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) ≠ 0 := mul_ne_zero hm_ne hu_pos.ne'
    have hexp : binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = e := by
      rw [binadeExponent_eq_iff hx_ne, abs_mul, abs_of_pos hu_pos,
        show |(m : ℝ)| = (m.natAbs : ℝ) by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      refine ⟨?_, ?_⟩
      · calc (2 : ℝ) ^ e = ((2 ^ (p - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
              have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
              push_cast
              rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
          _ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu_pos.le
      · calc (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))
            < ((2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
              mul_lt_mul_of_pos_right (by exact_mod_cast hhi) hu_pos
          _ = (2 : ℝ) ^ (e + 1) := by
              push_cast
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
    have hke : k ≤ e := hexp ▸ hk hx_ne
    set s : ℕ := (e - k).toNat
    have hs : (s : ℤ) = e - k := Int.toNat_of_nonneg (sub_nonneg.mpr hke)
    refine ⟨m * (2 : ℤ) ^ s, ?_⟩
    push_cast
    rw [mul_assoc, ← zpow_natCast, hs, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring

private lemma isBinaryFloat_of_int_mul_zpow_of_abs_lt {p : ℕ} (hp : 1 ≤ p) {x : ℝ} {k : ℤ}
    {M : ℤ} (hM : x = (M : ℝ) * (2 : ℝ) ^ (k + 1 - (p : ℤ))) (habs : |x| < (2 : ℝ) ^ (k + 1)) :
    IsBinaryFloat p x := by
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by positivity
  have hlt_real : (M.natAbs : ℝ) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) <
      (2 : ℝ) ^ p * (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
    calc (M.natAbs : ℝ) * (2 : ℝ) ^ (k + 1 - (p : ℤ))
        = |(M : ℝ)| * (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      _ = |x| := by rw [hM, abs_mul, abs_of_pos hu_pos]
      _ < (2 : ℝ) ^ (k + 1) := habs
      _ = (2 : ℝ) ^ p * (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  have hlt_nat : M.natAbs < 2 ^ p := by
    exact_mod_cast lt_of_mul_lt_mul_right hlt_real hu_pos.le
  rw [hM]
  exact isBinaryFloat_int_mul_zpow_two hp hlt_nat (k + 1 - (p : ℤ))

end DyadicRepresentation

/-! ### Sterbenz's exact subtraction lemma -/

section Sterbenz

/-- **Sterbenz's lemma**: if `a` and `b` are radix-2 precision-`p` binary floats (`1 ≤ p`) with
`0 ≤ b` and `b / 2 ≤ a ≤ 2 * b`, then `a - b` is an exact precision-`p` binary float. -/
theorem sterbenz_sub_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hb0 : 0 ≤ b)
    (hlo : b / 2 ≤ a) (hhi : a ≤ 2 * b) : IsBinaryFloat p (a - b) := by
  rcases hb0.eq_or_lt with rfl | hb_pos
  · have ha0 : a = 0 := by linarith
    subst ha0; simp
  · have ha_pos : 0 < a := by linarith
    set ea : ℤ := binadeExponent a
    set eb : ℤ := binadeExponent b
    have hea_lo : (2 : ℝ) ^ ea ≤ a := by
      dsimp [ea]; simpa [abs_of_pos ha_pos] using zpow_binadeExponent_le_abs ha_pos.ne'
    have hea_hi : a < (2 : ℝ) ^ (ea + 1) := by
      dsimp [ea]; simpa [abs_of_pos ha_pos] using abs_lt_zpow_binadeExponent_add_one ha_pos.ne'
    have heb_lo : (2 : ℝ) ^ eb ≤ b := by
      dsimp [eb]; simpa [abs_of_pos hb_pos] using zpow_binadeExponent_le_abs hb_pos.ne'
    have heb_hi : b < (2 : ℝ) ^ (eb + 1) := by
      dsimp [eb]; simpa [abs_of_pos hb_pos] using abs_lt_zpow_binadeExponent_add_one hb_pos.ne'
    have heb_le_ea1 : eb - 1 ≤ ea := by
      have hlt : (2 : ℝ) ^ (eb - 1) < (2 : ℝ) ^ (ea + 1) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        linarith
      have : eb - 1 < ea + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
      omega
    have hea_le_eb1 : ea ≤ eb + 1 := by
      have hlt : (2 : ℝ) ^ ea < (2 : ℝ) ^ (eb + 2) := by
        rw [show eb + 2 = (eb + 1) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        linarith
      have : ea < eb + 2 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
      omega
    set k : ℤ := min ea eb
    obtain ⟨Ma, hMa⟩ := isBinaryFloat_exists_int_mul_zpow_le hp ha (fun _ ↦ min_le_left ea eb)
    obtain ⟨Mb, hMb⟩ := isBinaryFloat_exists_int_mul_zpow_le hp hb (fun _ ↦ min_le_right ea eb)
    have hdiff_grid : a - b = ((Ma - Mb : ℤ) : ℝ) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
      push_cast; rw [hMa, hMb]; ring
    have habs_lt : |a - b| < (2 : ℝ) ^ (k + 1) := by
      rw [abs_lt]
      constructor
      · have hneg : b - a < (2 : ℝ) ^ (k + 1) := by
          rcases le_total ea eb with hle | hge
          · have hk : k = ea := min_eq_left hle
            rw [hk]; linarith
          · have hk : k = eb := min_eq_right hge
            rw [hk]; linarith
        linarith
      · rcases le_total ea eb with hle | hge
        · have hk : k = ea := min_eq_left hle
          rw [hk]; linarith
        · have hk : k = eb := min_eq_right hge
          rw [hk]; linarith
    exact isBinaryFloat_of_int_mul_zpow_of_abs_lt hp hdiff_grid habs_lt

/-- **Sterbenz's lemma** without the redundant `0 ≤ b` hypothesis (which follows from
`b / 2 ≤ a ≤ 2 * b`): if `a` and `b` are radix-2 precision-`p` binary floats (`1 ≤ p`) with
`b / 2 ≤ a ≤ 2 * b`, then `a - b` is an exact precision-`p` binary float. -/
theorem sterbenz_sub_isBinaryFloat_of_bounds {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hlo : b / 2 ≤ a) (hhi : a ≤ 2 * b) : IsBinaryFloat p (a - b) :=
  sterbenz_sub_isBinaryFloat hp ha hb (by linarith) hlo hhi

end Sterbenz

/-! ### Dekker's Fast2Sum error-free transformation -/

section Fast2Sum

/-- Dekker's Fast2Sum rounding-error term `b - (rnBinade p (a + b) - a)`. -/
noncomputable def fastTwoSumErr (p : ℕ) (a b : ℝ) : ℝ := b - (rnBinade p (a + b) - a)

/-- Definitional expansion of `FloatingPoint.fastTwoSumErr`. -/
theorem fastTwoSumErr_def (p : ℕ) (a b : ℝ) :
    fastTwoSumErr p a b = b - (rnBinade p (a + b) - a) := by rfl

/-- Error-free recovery identity for Fast2Sum:
`rnBinade p (a + b) + fastTwoSumErr p a b = a + b`. -/
theorem rnBinade_add_add_fastTwoSumErr (p : ℕ) (a b : ℝ) :
    rnBinade p (a + b) + fastTwoSumErr p a b = a + b := by
  rw [fastTwoSumErr_def]; ring

private lemma isBinaryFloat_rnBinade_add_sub_pos {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (ha_pos : 0 < a) (hba : |b| ≤ a) :
    IsBinaryFloat p (rnBinade p (a + b) - a) := by
  have hb_lo : -a ≤ b := (abs_le.mp hba).1
  have hb_hi : b ≤ a := (abs_le.mp hba).2
  by_cases hhalf : a / 2 ≤ a + b
  · have hhalf_f : IsBinaryFloat p (a / 2) := ha.div_two hp
    have h2a_f : IsBinaryFloat p (2 * a) := by
      have h := ha.mul_zpow_two hp 1
      rwa [zpow_one, mul_comm] at h
    have hs_lo : a / 2 ≤ rnBinade p (a + b) := by
      calc a / 2 = rnBinade p (a / 2) := (rnBinade_eq_self_of_isBinaryFloat hp hhalf_f).symm
        _ ≤ rnBinade p (a + b) := rnBinade_mono hp hhalf
    have hs_hi : rnBinade p (a + b) ≤ 2 * a := by
      calc rnBinade p (a + b) ≤ rnBinade p (2 * a) := rnBinade_mono hp (by linarith)
        _ = 2 * a := rnBinade_eq_self_of_isBinaryFloat hp h2a_f
    exact sterbenz_sub_isBinaryFloat hp (isBinaryFloat_rnBinade hp (a + b)) ha ha_pos.le hs_lo hs_hi
  · push Not at hhalf
    have hab_f : IsBinaryFloat p (a + b) := by
      have h := sterbenz_sub_isBinaryFloat hp ha hb.neg (by linarith) (by linarith) (by linarith)
      rwa [sub_neg_eq_add] at h
    rw [rnBinade_eq_self_of_isBinaryFloat hp hab_f, add_sub_cancel_left]
    exact hb

/-- Exactness of Dekker's Fast2Sum intermediate subtraction: for radix-2 precision `1 ≤ p` and
precision-`p` binary floats `a, b` with `|b| ≤ |a|`, `rnBinade p (a + b) - a` is an exact
precision-`p` binary float. -/
theorem isBinaryFloat_rnBinade_add_sub {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hba : |b| ≤ |a|) :
    IsBinaryFloat p (rnBinade p (a + b) - a) := by
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hneg := isBinaryFloat_rnBinade_add_sub_pos hp ha.neg hb.neg (neg_pos.mpr ha_neg)
      (by simpa [abs_of_neg ha_neg] using hba)
    have heq : rnBinade p (-a + -b) - -a = -(rnBinade p (a + b) - a) := by
      rw [← neg_add, rnBinade_neg]; ring
    rw [heq] at hneg
    simpa using hneg.neg
  · have hb0 : b = 0 := by simpa using hba
    subst hb0
    simp
  · exact isBinaryFloat_rnBinade_add_sub_pos hp ha hb ha_pos
      (by simpa [abs_of_pos ha_pos] using hba)

/-- Under `1 ≤ p` and `|b| ≤ |a|`, rounding the intermediate Fast2Sum subtraction
`rnBinade p (a + b) - a` returns `rnBinade p (a + b) - a` without rounding error. -/
theorem rnBinade_rnBinade_add_sub {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hba : |b| ≤ |a|) :
    rnBinade p (rnBinade p (a + b) - a) = rnBinade p (a + b) - a :=
  rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_rnBinade_add_sub hp ha hb hba)

private lemma fastTwoSumErr_neg (p : ℕ) (a b : ℝ) :
    fastTwoSumErr p (-a) (-b) = -fastTwoSumErr p a b := by
  rw [fastTwoSumErr_def, fastTwoSumErr_def, ← neg_add, rnBinade_neg]; ring

private lemma isBinaryFloat_fastTwoSumErr_pos {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (ha_pos : 0 < a) (hba : |b| ≤ a) :
    IsBinaryFloat p (fastTwoSumErr p a b) := by
  have hp1 : 1 ≤ p := by omega
  by_cases hb0 : b = 0
  · subst hb0
    rw [fastTwoSumErr_def, add_zero, rnBinade_eq_self_of_isBinaryFloat hp1 ha]
    simp
  · set ea : ℤ := binadeExponent a
    set eb : ℤ := binadeExponent b
    have hea_lo : (2 : ℝ) ^ ea ≤ a := by
      dsimp [ea]; simpa [abs_of_pos ha_pos] using zpow_binadeExponent_le_abs ha_pos.ne'
    have hea_hi : a < (2 : ℝ) ^ (ea + 1) := by
      dsimp [ea]; simpa [abs_of_pos ha_pos] using abs_lt_zpow_binadeExponent_add_one ha_pos.ne'
    have heb_lo : (2 : ℝ) ^ eb ≤ |b| := zpow_binadeExponent_le_abs hb0
    have heb_hi : |b| < (2 : ℝ) ^ (eb + 1) := abs_lt_zpow_binadeExponent_add_one hb0
    have heb_le_ea : eb ≤ ea := by
      have hlt : (2 : ℝ) ^ eb < (2 : ℝ) ^ (ea + 1) := lt_of_le_of_lt (le_trans heb_lo hba) hea_hi
      have : eb < ea + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
      omega
    obtain ⟨Ma, hMa⟩ := isBinaryFloat_exists_int_mul_zpow_le hp1 ha (fun _ ↦ heb_le_ea)
    obtain ⟨Mb, hMb⟩ := isBinaryFloat_exists_int_mul_zpow_le hp1 hb (fun _ ↦ le_rfl)
    by_cases hfar : eb ≤ ea - (p : ℤ)
    · have h2p : (2 : ℝ) ^ (eb + 1) ≤ (2 : ℝ) ^ (ea + 1 - (p : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hb_lt_ulp_a : |b| < (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := lt_of_lt_of_le heb_hi h2p
      have hhalf_le : (2 : ℝ) ^ (ea + 1 - (p : ℤ)) ≤ (2 : ℝ) ^ (ea - 1) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have h2ea : (2 : ℝ) ^ ea = (2 : ℝ) ^ (ea - 1) + (2 : ℝ) ^ (ea - 1) := by
        rw [show ea = (ea - 1) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      have hab_pos : 0 < a + b := by
        have : (0 : ℝ) < (2 : ℝ) ^ (ea - 1) := by positivity
        linarith [(abs_lt.mp hb_lt_ulp_a).1]
      have hab_gt : (2 : ℝ) ^ (ea - 1) < a + b := by linarith [(abs_lt.mp hb_lt_ulp_a).1]
      have hab_lt : a + b < (2 : ℝ) ^ (ea + 1) := by
        obtain ⟨Ma', hMa'⟩ := isBinaryFloat_exists_int_mul_zpow_le hp1 ha (fun _ ↦ le_rfl)
        have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by positivity
        have hMa'_lt : (Ma' : ℝ) < (2 : ℝ) ^ p := by
          have hmul : (Ma' : ℝ) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) <
              (2 : ℝ) ^ p * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by
            rw [← hMa', ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              show (p : ℤ) + (ea + 1 - (p : ℤ)) = ea + 1 by ring]
            exact hea_hi
          exact lt_of_mul_lt_mul_right hmul hu_pos.le
        have hMa'_le : (Ma' : ℝ) ≤ (2 : ℝ) ^ p - 1 := by
          have : Ma' < (2 ^ p : ℤ) := by exact_mod_cast hMa'_lt
          exact_mod_cast (show Ma' ≤ (2 ^ p : ℤ) - 1 by omega)
        have ha_le : a ≤ ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by
          rw [hMa']; exact mul_le_mul_of_nonneg_right hMa'_le hu_pos.le
        have htop : (2 : ℝ) ^ p * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) = (2 : ℝ) ^ (ea + 1) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        linarith [(abs_lt.mp hb_lt_ulp_a).2]
      have hab_exp : ea - 1 ≤ binadeExponent (a + b) := by
        have hiff := (binadeExponent_eq_iff hab_pos.ne').mp rfl
        rw [abs_of_pos hab_pos] at hiff
        have hlt : (2 : ℝ) ^ (ea - 1) < (2 : ℝ) ^ (binadeExponent (a + b) + 1) :=
          lt_trans hab_gt hiff.2
        have : ea - 1 < binadeExponent (a + b) + 1 :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
        omega
      have hab_exp_le : binadeExponent (a + b) ≤ ea := by
        have hiff := (binadeExponent_eq_iff hab_pos.ne').mp rfl
        rw [abs_of_pos hab_pos] at hiff
        have : binadeExponent (a + b) < ea + 1 :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hiff.1 hab_lt)
        omega
      set us : ℝ := binadeUlp p (a + b)
      have hus_pos : 0 < us := binadeUlp_pos p hab_pos.ne'
      have hus_eq : us = (2 : ℝ) ^ (binadeExponent (a + b) + 1 - (p : ℤ)) :=
        binadeUlp_of_ne_zero p hab_pos.ne'
      obtain ⟨ka, hka⟩ := isBinaryFloat_exists_int_mul_zpow_le hp1 ha (k := binadeExponent (a + b))
        (fun _ ↦ hab_exp_le)
      set d : ℤ := roundEven ((a + b) / us) - ka
      have hrn_sub_a : rnBinade p (a + b) - a = (d : ℝ) * us := by
        have h1 : rnBinade p (a + b) = (roundEven ((a + b) / us) : ℝ) * us :=
          rnBinade_of_ne_zero p hab_pos.ne'
        have h2 : a = (ka : ℝ) * us := by rw [hus_eq]; exact hka
        calc rnBinade p (a + b) - a
            = (roundEven ((a + b) / us) : ℝ) * us - (ka : ℝ) * us := by rw [h1, h2]
          _ = (d : ℝ) * us := by push_cast [d]; ring
      have herr_eq : fastTwoSumErr p a b = b - (d : ℝ) * us := by
        rw [fastTwoSumErr_def, hrn_sub_a]
      by_cases hd0 : d = 0
      · rw [herr_eq, hd0]; simpa using hb
      · have herr_le_half : |fastTwoSumErr p a b| ≤ us / 2 := by
          rw [fastTwoSumErr_def,
            show b - (rnBinade p (a + b) - a) = -(rnBinade p (a + b) - (a + b)) by ring, abs_neg]
          exact abs_rnBinade_sub_le_half_ulp p (a + b)
        have hd_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := by
          have : ((1 : ℤ) : ℝ) ≤ (|d| : ℝ) := by exact_mod_cast Int.one_le_abs hd0
          simpa [Int.cast_abs] using this
        have hus_le_d : us ≤ |(d : ℝ) * us| := by
          rw [abs_mul, abs_of_pos hus_pos]
          nlinarith
        have htri : |(d : ℝ) * us| ≤ |b| + |fastTwoSumErr p a b| := by
          have hsub_eq : (d : ℝ) * us = b - fastTwoSumErr p a b := by rw [herr_eq]; ring
          rw [hsub_eq]
          exact abs_sub _ _
        have hhalf_le_b : us / 2 ≤ |b| := by linarith
        have hexp_le_eb : binadeExponent (a + b) - (p : ℤ) ≤ eb := by
          have hlt : (2 : ℝ) ^ (binadeExponent (a + b) - (p : ℤ)) < (2 : ℝ) ^ (eb + 1) := by
            have hhalf_eq : us / 2 = (2 : ℝ) ^ (binadeExponent (a + b) - (p : ℤ)) := by
              rw [hus_eq, show binadeExponent (a + b) + 1 - (p : ℤ) =
                (binadeExponent (a + b) - (p : ℤ)) + 1 by ring,
                zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
            linarith [lt_of_le_of_lt hhalf_le_b heb_hi]
          have : binadeExponent (a + b) - (p : ℤ) < eb + 1 :=
            (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
          omega
        have herr_lt : |fastTwoSumErr p a b| < (2 : ℝ) ^ (eb + 1) := by
          have hus_half_le : us / 2 ≤ (2 : ℝ) ^ eb := by
            rw [hus_eq, show binadeExponent (a + b) + 1 - (p : ℤ) =
              (binadeExponent (a + b) - (p : ℤ)) + 1 by ring,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
              mul_div_cancel_right₀ _ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp_le_eb
          have heb_lt_eb1 : (2 : ℝ) ^ eb < (2 : ℝ) ^ (eb + 1) :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
          linarith
        have hgrid : fastTwoSumErr p a b =
            ((Mb - d * (2 ^ (binadeExponent (a + b) - eb).toNat : ℤ) : ℤ) : ℝ) *
              (2 : ℝ) ^ (eb + 1 - (p : ℤ)) := by
          have hs : ((binadeExponent (a + b) - eb).toNat : ℤ) = binadeExponent (a + b) - eb :=
            Int.toNat_of_nonneg (by omega)
          calc fastTwoSumErr p a b
              = (Mb : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ)) -
                  (d : ℝ) * (2 : ℝ) ^ (binadeExponent (a + b) + 1 - (p : ℤ)) := by
                  rw [herr_eq, hus_eq]; congr 1
            _ = (Mb : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ)) -
                  (d : ℝ) * (((2 ^ (binadeExponent (a + b) - eb).toNat : ℤ) : ℝ) *
                    (2 : ℝ) ^ (eb + 1 - (p : ℤ))) := by
                  push_cast
                  rw [← zpow_natCast, hs, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                  congr 3; ring
            _ = ((Mb - d * (2 ^ (binadeExponent (a + b) - eb).toNat : ℤ) : ℤ) : ℝ) *
                  (2 : ℝ) ^ (eb + 1 - (p : ℤ)) := by push_cast; ring
        exact isBinaryFloat_of_int_mul_zpow_of_abs_lt hp1 hgrid herr_lt
    · push Not at hfar
      by_cases hab_small : |a + b| < (2 : ℝ) ^ eb
      · by_cases hab0 : a + b = 0
        · rw [fastTwoSumErr_def, hab0, rnBinade_zero]
          have : b - (0 - a) = a + b := by ring
          rw [this, hab0]; simp
        · have hexp_lt : binadeExponent (a + b) < eb := by
            have hiff := (binadeExponent_eq_iff hab0).mp rfl
            exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
              (lt_of_le_of_lt hiff.1 hab_small)
          have hs_exact : rnBinade p (a + b) = a + b := by
            set esum : ℤ := binadeExponent (a + b)
            set usum : ℝ := binadeUlp p (a + b)
            have husum_eq : usum = (2 : ℝ) ^ (esum + 1 - (p : ℤ)) :=
              binadeUlp_of_ne_zero p hab0
            have husum_pos : 0 < usum := binadeUlp_pos p hab0
            have hs : ((eb - esum).toNat : ℤ) = eb - esum :=
              Int.toNat_of_nonneg (by dsimp [esum]; omega)
            have hgrid_ab : a + b =
                (((Ma + Mb) * (2 ^ (eb - esum).toNat : ℤ) : ℤ) : ℝ) * usum := by
              calc a + b = ((Ma + Mb : ℤ) : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ)) := by
                    rw [hMa, hMb]; push_cast; dsimp [eb]; ring
                _ = ((Ma + Mb : ℤ) : ℝ) *
                      (((2 ^ (eb - esum).toNat : ℤ) : ℝ) * (2 : ℝ) ^ (esum + 1 - (p : ℤ))) := by
                    push_cast
                    rw [← zpow_natCast, hs, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                    congr 2; ring
                _ = (((Ma + Mb) * (2 ^ (eb - esum).toNat : ℤ) : ℤ) : ℝ) * usum := by
                    rw [husum_eq]; push_cast; ring
            calc rnBinade p (a + b)
                = (roundEven ((a + b) / usum) : ℝ) * usum := rnBinade_of_ne_zero p hab0
              _ = (((Ma + Mb) * (2 ^ (eb - esum).toNat : ℤ) : ℤ) : ℝ) * usum := by
                  rw [hgrid_ab, mul_div_cancel_right₀ _ husum_pos.ne', roundEven_intCast]
              _ = a + b := hgrid_ab.symm
          rw [fastTwoSumErr_def, hs_exact]
          have : b - (a + b - a) = 0 := by ring
          rw [this]; simp
      · push Not at hab_small
        have herr_le : |fastTwoSumErr p a b| ≤ binadeUlp p (a + b) / 2 := by
          rw [fastTwoSumErr_def,
            show b - (rnBinade p (a + b) - a) = -(rnBinade p (a + b) - (a + b)) by ring, abs_neg]
          exact abs_rnBinade_sub_le_half_ulp p (a + b)
        have hab0 : a + b ≠ 0 := by
          intro h; rw [h, abs_zero] at hab_small
          linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ eb)]
        have herr_lt : |fastTwoSumErr p a b| < (2 : ℝ) ^ (eb + 1) := by
          have hab_lt : |a + b| < (2 : ℝ) ^ (ea + 2) := by
            have h2 : (2 : ℝ) ^ (ea + 2) = (2 : ℝ) ^ (ea + 1) + (2 : ℝ) ^ (ea + 1) := by
              rw [show ea + 2 = (ea + 1) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                zpow_one]; ring
            calc |a + b| ≤ |a| + |b| := abs_add_le a b
              _ = a + |b| := by rw [abs_of_pos ha_pos]
              _ < (2 : ℝ) ^ (ea + 1) + (2 : ℝ) ^ (ea + 1) := by linarith
              _ = (2 : ℝ) ^ (ea + 2) := h2.symm
          have hexp_le : binadeExponent (a + b) ≤ ea + 1 := by
            have hiff := (binadeExponent_eq_iff hab0).mp rfl
            have : binadeExponent (a + b) < ea + 2 :=
              (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
                (lt_of_le_of_lt hiff.1 hab_lt)
            omega
          have hhalf_le : binadeUlp p (a + b) / 2 ≤ (2 : ℝ) ^ eb := by
            rw [binadeUlp_of_ne_zero p hab0,
              show binadeExponent (a + b) + 1 - (p : ℤ) =
                (binadeExponent (a + b) - (p : ℤ)) + 1 by ring,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
              mul_div_cancel_right₀ _ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          have heb_lt : (2 : ℝ) ^ eb < (2 : ℝ) ^ (eb + 1) :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
          linarith
        obtain ⟨Ms, hMs⟩ := isBinaryFloat_exists_int_mul_zpow_le hp1
          (isBinaryFloat_rnBinade hp1 (a + b)) (k := eb)
          (fun hs0 ↦ by
            have hrn_abs_ge : (2 : ℝ) ^ eb ≤ |rnBinade p (a + b)| := by
              calc (2 : ℝ) ^ eb = rnBinade p ((2 : ℝ) ^ eb) := (rnBinade_zpow_two hp1 eb).symm
                _ ≤ rnBinade p |a + b| := rnBinade_mono hp1 hab_small
                _ = |rnBinade p (a + b)| := by
                    rcases le_total 0 (a + b) with hnn | hnp
                    · rw [abs_of_nonneg hnn, abs_of_nonneg]
                      simpa using rnBinade_mono hp1 hnn
                    · rw [abs_of_nonpos hnp, rnBinade_neg, ← abs_neg (rnBinade p (a + b)),
                        abs_of_nonneg]
                      have := rnBinade_mono hp1 hnp; simpa using this
            have hiff := (binadeExponent_eq_iff hs0).mp rfl
            have : eb < binadeExponent (rnBinade p (a + b)) + 1 :=
              (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
                (lt_of_le_of_lt hrn_abs_ge hiff.2)
            omega)
        have hgrid : fastTwoSumErr p a b =
            ((Ma + Mb - Ms : ℤ) : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ)) := by
          rw [fastTwoSumErr_def, hMs, hMa, hMb]
          push_cast; ring
        exact isBinaryFloat_of_int_mul_zpow_of_abs_lt hp1 hgrid herr_lt

/-- **Dekker's Fast2Sum theorem**: for radix-2 precision `2 ≤ p` and precision-`p` binary floats
`a, b` with `|b| ≤ |a|`, the rounding error `fastTwoSumErr p a b = b - (rnBinade p (a + b) - a)`
is an exact precision-`p` binary float. -/
theorem isBinaryFloat_fastTwoSumErr {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hba : |b| ≤ |a|) :
    IsBinaryFloat p (fastTwoSumErr p a b) := by
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hneg := isBinaryFloat_fastTwoSumErr_pos hp ha.neg hb.neg (neg_pos.mpr ha_neg)
      (by simpa [abs_of_neg ha_neg] using hba)
    rw [fastTwoSumErr_neg] at hneg
    simpa using hneg.neg
  · have hb0 : b = 0 := by simpa using hba
    subst hb0
    rw [fastTwoSumErr_def]; simp
  · exact isBinaryFloat_fastTwoSumErr_pos hp ha hb ha_pos (by simpa [abs_of_pos ha_pos] using hba)

/-- Under the Fast2Sum hypotheses (`2 ≤ p`, `|b| ≤ |a|`), rounding the Fast2Sum expression
`b - (rnBinade p (a + b) - a)` returns `fastTwoSumErr p a b` without further rounding error. -/
theorem rnBinade_fastTwoSumErr {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hba : |b| ≤ |a|) :
    rnBinade p (b - (rnBinade p (a + b) - a)) = fastTwoSumErr p a b :=
  rnBinade_eq_self_of_isBinaryFloat (by omega) (isBinaryFloat_fastTwoSumErr hp ha hb hba)

/-- **Dekker's 3-FLOP Fast2Sum evaluation theorem**: for radix-2 precision `2 ≤ p` and
precision-`p` binary floats `a, b` with `|b| ≤ |a|`, the three rounded floating-point operations
`s = rnBinade p (a + b)`, `z = rnBinade p (s - a)`, `t = rnBinade p (b - z)` recover the exact
rounding error `fastTwoSumErr p a b = (a + b) - rnBinade p (a + b)`. -/
theorem rnBinade_fastTwoSum_eval {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hba : |b| ≤ |a|) :
    rnBinade p (b - rnBinade p (rnBinade p (a + b) - a)) = fastTwoSumErr p a b := by
  rw [rnBinade_rnBinade_add_sub (by omega) ha hb hba]
  exact rnBinade_fastTwoSumErr hp ha hb hba

/-- Symmetric representability of the addition rounding error: for radix-2 precision `2 ≤ p` and
arbitrary precision-`p` binary floats `a, b` (without magnitude ordering),
`(a + b) - rnBinade p (a + b)` is an exact precision-`p` binary float. -/
theorem isBinaryFloat_add_sub_rnBinade_add {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    IsBinaryFloat p ((a + b) - rnBinade p (a + b)) := by
  rcases le_total |b| |a| with hba | hab
  · have h := isBinaryFloat_fastTwoSumErr hp ha hb hba
    rwa [fastTwoSumErr_def, show b - (rnBinade p (a + b) - a) = (a + b) - rnBinade p (a + b) by
      ring] at h
  · have h := isBinaryFloat_fastTwoSumErr hp hb ha hab
    rwa [fastTwoSumErr_def, add_comm b a,
      show a - (rnBinade p (a + b) - b) = (a + b) - rnBinade p (a + b) by ring] at h

end Fast2Sum

/-! ### FMA TwoProd error-free transformation -/

section TwoProd

/-- FMA TwoProd rounding-error term `a * b - rnBinade p (a * b)`. -/
noncomputable def twoProdErr (p : ℕ) (a b : ℝ) : ℝ := a * b - rnBinade p (a * b)

/-- Definitional expansion of `FloatingPoint.twoProdErr`. -/
theorem twoProdErr_def (p : ℕ) (a b : ℝ) :
    twoProdErr p a b = a * b - rnBinade p (a * b) := by rfl

/-- Error-free recovery identity for TwoProd: `rnBinade p (a * b) + twoProdErr p a b = a * b`. -/
theorem rnBinade_mul_add_twoProdErr (p : ℕ) (a b : ℝ) :
    rnBinade p (a * b) + twoProdErr p a b = a * b := by
  rw [twoProdErr_def]; ring

/-- **FMA TwoProd theorem**: for radix-2 precision `2 ≤ p` and precision-`p` binary floats `a, b`,
the product rounding error `twoProdErr p a b = a * b - rnBinade p (a * b)` is an exact
precision-`p` binary float. -/
theorem isBinaryFloat_twoProdErr {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    IsBinaryFloat p (twoProdErr p a b) := by
  have hp1 : 1 ≤ p := by omega
  rcases (isBinaryFloat_iff p a).mp ha with rfl | ⟨ea, ma, hloa, hhia, rfl⟩
  · simp [twoProdErr_def]
  · rcases (isBinaryFloat_iff p b).mp hb with rfl | ⟨eb, mb, hlob, hhib, rfl⟩
    · simp [twoProdErr_def]
    · have hma_ne : (ma : ℝ) ≠ 0 := by
        exact_mod_cast Int.natAbs_pos.mp (lt_of_lt_of_le (by positivity) hloa)
      have hmb_ne : (mb : ℝ) ≠ 0 := by
        exact_mod_cast Int.natAbs_pos.mp (lt_of_lt_of_le (by positivity) hlob)
      have hua_pos : (0 : ℝ) < (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by positivity
      have hub_pos : (0 : ℝ) < (2 : ℝ) ^ (eb + 1 - (p : ℤ)) := by positivity
      set a : ℝ := (ma : ℝ) * (2 : ℝ) ^ (ea + 1 - (p : ℤ))
      set b : ℝ := (mb : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ))
      have ha_ne : a ≠ 0 := mul_ne_zero hma_ne hua_pos.ne'
      have hb_ne : b ≠ 0 := mul_ne_zero hmb_ne hub_pos.ne'
      have hab_ne : a * b ≠ 0 := mul_ne_zero ha_ne hb_ne
      have ha_lo : (2 : ℝ) ^ ea ≤ |a| := by
        rw [abs_mul, abs_of_pos hua_pos,
          show |(ma : ℝ)| = (ma.natAbs : ℝ) by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
        calc (2 : ℝ) ^ ea = ((2 ^ (p - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by
              have hp' : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
              push_cast
              rw [← zpow_natCast, hp', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
          _ ≤ (ma.natAbs : ℝ) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hloa) hua_pos.le
      have ha_hi : |a| < (2 : ℝ) ^ (ea + 1) := by
        rw [abs_mul, abs_of_pos hua_pos,
          show |(ma : ℝ)| = (ma.natAbs : ℝ) by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
        calc (ma.natAbs : ℝ) * (2 : ℝ) ^ (ea + 1 - (p : ℤ))
            < ((2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) :=
              mul_lt_mul_of_pos_right (by exact_mod_cast hhia) hua_pos
          _ = (2 : ℝ) ^ (ea + 1) := by
              push_cast
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
      have hb_lo : (2 : ℝ) ^ eb ≤ |b| := by
        rw [abs_mul, abs_of_pos hub_pos,
          show |(mb : ℝ)| = (mb.natAbs : ℝ) by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
        calc (2 : ℝ) ^ eb = ((2 ^ (p - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ)) := by
              have hp' : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
              push_cast
              rw [← zpow_natCast, hp', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
          _ ≤ (mb.natAbs : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlob) hub_pos.le
      have hb_hi : |b| < (2 : ℝ) ^ (eb + 1) := by
        rw [abs_mul, abs_of_pos hub_pos,
          show |(mb : ℝ)| = (mb.natAbs : ℝ) by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
        calc (mb.natAbs : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ))
            < ((2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ)) :=
              mul_lt_mul_of_pos_right (by exact_mod_cast hhib) hub_pos
          _ = (2 : ℝ) ^ (eb + 1) := by
              push_cast
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
      set eprod : ℤ := binadeExponent (a * b)
      have hiff := (binadeExponent_eq_iff hab_ne).mp rfl
      have heprod_lo : ea + eb ≤ eprod := by
        have hlt : (2 : ℝ) ^ (ea + eb) < (2 : ℝ) ^ (eprod + 1) := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          calc (2 : ℝ) ^ ea * (2 : ℝ) ^ eb ≤ |a| * |b| :=
                mul_le_mul ha_lo hb_lo (by positivity) (by positivity)
            _ = |a * b| := (abs_mul a b).symm
            _ < (2 : ℝ) ^ (eprod + 1) := hiff.2
        have : ea + eb < eprod + 1 :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
        omega
      have heprod_hi : eprod ≤ ea + eb + 1 := by
        have hlt : (2 : ℝ) ^ eprod < (2 : ℝ) ^ (ea + eb + 2) := by
          rw [show ea + eb + 2 = (ea + 1) + (eb + 1) by ring,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          calc (2 : ℝ) ^ eprod ≤ |a * b| := hiff.1
            _ = |a| * |b| := abs_mul a b
            _ < (2 : ℝ) ^ (ea + 1) * (2 : ℝ) ^ (eb + 1) :=
                mul_lt_mul'' ha_hi hb_hi (abs_nonneg a) (abs_nonneg b)
        have : eprod < ea + eb + 2 :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
        omega
      set kprod : ℤ := ea + eb + 2 - 2 * (p : ℤ)
      have hab_grid : a * b = ((ma * mb : ℤ) : ℝ) * (2 : ℝ) ^ kprod := by
        dsimp [a, b, kprod]
        push_cast
        calc (ma : ℝ) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) * ((mb : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ)))
            = (ma : ℝ) * (mb : ℝ) *
                ((2 : ℝ) ^ (ea + 1 - (p : ℤ)) * (2 : ℝ) ^ (eb + 1 - (p : ℤ))) := by ring
          _ = (ma : ℝ) * (mb : ℝ) * (2 : ℝ) ^ (ea + eb + 2 - 2 * (p : ℤ)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring
      set mp : ℤ := roundEven ((a * b) / binadeUlp p (a * b))
      have hrn_grid : rnBinade p (a * b) =
          ((mp * (2 ^ (eprod + 1 - (p : ℤ) - kprod).toNat : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ kprod := by
        have hs : ((eprod + 1 - (p : ℤ) - kprod).toNat : ℤ) = eprod + 1 - (p : ℤ) - kprod :=
          Int.toNat_of_nonneg (by dsimp [kprod]; omega)
        have h1 : rnBinade p (a * b) = (mp : ℝ) * (2 : ℝ) ^ (eprod + 1 - (p : ℤ)) := by
          dsimp [mp, eprod]
          rw [rnBinade_of_ne_zero p hab_ne, binadeUlp_of_ne_zero p hab_ne]
        rw [h1]; push_cast
        rw [mul_assoc, ← zpow_natCast, hs, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; ring
      have herr_grid : twoProdErr p a b =
          ((ma * mb - mp * (2 ^ (eprod + 1 - (p : ℤ) - kprod).toNat : ℤ) : ℤ) : ℝ) *
            (2 : ℝ) ^ kprod := by
        rw [twoProdErr_def, hrn_grid, hab_grid]; push_cast; ring
      have herr_lt : |twoProdErr p a b| < (2 : ℝ) ^ (kprod + (p : ℤ)) := by
        have hle : |twoProdErr p a b| ≤ binadeUlp p (a * b) / 2 := by
          rw [twoProdErr_def, abs_sub_comm]
          exact abs_rnBinade_sub_le_half_ulp p (a * b)
        have hhalf : binadeUlp p (a * b) / 2 = (2 : ℝ) ^ (eprod - (p : ℤ)) := by
          rw [binadeUlp_of_ne_zero p hab_ne,
            show eprod + 1 - (p : ℤ) = (eprod - (p : ℤ)) + 1 by ring,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_div_cancel_right₀ _ (by norm_num)]
        have hlt : (2 : ℝ) ^ (eprod - (p : ℤ)) < (2 : ℝ) ^ (kprod + (p : ℤ)) :=
          zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by dsimp [kprod]; omega)
        linarith
      refine isBinaryFloat_of_int_mul_zpow_of_abs_lt hp1
        (M := ma * mb - mp * (2 ^ (eprod + 1 - (p : ℤ) - kprod).toNat : ℤ))
        (k := kprod + (p : ℤ) - 1) ?_ ?_
      · convert herr_grid using 2; dsimp [kprod]; ring
      · convert herr_lt using 2; dsimp [kprod]; ring

/-- Under `2 ≤ p`, rounding the FMA expression `a * b + (-rnBinade p (a * b))` computes
`twoProdErr p a b` without further rounding error. -/
theorem rnBinade_fma_twoProdErr {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    rnBinade p (a * b + (-rnBinade p (a * b))) = twoProdErr p a b := by
  have heq : a * b + (-rnBinade p (a * b)) = twoProdErr p a b := by
    rw [twoProdErr_def]; ring
  rw [heq]
  exact rnBinade_eq_self_of_isBinaryFloat (by omega) (isBinaryFloat_twoProdErr hp ha hb)

end TwoProd

/-! ### Markstein's exact FMA division and square-root residuals -/

section MarksteinResiduals

private lemma isBinaryFloat_one_sub_mul_rnBinade_inv_pos {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx_pos : 0 < x) :
    IsBinaryFloat p (1 - x * rnBinade p x⁻¹) := by
  have hp1 : 1 ≤ p := by omega
  set e : ℤ := binadeExponent x
  have he_lo : (2 : ℝ) ^ e ≤ x := by
    dsimp [e]; simpa [abs_of_pos hx_pos] using zpow_binadeExponent_le_abs hx_pos.ne'
  have he_hi : x < (2 : ℝ) ^ (e + 1) := by
    dsimp [e]; simpa [abs_of_pos hx_pos] using abs_lt_zpow_binadeExponent_add_one hx_pos.ne'
  rcases he_lo.eq_or_lt with hpow | hstrict
  · rw [← hpow, ← zpow_neg, rnBinade_zpow_two hp1 (-e), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero, sub_self]
    exact isBinaryFloat_zero p
  · have hxinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    have hxinv_lo : (2 : ℝ) ^ (-e - 1) ≤ x⁻¹ := by
      rw [show -e - 1 = -(e + 1) by ring, zpow_neg]
      exact inv_anti₀ hx_pos he_hi.le
    have hxinv_hi : x⁻¹ < (2 : ℝ) ^ (-e) := by
      rw [zpow_neg]
      exact inv_strictAnti₀ (by positivity) hstrict
    have hexp_inv : binadeExponent x⁻¹ = -e - 1 := by
      rw [binadeExponent_eq_iff hxinv_pos.ne', abs_of_pos hxinv_pos]
      exact ⟨hxinv_lo, by simpa [sub_add_cancel] using hxinv_hi⟩
    obtain ⟨mx, hmx⟩ := isBinaryFloat_exists_int_mul_zpow_le hp1 hx (fun _ ↦ le_rfl)
    set my : ℤ := roundEven (x⁻¹ / binadeUlp p x⁻¹)
    have hy_grid : rnBinade p x⁻¹ = (my : ℝ) * (2 : ℝ) ^ (-e - (p : ℤ)) := by
      dsimp [my]
      rw [rnBinade_of_ne_zero p hxinv_pos.ne', binadeUlp_of_ne_zero p hxinv_pos.ne', hexp_inv]
      congr 2; ring
    have h1_grid : (1 : ℝ) = ((2 ^ (2 * p - 1) : ℤ) : ℝ) * (2 : ℝ) ^ (1 - 2 * (p : ℤ)) := by
      have hp' : ((2 * p - 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 := by omega
      push_cast
      rw [← zpow_natCast, hp', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (2 * (p : ℤ) - 1) + (1 - 2 * (p : ℤ)) = 0 by ring, zpow_zero]
    have hres_grid : 1 - x * rnBinade p x⁻¹ =
        (((2 ^ (2 * p - 1) : ℤ) - mx * my : ℤ) : ℝ) * (2 : ℝ) ^ (1 - 2 * (p : ℤ)) := by
      rw [h1_grid, hy_grid, hmx]
      push_cast
      calc ((2 : ℝ) ^ (2 * p - 1)) * (2 : ℝ) ^ (1 - 2 * (p : ℤ)) -
            (mx : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) * ((my : ℝ) * (2 : ℝ) ^ (-e - (p : ℤ)))
          = ((2 : ℝ) ^ (2 * p - 1)) * (2 : ℝ) ^ (1 - 2 * (p : ℤ)) -
              (mx : ℝ) * (my : ℝ) *
                ((2 : ℝ) ^ (e + 1 - (p : ℤ)) * (2 : ℝ) ^ (-e - (p : ℤ))) := by ring
        _ = ((2 : ℝ) ^ (2 * p - 1) - (mx : ℝ) * (my : ℝ)) * (2 : ℝ) ^ (1 - 2 * (p : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              show e + 1 - (p : ℤ) + (-e - (p : ℤ)) = 1 - 2 * (p : ℤ) by ring]; ring
    have hres_lt : |1 - x * rnBinade p x⁻¹| < (2 : ℝ) ^ (1 - (p : ℤ)) := by
      have hdiff : 1 - x * rnBinade p x⁻¹ = x * (x⁻¹ - rnBinade p x⁻¹) := by
        rw [mul_sub, mul_inv_cancel₀ hx_pos.ne']
      have herr_inv : |x⁻¹ - rnBinade p x⁻¹| ≤ (2 : ℝ) ^ (-e - (p : ℤ) - 1) := by
        rw [abs_sub_comm]
        refine le_trans (abs_rnBinade_sub_le_half_ulp p x⁻¹) ?_
        rw [binadeUlp_of_ne_zero p hxinv_pos.ne', hexp_inv,
          show -e - 1 + 1 - (p : ℤ) = (-e - (p : ℤ) - 1) + 1 by ring,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_div_cancel_right₀ _ (by norm_num)]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-e - (p : ℤ) - 1) := by positivity
      rw [hdiff, abs_mul, abs_of_pos hx_pos]
      calc x * |x⁻¹ - rnBinade p x⁻¹|
          < (2 : ℝ) ^ (e + 1) * (2 : ℝ) ^ (-e - (p : ℤ) - 1) :=
            mul_lt_mul_of_lt_of_le_of_nonneg_of_pos he_hi herr_inv hx_pos.le hpos2
        _ = (2 : ℝ) ^ (-(p : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        _ < (2 : ℝ) ^ (1 - (p : ℤ)) :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    refine isBinaryFloat_of_int_mul_zpow_of_abs_lt hp1
      (M := (2 ^ (2 * p - 1) : ℤ) - mx * my) (k := -(p : ℤ)) ?_ ?_
    · convert hres_grid using 2; ring
    · convert hres_lt using 2; ring

/-- **Markstein's division residual lemma**: for radix-2 precision `2 ≤ p` and a nonzero
precision-`p` binary float `x`, `1 - x * rnBinade p x⁻¹` is an exact precision-`p` binary
float. -/
theorem isBinaryFloat_one_sub_mul_rnBinade_inv {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    IsBinaryFloat p (1 - x * rnBinade p x⁻¹) := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hpos := isBinaryFloat_one_sub_mul_rnBinade_inv_pos hp hx.neg (neg_pos.mpr hx_neg)
    rwa [inv_neg, rnBinade_neg, neg_mul_neg] at hpos
  · exact absurd rfl hx0
  · exact isBinaryFloat_one_sub_mul_rnBinade_inv_pos hp hx hx_pos

/-- Under `2 ≤ p` and `x ≠ 0`, rounding the FMA expression `-x * rnBinade p x⁻¹ + 1` computes
`1 - x * rnBinade p x⁻¹` without further rounding error. -/
theorem rnBinade_fma_neg_mul_inv_one {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    rnBinade p (-x * rnBinade p x⁻¹ + 1) = 1 - x * rnBinade p x⁻¹ := by
  have heq : -x * rnBinade p x⁻¹ + 1 = 1 - x * rnBinade p x⁻¹ := by ring
  rw [heq]
  exact rnBinade_eq_self_of_isBinaryFloat (by omega)
    (isBinaryFloat_one_sub_mul_rnBinade_inv hp hx hx0)

/-- Scaled Markstein division residual: for `2 ≤ p` and a nonzero precision-`p` binary float `x`,
`1 / 2 - (1 / 2) * x * rnBinade p x⁻¹` is an exact precision-`p` binary float. -/
theorem isBinaryFloat_half_sub_half_mul_rnBinade_inv {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    IsBinaryFloat p (1 / 2 - (1 / 2) * x * rnBinade p x⁻¹) := by
  have heq : 1 / 2 - (1 / 2) * x * rnBinade p x⁻¹ = (1 - x * rnBinade p x⁻¹) / 2 := by ring
  rw [heq]
  exact (isBinaryFloat_one_sub_mul_rnBinade_inv hp hx hx0).div_two (by omega)

/-- Under `2 ≤ p` and `x ≠ 0`, rounding the FMA expression `(-(1 / 2) * x) * rnBinade p x⁻¹ + 1 / 2`
computes `1 / 2 - (1 / 2) * x * rnBinade p x⁻¹` without further rounding error. -/
theorem rnBinade_fma_neg_half_mul_inv_half {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    rnBinade p ((-(1 / 2) * x) * rnBinade p x⁻¹ + 1 / 2) =
      1 / 2 - (1 / 2) * x * rnBinade p x⁻¹ := by
  have heq : (-(1 / 2) * x) * rnBinade p x⁻¹ + 1 / 2 =
      1 / 2 - (1 / 2) * x * rnBinade p x⁻¹ := by ring
  rw [heq]
  exact rnBinade_eq_self_of_isBinaryFloat (by omega)
    (isBinaryFloat_half_sub_half_mul_rnBinade_inv hp hx hx0)

/-- **Markstein's square-root residual lemma**: for radix-2 precision `2 ≤ p` and a nonnegative
precision-`p` binary float `r`, `(rnBinade p (Real.sqrt r)) ^ 2 - r` is an exact precision-`p`
binary float. -/
theorem isBinaryFloat_rnBinade_sqrt_sq_sub {p : ℕ} (hp : 2 ≤ p) {r : ℝ}
    (hr : IsBinaryFloat p r) (hr0 : 0 ≤ r) :
    IsBinaryFloat p ((rnBinade p (Real.sqrt r)) ^ 2 - r) := by
  have hp1 : 1 ≤ p := by omega
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp
  · set e : ℤ := binadeExponent r
    have he_lo : (2 : ℝ) ^ e ≤ r := by
      dsimp [e]; simpa [abs_of_pos hr_pos] using zpow_binadeExponent_le_abs hr_pos.ne'
    have he_hi : r < (2 : ℝ) ^ (e + 1) := by
      dsimp [e]; simpa [abs_of_pos hr_pos] using abs_lt_zpow_binadeExponent_add_one hr_pos.ne'
    set q : ℤ := e / 2
    have hq_bounds : 2 * q ≤ e ∧ e ≤ 2 * q + 1 := ⟨Int.mul_ediv_self_le (by norm_num), by omega⟩
    have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hsqrt_lo : (2 : ℝ) ^ q ≤ Real.sqrt r := by
      have h2q : (2 : ℝ) ^ (2 * q) ≤ r :=
        le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq_bounds.1) he_lo
      rw [show (2 : ℝ) ^ q = Real.sqrt ((2 : ℝ) ^ (2 * q)) by
        rw [show 2 * q = q * 2 by ring, zpow_mul, zpow_two, Real.sqrt_mul_self (by positivity)]]
      exact Real.sqrt_le_sqrt h2q
    have hsqrt_hi : Real.sqrt r < (2 : ℝ) ^ (q + 1) := by
      have h2q2 : r < (2 : ℝ) ^ (2 * (q + 1)) :=
        lt_of_lt_of_le he_hi (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      rw [show (2 : ℝ) ^ (q + 1) = Real.sqrt ((2 : ℝ) ^ (2 * (q + 1))) by
        rw [show 2 * (q + 1) = (q + 1) * 2 by ring, zpow_mul, zpow_two,
          Real.sqrt_mul_self (by positivity)]]
      exact Real.sqrt_lt_sqrt hr_pos.le h2q2
    have hexp_sqrt : binadeExponent (Real.sqrt r) = q := by
      rw [binadeExponent_eq_iff hsqrt_pos.ne', abs_of_pos hsqrt_pos]
      exact ⟨hsqrt_lo, hsqrt_hi⟩
    set s : ℝ := rnBinade p (Real.sqrt r)
    set ms : ℤ := roundEven (Real.sqrt r / binadeUlp p (Real.sqrt r))
    have hs_grid : s = (ms : ℝ) * (2 : ℝ) ^ (q + 1 - (p : ℤ)) := by
      dsimp [s, ms]
      rw [rnBinade_of_ne_zero p hsqrt_pos.ne', binadeUlp_of_ne_zero p hsqrt_pos.ne', hexp_sqrt]
    obtain ⟨mr, hmr⟩ := isBinaryFloat_exists_int_mul_zpow_le hp1 hr (fun _ ↦ hq_bounds.1)
    set k : ℤ := 2 * q + 2 - 2 * (p : ℤ)
    have hs2_grid : s ^ 2 = ((ms ^ 2 : ℤ) : ℝ) * (2 : ℝ) ^ k := by
      rw [hs_grid]; push_cast
      calc ((ms : ℝ) * (2 : ℝ) ^ (q + 1 - (p : ℤ))) ^ 2
          = (ms : ℝ) ^ 2 * ((2 : ℝ) ^ (q + 1 - (p : ℤ)) * (2 : ℝ) ^ (q + 1 - (p : ℤ))) := by ring
        _ = (ms : ℝ) ^ 2 * (2 : ℝ) ^ k := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; dsimp [k]; ring
    have hr_grid : r = ((mr * (2 ^ (p - 1) : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ k := by
      have hp' : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [hmr]; push_cast
      rw [mul_assoc, ← zpow_natCast, hp', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; dsimp [k]; ring
    have hres_grid : s ^ 2 - r = ((ms ^ 2 - mr * (2 ^ (p - 1) : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ k := by
      rw [hs2_grid, hr_grid]; push_cast; ring
    have hs_bounds := rnBinade_mem_closed_binade hp1 hsqrt_pos
    rw [hexp_sqrt] at hs_bounds
    have hs_le_hi : s ≤ (2 : ℝ) ^ (q + 1) := hs_bounds.2
    have hsum_pos : 0 < s + Real.sqrt r := by
      have hs_nn : 0 ≤ s := le_trans (by positivity) hs_bounds.1
      linarith
    have hsum_lt : s + Real.sqrt r < (2 : ℝ) ^ (q + 2) := by
      have h2 : (2 : ℝ) ^ (q + 2) = (2 : ℝ) ^ (q + 1) + (2 : ℝ) ^ (q + 1) := by
        rw [show q + 2 = (q + 1) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      linarith
    have hdiff_le : |s - Real.sqrt r| ≤ (2 : ℝ) ^ (q - (p : ℤ)) := by
      refine le_trans (abs_rnBinade_sub_le_half_ulp p (Real.sqrt r)) ?_
      rw [binadeUlp_of_ne_zero p hsqrt_pos.ne', hexp_sqrt,
        show q + 1 - (p : ℤ) = (q - (p : ℤ)) + 1 by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_div_cancel_right₀ _ (by norm_num)]
    have hres_lt : |s ^ 2 - r| < (2 : ℝ) ^ (k + (p : ℤ)) := by
      have hfac : s ^ 2 - r = (s - Real.sqrt r) * (s + Real.sqrt r) := by
        have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
        linarith [show (s - Real.sqrt r) * (s + Real.sqrt r) = s ^ 2 - Real.sqrt r ^ 2 by ring]
      rw [hfac, abs_mul, abs_of_pos hsum_pos]
      calc |s - Real.sqrt r| * (s + Real.sqrt r)
          ≤ (2 : ℝ) ^ (q - (p : ℤ)) * (s + Real.sqrt r) :=
            mul_le_mul_of_nonneg_right hdiff_le hsum_pos.le
        _ < (2 : ℝ) ^ (q - (p : ℤ)) * (2 : ℝ) ^ (q + 2) :=
            mul_lt_mul_of_pos_left hsum_lt (by positivity)
        _ = (2 : ℝ) ^ (k + (p : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; dsimp [k]; ring
    refine isBinaryFloat_of_int_mul_zpow_of_abs_lt hp1
      (M := ms ^ 2 - mr * (2 ^ (p - 1) : ℤ)) (k := k + (p : ℤ) - 1) ?_ ?_
    · convert hres_grid using 2; dsimp [k]; ring
    · convert hres_lt using 2; dsimp [k]; ring

/-- Under `2 ≤ p` and `0 ≤ r`, rounding the FMA expression
`rnBinade p (Real.sqrt r) * rnBinade p (Real.sqrt r) + (-r)` computes
`(rnBinade p (Real.sqrt r)) ^ 2 - r` without further rounding error. -/
theorem rnBinade_fma_sqrt_sq_sub {p : ℕ} (hp : 2 ≤ p) {r : ℝ}
    (hr : IsBinaryFloat p r) (hr0 : 0 ≤ r) :
    rnBinade p (rnBinade p (Real.sqrt r) * rnBinade p (Real.sqrt r) + (-r)) =
      (rnBinade p (Real.sqrt r)) ^ 2 - r := by
  have heq : rnBinade p (Real.sqrt r) * rnBinade p (Real.sqrt r) + (-r) =
      (rnBinade p (Real.sqrt r)) ^ 2 - r := by ring
  rw [heq]
  exact rnBinade_eq_self_of_isBinaryFloat (by omega) (isBinaryFloat_rnBinade_sqrt_sq_sub hp hr hr0)

end MarksteinResiduals

end FloatingPoint
