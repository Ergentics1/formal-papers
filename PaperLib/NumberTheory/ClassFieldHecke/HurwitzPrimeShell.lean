module

public import PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.Hurwitz
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Hurwitz Quaternion Prime Norm Shells and Three-Squares Counts at Prime Squares

This module establishes the Hurwitz quaternion prime norm-shell count and the formula for
representations of odd prime squares as sums of three integer squares
`r3 n = #{(x, y, z) ∈ ℤ³ | x² + y² + z² = n}`:
- `card_normShell_of_odd_prime`: for every odd prime `p`,
  `(HurwitzQuaternion.normShell p).card = 24 * (p + 1)`.
- `r3_prime_sq_sub_six`: for every odd prime `q`,
  `r3 (q ^ 2) - 6 = 6 * (if q % 4 = 1 then q - 1 else q + 1)`, proved via the prime norm shell
  `HurwitzQuaternion.normShell q` and the conjugation map `π ↦ star π * i * π`.
-/

public section

open scoped Quaternion
open HurwitzQuaternion

namespace TauCeti.GaussThreeSquares

/-! ### Part 1: Hurwitz Quaternion Right GCD and Prime Norm Shells -/

private def CoordDvd (m : ℤ) (x : HurwitzQuaternion) : Prop :=
  m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c ∧ m ∣ x.d

private instance instDecidablePredCoordDvd (m : ℤ) : DecidablePred (CoordDvd m) :=
  fun x ↦ inferInstanceAs (Decidable (m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c ∧ m ∣ x.d))

private lemma intCast_mul_comm (m : ℤ) (x : HurwitzQuaternion) :
    (m : HurwitzQuaternion) * x = x * (m : HurwitzQuaternion) := by
  ext <;> simp [mul_comm]

private lemma star_intCast (m : ℤ) : star (m : HurwitzQuaternion) = m := by
  ext <;> simp

private lemma coordDvd_iff_exists_mul {m : ℤ} {x : HurwitzQuaternion} :
    CoordDvd m x ↔ ∃ q : HurwitzQuaternion, x = (m : HurwitzQuaternion) * q := by
  refine ⟨fun ⟨⟨qa, ha⟩, ⟨qb, hb⟩, ⟨qc, hc⟩, ⟨qd, hd⟩⟩ ↦
    ⟨⟨qa, qb, qc, qd⟩, by ext <;> simp [ha, hb, hc, hd]⟩, ?_⟩
  rintro ⟨q, rfl⟩
  exact ⟨⟨q.a, by simp⟩, ⟨q.b, by simp⟩, ⟨q.c, by simp⟩, ⟨q.d, by simp⟩⟩

private lemma CoordDvd.mul_right {m : ℤ} {x : HurwitzQuaternion} (hx : CoordDvd m x)
    (y : HurwitzQuaternion) : CoordDvd m (x * y) := by
  obtain ⟨q, rfl⟩ := coordDvd_iff_exists_mul.mp hx
  exact coordDvd_iff_exists_mul.mpr ⟨q * y, by rw [mul_assoc]⟩

private lemma CoordDvd.mul_left {m : ℤ} {y : HurwitzQuaternion} (hy : CoordDvd m y)
    (x : HurwitzQuaternion) : CoordDvd m (x * y) := by
  obtain ⟨q, rfl⟩ := coordDvd_iff_exists_mul.mp hy
  exact coordDvd_iff_exists_mul.mpr ⟨x * q, by rw [← mul_assoc, ← intCast_mul_comm, mul_assoc]⟩

private lemma CoordDvd.add {m : ℤ} {x y : HurwitzQuaternion}
    (hx : CoordDvd m x) (hy : CoordDvd m y) : CoordDvd m (x + y) :=
  ⟨dvd_add hx.1 hy.1, dvd_add hx.2.1 hy.2.1, dvd_add hx.2.2.1 hy.2.2.1,
    dvd_add hx.2.2.2 hy.2.2.2⟩

private lemma CoordDvd.star {m : ℤ} {x : HurwitzQuaternion} (hx : CoordDvd m x) :
    CoordDvd m (star x) :=
  ⟨dvd_add hx.1 hx.2.2.2, hx.2.1.neg_right, hx.2.2.1.neg_right, hx.2.2.2.neg_right⟩

theorem mul_left_cancel_hurwitz {a x y : HurwitzQuaternion} (ha : a ≠ 0)
    (h : a * x = a * y) : x = y := by
  apply toRatQuaternion_injective
  have ha' : toRatQuaternion a ≠ 0 := fun h0 ↦ ha (toRatQuaternion_injective (by simpa using h0))
  have h' : toRatQuaternion a * toRatQuaternion x = toRatQuaternion a * toRatQuaternion y := by
    rw [← map_mul, ← map_mul, h]
  exact mul_left_cancel₀ ha' h'

private lemma mul_right_cancel_hurwitz {a x y : HurwitzQuaternion} (ha : a ≠ 0)
    (h : x * a = y * a) : x = y := by
  apply toRatQuaternion_injective
  have ha' : toRatQuaternion a ≠ 0 := fun h0 ↦ ha (toRatQuaternion_injective (by simpa using h0))
  have h' : toRatQuaternion x * toRatQuaternion a = toRatQuaternion y * toRatQuaternion a := by
    rw [← map_mul, ← map_mul, h]
  exact mul_right_cancel₀ ha' h'

theorem intCast_ne_zero {m : ℤ} (hm : m ≠ 0) : (m : HurwitzQuaternion) ≠ 0 :=
  fun h ↦ hm (by simpa using congrArg HurwitzQuaternion.a h)

private lemma exists_right_gcd_aux :
    ∀ n : ℕ, ∀ x y : HurwitzQuaternion, y.normSq.natAbs = n →
      ∃ d u v : HurwitzQuaternion, u * x + v * y = d ∧
        (∃ x', x = x' * d) ∧ ∃ y', y = y' * d := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hn
    by_cases hy : y = 0
    · subst hy; exact ⟨x, 1, 0, by simp, ⟨1, by simp⟩, ⟨0, by simp⟩⟩
    · obtain ⟨q, hq⟩ := exists_normSq_sub_mul_lt x hy; set r := x - q * y
      have hr_nn := normSq_nonneg r; have hy_nn := normSq_nonneg y
      obtain ⟨d, u, v, hbez, ⟨y', hy'⟩, ⟨r', hr'⟩⟩ := ih r.normSq.natAbs (by omega) y r rfl
      refine ⟨d, v, u - v * q, ?_, ⟨q * y' + r', ?_⟩, ⟨y', hy'⟩⟩
      · rw [sub_mul, mul_assoc, ← hbez]; ext <;> simp [r] <;> ring
      · have hxr : x = q * y + r := by simp [r]
        rw [hxr, hy', hr', add_mul, mul_assoc]

private lemma exists_right_gcd_bezout (x y : HurwitzQuaternion) :
    ∃ d u v : HurwitzQuaternion, u * x + v * y = d ∧
      (∃ x', x = x' * d) ∧ ∃ y', y = y' * d :=
  exists_right_gcd_aux y.normSq.natAbs x y rfl

private lemma exists_normShell_orbit_of_prime_dvd_normSq {p : ℕ} (hp : p.Prime)
    {v : HurwitzQuaternion} (hdvd : (p : ℤ) ∣ v.normSq) (hndvd : ¬ CoordDvd p v) :
    ∃ π₀ ∈ normShell p, CoordDvd p (v * star π₀) ∧
      ∀ π : HurwitzQuaternion,
        (π ∈ normShell p ∧ CoordDvd p (v * star π)) ↔ ∃ u ∈ normShell 1, π = u * π₀ := by
  obtain ⟨π₀, u₀, w₀, hbez, ⟨v', hv'⟩, ⟨p', hp'⟩⟩ :=
    exists_right_gcd_bezout v ((p : ℤ) : HurwitzQuaternion)
  have hnorm_p' : p'.normSq * π₀.normSq = (p : ℤ) ^ 2 := by
    have h := congrArg normSq hp'; rw [normSq_intCast, normSq_mul] at h; exact h.symm
  have hπ₀_pos : 0 < π₀.normSq := by
    by_contra hle
    have h0 : π₀ = 0 := normSq_eq_zero_iff.mp (by have := normSq_nonneg π₀; omega)
    rw [h0, mul_zero] at hp'
    have ha0 := congrArg a hp'; rw [a_intCast, a_zero] at ha0
    exact hp.ne_zero (Int.ofNat.inj ha0)
  have hπ₀_nat : π₀.normSq.toNat ∣ p ^ 2 := by
    refine ⟨p'.normSq.toNat, ?_⟩; have hp'_nn := normSq_nonneg p'
    zify; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hp'_nn]; linarith
  have hπ₀_eq_p : π₀.normSq = p := by
    rcases (Nat.dvd_prime_pow hp).mp hπ₀_nat with ⟨k, hk_le, hk_eq⟩
    have hk_int : π₀.normSq = (p : ℤ) ^ k := by
      have := Int.toNat_of_nonneg (le_of_lt hπ₀_pos)
      rw [hk_eq] at this; exact_mod_cast this.symm
    interval_cases k
    · exfalso; simp only [pow_zero] at hk_int
      have hcov : CoordDvd p (v * star v) := by
        rw [mul_star_self]; obtain ⟨m, hm⟩ := hdvd
        exact coordDvd_iff_exists_mul.mpr ⟨m, by ext <;> simp [hm]⟩
      have hbez_v : u₀ * (v * star v) + w₀ * (((p : ℤ) : HurwitzQuaternion) * star v) =
          π₀ * star v := by rw [← mul_assoc, ← mul_assoc, ← add_mul, hbez]
      have hdvd_rhs : CoordDvd p (π₀ * star v) := by
        rw [← hbez_v]
        exact (hcov.mul_left u₀).add
          ((coordDvd_iff_exists_mul.mpr ⟨1, by simp⟩).mul_right (star v) |>.mul_left w₀)
      have hdvd_star : CoordDvd p (star v) := by
        have h1 : star π₀ * (π₀ * star v) = star v := by
          rw [← mul_assoc, star_mul_self, hk_int, Int.cast_one, one_mul]
        rw [← h1]; exact hdvd_rhs.mul_left (star π₀)
      exact hndvd (by simpa using hdvd_star.star)
    · simpa using hk_int
    · exfalso
      have hp'_one : p'.normSq = 1 := by nlinarith
      have hπ₀_dvd : CoordDvd p π₀ := coordDvd_iff_exists_mul.mpr ⟨star p', by
        calc π₀ = (star p' * p') * π₀ := by rw [star_mul_self, hp'_one, Int.cast_one, one_mul]
          _ = star p' * (p' * π₀) := mul_assoc _ _ _
          _ = ((p : ℤ) : HurwitzQuaternion) * star p' := by rw [← hp', intCast_mul_comm]⟩
      rw [hv'] at hndvd; exact hndvd (hπ₀_dvd.mul_left v')
  have hmem_π₀ : π₀ ∈ normShell p := mem_normShell_iff.mpr hπ₀_eq_p
  have hdvd_π₀ : CoordDvd p (v * star π₀) := coordDvd_iff_exists_mul.mpr
    ⟨v', by rw [hv', mul_assoc, mul_star_self, hπ₀_eq_p, intCast_mul_comm]⟩
  refine ⟨π₀, hmem_π₀, hdvd_π₀, fun π ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hπ_mem, hπ_dvd⟩
    have hπ_norm : π.normSq = p := mem_normShell_iff.mp hπ_mem
    have hp_dvd_prod : CoordDvd p (π₀ * star π) := by
      have hprod : π₀ * star π =
          u₀ * (v * star π) + ((p : ℤ) : HurwitzQuaternion) * (w₀ * star π) := by
        rw [← hbez, add_mul, mul_assoc, ← intCast_mul_comm (p : ℤ) w₀, mul_assoc]
      rw [hprod]
      exact (hπ_dvd.mul_left u₀).add (coordDvd_iff_exists_mul.mpr ⟨w₀ * star π, rfl⟩)
    obtain ⟨u', hu'⟩ := coordDvd_iff_exists_mul.mp hp_dvd_prod
    have hu'_norm : u'.normSq = 1 := by
      have h := congrArg normSq hu'
      rw [normSq_mul, normSq_star, normSq_mul, normSq_intCast, hπ₀_eq_p, hπ_norm] at h
      have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos; nlinarith
    refine ⟨star u', mem_normShell_iff.mpr (by rw [normSq_star, hu'_norm]; rfl), ?_⟩
    have hmul : ((p : ℤ) : HurwitzQuaternion) * π =
        ((p : ℤ) : HurwitzQuaternion) * (star u' * π₀) := by
      calc ((p : ℤ) : HurwitzQuaternion) * π
          = π * (star π₀ * π₀) := by rw [star_mul_self, hπ₀_eq_p, intCast_mul_comm]
        _ = star (π₀ * star π) * π₀ := by simp [mul_assoc]
        _ = star (((p : ℤ) : HurwitzQuaternion) * u') * π₀ := by rw [hu']
        _ = ((p : ℤ) : HurwitzQuaternion) * (star u' * π₀) := by
              rw [star_mul, star_intCast, ← mul_assoc, intCast_mul_comm (p : ℤ) (star u'),
                mul_assoc]
    exact mul_left_cancel_hurwitz (intCast_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero)) hmul
  · rintro ⟨u, hu_mem, rfl⟩
    have hu_norm : u.normSq = 1 := mem_normShell_iff.mp hu_mem
    refine ⟨mem_normShell_iff.mpr
      (by rw [normSq_mul, hu_norm, one_mul, mem_normShell_iff.mp hmem_π₀]), ?_⟩
    rw [star_mul, ← mul_assoc]; exact hdvd_π₀.mul_right (star u)

private lemma card_normShell_filter_coordDvd_mul_star {p : ℕ} (hp : p.Prime)
    {v : HurwitzQuaternion} (hdvd : (p : ℤ) ∣ v.normSq) (hndvd : ¬ CoordDvd p v) :
    ((normShell p).filter fun π ↦ CoordDvd p (v * star π)).card = 24 := by
  obtain ⟨π₀, hπ₀_mem, _, horbit⟩ := exists_normShell_orbit_of_prime_dvd_normSq hp hdvd hndvd
  have hπ₀_ne : π₀ ≠ 0 := normSq_pos_iff.mp (by
    rw [mem_normShell_iff.mp hπ₀_mem]; exact Int.natCast_pos.mpr hp.pos)
  have heq : ((normShell p).filter fun π ↦ CoordDvd p (v * star π)) =
      (normShell 1).image (fun u ↦ u * π₀) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_image, horbit]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ mul_right_cancel_hurwitz hπ₀_ne h),
    card_normShell_one]

private instance instFintypeQuaternionZMod {p : ℕ} [Fact p.Prime] : Fintype ℍ[ZMod p] :=
  Fintype.ofEquiv _ (QuaternionAlgebra.equivTuple (-1) 0 (-1)).symm

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

private abbrev Mat2 (p : ℕ) := (ZMod p × ZMod p) × (ZMod p × ZMod p)

private def matMul {p : ℕ} (A B : Mat2 p) : Mat2 p :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

private def matDet {p : ℕ} (A : Mat2 p) : ZMod p := A.1.1 * A.2.2 - A.1.2 * A.2.1

private def matAdj {p : ℕ} (A : Mat2 p) : Mat2 p := ((A.2.2, -A.1.2), (-A.2.1, A.1.1))

private def quatToMat2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) : ℍ[ZMod p] ≃ Mat2 p where
  toFun q :=
    ((q.re + s * q.imI + t * q.imJ, t * q.imI - s * q.imJ + q.imK),
     (t * q.imI - s * q.imJ - q.imK, q.re - s * q.imI - t * q.imJ))
  invFun M :=
    let u := (M.1.1 - M.2.2) / 2
    let v := (M.1.2 + M.2.1) / 2
    ⟨(M.1.1 + M.2.2) / 2, -(s * u + t * v), -(t * u - s * v), (M.1.2 - M.2.1) / 2⟩
  left_inv q := by
    have h2 := zmod_two_ne_zero hp2
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> dsimp <;> field_simp
    · ring
    · linear_combination -2 * q.imI * hst
    · linear_combination -2 * q.imJ * hst
    · ring
  right_inv M := by
    have h2 := zmod_two_ne_zero hp2
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp <;> field_simp
    · linear_combination -(M.1.1 - M.2.2) * hst
    · linear_combination -(M.1.2 + M.2.1) * hst
    · linear_combination -(M.1.2 + M.2.1) * hst
    · linear_combination (M.1.1 - M.2.2) * hst

private lemma quatToMat2_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) : quatToMat2 hp2 hst 0 = ((0, 0), (0, 0)) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [quatToMat2]

private lemma quatToMat2_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) (x y : ℍ[ZMod p]) :
    quatToMat2 hp2 hst (x * y) = matMul (quatToMat2 hp2 hst x) (quatToMat2 hp2 hst y) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [quatToMat2, matMul, Equiv.coe_fn_mk, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  · linear_combination -(x.imI * y.imI + x.imJ * y.imJ) * hst
  · linear_combination (x.imI * y.imJ - x.imJ * y.imI) * hst
  · linear_combination -(x.imI * y.imJ - x.imJ * y.imI) * hst
  · linear_combination -(x.imI * y.imI + x.imJ * y.imJ) * hst

private lemma quatToMat2_star {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) (x : ℍ[ZMod p]) :
    quatToMat2 hp2 hst (star x) = matAdj (quatToMat2 hp2 hst x) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [quatToMat2, matAdj, Equiv.coe_fn_mk, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star] <;> ring

private def normSqZMod {p : ℕ} (q : ℍ[ZMod p]) : ZMod p :=
  q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

private lemma matDet_quatToMat2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) (x : ℍ[ZMod p]) :
    matDet (quatToMat2 hp2 hst x) = normSqZMod x := by
  simp only [quatToMat2, matDet, normSqZMod, Equiv.coe_fn_mk]
  linear_combination -(x.imI ^ 2 + x.imJ ^ 2) * hst

private lemma card_mul_eq_zmod {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c).card =
      if c = 0 then 2 * p - 1 else p - 1 := by
  have hpart := (Finset.card_filter_add_card_filter_not
    (s := (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c))
    (p := fun x : ZMod p × ZMod p ↦ x.1 = 0)).symm
  simp only [Finset.filter_filter] at hpart; rw [hpart]
  split_ifs with hc
  · subst hc
    have h0 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = 0 ∧ x.1 = 0).card = p := by
      have heq : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = 0 ∧ x.1 = 0) =
          Finset.univ.image (fun y : ZMod p ↦ (0, y)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨_, hx⟩ ↦ ⟨y, hx.symm, rfl⟩,
          fun ⟨_, hx, _⟩ ↦ ⟨by rw [← hx, zero_mul], hx.symm⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_univ, ZMod.card]
    have h1 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦
        x.1 * x.2 = 0 ∧ ¬ x.1 = 0).card = p - 1 := by
      have heq : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = 0 ∧ ¬ x.1 = 0) =
          (Finset.univ.erase (0 : ZMod p)).image (fun x : ZMod p ↦ (x, 0)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, Prod.mk.injEq, mul_eq_zero]
        exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨x, ⟨hx, trivial⟩, rfl, (hxy.resolve_left hx).symm⟩,
          fun ⟨a, ⟨ha, _⟩, hx, hy⟩ ↦ ⟨Or.inr hy.symm, hx ▸ ha⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [h0, h1]; have := (Fact.out : p.Prime).pos; omega
  · have h0 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c ∧ x.1 = 0) = ∅ := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; rintro hxy rfl; rw [zero_mul] at hxy; exact hc hxy.symm
    have h1 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦
        x.1 * x.2 = c ∧ ¬ x.1 = 0).card = p - 1 := by
      have heq : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c ∧ ¬ x.1 = 0) =
          (Finset.univ.erase (0 : ZMod p)).image (fun x : ZMod p ↦ (x, x⁻¹ * c)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, Prod.mk.injEq]
        exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨x, ⟨hx, trivial⟩, rfl, by rw [← hxy, inv_mul_cancel_left₀ hx]⟩,
          fun ⟨a, ⟨ha, _⟩, hx, hy⟩ ↦ ⟨by rw [← hx, ← hy, mul_inv_cancel_left₀ ha], hx ▸ ha⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [h0, Finset.card_empty, zero_add, h1]

private lemma card_matDet_eq_zero {p : ℕ} [Fact p.Prime] :
    (Finset.univ.filter fun A : Mat2 p ↦ A ≠ ((0, 0), (0, 0)) ∧ matDet A = 0).card =
      (p + 1) * (p ^ 2 - 1) := by
  let swap : Mat2 p ≃ Mat2 p :=
    { toFun u := ((u.1.1, u.2.2), (u.1.2, u.2.1))
      invFun v := ((v.1.1, v.2.1), (v.2.2, v.1.2))
      left_inv _ := rfl
      right_inv _ := rfl }
  have hall : (Finset.univ.filter fun A : Mat2 p ↦ matDet A = 0).card = p ^ 3 + p ^ 2 - p := by
    have hswap : (Finset.univ.filter fun A : Mat2 p ↦ matDet A = 0).card =
        (Finset.univ.filter fun v : Mat2 p ↦ v.1.1 * v.1.2 = v.2.1 * v.2.2).card :=
      Finset.card_bij (fun u _ ↦ swap u)
        (fun u hu ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, swap,
          matDet, Equiv.coe_fn_mk, sub_eq_zero] using hu)
        (fun _ _ _ _ h ↦ swap.injective h)
        (fun v hv ↦ ⟨swap.symm v, by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, swap, matDet,
            Equiv.coe_fn_symm_mk, sub_eq_zero] using hv, swap.apply_symm_apply v⟩)
    rw [hswap]
    have hprod : (Finset.univ.filter fun v : Mat2 p ↦ v.1.1 * v.1.2 = v.2.1 * v.2.2) =
        Finset.univ.biUnion (fun x₂ : ZMod p × ZMod p ↦
          (Finset.univ.filter fun x₁ : ZMod p × ZMod p ↦ x₁.1 * x₁.2 = x₂.1 * x₂.2).image
            (fun x₁ ↦ (x₁, x₂))) := by
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨x₂, ⟨x₁, h, rfl, rfl⟩⟩, fun ⟨_, ⟨_, h, rfl, rfl⟩⟩ ↦ h⟩
    rw [hprod, Finset.card_biUnion]
    · have hsum : (∑ x₂ : ZMod p × ZMod p,
          ((Finset.univ.filter fun x₁ : ZMod p × ZMod p ↦ x₁.1 * x₁.2 = x₂.1 * x₂.2).image
            (fun x₁ ↦ (x₁, x₂))).card) =
          ∑ x₂ : ZMod p × ZMod p, if x₂.1 * x₂.2 = 0 then 2 * p - 1 else p - 1 := by
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), card_mul_eq_zmod]
      rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have h0 := card_mul_eq_zmod (p := p) 0; simp only [↓reduceIte] at h0
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hcompl : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ ¬ x.1 * x.2 = 0).card =
          (p - 1) * (p - 1) := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (ZMod p × ZMod p))) (p := fun x ↦ x.1 * x.2 = 0)
        rw [h0, Finset.card_univ, Fintype.card_prod, ZMod.card] at htot
        have hsq : (p - 1) * (p - 1) + (2 * p - 1) = p * p := by
          zify [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega]; ring
        omega
      rw [h0, hcompl]
      zify [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega, show p ≤ p ^ 3 + p ^ 2 by nlinarith]
      ring
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨_, _, heq⟩
      exact hab (Prod.mk.inj heq).2.symm
  have herase : (Finset.univ.filter fun A : Mat2 p ↦ A ≠ ((0, 0), (0, 0)) ∧ matDet A = 0) =
      (Finset.univ.filter fun A : Mat2 p ↦ matDet A = 0).erase ((0, 0), (0, 0)) := by ext A; simp
  have hmem0 : (((0 : ZMod p), (0 : ZMod p)), ((0 : ZMod p), (0 : ZMod p))) ∈
      Finset.univ.filter (fun A : Mat2 p ↦ matDet A = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [matDet]⟩
  rw [herase, Finset.card_erase_of_mem hmem0, hall]
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsub1 : 1 ≤ p ^ 2 := by nlinarith
  have hsub3 : p + 1 ≤ p ^ 3 + p ^ 2 := by nlinarith
  zify [hsub1, show p ≤ p ^ 3 + p ^ 2 by omega, show 1 ≤ p ^ 3 + p ^ 2 - p by omega]; ring

private lemma card_row_mul_zero {p : ℕ} [Fact p.Prime] {B : Mat2 p}
    (hB : B ≠ ((0, 0), (0, 0))) (hdet : matDet B = 0) :
    (Finset.univ.filter fun r : ZMod p × ZMod p ↦
      r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0).card = p := by
  have hentry : B.1.1 ≠ 0 ∨ B.1.2 ≠ 0 ∨ B.2.1 ≠ 0 ∨ B.2.2 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hB (Prod.ext (Prod.ext hall.1 hall.2.1) (Prod.ext hall.2.2.1 hall.2.2.2))
  simp only [matDet] at hdet
  rcases hentry with h11 | h12 | h21 | h22
  · have heq : (Finset.univ.filter fun r : ZMod p × ZMod p ↦
        r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0) =
        Finset.univ.image (fun y : ZMod p ↦ (-y * B.2.1 / B.1.1, y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      refine ⟨fun ⟨h1, _⟩ ↦ ⟨y, by field_simp; linear_combination -h1, rfl⟩, ?_⟩
      rintro ⟨a, rfl, rfl⟩
      exact ⟨by field_simp; ring, by field_simp; linear_combination a * hdet⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_univ, ZMod.card]
  · have heq : (Finset.univ.filter fun r : ZMod p × ZMod p ↦
        r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0) =
        Finset.univ.image (fun y : ZMod p ↦ (-y * B.2.2 / B.1.2, y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      refine ⟨fun ⟨_, h2⟩ ↦ ⟨y, by field_simp; linear_combination -h2, rfl⟩, ?_⟩
      rintro ⟨a, rfl, rfl⟩
      exact ⟨by field_simp; linear_combination -a * hdet, by field_simp; ring⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_univ, ZMod.card]
  · have heq : (Finset.univ.filter fun r : ZMod p × ZMod p ↦
        r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0) =
        Finset.univ.image (fun x : ZMod p ↦ (x, -x * B.1.1 / B.2.1)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      refine ⟨fun ⟨h1, _⟩ ↦ ⟨x, rfl, by field_simp; linear_combination -h1⟩, ?_⟩
      rintro ⟨a, rfl, rfl⟩
      exact ⟨by field_simp; ring, by field_simp; linear_combination -a * hdet⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, ZMod.card]
  · have heq : (Finset.univ.filter fun r : ZMod p × ZMod p ↦
        r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0) =
        Finset.univ.image (fun x : ZMod p ↦ (x, -x * B.1.2 / B.2.2)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      refine ⟨fun ⟨_, h2⟩ ↦ ⟨x, rfl, by field_simp; linear_combination -h2⟩, ?_⟩
      rintro ⟨a, rfl, rfl⟩
      exact ⟨by field_simp; linear_combination a * hdet, by field_simp; ring⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, ZMod.card]

private lemma card_matMul_eq_zero {p : ℕ} [Fact p.Prime] {B : Mat2 p}
    (hB : B ≠ ((0, 0), (0, 0))) (hdet : matDet B = 0) :
    (Finset.univ.filter fun A : Mat2 p ↦
      A ≠ ((0, 0), (0, 0)) ∧ matMul A B = ((0, 0), (0, 0))).card = p ^ 2 - 1 := by
  let R := Finset.univ.filter fun r : ZMod p × ZMod p ↦
    r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0
  have hprod : (Finset.univ.filter fun A : Mat2 p ↦ matMul A B = ((0, 0), (0, 0))) = R ×ˢ R := by
    ext ⟨r₁, r₂⟩; simp [R, matMul, Prod.ext_iff, and_assoc]
  have herase : (Finset.univ.filter fun A : Mat2 p ↦
      A ≠ ((0, 0), (0, 0)) ∧ matMul A B = ((0, 0), (0, 0))) =
      (R ×ˢ R).erase ((0, 0), (0, 0)) := by ext A; simp [← hprod]
  have h0 : (((0 : ZMod p), (0 : ZMod p)), ((0 : ZMod p), (0 : ZMod p))) ∈ R ×ˢ R := by simp [R]
  rw [herase, Finset.card_erase_of_mem h0, Finset.card_product, card_row_mul_zero hB hdet, sq]

private def modPRingHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HurwitzQuaternion →+* ℍ[ZMod p] where
  toFun x := ⟨x.a + x.d / 2, x.b + x.d / 2, x.c + x.d / 2, x.d / 2⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    have h2 := zmod_two_ne_zero hp2
    ext <;> simp <;> field_simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    have h2 := zmod_two_ne_zero hp2
    ext <;> simp <;> field_simp <;> ring

private lemma modPRingHom_star {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : HurwitzQuaternion) :
    modPRingHom hp2 (star x) = star (modPRingHom hp2 x) := by
  have h2 := zmod_two_ne_zero hp2
  ext <;> simp [modPRingHom] <;> field_simp <;> ring

private lemma modPRingHom_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) : modPRingHom hp2 x = 0 ↔ CoordDvd p x := by
  have h2 := zmod_two_ne_zero hp2
  rw [QuaternionAlgebra.ext_iff]
  simp only [modPRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero,
    QuaternionAlgebra.imK_zero, CoordDvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    have hd0 : (x.d : ZMod p) = 0 := (div_eq_zero_iff.mp hd).resolve_right h2
    rw [hd0, zero_div, add_zero] at ha hb hc
    exact ⟨ha, hb, hc, hd0⟩
  · rintro ⟨ha, hb, hc, hd⟩
    simp [ha, hb, hc, hd]

private lemma normSqZMod_modPRingHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) : normSqZMod (modPRingHom hp2 x) = (x.normSq : ZMod p) := by
  have h2 := zmod_two_ne_zero hp2
  simp only [normSqZMod, modPRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    normSq_def]
  push_cast; field_simp; ring

private def zmodLift (p : ℕ) (q : ℍ[ZMod p]) : HurwitzQuaternion :=
  ⟨(q.re - q.imK).val, (q.imI - q.imK).val, (q.imJ - q.imK).val, (2 * q.imK).val⟩

private lemma modPRingHom_zmodLift {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℍ[ZMod p]) :
    modPRingHom hp2 (zmodLift p q) = q := by
  have h2 := zmod_two_ne_zero hp2
  ext <;> simp [modPRingHom, zmodLift] <;> field_simp <;> ring

/-- Prime norm-shell cardinality in `HurwitzQuaternion`: for every odd prime `p`,
`(HurwitzQuaternion.normShell p).card = 24 * (p + 1)`. -/
theorem card_normShell_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (HurwitzQuaternion.normShell p).card = 24 * (p + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : DecidableEq ℍ[ZMod p] := (QuaternionAlgebra.equivTuple (-1) 0 (-1)).decidableEq
  obtain ⟨s, t, hst⟩ := ZMod.sq_add_sq p (-1)
  let φ := quatToMat2 hp2 hst
  let V : Finset ℍ[ZMod p] := Finset.univ.filter fun q ↦ q ≠ 0 ∧ normSqZMod q = 0
  have hφ0 : ∀ q, q = 0 ↔ φ q = ((0, 0), (0, 0)) := fun q ↦
    ⟨fun h ↦ h ▸ quatToMat2_zero hp2 hst,
     fun h ↦ φ.injective (h.trans (quatToMat2_zero hp2 hst).symm)⟩
  have hV_card : V.card = (p + 1) * (p ^ 2 - 1) := by
    rw [← card_matDet_eq_zero (p := p)]
    exact Finset.card_bij (fun q _ ↦ φ q)
      (fun q hq ↦ by
        obtain ⟨_, hq0, hqn⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hφ0 q).not.mp hq0,
          (matDet_quatToMat2 hp2 hst q).trans hqn⟩)
      (fun _ _ _ _ h ↦ φ.injective h)
      (fun A hA ↦ ⟨φ.symm A, by
        obtain ⟨_, hA0, hAd⟩ := Finset.mem_filter.mp hA
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [ne_eq, hφ0, φ.apply_symm_apply]; exact hA0
        · rw [← matDet_quatToMat2 hp2 hst, φ.apply_symm_apply]; exact hAd,
        φ.apply_symm_apply A⟩)
  have hdouble :
      (∑ q ∈ V, ((normShell p).filter fun π ↦ q * star (modPRingHom hp2 π) = 0).card) =
      ∑ π ∈ normShell p, (V.filter fun q ↦ q * star (modPRingHom hp2 π) = 0).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hlhs :
      (∑ q ∈ V, ((normShell p).filter fun π ↦ q * star (modPRingHom hp2 π) = 0).card) =
      V.card * 24 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨_, hq0, hqnorm⟩ := Finset.mem_filter.mp hq
    set v := zmodLift p q
    have hv_mod : modPRingHom hp2 v = q := modPRingHom_zmodLift hp2 q
    have hv_ndvd : ¬ CoordDvd p v := by rw [← modPRingHom_eq_zero_iff hp2, hv_mod]; exact hq0
    have hv_dvd : (p : ℤ) ∣ v.normSq := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← normSqZMod_modPRingHom hp2, hv_mod, hqnorm]
    have hfilt : ((normShell p).filter fun π ↦ q * star (modPRingHom hp2 π) = 0) =
        (normShell p).filter (fun π ↦ CoordDvd p (v * star π)) := by
      ext π
      simp only [Finset.mem_filter, ← modPRingHom_eq_zero_iff hp2, map_mul,
        modPRingHom_star, hv_mod]
    rw [hfilt, card_normShell_filter_coordDvd_mul_star hp hv_dvd hv_ndvd]
  have hrhs :
      (∑ π ∈ normShell p, (V.filter fun q ↦ q * star (modPRingHom hp2 π) = 0).card) =
      (normShell p).card * (p ^ 2 - 1) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    have hπ_norm : π.normSq = p := mem_normShell_iff.mp hπ
    set x := modPRingHom hp2 π
    have hx_ne : x ≠ 0 := by
      intro hx0
      obtain ⟨u, rfl⟩ := coordDvd_iff_exists_mul.mp ((modPRingHom_eq_zero_iff hp2 π).mp hx0)
      rw [normSq_mul, normSq_intCast] at hπ_norm
      have hp_ge2 := hp.two_le; have hu_nn := normSq_nonneg u
      by_cases hu0 : u.normSq = 0
      · rw [hu0, mul_zero] at hπ_norm; omega
      · have hu1 : 1 ≤ u.normSq := by omega
        nlinarith
    have hstar_ne : star x ≠ 0 := star_ne_zero.mpr hx_ne
    have hB_ne : φ (star x) ≠ ((0, 0), (0, 0)) := (hφ0 (star x)).not.mp hstar_ne
    have hB_det : matDet (φ (star x)) = 0 := by
      rw [quatToMat2_star hp2 hst]
      have h := normSqZMod_modPRingHom hp2 π
      rw [hπ_norm] at h
      have hx_det : matDet (φ x) = 0 := by
        rw [matDet_quatToMat2 hp2 hst, h]; simp
      simp only [matDet, matAdj] at hx_det ⊢; linear_combination hx_det
    rw [← card_matMul_eq_zero hB_ne hB_det]
    refine Finset.card_bij (fun q _ ↦ φ q)
      (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h)
      (fun A hA ↦ ⟨φ.symm A, ?_, φ.apply_symm_apply A⟩)
    · obtain ⟨hqV, hqx⟩ := Finset.mem_filter.mp hq
      have hq0 := (Finset.mem_filter.mp hqV).2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hφ0 q).not.mp hq0, ?_⟩
      rw [← quatToMat2_mul hp2 hst, hqx]; exact quatToMat2_zero hp2 hst
    · obtain ⟨_, hA0, hAB⟩ := Finset.mem_filter.mp hA
      have hq0 : φ.symm A ≠ 0 := by rw [ne_eq, hφ0, φ.apply_symm_apply]; exact hA0
      have hqx : φ.symm A * star x = 0 := by
        rw [hφ0, quatToMat2_mul hp2 hst, φ.apply_symm_apply]; exact hAB
      have hqn : normSqZMod (φ.symm A) = 0 := by
        rw [← matDet_quatToMat2 hp2 hst, φ.apply_symm_apply]
        by_contra hdetA
        have hinv : matMul (matAdj A) (matMul A (φ (star x))) = ((0, 0), (0, 0)) := by
          rw [hAB]; simp [matMul]
        have h1 : matDet A * (φ (star x)).1.1 = 0 := by
          have := congrArg (fun M : Mat2 p ↦ M.1.1) hinv
          dsimp [matMul, matAdj, matDet] at this ⊢; linear_combination this
        have h2 : matDet A * (φ (star x)).1.2 = 0 := by
          have := congrArg (fun M : Mat2 p ↦ M.1.2) hinv
          dsimp [matMul, matAdj, matDet] at this ⊢; linear_combination this
        have h3 : matDet A * (φ (star x)).2.1 = 0 := by
          have := congrArg (fun M : Mat2 p ↦ M.2.1) hinv
          dsimp [matMul, matAdj, matDet] at this ⊢; linear_combination this
        have h4 : matDet A * (φ (star x)).2.2 = 0 := by
          have := congrArg (fun M : Mat2 p ↦ M.2.2) hinv
          dsimp [matMul, matAdj, matDet] at this ⊢; linear_combination this
        exact hB_ne (Prod.ext
          (Prod.ext ((mul_eq_zero.mp h1).resolve_left hdetA)
            ((mul_eq_zero.mp h2).resolve_left hdetA))
          (Prod.ext ((mul_eq_zero.mp h3).resolve_left hdetA)
            ((mul_eq_zero.mp h4).resolve_left hdetA)))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0, hqn⟩, hqx⟩
  rw [hlhs, hrhs, hV_card] at hdouble
  have hp_ge2 : 2 ≤ p := hp.two_le
  have h4le : 4 ≤ p ^ 2 := by nlinarith
  have hpos : 0 < p ^ 2 - 1 := by omega
  exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)

/-! ### Part 2: Three-Squares Counts and `r3 (q ^ 2) - 6` -/

/-- The finite set of integer triples `(x, y, z)` with `x ^ 2 + y ^ 2 + z ^ 2 = n`. -/
def threeSquareFinset (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let S := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (S ×ˢ S ×ˢ S).filter fun t ↦ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ)

/-- Number of representations of `n` as a sum of three integer squares. -/
def r3 (n : ℕ) : ℕ := (threeSquareFinset n).card

/-- Defining formula for `r3`. -/
theorem r3_def (n : ℕ) : r3 n = (threeSquareFinset n).card := by rfl

/-- Primitive integer triples `(x, y, z)` with `x ^ 2 + y ^ 2 + z ^ 2 = n` and
`gcd(x, y, z) = 1`. -/
def primThreeSquareFinset (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (threeSquareFinset n).filter fun t ↦ Int.gcd t.1 (Int.gcd t.2.1 t.2.2) = 1

@[simp] theorem mem_threeSquareFinset {n : ℕ} {t : ℤ × ℤ × ℤ} :
    t ∈ threeSquareFinset n ↔ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) := by
  simp only [threeSquareFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  have h1 : t.1 ^ 2 ≤ (n : ℤ) ^ 2 := by
    have : t.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg t.2.1, sq_nonneg t.2.2]
    have : (n : ℤ) ≤ (n : ℤ) ^ 2 := by
      rcases n with _ | n <;> [simp; nlinarith]
    omega
  have h2 : t.2.1 ^ 2 ≤ (n : ℤ) ^ 2 := by
    have : t.2.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg t.1, sq_nonneg t.2.2]
    have : (n : ℤ) ≤ (n : ℤ) ^ 2 := by
      rcases n with _ | n <;> [simp; nlinarith]
    omega
  have h3 : t.2.2 ^ 2 ≤ (n : ℤ) ^ 2 := by
    have : t.2.2 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1]
    have : (n : ℤ) ≤ (n : ℤ) ^ 2 := by
      rcases n with _ | n <;> [simp; nlinarith]
    omega
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  exact ⟨abs_le_of_sq_le_sq' h1 hn0, abs_le_of_sq_le_sq' h2 hn0, abs_le_of_sq_le_sq' h3 hn0⟩

@[simp] theorem mem_primThreeSquareFinset {n : ℕ} {t : ℤ × ℤ × ℤ} :
    t ∈ primThreeSquareFinset n ↔
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) ∧ Int.gcd t.1 (Int.gcd t.2.1 t.2.2) = 1 := by
  simp only [primThreeSquareFinset, Finset.mem_filter, mem_threeSquareFinset]

/-- The pure imaginary Hurwitz quaternion `x i + y j + z k`. -/
def pureIm (x y z : ℤ) : HurwitzQuaternion := ⟨-z, x - z, y - z, 2 * z⟩

private def qI : HurwitzQuaternion := ⟨0, 1, 0, 0⟩

private lemma normSq_eq_one_of_mem {u : HurwitzQuaternion} (hu : u ∈ normShell 1) :
    u.normSq = 1 := by simpa using mem_normShell_iff.mp hu

theorem normSq_pureIm (x y z : ℤ) :
    (pureIm x y z).normSq = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp only [pureIm, normSq_def]; ring

theorem star_pureIm (x y z : ℤ) : star (pureIm x y z) = -pureIm x y z := by
  ext <;> simp only [a_star, b_star, c_star, d_star, a_neg, b_neg, c_neg, d_neg, pureIm]
  ring

theorem toRatQuaternion_pureIm (x y z : ℤ) :
    toRatQuaternion (pureIm x y z) = ⟨0, x, y, z⟩ := by
  ext <;> (simp only [re_toRatQuaternion, imI_toRatQuaternion, imJ_toRatQuaternion,
    imK_toRatQuaternion, pureIm]; push_cast; ring)

theorem pureIm_injective {x₁ y₁ z₁ x₂ y₂ z₂ : ℤ}
    (h : pureIm x₁ y₁ z₁ = pureIm x₂ y₂ z₂) : x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have ha := congrArg HurwitzQuaternion.a h
  have hb := congrArg HurwitzQuaternion.b h
  have hc := congrArg HurwitzQuaternion.c h
  dsimp [pureIm] at ha hb hc
  exact ⟨by omega, by omega, by omega⟩

theorem exists_pureIm_of_star_eq_neg {v : HurwitzQuaternion} (hv : star v = -v) :
    ∃ x y z : ℤ, v = pureIm x y z := by
  have ha := congrArg HurwitzQuaternion.a hv
  simp only [a_star, a_neg] at ha
  refine ⟨v.b - v.a, v.c - v.a, -v.a, ?_⟩
  ext <;> dsimp [pureIm] <;> omega

private lemma coordDvd_pureIm_iff {q : ℕ} (hq2 : q ≠ 2) (hq : q.Prime) (x y z : ℤ) :
    CoordDvd q (pureIm x y z) ↔ (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y ∧ (q : ℤ) ∣ z := by
  simp only [CoordDvd, pureIm]
  constructor
  · rintro ⟨ha, hb, hc, _⟩
    have hz : (q : ℤ) ∣ z := Int.dvd_neg.mp ha
    exact ⟨by simpa using dvd_add hb hz, by simpa using dvd_add hc hz, hz⟩
  · rintro ⟨hx, hy, hz⟩
    have _ := hq2; have _ := hq
    exact ⟨hz.neg_right, dvd_sub hx hz, dvd_sub hy hz, dvd_mul_of_dvd_right hz 2⟩

private lemma exists_conj_qI_of_pureIm_unit {w : HurwitzQuaternion}
    (hw1 : w.normSq = 1) (hstar : star w = -w) :
    ∃ u ∈ normShell 1, w = star u * qI * u := by
  obtain ⟨x, y, z, rfl⟩ := exists_pureIm_of_star_eq_neg hstar
  rw [normSq_pureIm] at hw1
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    have : x ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg z]
    exact abs_le_of_sq_le_sq' this (by norm_num)
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    have : y ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg z]
    exact abs_le_of_sq_le_sq' this (by norm_num)
  have hz : -1 ≤ z ∧ z ≤ 1 := by
    have : z ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact abs_le_of_sq_le_sq' this (by norm_num)
  have hcases : (x = 1 ∧ y = 0 ∧ z = 0) ∨ (x = -1 ∧ y = 0 ∧ z = 0) ∨
      (x = 0 ∧ y = 1 ∧ z = 0) ∨ (x = 0 ∧ y = -1 ∧ z = 0) ∨
      (x = 0 ∧ y = 0 ∧ z = 1) ∨ (x = 0 ∧ y = 0 ∧ z = -1) := by
    rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with rfl | rfl | rfl <;>
    rcases (show y = -1 ∨ y = 0 ∨ y = 1 by omega) with rfl | rfl | rfl <;>
    rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl | rfl | rfl <;> omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨1, by rw [mem_normShell_iff]; decide, by decide⟩
  · exact ⟨⟨0, 0, 1, 0⟩, by rw [mem_normShell_iff]; decide, by decide⟩
  · exact ⟨star ⟨0, 0, 0, 1⟩, by rw [mem_normShell_iff]; decide, by decide⟩
  · exact ⟨⟨0, 0, 1, 0⟩ * star ⟨0, 0, 0, 1⟩, by rw [mem_normShell_iff]; decide, by decide⟩
  · exact ⟨⟨0, 0, 0, 1⟩, by rw [mem_normShell_iff]; decide, by decide⟩
  · exact ⟨⟨0, 0, 1, 0⟩ * ⟨0, 0, 0, 1⟩, by rw [mem_normShell_iff]; decide, by decide⟩

private lemma comm_qI_iff {α : HurwitzQuaternion} :
    qI * α = α * qI ↔ α.c = 0 ∧ α.d = 0 := by
  constructor
  · intro h
    have ha := congrArg HurwitzQuaternion.a h
    have hc := congrArg HurwitzQuaternion.c h
    simp only [qI, a_mul, c_mul, zero_mul, one_mul, mul_zero, mul_one, zero_sub, zero_add,
      add_zero, sub_zero] at ha hc
    exact ⟨by omega, by omega⟩
  · rintro ⟨hc, hd⟩
    ext <;> simp [qI, hc, hd]

private lemma gauss_unit_mem_iff {v : HurwitzQuaternion} :
    (v.normSq = 1 ∧ v.c = 0 ∧ v.d = 0) ↔
      v = 1 ∨ v = -1 ∨ v = qI ∨ v = -qI := by
  constructor
  · rintro ⟨hn, hc, hd⟩
    rw [normSq_def, hc, hd] at hn
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero] at hn
    have ha : -1 ≤ v.a ∧ v.a ≤ 1 :=
      abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v.b]) (by norm_num)
    have hb : -1 ≤ v.b ∧ v.b ≤ 1 :=
      abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v.a]) (by norm_num)
    rcases (show v.a = -1 ∨ v.a = 0 ∨ v.a = 1 by omega) with ha' | ha' | ha' <;>
    rcases (show v.b = -1 ∨ v.b = 0 ∨ v.b = 1 by omega) with hb' | hb' | hb' <;>
    try (exfalso; rw [ha', hb'] at hn; omega)
    · right; left; ext <;> simp [ha', hb', hc, hd]
    · right; right; right; ext <;> simp [qI, ha', hb', hc, hd]
    · right; right; left; ext <;> simp [qI, ha', hb', hc, hd]
    · left; ext <;> simp [ha', hb', hc, hd]
  · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by decide, by decide, by decide⟩

private lemma gauss_prime_factor {q : ℕ} (hq : q.Prime) {a₀ b₀ a b : ℤ}
    (h0 : a₀ ^ 2 + b₀ ^ 2 = (q : ℤ)) (h1 : a ^ 2 + b ^ 2 = (q : ℤ)) :
    ∃ v : HurwitzQuaternion, (v = 1 ∨ v = -1 ∨ v = qI ∨ v = -qI) ∧
      ((⟨a, b, 0, 0⟩ : HurwitzQuaternion) = v * ⟨a₀, b₀, 0, 0⟩ ∨
        (⟨a, b, 0, 0⟩ : HurwitzQuaternion) = v * star ⟨a₀, b₀, 0, 0⟩) := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hprod : (q : ℤ) ∣ (a₀ * b - b₀ * a) * (a₀ * b + b₀ * a) := by
    refine ⟨a₀ ^ 2 - a ^ 2, ?_⟩
    linear_combination -a ^ 2 * h0 + a₀ ^ 2 * h1
  rcases hqp.dvd_or_dvd hprod with hd | hd
  · have hsum : (a₀ * a + b₀ * b) ^ 2 + (a₀ * b - b₀ * a) ^ 2 = (q : ℤ) ^ 2 := by
      linear_combination (a ^ 2 + b ^ 2) * h0 + (q : ℤ) * h1
    have hd2 : (q : ℤ) ∣ a₀ * a + b₀ * b := by
      obtain ⟨k, hk⟩ := hd
      have hsq : (q : ℤ) ∣ (a₀ * a + b₀ * b) ^ 2 :=
        ⟨q - q * k ^ 2, by rw [hk] at hsum; linarith⟩
      exact hqp.dvd_of_dvd_pow hsq
    obtain ⟨u, hu⟩ := hd2; obtain ⟨w, hw⟩ := hd
    have huw : u ^ 2 + w ^ 2 = 1 := by
      have hqpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
      rw [hu, hw] at hsum; nlinarith
    let v : HurwitzQuaternion := ⟨u, w, 0, 0⟩
    have hv : v = 1 ∨ v = -1 ∨ v = qI ∨ v = -qI :=
      gauss_unit_mem_iff.mp ⟨by simp [v, normSq_def, huw], rfl, rfl⟩
    refine ⟨v, hv, Or.inl ?_⟩
    have hmul : (⟨a, b, 0, 0⟩ : HurwitzQuaternion) * star ⟨a₀, b₀, 0, 0⟩ =
        ((q : ℤ) : HurwitzQuaternion) * v := by
      ext
      · simp only [a_mul, a_star, b_star, c_star, d_star, a_intCast, b_intCast,
          c_intCast, d_intCast, v]; linear_combination hu
      · simp only [b_mul, a_star, b_star, c_star, d_star, a_intCast, b_intCast,
          c_intCast, d_intCast, v]; linear_combination hw
      · simp only [c_mul, a_star, b_star, c_star, d_star, a_intCast, b_intCast,
          c_intCast, d_intCast, v]; ring
      · simp only [d_mul, a_star, b_star, c_star, d_star, a_intCast, b_intCast,
          c_intCast, d_intCast, v]; ring
    have hmul2 : (⟨a, b, 0, 0⟩ : HurwitzQuaternion) * (q : ℤ) =
        ((q : ℤ) : HurwitzQuaternion) * (v * ⟨a₀, b₀, 0, 0⟩) := by
      calc (⟨a, b, 0, 0⟩ : HurwitzQuaternion) * (q : ℤ)
          = ⟨a, b, 0, 0⟩ * (star ⟨a₀, b₀, 0, 0⟩ * ⟨a₀, b₀, 0, 0⟩) := by
              rw [star_mul_self]; simp [normSq_def, h0]
        _ = (⟨a, b, 0, 0⟩ * star ⟨a₀, b₀, 0, 0⟩) * ⟨a₀, b₀, 0, 0⟩ :=
              (mul_assoc _ _ _).symm
        _ = ((q : ℤ) : HurwitzQuaternion) * (v * ⟨a₀, b₀, 0, 0⟩) := by
              rw [hmul, mul_assoc]
    rw [intCast_mul_comm] at hmul2
    exact mul_right_cancel_hurwitz (intCast_ne_zero (Int.natCast_ne_zero.mpr hq.ne_zero)) hmul2
  · have hsum : (a₀ * a - b₀ * b) ^ 2 + (a₀ * b + b₀ * a) ^ 2 = (q : ℤ) ^ 2 := by
      linear_combination (a ^ 2 + b ^ 2) * h0 + (q : ℤ) * h1
    have hd2 : (q : ℤ) ∣ a₀ * a - b₀ * b := by
      obtain ⟨k, hk⟩ := hd
      have hsq : (q : ℤ) ∣ (a₀ * a - b₀ * b) ^ 2 :=
        ⟨q - q * k ^ 2, by rw [hk] at hsum; linarith⟩
      exact hqp.dvd_of_dvd_pow hsq
    obtain ⟨u, hu⟩ := hd2; obtain ⟨w, hw⟩ := hd
    have huw : u ^ 2 + w ^ 2 = 1 := by
      have hqpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
      rw [hu, hw] at hsum; nlinarith
    let v : HurwitzQuaternion := ⟨u, w, 0, 0⟩
    have hv : v = 1 ∨ v = -1 ∨ v = qI ∨ v = -qI :=
      gauss_unit_mem_iff.mp ⟨by simp [v, normSq_def, huw], rfl, rfl⟩
    refine ⟨v, hv, Or.inr ?_⟩
    have hmul : (⟨a, b, 0, 0⟩ : HurwitzQuaternion) * ⟨a₀, b₀, 0, 0⟩ =
        ((q : ℤ) : HurwitzQuaternion) * v := by
      ext
      · simp only [a_mul, a_intCast, b_intCast, c_intCast, d_intCast, v]; linear_combination hu
      · simp only [b_mul, a_intCast, b_intCast, c_intCast, d_intCast, v]; linear_combination hw
      · simp only [c_mul, a_intCast, b_intCast, c_intCast, d_intCast, v]; ring
      · simp only [d_mul, a_intCast, b_intCast, c_intCast, d_intCast, v]; ring
    have hmul2 : (⟨a, b, 0, 0⟩ : HurwitzQuaternion) * (q : ℤ) =
        ((q : ℤ) : HurwitzQuaternion) * (v * star ⟨a₀, b₀, 0, 0⟩) := by
      calc (⟨a, b, 0, 0⟩ : HurwitzQuaternion) * (q : ℤ)
          = ⟨a, b, 0, 0⟩ * (⟨a₀, b₀, 0, 0⟩ * star ⟨a₀, b₀, 0, 0⟩) := by
              rw [mul_star_self]; simp [normSq_def, h0]
        _ = (⟨a, b, 0, 0⟩ * ⟨a₀, b₀, 0, 0⟩) * star ⟨a₀, b₀, 0, 0⟩ :=
              (mul_assoc _ _ _).symm
        _ = ((q : ℤ) : HurwitzQuaternion) * (v * star ⟨a₀, b₀, 0, 0⟩) := by
              rw [hmul, mul_assoc]
    rw [intCast_mul_comm] at hmul2
    exact mul_right_cancel_hurwitz (intCast_ne_zero (Int.natCast_ne_zero.mpr hq.ne_zero)) hmul2

private lemma card_imprimShell_of_odd_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ((normShell q).filter fun π ↦ CoordDvd q (star π * qI * π)).card =
      if q % 4 = 1 then 48 else 0 := by
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne_zero
  have hqpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
  have hchar : ∀ π ∈ normShell q,
      CoordDvd q (star π * qI * π) ↔
        ∃ u ∈ normShell 1, (π * u).c = 0 ∧ (π * u).d = 0 := by
    intro π hπ
    have hπn : π.normSq = q := mem_normShell_iff.mp hπ
    constructor
    · intro hdvd
      obtain ⟨w, hw⟩ := coordDvd_iff_exists_mul.mp hdvd
      have hw1 : w.normSq = 1 := by
        have h := congrArg normSq hw
        rw [normSq_mul, normSq_mul, normSq_star, normSq_mul, normSq_intCast, hπn] at h
        have hqI : qI.normSq = 1 := by decide
        rw [hqI, mul_one] at h; nlinarith
      have hwstar : star w = -w := by
        have hs : star (star π * qI * π) = -(star π * qI * π) := by
          rw [star_mul, star_mul, star_star, show star qI = -qI by decide]
          simp [mul_assoc]
        rw [hw, star_mul, star_intCast, ← intCast_mul_comm, ← mul_neg] at hs
        exact mul_left_cancel_hurwitz (intCast_ne_zero hq0) hs
      obtain ⟨u, hu1, hwu⟩ := exists_conj_qI_of_pureIm_unit hw1 hwstar
      have hu_n : u.normSq = 1 := normSq_eq_one_of_mem hu1
      refine ⟨star u, mem_normShell_iff.mpr (by rw [normSq_star, hu_n]; rfl), ?_⟩
      rw [← comm_qI_iff]
      have h1 : π * (star π * qI * π) = ((q : ℤ) : HurwitzQuaternion) * (qI * π) := by
        rw [← mul_assoc, ← mul_assoc, mul_star_self, hπn, mul_assoc]
      have h2 : π * (star π * qI * π) = ((q : ℤ) : HurwitzQuaternion) * (π * w) := by
        rw [hw, ← mul_assoc, ← intCast_mul_comm, mul_assoc]
      have h3 : qI * π = π * w :=
        mul_left_cancel_hurwitz (intCast_ne_zero hq0) (h1.symm.trans h2)
      rw [← mul_assoc, h3, mul_assoc, hwu, mul_assoc, mul_assoc,
        show u * star u = 1 by rw [mul_star_self, hu_n, Int.cast_one], mul_one, mul_assoc]
    · rintro ⟨u, hu1, hc, hd⟩
      have hcomm : qI * (π * u) = (π * u) * qI := comm_qI_iff.mpr ⟨hc, hd⟩
      have hu_norm : u.normSq = 1 := normSq_eq_one_of_mem hu1
      have hu_inv : u * star u = 1 := by rw [mul_star_self, hu_norm, Int.cast_one]
      refine coordDvd_iff_exists_mul.mpr ⟨u * qI * star u, ?_⟩
      have h1 : star (π * u) * qI * (π * u) = ((q : ℤ) : HurwitzQuaternion) * qI := by
        rw [mul_assoc, hcomm, ← mul_assoc, star_mul_self, normSq_mul, hπn, hu_norm, mul_one]
      calc star π * qI * π
          = (u * star u) * (star π * qI * π) * (u * star u) := by rw [hu_inv, one_mul, mul_one]
        _ = u * (star (π * u) * qI * (π * u)) * star u := by
              rw [star_mul]; simp only [mul_assoc]
        _ = u * (((q : ℤ) : HurwitzQuaternion) * qI) * star u := by rw [h1]
        _ = ((q : ℤ) : HurwitzQuaternion) * (u * qI * star u) := by
              rw [← mul_assoc u, ← intCast_mul_comm]; simp only [mul_assoc]
  split_ifs with hq4
  · let _ : Fact q.Prime := ⟨hq⟩
    obtain ⟨a₀, b₀, hab₀⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
    have hab₀Z : (a₀ : ℤ) ^ 2 + (b₀ : ℤ) ^ 2 = (q : ℤ) := by exact_mod_cast hab₀
    let ϖ : HurwitzQuaternion := ⟨a₀, b₀, 0, 0⟩
    have hϖ_norm : ϖ.normSq = q := by simp [ϖ, normSq_def, hab₀Z]
    have hϖ_ne : ϖ ≠ 0 := normSq_pos_iff.mp (by rw [hϖ_norm]; exact hqpos)
    have hsϖ_ne : star ϖ ≠ 0 := normSq_pos_iff.mp (by rw [normSq_star, hϖ_norm]; exact hqpos)
    have heq : ((normShell q).filter fun π ↦ CoordDvd q (star π * qI * π)) =
        (normShell 1).image (ϖ * ·) ∪ (normShell 1).image (star ϖ * ·) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hπ, hdvd⟩
        obtain ⟨u, hu1, hc, hd⟩ := (hchar π hπ).mp hdvd
        have hu_n : u.normSq = 1 := normSq_eq_one_of_mem hu1
        have hpu_norm : (π * u).a ^ 2 + (π * u).b ^ 2 = (q : ℤ) := by
          have hn : (π * u).normSq = q := by
            rw [normSq_mul, mem_normShell_iff.mp hπ, hu_n, mul_one]
          rw [normSq_def, hc, hd] at hn; simpa using hn
        have hpu_eq : (π * u) = ⟨(π * u).a, (π * u).b, 0, 0⟩ := by ext <;> simp [hc, hd]
        obtain ⟨v, hv, hfac⟩ := gauss_prime_factor hq hab₀Z hpu_norm
        have hv1 : v.normSq = 1 := (gauss_unit_mem_iff.mpr hv).1
        have hvu1 : v * star u ∈ normShell 1 := mem_normShell_iff.mpr
          (by rw [normSq_mul, normSq_star, hv1, hu_n, mul_one]; rfl)
        have hv_comm : v * ϖ = ϖ * v := by
          rcases hv with rfl | rfl | rfl | rfl <;> ext <;> simp [ϖ, qI]
        have hv_comm' : v * star ϖ = star ϖ * v := by
          rcases hv with rfl | rfl | rfl | rfl <;> ext <;> simp [ϖ, qI]
        have hu_inv : u * star u = 1 := by rw [mul_star_self, hu_n, Int.cast_one]
        rcases hfac with hf | hf
        · left; refine ⟨v * star u, hvu1, ?_⟩
          have h1 : π * u = ϖ * v := by rw [hpu_eq, hf, hv_comm]
          calc ϖ * (v * star u) = (ϖ * v) * star u := (mul_assoc _ _ _).symm
            _ = (π * u) * star u := by rw [h1]
            _ = π := by rw [mul_assoc, hu_inv, mul_one]
        · right; refine ⟨v * star u, hvu1, ?_⟩
          have h1 : π * u = star ϖ * v := by rw [hpu_eq, hf, hv_comm']
          calc star ϖ * (v * star u) = (star ϖ * v) * star u := (mul_assoc _ _ _).symm
            _ = (π * u) * star u := by rw [h1]
            _ = π := by rw [mul_assoc, hu_inv, mul_one]
      · rintro (⟨u, hu1, rfl⟩ | ⟨u, hu1, rfl⟩)
        · have hu_n : u.normSq = 1 := normSq_eq_one_of_mem hu1
          have hmem : ϖ * u ∈ normShell q := mem_normShell_iff.mpr
            (by rw [normSq_mul, hϖ_norm, hu_n, mul_one])
          refine ⟨hmem, (hchar _ hmem).mpr ⟨star u,
            mem_normShell_iff.mpr (by rw [normSq_star, hu_n]; rfl), ?_, ?_⟩⟩ <;>
          · rw [mul_assoc, mul_star_self, hu_n, Int.cast_one, mul_one]
        · have hu_n : u.normSq = 1 := normSq_eq_one_of_mem hu1
          have hmem : star ϖ * u ∈ normShell q := mem_normShell_iff.mpr
            (by rw [normSq_mul, normSq_star, hϖ_norm, hu_n, mul_one])
          refine ⟨hmem, (hchar _ hmem).mpr ⟨star u,
            mem_normShell_iff.mpr (by rw [normSq_star, hu_n]; rfl), ?_, ?_⟩⟩ <;>
          · rw [mul_assoc, mul_star_self, hu_n, Int.cast_one, mul_one]; simp [ϖ]
    have hdisj : Disjoint ((normShell 1).image (ϖ * ·)) ((normShell 1).image (star ϖ * ·)) := by
      rw [Finset.disjoint_left]
      intro π h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨u₂, hu₂, h12⟩
      have hu₁n := normSq_eq_one_of_mem hu₁; have hu₂n := normSq_eq_one_of_mem hu₂
      set u := u₂ * star u₁
      have hu1 : u.normSq = 1 := by rw [normSq_mul, normSq_star, hu₂n, hu₁n, mul_one]
      have hsu : star ϖ * u = ϖ := by
        calc star ϖ * (u₂ * star u₁) = (star ϖ * u₂) * star u₁ := (mul_assoc _ _ _).symm
          _ = (ϖ * u₁) * star u₁ := by rw [h12]
          _ = ϖ := by rw [mul_assoc, mul_star_self, hu₁n, Int.cast_one, mul_one]
      have hcomm : qI * u = u * qI := by
        have hϖc : qI * ϖ = ϖ * qI := comm_qI_iff.mpr ⟨rfl, rfl⟩
        have hsϖc : qI * star ϖ = star ϖ * qI := comm_qI_iff.mpr ⟨by simp [ϖ], by simp [ϖ]⟩
        apply mul_left_cancel_hurwitz hsϖ_ne
        calc star ϖ * (qI * u) = (star ϖ * qI) * u := (mul_assoc _ _ _).symm
          _ = (qI * star ϖ) * u := by rw [hsϖc]
          _ = qI * (star ϖ * u) := mul_assoc _ _ _
          _ = qI * ϖ := by rw [hsu]
          _ = ϖ * qI := hϖc
          _ = star ϖ * (u * qI) := by rw [← mul_assoc, hsu]
      rcases gauss_unit_mem_iff.mp ⟨hu1, comm_qI_iff.mp hcomm⟩ with hr | hr | hr | hr
      · rw [hr, mul_one] at hsu
        have hb := congrArg HurwitzQuaternion.b hsu; simp only [ϖ, b_star] at hb
        have hb0 : b₀ = 0 := by omega
        rw [hb0, zero_pow two_ne_zero, add_zero] at hab₀
        exact hq.not_isSquare ⟨a₀, by rw [← sq, hab₀]⟩
      · rw [hr, mul_neg, mul_one] at hsu
        have ha := congrArg HurwitzQuaternion.a hsu; simp only [ϖ, a_neg, a_star, add_zero] at ha
        have ha0 : a₀ = 0 := by omega
        rw [ha0, zero_pow two_ne_zero, zero_add] at hab₀
        exact hq.not_isSquare ⟨b₀, by rw [← sq, hab₀]⟩
      · rw [hr] at hsu
        have ha := congrArg HurwitzQuaternion.a hsu; have hb := congrArg HurwitzQuaternion.b hsu
        simp only [ϖ, qI, a_mul, b_mul, a_star, b_star, c_star, d_star] at ha hb
        have heqab : a₀ = b₀ := by omega
        rw [heqab] at hab₀
        have h2q : 2 ∣ q := ⟨b₀ ^ 2, by omega⟩
        exact hq2 ((Nat.dvd_prime hq).mp h2q |>.resolve_left (by decide)).symm
      · rw [hr] at hsu
        have ha := congrArg HurwitzQuaternion.a hsu; have hb := congrArg HurwitzQuaternion.b hsu
        simp only [ϖ, qI, a_mul, b_mul, a_neg, b_neg, c_neg, d_neg, a_star, b_star, c_star,
          d_star] at ha hb
        have ha0 : a₀ = 0 := by omega
        have hb0 : b₀ = 0 := by omega
        rw [ha0, hb0] at hab₀; exact hq.ne_zero (by omega)
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel_hurwitz hϖ_ne h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel_hurwitz hsϖ_ne h),
      card_normShell_one]
  · have hq3 : q % 4 = 3 := by
      have := hq.eq_two_or_odd; omega
    have hempty : ((normShell q).filter fun π ↦ CoordDvd q (star π * qI * π)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      obtain ⟨hπm, hdvd⟩ := Finset.mem_filter.mp hπ
      obtain ⟨u, hu1, hc, hd⟩ := (hchar π hπm).mp hdvd
      have hn : (π * u).a ^ 2 + (π * u).b ^ 2 = (q : ℤ) := by
        have h := normSq_mul π u
        rw [mem_normShell_iff.mp hπm, normSq_eq_one_of_mem hu1, mul_one, normSq_def, hc, hd] at h
        simpa using h
      have hmod : ((π * u).a ^ 2 + (π * u).b ^ 2) % 4 = (q : ℤ) % 4 := congrArg (· % 4) hn
      have ha4 := Int.sq_emod_four (π * u).a
      have hb4 := Int.sq_emod_four (π * u).b
      omega
    rw [hempty, Finset.card_empty]

private def conjIMap (π : HurwitzQuaternion) : ℤ × ℤ × ℤ :=
  let v := star π * qI * π
  (v.b - v.a, v.c - v.a, -v.a)

private lemma pureIm_conjIMap (π : HurwitzQuaternion) :
    pureIm (conjIMap π).1 (conjIMap π).2.1 (conjIMap π).2.2 = star π * qI * π := by
  have hs : star (star π * qI * π) = -(star π * qI * π) := by
    simp only [star_mul, star_star, show star qI = -qI by decide, mul_neg, neg_mul, mul_assoc]
  have ha := congrArg HurwitzQuaternion.a hs
  simp only [a_star, a_neg] at ha
  ext <;> (simp only [conjIMap, pureIm]; omega)

private lemma conjIMap_mem_primThreeSquare {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {π : HurwitzQuaternion} (hπm : π ∈ normShell q)
    (hndvd : ¬ CoordDvd q (star π * qI * π)) :
    conjIMap π ∈ primThreeSquareFinset (q ^ 2) := by
  have hsq : (conjIMap π).1 ^ 2 + (conjIMap π).2.1 ^ 2 + (conjIMap π).2.2 ^ 2 =
      ((q ^ 2 : ℕ) : ℤ) := by
    rw [← normSq_pureIm, pureIm_conjIMap, normSq_mul, normSq_mul, normSq_star,
      mem_normShell_iff.mp hπm, show qI.normSq = 1 by decide]
    push_cast; ring
  rw [mem_primThreeSquareFinset]
  refine ⟨hsq, ?_⟩
  set g := Int.gcd (conjIMap π).1 (Int.gcd (conjIMap π).2.1 (conjIMap π).2.2)
  have hg1 : (g : ℤ) ∣ (conjIMap π).1 := Int.gcd_dvd_left _ _
  have hg2 : (g : ℤ) ∣ (conjIMap π).2.1 :=
    dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
  have hg3 : (g : ℤ) ∣ (conjIMap π).2.2 :=
    dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have hg_sq : (g ^ 2 : ℕ) ∣ q ^ 2 := by
    have : ((g : ℤ) ^ 2) ∣
        (conjIMap π).1 ^ 2 + (conjIMap π).2.1 ^ 2 + (conjIMap π).2.2 ^ 2 :=
      dvd_add (dvd_add (pow_dvd_pow_of_dvd hg1 2) (pow_dvd_pow_of_dvd hg2 2))
        (pow_dvd_pow_of_dvd hg3 2)
    rw [hsq] at this; exact_mod_cast this
  rcases (Nat.dvd_prime hq).mp ((Nat.pow_dvd_pow_iff two_ne_zero).mp hg_sq) with hg1' | hgq
  · exact hg1'
  · exfalso; apply hndvd; rw [← pureIm_conjIMap, coordDvd_pureIm_iff hq2 hq]
    rw [hgq] at hg1 hg2 hg3; exact ⟨hg1, hg2, hg3⟩

private lemma conjIMap_surj_primThreeSquare {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ primThreeSquareFinset (q ^ 2)) :
    ∃ π ∈ (normShell q).filter (fun π ↦ ¬ CoordDvd q (star π * qI * π)), conjIMap π = t := by
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne_zero
  have hqpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
  obtain ⟨hsq, hgcd⟩ := mem_primThreeSquareFinset.mp ht
  set v := pureIm t.1 t.2.1 t.2.2
  have hvn : v.normSq = (q : ℤ) ^ 2 := by rw [normSq_pureIm, hsq]; push_cast; ring
  have hv_ndvd : ¬ CoordDvd q v := by
    rw [coordDvd_pureIm_iff hq2 hq]
    rintro ⟨h1, h2, h3⟩
    have hqd : q ∣ Int.gcd t.1 (Int.gcd t.2.1 t.2.2) :=
      Int.dvd_gcd h1 (Int.ofNat_dvd.mpr (Int.dvd_gcd h2 h3))
    rw [hgcd] at hqd; exact hq.ne_one (Nat.dvd_one.mp hqd)
  obtain ⟨π, hπm, hπdvd, _⟩ := exists_normShell_orbit_of_prime_dvd_normSq hq
    ⟨q, by rw [hvn, sq]⟩ hv_ndvd
  obtain ⟨β, hβ⟩ := coordDvd_iff_exists_mul.mp hπdvd
  have hvβ : v = β * π := by
    have h1 : ((q : ℤ) : HurwitzQuaternion) * v =
        ((q : ℤ) : HurwitzQuaternion) * (β * π) := by
      calc ((q : ℤ) : HurwitzQuaternion) * v
          = v * (star π * π) := by
              rw [star_mul_self, mem_normShell_iff.mp hπm, intCast_mul_comm]
        _ = (v * star π) * π := (mul_assoc _ _ _).symm
        _ = ((q : ℤ) : HurwitzQuaternion) * (β * π) := by rw [hβ, mul_assoc]
    exact mul_left_cancel_hurwitz (intCast_ne_zero hq0) h1
  have hβn : β.normSq = q := by
    have h := congrArg normSq hvβ
    rw [normSq_mul, hvn, mem_normShell_iff.mp hπm] at h; nlinarith
  obtain ⟨δ, x', y', hbez, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := exists_right_gcd_bezout π (star β)
  have hδ_pos : 0 < δ.normSq := by
    by_contra hle
    have h0 : δ = 0 := normSq_eq_zero_iff.mp (by have := normSq_nonneg δ; omega)
    rw [h0, mul_zero] at hu₁
    have := mem_normShell_iff.mp hπm; rw [hu₁, normSq_zero] at this; exact hq0 this.symm
  have hδ_dvd : δ.normSq.toNat ∣ q := by
    refine ⟨u₁.normSq.toNat, ?_⟩
    have h := congrArg normSq hu₁; rw [normSq_mul, mem_normShell_iff.mp hπm] at h
    have hu1_nn := normSq_nonneg u₁
    zify; rw [Int.toNat_of_nonneg (le_of_lt hδ_pos), Int.toNat_of_nonneg hu1_nn]; linarith
  have hδn : δ.normSq = q := by
    rcases (Nat.dvd_prime hq).mp hδ_dvd with h1 | hq'
    · exfalso
      have hδ1 : δ.normSq = 1 := by
        have := Int.toNat_of_nonneg (le_of_lt hδ_pos); rw [h1] at this; omega
      have hπv : π * v = -(((q : ℤ) : HurwitzQuaternion) * star β) := by
        have hst : star π * star β = -v := by rw [← star_mul, ← hvβ, star_pureIm]
        calc π * v = -(π * (-v)) := by rw [mul_neg, neg_neg]
          _ = -(π * (star π * star β)) := by rw [hst]
          _ = -(((q : ℤ) : HurwitzQuaternion) * star β) := by
                rw [← mul_assoc, mul_star_self, mem_normShell_iff.mp hπm]
      have hsβv : star β * v = ((q : ℤ) : HurwitzQuaternion) * π := by
        rw [hvβ, ← mul_assoc, star_mul_self, hβn]
      have hvd : v = ((q : ℤ) : HurwitzQuaternion) *
          (star δ * y' * π - star δ * x' * star β) := by
        have h1 : star δ * x' * π + star δ * y' * star β = 1 := by
          calc star δ * x' * π + star δ * y' * star β
              = star δ * (x' * π + y' * star β) := by rw [mul_add, mul_assoc, mul_assoc]
            _ = star δ * δ := by rw [hbez]
            _ = 1 := by rw [star_mul_self, hδ1, Int.cast_one]
        calc v = 1 * v := (one_mul v).symm
          _ = (star δ * x' * π + star δ * y' * star β) * v := by rw [h1]
          _ = star δ * x' * (π * v) + star δ * y' * (star β * v) := by
                rw [add_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
          _ = star δ * x' * (-(((q : ℤ) : HurwitzQuaternion) * star β)) +
                star δ * y' * (((q : ℤ) : HurwitzQuaternion) * π) := by rw [hπv, hsβv]
          _ = ((q : ℤ) : HurwitzQuaternion) *
                (star δ * y' * π - star δ * x' * star β) := by
                rw [mul_neg, ← mul_assoc (star δ * x'), ← intCast_mul_comm,
                  ← mul_assoc (star δ * y'), ← intCast_mul_comm]
                simp only [mul_assoc, mul_sub]; abel
      exact hv_ndvd (coordDvd_iff_exists_mul.mpr ⟨_, hvd⟩)
    · have := Int.toNat_of_nonneg (le_of_lt hδ_pos); rw [hq'] at this; omega
  have hu1n : u₁.normSq = 1 := by
    have h := congrArg normSq hu₁; rw [normSq_mul, mem_normShell_iff.mp hπm, hδn] at h; nlinarith
  have hu2n : u₂.normSq = 1 := by
    have h := congrArg normSq hu₂; rw [normSq_mul, normSq_star, hβn, hδn] at h; nlinarith
  set w := star u₂ * u₁
  have hwn : w.normSq = 1 := by rw [normSq_mul, normSq_star, hu2n, hu1n, mul_one]
  have hvw : v = star δ * w * δ := by
    have hβeq : β = star δ * star u₂ := by
      have := congrArg star hu₂; rw [star_star, star_mul] at this; exact this
    rw [hvβ, hβeq, hu₁]; simp only [w, mul_assoc]
  have hwstar : star w = -w := by
    have hs : star (star δ * w * δ) = -(star δ * w * δ) := by rw [← hvw, star_pureIm]
    rw [star_mul, star_mul, star_star] at hs
    have hδne : δ ≠ 0 := normSq_pos_iff.mp (by rw [hδn]; exact hqpos)
    have hsδne : star δ ≠ 0 := normSq_pos_iff.mp (by rw [normSq_star, hδn]; exact hqpos)
    have h1 : star δ * (star w * δ) = star δ * (-w * δ) := by
      simpa only [mul_assoc, neg_mul, mul_neg] using hs
    exact mul_right_cancel_hurwitz hδne (mul_left_cancel_hurwitz hsδne h1)
  obtain ⟨u, hu1, hwu⟩ := exists_conj_qI_of_pureIm_unit hwn hwstar
  refine ⟨u * δ, Finset.mem_filter.mpr ⟨mem_normShell_iff.mpr
    (by rw [normSq_mul, normSq_eq_one_of_mem hu1, hδn, one_mul]), ?_⟩, ?_⟩
  · have heqv : star (u * δ) * qI * (u * δ) = v := by
      rw [star_mul, hvw, hwu]; simp only [mul_assoc]
    rw [heqv]; exact hv_ndvd
  · have heqv : star (u * δ) * qI * (u * δ) = v := by
      rw [star_mul, hvw, hwu]; simp only [mul_assoc]
    have hpi := pureIm_injective ((pureIm_conjIMap (u * δ)).trans heqv)
    exact Prod.ext hpi.1 (Prod.ext hpi.2.1 hpi.2.2)

private lemma conjIMap_fiber_dvd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {π₁ π₂ : HurwitzQuaternion} (hπ₁n : π₁.normSq = q)
    (hπ₁nd : ¬ CoordDvd q (star π₁ * qI * π₁))
    (hαn : (π₂ * star π₁).normSq = (q : ℤ) ^ 2)
    (hαc : (π₂ * star π₁).c = 0) (hαd : (π₂ * star π₁).d = 0) :
    CoordDvd q (π₂ * star π₁) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne_zero
  have hqpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
  set α := π₂ * star π₁
  by_contra hnd
  have hab : α.a ^ 2 + α.b ^ 2 = (q : ℤ) ^ 2 := by
    rw [normSq_def, hαc, hαd] at hαn; simpa using hαn
  have hqb : ¬ (q : ℤ) ∣ α.b := by
    intro hdb
    have hda2 : (q : ℤ) ∣ α.a ^ 2 := by
      obtain ⟨k, hk⟩ := hdb
      refine ⟨q - q * k ^ 2, ?_⟩; rw [hk] at hab; linarith
    have hda := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hda2
    exact hnd ⟨hda, hdb, hαc ▸ dvd_zero _, hαd ▸ dvd_zero _⟩
  have hq4 : q % 4 ≠ 3 := by
    rw [← ZMod.exists_sq_eq_neg_one_iff]
    have hbz : (α.b : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨(α.a : ZMod q) * (α.b : ZMod q)⁻¹, ?_⟩
    have hmod : (α.a : ZMod q) ^ 2 + (α.b : ZMod q) ^ 2 = 0 := by
      have := congrArg (Int.cast (R := ZMod q)) hab; push_cast at this; simpa using this
    have hmul : ((α.a : ZMod q) * (α.b : ZMod q)⁻¹) *
        ((α.a : ZMod q) * (α.b : ZMod q)⁻¹) = -1 := by
      field_simp; linear_combination hmod
    exact hmul.symm
  obtain ⟨a₀, b₀, hab₀⟩ := Nat.Prime.sq_add_sq (p := q) hq4
  have hab₀Z : (a₀ : ℤ) ^ 2 + (b₀ : ℤ) ^ 2 = (q : ℤ) := by exact_mod_cast hab₀
  have hprod : (q : ℤ) ∣ (a₀ * α.b - b₀ * α.a) * (a₀ * α.b + b₀ * α.a) := by
    refine ⟨(a₀ : ℤ) ^ 2 * q - α.a ^ 2, ?_⟩
    linear_combination -(α.a ^ 2) * hab₀Z + (a₀ : ℤ) ^ 2 * hab
  have hclaim : ∀ x₀ y₀ : ℤ, x₀ ^ 2 + y₀ ^ 2 = (q : ℤ) →
      (q : ℤ) ∣ x₀ * α.b - y₀ * α.a → False := by
    intro x₀ y₀ hxy hdiv
    let ϖ : HurwitzQuaternion := ⟨x₀, y₀, 0, 0⟩
    have hϖn : ϖ.normSq = q := by simp [ϖ, normSq_def, hxy]
    have hsum : (x₀ * α.a + y₀ * α.b) ^ 2 + (x₀ * α.b - y₀ * α.a) ^ 2 = (q : ℤ) ^ 3 := by
      linear_combination (α.a ^ 2 + α.b ^ 2) * hxy + (q : ℤ) * hab
    have hdiv2 : (q : ℤ) ∣ x₀ * α.a + y₀ * α.b := by
      obtain ⟨k, hk⟩ := hdiv
      have hsq : (q : ℤ) ∣ (x₀ * α.a + y₀ * α.b) ^ 2 :=
        ⟨q ^ 2 - q * k ^ 2, by rw [hk] at hsum; linarith⟩
      exact (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hsq
    obtain ⟨u, hu⟩ := hdiv2; obtain ⟨w, hw⟩ := hdiv
    have huw : u ^ 2 + w ^ 2 = (q : ℤ) := by
      rw [hu, hw] at hsum; nlinarith [sq_pos_of_ne_zero hq0]
    obtain ⟨v, hv, hfac⟩ := gauss_prime_factor hq hxy huw
    have hαs : α * star ϖ = ((q : ℤ) : HurwitzQuaternion) * ⟨u, w, 0, 0⟩ := by
      ext
      · simp only [a_mul, a_star, b_star, c_star, d_star, a_intCast, b_intCast,
          c_intCast, d_intCast, ϖ, hαc, hαd]; linear_combination hu
      · simp only [b_mul, a_star, b_star, c_star, d_star, a_intCast, b_intCast,
          c_intCast, d_intCast, ϖ, hαc, hαd]; linear_combination hw
      · simp only [c_mul, a_star, b_star, c_star, d_star, a_intCast, b_intCast,
          c_intCast, d_intCast, ϖ, hαc, hαd]; ring
      · simp only [d_mul, a_star, b_star, c_star, d_star, a_intCast, b_intCast,
          c_intCast, d_intCast, ϖ, hαc, hαd]; ring
    rcases hfac with hf | hf
    · have hα_eq : α = v * (ϖ * ϖ) := by
        apply mul_right_cancel_hurwitz (show star ϖ ≠ 0 from
          normSq_pos_iff.mp (by rw [normSq_star, hϖn]; exact hqpos))
        calc α * star ϖ = ((q : ℤ) : HurwitzQuaternion) * (v * ϖ) := by rw [hαs, hf]
          _ = v * ϖ * (ϖ * star ϖ) := by rw [mul_star_self, hϖn, intCast_mul_comm]
          _ = v * (ϖ * ϖ) * star ϖ := by simp only [mul_assoc]
      have hrel : star ϖ * π₂ = v * ϖ * π₁ := by
        have hv_comm : star ϖ * v = v * star ϖ := by
          rcases hv with rfl | rfl | rfl | rfl <;> ext <;> simp [ϖ, qI]
        have h1 : ((q : ℤ) : HurwitzQuaternion) * (star ϖ * π₂) =
            ((q : ℤ) : HurwitzQuaternion) * (v * ϖ * π₁) := by
          calc ((q : ℤ) : HurwitzQuaternion) * (star ϖ * π₂)
              = star ϖ * (π₂ * (star π₁ * π₁)) := by
                  rw [star_mul_self, hπ₁n, intCast_mul_comm, ← mul_assoc]
            _ = star ϖ * (α * π₁) := by simp only [α, mul_assoc]
            _ = star ϖ * (v * (ϖ * ϖ) * π₁) := by rw [hα_eq]
            _ = v * ((star ϖ * ϖ) * (ϖ * π₁)) := by
                  rw [← mul_assoc, ← mul_assoc, hv_comm]; simp only [mul_assoc]
            _ = ((q : ℤ) : HurwitzQuaternion) * (v * ϖ * π₁) := by
                  rw [star_mul_self, hϖn, ← mul_assoc, ← intCast_mul_comm, mul_assoc,
                    ← mul_assoc v]
        exact mul_left_cancel_hurwitz (intCast_ne_zero hq0) h1
      have hx0_ne : x₀ ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero, zero_add] at hxy
        exact hq.not_isSquare ⟨y₀.natAbs, by
          have : (y₀.natAbs : ℤ) ^ 2 = y₀ ^ 2 := Int.natAbs_sq y₀
          rw [← sq]; exact_mod_cast hxy.symm.trans this.symm⟩
      have hgcd1 : Int.gcd (2 * x₀) q = 1 := by
        have hd : Int.gcd (2 * x₀) q ∣ q := Int.ofNat_dvd.mp (Int.gcd_dvd_right _ _)
        rcases (Nat.dvd_prime hq).mp hd with h1 | hq'
        · exact h1
        · exfalso
          have hqx : (q : ℤ) ∣ 2 * x₀ := by
            have := Int.gcd_dvd_left (2 * x₀) (q : ℤ); rwa [hq'] at this
          have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
          have hqx' : (q : ℤ) ∣ x₀ := (hqp.dvd_or_dvd hqx).resolve_left fun hq2' ↦ by
            have : q ∣ 2 := by exact_mod_cast hq2'
            exact hq2 ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hq.ne_one)
          obtain ⟨k, hk⟩ := hqx'
          have hk0 : k ≠ 0 := fun h0 ↦ hx0_ne (by simp [hk, h0])
          have hq2le : (q : ℤ) ^ 2 ≤ x₀ ^ 2 := by
            rw [hk, mul_pow]; nlinarith [sq_pos_of_ne_zero hk0]
          have hq_ge3 : (3 : ℤ) ≤ q := by have := hq.two_le; omega
          nlinarith [sq_nonneg y₀]
      have hbezZ : (Int.gcdA (2 * x₀) q) * (2 * x₀) +
          (Int.gcdB (2 * x₀) q) * (q : ℤ) = 1 := by
        have h := Int.gcd_eq_gcd_ab (2 * x₀) q; rw [hgcd1] at h; linear_combination h.symm
      let r : HurwitzQuaternion := Int.gcdA (2 * x₀) q
      let s : HurwitzQuaternion := Int.gcdB (2 * x₀) q
      have hsumϖ : ϖ + star ϖ = ((2 * x₀ : ℤ) : HurwitzQuaternion) := by
        ext <;> simp only [a_add, b_add, c_add, d_add, a_star, b_star, c_star, d_star,
          a_intCast, b_intCast, c_intCast, d_intCast, ϖ] <;> ring
      have hsv : star v * v = 1 := by
        rw [star_mul_self, (gauss_unit_mem_iff.mpr hv).1, Int.cast_one]
      have hsv_comm : star v * star ϖ = star ϖ * star v := by
        rcases hv with rfl | rfl | rfl | rfl <;> ext <;> simp [ϖ, qI]
      have hϖπ : ϖ * π₁ = star ϖ * (star v * π₂) := by
        calc ϖ * π₁ = (star v * v) * (ϖ * π₁) := by rw [hsv, one_mul]
          _ = star v * (v * ϖ * π₁) := by simp only [mul_assoc]
          _ = star v * (star ϖ * π₂) := by rw [hrel]
          _ = star ϖ * (star v * π₂) := by rw [← mul_assoc, hsv_comm, mul_assoc]
      have hπ₁_fac : π₁ = star ϖ * (r * star v * π₂ + r * π₁ + s * ϖ * π₁) := by
        have hr_comm : r * star ϖ = star ϖ * r := intCast_mul_comm _ _
        have hs_comm : s * star ϖ = star ϖ * s := intCast_mul_comm _ _
        have h1 : r * (ϖ + star ϖ) + s * (star ϖ * ϖ) = 1 := by
          rw [hsumϖ, star_mul_self, hϖn]
          simpa only [r, s, ← Int.cast_mul, ← Int.cast_add, Int.cast_one] using
            congrArg (Int.cast (R := HurwitzQuaternion)) hbezZ
        calc π₁ = 1 * π₁ := (one_mul _).symm
          _ = (r * (ϖ + star ϖ) + s * (star ϖ * ϖ)) * π₁ := by rw [h1]
          _ = r * (ϖ * π₁) + r * (star ϖ * π₁) + s * (star ϖ * (ϖ * π₁)) := by
                rw [mul_add, add_mul, add_mul]; simp only [mul_assoc]
          _ = star ϖ * (r * star v * π₂ + r * π₁ + s * ϖ * π₁) := by
                rw [hϖπ]
                have hA : r * (star ϖ * (star v * π₂)) = star ϖ * (r * star v * π₂) := by
                  rw [← mul_assoc, hr_comm]; simp only [mul_assoc]
                have hB : r * (star ϖ * π₁) = star ϖ * (r * π₁) := by
                  rw [← mul_assoc, hr_comm, mul_assoc]
                have hC : s * (star ϖ * (star ϖ * (star v * π₂))) =
                    star ϖ * (s * ϖ * π₁) := by
                  rw [← hϖπ, ← mul_assoc, hs_comm, mul_assoc, mul_assoc]
                rw [hA, hB, hC, mul_add, mul_add]
      apply hπ₁nd
      rw [hπ₁_fac]
      set z := r * star v * π₂ + r * π₁ + s * ϖ * π₁
      have hcommϖ : qI * ϖ = ϖ * qI := comm_qI_iff.mpr ⟨rfl, rfl⟩
      refine coordDvd_iff_exists_mul.mpr ⟨star z * qI * z, ?_⟩
      calc star (star ϖ * z) * qI * (star ϖ * z)
          = star z * (ϖ * qI * star ϖ) * z := by
              rw [star_mul, star_star]; simp only [mul_assoc]
        _ = star z * (qI * (ϖ * star ϖ)) * z := by rw [← hcommϖ]; simp only [mul_assoc]
        _ = ((q : ℤ) : HurwitzQuaternion) * (star z * qI * z) := by
              rw [mul_star_self, hϖn, ← intCast_mul_comm, ← mul_assoc, ← intCast_mul_comm]
              simp only [mul_assoc]
    · apply hnd
      have hα_eq : α = ((q : ℤ) : HurwitzQuaternion) * v := by
        apply mul_right_cancel_hurwitz (show star ϖ ≠ 0 from
          normSq_pos_iff.mp (by rw [normSq_star, hϖn]; exact hqpos))
        rw [hαs, hf, mul_assoc]
      exact coordDvd_iff_exists_mul.mpr ⟨v, hα_eq⟩
  rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hprod with h | h
  · exact hclaim a₀ b₀ hab₀Z h
  · exact hclaim a₀ (-b₀) (by simpa using hab₀Z) (by simpa [sub_neg_eq_add] using h)

private lemma conjIMap_fiber_card {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {π₁ : HurwitzQuaternion}
    (hπ₁ : π₁ ∈ (normShell q).filter (fun π ↦ ¬ CoordDvd q (star π * qI * π))) :
    (((normShell q).filter (fun π ↦ ¬ CoordDvd q (star π * qI * π))).filter
      fun π₂ ↦ conjIMap π₂ = conjIMap π₁).card = 4 := by
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne_zero
  obtain ⟨hπ₁m, hπ₁nd⟩ := Finset.mem_filter.mp hπ₁
  have hπ₁n : π₁.normSq = q := mem_normShell_iff.mp hπ₁m
  have hπ₁ne : π₁ ≠ 0 := normSq_pos_iff.mp (by rw [hπ₁n]; exact Int.natCast_pos.mpr hq.pos)
  let U4 : Finset HurwitzQuaternion := {1, -1, qI, -qI}
  have hU4_card : U4.card = 4 := by decide
  have heq : (((normShell q).filter (fun π ↦ ¬ CoordDvd q (star π * qI * π))).filter
      fun π₂ ↦ conjIMap π₂ = conjIMap π₁) = U4.image (· * π₁) := by
    ext π₂
    simp only [Finset.mem_filter, Finset.mem_image, U4, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hπ₂m, _⟩, hΦeq⟩
      have hπ₂n : π₂.normSq = q := mem_normShell_iff.mp hπ₂m
      have hveq : star π₂ * qI * π₂ = star π₁ * qI * π₁ := by
        rw [← pureIm_conjIMap π₂, ← pureIm_conjIMap π₁, hΦeq]
      set α := π₂ * star π₁
      have hαn : α.normSq = (q : ℤ) ^ 2 := by
        rw [normSq_mul, normSq_star, hπ₂n, hπ₁n, sq]
      have hα_comm : qI * α = α * qI := by
        apply mul_right_cancel_hurwitz hπ₁ne
        calc qI * α * π₁ = qI * π₂ * (star π₁ * π₁) := by simp only [α, mul_assoc]
          _ = ((q : ℤ) : HurwitzQuaternion) * (qI * π₂) := by
                rw [star_mul_self, hπ₁n, intCast_mul_comm]
          _ = (π₂ * star π₂) * (qI * π₂) := by rw [mul_star_self, hπ₂n]
          _ = π₂ * (star π₂ * qI * π₂) := by simp only [mul_assoc]
          _ = π₂ * (star π₁ * qI * π₁) := by rw [hveq]
          _ = α * qI * π₁ := by simp only [α, mul_assoc]
      obtain ⟨hαc, hαd⟩ := comm_qI_iff.mp hα_comm
      have hα_dvd : CoordDvd q α := conjIMap_fiber_dvd hq hq2 hπ₁n hπ₁nd hαn hαc hαd
      obtain ⟨v, hv⟩ := coordDvd_iff_exists_mul.mp hα_dvd
      have hvn : v.normSq = 1 := by
        have h := congrArg normSq hv; rw [hαn, normSq_mul, normSq_intCast] at h
        nlinarith [sq_pos_of_ne_zero hq0]
      have hvc : v.c = 0 := by
        have h := congrArg HurwitzQuaternion.c hv; simp only [c_mul, a_intCast, b_intCast,
          c_intCast, d_intCast, zero_mul, add_zero, sub_zero, hαc] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hq0
      have hvd : v.d = 0 := by
        have h := congrArg HurwitzQuaternion.d hv; simp only [d_mul, a_intCast, b_intCast,
          c_intCast, d_intCast, zero_mul, mul_zero, add_zero, sub_zero, hαd] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hq0
      refine ⟨v, gauss_unit_mem_iff.mp ⟨hvn, hvc, hvd⟩, ?_⟩
      have h1 : ((q : ℤ) : HurwitzQuaternion) * π₂ =
          ((q : ℤ) : HurwitzQuaternion) * (v * π₁) := by
        calc ((q : ℤ) : HurwitzQuaternion) * π₂
            = π₂ * (star π₁ * π₁) := by rw [star_mul_self, hπ₁n, intCast_mul_comm]
          _ = α * π₁ := (mul_assoc _ _ _).symm
          _ = ((q : ℤ) : HurwitzQuaternion) * (v * π₁) := by rw [hv, mul_assoc]
      exact (mul_left_cancel_hurwitz (intCast_ne_zero hq0) h1).symm
    · rintro ⟨v, hv, rfl⟩
      have hv1 : v.normSq = 1 := (gauss_unit_mem_iff.mpr hv).1
      have hvc : star v * qI * v = qI := by
        rcases hv with rfl | rfl | rfl | rfl <;> decide
      have heqv : star (v * π₁) * qI * (v * π₁) = star π₁ * qI * π₁ := by
        calc star (v * π₁) * qI * (v * π₁)
            = star π₁ * (star v * qI * v) * π₁ := by rw [star_mul]; simp only [mul_assoc]
          _ = star π₁ * qI * π₁ := by rw [hvc]
      refine ⟨⟨mem_normShell_iff.mpr (by rw [normSq_mul, hv1, hπ₁n, one_mul]),
        by rw [heqv]; exact hπ₁nd⟩, ?_⟩
      simp only [conjIMap, heqv]
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ mul_right_cancel_hurwitz hπ₁ne h),
    hU4_card]

/-- For every odd prime `q`, `r3 (q ^ 2) - 6 = 6 * (if q % 4 = 1 then q - 1 else q + 1)`. -/
theorem r3_prime_sq_sub_six {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    r3 (q ^ 2) - 6 = 6 * (if q % 4 = 1 then q - 1 else q + 1) := by
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne_zero
  let P := (normShell q).filter fun π ↦ ¬ CoordDvd q (star π * qI * π)
  have hP_card : P.card = 24 * (if q % 4 = 1 then q - 1 else q + 1) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := normShell q)
      (p := fun π ↦ CoordDvd q (star π * qI * π))
    change _ + P.card = _ at hsplit
    rw [card_normShell_of_odd_prime hq hq2, card_imprimShell_of_odd_prime hq hq2] at hsplit
    have hq_ge3 : 3 ≤ q := by have := hq.two_le; omega
    split_ifs at hsplit ⊢ <;> omega
  have hprim_card : 4 * (primThreeSquareFinset (q ^ 2)).card = P.card := by
    have hsum : ∑ t ∈ primThreeSquareFinset (q ^ 2),
        (P.filter fun π ↦ conjIMap π = t).card = P.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext π; simp only [Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hπ, _⟩ ↦ hπ, fun hπ ↦ ?_⟩
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hπ
        exact ⟨conjIMap π, conjIMap_mem_primThreeSquare hq hq2 h1 h2, hπ, rfl⟩
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
        intro π h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hconst : ∑ t ∈ primThreeSquareFinset (q ^ 2),
        (P.filter fun π ↦ conjIMap π = t).card =
        (primThreeSquareFinset (q ^ 2)).card * 4 := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨π₁, hπ₁, rfl⟩ := conjIMap_surj_primThreeSquare hq hq2 ht
      exact conjIMap_fiber_card hq hq2 hπ₁
    linarith
  have hsplit_r3 : r3 (q ^ 2) = 6 + (primThreeSquareFinset (q ^ 2)).card := by
    rw [r3_def]
    have hpart := (Finset.card_filter_add_card_filter_not (s := threeSquareFinset (q ^ 2))
      (p := fun t ↦ Int.gcd t.1 (Int.gcd t.2.1 t.2.2) = 1)).symm
    change (threeSquareFinset (q ^ 2)).card = (primThreeSquareFinset (q ^ 2)).card +
      ((threeSquareFinset (q ^ 2)).filter
        fun t ↦ ¬ Int.gcd t.1 (Int.gcd t.2.1 t.2.2) = 1).card at hpart
    have himp : ((threeSquareFinset (q ^ 2)).filter
        fun t ↦ ¬ Int.gcd t.1 (Int.gcd t.2.1 t.2.2) = 1) =
        ({(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)} :
          Finset (ℤ × ℤ × ℤ)).image
            (fun t ↦ ((q : ℤ) * t.1, (q : ℤ) * t.2.1, (q : ℤ) * t.2.2)) := by
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, mem_threeSquareFinset, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hsq, hne1⟩
        set g := Int.gcd x (Int.gcd y z)
        have hg1 : (g : ℤ) ∣ x := Int.gcd_dvd_left _ _
        have hg2 : (g : ℤ) ∣ y := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
        have hg3 : (g : ℤ) ∣ z := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
        have hgsq : g ^ 2 ∣ q ^ 2 := by
          have : (g : ℤ) ^ 2 ∣ x ^ 2 + y ^ 2 + z ^ 2 :=
            dvd_add (dvd_add (pow_dvd_pow_of_dvd hg1 2) (pow_dvd_pow_of_dvd hg2 2))
              (pow_dvd_pow_of_dvd hg3 2)
          rw [hsq] at this; exact_mod_cast this
        have hgq : g = q :=
          ((Nat.dvd_prime hq).mp ((Nat.pow_dvd_pow_iff two_ne_zero).mp hgsq)).resolve_left hne1
        rw [hgq] at hg1 hg2 hg3
        obtain ⟨x', rfl⟩ := hg1; obtain ⟨y', rfl⟩ := hg2; obtain ⟨z', rfl⟩ := hg3
        have h1 : x' ^ 2 + y' ^ 2 + z' ^ 2 = 1 := by
          push_cast at hsq; nlinarith [sq_pos_of_ne_zero hq0]
        have hx' : -1 ≤ x' ∧ x' ≤ 1 :=
          abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg y', sq_nonneg z']) (by norm_num)
        have hy' : -1 ≤ y' ∧ y' ≤ 1 :=
          abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg x', sq_nonneg z']) (by norm_num)
        have hz' : -1 ≤ z' ∧ z' ≤ 1 :=
          abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg x', sq_nonneg y']) (by norm_num)
        refine ⟨(x', y', z'), ?_, rfl, rfl, rfl⟩
        rcases (show x' = -1 ∨ x' = 0 ∨ x' = 1 by omega) with rfl | rfl | rfl <;>
        rcases (show y' = -1 ∨ y' = 0 ∨ y' = 1 by omega) with rfl | rfl | rfl <;>
        rcases (show z' = -1 ∨ z' = 0 ∨ z' = 1 by omega) with rfl | rfl | rfl <;> simp at h1 ⊢
      · rintro ⟨⟨a, b, c⟩, hmem, rfl, rfl, rfl⟩
        have h1 : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
          rcases hmem with h | h | h | h | h | h <;>
            rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num
        refine ⟨by push_cast; linear_combination (q : ℤ) ^ 2 * h1, fun hgcd ↦ ?_⟩
        have hqd : q ∣ Int.gcd ((q : ℤ) * a) (Int.gcd ((q : ℤ) * b) ((q : ℤ) * c)) :=
          Int.dvd_gcd (dvd_mul_right _ _)
            (Int.ofNat_dvd.mpr (Int.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)))
        rw [hgcd] at hqd; exact hq.ne_one (Nat.dvd_one.mp hqd)
    have hinj : Function.Injective (fun t : ℤ × ℤ × ℤ ↦
        ((q : ℤ) * t.1, (q : ℤ) * t.2.1, (q : ℤ) * t.2.2)) := by
      intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
      have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1
      have h3 := (Prod.mk.inj (Prod.mk.inj h).2).2
      exact Prod.ext (mul_left_cancel₀ hq0 h1)
        (Prod.ext (mul_left_cancel₀ hq0 h2) (mul_left_cancel₀ hq0 h3))
    have h6 : ((threeSquareFinset (q ^ 2)).filter
        fun t ↦ ¬ Int.gcd t.1 (Int.gcd t.2.1 t.2.2) = 1).card = 6 := by
      rw [himp, Finset.card_image_of_injective _ hinj]; decide
    omega
  omega

end TauCeti.GaussThreeSquares
