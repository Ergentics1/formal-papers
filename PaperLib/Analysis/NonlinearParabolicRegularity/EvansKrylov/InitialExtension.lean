module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Initial-Time Extension and Evans–Krylov Reduction

This module builds Seeley's constructive half-space `C^∞` extension operator and combines it with
`InitialGluing.lean` (which it re-exports publicly) to reduce the initial-interior Evans–Krylov
regularity problem on `U × [0, T]` to a uniform-in-`(t₀, T)` positive-time interior regularity
estimate under standard Lean axioms.

## Main declarations

* `TauCeti.PDE.parabolic_initial_of_positiveTime`: concavity-free parameterized reduction of
  initial-interior parabolic `C^{2,β}` and all-order `iteratedFDeriv` regularity on `K × [0, T]`
  to a uniform-in-`(t₀, T)` positive-time interior regularity theorem for any operator class `P`
  closed under Hessian symmetrization and smooth additive spacetime forcing.
* `TauCeti.PDE.evansKrylov_initial_of_positiveTime`: specialization of
  `parabolic_initial_of_positiveTime` to smooth Hessian-concave operators on symmetric-fiber
  convex jet domains.
* Re-exported from `InitialGluing`: `TauCeti.PDE.contDiffAt_piecewise_zero` and
  `TauCeti.PDE.iteratedFDeriv_eq_of_parabolic_pde_at_zero`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Set Topology
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet5 (n : ℕ) := Euc n × ℝ × ℝ × Euc n × Mat n

private lemma natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by simp

private lemma natCast_ne_infty (k : ℕ) : (k : WithTop ℕ∞) ≠ ∞ := by simp

private def jetMap {n : ℕ} (u : Euc n → ℝ → ℝ) (z : Euc n × ℝ) : Jet5 n :=
  (z.1, z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1, hessianMatrix (fun y ↦ u y z.2) z.1)

/-! ### Section 1: Seeley's constructive half-space `C^∞` extension operator -/
section SeeleyExtension

private def seeleyC : ℕ → ℝ
  | 0 => 1
  | k + 1 => -(2 / ((2 : ℝ) ^ (k + 1) - 1)) * seeleyC k

private lemma two_pow_succ_sub_one_ge (k : ℕ) : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) - 1 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); rw [pow_succ]; linarith

private lemma abs_seeleyC_succ_le (k : ℕ) :
    |seeleyC (k + 1)| ≤ (2 / (2 : ℝ) ^ k) * |seeleyC k| := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) - 1 :=
    lt_of_lt_of_le (by positivity) (two_pow_succ_sub_one_ge k)
  rw [seeleyC, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hpos)]
  gcongr; exact two_pow_succ_sub_one_ge k

private lemma summable_abs_seeleyC_mul_pow (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ |seeleyC k| * R ^ k := by
  let N : ℕ := Nat.ceil (4 * R)
  have hRN : 4 * R ≤ (2 : ℝ) ^ N :=
    (Nat.le_ceil (4 * R)).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le)
  have hbound : ∀ j : ℕ, |seeleyC (N + j)| * R ^ (N + j) ≤
      (|seeleyC N| * R ^ N) * ((1 : ℝ) / 2) ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + j) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N j)
      have hratio : (2 / (2 : ℝ) ^ (N + j)) * R ≤ (1 : ℝ) / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc |seeleyC (N + (j + 1))| * R ^ (N + (j + 1))
          = |seeleyC (N + j + 1)| * (R ^ (N + j) * R) := by rw [← Nat.add_assoc, pow_succ]
        _ ≤ ((2 / (2 : ℝ) ^ (N + j)) * |seeleyC (N + j)|) * (R ^ (N + j) * R) := by
          gcongr; exact abs_seeleyC_succ_le (N + j)
        _ = ((2 / (2 : ℝ) ^ (N + j)) * R) * (|seeleyC (N + j)| * R ^ (N + j)) := by ring
        _ ≤ ((1 : ℝ) / 2) * ((|seeleyC N| * R ^ N) * ((1 : ℝ) / 2) ^ j) :=
          mul_le_mul hratio ih (by positivity) (by norm_num)
        _ = (|seeleyC N| * R ^ N) * ((1 : ℝ) / 2) ^ (j + 1) := by rw [pow_succ]; ring
  exact (summable_nat_add_iff N).mp (by
    simpa only [Nat.add_comm] using Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound
      (summable_geometric_two.mul_left _))

private def seeleyH (z : ℝ) : ℝ := ∑' k : ℕ, seeleyC k * z ^ k

private lemma seeleyH_eq (z : ℝ) : seeleyH z = (1 - z) * seeleyH (z / 2) := by
  have hsum : ∀ w : ℝ, Summable fun k : ℕ ↦ seeleyC k * w ^ k := fun w ↦ Summable.of_norm (by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow] using
      summable_abs_seeleyC_mul_pow |w| (abs_nonneg w))
  have hsz := hsum z; have hsz2 := hsum (z / 2)
  have hterm : ∀ k : ℕ, seeleyC (k + 1) * z ^ (k + 1) =
      seeleyC (k + 1) * (z / 2) ^ (k + 1) - z * (seeleyC k * (z / 2) ^ k) := fun k ↦ by
    have hne : (2 : ℝ) ^ (k + 1) - 1 ≠ 0 :=
      (lt_of_lt_of_le (by positivity) (two_pow_succ_sub_one_ge k)).ne'
    have h2 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    simp only [seeleyC, div_pow]; field_simp [hne, h2, h2k]
    rw [pow_succ (2 : ℝ) k, pow_succ z k]; ring
  have h1 : seeleyH z = 1 + ∑' k : ℕ, seeleyC (k + 1) * z ^ (k + 1) := by
    simpa only [seeleyH, seeleyC, pow_zero, mul_one] using hsz.tsum_eq_zero_add
  have h2 : seeleyH (z / 2) = 1 + ∑' k : ℕ, seeleyC (k + 1) * (z / 2) ^ (k + 1) := by
    simpa only [seeleyH, seeleyC, pow_zero, mul_one] using hsz2.tsum_eq_zero_add
  rw [h1, tsum_congr hterm, ((summable_nat_add_iff 1).mpr hsz2).tsum_sub (hsz2.mul_left z),
    tsum_mul_left]
  change 1 + ((∑' k : ℕ, seeleyC (k + 1) * (z / 2) ^ (k + 1)) - z * seeleyH (z / 2)) =
    (1 - z) * seeleyH (z / 2); linarith

private lemma seeleyH_two_pow : ∀ m : ℕ, seeleyH ((2 : ℝ) ^ m) = 0
  | 0 => by rw [pow_zero, seeleyH_eq]; ring
  | m + 1 => by
    rw [seeleyH_eq, show (2 : ℝ) ^ (m + 1) / 2 = (2 : ℝ) ^ m by rw [pow_succ]; ring,
      seeleyH_two_pow m, mul_zero]

private def seeleyD (k : ℕ) : ℝ := seeleyC k / ((2 : ℝ) ^ k + 1)

private lemma summable_abs_seeleyD_mul_pow (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ |seeleyD k| * R ^ k := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_abs_seeleyC_mul_pow R hR)
  have hden : (1 : ℝ) ≤ (2 : ℝ) ^ k + 1 := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  rw [seeleyD, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden)]
  exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hden) (pow_nonneg hR k)

private def seeleyG (z : ℝ) : ℝ := ∑' k : ℕ, seeleyD k * z ^ k

private lemma seeleyG_two_pow : ∀ m : ℕ, seeleyG ((2 : ℝ) ^ m) = (-1 : ℝ) ^ m * seeleyG 1
  | 0 => by simp
  | m + 1 => by
    have hsumD : ∀ w : ℝ, Summable fun k : ℕ ↦ seeleyD k * w ^ k := fun w ↦ Summable.of_norm (by
      simpa only [Real.norm_eq_abs, abs_mul, abs_pow] using
        summable_abs_seeleyD_mul_pow |w| (abs_nonneg w))
    have hadd : seeleyG (2 * (2 : ℝ) ^ m) + seeleyG ((2 : ℝ) ^ m) = seeleyH ((2 : ℝ) ^ m) := by
      rw [seeleyG, seeleyG, ← (hsumD _).tsum_add (hsumD _)]; refine tsum_congr fun k ↦ ?_
      have hne : (2 : ℝ) ^ k + 1 ≠ 0 := by positivity
      simp only [seeleyD, mul_pow]; field_simp [hne]
    rw [show 2 * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 1) by rw [pow_succ]; ring, seeleyH_two_pow m] at hadd
    rw [show seeleyG ((2 : ℝ) ^ (m + 1)) = -seeleyG ((2 : ℝ) ^ m) by linarith,
      seeleyG_two_pow m, pow_succ]; ring

private lemma seeleyG_one_pos : 0 < seeleyG 1 := by
  have hsum : Summable seeleyD := Summable.of_norm (by
    simpa only [Real.norm_eq_abs, one_pow, mul_one] using
      summable_abs_seeleyD_mul_pow 1 zero_le_one)
  have hsplit : seeleyG 1 = (∑ k ∈ Finset.range 4, seeleyD k) + ∑' k : ℕ, seeleyD (k + 4) := by
    simpa only [seeleyG, one_pow, mul_one] using (hsum.sum_add_tsum_nat_add 4).symm
  have hhead : ∑ k ∈ Finset.range 4, seeleyD k = (109 : ℝ) / 1890 := by
    norm_num [Finset.sum_range_succ, seeleyD, seeleyC]
  have htail_c : ∀ k : ℕ, |seeleyC (k + 4)| ≤ (16 / 315 : ℝ) * ((1 : ℝ) / 2) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num [seeleyC]
    | succ k ih =>
      have h16 : (2 : ℝ) ^ (k + 4) = 16 * (2 : ℝ) ^ k := by rw [pow_add]; ring
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hdiv : 2 / (2 : ℝ) ^ (k + 4) ≤ (1 : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
      calc |seeleyC (k + 1 + 4)| = |seeleyC (k + 4 + 1)| := by
            rw [show k + 1 + 4 = k + 4 + 1 by omega]
        _ ≤ (2 / (2 : ℝ) ^ (k + 4)) * |seeleyC (k + 4)| := abs_seeleyC_succ_le (k + 4)
        _ ≤ ((1 : ℝ) / 2) * ((16 / 315 : ℝ) * ((1 : ℝ) / 2) ^ k) :=
          mul_le_mul hdiv ih (abs_nonneg _) (by norm_num)
        _ = (16 / 315 : ℝ) * ((1 : ℝ) / 2) ^ (k + 1) := by rw [pow_succ]; ring
  have htail_d : ∀ k : ℕ, |seeleyD (k + 4)| ≤ (16 / 5355 : ℝ) * ((1 : ℝ) / 2) ^ k := fun k ↦ by
    have h16 : (2 : ℝ) ^ (k + 4) = 16 * (2 : ℝ) ^ k := by rw [pow_add]; ring
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hden : (17 : ℝ) ≤ (2 : ℝ) ^ (k + 4) + 1 := by linarith
    rw [seeleyD, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (2 : ℝ) ^ (k + 4) + 1)]
    exact (div_le_div₀ (by positivity) (htail_c k) (by norm_num) hden).trans_eq (by ring)
  have hsum_abs : Summable fun k : ℕ ↦ ‖seeleyD (k + 4)‖ := Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa only [Real.norm_eq_abs] using htail_d k)
    (summable_geometric_two.mul_left _)
  have htail_bound : |∑' k : ℕ, seeleyD (k + 4)| ≤ (32 : ℝ) / 5355 := calc
    |∑' k : ℕ, seeleyD (k + 4)| = ‖∑' k : ℕ, seeleyD (k + 4)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖seeleyD (k + 4)‖ := norm_tsum_le_tsum_norm hsum_abs
    _ ≤ ∑' k : ℕ, (16 / 5355 : ℝ) * ((1 : ℝ) / 2) ^ k := hsum_abs.tsum_le_tsum
        (fun k ↦ by simpa only [Real.norm_eq_abs] using htail_d k)
        (summable_geometric_two.mul_left _)
    _ = (32 : ℝ) / 5355 := by rw [tsum_mul_left, tsum_geometric_two]; norm_num
  rw [hsplit, hhead]; linarith [(abs_le.mp htail_bound).1]

private def seeleyA (k : ℕ) : ℝ := seeleyD k / seeleyG 1

private lemma summable_abs_seeleyA_mul_two_pow (m : ℕ) :
    Summable fun k : ℕ ↦ |seeleyA k| * ((2 : ℝ) ^ k) ^ m := by
  rw [show (fun k : ℕ ↦ |seeleyA k| * ((2 : ℝ) ^ k) ^ m) =
      fun k ↦ (seeleyG 1)⁻¹ * (|seeleyD k| * ((2 : ℝ) ^ m) ^ k) from funext fun k ↦ by
    rw [seeleyA, abs_div, abs_of_pos seeleyG_one_pos, div_eq_inv_mul, ← pow_mul, mul_comm k m,
      pow_mul]; ring]
  exact (summable_abs_seeleyD_mul_pow ((2 : ℝ) ^ m) (by positivity)).mul_left _

private lemma summable_seeleyA_mul_neg_two_pow (m : ℕ) :
    Summable fun k : ℕ ↦ seeleyA k * (-(2 : ℝ) ^ k) ^ m := by
  refine Summable.of_norm ?_
  have hrew : (fun k : ℕ ↦ ‖seeleyA k * (-(2 : ℝ) ^ k) ^ m‖) =
      fun k ↦ |seeleyA k| * ((2 : ℝ) ^ k) ^ m := funext fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
      abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)]
  rw [hrew]; exact summable_abs_seeleyA_mul_two_pow m

private lemma seeleyA_moment (m : ℕ) : ∑' k : ℕ, seeleyA k * (-(2 : ℝ) ^ k) ^ m = 1 := by
  rw [show (fun k : ℕ ↦ seeleyA k * (-(2 : ℝ) ^ k) ^ m) =
      fun k ↦ ((-1 : ℝ) ^ m / seeleyG 1) * (seeleyD k * ((2 : ℝ) ^ m) ^ k) from funext fun k ↦ by
    rw [seeleyA, neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm k m, pow_mul]; ring,
    tsum_mul_left]
  change ((-1 : ℝ) ^ m / seeleyG 1) * seeleyG ((2 : ℝ) ^ m) = 1; rw [seeleyG_two_pow m]
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc ((-1 : ℝ) ^ m / seeleyG 1) * ((-1 : ℝ) ^ m * seeleyG 1)
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (seeleyG 1 / seeleyG 1) := by ring
    _ = 1 := by rw [hsq, div_self seeleyG_one_pos.ne', mul_one]

private def seeleyScaleCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    (E × ℝ) →L[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod ((-(2 : ℝ) ^ k) • ContinuousLinearMap.snd ℝ E ℝ)

private lemma norm_seeleyScaleCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ‖(seeleyScaleCLM (E := E) k)‖ ≤ (2 : ℝ) ^ k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  change max ‖z.1‖ ‖-(2 : ℝ) ^ k * z.2‖ ≤ (2 : ℝ) ^ k * ‖z‖
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  refine max_le ((norm_fst_le z).trans (by nlinarith [norm_nonneg z])) ?_
  rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_snd_le z) (by positivity)

private lemma multilinear_scale_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E × ℝ) ℝ) (v : Fin j → E × ℝ) (c : ℝ) :
    A (fun i ↦ ((v i).1, c * (v i).2)) =
      ∑ σ : Fin j → Bool, c ^ (Finset.univ.filter fun i ↦ σ i = true).card *
        A (fun i ↦ if σ i then ((0 : E), (v i).2) else ((v i).1, 0)) := by
  rw [show (fun i : Fin j ↦ ((v i).1, c * (v i).2)) =
      fun i ↦ ∑ b : Bool, if b then c • ((0 : E), (v i).2) else ((v i).1, 0) from
      funext fun i ↦ by ext <;> simp]
  change A.toMultilinearMap _ = _; rw [A.toMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show (fun i : Fin j ↦ if σ i then c • ((0 : E), (v i).2) else ((v i).1, 0)) =
      fun i ↦ (if σ i = true then c else (1 : ℝ)) •
        (if σ i then ((0 : E), (v i).2) else ((v i).1, 0)) from
      funext fun i ↦ by cases σ i <;> simp, A.toMultilinearMap.map_smul_univ]
  simp only [RingHom.id_apply, smul_eq_mul, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  rfl

private lemma seeley_multilinear_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E × ℝ) ℝ) :
    ∑' k : ℕ, seeleyA k • A.compContinuousLinearMap (fun _ ↦ seeleyScaleCLM k) = A := by
  have hsum_A : Summable fun k : ℕ ↦
      seeleyA k • A.compContinuousLinearMap (fun _ ↦ seeleyScaleCLM k) := by
    refine Summable.of_norm_bounded ((summable_abs_seeleyA_mul_two_pow j).mul_left ‖A‖) fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hprod : (∏ _i : Fin j, ‖seeleyScaleCLM (E := E) k‖) ≤ ((2 : ℝ) ^ k) ^ j := calc
      ∏ _i : Fin j, ‖seeleyScaleCLM (E := E) k‖ ≤ ∏ _i : Fin j, (2 : ℝ) ^ k := by
        gcongr; exact norm_seeleyScaleCLM_le k
      _ = ((2 : ℝ) ^ k) ^ j := by simp
    exact (mul_le_mul_of_nonneg_left
      ((A.norm_compContinuousLinearMap_le (fun _ ↦ seeleyScaleCLM k)).trans
        (mul_le_mul_of_nonneg_left hprod (norm_nonneg A))) (abs_nonneg _)).trans_eq (by ring)
  ext v
  let evalV : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E × ℝ) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun B ↦ B v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (∏ i : Fin j, ‖v i‖) (fun B ↦ by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using B.le_opNorm v)
  have heval_tsum : (∑' k : ℕ, seeleyA k •
      A.compContinuousLinearMap (fun _ ↦ seeleyScaleCLM k)) v =
      ∑' k : ℕ, seeleyA k * A (fun i ↦ seeleyScaleCLM k (v i)) := by
    simpa only [evalV, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_apply, smul_eq_mul, ContinuousMultilinearMap.compContinuousLinearMap_apply] using
      evalV.map_tsum hsum_A
  rw [heval_tsum]
  let coeff : (Fin j → Bool) → ℝ := fun σ ↦
    A (fun i ↦ if σ i then ((0 : E), (v i).2) else ((v i).1, 0))
  let deg : (Fin j → Bool) → ℕ := fun σ ↦ (Finset.univ.filter fun i ↦ σ i = true).card
  have hterm : ∀ k : ℕ, seeleyA k * A (fun i ↦ seeleyScaleCLM k (v i)) =
      ∑ σ ∈ (Finset.univ : Finset (Fin j → Bool)),
        (seeleyA k * (-(2 : ℝ) ^ k) ^ deg σ) * coeff σ := fun k ↦ by
    have hsc : (fun i ↦ seeleyScaleCLM k (v i)) = fun i ↦ ((v i).1, -(2 : ℝ) ^ k * (v i).2) := rfl
    rw [hsc, multilinear_scale_snd A v (-(2 : ℝ) ^ k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by dsimp only [deg, coeff]; ring
  calc ∑' k : ℕ, seeleyA k * A (fun i ↦ seeleyScaleCLM k (v i))
      = ∑' k : ℕ, ∑ σ ∈ (Finset.univ : Finset (Fin j → Bool)),
          (seeleyA k * (-(2 : ℝ) ^ k) ^ deg σ) * coeff σ := tsum_congr hterm
    _ = ∑ σ ∈ (Finset.univ : Finset (Fin j → Bool)),
          ∑' k : ℕ, (seeleyA k * (-(2 : ℝ) ^ k) ^ deg σ) * coeff σ :=
        Summable.tsum_finsetSum (f := fun σ k ↦ (seeleyA k * (-(2 : ℝ) ^ k) ^ deg σ) * coeff σ)
          (fun σ _ ↦ (summable_seeleyA_mul_neg_two_pow (deg σ)).mul_right (coeff σ))
    _ = ∑ σ ∈ (Finset.univ : Finset (Fin j → Bool)), coeff σ :=
        Finset.sum_congr rfl fun σ _ ↦ by rw [tsum_mul_right, seeleyA_moment, one_mul]
    _ = A v := by simpa only [one_mul, one_pow] using (multilinear_scale_snd A v 1).symm

private lemma contDiff_seeleySeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {Hm : E × ℝ → ℝ} (hHm_cd : ContDiff ℝ m Hm)
    (hHm_bdd : ∀ j ≤ m, ∃ C ≥ 0, ∀ z, ‖iteratedFDeriv ℝ j Hm z‖ ≤ C) :
    ContDiff ℝ m (fun z : E × ℝ ↦ ∑' k : ℕ, seeleyA k * Hm (seeleyScaleCLM k z)) ∧
    ∀ j ≤ m, ∀ y : E,
      iteratedFDeriv ℝ j (fun z : E × ℝ ↦ ∑' k : ℕ, seeleyA k * Hm (seeleyScaleCLM k z)) (y, 0) =
        iteratedFDeriv ℝ j Hm (y, 0) := by
  choose C_H hC_H0 hC_H using hHm_bdd
  let h_term : ℕ → E × ℝ → ℝ := fun k z ↦ seeleyA k * Hm (seeleyScaleCLM k z)
  let v_bnd : ℕ → ℕ → ℝ := fun j k ↦
    (if hj : j ≤ m then C_H j hj else 0) * (|seeleyA k| * ((2 : ℝ) ^ k) ^ j)
  have hh_cd : ∀ k, ContDiff ℝ m (h_term k) := fun k ↦
    contDiff_const.mul (hHm_cd.comp (seeleyScaleCLM (E := E) k).contDiff)
  have hh_deriv : ∀ (j k : ℕ) (z : E × ℝ), j ≤ m →
      iteratedFDeriv ℝ j (h_term k) z =
        seeleyA k • (iteratedFDeriv ℝ j Hm (seeleyScaleCLM k z)).compContinuousLinearMap
          (fun _ ↦ seeleyScaleCLM k) := fun j k z hj ↦ by
    have hj_le : (j : WithTop ℕ∞) ≤ m := by exact_mod_cast hj
    have hcomp_cd : ContDiff ℝ m (Hm ∘ seeleyScaleCLM k) :=
      hHm_cd.comp (seeleyScaleCLM (E := E) k).contDiff
    rw [show h_term k = seeleyA k • (Hm ∘ seeleyScaleCLM k) from
        funext fun w ↦ by simp [h_term, smul_eq_mul],
      iteratedFDeriv_const_smul_apply (hcomp_cd.contDiffAt.of_le hj_le)]
    congr 1; exact (seeleyScaleCLM k).iteratedFDeriv_comp_right hHm_cd z hj_le
  have hh_bound : ∀ (j k : ℕ) (z : E × ℝ), (j : ℕ∞) ≤ m →
      ‖iteratedFDeriv ℝ j (h_term k) z‖ ≤ v_bnd j k := fun j k z hj_e ↦ by
    have hj : j ≤ m := by exact_mod_cast hj_e
    rw [hh_deriv j k z hj, norm_smul, Real.norm_eq_abs]
    have hprod : (∏ _i : Fin j, ‖seeleyScaleCLM (E := E) k‖) ≤ ((2 : ℝ) ^ k) ^ j := calc
      ∏ _i : Fin j, ‖seeleyScaleCLM (E := E) k‖ ≤ ∏ _i : Fin j, (2 : ℝ) ^ k := by
        gcongr; exact norm_seeleyScaleCLM_le k
      _ = ((2 : ℝ) ^ k) ^ j := by simp
    have hcomp := (iteratedFDeriv ℝ j Hm (seeleyScaleCLM k z)).norm_compContinuousLinearMap_le
      (fun _ ↦ seeleyScaleCLM k)
    dsimp only [v_bnd]; simp only [hj, ↓reduceDIte]
    exact (mul_le_mul_of_nonneg_left
      (hcomp.trans (mul_le_mul (hC_H j hj _) hprod (by positivity) (hC_H0 j hj)))
      (abs_nonneg _)).trans_eq (by ring)
  have hv_sum : ∀ j : ℕ, (j : ℕ∞) ≤ m → Summable (v_bnd j) := fun j _ ↦
    (summable_abs_seeleyA_mul_two_pow j).mul_left _
  refine ⟨contDiff_tsum hh_cd hv_sum hh_bound, fun j hj y ↦ ?_⟩
  rw [iteratedFDeriv_tsum_apply hh_cd hv_sum hh_bound (by exact_mod_cast hj)]
  have hterm_eq : ∀ k : ℕ, iteratedFDeriv ℝ j (h_term k) (y, 0) =
      seeleyA k • (iteratedFDeriv ℝ j Hm (y, 0)).compContinuousLinearMap
        (fun _ ↦ seeleyScaleCLM k) := fun k ↦ by
    rw [hh_deriv j k (y, 0) hj,
      show seeleyScaleCLM k (y, (0 : ℝ)) = (y, (0 : ℝ)) by ext <;> simp [seeleyScaleCLM]]
  simp_rw [hterm_eq]; exact seeley_multilinear_sum (iteratedFDeriv ℝ j Hm (y, 0))

private def seeleyCutoff (T : ℝ) (hT : 0 < T) : ContDiffBump (0 : ℝ) :=
  ⟨T / 4, T / 2, by positivity, by linarith⟩

private def seeleyExtend {n : ℕ} (T : ℝ) (hT : 0 < T) (u : Euc n → ℝ → ℝ)
    (x : Euc n) (t : ℝ) : ℝ :=
  if t < 0 then
    ∑' k : ℕ, seeleyA k * (seeleyCutoff T hT (-(2 : ℝ) ^ k * t) * u x (-(2 : ℝ) ^ k * t))
  else u x t

private lemma contDiffAt_seeleyExtend {n : ℕ} {V : Set (Euc n)} {T : ℝ} {u : Euc n → ℝ → ℝ}
    (hV : IsOpen V) (hT : 0 < T) (hu : ∀ z ∈ V ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) :
    ∀ z ∈ V ×ˢ Iic T, ContDiffAt ℝ ∞ (uncurry (seeleyExtend T hT u)) z := by
  let f : ContDiffBump (0 : ℝ) := seeleyCutoff T hT
  rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩; rcases lt_trichotomy t₀ 0 with hneg | heq0 | hpos
  · have hpos_half : 0 < -t₀ / 2 := by linarith
    let K₀ : ℕ := Nat.ceil ((T / 2) / (-t₀ / 2))
    have hK₀ : T / 2 ≤ (2 : ℝ) ^ K₀ * (-t₀ / 2) := (div_le_iff₀ hpos_half).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := K₀)).le))
    have hloc_eq : uncurry (seeleyExtend T hT u) =ᶠ[𝓝 (x₀, t₀)]
        (fun z : Euc n × ℝ ↦ ∑ k ∈ Finset.range K₀,
          seeleyA k * (f (-(2 : ℝ) ^ k * z.2) * u z.1 (-(2 : ℝ) ^ k * z.2))) := by
      filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds
        ⟨trivial, show t₀ < t₀ / 2 by linarith⟩] with z hz
      have hz_lt : z.2 < t₀ / 2 := hz.2; have hz_neg : z.2 < 0 := by linarith
      simp only [uncurry, seeleyExtend, hz_neg, ↓reduceIte]; refine tsum_eq_sum fun k hk ↦ ?_
      have hk_ge : K₀ ≤ k := not_lt.mp (by simpa [Finset.mem_range] using hk)
      have hpos_arg : 0 < -(2 : ℝ) ^ k * z.2 := by
        have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        nlinarith
      have harg_ge : f.rOut ≤ dist (-(2 : ℝ) ^ k * z.2) (0 : ℝ) := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos_arg]
        have hmul := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_ge)
          (show -t₀ / 2 ≤ -z.2 by linarith) hpos_half.le (by positivity)
        have hnm : (2 : ℝ) ^ k * (-z.2) = -(2 : ℝ) ^ k * z.2 := by ring
        change T / 2 ≤ -(2 : ℝ) ^ k * z.2; linarith
      change seeleyA k * (f (-(2 : ℝ) ^ k * z.2) * u z.1 (-(2 : ℝ) ^ k * z.2)) = 0
      rw [f.zero_of_le_dist harg_ge, zero_mul, mul_zero]
    refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun k _ ↦
      ContDiffAt.mul contDiffAt_const ?_) hloc_eq
    let s₀ : ℝ := -(2 : ℝ) ^ k * t₀
    by_cases hs₀ : s₀ < T
    · have hs₀_pos : 0 < s₀ := by
        have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        dsimp only [s₀]; nlinarith
      exact (f.contDiff.contDiffAt.comp (x₀, t₀) (contDiffAt_const.mul contDiffAt_snd)).mul
        ((hu (x₀, s₀) ⟨hx₀, hs₀_pos.le, hs₀.le⟩).comp (x₀, t₀)
          (contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd)))
    · have hcont : ContinuousAt (fun z : Euc n × ℝ ↦ -(2 : ℝ) ^ k * z.2) (x₀, t₀) :=
        continuousAt_const.mul continuousAt_snd
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hcont.eventually (isOpen_Ioi.mem_nhds (show T / 2 < s₀ by
        linarith [not_lt.mp hs₀]))] with z hz
      have hdist : f.rOut ≤ dist (-(2 : ℝ) ^ k * z.2) (0 : ℝ) := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans (by positivity) hz)]; exact le_of_lt hz
      change f (-(2 : ℝ) ^ k * z.2) * u z.1 (-(2 : ℝ) ^ k * z.2) = 0
      rw [f.zero_of_le_dist hdist, zero_mul]
  · subst heq0; rw [contDiffAt_infty]; intro m
    let S_m : Set (Euc n × ℝ) := {z | z.1 ∈ V ∧ ContDiffAt ℝ m (uncurry u) z}
    have hS_open : IsOpen S_m := isOpen_iff_mem_nhds.mpr fun z ⟨hzV, hzm⟩ ↦
      Filter.inter_mem ((hV.preimage continuous_fst).mem_nhds hzV)
        (hzm.eventually (natCast_ne_infty m))
    have hS_sub : ({x₀} : Set _) ×ˢ Icc 0 (T / 2) ⊆ S_m := by
      rintro ⟨x, t⟩ ⟨hx, ht0, ht1⟩; rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨hx₀, (hu (x, t) ⟨hx₀, ht0, by linarith⟩).of_le (natCast_le_infty m)⟩
    obtain ⟨W, J, hW_open, hJ_open, hx₀W, hIccJ, hWJ⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hS_open hS_sub
    obtain ⟨r₂, hr₂, hballW⟩ := Metric.isOpen_iff.mp hW_open x₀ (hx₀W rfl)
    obtain ⟨ε₀, hε₀, hballJ⟩ :=
      Metric.isOpen_iff.mp hJ_open 0 (hIccJ (left_mem_Icc.mpr (by positivity)))
    let r : ℝ := r₂ / 2; have hr_eq : r = r₂ / 2 := rfl; have hr : 0 < r := half_pos hr₂
    let ε : ℝ := min ε₀ (T / 4); have hε : 0 < ε := lt_min hε₀ (by positivity)
    let ρ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, by linarith⟩
    let gm : ContDiffBump (T / 2 : ℝ) := ⟨T / 2 + ε / 4, T / 2 + ε / 2, by positivity, by linarith⟩
    let Hm : Euc n × ℝ → ℝ := fun z ↦ ρ z.1 * (gm z.2 * f z.2) * u z.1 z.2
    have hHm_zero_out : ∀ z : Euc n × ℝ,
        z ∉ Metric.closedBall x₀ r ×ˢ Icc (-(ε / 2)) (T / 2) → Hm =ᶠ[𝓝 z] 0 := fun z hz ↦ by
      filter_upwards [(Metric.isClosed_closedBall.prod isClosed_Icc).isOpen_compl.mem_nhds hz]
        with w hw
      change ρ w.1 * (gm w.2 * f w.2) * u w.1 w.2 = 0
      by_cases hwx : w.1 ∈ Metric.closedBall x₀ r
      · have hwt : w.2 ∉ Icc (-(ε / 2)) (T / 2) := fun ht ↦ hw ⟨hwx, ht⟩
        simp only [Set.mem_Icc, not_and_or, not_le] at hwt; rcases hwt with hlo | hhi
        · have hd : gm.rOut ≤ dist w.2 (T / 2) := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]; change T / 2 + ε / 2 ≤ -(w.2 - T / 2)
            linarith
          rw [gm.zero_of_le_dist hd, zero_mul, mul_zero, zero_mul]
        · have hd : f.rOut ≤ dist w.2 (0 : ℝ) := by
            rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; change T / 2 ≤ w.2; linarith
          rw [f.zero_of_le_dist hd, mul_zero, mul_zero, zero_mul]
      · rw [ρ.zero_of_le_dist (not_le.mp (by simpa [Metric.mem_closedBall] using hwx)).le,
          zero_mul, zero_mul]
    have hHm_cd : ContDiff ℝ m Hm := contDiff_iff_contDiffAt.mpr fun z ↦ by
      by_cases hz : z ∈ Metric.closedBall x₀ r ×ˢ Icc (-(ε / 2)) (T / 2)
      · have hzW : z.1 ∈ W := hballW (by
          rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hz.1, hr_eq])
        have hzJ : z.2 ∈ J := by
          by_cases h0 : 0 ≤ z.2
          · exact hIccJ ⟨h0, hz.2.2⟩
          · exact hballJ (by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (not_le.mp h0)]
              linarith [hz.2.1, min_le_left ε₀ (T / 4)])
        exact (((ρ.contDiff.of_le (natCast_le_infty m)).contDiffAt.comp z contDiffAt_fst).mul
          (((gm.contDiff.of_le (natCast_le_infty m)).contDiffAt.comp z contDiffAt_snd).mul
            ((f.contDiff.of_le (natCast_le_infty m)).contDiffAt.comp z contDiffAt_snd))).mul
          (hWJ ⟨hzW, hzJ⟩).2
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hHm_zero_out z hz)
    have hHm_bdd : ∀ j ≤ m, ∃ C ≥ 0, ∀ z, ‖iteratedFDeriv ℝ j Hm z‖ ≤ C := fun j hj ↦ by
      obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ r).prod
        (isCompact_Icc (a := -(ε / 2)) (b := T / 2))).exists_bound_of_continuousOn
        (hHm_cd.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun z ↦ ?_⟩
      by_cases hz : z ∈ Metric.closedBall x₀ r ×ˢ Icc (-(ε / 2)) (T / 2)
      · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hC z hz).trans (le_max_left _ _)
      · rw [((hHm_zero_out z hz).iteratedFDeriv ℝ j).eq_of_nhds,
          show iteratedFDeriv ℝ j (0 : Euc n × ℝ → ℝ) z = 0 from iteratedFDeriv_const_zero j z,
          norm_zero]; exact le_max_right _ _
    obtain ⟨hwm_cd, hwm_Hm⟩ := contDiff_seeleySeries hHm_cd hHm_bdd
    let wm : Euc n × ℝ → ℝ := fun z ↦ ∑' k : ℕ, seeleyA k * Hm (seeleyScaleCLM k z)
    have hwm_jet : ∀ j ≤ m, ∀ y ∈ Metric.ball x₀ (r / 2),
        iteratedFDeriv ℝ j wm (y, 0) = iteratedFDeriv ℝ j (uncurry u) (y, 0) := fun j hj y hy ↦ by
      have hHm_ev : Hm =ᶠ[𝓝 (y, (0 : ℝ))] uncurry u := by
        filter_upwards [(Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
          ⟨hy, show -(ε / 4) < (0 : ℝ) by linarith, show (0 : ℝ) < T / 4 by positivity⟩] with w hw
        have hρ1 : ρ w.1 = 1 := ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw.1)
        have hf1 : f w.2 = 1 := f.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; change -(T / 4) ≤ _ ∧ _
          exact ⟨by linarith [hw.2.1, min_le_right ε₀ (T / 4)], hw.2.2.le⟩)
        have hgm1 : gm w.2 = 1 := gm.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          change -(T / 2 + ε / 4) ≤ w.2 - T / 2 ∧ w.2 - T / 2 ≤ T / 2 + ε / 4
          exact ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩)
        change ρ w.1 * (gm w.2 * f w.2) * u w.1 w.2 = u w.1 w.2
        rw [hρ1, hgm1, hf1, mul_one, mul_one, one_mul]
      exact (hwm_Hm j hj y).trans (hHm_ev.iteratedFDeriv ℝ j).eq_of_nhds
    have hpiece_eq : uncurry (seeleyExtend T hT u) =ᶠ[𝓝 (x₀, (0 : ℝ))]
        (fun z : Euc n × ℝ ↦ if z.2 < 0 then wm z else uncurry u z) := by
      filter_upwards [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨Metric.mem_ball_self (half_pos hr), trivial⟩] with z hz
      by_cases hlt : z.2 < 0
      · simp only [uncurry, seeleyExtend, hlt, ↓reduceIte, wm, Hm]; refine tsum_congr fun k ↦ ?_
        have hρ1 : ρ z.1 = 1 := ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz.1)
        change seeleyA k * (f (-(2 : ℝ) ^ k * z.2) * u z.1 (-(2 : ℝ) ^ k * z.2)) =
          seeleyA k * (ρ z.1 * (gm (-(2 : ℝ) ^ k * z.2) * f (-(2 : ℝ) ^ k * z.2)) *
            u z.1 (-(2 : ℝ) ^ k * z.2))
        have hs_pos : 0 ≤ -(2 : ℝ) ^ k * z.2 := by
          have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
          nlinarith
        by_cases hle : -(2 : ℝ) ^ k * z.2 ≤ T / 2
        · have hgm1 : gm (-(2 : ℝ) ^ k * z.2) = 1 := gm.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            change -(T / 2 + ε / 4) ≤ -(2 : ℝ) ^ k * z.2 - T / 2 ∧
              -(2 : ℝ) ^ k * z.2 - T / 2 ≤ T / 2 + ε / 4
            exact ⟨by linarith, by linarith⟩)
          rw [hρ1, hgm1, one_mul, one_mul]
        · have hd : f.rOut ≤ dist (-(2 : ℝ) ^ k * z.2) (0 : ℝ) := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_pos]; exact (not_le.mp hle).le
          rw [f.zero_of_le_dist hd, mul_zero, mul_zero, zero_mul]
      · simp [uncurry, seeleyExtend, hlt]
    exact (contDiffAt_piecewise_zero_nat m Metric.isOpen_ball (Metric.mem_ball_self (half_pos hr))
      (fun _ _ ↦ hwm_cd.contDiffAt) (fun y hy ↦ (hWJ ⟨hballW (by
        rw [Metric.mem_ball]; linarith [Metric.mem_ball.mp hy, hr_eq]),
        hIccJ (left_mem_Icc.mpr (by positivity))⟩).2) hwm_jet).congr_of_eventuallyEq hpiece_eq
  · exact (hu (x₀, t₀) ⟨hx₀, hpos.le, ht₀⟩).congr_of_eventuallyEq (by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hpos] with z hz
      simp [uncurry, seeleyExtend, not_lt.mpr hz.le])

end SeeleyExtension

/-! ### Section 2: Symmetrization and main initial-time Evans–Krylov reduction -/
section MainReduction

variable {n : ℕ}

private def symMat (R : Mat n) : Mat n := (1 / 2 : ℝ) • (R + R.transpose)

private lemma symMat_eq_self {R : Mat n} (hR : R.IsSymm) : symMat R = R := by
  ext i j; simp only [symMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, hR.apply i j]; ring

private def symMatCLM : Mat n →L[ℝ] Mat n :=
  LinearMap.mkContinuous
    { toFun := symMat
      map_add' := fun _ _ ↦ by
        ext i j; simp only [symMat, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
          smul_eq_mul]; ring
      map_smul' := fun _ _ ↦ by
        ext i j; simp only [symMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
          smul_eq_mul, RingHom.id_apply]; ring }
    1 (fun R ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Matrix.norm_le_iff (norm_nonneg R)]
      intro i j; simp only [symMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        smul_eq_mul, Real.norm_eq_abs]
      have h1 : |R i j| ≤ ‖R‖ := Matrix.norm_apply_le_norm R
      have h2 : |R j i| ≤ ‖R‖ := Matrix.norm_apply_le_norm R
      have habs : |(1 / 2 : ℝ) * (R i j + R j i)| ≤ (1 / 2 : ℝ) * (|R i j| + |R j i|) := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      linarith)

private lemma symMat_single_eq (i j : Fin n) :
    symMat (Matrix.single i j (1 : ℝ)) =
      (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1) := by
  ext a b; simp only [symMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.single_apply, smul_eq_mul, and_comm (a := i = b)]

private lemma matrixPartialDeriv_symMat_isSymm (G : Mat n → ℝ) (R : Mat n) :
    (matrixPartialDeriv (fun M ↦ G (symMat M)) R).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, matrixPartialDeriv_apply, matrixPartialDeriv_apply]
  have hsingle : symMat (Matrix.single i j (1 : ℝ)) = symMat (Matrix.single j i (1 : ℝ)) := by
    rw [symMat_single_eq, symMat_single_eq, add_comm]
  rw [show (fun s : ℝ ↦ G (symMat (R + s • Matrix.single j i 1))) =
      fun s : ℝ ↦ G (symMat (R + s • Matrix.single i j 1)) from funext fun s ↦ by
    have hlin : ∀ M : Mat n, symMat (R + s • M) = symMat R + s • symMat M :=
      fun M ↦ (symMatCLM.map_add R (s • M)).trans (by rw [symMatCLM.map_smul]; rfl)
    rw [hlin, hlin, hsingle]]

private lemma matrixPartialDeriv_eq_fderiv {G : Mat n → ℝ} {R : Mat n}
    (hG : DifferentiableAt ℝ G R) (i j : Fin n) :
    matrixPartialDeriv G R i j = fderiv ℝ G R (Matrix.single i j 1) := by
  rw [matrixPartialDeriv_apply]
  have hline : HasDerivAt (fun s : ℝ ↦ R + s • Matrix.single i j (1 : ℝ))
      (Matrix.single i j 1) (0 : ℝ) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i j (1 : ℝ))).const_add R
    rwa [one_smul] at h
  have hG' : HasFDerivAt G (fderiv ℝ G R) (R + (0 : ℝ) • Matrix.single i j (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hG.hasFDerivAt
  exact (hG'.comp_hasDerivAt (0 : ℝ) hline).deriv

private lemma matrixPartialDeriv_symMat_eq_of_isSymm {G : Mat n → ℝ} {R : Mat n}
    (hG : DifferentiableAt ℝ G R) (hR : R.IsSymm) (hsymm : (matrixPartialDeriv G R).IsSymm) :
    matrixPartialDeriv (fun M ↦ G (symMat M)) R = matrixPartialDeriv G R := by
  have hGs : DifferentiableAt ℝ (G ∘ symMatCLM) R :=
    (symMat_eq_self hR ▸ hG).comp R symMatCLM.differentiableAt
  have hcomp_fd : fderiv ℝ (G ∘ symMatCLM) R = (fderiv ℝ G R).comp symMatCLM := by
    have hfd : HasFDerivAt (G ∘ symMatCLM) ((fderiv ℝ G (symMatCLM R)).comp symMatCLM) R :=
      (symMat_eq_self hR ▸ hG.hasFDerivAt).comp R symMatCLM.hasFDerivAt
    have hR' : symMatCLM R = R := symMat_eq_self hR; rw [hR'] at hfd; exact hfd.fderiv
  ext i j; change matrixPartialDeriv (G ∘ symMatCLM) R i j = _
  rw [matrixPartialDeriv_eq_fderiv hGs i j, hcomp_fd, ContinuousLinearMap.comp_apply]
  change fderiv ℝ G R (symMat (Matrix.single i j 1)) = _
  rw [symMat_single_eq, map_smul, map_add, smul_eq_mul, ← matrixPartialDeriv_eq_fderiv hG i j,
    ← matrixPartialDeriv_eq_fderiv hG j i, hsymm.apply i j]; ring

private lemma isUniformlyParabolicMatrix_of_close (hn : 0 < n) {lam₀ Lam₀ : ℝ} {A B : Mat n}
    (hB : IsUniformlyParabolicMatrix lam₀ Lam₀ B) (hA_symm : A.IsSymm)
    (hclose : ∀ i j, |A i j - B i j| ≤ min (lam₀ / 2) Lam₀ / ((n : ℝ) * (n : ℝ))) :
    IsUniformlyParabolicMatrix (lam₀ / 2) (2 * Lam₀) A := by
  obtain ⟨hlam, hLam, _, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hB
  refine isUniformlyParabolicMatrix_iff.mpr ⟨half_pos hlam, by linarith, hA_symm, fun ξ ↦ ?_⟩
  have hnn_pos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := by positivity
  have hdiff : |(∑ i, ∑ j, A i j * ξ i * ξ j) - (∑ i, ∑ j, B i j * ξ i * ξ j)| ≤
      min (lam₀ / 2) Lam₀ * ‖ξ‖ ^ 2 := by
    rw [show (∑ i, ∑ j, A i j * ξ i * ξ j) - (∑ i, ∑ j, B i j * ξ i * ξ j) =
        ∑ i, ∑ j, (A i j - B i j) * ξ i * ξ j by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    calc |∑ i, ∑ j, (A i j - B i j) * ξ i * ξ j|
        ≤ ∑ i, ∑ j, |(A i j - B i j) * ξ i * ξ j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
          (min (lam₀ / 2) Lam₀ / ((n : ℝ) * (n : ℝ))) * ‖ξ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          have hξi : |ξ i| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
          have hξj : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
          have hη0 : 0 ≤ min (lam₀ / 2) Lam₀ / ((n : ℝ) * (n : ℝ)) :=
            div_nonneg (le_min (half_pos hlam).le (hlam.le.trans hLam)) hnn_pos.le
          rw [abs_mul, abs_mul, sq]
          exact (mul_le_mul (mul_le_mul (hclose i j) hξi (abs_nonneg _) hη0) hξj (abs_nonneg _)
            (mul_nonneg hη0 (norm_nonneg _))).trans_eq (by ring)
      _ = min (lam₀ / 2) Lam₀ * ‖ξ‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hnn_pos.ne']
  have hmin1 := mul_le_mul_of_nonneg_right (min_le_left (lam₀ / 2) Lam₀) (sq_nonneg ‖ξ‖)
  have hmin2 := mul_le_mul_of_nonneg_right (min_le_right (lam₀ / 2) Lam₀) (sq_nonneg ‖ξ‖)
  rcases abs_le.mp hdiff with ⟨hd1, hd2⟩
  exact ⟨by linarith [(hquad ξ).1], by linarith [(hquad ξ).2]⟩

private lemma continuousOn_finset_sum_local {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (t : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_matrixPartialDeriv_of_contDiffOn {Ω : Set (Jet5 n)}
    {F : Euc n → ℝ → ℝ → Euc n → Mat n → ℝ} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ (fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω) :
    ContinuousOn
      (fun q : Jet5 n ↦ matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2) Ω := by
  let F_flat : Jet5 n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  let dir : Jet5 n := (0, 0, 0, 0, Matrix.single i j 1)
  have heval_cont : ContinuousOn (fun q ↦ fderiv ℝ F_flat q dir) Ω := fun q hq ↦
    (((hF q hq).contDiffAt (hΩ.mem_nhds hq)).fderiv_right (m := 0) (by simp)).clm_apply
      contDiffAt_const |>.continuousAt.continuousWithinAt
  refine heval_cont.congr fun q hq ↦ ?_; rw [matrixPartialDeriv_apply]
  have hF_diff : DifferentiableAt ℝ F_flat q :=
    ((hF q hq).contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
  have hmat : HasDerivAt (fun s : ℝ ↦ q.2.2.2.2 + s • Matrix.single i j (1 : ℝ))
      (Matrix.single i j 1) (0 : ℝ) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i j (1 : ℝ))).const_add q.2.2.2.2
    rwa [one_smul] at h
  have hline : HasDerivAt
      (fun s : ℝ ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2 + s • Matrix.single i j (1 : ℝ)))
      dir (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) q.1).prodMk ((hasDerivAt_const (0 : ℝ) q.2.1).prodMk
      ((hasDerivAt_const (0 : ℝ) q.2.2.1).prodMk
        ((hasDerivAt_const (0 : ℝ) q.2.2.2.1).prodMk hmat)))
  have hF' : HasFDerivAt F_flat (fderiv ℝ F_flat q)
      (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2 + (0 : ℝ) • Matrix.single i j (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hF_diff.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℝ) hline).deriv

private lemma differentiableAt_hessian_slice {Ω : Set (Jet5 n)}
    {F : Euc n → ℝ → ℝ → Euc n → Mat n → ℝ} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ (fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω)
    {x p : Euc n} {t z : ℝ} {R : Mat n} (hmem : (x, t, z, p, R) ∈ Ω) :
    DifferentiableAt ℝ (F x t z p) R := by
  change DifferentiableAt ℝ ((fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∘
    fun M : Mat n ↦ (x, t, z, p, M)) R
  exact (((hF _ hmem).contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)).comp R
    ((differentiableAt_const x).prodMk ((differentiableAt_const t).prodMk
      ((differentiableAt_const z).prodMk ((differentiableAt_const p).prodMk differentiableAt_id))))

private lemma hessianMatrix_isSymm_of_uncurry {u : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) (x, t)) : (hessianMatrix (fun y ↦ u y t) x).IsSymm :=
  hessianMatrix_isSymm ((hu.comp x (contDiffAt_id.prodMk contDiffAt_const)).of_le
    (natCast_le_infty 2))

/-- Concavity-free parameterized reduction of initial-interior parabolic regularity to uniform
positive-time interior regularity. Given `n > 0`, open `U` with compact `K ⊆ U`, an open jet
domain `Ω_jet`, a compact jet set `K_jet ⊆ Ω_jet`, a smooth operator `F` on `Ω_jet` belonging to
an abstract structural class `P` closed under Hessian symmetrization and smooth additive spacetime
forcing, parabolicity constants `0 < lam₀ ≤ Lam₀`, and a bound `M₂ ≥ 0`: if uniform positive-time
interior `C^{2,β}` (`MemParabolicHolderC2Beta`) and all-order `iteratedFDeriv` estimates hold on
`K' × [t₀ + ε, T]` for every smooth uniformly parabolic operator in class `P` (uniformly in
`(t₀, T, u)`), then for every smooth initial datum `u₀` on `U` and every `T_star > 0`, all smooth
solutions `u` on `U × [0, T]` (`0 < T ≤ T_star`) with `u(·, 0) = u₀`, 2-jets in `K_jet`,
`(lam₀, Lam₀)`-uniformly parabolic `∂_R F`, and
`|u| + ‖∇ u‖ + |∂_t u| + ∑_{i, j} |D²_{i, j} u| ≤ M₂` satisfy uniform `C^{2,β}` and all-order
`iteratedFDeriv` bounds on `K × [0, T]`. -/
theorem parabolic_initial_of_positiveTime {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ) →
      (EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
        Matrix (Fin n) (Fin n) ℝ → ℝ) → Prop}
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} {lam₀ Lam₀ M₂ : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hΩ : IsOpen Ω_jet)
    (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hP : P Ω_jet F)
    (hP_shift : ∀ (Ω' : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ))
      (F' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
        Matrix (Fin n) (Fin n) ℝ → ℝ)
      (V' : Set (EuclideanSpace ℝ (Fin n))) (t_lo : ℝ)
      (r : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      P Ω' F' → IsOpen V' → ContDiffOn ℝ ∞ (uncurry r) (V' ×ˢ Ioi t_lo) →
      P {q | (q.1, q.2.1, q.2.2.1, q.2.2.2.1,
        (1 / 2 : ℝ) • (q.2.2.2.2 + q.2.2.2.2.transpose)) ∈ Ω' ∧ q.1 ∈ V' ∧ t_lo < q.2.1}
        (fun x t z p R ↦ F' x t z p ((1 / 2 : ℝ) • (R + R.transpose)) + r x t))
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂)
    (hpos_time : ∀ (U' K' : Set (EuclideanSpace ℝ (Fin n)))
      (Ω' K'jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ))
      (F' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
        Matrix (Fin n) (Fin n) ℝ → ℝ) (lam' Lam' M₂' ε : ℝ),
      IsOpen U' → IsCompact K' → K' ⊆ U' → IsOpen Ω' →
      IsCompact K'jet → K'jet ⊆ Ω' → ContDiffOn ℝ ∞
        (fun q : _ × _ × _ × _ × _ ↦ F' q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω' →
      P Ω' F' →
      0 < lam' → lam' ≤ Lam' → 0 ≤ M₂' → 0 < ε →
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ t₀ T u, t₀ + ε ≤ T →
        (∀ z ∈ U' ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T,
          (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K'jet) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, deriv (u x) t =
          F' x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam' Lam'
          (matrixPartialDeriv (F' x t (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂') →
        MemParabolicHolderC2Beta β C₂ (K' ×ˢ Icc (t₀ + ε) T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ t₀ T u, t₀ + ε ≤ T →
        (∀ z ∈ U' ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T,
          (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K'jet) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, deriv (u x) t =
          F' x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam' Lam'
          (matrixPartialDeriv (F' x t (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂') →
        ∀ z ∈ K' ×ˢ Icc (t₀ + ε) T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) :
    ∀ u₀, (∀ x ∈ U, ContDiffAt ℝ ∞ u₀ x) → ∀ T_star > 0,
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T,
          (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
        (∀ x ∈ U, ∀ t ∈ Ioc 0 T, deriv (u x) t =
          F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc 0 T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T,
          (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
        (∀ x ∈ U, ∀ t ∈ Ioc 0 T, deriv (u x) t =
          F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        ∀ z ∈ K ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  intro u₀ _ T_star _
  let Sol : ℝ → (Euc n → ℝ → ℝ) → Prop := fun T u ↦
    T ∈ Ioc 0 T_star ∧ (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
    (∀ x ∈ U, u x 0 = u₀ x) ∧ (∀ x ∈ U, ∀ t ∈ Icc 0 T, jetMap u (x, t) ∈ K_jet) ∧
    (∀ x ∈ U, ∀ t ∈ Ioc 0 T, deriv (u x) t =
      F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
    (∀ x ∈ U, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
        (hessianMatrix (fun y ↦ u y t) x))) ∧
    (∀ x ∈ U, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
      |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂)
  by_cases hex : ∃ T u, Sol T u
  swap
  · exact ⟨⟨1 / 2, 0, by norm_num, by norm_num, le_rfl, fun T hT u h1 h2 h3 h4 h5 h6 ↦
      (hex ⟨T, u, hT, h1, h2, h3, h4, h5, h6⟩).elim⟩,
      fun _ ↦ ⟨0, le_rfl, fun T hT u h1 h2 h3 h4 h5 h6 _ _ ↦
      (hex ⟨T, u, hT, h1, h2, h3, h4, h5, h6⟩).elim⟩⟩
  obtain ⟨T_ex, u_ex, hT_ex_mem, hu_ex_cd, hu_ex_init, hu_ex_jet, hu_ex_pde, hu_ex_par,
    hu_ex_bnd⟩ := hex
  have hT_ex : 0 < T_ex := hT_ex_mem.1
  obtain ⟨V'', hV''_open, hKV'', hV''_cl_sub, _⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨V', hV'_open, hKV', hV'_cl_sub, hV'_cl_comp⟩ :=
    exists_open_between_and_isCompact_closure hK hV''_open hKV''
  obtain ⟨V, hV_open, hKV, hV_cl_sub, hV_cl_comp⟩ :=
    exists_open_between_and_isCompact_closure hK hV'_open hKV'
  have hV''_U : V'' ⊆ U := subset_closure.trans hV''_cl_sub
  have hV'_U : V' ⊆ U := (subset_closure.trans hV'_cl_sub).trans hV''_U
  have hV_V' : V ⊆ V' := subset_closure.trans hV_cl_sub
  have hV_U : V ⊆ U := hV_V'.trans hV'_U
  let symJet : Jet5 n → Jet5 n := fun q ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.1, symMatCLM q.2.2.2.2)
  have hsymJet_cd : ContDiff ℝ ∞ symJet :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd |>.prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd) |>.prodMk
        (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)) |>.prodMk
          (symMatCLM.contDiff.comp
            (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))))
  let Ω_sym : Set (Jet5 n) := symJet ⁻¹' Ω_jet
  let F_sym : Euc n → ℝ → ℝ → Euc n → Mat n → ℝ := fun x t z p R ↦ F x t z p (symMat R)
  let F_sym_flat : Jet5 n → ℝ := fun q ↦ F_sym q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hΩ_sym_open : IsOpen Ω_sym := hΩ.preimage hsymJet_cd.continuous
  have hF_sym_cd : ContDiffOn ℝ ∞ F_sym_flat Ω_sym :=
    hF_sm.comp hsymJet_cd.contDiffOn (mapsTo_preimage symJet Ω_jet)
  have hmem_sym_iff : ∀ {q : Jet5 n}, q.2.2.2.2.IsSymm → (q ∈ Ω_sym ↔ q ∈ Ω_jet) := fun {q} hR ↦ by
    change (q.1, q.2.1, q.2.2.1, q.2.2.2.1, symMat q.2.2.2.2) ∈ Ω_jet ↔ q ∈ Ω_jet
    rw [symMat_eq_self hR]
  let u_ext : Euc n → ℝ → ℝ := seeleyExtend T_ex hT_ex u_ex
  have hu_ext_cd : ∀ z ∈ V'' ×ˢ Iic T_ex, ContDiffAt ℝ ∞ (uncurry u_ext) z :=
    contDiffAt_seeleyExtend hV''_open hT_ex (fun z hz ↦ hu_ex_cd z ⟨hV''_U hz.1, hz.2⟩)
  have hu_ext_pos : ∀ x t, 0 ≤ t → u_ext x t = u_ex x t := fun x t ht ↦ by
    simp [u_ext, seeleyExtend, not_lt.mpr ht]
  have hu_ext_jet_nn : ∀ x t, 0 ≤ t → jetMap u_ext (x, t) = jetMap u_ex (x, t) := fun x t ht ↦ by
    have hs : (fun y ↦ u_ext y t) = (fun y ↦ u_ex y t) := funext fun y ↦ hu_ext_pos y t ht
    simp only [jetMap, hs, hu_ext_pos x t ht]
  have hu_ext_deriv_zero : ∀ x ∈ V'', deriv (u_ext x) 0 = deriv (u_ex x) 0 := fun x hx ↦ by
    have h1 := hu_ext_cd (x, 0) ⟨hx, hT_ex.le⟩
    have h2 := hu_ex_cd (x, 0) ⟨hV''_U hx, left_mem_Icc.mpr hT_ex.le⟩
    change deriv (fun s ↦ uncurry u_ext (x, s)) 0 = deriv (fun s ↦ uncurry u_ex (x, s)) 0
    rw [deriv_slice_eq_fderiv_zero_one (h1.differentiableAt (by simp)),
      deriv_slice_eq_fderiv_zero_one (h2.differentiableAt (by simp))]
    simpa only [iteratedFDeriv_one_apply] using congrArg
      (fun L ↦ L (fun _ ↦ ((0 : Euc n), (1 : ℝ))))
      (iteratedFDeriv_eq_of_eq_on_pos (h1.of_le (natCast_le_infty 1))
        (h2.of_le (natCast_le_infty 1))
        (Filter.Eventually.of_forall fun z hz ↦ hu_ext_pos z.1 z.2 hz.le) (m := 1))
  have hjet_ext_cont : ContinuousOn (jetMap u_ext) (V'' ×ˢ Iio T_ex) := fun z hz ↦
    (contDiffAt_jetTuple (hu_ext_cd z ⟨hz.1, hz.2.le⟩)).continuousAt.continuousWithinAt
  obtain ⟨_, J₁, _, hJ₁_open, hV'_W1, h0J₁, htube1⟩ :=
    generalized_tube_lemma hV'_cl_comp isCompact_singleton
      (hjet_ext_cont.isOpen_inter_preimage (hV''_open.prod isOpen_Iio) hΩ_sym_open) (by
        rintro ⟨x, _⟩ ⟨hx, rfl⟩; have hxU : x ∈ U := hV''_U (hV'_cl_sub hx)
        refine ⟨⟨hV'_cl_sub hx, hT_ex⟩, ?_⟩; rw [Set.mem_preimage, hu_ext_jet_nn x 0 le_rfl]
        exact (hmem_sym_iff (hessianMatrix_isSymm_of_uncurry
          (hu_ex_cd (x, 0) ⟨hxU, left_mem_Icc.mpr hT_ex.le⟩))).mpr
          (hK_sub (hu_ex_jet x hxU 0 (left_mem_Icc.mpr hT_ex.le))))
  obtain ⟨δ₁_raw, hδ₁_raw, hballJ₁⟩ := Metric.isOpen_iff.mp hJ₁_open 0 (h0J₁ rfl)
  let δ₁ : ℝ := min (δ₁_raw / 2) (T_ex / 2)
  have hδ₁_eq : δ₁ = min (δ₁_raw / 2) (T_ex / 2) := rfl
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₁_raw) (half_pos hT_ex)
  have hjet_ext_Ω : ∀ x ∈ closure V', ∀ t ∈ Ioo (-δ₁) T_ex, jetMap u_ext (x, t) ∈ Ω_sym := by
    intro x hx t ht; by_cases hneg : t ≤ 0
    · refine (htube1 ⟨hV'_W1 hx, hballJ₁ ?_⟩).2
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hneg]
      linarith [ht.1, min_le_left (δ₁_raw / 2) (T_ex / 2), hδ₁_eq]
    · have ht_pos : 0 < t := not_le.mp hneg; have hxU : x ∈ U := hV''_U (hV'_cl_sub hx)
      rw [hu_ext_jet_nn x t ht_pos.le]
      exact (hmem_sym_iff (hessianMatrix_isSymm_of_uncurry
        (hu_ex_cd (x, t) ⟨hxU, ht_pos.le, ht.2.le⟩))).mpr
        (hK_sub (hu_ex_jet x hxU t ⟨ht_pos.le, ht.2.le⟩))
  let A_ext : Euc n × ℝ → Mat n := fun z ↦
    matrixPartialDeriv (F_sym z.1 z.2 (u_ext z.1 z.2) (gradient (fun y ↦ u_ext y z.2) z.1))
      (hessianMatrix (fun y ↦ u_ext y z.2) z.1)
  have hjc_V' : ContinuousOn (jetMap u_ext) (V' ×ˢ Ioo (-δ₁) T_ex) :=
    hjet_ext_cont.mono fun z hz ↦ ⟨hV'_cl_sub (subset_closure hz.1), hz.2.2⟩
  have hA_ext_cont : ContinuousOn A_ext (V' ×ˢ Ioo (-δ₁) T_ex) :=
    (continuousOn_matrixPartialDeriv_of_contDiffOn hΩ_sym_open hF_sym_cd).comp hjc_V'
      fun z hz ↦ hjet_ext_Ω z.1 (subset_closure hz.1) z.2 hz.2
  let N_ext : Euc n × ℝ → ℝ := fun z ↦
    |u_ext z.1 z.2| + ‖gradient (fun y ↦ u_ext y z.2) z.1‖ + |deriv (u_ext z.1) z.2| +
      ∑ i, ∑ j, |hessianMatrix (fun y ↦ u_ext y z.2) z.1 i j|
  have hN_ext_cont : ContinuousOn N_ext (V' ×ˢ Ioo (-δ₁) T_ex) := by
    have htd_cont : ContinuousOn (fun z : Euc n × ℝ ↦ deriv (u_ext z.1) z.2)
        (V' ×ˢ Ioo (-δ₁) T_ex) := fun z hz ↦
      (contDiffAt_deriv_slice (hu_ext_cd z ⟨hV'_cl_sub (subset_closure hz.1),
        hz.2.2.le⟩)).continuousAt.continuousWithinAt
    have hh_c : ContinuousOn (fun z ↦ ∑ i, ∑ j, |hessianMatrix (fun y ↦ u_ext y z.2) z.1 i j|)
        (V' ×ˢ Ioo (-δ₁) T_ex) := continuousOn_finset_sum_local Finset.univ fun i _ ↦
      continuousOn_finset_sum_local Finset.univ fun j _ ↦ continuous_abs.comp_continuousOn
        (((continuous_apply j).comp (continuous_apply (A := fun _ : Fin n ↦ Fin n → ℝ) i)
          ).comp_continuousOn hjc_V'.snd.snd.snd.snd)
    exact (((continuous_abs.comp_continuousOn hjc_V'.snd.snd.fst).add
      (continuous_norm.comp_continuousOn hjc_V'.snd.snd.snd.fst)).add
      (continuous_abs.comp_continuousOn htd_cont)).add hh_c
  let S_good : Set (Euc n × ℝ) := {z ∈ V' ×ˢ Ioo (-δ₁) T_ex |
    IsUniformlyParabolicMatrix (lam₀ / 2) (2 * Lam₀) (A_ext z) ∧ N_ext z < M₂ + 1}
  have hS_good_nhds : ∀ x ∈ closure V, S_good ∈ 𝓝 (x, (0 : ℝ)) := fun x hx ↦ by
    have hxV' : x ∈ V' := hV_cl_sub hx
    have hxV'' : x ∈ V'' := hV'_cl_sub (subset_closure hxV'); have hxU : x ∈ U := hV''_U hxV''
    have hmem0 : (x, (0 : ℝ)) ∈ V' ×ˢ Ioo (-δ₁) T_ex := ⟨hxV', neg_lt_zero.mpr hδ₁_pos, hT_ex⟩
    have hopen_dom : IsOpen (V' ×ˢ Ioo (-δ₁) T_ex) := hV'_open.prod isOpen_Ioo
    have hslice : (fun y ↦ u_ext y 0) = (fun y ↦ u_ex y 0) := funext fun y ↦ hu_ext_pos y 0 le_rfl
    have hA0_par : IsUniformlyParabolicMatrix lam₀ Lam₀ (A_ext (x, 0)) := by
      have hpar0 := hu_ex_par x hxU 0 (left_mem_Icc.mpr hT_ex.le)
      rw [show A_ext (x, 0) = matrixPartialDeriv (F x 0 (u_ex x 0) (gradient (fun y ↦ u_ex y 0) x))
            (hessianMatrix (fun y ↦ u_ex y 0) x) by
        simp only [A_ext, F_sym, hslice, hu_ext_pos x 0 le_rfl]
        exact matrixPartialDeriv_symMat_eq_of_isSymm
          (differentiableAt_hessian_slice hΩ hF_sm
            (hK_sub (hu_ex_jet x hxU 0 (left_mem_Icc.mpr hT_ex.le))))
          (hessianMatrix_isSymm_of_uncurry (hu_ex_cd (x, 0) ⟨hxU, left_mem_Icc.mpr hT_ex.le⟩))
          (isUniformlyParabolicMatrix_iff.mp hpar0).2.2.1]; exact hpar0
    have hN0_lt : N_ext (x, 0) < M₂ + 1 := by
      rw [show N_ext (x, 0) = |u_ex x 0| + ‖gradient (fun y ↦ u_ex y 0) x‖ + |deriv (u_ex x) 0| +
          ∑ i, ∑ j, |hessianMatrix (fun y ↦ u_ex y 0) x i j| by
        simp only [N_ext, hslice, hu_ext_pos x 0 le_rfl, hu_ext_deriv_zero x hxV'']]
      linarith [hu_ex_bnd x hxU 0 (left_mem_Icc.mpr hT_ex.le)]
    let η : ℝ := min (lam₀ / 2) Lam₀ / ((n : ℝ) * (n : ℝ))
    have hη_pos : 0 < η :=
      div_pos (lt_min (half_pos hlam) (lt_of_lt_of_le hlam hLam)) (by positivity)
    filter_upwards [hopen_dom.mem_nhds hmem0,
      ((hA_ext_cont (x, 0) hmem0).continuousAt (hopen_dom.mem_nhds hmem0)).eventually
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)),
      ((hN_ext_cont (x, 0) hmem0).continuousAt (hopen_dom.mem_nhds hmem0)).eventually
        (isOpen_Iio.mem_nhds hN0_lt)] with z hzdom hzA hzN
    refine ⟨hzdom, isUniformlyParabolicMatrix_of_close hn hA0_par
      (matrixPartialDeriv_symMat_isSymm _ _) fun i j ↦ ?_, hzN⟩
    have hle : |A_ext z i j - A_ext (x, 0) i j| ≤ ‖A_ext z - A_ext (x, 0)‖ :=
      Matrix.norm_apply_le_norm (A_ext z - A_ext (x, 0))
    rw [dist_eq_norm] at hzA; exact hle.trans hzA.le
  obtain ⟨_, J₂, _, hJ₂_open, hV_W2, h0J₂, htube2⟩ :=
    generalized_tube_lemma hV_cl_comp isCompact_singleton isOpen_interior (by
      rintro ⟨x, _⟩ ⟨hx, rfl⟩; exact mem_interior_iff_mem_nhds.mpr (hS_good_nhds x hx))
  obtain ⟨δ_raw, hδ_raw, hballJ₂⟩ := Metric.isOpen_iff.mp hJ₂_open 0 (h0J₂ rfl)
  let δ : ℝ := min (δ_raw / 2) (δ₁ / 4); have hδ_eq : δ = min (δ_raw / 2) (δ₁ / 4) := rfl
  have hδ_pos : 0 < δ := lt_min (half_pos hδ_raw) (by positivity)
  have hδ_lt_half_δ₁ : δ < δ₁ / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδ_good : ∀ x ∈ closure V, ∀ t ∈ Icc (-δ) 0,
      IsUniformlyParabolicMatrix (lam₀ / 2) (2 * Lam₀) (A_ext (x, t)) ∧ N_ext (x, t) ≤ M₂ + 1 :=
    fun x hx t ht ↦ by
      have hmem : (x, t) ∈ S_good := interior_subset (htube2 ⟨hV_W2 hx, hballJ₂ (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos ht.2]
        linarith [ht.1, min_le_left (δ_raw / 2) (δ₁ / 4), hδ_eq])⟩)
      exact ⟨hmem.2.1, hmem.2.2.le⟩
  let R_ext : Euc n × ℝ → ℝ := fun z ↦ deriv (u_ext z.1) z.2 - F_sym_flat (jetMap u_ext z)
  have hR_ext_cd : ∀ z ∈ V' ×ˢ Ioo (-δ₁) T_ex, ContDiffAt ℝ ∞ R_ext z := fun z hz ↦ by
    have hu_cd := hu_ext_cd z ⟨hV'_cl_sub (subset_closure hz.1), hz.2.2.le⟩
    have hF_cd := ((hF_sym_cd _ (hjet_ext_Ω z.1 (subset_closure hz.1) z.2 hz.2)).contDiffAt
      (hΩ_sym_open.mem_nhds (hjet_ext_Ω z.1 (subset_closure hz.1) z.2 hz.2))).comp z
      (contDiffAt_jetTuple hu_cd)
    exact (contDiffAt_deriv_slice hu_cd).sub hF_cd
  have hR_ext_jet0 : ∀ m : ℕ, ∀ y ∈ V', iteratedFDeriv ℝ m R_ext (y, 0) = 0 := fun m y hy ↦ by
    have hcd := (hR_ext_cd (y, 0) ⟨hy, neg_lt_zero.mpr hδ₁_pos, hT_ex⟩).of_le (natCast_le_infty m)
    refine (iteratedFDeriv_eq_of_eq_on_pos hcd contDiffAt_const ?_ (m := m)).trans
      (iteratedFDeriv_const_zero m (y, (0 : ℝ)))
    filter_upwards [(hV'_open.prod isOpen_Ioo).mem_nhds ⟨hy, neg_lt_zero.mpr hδ₁_pos, hT_ex⟩]
      with z hz hzpos
    have hzU : z.1 ∈ U := hV'_U hz.1
    have hder_eq : deriv (u_ext z.1) z.2 = deriv (u_ex z.1) z.2 :=
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds hzpos, fun s hs ↦ hu_ext_pos z.1 s hs.le⟩).deriv_eq
    have hsymm := hessianMatrix_isSymm_of_uncurry (hu_ex_cd z ⟨hzU, hzpos.le, hz.2.2.le⟩)
    change deriv (u_ext z.1) z.2 - F_sym_flat (jetMap u_ext (z.1, z.2)) = 0
    rw [hder_eq, hu_ext_jet_nn z.1 z.2 hzpos.le]
    simp only [F_sym_flat, F_sym, jetMap, symMat_eq_self hsymm]
    rw [hu_ex_pde z.1 hzU z.2 ⟨hzpos, hz.2.2.le⟩, sub_self]
  let r : Euc n → ℝ → ℝ := fun x t ↦ if t < 0 then R_ext (x, t) else 0
  have hr_cd : ContDiffOn ℝ ∞ (uncurry r) (V' ×ˢ Ioi (-(δ₁ / 2))) := fun z hz ↦
    ContDiffAt.contDiffWithinAt <| by
      have hz_gt : -(δ₁ / 2) < z.2 := hz.2
      rcases lt_trichotomy z.2 0 with hneg | heq0 | hpos
      · exact (hR_ext_cd z ⟨hz.1, by linarith, lt_trans hneg hT_ex⟩).congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hneg] with w hw
          simp [uncurry, r, hw])
      · rw [show z = (z.1, 0) from Prod.ext rfl heq0]
        exact contDiffAt_piecewise_zero hV'_open hz.1
          (fun y hy ↦ hR_ext_cd (y, 0) ⟨hy, neg_lt_zero.mpr hδ₁_pos, hT_ex⟩)
          (fun _ _ ↦ contDiffAt_const)
          (fun m y hy ↦ by rw [hR_ext_jet0 m y hy, iteratedFDeriv_const_zero])
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hpos] with w hw
          simp [uncurry, r, not_lt.mpr hw.le])
  let F_tilde : Euc n → ℝ → ℝ → Euc n → Mat n → ℝ := fun x t z p R ↦ F_sym x t z p R + r x t
  let Ω_tilde : Set (Jet5 n) := Ω_sym ∩ {q | q.1 ∈ V' ∧ -(δ₁ / 2) < q.2.1}
  let K_tilde : Set (Jet5 n) :=
    (K_jet ∩ {q | q.1 ∈ closure V ∧ 0 ≤ q.2.1 ∧ q.2.2.2.2.IsSymm}) ∪
      (jetMap u_ext '' (closure V ×ˢ Icc (-δ) 0))
  have hK_tilde_comp : IsCompact K_tilde := by
    refine IsCompact.union ?_ ((hV_cl_comp.prod isCompact_Icc).image_of_continuousOn
      (hjet_ext_cont.mono fun z hz ↦
        ⟨hV'_cl_sub (subset_closure (hV_cl_sub hz.1)), lt_of_le_of_lt hz.2.2 hT_ex⟩))
    have hcm : Continuous (fun q : Jet5 n ↦ q.2.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hct : Continuous (fun M : Mat n ↦ M.transpose) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
    exact hK_jet.inter_right ((isClosed_closure.preimage continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_eq (hct.comp hcm) hcm)))
  obtain ⟨⟨β, C₂, hβ0, hβ1, hC₂, hhold⟩, hiter_all⟩ :=
    hpos_time V K Ω_tilde K_tilde F_tilde (lam₀ / 2) (2 * Lam₀) (M₂ + 1) δ hV_open hK hKV
      (hΩ_sym_open.inter ((hV'_open.preimage continuous_fst).inter
        (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))))
      hK_tilde_comp (by
        rintro q (⟨hqK, hqx, hqt, hqsymm⟩ | ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩)
        · exact ⟨(hmem_sym_iff hqsymm).mpr (hK_sub hqK), hV_cl_sub hqx, by linarith⟩
        · have ht1 : -δ ≤ t := ht.1; have ht2 : t ≤ 0 := ht.2
          exact ⟨hjet_ext_Ω x (subset_closure (hV_cl_sub hx)) t
            ⟨by linarith, lt_of_le_of_lt ht2 hT_ex⟩, hV_cl_sub hx,
            by dsimp only [jetMap]; linarith⟩)
      ((hF_sym_cd.mono Set.inter_subset_left).add
        (hr_cd.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
          fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩))
      (hP_shift Ω_jet F V' (-(δ₁ / 2)) r hP hV'_open hr_cd)
      (half_pos hlam) (by linarith) (by linarith) hδ_pos
  choose C_seq hC_seq0 hC_seq using hiter_all
  have hmain : ∀ {T : ℝ} {u : Euc n → ℝ → ℝ}, Sol T u →
      MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc 0 T) u ∧
      ∀ m : ℕ, ∀ z ∈ K ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_seq m := by
    rintro T u ⟨hT, hu_cd, hu_init, hu_jet, hu_pde, hu_par, hu_bnd⟩
    have hT_pos : 0 < T := hT.1
    let g : Euc n → ℝ → ℝ := fun x t ↦ if t < 0 then u_ext x t else u x t
    have hjet_eq_at_zero : ∀ m : ℕ, ∀ y ∈ V,
        iteratedFDeriv ℝ m (uncurry u_ext) (y, 0) = iteratedFDeriv ℝ m (uncurry u) (y, 0) := by
      have h1 := iteratedFDeriv_eq_of_parabolic_pde_at_zero hV_open (lt_min hT_ex hT_pos) hΩ hF_sm
        (fun z hz ↦ hu_ex_cd z ⟨hV_U hz.1, hz.2.1, hz.2.2.trans (min_le_left _ _)⟩)
        (fun z hz ↦ hu_cd z ⟨hV_U hz.1, hz.2.1, hz.2.2.trans (min_le_right _ _)⟩)
        (fun y hy ↦ (hu_ex_init y (hV_U hy)).trans (hu_init y (hV_U hy)).symm)
        (fun y hy t ht ↦ hK_sub (hu_ex_jet y (hV_U hy) t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩))
        (fun y hy t ht ↦ hK_sub (hu_jet y (hV_U hy) t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩))
        (fun y hy t ht ↦ hu_ex_pde y (hV_U hy) t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
        (fun y hy t ht ↦ hu_pde y (hV_U hy) t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)
      exact fun m y hy ↦ (iteratedFDeriv_eq_of_eq_on_pos
        ((hu_ext_cd (y, 0) ⟨hV'_cl_sub (subset_closure (hV_V' hy)), hT_ex.le⟩).of_le
          (natCast_le_infty m))
        ((hu_ex_cd (y, 0) ⟨hV_U hy, left_mem_Icc.mpr hT_ex.le⟩).of_le (natCast_le_infty m))
        (Filter.Eventually.of_forall fun z hz ↦ hu_ext_pos z.1 z.2 hz.le)).trans (h1 m y hy)
    have hg_cd : ∀ z ∈ V ×ˢ Ioc (-δ) T, ContDiffAt ℝ ∞ (uncurry g) z := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩; rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · exact (hu_ext_cd (x, t) ⟨hV'_cl_sub (subset_closure (hV_V' hx)),
          le_of_lt (lt_trans hneg hT_ex)⟩).congr_of_eventuallyEq (by
            filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hneg] with w hw
            simp [uncurry, g, hw])
      · exact contDiffAt_piecewise_zero hV_open hx
          (fun y hy ↦ hu_ext_cd (y, 0) ⟨hV'_cl_sub (subset_closure (hV_V' hy)), hT_ex.le⟩)
          (fun y hy ↦ hu_cd (y, 0) ⟨hV_U hy, left_mem_Icc.mpr hT_pos.le⟩) hjet_eq_at_zero
      · exact (hu_cd (x, t) ⟨hV_U hx, hpos.le, ht.2⟩).congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hpos] with w hw
          simp [uncurry, g, not_lt.mpr hw.le])
    have hifd_nn : ∀ x ∈ V, ∀ t ∈ Icc 0 T, ∀ m : ℕ,
        iteratedFDeriv ℝ m (uncurry g) (x, t) = iteratedFDeriv ℝ m (uncurry u) (x, t) :=
      fun x hx t ht m ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · exact iteratedFDeriv_eq_of_eq_on_pos
            ((hg_cd (x, 0) ⟨hx, neg_lt_zero.mpr hδ_pos, hT_pos.le⟩).of_le (natCast_le_infty m))
            ((hu_cd (x, 0) ⟨hV_U hx, left_mem_Icc.mpr hT_pos.le⟩).of_le (natCast_le_infty m))
            (Filter.Eventually.of_forall fun w hw ↦ by simp [uncurry, g, not_lt.mpr hw.le])
        · exact ((Filter.eventuallyEq_iff_exists_mem.mpr ⟨{w : Euc n × ℝ | 0 < w.2},
            (isOpen_lt continuous_const continuous_snd).mem_nhds hpos, fun w hw ↦ by
              have hwp : 0 < w.2 := hw; simp [uncurry, g, not_lt.mpr hwp.le]⟩).iteratedFDeriv
            ℝ m).eq_of_nhds
    have hdn : ∀ x ∈ V, ∀ t ∈ Icc 0 T,
        g x t = u x t ∧ gradient (fun y ↦ g y t) x = gradient (fun y ↦ u y t) x ∧
        deriv (g x) t = deriv (u x) t ∧
        hessianMatrix (fun y ↦ g y t) x = hessianMatrix (fun y ↦ u y t) x := fun x hx t ht ↦ by
      have hs : (fun y ↦ g y t) = (fun y ↦ u y t) := funext fun y ↦ by simp [g, not_lt.mpr ht.1]
      have htd : deriv (g x) t = deriv (u x) t := by
        have h1 := hg_cd (x, t) ⟨hx, by linarith [ht.1], ht.2⟩
        have h2 := hu_cd (x, t) ⟨hV_U hx, ht⟩
        change deriv (fun s ↦ uncurry g (x, s)) t = deriv (fun s ↦ uncurry u (x, s)) t
        rw [deriv_slice_eq_fderiv_zero_one (h1.differentiableAt (by simp)),
          deriv_slice_eq_fderiv_zero_one (h2.differentiableAt (by simp))]
        simpa only [iteratedFDeriv_one_apply] using congrArg
          (fun L ↦ L (fun _ ↦ ((0 : Euc n), (1 : ℝ)))) (hifd_nn x hx t ht 1)
      exact ⟨by simp [g, not_lt.mpr ht.1], by rw [hs], htd, by rw [hs]⟩
    have hdneg : ∀ x ∈ V, ∀ t < 0,
        g x t = u_ext x t ∧ gradient (fun y ↦ g y t) x = gradient (fun y ↦ u_ext y t) x ∧
        deriv (g x) t = deriv (u_ext x) t ∧
        hessianMatrix (fun y ↦ g y t) x = hessianMatrix (fun y ↦ u_ext y t) x := fun x _ t hlt ↦ by
      have hs : (fun y ↦ g y t) = (fun y ↦ u_ext y t) := funext fun y ↦ by simp [g, hlt]
      have hev_t : g x =ᶠ[𝓝 t] u_ext x := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs; have hsn : s < 0 := hs; simp [g, hsn]
      exact ⟨by simp [g, hlt], by rw [hs], hev_t.deriv_eq, by rw [hs]⟩
    have hpde0 : ∀ x ∈ V, deriv (u x) 0 =
        F x 0 (u x 0) (gradient (fun y ↦ u y 0) x) (hessianMatrix (fun y ↦ u y 0) x) :=
      fun x hx ↦ by
        have hxU : x ∈ U := hV_U hx; have hu_0 := hu_cd (x, 0) ⟨hxU, left_mem_Icc.mpr hT_pos.le⟩
        have hsc : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (x, t)) 0 := contDiffAt_const.prodMk contDiffAt_id
        have htd_cd : ContDiffAt ℝ (0 : ℕ) (fun t ↦ deriv (u x) t) 0 :=
          ((contDiffAt_deriv_slice hu_0).comp 0 hsc).of_le (natCast_le_infty 0)
        have hF_cd : ContDiffAt ℝ (0 : ℕ) (fun t ↦
            F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) 0 := by
          change ContDiffAt ℝ (0 : ℕ) ((fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∘
            jetMap u ∘ fun t : ℝ ↦ (x, t)) 0
          exact (((hF_sm _ (hK_sub (hu_jet x hxU 0 (left_mem_Icc.mpr hT_pos.le)))).contDiffAt
            (hΩ.mem_nhds (hK_sub (hu_jet x hxU 0 (left_mem_Icc.mpr hT_pos.le))))).comp 0
            ((contDiffAt_jetTuple hu_0).comp 0 hsc)).of_le (natCast_le_infty 0)
        simpa only [iteratedDeriv_zero] using iteratedDeriv_eq_of_eq_on_pos htd_cd hF_cd (by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hT_pos, hT_pos⟩] with t ht htpos
          exact hu_pde x hxU t ⟨htpos, ht.2.le⟩)
    have hg_jet : ∀ x ∈ V, ∀ t ∈ Ioc (-δ) T, jetMap g (x, t) ∈ K_tilde := fun x hx t ht ↦ by
      by_cases hneg : t < 0
      · obtain ⟨h1, h2, _, h4⟩ := hdneg x hx t hneg
        rw [show jetMap g (x, t) = jetMap u_ext (x, t) by simp only [jetMap, h1, h2, h4]]
        exact Or.inr ⟨(x, t), ⟨subset_closure hx, ht.1.le, hneg.le⟩, rfl⟩
      · have ht0 : 0 ≤ t := not_lt.mp hneg; obtain ⟨h1, h2, _, h4⟩ := hdn x hx t ⟨ht0, ht.2⟩
        rw [show jetMap g (x, t) = jetMap u (x, t) by simp only [jetMap, h1, h2, h4]]
        exact Or.inl ⟨hu_jet x (hV_U hx) t ⟨ht0, ht.2⟩, subset_closure hx, ht0,
          hessianMatrix_isSymm_of_uncurry (hu_cd (x, t) ⟨hV_U hx, ht0, ht.2⟩)⟩
    have hg_pde : ∀ x ∈ V, ∀ t ∈ Ioc (-δ) T, deriv (g x) t =
        F_tilde x t (g x t) (gradient (fun y ↦ g y t) x) (hessianMatrix (fun y ↦ g y t) x) :=
      fun x hx t ht ↦ by
        by_cases hneg : t < 0
        · obtain ⟨h1, h2, h3, h4⟩ := hdneg x hx t hneg; rw [h1, h2, h3, h4]
          simp only [F_tilde, r, hneg, ↓reduceIte, R_ext, F_sym_flat, jetMap]; ring
        · have ht0 : 0 ≤ t := not_lt.mp hneg
          obtain ⟨h1, h2, h3, h4⟩ := hdn x hx t ⟨ht0, ht.2⟩; rw [h1, h2, h3, h4]
          have hsymm := hessianMatrix_isSymm_of_uncurry (hu_cd (x, t) ⟨hV_U hx, ht0, ht.2⟩)
          simp only [F_tilde, F_sym, r, hneg, ↓reduceIte, add_zero, symMat_eq_self hsymm]
          rcases eq_or_lt_of_le ht0 with rfl | hpos
          · exact hpde0 x hx
          · exact hu_pde x (hV_U hx) t ⟨hpos, ht.2⟩
    have hg_par : ∀ x ∈ V, ∀ t ∈ Ioc (-δ) T, IsUniformlyParabolicMatrix (lam₀ / 2) (2 * Lam₀)
        (matrixPartialDeriv (F_tilde x t (g x t) (gradient (fun y ↦ g y t) x))
          (hessianMatrix (fun y ↦ g y t) x)) := fun x hx t ht ↦ by
      simp only [F_tilde, matrixPartialDeriv_add_const]
      by_cases hneg : t < 0
      · obtain ⟨h1, h2, _, h4⟩ := hdneg x hx t hneg
        rw [h1, h2, h4]; exact (hδ_good x (subset_closure hx) t ⟨ht.1.le, hneg.le⟩).1
      · have ht0 : 0 ≤ t := not_lt.mp hneg; obtain ⟨h1, h2, _, h4⟩ := hdn x hx t ⟨ht0, ht.2⟩
        rw [h1, h2, h4]; have hxU : x ∈ U := hV_U hx; have hpar := hu_par x hxU t ⟨ht0, ht.2⟩
        rw [matrixPartialDeriv_symMat_eq_of_isSymm
          (differentiableAt_hessian_slice hΩ hF_sm (hK_sub (hu_jet x hxU t ⟨ht0, ht.2⟩)))
          (hessianMatrix_isSymm_of_uncurry (hu_cd (x, t) ⟨hxU, ht0, ht.2⟩))
          (isUniformlyParabolicMatrix_iff.mp hpar).2.2.1]
        obtain ⟨hl, hL, hsymm_A, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hpar
        exact isUniformlyParabolicMatrix_iff.mpr ⟨half_pos hl, by linarith, hsymm_A, fun ξ ↦
          ⟨by nlinarith [(hquad ξ).1, sq_nonneg ‖ξ‖], by nlinarith [(hquad ξ).2, sq_nonneg ‖ξ‖]⟩⟩
    have hg_bnd : ∀ x ∈ V, ∀ t ∈ Ioc (-δ) T, |g x t| + ‖gradient (fun y ↦ g y t) x‖ +
        |deriv (g x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ g y t) x i j|) ≤ M₂ + 1 :=
      fun x hx t ht ↦ by
        by_cases hneg : t < 0
        · obtain ⟨h1, h2, h3, h4⟩ := hdneg x hx t hneg
          rw [h1, h2, h3, h4]; exact (hδ_good x (subset_closure hx) t ⟨ht.1.le, hneg.le⟩).2
        · have ht0 : 0 ≤ t := not_lt.mp hneg; obtain ⟨h1, h2, h3, h4⟩ := hdn x hx t ⟨ht0, ht.2⟩
          rw [h1, h2, h3, h4]; linarith [hu_bnd x (hV_U hx) t ⟨ht0, ht.2⟩]
    have hmem_g : MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc 0 T) g := by
      simpa only [neg_add_cancel] using
        hhold (-δ) T g (by linarith) hg_cd hg_jet hg_pde hg_par hg_bnd
    obtain ⟨hb0, hb1, hC0, hp0, hp1, hp2, hp3, _⟩ := memParabolicHolderC2Beta_iff.mp hmem_g
    refine ⟨memParabolicHolderC2Beta_iff.mpr ⟨hb0, hb1, hC0, fun z hz ↦ ?_,
      fun z₁ hz₁ z₂ hz₂ ↦ ?_, fun z₁ hz₁ z₂ hz₂ i j ↦ ?_, fun x t₁ t₂ h₁ h₂ ↦ ?_,
      fun z hz ↦ ?_⟩,
      fun m z hz ↦ ?_⟩
    · obtain ⟨e1, e2, e3, e4⟩ := hdn z.1 (hKV hz.1) z.2 hz.2
      have h0 := hp0 z hz; rwa [e1, e2, e3, e4] at h0
    · obtain ⟨_, _, e3₁, _⟩ := hdn z₁.1 (hKV hz₁.1) z₁.2 hz₁.2
      obtain ⟨_, _, e3₂, _⟩ := hdn z₂.1 (hKV hz₂.1) z₂.2 hz₂.2
      have h1' := hp1 z₁ hz₁ z₂ hz₂; rwa [e3₁, e3₂] at h1'
    · obtain ⟨_, _, _, e4₁⟩ := hdn z₁.1 (hKV hz₁.1) z₁.2 hz₁.2
      obtain ⟨_, _, _, e4₂⟩ := hdn z₂.1 (hKV hz₂.1) z₂.2 hz₂.2
      have h2' := hp2 z₁ hz₁ z₂ hz₂ i j; rwa [e4₁, e4₂] at h2'
    · obtain ⟨_, e2₁, _, _⟩ := hdn x (hKV h₁.1) t₁ h₁.2
      obtain ⟨_, e2₂, _, _⟩ := hdn x (hKV h₂.1) t₂ h₂.2
      have h3' := hp3 x t₁ t₂ h₁ h₂; rwa [e2₁, e2₂] at h3'
    · have hsm := hu_cd z ⟨hV_U (hKV hz.1), hz.2⟩
      exact ⟨hsm.of_le (natCast_le_infty 1),
        (hsm.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty 2)⟩
    · have hz' : z ∈ K ×ˢ Icc (-δ + δ) T := by simpa only [neg_add_cancel] using hz
      have hbm := hC_seq m (-δ) T g (by linarith) hg_cd hg_jet hg_pde hg_par hg_bnd z hz'
      rwa [hifd_nn z.1 (hKV hz.1) z.2 hz.2 m] at hbm
  exact ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun T hT u h1 h2 h3 h4 h5 h6 ↦
    (hmain ⟨hT, h1, h2, h3, h4, h5, h6⟩).1⟩,
    fun m ↦ ⟨C_seq m, hC_seq0 m, fun T hT u h1 h2 h3 h4 h5 h6 z hz ↦
      (hmain ⟨hT, h1, h2, h3, h4, h5, h6⟩).2 m z hz⟩⟩

/-- Reduction of initial-interior parabolic regularity to uniform positive-time interior
regularity for smooth Hessian-concave operators on symmetric-fiber convex jet domains. -/
theorem evansKrylov_initial_of_positiveTime {n : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} {lam₀ Lam₀ M₂ : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, t, z, p, R₁) ∈ Ω_jet → (x, t, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hF_conc : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet) →
      ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * F x t z p R₁ + θ * F x t z p R₂ ≤ F x t z p ((1 - θ) • R₁ + θ • R₂))
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂)
    (hpos_time : ∀ (U' K' : Set (EuclideanSpace ℝ (Fin n)))
      (Ω' K'jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ))
      (F' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
        Matrix (Fin n) (Fin n) ℝ → ℝ) (lam' Lam' M₂' ε : ℝ),
      IsOpen U' → IsCompact K' → K' ⊆ U' → IsOpen Ω' →
      (∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
        (x, t, z, p, R₁) ∈ Ω' → (x, t, z, p, R₂) ∈ Ω' →
        ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω') →
      IsCompact K'jet → K'jet ⊆ Ω' → ContDiffOn ℝ ∞
        (fun q : _ × _ × _ × _ × _ ↦ F' q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω' →
      (∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
        (∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω') →
        ∀ θ ∈ Icc (0 : ℝ) 1,
          (1 - θ) * F' x t z p R₁ + θ * F' x t z p R₂ ≤ F' x t z p ((1 - θ) • R₁ + θ • R₂)) →
      0 < lam' → lam' ≤ Lam' → 0 ≤ M₂' → 0 < ε →
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ t₀ T u, t₀ + ε ≤ T →
        (∀ z ∈ U' ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T,
          (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K'jet) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, deriv (u x) t =
          F' x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam' Lam'
          (matrixPartialDeriv (F' x t (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂') →
        MemParabolicHolderC2Beta β C₂ (K' ×ˢ Icc (t₀ + ε) T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ t₀ T u, t₀ + ε ≤ T →
        (∀ z ∈ U' ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T,
          (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K'jet) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, deriv (u x) t =
          F' x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam' Lam'
          (matrixPartialDeriv (F' x t (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) →
        (∀ x ∈ U', ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂') →
        ∀ z ∈ K' ×ˢ Icc (t₀ + ε) T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) :
    ∀ u₀, (∀ x ∈ U, ContDiffAt ℝ ∞ u₀ x) → ∀ T_star > 0,
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T,
          (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
        (∀ x ∈ U, ∀ t ∈ Ioc 0 T, deriv (u x) t =
          F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc 0 T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
        (∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, u x 0 = u₀ x) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T,
          (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
        (∀ x ∈ U, ∀ t ∈ Ioc 0 T, deriv (u x) t =
          F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) →
        (∀ x ∈ U, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        ∀ z ∈ K ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m :=
  parabolic_initial_of_positiveTime
    (P := fun Ω' F' ↦
      (∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
        (x, t, z, p, R₁) ∈ Ω' → (x, t, z, p, R₂) ∈ Ω' →
        ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω') ∧
      (∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
        (∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω') →
        ∀ θ ∈ Icc (0 : ℝ) 1,
          (1 - θ) * F' x t z p R₁ + θ * F' x t z p R₂ ≤ F' x t z p ((1 - θ) • R₁ + θ • R₂)))
    hn hU hK hKU hΩ hK_jet hK_sub hF_sm ⟨hΩ_conv, hF_conc⟩
    (fun Ω' F' V' t_lo r ⟨hΩ'_c, hF'_c⟩ _ _ ↦
      ⟨fun x t z p R₁ R₂ hR₁ hR₂ h1 h2 θ hθ ↦ by
        have hcomb := (hR₁.smul (1 - θ)).add (hR₂.smul θ)
        refine ⟨?_, h1.2⟩
        change (x, t, z, p, symMat ((1 - θ) • R₁ + θ • R₂)) ∈ Ω'
        rw [symMat_eq_self hcomb]
        have h1' : (x, t, z, p, R₁) ∈ Ω' := by
          have h1s : (x, t, z, p, symMat R₁) ∈ Ω' := h1.1
          rwa [symMat_eq_self hR₁] at h1s
        have h2' : (x, t, z, p, R₂) ∈ Ω' := by
          have h2s : (x, t, z, p, symMat R₂) ∈ Ω' := h2.1
          rwa [symMat_eq_self hR₂] at h2s
        exact hΩ'_c x t z p R₁ R₂ hR₁ hR₂ h1' h2' θ hθ,
      fun x t z p R₁ R₂ hR₁ hR₂ hseg θ hθ ↦ by
        have hcomb := (hR₁.smul (1 - θ)).add (hR₂.smul θ)
        have hconc := hF'_c x t z p R₁ R₂ hR₁ hR₂ (fun s hs ↦ by
          have hs' : (x, t, z, p, symMat ((1 - s) • R₁ + s • R₂)) ∈ Ω' := (hseg s hs).1
          have hcs := (hR₁.smul (1 - s)).add (hR₂.smul s)
          rwa [symMat_eq_self hcs] at hs') θ hθ
        change (1 - θ) * (F' x t z p (symMat R₁) + r x t) +
            θ * (F' x t z p (symMat R₂) + r x t) ≤
          F' x t z p (symMat ((1 - θ) • R₁ + θ • R₂)) + r x t
        rw [symMat_eq_self hR₁, symMat_eq_self hR₂, symMat_eq_self hcomb]; linarith⟩)
    hlam hLam hM₂
    (fun U' K' Ω' K'jet F' lam' Lam' M₂' ε hU' hK' hKU' hΩ' hK'jet hK'sub hF'_sm ⟨hΩ'_c, hF'_c⟩
        hlam' hLam' hM₂' hε ↦
      hpos_time U' K' Ω' K'jet F' lam' Lam' M₂' ε hU' hK' hKU' hΩ' hΩ'_c hK'jet hK'sub hF'_sm
        hF'_c hlam' hLam' hM₂' hε)

end MainReduction

end TauCeti.PDE

end
