module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import Mathlib.Order.LiminfLimsup
public import PaperLib.Analysis.Normed.HomogeneousPoly.Lindenstrauss
public import PaperLib.Analysis.Normed.BestApproximation

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.UniformSpace.Equicontinuity
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Helly
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Simons's Inequality and James's Norm-Attainment Theorem

This module proves Simons's convergence inequality with a distinct boundary `B ⊆ Z`
(Simons, 1972), the forward direction of James's norm-attainment theorem for arbitrary real and
complex seminormed spaces, and James's full norm-attainment characterization (`iff`) of
reflexivity for separable real and complex Banach spaces (James, 1957; Simons, 1972).
(The non-separable converse of James (1964, 1972) is not formalized in this module.)
-/

public section

open Bornology Filter Function Metric RCLike Set Topology
open PaperLib.ContinuousLinearMap (IsNormAttaining isNormAttaining_def)
open scoped ComplexConjugate ZeroAtInfty

namespace NormedSpace

universe u v

/-! ### Simons's Inequality -/

section Simons

private def IsTailConv (n : ℕ) (w : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, (∀ k, 0 ≤ w k) ∧ (∀ k, k < n → w k = 0) ∧ (∀ k, N ≤ k → w k = 0) ∧
    ∑ k ∈ Finset.range N, w k = 1

private noncomputable def evalTail {Z : Type u} (f : ℕ → Z → ℝ) (w : ℕ → ℝ) (z : Z) : ℝ :=
  ∑' k, w k * f k z

private theorem evalTail_eq_sum {Z : Type u} (f : ℕ → Z → ℝ) {w : ℕ → ℝ} {N : ℕ}
    (hwN : ∀ k, N ≤ k → w k = 0) (z : Z) :
    evalTail f w z = ∑ k ∈ Finset.range N, w k * f k z := by
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  simp [hwN k hk]

private theorem isTailConv_mono {m n : ℕ} (hmn : m ≤ n) {w : ℕ → ℝ} (hw : IsTailConv n w) :
    IsTailConv m w := by
  obtain ⟨N, hw0, hwn, hwN, hsum⟩ := hw
  exact ⟨N, hw0, fun k hk ↦ hwn k (hk.trans_le hmn), hwN, hsum⟩

private theorem isTailConv_single (n : ℕ) : IsTailConv n (fun k ↦ if k = n then 1 else 0) := by
  refine ⟨n + 1, fun k ↦ by dsimp only; split_ifs <;> norm_num,
    fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne,
    fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by omega, ?_⟩
  simp [Finset.sum_ite_eq', Finset.mem_range]

private theorem evalTail_single {Z : Type u} (f : ℕ → Z → ℝ) (n : ℕ) (z : Z) :
    evalTail f (fun k ↦ if k = n then 1 else 0) z = f n z := by
  rw [evalTail_eq_sum f (N := n + 1) (fun k hk ↦ by simp; omega)]
  simp [Finset.sum_ite_eq', Finset.mem_range]

private theorem isTailConv_convex {n : ℕ} {u v : ℕ → ℝ} (hu : IsTailConv n u)
    (hv : IsTailConv n v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsTailConv n (fun k ↦ a * u k + b * v k) := by
  obtain ⟨Nu, hu0, hun, huN, husum⟩ := hu
  obtain ⟨Nv, hv0, hvn, hvN, hvsum⟩ := hv
  refine ⟨max Nu Nv, fun k ↦ add_nonneg (mul_nonneg ha (hu0 k)) (mul_nonneg hb (hv0 k)),
    fun k hk ↦ by simp [hun k hk, hvn k hk],
    fun k hk ↦ by simp [huN k ((le_max_left _ _).trans hk), hvN k ((le_max_right _ _).trans hk)],
    ?_⟩
  have husum' : ∑ k ∈ Finset.range (max Nu Nv), u k = 1 := by
    rw [← husum]
    exact (Finset.sum_subset (Finset.range_mono (le_max_left Nu Nv)) fun k _ hk ↦
      huN k (Nat.not_lt.mp (Finset.mem_range.not.mp hk))).symm
  have hvsum' : ∑ k ∈ Finset.range (max Nu Nv), v k = 1 := by
    rw [← hvsum]
    exact (Finset.sum_subset (Finset.range_mono (le_max_right Nu Nv)) fun k _ hk ↦
      hvN k (Nat.not_lt.mp (Finset.mem_range.not.mp hk))).symm
  calc
    ∑ k ∈ Finset.range (max Nu Nv), (a * u k + b * v k)
        = a * (∑ k ∈ Finset.range (max Nu Nv), u k) +
          b * (∑ k ∈ Finset.range (max Nu Nv), v k) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1 := by rw [husum', hvsum', mul_one, mul_one, hab]

private theorem evalTail_convex {Z : Type u} (f : ℕ → Z → ℝ) {n : ℕ} {u v : ℕ → ℝ}
    (hu : IsTailConv n u) (hv : IsTailConv n v) (a b : ℝ) (z : Z) :
    evalTail f (fun k ↦ a * u k + b * v k) z = a * evalTail f u z + b * evalTail f v z := by
  obtain ⟨Nu, -, -, huN, -⟩ := hu
  obtain ⟨Nv, -, -, hvN, -⟩ := hv
  let N := max Nu Nv
  have huN' : ∀ k, N ≤ k → u k = 0 := fun k hk ↦ huN k ((le_max_left _ _).trans hk)
  have hvN' : ∀ k, N ≤ k → v k = 0 := fun k hk ↦ hvN k ((le_max_right _ _).trans hk)
  rw [evalTail_eq_sum f (N := N) (fun k hk ↦ by simp [huN' k hk, hvN' k hk]),
    evalTail_eq_sum f huN', evalTail_eq_sum f hvN']
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem evalTail_mem_convexHull {Z : Type u} (f : ℕ → Z → ℝ) {n : ℕ} {w : ℕ → ℝ}
    (hw : IsTailConv n w) : evalTail f w ∈ convexHull ℝ (range f) := by
  obtain ⟨N, hw0, -, hwN, hsum⟩ := hw
  refine mem_convexHull_of_exists_fintype (ι := Fin N) (fun i ↦ w i) (fun i ↦ f i)
    (fun i ↦ hw0 i) ?_ (fun i ↦ mem_range_self (i : ℕ)) ?_
  · simpa [Fin.sum_univ_eq_sum_range] using hsum
  · ext z
    rw [evalTail_eq_sum f hwN z]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ w k * f k z) N)

private theorem abs_evalTail_le {Z : Type u} {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n z, |f n z| ≤ M)
    {n : ℕ} {w : ℕ → ℝ} (hw : IsTailConv n w) (z : Z) :
    |evalTail f w z| ≤ M := by
  obtain ⟨N, hw0, -, hwN, hsum⟩ := hw
  rw [evalTail_eq_sum f hwN z]
  calc
    |∑ k ∈ Finset.range N, w k * f k z|
        ≤ ∑ k ∈ Finset.range N, |w k * f k z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range N, w k * |f k z| :=
      Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hw0 k)]
    _ ≤ ∑ k ∈ Finset.range N, w k * M :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hM k z) (hw0 k)
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

private theorem w_le_one_of_isTailConv {n : ℕ} {w : ℕ → ℝ} (hw : IsTailConv n w) (k : ℕ) :
    w k ≤ 1 := by
  obtain ⟨N, hw0, -, hwN, hsum⟩ := hw
  by_cases hk : k < N
  · rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ hw0 i) (Finset.mem_range.mpr hk)
  · rw [hwN k (Nat.not_lt.mp hk)]
    exact zero_le_one

private theorem tsum_w_eq_one_of_isTailConv {n : ℕ} {w : ℕ → ℝ} (hw : IsTailConv n w) :
    ∑' k, w k = 1 := by
  obtain ⟨N, -, -, hwN, hsum⟩ := hw
  rw [tsum_eq_sum fun k hk ↦ hwN k (Finset.mem_range.not.mp hk |> Nat.not_lt.mp), hsum]

private theorem hasSum_half_pow_succ :
    HasSum (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ (j + 1)) 1 := by
  have h : (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ (j + 1)) = fun j : ℕ ↦ (1 : ℝ) / 2 / 2 ^ j := by
    ext j; rw [pow_succ', one_div, div_eq_mul_inv, inv_pow]
  rw [h]
  exact hasSum_geometric_two' 1

private theorem summable_half_pow_succ :
    Summable (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ (j + 1)) :=
  ⟨1, hasSum_half_pow_succ⟩

/-- Uniformly bounded sequences of functions have bounded range for every element of their convex
hull. -/
theorem bddAbove_range_of_mem_convexHull {Z : Type u} {f : ℕ → Z → ℝ} {M : ℝ}
    (hM : ∀ n z, |f n z| ≤ M) {g : Z → ℝ} (hg : g ∈ convexHull ℝ (range f)) :
    BddAbove (range g) := by
  rw [mem_convexHull_iff_exists_fintype] at hg
  obtain ⟨ι, _, w, v, hw0, hw1, hv, rfl⟩ := hg
  refine ⟨M, ?_⟩
  rintro _ ⟨z, rfl⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ i : ι, w i * v i z ≤ ∑ i : ι, w i * |v i z| :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (hw0 i)
    _ ≤ ∑ i : ι, w i * M := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 i)
      obtain ⟨n, hvi⟩ := hv i
      rw [← hvi]
      exact hM n z
    _ = M := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The set of suprema over `Z` of elements of `convexHull ℝ (range f)` is bounded below whenever
`f` is uniformly bounded. -/
theorem bddBelow_image_sSup_convexHull {Z : Type u} [Nonempty Z] {f : ℕ → Z → ℝ} {M : ℝ}
    (hM : ∀ n z, |f n z| ≤ M) :
    BddBelow ((fun g : Z → ℝ ↦ sSup (range g)) '' convexHull ℝ (range f)) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  refine le_trans ?_ (le_csSup (bddAbove_range_of_mem_convexHull hM hg) (mem_range_self z₀))
  rw [mem_convexHull_iff_exists_fintype] at hg
  obtain ⟨ι, _, w, v, hw0, hw1, hv, rfl⟩ := hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    -M = ∑ i : ι, w i * (-M) := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i : ι, w i * v i z₀ := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 i)
      obtain ⟨n, hvi⟩ := hv i
      rw [← hvi]
      exact neg_le_of_abs_le (hM n z₀)

/-- Pointwise `limsup` values of a uniformly bounded sequence are bounded above. -/
theorem bddAbove_range_limsup {Z : Type u} {f : ℕ → Z → ℝ} {M : ℝ}
    (hM : ∀ n z, |f n z| ≤ M) :
    BddAbove (range fun z : Z ↦ limsup (fun n ↦ f n z) atTop) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨z, rfl⟩
  refine limsup_le_of_le ?_ (Eventually.of_forall fun n ↦ (abs_le.mp (hM n z)).2)
  exact isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ (abs_le.mp (hM n z)).1)

/-- **Simons's Inequality with Boundary (quantitative `ε`-form with strictly positive weights).**
Given a nonempty type `Z`, a boundary `B : Set Z`, and a uniformly bounded sequence
`f : ℕ → Z → ℝ` such that every strictly positive convex series `∑' n, c n * f n z` (`0 < c n`,
`HasSum c 1`) attains its maximum over `Z` at a point of `B`, for every `ε > 0` there exists
`z₀ ∈ B` whose `limsup` is within `ε` of the infimum of `sSup (range g)` over
`g ∈ convexHull ℝ (range f)`. -/
theorem exists_mem_sub_le_limsup_of_forall_pos_hasSum_exists_isMax {Z : Type u} [Nonempty Z]
    {B : Set Z} {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n z, |f n z| ≤ M)
    (hmax : ∀ c : ℕ → ℝ, (∀ n, 0 < c n) → HasSum c 1 →
      ∃ z₀ ∈ B, ∀ z : Z, (∑' n, c n * f n z) ≤ ∑' n, c n * f n z₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ ∈ B,
      sInf ((fun g : Z → ℝ ↦ sSup (range g)) '' convexHull ℝ (range f)) - ε ≤
        limsup (fun n ↦ f n z₀) atTop := by
  classical
  obtain ⟨z_inh⟩ := ‹Nonempty Z›
  have hM0 : 0 ≤ M := (abs_nonneg (f 0 z_inh)).trans (hM 0 z_inh)
  let δ : ℕ → ℝ := fun n ↦ (ε / 2) * ((2 : ℝ)⁻¹) ^ (n + 1)
  have hδpos (n : ℕ) : 0 < δ n := by positivity
  -- Given finite prefix `S : Z → ℝ` bounded by `B`, define the tail infimum over `IsTailConv n`.
  let tailInf (n : ℕ) (S : Z → ℝ) : ℝ :=
    sInf ((fun w : ℕ → ℝ ↦ sSup (range fun z ↦ S z + ((2 : ℝ)⁻¹) ^ n * evalTail f w z)) ''
      {w | IsTailConv n w})
  have hstep (n : ℕ) (S : Z → ℝ) (hSB : ∃ B : ℝ, ∀ z, |S z| ≤ B) :
      ∃ w : ℕ → ℝ, IsTailConv n w ∧ 0 < w n ∧
        sSup (range fun z ↦ S z + ((2 : ℝ)⁻¹) ^ n * evalTail f w z) ≤
          tailInf n S + ((2 : ℝ)⁻¹) ^ n * δ n := by
    obtain ⟨B, hB⟩ := hSB
    have hne : ({w | IsTailConv n w}).Nonempty := ⟨_, isTailConv_single n⟩
    have hbdd_sup (w : ℕ → ℝ) (hw : IsTailConv n w) :
        BddAbove (range fun z ↦ S z + ((2 : ℝ)⁻¹) ^ n * evalTail f w z) := by
      refine ⟨B + ((2 : ℝ)⁻¹) ^ n * M, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact add_le_add (le_trans (le_abs_self _) (hB z))
        (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (abs_evalTail_le hM hw z))
          (by positivity))
    have hbdd_inf : BddBelow
        ((fun w : ℕ → ℝ ↦ sSup (range fun z ↦ S z + ((2 : ℝ)⁻¹) ^ n * evalTail f w z)) ''
          {w | IsTailConv n w}) := by
      refine ⟨-B - ((2 : ℝ)⁻¹) ^ n * M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      refine le_trans ?_ (le_csSup (hbdd_sup w hw) (mem_range_self z_inh))
      have h1 : -B ≤ S z_inh := neg_le_of_abs_le (hB z_inh)
      have h2 : -M ≤ evalTail f w z_inh := neg_le_of_abs_le (abs_evalTail_le hM hw z_inh)
      have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
      nlinarith
    have hgap : 0 < ((2 : ℝ)⁻¹) ^ n * (δ n / 2) := by positivity
    obtain ⟨_, ⟨w₀, hw₀, rfl⟩, hw₀_lt⟩ := exists_lt_of_csInf_lt (hne.image _)
      (lt_add_of_pos_right (tailInf n S) hgap)
    -- Mix in a tiny strictly positive multiple of the singleton weight at `n`.
    let τ : ℝ := min ((1 : ℝ) / 2) ((δ n / 2) / (2 * M + 1))
    have hτpos : 0 < τ := lt_min (by norm_num) (by positivity)
    have hτle : τ ≤ 1 / 2 := min_le_left _ _
    have hτM : 2 * M * τ ≤ δ n / 2 := by
      have hle : τ ≤ (δ n / 2) / (2 * M + 1) := min_le_right _ _
      have hden : (0 : ℝ) < 2 * M + 1 := by positivity
      have := (le_div_iff₀ hden).mp hle
      nlinarith
    let ws : ℕ → ℝ := fun k ↦ if k = n then 1 else 0
    let w : ℕ → ℝ := fun k ↦ (1 - τ) * w₀ k + τ * ws k
    have hw : IsTailConv n w := isTailConv_convex hw₀ (isTailConv_single n)
      (by linarith) hτpos.le (by ring)
    have hwn : 0 < w n := by
      have hw0n : 0 ≤ (1 - τ) * w₀ n := mul_nonneg (by linarith) (hw₀.choose_spec.1 n)
      simp only [w, ws, ite_true, mul_one]
      linarith
    refine ⟨w, hw, hwn, ?_⟩
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    have heval : evalTail f w z = (1 - τ) * evalTail f w₀ z + τ * f n z := by
      rw [evalTail_convex f hw₀ (isTailConv_single n), evalTail_single]
    have hdiff : evalTail f w z - evalTail f w₀ z ≤ 2 * M * τ := by
      rw [heval]
      have h1 : f n z - evalTail f w₀ z ≤ 2 * M := by
        have := (abs_le.mp (hM n z)).2
        have := (abs_le.mp (abs_evalTail_le hM hw₀ z)).1
        linarith
      nlinarith
    have hle₀ : S z + ((2 : ℝ)⁻¹) ^ n * evalTail f w₀ z ≤
        tailInf n S + ((2 : ℝ)⁻¹) ^ n * (δ n / 2) :=
      (le_csSup (hbdd_sup w₀ hw₀) (mem_range_self z)).trans hw₀_lt.le
    have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
    calc
      S z + ((2 : ℝ)⁻¹) ^ n * evalTail f w z
          = (S z + ((2 : ℝ)⁻¹) ^ n * evalTail f w₀ z) +
            ((2 : ℝ)⁻¹) ^ n * (evalTail f w z - evalTail f w₀ z) := by ring
      _ ≤ (tailInf n S + ((2 : ℝ)⁻¹) ^ n * (δ n / 2)) +
          ((2 : ℝ)⁻¹) ^ n * (2 * M * τ) :=
        add_le_add hle₀ (mul_le_mul_of_nonneg_left hdiff hp)
      _ ≤ tailInf n S + ((2 : ℝ)⁻¹) ^ n * δ n := by
        have := mul_le_mul_of_nonneg_left hτM hp
        linarith
  -- Build `(w n, S n)` recursively.
  choose nextW hnextW using hstep
  let recPair : ℕ → {S : Z → ℝ // ∃ B : ℝ, ∀ z, |S z| ≤ B} :=
    Nat.rec ⟨0, 0, fun _ ↦ by simp⟩ fun n prev ↦
      let w := nextW n prev.1 prev.2
      ⟨fun z ↦ prev.1 z + ((2 : ℝ)⁻¹) ^ (n + 1) * evalTail f w z, by
        obtain ⟨B, hB⟩ := prev.2
        refine ⟨B + ((2 : ℝ)⁻¹) ^ (n + 1) * M, fun z ↦ ?_⟩
        exact (abs_add_le _ _).trans (add_le_add (hB z) (by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (abs_evalTail_le hM (hnextW n prev.1 prev.2).1 z)
            (by positivity)))⟩
  let S : ℕ → Z → ℝ := fun n ↦ (recPair n).1
  let w : ℕ → ℕ → ℝ := fun n ↦ nextW n (recPair n).1 (recPair n).2
  have hw (n : ℕ) : IsTailConv n (w n) := (hnextW n (recPair n).1 (recPair n).2).1
  have hwn_pos (n : ℕ) : 0 < w n n := (hnextW n (recPair n).1 (recPair n).2).2.1
  have hw_sup (n : ℕ) :
      sSup (range fun z ↦ S n z + ((2 : ℝ)⁻¹) ^ n * evalTail f (w n) z) ≤
        tailInf n (S n) + ((2 : ℝ)⁻¹) ^ n * δ n :=
    (hnextW n (recPair n).1 (recPair n).2).2.2
  have hS_zero (z : Z) : S 0 z = 0 := rfl
  have hS_succ (n : ℕ) (z : Z) :
      S (n + 1) z = S n z + ((2 : ℝ)⁻¹) ^ (n + 1) * evalTail f (w n) z := rfl
  -- Define the convex weights `c k` and tail functions `G n`.
  let c : ℕ → ℝ := fun k ↦ ∑' n, ((2 : ℝ)⁻¹) ^ (n + 1) * w n k
  have hsumm_cw (k : ℕ) : Summable (fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1) * w n k) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) ((hw n).choose_spec.1 k))
      (fun n ↦ mul_le_of_le_one_right (by positivity) (w_le_one_of_isTailConv (hw n) k))
      summable_half_pow_succ
  have hc_pos (k : ℕ) : 0 < c k := by
    have hle := (hsumm_cw k).le_tsum k fun n _ ↦
      mul_nonneg (by positivity) ((hw n).choose_spec.1 k)
    have hpos : 0 < ((2 : ℝ)⁻¹) ^ (k + 1) * w k k := mul_pos (by positivity) (hwn_pos k)
    exact hpos.trans_le hle
  have hrow_w (n : ℕ) : Summable (fun k ↦ ((2 : ℝ)⁻¹) ^ (n + 1) * w n k) := by
    obtain ⟨N, -, -, hwN, -⟩ := hw n
    exact summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
      simp [hwN k (Finset.mem_range.not.mp hk |> Nat.not_lt.mp)]
  have hsumm_prod : Summable (fun p : ℕ × ℕ ↦ ((2 : ℝ)⁻¹) ^ (p.1 + 1) * w p.1 p.2) := by
    refine (summable_prod_of_nonneg
      (fun p : ℕ × ℕ ↦ mul_nonneg (by positivity) ((hw p.1).choose_spec.1 p.2))).mpr ⟨hrow_w, ?_⟩
    convert summable_half_pow_succ using 1
    ext n
    dsimp only
    rw [tsum_mul_left, tsum_w_eq_one_of_isTailConv (hw n), mul_one]
  have hc_sum : HasSum c 1 := by
    have hsumm_c : Summable c := by
      refine ((summable_prod_of_nonneg
        (f := fun p : ℕ × ℕ ↦ ((2 : ℝ)⁻¹) ^ (p.2 + 1) * w p.2 p.1)
        (fun p ↦ mul_nonneg (by positivity) ((hw p.2).choose_spec.1 p.1))).mp ?_).2
      exact (Equiv.prodComm ℕ ℕ).summable_iff.mpr hsumm_prod
    have htsum_c : ∑' k, c k = 1 := by
      calc
        ∑' k, c k = ∑' n, ∑' k, ((2 : ℝ)⁻¹) ^ (n + 1) * w n k :=
          hsumm_prod.tsum_comm' hrow_w hsumm_cw
        _ = ∑' n, ((2 : ℝ)⁻¹) ^ (n + 1) := by
          congr 1; ext n
          rw [tsum_mul_left, tsum_w_eq_one_of_isTailConv (hw n), mul_one]
        _ = 1 := hasSum_half_pow_succ.tsum_eq
    exact htsum_c ▸ hsumm_c.hasSum
  -- Define `G n z` and relate `G 0 z` to `∑' k, c k * f k z`.
  let G : ℕ → Z → ℝ := fun n z ↦ ∑' j, ((2 : ℝ)⁻¹) ^ (j + 1) * evalTail f (w (n + j)) z
  have hsumm_G (n : ℕ) (z : Z) :
      Summable (fun j ↦ ((2 : ℝ)⁻¹) ^ (j + 1) * evalTail f (w (n + j)) z) :=
    Summable.of_norm_bounded (summable_half_pow_succ.mul_right M) fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_evalTail_le hM (hw (n + j)) z) (by positivity)
  have hG0_eq (z : Z) : G 0 z = ∑' k, c k * f k z := by
    have hprod_z : Summable (fun p : ℕ × ℕ ↦
        ((2 : ℝ)⁻¹) ^ (p.1 + 1) * w p.1 p.2 * f p.2 z) := by
      refine Summable.of_norm_bounded (hsumm_prod.mul_right M) fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (by positivity) ((hw p.1).choose_spec.1 p.2))]
      exact mul_le_mul_of_nonneg_left (hM p.2 z)
        (mul_nonneg (by positivity) ((hw p.1).choose_spec.1 p.2))
    have hrow (n : ℕ) : Summable (fun k ↦ ((2 : ℝ)⁻¹) ^ (n + 1) * w n k * f k z) := by
      obtain ⟨N, -, -, hwN, -⟩ := hw n
      exact summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
        simp [hwN k (Finset.mem_range.not.mp hk |> Nat.not_lt.mp)]
    have hcol (k : ℕ) : Summable (fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1) * w n k * f k z) :=
      (hsumm_cw k).mul_right (f k z)
    calc
      G 0 z = ∑' n, ((2 : ℝ)⁻¹) ^ (n + 1) * evalTail f (w n) z := by simp [G]
      _ = ∑' n, ∑' k, ((2 : ℝ)⁻¹) ^ (n + 1) * w n k * f k z := by
        congr 1; ext n
        simp only [evalTail, ← tsum_mul_left, mul_assoc]
      _ = ∑' k, ∑' n, ((2 : ℝ)⁻¹) ^ (n + 1) * w n k * f k z :=
        (hprod_z.tsum_comm' hrow hcol).symm
      _ = ∑' k, c k * f k z := by
        congr 1; ext k
        rw [tsum_mul_right]
  -- Pick `z₀ ∈ B` maximizing `G 0` over `Z`.
  obtain ⟨z₀, hz₀B, hz₀⟩ := hmax c hc_pos hc_sum
  have hz₀_max (z : Z) : G 0 z ≤ G 0 z₀ := by rw [hG0_eq z, hG0_eq z₀]; exact hz₀ z
  -- Decomposition `G 0 z = S n z + 2^{-n} * G n z` and recurrence `G n = 2⁻¹ w n + 2⁻¹ G (n+1)`.
  have hG_rec (n : ℕ) (z : Z) :
      G n z = (2 : ℝ)⁻¹ * evalTail f (w n) z + (2 : ℝ)⁻¹ * G (n + 1) z := by
    change (∑' j, ((2 : ℝ)⁻¹) ^ (j + 1) * evalTail f (w (n + j)) z) = _
    rw [(hsumm_G n z).tsum_eq_zero_add]
    simp only [zero_add, pow_one]
    congr 1
    have hshift : (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ (j + 1 + 1) * evalTail f (w (n + (j + 1))) z) =
        fun j : ℕ ↦ (2 : ℝ)⁻¹ * (((2 : ℝ)⁻¹) ^ (j + 1) * evalTail f (w (n + 1 + j)) z) := by
      ext j
      have : n + (j + 1) = n + 1 + j := by omega
      rw [this, pow_succ']
      ring
    rw [hshift, tsum_mul_left]
  have hG0_decomp (n : ℕ) (z : Z) :
      G 0 z = S n z + ((2 : ℝ)⁻¹) ^ n * G n z := by
    induction n with
    | zero => simp [hS_zero]
    | succ n ih =>
      rw [ih, hG_rec n z, hS_succ n z, pow_succ]
      ring
  -- Show `tailInf n (S n) ≤ G 0 z₀` by truncating `G n` into `IsTailConv n`.
  have htail_le (n : ℕ) : tailInf n (S n) ≤ G 0 z₀ := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    -- Choose `K ≥ 1` with `2 * M * 2^{-K} ≤ η`.
    obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 * M * ((2 : ℝ)⁻¹) ^ K ≤ η := by
      have htend : Tendsto (fun K : ℕ ↦ (2 * M) * ((2 : ℝ)⁻¹) ^ K) atTop (𝓝 ((2 * M) * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul _
      rw [mul_zero] at htend
      exact (htend.eventually (ge_mem_nhds hη)).exists
    have huK_exists : ∀ (m r : ℕ), ∃ u : ℕ → ℝ, IsTailConv r u ∧
        ∀ z, evalTail f u z =
          (∑ j ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ (j + 1) * evalTail f (w (r + j)) z) +
            ((2 : ℝ)⁻¹) ^ m * evalTail f (w (r + m)) z := by
      intro m
      induction m with
      | zero =>
        intro r
        exact ⟨w r, hw r, fun z ↦ by simp⟩
      | succ m ihm =>
        intro r
        obtain ⟨u', hu', hu'eq⟩ := ihm (r + 1)
        refine ⟨fun k ↦ (2 : ℝ)⁻¹ * w r k + (2 : ℝ)⁻¹ * u' k,
          isTailConv_convex (hw r) (isTailConv_mono (Nat.le_succ r) hu')
            (by norm_num) (by norm_num) (by norm_num), fun z ↦ ?_⟩
        rw [evalTail_convex f (hw r) (isTailConv_mono (Nat.le_succ r) hu'), hu'eq z,
          Finset.sum_range_succ']
        simp only [add_zero]
        have hsum_eq :
            (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
              ((2 : ℝ)⁻¹) ^ (k + 1) * evalTail f (w (r + 1 + k)) z =
            ∑ k ∈ Finset.range m,
              ((2 : ℝ)⁻¹) ^ (k + 1 + 1) * evalTail f (w (r + (k + 1))) z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have : r + 1 + k = r + (k + 1) := by omega
          rw [this, pow_succ']
          ring
        have hlast : r + 1 + m = r + (m + 1) := by omega
        rw [mul_add, hsum_eq, hlast, pow_succ']
        ring
    obtain ⟨uK, huK, huK_eq⟩ := huK_exists K n
    obtain ⟨B, hB⟩ := (recPair n).2
    have hbdd_inf : BddBelow
        ((fun v : ℕ → ℝ ↦ sSup (range fun z ↦ S n z + ((2 : ℝ)⁻¹) ^ n * evalTail f v z)) ''
          {v | IsTailConv n v}) := by
      refine ⟨-B - ((2 : ℝ)⁻¹) ^ n * M, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have hbdd_v : BddAbove (range fun z ↦ S n z + ((2 : ℝ)⁻¹) ^ n * evalTail f v z) := by
        refine ⟨B + ((2 : ℝ)⁻¹) ^ n * M, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact add_le_add (le_trans (le_abs_self _) (hB z))
          (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (abs_evalTail_le hM hv z))
            (by positivity))
      refine le_trans ?_ (le_csSup hbdd_v (mem_range_self z_inh))
      have h1 : -B ≤ S n z_inh := neg_le_of_abs_le (hB z_inh)
      have h2 : -M ≤ evalTail f v z_inh := neg_le_of_abs_le (abs_evalTail_le hM hv z_inh)
      have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
      nlinarith
    have hle_uK : tailInf n (S n) ≤
        sSup (range fun z ↦ S n z + ((2 : ℝ)⁻¹) ^ n * evalTail f uK z) :=
      csInf_le hbdd_inf ⟨uK, huK, rfl⟩
    refine hle_uK.trans (csSup_le (range_nonempty _) ?_)
    rintro _ ⟨z, rfl⟩
    -- Bound `|evalTail f uK z - G n z| ≤ 2 * M * 2^{-K}`.
    have hrem : evalTail f uK z - G n z ≤ 2 * M * ((2 : ℝ)⁻¹) ^ K := by
      have hG_split : G n z =
          (∑ j ∈ Finset.range K, ((2 : ℝ)⁻¹) ^ (j + 1) * evalTail f (w (n + j)) z) +
            ∑' j, ((2 : ℝ)⁻¹) ^ (j + K + 1) * evalTail f (w (n + (j + K))) z := by
        simpa [G, add_comm K, add_assoc] using
          ((hsumm_G n z).sum_add_tsum_nat_add K).symm
      rw [huK_eq z, hG_split]
      have htail_summ : Summable (fun j ↦
          ((2 : ℝ)⁻¹) ^ (j + K + 1) * evalTail f (w (n + (j + K))) z) := by
        have := (summable_nat_add_iff K).mpr (hsumm_G n z)
        simpa [add_comm K, add_assoc] using this
      have htail_ge : -(M * ((2 : ℝ)⁻¹) ^ K) ≤
          ∑' j, ((2 : ℝ)⁻¹) ^ (j + K + 1) * evalTail f (w (n + (j + K))) z := by
        have hlow : ∀ j : ℕ, -(((2 : ℝ)⁻¹) ^ K * M * ((2 : ℝ)⁻¹) ^ (j + 1)) ≤
            ((2 : ℝ)⁻¹) ^ (j + K + 1) * evalTail f (w (n + (j + K))) z := fun j ↦ by
          have habs := (abs_le.mp (abs_evalTail_le hM (hw (n + (j + K))) z)).1
          have hpow : ((2 : ℝ)⁻¹) ^ (j + K + 1) = ((2 : ℝ)⁻¹) ^ K * ((2 : ℝ)⁻¹) ^ (j + 1) := by
            rw [← pow_add]; ring_nf
          rw [hpow]
          have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ K * ((2 : ℝ)⁻¹) ^ (j + 1) := by positivity
          nlinarith
        have hsum_low : Summable (fun j : ℕ ↦
            -(((2 : ℝ)⁻¹) ^ K * M * ((2 : ℝ)⁻¹) ^ (j + 1))) :=
          (summable_half_pow_succ.mul_left (((2 : ℝ)⁻¹) ^ K * M)).neg
        calc
          -(M * ((2 : ℝ)⁻¹) ^ K)
              = ∑' j : ℕ, -(((2 : ℝ)⁻¹) ^ K * M * ((2 : ℝ)⁻¹) ^ (j + 1)) := by
            rw [tsum_neg, tsum_mul_left, hasSum_half_pow_succ.tsum_eq]
            ring
          _ ≤ _ := hsum_low.tsum_le_tsum hlow htail_summ
      have hterm_le : ((2 : ℝ)⁻¹) ^ K * evalTail f (w (n + K)) z ≤
          M * ((2 : ℝ)⁻¹) ^ K := by
        have := (abs_le.mp (abs_evalTail_le hM (hw (n + K)) z)).2
        have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ K := by positivity
        nlinarith
      linarith
    have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
    have hp1 : ((2 : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    calc
      S n z + ((2 : ℝ)⁻¹) ^ n * evalTail f uK z
          = G 0 z + ((2 : ℝ)⁻¹) ^ n * (evalTail f uK z - G n z) := by
        rw [hG0_decomp n z]; ring
      _ ≤ G 0 z₀ + ((2 : ℝ)⁻¹) ^ n * (2 * M * ((2 : ℝ)⁻¹) ^ K) :=
        add_le_add (hz₀_max z) (mul_le_mul_of_nonneg_left hrem hp)
      _ ≤ G 0 z₀ + ((2 : ℝ)⁻¹) ^ n * η :=
        add_le_add_right (mul_le_mul_of_nonneg_left hK hp) _
      _ ≤ G 0 z₀ + η := by nlinarith
  -- Deduce `G n z₀ ≤ G (n + 1) z₀ + δ n` for every `n`.
  have hG_step (n : ℕ) : G n z₀ ≤ G (n + 1) z₀ + δ n := by
    obtain ⟨B, hB⟩ := (recPair n).2
    have hbdd_wn : BddAbove
        (range fun z ↦ S n z + ((2 : ℝ)⁻¹) ^ n * evalTail f (w n) z) := by
      refine ⟨B + ((2 : ℝ)⁻¹) ^ n * M, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact add_le_add (le_trans (le_abs_self _) (hB z))
        (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (abs_evalTail_le hM (hw n) z))
          (by positivity))
    have h1 : S n z₀ + ((2 : ℝ)⁻¹) ^ n * evalTail f (w n) z₀ ≤
        G 0 z₀ + ((2 : ℝ)⁻¹) ^ n * δ n :=
      (le_csSup hbdd_wn (mem_range_self z₀)).trans
        ((hw_sup n).trans (add_le_add_left (htail_le n) _))
    rw [hG0_decomp n z₀] at h1
    have hp_pos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n := by positivity
    have h2 : evalTail f (w n) z₀ ≤ G n z₀ + δ n := by
      have hsub : ((2 : ℝ)⁻¹) ^ n * evalTail f (w n) z₀ ≤
          ((2 : ℝ)⁻¹) ^ n * (G n z₀ + δ n) := by linarith
      exact (mul_le_mul_iff_right₀ hp_pos).mp hsub
    have hrec := hG_rec n z₀
    linarith
  -- Telescope from `0` to `N`: `G 0 z₀ ≤ G N z₀ + ε / 2`.
  have hG0_le (N : ℕ) : G 0 z₀ ≤ G N z₀ + ε / 2 := by
    have htel : G 0 z₀ ≤ G N z₀ + ∑ n ∈ Finset.range N, δ n := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        linarith [hG_step N]
    have hsum_δ : ∑ n ∈ Finset.range N, δ n ≤ ε / 2 := by
      have hsumm_δ : HasSum δ (ε / 2) := by
        simpa [δ, mul_comm (ε / 2)] using hasSum_half_pow_succ.mul_left (ε / 2)
      exact hsumm_δ.summable.sum_le_tsum (Finset.range N) (fun n _ ↦ (hδpos n).le) |>.trans_eq
        hsumm_δ.tsum_eq
    linarith
  -- Relate `sInf` over `convexHull ℝ (range f)` to `tailInf 0 (S 0) ≤ G 0 z₀`.
  have hconv_le_G0 :
      sInf ((fun g : Z → ℝ ↦ sSup (range g)) '' convexHull ℝ (range f)) ≤ G 0 z₀ := by
    refine le_trans ?_ (htail_le 0)
    have hne : ({v | IsTailConv 0 v}).Nonempty := ⟨_, isTailConv_single 0⟩
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    have h_eq : (fun z ↦ S 0 z + ((2 : ℝ)⁻¹) ^ 0 * evalTail f v z) = evalTail f v := by
      ext z; simp [hS_zero]
    rw [h_eq]
    exact csInf_le (bddBelow_image_sSup_convexHull hM)
      ⟨evalTail f v, evalTail_mem_convexHull f hv, rfl⟩
  -- Conclude `sInf ... - ε ≤ limsup (fun k ↦ f k z₀) atTop` via `le_limsup_iff'`.
  refine ⟨z₀, hz₀B, ?_⟩
  rw [le_limsup_iff'
    (isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun n ↦ (abs_le.mp (hM n z₀)).1))
    ⟨M, eventually_map.mpr (Eventually.of_forall fun n ↦ (abs_le.mp (hM n z₀)).2)⟩]
  intro y hy
  rw [frequently_atTop]
  intro N
  by_contra! h_all
  -- If `f k z₀ < y` for all `k ≥ N`, then `evalTail f (w (N + j)) z₀ ≤ y`, so `G N z₀ ≤ y`.
  have hw_le (j : ℕ) : evalTail f (w (N + j)) z₀ ≤ y := by
    obtain ⟨K, hw0, hw_low, hwK, hsum⟩ := hw (N + j)
    rw [evalTail_eq_sum f hwK z₀]
    calc
      ∑ k ∈ Finset.range K, w (N + j) k * f k z₀
          ≤ ∑ k ∈ Finset.range K, w (N + j) k * y := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : k < N + j
        · simp [hw_low k hk]
        · exact mul_le_mul_of_nonneg_left (h_all k (by omega)).le (hw0 k)
      _ = y := by rw [← Finset.sum_mul, hsum, one_mul]
  have hGN_le : G N z₀ ≤ y := by
    calc
      G N z₀ ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (j + 1) * y :=
        (hsumm_G N z₀).tsum_le_tsum
          (fun j ↦ mul_le_mul_of_nonneg_left (hw_le j) (by positivity))
          (summable_half_pow_succ.mul_right y)
      _ = y := by rw [tsum_mul_right, hasSum_half_pow_succ.tsum_eq, one_mul]
  linarith [hG0_le N]

/-- **Simons's Inequality with Boundary (quantitative `ε`-form with nonnegative weights).** -/
theorem exists_mem_sub_le_limsup_of_forall_hasSum_exists_isMax {Z : Type u} [Nonempty Z]
    {B : Set Z} {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n z, |f n z| ≤ M)
    (hmax : ∀ c : ℕ → ℝ, (∀ n, 0 ≤ c n) → HasSum c 1 →
      ∃ z₀ ∈ B, ∀ z : Z, (∑' n, c n * f n z) ≤ ∑' n, c n * f n z₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ ∈ B,
      sInf ((fun g : Z → ℝ ↦ sSup (range g)) '' convexHull ℝ (range f)) - ε ≤
        limsup (fun n ↦ f n z₀) atTop :=
  exists_mem_sub_le_limsup_of_forall_pos_hasSum_exists_isMax hM
    (fun c hc ↦ hmax c fun n ↦ (hc n).le) hε

/-- **Simons's Inequality with Boundary (supremum-infimum form with strictly positive weights).**
If every strictly positive convex series `∑' n, c n * f n` attains its maximum over `Z` at a point
of the boundary `B : Set Z`, then the infimum of `sSup (range g)` over `g ∈ convexHull ℝ (range f)`
is at most the supremum over `z ∈ B` of `limsup (fun n ↦ f n z) atTop`. -/
theorem csInf_sSup_convexHull_le_sSup_limsup_of_pos {Z : Type u} [Nonempty Z]
    {B : Set Z} {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n z, |f n z| ≤ M)
    (hmax : ∀ c : ℕ → ℝ, (∀ n, 0 < c n) → HasSum c 1 →
      ∃ z₀ ∈ B, ∀ z : Z, (∑' n, c n * f n z) ≤ ∑' n, c n * f n z₀) :
    sInf ((fun g : Z → ℝ ↦ sSup (range g)) '' convexHull ℝ (range f)) ≤
      sSup ((fun z : Z ↦ limsup (fun n ↦ f n z) atTop) '' B) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨z₀, hz₀B, hz₀⟩ :=
    exists_mem_sub_le_limsup_of_forall_pos_hasSum_exists_isMax hM hmax hε
  have hbdd : BddAbove ((fun z : Z ↦ limsup (fun n ↦ f n z) atTop) '' B) :=
    (bddAbove_range_limsup hM).mono (image_subset_range _ _)
  have hle : limsup (fun n ↦ f n z₀) atTop ≤
      sSup ((fun z : Z ↦ limsup (fun n ↦ f n z) atTop) '' B) :=
    le_csSup hbdd (mem_image_of_mem _ hz₀B)
  linarith

/-- **Simons's Inequality with Boundary (supremum-infimum form).** -/
theorem csInf_sSup_convexHull_le_sSup_limsup {Z : Type u} [Nonempty Z]
    {B : Set Z} {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n z, |f n z| ≤ M)
    (hmax : ∀ c : ℕ → ℝ, (∀ n, 0 ≤ c n) → HasSum c 1 →
      ∃ z₀ ∈ B, ∀ z : Z, (∑' n, c n * f n z) ≤ ∑' n, c n * f n z₀) :
    sInf ((fun g : Z → ℝ ↦ sSup (range g)) '' convexHull ℝ (range f)) ≤
      sSup ((fun z : Z ↦ limsup (fun n ↦ f n z) atTop) '' B) :=
  csInf_sSup_convexHull_le_sSup_limsup_of_pos hM fun c hc ↦ hmax c fun n ↦ (hc n).le

/-- **Simons's Inequality (quantitative `ε`-form with strictly positive weights).**
Given a nonempty type `Z` and a uniformly bounded sequence `f : ℕ → Z → ℝ` such that every
strictly positive convex series `∑' n, c n * f n z` (`0 < c n`, `HasSum c 1`) attains its
maximum on `Z`, for every `ε > 0` there exists `z₀ : Z` whose `limsup` is within `ε` of the
infimum of `sSup (range g)` over `g ∈ convexHull ℝ (range f)`. -/
theorem exists_sub_le_limsup_of_forall_pos_hasSum_exists_isMax {Z : Type u} [Nonempty Z]
    {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n z, |f n z| ≤ M)
    (hmax : ∀ c : ℕ → ℝ, (∀ n, 0 < c n) → HasSum c 1 →
      ∃ z₀ : Z, ∀ z : Z, (∑' n, c n * f n z) ≤ ∑' n, c n * f n z₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ : Z,
      sInf ((fun g : Z → ℝ ↦ sSup (range g)) '' convexHull ℝ (range f)) - ε ≤
        limsup (fun n ↦ f n z₀) atTop := by
  obtain ⟨z₀, -, hz₀⟩ := exists_mem_sub_le_limsup_of_forall_pos_hasSum_exists_isMax
    (B := univ) hM (fun c hc hsum ↦ let ⟨z₀, hz₀⟩ := hmax c hc hsum; ⟨z₀, trivial, hz₀⟩) hε
  exact ⟨z₀, hz₀⟩

/-- **Simons's Inequality (quantitative `ε`-form with nonnegative weights).** -/
theorem exists_sub_le_limsup_of_forall_hasSum_exists_isMax {Z : Type u} [Nonempty Z]
    {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n z, |f n z| ≤ M)
    (hmax : ∀ c : ℕ → ℝ, (∀ n, 0 ≤ c n) → HasSum c 1 →
      ∃ z₀ : Z, ∀ z : Z, (∑' n, c n * f n z) ≤ ∑' n, c n * f n z₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ : Z,
      sInf ((fun g : Z → ℝ ↦ sSup (range g)) '' convexHull ℝ (range f)) - ε ≤
        limsup (fun n ↦ f n z₀) atTop :=
  exists_sub_le_limsup_of_forall_pos_hasSum_exists_isMax hM
    (fun c hc ↦ hmax c fun n ↦ (hc n).le) hε

/-- **Simons's Inequality (supremum-infimum form with strictly positive weights).**
If every strictly positive convex series `∑' n, c n * f n` attains its maximum on `Z`, then
the infimum of `sSup (range g)` over `g ∈ convexHull ℝ (range f)` is at most the supremum over
`z : Z` of `limsup (fun n ↦ f n z) atTop`. -/
theorem csInf_sSup_convexHull_le_iSup_limsup_of_pos {Z : Type u} [Nonempty Z]
    {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n z, |f n z| ≤ M)
    (hmax : ∀ c : ℕ → ℝ, (∀ n, 0 < c n) → HasSum c 1 →
      ∃ z₀ : Z, ∀ z : Z, (∑' n, c n * f n z) ≤ ∑' n, c n * f n z₀) :
    sInf ((fun g : Z → ℝ ↦ sSup (range g)) '' convexHull ℝ (range f)) ≤
      ⨆ z : Z, limsup (fun n ↦ f n z) atTop := by
  simpa [image_univ, sSup_range] using csInf_sSup_convexHull_le_sSup_limsup_of_pos
    (B := univ) hM (fun c hc hsum ↦ let ⟨z₀, hz₀⟩ := hmax c hc hsum; ⟨z₀, trivial, hz₀⟩)

/-- **Simons's Inequality (supremum-infimum form).** -/
theorem csInf_sSup_convexHull_le_iSup_limsup {Z : Type u} [Nonempty Z]
    {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n z, |f n z| ≤ M)
    (hmax : ∀ c : ℕ → ℝ, (∀ n, 0 ≤ c n) → HasSum c 1 →
      ∃ z₀ : Z, ∀ z : Z, (∑' n, c n * f n z) ≤ ∑' n, c n * f n z₀) :
    sInf ((fun g : Z → ℝ ↦ sSup (range g)) '' convexHull ℝ (range f)) ≤
      ⨆ z : Z, limsup (fun n ↦ f n z) atTop :=
  csInf_sSup_convexHull_le_iSup_limsup_of_pos hM fun c hc ↦ hmax c fun n ↦ (hc n).le

/-- **Simons's Inequality on a nonempty subset `s : Set Z` with distinct boundary `B ⊆ s`
(strictly positive weights).** -/
theorem csInf_sSup_image_convexHull_le_sSup_limsup_of_subset_of_pos {Z : Type u}
    {s B : Set Z} (hBs : B ⊆ s) (hs : s.Nonempty)
    {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n, ∀ z ∈ s, |f n z| ≤ M)
    (hmax : ∀ c : ℕ → ℝ, (∀ n, 0 < c n) → HasSum c 1 →
      ∃ z₀ ∈ B, ∀ z ∈ s, (∑' n, c n * f n z) ≤ ∑' n, c n * f n z₀) :
    sInf ((fun g : Z → ℝ ↦ sSup (g '' s)) '' convexHull ℝ (range f)) ≤
      sSup ((fun z : Z ↦ limsup (fun n ↦ f n z) atTop) '' B) := by
  have : Nonempty s := hs.to_subtype
  let f' : ℕ → s → ℝ := fun n z ↦ f n z.1
  let B' : Set s := ((↑) : s → Z) ⁻¹' B
  have hM' : ∀ n (z : s), |f' n z| ≤ M := fun n z ↦ hM n z.1 z.2
  have hmax' : ∀ c : ℕ → ℝ, (∀ n, 0 < c n) → HasSum c 1 →
      ∃ z₀ ∈ B', ∀ z : s, (∑' n, c n * f' n z) ≤ ∑' n, c n * f' n z₀ := by
    intro c hc hsum
    obtain ⟨z₀, hz₀B, hz₀⟩ := hmax c hc hsum
    exact ⟨⟨z₀, hBs hz₀B⟩, hz₀B, fun z ↦ hz₀ z.1 z.2⟩
  have hmain := csInf_sSup_convexHull_le_sSup_limsup_of_pos (B := B') hM' hmax'
  have hrhs : ((fun z : s ↦ limsup (fun n ↦ f' n z) atTop) '' B') =
      (fun z : Z ↦ limsup (fun n ↦ f n z) atTop) '' B := by
    change ((fun z : Z ↦ limsup (fun n ↦ f n z) atTop) ∘ ((↑) : s → Z)) '' B' = _
    rw [image_comp, Subtype.image_preimage_coe, inter_eq_right.mpr hBs]
  rw [hrhs] at hmain
  refine le_trans ?_ hmain
  have hne : (convexHull ℝ (range f')).Nonempty :=
    ⟨f' 0, subset_convexHull ℝ (range f') (mem_range_self 0)⟩
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨g', hg', rfl⟩
  dsimp only
  rw [mem_convexHull_iff_exists_fintype] at hg'
  obtain ⟨ι, _, w, v, hw0, hw1, hv, rfl⟩ := hg'
  choose idx hidx using hv
  let g : Z → ℝ := ∑ i : ι, w i • f (idx i)
  have hg : g ∈ convexHull ℝ (range f) :=
    mem_convexHull_of_exists_fintype w (fun i ↦ f (idx i)) hw0 hw1
      (fun i ↦ mem_range_self (idx i)) rfl
  have himg : range (∑ i : ι, w i • v i) = g '' s := by
    ext y
    simp only [mem_range, mem_image, Subtype.exists, g, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine ⟨fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, ?_⟩, fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, ?_⟩⟩
    · rw [← hy]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← hidx i]
    · rw [← hy]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← hidx i]
  rw [himg]
  have hbdd : BddBelow ((fun g : Z → ℝ ↦ sSup (g '' s)) '' convexHull ℝ (range f)) := by
    obtain ⟨z₀, hz₀⟩ := hs
    refine ⟨-M, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    rw [mem_convexHull_iff_exists_fintype] at hh
    obtain ⟨κ, _, w', v', hw'0, hw'1, hv', rfl⟩ := hh
    have hb_sup : BddAbove ((∑ i : κ, w' i • v' i) '' s) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ i : κ, w' i * v' i z ≤ ∑ i : κ, w' i * M := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw'0 i)
          obtain ⟨m, hm⟩ := hv' i
          rw [← hm]
          exact (le_abs_self _).trans (hM m z hz)
        _ = M := by rw [← Finset.sum_mul, hw'1, one_mul]
    refine le_trans ?_ (le_csSup hb_sup (mem_image_of_mem _ hz₀))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      -M = ∑ i : κ, w' i * (-M) := by rw [← Finset.sum_mul, hw'1, one_mul]
      _ ≤ ∑ i : κ, w' i * v' i z₀ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw'0 i)
        obtain ⟨m, hm⟩ := hv' i
        rw [← hm]
        exact neg_le_of_abs_le (hM m z₀ hz₀)
  exact csInf_le hbdd ⟨g, hg, rfl⟩

/-- **Simons's Inequality on a nonempty subset `s : Set Z` with distinct boundary `B ⊆ s`.** -/
theorem csInf_sSup_image_convexHull_le_sSup_limsup_of_subset {Z : Type u}
    {s B : Set Z} (hBs : B ⊆ s) (hs : s.Nonempty)
    {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n, ∀ z ∈ s, |f n z| ≤ M)
    (hmax : ∀ c : ℕ → ℝ, (∀ n, 0 ≤ c n) → HasSum c 1 →
      ∃ z₀ ∈ B, ∀ z ∈ s, (∑' n, c n * f n z) ≤ ∑' n, c n * f n z₀) :
    sInf ((fun g : Z → ℝ ↦ sSup (g '' s)) '' convexHull ℝ (range f)) ≤
      sSup ((fun z : Z ↦ limsup (fun n ↦ f n z) atTop) '' B) :=
  csInf_sSup_image_convexHull_le_sSup_limsup_of_subset_of_pos hBs hs hM
    fun c hc ↦ hmax c fun n ↦ (hc n).le

/-- **Simons's Inequality on a nonempty subset `s : Set Z`.** -/
theorem csInf_sSup_image_convexHull_le_sSup_limsup {Z : Type u} {s : Set Z} (hs : s.Nonempty)
    {f : ℕ → Z → ℝ} {M : ℝ} (hM : ∀ n, ∀ z ∈ s, |f n z| ≤ M)
    (hmax : ∀ c : ℕ → ℝ, (∀ n, 0 ≤ c n) → HasSum c 1 →
      ∃ z₀ ∈ s, ∀ z ∈ s, (∑' n, c n * f n z) ≤ ∑' n, c n * f n z₀) :
    sInf ((fun g : Z → ℝ ↦ sSup (g '' s)) '' convexHull ℝ (range f)) ≤
      sSup ((fun z : Z ↦ limsup (fun n ↦ f n z) atTop) '' s) :=
  csInf_sSup_image_convexHull_le_sSup_limsup_of_subset Subset.rfl hs hM hmax

end Simons

/-! ### Forward Direction and Scalar Restriction -/

section Forward

variable {𝕜 E : Type*} [RCLike 𝕜]

/-- Rotating a vector in `closedBall 0 1` upgrades `‖f x‖ = ‖f‖` to exact scalar evaluation
`f y = (‖f‖ : 𝕜)`. -/
theorem exists_mem_closedBall_apply_eq_norm_of_norm_eq
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {f : StrongDual 𝕜 E}
    (hf : ∃ x ∈ closedBall (0 : E) 1, ‖f x‖ = ‖f‖) :
    ∃ y ∈ closedBall (0 : E) 1, f y = (‖f‖ : 𝕜) := by
  obtain ⟨x, hx, hfx⟩ := hf
  by_cases h0 : f x = 0
  · refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
    have : ‖f‖ = 0 := by rw [← hfx, h0, norm_zero]
    simp [this]
  · let u : 𝕜 := (‖f x‖ : 𝕜) * (f x)⁻¹
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0)]
    refine ⟨u • x, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, hu_norm, one_mul]
      exact mem_closedBall_zero_iff.mp hx
    · rw [map_smul, smul_eq_mul]
      calc
        u * f x = (‖f x‖ : 𝕜) * ((f x)⁻¹ * f x) := by ring
        _ = (‖f‖ : 𝕜) := by rw [inv_mul_cancel₀ h0, mul_one, hfx]

/-- **Forward direction of James's theorem (exact evaluation form).**
In a reflexive real or complex seminormed space, every continuous linear functional attains its
operator norm on the closed unit ball as a nonnegative real scalar value. No completeness or
separation assumption is required. -/
theorem exists_mem_closedBall_apply_eq_norm_of_surjective_inclusionInDoubleDual
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) (f : StrongDual 𝕜 E) :
    ∃ x ∈ closedBall (0 : E) 1, f x = (‖f‖ : 𝕜) := by
  apply exists_mem_closedBall_apply_eq_norm_of_norm_eq
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  have hcomp : IsCompact (toWeakSpace 𝕜 E '' closedBall (0 : E) 1) :=
    TauCeti.isCompact_toWeakSpace_closedBall hE 0 1
  have hne : (toWeakSpace 𝕜 E '' closedBall (0 : E) 1).Nonempty :=
    ⟨toWeakSpace 𝕜 E 0, 0, mem_closedBall_self zero_le_one, rfl⟩
  let g : WeakSpace 𝕜 E → ℝ := fun w ↦ ‖WeakBilin.eval (topDualPairing 𝕜 E).flip f w‖
  have hg_cont : Continuous g := (WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip f).norm
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne hg_cont.continuousOn
  refine ⟨x₀, hx₀, le_antisymm (f.unit_le_opNorm x₀ (mem_closedBall_zero_iff.mp hx₀)) ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound f (norm_nonneg (f x₀)) fun x ↦ ?_
  by_cases hx : ‖x‖ = 0
  · have hfx : ‖f x‖ ≤ ‖f‖ * 0 := by simpa [hx] using f.le_opNorm x
    have hfx0 : ‖f x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    simp [hx, hfx0]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    let y : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hy : y ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx]
    have hle : ‖f y‖ ≤ ‖f x₀‖ := hmax (mem_image_of_mem (toWeakSpace 𝕜 E) hy)
    have hfy : ‖f y‖ = ‖x‖⁻¹ * ‖f x‖ := by
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    rw [hfy, inv_mul_le_iff₀ hx_pos, mul_comm] at hle
    exact hle

/-- **Forward direction of James's theorem (norm-attaining form).**
Every continuous linear functional on a reflexive real or complex seminormed space attains its
norm on `closedBall 0 1`. -/
theorem exists_mem_closedBall_norm_eq_of_surjective_inclusionInDoubleDual
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) (f : StrongDual 𝕜 E) :
    ∃ x ∈ closedBall (0 : E) 1, ‖f x‖ = ‖f‖ := by
  obtain ⟨x, hx, hfx⟩ :=
    exists_mem_closedBall_apply_eq_norm_of_surjective_inclusionInDoubleDual hE f
  refine ⟨x, hx, ?_⟩
  rw [hfx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f)]

/-- Every continuous linear functional on a reflexive seminormed space satisfies
`PaperLib.ContinuousLinearMap.IsNormAttaining`. -/
theorem isNormAttaining_of_surjective_inclusionInDoubleDual_seminormed
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) (f : StrongDual 𝕜 E) :
    IsNormAttaining f :=
  (isNormAttaining_def f).mpr
    (exists_mem_closedBall_norm_eq_of_surjective_inclusionInDoubleDual hE f)

/-- Reflexivity over `RCLike 𝕜` follows from reflexivity of the underlying real seminormed space. -/
theorem surjective_inclusionInDoubleDual_of_real
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hE : Surjective (inclusionInDoubleDual ℝ E)) :
    Surjective (inclusionInDoubleDual 𝕜 E) := by
  intro Φ
  let e : StrongDual ℝ E ≃L[ℝ] StrongDual 𝕜 E := StrongDual.extendRCLikeL
  let Φ_real : StrongDual ℝ (StrongDual ℝ E) :=
    reCLM.comp ((Φ.restrictScalars ℝ).comp e.toContinuousLinearMap)
  obtain ⟨x, hx⟩ := hE Φ_real
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  -- For every scalar `c : 𝕜`, `re (c * (f x - Φ f)) = 0`.
  have hre (c : 𝕜) : re (c * (f x - Φ f)) = 0 := by
    let g : StrongDual 𝕜 E := c • f
    have hg : e (e.symm g) = g := e.apply_symm_apply g
    have hx_eval := DFunLike.congr_fun hx (e.symm g)
    have hleft : inclusionInDoubleDual ℝ E x (e.symm g) = re (g x) := by
      rfl
    have hright : Φ_real (e.symm g) = re (Φ g) := by
      simp [Φ_real, hg]
    rw [hleft, hright] at hx_eval
    have hgx : g x = c * f x := by simp [g]
    have hΦg : Φ g = c * Φ f := by simp [g]
    rw [mul_sub, map_sub, ← hgx, ← hΦg, hx_eval, sub_self]
  have hsq : ‖f x - Φ f‖ ^ 2 = 0 := by
    have h0 := hre (conj (f x - Φ f))
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h0
    exact h0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- If every continuous `𝕜`-linear functional on `E` attains its operator norm on `closedBall 0 1`,
then every continuous `ℝ`-linear functional on `E` also attains its operator norm on
`closedBall 0 1`. -/
theorem forall_exists_norm_eq_real_of_forall_exists_norm_eq
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hNA : ∀ f : StrongDual 𝕜 E, ∃ x ∈ closedBall (0 : E) 1, ‖f x‖ = ‖f‖)
    (g : StrongDual ℝ E) :
    ∃ x ∈ closedBall (0 : E) 1, ‖g x‖ = ‖g‖ := by
  obtain ⟨x, hx, hgx⟩ :=
    exists_mem_closedBall_apply_eq_norm_of_norm_eq (hNA (g.extendRCLike (𝕜 := 𝕜)))
  refine ⟨x, hx, ?_⟩
  have hre : g x = ‖g‖ := by
    calc
      g x = re ((g.extendRCLike (𝕜 := 𝕜)) x) := by simp
      _ = re (‖(g.extendRCLike : StrongDual 𝕜 E)‖ : 𝕜) := by rw [hgx]
      _ = ‖(g.extendRCLike : StrongDual 𝕜 E)‖ := RCLike.ofReal_re _
      _ = ‖g‖ := StrongDual.norm_extendRCLike g
  rw [hre, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg g)]

end Forward

/-! ### Separable Case of James's Theorem via Simons's Inequality -/

section Separable

/-- **James's Norm-Attainment Theorem for separable real Banach spaces.**
Proved directly from Simons's Inequality and Helly's interpolation lemma. -/
theorem surjective_inclusionInDoubleDual_of_separableSpace_of_forall_exists_norm_eq_real
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (hNA : ∀ f : StrongDual ℝ E, ∃ x ∈ closedBall (0 : E) 1, ‖f x‖ = ‖f‖) :
    Surjective (inclusionInDoubleDual ℝ E) := by
  by_contra hE
  obtain ⟨φ, hφ⟩ := not_forall.mp hE
  let J := inclusionInDoubleDual ℝ E
  let R := LinearMap.range J.toLinearMap
  have hR : IsClosed (R : Set (StrongDual ℝ (StrongDual ℝ E))) :=
    (inclusionInDoubleDualLi ℝ (E := E)).isometry.isUniformInducing.isComplete_range.isClosed
  have hd_pos : 0 < infDist φ (R : Set (StrongDual ℝ (StrongDual ℝ E))) :=
    (hR.notMem_iff_infDist_pos R.nonempty).mp hφ
  obtain ⟨Φ, hΦR, hΦnorm, hΦφ⟩ := Submodule.exists_dual_eq_infDist (𝕜 := ℝ) R φ
  let d : ℝ := infDist φ (R : Set (StrongDual ℝ (StrongDual ℝ E))) / 2
  have hd : 0 < d := by positivity
  -- Extract a countable dense sequence in `closedBall (0 : E) 1`.
  have hsep_ball : TopologicalSpace.IsSeparable (closedBall (0 : E) 1) :=
    TopologicalSpace.IsSeparable.of_separableSpace _
  obtain ⟨D, hDsub, hDcount, hDdense⟩ := hsep_ball.exists_countable_dense_subset
  have hDne : (insert (0 : E) D).Nonempty := insert_nonempty 0 D
  obtain ⟨y, hy⟩ := (hDcount.insert 0).exists_eq_range hDne
  have hy_ball (k : ℕ) : y k ∈ closedBall (0 : E) 1 := by
    have hk : y k ∈ insert (0 : E) D := hy ▸ mem_range_self k
    rcases mem_insert_iff.mp hk with hy0 | hkD
    · rw [hy0]
      exact mem_closedBall_self zero_le_one
    · exact hDsub hkD
  -- By Helly's lemma, build `f_n : StrongDual ℝ E` with `‖f_n‖ ≤ 1`, `φ (f_n) = d`,
  -- and `f_n (y k) = 0` for `k < n`.
  have hhelly (n : ℕ) : ∃ fn : StrongDual ℝ E, ‖fn‖ ≤ 1 ∧ φ fn = d ∧
      ∀ k < n, fn (y k) = 0 := by
    let tests : Option (Fin n) → StrongDual ℝ (StrongDual ℝ E) :=
      fun i ↦ i.elim φ (fun j ↦ J (y j))
    obtain ⟨g, hg, htests⟩ := Φ.exists_norm_lt_and_forall_apply_eq tests (by norm_num : (0 : ℝ) < 1)
    let fn : StrongDual ℝ E := (2 : ℝ)⁻¹ • g
    refine ⟨fn, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      linarith
    · have ht := htests none
      simp only [tests, Option.elim_none] at ht
      simp only [fn, map_smul, smul_eq_mul, ht, hΦφ, RCLike.ofReal_real_eq_id, id_eq, d]
      ring
    · intro k hk
      have ht := htests (some ⟨k, hk⟩)
      simp only [tests, Option.elim_some] at ht
      have hz : Φ (J (y k)) = 0 := hΦR _ ⟨y k, rfl⟩
      rw [hz] at ht
      have hgy : g (y k) = 0 := ht
      simp [fn, hgy]
  choose fn hfn_norm hfn_φ hfn_zero using hhelly
  -- Apply Simons's Inequality on `Z := closedBall (0 : E) 1`.
  let Z := closedBall (0 : E) 1
  have : Nonempty Z := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  let F : ℕ → Z → ℝ := fun n z ↦ fn n z.1
  have hF_bdd : ∀ n (z : Z), |F n z| ≤ 1 := fun n z ↦ by
    rw [← Real.norm_eq_abs]
    exact ((fn n).unit_le_opNorm z.1 (mem_closedBall_zero_iff.mp z.2)).trans (hfn_norm n)
  have hF_max : ∀ c : ℕ → ℝ, (∀ n, 0 ≤ c n) → HasSum c 1 →
      ∃ z₀ : Z, ∀ z : Z, (∑' n, c n * F n z) ≤ ∑' n, c n * F n z₀ := by
    intro c hc hcsum
    have hsumm_clm : Summable (fun n ↦ c n • fn n) :=
      Summable.of_norm_bounded hcsum.summable fun n ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc n)]
        exact mul_le_of_le_one_right (hc n) (hfn_norm n)
    let h_clm : StrongDual ℝ E := ∑' n, c n • fn n
    obtain ⟨z₀, hz₀_ball, hz₀_eq⟩ := exists_mem_closedBall_apply_eq_norm_of_norm_eq (hNA h_clm)
    refine ⟨⟨z₀, hz₀_ball⟩, fun z ↦ ?_⟩
    have heval (x : E) : h_clm x = ∑' n, c n * fn n x := by
      simpa using (ContinuousLinearMap.apply ℝ ℝ x).map_tsum hsumm_clm
    rw [← heval z.1, ← heval z₀, show (‖h_clm‖ : ℝ) = ‖h_clm‖ from rfl] at *
    rw [hz₀_eq]
    exact (le_abs_self _).trans (h_clm.unit_le_opNorm z.1 (mem_closedBall_zero_iff.mp z.2))
  -- Pointwise convergence `F n z → 0` for every `z : Z` via density of `range y`.
  have hF_lim (z : Z) : limsup (fun n ↦ F n z) atTop ≤ 0 := by
    have htend : Tendsto (fun n ↦ F n z) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hz_cl : z.1 ∈ closure (range y) := by
        rw [← hy]
        exact closure_mono (subset_insert 0 D) (hDdense z.2)
      obtain ⟨_, ⟨k, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hz_cl ε hε
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hzero : fn n (y k) = 0 := hfn_zero n k (by omega)
      have heq : F n z = fn n (z.1 - y k) := by simp [F, map_sub, hzero]
      rw [heq, ← Real.norm_eq_abs]
      calc
        ‖fn n (z.1 - y k)‖ ≤ ‖fn n‖ * ‖z.1 - y k‖ := (fn n).le_opNorm _
        _ ≤ 1 * ‖z.1 - y k‖ := mul_le_mul_of_nonneg_right (hfn_norm n) (norm_nonneg _)
        _ < ε := by simpa [dist_eq_norm] using hdist
    exact (htend.limsup_eq).le
  -- Lower bound `d / (‖φ‖ + 1) ≤ sInf` over `convexHull ℝ (range F)`.
  have hφ_pos : 0 < ‖φ‖ + 1 := by positivity
  have hlow : d / (‖φ‖ + 1) ≤
      sInf ((fun g : Z → ℝ ↦ sSup (range g)) '' convexHull ℝ (range F)) := by
    have hne : (convexHull ℝ (range F)).Nonempty :=
      ⟨F 0, subset_convexHull ℝ (range F) (mem_range_self 0)⟩
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    dsimp only
    have hg_mem := hg
    rw [mem_convexHull_iff_exists_fintype] at hg
    obtain ⟨ι, _, w, v, hw0, hw1, hv, rfl⟩ := hg
    choose idx hidx using hv
    let G : StrongDual ℝ E := ∑ i : ι, w i • fn (idx i)
    have hφG : φ G = d := by
      simp only [G, map_sum, map_smul, smul_eq_mul, hfn_φ, ← Finset.sum_mul, hw1, one_mul]
    have hG_norm : d ≤ ‖φ‖ * ‖G‖ := by
      rw [← hφG]
      exact (le_abs_self _).trans (φ.le_opNorm G)
    have hG_pos : d / (‖φ‖ + 1) < ‖G‖ := by
      have : d < ‖G‖ * (‖φ‖ + 1) := by
        have hGn : 0 < ‖G‖ := by
          by_contra! hle
          have h0 : ‖G‖ = 0 := le_antisymm hle (norm_nonneg _)
          rw [h0, mul_zero] at hG_norm
          linarith
        nlinarith
      exact (div_lt_iff₀ hφ_pos).mpr this
    obtain ⟨x, hx_lt, hGx⟩ := G.exists_lt_apply_of_lt_opNorm hG_pos
    have hx_ball : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.mpr hx_lt.le
    -- Either `x` or `-x` makes `G (·) ≥ ‖G x‖ > d / (‖φ‖ + 1)`.
    have hex_sign : ∃ z : Z, d / (‖φ‖ + 1) ≤ G z.1 := by
      rw [Real.norm_eq_abs] at hGx
      rcases le_total 0 (G x) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hGx
        exact ⟨⟨x, hx_ball⟩, hGx.le⟩
      · rw [abs_of_nonpos hneg] at hGx
        have hnx_ball : -x ∈ Z := by
          rw [mem_closedBall_zero_iff, norm_neg]
          exact hx_lt.le
        refine ⟨⟨-x, hnx_ball⟩, ?_⟩
        rw [map_neg]
        exact hGx.le
    obtain ⟨z₁, hz₁⟩ := hex_sign
    refine hz₁.trans ?_
    have heq_z₁ : G z₁.1 = (∑ i : ι, w i • v i) z₁ := by
      simp only [G, sum_apply, smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hidx i]
    rw [heq_z₁]
    exact le_csSup (bddAbove_range_of_mem_convexHull hF_bdd hg_mem) (mem_range_self z₁)
  have hsimons := csInf_sSup_convexHull_le_iSup_limsup hF_bdd hF_max
  have hiSup_le : (⨆ z : Z, limsup (fun n ↦ F n z) atTop) ≤ 0 :=
    ciSup_le hF_lim
  have hpos_lhs : 0 < d / (‖φ‖ + 1) := div_pos hd hφ_pos
  linarith

/-- **James's Norm-Attainment Theorem for separable real or complex Banach spaces (converse).**
If every continuous `𝕜`-linear functional on a separable real or complex Banach space `E` attains
its operator norm on the closed unit ball, then `E` is reflexive. -/
theorem surjective_inclusionInDoubleDual_of_separableSpace_of_forall_exists_norm_eq
    {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hNA : ∀ f : StrongDual 𝕜 E, ∃ x ∈ closedBall (0 : E) 1, ‖f x‖ = ‖f‖) :
    Surjective (inclusionInDoubleDual 𝕜 E) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  exact surjective_inclusionInDoubleDual_of_real
    (surjective_inclusionInDoubleDual_of_separableSpace_of_forall_exists_norm_eq_real
      (forall_exists_norm_eq_real_of_forall_exists_norm_eq hNA))

/-- **James's Norm-Attainment Theorem for separable real or complex Banach spaces
(`IsNormAttaining` converse).** -/
theorem surjective_inclusionInDoubleDual_of_separableSpace_of_forall_isNormAttaining
    {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hNA : ∀ f : StrongDual 𝕜 E, IsNormAttaining f) :
    Surjective (inclusionInDoubleDual 𝕜 E) :=
  surjective_inclusionInDoubleDual_of_separableSpace_of_forall_exists_norm_eq fun f ↦
    (isNormAttaining_def f).mp (hNA f)

/-- **James's Norm-Attainment Theorem for separable real or complex Banach spaces
(norm-attaining `iff` characterization).** A separable real or complex Banach space is reflexive
if and only if every continuous linear functional attains its norm on `closedBall 0 1`. -/
theorem surjective_inclusionInDoubleDual_iff_forall_exists_norm_eq
    {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] :
    Surjective (inclusionInDoubleDual 𝕜 E) ↔
      ∀ f : StrongDual 𝕜 E, ∃ x ∈ closedBall (0 : E) 1, ‖f x‖ = ‖f‖ :=
  ⟨exists_mem_closedBall_norm_eq_of_surjective_inclusionInDoubleDual,
    surjective_inclusionInDoubleDual_of_separableSpace_of_forall_exists_norm_eq⟩

/-- **James's Norm-Attainment Theorem for separable real or complex Banach spaces
(exact evaluation `iff` characterization).** A separable real or complex Banach space is reflexive
if and only if every continuous linear functional attains its norm as a nonnegative real scalar
value on `closedBall 0 1`. -/
theorem surjective_inclusionInDoubleDual_iff_forall_exists_apply_eq_norm
    {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] :
    Surjective (inclusionInDoubleDual 𝕜 E) ↔
      ∀ f : StrongDual 𝕜 E, ∃ x ∈ closedBall (0 : E) 1, f x = (‖f‖ : 𝕜) := by
  rw [surjective_inclusionInDoubleDual_iff_forall_exists_norm_eq]
  refine ⟨fun h f ↦ exists_mem_closedBall_apply_eq_norm_of_norm_eq (h f), fun h f ↦ ?_⟩
  obtain ⟨x, hx, hfx⟩ := h f
  exact ⟨x, hx, by rw [hfx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f)]⟩

/-- **James's Norm-Attainment Theorem for separable real or complex Banach spaces
(`IsNormAttaining` `iff` characterization).** A separable real or complex Banach space is
reflexive if and only if every continuous linear functional satisfies
`PaperLib.ContinuousLinearMap.IsNormAttaining`. -/
theorem surjective_inclusionInDoubleDual_iff_forall_isNormAttaining
    {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] :
    Surjective (inclusionInDoubleDual 𝕜 E) ↔ ∀ f : StrongDual 𝕜 E, IsNormAttaining f := by
  simp_rw [isNormAttaining_def]
  exact surjective_inclusionInDoubleDual_iff_forall_exists_norm_eq

end Separable

/-! ### Concrete Witnesses -/

section Witnesses

/-- **Positive witness on `EuclideanSpace ℝ (Fin 2)`.** Every continuous linear functional on
2-dimensional Euclidean space attains its operator norm on the closed unit ball. -/
theorem forall_isNormAttaining_euclideanSpace_fin_two
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsNormAttaining f :=
  isNormAttaining_of_surjective_inclusionInDoubleDual_seminormed
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional f

/-- **Negative witness on `C₀(ℕ, ℝ)`.** The dyadic functional on the nonreflexive Banach space
`C₀(ℕ, ℝ)` has norm `1` and fails to attain its norm on `closedBall 0 1`. -/
theorem exists_not_isNormAttaining_zeroAtInfty :
    ∃ f : StrongDual ℝ C₀(ℕ, ℝ), ‖f‖ = 1 ∧ ¬ IsNormAttaining f := by
  refine ⟨dyadicFunctional, norm_dyadicFunctional, fun hna ↦ ?_⟩
  obtain ⟨u, hu, hfu⟩ := (isNormAttaining_def dyadicFunctional).mp hna
  rw [norm_dyadicFunctional, Real.norm_eq_abs] at hfu
  exact (abs_dyadicFunctional_lt_one (mem_closedBall_zero_iff.mp hu)).ne hfu

end Witnesses

end NormedSpace
