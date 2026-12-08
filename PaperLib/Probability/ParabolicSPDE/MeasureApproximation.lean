module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Measure.NNReal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Functional Monotone Class, Riemann Sums, and Strong Measurability

This module provides (under standard Lean axioms) approximation and measurability lemmas used in the
Perkins–Walsh
superprocess calculus:

* `monotoneClass_bounded_measurable`: functional monotone class theorem on a metric space.
* `PaperLib.ParabolicSPDE.uniformGrid`, `setIntegral_Ioc_eq_sum_grid`,
  `tendsto_riemannSum_Ioc_nnvolume`: uniform time partitions and Riemann-sum convergence for
  `TauCeti.nnvolume` integrals.
* `stronglyMeasurable_integral_Ioc_nnvolume`: pointwise-everywhere strong measurability of time
  integrals of continuous adapted integrands on an arbitrary uncompleted $\sigma$-algebra.
* `stronglyMeasurable_double_integral`: strong measurability of double pairings against bounded
  continuous kernels via dyadic-cube approximation.
* `double_integral_symm`: symmetry of double integrals for symmetric bounded continuous kernels.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Functional Monotone Class Theorem on Metric Spaces -/

section MonotoneClass

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

private lemma monotoneClass_finset_sum {ι : Type*} {P : (E → ℝ) → Prop}
    (hcont : ∀ f : E → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) → P f)
    (hadd : ∀ f g : E → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      Measurable g → (∃ C, ∀ x, |g x| ≤ C) → P f → P g → P (fun x ↦ f x + g x))
    (s : Finset ι) {F : ι → E → ℝ}
    (hmeas : ∀ i ∈ s, Measurable (F i))
    (hbdd : ∀ i ∈ s, ∃ C, ∀ x, |F i x| ≤ C)
    (hP : ∀ i ∈ s, P (F i)) :
    P (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hcont (fun _ ↦ 0) continuous_const ⟨0, fun _ ↦ by simp⟩
  | @insert a t ha ih =>
    have hF_a : Measurable (F a) := hmeas a (Finset.mem_insert_self a t)
    have hB_a : ∃ C, ∀ x, |F a x| ≤ C := hbdd a (Finset.mem_insert_self a t)
    have hP_a : P (F a) := hP a (Finset.mem_insert_self a t)
    have hF_t : Measurable (fun x ↦ ∑ i ∈ t, F i x) :=
      Finset.measurable_sum t fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
    have hB_t : ∃ C, ∀ x, |∑ i ∈ t, F i x| ≤ C := by
      choose C hC using fun i (hi : i ∈ t) ↦ hbdd i (Finset.mem_insert_of_mem hi)
      refine ⟨∑ i ∈ t.attach, C i.1 i.2, fun x ↦ ?_⟩
      calc |∑ i ∈ t, F i x| ≤ ∑ i ∈ t, |F i x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ t.attach, |F i.1 x| := (Finset.sum_attach t (fun i ↦ |F i x|)).symm
        _ ≤ ∑ i ∈ t.attach, C i.1 i.2 := Finset.sum_le_sum fun i _ ↦ hC i.1 i.2 x
    have hP_t : P (fun x ↦ ∑ i ∈ t, F i x) :=
      ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
    have heq : (fun x ↦ ∑ i ∈ insert a t, F i x) = fun x ↦ F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact hadd _ _ hF_a hB_a hF_t hB_t hP_a hP_t

private lemma monotoneClass_indicator_isOpen [BorelSpace E] {P : (E → ℝ) → Prop}
    (hcont : ∀ f : E → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) → P f)
    (hlim : ∀ (f : ℕ → E → ℝ) (g : E → ℝ), (∀ n, Measurable (f n)) →
      (∃ C, ∀ n x, |f n x| ≤ C) → (∀ n, P (f n)) →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → P g)
    {U : Set E} (hU : IsOpen U) : P (U.indicator (fun _ ↦ (1 : ℝ))) := by
  by_cases hUuniv : U = Set.univ
  · subst hUuniv
    simpa using hcont (fun _ ↦ 1) continuous_const ⟨1, fun _ ↦ by simp⟩
  have hne : Uᶜ.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact hUuniv (Set.compl_empty_iff.mp hemp)
  let fn : ℕ → E → ℝ := fun n x ↦ min (1 : ℝ) ((n : ℝ) * Metric.infDist x Uᶜ)
  have hfn_cont : ∀ n, Continuous (fn n) := fun n ↦
    continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))
  have hfn_bdd : ∀ n x, |fn n x| ≤ 1 := fun n x ↦ by
    have hnn : 0 ≤ fn n x :=
      le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg)
    rw [abs_of_nonneg hnn]
    exact min_le_left _ _
  refine hlim fn (U.indicator fun _ ↦ 1) (fun n ↦ (hfn_cont n).measurable)
    ⟨1, hfn_bdd⟩ (fun n ↦ hcont (fn n) (hfn_cont n) ⟨1, hfn_bdd n⟩) fun x ↦ ?_
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
    have hpos : 0 < Metric.infDist x Uᶜ := by
      have hnot : x ∉ Uᶜ := fun h ↦ h hx
      have h0 : Metric.infDist x Uᶜ ≠ 0 := by
        intro heq
        have hcl : x ∈ closure Uᶜ := (Metric.mem_closure_iff_infDist_zero hne).mpr heq
        rw [hU.isClosed_compl.closure_eq] at hcl
        exact hnot hcl
      exact lt_of_le_of_ne Metric.infDist_nonneg h0.symm
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x Uᶜ)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have h1 : 1 ≤ (n : ℝ) * Metric.infDist x Uᶜ := by
      have hlt : 1 / Metric.infDist x Uᶜ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      have := (div_lt_iff₀ hpos).mp hlt
      linarith
    exact min_eq_left h1
  · rw [Set.indicator_of_notMem hx]
    have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
    simp [fn, h0]

/-- **Functional monotone class theorem** on a metric space: a real vector subspace of bounded
Borel functions containing all bounded continuous functions and closed under uniformly bounded
pointwise sequential limits contains every bounded Borel measurable function. -/
theorem monotoneClass_bounded_measurable [BorelSpace E] {P : (E → ℝ) → Prop}
    (hcont : ∀ f : E → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) → P f)
    (hadd : ∀ f g : E → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      Measurable g → (∃ C, ∀ x, |g x| ≤ C) → P f → P g → P (fun x ↦ f x + g x))
    (hsmul : ∀ (c : ℝ) (f : E → ℝ), Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      P f → P (fun x ↦ c * f x))
    (hlim : ∀ (f : ℕ → E → ℝ) (g : E → ℝ), (∀ n, Measurable (f n)) →
      (∃ C, ∀ n x, |f n x| ≤ C) → (∀ n, P (f n)) →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → P g) :
    ∀ f : E → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → P f := by
  have hind : ∀ S : Set E, MeasurableSet S → P (S.indicator fun _ ↦ (1 : ℝ)) := by
    intro S hS
    refine MeasurableSpace.induction_on_inter (C := fun A _ ↦ P (A.indicator fun _ ↦ (1 : ℝ)))
      (s := {U : Set E | IsOpen U}) (BorelSpace.measurable_eq (α := E))
      (isPiSystem_isOpen (α := E)) ?_ ?_ ?_ ?_ S hS
    · simpa using hcont (fun _ ↦ 0) continuous_const ⟨0, fun _ ↦ by simp⟩
    · intro U hU
      exact monotoneClass_indicator_isOpen hcont hlim hU
    · intro A hA hPA
      have heq : Aᶜ.indicator (fun _ ↦ (1 : ℝ)) =
          fun x ↦ (1 : ℝ) + (-1 : ℝ) * A.indicator (fun _ ↦ (1 : ℝ)) x := by
        ext x; by_cases hx : x ∈ A <;> simp [hx]
      rw [heq]
      have hA_meas : Measurable (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hA
      have hA_bdd : ∃ C, ∀ x, |A.indicator (fun _ ↦ (1 : ℝ)) x| ≤ C :=
        ⟨1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩
      refine hadd (fun _ ↦ 1) (fun x ↦ (-1 : ℝ) * A.indicator (fun _ ↦ (1 : ℝ)) x)
        measurable_const ⟨1, fun _ ↦ by simp⟩ (measurable_const.mul hA_meas)
        ⟨1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩
        (hcont _ continuous_const ⟨1, fun _ ↦ by simp⟩)
        (hsmul (-1) _ hA_meas hA_bdd hPA)
    · intro f hdisj hf hPf
      let sn : ℕ → E → ℝ := fun n x ↦ ∑ k ∈ Finset.range n, (f k).indicator (fun _ ↦ (1 : ℝ)) x
      have hsn_meas : ∀ n, Measurable (sn n) := fun n ↦
        Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (hf k)
      have hsn_le : ∀ n x, |sn n x| ≤ 1 := fun n x ↦ by
        have hnn : 0 ≤ sn n x := Finset.sum_nonneg fun k _ ↦ by
          by_cases hx : x ∈ f k <;> simp [hx]
        rw [abs_of_nonneg hnn]
        by_cases hex : ∃ k ∈ Finset.range n, x ∈ f k
        · rcases hex with ⟨k₀, hk₀, hxk₀⟩
          have hsum : sn n x = (f k₀).indicator (fun _ ↦ (1 : ℝ)) x :=
            Finset.sum_eq_single k₀ (fun k _ hkne ↦ by
              have hnot : x ∉ f k := fun hxk ↦
                Set.disjoint_left.mp (hdisj hkne) hxk hxk₀
              simp [hnot]) (fun h ↦ (h hk₀).elim)
          rw [hsum, Set.indicator_of_mem hxk₀]
        · push Not at hex
          have h0 : sn n x = 0 := Finset.sum_eq_zero fun k hk ↦ by simp [hex k hk]
          rw [h0]; exact zero_le_one
      have hsn_P : ∀ n, P (sn n) := fun n ↦
        monotoneClass_finset_sum hcont hadd (Finset.range n)
          (fun k _ ↦ measurable_const.indicator (hf k))
          (fun k _ ↦ ⟨1, fun x ↦ by by_cases hx : x ∈ f k <;> simp [hx]⟩)
          (fun k _ ↦ hPf k)
      refine hlim sn ((⋃ k, f k).indicator fun _ ↦ 1) hsn_meas ⟨1, hsn_le⟩ hsn_P fun x ↦ ?_
      by_cases hx : x ∈ ⋃ k, f k
      · rw [Set.indicator_of_mem hx]
        rcases Set.mem_iUnion.mp hx with ⟨k₀, hxk₀⟩
        refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun n hn ↦ ?_
        have hk₀ : k₀ ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        have hsum : sn n x = (f k₀).indicator (fun _ ↦ (1 : ℝ)) x :=
          Finset.sum_eq_single k₀ (fun k _ hkne ↦ by
            have hnot : x ∉ f k := fun hxk ↦
              Set.disjoint_left.mp (hdisj hkne) hxk hxk₀
            simp [hnot]) (fun h ↦ (h hk₀).elim)
        rw [hsum, Set.indicator_of_mem hxk₀]
      · rw [Set.indicator_of_notMem hx]
        have hnot : ∀ k, x ∉ f k := fun k hxk ↦ hx (Set.mem_iUnion.mpr ⟨k, hxk⟩)
        have h0 : ∀ n, sn n x = 0 := fun n ↦
          Finset.sum_eq_zero fun k _ ↦ by simp [hnot k]
        simp [h0]
  intro f hf ⟨C, hC⟩
  let N : ℕ := Nat.ceil (max C 0) + 1
  have hCN : C < (N : ℝ) := by
    have h1 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have h2 : C ≤ max C 0 := le_max_left C 0
    have h3 : (N : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by simp [N]
    linarith
  let A : ℕ → ℤ → Set E := fun n k ↦
    {x | (k : ℝ) / ((n : ℝ) + 1) ≤ f x ∧ f x < ((k : ℝ) + 1) / ((n : ℝ) + 1)}
  let I : ℕ → Finset ℤ := fun n ↦ Finset.Icc (-(((n + 1) * N : ℕ) : ℤ)) (((n + 1) * N : ℕ) : ℤ)
  let fn : ℕ → E → ℝ := fun n x ↦
    ∑ k ∈ I n, ((k : ℝ) / ((n : ℝ) + 1)) * (A n k).indicator (fun _ ↦ (1 : ℝ)) x
  have hA_meas : ∀ n k, MeasurableSet (A n k) := fun n k ↦
    (measurableSet_le measurable_const hf).inter (measurableSet_lt hf measurable_const)
  have hfn_eval : ∀ n x, fn n x = ((⌊((n : ℝ) + 1) * f x⌋ : ℤ) : ℝ) / ((n : ℝ) + 1) := by
    intro n x
    have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set k₀ : ℤ := ⌊((n : ℝ) + 1) * f x⌋
    have hk₀_le : (k₀ : ℝ) ≤ ((n : ℝ) + 1) * f x := Int.floor_le _
    have hk₀_lt : ((n : ℝ) + 1) * f x < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hxA : x ∈ A n k₀ :=
      ⟨(div_le_iff₀ hm).mpr (by linarith), (lt_div_iff₀ hm).mpr (by linarith)⟩
    have hk₀_mem : k₀ ∈ I n := by
      rw [Finset.mem_Icc]
      have hfx : |f x| < (N : ℝ) := lt_of_le_of_lt (hC x) hCN
      have hlo : ((-(((n + 1) * N : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((n : ℝ) + 1) * f x := by
        push_cast; nlinarith [(abs_lt.mp hfx).1]
      have hhi : ((n : ℝ) + 1) * f x < ((((n + 1) * N : ℕ) : ℤ) : ℝ) := by
        push_cast; nlinarith [(abs_lt.mp hfx).2]
      exact ⟨Int.le_floor.mpr hlo, (Int.floor_lt.mpr hhi).le⟩
    have hsum : fn n x =
        ((k₀ : ℝ) / ((n : ℝ) + 1)) * (A n k₀).indicator (fun _ ↦ (1 : ℝ)) x := by
      refine Finset.sum_eq_single k₀ (fun k _ hkne ↦ ?_) (fun h ↦ (h hk₀_mem).elim)
      have hnot : x ∉ A n k := by
        intro hxk
        have h1 : (k : ℝ) ≤ ((n : ℝ) + 1) * f x := by
          have := (div_le_iff₀ hm).mp hxk.1; linarith
        have h2 : ((n : ℝ) + 1) * f x < (k : ℝ) + 1 := by
          have := (lt_div_iff₀ hm).mp hxk.2; linarith
        exact hkne (Int.floor_eq_iff.mpr ⟨h1, h2⟩).symm
      simp [hnot]
    rw [hsum, Set.indicator_of_mem hxA, mul_one]
  have hfn_diff : ∀ n x, |fn n x - f x| ≤ 1 / ((n : ℝ) + 1) := by
    intro n x
    have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hfn_eval]
    have h1 : ((⌊((n : ℝ) + 1) * f x⌋ : ℤ) : ℝ) ≤ ((n : ℝ) + 1) * f x := Int.floor_le _
    have h2 : ((n : ℝ) + 1) * f x < ((⌊((n : ℝ) + 1) * f x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiv : ((⌊((n : ℝ) + 1) * f x⌋ : ℤ) : ℝ) / ((n : ℝ) + 1) - f x =
        (((⌊((n : ℝ) + 1) * f x⌋ : ℤ) : ℝ) - ((n : ℝ) + 1) * f x) / ((n : ℝ) + 1) := by
      field_simp
    rw [hdiv, abs_div, abs_of_pos hm]
    refine div_le_div_of_nonneg_right ?_ hm.le
    rw [abs_le]; constructor <;> linarith
  have hfn_bdd : ∀ n x, |fn n x| ≤ max C 0 + 1 := fun n x ↦ by
    have hm : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    calc |fn n x| = |(fn n x - f x) + f x| := by ring_nf
      _ ≤ |fn n x - f x| + |f x| := abs_add_le _ _
      _ ≤ 1 / ((n : ℝ) + 1) + C := add_le_add (hfn_diff n x) (hC x)
      _ ≤ 1 + max C 0 := add_le_add hm (le_max_left C 0)
      _ = max C 0 + 1 := add_comm _ _
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_const.indicator (hA_meas n k))
  have hfn_P : ∀ n, P (fn n) := fun n ↦
    monotoneClass_finset_sum hcont hadd (I n)
      (fun k _ ↦ measurable_const.mul (measurable_const.indicator (hA_meas n k)))
      (fun k _ ↦ ⟨|(k : ℝ) / ((n : ℝ) + 1)|, fun x ↦ by
        by_cases hx : x ∈ A n k <;> simp [hx]⟩)
      (fun k _ ↦ hsmul _ _ (measurable_const.indicator (hA_meas n k))
        ⟨1, fun x ↦ by by_cases hx : x ∈ A n k <;> simp [hx]⟩
        (hind (A n k) (hA_meas n k)))
  refine hlim fn f hfn_meas ⟨max C 0 + 1, hfn_bdd⟩ hfn_P fun x ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hlt : 1 / ((n : ℝ) + 1) < ε := by
    have h1 : 1 / ε < (n : ℝ) + 1 := by
      have : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (div_lt_iff₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ hε).mp h1
      linarith)
  exact lt_of_le_of_lt (hfn_diff n x) hlt

end MonotoneClass

end ProbabilityTheory

/-! ### 2. Uniform Grids, Riemann Sums, Strong Measurability, and Symmetry -/

namespace PaperLib.ParabolicSPDE

/-- Uniform partition grid point `t_k = a + k * (b - a) / (n + 1)` on `[a, b]`. -/
noncomputable def uniformGrid (a b : ℝ≥0) (n : ℕ) (k : ℕ) : ℝ≥0 :=
  a + (k : ℝ≥0) * (b - a) / ((n : ℝ≥0) + 1)

/-- The initial grid point is `a`. -/
lemma uniformGrid_zero (a b : ℝ≥0) (n : ℕ) : uniformGrid a b n 0 = a := by
  simp [uniformGrid]

/-- The terminal grid point `n + 1` is `b` when `a ≤ b`. -/
lemma uniformGrid_end {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) :
    uniformGrid a b n (n + 1) = b := by
  have hne : ((n : ℝ≥0) + 1) ≠ 0 := by positivity
  simp only [uniformGrid, Nat.cast_add, Nat.cast_one]
  rw [mul_comm, mul_div_cancel_right₀ _ hne, add_tsub_cancel_of_le hab]

/-- Monotonicity of `uniformGrid a b n` in the step index. -/
lemma uniformGrid_mono (a b : ℝ≥0) (n : ℕ) : Monotone (uniformGrid a b n) := by
  intro j k hjk
  simp only [uniformGrid]
  gcongr

/-- Upper bound `uniformGrid a b n k ≤ b` for `k ≤ n + 1`. -/
lemma uniformGrid_le {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    uniformGrid a b n k ≤ b :=
  (uniformGrid_mono a b n hk).trans_eq (uniformGrid_end hab n)

/-- Every grid point with index `k ≤ n + 1` lies in `Icc a b`. -/
lemma uniformGrid_mem_Icc {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    uniformGrid a b n k ∈ Icc a b :=
  ⟨by simp [uniformGrid], uniformGrid_le hab n hk⟩

/-- Step size of `uniformGrid a b n`. -/
lemma uniformGrid_sub {a b : ℝ≥0} (n k : ℕ) :
    uniformGrid a b n (k + 1) - uniformGrid a b n k = (b - a) / ((n : ℝ≥0) + 1) := by
  apply NNReal.coe_injective
  have hle : uniformGrid a b n k ≤ uniformGrid a b n (k + 1) :=
    uniformGrid_mono a b n (Nat.le_succ k)
  rw [NNReal.coe_sub hle]
  simp only [uniformGrid, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_add, Nat.cast_one, NNReal.coe_one]
  ring

end PaperLib.ParabolicSPDE

namespace ProbabilityTheory

open PaperLib.ParabolicSPDE

section RiemannAndMeasurability

/-- Splitting an `nnvolume` integral over `Ioc a b` along a monotone grid `g 0 = a`, `g m = b`. -/
theorem setIntegral_Ioc_eq_sum_grid {F : ℝ≥0 → ℝ} {a b : ℝ≥0}
    (hF : IntegrableOn F (Ioc a b) nnvolume) {m : ℕ} {g : ℕ → ℝ≥0}
    (hg_mono : Monotone g) (hg0 : g 0 = a) (hgm : g m = b) :
    ∫ s in Ioc a b, F s ∂nnvolume =
      ∑ k ∈ Finset.range m, ∫ s in Ioc (g k) (g (k + 1)), F s ∂nnvolume := by
  have haux : ∀ j ≤ m, ∫ s in Ioc (g 0) (g j), F s ∂nnvolume =
      ∑ k ∈ Finset.range j, ∫ s in Ioc (g k) (g (k + 1)), F s ∂nnvolume := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj)]
      have h0j : g 0 ≤ g j := hg_mono (Nat.zero_le j)
      have hjj : g j ≤ g (j + 1) := hg_mono (Nat.le_succ j)
      have hsub1 : Ioc (g 0) (g j) ⊆ Ioc a b := by
        rw [← hg0, ← hgm]; exact Ioc_subset_Ioc le_rfl (hg_mono (Nat.le_of_succ_le hj))
      have hsub2 : Ioc (g j) (g (j + 1)) ⊆ Ioc a b := by
        rw [← hg0, ← hgm]; exact Ioc_subset_Ioc h0j (hg_mono hj)
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hF.mono_set hsub1) (hF.mono_set hsub2), Ioc_union_Ioc_eq_Ioc h0j hjj]
  simpa [hg0, hgm] using haux m le_rfl

/-- Left Riemann sums converge to the `nnvolume` integral of a continuous function on `[a, b]`. -/
theorem tendsto_riemannSum_Ioc_nnvolume {F : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) :
    Tendsto (fun n : ℕ ↦
        (((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1)) *
          ∑ k ∈ Finset.range (n + 1), F (uniformGrid a b n k))
      atTop (𝓝 (∫ s in Ioc a b, F s ∂nnvolume)) := by
  have hF_int : IntegrableOn F (Ioc a b) nnvolume :=
    (hF.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  by_cases hba : a = b
  · subst hba; simp
  have hab_lt : a < b := lt_of_le_of_ne hab hba
  have hba_pos : (0 : ℝ) < ((b - a : ℝ≥0) : ℝ) := by exact_mod_cast tsub_pos_of_lt hab_lt
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := hunif (ε / (2 * ((b - a : ℝ≥0) : ℝ))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (((b - a : ℝ≥0) : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hstep_lt : ((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1) < δ := by
    have h1 : ((b - a : ℝ≥0) : ℝ) / δ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (div_lt_iff₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ hδ).mp h1; linarith)
  rw [Real.dist_eq, setIntegral_Ioc_eq_sum_grid hF_int (uniformGrid_mono a b n)
    (uniformGrid_zero a b n) (uniformGrid_end hab n), Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      |(((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1)) * F (uniformGrid a b n k) -
        ∫ s in Ioc (uniformGrid a b n k) (uniformGrid a b n (k + 1)), F s ∂nnvolume| ≤
      (ε / (2 * ((b - a : ℝ≥0) : ℝ))) * (((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1)) := by
    intro k hk
    have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    let u := uniformGrid a b n k
    let v := uniformGrid a b n (k + 1)
    have hlen : (nnvolume (Ioc u v)).toReal = ((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1) := by
      rw [TauCeti.nnvolume_Ioc, ENNReal.coe_toReal, uniformGrid_sub]
      simp
    have hconst : ∫ _ in Ioc u v, F u ∂nnvolume =
        (((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1)) * F u := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hlen]
    have hsub : Ioc u v ⊆ Ioc a b :=
      Ioc_subset_Ioc (uniformGrid_zero a b n ▸ uniformGrid_mono a b n (Nat.zero_le k))
        (uniformGrid_le hab n hk_le)
    have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ F u) (Ioc u v) nnvolume :=
      integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; simp)
    rw [← hconst, ← integral_sub hconst_int (hF_int.mono_set hsub)]
    calc |∫ s in Ioc u v, (F u - F s) ∂nnvolume|
        ≤ ∫ s in Ioc u v, |F u - F s| ∂nnvolume := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc u v, (ε / (2 * ((b - a : ℝ≥0) : ℝ))) ∂nnvolume := by
          refine setIntegral_mono_on (hconst_int.sub (hF_int.mono_set hsub)).abs
            (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; simp))
            measurableSet_Ioc fun s hs ↦ ?_
          have hu_mem : u ∈ Icc a b := uniformGrid_mem_Icc hab n (Nat.le_of_succ_le hk_le)
          have hs_mem : s ∈ Icc a b := Ioc_subset_Icc_self (hsub hs)
          have hds : dist u s < δ := by
            have h1 : (u : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1.le
            have h2 : (s : ℝ) ≤ (v : ℝ) := by exact_mod_cast hs.2
            have h3 : (v : ℝ) - (u : ℝ) = ((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1) := by
              have := congrArg (NNReal.toReal) (uniformGrid_sub (a := a) (b := b) n k)
              rw [NNReal.coe_sub (uniformGrid_mono a b n (Nat.le_succ k))] at this
              simpa [u, v] using this
            change |(u : ℝ) - (s : ℝ)| < δ
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
            linarith
          simpa [Real.dist_eq] using (hδ_spec u hu_mem s hs_mem hds).le
      _ = (ε / (2 * ((b - a : ℝ≥0) : ℝ))) * (((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1)) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, hlen, mul_comm]
  calc |∑ k ∈ Finset.range (n + 1),
          ((((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1)) * F (uniformGrid a b n k) -
            ∫ s in Ioc (uniformGrid a b n k) (uniformGrid a b n (k + 1)), F s ∂nnvolume)|
      ≤ ∑ k ∈ Finset.range (n + 1),
          |(((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1)) * F (uniformGrid a b n k) -
            ∫ s in Ioc (uniformGrid a b n k) (uniformGrid a b n (k + 1)), F s ∂nnvolume| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (n + 1),
          ((ε / (2 * ((b - a : ℝ≥0) : ℝ))) * (((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1))) :=
        Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [h1]; field_simp
    _ < ε := half_lt_self hε

/-- Strong measurability of `ω ↦ ∫ s in Ioc a b, F s ω ∂nnvolume` on an arbitrary σ-algebra `m`
whenever `F s` is `m`-strongly measurable for all `s ∈ [a, b]` and `s ↦ F s ω` is continuous on
`[a, b]` for every `ω`. -/
theorem stronglyMeasurable_integral_Ioc_nnvolume {Ω : Type*} {m : MeasurableSpace Ω}
    {F : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} (hab : a ≤ b)
    (hmeas : ∀ s ∈ Icc a b, StronglyMeasurable[m] (F s))
    (hcont : ∀ ω, ContinuousOn (fun s ↦ F s ω) (Icc a b)) :
    StronglyMeasurable[m] (fun ω ↦ ∫ s in Ioc a b, F s ω ∂nnvolume) := by
  let S : ℕ → Ω → ℝ := fun n ω ↦
    (((b - a : ℝ≥0) : ℝ) / ((n : ℝ) + 1)) *
      ∑ k ∈ Finset.range (n + 1), F (uniformGrid a b n k) ω
  have hS_meas : ∀ n, StronglyMeasurable[m] (S n) := fun n ↦
    stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      hmeas _ (uniformGrid_mem_Icc hab n (Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        |>.trans (Nat.le_succ n))))
  exact stronglyMeasurable_of_tendsto atTop hS_meas
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_riemannSum_Ioc_nnvolume hab (hcont ω))

private lemma tendsto_floor_div_self (r : ℝ) :
    Tendsto (fun n : ℕ ↦ ((⌊((n : ℝ) + 1) * r⌋ : ℤ) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 r) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have h1 : ((⌊((n : ℝ) + 1) * r⌋ : ℤ) : ℝ) ≤ ((n : ℝ) + 1) * r := Int.floor_le _
  have h2 : ((n : ℝ) + 1) * r < ((⌊((n : ℝ) + 1) * r⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiv : ((⌊((n : ℝ) + 1) * r⌋ : ℤ) : ℝ) / ((n : ℝ) + 1) - r =
      (((⌊((n : ℝ) + 1) * r⌋ : ℤ) : ℝ) - ((n : ℝ) + 1) * r) / ((n : ℝ) + 1) := by
    field_simp
  have habs : |((⌊((n : ℝ) + 1) * r⌋ : ℤ) : ℝ) / ((n : ℝ) + 1) - r| ≤ 1 / ((n : ℝ) + 1) := by
    rw [hdiv, abs_div, abs_of_pos hm]
    refine div_le_div_of_nonneg_right ?_ hm.le
    rw [abs_le]; constructor <;> linarith
  have hlt : 1 / ((n : ℝ) + 1) < ε := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1' : 1 / ε < (n : ℝ) + 1 := by linarith
    exact (div_lt_iff₀ hm).mpr (by have := (div_lt_iff₀ hε).mp h1'; linarith)
  exact lt_of_le_of_lt habs hlt

/-- Strong measurability of `ω ↦ ∫ x, ∫ y, g (x, y) * f x * h y ∂(X ω) ∂(X ω)` on an arbitrary
σ-algebra `m`, via pointwise dyadic-cube approximation of the bounded continuous kernel `g`. -/
theorem stronglyMeasurable_double_integral {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {X : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX_fin : ∀ ω, IsFiniteMeasure (X ω))
    (hX_meas : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      StronglyMeasurable[m] (fun ω ↦ ∫ x, f x ∂(X ω)))
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ C, ∀ p, |g p| ≤ C)
    {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) :
    StronglyMeasurable[m]
      (fun ω ↦ ∫ x, (∫ y, g (x, y) * f x * h y ∂(X ω)) ∂(X ω)) := by
  rcases hg_bdd with ⟨Cg, hCg⟩
  rcases hf_bdd with ⟨Cf, hCf⟩
  rcases hh_bdd with ⟨Ch, hCh⟩
  let Cg' : ℝ := max Cg 0
  let Cf' : ℝ := max Cf 0
  let Ch' : ℝ := max Ch 0
  let I : ℕ → Finset (Fin d → ℤ) := fun n ↦
    Fintype.piFinset fun _ : Fin d ↦
      Finset.Ico (-(((n + 1) ^ 2 : ℕ) : ℤ)) (((n + 1) ^ 2 : ℕ) : ℤ)
  let Q : ℕ → (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun n k ↦
    {x | ∀ i : Fin d, (k i : ℝ) / ((n : ℝ) + 1) ≤ x i ∧ x i < ((k i : ℝ) + 1) / ((n : ℝ) + 1)}
  let c : ℕ → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun n k ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (k i : ℝ) / ((n : ℝ) + 1))
  have hQ_meas : ∀ n k, MeasurableSet (Q n k) := fun n k ↦ by
    have hQeq : Q n k = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) |
        (k i : ℝ) / ((n : ℝ) + 1) ≤ x i ∧ x i < ((k i : ℝ) + 1) / ((n : ℝ) + 1)} := by
      ext x; simp [Q]
    rw [hQeq]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
      (EuclideanSpace.proj i).continuous.measurable
    exact (measurableSet_le measurable_const hcoord).inter
      (measurableSet_lt hcoord measurable_const)
  let gn : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun n p ↦
    ∑ k ∈ I n, ∑ l ∈ I n, g (c n k, c n l) *
      (Q n k).indicator (fun _ ↦ (1 : ℝ)) p.1 * (Q n l).indicator (fun _ ↦ (1 : ℝ)) p.2
  have hQ_disj : ∀ n k₁ k₂ x, x ∈ Q n k₁ → x ∈ Q n k₂ → k₁ = k₂ := by
    intro n k₁ k₂ x h1 h2
    have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    ext i
    have h1i : (k₁ i : ℝ) ≤ ((n : ℝ) + 1) * x i ∧ ((n : ℝ) + 1) * x i < (k₁ i : ℝ) + 1 :=
      ⟨by have := (div_le_iff₀ hm).mp (h1 i).1; linarith,
       by have := (lt_div_iff₀ hm).mp (h1 i).2; linarith⟩
    have h2i : (k₂ i : ℝ) ≤ ((n : ℝ) + 1) * x i ∧ ((n : ℝ) + 1) * x i < (k₂ i : ℝ) + 1 :=
      ⟨by have := (div_le_iff₀ hm).mp (h2 i).1; linarith,
       by have := (lt_div_iff₀ hm).mp (h2 i).2; linarith⟩
    exact (Int.floor_eq_iff.mpr h1i).symm.trans (Int.floor_eq_iff.mpr h2i)
  have hgn_bdd : ∀ n p, |gn n p| ≤ Cg' := by
    intro n ⟨x, y⟩
    by_cases hex : ∃ k ∈ I n, ∃ l ∈ I n, x ∈ Q n k ∧ y ∈ Q n l
    · rcases hex with ⟨k₀, hk₀, l₀, hl₀, hxk₀, hyl₀⟩
      have hsum : gn n (x, y) = g (c n k₀, c n l₀) := by
        dsimp only [gn]
        rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single l₀]
          · simp [Set.indicator_of_mem hxk₀, Set.indicator_of_mem hyl₀]
          · intro l _ hlne
            have hnot : y ∉ Q n l := fun hyl ↦ hlne (hQ_disj n l l₀ y hyl hyl₀)
            simp [hnot]
          · intro h; exact (h hl₀).elim
        · intro k _ hkne
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hnot : x ∉ Q n k := fun hxk ↦ hkne (hQ_disj n k k₀ x hxk hxk₀)
          simp [hnot]
        · intro h; exact (h hk₀).elim
      rw [hsum]
      exact (hCg _).trans (le_max_left _ _)
    · push Not at hex
      have h0 : gn n (x, y) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ ?_
        by_cases hxk : x ∈ Q n k
        · have hnot : y ∉ Q n l := hex k hk l hl hxk
          simp [hnot]
        · simp [hxk]
      rw [h0, abs_zero]; exact le_max_right _ _
  have hgn_lim : ∀ p, Tendsto (fun n ↦ gn n p) atTop (𝓝 (g p)) := by
    intro ⟨x, y⟩
    have hc_tendsto : ∀ z : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n : ℕ ↦ c n (fun i ↦ ⌊((n : ℝ) + 1) * z i⌋)) atTop (𝓝 z) := by
      intro z
      have h1 : Tendsto (fun n : ℕ ↦ fun i : Fin d ↦
          ((⌊((n : ℝ) + 1) * z i⌋ : ℤ) : ℝ) / ((n : ℝ) + 1)) atTop
          (𝓝 (EuclideanSpace.equiv (Fin d) ℝ z)) :=
        tendsto_pi_nhds.mpr fun i ↦ tendsto_floor_div_self (z i)
      have h2 := ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto
        (EuclideanSpace.equiv (Fin d) ℝ z)).comp h1
      simpa only [c, Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using h2
    have hcomp := (hg_cont.tendsto (x, y)).comp ((hc_tendsto x).prodMk_nhds (hc_tendsto y))
    obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
    refine hcomp.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let k₀ : Fin d → ℤ := fun i ↦ ⌊((n : ℝ) + 1) * x i⌋
    let l₀ : Fin d → ℤ := fun i ↦ ⌊((n : ℝ) + 1) * y i⌋
    have hxk₀ : x ∈ Q n k₀ := fun i ↦
      ⟨(div_le_iff₀ hm).mpr (by have := Int.floor_le (((n : ℝ) + 1) * x i); linarith),
       (lt_div_iff₀ hm).mpr (by have := Int.lt_floor_add_one (((n : ℝ) + 1) * x i); linarith)⟩
    have hyl₀ : y ∈ Q n l₀ := fun i ↦
      ⟨(div_le_iff₀ hm).mpr (by have := Int.floor_le (((n : ℝ) + 1) * y i); linarith),
       (lt_div_iff₀ hm).mpr (by have := Int.lt_floor_add_one (((n : ℝ) + 1) * y i); linarith)⟩
    have hmem_I : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ max ‖x‖ ‖y‖ →
        (fun i ↦ ⌊((n : ℝ) + 1) * z i⌋) ∈ I n := by
      intro z hz
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Ico]
      have hzi : |z i| < (n : ℝ) + 1 := by
        have h1 : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
        have h3 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hlo : ((-(((n + 1) ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((n : ℝ) + 1) * z i := by
        push_cast; nlinarith [(abs_lt.mp hzi).1]
      have hhi : ((n : ℝ) + 1) * z i < ((((n + 1) ^ 2 : ℕ) : ℤ) : ℝ) := by
        push_cast; nlinarith [(abs_lt.mp hzi).2]
      exact ⟨Int.le_floor.mpr hlo, Int.floor_lt.mpr hhi⟩
    have hk₀_mem : k₀ ∈ I n := hmem_I x (le_max_left _ _)
    have hl₀_mem : l₀ ∈ I n := hmem_I y (le_max_right _ _)
    dsimp only [Function.comp_apply, gn]
    rw [Finset.sum_eq_single k₀]
    · rw [Finset.sum_eq_single l₀]
      · simp [Set.indicator_of_mem hxk₀, Set.indicator_of_mem hyl₀, k₀, l₀]
      · intro l _ hlne
        have hnot : y ∉ Q n l := fun hyl ↦ hlne (hQ_disj n l l₀ y hyl hyl₀)
        simp [hnot]
      · intro h; exact (h hl₀_mem).elim
    · intro k _ hkne
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hnot : x ∉ Q n k := fun hxk ↦ hkne (hQ_disj n k k₀ x hxk hxk₀)
      simp [hnot]
    · intro h; exact (h hk₀_mem).elim
  let S : ℕ → Ω → ℝ := fun n ω ↦
    ∑ k ∈ I n, ∑ l ∈ I n, g (c n k, c n l) *
      (∫ x, (Q n k).indicator f x ∂(X ω)) * (∫ y, (Q n l).indicator h y ∂(X ω))
  have hS_meas : ∀ n, StronglyMeasurable[m] (S n) := fun n ↦
    Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
      Finset.stronglyMeasurable_fun_sum _ fun l _ ↦
        (stronglyMeasurable_const.mul (hX_meas _ (hf_meas.indicator (hQ_meas n k))
          ⟨Cf', fun x ↦ by
            by_cases hx : x ∈ Q n k <;>
              simp [hx, Cf', (hCf x).trans (le_max_left _ _)]⟩)).mul
          (hX_meas _ (hh_meas.indicator (hQ_meas n l))
          ⟨Ch', fun y ↦ by
            by_cases hy : y ∈ Q n l <;>
              simp [hy, Ch', (hCh y).trans (le_max_left _ _)]⟩)
  have hS_eq : ∀ n ω, S n ω = ∫ x, (∫ y, gn n (x, y) * f x * h y ∂(X ω)) ∂(X ω) := by
    intro n ω
    have : IsFiniteMeasure (X ω) := hX_fin ω
    have hint_f : ∀ k, Integrable ((Q n k).indicator f) (X ω) := fun k ↦
      Integrable.of_bound (hf_meas.indicator (hQ_meas n k)).aestronglyMeasurable Cf'
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Q n k <;>
            simp [hx, Real.norm_eq_abs, Cf', (hCf x).trans (le_max_left _ _)])
    have hint_h : ∀ l, Integrable ((Q n l).indicator h) (X ω) := fun l ↦
      Integrable.of_bound (hh_meas.indicator (hQ_meas n l)).aestronglyMeasurable Ch'
        (Eventually.of_forall fun y ↦ by
          by_cases hy : y ∈ Q n l <;>
            simp [hy, Real.norm_eq_abs, Ch', (hCh y).trans (le_max_left _ _)])
    have hinner : ∀ x, ∫ y, gn n (x, y) * f x * h y ∂(X ω) =
        ∑ k ∈ I n, ∑ l ∈ I n,
          (g (c n k, c n l) * (Q n k).indicator f x) * (∫ y, (Q n l).indicator h y ∂(X ω)) := by
      intro x
      have heq : (fun y ↦ gn n (x, y) * f x * h y) =
          fun y ↦ ∑ k ∈ I n, ∑ l ∈ I n,
            (g (c n k, c n l) * (Q n k).indicator f x) * (Q n l).indicator h y := by
        ext y
        simp only [gn, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hxk : x ∈ Q n k <;> by_cases hyl : y ∈ Q n l <;> simp [hxk, hyl]
      rw [heq, integral_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ (hint_h l).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ (hint_h l).const_mul _]
      exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
    simp_rw [hinner]
    rw [integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ ((hint_f k).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ ((hint_f k).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_mul_const, integral_const_mul, mul_assoc]
  have hS_lim : ∀ ω, Tendsto (fun n ↦ S n ω) atTop
      (𝓝 (∫ x, (∫ y, g (x, y) * f x * h y ∂(X ω)) ∂(X ω))) := by
    intro ω
    have : IsFiniteMeasure (X ω) := hX_fin ω
    simp_rw [hS_eq]
    have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
      Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
        (measurable_const.mul ((measurable_const.indicator (hQ_meas n k)).comp measurable_fst)).mul
          ((measurable_const.indicator (hQ_meas n l)).comp measurable_snd)
    have hprod_eq : ∀ n, ∫ x, (∫ y, gn n (x, y) * f x * h y ∂(X ω)) ∂(X ω) =
        ∫ p, gn n p * f p.1 * h p.2 ∂((X ω).prod (X ω)) := fun n ↦
      (integral_prod (fun p ↦ gn n p * f p.1 * h p.2)
        (Integrable.of_bound
          (((hgn_meas n).mul (hf_meas.comp measurable_fst)).mul
            (hh_meas.comp measurable_snd)).aestronglyMeasurable
          (Cg' * Cf' * Ch') (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hgn_bdd n p) ((hCf p.1).trans (le_max_left _ _))
              (abs_nonneg _) (le_max_right _ _)) ((hCh p.2).trans (le_max_left _ _))
              (abs_nonneg _) (by positivity)))).symm
    have hprod_lim : ∫ x, (∫ y, g (x, y) * f x * h y ∂(X ω)) ∂(X ω) =
        ∫ p, g p * f p.1 * h p.2 ∂((X ω).prod (X ω)) :=
      (integral_prod (fun p ↦ g p * f p.1 * h p.2)
        (Integrable.of_bound
          (((hg_cont.measurable).mul (hf_meas.comp measurable_fst)).mul
            (hh_meas.comp measurable_snd)).aestronglyMeasurable
          (Cg' * Cf' * Ch') (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul ((hCg p).trans (le_max_left _ _))
              ((hCf p.1).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
              ((hCh p.2).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)))).symm
    simp_rw [hprod_eq, hprod_lim]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cg' * Cf' * Ch')
      (fun n ↦ (((hgn_meas n).mul (hf_meas.comp measurable_fst)).mul
        (hh_meas.comp measurable_snd)).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hgn_bdd n p) ((hCf p.1).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)) ((hCh p.2).trans (le_max_left _ _))
          (abs_nonneg _) (by positivity))
      (Eventually.of_forall fun p ↦ ((hgn_lim p).mul_const (f p.1)).mul_const (h p.2))
  exact stronglyMeasurable_of_tendsto atTop hS_meas (tendsto_pi_nhds.mpr hS_lim)

/-- Symmetry of the double integral against a finite measure for a symmetric bounded continuous
kernel `g`. -/
theorem double_integral_symm {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ C, ∀ p, |g p| ≤ C)
    (hg_symm : ∀ x y, g (x, y) = g (y, x))
    {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) :
    ∫ x, (∫ y, g (x, y) * f x * h y ∂ν) ∂ν = ∫ x, (∫ y, g (x, y) * h x * f y ∂ν) ∂ν := by
  rcases hg_bdd with ⟨Cg, hCg⟩
  rcases hf_bdd with ⟨Cf, hCf⟩
  rcases hh_bdd with ⟨Ch, hCh⟩
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p * f p.1 * h p.2) (ν.prod ν) :=
    Integrable.of_bound
      (((hg_cont.measurable).mul (hf_meas.comp measurable_fst)).mul
        (hh_meas.comp measurable_snd)).aestronglyMeasurable
      (max Cg 0 * max Cf 0 * max Ch 0) (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul ((hCg p).trans (le_max_left _ _))
          ((hCf p.1).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
          ((hCh p.2).trans (le_max_left _ _)) (abs_nonneg _) (by positivity))
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [hg_symm x y]; ring

end RiemannAndMeasurability

end ProbabilityTheory
