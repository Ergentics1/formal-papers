/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Analysis.PDE.FirstOrderElliptic.JetCalculus
import PaperLib.Analysis.PDE.FirstOrderElliptic.SeparatelyConvex

/-!
# Kirchheim--Kristensen $L^1$-Estimate Factorization Theorem

This module proves the Kirchheim--Kristensen $L^1$-estimate factorization theorem under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): for locally integrable $k$-th order
homogeneous variable-coefficient linear differential operators $A_1(D)$ and $A_2(D)$ between
finite-dimensional real normed spaces over $\mathbb{R}^n$, a uniform global $L^1(\mathbb{R}^n)$
domination estimate holds on smooth compactly supported test fields if and only if the operator
coefficients factor almost everywhere through an $L^\infty$ multiplier field.

Building on `PaperLib.Analysis.PDE.FirstOrderElliptic.SeparatelyConvex` and
`PaperLib.Analysis.PDE.FirstOrderElliptic.JetCalculus`, this file establishes:

1. **Constant-coefficient $k$-th order quasiconvexification**: for constant operators in dimension
   $n \ge 1$, the $k$-quasiconvex envelope $Q_k f$ of $M \mapsto c\|L_1 M\| - \|L_2 M\|$ is
   Lipschitz, even, positively $1$-homogeneous, and midpoint-convex along every rank-one tensor
   $\xi^{\otimes k} \otimes v$. Invoking `PaperLib.nonneg_of_even_separately_convex_posHom` on a
   rank-one basis yields $\|L_2 M\| \le c\|L_1 M\|$ everywhere.
2. **Variable-coefficient Lebesgue-point blow-up**: freezing locally integrable coefficients at
   simultaneous Lebesgue points reduces the variable-coefficient $L^1$ estimate to the
   constant-coefficient pointwise norm bound a.e., after which
   `PaperLib.exists_measurable_bounded_factorization_of_ae_norm_le` yields the $L^\infty$
   factorization field.

## Main results

* `PaperLib.const_kthOrder_norm_le_of_l1_estimate`
* `PaperLib.kirchheim_kristensen_l1_factorization`

## References

* B. Kirchheim and J. Kristensen, *On Rank One Convex Functions that are Homogeneous of Degree
  One*, Arch. Ration. Mech. Anal. **221** (2016), no. 1, 527--558, Theorem 1.3,
  doi:10.1007/s00205-016-0967-1.
* D. Ornstein, *A non-inequality for differential operators in the $L_1$ norm*, Arch. Ration.
  Mech. Anal. **11** (1962), no. 1, 40--49, doi:10.1007/bf00253928.

## Tags

Kirchheim--Kristensen, Ornstein non-inequality, rank-one convexity, $L^1$ estimate, factorization
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real Topology

namespace PaperLib

open FirstOrderElliptic

/-! ### Section 1: Constant-Coefficient $k$-th Order Quasiconvexification -/

section ConstantCoefficient

/-- Smooth compactly supported test field supported inside the open unit cube `(0, 1)ⁿ`. -/
private def IsTestOnCube {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : EuclideanSpace ℝ (Fin n) → V) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ unitCube n

/-- The `k`-th order partial derivative jet `α ↦ ∂^α φ(x)` indexed by multi-indices of order `k`. -/
private def kthJet {n k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) :
    {α : Fin n → ℕ // ∑ i, α i = k} → V :=
  fun α ↦ seqDeriv (multiIndexList α.1) φ x

private theorem isTestOnCube_zero {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsTestOnCube (0 : EuclideanSpace ℝ (Fin n) → V) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private theorem isTestOnCube_add {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ ψ : EuclideanSpace ℝ (Fin n) → V} (hφ : IsTestOnCube φ) (hψ : IsTestOnCube ψ) :
    IsTestOnCube (fun x ↦ φ x + ψ x) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

private theorem isTestOnCube_smul {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ℝ) {φ : EuclideanSpace ℝ (Fin n) → V} (hφ : IsTestOnCube φ) :
    IsTestOnCube (fun x ↦ c • φ x) :=
  ⟨contDiff_const.smul hφ.1, hφ.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ ↦ c) φ).trans hφ.2.2⟩

private theorem isTestOnCube_finset_sum {n : ℕ} {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (s : Finset ι)
    {φ : ι → EuclideanSpace ℝ (Fin n) → V} (hφ : ∀ j ∈ s, IsTestOnCube (φ j)) :
    IsTestOnCube (fun x ↦ ∑ j ∈ s, φ j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change IsTestOnCube (0 : EuclideanSpace ℝ (Fin n) → V)
    exact isTestOnCube_zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isTestOnCube_add (hφ a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj))

private theorem kthJet_eq_zero_of_notMem_unitCube {n k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : EuclideanSpace ℝ (Fin n) → V} (hφ : IsTestOnCube φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ unitCube n) :
    kthJet (k := k) φ x = 0 := by
  ext α
  have hnot : x ∉ tsupport (seqDeriv (multiIndexList α.1) φ) :=
    fun h ↦ hx (hφ.2.2 (tsupport_seqDeriv_subset _ _ h))
  change seqDeriv (multiIndexList α.1) φ x = 0
  exact image_eq_zero_of_notMem_tsupport hnot

private theorem continuous_kthJet {n k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : EuclideanSpace ℝ (Fin n) → V} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (kthJet (k := k) φ) :=
  continuous_pi fun α ↦ (contDiff_seqDeriv (multiIndexList α.1) hφ).continuous

/-- The `k`-th order quasiconvex envelope of `f` over smooth test fields on `(0, 1)^n`. -/
private def quasiconvexEnv {n k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ({α : Fin n → ℕ // ∑ i, α i = k} → V) → ℝ)
    (M : {α : Fin n → ℕ // ∑ i, α i = k} → V) : ℝ :=
  sInf {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin n) → V,
    IsTestOnCube φ ∧ r = ∫ x in unitCube n, f (M + kthJet (k := k) φ x)}

private theorem continuous_of_lip {E : Type*} [SeminormedAddCommGroup E]
    {g : E → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hLip : ∀ x y : E, |g x - g y| ≤ L * ‖x - y‖) :
    Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hy
  calc |g y - g x| ≤ L * ‖y - x‖ := hLip y x
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL0
    _ < (L + 1) * (ε / (L + 1)) := by
        have : 0 < ε / (L + 1) := by positivity
        nlinarith
    _ = ε := by field_simp [show L + 1 ≠ 0 by linarith]

private theorem integrableOn_unitCube_of_continuous {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) : IntegrableOn g (unitCube n) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBox n 0 1)).mono_set fun _ hx ↦
    mem_closedBox.mpr fun i ↦ ⟨(mem_unitCube.mp hx i).1.le, (mem_unitCube.mp hx i).2.le⟩

/-- Grid-cube tiling sub-averaging property of the `k`-th order quasiconvex envelope
`quasiconvexEnv f`. -/
private theorem quasiconvexEnv_subavg {n' k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype {α : Fin (n' + 1) → ℕ // ∑ i, α i = k}]
    {f : ({α : Fin (n' + 1) → ℕ // ∑ i, α i = k} → V) → ℝ}
    {Lf : ℝ} (hLf0 : 0 ≤ Lf)
    (hf_Lip : ∀ M₁ M₂, |f M₁ - f M₂| ≤ Lf * ‖M₁ - M₂‖)
    (hf_est : ∀ φ : EuclideanSpace ℝ (Fin (n' + 1)) → V, IsTestOnCube φ →
      0 ≤ ∫ x in unitCube (n' + 1), f (kthJet (k := k) φ x))
    (hQ_Lip : ∀ M₁ M₂, |quasiconvexEnv f M₁ - quasiconvexEnv f M₂| ≤ Lf * ‖M₁ - M₂‖)
    (M : {α : Fin (n' + 1) → ℕ // ∑ i, α i = k} → V)
    {φ : EuclideanSpace ℝ (Fin (n' + 1)) → V} (hφ : IsTestOnCube φ) :
    quasiconvexEnv f M ≤
      ∫ x in unitCube (n' + 1), quasiconvexEnv f (M + kthJet (k := k) φ x) := by
  let I := {α : Fin (n' + 1) → ℕ // ∑ i, α i = k}
  let Q := quasiconvexEnv f
  have hf_cont : Continuous f := continuous_of_lip hLf0 hf_Lip
  have hQ_cont : Continuous Q := continuous_of_lip hLf0 hQ_Lip
  have hQ_intOn (A : I → V) {ψ : EuclideanSpace ℝ (Fin (n' + 1)) → V} (hψ : IsTestOnCube ψ) :
      IntegrableOn (fun x ↦ f (A + kthJet (k := k) ψ x)) (unitCube (n' + 1)) volume :=
    integrableOn_unitCube_of_continuous
      (hf_cont.comp (continuous_const.add (continuous_kthJet hψ.1)))
  have hS_ne (A : I → V) :
      ({r : ℝ | ∃ ψ : EuclideanSpace ℝ (Fin (n' + 1)) → V,
        IsTestOnCube ψ ∧ r = ∫ x in unitCube (n' + 1), f (A + kthJet (k := k) ψ x)}).Nonempty :=
    ⟨_, 0, isTestOnCube_zero, rfl⟩
  have hS_bdd (A : I → V) :
      BddBelow {r : ℝ | ∃ ψ : EuclideanSpace ℝ (Fin (n' + 1)) → V,
        IsTestOnCube ψ ∧ r = ∫ x in unitCube (n' + 1), f (A + kthJet (k := k) ψ x)} := by
    refine ⟨-Lf * ‖A‖, ?_⟩
    rintro r ⟨ψ, hψ, rfl⟩
    have h0 : IntegrableOn (fun x ↦ f (kthJet (k := k) ψ x)) (unitCube (n' + 1)) volume := by
      simpa only [zero_add] using hQ_intOn 0 hψ
    have hc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n' + 1)) ↦ Lf * ‖A‖)
        (unitCube (n' + 1)) volume :=
      integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    have hle : (∫ x in unitCube (n' + 1), (f (kthJet (k := k) ψ x) - Lf * ‖A‖)) ≤
        ∫ x in unitCube (n' + 1), f (A + kthJet (k := k) ψ x) :=
      setIntegral_mono_on (h0.sub hc) (hQ_intOn A hψ)
        (isOpen_unitCube (n' + 1)).measurableSet fun x _ ↦ by
          have hlip := hf_Lip (A + kthJet (k := k) ψ x) (kthJet (k := k) ψ x)
          rw [add_sub_cancel_right] at hlip
          linarith [(abs_le.mp hlip).1]
    have hsub_eq : (∫ x in unitCube (n' + 1), (f (kthJet (k := k) ψ x) - Lf * ‖A‖)) =
        (∫ x in unitCube (n' + 1), f (kthJet (k := k) ψ x)) - Lf * ‖A‖ := by
      rw [integral_sub h0 hc, setIntegral_const, smul_eq_mul, Measure.real, volume_unitCube,
        ENNReal.toReal_one, one_mul]
    rw [hsub_eq] at hle
    linarith [hf_est ψ hψ]
  have hQ_le_int (A : I → V) {ψ : EuclideanSpace ℝ (Fin (n' + 1)) → V} (hψ : IsTestOnCube ψ) :
      Q A ≤ ∫ x in unitCube (n' + 1), f (A + kthJet (k := k) ψ x) :=
    csInf_le (hS_bdd A) ⟨ψ, hψ, rfl⟩
  have hQφ_cont : Continuous (fun x ↦ Q (M + kthJet (k := k) φ x)) :=
    hQ_cont.comp (continuous_const.add (continuous_kthJet hφ.1))
  have hQφ_int : IntegrableOn (fun x ↦ Q (M + kthJet (k := k) φ x)) (unitCube (n' + 1)) volume :=
    integrableOn_unitCube_of_continuous hQφ_cont
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have huc_jet : UniformContinuousOn (kthJet (k := k) φ) (closedBox (n' + 1) 0 1) :=
    (isCompact_closedBox (n' + 1) 0 1).uniformContinuousOn_of_continuous
      (continuous_kthJet hφ.1).continuousOn
  have huc_Q : UniformContinuousOn (fun x ↦ Q (M + kthJet (k := k) φ x))
      (closedBox (n' + 1) 0 1) :=
    (isCompact_closedBox (n' + 1) 0 1).uniformContinuousOn_of_continuous hQφ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_jet huc_Q
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := huc_jet ((ε / 3) / (Lf + 1)) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := huc_Q (ε / 3) (by positivity)
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (((n' + 1 : ℕ) : ℝ) / δ)
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have hpos : (0 : ℝ) < ((n' + 1 : ℕ) : ℝ) / δ := by positivity
    linarith [hm_gt]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let bp (p : Fin (n' + 1) → Fin m) : EuclideanSpace ℝ (Fin (n' + 1)) :=
    (EuclideanSpace.equiv (Fin (n' + 1)) ℝ).symm (fun i ↦ (p i : ℝ))
  let xp (p : Fin (n' + 1) → Fin m) : EuclideanSpace ℝ (Fin (n' + 1)) :=
    (EuclideanSpace.equiv (Fin (n' + 1)) ℝ).symm (fun i ↦ ((p i : ℝ) + 1 / 2) / (m : ℝ))
  have hxp_mem (p : Fin (n' + 1) → Fin m) : xp p ∈ subCube m p := mem_subCube.mpr fun i ↦ by
    have hval : xp p i = ((p i : ℝ) + 1 / 2) / (m : ℝ) := rfl
    rw [hval, mem_Ioo]
    exact ⟨(div_lt_div_iff_of_pos_right hm_pos).mpr (by linarith),
      (div_lt_div_iff_of_pos_right hm_pos).mpr (by linarith)⟩
  have hdist_sub (p : Fin (n' + 1) → Fin m) {x : EuclideanSpace ℝ (Fin (n' + 1))}
      (hx : x ∈ subCube m p) : dist x (xp p) < δ := by
    have hle : dist x (xp p) ≤ ((n' + 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [EuclideanSpace.dist_eq]
      have hterm (i : Fin (n' + 1)) : (x i - xp p i) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
        have habs : |x i - xp p i| ≤ 1 / (m : ℝ) := by
          have h1 := mem_subCube.mp hx i
          have h2 := mem_subCube.mp (hxp_mem p) i
          have hwid : ((p i : ℝ) + 1) / (m : ℝ) - (p i : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
            field_simp [hm_pos.ne']; ring
          rw [abs_le]
          exact ⟨by linarith [h1.1, h2.2, hwid], by linarith [h1.2, h2.1, hwid]⟩
        nlinarith [sq_abs (x i - xp p i), abs_nonneg (x i - xp p i)]
      have hsum : ∑ i : Fin (n' + 1), (x i - xp p i) ^ 2 ≤
          (((n' + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 := by
        calc ∑ i : Fin (n' + 1), (x i - xp p i) ^ 2
            ≤ ∑ _i : Fin (n' + 1), (1 / (m : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = ((n' + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) ^ 2 := by simp
          _ ≤ (((n' + 1 : ℕ) : ℝ) ^ 2) * (1 / (m : ℝ)) ^ 2 := by
              have hn1 : (1 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n'
              exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
          _ = (((n' + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 := by ring
      calc √(∑ i : Fin (n' + 1), dist (x i) (xp p i) ^ 2)
          = √(∑ i : Fin (n' + 1), (x i - xp p i) ^ 2) := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.dist_eq, sq_abs]
        _ ≤ √((((n' + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = ((n' + 1 : ℕ) : ℝ) / (m : ℝ) := Real.sqrt_sq (by positivity)
    exact lt_of_le_of_lt hle ((div_lt_iff₀ hm_pos).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hm_gt))
  have hex_psi (p : Fin (n' + 1) → Fin m) :
      ∃ ψ : EuclideanSpace ℝ (Fin (n' + 1)) → V, IsTestOnCube ψ ∧
        (∫ y in unitCube (n' + 1), f (M + kthJet (k := k) φ (xp p) + kthJet (k := k) ψ y)) ≤
          Q (M + kthJet (k := k) φ (xp p)) + ε / 3 := by
    have hlt : Q (M + kthJet (k := k) φ (xp p)) <
        Q (M + kthJet (k := k) φ (xp p)) + ε / 3 := by linarith
    obtain ⟨r, ⟨ψ, hψ, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (hS_ne _) hlt
    exact ⟨ψ, hψ, hr.le⟩
  choose ψ hψ_test hψ_opt using hex_psi
  let piece (p : Fin (n' + 1) → Fin m) (x : EuclideanSpace ℝ (Fin (n' + 1))) : V :=
    ((m : ℝ)⁻¹ ^ k) • ψ p ((m : ℝ) • x - bp p)
  have hpiece_cd (p : Fin (n' + 1) → Fin m) : ContDiff ℝ ∞ (piece p) := by
    have haff : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (n' + 1)) ↦ (m : ℝ) • x - bp p) :=
      (((m : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n' + 1)))).contDiff).sub
        contDiff_const
    exact contDiff_const.smul ((hψ_test p).1.comp haff)
  have hpiece_supp (p : Fin (n' + 1) → Fin m) : tsupport (piece p) ⊆ subCube m p := by
    have hsub1 : tsupport (piece p) ⊆ tsupport (fun x ↦ ψ p ((m : ℝ) • x - bp p)) :=
      tsupport_smul_subset_right _ _
    have haff_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (n' + 1)) ↦ (m : ℝ) • x - bp p) :=
      by fun_prop
    have hsub2 : tsupport (fun x ↦ ψ p ((m : ℝ) • x - bp p)) ⊆
        (fun x ↦ (m : ℝ) • x - bp p) ⁻¹' tsupport (ψ p) :=
      tsupport_comp_subset_preimage (ψ p) haff_cont
    refine (hsub1.trans hsub2).trans fun x hx ↦ mem_subCube.mpr fun i ↦ ?_
    have hu : (m : ℝ) • x - bp p ∈ unitCube (n' + 1) := (hψ_test p).2.2 hx
    have hcoord : ((m : ℝ) • x - bp p) i = (m : ℝ) * x i - (p i : ℝ) := by simp [bp]
    have ⟨h1, h2⟩ := mem_unitCube.mp hu i
    rw [hcoord] at h1 h2
    exact ⟨(div_lt_iff₀ hm_pos).mpr (by linarith), (lt_div_iff₀ hm_pos).mpr (by linarith)⟩
  have hpiece_test (p : Fin (n' + 1) → Fin m) : IsTestOnCube (piece p) := by
    refine ⟨hpiece_cd p, ?_, (hpiece_supp p).trans (subCube_subset_unitCube hm1 p)⟩
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox (n' + 1) 0 1)
      (subset_closure.trans ((hpiece_supp p).trans
        ((subCube_subset_unitCube hm1 p).trans fun x hx ↦ mem_closedBox.mpr fun i ↦
          ⟨(mem_unitCube.mp hx i).1.le, (mem_unitCube.mp hx i).2.le⟩)))
  let Φ : EuclideanSpace ℝ (Fin (n' + 1)) → V := fun x ↦ ∑ p : Fin (n' + 1) → Fin m, piece p x
  have hΦ_test : IsTestOnCube Φ := isTestOnCube_finset_sum Finset.univ fun p _ ↦ hpiece_test p
  have hΦ_jet_sub (p : Fin (n' + 1) → Fin m) {x : EuclideanSpace ℝ (Fin (n' + 1))}
      (hx : x ∈ subCube m p) :
      kthJet (k := k) Φ x = kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p) := by
    have hev : Φ =ᶠ[𝓝 x] piece p := by
      filter_upwards [(isOpen_subCube m p).mem_nhds hx] with y hy
      dsimp only [Φ]
      rw [Finset.sum_eq_single p]
      · intro q _ hqp
        have hnot : y ∉ tsupport (piece q) := fun h ↦
          Set.disjoint_left.mp (pairwise_disjoint_subCube hqp) (hpiece_supp q h) hy
        exact image_eq_zero_of_notMem_tsupport hnot
      · intro h; exact absurd (Finset.mem_univ p) h
    ext α
    have hloc := (seqDeriv_congr_nhds (multiIndexList α.1) hev).self_of_nhds
    simp only [kthJet, hloc]
    have hcomp := seqDeriv_comp_smul_add (multiIndexList α.1) (hψ_test p).1 (m : ℝ) (-bp p)
    have haff_cd : ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin (n' + 1)) ↦ (m : ℝ) • z + (-bp p)) :=
      (((m : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n' + 1)))).contDiff).add
        contDiff_const
    have hcomp_cd : ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin (n' + 1)) ↦ ψ p ((m : ℝ) • z + (-bp p))) :=
      (hψ_test p).1.comp haff_cd
    have hsm := seqDeriv_smul (multiIndexList α.1) ((m : ℝ)⁻¹ ^ k) hcomp_cd
    have hpeq : piece p = fun y ↦ ((m : ℝ)⁻¹ ^ k) • (fun z ↦ ψ p ((m : ℝ) • z + (-bp p))) y := by
      ext y; simp [piece, sub_eq_add_neg]
    rw [hpeq]
    have h1 := congrFun hsm x
    have h2 := congrFun hcomp x
    rw [h1, h2, length_multiIndexList, α.2, smul_smul, ← mul_pow, inv_mul_cancel₀ hm_pos.ne',
      one_pow, one_smul, ← sub_eq_add_neg]
  have hsplit_union {F : EuclideanSpace ℝ (Fin (n' + 1)) → ℝ}
      (hF : IntegrableOn F (unitCube (n' + 1)) volume) :
      (∫ x in unitCube (n' + 1), F x) =
        ∑ p : Fin (n' + 1) → Fin m, ∫ x in subCube m p, F x := by
    have hU_sub : (⋃ p : Fin (n' + 1) → Fin m, subCube m p) ⊆ unitCube (n' + 1) :=
      iUnion_subset fun p ↦ subCube_subset_unitCube hm1 p
    have hae : (unitCube (n' + 1) : Set (EuclideanSpace ℝ (Fin (n' + 1)))) =ᵐ[volume]
        ⋃ p : Fin (n' + 1) → Fin m, subCube m p :=
      ae_eq_set.mpr ⟨volume_unitCube_diff_iUnion_subCube hm1,
        by rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]⟩
    rw [setIntegral_congr_set hae]
    have hfin_u : (⋃ p : Fin (n' + 1) → Fin m, subCube m p) =
        ⋃ p ∈ (Finset.univ : Finset (Fin (n' + 1) → Fin m)), subCube m p := by simp
    rw [hfin_u, integral_biUnion_finset Finset.univ
      (fun p _ ↦ (isOpen_subCube m p).measurableSet)
      (fun p _ q _ hpq ↦ pairwise_disjoint_subCube hpq)
      (fun p _ ↦ hF.mono_set (subCube_subset_unitCube hm1 p))]
  have hvol_sub (p : Fin (n' + 1) → Fin m) :
      volume.real (subCube m p) = ((m : ℝ) ^ (n' + 1))⁻¹ := by
    have h := setIntegral_subCube_comp_affine hm1 p (fun _ ↦ (1 : ℝ))
    simpa only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitCube,
      ENNReal.toReal_one] using h
  have hcard_inv : (∑ _p : Fin (n' + 1) → Fin m, ((m : ℝ) ^ (n' + 1))⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ hm_pos.ne')
  have hsum_bound (p : Fin (n' + 1) → Fin m) :
      (∫ x in subCube m p, f (M + kthJet (k := k) (fun y ↦ φ y + Φ y) x)) ≤
        (∫ x in subCube m p, Q (M + kthJet (k := k) φ x)) + ((m : ℝ) ^ (n' + 1))⁻¹ * ε := by
    have hsub_meas : MeasurableSet (subCube m p) := (isOpen_subCube m p).measurableSet
    have hsub_fin : volume (subCube m p) ≠ ⊤ := by
      have hle : volume (subCube m p) ≤ volume (unitCube (n' + 1)) :=
        measure_mono (subCube_subset_unitCube hm1 p)
      rw [volume_unitCube] at hle
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hsub_box (x : EuclideanSpace ℝ (Fin (n' + 1))) (hx : x ∈ subCube m p) :
        x ∈ closedBox (n' + 1) 0 1 := mem_closedBox.mpr fun i ↦
      ⟨(mem_unitCube.mp (subCube_subset_unitCube hm1 p hx) i).1.le,
       (mem_unitCube.mp (subCube_subset_unitCube hm1 p hx) i).2.le⟩
    have hstep1 :
        (∫ x in subCube m p, f (M + kthJet (k := k) (fun y ↦ φ y + Φ y) x)) ≤
        (∫ x in subCube m p, f (M + kthJet (k := k) φ (xp p) +
            kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p))) + ((m : ℝ) ^ (n' + 1))⁻¹ * (ε / 3) := by
      have hint_lhs : IntegrableOn (fun x ↦ f (M + kthJet (k := k) (fun y ↦ φ y + Φ y) x))
          (subCube m p) volume :=
        (hQ_intOn M (isTestOnCube_add hφ hΦ_test)).mono_set (subCube_subset_unitCube hm1 p)
      have hint_rhs : IntegrableOn (fun x ↦ f (M + kthJet (k := k) φ (xp p) +
            kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p))) (subCube m p) volume := by
        have hcont : Continuous (fun x ↦ f (M + kthJet (k := k) φ (xp p) +
            kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p))) :=
          hf_cont.comp (continuous_const.add
            ((continuous_kthJet (hψ_test p).1).comp (by fun_prop)))
        exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBox (n' + 1) 0 1)).mono_set
          fun x hx ↦ hsub_box x hx
      have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n' + 1)) ↦ ε / 3)
          (subCube m p) volume := integrableOn_const hsub_fin
      have hmono : (∫ x in subCube m p, f (M + kthJet (k := k) (fun y ↦ φ y + Φ y) x)) ≤
          ∫ x in subCube m p, (f (M + kthJet (k := k) φ (xp p) +
              kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p)) + ε / 3) :=
        setIntegral_mono_on hint_lhs (hint_rhs.add hint_c) hsub_meas fun x hx ↦ by
          have hjet_add : kthJet (k := k) (fun y ↦ φ y + Φ y) x =
              kthJet (k := k) φ x + kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p) := by
            ext α
            have hadd := congrFun (seqDeriv_add (multiIndexList α.1) hφ.1 hΦ_test.1) x
            have hΦx : seqDeriv (multiIndexList α.1) Φ x =
                seqDeriv (multiIndexList α.1) (ψ p) ((m : ℝ) • x - bp p) :=
              congrFun (hΦ_jet_sub p hx) α
            simp only [kthJet, Pi.add_apply]
            rw [hadd, hΦx]
          rw [hjet_add]
          have hlip := hf_Lip
            (M + (kthJet (k := k) φ x + kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p)))
            (M + kthJet (k := k) φ (xp p) + kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p))
          have hdiff : M + (kthJet (k := k) φ x + kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p)) -
              (M + kthJet (k := k) φ (xp p) + kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p)) =
              kthJet (k := k) φ x - kthJet (k := k) φ (xp p) := by abel
          rw [hdiff] at hlip
          have hclose := hδ₁_prop x (hsub_box x hx) (xp p) (hsub_box (xp p) (hxp_mem p))
            ((hdist_sub p hx).trans_le (min_le_left _ _))
          rw [dist_eq_norm] at hclose
          have hbd : Lf * ‖kthJet (k := k) φ x - kthJet (k := k) φ (xp p)‖ ≤ ε / 3 := by
            calc Lf * ‖kthJet (k := k) φ x - kthJet (k := k) φ (xp p)‖
                ≤ Lf * ((ε / 3) / (Lf + 1)) := mul_le_mul_of_nonneg_left hclose.le hLf0
              _ ≤ (Lf + 1) * ((ε / 3) / (Lf + 1)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = ε / 3 := by field_simp [show Lf + 1 ≠ 0 by linarith]
          linarith [(abs_le.mp hlip).2]
      have hadd_eq : (∫ x in subCube m p, (f (M + kthJet (k := k) φ (xp p) +
              kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p)) + ε / 3)) =
          (∫ x in subCube m p, f (M + kthJet (k := k) φ (xp p) +
              kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p))) + ((m : ℝ) ^ (n' + 1))⁻¹ * (ε / 3) := by
        rw [integral_add hint_rhs hint_c, setIntegral_const, smul_eq_mul, hvol_sub p]
      linarith [hmono, hadd_eq]
    have hstep2 :
        (∫ x in subCube m p, f (M + kthJet (k := k) φ (xp p) +
            kthJet (k := k) (ψ p) ((m : ℝ) • x - bp p))) ≤
        ((m : ℝ) ^ (n' + 1))⁻¹ * (Q (M + kthJet (k := k) φ (xp p)) + ε / 3) := by
      rw [setIntegral_subCube_comp_affine hm1 p
        (fun y ↦ f (M + kthJet (k := k) φ (xp p) + kthJet (k := k) (ψ p) y))]
      exact mul_le_mul_of_nonneg_left (hψ_opt p) (by positivity)
    have hstep3 :
        ((m : ℝ) ^ (n' + 1))⁻¹ * Q (M + kthJet (k := k) φ (xp p)) ≤
        (∫ x in subCube m p, Q (M + kthJet (k := k) φ x)) + ((m : ℝ) ^ (n' + 1))⁻¹ * (ε / 3) := by
      have hint_Q : IntegrableOn (fun x ↦ Q (M + kthJet (k := k) φ x)) (subCube m p) volume :=
        hQφ_int.mono_set (subCube_subset_unitCube hm1 p)
      have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n' + 1)) ↦
          Q (M + kthJet (k := k) φ (xp p))) (subCube m p) volume := integrableOn_const hsub_fin
      have hint_eps : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n' + 1)) ↦ ε / 3)
          (subCube m p) volume := integrableOn_const hsub_fin
      have hmono : (∫ _x in subCube m p, Q (M + kthJet (k := k) φ (xp p))) ≤
          ∫ x in subCube m p, (Q (M + kthJet (k := k) φ x) + ε / 3) :=
        setIntegral_mono_on hint_c (hint_Q.add hint_eps) hsub_meas fun x hx ↦ by
          have hclose := hδ₂_prop x (hsub_box x hx) (xp p) (hsub_box (xp p) (hxp_mem p))
            ((hdist_sub p hx).trans_le (min_le_right _ _))
          rw [Real.dist_eq] at hclose
          linarith [(abs_lt.mp hclose).1]
      have hlhs_eq : (∫ _x in subCube m p, Q (M + kthJet (k := k) φ (xp p))) =
          ((m : ℝ) ^ (n' + 1))⁻¹ * Q (M + kthJet (k := k) φ (xp p)) := by
        rw [setIntegral_const, smul_eq_mul, hvol_sub p]
      have hrhs_eq : (∫ x in subCube m p, (Q (M + kthJet (k := k) φ x) + ε / 3)) =
          (∫ x in subCube m p, Q (M + kthJet (k := k) φ x)) + ((m : ℝ) ^ (n' + 1))⁻¹ * (ε / 3) := by
        rw [integral_add hint_Q hint_eps, setIntegral_const, smul_eq_mul, hvol_sub p]
      linarith [hmono, hlhs_eq, hrhs_eq]
    linarith
  calc Q M ≤ ∫ x in unitCube (n' + 1), f (M + kthJet (k := k) (fun y ↦ φ y + Φ y) x) :=
        hQ_le_int M (isTestOnCube_add hφ hΦ_test)
    _ = ∑ p : Fin (n' + 1) → Fin m,
          ∫ x in subCube m p, f (M + kthJet (k := k) (fun y ↦ φ y + Φ y) x) :=
        hsplit_union (hQ_intOn M (isTestOnCube_add hφ hΦ_test))
    _ ≤ ∑ p : Fin (n' + 1) → Fin m,
          ((∫ x in subCube m p, Q (M + kthJet (k := k) φ x)) + ((m : ℝ) ^ (n' + 1))⁻¹ * ε) :=
        Finset.sum_le_sum fun p _ ↦ hsum_bound p
    _ = (∑ p : Fin (n' + 1) → Fin m, ∫ x in subCube m p, Q (M + kthJet (k := k) φ x)) +
          (∑ _p : Fin (n' + 1) → Fin m, ((m : ℝ) ^ (n' + 1))⁻¹) * ε := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∫ x in unitCube (n' + 1), Q (M + kthJet (k := k) φ x)) + ε := by
        rw [← hsplit_union hQφ_int, hcard_inv, one_mul]

/-- Rank-one midpoint convexity of any Lipschitz function `Q` on `k`-jets satisfying cube
sub-averaging `Q M ≤ ∫_{(0,1)^n} Q (M + D^k φ)`. -/
private theorem rankOne_midpoint_le_of_subavg {n' k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype {α : Fin (n' + 1) → ℕ // ∑ i, α i = k}]
    {Q : ({α : Fin (n' + 1) → ℕ // ∑ i, α i = k} → V) → ℝ}
    {Lf : ℝ} (hLf0 : 0 ≤ Lf)
    (hQ_Lip : ∀ M₁ M₂, |Q M₁ - Q M₂| ≤ Lf * ‖M₁ - M₂‖)
    (hQ_subavg : ∀ M (φ : EuclideanSpace ℝ (Fin (n' + 1)) → V), IsTestOnCube φ →
      Q M ≤ ∫ x in unitCube (n' + 1), Q (M + kthJet (k := k) φ x))
    (M : {α : Fin (n' + 1) → ℕ // ∑ i, α i = k} → V)
    (ξ : EuclideanSpace ℝ (Fin (n' + 1))) (hξ : ξ ≠ 0) (v : V) :
    Q M ≤ (Q (M + rankOneTensor k ξ v) + Q (M - rankOneTensor k ξ v)) / 2 := by
  let I := {α : Fin (n' + 1) → ℕ // ∑ i, α i = k}
  have hQ_cont : Continuous Q := continuous_of_lip hLf0 hQ_Lip
  let R : I → V := rankOneTensor k ξ v
  let BQ : ℝ := |Q M| + Lf * ‖R‖
  have hBQ0 : 0 ≤ BQ := add_nonneg (abs_nonneg _) (mul_nonneg hLf0 (norm_nonneg _))
  have hQ_R_bound (s : ℝ) (hs : |s| ≤ 1) : |Q (M + s • R)| ≤ BQ := by
    have hlip := hQ_Lip (M + s • R) M
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
    have hle1 : |Q (M + s • R)| - |Q M| ≤ |Q (M + s • R) - Q M| := abs_sub_abs_le_abs_sub _ _
    have hle2 : Lf * (|s| * ‖R‖) ≤ Lf * (1 * ‖R‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) hLf0
    linarith
  have hex_i₀ : ∃ i₀ : Fin (n' + 1), ξ i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hξ (by ext i; exact h i)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hstep_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
      Q M ≤ (1 / 2 - 2 * δ) * (Q (M + R) + Q (M - R)) + 4 * δ * BQ := by
    obtain ⟨w, hw_cd, hw_anti, hw_deriv, _, hw0_abs, hw0_pos, hw0_neg⟩ :=
      exists_smooth_periodic_antideriv_sawtooth hδ0 hδ4
    have hw_per (m : ℕ) : Function.Periodic (w m) 1 := fun t ↦ by
      have h : t + 1 = (t + 1 / 2) + 1 / 2 := by ring
      rw [h, hw_anti m, hw_anti m, neg_neg]
    have hw_iter_eq (j : ℕ) (hj : j ≤ k) : iteratedDeriv j (w k) = w (k - j) := by
      have hstep (r : ℕ) : ∀ m, iteratedDeriv r (w (m + r)) = w m := by
        induction r with
        | zero => intro m; simp
        | succ r ih =>
          intro m
          rw [show m + (r + 1) = (m + r) + 1 by omega, iteratedDeriv_succ', hw_deriv (m + r), ih m]
      have hkk : k - j + j = k := Nat.sub_add_cancel hj
      simpa only [hkk] using hstep j (k - j)
    let F : ℝ → ℝ := fun t ↦ Q (M + w 0 t • R)
    have hF_cont : Continuous F :=
      hQ_cont.comp (continuous_const.add ((hw_cd 0).continuous.smul continuous_const))
    have hF_per : Function.Periodic F 1 := fun t ↦ by simp only [F, hw_per 0 t]
    have hF_bd (t : ℝ) : |F t| ≤ BQ := hQ_R_bound (w 0 t) (hw0_abs t)
    have hstep_eps {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
        Q M ≤ (1 - 2 * ε) ^ (n' + 1) * (∫ u in (0 : ℝ)..1, F u) +
          BQ * (1 - (1 - 2 * ε) ^ (n' + 1)) := by
      obtain ⟨η, hη_test, hη_bounds, hη_one⟩ := exists_cube_cutoff (n := n' + 1) hε0 hε4
      have hex_coeff (α : I) := exists_wave_leibniz_expansion (multiIndexList α.1) hη_test.1 ξ
      choose coeff hcoeff_cd hcoeff_supp hcoeff_last hcoeff_eq using hex_coeff
      have hex_wbd (m : ℕ) :=
        exists_bound_of_continuous_periodic (hw_cd m).continuous (hw_per m)
      choose Wbd hWbd0 hWbd using hex_wbd
      have hex_cbd (α : I) (j : Fin ((multiIndexList α.1).length + 1)) :
          ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBox (n' + 1) 0 1, |coeff α j x| ≤ C := by
        obtain ⟨C, hC⟩ := (isCompact_closedBox (n' + 1) 0 1).exists_bound_of_continuousOn
          (hcoeff_cd α j).continuous.continuousOn
        exact ⟨max C 0, le_max_right _ _, fun x hx ↦
          (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left _ _)⟩
      choose Cbd hCbd0 hCbd using hex_cbd
      let Cerr : ℝ :=
        (∑ α : I, ∑ j : Fin (multiIndexList α.1).length,
          Cbd α j.castSucc * Wbd (k - (j : ℕ))) * ‖v‖
      have hCerr0 : 0 ≤ Cerr :=
        mul_nonneg (Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hCbd0 α j.castSucc) (hWbd0 _)) (norm_nonneg _)
      have hN_bound (N : ℕ) (hN : 1 ≤ N) :
          Q M ≤ (1 - 2 * ε) ^ (n' + 1) * (∫ u in (0 : ℝ)..1, F u) +
            BQ * (1 - (1 - 2 * ε) ^ (n' + 1)) +
            ((1 - 2 * ε) ^ n' * (2 * BQ / |ξ i₀|) + Lf * Cerr) / (N : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        let scN : EuclideanSpace ℝ (Fin (n' + 1)) → ℝ :=
          fun x ↦ η x * w k ((N : ℝ) * ⟪x, ξ⟫_ℝ)
        have hlin_cd : ContDiff ℝ ∞
            (fun x : EuclideanSpace ℝ (Fin (n' + 1)) ↦ (N : ℝ) * ⟪x, ξ⟫_ℝ) := by
          have heq : (fun x : EuclideanSpace ℝ (Fin (n' + 1)) ↦ (N : ℝ) * ⟪x, ξ⟫_ℝ) =
              fun x ↦ ((N : ℝ) • innerSL ℝ ξ) x := by ext x; simp [real_inner_comm]
          rw [heq]
          exact ((N : ℝ) • innerSL ℝ ξ).contDiff
        have hscN_cd : ContDiff ℝ ∞ scN := hη_test.1.mul ((hw_cd k).comp hlin_cd)
        let φN : EuclideanSpace ℝ (Fin (n' + 1)) → V :=
          fun x ↦ ((N : ℝ)⁻¹ ^ k) • (scN x • v)
        have hφN_test : IsTestOnCube φN := by
          have hsupp_sub : tsupport φN ⊆ tsupport η :=
            (tsupport_smul_subset_right _ _).trans
              ((tsupport_smul_subset_left _ _).trans (tsupport_mul_subset_left (f := η)))
          refine ⟨contDiff_const.smul (hscN_cd.smul contDiff_const), ?_,
            hsupp_sub.trans hη_test.2.2⟩
          exact HasCompactSupport.of_support_subset_isCompact hη_test.2.1
            (subset_closure.trans hsupp_sub)
        have hjet_diff (x : EuclideanSpace ℝ (Fin (n' + 1))) (hx : x ∈ unitCube (n' + 1)) :
            ‖kthJet (k := k) φN x - (η x * w 0 ((N : ℝ) * ⟪x, ξ⟫_ℝ)) • R‖ ≤ Cerr / (N : ℝ) := by
          have hx_box : x ∈ closedBox (n' + 1) 0 1 := mem_closedBox.mpr fun i ↦
            ⟨(mem_unitCube.mp hx i).1.le, (mem_unitCube.mp hx i).2.le⟩
          rw [pi_norm_le_iff_of_nonneg (div_nonneg hCerr0 hNpos.le)]
          intro α
          have hlen : (multiIndexList α.1).length = k := by rw [length_multiIndexList, α.2]
          have hscv_cd : ContDiff ℝ ∞ (fun y ↦ scN y • v) := hscN_cd.smul contDiff_const
          have hsm1 := congrFun (seqDeriv_smul (multiIndexList α.1) ((N : ℝ)⁻¹ ^ k) hscv_cd) x
          have hsm2 := congrFun (seqDeriv_smul_const (multiIndexList α.1) hscN_cd v) x
          have hexp := hcoeff_eq α (N : ℝ) (w k) (hw_cd k) x
          have hval : kthJet (k := k) φN x α =
              (∑ j : Fin ((multiIndexList α.1).length + 1),
                ((N : ℝ)⁻¹ ^ k * (N : ℝ) ^ (j : ℕ)) * coeff α j x *
                  iteratedDeriv (j : ℕ) (w k) ((N : ℝ) * ⟪x, ξ⟫_ℝ)) • v := by
            change seqDeriv (multiIndexList α.1)
              (fun y ↦ ((N : ℝ)⁻¹ ^ k) • (scN y • v)) x = _
            rw [hsm1, hsm2, hexp, smul_smul, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [Pi.sub_apply, hval, Fin.sum_univ_castSucc]
          have hlast_term :
              (((N : ℝ)⁻¹ ^ k * (N : ℝ) ^ ((Fin.last (multiIndexList α.1).length : ℕ))) *
                coeff α (Fin.last (multiIndexList α.1).length) x *
                iteratedDeriv ((Fin.last (multiIndexList α.1).length : ℕ)) (w k)
                  ((N : ℝ) * ⟪x, ξ⟫_ℝ)) • v =
                ((η x * w 0 ((N : ℝ) * ⟪x, ξ⟫_ℝ)) • R) α := by
            have hcl := congrFun (hcoeff_last α) x
            simp only [Fin.val_last, hlen, hcl, prod_map_multiIndexList, hw_iter_eq k le_rfl,
              Nat.sub_self, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, one_mul,
              Pi.smul_apply, R, rankOneTensor_apply, smul_smul]
            congr 1; ring
          rw [add_smul, hlast_term, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
          have hsum_le :
              |∑ j : Fin (multiIndexList α.1).length,
                  ((N : ℝ)⁻¹ ^ k * (N : ℝ) ^ (j : ℕ)) * coeff α j.castSucc x *
                    iteratedDeriv (j : ℕ) (w k) ((N : ℝ) * ⟪x, ξ⟫_ℝ)| ≤
                (∑ j : Fin (multiIndexList α.1).length,
                  Cbd α j.castSucc * Wbd (k - (j : ℕ))) / (N : ℝ) := by
            calc |∑ j : Fin (multiIndexList α.1).length,
                    ((N : ℝ)⁻¹ ^ k * (N : ℝ) ^ (j : ℕ)) * coeff α j.castSucc x *
                      iteratedDeriv (j : ℕ) (w k) ((N : ℝ) * ⟪x, ξ⟫_ℝ)|
                ≤ ∑ j : Fin (multiIndexList α.1).length,
                    |((N : ℝ)⁻¹ ^ k * (N : ℝ) ^ (j : ℕ)) * coeff α j.castSucc x *
                      iteratedDeriv (j : ℕ) (w k) ((N : ℝ) * ⟪x, ξ⟫_ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin (multiIndexList α.1).length,
                    (N : ℝ)⁻¹ * (Cbd α j.castSucc * Wbd (k - (j : ℕ))) := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  have hjlt : (j : ℕ) < k := by have := j.isLt; omega
                  have hpow_le : (N : ℝ)⁻¹ ^ k * (N : ℝ) ^ (j : ℕ) ≤ (N : ℝ)⁻¹ := by
                    have hsplit : (k - (j : ℕ) - 1) + 1 + (j : ℕ) = k := by omega
                    have hpow_eq : (N : ℝ)⁻¹ ^ k =
                        (N : ℝ)⁻¹ ^ (k - (j : ℕ) - 1) * (N : ℝ)⁻¹ * (N : ℝ)⁻¹ ^ (j : ℕ) := by
                      calc (N : ℝ)⁻¹ ^ k
                          = (N : ℝ)⁻¹ ^ ((k - (j : ℕ) - 1) + 1 + (j : ℕ)) := by rw [hsplit]
                        _ = (N : ℝ)⁻¹ ^ (k - (j : ℕ) - 1) * (N : ℝ)⁻¹ * (N : ℝ)⁻¹ ^ (j : ℕ) := by
                            rw [pow_add, pow_add, pow_one]
                    rw [hpow_eq]
                    have hcancel : (N : ℝ)⁻¹ ^ (j : ℕ) * (N : ℝ) ^ (j : ℕ) = 1 := by
                      rw [← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow]
                    have hle1 : (N : ℝ)⁻¹ ^ (k - (j : ℕ) - 1) ≤ 1 :=
                      pow_le_one₀ (inv_nonneg.mpr hNpos.le) (inv_le_one_of_one_le₀ hNge1)
                    calc (N : ℝ)⁻¹ ^ (k - (j : ℕ) - 1) * (N : ℝ)⁻¹ * (N : ℝ)⁻¹ ^ (j : ℕ) *
                            (N : ℝ) ^ (j : ℕ)
                        = (N : ℝ)⁻¹ ^ (k - (j : ℕ) - 1) * (N : ℝ)⁻¹ *
                            ((N : ℝ)⁻¹ ^ (j : ℕ) * (N : ℝ) ^ (j : ℕ)) := by ring
                      _ = (N : ℝ)⁻¹ ^ (k - (j : ℕ) - 1) * (N : ℝ)⁻¹ := by rw [hcancel, mul_one]
                      _ ≤ 1 * (N : ℝ)⁻¹ :=
                            mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr hNpos.le)
                      _ = (N : ℝ)⁻¹ := one_mul _
                  have hiter : iteratedDeriv (j : ℕ) (w k) ((N : ℝ) * ⟪x, ξ⟫_ℝ) =
                      w (k - (j : ℕ)) ((N : ℝ) * ⟪x, ξ⟫_ℝ) :=
                    congrFun (hw_iter_eq (j : ℕ) hjlt.le) _
                  rw [hiter, abs_mul, abs_mul,
                    abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hNpos.le) _)
                      (pow_nonneg hNpos.le _))]
                  calc (N : ℝ)⁻¹ ^ k * (N : ℝ) ^ (j : ℕ) * |coeff α j.castSucc x| *
                          |w (k - (j : ℕ)) ((N : ℝ) * ⟪x, ξ⟫_ℝ)|
                      = ((N : ℝ)⁻¹ ^ k * (N : ℝ) ^ (j : ℕ)) *
                          (|coeff α j.castSucc x| * |w (k - (j : ℕ)) ((N : ℝ) * ⟪x, ξ⟫_ℝ)|) :=
                        by ring
                    _ ≤ (N : ℝ)⁻¹ * (Cbd α j.castSucc * Wbd (k - (j : ℕ))) :=
                        mul_le_mul hpow_le
                          (mul_le_mul (hCbd α j.castSucc x hx_box) (hWbd _ _)
                            (abs_nonneg _) (hCbd0 α j.castSucc))
                          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                          (inv_nonneg.mpr hNpos.le)
              _ = (∑ j : Fin (multiIndexList α.1).length,
                    Cbd α j.castSucc * Wbd (k - (j : ℕ))) / (N : ℝ) := by
                  rw [← Finset.mul_sum, div_eq_inv_mul]
          calc |∑ j : Fin (multiIndexList α.1).length,
                  ((N : ℝ)⁻¹ ^ k * (N : ℝ) ^ (j : ℕ)) * coeff α j.castSucc x *
                    iteratedDeriv (j : ℕ) (w k) ((N : ℝ) * ⟪x, ξ⟫_ℝ)| * ‖v‖
              ≤ ((∑ j : Fin (multiIndexList α.1).length,
                  Cbd α j.castSucc * Wbd (k - (j : ℕ))) / (N : ℝ)) * ‖v‖ :=
                mul_le_mul_of_nonneg_right hsum_le (norm_nonneg v)
            _ ≤ Cerr / (N : ℝ) := by
                rw [div_mul_eq_mul_div]
                refine div_le_div_of_nonneg_right ?_ hNpos.le
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
                exact Finset.single_le_sum
                  (f := fun β : I ↦ ∑ j : Fin (multiIndexList β.1).length,
                    Cbd β j.castSucc * Wbd (k - (j : ℕ)))
                  (fun β _ ↦ Finset.sum_nonneg fun j _ ↦
                    mul_nonneg (hCbd0 β j.castSucc) (hWbd0 _))
                  (Finset.mem_univ α)
        have hsub_test := hQ_subavg M φN hφN_test
        let gMain : EuclideanSpace ℝ (Fin (n' + 1)) → ℝ :=
          fun x ↦ Q (M + (η x * w 0 ((N : ℝ) * ⟪x, ξ⟫_ℝ)) • R)
        have hgMain_cont : Continuous gMain :=
          hQ_cont.comp (continuous_const.add
            ((hη_test.1.continuous.mul ((hw_cd 0).continuous.comp hlin_cd.continuous)).smul
              continuous_const))
        have hgMain_int : IntegrableOn gMain (unitCube (n' + 1)) volume :=
          integrableOn_unitCube_of_continuous hgMain_cont
        have hQφN_int : IntegrableOn (fun x ↦ Q (M + kthJet (k := k) φN x))
            (unitCube (n' + 1)) volume :=
          integrableOn_unitCube_of_continuous
            (hQ_cont.comp (continuous_const.add (continuous_kthJet hφN_test.1)))
        have hint_err : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n' + 1)) ↦
            Lf * (Cerr / (N : ℝ))) (unitCube (n' + 1)) volume :=
          integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
        have hstep_lip :
            (∫ x in unitCube (n' + 1), Q (M + kthJet (k := k) φN x)) ≤
              (∫ x in unitCube (n' + 1), gMain x) + Lf * (Cerr / (N : ℝ)) := by
          have hmono : (∫ x in unitCube (n' + 1), Q (M + kthJet (k := k) φN x)) ≤
              ∫ x in unitCube (n' + 1), (gMain x + Lf * (Cerr / (N : ℝ))) :=
            setIntegral_mono_on hQφN_int (hgMain_int.add hint_err)
              (isOpen_unitCube (n' + 1)).measurableSet fun x hx ↦ by
                have hlip := hQ_Lip (M + kthJet (k := k) φN x)
                  (M + (η x * w 0 ((N : ℝ) * ⟪x, ξ⟫_ℝ)) • R)
                rw [add_sub_add_left_eq_sub] at hlip
                have hd := hjet_diff x hx
                linarith [(abs_le.mp hlip).2, mul_le_mul_of_nonneg_left hd hLf0]
          have hrhs_eq : (∫ x in unitCube (n' + 1), (gMain x + Lf * (Cerr / (N : ℝ)))) =
              (∫ x in unitCube (n' + 1), gMain x) + Lf * (Cerr / (N : ℝ)) := by
            rw [integral_add hgMain_int hint_err, setIntegral_const, smul_eq_mul, Measure.real,
              volume_unitCube, ENNReal.toReal_one, one_mul]
          linarith [hmono, hrhs_eq]
        have hbox_sub : closedBox (n' + 1) ε (1 - ε) ⊆ unitCube (n' + 1) := fun x hx ↦
          mem_unitCube.mpr fun i ↦ ⟨by linarith [(mem_closedBox.mp hx i).1],
            by linarith [(mem_closedBox.mp hx i).2]⟩
        have hbox_meas : MeasurableSet (closedBox (n' + 1) ε (1 - ε)) :=
          (isCompact_closedBox (n' + 1) ε (1 - ε)).isClosed.measurableSet
        have hdiff_meas : MeasurableSet (unitCube (n' + 1) \ closedBox (n' + 1) ε (1 - ε)) :=
          (isOpen_unitCube (n' + 1)).measurableSet.diff hbox_meas
        have hsplit_cube :
            (∫ x in unitCube (n' + 1), gMain x) =
              (∫ x in closedBox (n' + 1) ε (1 - ε), gMain x) +
                ∫ x in unitCube (n' + 1) \ closedBox (n' + 1) ε (1 - ε), gMain x := by
          have hunion : closedBox (n' + 1) ε (1 - ε) ∪
              (unitCube (n' + 1) \ closedBox (n' + 1) ε (1 - ε)) = unitCube (n' + 1) :=
            union_sdiff_cancel hbox_sub
          conv_lhs => rw [← hunion]
          exact setIntegral_union disjoint_sdiff_self_right hdiff_meas
            (hgMain_int.mono_set hbox_sub) (hgMain_int.mono_set sdiff_subset)
        have hbox_eq : (∫ x in closedBox (n' + 1) ε (1 - ε), gMain x) =
            ∫ x in closedBox (n' + 1) ε (1 - ε), F ((N : ℝ) * ⟪x, ξ⟫_ℝ) := by
          refine setIntegral_congr_fun hbox_meas fun x hx ↦ ?_
          simp only [gMain, F, hη_one x hx, one_mul]
        have hbox_bd := setIntegral_closedBox_periodic_inner_le hF_cont hF_per hBQ0 hF_bd
          hi₀ hε0 hε4 hN
        have hdiff_vol : volume.real (unitCube (n' + 1) \ closedBox (n' + 1) ε (1 - ε)) =
            1 - (1 - 2 * ε) ^ (n' + 1) := by
          have hfin : volume (closedBox (n' + 1) ε (1 - ε)) ≠ ⊤ := by
            rw [volume_closedBox (by linarith)]; exact ENNReal.ofReal_ne_top
          rw [Measure.real, measure_sdiff hbox_sub hbox_meas.nullMeasurableSet hfin,
            volume_unitCube, volume_closedBox (by linarith)]
          have hlen : (1 - ε) - ε = 1 - 2 * ε := by ring
          have h12e : 0 ≤ 1 - 2 * ε := by linarith
          rw [hlen, ENNReal.toReal_sub_of_le (by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (pow_le_one₀ h12e (by linarith)))
            ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal (pow_nonneg h12e _)]
        have hdiff_bd :
            (∫ x in unitCube (n' + 1) \ closedBox (n' + 1) ε (1 - ε), gMain x) ≤
              BQ * (1 - (1 - 2 * ε) ^ (n' + 1)) := by
          have hint_BQ : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n' + 1)) ↦ BQ)
              (unitCube (n' + 1) \ closedBox (n' + 1) ε (1 - ε)) volume :=
            integrableOn_const (ne_top_of_le_ne_top ENNReal.one_ne_top
              (by rw [← volume_unitCube]; exact measure_mono sdiff_subset))
          have hmono := setIntegral_mono_on (hgMain_int.mono_set sdiff_subset) hint_BQ hdiff_meas
            fun x _ ↦ by
              have hprod : |η x * w 0 ((N : ℝ) * ⟪x, ξ⟫_ℝ)| ≤ 1 := by
                rw [abs_mul, abs_of_nonneg (hη_bounds x).1]
                calc η x * |w 0 ((N : ℝ) * ⟪x, ξ⟫_ℝ)|
                    ≤ η x * 1 := mul_le_mul_of_nonneg_left (hw0_abs _) (hη_bounds x).1
                  _ ≤ 1 := by linarith [(hη_bounds x).2]
              exact (le_abs_self _).trans (hQ_R_bound _ hprod)
          rw [setIntegral_const, smul_eq_mul, hdiff_vol, mul_comm] at hmono
          exact hmono
        have hdiv_eq : (1 - 2 * ε) ^ n' * ((2 * BQ / |ξ i₀|) / (N : ℝ)) +
            Lf * (Cerr / (N : ℝ)) =
            ((1 - 2 * ε) ^ n' * (2 * BQ / |ξ i₀|) + Lf * Cerr) / (N : ℝ) := by ring
        linarith [hsub_test, hstep_lip, hsplit_cube, hbox_eq, hbox_bd, hdiff_bd, hdiv_eq]
      have htend : Tendsto (fun N : ℕ ↦
          (1 - 2 * ε) ^ (n' + 1) * (∫ u in (0 : ℝ)..1, F u) +
            BQ * (1 - (1 - 2 * ε) ^ (n' + 1)) +
            ((1 - 2 * ε) ^ n' * (2 * BQ / |ξ i₀|) + Lf * Cerr) / (N : ℝ))
          atTop (𝓝 ((1 - 2 * ε) ^ (n' + 1) * (∫ u in (0 : ℝ)..1, F u) +
            BQ * (1 - (1 - 2 * ε) ^ (n' + 1)))) := by
        have h := (tendsto_const_nhds (x := (1 - 2 * ε) ^ (n' + 1) * (∫ u in (0 : ℝ)..1, F u) +
            BQ * (1 - (1 - 2 * ε) ^ (n' + 1)))).add
          ((tendsto_const_nhds (x := (1 - 2 * ε) ^ n' * (2 * BQ / |ξ i₀|) + Lf * Cerr)).div_atTop
            tendsto_natCast_atTop_atTop)
        simpa only [add_zero] using h
      exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hN_bound⟩)
    have hQ_le_intF : Q M ≤ ∫ u in (0 : ℝ)..1, F u := by
      let εseq : ℕ → ℝ := fun m ↦ 1 / (5 * ((m : ℝ) + 1))
      have hε_tend : Tendsto εseq atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ 5 * ((m : ℝ) + 1)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [εseq] using tendsto_const_nhds.div_atTop h1
      have hpow_tend : Tendsto (fun m : ℕ ↦ (1 - 2 * εseq m) ^ (n' + 1)) atTop (𝓝 1) := by
        have hbase : Tendsto (fun m : ℕ ↦ 1 - 2 * εseq m) atTop (𝓝 1) := by
          have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hε_tend.const_mul 2)
          rwa [mul_zero, sub_zero] at h
        have hp := hbase.pow (n' + 1)
        rwa [one_pow] at hp
      have hrhs_tend : Tendsto (fun m : ℕ ↦
          (1 - 2 * εseq m) ^ (n' + 1) * (∫ u in (0 : ℝ)..1, F u) +
            BQ * (1 - (1 - 2 * εseq m) ^ (n' + 1)))
          atTop (𝓝 (∫ u in (0 : ℝ)..1, F u)) := by
        have h := (hpow_tend.mul (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..1, F u))).add
          ((tendsto_const_nhds (x := BQ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_tend))
        have hlim : 1 * (∫ u in (0 : ℝ)..1, F u) + BQ * (1 - 1) = ∫ u in (0 : ℝ)..1, F u := by ring
        rwa [hlim] at h
      refine ge_of_tendsto hrhs_tend (Eventually.of_forall fun m ↦ ?_)
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact hstep_eps (by simp only [εseq]; positivity) (by
        simp only [εseq]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        linarith)
    have hsplit1 : (∫ u in (0 : ℝ)..1, F u) =
        (∫ u in (0 : ℝ)..δ, F u) + (∫ u in δ..(1 / 2 - δ), F u) +
        (∫ u in (1 / 2 - δ)..(1 / 2 + δ), F u) + (∫ u in (1 / 2 + δ)..(1 - δ), F u) +
        (∫ u in (1 - δ)..1, F u) := by
      have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF_cont.intervalIntegrable 0 δ) (hF_cont.intervalIntegrable δ (1 / 2 - δ))).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF_cont.intervalIntegrable 0 (1 / 2 - δ))
        (hF_cont.intervalIntegrable (1 / 2 - δ) (1 / 2 + δ))).symm
      have h3 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF_cont.intervalIntegrable 0 (1 / 2 + δ))
        (hF_cont.intervalIntegrable (1 / 2 + δ) (1 - δ))).symm
      have h4 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF_cont.intervalIntegrable 0 (1 - δ))
        (hF_cont.intervalIntegrable (1 - δ) 1)).symm
      linarith
    have hint_pos : (∫ u in δ..(1 / 2 - δ), F u) = (1 / 2 - 2 * δ) * Q (M + R) := by
      have hcongr : (∫ u in δ..(1 / 2 - δ), F u) = ∫ _u in δ..(1 / 2 - δ), Q (M + R) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hu
        simp only [F, hw0_pos u hu, one_smul]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hint_neg : (∫ u in (1 / 2 + δ)..(1 - δ), F u) = (1 / 2 - 2 * δ) * Q (M - R) := by
      have hcongr : (∫ u in (1 / 2 + δ)..(1 - δ), F u) =
          ∫ _u in (1 / 2 + δ)..(1 - δ), Q (M - R) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hu
        simp only [F, hw0_neg u hu, neg_one_smul, ← sub_eq_add_neg]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hbd_int (a b : ℝ) (hab : a ≤ b) : (∫ u in a..b, F u) ≤ (b - a) * BQ := by
      calc (∫ u in a..b, F u) ≤ ‖∫ u in a..b, F u‖ := le_abs_self _
        _ ≤ BQ * |b - a| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ hF_bd u
        _ = (b - a) * BQ := by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm]
    have h1 := hbd_int 0 δ hδ0.le
    have h2 := hbd_int (1 / 2 - δ) (1 / 2 + δ) (by linarith)
    have h3 := hbd_int (1 - δ) 1 (by linarith)
    linarith
  let δseq : ℕ → ℝ := fun m ↦ 1 / (5 * ((m : ℝ) + 1))
  have hδ_tend : Tendsto δseq atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 5 * ((m : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [δseq] using tendsto_const_nhds.div_atTop h1
  have hrhs_tend : Tendsto (fun m : ℕ ↦
      (1 / 2 - 2 * δseq m) * (Q (M + R) + Q (M - R)) + 4 * δseq m * BQ)
      atTop (𝓝 ((Q (M + R) + Q (M - R)) / 2)) := by
    have h := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hδ_tend.const_mul 2)).mul
      (tendsto_const_nhds (x := Q (M + R) + Q (M - R)))).add
      ((hδ_tend.const_mul 4).mul (tendsto_const_nhds (x := BQ)))
    have hlim : (1 / 2 - 2 * 0) * (Q (M + R) + Q (M - R)) + 4 * 0 * BQ =
        (Q (M + R) + Q (M - R)) / 2 := by ring
    rwa [hlim] at h
  refine ge_of_tendsto hrhs_tend (Eventually.of_forall fun m ↦ ?_)
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact hstep_delta (by simp only [δseq]; positivity) (by
    simp only [δseq]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith)

/-- **Constant-coefficient Kirchheim--Kristensen theorem**: for `1 ≤ n`, finite-dimensional real
normed spaces `V, W, X`, and constant $k$-th order homogeneous operator coefficients `B₁, B₂`
satisfying a global $L^1(\mathbb{R}^n)$ estimate with constant `c ≥ 0`, the pointwise algebraic
norm inequality `‖∑ α, B₂ α (M α)‖ ≤ c * ‖∑ α, B₁ α (M α)‖` holds for every jet `M`. -/
theorem const_kthOrder_norm_le_of_l1_estimate {n k : ℕ} (hn : 1 ≤ n)
    {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype {α : Fin n → ℕ // ∑ i, α i = k}]
    {B₁ : {α : Fin n → ℕ // ∑ i, α i = k} → (V →L[ℝ] W)}
    {B₂ : {α : Fin n → ℕ // ∑ i, α i = k} → (V →L[ℝ] X)}
    {c : ℝ} (hc0 : 0 ≤ c)
    (hEst : ∀ φ : EuclideanSpace ℝ (Fin n) → V,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ‖∑ α : {α : Fin n → ℕ // ∑ i, α i = k},
          B₂ α ((List.finRange n).foldr
            (fun i f ↦ (fun g y ↦ fderiv ℝ g y (EuclideanSpace.single i 1))^[α.val i] f)
            φ x)‖) ≤
        c * ∫ x, ‖∑ α : {α : Fin n → ℕ // ∑ i, α i = k},
          B₁ α ((List.finRange n).foldr
            (fun i f ↦ (fun g y ↦ fderiv ℝ g y (EuclideanSpace.single i 1))^[α.val i] f)
            φ x)‖) :
    ∀ M : {α : Fin n → ℕ // ∑ i, α i = k} → V,
      ‖∑ α : {α : Fin n → ℕ // ∑ i, α i = k}, B₂ α (M α)‖ ≤
        c * ‖∑ α : {α : Fin n → ℕ // ∑ i, α i = k}, B₁ α (M α)‖ := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let I := {α : Fin (n' + 1) → ℕ // ∑ i, α i = k}
  let L₁clm : (I → V) →L[ℝ] W := ∑ α : I, (B₁ α).comp (ContinuousLinearMap.proj (R := ℝ) α)
  let L₂clm : (I → V) →L[ℝ] X := ∑ α : I, (B₂ α).comp (ContinuousLinearMap.proj (R := ℝ) α)
  have hL₁_apply (M : I → V) : L₁clm M = ∑ α : I, B₁ α (M α) := by
    simp [L₁clm]
  have hL₂_apply (M : I → V) : L₂clm M = ∑ α : I, B₂ α (M α) := by
    simp [L₂clm]
  let f : (I → V) → ℝ := fun M ↦ c * ‖L₁clm M‖ - ‖L₂clm M‖
  let Lf : ℝ := c * ‖L₁clm‖ + ‖L₂clm‖
  have hLf0 : 0 ≤ Lf := add_nonneg (mul_nonneg hc0 (norm_nonneg _)) (norm_nonneg _)
  have hf_Lip (M₁ M₂ : I → V) : |f M₁ - f M₂| ≤ Lf * ‖M₁ - M₂‖ := by
    have h1 : |‖L₁clm M₁‖ - ‖L₁clm M₂‖| ≤ ‖L₁clm‖ * ‖M₁ - M₂‖ :=
      (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact L₁clm.le_opNorm _)
    have h2 : |‖L₂clm M₁‖ - ‖L₂clm M₂‖| ≤ ‖L₂clm‖ * ‖M₁ - M₂‖ :=
      (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact L₂clm.le_opNorm _)
    have hsub : f M₁ - f M₂ = c * (‖L₁clm M₁‖ - ‖L₁clm M₂‖) - (‖L₂clm M₁‖ - ‖L₂clm M₂‖) := by
      simp only [f]; ring
    rw [hsub]
    calc |c * (‖L₁clm M₁‖ - ‖L₁clm M₂‖) - (‖L₂clm M₁‖ - ‖L₂clm M₂‖)|
        ≤ |c * (‖L₁clm M₁‖ - ‖L₁clm M₂‖)| + |‖L₂clm M₁‖ - ‖L₂clm M₂‖| := abs_sub _ _
      _ = c * |‖L₁clm M₁‖ - ‖L₁clm M₂‖| + |‖L₂clm M₁‖ - ‖L₂clm M₂‖| := by
          rw [abs_mul, abs_of_nonneg hc0]
      _ ≤ c * (‖L₁clm‖ * ‖M₁ - M₂‖) + ‖L₂clm‖ * ‖M₁ - M₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hc0) h2
      _ = Lf * ‖M₁ - M₂‖ := by simp only [Lf]; ring
  have hf_cont : Continuous f := continuous_of_lip hLf0 hf_Lip
  have hf_hom {t : ℝ} (ht : 0 ≤ t) (M : I → V) : f (t • M) = t * f M := by
    simp only [f, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]; ring
  have hf_even (M : I → V) : f (-M) = f M := by
    simp only [f, map_neg, norm_neg]
  have hf_zero : f 0 = 0 := by simp [f]
  have hEst_cube (φ : EuclideanSpace ℝ (Fin (n' + 1)) → V) (hφ : IsTestOnCube φ) :
      0 ≤ ∫ x in unitCube (n' + 1), f (kthJet (k := k) φ x) := by
    have h1_cont : Continuous (fun x ↦ ‖L₁clm (kthJet (k := k) φ x)‖) :=
      (L₁clm.continuous.comp (continuous_kthJet hφ.1)).norm
    have h2_cont : Continuous (fun x ↦ ‖L₂clm (kthJet (k := k) φ x)‖) :=
      (L₂clm.continuous.comp (continuous_kthJet hφ.1)).norm
    have h1_supp : HasCompactSupport (fun x ↦ ‖L₁clm (kthJet (k := k) φ x)‖) :=
      HasCompactSupport.of_support_subset_isCompact hφ.2.1.isCompact fun x hx ↦ by
        by_contra hnot
        have hzero : kthJet (k := k) φ x = 0 := by
          ext α; change seqDeriv (multiIndexList α.1) φ x = 0
          exact image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (tsupport_seqDeriv_subset _ _ h))
        exact hx (by simp [hzero])
    have h2_supp : HasCompactSupport (fun x ↦ ‖L₂clm (kthJet (k := k) φ x)‖) :=
      HasCompactSupport.of_support_subset_isCompact hφ.2.1.isCompact fun x hx ↦ by
        by_contra hnot
        have hzero : kthJet (k := k) φ x = 0 := by
          ext α; change seqDeriv (multiIndexList α.1) φ x = 0
          exact image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (tsupport_seqDeriv_subset _ _ h))
        exact hx (by simp [hzero])
    have h1_int : Integrable (fun x ↦ ‖L₁clm (kthJet (k := k) φ x)‖) volume :=
      h1_cont.integrable_of_hasCompactSupport h1_supp
    have h2_int : Integrable (fun x ↦ ‖L₂clm (kthJet (k := k) φ x)‖) volume :=
      h2_cont.integrable_of_hasCompactSupport h2_supp
    have h1_eq : (∫ x in unitCube (n' + 1), ‖L₁clm (kthJet (k := k) φ x)‖) =
        ∫ x, ‖L₁clm (kthJet (k := k) φ x)‖ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [kthJet_eq_zero_of_notMem_unitCube hφ hx]
    have h2_eq : (∫ x in unitCube (n' + 1), ‖L₂clm (kthJet (k := k) φ x)‖) =
        ∫ x, ‖L₂clm (kthJet (k := k) φ x)‖ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [kthJet_eq_zero_of_notMem_unitCube hφ hx]
    have hsub_int : (∫ x in unitCube (n' + 1), f (kthJet (k := k) φ x)) =
        c * (∫ x in unitCube (n' + 1), ‖L₁clm (kthJet (k := k) φ x)‖) -
          ∫ x in unitCube (n' + 1), ‖L₂clm (kthJet (k := k) φ x)‖ := by
      simp only [f]
      rw [integral_sub (h1_int.integrableOn.const_mul c) h2_int.integrableOn, integral_const_mul]
    rw [hsub_int, h1_eq, h2_eq]
    have hle := hEst φ hφ.1 hφ.2.1
    simp_rw [iterPartial_eq_seqDeriv] at hle
    simp_rw [hL₁_apply, hL₂_apply]
    change 0 ≤ c * (∫ x, ‖∑ α : I, B₁ α (seqDeriv (multiIndexList α.1) φ x)‖) -
      ∫ x, ‖∑ α : I, B₂ α (seqDeriv (multiIndexList α.1) φ x)‖
    linarith
  let Q := quasiconvexEnv f
  have hQ_intOn (M : I → V) {φ : EuclideanSpace ℝ (Fin (n' + 1)) → V} (hφ : IsTestOnCube φ) :
      IntegrableOn (fun x ↦ f (M + kthJet (k := k) φ x)) (unitCube (n' + 1)) volume :=
    integrableOn_unitCube_of_continuous
      (hf_cont.comp (continuous_const.add (continuous_kthJet hφ.1)))
  have hS_ne (M : I → V) :
      ({r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin (n' + 1)) → V,
        IsTestOnCube φ ∧ r = ∫ x in unitCube (n' + 1), f (M + kthJet (k := k) φ x)}).Nonempty :=
    ⟨_, 0, isTestOnCube_zero, rfl⟩
  have hS_bdd (M : I → V) :
      BddBelow {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin (n' + 1)) → V,
        IsTestOnCube φ ∧ r = ∫ x in unitCube (n' + 1), f (M + kthJet (k := k) φ x)} := by
    refine ⟨-Lf * ‖M‖, ?_⟩
    rintro r ⟨φ, hφ, rfl⟩
    have h0 : IntegrableOn (fun x ↦ f (kthJet (k := k) φ x)) (unitCube (n' + 1)) volume := by
      simpa only [zero_add] using hQ_intOn 0 hφ
    have hc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n' + 1)) ↦ Lf * ‖M‖)
        (unitCube (n' + 1)) volume :=
      integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    have hle : (∫ x in unitCube (n' + 1), (f (kthJet (k := k) φ x) - Lf * ‖M‖)) ≤
        ∫ x in unitCube (n' + 1), f (M + kthJet (k := k) φ x) :=
      setIntegral_mono_on (h0.sub hc) (hQ_intOn M hφ)
        (isOpen_unitCube (n' + 1)).measurableSet fun x _ ↦ by
          have hlip := hf_Lip (M + kthJet (k := k) φ x) (kthJet (k := k) φ x)
          rw [add_sub_cancel_right] at hlip
          linarith [(abs_le.mp hlip).1]
    have hsub_eq : (∫ x in unitCube (n' + 1), (f (kthJet (k := k) φ x) - Lf * ‖M‖)) =
        (∫ x in unitCube (n' + 1), f (kthJet (k := k) φ x)) - Lf * ‖M‖ := by
      rw [integral_sub h0 hc, setIntegral_const, smul_eq_mul, Measure.real, volume_unitCube,
        ENNReal.toReal_one, one_mul]
    rw [hsub_eq] at hle
    linarith [hEst_cube φ hφ]
  have hQ_le_int (M : I → V) {φ : EuclideanSpace ℝ (Fin (n' + 1)) → V} (hφ : IsTestOnCube φ) :
      Q M ≤ ∫ x in unitCube (n' + 1), f (M + kthJet (k := k) φ x) :=
    csInf_le (hS_bdd M) ⟨φ, hφ, rfl⟩
  have hQ_le_f (M : I → V) : Q M ≤ f M := by
    have h := hQ_le_int M isTestOnCube_zero
    have h0 : kthJet (k := k) (0 : EuclideanSpace ℝ (Fin (n' + 1)) → V) = 0 := by
      ext x α; simp [kthJet, seqDeriv_zero]
    simpa [h0, setIntegral_const, Measure.real, volume_unitCube] using h
  have hQ_zero : Q 0 = 0 := by
    apply le_antisymm
    · exact (hQ_le_f 0).trans_eq hf_zero
    · refine le_csInf (hS_ne 0) ?_
      rintro r ⟨φ, hφ, rfl⟩
      simpa only [zero_add] using hEst_cube φ hφ
  have hQ_Lip (M₁ M₂ : I → V) : |Q M₁ - Q M₂| ≤ Lf * ‖M₁ - M₂‖ := by
    have hdir (A B : I → V) : Q A - Q B ≤ Lf * ‖A - B‖ := by
      have hle : Q A - Lf * ‖A - B‖ ≤ Q B := by
        refine le_csInf (hS_ne B) ?_
        rintro r ⟨φ, hφ, rfl⟩
        have h1 := hQ_le_int A hφ
        have hc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n' + 1)) ↦ Lf * ‖A - B‖)
            (unitCube (n' + 1)) volume :=
          integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
        have h2 : (∫ x in unitCube (n' + 1), f (A + kthJet (k := k) φ x)) ≤
            ∫ x in unitCube (n' + 1), (f (B + kthJet (k := k) φ x) + Lf * ‖A - B‖) :=
          setIntegral_mono_on (hQ_intOn A hφ) ((hQ_intOn B hφ).add hc)
            (isOpen_unitCube (n' + 1)).measurableSet fun x _ ↦ by
              have hlip := hf_Lip (A + kthJet (k := k) φ x) (B + kthJet (k := k) φ x)
              rw [add_sub_add_right_eq_sub] at hlip
              linarith [(abs_le.mp hlip).2]
        have hadd_eq : (∫ x in unitCube (n' + 1),
            (f (B + kthJet (k := k) φ x) + Lf * ‖A - B‖)) =
            (∫ x in unitCube (n' + 1), f (B + kthJet (k := k) φ x)) + Lf * ‖A - B‖ := by
          rw [integral_add (hQ_intOn B hφ) hc, setIntegral_const, smul_eq_mul, Measure.real,
            volume_unitCube, ENNReal.toReal_one, one_mul]
        linarith [h1, h2, hadd_eq]
      linarith
    have h1 := hdir M₁ M₂
    have h2 := hdir M₂ M₁
    rw [norm_sub_rev] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hQ_cont : Continuous Q := continuous_of_lip hLf0 hQ_Lip
  have hQ_hom {t : ℝ} (ht : 0 ≤ t) (M : I → V) : Q (t • M) = t * Q M := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [hQ_zero]
    · apply le_antisymm
      · have hle : t⁻¹ * Q (t • M) ≤ Q M := by
          refine le_csInf (hS_ne M) ?_
          rintro r ⟨φ, hφ, rfl⟩
          have h1 := hQ_le_int (t • M) (isTestOnCube_smul t hφ)
          have hjet (x : EuclideanSpace ℝ (Fin (n' + 1))) :
              t • M + kthJet (k := k) (fun y ↦ t • φ y) x = t • (M + kthJet (k := k) φ x) := by
            ext α
            have hsm := congrFun (seqDeriv_smul (multiIndexList α.1) t hφ.1) x
            simpa only [kthJet, Pi.add_apply, Pi.smul_apply, smul_add] using
              congrArg (fun z ↦ t • M α + z) hsm
          simp_rw [hjet, hf_hom ht] at h1
          rw [integral_const_mul] at h1
          have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht)
          rwa [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hmul
        have hmul := mul_le_mul_of_nonneg_left hle ht
        rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
      · refine le_csInf (hS_ne (t • M)) ?_
        rintro r ⟨φ, hφ, rfl⟩
        have h1 := hQ_le_int M (isTestOnCube_smul t⁻¹ hφ)
        have hjet (x : EuclideanSpace ℝ (Fin (n' + 1))) :
            M + kthJet (k := k) (fun y ↦ t⁻¹ • φ y) x = t⁻¹ • (t • M + kthJet (k := k) φ x) := by
          ext α
          have hsm := congrFun (seqDeriv_smul (multiIndexList α.1) t⁻¹ hφ.1) x
          simp only [kthJet, Pi.add_apply, Pi.smul_apply, hsm, smul_add, inv_smul_smul₀ ht_pos.ne']
        simp_rw [hjet, hf_hom (inv_nonneg.mpr ht)] at h1
        rw [integral_const_mul] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 ht
        rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
  have hQ_even (M : I → V) : Q (-M) = Q M := by
    have hdir (A : I → V) : Q (-A) ≤ Q A := by
      refine le_csInf (hS_ne A) ?_
      rintro r ⟨φ, hφ, rfl⟩
      have h1 := hQ_le_int (-A) (isTestOnCube_smul (-1) hφ)
      have hjet (x : EuclideanSpace ℝ (Fin (n' + 1))) :
          -A + kthJet (k := k) (fun y ↦ (-1 : ℝ) • φ y) x = -(A + kthJet (k := k) φ x) := by
        ext α
        have hsm := congrFun (seqDeriv_smul (multiIndexList α.1) (-1) hφ.1) x
        simp only [kthJet, Pi.add_apply, Pi.neg_apply]
        rw [hsm, neg_one_smul, neg_add]
      simp_rw [hjet, hf_even] at h1
      exact h1
    exact le_antisymm (hdir M) (by simpa using hdir (-M))
  have hQ_rankOne_mid (M : I → V) (ξ : EuclideanSpace ℝ (Fin (n' + 1))) (hξ : ξ ≠ 0) (v : V) :
      Q M ≤ (Q (M + rankOneTensor k ξ v) + Q (M - rankOneTensor k ξ v)) / 2 :=
    rankOne_midpoint_le_of_subavg hLf0 hQ_Lip
      (fun A φ hφ ↦ quasiconvexEnv_subavg hLf0 hf_Lip hEst_cube hQ_Lip A hφ) M ξ hξ v
  obtain ⟨N, b, ξ, v, hξ, hbj⟩ := exists_rankOne_basis (k := k) (V := V) (Nat.succ_pos n')
  let g : (Fin N → ℝ) → ℝ := fun u ↦ Q (b.equivFun.symm u)
  let Bmap : (Fin N → ℝ) →L[ℝ] (I → V) := b.equivFun.symm.toLinearMap.toContinuousLinearMap
  have hg_Lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Fin N → ℝ, |g x - g y| ≤ L * ‖x - y‖ := by
    refine ⟨Lf * ‖Bmap‖, mul_nonneg hLf0 (norm_nonneg _), fun x y ↦ ?_⟩
    calc |g x - g y| ≤ Lf * ‖b.equivFun.symm x - b.equivFun.symm y‖ := hQ_Lip _ _
      _ = Lf * ‖Bmap (x - y)‖ := by rw [← map_sub]; rfl
      _ ≤ Lf * (‖Bmap‖ * ‖x - y‖) := mul_le_mul_of_nonneg_left (Bmap.le_opNorm _) hLf0
      _ = (Lf * ‖Bmap‖) * ‖x - y‖ := (mul_assoc _ _ _).symm
  have hg_cont : Continuous g := hQ_cont.comp Bmap.continuous
  have hg_even (u : Fin N → ℝ) : g (-u) = g u := by simp only [g, map_neg, hQ_even]
  have hg_hom (t : ℝ) (ht : 0 ≤ t) (u : Fin N → ℝ) : g (t • u) = t * g u := by
    simp only [g, map_smul, hQ_hom ht]
  have hg_sep (j : Fin N) (u : Fin N → ℝ) :
      ConvexOn ℝ Set.univ (fun t ↦ g (Function.update u j t)) := by
    refine convexOn_univ_of_continuous_midpoint_le
      (hg_cont.comp (continuous_const.update j continuous_id)) fun s t ↦ ?_
    let M : I → V := b.equivFun.symm (Function.update u j ((s + t) / 2))
    have hupd_add (r : ℝ) :
        Function.update u j ((s + t) / 2 + r) =
          Function.update u j ((s + t) / 2) + r • Pi.single j (1 : ℝ) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    have hsingle : b.equivFun.symm (Pi.single j (1 : ℝ)) = b j := by
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      ext i
      simp [Pi.single_apply, eq_comm]
    have hs_eq : b.equivFun.symm (Function.update u j s) =
        M + rankOneTensor k (ξ j) (((s - t) / 2) • v j) := by
      have h1 : s = (s + t) / 2 + (s - t) / 2 := by ring
      conv_lhs => rw [h1, hupd_add, map_add, map_smul, hsingle, hbj j]
      ext α
      simp only [M, Pi.add_apply, Pi.smul_apply, rankOneTensor_apply]
      rw [smul_comm]
    have ht_eq : b.equivFun.symm (Function.update u j t) =
        M - rankOneTensor k (ξ j) (((s - t) / 2) • v j) := by
      have h1 : t = (s + t) / 2 + -((s - t) / 2) := by ring
      conv_lhs => rw [h1, hupd_add, map_add, map_smul, hsingle, hbj j, neg_smul, ← sub_eq_add_neg]
      ext α
      simp only [M, Pi.sub_apply, Pi.smul_apply, rankOneTensor_apply]
      rw [smul_comm]
    simpa only [g, hs_eq, ht_eq] using hQ_rankOne_mid M (ξ j) (hξ j) (((s - t) / 2) • v j)
  have hg_nonneg : ∀ u : Fin N → ℝ, 0 ≤ g u :=
    nonneg_of_even_separately_convex_posHom hg_Lip hg_hom hg_even hg_sep
  intro M
  have h0 : 0 ≤ Q M := by
    have := hg_nonneg (b.equivFun M)
    simpa only [g, LinearEquiv.symm_apply_apply] using this
  have hle : Q M ≤ f M := hQ_le_f M
  have hf_nn : 0 ≤ f M := h0.trans hle
  rw [← hL₁_apply M, ← hL₂_apply M]
  linarith [show f M = c * ‖L₁clm M‖ - ‖L₂clm M‖ from rfl]

end ConstantCoefficient

/-! ### Section 2: Variable-Coefficient Lebesgue-Point Blow-Up and $L^\infty$ Factorization -/

section VariableCoefficient

/-- At a simultaneous Lebesgue point `x₀` of `A₁` and `A₂`, blowing up test fields around `x₀`
transfers a global variable-coefficient `L¹` estimate to the frozen operators at `x₀`. -/
private theorem lebesgue_point_blowup_const_est {n' k : ℕ} {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype {α : Fin (n' + 1) → ℕ // ∑ i, α i = k}]
    {A₁ : {α : Fin (n' + 1) → ℕ // ∑ i, α i = k} → EuclideanSpace ℝ (Fin (n' + 1)) → (V →L[ℝ] W)}
    {A₂ : {α : Fin (n' + 1) → ℕ // ∑ i, α i = k} → EuclideanSpace ℝ (Fin (n' + 1)) → (V →L[ℝ] X)}
    (hA₁ : ∀ α, LocallyIntegrable (A₁ α) volume)
    (hA₂ : ∀ α, LocallyIntegrable (A₂ α) volume)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hEst_bochner : ∀ φ : EuclideanSpace ℝ (Fin (n' + 1)) → V,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, ‖∑ α : {α : Fin (n' + 1) → ℕ // ∑ i, α i = k},
          A₂ α x (seqDeriv (multiIndexList α.1) φ x)‖) ≤
        c * ∫ x, ‖∑ α : {α : Fin (n' + 1) → ℕ // ∑ i, α i = k},
          A₁ α x (seqDeriv (multiIndexList α.1) φ x)‖)
    {x₀ : EuclideanSpace ℝ (Fin (n' + 1))}
    (hx₀₁ : ∀ α (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
      (∀ᶠ m in atTop, x₀ ∈ closedBall x₀ (1 * δ m)) →
      Tendsto (fun m ↦ ⨍ y in closedBall x₀ (δ m), ‖A₁ α y - A₁ α x₀‖) atTop (𝓝 0))
    (hx₀₂ : ∀ α (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
      (∀ᶠ m in atTop, x₀ ∈ closedBall x₀ (1 * δ m)) →
      Tendsto (fun m ↦ ⨍ y in closedBall x₀ (δ m), ‖A₂ α y - A₂ α x₀‖) atTop (𝓝 0))
    (φ : EuclideanSpace ℝ (Fin (n' + 1)) → V)
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    (∫ y, ‖∑ α : {α : Fin (n' + 1) → ℕ // ∑ i, α i = k},
        A₂ α x₀ ((List.finRange (n' + 1)).foldr
          (fun i f ↦ (fun g z ↦ fderiv ℝ g z (EuclideanSpace.single i 1))^[α.1 i] f) φ y)‖) ≤
      c * ∫ y, ‖∑ α : {α : Fin (n' + 1) → ℕ // ∑ i, α i = k},
        A₁ α x₀ ((List.finRange (n' + 1)).foldr
          (fun i f ↦ (fun g z ↦ fderiv ℝ g z (EuclideanSpace.single i 1))^[α.1 i] f) φ y)‖ := by
  let I := {α : Fin (n' + 1) → ℕ // ∑ i, α i = k}
  simp_rw [iterPartial_eq_seqDeriv]
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n' + 1)))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsuppR : tsupport φ ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hex_M (α : I) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖seqDeriv (multiIndexList α.1) φ y‖ ≤ M := by
    obtain ⟨M₀, hM₀⟩ := hφ_supp.exists_bound_of_continuousOn
      (contDiff_seqDeriv (multiIndexList α.1) hφ_cd).continuous.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun y ↦ ?_⟩
    by_cases hy : y ∈ tsupport φ
    · exact (hM₀ y hy).trans (le_max_left _ _)
    · have hnot : y ∉ tsupport (seqDeriv (multiIndexList α.1) φ) :=
        fun h ↦ hy (tsupport_seqDeriv_subset _ _ h)
      rw [image_eq_zero_of_notMem_tsupport hnot, norm_zero]
      exact le_max_right _ _
  choose Mφ _ hMφ using hex_M
  let r : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)
  have hr_pos (m : ℕ) : 0 < r m := by positivity
  let δ : ℕ → ℝ := fun m ↦ r m * R
  have hδ_pos (m : ℕ) : 0 < δ m := mul_pos (hr_pos m) hR_pos
  have hδ_tend : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (.of_forall fun m ↦ hδ_pos m)
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * R) atTop (𝓝 (0 * R)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const R
    simpa only [δ, r, one_div, zero_mul] using h1
  have hmem_ball : ∀ᶠ m in atTop, x₀ ∈ closedBall x₀ (1 * δ m) :=
    .of_forall fun m ↦ mem_closedBall_self (by linarith [hδ_pos m])
  let Cvol : ℝ := R ^ (n' + 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n' + 1))) 1)
  have hvol_ball (m : ℕ) :
      volume.real (closedBall x₀ (δ m)) = (r m) ^ (n' + 1) * Cvol := by
    rw [Measure.addHaar_real_closedBall volume x₀ (hδ_pos m).le, finrank_euclideanSpace_fin]
    simp only [δ, Cvol, mul_pow, mul_assoc]
  have hC_ne : Cvol ≠ 0 := by
    intro h0
    have hpos : 0 < volume (closedBall x₀ (δ 0)) :=
      lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self (hδ_pos 0)⟩)
        (measure_mono ball_subset_closedBall)
    have hfin : volume (closedBall x₀ (δ 0)) ≠ ⊤ :=
      (isCompact_closedBall x₀ (δ 0)).measure_lt_top.ne
    have hne : volume.real (closedBall x₀ (δ 0)) ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', hfin⟩
    exact hne (by rw [hvol_ball 0, h0, mul_zero])
  have herr_eq₁ (m : ℕ) (α : I) :
      ((r m) ^ (n' + 1))⁻¹ * (Mφ α * ∫ x in closedBall x₀ (δ m), ‖A₁ α x - A₁ α x₀‖) =
        Mφ α * Cvol * ⨍ x in closedBall x₀ (δ m), ‖A₁ α x - A₁ α x₀‖ := by
    rw [setAverage_eq, smul_eq_mul, hvol_ball m]
    have hrm_ne : (r m) ^ (n' + 1) ≠ 0 := (pow_pos (hr_pos m) _).ne'
    field_simp [hrm_ne, hC_ne]
  have herr_eq₂ (m : ℕ) (α : I) :
      ((r m) ^ (n' + 1))⁻¹ * (Mφ α * ∫ x in closedBall x₀ (δ m), ‖A₂ α x - A₂ α x₀‖) =
        Mφ α * Cvol * ⨍ x in closedBall x₀ (δ m), ‖A₂ α x - A₂ α x₀‖ := by
    rw [setAverage_eq, smul_eq_mul, hvol_ball m]
    have hrm_ne : (r m) ^ (n' + 1) ≠ 0 := (pow_pos (hr_pos m) _).ne'
    field_simp [hrm_ne, hC_ne]
  let I₁ : ℝ := ∫ y, ‖∑ α : I, A₁ α x₀ (seqDeriv (multiIndexList α.1) φ y)‖
  let I₂ : ℝ := ∫ y, ‖∑ α : I, A₂ α x₀ (seqDeriv (multiIndexList α.1) φ y)‖
  let E₁ : ℕ → ℝ := fun m ↦ ∑ α : I,
    Mφ α * Cvol * ⨍ x in closedBall x₀ (δ m), ‖A₁ α x - A₁ α x₀‖
  let E₂ : ℕ → ℝ := fun m ↦ ∑ α : I,
    Mφ α * Cvol * ⨍ x in closedBall x₀ (δ m), ‖A₂ α x - A₂ α x₀‖
  have hstep (m : ℕ) : I₂ - E₂ m ≤ c * (I₁ + E₁ m) := by
    let ψm : EuclideanSpace ℝ (Fin (n' + 1)) → V :=
      fun x ↦ ((r m) ^ k) • φ ((r m)⁻¹ • (x - x₀))
    have haff_cd : ContDiff ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin (n' + 1)) ↦ (r m)⁻¹ • x + (-((r m)⁻¹ • x₀))) :=
      (((r m)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n' + 1)))).contDiff).add
        contDiff_const
    have hψm_eq : ψm = fun x ↦ ((r m) ^ k) • φ ((r m)⁻¹ • x + (-((r m)⁻¹ • x₀))) := by
      ext x; simp only [ψm]; rw [smul_sub, sub_eq_add_neg]
    have hψm_cd : ContDiff ℝ ∞ ψm := by
      rw [hψm_eq]; exact contDiff_const.smul (hφ_cd.comp haff_cd)
    have hψm_supp : HasCompactSupport ψm := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (δ m))
        (subset_closure.trans ((tsupport_smul_subset_right _ _).trans
          ((tsupport_comp_subset_preimage φ (by fun_prop)).trans fun x hx ↦ ?_)))
      have hmem : (r m)⁻¹ • (x - x₀) ∈ closedBall 0 R := hsuppR hx
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hr_pos m))] at hmem
      rw [mem_closedBall, dist_eq_norm]
      calc ‖x - x₀‖ = r m * ((r m)⁻¹ * ‖x - x₀‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ (hr_pos m).ne', one_mul]
        _ ≤ r m * R := mul_le_mul_of_nonneg_left hmem (hr_pos m).le
    have hboch := hEst_bochner ψm hψm_cd hψm_supp
    have hbd₁ := abs_integral_kthOrder_sub_frozen_le hA₁ x₀ hφ_cd (hr_pos m) hsuppR hMφ
    have hbd₂ := abs_integral_kthOrder_sub_frozen_le hA₂ x₀ hφ_cd (hr_pos m) hsuppR hMφ
    have hrn_pos : (0 : ℝ) < (r m) ^ (n' + 1) := pow_pos (hr_pos m) _
    have hcomb : (r m) ^ (n' + 1) * I₂ -
        (∑ α : I, Mφ α * ∫ x in closedBall x₀ (δ m), ‖A₂ α x - A₂ α x₀‖) ≤
        c * ((r m) ^ (n' + 1) * I₁ +
          ∑ α : I, Mφ α * ∫ x in closedBall x₀ (δ m), ‖A₁ α x - A₁ α x₀‖) := by
      have h1 := (abs_le.mp hbd₁).2
      have h2 := (abs_le.mp hbd₂).1
      nlinarith [hboch, h1, h2, hc0]
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hrn_pos.le)
    have hlhs : ((r m) ^ (n' + 1))⁻¹ * ((r m) ^ (n' + 1) * I₂ -
        ∑ α : I, Mφ α * ∫ x in closedBall x₀ (δ m), ‖A₂ α x - A₂ α x₀‖) = I₂ - E₂ m := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hrn_pos.ne', one_mul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun α _ ↦ herr_eq₂ m α
    have hrhs : ((r m) ^ (n' + 1))⁻¹ * (c * ((r m) ^ (n' + 1) * I₁ +
        ∑ α : I, Mφ α * ∫ x in closedBall x₀ (δ m), ‖A₁ α x - A₁ α x₀‖)) =
        c * (I₁ + E₁ m) := by
      rw [mul_left_comm, mul_add, ← mul_assoc, inv_mul_cancel₀ hrn_pos.ne', one_mul,
        Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun α _ ↦ herr_eq₁ m α
    linarith [hmul, hlhs, hrhs]
  have htend_sum_zero {g : I → ℕ → ℝ} (hg : ∀ α, Tendsto (g α) atTop (𝓝 0)) :
      Tendsto (fun m ↦ ∑ α : I, g α m) atTop (𝓝 0) := by
    suffices ∀ s : Finset I, Tendsto (fun m ↦ ∑ α ∈ s, g α m) atTop (𝓝 0) from this Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa only [add_zero] using (hg a).add ih
  have hE₁_tend : Tendsto E₁ atTop (𝓝 0) :=
    htend_sum_zero fun α ↦ by
      simpa only [mul_zero] using (hx₀₁ α δ hδ_tend hmem_ball).const_mul (Mφ α * Cvol)
  have hE₂_tend : Tendsto E₂ atTop (𝓝 0) :=
    htend_sum_zero fun α ↦ by
      simpa only [mul_zero] using (hx₀₂ α δ hδ_tend hmem_ball).const_mul (Mφ α * Cvol)
  have hlhs_tend : Tendsto (fun m ↦ I₂ - E₂ m) atTop (𝓝 I₂) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := I₂)).sub hE₂_tend
  have hrhs_tend : Tendsto (fun m ↦ c * (I₁ + E₁ m)) atTop (𝓝 (c * I₁)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := I₁)).add hE₁_tend).const_mul c
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (.of_forall hstep)

/-- **Kirchheim--Kristensen $L^1$-estimate factorization theorem (necessity)**: for locally
integrable $k$-th order homogeneous variable-coefficient linear differential operators `A₁(D)` and
`A₂(D)` between finite-dimensional real normed spaces `V, W, X` over `ℝⁿ`, a uniform global
$L^1(\mathbb{R}^n)$ domination estimate on smooth compactly supported test fields implies an
$L^\infty(\mathbb{R}^n; \mathcal{L}(W, X))$ factorization of the coefficients almost everywhere. -/
theorem kirchheim_kristensen_l1_factorization
    {n k : ℕ} {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype {α : Fin n → ℕ // ∑ i, α i = k}]
    {A₁ : {α : Fin n → ℕ // ∑ i, α i = k} → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] W)}
    {A₂ : {α : Fin n → ℕ // ∑ i, α i = k} → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] X)}
    (hA₁ : ∀ α, LocallyIntegrable (A₁ α) volume)
    (hA₂ : ∀ α, LocallyIntegrable (A₂ α) volume)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hEst : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), V),
      eLpNorm (fun x ↦ ∑ α : {α : Fin n → ℕ // ∑ i, α i = k},
          A₂ α x ((List.finRange n).foldr
            (fun i f ↦ (fun g y ↦ fderiv ℝ g y (EuclideanSpace.single i 1))^[α.val i] f)
            φ x)) 1 volume ≤
        ENNReal.ofReal c * eLpNorm (fun x ↦ ∑ α : {α : Fin n → ℕ // ∑ i, α i = k},
          A₁ α x ((List.finRange n).foldr
            (fun i f ↦ (fun g y ↦ fderiv ℝ g y (EuclideanSpace.single i 1))^[α.val i] f)
            φ x)) 1 volume) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∃ C : EuclideanSpace ℝ (Fin n) → (W →L[ℝ] X),
      AEStronglyMeasurable C volume ∧ (∀ᵐ x ∂volume, ‖C x‖ ≤ c') ∧
      ∀ α, ∀ᵐ x ∂volume, A₂ α x = (C x).comp (A₁ α x) := by
  let I := {α : Fin n → ℕ // ∑ i, α i = k}
  have hEst_bochner (φ : EuclideanSpace ℝ (Fin n) → V)
      (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
      (∫ x, ‖∑ α : I, A₂ α x (seqDeriv (multiIndexList α.1) φ x)‖) ≤
        c * ∫ x, ‖∑ α : I, A₁ α x (seqDeriv (multiIndexList α.1) φ x)‖ := by
    let φt : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), V) :=
      ⟨φ, hφ_cd, hφ_supp, subset_univ _⟩
    have h1 := hEst φt
    have heq₁ : (fun x ↦ ∑ α : I, A₁ α x ((List.finRange n).foldr
        (fun i f ↦ (fun g y ↦ fderiv ℝ g y (EuclideanSpace.single i 1))^[α.1 i] f) φ x)) =
        fun x ↦ ∑ α : I, A₁ α x (seqDeriv (multiIndexList α.1) φ x) := by
      ext x; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [iterPartial_eq_seqDeriv]
    have heq₂ : (fun x ↦ ∑ α : I, A₂ α x ((List.finRange n).foldr
        (fun i f ↦ (fun g y ↦ fderiv ℝ g y (EuclideanSpace.single i 1))^[α.1 i] f) φ x)) =
        fun x ↦ ∑ α : I, A₂ α x (seqDeriv (multiIndexList α.1) φ x) := by
      ext x; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [iterPartial_eq_seqDeriv]
    change eLpNorm (fun x ↦ ∑ α : I, A₂ α x ((List.finRange n).foldr
        (fun i f ↦ (fun g y ↦ fderiv ℝ g y (EuclideanSpace.single i 1))^[α.1 i] f) φ x))
        1 volume ≤
      ENNReal.ofReal c * eLpNorm (fun x ↦ ∑ α : I, A₁ α x ((List.finRange n).foldr
        (fun i f ↦ (fun g y ↦ fderiv ℝ g y (EuclideanSpace.single i 1))^[α.1 i] f) φ x))
        1 volume at h1
    rw [heq₁, heq₂] at h1
    have hint₁ := integrable_locInt_kthOrder hA₁ hφ_cd hφ_supp
    have hint₂ := integrable_locInt_kthOrder hA₂ hφ_cd hφ_supp
    rw [eLpNorm_one_eq_lintegral_eNorm hint₁.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hint₂.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint₁,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint₂,
      ← ENNReal.ofReal_mul hc0] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hc0 (integral_nonneg fun _ ↦ norm_nonneg _))).mp h1
  let L₁ : EuclideanSpace ℝ (Fin n) → ((I → V) →L[ℝ] W) :=
    fun x ↦ ∑ α : I, (A₁ α x).comp (ContinuousLinearMap.proj α)
  let L₂ : EuclideanSpace ℝ (Fin n) → ((I → V) →L[ℝ] X) :=
    fun x ↦ ∑ α : I, (A₂ α x).comp (ContinuousLinearMap.proj α)
  have hL₁_apply (x : EuclideanSpace ℝ (Fin n)) (M : I → V) : L₁ x M = ∑ α : I, A₁ α x (M α) := by
    simp [L₁]
  have hL₂_apply (x : EuclideanSpace ℝ (Fin n)) (M : I → V) : L₂ x M = ∑ α : I, A₂ α x (M α) := by
    simp [L₂]
  have hL₁_meas : AEStronglyMeasurable L₁ volume := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun α _ ↦ ?_
    let P : (V →L[ℝ] W) →L[ℝ] ((I → V) →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ (I → V) V W).flip (ContinuousLinearMap.proj α)
    exact P.continuous.comp_aestronglyMeasurable (hA₁ α).aestronglyMeasurable
  have hL₂_meas : AEStronglyMeasurable L₂ volume := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun α _ ↦ ?_
    let P : (V →L[ℝ] X) →L[ℝ] ((I → V) →L[ℝ] X) :=
      (ContinuousLinearMap.compL ℝ (I → V) V X).flip (ContinuousLinearMap.proj α)
    exact P.continuous.comp_aestronglyMeasurable (hA₂ α).aestronglyMeasurable
  have hdom : ∀ᵐ x ∂volume, ∀ M : I → V, ‖L₂ x M‖ ≤ c * ‖L₁ x M‖ := by
    cases n with
    | zero =>
      refine Filter.Eventually.of_forall fun x M ↦ ?_
      by_cases hk : k = 0
      · subst hk
        let α₀ : I := ⟨Fin.elim0, by simp⟩
        have huniq (α : I) : α = α₀ := Subtype.ext (funext fun i ↦ Fin.elim0 i)
        have hx0 (y : EuclideanSpace ℝ (Fin 0)) : y = x := by ext i; exact Fin.elim0 i
        let φ : EuclideanSpace ℝ (Fin 0) → V := fun _ ↦ M α₀
        have hφ_supp : HasCompactSupport φ :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox 0 0 1)
            fun _ _ ↦ mem_closedBox.mpr fun i ↦ Fin.elim0 i
        have hboch := hEst_bochner φ contDiff_const hφ_supp
        have hvol0 : volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
          have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = unitCube 0 := by
            ext y; simp [mem_unitCube]
          rw [Measure.real, huniv, volume_unitCube 0, ENNReal.toReal_one]
        have hnil : multiIndexList α₀.1 = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_multiIndexList, α₀.2])
        have hseq (α : I) (y : EuclideanSpace ℝ (Fin 0)) :
            seqDeriv (multiIndexList α.1) φ y = M α := by
          rw [huniq α, hnil, seqDeriv_nil]
        simp_rw [hseq, hx0, ← hL₁_apply, ← hL₂_apply] at hboch
        rw [integral_const, integral_const, hvol0, one_smul, one_smul] at hboch
        exact hboch
      · have hemp : IsEmpty I := ⟨fun α ↦ hk (by simpa using α.2.symm)⟩
        have h0 : L₂ x M = 0 := by rw [hL₂_apply]; simp
        rw [h0, norm_zero]
        exact mul_nonneg hc0 (norm_nonneg _)
    | succ n' =>
      have hleb₁ : ∀ᵐ x₀ ∂volume, ∀ α : I,
          ∀ (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
            (∀ᶠ m in atTop, x₀ ∈ closedBall x₀ (1 * δ m)) →
            Tendsto (fun m ↦ ⨍ y in closedBall x₀ (δ m), ‖A₁ α y - A₁ α x₀‖) atTop (𝓝 0) := by
        rw [ae_all_iff]
        intro α
        filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume (hA₁ α) 1]
          with x₀ hx₀ δ hδ hm
        exact hx₀ (fun _ ↦ x₀) δ hδ hm
      have hleb₂ : ∀ᵐ x₀ ∂volume, ∀ α : I,
          ∀ (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
            (∀ᶠ m in atTop, x₀ ∈ closedBall x₀ (1 * δ m)) →
            Tendsto (fun m ↦ ⨍ y in closedBall x₀ (δ m), ‖A₂ α y - A₂ α x₀‖) atTop (𝓝 0) := by
        rw [ae_all_iff]
        intro α
        filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume (hA₂ α) 1]
          with x₀ hx₀ δ hδ hm
        exact hx₀ (fun _ ↦ x₀) δ hδ hm
      filter_upwards [hleb₁, hleb₂] with x₀ hx₀₁ hx₀₂ M
      rw [hL₁_apply, hL₂_apply]
      exact const_kthOrder_norm_le_of_l1_estimate (Nat.succ_pos n') hc0
        (lebesgue_point_blowup_const_est hA₁ hA₂ hc0 hEst_bochner hx₀₁ hx₀₂) M
  obtain ⟨c', hc'0, C, hC_meas, hC_norm, hC_fac⟩ :=
    exists_measurable_bounded_factorization_of_ae_norm_le hL₁_meas hL₂_meas hc0 hdom
  refine ⟨c', hc'0, C, hC_meas, hC_norm, fun α ↦ ?_⟩
  filter_upwards [hC_fac] with x hx
  ext v
  have h1 := congrArg (fun T : (I → V) →L[ℝ] X ↦ T (Pi.single α v)) hx
  have hL₁_s : L₁ x (Pi.single α v) = A₁ α x v := by
    rw [hL₁_apply, Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [Pi.single_eq_of_ne hβα]
    · intro h; exact absurd (Finset.mem_univ α) h
  have hL₂_s : L₂ x (Pi.single α v) = A₂ α x v := by
    rw [hL₂_apply, Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [Pi.single_eq_of_ne hβα]
    · intro h; exact absurd (Finset.mem_univ α) h
  simpa only [ContinuousLinearMap.comp_apply, hL₁_s, hL₂_s] using h1

end VariableCoefficient

end PaperLib
