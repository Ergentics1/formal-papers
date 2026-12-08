module

public import PaperLib.Combinatorics.MatroidHodge.LorentzianProduct
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.MatroidHodge.KahlerPackage
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Exponential Generating Polynomials of M-Convex Sets and Strong Log-Concavity

Develops two central structural theorems of Brändén–Huh on Lorentzian polynomials:
1. **Exponential generating polynomials of finite $\mathrm{M}$-convex sets**
   (`MvPolynomial.expGenPoly`, `MvPolynomial.isLorentzian_expGenPoly`): for every finite
   $\mathrm{M}$-convex set $J \subseteq (I \to_0 \mathbb{N})$ of uniform degree $d$, the
   exponential generating polynomial $\sum_{m \in J} \frac{1}{m!} x^m$ is Lorentzian of degree $d$
   over every linearly ordered field $K$.
2. **Equivalence of Lorentzian and strongly log-concave homogeneous polynomials over $\mathbb{R}$**
   (`MvPolynomial.IsStronglyLogConcave`, `MvPolynomial.isLorentzian_iff_isStronglyLogConcave`),
   together with root concavity (`MvPolynomial.IsStronglyLogConcave.concaveOn_rpow_inv`) and the
   linearized product-moment bound (`MvPolynomial.IsStronglyLogConcave.eval_le_pow_sum_pderiv_one`).

## Main declarations

- `MvPolynomial.expGenPoly`, `MvPolynomial.coeff_expGenPoly`, `MvPolynomial.support_expGenPoly`,
  `MvPolynomial.isHomogeneous_expGenPoly`, `MvPolynomial.coeff_expGenPoly_nonneg`,
  `MvPolynomial.pderiv_expGenPoly`, `MvPolynomial.isLorentzian_expGenPoly`.
- `MvPolynomial.IsStronglyLogConcave`, `MvPolynomial.isStronglyLogConcave_def`,
  `MvPolynomial.isStronglyLogConcave_iff`, `MvPolynomial.IsStronglyLogConcave.{coeff_nonneg,
  concaveOn_log_eval, pderiv, iterPDeriv, smul_of_nonneg}`, `MvPolynomial.eval_pos_of_ne_zero`.
- `MvPolynomial.IsLorentzian.{concaveOn_log_eval, isStronglyLogConcave}`,
  `MvPolynomial.IsStronglyLogConcave.isLorentzian`,
  `MvPolynomial.isLorentzian_iff_isStronglyLogConcave`.
- `MvPolynomial.IsStronglyLogConcave.{concaveOn_rpow_inv, eval_le_pow_sum_pderiv_one}`,
  `MvPolynomial.exists_nontrivial_isStronglyLogConcave`,
  `MvPolynomial.exists_nontrivial_not_isStronglyLogConcave`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix

namespace MvPolynomial

/-! ### 1. Exponential Generating Polynomials of M-Convex Sets -/

section ExpGenPoly

/-- The exponential generating polynomial $\sum_{m \in J} \frac{1}{m!} x^m \in K[x_i : i \in I]$
associated to a finite multi-index set $J \subseteq (I \to_0 \mathbb{N})$. -/
noncomputable def expGenPoly {I K : Type*} [Field K] (J : Finset (I →₀ ℕ)) : MvPolynomial I K :=
  ∑ m ∈ J, monomial m ((m.prod fun _ k ↦ (k.factorial : K))⁻¹)

/-- Definitional unfolding of `MvPolynomial.expGenPoly`. -/
lemma expGenPoly_def {I K : Type*} [Field K] (J : Finset (I →₀ ℕ)) :
    expGenPoly (K := K) J = ∑ m ∈ J, monomial m ((m.prod fun _ k ↦ (k.factorial : K))⁻¹) := rfl

private lemma factorial_prod_ne_zero {I K : Type*} [Field K] [CharZero K] (m : I →₀ ℕ) :
    (m.prod fun _ k ↦ (k.factorial : K)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private lemma factorial_prod_pos {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m : I →₀ ℕ) : (0 : K) < m.prod fun _ k ↦ (k.factorial : K) :=
  Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)

private lemma factorial_prod_add_single {I K : Type*} [Field K] (m : I →₀ ℕ) (i : I) :
    ((m + Finsupp.single i 1).prod fun _ k ↦ (k.factorial : K)) =
      (m.prod fun _ k ↦ (k.factorial : K)) * ((m i : K) + 1) := by
  classical
  let s : Finset I := m.support ∪ {i}
  have hmem : i ∈ s := Finset.mem_union_right _ (Finset.mem_singleton_self i)
  have h1 : (m + Finsupp.single i 1).prod (fun _ k ↦ (k.factorial : K)) =
      ∏ v ∈ s, (((m + Finsupp.single i 1 : I →₀ ℕ) v).factorial : K) :=
    Finsupp.prod_of_support_subset _
      (Finsupp.support_add.trans (Finset.union_subset_union_right Finsupp.support_single_subset))
      _ (fun _ _ ↦ by simp)
  have h2 : (m.prod fun _ k ↦ (k.factorial : K)) = ∏ v ∈ s, ((m v).factorial : K) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (fun _ _ ↦ by simp)
  rw [h1, h2, ← Finset.mul_prod_erase s _ hmem, ← Finset.mul_prod_erase s _ hmem]
  have hrest : ∏ v ∈ s.erase i, (((m + Finsupp.single i 1 : I →₀ ℕ) v).factorial : K) =
      ∏ v ∈ s.erase i, ((m v).factorial : K) :=
    Finset.prod_congr rfl fun v hv ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hv), add_zero]
  rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]; push_cast; ring

/-- Coefficient extraction for `MvPolynomial.expGenPoly`. -/
@[simp, grind =]
theorem coeff_expGenPoly {I K : Type*} [Field K] [DecidableEq I] (J : Finset (I →₀ ℕ))
    (m : I →₀ ℕ) :
    (expGenPoly (K := K) J).coeff m =
      if m ∈ J then (m.prod fun _ k ↦ (k.factorial : K))⁻¹ else 0 := by
  rw [expGenPoly_def, coeff_sum]; simp_rw [coeff_monomial]
  by_cases hm : m ∈ J
  · rw [Finset.sum_eq_single m (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hm h)]; simp [hm]
  · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ m from fun h ↦ hm (h ▸ hb)]]; simp [hm]

/-- In characteristic zero, the support of `expGenPoly J` is `J`. -/
@[simp, grind =]
theorem support_expGenPoly {I K : Type*} [Field K] [CharZero K] (J : Finset (I →₀ ℕ)) :
    (expGenPoly (K := K) J).support = J := by
  classical
  ext m; rw [mem_support_iff, coeff_expGenPoly]
  split_ifs with hm
  · exact iff_of_true (inv_ne_zero (factorial_prod_ne_zero m)) hm
  · exact iff_of_false (by simp) hm

/-- If every multi-index in $J$ has degree $d$, then `expGenPoly J` is homogeneous of degree $d$. -/
theorem isHomogeneous_expGenPoly {I K : Type*} [Field K] {J : Finset (I →₀ ℕ)} {d : ℕ}
    (hdeg : ∀ m ∈ J, m.degree = d) : (expGenPoly (K := K) J).IsHomogeneous d := by
  rw [expGenPoly_def, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun m hm ↦ (mem_homogeneousSubmodule d _).mpr
    (isHomogeneous_monomial _ (hdeg m hm))

/-- Every coefficient of `expGenPoly J` over a linearly ordered field is nonnegative. -/
theorem coeff_expGenPoly_nonneg {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (J : Finset (I →₀ ℕ)) (m : I →₀ ℕ) : 0 ≤ (expGenPoly (K := K) J).coeff m := by
  classical
  rw [coeff_expGenPoly]; split_ifs
  · exact (inv_pos.mpr (factorial_prod_pos m)).le
  · exact le_rfl

/-- Partial differentiation shifts the index set of `expGenPoly J` by subtracting $e_i$. -/
theorem pderiv_expGenPoly {I K : Type*} [Field K] [CharZero K] [DecidableEq I]
    (J : Finset (I →₀ ℕ)) (i : I) :
    MvPolynomial.pderiv i (expGenPoly (K := K) J) =
      expGenPoly ((J.filter fun m ↦ 0 < m i).image fun m ↦ m - Finsupp.single i 1) := by
  ext m; rw [coeff_pderiv, coeff_expGenPoly, coeff_expGenPoly]
  have hmem : m ∈ (J.filter fun n ↦ 0 < n i).image (fun n ↦ n - Finsupp.single i 1) ↔
      m + Finsupp.single i 1 ∈ J := by
    simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨n, ⟨hnJ, hni⟩, hne⟩ ↦ hne ▸ (tsub_add_cancel_of_le
        (show Finsupp.single i 1 ≤ n from Finsupp.single_le_iff.mpr hni)).symm ▸ hnJ,
      fun hmJ ↦ ⟨m + Finsupp.single i 1, ⟨hmJ, by simp⟩, add_tsub_cancel_right m _⟩⟩
  by_cases hm : m + Finsupp.single i 1 ∈ J
  · simp only [hm, hmem.mpr hm, ↓reduceIte]
    rw [factorial_prod_add_single, mul_inv, mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (m i)), mul_one]
  · simp [hm, mt hmem.mp hm]

private lemma scalarHessian_expGenPoly_apply {I K : Type*} [Field K] [CharZero K] [DecidableEq I]
    (J : Finset (I →₀ ℕ)) (i j : I) :
    scalarHessian (expGenPoly (K := K) J) i j =
      if Finsupp.single i 1 + Finsupp.single j 1 ∈ J then 1 else 0 := by
  rw [scalarHessian_apply, constantCoeff_eq, coeff_pderiv, coeff_pderiv, zero_add,
    Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one, coeff_expGenPoly]
  split_ifs with hmem
  · have hfac : ((Finsupp.single i 1 + Finsupp.single j 1).prod fun _ k ↦ (k.factorial : K)) =
        (((Finsupp.single i 1 : I →₀ ℕ) j : ℕ) : K) + 1 := by
      rw [factorial_prod_add_single, Finsupp.prod_single_index (by simp),
        Nat.factorial_one, Nat.cast_one, one_mul]
    have hne : (((Finsupp.single i 1 : I →₀ ℕ) j : ℕ) : K) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero ((Finsupp.single i 1 : I →₀ ℕ) j)
    rw [hfac, inv_mul_cancel₀ hne]
  · simp

private lemma mconvex_deg2_nonedge_trans {I : Type*} {J : Finset (I →₀ ℕ)}
    (hM : IsMConvex (J : Set (I →₀ ℕ))) {i j k v : I}
    (hv : Finsupp.single j 1 + Finsupp.single v 1 ∈ J)
    (hij : Finsupp.single i 1 + Finsupp.single j 1 ∉ J)
    (hjk : Finsupp.single j 1 + Finsupp.single k 1 ∉ J) :
    Finsupp.single i 1 + Finsupp.single k 1 ∉ J := by
  intro hik
  have hvi : i ≠ v := fun h ↦ hij (by rw [add_comm, h]; exact hv)
  have hvk : k ≠ v := fun h ↦ hjk (h ▸ hv)
  have hlt : (Finsupp.single i 1 + Finsupp.single k 1 : I →₀ ℕ) v <
      (Finsupp.single j 1 + Finsupp.single v 1 : I →₀ ℕ) v := by
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hvi.symm,
      Finsupp.single_eq_of_ne hvk.symm, Finsupp.single_eq_same]; omega
  obtain ⟨r, hr_lt, hr_mem⟩ := hM _ (Finset.mem_coe.mpr hv) _ (Finset.mem_coe.mpr hik) v hlt
  rw [add_tsub_cancel_right] at hr_mem
  have hr_pos : 0 < (Finsupp.single i 1 + Finsupp.single k 1 : I →₀ ℕ) r :=
    lt_of_le_of_lt (Nat.zero_le _) hr_lt
  have hr_cases : r = i ∨ r = k := by
    by_contra hne; push Not at hne
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.1,
      Finsupp.single_eq_of_ne hne.2] at hr_pos; omega
  rcases hr_cases with rfl | rfl
  · exact hij (add_comm (Finsupp.single j 1) _ ▸ Finset.mem_coe.mp hr_mem)
  · exact hjk (Finset.mem_coe.mp hr_mem)

private lemma mconvex_deg2_diag_complete {I : Type*} {J : Finset (I →₀ ℕ)}
    (hM : IsMConvex (J : Set (I →₀ ℕ))) {i j v : I}
    (hv : Finsupp.single j 1 + Finsupp.single v 1 ∈ J)
    (hii : Finsupp.single i 1 + Finsupp.single i 1 ∈ J) :
    Finsupp.single i 1 + Finsupp.single j 1 ∈ J := by
  by_contra hij
  have hvi : i ≠ v := fun h ↦ hij (by rw [add_comm, h]; exact hv)
  have hlt : (Finsupp.single i 1 + Finsupp.single i 1 : I →₀ ℕ) v <
      (Finsupp.single j 1 + Finsupp.single v 1 : I →₀ ℕ) v := by
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hvi.symm,
      Finsupp.single_eq_same]; omega
  obtain ⟨r, hr_lt, hr_mem⟩ := hM _ (Finset.mem_coe.mpr hv) _ (Finset.mem_coe.mpr hii) v hlt
  have hri : r = i := by
    by_contra hne
    have hp : 0 < (Finsupp.single i 1 + Finsupp.single i 1 : I →₀ ℕ) r :=
      lt_of_le_of_lt (Nat.zero_le _) hr_lt
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne] at hp; omega
  subst hri; rw [add_tsub_cancel_right, add_comm] at hr_mem
  exact hij (Finset.mem_coe.mp hr_mem)

private lemma hasLorentzianSignature_scalarHessian_expGenPoly_two {I K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [Fintype I] {J : Finset (I →₀ ℕ)}
    (hM : IsMConvex (J : Set (I →₀ ℕ))) :
    (scalarHessian (expGenPoly (K := K) J)).HasLorentzianSignature := by
  classical
  let H : Matrix I I K := scalarHessian (expGenPoly (K := K) J)
  have hH_entry : ∀ i j : I, H i j = if Finsupp.single i 1 + Finsupp.single j 1 ∈ J then 1 else 0 :=
    fun i j ↦ scalarHessian_expGenPoly_apply J i j
  let U : Finset I :=
    Finset.univ.filter fun i ↦ ∃ j : I, Finsupp.single i 1 + Finsupp.single j 1 ∈ J
  have hU_mem : ∀ {i j : I}, Finsupp.single i 1 + Finsupp.single j 1 ∈ J → i ∈ U ∧ j ∈ U :=
    fun hij ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hij⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, add_comm (Finsupp.single _ 1) _ ▸ hij⟩⟩
  let R : I → I → Prop := fun i j ↦ i = j ∨ Finsupp.single i 1 + Finsupp.single j 1 ∉ J
  have hR_symm : ∀ {i j}, R i j → R j i := fun {i j} h ↦
    h.elim (fun e ↦ Or.inl e.symm)
      (fun hn ↦ Or.inr fun h' ↦ hn (add_comm (Finsupp.single j 1) _ ▸ h'))
  have hR_trans : ∀ {i j k}, j ∈ U → R i j → R j k → R i k := fun hjU hij hjk ↦ by
    rcases hij with rfl | hij_not
    · exact hjk
    · rcases hjk with rfl | hjk_not
      · exact Or.inr hij_not
      · obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hjU).2
        exact Or.inr (mconvex_deg2_nonedge_trans hM hv hij_not hjk_not)
  let cl : I → Finset I := fun i ↦ U.filter fun j ↦ R i j
  have hcl_eq : ∀ {i j}, i ∈ U → j ∈ U → (cl i = cl j ↔ R i j) := fun {i j} hiU hjU ↦
    ⟨fun heq ↦ (Finset.mem_filter.mp (show j ∈ cl i by
        rw [heq]; exact Finset.mem_filter.mpr ⟨hjU, Or.inl rfl⟩)).2,
      fun hRij ↦ by
        ext k; simp only [cl, Finset.mem_filter]
        exact ⟨fun ⟨hkU, h⟩ ↦ ⟨hkU, hR_trans hiU (hR_symm hRij) h⟩,
          fun ⟨hkU, h⟩ ↦ ⟨hkU, hR_trans hjU hRij h⟩⟩⟩
  rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
    QuadraticForm.hasLorentzianBound_iff_exists_ker]
  refine ⟨LinearMap.mk ⟨fun x ↦ ∑ i ∈ U, x i, fun _ _ ↦ Finset.sum_add_distrib⟩
    (fun _ _ ↦ by simp [Finset.mul_sum]), fun x hx ↦ ?_⟩
  have hsumU : ∑ i ∈ U, x i = 0 := hx
  have hquad_U : H.toQuadraticForm' x = ∑ i ∈ U, ∑ j ∈ U, x i * (H i j * x j) := by
    rw [Matrix.toQuadraticForm'_apply, dotProduct]
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    · refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_subset (Finset.subset_univ U)
        fun j _ hjU ↦ by
          have hnot : Finsupp.single i 1 + Finsupp.single j 1 ∉ J := fun h ↦ hjU (hU_mem h).2
          simp [hH_entry, hnot]).symm
    · exact fun i _ hiU ↦ Finset.sum_eq_zero fun j _ ↦ by
        have hnot : Finsupp.single i 1 + Finsupp.single j 1 ∉ J := fun h ↦ hiU (hU_mem h).1
        simp [hH_entry, hnot]
  have hsplit : ∀ i ∈ U, ∀ j ∈ U, x i * (H i j * x j) = x i * x j -
      (if cl i = cl j ∧ 2 ≤ (cl i).card then x i * x j else 0) -
      (if i = j ∧ (cl i).card = 1 ∧ Finsupp.single i 1 + Finsupp.single i 1 ∉ J then
        x i * x j else 0) := fun i hiU j hjU ↦ by
    rw [hH_entry]
    by_cases hcl : cl i = cl j
    · have hi_mem : i ∈ cl i := Finset.mem_filter.mpr ⟨hiU, Or.inl rfl⟩
      have hcard_pos : 1 ≤ (cl i).card := Finset.card_pos.mpr ⟨i, hi_mem⟩
      by_cases h2 : 2 ≤ (cl i).card
      · have hnot1 : (cl i).card ≠ 1 := by omega
        have hnotJ : Finsupp.single i 1 + Finsupp.single j 1 ∉ J := by
          rcases eq_or_ne i j with rfl | hne
          · obtain ⟨k, hk_mem, hki⟩ := Finset.exists_mem_ne (by omega : 1 < (cl i).card) i
            obtain ⟨hkU, hRik⟩ := Finset.mem_filter.mp hk_mem
            obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hkU).2
            exact fun hii ↦ hRik.resolve_left hki.symm (mconvex_deg2_diag_complete hM hv hii)
          · exact ((hcl_eq hiU hjU).mp hcl).resolve_left hne
        simp only [h2, hnot1, hnotJ, ↓reduceIte, and_true, false_and, and_false, zero_mul, mul_zero]
        simp [hcl]
      · have h1 : (cl i).card = 1 := by omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        have hij : i = j := (Finset.mem_singleton.mp (ha ▸ hi_mem)).trans
          (Finset.mem_singleton.mp (ha ▸ hcl ▸ Finset.mem_filter.mpr ⟨hjU, Or.inl rfl⟩)).symm
        subst hij; by_cases hii : Finsupp.single i 1 + Finsupp.single i 1 ∈ J <;> simp [h1, hii]
    · have hnotR : ¬ R i j := mt (hcl_eq hiU hjU).mpr hcl
      have hij : i ≠ j := fun h ↦ hnotR (Or.inl h)
      have hmemJ : Finsupp.single i 1 + Finsupp.single j 1 ∈ J := by_contra fun h ↦ hnotR (Or.inr h)
      simp [hcl, hij, hmemJ]
  have hsum_big : 0 ≤ ∑ i ∈ U, ∑ j ∈ U,
      if cl i = cl j ∧ 2 ≤ (cl i).card then x i * x j else 0 := by
    have hinner : ∀ i ∈ U,
        (∑ j ∈ U, if cl i = cl j ∧ 2 ≤ (cl i).card then x i * x j else 0) =
          if 2 ≤ (cl i).card then x i * ∑ j ∈ cl i, x j else 0 := fun i hiU ↦ by
      by_cases h2 : 2 ≤ (cl i).card
      · simp only [h2, and_true, ↓reduceIte, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [cl, Finset.mem_filter]
        exact ⟨fun ⟨hjU, h⟩ ↦ ⟨hjU, (hcl_eq hiU hjU).mp h⟩,
          fun ⟨hjU, h⟩ ↦ ⟨hjU, (hcl_eq hiU hjU).mpr h⟩⟩
      · simp [h2]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_fiberwise_of_maps_to (g := cl)
      (fun i hi ↦ Finset.mem_image_of_mem cl hi)]
    refine Finset.sum_nonneg fun C hC ↦ ?_
    obtain ⟨i₀, hi₀U, rfl⟩ := Finset.mem_image.mp hC
    have hfib : U.filter (fun i ↦ cl i = cl i₀) = cl i₀ := by
      ext i; simp only [cl, Finset.mem_filter]
      exact ⟨fun ⟨hiU, h⟩ ↦ ⟨hiU, hR_symm ((hcl_eq hiU hi₀U).mp h)⟩,
        fun ⟨hiU, h⟩ ↦ ⟨hiU, (hcl_eq hiU hi₀U).mpr (hR_symm h)⟩⟩
    rw [hfib]
    have hcl_mem : ∀ i ∈ cl i₀, cl i = cl i₀ := fun i hi ↦
      (hcl_eq (Finset.mem_filter.mp hi).1 hi₀U).mpr (hR_symm (Finset.mem_filter.mp hi).2)
    by_cases h2 : 2 ≤ (cl i₀).card
    · have heq : ∑ i ∈ cl i₀, (if 2 ≤ (cl i).card then x i * ∑ j ∈ cl i, x j else 0) =
          (∑ i ∈ cl i₀, x i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hcl_mem i hi, h2]
      rw [heq]; exact sq_nonneg _
    · rw [Finset.sum_eq_zero fun i hi ↦ by simp [hcl_mem i hi, h2]]
  have hsum_sing : 0 ≤ ∑ i ∈ U, ∑ j ∈ U,
      if i = j ∧ (cl i).card = 1 ∧ Finsupp.single i 1 + Finsupp.single i 1 ∉ J then
        x i * x j else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs with h <;> [exact h.1 ▸ mul_self_nonneg _; exact le_rfl]
  have hsum_all : ∑ i ∈ U, ∑ j ∈ U, x i * x j = 0 := by
    simp_rw [← Finset.mul_sum, hsumU, mul_zero, Finset.sum_const_zero]
  rw [hquad_U, Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hsplit i hi j hj]
  simp_rw [Finset.sum_sub_distrib]; linarith

/-- **Brändén–Huh Theorem for Exponential Generating Polynomials of M-Convex Sets**: for any finite
$\mathrm{M}$-convex set $J \subseteq (I \to_0 \mathbb{N})$ of uniform degree $d$ over a finite
index set $I$ and any linearly ordered field $K$, the exponential generating polynomial
$\sum_{m \in J} \frac{1}{m!} x^m \in K[x_i : i \in I]$ is Lorentzian of degree $d$. -/
theorem isLorentzian_expGenPoly {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] {J : Finset (I →₀ ℕ)} {d : ℕ} (hM : IsMConvex (J : Set (I →₀ ℕ)))
    (hdeg : ∀ m ∈ J, m.degree = d) :
    (expGenPoly (K := K) J).IsLorentzian d := by
  classical
  induction d generalizing J with
  | zero =>
    exact isLorentzian_zero_iff.mpr ⟨isHomogeneous_expGenPoly hdeg, coeff_expGenPoly_nonneg J⟩
  | succ d ih =>
    rcases d with _ | _ | d
    · exact isLorentzian_one_iff.mpr ⟨isHomogeneous_expGenPoly hdeg, coeff_expGenPoly_nonneg J⟩
    · refine isLorentzian_two_iff.mpr ⟨isHomogeneous_expGenPoly hdeg, coeff_expGenPoly_nonneg J,
        hasLorentzianSignature_scalarHessian_expGenPoly_two hM, by rwa [support_expGenPoly]⟩
    · have hM_supp : IsMConvex ((expGenPoly (K := K) J).support : Set (I →₀ ℕ)) := by
        rwa [support_expGenPoly]
      refine isLorentzian_succ_succ_succ_iff.mpr
        ⟨isHomogeneous_expGenPoly hdeg, hM_supp, fun i ↦ ?_⟩
      rw [pderiv_expGenPoly]
      let Ji := (J.filter fun m ↦ 0 < m i).image fun m ↦ m - Finsupp.single i 1
      have hMi : IsMConvex (Ji : Set (I →₀ ℕ)) := by
        have h1 := hM_supp.pderiv (R := K) i
        rwa [pderiv_expGenPoly, support_expGenPoly] at h1
      refine ih hMi fun m hm ↦ ?_
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hnJ, hni⟩ := Finset.mem_filter.mp hn
      have h := congr_arg Finsupp.degree
        (tsub_add_cancel_of_le (show Finsupp.single i 1 ≤ n from Finsupp.single_le_iff.mpr hni))
      rw [map_add, Finsupp.degree_single, hdeg n hnJ] at h; omega

end ExpGenPoly

/-! ### 2. Strongly Log-Concave Polynomials and Equivalence with Lorentzian Polynomials -/

section StronglyLogConcave

/-- A multivariate real polynomial $f \in \mathbb{R}[x_i : i \in I]$ is *strongly log-concave* if
it has nonnegative coefficients and for every multi-index $\alpha \in (I \to_0 \mathbb{N})$, either
$\partial^\alpha f = 0$ or $z \mapsto \log((\partial^\alpha f)(z))$ is concave on the positive
orthant $(0, \infty)^I$. -/
def IsStronglyLogConcave {I : Type*} (f : MvPolynomial I ℝ) : Prop :=
  (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧
    ∀ α : I →₀ ℕ, MvPolynomial.iterPDeriv α f = 0 ∨
      ConcaveOn ℝ (Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ))
        (fun z ↦ Real.log (eval z (MvPolynomial.iterPDeriv α f)))

/-- Definitional unfolding of `MvPolynomial.IsStronglyLogConcave`. -/
lemma isStronglyLogConcave_def {I : Type*} (f : MvPolynomial I ℝ) :
    f.IsStronglyLogConcave = ((∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧
      ∀ α : I →₀ ℕ, MvPolynomial.iterPDeriv α f = 0 ∨
        ConcaveOn ℝ (Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ))
          (fun z ↦ Real.log (eval z (MvPolynomial.iterPDeriv α f)))) := rfl

/-- Characterization of `MvPolynomial.IsStronglyLogConcave`. -/
@[simp, grind =]
lemma isStronglyLogConcave_iff {I : Type*} {f : MvPolynomial I ℝ} :
    f.IsStronglyLogConcave ↔ (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧
      ∀ α : I →₀ ℕ, MvPolynomial.iterPDeriv α f = 0 ∨
        ConcaveOn ℝ (Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ))
          (fun z ↦ Real.log (eval z (MvPolynomial.iterPDeriv α f))) := Iff.rfl

/-- Every strongly log-concave polynomial has nonnegative coefficients. -/
theorem IsStronglyLogConcave.coeff_nonneg {I : Type*} {f : MvPolynomial I ℝ}
    (hf : f.IsStronglyLogConcave) (m : I →₀ ℕ) : 0 ≤ f.coeff m := hf.1 m

/-- Any nonzero polynomial with nonnegative coefficients is strictly positive on $(0, \infty)^I$. -/
theorem eval_pos_of_ne_zero {I : Type*} {f : MvPolynomial I ℝ} (hnn : ∀ m, 0 ≤ f.coeff m)
    (hf0 : f ≠ 0) {z : I → ℝ} (hz : ∀ i, 0 < z i) : 0 < eval z f := by
  obtain ⟨m, hm⟩ := support_nonempty.mpr hf0
  rw [eval_eq]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun n _ ↦ mul_nonneg (hnn n)
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hz i).le _)) hm)
  exact mul_pos (lt_of_le_of_ne (hnn m) (Ne.symm (mem_support_iff.mp hm)))
    (Finset.prod_pos fun i _ ↦ pow_pos (hz i) _)

/-- A nonzero strongly log-concave polynomial is log-concave on the positive orthant. -/
theorem IsStronglyLogConcave.concaveOn_log_eval {I : Type*} {f : MvPolynomial I ℝ}
    (hf : f.IsStronglyLogConcave) (hf0 : f ≠ 0) :
    ConcaveOn ℝ (Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ)) (fun z ↦ Real.log (eval z f)) := by
  have h := hf.2 0; simp only [iterPDeriv_zero, LinearMap.id_apply] at h; exact h.resolve_left hf0

/-- Strong log-concavity is preserved by partial differentiation. -/
theorem IsStronglyLogConcave.pderiv {I : Type*} {f : MvPolynomial I ℝ}
    (hf : f.IsStronglyLogConcave) (i : I) : (MvPolynomial.pderiv i f).IsStronglyLogConcave := by
  refine ⟨fun m ↦ by rw [coeff_pderiv]; exact mul_nonneg (hf.1 _) (by positivity), fun α ↦ ?_⟩
  have h := hf.2 (α + Finsupp.single i 1)
  rwa [iterPDeriv_add, mul_apply_eq_comp, iterPDeriv_single, pow_one] at h

/-- Strong log-concavity is preserved by iterated partial differentiation. -/
theorem IsStronglyLogConcave.iterPDeriv {I : Type*} {f : MvPolynomial I ℝ}
    (hf : f.IsStronglyLogConcave) (α : I →₀ ℕ) :
    (MvPolynomial.iterPDeriv α f).IsStronglyLogConcave := by
  refine ⟨fun m ↦ ?_, fun β ↦ by
    have h := hf.2 (β + α); rwa [iterPDeriv_add, mul_apply_eq_comp] at h⟩
  have hcoeff : ∀ (γ : I →₀ ℕ) (g : MvPolynomial I ℝ), (∀ n, 0 ≤ g.coeff n) →
      ∀ n, 0 ≤ (MvPolynomial.iterPDeriv γ g).coeff n := fun γ ↦ by
    induction γ using Finsupp.induction_linear with
    | zero => intro g hg n; simpa using hg n
    | add _ _ ih₁ ih₂ =>
      intro g hg n; rw [iterPDeriv_add, mul_apply_eq_comp]; exact ih₁ _ (ih₂ g hg) n
    | single j k =>
      induction k with
      | zero => intro g hg n; simpa using hg n
      | succ k ihk =>
        intro g hg n
        rw [Finsupp.single_add, iterPDeriv_add, mul_apply_eq_comp]
        exact ihk _ (fun r ↦ by
          rw [iterPDeriv_single, pow_one]; change 0 ≤ (MvPolynomial.pderiv j g).coeff r
          rw [coeff_pderiv]; exact mul_nonneg (hg _) (by positivity)) n
  exact hcoeff α f hf.1 m

/-- Nonnegative scalar multiplication preserves strong log-concavity. -/
theorem IsStronglyLogConcave.smul_of_nonneg {I : Type*} {f : MvPolynomial I ℝ}
    (hf : f.IsStronglyLogConcave) {c : ℝ} (hc : 0 ≤ c) : (c • f).IsStronglyLogConcave := by
  refine ⟨fun m ↦ mul_nonneg hc (hf.1 m), fun α ↦ ?_⟩
  rw [map_smul]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · left; simp
  · by_cases hα0 : MvPolynomial.iterPDeriv α f = 0
    · left; simp [hα0]
    · right
      have hconc := (hf.2 α).resolve_left hα0
      refine ⟨hconc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hlog : ∀ z ∈ Set.pi Set.univ (fun _ : I ↦ Set.Ioi (0 : ℝ)),
          Real.log (eval z (c • MvPolynomial.iterPDeriv α f)) =
            Real.log c + Real.log (eval z (MvPolynomial.iterPDeriv α f)) := fun z hz ↦ by
        have hp := eval_pos_of_ne_zero (hf.iterPDeriv α).coeff_nonneg hα0
          fun i ↦ hz i (Set.mem_univ i)
        rw [smul_eq_C_mul, map_mul, eval_C, Real.log_mul hc_pos.ne' hp.ne']
      dsimp only
      rw [hlog x hx, hlog y hy, hlog (a • x + b • y) (hconc.1 hx hy ha hb hab)]
      have hle := hconc.2 hx hy ha hb hab; simp only [smul_eq_mul] at hle ⊢
      have hlin : a * Real.log c + b * Real.log c = Real.log c := by
        linear_combination Real.log c * hab
      linarith

private lemma continuous_eval_mvPolynomial {I : Type*} (f : MvPolynomial I ℝ) :
    Continuous (fun z : I → ℝ ↦ eval z f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have : (fun z : I → ℝ ↦ eval z (p + q)) = fun z ↦ eval z p + eval z q :=
      _root_.funext fun z ↦ map_add _ _ _
    rw [this]; exact hp.add hq
  | mul_X p i hp =>
    have : (fun z : I → ℝ ↦ eval z (p * X i)) = fun z ↦ eval z p * z i :=
      _root_.funext fun z ↦ by simp [map_mul]
    rw [this]; exact hp.mul (continuous_apply i)

private lemma hasDerivAt_eval_line {I : Type*} [Fintype I] (f : MvPolynomial I ℝ)
    (x v : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ eval (x + s • v) f)
      (eval (x + t • v) (MvPolynomial.dirDeriv v f)) t := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, dirDeriv_C, map_zero]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    rw [show (fun s : ℝ ↦ eval (x + s • v) (p + q)) =
        fun s ↦ eval (x + s • v) p + eval (x + s • v) q from _root_.funext fun s ↦ map_add _ _ _,
      dirDeriv_add, map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasDerivAt (fun s : ℝ ↦ eval (x + s • v) (X i : MvPolynomial I ℝ)) (v i) t := by
      simp only [eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
    have hdir : MvPolynomial.dirDeriv v (p * X i) =
        MvPolynomial.dirDeriv v p * X i + C (v i) * p := by
      rw [dirDeriv_mul, dirDeriv_X, mul_comm p]
    rw [show (fun s : ℝ ↦ eval (x + s • v) (p * X i)) =
        fun s ↦ eval (x + s • v) p * eval (x + s • v) (X i : MvPolynomial I ℝ) from
          _root_.funext fun s ↦ map_mul _ _ _, hdir, map_add, map_mul, map_mul, eval_C]
    convert hp.mul hX using 1; ring

private lemma eval_dirDeriv_self_eq {I : Type*} [Fintype I] {d : ℕ} {f : MvPolynomial I ℝ}
    (hf : f.IsHomogeneous d) (z : I → ℝ) :
    eval z (MvPolynomial.dirDeriv z f) = (d : ℝ) * eval z f := by
  simpa only [dirDeriv_apply, smul_eq_C_mul, map_sum, map_mul, eval_C, eval_X, nsmul_eq_mul,
    map_natCast] using congrArg (eval z) (sum_X_mul_pderiv_eq hf)

private lemma iterDirDeriv_isHomogeneous {I : Type*} [Fintype I] (z : I → ℝ) (k : ℕ) :
    ∀ {m : ℕ} {f : MvPolynomial I ℝ}, f.IsHomogeneous m →
      ((MvPolynomial.dirDeriv z)^[k] f).IsHomogeneous (m - k) := by
  induction k with
  | zero => intro _ _ hf; simpa using hf
  | succ k ih =>
    intro _ _ hf; rw [Function.iterate_succ_apply', Nat.sub_succ]; exact (ih hf).dirDeriv z

private lemma iterDirDeriv_isLorentzian {I : Type*} [Fintype I] {z : I → ℝ}
    (hz : ∀ i, 0 ≤ z i) (k : ℕ) :
    ∀ {m : ℕ} {f : MvPolynomial I ℝ}, f.IsLorentzian m →
      ((MvPolynomial.dirDeriv z)^[k] f).IsLorentzian (m - k) := by
  induction k with
  | zero => intro _ _ hf; simpa using hf
  | succ k ih =>
    intro _ _ hf; rw [Function.iterate_succ_apply', Nat.sub_succ]; exact (ih hf).dirDeriv hz

private lemma iterDirDeriv_comm {I : Type*} [Fintype I] (z v : I → ℝ) (k : ℕ)
    (f : MvPolynomial I ℝ) :
    (MvPolynomial.dirDeriv z)^[k] (MvPolynomial.dirDeriv v f) =
      MvPolynomial.dirDeriv v ((MvPolynomial.dirDeriv z)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dirDeriv_comm]

private lemma eval_iterDirDeriv_self {I : Type*} [Fintype I] (z : I → ℝ) (k : ℕ) :
    ∀ {m : ℕ} {f : MvPolynomial I ℝ}, f.IsHomogeneous m →
      eval z ((MvPolynomial.dirDeriv z)^[k] f) = (m.descFactorial k : ℝ) * eval z f := by
  induction k with
  | zero => intro _ _ _; simp
  | succ k ih =>
    intro _ _ hf
    rw [Function.iterate_succ_apply', eval_dirDeriv_self_eq (iterDirDeriv_isHomogeneous z k hf),
      ih hf, Nat.descFactorial_succ, Nat.cast_mul, mul_assoc]

private lemma pderiv_pderiv_eq_C_scalarHessian {I : Type*} {q : MvPolynomial I ℝ}
    (hq : q.IsHomogeneous 2) (i j : I) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j q) = C (scalarHessian q i j) := by
  classical
  have hh := (hq.pderiv (i := j)).pderiv (i := i)
  ext m; rw [coeff_C, scalarHessian_apply, constantCoeff_eq]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm
    have hdeg : m.degree ≠ 0 := by
      rw [Finsupp.degree_apply]
      exact (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨k, Finsupp.mem_support_iff.mpr hk, Nat.pos_of_ne_zero hk⟩).ne'
    simp [hm.symm, hh.coeff_eq_zero hdeg]

private lemma eval_dirDeriv_deg_two_eq_toBilin' {I : Type*} [Fintype I] [DecidableEq I]
    {q : MvPolynomial I ℝ} (hq : q.IsHomogeneous 2) (v w : I → ℝ) :
    eval w (MvPolynomial.dirDeriv v q) = Matrix.toBilin' (scalarHessian q) v w := by
  rw [dirDeriv_apply, map_sum, Matrix.toBilin'_apply', dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he := congrArg (eval w) (sum_X_mul_pderiv_eq (show (MvPolynomial.pderiv i q).IsHomogeneous 1
    from hq.pderiv (i := i)))
  simp only [one_smul, map_sum, map_mul, eval_X, pderiv_pderiv_eq_C_scalarHessian hq, eval_C] at he
  rw [smul_eq_C_mul, map_mul, eval_C, ← he, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(scalarHessian_isSymm q).apply j i]; ring

private lemma eval_dirDeriv_dirDeriv_deg_two_eq_toBilin' {I : Type*} [Fintype I] [DecidableEq I]
    {q : MvPolynomial I ℝ} (hq : q.IsHomogeneous 2) (z v : I → ℝ) :
    eval z (MvPolynomial.dirDeriv v (MvPolynomial.dirDeriv v q)) =
      Matrix.toBilin' (scalarHessian q) v v := by
  simp only [dirDeriv_apply, smul_eq_C_mul, map_sum, pderiv_C_mul,
    pderiv_pderiv_eq_C_scalarHessian hq, map_mul, eval_C, Finset.mul_sum, Matrix.toBilin'_apply',
    dotProduct, Matrix.mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [(scalarHessian_isSymm q).apply j i]; ring

private lemma lorentzian_hessian_log_nonpos {I : Type*} [Fintype I] {d : ℕ}
    {f : MvPolynomial I ℝ} (hf : f.IsLorentzian d) {z : I → ℝ} (hz : ∀ i, 0 < z i) (v : I → ℝ) :
    eval z f * eval z (MvPolynomial.dirDeriv v (MvPolynomial.dirDeriv v f)) ≤
      (eval z (MvPolynomial.dirDeriv v f)) ^ 2 := by
  classical
  rcases d with _ | _ | n
  · have h0 : ∀ i, MvPolynomial.pderiv i f = 0 := fun i ↦ by
      ext m; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [hf.isHomogeneous.coeff_eq_zero (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]
    simp [dirDeriv_apply, h0]
  · have h0 : MvPolynomial.dirDeriv v (MvPolynomial.dirDeriv v f) = 0 := by
      have hdeg0 : (MvPolynomial.dirDeriv v f).IsHomogeneous 0 := hf.isHomogeneous.dirDeriv v
      have hp0 : ∀ i, MvPolynomial.pderiv i (MvPolynomial.dirDeriv v f) = 0 := fun i ↦ by
        ext m; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        rw [hdeg0.coeff_eq_zero (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]
      rw [dirDeriv_apply]; simp [hp0]
    rw [h0, map_zero, mul_zero]; exact sq_nonneg _
  · let q : MvPolynomial I ℝ := (MvPolynomial.dirDeriv z)^[n] f
    have hq_lor : q.IsLorentzian 2 := by
      simpa [show n + 2 - n = 2 by omega] using iterDirDeriv_isLorentzian (fun i ↦ (hz i).le) n hf
    let H : Matrix I I ℝ := scalarHessian q
    have hH_symm : H.IsSymm := scalarHessian_isSymm q
    have hzz : Matrix.toBilin' H z z = 2 * ((n + 2).descFactorial n : ℝ) * eval z f := by
      rw [Matrix.toBilin'_apply', ← Matrix.toQuadraticForm'_apply,
        scalarHessian_toQuadraticForm'_eq_two_mul_eval hq_lor.isHomogeneous z,
        eval_iterDirDeriv_self z n hf.isHomogeneous]; ring
    have hzv : Matrix.toBilin' H z v =
        ((n + 1).descFactorial n : ℝ) * eval z (MvPolynomial.dirDeriv v f) := by
      have h1 := eval_iterDirDeriv_self z n (hf.isHomogeneous.dirDeriv v)
      rw [show n + 2 - 1 = n + 1 by omega] at h1
      rw [(Matrix.isSymm_toBilin'_iff_isSymm.mpr hH_symm).eq z v,
        ← eval_dirDeriv_deg_two_eq_toBilin' hq_lor.isHomogeneous v z,
        ← iterDirDeriv_comm z v n f, h1]
    have hvv : Matrix.toBilin' H v v =
        (n.descFactorial n : ℝ) * eval z (MvPolynomial.dirDeriv v (MvPolynomial.dirDeriv v f)) := by
      have h2 := eval_iterDirDeriv_self z n ((hf.isHomogeneous.dirDeriv v).dirDeriv v)
      rw [show n + 2 - 1 - 1 = n by omega] at h2
      rw [← eval_dirDeriv_dirDeriv_deg_two_eq_toBilin' hq_lor.isHomogeneous z v,
        ← iterDirDeriv_comm z v n f, ← iterDirDeriv_comm z v n (MvPolynomial.dirDeriv v f), h2]
    have hzz_nn : 0 ≤ Matrix.toBilin' H z z := by
      rw [hzz]; refine mul_nonneg (by positivity) ?_
      rw [eval_eq]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hf.coeff_nonneg m)
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hz i).le _)
    have hcs := LinearMap.BilinForm.mul_self_le_sq_of_sigPos_le_one (Matrix.toBilin' H)
      (Matrix.isSymm_toBilin'_iff_isSymm.mpr hH_symm)
      (Matrix.hasLorentzianSignature_iff.mp (isLorentzian_two_iff.mp hq_lor).2.2.1) hzz_nn (y := v)
    rw [hzz, hzv, hvv] at hcs
    have hf1 : (n.descFactorial n : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.descFactorial_self n
    have hf2 : ((n + 1).descFactorial n : ℝ) = ((n + 1 : ℝ) * (n.factorial : ℝ)) := by
      have h1 : (n + 1).descFactorial n = (n + 1) * n.factorial := by
        have h := (Nat.descFactorial_succ (n + 1) n).symm.trans (Nat.descFactorial_self (n + 1))
        simpa [Nat.factorial_succ] using h
      exact_mod_cast h1
    have hf3 : 2 * ((n + 2).descFactorial n : ℝ) =
        ((n + 2 : ℝ) * ((n + 1 : ℝ) * (n.factorial : ℝ))) := by
      have h1 : (n + 2).descFactorial n * 2 = (n + 2).factorial := by
        simpa [show n + 2 - n = 2 by omega, Nat.factorial_two, mul_comm] using
          Nat.factorial_mul_descFactorial (n := n + 2) (k := n) (by omega)
      have h3 : 2 * (n + 2).descFactorial n = (n + 2) * ((n + 1) * n.factorial) := by
        rw [Nat.factorial_succ, Nat.factorial_succ] at h1; linarith
      exact_mod_cast h3
    rw [hf1, hf2, hf3] at hcs
    have hred : (n + 2 : ℝ) *
        (eval z f * eval z (MvPolynomial.dirDeriv v (MvPolynomial.dirDeriv v f))) ≤
        (n + 1 : ℝ) * (eval z (MvPolynomial.dirDeriv v f)) ^ 2 :=
      le_of_mul_le_mul_left (by nlinarith)
        (by positivity : (0 : ℝ) < (n + 1 : ℝ) * (n.factorial : ℝ) ^ 2)
    have hstep : (n + 1 : ℝ) * (eval z (MvPolynomial.dirDeriv v f)) ^ 2 ≤
        (n + 2 : ℝ) * (eval z (MvPolynomial.dirDeriv v f)) ^ 2 := by
      nlinarith [sq_nonneg (eval z (MvPolynomial.dirDeriv v f))]
    exact le_of_mul_le_mul_left (hred.trans hstep) (by positivity : (0 : ℝ) < n + 2)

/-- Every nonzero Lorentzian polynomial over $\mathbb{R}$ is log-concave on the positive orthant
$(0, \infty)^I$. -/
theorem IsLorentzian.concaveOn_log_eval {I : Type*} [Fintype I] {d : ℕ} {f : MvPolynomial I ℝ}
    (hf : f.IsLorentzian d) (hf0 : f ≠ 0) :
    ConcaveOn ℝ (Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ)) (fun z ↦ Real.log (eval z f)) := by
  have hconv : Convex ℝ (Set.pi Set.univ fun _ : I ↦ Set.Ioi (0 : ℝ)) :=
    convex_pi fun _ _ ↦ convex_Ioi 0
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let v : I → ℝ := y - x
  have hpos_line : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : I, 0 < (x + t • v) i := fun t ht i ↦ by
    have hmem := hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring) i (Set.mem_univ i)
    have heq : (x + t • v) i = ((1 - t) • x + t • y) i := by
      simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rwa [heq]
  have hf_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < eval (x + t • v) f := fun t ht ↦
    eval_pos_of_ne_zero hf.coeff_nonneg hf0 (hpos_line t ht)
  let φ : ℝ → ℝ := fun t ↦ Real.log (eval (x + t • v) f)
  let φ' : ℝ → ℝ := fun t ↦ eval (x + t • v) (MvPolynomial.dirDeriv v f) / eval (x + t • v) f
  let φ'' : ℝ → ℝ := fun t ↦
    (eval (x + t • v) f * eval (x + t • v) (MvPolynomial.dirDeriv v (MvPolynomial.dirDeriv v f)) -
      (eval (x + t • v) (MvPolynomial.dirDeriv v f)) ^ 2) / (eval (x + t • v) f) ^ 2
  have hφ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
    (hasDerivAt_eval_line f x v t).log (hf_pos t ht).ne'
  have hφ'' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    convert (hasDerivAt_eval_line (MvPolynomial.dirDeriv v f) x v t).div
      (hasDerivAt_eval_line f x v t) (hf_pos t ht).ne' using 1
    dsimp only [φ'']; ring
  have hconc := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (fun t ht ↦ (hφ' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ' t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ (hφ'' t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (lorentzian_hessian_log_nonpos hf (hpos_line t (interior_subset ht)) v))
      (sq_nonneg _))
  have hineq := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have hb_eq : x + (a • (0 : ℝ) + b • (1 : ℝ)) • v = a • x + b • y := by
    ext i; simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_zero, zero_add,
      mul_one]; rw [show a = 1 - b by linarith]; ring
  simpa only [φ, zero_smul, add_zero, show x + (1 : ℝ) • v = y by ext i; simp [v], hb_eq] using
    hineq

/-- **Brändén–Huh Forward Implication**: every Lorentzian polynomial over $\mathbb{R}$ is strongly
log-concave. -/
theorem IsLorentzian.isStronglyLogConcave {I : Type*} [Fintype I] {d : ℕ} {f : MvPolynomial I ℝ}
    (hf : f.IsLorentzian d) : f.IsStronglyLogConcave :=
  ⟨hf.coeff_nonneg, fun α ↦ by
    by_cases h0 : MvPolynomial.iterPDeriv α f = 0
    · exact Or.inl h0
    · exact Or.inr ((hf.iterPDeriv α).concaveOn_log_eval h0)⟩

private lemma hasLorentzianSignature_of_deg_two_isStronglyLogConcave {I : Type*} [Fintype I]
    {g : MvPolynomial I ℝ} (hg_hom : g.IsHomogeneous 2) (hg_slc : g.IsStronglyLogConcave) :
    (scalarHessian g).HasLorentzianSignature := by
  classical
  by_cases hg0 : g = 0
  · subst hg0; exact (isLorentzian_two_iff.mp (isLorentzian_zero (I := I) (K := ℝ) 2)).2.2.1
  · have hconc := hg_slc.concaveOn_log_eval hg0
    let H : Matrix I I ℝ := scalarHessian g
    have hH_symm : H.IsSymm := scalarHessian_isSymm g
    let u : I → ℝ := fun _ ↦ 1
    have hgu_pos : 0 < eval u g := eval_pos_of_ne_zero hg_slc.coeff_nonneg hg0 fun _ ↦ zero_lt_one
    rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
      QuadraticForm.hasLorentzianBound_iff_exists_ker]
    refine ⟨Matrix.toBilin' H u, fun v hv ↦ ?_⟩
    have hker : Matrix.toBilin' H u v = 0 := hv
    have htaylor : ∀ t : ℝ, eval (u + t • v) g = eval u g + t ^ 2 * eval v g := fun t ↦ by
      have hexp : H.toQuadraticForm' (u + t • v) =
          H.toQuadraticForm' u + 2 * t * Matrix.toBilin' H u v + t ^ 2 * H.toQuadraticForm' v := by
        simp only [Matrix.toQuadraticForm'_apply, ← Matrix.toBilin'_apply', map_add,
          LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [(Matrix.isSymm_toBilin'_iff_isSymm.mpr hH_symm).eq v u]; ring
      rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval hg_hom,
        scalarHessian_toQuadraticForm'_eq_two_mul_eval hg_hom,
        scalarHessian_toQuadraticForm'_eq_two_mul_eval hg_hom, hker] at hexp; linarith
    let M : ℝ := 1 + ∑ i : I, |v i|
    have hM_pos : 0 < M := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (v i)]
    let ε : ℝ := M⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr hM_pos
    have hεv : ∀ i : I, |ε * v i| < 1 := fun i ↦ by
      have hle : |v i| ≤ ∑ j : I, |v j| :=
        Finset.single_le_sum (f := fun j ↦ |v j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      rw [abs_mul, abs_of_pos hε_pos, show ε * |v i| = |v i| / M by simp [ε, div_eq_inv_mul],
        div_lt_one hM_pos]; linarith
    have hplus : u + ε • v ∈ Set.pi Set.univ (fun _ : I ↦ Set.Ioi (0 : ℝ)) := fun i _ ↦ by
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioi]
      linarith [(abs_lt.mp (hεv i)).1]
    have hminus : u + (-ε) • v ∈ Set.pi Set.univ (fun _ : I ↦ Set.Ioi (0 : ℝ)) := fun i _ ↦ by
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioi]
      linarith [(abs_lt.mp (hεv i)).2]
    have hmid := hconc.2 hplus hminus (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)
    have hmid_pt : (2⁻¹ : ℝ) • (u + ε • v) + (2⁻¹ : ℝ) • (u + (-ε) • v) = u := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    dsimp only at hmid
    rw [hmid_pt, htaylor ε, htaylor (-ε), neg_sq] at hmid
    have hpos_eps : 0 < eval u g + ε ^ 2 * eval v g := by
      rw [← htaylor ε]
      exact eval_pos_of_ne_zero hg_slc.coeff_nonneg hg0 fun i ↦ hplus i (Set.mem_univ i)
    have hval_le : eval u g + ε ^ 2 * eval v g ≤ eval u g :=
      (Real.log_le_log_iff hpos_eps hgu_pos).mp (by simp only [smul_eq_mul] at hmid; linarith)
    have hv_le : eval v g ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (sq_pos_of_pos hε_pos)
    rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval hg_hom v]; linarith

private lemma isMConvex_support_deg_two_of_lorentzianSignature {I : Type*} [Fintype I]
    {f : MvPolynomial I ℝ} (hf_hom : f.IsHomogeneous 2) (hf_nn : ∀ m, 0 ≤ f.coeff m)
    (hH_sig : (scalarHessian f).HasLorentzianSignature) :
    IsMConvex (f.support : Set (I →₀ ℕ)) := by
  classical
  let H : Matrix I I ℝ := scalarHessian f
  have hH_symm : H.IsSymm := scalarHessian_isSymm f
  have hH_form : ∀ i j : I, H i j = f.coeff (Finsupp.single i 1 + Finsupp.single j 1) *
      ((Finsupp.single i 1 + Finsupp.single j 1).prod fun _ k ↦ (k.factorial : ℝ)) := fun i j ↦ by
    change scalarHessian f i j = _
    rw [scalarHessian_apply, constantCoeff_eq, coeff_pderiv, coeff_pderiv, zero_add,
      Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one]
    congr 1; rw [factorial_prod_add_single, Finsupp.prod_single_index (by simp),
      Nat.factorial_one, Nat.cast_one, one_mul]
  have hH_nn : ∀ i j : I, 0 ≤ H i j := fun i j ↦
    hH_form i j ▸ mul_nonneg (hf_nn _) (factorial_prod_pos _).le
  have hH_pos_iff : ∀ i j : I, 0 < H i j ↔ Finsupp.single i 1 + Finsupp.single j 1 ∈ f.support :=
    fun i j ↦ by
      rw [hH_form, mem_support_iff, mul_pos_iff_of_pos_right (factorial_prod_pos _)]
      exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (hf_nn _) (Ne.symm h)⟩
  have hdeg2 : ∀ m : I →₀ ℕ, m.degree = 2 → ∀ i : I, 0 < m i →
      ∃ u : I, m = Finsupp.single i 1 + Finsupp.single u 1 := fun m hm i hi ↦ by
    have hle_i : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr hi
    have hsub : (m - Finsupp.single i 1).degree = 1 := by
      have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle_i)
      rw [map_add, Finsupp.degree_single, hm] at h; omega
    obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr
      (show m - Finsupp.single i 1 ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hsub; omega)
    have hge : Finsupp.single u 1 ≤ m - Finsupp.single i 1 :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu))
    have hd := congr_arg Finsupp.degree (tsub_add_cancel_of_le hge)
    rw [map_add, Finsupp.degree_single, hsub] at hd
    have h0 := (Finsupp.degree_eq_zero_iff
      (m - Finsupp.single i 1 - Finsupp.single u 1)).mp (by omega)
    exact ⟨u, by rw [← (by simpa [h0] using (tsub_add_cancel_of_le hge).symm :
      m - Finsupp.single i 1 = Finsupp.single u 1), add_comm, tsub_add_cancel_of_le hle_i]⟩
  have hbilin_s : ∀ p q : I, Matrix.toBilin' H (Pi.single p 1) (Pi.single q 1) = H p q := by
    intro p q; simp [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec_single, Pi.single_apply]
  have hcs : ∀ (x y : I → ℝ), 0 ≤ Matrix.toBilin' H x x →
      Matrix.toBilin' H x x * Matrix.toBilin' H y y ≤ (Matrix.toBilin' H x y) ^ 2 :=
    fun x y hx ↦ LinearMap.BilinForm.mul_self_le_sq_of_sigPos_le_one (Matrix.toBilin' H)
      (Matrix.isSymm_toBilin'_iff_isSymm.mpr hH_symm) (Matrix.hasLorentzianSignature_iff.mp hH_sig)
      hx (y := y)
  intro a ha b hb i hbi
  have hda : a.degree = 2 := by
    rw [Finsupp.degree_apply]; exact (hf_hom.degree_eq_sum_deg_support (Finset.mem_coe.mp ha)).symm
  have hdb : b.degree = 2 := by
    rw [Finsupp.degree_apply]; exact (hf_hom.degree_eq_sum_deg_support (Finset.mem_coe.mp hb)).symm
  obtain ⟨u, rfl⟩ := hdeg2 a hda i (by omega)
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr
    (show b ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hdb; omega)
  obtain ⟨k, rfl⟩ := hdeg2 b hdb j (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  have hHjk : 0 < H j k := (hH_pos_iff j k).mpr (Finset.mem_coe.mp hb)
  have hHiu : 0 < H i u := (hH_pos_iff i u).mpr (Finset.mem_coe.mp ha)
  by_cases hui : u = i
  · subst hui
    by_cases hji : j = u
    · subst hji; have hki : k ≠ j := by rintro rfl; simp at hbi
      exact ⟨k, by simp [Finsupp.single_eq_of_ne hki], by simpa [add_tsub_cancel_right] using hb⟩
    · by_cases hki : k = u
      · subst hki
        exact ⟨j, by simp [Finsupp.single_eq_of_ne hji],
          by simpa [add_tsub_cancel_right, add_comm] using hb⟩
      · by_cases hij_m : Finsupp.single u 1 + Finsupp.single j 1 ∈ f.support
        · exact ⟨j, by simp [Finsupp.single_eq_of_ne hji],
            by simpa [add_tsub_cancel_right] using Finset.mem_coe.mpr hij_m⟩
        · by_cases hik_m : Finsupp.single u 1 + Finsupp.single k 1 ∈ f.support
          · exact ⟨k, by simp [Finsupp.single_eq_of_ne hki],
              by simpa [add_tsub_cancel_right] using Finset.mem_coe.mpr hik_m⟩
          · exfalso
            have hHuj0 : H u j = 0 :=
              le_antisymm (not_lt.mp (mt (hH_pos_iff u j).mp hij_m)) (hH_nn u j)
            have hHuk0 : H u k = 0 :=
              le_antisymm (not_lt.mp (mt (hH_pos_iff u k).mp hik_m)) (hH_nn u k)
            let v : I → ℝ := Pi.single j 1 + Pi.single k 1
            have hvv : 0 < Matrix.toBilin' H v v := by
              simp only [v, map_add, LinearMap.add_apply, hbilin_s]
              rw [hH_symm.apply j k]; linarith [hH_nn j j, hH_nn k k]
            have hiv : Matrix.toBilin' H (Pi.single u 1) v = 0 := by
              simp only [v, map_add, hbilin_s, hHuj0, hHuk0, add_zero]
            have hbound := hcs (Pi.single u 1) v (by rw [hbilin_s]; exact hHiu.le)
            rw [hbilin_s, hiv] at hbound; nlinarith
  · have hbi0 : (Finsupp.single j 1 + Finsupp.single k 1 : I →₀ ℕ) i = 0 := by
      have : (Finsupp.single i 1 + Finsupp.single u 1 : I →₀ ℕ) i = 1 := by
        simp [Finsupp.single_eq_of_ne (Ne.symm hui)]
      omega
    have hji : j ≠ i := fun h ↦ by subst h; simp at hbi0
    have hki : k ≠ i := fun h ↦ by subst h; simp at hbi0
    by_cases huj : u = j
    · subst huj
      refine ⟨k, ?_, by simpa [add_comm (Finsupp.single i 1), add_tsub_cancel_right] using hb⟩
      by_cases hku : k = u
      · subst hku; simp [Finsupp.single_eq_of_ne hki]
      · simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hku]
    · by_cases huk : u = k
      · subst huk
        refine ⟨j, by simp [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne (Ne.symm huj)], ?_⟩
        convert hb using 1; rw [add_comm (Finsupp.single i 1), add_tsub_cancel_right, add_comm]
      · by_cases huj_m : Finsupp.single u 1 + Finsupp.single j 1 ∈ f.support
        · exact ⟨j, by simp [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne (Ne.symm huj)],
            by simpa [add_comm (Finsupp.single i 1), add_tsub_cancel_right] using
              Finset.mem_coe.mpr huj_m⟩
        · by_cases huk_m : Finsupp.single u 1 + Finsupp.single k 1 ∈ f.support
          · exact ⟨k, by simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne (Ne.symm huk)],
              by simpa [add_comm (Finsupp.single i 1), add_tsub_cancel_right] using
                Finset.mem_coe.mpr huk_m⟩
          · exfalso
            have hHuj0 : H u j = 0 :=
              le_antisymm (not_lt.mp (mt (hH_pos_iff u j).mp huj_m)) (hH_nn u j)
            have hHuk0 : H u k = 0 :=
              le_antisymm (not_lt.mp (mt (hH_pos_iff u k).mp huk_m)) (hH_nn u k)
            let v : I → ℝ := Pi.single j 1 + Pi.single k 1
            have hvv : 0 < Matrix.toBilin' H v v := by
              simp only [v, map_add, LinearMap.add_apply, hbilin_s]
              rw [hH_symm.apply j k]; linarith [hH_nn j j, hH_nn k k]
            have hvu : Matrix.toBilin' H v (Pi.single u 1) = 0 := by
              simp only [v, map_add, LinearMap.add_apply, hbilin_s]
              rw [hH_symm.apply u j, hH_symm.apply u k, hHuj0, hHuk0, add_zero]
            let C : ℝ := Matrix.toBilin' H v (Pi.single i 1)
            let t : ℝ := Matrix.toBilin' H v v * H i u / (C ^ 2 + 1)
            let w : I → ℝ := Pi.single u 1 + t • Pi.single i 1
            have hvw : Matrix.toBilin' H v w = t * C := by
              simp only [w, map_add, map_smul, smul_eq_mul, hvu, zero_add, C]
            have hww : 2 * t * H i u ≤ Matrix.toBilin' H w w := by
              simp only [w, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                smul_eq_mul, hbilin_s]; rw [hH_symm.apply i u]
              have hnn : 0 ≤ H u u + t ^ 2 * H i i :=
                add_nonneg (hH_nn u u) (mul_nonneg (sq_nonneg t) (hH_nn i i))
              calc 2 * t * H i u = 2 * t * H i u + 0 := (add_zero _).symm
                _ ≤ 2 * t * H i u + (H u u + t ^ 2 * H i i) := add_le_add_right hnn _
                _ = _ := by ring
            have hbound := hcs v w hvv.le; rw [hvw] at hbound
            have ht_pos : 0 < t := div_pos (mul_pos hvv hHiu) (by positivity)
            have h2 : 2 * (Matrix.toBilin' H v v * H i u) ≤ t * C ^ 2 :=
              le_of_mul_le_mul_left
                (by convert (mul_le_mul_of_nonneg_left hww hvv.le).trans hbound using 1 <;> ring)
                ht_pos
            have h3 : t * C ^ 2 < Matrix.toBilin' H v v * H i u := by
              dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith only [mul_pos hvv hHiu]
            have hlt : 2 * (Matrix.toBilin' H v v * H i u) < Matrix.toBilin' H v v * H i u :=
              h2.trans_lt h3
            linarith only [hlt, mul_pos hvv hHiu]

private lemma exists_bridge_of_disjoint_concaveOn_log {I : Type*} [DecidableEq I] {d : ℕ}
    (hd : 2 ≤ d) {f : MvPolynomial I ℝ} (hf_hom : f.IsHomogeneous d)
    (hf_nn : ∀ m, 0 ≤ f.coeff m)
    (hconc : ConcaveOn ℝ (Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ)) (fun z ↦ Real.log (eval z f)))
    {a b : I →₀ ℕ} (ha : a ∈ f.support) (hb : b ∈ f.support)
    (hdisj : Disjoint a.support b.support) :
    ∃ c ∈ f.support, c.support ⊆ a.support ∪ b.support ∧
      0 < ∑ r ∈ a.support, c r ∧ ∑ r ∈ a.support, c r < d := by
  by_contra hno; push Not at hno
  have hdichot : ∀ m ∈ f.support, m.support ⊆ a.support ∪ b.support →
      m.support ⊆ a.support ∨ m.support ⊆ b.support := fun m hm hsub ↦ by
    have hm_deg : m.degree = d := by
      rw [Finsupp.degree_apply]; exact (hf_hom.degree_eq_sum_deg_support hm).symm
    have hsplit : ∑ r ∈ a.support, m r + ∑ r ∈ b.support, m r = d := by
      rw [← Finset.sum_union hdisj, ← hm_deg, Finsupp.degree_apply]
      exact (Finset.sum_subset hsub fun r _ hr ↦ Finsupp.notMem_support_iff.mp hr).symm
    by_cases h0 : ∑ r ∈ a.support, m r = 0
    · right; intro r hr
      rcases Finset.mem_union.mp (hsub hr) with hra | hrb
      · exfalso; have := Finsupp.mem_support_iff.mp hr
        have := Finset.single_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hra; omega
      · exact hrb
    · left; have hge := hno m hm hsub (Nat.pos_of_ne_zero h0); intro r hr
      rcases Finset.mem_union.mp (hsub hr) with hra | hrb
      · exact hra
      · exfalso; have := Finsupp.mem_support_iff.mp hr
        have := Finset.single_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hrb; omega
  let A : ℝ := ∑ m ∈ f.support.filter (fun m ↦ m.support ⊆ a.support), f.coeff m
  let B : ℝ := ∑ m ∈ f.support.filter (fun m ↦ m.support ⊆ b.support), f.coeff m
  have hA_pos : 0 < A := lt_of_lt_of_le (lt_of_le_of_ne (hf_nn a) (Ne.symm (mem_support_iff.mp ha)))
    (Finset.single_le_sum (fun m _ ↦ hf_nn m) (Finset.mem_filter.mpr ⟨ha, Subset.rfl⟩))
  have hB_pos : 0 < B := lt_of_lt_of_le (lt_of_le_of_ne (hf_nn b) (Ne.symm (mem_support_iff.mp hb)))
    (Finset.single_le_sum (fun m _ ↦ hf_nn m) (Finset.mem_filter.mpr ⟨hb, Subset.rfl⟩))
  let s₀ : ℝ := A⁻¹ ^ ((d : ℝ)⁻¹); let t₀ : ℝ := B⁻¹ ^ ((d : ℝ)⁻¹)
  have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos (inv_pos.mpr hA_pos) _
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (inv_pos.mpr hB_pos) _
  have hpow1 : ∀ x : ℝ, 0 < x → x * (x⁻¹ ^ ((d : ℝ)⁻¹)) ^ d = 1 := fun x hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hx).le, inv_mul_cancel₀ (by positivity),
      Real.rpow_one, mul_inv_cancel₀ hx.ne']
  have hs₀_pow : A * s₀ ^ d = 1 := hpow1 A hA_pos
  have ht₀_pow : B * t₀ ^ d = 1 := hpow1 B hB_pos
  let zfun : ℝ → ℝ → ℝ → I → ℝ := fun s t ε r ↦
    if r ∈ a.support then s else if r ∈ b.support then t else ε
  have heval0 : ∀ s t : ℝ, eval (zfun s t 0) f = A * s ^ d + B * t ^ d := fun s t ↦ by
    rw [eval_eq]
    have hterm : ∀ m ∈ f.support, f.coeff m * (∏ r ∈ m.support, (zfun s t 0 r) ^ m r) =
        (if m.support ⊆ a.support then f.coeff m * s ^ d else 0) +
        (if m.support ⊆ b.support then f.coeff m * t ^ d else 0) := fun m hm ↦ by
      have hm_deg : m.degree = d := by
        rw [Finsupp.degree_apply]; exact (hf_hom.degree_eq_sum_deg_support hm).symm
      have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hm_deg; omega
      by_cases hsub : m.support ⊆ a.support ∪ b.support
      · rcases hdichot m hm hsub with hma | hmb
        · have hnotb : ¬ m.support ⊆ b.support := fun h ↦ by
            obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
            exact Finset.disjoint_left.mp hdisj (hma hr) (h hr)
          simp only [hma, hnotb, ↓reduceIte, add_zero]; congr 1
          have hprod : ∏ r ∈ m.support, (zfun s t 0 r) ^ m r = ∏ r ∈ m.support, s ^ m r :=
            Finset.prod_congr rfl fun r hr ↦ by simp only [zfun, hma hr, ↓reduceIte]
          rw [hprod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hm_deg]
        · have hnota : ¬ m.support ⊆ a.support := fun h ↦ by
            obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
            exact Finset.disjoint_left.mp hdisj (h hr) (hmb hr)
          simp only [hnota, hmb, ↓reduceIte, zero_add]; congr 1
          have hprod : ∏ r ∈ m.support, (zfun s t 0 r) ^ m r = ∏ r ∈ m.support, t ^ m r :=
            Finset.prod_congr rfl fun r hr ↦ by
              have hrb := hmb hr; have hna := Finset.disjoint_right.mp hdisj hrb
              simp only [zfun, hna, hrb, ↓reduceIte]
          rw [hprod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hm_deg]
      · have hnota : ¬ m.support ⊆ a.support := fun h ↦ hsub (h.trans Finset.subset_union_left)
        have hnotb : ¬ m.support ⊆ b.support := fun h ↦ hsub (h.trans Finset.subset_union_right)
        simp only [hnota, hnotb, ↓reduceIte, add_zero]
        obtain ⟨r, hr_m, hr_not⟩ := Finset.not_subset.mp hsub
        have hna : r ∉ a.support := fun h ↦ hr_not (Finset.mem_union_left _ h)
        have hnb : r ∉ b.support := fun h ↦ hr_not (Finset.mem_union_right _ h)
        have hz0 : (zfun s t 0 r) ^ m r = 0 := by
          simp only [zfun, hna, hnb, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp hr_m)]
        rw [Finset.prod_eq_zero hr_m hz0, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul]
  have hpoint : ∀ ε : ℝ, 0 < ε → eval (zfun s₀ ε ε) f * eval (zfun ε t₀ ε) f ≤
      (eval (zfun ((s₀ + ε) / 2) ((t₀ + ε) / 2) ε) f) ^ 2 := fun ε hε ↦ by
    have hz1 : zfun s₀ ε ε ∈ Set.pi Set.univ (fun _ : I ↦ Set.Ioi (0 : ℝ)) := fun r _ ↦ by
      simp only [zfun, Set.mem_Ioi]; split_ifs <;> assumption
    have hz2 : zfun ε t₀ ε ∈ Set.pi Set.univ (fun _ : I ↦ Set.Ioi (0 : ℝ)) := fun r _ ↦ by
      simp only [zfun, Set.mem_Ioi]; split_ifs <;> assumption
    have hmid_eq : (2⁻¹ : ℝ) • zfun s₀ ε ε + (2⁻¹ : ℝ) • zfun ε t₀ ε =
        zfun ((s₀ + ε) / 2) ((t₀ + ε) / 2) ε := by
      ext r; simp only [zfun, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    have hmid := hconc.2 hz1 hz2 (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)
    dsimp only at hmid; rw [hmid_eq] at hmid
    have hf0 : f ≠ 0 := support_nonempty.mp ⟨a, ha⟩
    have hp1 := eval_pos_of_ne_zero hf_nn hf0 fun r ↦ hz1 r (Set.mem_univ r)
    have hp2 := eval_pos_of_ne_zero hf_nn hf0 fun r ↦ hz2 r (Set.mem_univ r)
    have hp3 : 0 < eval (zfun ((s₀ + ε) / 2) ((t₀ + ε) / 2) ε) f :=
      eval_pos_of_ne_zero hf_nn hf0 fun r ↦ by dsimp only [zfun]; split_ifs <;> linarith
    refine (Real.log_le_log_iff (mul_pos hp1 hp2) (sq_pos_of_pos hp3)).mp ?_
    rw [Real.log_mul hp1.ne' hp2.ne', Real.log_pow]
    simp only [smul_eq_mul, Nat.cast_ofNat] at hmid ⊢; linarith
  have hz_cont : ∀ (fs ft fe : ℝ → ℝ), Continuous fs → Continuous ft → Continuous fe →
      Continuous fun ε : ℝ ↦ zfun (fs ε) (ft ε) (fe ε) := fun _ _ _ h1 h2 h3 ↦
    continuous_pi fun r ↦ by dsimp only [zfun]; split_ifs <;> assumption
  have hcontL : Continuous fun ε : ℝ ↦ eval (zfun s₀ ε ε) f * eval (zfun ε t₀ ε) f :=
    ((continuous_eval_mvPolynomial f).comp (hz_cont _ _ _ continuous_const continuous_id
      continuous_id)).mul ((continuous_eval_mvPolynomial f).comp
        (hz_cont _ _ _ continuous_id continuous_const continuous_id))
  have hcontR : Continuous fun ε : ℝ ↦ (eval (zfun ((s₀ + ε) / 2) ((t₀ + ε) / 2) ε) f) ^ 2 :=
    ((continuous_eval_mvPolynomial f).comp (hz_cont _ _ _
      ((continuous_const.add continuous_id).div_const 2)
      ((continuous_const.add continuous_id).div_const 2) continuous_id)).pow 2
  have hlim : eval (zfun s₀ 0 0) f * eval (zfun 0 t₀ 0) f ≤
      (eval (zfun ((s₀ + 0) / 2) ((t₀ + 0) / 2) 0) f) ^ 2 :=
    le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (hcontL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ hpoint ε hε)
  rw [heval0, heval0, heval0, add_zero, add_zero, zero_pow (by omega : d ≠ 0), mul_zero,
    add_zero, mul_zero, zero_add, hs₀_pow, ht₀_pow, div_pow, div_pow, ← mul_div_assoc,
    ← mul_div_assoc, hs₀_pow, ht₀_pow, one_mul] at hlim
  have h2d : (4 : ℝ) ≤ (2 : ℝ) ^ d :=
    (show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hd)
  have hval : 1 / (2 : ℝ) ^ d + 1 / (2 : ℝ) ^ d ≤ 2⁻¹ := by
    rw [show (1 : ℝ) / (2 : ℝ) ^ d + 1 / (2 : ℝ) ^ d = 2 / (2 : ℝ) ^ d by ring,
      div_le_iff₀ (by positivity)]; linarith
  have hsq := pow_le_pow_left₀ (by positivity) hval 2; linarith

private lemma exists_adjacent_bridge {I : Type*} [DecidableEq I] {n : ℕ}
    {f : MvPolynomial I ℝ} (hf_hom : f.IsHomogeneous (n + 3))
    (hexch : ∀ {x y : I →₀ ℕ} {i k : I}, x ∈ f.support → y ∈ f.support →
      0 < x k → 0 < y k → y i < x i →
      ∃ j : I, x j < y j ∧ x - Finsupp.single i 1 + Finsupp.single j 1 ∈ f.support)
    {a b : I →₀ ℕ} (ha : a ∈ f.support) (hdisj : Disjoint a.support b.support)
    (hbr : ∃ c ∈ f.support, c.support ⊆ a.support ∪ b.support ∧
      0 < ∑ r ∈ a.support, c r ∧ ∑ r ∈ a.support, c r < n + 3) :
    ∃ i₀ ∈ a.support, ∃ j₀ ∈ b.support,
      a - Finsupp.single i₀ 1 + Finsupp.single j₀ 1 ∈ f.support := by
  let S : Finset (I →₀ ℕ) := f.support.filter fun c ↦
    c.support ⊆ a.support ∪ b.support ∧ 0 < ∑ r ∈ a.support, c r ∧ ∑ r ∈ a.support, c r < n + 3
  have hS_ne : S.Nonempty := by
    obtain ⟨c, h1, h2, h3, h4⟩ := hbr; exact ⟨c, Finset.mem_filter.mpr ⟨h1, h2, h3, h4⟩⟩
  obtain ⟨c₀, hc₀S, hc₀_max⟩ := Finset.exists_max_image S (fun c ↦ ∑ r ∈ a.support, c r) hS_ne
  have hwc₀ : ∑ r ∈ a.support, c₀ r = n + 2 := by
    obtain ⟨hc₀_s, hc₀_sub, hc₀_pos, hc₀_lt⟩ := Finset.mem_filter.mp hc₀S
    have hc₀_deg : c₀.degree = n + 3 := by
      rw [Finsupp.degree_apply]; exact (hf_hom.degree_eq_sum_deg_support hc₀_s).symm
    obtain ⟨u, hu_a, hcu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc₀_pos.ne'
    have hsum_b : ∑ r ∈ b.support, c₀ r = n + 3 - ∑ r ∈ a.support, c₀ r := by
      have htot : ∑ r ∈ a.support, c₀ r + ∑ r ∈ b.support, c₀ r = n + 3 := by
        rw [← Finset.sum_union hdisj, ← hc₀_deg, Finsupp.degree_apply]
        exact (Finset.sum_subset hc₀_sub fun r _ hr ↦ Finsupp.notMem_support_iff.mp hr).symm
      omega
    obtain ⟨j, hj_b, hcj⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (show ∑ r ∈ b.support, c₀ r ≠ 0 by omega)
    have haj0 : a j = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hj_b)
    obtain ⟨v, hv_lt, hc'⟩ := hexch hc₀_s ha (Nat.pos_of_ne_zero hcu)
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu_a)) (by omega : a j < c₀ j)
    let c₀' : I →₀ ℕ := c₀ - Finsupp.single j 1 + Finsupp.single v 1
    have hv_a : v ∈ a.support := Finsupp.mem_support_iff.mpr (by omega)
    have hj_na : j ∉ a.support := Finset.disjoint_right.mp hdisj hj_b
    have hwc' : ∑ r ∈ a.support, c₀' r = (∑ r ∈ a.support, c₀ r) + 1 := by
      have h1 : ∀ r ∈ a.support, c₀' r = c₀ r + if v = r then 1 else 0 := fun r hr ↦ by
        simp only [c₀', Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne (show r ≠ j from fun h ↦ hj_na (h ▸ hr)), tsub_zero,
          Finsupp.single_apply]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq a.support v]
      simp [hv_a]
    have hc'_sub : c₀'.support ⊆ a.support ∪ b.support := fun r hr ↦ by
      by_cases hrv : r = v
      · subst hrv; exact Finset.mem_union_left _ hv_a
      · have hne := Finsupp.mem_support_iff.mp hr
        simp only [c₀', Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne hrv, add_zero] at hne
        exact hc₀_sub (Finsupp.mem_support_iff.mpr (by omega))
    by_contra hne
    have := hc₀_max c₀' (Finset.mem_filter.mpr ⟨hc', hc'_sub, by omega, by omega⟩); omega
  let S1 : Finset (I →₀ ℕ) := S.filter fun c ↦ ∑ r ∈ a.support, c r = n + 2
  obtain ⟨c, hcS1, hc_min⟩ := Finset.exists_min_image S1
    (fun c ↦ ∑ r ∈ a.support, (c r - a r)) ⟨c₀, Finset.mem_filter.mpr ⟨hc₀S, hwc₀⟩⟩
  obtain ⟨hcS, hwc⟩ := Finset.mem_filter.mp hcS1
  obtain ⟨hc_s, hc_sub, _, _⟩ := Finset.mem_filter.mp hcS
  have hc_le_a : ∀ r ∈ a.support, c r ≤ a r := fun r hr_a ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨v, hv_lt, hc'⟩ := hexch hc_s ha (by omega : 0 < c r)
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr_a)) hgt
    let c' : I →₀ ℕ := c - Finsupp.single r 1 + Finsupp.single v 1
    have hv_a : v ∈ a.support := Finsupp.mem_support_iff.mpr (by omega)
    have hvr : v ≠ r := fun h ↦ by subst h; omega
    have hwc' : ∑ s ∈ a.support, c' s = n + 2 := by
      have h1 : ∀ s ∈ a.support, c' s + (if r = s then 1 else 0) = c s + (if v = s then 1 else 0) :=
        fun s _ ↦ by
          simp only [c', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h1 : r = s
          · subst h1; simp [hvr]; omega
          · by_cases h2 : v = s
            · subst h2; simp [h1]
            · simp [h1, h2]
      have h2 := Finset.sum_congr rfl h1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq a.support r,
        Finset.sum_ite_eq a.support v] at h2
      simp only [hr_a, hv_a, ↓reduceIte] at h2; omega
    have hc'_sub : c'.support ⊆ a.support ∪ b.support := fun s hs ↦ by
      by_cases hsv : s = v
      · subst hsv; exact Finset.mem_union_left _ hv_a
      · have hne := Finsupp.mem_support_iff.mp hs
        simp only [c', Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne hsv, add_zero] at hne
        exact hc_sub (Finsupp.mem_support_iff.mpr (by omega))
    have hdist_lt : ∑ s ∈ a.support, (c' s - a s) < ∑ s ∈ a.support, (c s - a s) := by
      refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨r, hr_a, ?_⟩
      · simp only [c', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases h1 : r = s
        · subst h1; simp [hvr]; omega
        · by_cases h2 : v = s
          · subst h2; simp [h1]; omega
          · simp [h1, h2]
      · simp only [c', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hvr.symm]; omega
    have := hc_min c' (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hc', hc'_sub, by omega, by omega⟩, hwc'⟩); omega
  have ha_deg : a.degree = n + 3 := by
    rw [Finsupp.degree_apply]; exact (hf_hom.degree_eq_sum_deg_support ha).symm
  have hc_deg : c.degree = n + 3 := by
    rw [Finsupp.degree_apply]; exact (hf_hom.degree_eq_sum_deg_support hc_s).symm
  have hsum_b : ∑ r ∈ b.support, c r = 1 := by
    have htot : ∑ r ∈ a.support, c r + ∑ r ∈ b.support, c r = n + 3 := by
      rw [← Finset.sum_union hdisj, ← hc_deg, Finsupp.degree_apply]
      exact (Finset.sum_subset hc_sub fun r _ hr ↦ Finsupp.notMem_support_iff.mp hr).symm
    omega
  obtain ⟨j₀, hj₀_b, _⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ r ∈ b.support, c r ≠ 0)
  have hcj₀ : c j₀ = 1 := by
    have := Finset.single_le_sum (f := fun r ↦ c r) (fun _ _ ↦ Nat.zero_le _) hj₀_b; omega
  have hc_b0 : ∀ r ∈ b.support, r ≠ j₀ → c r = 0 := fun r hrb hne ↦ by
    have hle := Finset.sum_le_sum_of_subset (f := fun s ↦ c s)
      (Finset.insert_subset hj₀_b (Finset.singleton_subset_iff.mpr hrb))
    rw [Finset.sum_pair hne.symm] at hle; omega
  have hsum_d : ∑ r ∈ a.support, (a r - c r) = 1 := by
    have h1 : ∑ r ∈ a.support, (a r - c r) + ∑ r ∈ a.support, c r = ∑ r ∈ a.support, a r := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r hr ↦ Nat.sub_add_cancel (hc_le_a r hr)
    rw [← Finsupp.degree_apply, ha_deg, hwc] at h1; omega
  obtain ⟨i₀, hi₀_a, _⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ r ∈ a.support, (a r - c r) ≠ 0)
  have hai₀ : a i₀ - c i₀ = 1 := by
    have := Finset.single_le_sum (f := fun r ↦ a r - c r) (fun _ _ ↦ Nat.zero_le _) hi₀_a; omega
  have ha_c_eq : ∀ r ∈ a.support, r ≠ i₀ → a r = c r := fun r hra hne ↦ by
    have hle := Finset.sum_le_sum_of_subset (f := fun s ↦ a s - c s)
      (Finset.insert_subset hi₀_a (Finset.singleton_subset_iff.mpr hra))
    rw [Finset.sum_pair hne.symm] at hle; have := hc_le_a r hra; omega
  refine ⟨i₀, hi₀_a, j₀, hj₀_b, ?_⟩
  convert hc_s using 1; ext r; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
  by_cases hra : r ∈ a.support
  · have hrj : r ≠ j₀ := fun h ↦ Finset.disjoint_left.mp hdisj hra (h ▸ hj₀_b)
    rw [Finsupp.single_eq_of_ne hrj, add_zero]
    by_cases hri₀ : r = i₀
    · subst hri₀; rw [Finsupp.single_eq_same]; have := hc_le_a r hra; omega
    · rw [Finsupp.single_eq_of_ne hri₀, tsub_zero, ha_c_eq r hra hri₀]
  · rw [Finsupp.notMem_support_iff.mp hra, zero_tsub, zero_add]
    by_cases hrb : r ∈ b.support
    · by_cases hrj₀ : r = j₀
      · subst hrj₀; rw [Finsupp.single_eq_same, hcj₀]
      · rw [Finsupp.single_eq_of_ne hrj₀, hc_b0 r hrb hrj₀]
    · have hcr0 : c r = 0 := by
        by_contra hne
        rcases Finset.mem_union.mp (hc_sub (Finsupp.mem_support_iff.mpr hne)) with h | h
        · exact hra h
        · exact hrb h
      rw [Finsupp.single_eq_of_ne (show r ≠ j₀ from fun h ↦ hrb (h ▸ hj₀_b)), hcr0]

private lemma isMConvex_support_of_isStronglyLogConcave {I : Type*} [Finite I] {d : ℕ}
    {f : MvPolynomial I ℝ} (hf_hom : f.IsHomogeneous d) (hf_slc : f.IsStronglyLogConcave) :
    IsMConvex (f.support : Set (I →₀ ℕ)) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  induction d generalizing f with
  | zero =>
    exact isMConvex_degree_le_one (d := 0) (by omega) fun a ha ↦ by
      rw [Finsupp.degree_apply]
      exact (hf_hom.degree_eq_sum_deg_support (Finset.mem_coe.mp ha)).symm
  | succ d ih =>
    rcases d with _ | _ | n
    · exact isMConvex_degree_le_one (d := 1) le_rfl fun a ha ↦ by
        rw [Finsupp.degree_apply]
        exact (hf_hom.degree_eq_sum_deg_support (Finset.mem_coe.mp ha)).symm
    · exact isMConvex_support_deg_two_of_lorentzianSignature hf_hom hf_slc.coeff_nonneg
        (hasLorentzianSignature_of_deg_two_isStronglyLogConcave hf_hom hf_slc)
    · have hih_pd : ∀ k : I, IsMConvex ((MvPolynomial.pderiv k f).support : Set (I →₀ ℕ)) :=
        fun k ↦ ih (hf_hom.pderiv (i := k)) (hf_slc.pderiv k)
      have hpd_mem : ∀ (k : I) (m : I →₀ ℕ),
          m ∈ (MvPolynomial.pderiv k f).support ↔ m + Finsupp.single k 1 ∈ f.support := fun k m ↦ by
        rw [mem_support_iff, mem_support_iff, coeff_pderiv, mul_ne_zero_iff]
        exact and_iff_left (by exact_mod_cast Nat.succ_ne_zero (m k))
      have hexch : ∀ {x y : I →₀ ℕ} {i k : I}, x ∈ f.support → y ∈ f.support →
          0 < x k → 0 < y k → y i < x i →
          ∃ j : I, x j < y j ∧ x - Finsupp.single i 1 + Finsupp.single j 1 ∈ f.support := by
        intro x y i k hx hy hxk hyk hyi
        let x' : I →₀ ℕ := x - Finsupp.single k 1; let y' : I →₀ ℕ := y - Finsupp.single k 1
        have hx' : x' ∈ (MvPolynomial.pderiv k f).support := (hpd_mem k _).mpr
          (by rwa [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hxk)])
        have hy' : y' ∈ (MvPolynomial.pderiv k f).support := (hpd_mem k _).mpr
          (by rwa [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hyk)])
        have hlt' : y' i < x' i := by
          by_cases hki : k = i
          · subst hki; simp only [x', y', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp only [x', y', Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hki)]; omega
        obtain ⟨j, hjlt, hjmem⟩ := hih_pd k x' (Finset.mem_coe.mpr hx') y' (Finset.mem_coe.mpr hy')
          i hlt'
        have hxj : x j < y j := by
          simp only [x', y', Finsupp.tsub_apply, Finsupp.single_apply] at hjlt
          split_ifs at hjlt <;> omega
        refine ⟨j, hxj, ?_⟩
        convert (hpd_mem k _).mp (Finset.mem_coe.mp hjmem) using 1
        ext v; simp only [x', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hkv : k = v
        · subst hkv; by_cases hiv : i = k
          · subst hiv; simp only [↓reduceIte]; omega
          · simp only [↓reduceIte, hiv]; omega
        · by_cases hiv : i = v
          · subst hiv; simp only [↓reduceIte, hkv]; omega
          · simp only [hkv, hiv, ↓reduceIte]; omega
      intro a ha b hb i hbi
      have ha_s : a ∈ f.support := Finset.mem_coe.mp ha
      have hb_s : b ∈ f.support := Finset.mem_coe.mp hb
      by_cases hov : ∃ k : I, 0 < a k ∧ 0 < b k
      · obtain ⟨k, hak, hbk⟩ := hov
        obtain ⟨j, hjlt, hjmem⟩ := hexch ha_s hb_s hak hbk hbi
        exact ⟨j, hjlt, Finset.mem_coe.mpr hjmem⟩
      · push Not at hov
        have hdisj : Disjoint a.support b.support := Finset.disjoint_left.mpr fun k hka hkb ↦ by
          have hak := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hka)
          have hbk := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hkb)
          exact absurd hbk (not_lt.mpr (Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (hov k hak))))
        have hbr := exists_bridge_of_disjoint_concaveOn_log (by omega) hf_hom hf_slc.coeff_nonneg
          (hf_slc.concaveOn_log_eval (support_nonempty.mp ⟨a, ha_s⟩)) ha_s hb_s hdisj
        obtain ⟨i₀, hi₀_a, j₀, hj₀_b, hc_s⟩ := exists_adjacent_bridge hf_hom hexch ha_s hdisj hbr
        have hj₀_lt : a j₀ < b j₀ := by
          have := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hj₀_b)
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₀_b); omega
        by_cases hii₀ : i₀ = i
        · subst hii₀; exact ⟨j₀, hj₀_lt, Finset.mem_coe.mpr hc_s⟩
        · let c : I →₀ ℕ := a - Finsupp.single i₀ 1 + Finsupp.single j₀ 1
          have hi_a : i ∈ a.support := Finsupp.mem_support_iff.mpr (by omega)
          have hij₀ : j₀ ≠ i := fun h ↦ Finset.disjoint_left.mp hdisj hi_a (h ▸ hj₀_b)
          have hbi0 : b i = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hi_a)
          have hci_pos : 0 < c i := by
            simp only [c, Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (Ne.symm hii₀),
              Finsupp.single_eq_of_ne (Ne.symm hij₀)]; omega
          have hcj₀ : 0 < c j₀ := by simp [c]
          obtain ⟨j₁, hj₁_lt, hc'⟩ := hexch hc_s hb_s hcj₀
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₀_b)) (by omega : b i < c i)
          have hj₁_b : j₁ ∈ b.support := Finsupp.mem_support_iff.mpr (by omega)
          have hsub_le : Finsupp.single i₀ 1 + Finsupp.single i 1 ≤ a := fun r ↦ by
            simp only [Finsupp.add_apply, Finsupp.single_apply]
            have hai₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀_a)
            by_cases h1 : i₀ = r
            · subst h1; simp [Ne.symm hii₀]; omega
            · by_cases h2 : i = r
              · subst h2; simp [h1]; omega
              · simp [h1, h2]
          let rem : I →₀ ℕ := a - (Finsupp.single i₀ 1 + Finsupp.single i 1)
          have hrem_deg : rem.degree = n + 1 := by
            have ha_deg : a.degree = n + 3 := by
              rw [Finsupp.degree_apply]; exact (hf_hom.degree_eq_sum_deg_support ha_s).symm
            have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hsub_le)
            rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, ha_deg] at h
            dsimp only [rem]; omega
          obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr
            (show rem ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hrem_deg; omega)
          have hu_rem : 1 ≤ rem u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
          have hau : 0 < a u := by
            simp only [rem, Finsupp.tsub_apply, Finsupp.add_apply] at hu_rem; omega
          let c' : I →₀ ℕ := c - Finsupp.single i 1 + Finsupp.single j₁ 1
          have hc'_eq : c' = rem + Finsupp.single j₀ 1 + Finsupp.single j₁ 1 := by
            ext r
            simp only [c', c, rem, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            have hai₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀_a)
            by_cases h1 : i₀ = r
            · subst h1
              have h1j₀ : j₀ ≠ i₀ := fun h ↦ Finset.disjoint_left.mp hdisj hi₀_a (h ▸ hj₀_b)
              simp only [↓reduceIte, Ne.symm hii₀, h1j₀]; omega
            · by_cases h2 : i = r
              · subst h2; simp only [h1, ↓reduceIte, hij₀]; omega
              · simp only [h1, h2, ↓reduceIte]; omega
          have hc'u : 0 < c' u := by rw [hc'_eq]; simp only [Finsupp.add_apply]; omega
          have hc'i_lt : c' i < a i := by
            have hij₁ : j₁ ≠ i := fun h ↦ Finset.disjoint_left.mp hdisj hi_a (h ▸ hj₁_b)
            rw [hc'_eq, Finsupp.add_apply, Finsupp.add_apply,
              Finsupp.single_eq_of_ne hij₀.symm, Finsupp.single_eq_of_ne hij₁.symm,
              add_zero, add_zero]
            simp only [rem, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (Ne.symm hii₀)]; omega
          obtain ⟨j, hj_lt, hj_mem⟩ := hexch ha_s (show c' ∈ f.support from hc') hau hc'u hc'i_lt
          have hj_cases : j = j₀ ∨ j = j₁ := by
            by_contra hne; push Not at hne
            rw [hc'_eq, Finsupp.add_apply, Finsupp.add_apply,
              Finsupp.single_eq_of_ne hne.1, Finsupp.single_eq_of_ne hne.2,
              add_zero, add_zero] at hj_lt
            simp only [rem, Finsupp.tsub_apply] at hj_lt; omega
          rcases hj_cases with hj_eq | hj_eq
          · subst hj_eq; exact ⟨j, hj₀_lt, Finset.mem_coe.mpr hj_mem⟩
          · subst hj_eq
            have haj₁ := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hj₁_b)
            have hbj₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₁_b)
            exact ⟨j, by omega, Finset.mem_coe.mpr hj_mem⟩

/-- **Brändén–Huh Converse Implication**: every homogeneous strongly log-concave polynomial over
$\mathbb{R}$ is Lorentzian. -/
theorem IsStronglyLogConcave.isLorentzian {I : Type*} [Fintype I] {d : ℕ} {f : MvPolynomial I ℝ}
    (hdeg : f.IsHomogeneous d) (hslc : f.IsStronglyLogConcave) : f.IsLorentzian d := by
  refine ⟨⟨hdeg, hslc.coeff_nonneg, fun α hα ↦ ?_⟩,
    isMConvex_support_of_isStronglyLogConcave hdeg hslc⟩
  have hhom2 : (MvPolynomial.iterPDeriv α f).IsHomogeneous 2 := by
    have h := hdeg.iterPDeriv α; rwa [show d - α.sum (fun _ k ↦ k) = 2 by omega] at h
  exact hasLorentzianSignature_of_deg_two_isStronglyLogConcave hhom2 (hslc.iterPDeriv α)

/-- **Brändén–Huh Equivalence**: a homogeneous degree-$d$ polynomial over $\mathbb{R}$ is
Lorentzian if and only if it is strongly log-concave. -/
theorem isLorentzian_iff_isStronglyLogConcave {I : Type*} [Fintype I] {d : ℕ}
    {f : MvPolynomial I ℝ} (hdeg : f.IsHomogeneous d) :
    f.IsLorentzian d ↔ f.IsStronglyLogConcave :=
  ⟨IsLorentzian.isStronglyLogConcave, IsStronglyLogConcave.isLorentzian hdeg⟩

end StronglyLogConcave

/-! ### 3. Root Concavity and Linearized Product-Moment Bound -/

section RootConcavityAndMomentBound

private lemma eval_smul_of_isHomogeneous {I : Type*} {d : ℕ} {f : MvPolynomial I ℝ}
    (hdeg : f.IsHomogeneous d) (c : ℝ) (z : I → ℝ) :
    eval (c • z) f = c ^ d * eval z f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmd : m.degree = d := by
    rw [Finsupp.degree_apply]; exact (hdeg.degree_eq_sum_deg_support hm).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, hmd]; ring

/-- **Root Concavity of Homogeneous Strongly Log-Concave Polynomials**: if $f \in \mathbb{R}[x_i :
i \in I]$ is nonzero, homogeneous of degree $d > 0$, and strongly log-concave, then
$z \mapsto f(z)^{1/d}$ is concave on the positive orthant $(0, \infty)^I$. -/
theorem IsStronglyLogConcave.concaveOn_rpow_inv {I : Type*} {d : ℕ} (hd : 0 < d)
    {f : MvPolynomial I ℝ} (hdeg : f.IsHomogeneous d) (hslc : f.IsStronglyLogConcave)
    (hf0 : f ≠ 0) :
    ConcaveOn ℝ (Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ))
      (fun z ↦ (eval z f) ^ ((d : ℝ)⁻¹)) := by
  have hconv : Convex ℝ (Set.pi Set.univ fun _ : I ↦ Set.Ioi (0 : ℝ)) :=
    convex_pi fun _ _ ↦ convex_Ioi 0
  have hlog_conc := hslc.concaveOn_log_eval hf0
  refine ⟨hconv, fun u hu v hv a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show a = 1 by linarith]
  have hu_pos := eval_pos_of_ne_zero hslc.coeff_nonneg hf0 fun i ↦ hu i (Set.mem_univ i)
  have hv_pos := eval_pos_of_ne_zero hslc.coeff_nonneg hf0 fun i ↦ hv i (Set.mem_univ i)
  let A : ℝ := (eval u f) ^ ((d : ℝ)⁻¹); let B : ℝ := (eval v f) ^ ((d : ℝ)⁻¹)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hu_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hv_pos _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hrpow_pow : ∀ x : ℝ, 0 < x → (x ^ ((d : ℝ)⁻¹)) ^ d = x := fun x hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
  let S : ℝ := a * A + b * B
  have hS_pos : 0 < S := by positivity
  let t₁ : ℝ := a * A / S; let t₂ : ℝ := b * B / S
  have ht12 : t₁ + t₂ = 1 := by dsimp only [t₁, t₂, S]; field_simp
  let u' : I → ℝ := A⁻¹ • u; let v' : I → ℝ := B⁻¹ • v
  have hu'_mem : u' ∈ Set.pi Set.univ (fun _ : I ↦ Set.Ioi (0 : ℝ)) := fun i _ ↦
    mul_pos (inv_pos.mpr hA_pos) (hu i (Set.mem_univ i))
  have hv'_mem : v' ∈ Set.pi Set.univ (fun _ : I ↦ Set.Ioi (0 : ℝ)) := fun i _ ↦
    mul_pos (inv_pos.mpr hB_pos) (hv i (Set.mem_univ i))
  have heval_u' : eval u' f = 1 := by
    rw [eval_smul_of_isHomogeneous hdeg, inv_pow, hrpow_pow _ hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have heval_v' : eval v' f = 1 := by
    rw [eval_smul_of_isHomogeneous hdeg, inv_pow, hrpow_pow _ hv_pos, inv_mul_cancel₀ hv_pos.ne']
  have hcomb : a • u + b • v = S • (t₁ • u' + t₂ • v') := by
    ext i; simp only [u', v', t₁, t₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hA_pos.ne'; have := hB_pos.ne'; have := hS_pos.ne'; field_simp
  have hlog_ge : 0 ≤ Real.log (eval (t₁ • u' + t₂ • v') f) := by
    have h := hlog_conc.2 hu'_mem hv'_mem (by positivity) (by positivity) ht12
    dsimp only at h; rw [heval_u', heval_v', Real.log_one] at h; simpa using h
  have hmid_pos := eval_pos_of_ne_zero hslc.coeff_nonneg hf0 fun i ↦
    (hconv hu'_mem hv'_mem (by positivity) (by positivity) ht12) i (Set.mem_univ i)
  have hge1 : 1 ≤ eval (t₁ • u' + t₂ • v') f := by
    rwa [← Real.log_le_log_iff zero_lt_one hmid_pos, Real.log_one]
  have hSd_le : S ^ d ≤ eval (a • u + b • v) f := by
    rw [hcomb, eval_smul_of_isHomogeneous hdeg]
    simpa [mul_one] using mul_le_mul_of_nonneg_left hge1 (by positivity : (0 : ℝ) ≤ S ^ d)
  have hrpow :=
    Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ S ^ d) hSd_le (inv_nonneg.mpr hd_pos.le)
  rw [← Real.rpow_natCast S d, ← Real.rpow_mul hS_pos.le, mul_inv_cancel₀ hd_pos.ne',
    Real.rpow_one] at hrpow
  simpa only [smul_eq_mul, S, A, B] using hrpow

/-- **Linearized Product-Moment Bound for Strongly Log-Concave Polynomials**: if
$f \in \mathbb{R}[x_i : i \in I]$ is homogeneous of degree $d > 0$, strongly log-concave, and
normalized by $f(\mathbf{1}) = 1$, then for every $z \in \mathbb{R}_{\ge 0}^I$,
$f(z) \le \bigl(\frac{1}{d} \sum_{i \in I} (\partial_i f)(\mathbf{1})\, z_i\bigr)^d$. -/
theorem IsStronglyLogConcave.eval_le_pow_sum_pderiv_one {I : Type*} [Fintype I] {d : ℕ}
    (hd : 0 < d) {f : MvPolynomial I ℝ} (hdeg : f.IsHomogeneous d) (hslc : f.IsStronglyLogConcave)
    (h1 : eval (fun _ ↦ (1 : ℝ)) f = 1) {z : I → ℝ} (hz : ∀ i, 0 ≤ z i) :
    eval z f ≤
      ((d : ℝ)⁻¹ * ∑ i : I, eval (fun _ ↦ (1 : ℝ)) (MvPolynomial.pderiv i f) * z i) ^ d := by
  have hpos_case : ∀ w : I → ℝ, (∀ i, 0 < w i) → eval w f ≤
      ((d : ℝ)⁻¹ * ∑ i : I, eval (fun _ ↦ (1 : ℝ)) (MvPolynomial.pderiv i f) * w i) ^ d := by
    intro w hw
    have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at h1
    have hconc := hslc.concaveOn_rpow_inv hd hdeg hf0
    let u : I → ℝ := fun _ ↦ 1; let v : I → ℝ := w - u
    let ψ : ℝ → ℝ := fun t ↦ (eval (u + t • v) f) ^ ((d : ℝ)⁻¹)
    have hline_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        u + t • v ∈ Set.pi Set.univ (fun _ : I ↦ Set.Ioi (0 : ℝ)) := fun t ht i _ ↦ by
      rw [show (u + t • v) i = (1 - t) * 1 + t * w i by
        simp only [u, v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring, Set.mem_Ioi]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) zero_le_one)
          (mul_pos ht_pos (hw i))
    have hψ_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) ψ :=
      ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ by
        have hcomb : u + (a • s + b • t) • v = a • (u + s • v) + b • (u + t • v) := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
        simpa only [ψ, hcomb] using hconc.2 (hline_pos s hs) (hline_pos t ht) ha hb hab⟩
    have hψ_deriv : HasDerivAt ψ ((d : ℝ)⁻¹ * eval u (MvPolynomial.dirDeriv v f)) 0 := by
      have hbase := hasDerivAt_eval_line f u v 0; simp only [zero_smul, add_zero] at hbase
      have hu1 : eval (u + (0 : ℝ) • v) f = 1 := by simp [u, h1]
      convert hbase.rpow_const (p := (d : ℝ)⁻¹) (Or.inl (by rw [hu1]; exact one_ne_zero)) using 1
      rw [hu1, Real.one_rpow, mul_one, mul_comm]
    have hslope := hψ_conc.slope_le_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hψ_deriv
    have hψ1 : ψ 1 = (eval w f) ^ ((d : ℝ)⁻¹) := by
      dsimp only [ψ]; rw [show u + (1 : ℝ) • v = w by ext i; simp [v]]
    rw [slope_def_field, sub_zero, div_one, hψ1, show ψ 0 = 1 by simp [ψ, u, h1]] at hslope
    have heuler : ∑ i : I, eval u (MvPolynomial.pderiv i f) = (d : ℝ) := by
      simpa [dirDeriv_apply, smul_eq_C_mul, u, h1] using eval_dirDeriv_self_eq hdeg u
    have hdir_v : eval u (MvPolynomial.dirDeriv v f) =
        (∑ i : I, eval u (MvPolynomial.pderiv i f) * w i) - (d : ℝ) := by
      rw [dirDeriv_apply, map_sum, ← heuler, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [v, u, Pi.sub_apply, smul_eq_C_mul, map_mul, eval_C]; ring
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hroot_le : (eval w f) ^ ((d : ℝ)⁻¹) ≤
        (d : ℝ)⁻¹ * ∑ i : I, eval u (MvPolynomial.pderiv i f) * w i := by
      rw [hdir_v, mul_sub, inv_mul_cancel₀ hd_pos.ne'] at hslope; linarith
    have hw_pos := eval_pos_of_ne_zero hslc.coeff_nonneg hf0 hw
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hw_pos.le _) hroot_le d
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le, inv_mul_cancel₀ hd_pos.ne',
      Real.rpow_one] at hpow
  let wfun : ℝ → (I → ℝ) := fun ε i ↦ z i + ε
  have hcontL : Continuous fun ε : ℝ ↦ eval (wfun ε) f :=
    (continuous_eval_mvPolynomial f).comp (continuous_pi fun _ ↦ continuous_const.add continuous_id)
  have hcontR : Continuous fun ε : ℝ ↦
      ((d : ℝ)⁻¹ * ∑ i : I, eval (fun _ ↦ (1 : ℝ)) (MvPolynomial.pderiv i f) * (wfun ε i)) ^ d :=
    (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul (continuous_const.add continuous_id))).pow d
  have hlim := le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (hcontL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      hpos_case (wfun ε) fun i ↦ add_pos_of_nonneg_of_pos (hz i) hε)
  simpa [wfun] using hlim

/-- Positive witness for `MvPolynomial.IsStronglyLogConcave` on `Fin 2`. -/
theorem exists_nontrivial_isStronglyLogConcave :
    ∃ f : MvPolynomial (Fin 2) ℝ, Nontrivial (Fin 2) ∧ f.IsStronglyLogConcave :=
  ⟨X 0 * X 1, inferInstance, (isLorentzian_X_mul_X_finTwo (K := ℝ)).isStronglyLogConcave⟩

/-- Negative witness for `MvPolynomial.IsStronglyLogConcave` on `Fin 2`. -/
theorem exists_nontrivial_not_isStronglyLogConcave :
    ∃ f : MvPolynomial (Fin 2) ℝ, Nontrivial (Fin 2) ∧ ¬ f.IsStronglyLogConcave := by
  refine ⟨X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2, inferInstance, fun hslc ↦ ?_⟩
  have h0 := isHomogeneous_X ℝ (0 : Fin 2); have h1 := isHomogeneous_X ℝ (1 : Fin 2)
  exact not_isLorentzian_completeHomog_finTwo (K := ℝ)
    (hslc.isLorentzian (((h0.pow 2).add (h0.mul h1)).add (h1.pow 2)))

end RootConcavityAndMomentBound
end MvPolynomial
