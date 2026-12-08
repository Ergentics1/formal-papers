/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import PaperLib.NumericalAnalysis.Quadrature.SplineQuasiInterp.Helpers

/-!
# Local Lagrange Window Helpers for Spline Quasi-Interpolation

Internal supporting definitions and lemmas for local `(p + 1)`-node Lagrange windows on `[0, 1]`
used by `PaperLib.NumericalAnalysis.Quadrature.SplineQuasiInterp`:
* `localWinNodes`, `injective_localWinNodes`, `localWinPoly`;
* global and interior reflection invariance (`localWinPoly_rev_comp`, `localWinPoly_reflect_comp`);
* degree-`p` polynomial reproduction (`sum_localWinPoly_smul_eq_poly`);
* uniform mesh-independent de Boor--Fix dual bound (`abs_deBoorFixDual_localWinPoly_le`).
-/

@[expose] public section

open Polynomial

namespace Quadrature.SplineQuasiInterpHelpers

/-- Uniform `(p + 1)`-node local Lagrange window starting at index `s` on `[0, 1]`. -/
noncomputable def localWinNodes (n s p : ℕ) : Fin (p + 1) → ℝ :=
  fun j ↦ ((s + j.val : ℕ) : ℝ) / (n : ℝ)

/-- Injectivity of `localWinNodes n s p` whenever `1 ≤ n`. -/
lemma injective_localWinNodes {n : ℕ} (hn : 1 ≤ n) (s p : ℕ) :
    Function.Injective (localWinNodes n s p) := fun j₁ j₂ h ↦ by
  have heq := (div_left_inj₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)).mp h
  have hnat : s + j₁.val = s + j₂.val := Nat.cast_injective heq
  exact Fin.ext (by omega)

/-- The `r`-th Lagrange basis polynomial on the `(p + 1)`-node window starting at `s`
(zero outside `[s, s + p]`). -/
noncomputable def localWinPoly (n p s : ℕ) (r : Fin (n + 1)) : ℝ[X] :=
  if hsr : s ≤ r.val ∧ r.val ≤ s + p then
    Lagrange.basis Finset.univ (localWinNodes n s p) ⟨r.val - s, by omega⟩
  else 0

/-- Global reversal identity for `localWinPoly` under `X ↦ 1 - X`. -/
lemma localWinPoly_rev_comp {n p s : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n) (hs : s ≤ n - p)
    (r : Fin (n + 1)) :
    (localWinPoly n p ((n - p) - s) (Fin.rev r)).comp (1 - X) = localWinPoly n p s r := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_le : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
  unfold localWinPoly
  by_cases hsr : s ≤ r.val ∧ r.val ≤ s + p
  · have hsr' : (n - p) - s ≤ (Fin.rev r).val ∧ (Fin.rev r).val ≤ (n - p) - s + p := by
      rw [Fin.val_rev]; omega
    simp only [hsr, hsr', and_self, ↓reduceDIte]
    let j₀ : Fin (p + 1) := ⟨r.val - s, by omega⟩
    let j₁ : Fin (p + 1) := ⟨(Fin.rev r).val - ((n - p) - s), by omega⟩
    have hj : j₁ = Fin.rev j₀ := by ext; simp [j₀, j₁, Fin.val_rev]; omega
    change (Lagrange.basis Finset.univ (localWinNodes n ((n - p) - s) p) j₁).comp (1 - X) =
      Lagrange.basis Finset.univ (localWinNodes n s p) j₀
    let Q := (Lagrange.basis Finset.univ (localWinNodes n ((n - p) - s) p) j₁).comp (1 - X)
    have hQ_deg : Q.natDegree ≤ p := by
      have hb_deg :
          (Lagrange.basis Finset.univ (localWinNodes n ((n - p) - s) p) j₁).natDegree ≤ p := by
        rw [Polynomial.natDegree_le_iff_degree_le,
          Lagrange.degree_basis (injective_localWinNodes hn ((n - p) - s) p).injOn
            (Finset.mem_univ j₁)]
        simp
      have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      exact natDegree_comp_le.trans ((Nat.mul_le_mul hb_deg h1X).trans (by omega))
    refine Polynomial.funext fun t ↦ ?_
    change Q.eval t = _
    rw [← Lagrange.nodalReconstruct_eval_poly (injective_localWinNodes hn s p) hQ_deg t,
      Lagrange.nodalReconstruct_apply]
    have heval : ∀ k : Fin (p + 1), Q.eval (localWinNodes n s p k) = if k = j₀ then 1 else 0 := by
      intro k
      have hk_le : k.val ≤ p := Nat.lt_succ_iff.mp k.isLt
      have hnode : 1 - localWinNodes n s p k = localWinNodes n ((n - p) - s) p (Fin.rev k) := by
        have hrev : (Fin.rev k).val = p - k.val := by rw [Fin.val_rev]; omega
        dsimp only [localWinNodes]
        rw [hrev, show n - p - s + (p - k.val) = n - (s + k.val) by omega,
          Nat.cast_sub (show s + k.val ≤ n by omega)]
        field_simp [hne]
      simp only [Q, eval_comp, eval_sub, eval_one, eval_X, hnode, hj]
      split_ifs with hkj
      · subst hkj
        exact Lagrange.eval_basis_self (injective_localWinNodes hn ((n - p) - s) p).injOn
          (Finset.mem_univ _)
      · exact Lagrange.eval_basis_of_ne (Fin.rev_injective.ne (Ne.symm hkj)) (Finset.mem_univ _)
    simp [heval]
  · have hsr' : ¬ ((n - p) - s ≤ (Fin.rev r).val ∧ (Fin.rev r).val ≤ (n - p) - s + p) := by
      rw [Fin.val_rev]; omega
    rw [dite_eq_right_of_eq_false (eq_false hsr'), dite_eq_right_of_eq_false (eq_false hsr),
      zero_comp]

/-- Local reflection identity for `localWinPoly` about `(2e + 1) / (2n)`. -/
lemma localWinPoly_reflect_comp {n p s s' e : ℕ} (hn : 1 ≤ n)
    (hss : s' + s + p = 2 * e + 1) {r r' : Fin (n + 1)} (hrr : r.val + r'.val = 2 * e + 1) :
    (localWinPoly n p s' r').comp (C (((2 * e + 1 : ℕ) : ℝ) / (n : ℝ)) - X) =
      localWinPoly n p s r := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℝ := ((2 * e + 1 : ℕ) : ℝ) / (n : ℝ)
  unfold localWinPoly
  by_cases hsr : s ≤ r.val ∧ r.val ≤ s + p
  · have hsr' : s' ≤ r'.val ∧ r'.val ≤ s' + p := by omega
    simp only [hsr, hsr', and_self, ↓reduceDIte]
    let j₀ : Fin (p + 1) := ⟨r.val - s, by omega⟩
    let j₁ : Fin (p + 1) := ⟨r'.val - s', by omega⟩
    have hj : j₁ = Fin.rev j₀ := by ext; simp [j₀, j₁, Fin.val_rev]; omega
    let Q := (Lagrange.basis Finset.univ (localWinNodes n s' p) j₁).comp (C c - X)
    have hQ_deg : Q.natDegree ≤ p := by
      have hb_deg : (Lagrange.basis Finset.univ (localWinNodes n s' p) j₁).natDegree ≤ p := by
        rw [Polynomial.natDegree_le_iff_degree_le,
          Lagrange.degree_basis (injective_localWinNodes hn s' p).injOn (Finset.mem_univ j₁)]
        simp
      have hcX : (C c - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      exact natDegree_comp_le.trans ((Nat.mul_le_mul hb_deg hcX).trans (by omega))
    refine Polynomial.funext fun t ↦ ?_
    change Q.eval t = _
    rw [← Lagrange.nodalReconstruct_eval_poly (injective_localWinNodes hn s p) hQ_deg t,
      Lagrange.nodalReconstruct_apply]
    have heval : ∀ k : Fin (p + 1), Q.eval (localWinNodes n s p k) = if k = j₀ then 1 else 0 := by
      intro k
      have hk_le : k.val ≤ p := Nat.lt_succ_iff.mp k.isLt
      have hnode : c - localWinNodes n s p k = localWinNodes n s' p (Fin.rev k) := by
        have hrev : (Fin.rev k).val = p - k.val := by rw [Fin.val_rev]; omega
        dsimp only [c, localWinNodes]
        have hnat : s' + (p - k.val) + (s + k.val) = 2 * e + 1 := by omega
        have hcast : ((s' + (p - k.val) : ℕ) : ℝ) + ((s + k.val : ℕ) : ℝ) =
            ((2 * e + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [hrev]; field_simp [hne]; linarith
      simp only [Q, eval_comp, eval_sub, eval_C, eval_X, hnode, hj]
      split_ifs with hkj
      · subst hkj
        exact Lagrange.eval_basis_self (injective_localWinNodes hn s' p).injOn (Finset.mem_univ _)
      · exact Lagrange.eval_basis_of_ne (Fin.rev_injective.ne (Ne.symm hkj)) (Finset.mem_univ _)
    simp [heval]; rfl
  · have hsr' : ¬ (s' ≤ r'.val ∧ r'.val ≤ s' + p) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hsr'), dite_eq_right_of_eq_false (eq_false hsr),
      zero_comp]

/-- Local window Lagrange polynomials reproduce every polynomial of degree `≤ p`. -/
lemma sum_localWinPoly_smul_eq_poly {n p s : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    (hs : s ≤ n - p) {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    ∑ r : Fin (n + 1), P.eval ((r.val : ℝ) / (n : ℝ)) • localWinPoly n p s r = P := by
  let emb : Fin (p + 1) ↪ Fin (n + 1) :=
    ⟨fun j ↦ ⟨s + j.val, by omega⟩, fun j₁ j₂ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  refine Polynomial.funext fun t ↦ ?_
  rw [eval_finsetSum, ← Lagrange.nodalReconstruct_eval_poly (injective_localWinNodes hn s p) hP t,
    Lagrange.nodalReconstruct_apply]
  simp_rw [eval_smul, smul_eq_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt := j.isLt
    have hval : (emb j).val = s + j.val := rfl
    have hbp : ((emb j).val : ℝ) / (n : ℝ) = localWinNodes n s p j := by
      simp [hval, localWinNodes]
    have hsr : s ≤ (emb j).val ∧ (emb j).val ≤ s + p := by rw [hval]; omega
    have hpoly : localWinPoly n p s (emb j) =
        Lagrange.basis Finset.univ (localWinNodes n s p) j := by
      simp only [localWinPoly, hsr, and_self, ↓reduceDIte]
      congr 1; ext; dsimp; rw [hval]; omega
    rw [hbp, hpoly, mul_comm]
  · intro r _ hr
    have hnot : ¬ (s ≤ r.val ∧ r.val ≤ s + p) := fun hsr ↦
      hr (Finset.mem_map.mpr ⟨⟨r.val - s, by omega⟩, Finset.mem_univ _,
        Fin.ext (by change s + (r.val - s) = r.val; omega)⟩)
    simp [localWinPoly, hnot]

/-- Uniform mesh-independent entry bound `|λ_m(localWinPoly n p s r)| ≤ (3p + 2)^p` whenever
the support midpoint lies within `p + 1` grid steps of `s`. -/
lemma abs_deBoorFixDual_localWinPoly_le {n p s : ℕ} (hn : 1 ≤ n)
    {k : ℕ → ℝ} (hk : ∀ idx, k idx = ((min n (idx - p) : ℕ) : ℝ) / (n : ℝ))
    (m : Fin (n + p)) (r : Fin (n + 1))
    (hdist : |(((min n (m.val - p) : ℕ) : ℝ) + ((min n (m.val + 1) : ℕ) : ℝ)) / 2 - (s : ℝ)| ≤
      ((p + 1 : ℕ) : ℝ)) :
    |BSpline.deBoorFixDual k p m.val ((k m.val + k (m.val + p + 1)) / 2)
        (localWinPoly n p s r)| ≤ ((3 * p + 2 : ℕ) : ℝ) ^ p := by
  by_cases hsr : s ≤ r.val ∧ r.val ≤ s + p
  · have hneR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinv_ne : (1 / (n : ℝ)) ≠ 0 := div_ne_zero one_ne_zero hneR
    let κ : ℕ → ℝ := fun idx ↦ ((min n (idx - p) : ℕ) : ℝ)
    let ubar : ℝ := (κ m.val + κ (m.val + p + 1)) / 2
    let j : Fin (p + 1) := ⟨r.val - s, by omega⟩
    have hk_eq : k = fun idx ↦ (s : ℝ) / (n : ℝ) + (1 / (n : ℝ)) * (κ idx - s) := by
      ext idx
      simp only [hk, κ]
      field_simp [hneR]; ring
    have hτ_eq : (k m.val + k (m.val + p + 1)) / 2 =
        (s : ℝ) / (n : ℝ) + (1 / (n : ℝ)) * (ubar - s) := by
      rw [hk_eq]; dsimp only [ubar]; ring
    have hcomp : (localWinPoly n p s r).comp (C ((s : ℝ) / (n : ℝ)) + C (1 / (n : ℝ)) * X) =
        Lagrange.basis Finset.univ (fun i : Fin (p + 1) ↦ (i.val : ℝ)) j := by
      refine Polynomial.funext fun t ↦ ?_
      simp only [localWinPoly, hsr, and_self, ↓reduceDIte, eval_comp, eval_add, eval_mul, eval_C,
        eval_X]
      have hnodes : localWinNodes n s p =
          fun i : Fin (p + 1) ↦ (s : ℝ) / (n : ℝ) + (1 / (n : ℝ)) * (i.val : ℝ) := by
        ext i; simp only [localWinNodes, Nat.cast_add]; field_simp [hneR]
      rw [hnodes]
      exact Lagrange.eval_basis_affine hinv_ne j t
    rw [hτ_eq, hk_eq, deBoorFixDual_affine _ p m.val hinv_ne, hcomp, BSpline.deBoorFixDual_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hm_bound : ∀ q ∈ Finset.Icc 1 p,
        |(κ (m.val + q) - (s : ℝ)) + (-1 : ℝ) * (ubar - (s : ℝ))| ≤ ((p + 1 : ℕ) : ℝ) := by
      intro q hq
      rw [Finset.mem_Icc] at hq
      have hle1 : κ m.val ≤ κ (m.val + q) := by
        dsimp only [κ]; exact_mod_cast min_le_min_left n (by omega : m.val - p ≤ m.val + q - p)
      have hle2 : κ (m.val + q) ≤ κ (m.val + p + 1) := by
        dsimp only [κ]
        exact_mod_cast min_le_min_left n (by omega : m.val + q - p ≤ m.val + p + 1 - p)
      have hdiff : κ (m.val + p + 1) - κ m.val ≤ ((p + 1 : ℕ) : ℝ) := by
        dsimp only [κ]
        have hnat : min n (m.val + p + 1 - p) ≤ min n (m.val - p) + (p + 1) := by omega
        have hcast : ((min n (m.val + p + 1 - p) : ℕ) : ℝ) ≤
            ((min n (m.val - p) : ℕ) : ℝ) + ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      rw [show (κ (m.val + q) - (s : ℝ)) + (-1 : ℝ) * (ubar - (s : ℝ)) = κ (m.val + q) - ubar by
        ring, abs_le]
      dsimp only [ubar]
      constructor <;> linarith
    have hv_bound : ∀ i : Fin (p + 1),
        |(ubar - (s : ℝ)) - (i.val : ℝ)| ≤ ((2 * p + 1 : ℕ) : ℝ) := by
      intro i
      have hi_le : (i.val : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      have hdist' : |ubar - (s : ℝ)| ≤ ((p + 1 : ℕ) : ℝ) := by
        simpa only [ubar, κ, show m.val + p + 1 - p = m.val + 1 by omega] using hdist
      calc |(ubar - (s : ℝ)) - (i.val : ℝ)|
          ≤ |ubar - (s : ℝ)| + |(i.val : ℝ)| := abs_sub _ _
        _ ≤ ((p + 1 : ℕ) : ℝ) + (p : ℝ) := by rw [Nat.abs_cast]; linarith
        _ = ((2 * p + 1 : ℕ) : ℝ) := by push_cast; ring
    have hsum_le :
        ∑ ν ∈ Finset.range (p + 1),
          |(-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ) *
            (derivative^[p - ν] (BSpline.marsdenPoly (fun idx ↦ κ idx - s) p m.val)).eval
              (ubar - s) *
            (derivative^[ν]
              (Lagrange.basis Finset.univ (fun i : Fin (p + 1) ↦ (i.val : ℝ)) j)).eval
              (ubar - s)| ≤
        ∑ ν ∈ Finset.range (p + 1),
          (p.choose ν : ℝ) * ((p + 1 : ℕ) : ℝ) ^ ν * ((2 * p + 1 : ℕ) : ℝ) ^ (p - ν) := by
      refine Finset.sum_le_sum fun ν hν ↦ ?_
      have hν_le : ν ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
      have hpsi_le :
          |(derivative^[p - ν] (BSpline.marsdenPoly (fun idx ↦ κ idx - s) p m.val)).eval
              (ubar - s)| ≤
            (p.descFactorial (p - ν) : ℝ) * ((p + 1 : ℕ) : ℝ) ^ ν := by
        have hmars : BSpline.marsdenPoly (fun idx ↦ κ idx - s) p m.val =
            ∏ q ∈ Finset.Icc 1 p, (C (κ (m.val + q) - (s : ℝ)) + C (-1 : ℝ) * X) := by
          rw [BSpline.marsdenPoly_def]
          refine Finset.prod_congr rfl fun _ _ ↦ by simp [sub_eq_add_neg]
        rw [hmars]
        have h := abs_eval_iterate_derivative_prod_linear_le (Finset.Icc 1 p)
          (fun q ↦ κ (m.val + q) - (s : ℝ)) (ε := -1) (M := ((p + 1 : ℕ) : ℝ)) (x := ubar - s)
          (by norm_num) (Nat.cast_nonneg _) hm_bound (p - ν)
          (by rw [Nat.card_Icc]; omega)
        simpa only [Nat.card_Icc, show p + 1 - 1 = p by omega, Nat.sub_sub_self hν_le] using h
      have hlag_le := abs_eval_iterate_derivative_stdLagrangeBasis_le p j (Nat.cast_nonneg _)
        hv_bound hν_le
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos p))]
      have hfac1 : (ν.factorial : ℝ) * (p.descFactorial (p - ν) : ℝ) = (p.factorial : ℝ) := by
        have h := Nat.factorial_mul_descFactorial (show p - ν ≤ p by omega)
        rw [Nat.sub_sub_self hν_le] at h; exact_mod_cast h
      have hfac2 : (p.choose ν : ℝ) * (ν.factorial : ℝ) = (p.descFactorial ν : ℝ) := by
        have h := (Nat.descFactorial_eq_factorial_mul_choose p ν).symm
        rw [mul_comm] at h; exact_mod_cast h
      have hpfac_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hνfac_ne : (ν.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)
      calc 1 / (p.factorial : ℝ) *
            |(derivative^[p - ν] (BSpline.marsdenPoly (fun idx ↦ κ idx - s) p m.val)).eval
              (ubar - s)| *
            |(derivative^[ν]
              (Lagrange.basis Finset.univ (fun i : Fin (p + 1) ↦ (i.val : ℝ)) j)).eval
              (ubar - s)|
          ≤ 1 / (p.factorial : ℝ) *
            ((p.descFactorial (p - ν) : ℝ) * ((p + 1 : ℕ) : ℝ) ^ ν) *
            ((p.descFactorial ν : ℝ) * ((2 * p + 1 : ℕ) : ℝ) ^ (p - ν)) := by
              gcongr
        _ = (p.choose ν : ℝ) * ((p + 1 : ℕ) : ℝ) ^ ν * ((2 * p + 1 : ℕ) : ℝ) ^ (p - ν) := by
              rw [← hfac1, ← hfac2]
              field_simp [hpfac_ne, hνfac_ne]
    refine hsum_le.trans_eq ?_
    have hbinom := add_pow ((p + 1 : ℕ) : ℝ) ((2 * p + 1 : ℕ) : ℝ) p
    rw [show ((p + 1 : ℕ) : ℝ) + ((2 * p + 1 : ℕ) : ℝ) = ((3 * p + 2 : ℕ) : ℝ) by
      push_cast; ring] at hbinom
    rw [hbinom]
    refine Finset.sum_congr rfl fun ν _ ↦ by ring
  · simp only [localWinPoly, hsr, ↓reduceDIte, BSpline.deBoorFixDual_def, iterate_derivative_zero,
      eval_zero, mul_zero, Finset.sum_const_zero, abs_zero]
    positivity

end Quadrature.SplineQuasiInterpHelpers
