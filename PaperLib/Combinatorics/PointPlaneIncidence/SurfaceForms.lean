/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PointPlaneIncidence.LineSurface
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Fundamental Forms and Minors on Surfaces in `ℙ³`

This module provides algebraic hypersurface and surface differential-form machinery used for
irreducible surfaces `V(g) ⊂ ℙ³(K)` of degree `e ≥ 3`:
1. `vanishes_on_zeroSet_imp_dvd`, `exists_zero_and_ne_zero`: Nullstellensatz for an irreducible
   homogeneous hypersurface in `ℙ³` over an algebraically closed field, together with Euler's
   identity (`sum_X_mul_pderiv_eq`) and nonvanishing partial derivatives (`exists_pderiv_ne_zero`).
2. `quadDisc`, `minor0`–`minor3`: explicit polynomial formulas for the discriminant of a
   binary quadratic form and the four `3 × 3` Sylvester-type minors characterizing when a
   binary cubic form is divisible by a binary quadratic form.
3. `lineTaylor`, `taylorMap`, `surfA`–`surfD3`, `surfDisc`, `surfMinor0`–`surfMinor3`: the
   tangent-space second and third fundamental forms of `V(g)`, their homogeneity degrees, and
   vanishing results at intersections of pairs of lines on `V(g)`.
-/

open scoped Finset

namespace Projectivization

/-! ### 1. Nullstellensatz for an irreducible homogeneous hypersurface -/

section HypersurfaceNullstellensatz

private lemma exists_eval_ne_zero_of_ne_zero {n : ℕ} {K : Type*} [Field K] [Infinite K]
    {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    ∃ a : Fin n → K, MvPolynomial.eval a f ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  rw [MvPolynomial.funext_iff]
  intro x
  rw [map_zero]
  exact h x

private lemma isHomogeneous_pderiv {n d : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) (i : Fin n) :
    (MvPolynomial.pderiv i f).IsHomogeneous (d - 1) := by
  classical
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [MvPolynomial.pderiv_monomial]
  by_cases hsi : s i = 0
  · simp [hsi, MvPolynomial.isHomogeneous_zero]
  · refine MvPolynomial.isHomogeneous_monomial _ ?_
    have hsum : ∑ j : Fin n, s j = d := by
      by_contra hne
      exact MvPolynomial.mem_support_iff.mp hs (hf.coeff_eq_zero (by
        change s.sum (fun _ k ↦ k) ≠ d
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]))
    change (s - Finsupp.single i 1).sum (fun _ k ↦ k) = d - 1
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    let s' : Fin n →₀ ℕ := s - Finsupp.single i 1
    have hsub : ∑ j : Fin n, s' j = (∑ j : Fin n, s j) - 1 := by
      have hsplit : ∀ j : Fin n, s' j + (if i = j then 1 else 0) = s j := fun j ↦ by
        simp only [s', Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hij
        · subst hij; omega
        · omega
      have htot := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ hsplit j)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq] at htot
      simp only [Finset.mem_univ, ↓reduceIte] at htot
      exact Nat.eq_sub_of_add_eq htot
    exact hsub.trans (by rw [hsum])

/-- Euler's homogeneous function identity `∑ i, X_i * ∂_i f = d • f`. -/
public lemma sum_X_mul_pderiv_eq {n d : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i f =
      (d : MvPolynomial (Fin n) K) * f := by
  classical
  rw [f.as_sum, Finset.mul_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : ∑ i : Fin n, s i = d := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hs (hf.coeff_eq_zero (by
      change s.sum (fun _ k ↦ k) ≠ d
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]))
  have hterm : ∀ i : Fin n,
      MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial s (f.coeff s)) =
        MvPolynomial.monomial s (f.coeff s * (s i : K)) := fun i ↦ by
    rw [MvPolynomial.pderiv_monomial]
    by_cases hsi : s i = 0
    · simp [hsi]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun m ↦ MvPolynomial.monomial m (f.coeff s * (s i : K))) ?_
      ext j
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · omega
  simp_rw [hterm, ← map_sum, ← Finset.mul_sum, ← Nat.cast_sum, hdeg]
  rw [show (d : MvPolynomial (Fin n) K) = MvPolynomial.C (d : K) by simp,
    MvPolynomial.C_mul_monomial, mul_comm]

/-- A nonzero homogeneous polynomial of degree `e` (`1 ≤ e`, `p = 0 ∨ e < p`) has at least one
nonzero partial derivative. -/
public lemma exists_pderiv_ne_zero {n e : ℕ} {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (he : 1 ≤ e) (hchar : p = 0 ∨ e < p) {f : MvPolynomial (Fin n) K}
    (hf_hom : f.IsHomogeneous e) (hf0 : f ≠ 0) :
    ∃ i : Fin n, MvPolynomial.pderiv i f ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsum := sum_X_mul_pderiv_eq hf_hom
  simp only [hall, mul_zero, Finset.sum_const_zero] at hsum
  have heK : (e : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ e := (CharP.cast_eq_zero_iff K p e).mp h0
    rcases hchar with rfl | hlt
    · rw [zero_dvd_iff] at hdvd; omega
    · exact Nat.not_le_of_gt hlt (Nat.le_of_dvd (by omega) hdvd)
  have hC : (e : MvPolynomial (Fin n) K) = MvPolynomial.C (e : K) := by simp
  rw [hC] at hsum
  have h0 : MvPolynomial.C (e : K) = 0 ∨ f = 0 := mul_eq_zero.mp hsum.symm
  rcases h0 with hC0 | hf'
  · exact heK (MvPolynomial.C_eq_zero.mp hC0)
  · exact hf0 hf'

private lemma exists_mat_col0_eq {K : Type*} [Field K] {a : Fin 4 → K} (ha : a ≠ 0) :
    ∃ M : Matrix (Fin 4) (Fin 4) K, IsUnit M.det ∧ M.mulVec ![1, 0, 0, 0] = a := by
  have hi : ∃ i : Fin 4, a i ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  obtain ⟨i₀, hi₀⟩ := hi
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i₀
  let P : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  let a' : Fin 4 → K := fun i ↦ a (σ i)
  have ha'0 : a' 0 ≠ 0 := by simpa [a', σ] using hi₀
  let L : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
    if j = 0 then a' i else if i = j then 1 else 0
  have hP_det : P.det ≠ 0 := by
    have hP2 : P * P = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · have hsi : σ (σ i) = i := by simp [σ]
        by_cases hij : i = j
        · subst hij; simp [P, hsi]
        · have hne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
          simp [P, hsi, hij, hne]
      · intro k _ hk
        have hne : i ≠ σ k := fun h ↦ hk (by rw [h]; simp [σ])
        simp [P, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    intro h0
    have h1 := congrArg Matrix.det hP2
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hL_det : L.det ≠ 0 := by
    have htri : L.IsLowerTriangular := by
      intro i j hij
      have hj0 : j ≠ 0 := fun h ↦ by subst h; exact Nat.not_lt_zero _ hij
      have hij' : i ≠ j := ne_of_lt hij
      simp [L, hj0, hij']
    rw [Matrix.det_of_isLowerTriangular L htri]
    simp [L, ha'0]
  refine ⟨P * L, isUnit_iff_ne_zero.mpr (by rw [Matrix.det_mul]; exact mul_ne_zero hP_det hL_det),
    ?_⟩
  ext i
  rw [← Matrix.mulVec_mulVec]
  have hLvec : L.mulVec ![1, 0, 0, 0] = a' := by
    ext j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp [L]
  rw [hLvec, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (σ i)]
  · simp [P, a', σ]
  · intro k _ hk
    have hne : i ≠ σ k := fun h ↦ hk (by rw [h]; simp [σ])
    simp [P, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma finSuccEquiv_hom_top {e : ℕ} {K : Type*} [Field K]
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (MvPolynomial.finSuccEquiv K 3 g).natDegree ≤ e ∧
      (MvPolynomial.finSuccEquiv K 3 g).coeff e =
        MvPolynomial.C (MvPolynomial.eval ![1, 0, 0, 0] g) := by
  classical
  let φ := MvPolynomial.finSuccEquiv K 3
  have hdeg : ∀ k > e, (φ g).coeff k = 0 := by
    intro k hk
    ext t
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.finSuccEquiv_coeff_coeff]
    apply hg.coeff_eq_zero
    change (Finsupp.cons k t).sum (fun _ n ↦ n) ≠ e
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ]
    omega
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hdeg, ?_⟩
  ext t
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_C]
  by_cases ht : t = 0
  · subst ht
    simp only [↓reduceIte]
    have hsingle : Finsupp.cons e (0 : Fin 3 →₀ ℕ) = Finsupp.single (0 : Fin 4) e := by
      ext i; refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp [Fin.succ_ne_zero]
    rw [hsingle, hg.coeff_single_eq_eval (0 : Fin 4)]
    have hvec : (Pi.single (0 : Fin 4) (1 : K)) = ![1, 0, 0, 0] := by
      ext i; fin_cases i <;> simp
    rw [hvec]
  · simp only [Ne.symm ht, ↓reduceIte]
    apply hg.coeff_eq_zero
    have hpos : 0 < ∑ i : Fin 3, t i := by
      have hex : ∃ j : Fin 3, t j ≠ 0 := by
        by_contra hall; push Not at hall; exact ht (Finsupp.ext hall)
      obtain ⟨j, hj⟩ := hex
      have hle : t j ≤ ∑ i : Fin 3, t i :=
        Finset.single_le_sum (f := fun i : Fin 3 ↦ t i) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
      omega
    change (Finsupp.cons e t).sum (fun _ n ↦ n) ≠ e
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ]
    omega

/-- **Hypersurface Nullstellensatz**: if `g ∈ K[X₀, X₁, X₂, X₃]` is irreducible and
homogeneous of degree `e ≥ 1` over an algebraically closed field `K`, and `F` vanishes at
every zero of `g`, then `g ∣ F`. -/
public theorem vanishes_on_zeroSet_imp_dvd {K : Type*} [Field K] [IsAlgClosed K]
    {e : ℕ} (he : 1 ≤ e) {g F : MvPolynomial (Fin 4) K}
    (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (hvan : ∀ v : Fin 4 → K, MvPolynomial.eval v g = 0 → MvPolynomial.eval v F = 0) :
    g ∣ F := by
  classical
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hg_irr.ne_zero
  have ha_ne : a ≠ 0 := by
    intro h0
    have hzero : MvPolynomial.eval (0 : Fin 4 → K) g = 0 := by
      have hs := hg_hom.eval_smul (0 : K) (![1, 0, 0, 0] : Fin 4 → K)
      simpa [zero_pow (show e ≠ 0 by omega)] using hs
    exact ha (by rw [h0, hzero])
  obtain ⟨M, hM, hM0⟩ := exists_mat_col0_eq ha_ne
  let g' := MvPolynomial.linearSubst M g
  let F' := MvPolynomial.linearSubst M F
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hMinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  have hg'_hom : g'.IsHomogeneous e := hg_hom.linearSubst M
  have hg'_irr : Irreducible g' := by
    let eqv : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K :=
      AlgEquiv.ofAlgHom (MvPolynomial.linearSubst M) (MvPolynomial.linearSubst M⁻¹)
        (by rw [← MvPolynomial.linearSubst_mul, hMinv_mul, MvPolynomial.linearSubst_one])
        (by rw [← MvPolynomial.linearSubst_mul, hM_mul, MvPolynomial.linearSubst_one])
    exact (MulEquiv.irreducible_iff eqv.toMulEquiv).mpr hg_irr
  have hvan' : ∀ v : Fin 4 → K, MvPolynomial.eval v g' = 0 → MvPolynomial.eval v F' = 0 := by
    intro v hv
    rw [MvPolynomial.eval_linearSubst] at hv ⊢
    exact hvan (M.mulVec v) hv
  suffices hdvd' : g' ∣ F' by
    obtain ⟨q, hq⟩ := hdvd'
    refine ⟨MvPolynomial.linearSubst M⁻¹ q, ?_⟩
    have h1 := congrArg (MvPolynomial.linearSubst M⁻¹) hq
    simp only [map_mul, F', g', ← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul, hM_mul,
      MvPolynomial.linearSubst_one, AlgHom.id_apply] at h1
    exact h1
  let φ := MvPolynomial.finSuccEquiv K 3
  let p := φ g'
  let q := φ F'
  have hc_ne : MvPolynomial.eval ![1, 0, 0, 0] g' ≠ 0 := by
    rw [MvPolynomial.eval_linearSubst, hM0]; exact ha
  let c : K := MvPolynomial.eval ![1, 0, 0, 0] g'
  obtain ⟨hp_le, hp_top⟩ := finSuccEquiv_hom_top hg'_hom
  have hp_deg : p.natDegree = e := by
    refine le_antisymm hp_le (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hp_top]
    exact fun h ↦ hc_ne (MvPolynomial.C_eq_zero.mp h)
  let p₀ : Polynomial (MvPolynomial (Fin 3) K) := Polynomial.C (MvPolynomial.C c⁻¹) * p
  have hp₀_deg : p₀.natDegree = e := by
    have hne0 : (MvPolynomial.C c⁻¹ : MvPolynomial (Fin 3) K) ≠ 0 :=
      fun h ↦ inv_ne_zero hc_ne (MvPolynomial.C_eq_zero.mp h)
    rw [Polynomial.natDegree_C_mul hne0, hp_deg]
  have hp₀_monic : p₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hp₀_deg, Polynomial.coeff_C_mul, hp_top,
      ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
  have hp₀_irr : Irreducible p₀ := by
    have hp_irr : Irreducible p := (MulEquiv.irreducible_iff φ.toMulEquiv).mpr hg'_irr
    have hu : IsUnit (Polynomial.C (MvPolynomial.C c⁻¹) : Polynomial (MvPolynomial (Fin 3) K)) :=
      isUnit_iff_exists_inv.mpr ⟨Polynomial.C (MvPolynomial.C c), by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, map_one]⟩
    exact (irreducible_isUnit_mul hu).mpr hp_irr
  by_contra hndvd
  have hndvd_p₀ : ¬ p₀ ∣ q := by
    rintro ⟨r, hr⟩
    apply hndvd
    refine ⟨φ.symm (Polynomial.C (MvPolynomial.C c⁻¹) * r), ?_⟩
    apply φ.injective
    rw [map_mul, φ.apply_symm_apply]
    change q = p * (Polynomial.C (MvPolynomial.C c⁻¹) * r)
    rw [hr]
    dsimp only [p₀]
    ring
  let R := MvPolynomial (Fin 3) K
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  have hp₀_L_irr : Irreducible (p₀.map ι) :=
    (hp₀_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := L)).mp hp₀_irr
  have hndvd_L : ¬ p₀.map ι ∣ q.map ι := by
    intro hdvd_L
    have hdiv := Polynomial.modByMonic_add_div q p₀
    have hrem_dvd : p₀.map ι ∣ (q %ₘ p₀).map ι := by
      have hmap := congrArg (Polynomial.map ι) hdiv
      rw [Polynomial.map_add, Polynomial.map_mul] at hmap
      have h1 : (q %ₘ p₀).map ι = q.map ι - p₀.map ι * (q /ₘ p₀).map ι :=
        eq_sub_of_add_eq hmap
      rw [h1]
      exact dvd_sub hdvd_L (dvd_mul_right _ _)
    have hrem0 : (q %ₘ p₀).map ι = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hrem_dvd hne
      have hp₀_ne1 : p₀ ≠ 1 := fun h1 ↦ by
        have := congrArg Polynomial.natDegree h1
        rw [hp₀_deg, Polynomial.natDegree_one] at this
        omega
      have hlt : (q %ₘ p₀).natDegree < p₀.natDegree :=
        Polynomial.natDegree_modByMonic_lt q hp₀_monic hp₀_ne1
      have hinj : Function.Injective ι := IsFractionRing.injective R L
      rw [Polynomial.natDegree_map_eq_of_injective hinj,
        Polynomial.natDegree_map_eq_of_injective hinj] at hle
      omega
    have hrem0_R : q %ₘ p₀ = 0 := by
      apply Polynomial.map_injective ι (IsFractionRing.injective R L)
      rw [hrem0, Polynomial.map_zero]
    rw [hrem0_R, zero_add] at hdiv
    exact hndvd_p₀ ⟨q /ₘ p₀, hdiv.symm⟩
  have hcop : IsCoprime (p₀.map ι) (q.map ι) :=
    hp₀_L_irr.coprime_iff_not_dvd.mpr hndvd_L
  obtain ⟨U, V, hUV⟩ := hcop
  let coeffs : Finset L := U.support.image U.coeff ∪ V.support.image V.coeff
  obtain ⟨⟨r, hr_mem⟩, hr_int⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) coeffs
  have hr_ne : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr_mem
  have hlift : ∀ W : Polynomial L,
      (∀ n ∈ W.support, W.coeff n ∈ coeffs) →
      ∃ W₀ : Polynomial R, W₀.map ι = Polynomial.C (ι r) * W := by
    intro W hW
    have hcoeff : ∀ n : ℕ, ∃ a : R, ι a = ι r * W.coeff n := fun n ↦ by
      by_cases hn : n ∈ W.support
      · obtain ⟨a, ha⟩ := hr_int (W.coeff n) (hW n hn)
        exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
      · refine ⟨0, ?_⟩
        rw [Polynomial.notMem_support_iff.mp hn, mul_zero, map_zero]
    choose w hw using hcoeff
    refine ⟨∑ n ∈ W.support, Polynomial.monomial n (w n), ?_⟩
    rw [Polynomial.map_sum]
    ext k
    rw [Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.map_monomial, Polynomial.coeff_monomial]
    by_cases hk : k ∈ W.support
    · rw [Finset.sum_eq_single k]
      · simp [hw k]
      · intro b _ hbk; simp [hbk]
      · intro h; exact (h hk).elim
    · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
      exact Finset.sum_eq_zero fun b hb ↦ by
        simp [show b ≠ k from fun h ↦ hk (h ▸ hb)]
  obtain ⟨U₀, hU₀⟩ := hlift U fun n hn ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)
  obtain ⟨V₀, hV₀⟩ := hlift V fun n hn ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)
  have hbez : U₀ * p₀ + V₀ * q = Polynomial.C r := by
    apply Polynomial.map_injective ι (IsFractionRing.injective R L)
    rw [Polynomial.map_add, Polynomial.map_mul (p := U₀), Polynomial.map_mul (p := V₀),
      Polynomial.map_C, hU₀, hV₀]
    calc Polynomial.C (ι r) * U * p₀.map ι + Polynomial.C (ι r) * V * q.map ι
        = Polynomial.C (ι r) * (U * p₀.map ι + V * q.map ι) := by ring
      _ = Polynomial.C (ι r) * 1 := by rw [hUV]
      _ = Polynomial.C (ι r) := mul_one _
  obtain ⟨b, hb⟩ := exists_eval_ne_zero_of_ne_zero hr_ne
  let ev : R →+* K := MvPolynomial.eval b
  have hp₀_b_monic : (p₀.map ev).Monic := hp₀_monic.map ev
  have hp₀_b_deg : (p₀.map ev).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hp₀_b_monic.ne_zero, hp₀_monic.natDegree_map, hp₀_deg]
    exact_mod_cast (show e ≠ 0 by omega)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p₀.map ev) hp₀_b_deg
  have hg'_z : MvPolynomial.eval (Fin.cons z b) g' = 0 := by
    have h1 : Polynomial.eval z (p.map ev) = MvPolynomial.eval (Fin.cons z b) g' :=
      (MvPolynomial.eval_eq_eval_mv_eval' b z g').symm
    have h3 : Polynomial.eval z (p₀.map ev) = c⁻¹ * Polynomial.eval z (p.map ev) := by
      dsimp only [p₀, ev]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        MvPolynomial.eval_C]
    rw [Polynomial.IsRoot.def, h3] at hz
    rw [← h1]
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hc_ne)
  have hF'_z : MvPolynomial.eval (Fin.cons z b) F' = 0 := hvan' (Fin.cons z b) hg'_z
  have hq_z : Polynomial.eval z (q.map ev) = 0 := by
    rw [← MvPolynomial.eval_eq_eval_mv_eval' b z F']
    exact hF'_z
  have hbez_z := congrArg (fun P ↦ Polynomial.eval z (P.map ev)) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.IsRoot.def.mp hz, hq_z, mul_zero,
    add_zero] at hbez_z
  exact hb hbez_z.symm

/-- Contrapositive of `vanishes_on_zeroSet_imp_dvd`: if an irreducible homogeneous polynomial `g`
does not divide `H`, there exists a zero of `g` where `H` does not vanish. -/
public theorem exists_zero_and_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    {e : ℕ} (he : 1 ≤ e) {g H : MvPolynomial (Fin 4) K}
    (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g) (hndvd : ¬ g ∣ H) :
    ∃ v : Fin 4 → K, MvPolynomial.eval v g = 0 ∧ MvPolynomial.eval v H ≠ 0 := by
  by_contra h
  push Not at h
  exact hndvd (vanishes_on_zeroSet_imp_dvd he hg_hom hg_irr h)

end HypersurfaceNullstellensatz

/-! ### 2. Binary quadratic and cubic algebra (discriminant and `3 × 3` minors) -/

section BinaryForms

/-- Discriminant `b² - 4 a c` of a binary quadratic form `a s² + b s t + c t²`. -/
@[expose] public def quadDisc {R : Type*} [CommRing R] (a b c : R) : R :=
  b ^ 2 - 4 * a * c

/-- Row-0 `3 × 3` minor of `[[a, 0, d₀], [b, a, d₁], [c, b, d₂], [0, c, d₃]]`. -/
@[expose] public def minor0 {R : Type*} [CommRing R] (a b c d₁ d₂ d₃ : R) : R :=
  (b ^ 2 - a * c) * d₃ - b * c * d₂ + c ^ 2 * d₁
/-- Row-1 `3 × 3` minor of `[[a, 0, d₀], [b, a, d₁], [c, b, d₂], [0, c, d₃]]`. -/
@[expose] public def minor1 {R : Type*} [CommRing R] (a b c d₀ d₂ d₃ : R) : R :=
  a * b * d₃ - a * c * d₂ + c ^ 2 * d₀
/-- Row-2 `3 × 3` minor of `[[a, 0, d₀], [b, a, d₁], [c, b, d₂], [0, c, d₃]]`. -/
@[expose] public def minor2 {R : Type*} [CommRing R] (a b c d₀ d₁ d₃ : R) : R :=
  a ^ 2 * d₃ - a * c * d₁ + b * c * d₀
/-- Row-3 `3 × 3` minor of `[[a, 0, d₀], [b, a, d₁], [c, b, d₂], [0, c, d₃]]`. -/
@[expose] public def minor3 {R : Type*} [CommRing R] (a b c d₀ d₁ d₂ : R) : R :=
  a ^ 2 * d₂ - a * b * d₁ + (b ^ 2 - a * c) * d₀

section BinaryFormDefs
variable {R : Type*} [CommRing R]
public lemma quadDisc_def (a b c : R) : quadDisc a b c = b ^ 2 - 4 * a * c := rfl
@[simp] public lemma quadDisc_zero : quadDisc (0 : R) 0 0 = 0 := by simp [quadDisc]
public lemma minor0_def (a b c d₁ d₂ d₃ : R) :
    minor0 a b c d₁ d₂ d₃ = (b ^ 2 - a * c) * d₃ - b * c * d₂ + c ^ 2 * d₁ := rfl
public lemma minor1_def (a b c d₀ d₂ d₃ : R) :
    minor1 a b c d₀ d₂ d₃ = a * b * d₃ - a * c * d₂ + c ^ 2 * d₀ := rfl
public lemma minor2_def (a b c d₀ d₁ d₃ : R) :
    minor2 a b c d₀ d₁ d₃ = a ^ 2 * d₃ - a * c * d₁ + b * c * d₀ := rfl
public lemma minor3_def (a b c d₀ d₁ d₂ : R) :
    minor3 a b c d₀ d₁ d₂ = a ^ 2 * d₂ - a * b * d₁ + (b ^ 2 - a * c) * d₀ := rfl
end BinaryFormDefs

public lemma minor0_add_lin {R : Type*} [CommRing R] (a b c d₁ d₂ d₃ α β : R) :
    minor0 a b c (d₁ + (α * b + β * a)) (d₂ + (α * c + β * b)) (d₃ + β * c) =
      minor0 a b c d₁ d₂ d₃ := by simp only [minor0]; ring
public lemma minor1_add_lin {R : Type*} [CommRing R] (a b c d₀ d₂ d₃ α β : R) :
    minor1 a b c (d₀ + α * a) (d₂ + (α * c + β * b)) (d₃ + β * c) =
      minor1 a b c d₀ d₂ d₃ := by simp only [minor1]; ring
public lemma minor2_add_lin {R : Type*} [CommRing R] (a b c d₀ d₁ d₃ α β : R) :
    minor2 a b c (d₀ + α * a) (d₁ + (α * b + β * a)) (d₃ + β * c) =
      minor2 a b c d₀ d₁ d₃ := by simp only [minor2]; ring
public lemma minor3_add_lin {R : Type*} [CommRing R] (a b c d₀ d₁ d₂ α β : R) :
    minor3 a b c (d₀ + α * a) (d₁ + (α * b + β * a)) (d₂ + (α * c + β * b)) =
      minor3 a b c d₀ d₁ d₂ := by simp only [minor3]; ring
public lemma minor0_smul {R : Type*} [CommRing R] (μ ν a b c d₁ d₂ d₃ : R) :
    minor0 (μ * a) (μ * b) (μ * c) (ν * d₁) (ν * d₂) (ν * d₃) =
      μ ^ 2 * ν * minor0 a b c d₁ d₂ d₃ := by simp only [minor0]; ring
public lemma minor1_smul {R : Type*} [CommRing R] (μ ν a b c d₀ d₂ d₃ : R) :
    minor1 (μ * a) (μ * b) (μ * c) (ν * d₀) (ν * d₂) (ν * d₃) =
      μ ^ 2 * ν * minor1 a b c d₀ d₂ d₃ := by simp only [minor1]; ring
public lemma minor2_smul {R : Type*} [CommRing R] (μ ν a b c d₀ d₁ d₃ : R) :
    minor2 (μ * a) (μ * b) (μ * c) (ν * d₀) (ν * d₁) (ν * d₃) =
      μ ^ 2 * ν * minor2 a b c d₀ d₁ d₃ := by simp only [minor2]; ring
public lemma minor3_smul {R : Type*} [CommRing R] (μ ν a b c d₀ d₁ d₂ : R) :
    minor3 (μ * a) (μ * b) (μ * c) (ν * d₀) (ν * d₁) (ν * d₂) =
      μ ^ 2 * ν * minor3 a b c d₀ d₁ d₂ := by simp only [minor3]; ring

/-- Over a field, all four `3 × 3` minors vanish iff either `P₂ = 0` or
`P₃ = (α s + β t) * P₂`. -/
public lemma minors_eq_zero_iff_div {K : Type*} [Field K] (a b c d₀ d₁ d₂ d₃ : K) :
    (minor0 a b c d₁ d₂ d₃ = 0 ∧ minor1 a b c d₀ d₂ d₃ = 0 ∧
      minor2 a b c d₀ d₁ d₃ = 0 ∧ minor3 a b c d₀ d₁ d₂ = 0) ↔
    ((a = 0 ∧ b = 0 ∧ c = 0) ∨
      ∃ α β : K, d₀ = α * a ∧ d₁ = α * b + β * a ∧
        d₂ = α * c + β * b ∧ d₃ = β * c) := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    by_cases ha : a ≠ 0
    · right
      refine ⟨d₀ / a, (d₁ - (d₀ / a) * b) / a, ?_, ?_, ?_, ?_⟩
      · field_simp [ha]
      · field_simp [ha]; ring
      · have hm3 : a ^ 2 * d₂ - a * b * d₁ + (b ^ 2 - a * c) * d₀ = 0 := h3
        field_simp [ha]
        linear_combination hm3
      · have hm2 : a ^ 2 * d₃ - a * c * d₁ + b * c * d₀ = 0 := h2
        field_simp [ha]
        linear_combination hm2
    · push Not at ha
      subst ha
      by_cases hc : c ≠ 0
      · right
        refine ⟨(d₂ - (d₃ / c) * b) / c, d₃ / c, ?_, ?_, ?_, ?_⟩
        · have hm1 : c ^ 2 * d₀ = 0 := by simpa [minor1] using h1
          have hd0 : d₀ = 0 := (mul_eq_zero.mp hm1).resolve_left (pow_ne_zero 2 hc)
          simp [hd0]
        · have hm0 : b ^ 2 * d₃ - b * c * d₂ + c ^ 2 * d₁ = 0 := by simpa [minor0] using h0
          field_simp [hc]
          linear_combination hm0
        · field_simp [hc]; ring
        · field_simp [hc]
      · push Not at hc
        subst hc
        by_cases hb : b = 0
        · exact Or.inl ⟨rfl, hb, rfl⟩
        · right
          have hd0 : d₀ = 0 :=
            (mul_eq_zero.mp (by simpa [minor3] using h3)).resolve_left (pow_ne_zero 2 hb)
          have hd3 : d₃ = 0 :=
            (mul_eq_zero.mp (by simpa [minor0] using h0)).resolve_left (pow_ne_zero 2 hb)
          refine ⟨d₁ / b, d₂ / b, ?_, ?_, ?_, ?_⟩
          · simp [hd0]
          · field_simp [hb]; ring
          · field_simp [hb]; ring
          · simp [hd3]
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨α, β, rfl, rfl, rfl, rfl⟩)
    · simp [minor0, minor1, minor2, minor3]
    · exact ⟨by simp only [minor0]; ring, by simp only [minor1]; ring,
        by simp only [minor2]; ring, by simp only [minor3]; ring⟩

/-- A binary quadratic form over a field having two linearly independent roots and zero
discriminant is identically zero. -/
public lemma quad_eq_zero_of_two_roots_and_disc_zero {K : Type*} [Field K]
    {a b c s₁ t₁ s₂ t₂ : K}
    (h1 : a * s₁ ^ 2 + b * s₁ * t₁ + c * t₁ ^ 2 = 0)
    (h2 : a * s₂ ^ 2 + b * s₂ * t₂ + c * t₂ ^ 2 = 0)
    (hdet : s₁ * t₂ - s₂ * t₁ ≠ 0) (hdisc : quadDisc a b c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let B' := 2 * a * s₁ * s₂ + b * (s₁ * t₂ + s₂ * t₁) + 2 * c * t₁ * t₂
  have hB'2 : B' ^ 2 = (s₁ * t₂ - s₂ * t₁) ^ 2 * quadDisc a b c +
      4 * (a * s₁ ^ 2 + b * s₁ * t₁ + c * t₁ ^ 2) *
        (a * s₂ ^ 2 + b * s₂ * t₂ + c * t₂ ^ 2) := by
    simp only [B', quadDisc]; ring
  rw [hdisc, h1, h2] at hB'2
  have hB'0 : B' = 0 := by simpa using hB'2
  have hdet2 : (s₁ * t₂ - s₂ * t₁) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  have ha : (s₁ * t₂ - s₂ * t₁) ^ 2 * a = 0 := by
    linear_combination t₂ ^ 2 * h1 - t₁ * t₂ * hB'0 + t₁ ^ 2 * h2
  have hb : (s₁ * t₂ - s₂ * t₁) ^ 2 * b = 0 := by
    linear_combination
      -2 * s₂ * t₂ * h1 + (s₁ * t₂ + s₂ * t₁) * hB'0 - 2 * s₁ * t₁ * h2
  have hc : (s₁ * t₂ - s₂ * t₁) ^ 2 * c = 0 := by
    linear_combination s₂ ^ 2 * h1 - s₁ * s₂ * hB'0 + s₁ ^ 2 * h2
  exact ⟨(mul_eq_zero.mp ha).resolve_left hdet2,
    (mul_eq_zero.mp hb).resolve_left hdet2,
    (mul_eq_zero.mp hc).resolve_left hdet2⟩

/-- If a binary quadratic form and a binary cubic form share two linearly independent roots, then
all four `3 × 3` minors vanish. -/
public lemma minors_eq_zero_of_two_common_roots {K : Type*} [Field K]
    {a b c d₀ d₁ d₂ d₃ s₁ t₁ s₂ t₂ : K}
    (hq1 : a * s₁ ^ 2 + b * s₁ * t₁ + c * t₁ ^ 2 = 0)
    (hq2 : a * s₂ ^ 2 + b * s₂ * t₂ + c * t₂ ^ 2 = 0)
    (hc1 : d₀ * s₁ ^ 3 + d₁ * s₁ ^ 2 * t₁ + d₂ * s₁ * t₁ ^ 2 + d₃ * t₁ ^ 3 = 0)
    (hc2 : d₀ * s₂ ^ 3 + d₁ * s₂ ^ 2 * t₂ + d₂ * s₂ * t₂ ^ 2 + d₃ * t₂ ^ 3 = 0)
    (hdet : s₁ * t₂ - s₂ * t₁ ≠ 0) :
    minor0 a b c d₁ d₂ d₃ = 0 ∧ minor1 a b c d₀ d₂ d₃ = 0 ∧
      minor2 a b c d₀ d₁ d₃ = 0 ∧ minor3 a b c d₀ d₁ d₂ = 0 := by
  rw [minors_eq_zero_iff_div]
  let δ := s₁ * t₂ - s₂ * t₁
  let B' := 2 * a * s₁ * s₂ + b * (s₁ * t₂ + s₂ * t₁) + 2 * c * t₁ * t₂
  by_cases hB' : B' = 0
  · left
    have hdet2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hdet
    have ha : δ ^ 2 * a = 0 := by
      linear_combination t₂ ^ 2 * hq1 - t₁ * t₂ * hB' + t₁ ^ 2 * hq2
    have hb : δ ^ 2 * b = 0 := by
      linear_combination
        -2 * s₂ * t₂ * hq1 + (s₁ * t₂ + s₂ * t₁) * hB' - 2 * s₁ * t₁ * hq2
    have hc : δ ^ 2 * c = 0 := by
      linear_combination s₂ ^ 2 * hq1 - s₁ * s₂ * hB' + s₁ ^ 2 * hq2
    exact ⟨(mul_eq_zero.mp ha).resolve_left hdet2,
      (mul_eq_zero.mp hb).resolve_left hdet2,
      (mul_eq_zero.mp hc).resolve_left hdet2⟩
  · right
    let D₁' := 3 * d₀ * s₁ ^ 2 * s₂ + d₁ * (2 * s₁ * s₂ * t₁ + s₁ ^ 2 * t₂) +
        d₂ * (2 * s₁ * t₁ * t₂ + s₂ * t₁ ^ 2) + 3 * d₃ * t₁ ^ 2 * t₂
    let D₂' := 3 * d₀ * s₁ * s₂ ^ 2 + d₁ * (2 * s₁ * s₂ * t₂ + s₂ ^ 2 * t₁) +
        d₂ * (2 * s₂ * t₁ * t₂ + s₁ * t₂ ^ 2) + 3 * d₃ * t₁ * t₂ ^ 2
    let A' := D₁' * t₂ - D₂' * t₁
    let B'' := -D₁' * s₂ + D₂' * s₁
    have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hdet
    have hBδ : B' * δ ≠ 0 := mul_ne_zero hB' hdet
    have hd0 : δ ^ 2 * (B' * δ * d₀ - A' * a) = 0 := by
      linear_combination B' * t₂ ^ 3 * hc1 - B' * t₁ ^ 3 * hc2 -
        A' * t₂ ^ 2 * hq1 - A' * t₁ ^ 2 * hq2
    have hd1 : δ ^ 2 * (B' * δ * d₁ - (A' * b + B'' * a)) = 0 := by
      linear_combination -3 * B' * s₂ * t₂ ^ 2 * hc1 + 3 * B' * s₁ * t₁ ^ 2 * hc2 +
        (2 * A' * s₂ * t₂ - B'' * t₂ ^ 2) * hq1 +
        (2 * A' * s₁ * t₁ - B'' * t₁ ^ 2) * hq2
    have hd2 : δ ^ 2 * (B' * δ * d₂ - (A' * c + B'' * b)) = 0 := by
      linear_combination 3 * B' * s₂ ^ 2 * t₂ * hc1 - 3 * B' * s₁ ^ 2 * t₁ * hc2 +
        (-A' * s₂ ^ 2 + 2 * B'' * s₂ * t₂) * hq1 +
        (-A' * s₁ ^ 2 + 2 * B'' * s₁ * t₁) * hq2
    have hd3 : δ ^ 2 * (B' * δ * d₃ - B'' * c) = 0 := by
      linear_combination -B' * s₂ ^ 3 * hc1 + B' * s₁ ^ 3 * hc2 -
        B'' * s₂ ^ 2 * hq1 - B'' * s₁ ^ 2 * hq2
    have h0' : B' * δ * d₀ = A' * a :=
      sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left hδ2)
    have h1' : B' * δ * d₁ = A' * b + B'' * a :=
      sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hδ2)
    have h2' : B' * δ * d₂ = A' * c + B'' * b :=
      sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_left hδ2)
    have h3' : B' * δ * d₃ = B'' * c :=
      sub_eq_zero.mp ((mul_eq_zero.mp hd3).resolve_left hδ2)
    refine ⟨A' / (B' * δ), B'' / (B' * δ), ?_, ?_, ?_, ?_⟩
    · calc d₀ = (B' * δ * d₀) / (B' * δ) := (mul_div_cancel_left₀ d₀ hBδ).symm
        _ = (A' * a) / (B' * δ) := by rw [h0']
        _ = A' / (B' * δ) * a := by ring
    · calc d₁ = (B' * δ * d₁) / (B' * δ) := (mul_div_cancel_left₀ d₁ hBδ).symm
        _ = (A' * b + B'' * a) / (B' * δ) := by rw [h1']
        _ = A' / (B' * δ) * b + B'' / (B' * δ) * a := by ring
    · calc d₂ = (B' * δ * d₂) / (B' * δ) := (mul_div_cancel_left₀ d₂ hBδ).symm
        _ = (A' * c + B'' * b) / (B' * δ) := by rw [h2']
        _ = A' / (B' * δ) * c + B'' / (B' * δ) * b := by ring
    · calc d₃ = (B' * δ * d₃) / (B' * δ) := (mul_div_cancel_left₀ d₃ hBδ).symm
        _ = (B'' * c) / (B' * δ) := by rw [h3']
        _ = B'' / (B' * δ) * c := by ring

end BinaryForms

/-! ### 3. Tangent-space fundamental forms on surfaces in `ℙ³` -/

section SurfaceTaylorForms

/-- Taylor expansion of `f ∈ K[X₀, X₁, X₂, X₃]` along `τ ↦ x + τ • w` with values in
`Polynomial B` for any commutative ring `B` equipped with `ι : K →+* B`. -/
@[expose] public noncomputable def lineTaylor {K B : Type*} [CommRing K] [CommRing B]
    (ι : K →+* B) (x w : Fin 4 → B) : MvPolynomial (Fin 4) K →+* Polynomial B :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp ι)
    (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (w i))

public lemma lineTaylor_C {K B : Type*} [CommRing K] [CommRing B]
    (ι : K →+* B) (x w : Fin 4 → B) (c : K) :
    lineTaylor ι x w (MvPolynomial.C c) = Polynomial.C (ι c) := by
  simp [lineTaylor]

public lemma lineTaylor_X {K B : Type*} [CommRing K] [CommRing B]
    (ι : K →+* B) (x w : Fin 4 → B) (i : Fin 4) :
    lineTaylor ι x w (MvPolynomial.X i) =
      Polynomial.C (x i) + Polynomial.X * Polynomial.C (w i) := by
  simp [lineTaylor]

public lemma lineTaylor_map {K B B' : Type*} [CommRing K] [CommRing B] [CommRing B']
    (ι : K →+* B) (φ : B →+* B') (x w : Fin 4 → B) (f : MvPolynomial (Fin 4) K) :
    (lineTaylor ι x w f).map φ = lineTaylor (φ.comp ι) (φ ∘ x) (φ ∘ w) f := by
  have h : (Polynomial.mapRingHom φ).comp (lineTaylor ι x w) =
      lineTaylor (φ.comp ι) (φ ∘ x) (φ ∘ w) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lineTaylor]
    · intro i; simp [lineTaylor]
  exact RingHom.congr_fun h f

public lemma lineTaylor_eval {K : Type*} [CommRing K]
    (x w : Fin 4 → K) (f : MvPolynomial (Fin 4) K) (τ : K) :
    Polynomial.eval τ (lineTaylor (RingHom.id K) x w f) =
      MvPolynomial.eval (fun i ↦ x i + τ * w i) f := by
  have h : (Polynomial.evalRingHom τ).comp (lineTaylor (RingHom.id K) x w) =
      (MvPolynomial.eval (fun i ↦ x i + τ * w i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lineTaylor]
    · intro i
      simp only [RingHom.comp_apply, lineTaylor_X, Polynomial.coe_evalRingHom,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        MvPolynomial.eval_X]
  exact RingHom.congr_fun h f

public lemma lineTaylor_linearSubst {K B : Type*} [CommRing K] [CommRing B]
    (M : Matrix (Fin 4) (Fin 4) K) (ι : K →+* B) (x w : Fin 4 → B)
    (f : MvPolynomial (Fin 4) K) :
    lineTaylor ι x w (MvPolynomial.linearSubst M f) =
      lineTaylor ι (fun i ↦ ∑ j, ι (M i j) * x j) (fun i ↦ ∑ j, ι (M i j) * w j) f := by
  have h : (lineTaylor ι x w).comp (MvPolynomial.linearSubst M).toRingHom =
      lineTaylor ι (fun i ↦ ∑ j, ι (M i j) * x j) (fun i ↦ ∑ j, ι (M i j) * w j) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lineTaylor]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.linearSubst_X, map_sum, map_mul, lineTaylor_C, lineTaylor_X]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  exact RingHom.congr_fun h f

public lemma eval₂_hom_smul {n e : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    (ι : K →+* R) {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous e)
    (p : R) (y : Fin n → R) :
    MvPolynomial.eval₂ ι (fun i ↦ p * y i) f = p ^ e * MvPolynomial.eval₂ ι y f := by
  classical
  rw [f.as_sum, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
  have hdeg : s.sum (fun _ k ↦ k) = e := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hs (hf.coeff_eq_zero hne)
  have hprod : (s.prod fun i k ↦ (p * y i) ^ k) =
      p ^ (s.sum fun _ k ↦ k) * s.prod (fun i k ↦ y i ^ k) := by
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [hprod, hdeg]
  ring

public lemma coeff_zero_lineTaylor {K B : Type*} [CommRing K] [CommRing B]
    (ι : K →+* B) (x w : Fin 4 → B) (f : MvPolynomial (Fin 4) K) :
    (lineTaylor ι x w f).coeff 0 = MvPolynomial.eval₂ ι x f := by
  have h : (Polynomial.evalRingHom (0 : B)).comp (lineTaylor ι x w) =
      MvPolynomial.eval₂Hom ι x := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lineTaylor]
    · intro i; simp [lineTaylor]
  have h0 := RingHom.congr_fun h f
  simpa [Polynomial.coeff_zero_eq_eval_zero] using h0

public lemma coeff_one_lineTaylor {K B : Type*} [CommRing K] [CommRing B]
    (ι : K →+* B) (x w : Fin 4 → B) (f : MvPolynomial (Fin 4) K) :
    (lineTaylor ι x w f).coeff 1 =
      ∑ i : Fin 4, MvPolynomial.eval₂ ι x (MvPolynomial.pderiv i f) * w i := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [lineTaylor]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, MvPolynomial.eval₂_add, add_mul]
  | mul_X p j hp =>
    rw [map_mul, lineTaylor_X, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_succ,
      Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul, add_zero, zero_add,
      coeff_zero_lineTaylor, hp]
    have hder : ∀ i : Fin 4,
        MvPolynomial.pderiv i (p * MvPolynomial.X j) =
          MvPolynomial.pderiv i p * MvPolynomial.X j + if i = j then p else 0 := fun i ↦ by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
        Pi.single_apply, mul_comm (MvPolynomial.X j)]
      by_cases hij : i = j
      · subst hij; simp [add_comm]
      · simp [hij, Ne.symm hij]
    simp_rw [hder, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_mul]
    have hite : (∑ i : Fin 4, MvPolynomial.eval₂ ι x (if i = j then p else 0) * w i) =
        MvPolynomial.eval₂ ι x p * w j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hite, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- First tangent-space basis vector `(∂₂ g, 0, -∂₀ g, 0)` on `V(g)`. -/
@[expose] public noncomputable def tanVec1 {K : Type*} [CommRing K]
    (g : MvPolynomial (Fin 4) K) : Fin 4 → MvPolynomial (Fin 4) K :=
  ![MvPolynomial.pderiv 2 g, 0, -MvPolynomial.pderiv 0 g, 0]

/-- Second tangent-space basis vector `(0, ∂₂ g, -∂₁ g, 0)` on `V(g)`. -/
@[expose] public noncomputable def tanVec2 {K : Type*} [CommRing K]
    (g : MvPolynomial (Fin 4) K) : Fin 4 → MvPolynomial (Fin 4) K :=
  ![0, MvPolynomial.pderiv 2 g, -MvPolynomial.pderiv 1 g, 0]

/-- Tangent-plane Taylor expansion homomorphism for a surface `V(g)` in `ℙ³`. -/
@[expose] public noncomputable def taylorMap {K : Type*} [CommRing K]
    (g : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K →+* Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K)) :=
  lineTaylor (MvPolynomial.C.comp MvPolynomial.C)
    (fun i ↦ MvPolynomial.C (MvPolynomial.X i))
    (fun i ↦ MvPolynomial.X 0 * MvPolynomial.C (tanVec1 g i) +
      MvPolynomial.X 1 * MvPolynomial.C (tanVec2 g i))

/-- Monomial exponent `(a, b)` in two variables `Fin 2 →₀ ℕ`. -/
@[expose] public noncomputable def m2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

/-- Second fundamental form `P₂(g) ∈ (K[X₀..X₃])[s, t]` of the surface `V(g)`. -/
@[expose] public noncomputable def surfP2 {K : Type*} [CommRing K]
    (g : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K) :=
  (taylorMap g g).coeff 2

/-- Third fundamental form `P₃(g) ∈ (K[X₀..X₃])[s, t]` of the surface `V(g)`. -/
@[expose] public noncomputable def surfP3 {K : Type*} [CommRing K]
    (g : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K) :=
  (taylorMap g g).coeff 3

section SurfaceFormDefs
variable {K : Type*} [CommRing K]
section
variable (g : MvPolynomial (Fin 4) K)
/-- Coefficient of `s²` in `surfP2 g`. -/
@[expose] public noncomputable def surfA : MvPolynomial (Fin 4) K := (surfP2 g).coeff (m2 2 0)
/-- Coefficient of `s t` in `surfP2 g`. -/
@[expose] public noncomputable def surfB : MvPolynomial (Fin 4) K := (surfP2 g).coeff (m2 1 1)
/-- Coefficient of `t²` in `surfP2 g`. -/
@[expose] public noncomputable def surfC : MvPolynomial (Fin 4) K := (surfP2 g).coeff (m2 0 2)
/-- Coefficient of `s³` in `surfP3 g`. -/
@[expose] public noncomputable def surfD0 : MvPolynomial (Fin 4) K := (surfP3 g).coeff (m2 3 0)
/-- Coefficient of `s² t` in `surfP3 g`. -/
@[expose] public noncomputable def surfD1 : MvPolynomial (Fin 4) K := (surfP3 g).coeff (m2 2 1)
/-- Coefficient of `s t²` in `surfP3 g`. -/
@[expose] public noncomputable def surfD2 : MvPolynomial (Fin 4) K := (surfP3 g).coeff (m2 1 2)
/-- Coefficient of `t³` in `surfP3 g`. -/
@[expose] public noncomputable def surfD3 : MvPolynomial (Fin 4) K := (surfP3 g).coeff (m2 0 3)
/-- Discriminant of the second fundamental form `surfP2 g`. -/
@[expose] public noncomputable def surfDisc : MvPolynomial (Fin 4) K :=
  quadDisc (surfA g) (surfB g) (surfC g)
/-- Row-0 `3 × 3` minor of `surfP2 g` and `surfP3 g`. -/
@[expose] public noncomputable def surfMinor0 : MvPolynomial (Fin 4) K :=
  minor0 (surfA g) (surfB g) (surfC g) (surfD1 g) (surfD2 g) (surfD3 g)
/-- Row-1 `3 × 3` minor of `surfP2 g` and `surfP3 g`. -/
@[expose] public noncomputable def surfMinor1 : MvPolynomial (Fin 4) K :=
  minor1 (surfA g) (surfB g) (surfC g) (surfD0 g) (surfD2 g) (surfD3 g)
/-- Row-2 `3 × 3` minor of `surfP2 g` and `surfP3 g`. -/
@[expose] public noncomputable def surfMinor2 : MvPolynomial (Fin 4) K :=
  minor2 (surfA g) (surfB g) (surfC g) (surfD0 g) (surfD1 g) (surfD3 g)
/-- Row-3 `3 × 3` minor of `surfP2 g` and `surfP3 g`. -/
@[expose] public noncomputable def surfMinor3 : MvPolynomial (Fin 4) K :=
  minor3 (surfA g) (surfB g) (surfC g) (surfD0 g) (surfD1 g) (surfD2 g)
public lemma surfP2_def : surfP2 g = (taylorMap g g).coeff 2 := rfl
public lemma surfP3_def : surfP3 g = (taylorMap g g).coeff 3 := rfl
public lemma surfA_def : surfA g = (surfP2 g).coeff (m2 2 0) := rfl
public lemma surfB_def : surfB g = (surfP2 g).coeff (m2 1 1) := rfl
public lemma surfC_def : surfC g = (surfP2 g).coeff (m2 0 2) := rfl
public lemma surfD0_def : surfD0 g = (surfP3 g).coeff (m2 3 0) := rfl
public lemma surfD1_def : surfD1 g = (surfP3 g).coeff (m2 2 1) := rfl
public lemma surfD2_def : surfD2 g = (surfP3 g).coeff (m2 1 2) := rfl
public lemma surfD3_def : surfD3 g = (surfP3 g).coeff (m2 0 3) := rfl
public lemma surfDisc_def : surfDisc g = quadDisc (surfA g) (surfB g) (surfC g) := rfl
public lemma surfMinor0_def :
    surfMinor0 g = minor0 (surfA g) (surfB g) (surfC g) (surfD1 g) (surfD2 g) (surfD3 g) := rfl
public lemma surfMinor1_def :
    surfMinor1 g = minor1 (surfA g) (surfB g) (surfC g) (surfD0 g) (surfD2 g) (surfD3 g) := rfl
public lemma surfMinor2_def :
    surfMinor2 g = minor2 (surfA g) (surfB g) (surfC g) (surfD0 g) (surfD1 g) (surfD3 g) := rfl
public lemma surfMinor3_def :
    surfMinor3 g = minor3 (surfA g) (surfB g) (surfC g) (surfD0 g) (surfD1 g) (surfD2 g) := rfl
end
public lemma lineTaylor_def {B : Type*} [CommRing B] (ι : K →+* B) (x w : Fin 4 → B) :
    lineTaylor ι x w = MvPolynomial.eval₂Hom (Polynomial.C.comp ι)
      (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (w i)) := rfl
public lemma tanVec1_def (g : MvPolynomial (Fin 4) K) :
    tanVec1 g = ![MvPolynomial.pderiv 2 g, 0, -MvPolynomial.pderiv 0 g, 0] := rfl
public lemma tanVec2_def (g : MvPolynomial (Fin 4) K) :
    tanVec2 g = ![0, MvPolynomial.pderiv 2 g, -MvPolynomial.pderiv 1 g, 0] := rfl
@[simp] public lemma tanVec1_three (g : MvPolynomial (Fin 4) K) : tanVec1 g 3 = 0 := rfl
@[simp] public lemma tanVec2_three (g : MvPolynomial (Fin 4) K) : tanVec2 g 3 = 0 := rfl
public lemma taylorMap_def (g : MvPolynomial (Fin 4) K) :
    taylorMap g = lineTaylor (MvPolynomial.C.comp MvPolynomial.C)
      (fun i ↦ MvPolynomial.C (MvPolynomial.X i))
      (fun i ↦ MvPolynomial.X 0 * MvPolynomial.C (tanVec1 g i) +
        MvPolynomial.X 1 * MvPolynomial.C (tanVec2 g i)) := rfl
public lemma m2_def (a b : ℕ) : m2 a b = Finsupp.single 0 a + Finsupp.single 1 b := rfl
end SurfaceFormDefs

private lemma coeff_mul_isHomogeneous {K : Type*} [Field K] {a b : ℕ}
    {p q : MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K)}
    (hp : ∀ u, (p.coeff u).IsHomogeneous a) (hq : ∀ u, (q.coeff u).IsHomogeneous b) :
    ∀ u, ((p * q).coeff u).IsHomogeneous (a + b) := by
  classical
  intro u
  rw [MvPolynomial.coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ ↦ (hp x.1).mul (hq x.2)

private def BiHom {K : Type*} [Field K] (r d : ℕ)
    (P : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K))) : Prop :=
  ∀ k, (d < k → P.coeff k = 0) ∧ (P.coeff k).IsHomogeneous k ∧
    ∀ u, ((P.coeff k).coeff u).IsHomogeneous ((d - k) + k * r)

private lemma biHom_zero {K : Type*} [Field K] (r d : ℕ) :
    BiHom (K := K) r d 0 := fun k ↦
  ⟨fun _ ↦ by simp, by simp [MvPolynomial.isHomogeneous_zero],
    fun _ ↦ by simp [MvPolynomial.isHomogeneous_zero]⟩

private lemma biHom_add {K : Type*} [Field K] {r d : ℕ}
    {P Q : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K))}
    (hP : BiHom r d P) (hQ : BiHom r d Q) : BiHom r d (P + Q) := fun k ↦
  ⟨fun hk ↦ by rw [Polynomial.coeff_add, (hP k).1 hk, (hQ k).1 hk, add_zero],
    by rw [Polynomial.coeff_add]; exact (hP k).2.1.add (hQ k).2.1,
    fun u ↦ by
      rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_add]
      exact (hP k).2.2 u |>.add ((hQ k).2.2 u)⟩

private lemma biHom_mul {K : Type*} [Field K] {r d₁ d₂ : ℕ}
    {P Q : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K))}
    (hP : BiHom r d₁ P) (hQ : BiHom r d₂ Q) : BiHom r (d₁ + d₂) (P * Q) := by
  classical
  intro k
  refine ⟨fun hk ↦ ?_, ?_, fun u ↦ ?_⟩
  · rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    by_cases h1 : d₁ < x.1
    · rw [(hP x.1).1 h1, zero_mul]
    · have h2 : d₂ < x.2 := by omega
      rw [(hQ x.2).1 h2, mul_zero]
  · rw [Polynomial.coeff_mul]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx ↦ ?_
    have hxsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    simpa [hxsum] using (hP x.1).2.1.mul (hQ x.2).2.1
  · rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx ↦ ?_
    have hxsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    by_cases h1 : d₁ < x.1
    · simp [(hP x.1).1 h1, MvPolynomial.isHomogeneous_zero]
    · by_cases h2 : d₂ < x.2
      · simp [(hQ x.2).1 h2, MvPolynomial.isHomogeneous_zero]
      · have hdeg : (d₁ - x.1) + x.1 * r + ((d₂ - x.2) + x.2 * r) =
            (d₁ + d₂ - k) + k * r := by
          have h1' : x.1 ≤ d₁ := Nat.le_of_not_lt h1
          have h2' : x.2 ≤ d₂ := Nat.le_of_not_lt h2
          calc (d₁ - x.1) + x.1 * r + ((d₂ - x.2) + x.2 * r)
              = (d₁ - x.1 + (d₂ - x.2)) + (x.1 + x.2) * r := by ring
            _ = (d₁ + d₂ - k) + k * r := by rw [hxsum]; omega
        simpa [hdeg] using coeff_mul_isHomogeneous (hP x.1).2.2 (hQ x.2).2.2 u

private lemma biHom_taylorMap {K : Type*} [Field K] {e d : ℕ}
    {g f : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) (hf : f.IsHomogeneous d) :
    BiHom (e - 1) d (taylorMap g f) := by
  classical
  have htan1 : ∀ i, (tanVec1 g i).IsHomogeneous (e - 1) := fun i ↦ by
    fin_cases i
    · exact isHomogeneous_pderiv hg 2
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    · exact (isHomogeneous_pderiv hg 0).neg
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  have htan2 : ∀ i, (tanVec2 g i).IsHomogeneous (e - 1) := fun i ↦ by
    fin_cases i
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    · exact isHomogeneous_pderiv hg 2
    · exact (isHomogeneous_pderiv hg 1).neg
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  have hX : ∀ i : Fin 4, BiHom (e - 1) 1 (taylorMap g (MvPolynomial.X i)) := fun i k ↦ by
    have hw_hom : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.C (tanVec1 g i) +
        MvPolynomial.X (1 : Fin 2) * MvPolynomial.C (tanVec2 g i)).IsHomogeneous 1 := by
      have h0 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.C (tanVec1 g i)).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_X _ (0 : Fin 2)).mul
          (MvPolynomial.isHomogeneous_C (Fin 2) (tanVec1 g i))
      have h1 : (MvPolynomial.X (1 : Fin 2) * MvPolynomial.C (tanVec2 g i)).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_X _ (1 : Fin 2)).mul
          (MvPolynomial.isHomogeneous_C (Fin 2) (tanVec2 g i))
      exact h0.add h1
    have hw_coeff : ∀ u : Fin 2 →₀ ℕ,
        ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.C (tanVec1 g i) +
          MvPolynomial.X (1 : Fin 2) * MvPolynomial.C (tanVec2 g i)).coeff u).IsHomogeneous
          (e - 1) := by
      intro u
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm (MvPolynomial.X (0 : Fin 2)),
        mul_comm (MvPolynomial.X (1 : Fin 2)), MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      refine MvPolynomial.IsHomogeneous.add ?_ ?_
      · split_ifs
        · simpa using htan1 i
        · simp [MvPolynomial.isHomogeneous_zero]
      · split_ifs
        · simpa using htan2 i
        · simp [MvPolynomial.isHomogeneous_zero]
    rcases k with _ | _ | k
    · refine ⟨by omega, ?_, fun u ↦ ?_⟩
      · simp [taylorMap, lineTaylor_X, MvPolynomial.isHomogeneous_C]
      · simp only [taylorMap, lineTaylor_X, Polynomial.coeff_add, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_mul_zero, add_zero, MvPolynomial.coeff_C]
        split_ifs
        · simpa using MvPolynomial.isHomogeneous_X K i
        · exact MvPolynomial.isHomogeneous_zero _ _ _
    · refine ⟨by omega, ?_, fun u ↦ ?_⟩
      · simpa [taylorMap, lineTaylor_X] using hw_hom
      · simpa [taylorMap, lineTaylor_X] using hw_coeff u
    · refine ⟨fun _ ↦ ?_, ?_, fun _ ↦ ?_⟩
      · simp [taylorMap, lineTaylor_X, Polynomial.coeff_X_mul]
      · simp [taylorMap, lineTaylor_X, Polynomial.coeff_X_mul, MvPolynomial.isHomogeneous_zero]
      · simp [taylorMap, lineTaylor_X, Polynomial.coeff_X_mul, MvPolynomial.isHomogeneous_zero]
  have hC : ∀ c : K, BiHom (e - 1) 0 (taylorMap g (MvPolynomial.C c)) := fun c k ↦ by
    rcases k with _ | k
    · refine ⟨by omega, ?_, fun u ↦ ?_⟩
      · simp [taylorMap, lineTaylor_C, MvPolynomial.isHomogeneous_C]
      · simp only [taylorMap, lineTaylor_C, RingHom.comp_apply, Polynomial.coeff_C_zero,
          MvPolynomial.coeff_C]
        split_ifs
        · simpa using MvPolynomial.isHomogeneous_C (Fin 4) c
        · exact MvPolynomial.isHomogeneous_zero _ _ _
    · refine ⟨fun _ ↦ by simp [taylorMap, lineTaylor_C], ?_, fun _ ↦ ?_⟩
      · simp [taylorMap, lineTaylor_C, MvPolynomial.isHomogeneous_zero]
      · simp [taylorMap, lineTaylor_C, MvPolynomial.isHomogeneous_zero]
  have hpow : ∀ (i : Fin 4) (n : ℕ), BiHom (e - 1) n (taylorMap g (MvPolynomial.X i ^ n)) := by
    intro i n
    induction n with
    | zero => simpa using hC 1
    | succ n ih =>
      rw [pow_succ, map_mul]
      exact biHom_mul ih (hX i)
  rw [f.as_sum, map_sum]
  refine Finset.sum_induction (p := BiHom (e - 1) d) _
    (fun _ _ ha hb ↦ biHom_add ha hb) (biHom_zero _ _) fun s hs ↦ ?_
  have hdeg : ∑ i : Fin 4, s i = d := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hs (hf.coeff_eq_zero (by
      change s.sum (fun _ k ↦ k) ≠ d
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]))
  have hmon : MvPolynomial.monomial s (f.coeff s) =
      MvPolynomial.C (f.coeff s) * ∏ i : Fin 4, MvPolynomial.X i ^ s i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hmon, map_mul, map_prod]
  have hprod : BiHom (e - 1) (∑ i : Fin 4, s i)
      (∏ i : Fin 4, taylorMap g (MvPolynomial.X i ^ s i)) := by
    rw [Fin.sum_univ_four, Fin.prod_univ_four]
    exact biHom_mul (biHom_mul (biHom_mul (hpow 0 (s 0)) (hpow 1 (s 1))) (hpow 2 (s 2)))
      (hpow 3 (s 3))
  rw [hdeg] at hprod
  simpa [zero_add] using biHom_mul (hC (f.coeff s)) hprod

public lemma isHomogeneous_surfP2 {K : Type*} [Field K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfP2 g).IsHomogeneous 2 :=
  (biHom_taylorMap hg hg 2).2.1

public lemma isHomogeneous_surfP3 {K : Type*} [Field K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfP3 g).IsHomogeneous 3 :=
  (biHom_taylorMap hg hg 3).2.1

private lemma isHomogeneous_surfP2_coeff {K : Type*} [Field K] {e : ℕ} (he : 2 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) (u : Fin 2 →₀ ℕ) :
    ((surfP2 g).coeff u).IsHomogeneous (3 * e - 4) := by
  have h := (biHom_taylorMap hg hg 2).2.2 u
  have hd : e - 2 + 2 * (e - 1) = 3 * e - 4 := by omega
  rwa [hd] at h

private lemma isHomogeneous_surfP3_coeff {K : Type*} [Field K] {e : ℕ} (he : 3 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) (u : Fin 2 →₀ ℕ) :
    ((surfP3 g).coeff u).IsHomogeneous (4 * e - 6) := by
  have h := (biHom_taylorMap hg hg 3).2.2 u
  have hd : e - 3 + 3 * (e - 1) = 4 * e - 6 := by omega
  rwa [hd] at h

public lemma isHomogeneous_surfA {K : Type*} [Field K] {e : ℕ} (he : 2 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfA g).IsHomogeneous (3 * e - 4) := isHomogeneous_surfP2_coeff he hg _

public lemma isHomogeneous_surfB {K : Type*} [Field K] {e : ℕ} (he : 2 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfB g).IsHomogeneous (3 * e - 4) := isHomogeneous_surfP2_coeff he hg _

public lemma isHomogeneous_surfC {K : Type*} [Field K] {e : ℕ} (he : 2 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfC g).IsHomogeneous (3 * e - 4) := isHomogeneous_surfP2_coeff he hg _

public lemma isHomogeneous_surfD0 {K : Type*} [Field K] {e : ℕ} (he : 3 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfD0 g).IsHomogeneous (4 * e - 6) := isHomogeneous_surfP3_coeff he hg _

public lemma isHomogeneous_surfD1 {K : Type*} [Field K] {e : ℕ} (he : 3 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfD1 g).IsHomogeneous (4 * e - 6) := isHomogeneous_surfP3_coeff he hg _

public lemma isHomogeneous_surfD2 {K : Type*} [Field K] {e : ℕ} (he : 3 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfD2 g).IsHomogeneous (4 * e - 6) := isHomogeneous_surfP3_coeff he hg _

public lemma isHomogeneous_surfD3 {K : Type*} [Field K] {e : ℕ} (he : 3 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfD3 g).IsHomogeneous (4 * e - 6) := isHomogeneous_surfP3_coeff he hg _

public lemma isHomogeneous_surfDisc {K : Type*} [Field K] {e : ℕ} (he : 2 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfDisc g).IsHomogeneous (6 * e - 8) := by
  have hd : 3 * e - 4 + (3 * e - 4) = 6 * e - 8 := by omega
  have h1 := ((isHomogeneous_surfB he hg).mul (isHomogeneous_surfB he hg))
  have h2 := ((MvPolynomial.isHomogeneous_C (Fin 4) (4 : K)).mul
    (isHomogeneous_surfA he hg)).mul (isHomogeneous_surfC he hg)
  rw [hd] at h1
  rw [zero_add, hd] at h2
  have h4 : (4 : MvPolynomial (Fin 4) K) = MvPolynomial.C (4 : K) := (map_ofNat _ 4).symm
  simpa [surfDisc, quadDisc, sq, h4] using h1.sub h2

private lemma isHomogeneous_minor_term {K : Type*} [Field K] {d₂ d₃ : ℕ}
    {x y z : MvPolynomial (Fin 4) K}
    (hx : x.IsHomogeneous d₂) (hy : y.IsHomogeneous d₂) (hz : z.IsHomogeneous d₃) :
    (x * y * z).IsHomogeneous (2 * d₂ + d₃) := by
  simpa [two_mul] using (hx.mul hy).mul hz

public lemma isHomogeneous_surfMinor0 {K : Type*} [Field K] {e : ℕ} (he : 3 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfMinor0 g).IsHomogeneous (10 * e - 14) := by
  have he2 : 2 ≤ e := by omega
  have hd : 2 * (3 * e - 4) + (4 * e - 6) = 10 * e - 14 := by omega
  have hA := isHomogeneous_surfA he2 hg; have hB := isHomogeneous_surfB he2 hg
  have hC := isHomogeneous_surfC he2 hg
  have hD1 := isHomogeneous_surfD1 he hg; have hD2 := isHomogeneous_surfD2 he hg
  have hD3 := isHomogeneous_surfD3 he hg
  have h1 : ((surfB g ^ 2 - surfA g * surfC g) * surfD3 g).IsHomogeneous (10 * e - 14) := by
    rw [sub_mul, sq, ← hd]
    exact (isHomogeneous_minor_term hB hB hD3).sub (isHomogeneous_minor_term hA hC hD3)
  have h2 : (surfB g * surfC g * surfD2 g).IsHomogeneous (10 * e - 14) :=
    hd ▸ isHomogeneous_minor_term hB hC hD2
  have h3 : (surfC g ^ 2 * surfD1 g).IsHomogeneous (10 * e - 14) := by
    rw [sq, ← hd]; exact isHomogeneous_minor_term hC hC hD1
  exact (h1.sub h2).add h3

public lemma isHomogeneous_surfMinor1 {K : Type*} [Field K] {e : ℕ} (he : 3 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfMinor1 g).IsHomogeneous (10 * e - 14) := by
  have he2 : 2 ≤ e := by omega
  have hd : 2 * (3 * e - 4) + (4 * e - 6) = 10 * e - 14 := by omega
  have hA := isHomogeneous_surfA he2 hg; have hB := isHomogeneous_surfB he2 hg
  have hC := isHomogeneous_surfC he2 hg
  have hD0 := isHomogeneous_surfD0 he hg; have hD2 := isHomogeneous_surfD2 he hg
  have hD3 := isHomogeneous_surfD3 he hg
  have h1 : (surfA g * surfB g * surfD3 g).IsHomogeneous (10 * e - 14) :=
    hd ▸ isHomogeneous_minor_term hA hB hD3
  have h2 : (surfA g * surfC g * surfD2 g).IsHomogeneous (10 * e - 14) :=
    hd ▸ isHomogeneous_minor_term hA hC hD2
  have h3 : (surfC g ^ 2 * surfD0 g).IsHomogeneous (10 * e - 14) := by
    rw [sq, ← hd]; exact isHomogeneous_minor_term hC hC hD0
  exact (h1.sub h2).add h3

public lemma isHomogeneous_surfMinor2 {K : Type*} [Field K] {e : ℕ} (he : 3 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfMinor2 g).IsHomogeneous (10 * e - 14) := by
  have he2 : 2 ≤ e := by omega
  have hd : 2 * (3 * e - 4) + (4 * e - 6) = 10 * e - 14 := by omega
  have hA := isHomogeneous_surfA he2 hg; have hB := isHomogeneous_surfB he2 hg
  have hC := isHomogeneous_surfC he2 hg
  have hD0 := isHomogeneous_surfD0 he hg; have hD1 := isHomogeneous_surfD1 he hg
  have hD3 := isHomogeneous_surfD3 he hg
  have h1 : (surfA g ^ 2 * surfD3 g).IsHomogeneous (10 * e - 14) := by
    rw [sq, ← hd]; exact isHomogeneous_minor_term hA hA hD3
  have h2 : (surfA g * surfC g * surfD1 g).IsHomogeneous (10 * e - 14) :=
    hd ▸ isHomogeneous_minor_term hA hC hD1
  have h3 : (surfB g * surfC g * surfD0 g).IsHomogeneous (10 * e - 14) :=
    hd ▸ isHomogeneous_minor_term hB hC hD0
  exact (h1.sub h2).add h3

public lemma isHomogeneous_surfMinor3 {K : Type*} [Field K] {e : ℕ} (he : 3 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e) :
    (surfMinor3 g).IsHomogeneous (10 * e - 14) := by
  have he2 : 2 ≤ e := by omega
  have hd : 2 * (3 * e - 4) + (4 * e - 6) = 10 * e - 14 := by omega
  have hA := isHomogeneous_surfA he2 hg; have hB := isHomogeneous_surfB he2 hg
  have hC := isHomogeneous_surfC he2 hg
  have hD0 := isHomogeneous_surfD0 he hg; have hD1 := isHomogeneous_surfD1 he hg
  have hD2 := isHomogeneous_surfD2 he hg
  have h1 : (surfA g ^ 2 * surfD2 g).IsHomogeneous (10 * e - 14) := by
    rw [sq, ← hd]; exact isHomogeneous_minor_term hA hA hD2
  have h2 : (surfA g * surfB g * surfD1 g).IsHomogeneous (10 * e - 14) :=
    hd ▸ isHomogeneous_minor_term hA hB hD1
  have h3 : ((surfB g ^ 2 - surfA g * surfC g) * surfD0 g).IsHomogeneous (10 * e - 14) := by
    rw [sub_mul, sq, ← hd]
    exact (isHomogeneous_minor_term hB hB hD0).sub (isHomogeneous_minor_term hA hC hD0)
  exact (h1.sub h2).add h3

private lemma coeff_C_mul_X_pow_two {R : Type*} [CommRing R] (c : R) (a b : ℕ)
    (u : Fin 2 →₀ ℕ) :
    (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a *
      MvPolynomial.X (1 : Fin 2) ^ b).coeff u =
      if u 0 = a ∧ u 1 = b then c else 0 := by
  have hm_eq : (m2 a b = u) ↔ (u 0 = a ∧ u 1 = b) := by
    constructor
    · intro h; subst h; simp [m2]
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [m2, h0, h1]
  have heq : MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a *
      MvPolynomial.X (1 : Fin 2) ^ b = MvPolynomial.monomial (m2 a b) c := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp [m2, mul_assoc]
  rw [heq, MvPolynomial.coeff_monomial]
  simp only [hm_eq]

public lemma eq_quad_of_isHomogeneous_two {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous 2) :
    p = MvPolynomial.C (p.coeff (m2 2 0)) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (p.coeff (m2 1 1)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (p.coeff (m2 0 2)) * MvPolynomial.X 1 ^ 2 := by
  ext u
  have hsum : u.sum (fun _ k ↦ k) = u 0 + u 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have h20 : (MvPolynomial.C (p.coeff (m2 2 0)) * MvPolynomial.X (0 : Fin 2) ^ 2).coeff u =
      if u 0 = 2 ∧ u 1 = 0 then p.coeff (m2 2 0) else 0 := by
    simpa using coeff_C_mul_X_pow_two (p.coeff (m2 2 0)) 2 0 u
  have h11 : (MvPolynomial.C (p.coeff (m2 1 1)) * MvPolynomial.X (0 : Fin 2) *
      MvPolynomial.X (1 : Fin 2)).coeff u =
      if u 0 = 1 ∧ u 1 = 1 then p.coeff (m2 1 1) else 0 := by
    simpa using coeff_C_mul_X_pow_two (p.coeff (m2 1 1)) 1 1 u
  have h02 : (MvPolynomial.C (p.coeff (m2 0 2)) * MvPolynomial.X (1 : Fin 2) ^ 2).coeff u =
      if u 0 = 0 ∧ u 1 = 2 then p.coeff (m2 0 2) else 0 := by
    simpa using coeff_C_mul_X_pow_two (p.coeff (m2 0 2)) 0 2 u
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h20, h11, h02]
  by_cases hdeg : u 0 + u 1 = 2
  · have hu : (u 0 = 2 ∧ u 1 = 0) ∨ (u 0 = 1 ∧ u 1 = 1) ∨ (u 0 = 0 ∧ u 1 = 2) := by omega
    rcases hu with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hu_eq : u = m2 2 0 := by ext i; fin_cases i <;> simp [m2, h0, h1]
      rw [h0, h1]; simp [hu_eq]
    · have hu_eq : u = m2 1 1 := by ext i; fin_cases i <;> simp [m2, h0, h1]
      rw [h0, h1]; simp [hu_eq]
    · have hu_eq : u = m2 0 2 := by ext i; fin_cases i <;> simp [m2, h0, h1]
      rw [h0, h1]; simp [hu_eq]
  · rw [hp.coeff_eq_zero (by change u.sum (fun _ k ↦ k) ≠ 2; rwa [hsum])]
    split_ifs <;> first | omega | simp

public lemma eq_cubic_of_isHomogeneous_three {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous 3) :
    p = MvPolynomial.C (p.coeff (m2 3 0)) * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C (p.coeff (m2 2 1)) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.C (p.coeff (m2 1 2)) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (p.coeff (m2 0 3)) * MvPolynomial.X 1 ^ 3 := by
  ext u
  have hsum : u.sum (fun _ k ↦ k) = u 0 + u 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have h30 : (MvPolynomial.C (p.coeff (m2 3 0)) * MvPolynomial.X (0 : Fin 2) ^ 3).coeff u =
      if u 0 = 3 ∧ u 1 = 0 then p.coeff (m2 3 0) else 0 := by
    simpa using coeff_C_mul_X_pow_two (p.coeff (m2 3 0)) 3 0 u
  have h21 : (MvPolynomial.C (p.coeff (m2 2 1)) * MvPolynomial.X (0 : Fin 2) ^ 2 *
      MvPolynomial.X (1 : Fin 2)).coeff u =
      if u 0 = 2 ∧ u 1 = 1 then p.coeff (m2 2 1) else 0 := by
    simpa using coeff_C_mul_X_pow_two (p.coeff (m2 2 1)) 2 1 u
  have h12 : (MvPolynomial.C (p.coeff (m2 1 2)) * MvPolynomial.X (0 : Fin 2) *
      MvPolynomial.X (1 : Fin 2) ^ 2).coeff u =
      if u 0 = 1 ∧ u 1 = 2 then p.coeff (m2 1 2) else 0 := by
    simpa using coeff_C_mul_X_pow_two (p.coeff (m2 1 2)) 1 2 u
  have h03 : (MvPolynomial.C (p.coeff (m2 0 3)) * MvPolynomial.X (1 : Fin 2) ^ 3).coeff u =
      if u 0 = 0 ∧ u 1 = 3 then p.coeff (m2 0 3) else 0 := by
    simpa using coeff_C_mul_X_pow_two (p.coeff (m2 0 3)) 0 3 u
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h30, h21, h12, h03]
  by_cases hdeg : u 0 + u 1 = 3
  · have hu : (u 0 = 3 ∧ u 1 = 0) ∨ (u 0 = 2 ∧ u 1 = 1) ∨
        (u 0 = 1 ∧ u 1 = 2) ∨ (u 0 = 0 ∧ u 1 = 3) := by omega
    rcases hu with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hu_eq : u = m2 3 0 := by ext i; fin_cases i <;> simp [m2, h0, h1]
      rw [h0, h1]; simp [hu_eq]
    · have hu_eq : u = m2 2 1 := by ext i; fin_cases i <;> simp [m2, h0, h1]
      rw [h0, h1]; simp [hu_eq]
    · have hu_eq : u = m2 1 2 := by ext i; fin_cases i <;> simp [m2, h0, h1]
      rw [h0, h1]; simp [hu_eq]
    · have hu_eq : u = m2 0 3 := by ext i; fin_cases i <;> simp [m2, h0, h1]
      rw [h0, h1]; simp [hu_eq]
  · rw [hp.coeff_eq_zero (by change u.sum (fun _ k ↦ k) ≠ 3; rwa [hsum])]
    split_ifs <;> first | omega | simp

public lemma map_taylorMap_at_point {K : Type*} [Field K]
    (g : MvPolynomial (Fin 4) K) (v : Fin 4 → K) (s t : K) :
    (taylorMap g g).map (MvPolynomial.eval₂Hom (MvPolynomial.eval v) ![s, t]) =
      lineTaylor (RingHom.id K) v
        (fun i ↦ s * MvPolynomial.eval v (tanVec1 g i) +
          t * MvPolynomial.eval v (tanVec2 g i)) g := by
  rw [taylorMap, lineTaylor_map]
  have h1 : (MvPolynomial.eval₂Hom (MvPolynomial.eval v) ![s, t]).comp
      (MvPolynomial.C.comp MvPolynomial.C) = RingHom.id K := by
    ext c; simp
  have h2 : (⇑(MvPolynomial.eval₂Hom (MvPolynomial.eval v) ![s, t]) ∘
      fun i ↦ MvPolynomial.C (MvPolynomial.X i)) = v := by
    ext i; simp
  have h3 : (⇑(MvPolynomial.eval₂Hom (MvPolynomial.eval v) ![s, t]) ∘
      fun i ↦ MvPolynomial.X 0 * MvPolynomial.C (tanVec1 g i) +
        MvPolynomial.X 1 * MvPolynomial.C (tanVec2 g i)) =
      fun i ↦ s * MvPolynomial.eval v (tanVec1 g i) +
        t * MvPolynomial.eval v (tanVec2 g i) := by
    ext i; simp
  rw [h1, h2, h3]

private lemma line_dir_eq_tan_comb {K : Type*} [Field K] [Infinite K]
    {g : MvPolynomial (Fin 4) K} {L : ProjLine K} (hL : VanishesOnLine g L)
    {v w : Fin 4 → K} (hv : v ∈ L.1) (hw : w ∈ L.1) (hw3 : w 3 = 0) :
    (∀ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv 2 g) * w i =
      w 0 * MvPolynomial.eval v (tanVec1 g i) + w 1 * MvPolynomial.eval v (tanVec2 g i)) := by
  classical
  have hP0 : lineTaylor (RingHom.id K) v w g = 0 := by
    by_contra hne
    have hinf : Set.Infinite (Set.univ : Set K) := Set.infinite_univ
    have hsub : (Set.univ : Set K) ⊆ ↑(lineTaylor (RingHom.id K) v w g).roots.toFinset := by
      intro τ _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        lineTaylor_eval]
      exact (vanishesOnLine_iff.mp hL) (fun i ↦ v i + τ * w i)
        (L.1.add_mem hv (L.1.smul_mem τ hw))
    exact hinf ((lineTaylor (RingHom.id K) v w g).roots.toFinset.finite_toSet.subset hsub)
  have h1 : (lineTaylor (RingHom.id K) v w g).coeff 1 = 0 := by rw [hP0]; simp
  rw [coeff_one_lineTaylor, Fin.sum_univ_four] at h1
  simp only [MvPolynomial.eval₂_id, hw3, mul_zero, add_zero] at h1
  intro i
  fin_cases i
  · simp [tanVec1, tanVec2]; ring
  · simp [tanVec1, tanVec2]; ring
  · change MvPolynomial.eval v (MvPolynomial.pderiv 2 g) * w 2 =
      w 0 * MvPolynomial.eval v (tanVec1 g 2) + w 1 * MvPolynomial.eval v (tanVec2 g 2)
    simp only [tanVec1, tanVec2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      map_neg]
    linear_combination h1
  · simp [tanVec1, tanVec2, hw3]

private lemma exists_line_dir_last_zero {K : Type*} [Field K]
    {L : ProjLine K} {v : Fin 4 → K} (hv : v ∈ L.1) (hv3 : v 3 ≠ 0) :
    ∃ w : Fin 4 → K, w ∈ L.1 ∧ w ≠ 0 ∧ w 3 = 0 ∧
      L.1 = Submodule.span K ({v, w} : Set (Fin 4 → K)) := by
  have hv_ne : v ≠ 0 := fun h ↦ hv3 (by simp [h])
  have hnotle : ¬ L.1 ≤ Submodule.span K ({v} : Set (Fin 4 → K)) := by
    intro hle
    have hfr := Submodule.finrank_mono hle
    rw [L.2, finrank_span_singleton hv_ne] at hfr
    omega
  have hex_u : ∃ u ∈ L.1, u ∉ Submodule.span K ({v} : Set (Fin 4 → K)) := by
    by_contra h; push Not at h; exact hnotle h
  obtain ⟨u, huL, hu_not⟩ := hex_u
  let w : Fin 4 → K := u - (u 3 / v 3) • v
  have hwL : w ∈ L.1 := L.1.sub_mem huL (L.1.smul_mem _ hv)
  have hw3 : w 3 = 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hv3]
    ring
  have hw_ne : w ≠ 0 := fun h0 ↦ hu_not (by
    have hu_eq : u = (u 3 / v 3) • v := sub_eq_zero.mp h0
    rw [hu_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v)))
  have hspan_le : Submodule.span K ({v, w} : Set (Fin 4 → K)) ≤ L.1 := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hv
    · exact hwL
  have hli : LinearIndependent K ![v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h3 : c 0 * v 3 + c 1 * w 3 = 0 := by
      have := congrFun hc 3
      simpa [Fin.sum_univ_two] using this
    rw [hw3, mul_zero, add_zero] at h3
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h3).resolve_right hv3
    have hc1w : c 1 • w = 0 := by simpa [Fin.sum_univ_two, hc0] using hc
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hc1w).resolve_right hw_ne
    intro i; fin_cases i <;> assumption
  have hfr : Module.finrank K ↥(Submodule.span K ({v, w} : Set (Fin 4 → K))) = 2 := by
    have hrange : Set.range ![v, w] = {v, w} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hspan_eq : Submodule.span K ({v, w} : Set (Fin 4 → K)) = L.1 :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfr, L.2])
  exact ⟨w, hwL, hw_ne, hw3, hspan_eq.symm⟩

private lemma line_common_roots_of_meets {K : Type*} [Field K] [Infinite K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e)
    {L₁ L₂ : ProjLine K} (hne : L₁ ≠ L₂) (hL₁ : VanishesOnLine g L₁)
    (hL₂ : VanishesOnLine g L₂)
    {v : Fin 4 → K} (hv1 : v ∈ L₁.1) (hv2 : v ∈ L₂.1) (hv3 : v 3 ≠ 0)
    (hg2 : MvPolynomial.eval v (MvPolynomial.pderiv 2 g) ≠ 0) :
    ∃ s₁ t₁ s₂ t₂ : K, s₁ * t₂ - s₂ * t₁ ≠ 0 ∧
      MvPolynomial.eval v (surfA g) * s₁ ^ 2 + MvPolynomial.eval v (surfB g) * s₁ * t₁ +
        MvPolynomial.eval v (surfC g) * t₁ ^ 2 = 0 ∧
      MvPolynomial.eval v (surfA g) * s₂ ^ 2 + MvPolynomial.eval v (surfB g) * s₂ * t₂ +
        MvPolynomial.eval v (surfC g) * t₂ ^ 2 = 0 ∧
      MvPolynomial.eval v (surfD0 g) * s₁ ^ 3 + MvPolynomial.eval v (surfD1 g) * s₁ ^ 2 * t₁ +
        MvPolynomial.eval v (surfD2 g) * s₁ * t₁ ^ 2 +
        MvPolynomial.eval v (surfD3 g) * t₁ ^ 3 = 0 ∧
      MvPolynomial.eval v (surfD0 g) * s₂ ^ 3 + MvPolynomial.eval v (surfD1 g) * s₂ ^ 2 * t₂ +
        MvPolynomial.eval v (surfD2 g) * s₂ * t₂ ^ 2 +
        MvPolynomial.eval v (surfD3 g) * t₂ ^ 3 = 0 := by
  classical
  obtain ⟨w₁, hw₁L, hw₁_ne, hw₁3, hL₁_eq⟩ := exists_line_dir_last_zero hv1 hv3
  obtain ⟨w₂, hw₂L, hw₂_ne, hw₂3, hL₂_eq⟩ := exists_line_dir_last_zero hv2 hv3
  have hcomb1 := line_dir_eq_tan_comb hL₁ hv1 hw₁L hw₁3
  have hcomb2 := line_dir_eq_tan_comb hL₂ hv2 hw₂L hw₂3
  have hvan_form : ∀ (L : ProjLine K) (hL : VanishesOnLine g L) (hvL : v ∈ L.1)
      (w : Fin 4 → K) (hwL : w ∈ L.1)
      (hcomb : ∀ i, MvPolynomial.eval v (MvPolynomial.pderiv 2 g) * w i =
        w 0 * MvPolynomial.eval v (tanVec1 g i) + w 1 * MvPolynomial.eval v (tanVec2 g i)),
      (MvPolynomial.eval v (surfA g) * w 0 ^ 2 + MvPolynomial.eval v (surfB g) * w 0 * w 1 +
        MvPolynomial.eval v (surfC g) * w 1 ^ 2 = 0) ∧
      (MvPolynomial.eval v (surfD0 g) * w 0 ^ 3 + MvPolynomial.eval v (surfD1 g) * w 0 ^ 2 * w 1 +
        MvPolynomial.eval v (surfD2 g) * w 0 * w 1 ^ 2 +
        MvPolynomial.eval v (surfD3 g) * w 1 ^ 3 = 0) := by
    intro L hL hvL w hwL hcomb
    let ev := MvPolynomial.eval₂Hom (MvPolynomial.eval v) ![w 0, w 1]
    have hP0 : (taylorMap g g).map ev = 0 := by
      rw [map_taylorMap_at_point]
      by_contra hneP
      have hsub : (Set.univ : Set K) ⊆
          ↑(lineTaylor (RingHom.id K) v (fun i ↦ w 0 * MvPolynomial.eval v (tanVec1 g i) +
            w 1 * MvPolynomial.eval v (tanVec2 g i)) g).roots.toFinset := by
        intro τ _
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hneP,
          Polynomial.IsRoot.def, lineTaylor_eval]
        have heq_vec : (fun i ↦ v i + τ * (w 0 * MvPolynomial.eval v (tanVec1 g i) +
            w 1 * MvPolynomial.eval v (tanVec2 g i))) =
            v + (τ * MvPolynomial.eval v (MvPolynomial.pderiv 2 g)) • w := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hcomb i]; ring
        rw [heq_vec]
        exact (vanishesOnLine_iff.mp hL) _ (L.1.add_mem hvL (L.1.smul_mem _ hwL))
      exact Set.infinite_univ (Finset.finite_toSet _ |>.subset hsub)
    have h2 : ev (surfP2 g) = 0 := by
      have := congrArg (fun P ↦ P.coeff 2) hP0
      simpa [surfP2, Polynomial.coeff_map] using this
    have h3 : ev (surfP3 g) = 0 := by
      have := congrArg (fun P ↦ P.coeff 3) hP0
      simpa [surfP3, Polynomial.coeff_map] using this
    rw [eq_quad_of_isHomogeneous_two (isHomogeneous_surfP2 hg)] at h2
    rw [eq_cubic_of_isHomogeneous_three (isHomogeneous_surfP3 hg)] at h3
    constructor
    · simpa [ev, surfA, surfB, surfC] using h2
    · simpa [ev, surfD0, surfD1, surfD2, surfD3] using h3
  obtain ⟨hq1, hc1⟩ := hvan_form L₁ hL₁ hv1 w₁ hw₁L hcomb1
  obtain ⟨hq2, hc2⟩ := hvan_form L₂ hL₂ hv2 w₂ hw₂L hcomb2
  have hdet : w₁ 0 * w₂ 1 - w₂ 0 * w₁ 1 ≠ 0 := by
    intro hdet0
    have hw1_01 : w₁ 0 ≠ 0 ∨ w₁ 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hw₁_ne
      ext i
      have hi := hcomb1 i
      rw [h.1, h.2, zero_mul, zero_mul, add_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left hg2
    have hex_c : ∃ c : K, w₂ 0 = c * w₁ 0 ∧ w₂ 1 = c * w₁ 1 := by
      rcases hw1_01 with h0 | h1
      · refine ⟨w₂ 0 / w₁ 0, by field_simp [h0], ?_⟩
        field_simp [h0]; linear_combination hdet0
      · refine ⟨w₂ 1 / w₁ 1, ?_, by field_simp [h1]⟩
        field_simp [h1]; linear_combination -hdet0
    obtain ⟨c, hc0, hc1'⟩ := hex_c
    have hw2_eq : w₂ = c • w₁ := by
      ext i
      have hi2 := hcomb2 i
      have hi1 := hcomb1 i
      have hmul : MvPolynomial.eval v (MvPolynomial.pderiv 2 g) * (w₂ i - c * w₁ i) = 0 := by
        rw [mul_sub, hi2, hc0, hc1']
        linear_combination -c * hi1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hg2)
    have hL2_le : L₂.1 ≤ L₁.1 := by
      rw [hL₂_eq, Submodule.span_le]
      rintro x (rfl | rfl)
      · exact hv1
      · rw [hw2_eq]; exact L₁.1.smul_mem c hw₁L
    exact hne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hL2_le (by rw [L₁.2, L₂.2])).symm)
  exact ⟨w₁ 0, w₁ 1, w₂ 0, w₂ 1, hdet, hq1, hq2, hc1, hc2⟩

/-- At any smooth point `v ∈ L₁ ∩ L₂` (`v 3 ≠ 0`, `∂₂ g (v) ≠ 0`) where two distinct
lines on `V(g)` meet, all four `3 × 3` surface minors vanish. -/
public theorem surfMinors_eval_zero_of_meets {K : Type*} [Field K] [Infinite K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e)
    {L₁ L₂ : ProjLine K} (hne : L₁ ≠ L₂) (hL₁ : VanishesOnLine g L₁)
    (hL₂ : VanishesOnLine g L₂)
    {v : Fin 4 → K} (hv1 : v ∈ L₁.1) (hv2 : v ∈ L₂.1) (hv3 : v 3 ≠ 0)
    (hg2 : MvPolynomial.eval v (MvPolynomial.pderiv 2 g) ≠ 0) :
    MvPolynomial.eval v (surfMinor0 g) = 0 ∧ MvPolynomial.eval v (surfMinor1 g) = 0 ∧
      MvPolynomial.eval v (surfMinor2 g) = 0 ∧ MvPolynomial.eval v (surfMinor3 g) = 0 := by
  obtain ⟨s₁, t₁, s₂, t₂, hdet, hq1, hq2, hc1, hc2⟩ :=
    line_common_roots_of_meets hg hne hL₁ hL₂ hv1 hv2 hv3 hg2
  simpa [surfMinor0, surfMinor1, surfMinor2, surfMinor3, minor0, minor1, minor2, minor3] using
    minors_eq_zero_of_two_common_roots hq1 hq2 hc1 hc2 hdet

/-- At any smooth point `v ∈ L₁ ∩ L₂` (`v 3 ≠ 0`, `∂₂ g (v) ≠ 0`) where two distinct
lines on `V(g)` meet and `surfDisc g` vanishes, `surfA, surfB, surfC` vanish. -/
public theorem surfABC_eval_zero_of_meets_of_disc_zero {K : Type*} [Field K] [Infinite K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e)
    {L₁ L₂ : ProjLine K} (hne : L₁ ≠ L₂) (hL₁ : VanishesOnLine g L₁)
    (hL₂ : VanishesOnLine g L₂)
    {v : Fin 4 → K} (hv1 : v ∈ L₁.1) (hv2 : v ∈ L₂.1) (hv3 : v 3 ≠ 0)
    (hg2 : MvPolynomial.eval v (MvPolynomial.pderiv 2 g) ≠ 0)
    (hdisc : MvPolynomial.eval v (surfDisc g) = 0) :
    MvPolynomial.eval v (surfA g) = 0 ∧ MvPolynomial.eval v (surfB g) = 0 ∧
      MvPolynomial.eval v (surfC g) = 0 := by
  obtain ⟨s₁, t₁, s₂, t₂, hdet, hq1, hq2, _, _⟩ :=
    line_common_roots_of_meets hg hne hL₁ hL₂ hv1 hv2 hv3 hg2
  have hdisc' : quadDisc (MvPolynomial.eval v (surfA g)) (MvPolynomial.eval v (surfB g))
      (MvPolynomial.eval v (surfC g)) = 0 := by
    simpa [surfDisc, quadDisc] using hdisc
  exact quad_eq_zero_of_two_roots_and_disc_zero hq1 hq2 hdet hdisc'

end SurfaceTaylorForms

end Projectivization
